import PNP.IdealProofSystemCore
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Algebraic Proof Systems (`NS`, `PC`, `PCR`), Degree Measures, and Core `NS`-to-`PC` Simulation

This module develops the foundational algebra and simulation machinery for polynomial proof systems
over arbitrary nontrivial commutative rings (`NS`, `PC`, and `PCR`):

1. **Polynomial Size, Degree, and Block-Degree (`bdeg`):** Over `MvPolynomial (Fin n) R`,
   we measure monomial support size `polySize`, total variable degree `polyDeg`, and block-degree
   `polyBdeg blockOf` with respect to any variable partition `blockOf : Fin n → Fin B`.
2. **Algebraic Proof Systems (`NS`, `PC`, `PCR`):** Explicit formalizations of Nullstellensatz
   (`AlgNSRefutation`), Polynomial Calculus (`PCProof`), and Polynomial Calculus with
   Resolution twin variables (`PCRProof`), together with unconditional soundness, `NS`
   completeness (`algNS_cnf_complete`), degree- and block-degree-preserving twin elimination
   (`pcr_to_pc`), and constructive polynomial-size simulation of `NS` by `PC`
   (`pc_p_simulates_algNS`).

*Historical note:* An earlier revision of de Rezende et al. (*STOC 2021*) claimed non-automatability
for Sherali–Adams (`SA`), which was formally retracted in Revision 2; this development targets `NS`
and `PC`/`PCR`.
-/

namespace PNP.AlgebraicProofCore

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.IdealProofSystem
open PNP.OptimalProofSystems
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.AC02FregeWRPBarrier hiding Word
open PigeonholeTreeResolution hiding Word

section PolyMeasures

/-- Monomial size `‖p‖` of a multivariate polynomial: the number of nonzero monomials. -/
noncomputable def polySize {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : Nat :=
  p.support.card

/-- Total variable degree `deg(p)` of a multivariate polynomial. -/
noncomputable def polyDeg {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : Nat :=
  p.totalDegree

/-- Block-degree of a monomial exponent vector `m : Fin n →₀ Nat` under `blockOf`: the number of
distinct blocks containing at least one variable with positive exponent in `m`. -/
noncomputable def monoBdeg {n B : Nat} (blockOf : Fin n → Fin B) (m : Fin n →₀ Nat) : Nat :=
  (m.support.image blockOf).card

/-- Block-degree `bdeg(p)` of a multivariate polynomial `p` under variable partition `blockOf`. -/
noncomputable def polyBdeg {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (p : MvPolynomial (Fin n) R) : Nat :=
  p.support.sup (monoBdeg blockOf)

/-- Every variable appearing in `m.support` contributes at least `1` to `m.sum (fun _ e => e)`. -/
theorem monoBdeg_le_sum {n B : Nat} (blockOf : Fin n → Fin B) (m : Fin n →₀ Nat) :
    monoBdeg blockOf m ≤ m.sum (fun _ e => e) := by
  dsimp only [monoBdeg]
  calc
    (m.support.image blockOf).card ≤ m.support.card := Finset.card_image_le
    _ = ∑ _ ∈ m.support, (1 : Nat) := by simp
    _ ≤ ∑ v ∈ m.support, m v := by
      apply Finset.sum_le_sum
      intro v hv
      exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv))
    _ = m.sum (fun _ e => e) := rfl

/-- Block-degree of any polynomial is bounded above by its total variable degree. -/
theorem polyBdeg_le_polyDeg {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (p : MvPolynomial (Fin n) R) :
    polyBdeg blockOf p ≤ polyDeg p := by
  dsimp only [polyBdeg, polyDeg, MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  exact le_trans (monoBdeg_le_sum blockOf m)
    (Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hm)

/-- Block-degree of the zero polynomial is `0`. -/
@[simp] theorem polyBdeg_zero {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) : polyBdeg blockOf (0 : MvPolynomial (Fin n) R) = 0 := by
  simp [polyBdeg]

/-- Block-degree of any scalar constant polynomial is `0`. -/
theorem polyBdeg_C {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (c : R) : polyBdeg blockOf (MvPolynomial.C c) = 0 := by
  dsimp only [polyBdeg]
  apply Nat.le_zero.mp
  apply Finset.sup_le
  intro m hm
  have hm0 : m = 0 := by
    by_contra hne
    have hc := MvPolynomial.mem_support_iff.mp hm
    simp only [MvPolynomial.coeff_C] at hc
    split_ifs at hc with h0
    · exact absurd h0.symm hne
    · exact absurd rfl hc
  subst hm0
  simp [monoBdeg]

/-- Block-degree of `1` is `0`. -/
@[simp] theorem polyBdeg_one {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) : polyBdeg blockOf (1 : MvPolynomial (Fin n) R) = 0 := by
  simpa only [map_one] using polyBdeg_C blockOf (1 : R)

/-- Total variable degree of a single variable `X v` is at most `1`. -/
theorem polyDeg_X_le {R : Type} [CommRing R] {n : Nat} (v : Fin n) :
    polyDeg (MvPolynomial.X v : MvPolynomial (Fin n) R) ≤ 1 := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · rw [polyDeg, Subsingleton.elim (MvPolynomial.X v : MvPolynomial (Fin n) R) 0]
    simp
  · rw [polyDeg, MvPolynomial.totalDegree_X]

/-- Block-degree of a single variable `X v` is `1` (or `0` if `R` is subsingleton). -/
theorem polyBdeg_X_le {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (v : Fin n) :
    polyBdeg blockOf (MvPolynomial.X v : MvPolynomial (Fin n) R) ≤ 1 :=
  le_trans (polyBdeg_le_polyDeg blockOf _) (polyDeg_X_le v)

/-- Block-degree of a sum `p + q` is at most `max (bdeg p) (bdeg q)`. -/
theorem polyBdeg_add_le {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (p q : MvPolynomial (Fin n) R) :
    polyBdeg blockOf (p + q) ≤ max (polyBdeg blockOf p) (polyBdeg blockOf q) := by
  dsimp only [polyBdeg]
  apply Finset.sup_le
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hp | hq
  · exact le_trans (Finset.le_sup hp) (le_max_left _ _)
  · exact le_trans (Finset.le_sup hq) (le_max_right _ _)

/-- Negation preserves block-degree. -/
@[simp] theorem polyBdeg_neg {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (p : MvPolynomial (Fin n) R) :
    polyBdeg blockOf (-p) = polyBdeg blockOf p := by
  have hsupp : (-p).support = p.support := by
    ext m
    simp [MvPolynomial.mem_support_iff]
  dsimp only [polyBdeg]
  rw [hsupp]

/-- Block-degree of `p - q` is at most `max (bdeg p) (bdeg q)`. -/
theorem polyBdeg_sub_le {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (p q : MvPolynomial (Fin n) R) :
    polyBdeg blockOf (p - q) ≤ max (polyBdeg blockOf p) (polyBdeg blockOf q) := by
  rw [sub_eq_add_neg]
  simpa [polyBdeg_neg] using polyBdeg_add_le blockOf p (-q)

/-- Scalar multiplication does not increase block-degree. -/
theorem polyBdeg_smul_le {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (a : R) (p : MvPolynomial (Fin n) R) :
    polyBdeg blockOf (a • p) ≤ polyBdeg blockOf p := by
  dsimp only [polyBdeg]
  apply Finset.sup_le
  intro m hm
  exact Finset.le_sup (MvPolynomial.support_smul hm)

/-- Block-degree is subadditive on monomial addition. -/
theorem monoBdeg_add_le {n B : Nat} (blockOf : Fin n → Fin B)
    (m₁ m₂ : Fin n →₀ Nat) :
    monoBdeg blockOf (m₁ + m₂) ≤ monoBdeg blockOf m₁ + monoBdeg blockOf m₂ := by
  dsimp only [monoBdeg]
  have hsub : (m₁ + m₂).support.image blockOf ⊆
      m₁.support.image blockOf ∪ m₂.support.image blockOf := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
    rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv1 | hv2
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem blockOf hv1)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem blockOf hv2)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Block-degree of a product `p * q` is at most `bdeg p + bdeg q`. -/
theorem polyBdeg_mul_le {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (p q : MvPolynomial (Fin n) R) :
    polyBdeg blockOf (p * q) ≤ polyBdeg blockOf p + polyBdeg blockOf q := by
  dsimp only [polyBdeg]
  apply Finset.sup_le
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hm) with ⟨m₁, hm₁, m₂, hm₂, hm_eq⟩
  subst hm_eq
  exact le_trans (monoBdeg_add_le blockOf m₁ m₂)
    (Nat.add_le_add (Finset.le_sup hm₁) (Finset.le_sup hm₂))

/-- Block-degree of a finite sum is at most the supremum of its summands' block-degrees. -/
theorem polyBdeg_sum_le {R ι : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    polyBdeg blockOf (∑ i ∈ s, f i) ≤ s.sup (fun i => polyBdeg blockOf (f i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact le_trans (polyBdeg_add_le blockOf (f a) (∑ i ∈ t, f i))
        (max_le (le_max_left _ _) (le_trans ih (le_max_right _ _)))

/-- Monomial size of a product `p * q` is at most `‖p‖ * ‖q‖`. -/
theorem polySize_mul_le {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) :
    polySize (p * q) ≤ polySize p * polySize q := by
  dsimp only [polySize]
  have hsub : (p * q).support ⊆ p.support.biUnion fun a => q.support.biUnion fun b => {a + b} := by
    intro m hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hm) with ⟨m₁, hm₁, m₂, hm₂, hm_eq⟩
    exact Finset.mem_biUnion.mpr ⟨m₁, hm₁, Finset.mem_biUnion.mpr ⟨m₂, hm₂, Finset.mem_singleton.mpr hm_eq.symm⟩⟩
  calc
    (p * q).support.card ≤ (p.support.biUnion fun a => q.support.biUnion fun b => {a + b}).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ a ∈ p.support, (q.support.biUnion fun b => {a + b}).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ p.support, q.support.card := by
      apply Finset.sum_le_sum
      intro a _
      calc
        (q.support.biUnion fun b => {a + b}).card ≤ ∑ b ∈ q.support, ({a + b} : Finset _).card :=
          Finset.card_biUnion_le
        _ = q.support.card := by simp
    _ = p.support.card * q.support.card := by simp

/-- Monomial size of a sum `p + q` is at most `‖p‖ + ‖q‖`. -/
theorem polySize_add_le {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) :
    polySize (p + q) ≤ polySize p + polySize q :=
  le_trans (Finset.card_le_card (MvPolynomial.support_add)) (Finset.card_union_le _ _)

/-- Monomial size of a finite sum is at most the sum of its summands' monomial sizes. -/
theorem polySize_sum_le {R ι : Type} [CommRing R] {n : Nat}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    polySize (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polySize (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [polySize]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (polySize_add_le (f a) _) (Nat.add_le_add_left ih _)

/-- Scalar multiplication does not increase monomial size. -/
theorem polySize_smul_le {R : Type} [CommRing R] {n : Nat}
    (a : R) (p : MvPolynomial (Fin n) R) :
    polySize (a • p) ≤ polySize p :=
  Finset.card_le_card MvPolynomial.support_smul

/-- Negation preserves monomial size. -/
@[simp] theorem polySize_neg {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    polySize (-p) = polySize p := by
  have hsupp : (-p).support = p.support := by
    ext m
    simp [MvPolynomial.mem_support_iff]
  dsimp only [polySize]
  rw [hsupp]

/-- Total degree of a finite sum is at most the supremum of its summands' total degrees. -/
theorem polyDeg_sum_le {R ι : Type} [CommRing R] {n : Nat}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    polyDeg (∑ i ∈ s, f i) ≤ s.sup (fun i => polyDeg (f i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [polyDeg]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact le_trans (MvPolynomial.totalDegree_add (f a) _)
        (max_le (le_max_left _ _) (le_trans ih (le_max_right _ _)))

/-- Total degree bound for `bind₁ r p` in terms of `p.totalDegree` and the maximum total degree of
the substituted polynomials `r v`. -/
theorem polyDeg_bind₁_le {R : Type} [CommRing R] {n m : Nat}
    (r : Fin n → MvPolynomial (Fin m) R) (p : MvPolynomial (Fin n) R) :
    polyDeg (MvPolynomial.bind₁ r p) ≤
      polyDeg p * (Finset.univ.sup fun v : Fin n => polyDeg (r v)) := by
  let D := Finset.univ.sup fun v : Fin n => polyDeg (r v)
  change (MvPolynomial.bind₁ r p).totalDegree ≤ p.totalDegree * D
  nth_rw 1 [MvPolynomial.as_sum p]
  rw [map_sum]
  dsimp only [polyDeg, MvPolynomial.totalDegree]
  apply le_trans (polyDeg_sum_le p.support _)
  apply Finset.sup_le
  intro μ hμ
  rw [MvPolynomial.bind₁_monomial]
  change (MvPolynomial.C (p.coeff μ) *
    μ.prod fun v e => (r v) ^ e).totalDegree ≤ p.totalDegree * D
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : (μ.prod fun v e => (r v) ^ e).totalDegree ≤
      μ.sum (fun v e => e * polyDeg (r v)) := by
    rw [Finsupp.prod, Finsupp.sum]
    suffices hfin : ∀ s : Finset (Fin n),
        (∏ v ∈ s, r v ^ μ v).totalDegree ≤ ∑ v ∈ s, μ v * polyDeg (r v) from hfin μ.support
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert v t hv ih =>
        rw [Finset.prod_insert hv, Finset.sum_insert hv]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have hpow := MvPolynomial.totalDegree_pow (r v) (μ v)
        dsimp only [polyDeg] at ih ⊢
        omega
  have hsum : μ.sum (fun v e => e * polyDeg (r v)) ≤ (μ.sum fun _ e => e) * D := by
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro v _
    exact Nat.mul_le_mul_left (μ v) (Finset.le_sup (f := fun u : Fin n => polyDeg (r u)) (Finset.mem_univ v))
  have hdeg : μ.sum (fun _ e => e) ≤ p.totalDegree :=
    Finset.le_sup (f := fun ν : Fin n →₀ Nat => ν.sum fun _ e => e) hμ
  exact le_trans hprod (le_trans hsum (Nat.mul_le_mul_right D hdeg))

/-- Any monomial in the support of `MvPolynomial.C c` is the zero monomial `0`. -/
theorem mem_support_C_eq_zero {R : Type} [CommRing R] {n : Nat} {c : R} {m : Fin n →₀ Nat}
    (hm : m ∈ (MvPolynomial.C c : MvPolynomial (Fin n) R).support) : m = 0 := by
  by_contra hne
  have hc := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_C] at hc
  split_ifs at hc with h0
  · exact hne h0.symm
  · exact hc rfl

/-- Any monomial in the support of `1` is the zero monomial `0`. -/
theorem mem_support_one_eq_zero {R : Type} [CommRing R] {n : Nat} {m : Fin n →₀ Nat}
    (hm : m ∈ (1 : MvPolynomial (Fin n) R).support) : m = 0 :=
  mem_support_C_eq_zero (R := R) (n := n) (c := (1 : R)) (by rwa [MvPolynomial.C_1])

/-- Any monomial in the support of `MvPolynomial.X v` equals `Finsupp.single v 1`. -/
theorem mem_support_X_eq_single {R : Type} [CommRing R] {n : Nat} {v : Fin n} {m : Fin n →₀ Nat}
    (hm : m ∈ (MvPolynomial.X v : MvPolynomial (Fin n) R).support) : m = Finsupp.single v 1 := by
  have hc := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_X] at hc
  split_ifs at hc with h0
  · exact h0.symm
  · exact absurd rfl hc

/-- Monomial size of any constant polynomial `MvPolynomial.C c` is at most `1`. -/
theorem polySize_C_le {R : Type} [CommRing R] {n : Nat} (c : R) :
    polySize (MvPolynomial.C c : MvPolynomial (Fin n) R) ≤ 1 := by
  dsimp only [polySize]
  refine le_trans (Finset.card_le_card (t := ({0} : Finset (Fin n →₀ Nat))) ?_) (by simp)
  intro m hm
  exact Finset.mem_singleton.mpr (mem_support_C_eq_zero hm)

/-- Monomial size of a single variable `MvPolynomial.X v` is at most `1`. -/
theorem polySize_X_le {R : Type} [CommRing R] {n : Nat} (v : Fin n) :
    polySize (MvPolynomial.X v : MvPolynomial (Fin n) R) ≤ 1 := by
  dsimp only [polySize]
  refine le_trans (Finset.card_le_card (t := ({Finsupp.single v 1} : Finset (Fin n →₀ Nat))) ?_)
    (by simp)
  intro m hm
  exact Finset.mem_singleton.mpr (mem_support_X_eq_single hm)

/-- Negation preserves total degree. -/
@[simp] theorem polyDeg_neg {R : Type} [CommRing R] {n : Nat} (p : MvPolynomial (Fin n) R) :
    polyDeg (-p) = polyDeg p := by
  have hsupp : (-p).support = p.support := by
    ext m
    simp [MvPolynomial.mem_support_iff]
  dsimp only [polyDeg, MvPolynomial.totalDegree]
  rw [hsupp]

end PolyMeasures

section ClausesAndBooleanEval

/-- Standard polynomial encoding of a Boolean literal over `Fin n`: `1 - X v` for a positive literal
`+v` (vanishing when `x_v = 1`), and `X v` for a negative literal `¬v` (vanishing when `x_v = 0`). -/
noncomputable def litPoly (R : Type) [CommRing R] {n : Nat} (l : Lit n) :
    MvPolynomial (Fin n) R :=
  if l.sign then 1 - MvPolynomial.X l.var else MvPolynomial.X l.var

/-- Standard algebraic encoding of a clause `c : Clause n` as a product of literal polynomials. -/
noncomputable def clausePoly (R : Type) [CommRing R] {n : Nat} (c : Clause n) :
    MvPolynomial (Fin n) R :=
  (c.map (litPoly R)).prod

/-- The Boolean ring embedding of a truth assignment `α : Fin n → Bool`. -/
def boolAssign (R : Type) [CommRing R] {n : Nat} (α : Fin n → Bool) : Fin n → R :=
  fun i => if α i then 1 else 0

/-- Evaluation of `litPoly R l` at `boolAssign R α`: vanishes when `α` satisfies `l`, else `1`. -/
theorem eval_litPoly {R : Type} [CommRing R] {n : Nat} (l : Lit n) (α : Fin n → Bool) :
    MvPolynomial.eval (boolAssign R α) (litPoly R l) =
      if l.eval α then 0 else 1 := by
  by_cases hs : l.sign = true <;> by_cases ha : α l.var = true <;>
    simp [litPoly, Lit.eval, boolAssign, hs, ha]

/-- Evaluation of `clausePoly R c` at `boolAssign R α`: `0` when `c.eval α = true`, `1` otherwise. -/
theorem eval_clausePoly {R : Type} [CommRing R] {n : Nat} (c : Clause n) (α : Fin n → Bool) :
    MvPolynomial.eval (boolAssign R α) (clausePoly R c) =
      if c.eval α then 0 else 1 := by
  dsimp only [clausePoly]
  induction c with
  | nil => simp [Clause.eval]
  | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, eval_litPoly, ih, Clause.eval,
        List.any_cons]
      by_cases h1 : l.eval α = true <;> by_cases h2 : (ls.any fun x => x.eval α) = true <;>
        simp [h1, h2]

/-- Degree of `litPoly R l` is at most `1`. -/
theorem polyDeg_litPoly_le (R : Type) [CommRing R] {n : Nat} (l : Lit n) :
    polyDeg (litPoly R l) ≤ 1 := by
  dsimp only [litPoly]
  split_ifs
  · dsimp only [polyDeg]
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add 1 _) ?_
    have hneg : polyDeg (-MvPolynomial.X l.var : MvPolynomial (Fin n) R) ≤ 1 := by
      rw [polyDeg_neg]
      exact polyDeg_X_le l.var
    have h1 : (1 : MvPolynomial (Fin n) R).totalDegree = 0 := MvPolynomial.totalDegree_one
    dsimp only [polyDeg] at hneg
    omega
  · exact polyDeg_X_le l.var

/-- Degree of `clausePoly R c` is at most `c.length`. -/
theorem polyDeg_clausePoly_le (R : Type) [CommRing R] {n : Nat} (c : Clause n) :
    polyDeg (clausePoly R c) ≤ c.length := by
  dsimp only [clausePoly]
  induction c with
  | nil => simp [polyDeg]
  | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have hmul := MvPolynomial.totalDegree_mul (litPoly R l) (ls.map (litPoly R)).prod
      have hl := polyDeg_litPoly_le R l
      dsimp only [polyDeg] at ih hl ⊢
      omega

/-- Monomial size of `litPoly R l` is at most `2`. -/
theorem polySize_litPoly_le (R : Type) [CommRing R] {n : Nat} (l : Lit n) :
    polySize (litPoly R l) ≤ 2 := by
  dsimp only [litPoly]
  split_ifs
  · rw [sub_eq_add_neg]
    refine le_trans (polySize_add_le 1 (-MvPolynomial.X l.var)) ?_
    have h1 : polySize (1 : MvPolynomial (Fin n) R) ≤ 1 := by
      simpa only [map_one] using polySize_C_le (R := R) (n := n) (1 : R)
    have hX : polySize (-MvPolynomial.X l.var : MvPolynomial (Fin n) R) ≤ 1 := by
      rw [polySize_neg]
      exact polySize_X_le l.var
    omega
  · exact le_trans (polySize_X_le (R := R) l.var) (by decide)

/-- Monomial size of `clausePoly R c` is at most `2 ^ c.length`. -/
theorem polySize_clausePoly_le (R : Type) [CommRing R] {n : Nat} (c : Clause n) :
    polySize (clausePoly R c) ≤ 2 ^ c.length := by
  dsimp only [clausePoly]
  induction c with
  | nil =>
      simpa only [List.map_nil, List.prod_nil, List.length_nil, Nat.pow_zero, map_one] using
        polySize_C_le (R := R) (n := n) (1 : R)
  | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2]
      refine le_trans (polySize_mul_le (litPoly R l) _) ?_
      exact Nat.mul_le_mul (polySize_litPoly_le R l) ih

/-- Block-degree of `litPoly R l` is at most `1`. -/
theorem polyBdeg_litPoly_le (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (l : Lit n) :
    polyBdeg blockOf (litPoly R l) ≤ 1 :=
  le_trans (polyBdeg_le_polyDeg blockOf _) (polyDeg_litPoly_le R l)

/-- Block-degree of `clausePoly R c` is at most the number of distinct blocks appearing in `c`. -/
theorem polyBdeg_clausePoly_le_blocks (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (c : Clause n) :
    polyBdeg blockOf (clausePoly R c) ≤ (c.map (fun l => blockOf l.var)).dedup.length := by
  dsimp only [polyBdeg, clausePoly]
  apply Finset.sup_le
  have hsub : ∀ (d : Clause n) (m : Fin n →₀ Nat),
      m ∈ (d.map (litPoly R)).prod.support →
      m.support.image blockOf ⊆ (d.map (fun l => blockOf l.var)).toFinset := by
    intro d
    induction d with
    | nil =>
        intro m hm b hb
        have hm1 : m ∈ (1 : MvPolynomial (Fin n) R).support := by
          simpa only [List.map_nil, List.prod_nil] using hm
        have hm0 : m = 0 := mem_support_one_eq_zero hm1
        subst hm0
        simp at hb
    | cons l ls ih =>
        intro m hm b hb
        simp only [List.map_cons, List.prod_cons] at hm
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m₁, hm₁, m₂, hm₂, hm_eq⟩
        subst hm_eq
        rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
        rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv1 | hv2
        · have hv_eq : v = l.var := by
            dsimp only [litPoly] at hm₁
            split_ifs at hm₁
            · rw [sub_eq_add_neg] at hm₁
              rcases Finset.mem_union.mp (MvPolynomial.support_add hm₁) with h1 | hX
              · have hm0 : m₁ = 0 := mem_support_one_eq_zero h1
                subst hm0
                simp at hv1
              · have hsupp : (-MvPolynomial.X l.var : MvPolynomial (Fin n) R).support =
                    (MvPolynomial.X l.var : MvPolynomial (Fin n) R).support := by
                  ext u; simp [MvPolynomial.mem_support_iff]
                rw [hsupp] at hX
                have hm1 := mem_support_X_eq_single hX
                subst hm1
                exact Finset.mem_singleton.mp (Finsupp.support_single_subset hv1)
            · have hm1 := mem_support_X_eq_single hm₁
              subst hm1
              exact Finset.mem_singleton.mp (Finsupp.support_single_subset hv1)
          subst hv_eq
          simp
        · have hrec := ih m₂ hm₂ (Finset.mem_image_of_mem blockOf hv2)
          simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]
          exact Or.inr hrec
  intro m hm
  have hc := Finset.card_le_card (hsub c m hm)
  have hcard : (c.map (fun l => blockOf l.var)).toFinset.card ≤
      (c.map (fun l => blockOf l.var)).dedup.length := by
    rw [← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
  exact le_trans hc hcard

/-- Every variable assignment `(boolAssign R α)` satisfies the Boolean axioms `X i ^ 2 - X i = 0`. -/
theorem eval_boolAxiom {R : Type} [CommRing R] {n : Nat} (α : Fin n → Bool) (i : Fin n) :
    MvPolynomial.eval (boolAssign R α) ((MvPolynomial.X i) ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) R) = 0 := by
  simp only [map_sub, map_pow, MvPolynomial.eval_X, boolAssign]
  cases α i <;> simp

/-- A literal-polynomial product over a Boolean assignment `indAssign` equals `1` if `α` agrees with
every coordinate, and `0` otherwise. -/
noncomputable def boolIndicatorPoly (R : Type) [CommRing R] {n : Nat} (α : Fin n → Bool) :
    MvPolynomial (Fin n) R :=
  ∏ i : Fin n, if α i then MvPolynomial.X i else 1 - MvPolynomial.X i

/-- Evaluation of `boolIndicatorPoly R α` at `boolAssign R β` is `1` if `α = β`, else `0`. -/
theorem eval_boolIndicatorPoly {R : Type} [CommRing R] {n : Nat} (α β : Fin n → Bool) :
    MvPolynomial.eval (boolAssign R β) (boolIndicatorPoly R α) =
      if β = α then 1 else 0 := by
  dsimp only [boolIndicatorPoly]
  rw [map_prod]
  by_cases h : β = α
  · subst h
    simp only [↓reduceIte]
    apply Finset.prod_eq_one
    intro i _
    by_cases hbi : β i = true <;> simp [boolAssign, hbi]
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, β i ≠ α i := by
      by_contra hall
      apply h
      funext i
      by_contra hne
      exact hall ⟨i, hne⟩
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hbi : β i = true <;> by_cases hai : α i = true <;> simp_all [boolAssign]

/-- Sum of `boolIndicatorPoly R α` over all Boolean assignments `α : Fin n → Bool` is `1`. -/
theorem sum_boolIndicatorPoly_eq_one (R : Type) [CommRing R] (n : Nat) :
    ∑ α : Fin n → Bool, boolIndicatorPoly R α = 1 := by
  induction n with
  | zero =>
      simp [boolIndicatorPoly]
  | @succ n ih =>
      let splitMap : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun ⟨b, f⟩ => Fin.cons b f
          invFun := fun g => (g 0, Fin.tail g)
          left_inv := fun ⟨b, f⟩ => Prod.ext rfl (funext fun i => by simp [Fin.tail])
          right_inv := fun g => by
            funext i
            cases i using Fin.cases with
            | zero => rfl
            | succ j => rfl }
      rw [← Equiv.sum_comp splitMap]
      let emb : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
        MvPolynomial.rename Fin.succ
      have hsum_split : (∑ p : Bool × (Fin n → Bool), boolIndicatorPoly R (splitMap p)) =
          (MvPolynomial.X 0 + (1 - MvPolynomial.X 0)) *
            emb (∑ f : Fin n → Bool, boolIndicatorPoly R f) := by
        rw [Fintype.sum_prod_type, show (Finset.univ : Finset Bool) = {true, false} by decide,
          Finset.sum_pair (by decide), add_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;>
        · apply Finset.sum_congr rfl
          intro f _
          dsimp only [splitMap, Equiv.coe_fn_mk, boolIndicatorPoly, emb]
          rw [Fin.prod_univ_succ, map_prod]
          simp only [Fin.cons_zero, Fin.cons_succ, ↓reduceIte, Bool.false_eq_true]
          congr 1
          apply Finset.prod_congr rfl
          intro i _
          by_cases hfi : f i = true <;> simp [hfi, MvPolynomial.rename_X]
      rw [hsum_split, ih, map_one, mul_one]
      ring

end ClausesAndBooleanEval

section AlgebraicProofSystems

/-- Explicit algebraic Nullstellensatz refutation of a list of polynomial axioms `axioms` over
commutative ring `R`, using `MvPolynomial (Fin n) R` certificates. -/
structure AlgNSRefutation (R : Type) [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) where
  axPolys : List (MvPolynomial (Fin n) R)
  axLen : axPolys.length = axioms.length
  boolPolys : Fin n → MvPolynomial (Fin n) R
  sum_eq_one :
    (∑ j : Fin axioms.length,
      (axPolys[j.val]'(by rw [axLen]; exact j.isLt)) * axioms[j.val]) +
    (∑ i : Fin n, boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 1

/-- Monomial size of an `AlgNSRefutation` (`∑ ‖p_j‖ * ‖f_j‖ + ∑ ‖q_i‖ * 2 + 1`, matching
`dRGNPRS21` §8.1 plus a positive unit offset). -/
noncomputable def AlgNSRefutation.size {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : AlgNSRefutation R axioms) : Nat :=
  (∑ j : Fin axioms.length,
    polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize axioms[j.val]) +
  (∑ i : Fin n, polySize (π.boolPolys i) * 2) + 1

/-- Degree of an `AlgNSRefutation`, ignoring identically zero multipliers. -/
noncomputable def AlgNSRefutation.deg {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : AlgNSRefutation R axioms) : Nat :=
  max
    ((Finset.univ : Finset (Fin axioms.length)).sup fun j =>
      let p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
      if p = 0 ∨ axioms[j.val] = 0 then 0 else polyDeg p + polyDeg axioms[j.val])
    ((Finset.univ : Finset (Fin n)).sup fun i =>
      if π.boolPolys i = 0 then 0 else polyDeg (π.boolPolys i) + 2)

/-- Block-degree of an `AlgNSRefutation` under partition `blockOf : Fin n → Fin B`. -/
noncomputable def AlgNSRefutation.bdeg {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) {axioms : List (MvPolynomial (Fin n) R)}
    (π : AlgNSRefutation R axioms) : Nat :=
  max
    ((Finset.univ : Finset (Fin axioms.length)).sup fun j =>
      let p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
      if p = 0 ∨ axioms[j.val] = 0 then 0
      else polyBdeg blockOf p + polyBdeg blockOf axioms[j.val])
    ((Finset.univ : Finset (Fin n)).sup fun i =>
      if π.boolPolys i = 0 then 0 else polyBdeg blockOf (π.boolPolys i) + 1)

/-- Monomial size of any `AlgNSRefutation` is at least `1`. -/
theorem AlgNSRefutation.one_le_size {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : AlgNSRefutation R axioms) :
    1 ≤ π.size := by
  dsimp only [AlgNSRefutation.size]
  omega

/-- Unconditional soundness of `AlgNSRefutation` over any nontrivial commutative ring `R`: if an
assignment `x : Fin n → R` annihilates every axiom and satisfies `x i ^ 2 = x i`, no `AlgNSRefutation`
exists. -/
theorem algNS_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : AlgNSRefutation R axioms)
    (x : Fin n → R) (hax : ∀ f ∈ axioms, MvPolynomial.eval x f = 0)
    (hbool : ∀ i : Fin n, x i ^ 2 - x i = 0) : False := by
  have h := congrArg (MvPolynomial.eval x) π.sum_eq_one
  simp only [map_add, map_sum, map_mul, map_sub, map_pow, MvPolynomial.eval_X, map_one] at h
  have h1 : (∑ j : Fin axioms.length,
      MvPolynomial.eval x (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
        MvPolynomial.eval x axioms[j.val]) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hax _ (List.getElem_mem j.isLt), mul_zero]
  have h2 : (∑ i : Fin n, MvPolynomial.eval x (π.boolPolys i) * (x i ^ 2 - x i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hbool i, mul_zero]
  rw [h1, h2, zero_add] at h
  exact zero_ne_one h

/-- Unconditional CNF soundness of `AlgNSRefutation` applied to `cnf.map (clausePoly R)`. -/
theorem algNS_cnf_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat} {cnf : CNF n}
    (π : AlgNSRefutation R (cnf.map (clausePoly R))) : cnf.Unsatisfiable := by
  intro α
  by_contra hne
  have hsat : cnf.eval α = true := Bool.eq_true_of_not_eq_false hne
  apply algNS_sound π (boolAssign R α)
  · intro f hf
    rcases List.mem_map.mp hf with ⟨c, hc, rfl⟩
    have hc_ev : c.eval α = true := by
      simp only [CNF.eval, List.all_eq_true] at hsat
      exact hsat c hc
    rw [eval_clausePoly, hc_ev]
    simp
  · intro i
    dsimp only [boolAssign]
    cases α i <;> simp

-- Helper: `boolIndicatorPoly R α` reduces modulo Boolean axioms `{x_i^2 - x_i}` to a multiple of
-- `clausePoly R c` whenever `α` falsifies `c`.
private theorem boolIndicatorPoly_eq_mul_clausePoly {R : Type} [CommRing R] {n : Nat}
    (α : Fin n → Bool) (c : Clause n) (hfals : c.eval α = false) :
    ∃ (p : MvPolynomial (Fin n) R) (q : Fin n → MvPolynomial (Fin n) R),
      boolIndicatorPoly R α =
        p * clausePoly R c + ∑ i : Fin n, q i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
  induction c with
  | nil =>
      exact ⟨boolIndicatorPoly R α, fun _ => 0, by simp [clausePoly]⟩
  | cons l ls ih =>
      have hfals_l : l.eval α = false := by
        simp only [Clause.eval, List.any_cons, Bool.or_eq_false_iff] at hfals
        exact hfals.1
      have hfals_ls : Clause.eval ls α = false := by
        simp only [Clause.eval, List.any_cons, Bool.or_eq_false_iff] at hfals
        exact hfals.2
      obtain ⟨p0, q0, hp0⟩ := ih hfals_ls
      let restProd : MvPolynomial (Fin n) R :=
        ∏ j ∈ Finset.univ.erase l.var,
          if α j then MvPolynomial.X j else 1 - MvPolynomial.X j
      have hfactor : boolIndicatorPoly R α = litPoly R l * restProd := by
        dsimp only [boolIndicatorPoly, restProd]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l.var)]
        congr 1
        dsimp only [litPoly, Lit.eval] at hfals_l ⊢
        by_cases hs : l.sign = true <;> by_cases ha : α l.var = true <;> simp_all
      have hidemp : litPoly R l - litPoly R l ^ 2 =
          -(MvPolynomial.X l.var ^ 2 - MvPolynomial.X l.var) := by
        dsimp only [litPoly]
        split_ifs <;> ring
      have hstep1 : boolIndicatorPoly R α =
          litPoly R l * boolIndicatorPoly R α +
            (-restProd) * (MvPolynomial.X l.var ^ 2 - MvPolynomial.X l.var) := by
        calc
          boolIndicatorPoly R α = litPoly R l * restProd := hfactor
          _ = litPoly R l ^ 2 * restProd + (litPoly R l - litPoly R l ^ 2) * restProd := by ring
          _ = litPoly R l * (litPoly R l * restProd) +
                (-restProd) * (MvPolynomial.X l.var ^ 2 - MvPolynomial.X l.var) := by
              rw [hidemp]; ring
          _ = litPoly R l * boolIndicatorPoly R α +
                (-restProd) * (MvPolynomial.X l.var ^ 2 - MvPolynomial.X l.var) := by
              rw [← hfactor]
      let q_final : Fin n → MvPolynomial (Fin n) R := fun i =>
        (if i = l.var then -restProd else 0) + litPoly R l * q0 i
      refine ⟨p0, q_final, ?_⟩
      rw [hstep1, hp0]
      simp only [clausePoly, List.map_cons, List.prod_cons, mul_add, Finset.mul_sum, q_final,
        add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, mul_assoc]
      ring

/-- Direct derivation step in a Polynomial Calculus (`PC`) proof. -/
inductive PCStep (R : Type) (n : Nat) where
  -- Introduce an axiom polynomial at index `j` from the axiom list (or `0` if out of bounds).
  | axiomStep (j : Nat)
  -- Introduce the Boolean axiom `X i ^ 2 - X i`.
  | boolStep (i : Fin n)
  -- Form the linear combination `a • p_{idx₁} + b • p_{idx₂}` of earlier lines.
  | lincomb (a : R) (idx₁ : Nat) (b : R) (idx₂ : Nat)
  -- Multiply an earlier line by variable `X v`.
  | mulVar (idx : Nat) (v : Fin n)

/-- Evaluate one `PCStep` given `axioms` and the prefix `prev` of previously derived lines. -/
noncomputable def pcEvalStep {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (prev : List (MvPolynomial (Fin n) R)) :
    PCStep R n → MvPolynomial (Fin n) R
  | .axiomStep j => axioms.getD j 0
  | .boolStep i => MvPolynomial.X i ^ 2 - MvPolynomial.X i
  | .lincomb a idx₁ b idx₂ => a • prev.getD idx₁ 0 + b • prev.getD idx₂ 0
  | .mulVar idx v => MvPolynomial.X v * prev.getD idx 0

/-- Accumulate the list of derived polynomials for a sequence of `PCStep`s. -/
noncomputable def pcLinesAux {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R)) :
    List (PCStep R n) → List (MvPolynomial (Fin n) R)
  | [] => acc
  | s :: ss => pcLinesAux axioms (acc ++ [pcEvalStep axioms acc s]) ss

/-- The list of polynomials derived at each step of a `PC` derivation `steps` from `axioms`. -/
noncomputable def pcLines {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (steps : List (PCStep R n)) :
    List (MvPolynomial (Fin n) R) :=
  pcLinesAux axioms [] steps

/-- A Polynomial Calculus (`PC`) refutation of a list of polynomial axioms `axioms` over `R`. -/
structure PCProof (R : Type) [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) where
  steps : List (PCStep R n)
  last_one : (pcLines axioms steps).getLast? = some 1

/-- Monomial size of a `PCProof`: sum of `polySize` across all lines, plus `1`. -/
noncomputable def PCProof.size {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PCProof R axioms) : Nat :=
  ((pcLines axioms π.steps).map polySize).sum + 1

/-- Degree of a `PCProof`: maximum `polyDeg` across all derived lines. -/
noncomputable def PCProof.deg {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PCProof R axioms) : Nat :=
  ((pcLines axioms π.steps).map polyDeg).foldl max 0

/-- Block-degree of a `PCProof` with respect to partition `blockOf`. -/
noncomputable def PCProof.bdeg {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) {axioms : List (MvPolynomial (Fin n) R)}
    (π : PCProof R axioms) : Nat :=
  ((pcLines axioms π.steps).map (polyBdeg blockOf)).foldl max 0

/-- Every `PCProof` has size at least `1`. -/
theorem PCProof.one_le_size {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PCProof R axioms) : 1 ≤ π.size := by
  dsimp only [PCProof.size]
  omega

/-- Auxiliary invariance lemma for `pcLinesAux`: any assignment annihilating `axioms`, Boolean
axioms, and all lines in `acc` annihilates every line produced by `pcLinesAux axioms acc steps`. -/
theorem pcLinesAux_sound {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (x : Fin n → R)
    (hax : ∀ f ∈ axioms, MvPolynomial.eval x f = 0)
    (hbool : ∀ i : Fin n, x i ^ 2 - x i = 0) :
    ∀ (steps : List (PCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
      (∀ p ∈ acc, MvPolynomial.eval x p = 0) →
      ∀ p ∈ pcLinesAux axioms acc steps, MvPolynomial.eval x p = 0 := by
  intro steps
  induction steps with
  | nil =>
      intro acc hacc p hp
      exact hacc p hp
  | cons s ss ih =>
      intro acc hacc p hp
      apply ih (acc ++ [pcEvalStep axioms acc s]) _ p hp
      intro q hq
      rcases List.mem_append.mp hq with hq_acc | hq_last
      · exact hacc q hq_acc
      · rw [List.mem_singleton] at hq_last
        subst hq_last
        cases s with
        | axiomStep j =>
            dsimp only [pcEvalStep]
            by_cases hj : j < axioms.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
              exact hax _ (List.getElem_mem hj)
            · have hge : axioms.length ≤ j := Nat.le_of_not_lt hj
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none, map_zero]
        | boolStep i =>
            simpa [pcEvalStep] using hbool i
        | lincomb a idx₁ b idx₂ =>
            dsimp only [pcEvalStep]
            have heval_getD : ∀ idx, MvPolynomial.eval x (acc.getD idx 0) = 0 := by
              intro idx
              by_cases hidx : idx < acc.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
                exact hacc _ (List.getElem_mem hidx)
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx),
                  Option.getD_none, map_zero]
            simp only [map_add, Algebra.smul_def, map_mul, heval_getD, mul_zero, add_zero]
        | mulVar idx v =>
            dsimp only [pcEvalStep]
            have heval_getD : MvPolynomial.eval x (acc.getD idx 0) = 0 := by
              by_cases hidx : idx < acc.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
                exact hacc _ (List.getElem_mem hidx)
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx),
                  Option.getD_none, map_zero]
            rw [map_mul, heval_getD, mul_zero]

/-- Unconditional soundness of `PCProof` over any nontrivial commutative ring `R`. -/
theorem pc_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PCProof R axioms)
    (x : Fin n → R) (hax : ∀ f ∈ axioms, MvPolynomial.eval x f = 0)
    (hbool : ∀ i : Fin n, x i ^ 2 - x i = 0) : False := by
  have hmem : (1 : MvPolynomial (Fin n) R) ∈ pcLines axioms π.steps :=
    List.mem_of_getLast? π.last_one
  have hev := pcLinesAux_sound axioms x hax hbool π.steps [] (by intro p hp; cases hp) 1 hmem
  rw [map_one] at hev
  exact one_ne_zero hev

/-- Unconditional CNF soundness of `PCProof` applied to `cnf.map (clausePoly R)`. -/
theorem pc_cnf_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat} {cnf : CNF n}
    (π : PCProof R (cnf.map (clausePoly R))) : cnf.Unsatisfiable := by
  intro α
  by_contra hne
  have hsat : cnf.eval α = true := Bool.eq_true_of_not_eq_false hne
  apply pc_sound π (boolAssign R α)
  · intro f hf
    rcases List.mem_map.mp hf with ⟨c, hc, rfl⟩
    have hc_ev : c.eval α = true := by
      simp only [CNF.eval, List.all_eq_true] at hsat
      exact hsat c hc
    rw [eval_clausePoly, hc_ev]
    simp
  · intro i
    dsimp only [boolAssign]
    cases α i <;> simp

/-- Completeness of `AlgNSRefutation` for any unsatisfiable CNF over any commutative ring `R`,
using the Boolean indicator partition of unity (`∑ α, boolIndicatorPoly R α = 1`). -/
theorem algNS_cnf_complete {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (hu : cnf.Unsatisfiable) :
    Nonempty (AlgNSRefutation R (cnf.map (clausePoly R))) := by
  have hpick : ∀ α : Fin n → Bool,
      ∃ j : Fin cnf.length, cnf[j.val].eval α = false := by
    intro α
    have hev : cnf.eval α = false := hu α
    have hnot : ¬ (cnf.all fun c => c.eval α) = true := by
      simpa only [CNF.eval] using Bool.eq_false_iff.mp hev
    rw [List.all_eq_true] at hnot
    push Not at hnot
    rcases hnot with ⟨c, hc_mem, hc_ne⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc_mem
    exact ⟨⟨j, hj⟩, Bool.eq_false_iff.mpr hc_ne⟩
  choose jOf hjOf using hpick
  have hterm : ∀ α : Fin n → Bool,
      ∃ (p : MvPolynomial (Fin n) R) (q : Fin n → MvPolynomial (Fin n) R),
        boolIndicatorPoly R α =
          p * clausePoly R cnf[(jOf α).val] +
            ∑ i : Fin n, q i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) :=
    fun α => boolIndicatorPoly_eq_mul_clausePoly α cnf[(jOf α).val] (hjOf α)
  choose pOf qOf hpq using hterm
  let axList : List (MvPolynomial (Fin n) R) :=
    (List.finRange cnf.length).map fun j =>
      ∑ α : Fin n → Bool, if jOf α = j then pOf α else 0
  let axCnf := cnf.map (clausePoly R)
  have haxLen : axList.length = axCnf.length := by
    simp [axList, axCnf]
  let boolPolys : Fin n → MvPolynomial (Fin n) R := fun i => ∑ α : Fin n → Bool, qOf α i
  refine ⟨⟨axList, haxLen, boolPolys, ?_⟩⟩
  have hsum1 :
      (∑ j : Fin axCnf.length,
        (axList[j.val]'(by rw [haxLen]; exact j.isLt)) * axCnf[j.val]) =
      ∑ α : Fin n → Bool, pOf α * clausePoly R cnf[(jOf α).val] := by
    let equivLen : Fin axCnf.length ≃ Fin cnf.length :=
      (Fin.castOrderIso (List.length_map (clausePoly R))).toEquiv
    have hrewrite :
        (∑ j : Fin axCnf.length,
          (axList[j.val]'(by rw [haxLen]; exact j.isLt)) * axCnf[j.val]) =
        ∑ j : Fin cnf.length,
          (∑ α : Fin n → Bool, (if jOf α = j then pOf α else 0) * clausePoly R cnf[j.val]) := by
      refine Fintype.sum_equiv equivLen _ _ ?_
      intro j
      have hc_eq : axCnf[j.val] = clausePoly R cnf[(equivLen j).val] := by
        dsimp only [axCnf]
        rw [List.getElem_map]
        rfl
      have hax_eq : axList[j.val]'(by rw [haxLen]; exact j.isLt) =
          ∑ α : Fin n → Bool, if jOf α = equivLen j then pOf α else 0 := by
        dsimp only [axList]
        rw [List.getElem_map, List.getElem_finRange]
        rfl
      rw [hc_eq, hax_eq, Finset.sum_mul]
    rw [hrewrite, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum2 :
      (∑ i : Fin n, boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) =
      ∑ α : Fin n → Bool, ∑ i : Fin n, qOf α i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
    simp only [boolPolys, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  calc
    (∑ α : Fin n → Bool,
        (pOf α * clausePoly R cnf[(jOf α).val] +
          ∑ i : Fin n, qOf α i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i))) =
      ∑ α : Fin n → Bool, boolIndicatorPoly R α := by
        apply Finset.sum_congr rfl
        intro α _
        exact (hpq α).symm
    _ = 1 := sum_boolIndicatorPoly_eq_one R n

section TwinPCR

/-- Variable index encoding for Polynomial Calculus with Resolution (`PCR`): each Boolean variable
`v : Fin n` has positive variable `pcrVar v true = 2 * v` (`x_v`) and complementary twin variable
`pcrVar v false = 2 * v + 1` (`x̄_v`) inside `Fin (2 * n)`. -/
def pcrVar {n : Nat} (v : Fin n) (b : Bool) : Fin (2 * n) :=
  ⟨2 * v.val + if b then 0 else 1, by
    cases b
    · change 2 * v.val + 1 < 2 * n; omega
    · change 2 * v.val + 0 < 2 * n; omega⟩

/-- Projection recovering the original variable `Fin n` from a `PCR` variable `Fin (2 * n)`. -/
def pcrUnvar {n : Nat} (idx : Fin (2 * n)) : Fin n :=
  ⟨idx.val / 2, by omega⟩

/-- Polarity bit of a `PCR` variable index: `true` for positive `x_v`, `false` for twin `x̄_v`. -/
def pcrPol {n : Nat} (idx : Fin (2 * n)) : Bool :=
  idx.val % 2 == 0

/-- `pcrUnvar (pcrVar v b) = v`. -/
@[simp] theorem pcrUnvar_pcrVar {n : Nat} (v : Fin n) (b : Bool) :
    pcrUnvar (pcrVar v b) = v := by
  dsimp only [pcrUnvar, pcrVar]
  apply Fin.ext
  cases b
  · change (2 * v.val + 1) / 2 = v.val; omega
  · change (2 * v.val + 0) / 2 = v.val; omega

/-- `pcrPol (pcrVar v b) = b`. -/
@[simp] theorem pcrPol_pcrVar {n : Nat} (v : Fin n) (b : Bool) :
    pcrPol (pcrVar v b) = b := by
  dsimp only [pcrPol, pcrVar]
  cases b <;> simp [Nat.add_mod]

/-- Reconstruction `pcrVar (pcrUnvar idx) (pcrPol idx) = idx`. -/
@[simp] theorem pcrVar_pcrUnvar_pcrPol {n : Nat} (idx : Fin (2 * n)) :
    pcrVar (pcrUnvar idx) (pcrPol idx) = idx := by
  dsimp only [pcrVar, pcrUnvar, pcrPol]
  apply Fin.ext
  by_cases h : idx.val % 2 = 0 <;> simp [h] <;> omega

/-- `PCR` single-monomial clause encoding: literal `⟨v, sign⟩` maps to `X (pcrVar v (!sign))`, so
every clause compiles to a single monomial over `Fin (2 * n)`. -/
noncomputable def pcrClausePoly (R : Type) [CommRing R] {n : Nat} (c : Clause n) :
    MvPolynomial (Fin (2 * n)) R :=
  (c.map fun l => MvPolynomial.X (pcrVar l.var (!l.sign))).prod

/-- Twin complementary axiom `x_v + x̄_v - 1` for variable `v : Fin n` in `PCR`. -/
noncomputable def twinBoolAx (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    MvPolynomial (Fin (2 * n)) R :=
  MvPolynomial.X (pcrVar v true) + MvPolynomial.X (pcrVar v false) - 1

/-- Full axiom list of a `CNF n` in `PCR`: single-monomial clause axioms followed by `n` twin
complementary axioms `x_v + x̄_v - 1`. -/
noncomputable def pcrAxioms (R : Type) [CommRing R] {n : Nat} (cnf : CNF n) :
    List (MvPolynomial (Fin (2 * n)) R) :=
  cnf.map (pcrClausePoly R) ++ (List.finRange n).map (twinBoolAx R)

/-- `PCRProof R cnf` is a `PCProof R` over twin variables `Fin (2 * n)` and axioms
`pcrAxioms R cnf`. -/
abbrev PCRProof (R : Type) [CommRing R] {n : Nat} (cnf : CNF n) : Type :=
  PCProof R (pcrAxioms R cnf)

/-- `PCR` block-degree of a `PCRProof` with respect to an original-variable partition `blockOf`
measures touched original blocks via `blockOf ∘ pcrUnvar`. -/
noncomputable def PCRProof.bdeg {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) {cnf : CNF n} (π : PCRProof R cnf) : Nat :=
  PCProof.bdeg (blockOf ∘ pcrUnvar) π

/-- Boolean assignment embedding into twin variables `Fin (2 * n)`: `x_v ↦ α v`, `x̄_v ↦ !α v`. -/
def pcrBoolAssign (R : Type) [CommRing R] {n : Nat} (α : Fin n → Bool) : Fin (2 * n) → R :=
  fun idx => if (if pcrPol idx then α (pcrUnvar idx) else !(α (pcrUnvar idx))) then 1 else 0

/-- Evaluation of `pcrClausePoly R c` at `pcrBoolAssign R α` vanishes iff `c.eval α = true`. -/
theorem eval_pcrClausePoly {R : Type} [CommRing R] {n : Nat} (c : Clause n) (α : Fin n → Bool) :
    MvPolynomial.eval (pcrBoolAssign R α) (pcrClausePoly R c) = if c.eval α then 0 else 1 := by
  dsimp only [pcrClausePoly]
  induction c with
  | nil => simp [Clause.eval]
  | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, MvPolynomial.eval_X, ih, Clause.eval,
        List.any_cons, pcrBoolAssign, pcrPol_pcrVar, pcrUnvar_pcrVar]
      by_cases hs : l.sign = true <;> by_cases ha : α l.var = true <;>
        by_cases hls : (ls.any fun x => x.eval α) = true <;>
        simp [Lit.eval, hs, ha]

/-- Unconditional CNF soundness of `PCRProof` over any nontrivial commutative ring `R`. -/
theorem pcr_cnf_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat} {cnf : CNF n}
    (π : PCRProof R cnf) : cnf.Unsatisfiable := by
  intro α
  by_contra hne
  have hsat : cnf.eval α = true := Bool.eq_true_of_not_eq_false hne
  apply pc_sound π (pcrBoolAssign R α)
  · intro f hf
    rcases List.mem_append.mp hf with hf_c | hf_t
    · rcases List.mem_map.mp hf_c with ⟨c, hc, rfl⟩
      have hc_ev : c.eval α = true := by
        simp only [CNF.eval, List.all_eq_true] at hsat
        exact hsat c hc
      rw [eval_pcrClausePoly, hc_ev]
      simp
    · rcases List.mem_map.mp hf_t with ⟨v, _, rfl⟩
      simp only [twinBoolAx, map_sub, map_add, MvPolynomial.eval_X, map_one, pcrBoolAssign,
        pcrPol_pcrVar, pcrUnvar_pcrVar]
      cases α v <;> simp
  · intro idx
    dsimp only [pcrBoolAssign]
    cases (if pcrPol idx then α (pcrUnvar idx) else !(α (pcrUnvar idx))) <;> simp

/-- Twin-elimination algebra homomorphism `Fin (2 * n) → MvPolynomial (Fin n) R` sending
`x_v ↦ X v` and `x̄_v ↦ 1 - X v`. -/
noncomputable def pcrToPcHom (R : Type) [CommRing R] (n : Nat) :
    MvPolynomial (Fin (2 * n)) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval fun idx =>
    if pcrPol idx then MvPolynomial.X (pcrUnvar idx) else 1 - MvPolynomial.X (pcrUnvar idx)

/-- On positive variables, `pcrToPcHom` maps `X (pcrVar v true)` to `X v`. -/
@[simp] theorem pcrToPcHom_var_true (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    pcrToPcHom R n (MvPolynomial.X (pcrVar v true)) = MvPolynomial.X v := by
  simp [pcrToPcHom]

/-- On complementary twin variables, `pcrToPcHom` maps `X (pcrVar v false)` to `1 - X v`. -/
@[simp] theorem pcrToPcHom_var_false (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    pcrToPcHom R n (MvPolynomial.X (pcrVar v false)) = 1 - MvPolynomial.X v := by
  simp [pcrToPcHom]

/-- Under twin elimination `pcrToPcHom`, every `pcrClausePoly R c` equals `clausePoly R c`. -/
theorem pcrToPcHom_pcrClausePoly (R : Type) [CommRing R] {n : Nat} (c : Clause n) :
    pcrToPcHom R n (pcrClausePoly R c) = clausePoly R c := by
  dsimp only [pcrClausePoly, clausePoly]
  rw [map_list_prod]
  congr 1
  simp only [List.map_map]
  apply List.map_congr_left
  intro l _
  dsimp only [Function.comp_def, litPoly]
  cases l.sign <;> simp

/-- Under twin elimination, every twin complementary axiom `x_v + x̄_v - 1` maps to `0`. -/
@[simp] theorem pcrToPcHom_twinBoolAx (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    pcrToPcHom R n (twinBoolAx R v) = 0 := by
  simp only [twinBoolAx, map_sub, map_add, map_one, pcrToPcHom_var_true, pcrToPcHom_var_false]
  ring

/-- Twin elimination preserves total degree (`polyDeg (pcrToPcHom R n p) ≤ polyDeg p`). -/
theorem polyDeg_pcrToPcHom_le (R : Type) [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin (2 * n)) R) :
    polyDeg (pcrToPcHom R n p) ≤ polyDeg p := by
  let r : Fin (2 * n) → MvPolynomial (Fin n) R := fun idx =>
    if pcrPol idx then MvPolynomial.X (pcrUnvar idx) else 1 - MvPolynomial.X (pcrUnvar idx)
  have heq : pcrToPcHom R n = MvPolynomial.bind₁ r := by
    apply MvPolynomial.algHom_ext
    intro idx
    simp [pcrToPcHom, r]
  rw [heq]
  refine le_trans (polyDeg_bind₁_le r p) ?_
  have hsup : (Finset.univ.sup fun idx : Fin (2 * n) => polyDeg (r idx)) ≤ 1 := by
    apply Finset.sup_le
    intro idx _
    dsimp only [r]
    split_ifs
    · exact polyDeg_X_le _
    · dsimp only [polyDeg]
      rw [sub_eq_add_neg]
      refine le_trans (MvPolynomial.totalDegree_add 1 _) ?_
      have hneg : polyDeg (-MvPolynomial.X (pcrUnvar idx) : MvPolynomial (Fin n) R) ≤ 1 := by
        rw [polyDeg_neg]
        exact polyDeg_X_le _
      have h1 : (1 : MvPolynomial (Fin n) R).totalDegree = 0 := MvPolynomial.totalDegree_one
      dsimp only [polyDeg] at hneg
      omega
  calc polyDeg p * (Finset.univ.sup fun idx => polyDeg (r idx)) ≤ polyDeg p * 1 :=
        Nat.mul_le_mul_left _ hsup
    _ = polyDeg p := Nat.mul_one _

-- Helper: every monomial `ν` in `pcrToPcHom R n p` has its block set contained in some monomial
-- `μ` of `p`.
private theorem pcrToPcHom_support_blocks {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (p : MvPolynomial (Fin (2 * n)) R)
    {ν : Fin n →₀ Nat} (hν : ν ∈ (pcrToPcHom R n p).support) :
    ∃ μ ∈ p.support, ν.support.image blockOf ⊆ μ.support.image (blockOf ∘ pcrUnvar) := by
  nth_rw 1 [MvPolynomial.as_sum p] at hν
  rw [map_sum] at hν
  have hmem : ∃ μ ∈ p.support,
      ν ∈ (pcrToPcHom R n (MvPolynomial.monomial μ (p.coeff μ))).support := by
    by_contra hno
    push Not at hno
    have hcoeff0 : (∑ μ ∈ p.support, pcrToPcHom R n (MvPolynomial.monomial μ (p.coeff μ))).coeff ν = 0 := by
      rw [MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero
      intro μ hμ
      by_contra hnz
      exact hno μ hμ (MvPolynomial.mem_support_iff.mpr hnz)
    exact MvPolynomial.mem_support_iff.mp hν hcoeff0
  rcases hmem with ⟨μ, hμ, hνμ⟩
  refine ⟨μ, hμ, ?_⟩
  have hmon : pcrToPcHom R n (MvPolynomial.monomial μ (p.coeff μ)) =
      MvPolynomial.C (p.coeff μ) *
        ∏ idx ∈ μ.support, (if pcrPol idx then MvPolynomial.X (pcrUnvar idx)
          else 1 - MvPolynomial.X (pcrUnvar idx)) ^ μ idx := by
    rw [MvPolynomial.monomial_eq, map_mul]
    congr 1
    · simp [pcrToPcHom]
    · rw [Finsupp.prod, map_prod]
      simp [pcrToPcHom]
  rw [hmon] at hνμ
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hνμ) with ⟨m0, hm0, m1, hm1, hm_eq⟩
  intro b hb
  rw [← hm_eq] at hb
  rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
  rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv0 | hv1
  · exfalso
    have h0 : m0 = 0 := mem_support_C_eq_zero hm0
    subst h0
    simp at hv0
  · have hprod_supp : ∀ (s : Finset (Fin (2 * n))) (m : Fin n →₀ Nat),
        m ∈ (∏ idx ∈ s, (if pcrPol idx then MvPolynomial.X (pcrUnvar idx)
          else (1 : MvPolynomial (Fin n) R) - MvPolynomial.X (pcrUnvar idx)) ^ μ idx).support →
        m.support.image blockOf ⊆ s.image (blockOf ∘ pcrUnvar) := by
      intro s
      induction s using Finset.induction with
      | empty =>
          intro m hm b hb
          have hm0 : m = 0 := mem_support_one_eq_zero (by simpa using hm)
          subst hm0
          simp at hb
      | @insert idx t hi ih =>
          intro m hm b hb
          rw [Finset.prod_insert hi] at hm
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨ma, hma, mb, hmb, hmeq⟩
          subst hmeq
          rcases Finset.mem_image.mp hb with ⟨w, hw, rfl⟩
          rcases Finset.mem_union.mp (Finsupp.support_add hw) with hwa | hwb
          · have hpow_supp : ∀ (k : Nat) (mk : Fin n →₀ Nat),
                mk ∈ ((if pcrPol idx then MvPolynomial.X (pcrUnvar idx)
                  else (1 : MvPolynomial (Fin n) R) - MvPolynomial.X (pcrUnvar idx)) ^ k).support →
                ∀ u ∈ mk.support, u = pcrUnvar idx := by
              intro k
              induction k with
              | zero =>
                  intro mk hmk u hu
                  have h0 : mk = 0 := mem_support_one_eq_zero (by simpa using hmk)
                  subst h0
                  simp at hu
              | succ k ihk =>
                  intro mk hmk u hu
                  rw [pow_succ] at hmk
                  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmk) with
                    ⟨mL, hmL, mR, hmR, hmk_eq⟩
                  subst hmk_eq
                  rcases Finset.mem_union.mp (Finsupp.support_add hu) with huL | huR
                  · exact ihk mL hmL u huL
                  · split_ifs at hmR
                    · have hs := mem_support_X_eq_single hmR
                      subst hs
                      exact Finset.mem_singleton.mp (Finsupp.support_single_subset huR)
                    · rw [sub_eq_add_neg] at hmR
                      rcases Finset.mem_union.mp (MvPolynomial.support_add hmR) with h1 | hX
                      · have h0 := mem_support_one_eq_zero h1
                        subst h0
                        simp at huR
                      · have hs_neg : (-MvPolynomial.X (pcrUnvar idx) : MvPolynomial (Fin n) R).support =
                            (MvPolynomial.X (pcrUnvar idx) : MvPolynomial (Fin n) R).support := by
                          ext z; simp [MvPolynomial.mem_support_iff]
                        rw [hs_neg] at hX
                        have hs := mem_support_X_eq_single hX
                        subst hs
                        exact Finset.mem_singleton.mp (Finsupp.support_single_subset huR)
            have hw_eq := hpow_supp (μ idx) ma hma w hwa
            rw [hw_eq]
            exact Finset.mem_image_of_mem (blockOf ∘ pcrUnvar) (Finset.mem_insert_self idx t)
          · have hrec := ih mb hmb (Finset.mem_image_of_mem blockOf hwb)
            exact Finset.mem_of_subset (Finset.image_subset_image (Finset.subset_insert idx t)) hrec
    exact hprod_supp μ.support m1 hm1 (Finset.mem_image_of_mem blockOf hv1)

/-- Twin elimination preserves block-degree (`polyBdeg blockOf (pcrToPcHom R n p) ≤
polyBdeg (blockOf ∘ pcrUnvar) p`). -/
theorem polyBdeg_pcrToPcHom_le (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (p : MvPolynomial (Fin (2 * n)) R) :
    polyBdeg blockOf (pcrToPcHom R n p) ≤ polyBdeg (blockOf ∘ pcrUnvar) p := by
  dsimp only [polyBdeg]
  apply Finset.sup_le
  intro ν hν
  obtain ⟨μ, hμ, hsub⟩ := pcrToPcHom_support_blocks blockOf p hν
  exact le_trans (Finset.card_le_card hsub) (Finset.le_sup (f := monoBdeg (blockOf ∘ pcrUnvar)) hμ)

-- Helper: `X u * pcrToPcHom R n p` does not exceed `polyDeg (X idx * p)` or `polyBdeg (X idx * p)`.
private theorem mul_X_pcrToPcHom_deg_bdeg {R : Type} [CommRing R] [Nontrivial R] {n B : Nat}
    (blockOf : Fin n → Fin B) (idx : Fin (2 * n)) (p : MvPolynomial (Fin (2 * n)) R) :
    polyDeg (MvPolynomial.X (pcrUnvar idx) * pcrToPcHom R n p) ≤ polyDeg (MvPolynomial.X idx * p) ∧
    polyBdeg blockOf (MvPolynomial.X (pcrUnvar idx) * pcrToPcHom R n p) ≤
      polyBdeg (blockOf ∘ pcrUnvar) (MvPolynomial.X idx * p) := by
  have hmem_mul : ∀ {m : Nat} (w : Fin m) (q : MvPolynomial (Fin m) R) (μ : Fin m →₀ Nat),
      μ ∈ q.support → μ + Finsupp.single w 1 ∈ (MvPolynomial.X w * q).support := by
    intro m w q μ hμ
    rw [MvPolynomial.mem_support_iff, mul_comm, MvPolynomial.coeff_mul_X]
    exact MvPolynomial.mem_support_iff.mp hμ
  constructor
  · by_cases hφ0 : pcrToPcHom R n p = 0
    · rw [hφ0, mul_zero]; simp [polyDeg]
    · have hp0 : p ≠ 0 := fun hp => hφ0 (by rw [hp, map_zero])
      have hp_ne : p.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        exact hp0 (MvPolynomial.support_eq_empty.mp he)
      obtain ⟨mStar, hmStar, hmdeg⟩ := Finset.exists_mem_eq_sup p.support hp_ne
        (fun s : Fin (2 * n) →₀ Nat => s.sum fun _ e => e)
      have hdeg_p : polyDeg p + 1 ≤ polyDeg (MvPolynomial.X idx * p) := by
        dsimp only [polyDeg, MvPolynomial.totalDegree]
        rw [hmdeg]
        have hsum : (mStar + Finsupp.single idx 1).sum (fun _ e => e) =
            (mStar.sum fun _ e => e) + 1 := by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl]
        rw [← hsum]
        exact Finset.le_sup (f := fun s : Fin (2 * n) →₀ Nat => s.sum fun _ e => e)
          (hmem_mul idx p mStar hmStar)
      have hmul_le : polyDeg (MvPolynomial.X (pcrUnvar idx) * pcrToPcHom R n p) ≤
          polyDeg (pcrToPcHom R n p) + 1 := by
        dsimp only [polyDeg]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have hx := polyDeg_X_le (R := R) (pcrUnvar idx)
        dsimp only [polyDeg] at hx
        omega
      exact le_trans hmul_le (le_trans (Nat.add_le_add_right (polyDeg_pcrToPcHom_le R p) 1) hdeg_p)
  · dsimp only [polyBdeg]
    apply Finset.sup_le
    intro ν hν
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν) with ⟨mX, hmX, mφ, hmφ, hm_eq⟩
    have hmXs := mem_support_X_eq_single hmX
    subst hmXs
    rw [← hm_eq]
    obtain ⟨μ, hμ, hsub⟩ := pcrToPcHom_support_blocks blockOf p hmφ
    have hμ' := hmem_mul idx p μ hμ
    have hsub' : (Finsupp.single (pcrUnvar idx) 1 + mφ).support.image blockOf ⊆
        (μ + Finsupp.single idx 1).support.image (blockOf ∘ pcrUnvar) := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨w, hw, rfl⟩
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with hwX | hwφ
      · have hw_eq : w = pcrUnvar idx := Finset.mem_singleton.mp (Finsupp.support_single_subset hwX)
        subst hw_eq
        apply Finset.mem_image_of_mem (blockOf ∘ pcrUnvar)
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      · have hmem1 : blockOf w ∈ μ.support.image (blockOf ∘ pcrUnvar) :=
          hsub (Finset.mem_image_of_mem blockOf hwφ)
        rcases Finset.mem_image.mp hmem1 with ⟨z, hz, hbz⟩
        rw [← hbz]
        apply Finset.mem_image_of_mem (blockOf ∘ pcrUnvar)
        rw [Finsupp.mem_support_iff] at hz ⊢
        rw [Finsupp.add_apply]
        omega
    exact le_trans (Finset.card_le_card hsub') (Finset.le_sup (f := monoBdeg (blockOf ∘ pcrUnvar)) hμ')

-- Helper: foldl max bounds.
private theorem list_foldl_max_ge (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl a
  | cons x rest ih => exact le_trans (le_max_left a x) (ih (max a x))

private theorem list_foldl_max_mem {xs : List Nat} {x a : Nat} (hx : x ∈ xs) : x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => cases hx
  | cons y rest ih =>
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact le_trans (le_max_right a x) (list_foldl_max_ge rest (max a x))
      · exact ih hrest

private theorem list_foldl_max_all_le (xs : List Nat) {M a : Nat} (ha : a ≤ M)
    (h : ∀ x ∈ xs, x ≤ M) : xs.foldl max a ≤ M := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x rest ih =>
      exact ih (max_le ha (h x List.mem_cons_self)) (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem list_getLast?_getElem {α : Type} (xs : List α) (hne : xs ≠ []) (v : α)
    (hl : xs.getLast? = some v) :
    xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) = v := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
      cases xs with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hl
          simp [hl]
      | cons y ys =>
          have hne' : (y :: ys) ≠ [] := List.cons_ne_nil _ _
          have hl' : (y :: ys).getLast? = some v := by
            simpa [List.getLast?] using hl
          have hrec := ih hne' hl'
          simpa using hrec

/-- Concatenation law for `pcLinesAux`. -/
theorem pcLinesAux_append {R : Type} [CommRing R] {m : Nat}
    (axioms acc : List (MvPolynomial (Fin m) R)) (s₁ s₂ : List (PCStep R m)) :
    pcLinesAux axioms acc (s₁ ++ s₂) = pcLinesAux axioms (pcLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons a as ih => exact ih _

/-- Every polynomial in `acc` remains in `pcLinesAux axioms acc s`. -/
theorem pcLinesAux_prefix_mem {R : Type} [CommRing R] {m : Nat}
    (axioms acc : List (MvPolynomial (Fin m) R)) (s : List (PCStep R m)) :
    ∀ q ∈ acc, q ∈ pcLinesAux axioms acc s := by
  induction s generalizing acc with
  | nil => intro q hq; exact hq
  | cons a as ih =>
      intro q hq
      exact ih _ q (List.mem_append_left _ hq)

/-- `pcLinesAux` never shrinks the accumulated line list. -/
theorem pcLinesAux_length_ge {R : Type} [CommRing R] {m : Nat}
    (axioms acc : List (MvPolynomial (Fin m) R)) (steps : List (PCStep R m)) :
    acc.length ≤ (pcLinesAux axioms acc steps).length := by
  induction steps generalizing acc with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
      dsimp only [pcLinesAux]
      have h1 : acc.length ≤ (acc ++ [pcEvalStep axioms acc a]).length := by simp
      exact le_trans h1 (ih _)

/-- Appending `steps` preserves all earlier entries of `acc` at indices `j < acc.length`. -/
theorem pcLinesAux_getD_lt {R : Type} [CommRing R] {m : Nat}
    (axioms acc : List (MvPolynomial (Fin m) R)) (steps : List (PCStep R m))
    (j : Nat) (hj : j < acc.length) :
    (pcLinesAux axioms acc steps).getD j 0 = acc.getD j 0 := by
  induction steps generalizing acc with
  | nil => rfl
  | cons a as ih =>
      dsimp only [pcLinesAux]
      have hj' : j < (acc ++ [pcEvalStep axioms acc a]).length := by simp; omega
      rw [ih (acc ++ [pcEvalStep axioms acc a]) hj', List.getD_eq_getElem?_getD,
        List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]

/-- Exact line-count identity `(pcLinesAux axioms l steps).length = l.length + steps.length`. -/
theorem pcLinesAux_length_eq {R : Type} [CommRing R] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) R)) :
    ∀ (l : List (MvPolynomial (Fin m) R)) (steps : List (PCStep R m)),
      (pcLinesAux axioms l steps).length = l.length + steps.length := by
  intro l steps
  induction steps generalizing l with
  | nil => simp [pcLinesAux]
  | cons st rest ih =>
      simp only [pcLinesAux, List.length_cons]
      rw [ih, List.length_append, List.length_singleton]
      omega

/-- Any `PCRProof R cnf` can be translated to a `PCProof R (cnf.map (clausePoly R))` of at most
the same degree and block-degree (over any nontrivial commutative ring `R`). -/
theorem pcr_to_pc {R : Type} [CommRing R] [Nontrivial R] {n B : Nat} (blockOf : Fin n → Fin B)
    {cnf : CNF n} (π : PCRProof R cnf) :
    ∃ π' : PCProof R (cnf.map (clausePoly R)),
      π'.deg ≤ π.deg ∧ π'.bdeg blockOf ≤ π.bdeg blockOf := by
  let axioms := cnf.map (clausePoly R)
  have hstep_sim :
      ∀ (steps : List (PCStep R (2 * n)))
        (pcrAcc : List (MvPolynomial (Fin (2 * n)) R))
        (pcAcc : List (MvPolynomial (Fin n) R))
        (idxMap : List Nat)
        (hlen : idxMap.length = pcrAcc.length),
        (∀ idx, idx < pcrAcc.length → idxMap.getD idx 0 < pcAcc.length) →
        (∀ idx, idx < pcrAcc.length →
          pcAcc.getD (idxMap.getD idx 0) 0 = pcrToPcHom R n (pcrAcc.getD idx 0)) →
        (∀ hpne : pcrAcc ≠ [], pcAcc ≠ [] ∧
          pcAcc.getLast? = some (pcrToPcHom R n (pcrAcc.getLast hpne))) →
        ∃ pcOut : List (PCStep R n),
          let fullPCR := pcLinesAux (pcrAxioms R cnf) pcrAcc steps
          let added := pcLinesAux axioms pcAcc pcOut
          (∀ q ∈ added, q ∈ pcAcc ∨
            (polyDeg q ≤ (fullPCR.map polyDeg).foldl max 0 ∧
             polyBdeg blockOf q ≤ (fullPCR.map (polyBdeg (blockOf ∘ pcrUnvar))).foldl max 0)) ∧
          (∀ hpne : fullPCR ≠ [], added ≠ [] ∧
            added.getLast? = some (pcrToPcHom R n (fullPCR.getLast hpne))) := by
    intro steps
    induction steps with
    | nil =>
        intro pcrAcc pcAcc idxMap _ _ _ hlast
        refine ⟨[], ?_, hlast⟩
        intro q hq
        exact Or.inl hq
    | @cons s rest ih =>
        intro pcrAcc pcAcc idxMap hlen hmapLt hmapVal _
        let p_new := pcEvalStep (pcrAxioms R cnf) pcrAcc s
        let pcrAcc' := pcrAcc ++ [p_new]
        have hp_new_mem : p_new ∈ pcLinesAux (pcrAxioms R cnf) pcrAcc (s :: rest) :=
          pcLinesAux_prefix_mem (pcrAxioms R cnf) pcrAcc' rest p_new (by simp [pcrAcc'])
        have hp_deg : polyDeg p_new ≤
            ((pcLinesAux (pcrAxioms R cnf) pcrAcc (s :: rest)).map polyDeg).foldl max 0 :=
          list_foldl_max_mem (List.mem_map_of_mem hp_new_mem)
        have hp_bdeg : polyBdeg (blockOf ∘ pcrUnvar) p_new ≤
            ((pcLinesAux (pcrAxioms R cnf) pcrAcc (s :: rest)).map
              (polyBdeg (blockOf ∘ pcrUnvar))).foldl max 0 :=
          list_foldl_max_mem (List.mem_map_of_mem hp_new_mem)
        have hhom_deg : polyDeg (pcrToPcHom R n p_new) ≤
            ((pcLinesAux (pcrAxioms R cnf) pcrAcc (s :: rest)).map polyDeg).foldl max 0 :=
          le_trans (polyDeg_pcrToPcHom_le R p_new) hp_deg
        have hhom_bdeg : polyBdeg blockOf (pcrToPcHom R n p_new) ≤
            ((pcLinesAux (pcrAxioms R cnf) pcrAcc (s :: rest)).map
              (polyBdeg (blockOf ∘ pcrUnvar))).foldl max 0 :=
          le_trans (polyBdeg_pcrToPcHom_le R blockOf p_new) hp_bdeg
        have mkStep : ∀ (stepChunk : List (PCStep R n)),
            (∀ q ∈ pcLinesAux axioms pcAcc stepChunk,
              q ∈ pcAcc ∨
              (polyDeg q ≤ ((pcLinesAux (pcrAxioms R cnf) pcrAcc (s :: rest)).map polyDeg).foldl max 0 ∧
               polyBdeg blockOf q ≤
                 ((pcLinesAux (pcrAxioms R cnf) pcrAcc (s :: rest)).map
                   (polyBdeg (blockOf ∘ pcrUnvar))).foldl max 0)) →
            (pcLinesAux axioms pcAcc stepChunk ≠ [] ∧
              (pcLinesAux axioms pcAcc stepChunk).getLast? = some (pcrToPcHom R n p_new)) →
            ∃ pcOut : List (PCStep R n),
              let fullPCR := pcLinesAux (pcrAxioms R cnf) pcrAcc (s :: rest)
              let added := pcLinesAux axioms pcAcc pcOut
              (∀ q ∈ added, q ∈ pcAcc ∨
                (polyDeg q ≤ (fullPCR.map polyDeg).foldl max 0 ∧
                 polyBdeg blockOf q ≤ (fullPCR.map (polyBdeg (blockOf ∘ pcrUnvar))).foldl max 0)) ∧
              (∀ hpne : fullPCR ≠ [], added ≠ [] ∧
                added.getLast? = some (pcrToPcHom R n (fullPCR.getLast hpne))) := by
          intro stepChunk hchunk_bd ⟨hchunk_ne, hchunk_last⟩
          let pcAcc' := pcLinesAux axioms pcAcc stepChunk
          let newIdx := pcAcc'.length - 1
          let idxMap' := idxMap ++ [newIdx]
          have hnewIdx_lt : newIdx < pcAcc'.length :=
            Nat.sub_lt (List.length_pos_of_ne_nil hchunk_ne) Nat.zero_lt_one
          have hnewIdx_val : pcAcc'.getD newIdx 0 = pcrToPcHom R n p_new := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnewIdx_lt, Option.getD_some]
            exact list_getLast?_getElem pcAcc' hchunk_ne _ hchunk_last
          have hidx' : idxMap'.length = pcrAcc'.length := by
            simp [idxMap', pcrAcc', hlen]
          have hmapLt' : ∀ idx, idx < pcrAcc'.length → idxMap'.getD idx 0 < pcAcc'.length := by
            intro idx hi
            by_cases hold : idx < pcrAcc.length
            · have hidx_eq : idxMap'.getD idx 0 = idxMap.getD idx 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hold),
                  ← List.getD_eq_getElem?_getD]
              rw [hidx_eq]
              exact lt_of_lt_of_le (hmapLt idx hold) (pcLinesAux_length_ge axioms pcAcc stepChunk)
            · have heq : idx = pcrAcc.length := by simp [pcrAcc'] at hi; omega
              subst heq
              have hidx_eq : idxMap'.getD pcrAcc.length 0 = newIdx := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hlen),
                  hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              rw [hidx_eq]
              exact hnewIdx_lt
          have hmapVal' : ∀ idx, idx < pcrAcc'.length →
              pcAcc'.getD (idxMap'.getD idx 0) 0 = pcrToPcHom R n (pcrAcc'.getD idx 0) := by
            intro idx hi
            by_cases hold : idx < pcrAcc.length
            · have hidx_eq : idxMap'.getD idx 0 = idxMap.getD idx 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hold),
                  ← List.getD_eq_getElem?_getD]
              have hpcr_eq : pcrAcc'.getD idx 0 = pcrAcc.getD idx 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hold,
                  ← List.getD_eq_getElem?_getD]
              rw [hidx_eq, hpcr_eq, pcLinesAux_getD_lt axioms pcAcc stepChunk _ (hmapLt idx hold)]
              exact hmapVal idx hold
            · have heq : idx = pcrAcc.length := by simp [pcrAcc'] at hi; omega
              subst heq
              have hidx_eq : idxMap'.getD pcrAcc.length 0 = newIdx := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hlen),
                  hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              have hpcr_eq : pcrAcc'.getD pcrAcc.length 0 = p_new := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              rw [hidx_eq, hpcr_eq]
              exact hnewIdx_val
          have hlast' : ∀ hpne : pcrAcc' ≠ [], pcAcc' ≠ [] ∧
              pcAcc'.getLast? = some (pcrToPcHom R n (pcrAcc'.getLast hpne)) := by
            intro hpne
            refine ⟨hchunk_ne, ?_⟩
            have hgl : pcrAcc'.getLast hpne = p_new := by simp [pcrAcc']
            rw [hgl]
            exact hchunk_last
          obtain ⟨pcTail, htail_bd, htail_last⟩ := ih pcrAcc' pcAcc' idxMap' hidx' hmapLt' hmapVal' hlast'
          refine ⟨stepChunk ++ pcTail, ?_, fun hpne => ?_⟩
          · intro q hq
            rw [pcLinesAux_append] at hq
            rcases htail_bd q hq with hq' | ⟨hd, hb⟩
            · exact hchunk_bd q hq'
            · exact Or.inr ⟨hd, hb⟩
          · change pcLinesAux axioms pcAcc (stepChunk ++ pcTail) ≠ [] ∧
              (pcLinesAux axioms pcAcc (stepChunk ++ pcTail)).getLast? =
                some (pcrToPcHom R n ((pcLinesAux (pcrAxioms R cnf) pcrAcc' rest).getLast hpne))
            rw [pcLinesAux_append]
            exact htail_last hpne
        cases s with
        | axiomStep j =>
            by_cases hj : j < cnf.length
            · apply mkStep [.axiomStep j]
              · intro q hq
                change q ∈ pcAcc ++ [pcEvalStep axioms pcAcc (.axiomStep j)] at hq
                rcases List.mem_append.mp hq with hq0 | hq1
                · exact Or.inl hq0
                · rw [List.mem_singleton] at hq1
                  have hp_eq : p_new = pcrClausePoly R cnf[j] := by
                    dsimp only [p_new, pcEvalStep, pcrAxioms]
                    have hj' : j < (cnf.map (pcrClausePoly R)).length := by simp [hj]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj',
                      List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_map]
                  have hq_eq : q = pcrToPcHom R n p_new := by
                    rw [hq1, hp_eq, pcrToPcHom_pcrClausePoly]
                    dsimp only [pcEvalStep, axioms]
                    have hj' : j < (cnf.map (clausePoly R)).length := by simp [hj]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
                      List.getElem_map]
                  rw [hq_eq]
                  exact Or.inr ⟨hhom_deg, hhom_bdeg⟩
              · constructor
                · simp [pcLinesAux]
                · change (pcAcc ++ [pcEvalStep axioms pcAcc (.axiomStep j)]).getLast? =
                    some (pcrToPcHom R n p_new)
                  have hp_eq : p_new = pcrClausePoly R cnf[j] := by
                    dsimp only [p_new, pcEvalStep, pcrAxioms]
                    have hj' : j < (cnf.map (pcrClausePoly R)).length := by simp [hj]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj',
                      List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_map]
                  have hev_eq : pcEvalStep axioms pcAcc (.axiomStep j) = pcrToPcHom R n p_new := by
                    rw [hp_eq, pcrToPcHom_pcrClausePoly]
                    dsimp only [pcEvalStep, axioms]
                    have hj' : j < (cnf.map (clausePoly R)).length := by simp [hj]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
                      List.getElem_map]
                  rw [hev_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                  rfl
            · have hp_hom0 : pcrToPcHom R n p_new = 0 := by
                dsimp only [p_new, pcEvalStep, pcrAxioms]
                by_cases hj_all : j < (cnf.map (pcrClausePoly R) ++ (List.finRange n).map (twinBoolAx R)).length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_all, Option.getD_some,
                    List.getElem_append_right (by simp; omega)]
                  simp only [List.length_map, List.getElem_map, List.getElem_finRange]
                  exact pcrToPcHom_twinBoolAx R _
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj_all),
                    Option.getD_none, map_zero]
              apply mkStep [.lincomb 0 0 0 0]
              · intro q hq
                change q ∈ pcAcc ++ [pcEvalStep axioms pcAcc (.lincomb 0 0 0 0)] at hq
                rcases List.mem_append.mp hq with hq0 | hq1
                · exact Or.inl hq0
                · rw [List.mem_singleton] at hq1
                  have hq0 : q = 0 := by rw [hq1]; simp [pcEvalStep]
                  rw [hq0]
                  exact Or.inr ⟨by simp [polyDeg], by simp [polyBdeg]⟩
              · constructor
                · simp [pcLinesAux]
                · change (pcAcc ++ [pcEvalStep axioms pcAcc (.lincomb 0 0 0 0)]).getLast? =
                    some (pcrToPcHom R n p_new)
                  have hev0 : pcEvalStep axioms pcAcc (.lincomb (0 : R) 0 0 0) = 0 := by
                    simp [pcEvalStep]
                  rw [hev0, hp_hom0, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                  rfl
        | boolStep idx =>
            let u := pcrUnvar idx
            have hhom_bool : pcrToPcHom R n p_new = MvPolynomial.X u ^ 2 - MvPolynomial.X u := by
              dsimp only [p_new, pcEvalStep]
              simp only [map_sub, map_pow, pcrToPcHom, MvPolynomial.aeval_X]
              by_cases hp : pcrPol idx = true
              · simp [hp, u]
              · simp only [hp, Bool.false_eq_true, ↓reduceIte, u]
                ring
            apply mkStep [.boolStep u]
            · intro q hq
              change q ∈ pcAcc ++ [pcEvalStep axioms pcAcc (.boolStep u)] at hq
              rcases List.mem_append.mp hq with hq0 | hq1
              · exact Or.inl hq0
              · rw [List.mem_singleton] at hq1
                have hq_eq : q = pcrToPcHom R n p_new := by
                  rw [hq1, hhom_bool]; rfl
                rw [hq_eq]
                exact Or.inr ⟨hhom_deg, hhom_bdeg⟩
            · constructor
              · simp [pcLinesAux]
              · change (pcAcc ++ [pcEvalStep axioms pcAcc (.boolStep u)]).getLast? =
                  some (pcrToPcHom R n p_new)
                have hev_b : pcEvalStep axioms pcAcc (.boolStep u) = pcrToPcHom R n p_new := by
                  rw [hhom_bool]; rfl
                rw [hev_b, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                rfl
        | lincomb a i₁ b i₂ =>
            let j₁ := idxMap.getD i₁ 0
            let j₂ := idxMap.getD i₂ 0
            let a' := if i₁ < pcrAcc.length then a else 0
            let b' := if i₂ < pcrAcc.length then b else 0
            have hget : ∀ (k : Nat) (c : R),
                (if k < pcrAcc.length then c else 0) • pcAcc.getD (idxMap.getD k 0) 0 =
                  pcrToPcHom R n (c • pcrAcc.getD k 0) := by
              intro k c
              by_cases hk : k < pcrAcc.length
              · simp only [hk, ↓reduceIte, hmapVal k hk, map_smul]
              · simp only [hk, ↓reduceIte, zero_smul, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.getD_none, smul_zero, map_zero]
            have hhom_lc : pcrToPcHom R n p_new =
                a' • pcAcc.getD j₁ 0 + b' • pcAcc.getD j₂ 0 := by
              dsimp only [p_new, pcEvalStep, a', b', j₁, j₂]
              rw [map_add, hget i₁ a, hget i₂ b]
            apply mkStep [.lincomb a' j₁ b' j₂]
            · intro q hq
              change q ∈ pcAcc ++ [pcEvalStep axioms pcAcc (.lincomb a' j₁ b' j₂)] at hq
              rcases List.mem_append.mp hq with hq0 | hq1
              · exact Or.inl hq0
              · rw [List.mem_singleton] at hq1
                have hq_eq : q = pcrToPcHom R n p_new := by
                  rw [hq1, hhom_lc]; rfl
                rw [hq_eq]
                exact Or.inr ⟨hhom_deg, hhom_bdeg⟩
            · constructor
              · simp [pcLinesAux]
              · change (pcAcc ++ [pcEvalStep axioms pcAcc (.lincomb a' j₁ b' j₂)]).getLast? =
                  some (pcrToPcHom R n p_new)
                have hev_lc : pcEvalStep axioms pcAcc (.lincomb a' j₁ b' j₂) = pcrToPcHom R n p_new := by
                  rw [hhom_lc]; rfl
                rw [hev_lc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                rfl
        | mulVar i idx =>
            let u := pcrUnvar idx
            by_cases hi : i < pcrAcc.length
            · have hlt : idxMap.getD i 0 < pcAcc.length := hmapLt i hi
              let j := idxMap.getD i 0
              have hj_eq : pcAcc.getD j 0 = pcrToPcHom R n (pcrAcc.getD i 0) := hmapVal i hi
              have hp_eq : p_new = MvPolynomial.X idx * pcrAcc.getD i 0 := rfl
              have hmul_bd := mul_X_pcrToPcHom_deg_bdeg blockOf idx (pcrAcc.getD i 0)
              have hmul_deg : polyDeg (MvPolynomial.X u * pcAcc.getD j 0) ≤
                  ((pcLinesAux (pcrAxioms R cnf) pcrAcc (PCStep.mulVar i idx :: rest)).map polyDeg).foldl max 0 := by
                rw [hj_eq]
                exact le_trans hmul_bd.1 hp_deg
              have hmul_bdeg : polyBdeg blockOf (MvPolynomial.X u * pcAcc.getD j 0) ≤
                  ((pcLinesAux (pcrAxioms R cnf) pcrAcc (PCStep.mulVar i idx :: rest)).map
                    (polyBdeg (blockOf ∘ pcrUnvar))).foldl max 0 := by
                rw [hj_eq]
                exact le_trans hmul_bd.2 hp_bdeg
              by_cases hpol : pcrPol idx = true
              · have hhom_m : pcrToPcHom R n p_new = MvPolynomial.X u * pcAcc.getD j 0 := by
                  have hX : pcrToPcHom R n (MvPolynomial.X idx) = MvPolynomial.X u := by
                    simp [pcrToPcHom, hpol, u]
                  rw [hp_eq, map_mul, ← hj_eq, hX]
                apply mkStep [.mulVar j u]
                · intro q hq
                  change q ∈ pcAcc ++ [pcEvalStep axioms pcAcc (.mulVar j u)] at hq
                  rcases List.mem_append.mp hq with hq0 | hq1
                  · exact Or.inl hq0
                  · rw [List.mem_singleton] at hq1
                    rw [hq1]
                    exact Or.inr ⟨hmul_deg, hmul_bdeg⟩
                · constructor
                  · simp [pcLinesAux]
                  · change (pcAcc ++ [pcEvalStep axioms pcAcc (.mulVar j u)]).getLast? =
                      some (pcrToPcHom R n p_new)
                    have hev_m : pcEvalStep axioms pcAcc (.mulVar j u) = pcrToPcHom R n p_new := by
                      rw [hhom_m]; rfl
                    rw [hev_m, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                    rfl
              · have hhom_m : pcrToPcHom R n p_new =
                    (1 : R) • pcAcc.getD j 0 + (-1 : R) • (MvPolynomial.X u * pcAcc.getD j 0) := by
                  have hX : pcrToPcHom R n (MvPolynomial.X idx) = 1 - MvPolynomial.X u := by
                    simp [pcrToPcHom, hpol, u]
                  rw [hp_eq, map_mul, ← hj_eq, hX]
                  simp only [one_smul, neg_smul]
                  ring
                let step1 : PCStep R n := .mulVar j u
                let step2 : PCStep R n := .lincomb 1 j (-1) pcAcc.length
                have hacc1 : pcLinesAux axioms pcAcc [step1, step2] =
                    (pcAcc ++ [MvPolynomial.X u * pcAcc.getD j 0]) ++
                      [(1 : R) • (pcAcc ++ [MvPolynomial.X u * pcAcc.getD j 0]).getD j 0 +
                       (-1 : R) • (pcAcc ++ [MvPolynomial.X u * pcAcc.getD j 0]).getD pcAcc.length 0] := by
                  simp [pcLinesAux, pcEvalStep, step1, step2]
                have hget_j : (pcAcc ++ [MvPolynomial.X u * pcAcc.getD j 0]).getD j 0 = pcAcc.getD j 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
                have hget_new : (pcAcc ++ [MvPolynomial.X u * pcAcc.getD j 0]).getD pcAcc.length 0 =
                    MvPolynomial.X u * pcAcc.getD j 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                apply mkStep [step1, step2]
                · intro q hq
                  rw [hacc1, hget_j, hget_new, ← hhom_m] at hq
                  rcases List.mem_append.mp hq with hq01 | hq2
                  · rcases List.mem_append.mp hq01 with hq0 | hq1
                    · exact Or.inl hq0
                    · rw [List.mem_singleton] at hq1; rw [hq1]
                      exact Or.inr ⟨hmul_deg, hmul_bdeg⟩
                  · rw [List.mem_singleton] at hq2; rw [hq2]
                    exact Or.inr ⟨hhom_deg, hhom_bdeg⟩
                · constructor
                  · simp [hacc1]
                  · rw [hacc1, hget_j, hget_new, ← hhom_m,
                      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                    rfl
            · have hp_hom0 : pcrToPcHom R n p_new = 0 := by
                dsimp only [p_new, pcEvalStep]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                  Option.getD_none, mul_zero, map_zero]
              apply mkStep [.lincomb 0 0 0 0]
              · intro q hq
                change q ∈ pcAcc ++ [pcEvalStep axioms pcAcc (.lincomb 0 0 0 0)] at hq
                rcases List.mem_append.mp hq with hq0 | hq1
                · exact Or.inl hq0
                · rw [List.mem_singleton] at hq1
                  rw [hq1]; simp only [pcEvalStep, zero_smul, add_zero]
                  exact Or.inr ⟨by simp [polyDeg], by simp [polyBdeg]⟩
              · constructor
                · simp [pcLinesAux]
                · change (pcAcc ++ [pcEvalStep axioms pcAcc (.lincomb 0 0 0 0)]).getLast? =
                    some (pcrToPcHom R n p_new)
                  have hev0 : pcEvalStep axioms pcAcc (.lincomb (0 : R) 0 0 0) = 0 := by
                    simp [pcEvalStep]
                  rw [hev0, hp_hom0, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                  rfl
  obtain ⟨pcOut, hbd, hlast⟩ := hstep_sim π.steps [] [] [] rfl
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun hne => absurd rfl hne)
  have hpcr_ne : pcLines (pcrAxioms R cnf) π.steps ≠ [] := by
    intro hnil
    have hl := π.last_one
    rw [hnil] at hl
    simp at hl
  obtain ⟨hpc_ne, hpc_last⟩ := hlast hpcr_ne
  have h1_mem : (pcLines (pcrAxioms R cnf) π.steps).getLast hpcr_ne = 1 := by
    rw [List.getLast_eq_getElem hpcr_ne]
    exact list_getLast?_getElem _ hpcr_ne 1 π.last_one
  have hpc_1 : (pcLines axioms pcOut).getLast? = some 1 := by
    dsimp only [pcLines] at hpc_last h1_mem ⊢
    rw [hpc_last, h1_mem, map_one]
  refine ⟨⟨pcOut, hpc_1⟩, ?_, ?_⟩
  · dsimp only [PCProof.deg]
    apply list_foldl_max_all_le _ (Nat.zero_le _)
    intro d hd
    rcases List.mem_map.mp hd with ⟨q, hq, rfl⟩
    rcases hbd q hq with hnil | ⟨hdeg, _⟩
    · cases hnil
    · exact hdeg
  · dsimp only [PCProof.bdeg, PCRProof.bdeg, PCProof.bdeg]
    apply list_foldl_max_all_le _ (Nat.zero_le _)
    intro b hb
    rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
    rcases hbd q hq with hnil | ⟨_, hbdeg⟩
    · cases hnil
    · exact hbdeg

end TwinPCR

section PSimulationsAndBridges

/-- Algebraic Nullstellensatz over nontrivial commutative ring `R` packaged as a `CNFProofSystem`. -/
noncomputable def algNSCNFSystem (R : Type) [CommRing R] [Nontrivial R] : CNFProofSystem where
  Proof cnf := AlgNSRefutation R (cnf.map (clausePoly R))
  size π := π.size
  sound π := algNS_cnf_sound π

/-- Polynomial Calculus over nontrivial commutative ring `R` packaged as a `CNFProofSystem`. -/
noncomputable def pcCNFSystem (R : Type) [CommRing R] [Nontrivial R] : CNFProofSystem where
  Proof cnf := PCProof R (cnf.map (clausePoly R))
  size π := π.size
  sound π := pc_cnf_sound π

/-- Polynomial Calculus with Resolution (`PCR`) over nontrivial commutative ring `R` packaged as a
`CNFProofSystem`. -/
noncomputable def pcrCNFSystem (R : Type) [CommRing R] [Nontrivial R] : CNFProofSystem where
  Proof cnf := PCRProof R cnf
  size π := π.size
  sound π := pcr_cnf_sound π

/-- Clamp every variable exponent of monomial `μ` to `{0, 1}`. -/
noncomputable def clampMono {n : Nat} (μ : Fin n →₀ Nat) : Fin n →₀ Nat :=
  μ.mapRange (fun k => if k = 0 then 0 else 1) (by simp)

/-- Coordinate evaluation of `clampMono`. -/
@[simp] theorem clampMono_apply {n : Nat} (μ : Fin n →₀ Nat) (i : Fin n) :
    clampMono μ i = if μ i = 0 then 0 else 1 := rfl

/-- `clampMono 0 = 0`. -/
@[simp] theorem clampMono_zero {n : Nat} : clampMono (0 : Fin n →₀ Nat) = 0 := by
  ext i
  simp

/-- Every coordinate of `clampMono μ` is at most `1`. -/
theorem clampMono_le_one {n : Nat} (μ : Fin n →₀ Nat) (i : Fin n) : clampMono μ i ≤ 1 := by
  simp only [clampMono_apply]
  split_ifs <;> omega

/-- `clampMono` is idempotent. -/
theorem clampMono_idemp {n : Nat} (μ : Fin n →₀ Nat) : clampMono (clampMono μ) = clampMono μ := by
  ext i
  simp only [clampMono_apply]
  split_ifs <;> omega

/-- Clamping the left summand commutes with `clampMono` on sums. -/
theorem clampMono_add_left {n : Nat} (μ ν : Fin n →₀ Nat) :
    clampMono (clampMono μ + ν) = clampMono (μ + ν) := by
  ext i
  simp only [clampMono_apply, Finsupp.add_apply]
  by_cases hμ : μ i = 0 <;> by_cases hν : ν i = 0 <;> simp [hμ, hν]

/-- Adding `2` copies of variable `i` clamps identically to adding `1` copy. -/
theorem clampMono_add_two_single {n : Nat} (μ : Fin n →₀ Nat) (i : Fin n) :
    clampMono (μ + Finsupp.single i 2) = clampMono (μ + Finsupp.single i 1) := by
  ext j
  simp only [clampMono_apply, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hij : j = i <;> by_cases hμ : μ j = 0 <;> simp [hij, hμ]

/-- Multilinearization map reducing every exponent `k ≥ 1` of a polynomial to `1`. -/
noncomputable def mlPoly {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ μ ∈ p.support, MvPolynomial.monomial (clampMono μ) (p.coeff μ)

/-- `mlPoly 0 = 0`. -/
@[simp] theorem mlPoly_zero {R : Type} [CommRing R] {n : Nat} :
    mlPoly (0 : MvPolynomial (Fin n) R) = 0 := by
  simp [mlPoly]

/-- `mlPoly` distributes over addition. -/
theorem mlPoly_add {R : Type} [CommRing R] {n : Nat} (p q : MvPolynomial (Fin n) R) :
    mlPoly (p + q) = mlPoly p + mlPoly q := by
  let U := p.support ∪ q.support
  have h1 : mlPoly (p + q) = ∑ μ ∈ U, MvPolynomial.monomial (clampMono μ) ((p + q).coeff μ) := by
    dsimp only [mlPoly]
    refine Finset.sum_subset MvPolynomial.support_add ?_
    intro μ _ hnot
    rw [MvPolynomial.notMem_support_iff.mp hnot]
    simp
  have h2 : mlPoly p = ∑ μ ∈ U, MvPolynomial.monomial (clampMono μ) (p.coeff μ) := by
    dsimp only [mlPoly]
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro μ _ hnot
    rw [MvPolynomial.notMem_support_iff.mp hnot]
    simp
  have h3 : mlPoly q = ∑ μ ∈ U, MvPolynomial.monomial (clampMono μ) (q.coeff μ) := by
    dsimp only [mlPoly]
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro μ _ hnot
    rw [MvPolynomial.notMem_support_iff.mp hnot]
    simp
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]

/-- `mlPoly` preserves negation. -/
theorem mlPoly_neg {R : Type} [CommRing R] {n : Nat} (p : MvPolynomial (Fin n) R) :
    mlPoly (-p) = -mlPoly p := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mlPoly_add, neg_add_cancel, mlPoly_zero]

/-- `mlPoly` distributes over subtraction. -/
theorem mlPoly_sub {R : Type} [CommRing R] {n : Nat} (p q : MvPolynomial (Fin n) R) :
    mlPoly (p - q) = mlPoly p - mlPoly q := by
  rw [sub_eq_add_neg, mlPoly_add, mlPoly_neg, sub_eq_add_neg]

/-- `mlPoly` commutes with finite sums. -/
theorem mlPoly_sum {R ι : Type} [CommRing R] {n : Nat}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    mlPoly (∑ i ∈ s, f i) = ∑ i ∈ s, mlPoly (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, mlPoly_add, ih]

/-- Action of `mlPoly` on a single monomial. -/
@[simp] theorem mlPoly_monomial {R : Type} [CommRing R] {n : Nat} (μ : Fin n →₀ Nat) (c : R) :
    mlPoly (MvPolynomial.monomial μ c) = MvPolynomial.monomial (clampMono μ) c := by
  dsimp only [mlPoly]
  rw [Finset.sum_subset (s₂ := {μ}) MvPolynomial.support_monomial_subset ?_,
    Finset.sum_singleton, MvPolynomial.coeff_monomial]
  · simp
  · intro ν _ hnot
    rw [MvPolynomial.notMem_support_iff.mp hnot]
    simp

/-- `mlPoly 1 = 1`. -/
@[simp] theorem mlPoly_one {R : Type} [CommRing R] {n : Nat} :
    mlPoly (1 : MvPolynomial (Fin n) R) = 1 := by
  change mlPoly (MvPolynomial.monomial 0 (1 : R)) = MvPolynomial.monomial 0 1
  rw [mlPoly_monomial, clampMono_zero]

/-- Explicit support-sum formula for `mlPoly`. -/
theorem mlPoly_eq_sum {R : Type} [CommRing R] {n : Nat} (p : MvPolynomial (Fin n) R) :
    mlPoly p = ∑ μ ∈ p.support, MvPolynomial.monomial (clampMono μ) (p.coeff μ) := rfl

/-- `mlPoly (p * q) = mlPoly (mlPoly p * q)`. -/
theorem mlPoly_mul_left {R : Type} [CommRing R] {n : Nat} (p q : MvPolynomial (Fin n) R) :
    mlPoly (p * q) = mlPoly (mlPoly p * q) := by
  have hp := MvPolynomial.as_sum p
  have hq := MvPolynomial.as_sum q
  calc
    mlPoly (p * q)
        = mlPoly ((∑ μ ∈ p.support, MvPolynomial.monomial μ (p.coeff μ)) *
            (∑ ν ∈ q.support, MvPolynomial.monomial ν (q.coeff ν))) := by
          nth_rw 1 [hp]; nth_rw 1 [hq]
    _ = mlPoly ((∑ μ ∈ p.support, MvPolynomial.monomial (clampMono μ) (p.coeff μ)) *
            (∑ ν ∈ q.support, MvPolynomial.monomial ν (q.coeff ν))) := by
          simp only [Finset.sum_mul, Finset.mul_sum, mlPoly_sum,
            MvPolynomial.monomial_mul_monomial, mlPoly_monomial, clampMono_add_left]
    _ = mlPoly (mlPoly p * q) := by rw [← mlPoly_eq_sum, ← hq]

/-- Every Boolean ideal multiple `q * (X i ^ 2 - X i)` maps to `0` under `mlPoly`. -/
theorem mlPoly_mul_boolAx {R : Type} [CommRing R] {n : Nat}
    (q : MvPolynomial (Fin n) R) (i : Fin n) :
    mlPoly (q * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 := by
  nth_rw 1 [MvPolynomial.as_sum q]
  rw [Finset.sum_mul, mlPoly_sum]
  apply Finset.sum_eq_zero
  intro μ _
  have hX2 : (MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) R) =
      MvPolynomial.monomial (Finsupp.single i 2) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have hX1 : (MvPolynomial.X i : MvPolynomial (Fin n) R) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 := by
    rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
  rw [hX2, hX1, mul_sub, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
    mlPoly_sub, mlPoly_monomial, mlPoly_monomial, clampMono_add_two_single, mul_one, sub_self]

/-- Multilinearization never increases monomial support size. -/
theorem polySize_mlPoly_le {R : Type} [CommRing R] {n : Nat} (p : MvPolynomial (Fin n) R) :
    polySize (mlPoly p) ≤ polySize p := by
  dsimp only [polySize]
  have hsub : (mlPoly p).support ⊆ p.support.image clampMono := by
    intro τ hτ
    rw [mlPoly_eq_sum] at hτ
    have hmem := Finset.mem_of_subset MvPolynomial.support_sum hτ
    rcases Finset.mem_biUnion.mp hmem with ⟨μ, hμ, hτ'⟩
    have hτ_eq : τ = clampMono μ :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hτ')
    exact Finset.mem_image.mpr ⟨μ, hμ, hτ_eq.symm⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-- Every multilinearized polynomial has total degree at most `n`. -/
theorem mlPoly_support_deg_le {R : Type} [CommRing R] {n : Nat} (p : MvPolynomial (Fin n) R) :
    polyDeg (mlPoly p) ≤ n := by
  dsimp only [polyDeg, MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro τ hτ
  rw [mlPoly_eq_sum] at hτ
  have hmem := Finset.mem_of_subset MvPolynomial.support_sum hτ
  rcases Finset.mem_biUnion.mp hmem with ⟨μ, _, hτ'⟩
  have hτ_eq : τ = clampMono μ :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hτ')
  subst hτ_eq
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc
    ∑ i : Fin n, clampMono μ i ≤ ∑ _i : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro i _
      exact clampMono_le_one μ i
    _ = n := by simp

/-- Expand a monomial exponent vector `μ : Fin n →₀ Nat` into its repeated variable list. -/
noncomputable def algCore_monoVars {n : Nat} (μ : Fin n →₀ Nat) : List (Fin n) :=
  (List.finRange n).flatMap fun i => List.replicate (μ i) i

/-- `MvPolynomial.monomial μ 1` equals the product of variables in `algCore_monoVars μ`. -/
theorem algCore_mono_eq_vars_prod {R : Type} [CommRing R] {n : Nat}
    (μ : Fin n →₀ Nat) :
    MvPolynomial.monomial μ (1 : R) = ((algCore_monoVars μ).map MvPolynomial.X).prod := by
  have hvars : ∀ (s : List (Fin n)),
      (s.map MvPolynomial.X).prod =
        MvPolynomial.monomial (s.foldr (fun i acc => acc + Finsupp.single i 1) 0) (1 : R) := by
    intro s
    induction s with
    | nil => simp
    | cons a as ih =>
        have hX : (MvPolynomial.X a : MvPolynomial (Fin n) R) =
            MvPolynomial.monomial (Finsupp.single a 1) 1 := by
          rw [← pow_one (MvPolynomial.X a), MvPolynomial.X_pow_eq_monomial]
        rw [List.map_cons, List.prod_cons, ih, hX, MvPolynomial.monomial_mul_monomial,
          one_mul, List.foldr_cons, add_comm]
  rw [algCore_monoVars, hvars]
  apply congrArg (fun ν => MvPolynomial.monomial ν (1 : R))
  ext j
  have hcount : ∀ (xs : List (Fin n)) (i : Fin n),
      (xs.foldr (fun k acc => acc + Finsupp.single k 1) (0 : Fin n →₀ Nat)) i = xs.count i := by
    intro xs i
    induction xs with
    | nil => simp
    | cons k ks ihk =>
        simp only [List.foldr_cons, Finsupp.add_apply, ihk, Finsupp.single_apply, List.count_cons]
        by_cases hik : k = i <;> simp [hik, beq_iff_eq]
  rw [hcount]
  clear hvars hcount
  suffices hgen : ∀ (l : List (Fin n)), l.Nodup →
      ((l.flatMap fun i => List.replicate (μ i) i).count j) =
        if j ∈ l then μ j else 0 by
    have hj := hgen (List.finRange n) (List.nodup_finRange n)
    simpa using hj.symm
  intro l hnd
  induction l with
  | nil => simp
  | cons a as ihl =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.count_append, List.count_replicate, ihl hnd.2]
      by_cases hja : a = j
      · subst hja
        simp [hnd.1]
      · have hne : j ≠ a := Ne.symm hja
        simp [hne, hja]

/-- Length of `algCore_monoVars μ` equals the total degree of `μ`. -/
theorem algCore_monoVars_length {n : Nat} (μ : Fin n →₀ Nat) :
    (algCore_monoVars μ).length = μ.sum fun _ k => k := by
  dsimp only [algCore_monoVars]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hgen : ∀ (l : List (Fin n)), l.Nodup →
      ((l.flatMap fun i => List.replicate (μ i) i).length) =
        (l.map fun i => μ i).sum := by
    intro l hnd
    induction l with
    | nil => simp
    | cons a as ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.length_append, List.length_replicate, List.map_cons,
          List.sum_cons, ih hnd.2]
  rw [hgen (List.finRange n) (List.nodup_finRange n), Fin.sum_univ_def]

/-- Emit a sequence of `.mulVar` `PC` steps multiplying line `idx` by variables `vs`. -/
def algCore_pcEmitMulVars {R : Type} {n : Nat}
    (idx nextIdx : Nat) : List (Fin n) → List (PCStep R n)
  | [] => []
  | v :: vs => .mulVar idx v :: algCore_pcEmitMulVars nextIdx (nextIdx + 1) vs

/-- Specification of `algCore_pcEmitMulVars`: preserves size upper bound and computes the
variable-list product with line `idx`. -/
theorem algCore_pcEmitMulVars_spec {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) :
    ∀ (vs : List (Fin n)) (acc : List (MvPolynomial (Fin n) R)) (idx : Nat),
      idx < acc.length →
      let out := pcLinesAux axioms acc (algCore_pcEmitMulVars idx acc.length vs)
      out.length = acc.length + vs.length ∧
      (∀ q ∈ out, q ∈ acc ∨ polySize q ≤ polySize (acc.getD idx 0)) ∧
      (vs ≠ [] →
        out.getD (acc.length + vs.length - 1) 0 =
          (vs.map MvPolynomial.X).prod * acc.getD idx 0) := by
  intro vs
  induction vs with
  | nil =>
      intro acc idx _
      simp only [algCore_pcEmitMulVars, pcLinesAux, List.length_nil, Nat.add_zero]
      exact ⟨trivial, fun q hq => Or.inl hq, fun h => absurd rfl h⟩
  | cons v vs ih =>
      intro acc idx hidx
      let p1 := MvPolynomial.X v * acc.getD idx 0
      let acc' := acc ++ [p1]
      have hidx' : acc.length < acc'.length := by simp [acc']
      have hsub := ih acc' acc.length hidx'
      have hacc_len : acc'.length = acc.length + 1 := by simp [acc']
      have hp1_eq : acc'.getD acc.length 0 = p1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hp1_sz : polySize p1 ≤ polySize (acc.getD idx 0) := by
        calc
          polySize p1 ≤ polySize (MvPolynomial.X v) * polySize (acc.getD idx 0) :=
            polySize_mul_le (MvPolynomial.X v) (acc.getD idx 0)
          _ ≤ 1 * polySize (acc.getD idx 0) :=
            Nat.mul_le_mul_right _ (polySize_X_le v)
          _ = polySize (acc.getD idx 0) := Nat.one_mul _
      dsimp only [algCore_pcEmitMulVars, pcLinesAux, pcEvalStep]
      have hsub1 : (pcLinesAux axioms acc' (algCore_pcEmitMulVars acc.length acc'.length vs)).length =
          acc.length + 1 + vs.length := by
        rw [hsub.1, hacc_len]
      have hsub2 : ∀ q ∈ pcLinesAux axioms acc' (algCore_pcEmitMulVars acc.length acc'.length vs),
          q ∈ acc ∨ polySize q ≤ polySize (acc.getD idx 0) := by
        intro q hq
        rcases hsub.2.1 q hq with hq_acc' | hq_sz
        · rcases List.mem_append.mp hq_acc' with hq0 | hq1
          · exact Or.inl hq0
          · rw [List.mem_singleton] at hq1; rw [hq1]; exact Or.inr hp1_sz
        · rw [hp1_eq] at hq_sz; exact Or.inr (le_trans hq_sz hp1_sz)
      have hsub3 : ((v :: vs) ≠ [] →
          (pcLinesAux axioms acc' (algCore_pcEmitMulVars acc.length acc'.length vs)).getD
            (acc.length + (v :: vs).length - 1) 0 =
          ((v :: vs).map MvPolynomial.X).prod * acc.getD idx 0) := by
        intro _
        cases vs with
        | nil =>
            simp only [algCore_pcEmitMulVars, pcLinesAux, List.length_singleton, Nat.add_sub_cancel,
              List.map_singleton, List.prod_singleton]
            exact hp1_eq
        | cons w ws =>
            have hne : w :: ws ≠ [] := List.cons_ne_nil _ _
            have hres := hsub.2.2 hne
            have hidx_eq : acc'.length + (w :: ws).length - 1 =
                acc.length + (v :: w :: ws).length - 1 := by
              rw [hacc_len]; simp; omega
            rw [hacc_len] at hres
            rw [← hidx_eq, hacc_len, hres, hp1_eq]
            simp only [List.map_cons, List.prod_cons, p1]
            ring
      have hsub1' : (pcLinesAux axioms acc' (algCore_pcEmitMulVars acc.length (acc.length + 1) vs)).length =
          acc.length + (v :: vs).length := by
        rw [← hacc_len, hsub1, List.length_cons]
        omega
      rw [hacc_len] at hsub2 hsub3
      exact ⟨hsub1', hsub2, hsub3⟩

/-- Emit `PC` steps computing `c • ((vs.map X).prod * line baseIdx)`. -/
def algCore_pcEmitScaledMul {R : Type} [CommRing R] {n : Nat}
    (c : R) (baseIdx nextIdx : Nat) (vs : List (Fin n)) : List (PCStep R n) :=
  .lincomb c baseIdx 0 0 :: algCore_pcEmitMulVars nextIdx (nextIdx + 1) vs

/-- Specification of `algCore_pcEmitScaledMul`: length, line-size bound, and final polynomial. -/
theorem algCore_pcEmitScaledMul_spec {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R))
    (c : R) (baseIdx : Nat) (vs : List (Fin n)) :
    let out := pcLinesAux axioms acc (algCore_pcEmitScaledMul c baseIdx acc.length vs)
    out.length = acc.length + 1 + vs.length ∧
    (∀ q ∈ out, q ∈ acc ∨ polySize q ≤ polySize (acc.getD baseIdx 0)) ∧
    out.getD (acc.length + vs.length) 0 =
      c • ((vs.map MvPolynomial.X).prod * acc.getD baseIdx 0) := by
  let p0 := c • acc.getD baseIdx 0
  let acc1 := acc ++ [p0]
  have hacc1_len : acc1.length = acc.length + 1 := by simp [acc1]
  have hsub := algCore_pcEmitMulVars_spec axioms vs acc1 acc.length (by omega)
  have hp0_eq : acc1.getD acc.length 0 = p0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hp0_sz : polySize p0 ≤ polySize (acc.getD baseIdx 0) := polySize_smul_le c _
  dsimp only [algCore_pcEmitScaledMul, pcLinesAux, pcEvalStep]
  have h0_eq : c • acc.getD baseIdx 0 + (0 : R) • acc.getD 0 0 = p0 := by simp [p0]
  simp only [h0_eq]
  have hsub1 : (pcLinesAux axioms acc1 (algCore_pcEmitMulVars acc.length acc1.length vs)).length =
      acc.length + 1 + vs.length := by
    rw [hsub.1, hacc1_len]
  have hsub2 : ∀ q ∈ pcLinesAux axioms acc1 (algCore_pcEmitMulVars acc.length acc1.length vs),
      q ∈ acc ∨ polySize q ≤ polySize (acc.getD baseIdx 0) := by
    intro q hq
    rcases hsub.2.1 q hq with hq_acc1 | hq_sz
    · rcases List.mem_append.mp hq_acc1 with hq0 | hq1
      · exact Or.inl hq0
      · rw [List.mem_singleton] at hq1; rw [hq1]; exact Or.inr hp0_sz
    · rw [hp0_eq] at hq_sz; exact Or.inr (le_trans hq_sz hp0_sz)
  have hsub3 :
      (pcLinesAux axioms acc1 (algCore_pcEmitMulVars acc.length acc1.length vs)).getD
        (acc.length + vs.length) 0 =
      c • ((vs.map MvPolynomial.X).prod * acc.getD baseIdx 0) := by
    cases vs with
    | nil =>
        simp only [algCore_pcEmitMulVars, pcLinesAux, List.map_nil, List.prod_nil, one_mul]
        exact hp0_eq
    | cons w ws =>
        have hne : w :: ws ≠ [] := List.cons_ne_nil _ _
        have hres := hsub.2.2 hne
        have hidx_eq : acc1.length + (w :: ws).length - 1 = acc.length + (w :: ws).length := by
          rw [hacc1_len]; simp; omega
        rw [hacc1_len] at hres
        rw [← hidx_eq, hacc1_len, hres, hp0_eq]
        dsimp only [p0]
        simp only [Algebra.smul_def, mul_left_comm]
  exact ⟨by simpa [acc1, p0, hacc1_len] using hsub1, by simpa [acc1, p0] using hsub2,
    by simpa [acc1, p0] using hsub3⟩

private noncomputable def algCore_pcEmitReduceVar {R : Type} [CommRing R] {n : Nat}
    (v : Fin n) (base : Fin n →₀ Nat) : Nat → Nat → Nat → List (PCStep R n) × Nat
  | 0, diffIdx, _ => ([], diffIdx)
  | k + 1, diffIdx, nextIdx =>
      let ν := base + Finsupp.single v (k + 1)
      let vs := algCore_monoVars (ν - Finsupp.single v 2)
      let st1 : List (PCStep R n) := .boolStep v :: algCore_pcEmitMulVars nextIdx (nextIdx + 1) vs
      let mulIdx := nextIdx + vs.length
      let newDiffIdx := mulIdx + 1
      let st2 : List (PCStep R n) := st1 ++ [.lincomb 1 diffIdx 1 mulIdx]
      let recRes := algCore_pcEmitReduceVar v base k newDiffIdx (newDiffIdx + 1)
      (st2 ++ recRes.1, recRes.2)

private theorem algCore_polySize_diff_monomial_le {R : Type} [CommRing R] {n : Nat}
    (μ ν : Fin n →₀ Nat) :
    polySize (MvPolynomial.monomial μ (1 : R) - MvPolynomial.monomial ν 1) ≤ 2 := by
  rw [sub_eq_add_neg]
  have h1 : polySize (MvPolynomial.monomial μ (1 : R)) ≤ 1 :=
    le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)
  have h2 : polySize (-MvPolynomial.monomial ν (1 : R)) ≤ 1 := by
    have hsupp : (-MvPolynomial.monomial ν (1 : R)).support =
        (MvPolynomial.monomial ν (1 : R)).support := by
      ext m; simp [MvPolynomial.mem_support_iff]
    dsimp only [polySize]
    rw [hsupp]
    exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)
  exact le_trans (polySize_add_le _ _) (Nat.add_le_add h1 h2)

private theorem algCore_pcEmitReduceVar_spec {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (topMono base : Fin n →₀ Nat)
    (v : Fin n) :
    ∀ (k : Nat), (0 < k → 1 ≤ base v) →
      ∀ (acc : List (MvPolynomial (Fin n) R)) (diffIdx : Nat),
      diffIdx < acc.length →
      acc.getD diffIdx 0 =
        MvPolynomial.monomial topMono (1 : R) - MvPolynomial.monomial (base + Finsupp.single v k) 1 →
      let res := algCore_pcEmitReduceVar v base k diffIdx acc.length
      let out := pcLinesAux axioms acc res.1
      out.length = acc.length + res.1.length ∧
      out.length ≤ acc.length + k * (algCore_monoVars base).length + k * (k + 3) ∧
      (∀ q ∈ out, q ∈ acc ∨ polySize q ≤ 2) ∧
      res.2 < out.length ∧
      out.getD res.2 0 =
        MvPolynomial.monomial topMono (1 : R) - MvPolynomial.monomial base 1 := by
  intro k
  induction k with
  | zero =>
      intro _ acc diffIdx hdiff heq
      simp only [algCore_pcEmitReduceVar, pcLinesAux, List.length_nil, Nat.zero_mul, Nat.add_zero]
      refine ⟨trivial, Nat.le_refl _, fun q hq => Or.inl hq, hdiff, ?_⟩
      simpa using heq
  | succ k ih =>
      intro hbase acc diffIdx hdiff heq
      have hbv : 1 ≤ base v := hbase (Nat.succ_pos k)
      let ν := base + Finsupp.single v (k + 1)
      let ν2 := ν - Finsupp.single v 2
      let vs := algCore_monoVars ν2
      let bPoly : MvPolynomial (Fin n) R := MvPolynomial.X v ^ 2 - MvPolynomial.X v
      let acc1 := acc ++ [bPoly]
      have hb_sz : polySize bPoly ≤ 2 := by
        dsimp only [bPoly]
        rw [MvPolynomial.X_pow_eq_monomial, ← pow_one (MvPolynomial.X v),
          MvPolynomial.X_pow_eq_monomial]
        exact algCore_polySize_diff_monomial_le _ _
      have hmul := algCore_pcEmitMulVars_spec axioms vs acc1 acc.length (by simp [acc1])
      let acc2 := pcLinesAux axioms acc1 (algCore_pcEmitMulVars acc.length acc1.length vs)
      have hacc2_len : acc2.length = acc.length + 1 + vs.length := by
        dsimp only [acc2]
        rw [hmul.1]
        simp [acc1]
      let mulIdx := acc.length + vs.length
      have hmul_idx_eq : acc1.length + vs.length - 1 = mulIdx := by
        dsimp only [acc1, mulIdx]; rw [List.length_append, List.length_singleton]; omega
      have hacc1_get : acc1.getD acc.length 0 = bPoly := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hmul_poly : acc2.getD mulIdx 0 =
          MvPolynomial.monomial ν (1 : R) - MvPolynomial.monomial (base + Finsupp.single v k) 1 := by
        have hprod_eq : acc2.getD mulIdx 0 = (vs.map MvPolynomial.X).prod * bPoly := by
          by_cases hvs_nil : vs = []
          · have hacc2_eq : acc2 = acc1 := by
              simp [acc2, hvs_nil, algCore_pcEmitMulVars, pcLinesAux]
            have hmul_eq : mulIdx = acc.length := by simp [mulIdx, hvs_nil]
            rw [hacc2_eq, hmul_eq, hacc1_get, hvs_nil]
            simp
          · have hres := hmul.2.2 hvs_nil
            rw [hmul_idx_eq, hacc1_get] at hres
            exact hres
        rw [hprod_eq, ← algCore_mono_eq_vars_prod ν2]
        have hX2 : (MvPolynomial.X v ^ 2 : MvPolynomial (Fin n) R) =
            MvPolynomial.monomial (Finsupp.single v 2) 1 := by
          rw [MvPolynomial.X_pow_eq_monomial]
        have hX1 : (MvPolynomial.X v : MvPolynomial (Fin n) R) =
            MvPolynomial.monomial (Finsupp.single v 1) 1 := by
          rw [← pow_one (MvPolynomial.X v), MvPolynomial.X_pow_eq_monomial]
        have heq2 : ν2 + Finsupp.single v 2 = ν := by
          ext j
          simp only [ν2, ν, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hj
          · subst hj; omega
          · omega
        have heq1 : ν2 + Finsupp.single v 1 = base + Finsupp.single v k := by
          ext j
          simp only [ν2, ν, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hj
          · subst hj; omega
          · omega
        rw [show bPoly = MvPolynomial.X v ^ 2 - MvPolynomial.X v from rfl, hX2, hX1, mul_sub,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
          heq2, heq1]
      let diffPoly := acc2.getD diffIdx 0 + acc2.getD mulIdx 0
      let acc3 := acc2 ++ [diffPoly]
      have hdiff_pres : acc2.getD diffIdx 0 = acc.getD diffIdx 0 := by
        have hdiff1 : acc1.getD diffIdx 0 = acc.getD diffIdx 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hdiff, ← List.getD_eq_getElem?_getD]
        rw [← hdiff1]
        exact pcLinesAux_getD_lt axioms acc1 _ diffIdx (by simp [acc1]; omega)
      have hdiffPoly_eq : diffPoly =
          MvPolynomial.monomial topMono (1 : R) - MvPolynomial.monomial (base + Finsupp.single v k) 1 := by
        dsimp only [diffPoly]
        rw [hdiff_pres, heq, hmul_poly]
        ring
      have hdiff_sz : polySize diffPoly ≤ 2 := by
        rw [hdiffPoly_eq]
        exact algCore_polySize_diff_monomial_le _ _
      let newDiffIdx := mulIdx + 1
      have hacc3_len : acc3.length = newDiffIdx + 1 := by
        dsimp only [acc3, newDiffIdx, mulIdx]
        rw [List.length_append, List.length_singleton, hacc2_len]
        omega
      have hnewDiff_lt : newDiffIdx < acc3.length := by omega
      have hacc3_get : acc3.getD newDiffIdx 0 = diffPoly := by
        have heq_len : acc2.length = newDiffIdx := by dsimp only [newDiffIdx, mulIdx]; rw [hacc2_len]; omega
        rw [← heq_len, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hih := ih (fun _ => hbv) acc3 newDiffIdx hnewDiff_lt (by rw [hacc3_get, hdiffPoly_eq])
      have hvs_len : vs.length ≤ (algCore_monoVars base).length + k := by
        dsimp only [vs]
        rw [algCore_monoVars_length, algCore_monoVars_length,
          Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
        calc
          ∑ i : Fin n, ν2 i ≤ ∑ i : Fin n, (base i + (if i = v then k else 0)) := by
            apply Finset.sum_le_sum
            intro i _
            by_cases hiv : i = v
            · subst hiv
              simp only [ν2, ν, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
                ↓reduceIte]
              omega
            · have hvi : v ≠ i := Ne.symm hiv
              simp only [ν2, ν, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
                hiv, hvi, ↓reduceIte]
              omega
          _ = (∑ i : Fin n, base i) + k := by
            rw [Finset.sum_add_distrib]
            simp
      have hres_eq :
          (algCore_pcEmitReduceVar (R := R) v base (k + 1) diffIdx acc.length).2 =
            (algCore_pcEmitReduceVar (R := R) v base k newDiffIdx acc3.length).2 := by
        have hlen_eq : newDiffIdx + 1 = acc3.length := hacc3_len.symm
        dsimp only [algCore_pcEmitReduceVar]
        have hidx_eq : acc.length + vs.length + 1 + 1 = acc3.length := by
          dsimp only [newDiffIdx, mulIdx] at hlen_eq; omega
        rw [hidx_eq]
      have hstep_eq :
          pcLinesAux axioms acc (algCore_pcEmitReduceVar (R := R) v base (k + 1) diffIdx acc.length).1 =
            pcLinesAux axioms acc3 (algCore_pcEmitReduceVar (R := R) v base k newDiffIdx acc3.length).1 := by
        have hlen_eq : newDiffIdx + 1 = acc3.length := hacc3_len.symm
        dsimp only [algCore_pcEmitReduceVar]
        have hidx_eq : acc.length + vs.length + 1 + 1 = acc3.length := by
          dsimp only [newDiffIdx, mulIdx] at hlen_eq; omega
        rw [hidx_eq, pcLinesAux_append]
        have h12 :
            pcLinesAux axioms acc
              ((.boolStep v :: algCore_pcEmitMulVars acc.length (acc.length + 1) vs) ++
                [.lincomb 1 diffIdx 1 mulIdx]) = acc3 := by
          rw [pcLinesAux_append]
          have hstep1 :
              pcLinesAux axioms acc
                (.boolStep v :: algCore_pcEmitMulVars acc.length (acc.length + 1) vs) =
                  acc2 := by
            dsimp only [pcLinesAux, pcEvalStep, acc2]
            have hlen1 : acc.length + 1 = acc1.length := by simp [acc1]
            rw [hlen1]
          rw [hstep1]
          change pcLinesAux axioms acc2 [.lincomb 1 diffIdx 1 mulIdx] = acc3
          simp [pcLinesAux, pcEvalStep, acc3, diffPoly]
        rw [h12]
      refine ⟨pcLinesAux_length_eq _ _ _, ?_, ?_, ?_, ?_⟩
      · rw [hstep_eq]
        have h1 := hih.2.1
        rw [hacc3_len] at h1
        dsimp only [newDiffIdx, mulIdx] at h1
        have hsq : (k + 1) * ((k + 1) + 3) = k * (k + 3) + (2 * k + 4) := by ring
        have hmul_eq : (k + 1) * (algCore_monoVars base).length =
            k * (algCore_monoVars base).length + (algCore_monoVars base).length := by ring
        omega
      · rw [hstep_eq]
        intro q hq
        rcases hih.2.2.1 q hq with hq3 | hq_sz
        · rcases List.mem_append.mp hq3 with hq2 | hq_diff
          · rcases hmul.2.1 q hq2 with hq1 | hq_m
            · rcases List.mem_append.mp hq1 with hq0 | hq_b
              · exact Or.inl hq0
              · rw [List.mem_singleton] at hq_b; rw [hq_b]; exact Or.inr hb_sz
            · rw [hacc1_get] at hq_m; exact Or.inr (le_trans hq_m hb_sz)
          · rw [List.mem_singleton] at hq_diff; rw [hq_diff]; exact Or.inr hdiff_sz
        · exact Or.inr hq_sz
      · rw [hres_eq, hstep_eq]; exact hih.2.2.2.1
      · rw [hres_eq, hstep_eq]; exact hih.2.2.2.2

private theorem algCore_coord_le_monoVars {n : Nat} (μ : Fin n →₀ Nat) (v : Fin n) :
    μ v ≤ (algCore_monoVars μ).length := by
  rw [algCore_monoVars_length, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)

private noncomputable def algCore_clampOn {n : Nat} (τ : Fin n →₀ Nat) : List (Fin n) → Fin n →₀ Nat
  | [] => τ
  | v :: vs =>
      let cur := algCore_clampOn τ vs
      Finsupp.update cur v (min (cur v) 1)

private theorem algCore_clampOn_monoVars_le {n : Nat} (τ : Fin n →₀ Nat) :
    ∀ vs : List (Fin n),
      (algCore_monoVars (algCore_clampOn τ vs)).length ≤ (algCore_monoVars τ).length := by
  intro vs
  induction vs with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
      refine le_trans ?_ ih
      rw [algCore_monoVars_length, algCore_monoVars_length,
        Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
      apply Finset.sum_le_sum
      intro i _
      dsimp only [algCore_clampOn]
      rw [Finsupp.coe_update]
      by_cases hiv : i = v
      · subst hiv
        rw [Function.update_self]
        exact Nat.min_le_left _ _
      · rw [Function.update_of_ne hiv]

private theorem algCore_clampOn_finRange {n : Nat} (τ : Fin n →₀ Nat) :
    algCore_clampOn τ (List.finRange n) = clampMono τ := by
  have hgen : ∀ (vs : List (Fin n)) (i : Fin n),
      (algCore_clampOn τ vs) i = if i ∈ vs then min (τ i) 1 else τ i := by
    intro vs i
    induction vs with
    | nil => simp [algCore_clampOn]
    | cons v vs ih =>
        dsimp only [algCore_clampOn]
        rw [Finsupp.coe_update]
        by_cases hiv : i = v
        · subst hiv
          rw [Function.update_self, ih]
          by_cases hmem : i ∈ vs <;> simp [hmem]
        · rw [Function.update_of_ne hiv, ih]
          simp [hiv]
  ext i
  rw [hgen (List.finRange n) i]
  simp only [List.mem_finRange, ↓reduceIte, clampMono_apply, Nat.min_def]
  split_ifs <;> omega

private noncomputable def algCore_pcEmitReduceOn {R : Type} [CommRing R] {n : Nat}
    (τ : Fin n →₀ Nat) : List (Fin n) → Nat → Nat → List (PCStep R n) × Nat
  | [], diffIdx, _ => ([], diffIdx)
  | v :: vs, diffIdx, nextIdx =>
      let r1 := algCore_pcEmitReduceOn (R := R) τ vs diffIdx nextIdx
      let cur := algCore_clampOn τ vs
      let base := Finsupp.update cur v (min (cur v) 1)
      let k := cur v - 1
      let r2 := algCore_pcEmitReduceVar (R := R) v base k r1.2 (nextIdx + r1.1.length)
      (r1.1 ++ r2.1, r2.2)

private theorem algCore_pcEmitReduceOn_spec {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (τ : Fin n →₀ Nat) :
    ∀ (vs : List (Fin n)) (acc : List (MvPolynomial (Fin n) R)) (diffIdx : Nat),
      diffIdx < acc.length →
      acc.getD diffIdx 0 = MvPolynomial.monomial τ (1 : R) - MvPolynomial.monomial τ 1 →
      let res := algCore_pcEmitReduceOn τ vs diffIdx acc.length
      let out := pcLinesAux axioms acc res.1
      out.length = acc.length + res.1.length ∧
      out.length ≤
        acc.length + vs.length * (2 * (algCore_monoVars τ).length * (algCore_monoVars τ).length +
          3 * (algCore_monoVars τ).length) ∧
      (∀ q ∈ out, q ∈ acc ∨ polySize q ≤ 2) ∧
      res.2 < out.length ∧
      out.getD res.2 0 =
        MvPolynomial.monomial τ (1 : R) - MvPolynomial.monomial (algCore_clampOn τ vs) 1 := by
  intro vs
  induction vs with
  | nil =>
      intro acc diffIdx hdiff heq
      simp only [algCore_pcEmitReduceOn, List.length_nil, Nat.zero_mul, Nat.add_zero]
      exact ⟨rfl, Nat.le_refl _, fun q hq => Or.inl hq, hdiff, heq⟩
  | cons v vs ih =>
      intro acc diffIdx hdiff heq
      have h1 := ih acc diffIdx hdiff heq
      let r1 := algCore_pcEmitReduceOn (R := R) τ vs diffIdx acc.length
      let acc1 := pcLinesAux axioms acc r1.1
      let cur := algCore_clampOn τ vs
      let base := Finsupp.update cur v (min (cur v) 1)
      let k := cur v - 1
      have hacc1_len : acc.length + r1.1.length = acc1.length := h1.1.symm
      have hbase_v : 0 < k → 1 ≤ base v := by
        intro hk
        dsimp only [base, k]
        rw [Finsupp.coe_update, Function.update_self]
        omega
      have hbase_add : base + Finsupp.single v k = cur := by
        ext i
        dsimp only [base, k]
        rw [Finsupp.add_apply, Finsupp.coe_update, Finsupp.single_apply]
        by_cases hiv : i = v
        · subst hiv
          simp only [Function.update_self, ↓reduceIte, Nat.min_def]
          split_ifs <;> omega
        · have hvi : v ≠ i := Ne.symm hiv
          simp only [Function.update_of_ne hiv, hvi, ↓reduceIte, add_zero]
      have hdiff1 : acc1.getD r1.2 0 =
          MvPolynomial.monomial τ (1 : R) - MvPolynomial.monomial (base + Finsupp.single v k) 1 := by
        rw [hbase_add]
        exact h1.2.2.2.2
      have h2 := algCore_pcEmitReduceVar_spec axioms τ base v k hbase_v acc1 r1.2 h1.2.2.2.1 hdiff1
      dsimp only [algCore_pcEmitReduceOn]
      rw [pcLinesAux_append]
      change (pcLinesAux axioms acc1
        (algCore_pcEmitReduceVar (R := R) v base k r1.2 (acc.length + r1.1.length)).1).length = _ ∧ _ ∧ _
      rw [hacc1_len]
      let D := (algCore_monoVars τ).length
      have hk_le : k ≤ D := by
        have hcv := algCore_coord_le_monoVars cur v
        have hcl := algCore_clampOn_monoVars_le τ vs
        dsimp only [k, D, cur] at hcv hcl ⊢
        omega
      have hbase_le : (algCore_monoVars base).length ≤ D :=
        algCore_clampOn_monoVars_le τ (v :: vs)
      have hlen_out :
          (pcLinesAux axioms acc1 (algCore_pcEmitReduceVar (R := R) v base k r1.2 acc1.length).1).length =
            acc.length +
              (r1.1 ++ (algCore_pcEmitReduceVar (R := R) v base k r1.2 acc1.length).1).length := by
        rw [pcLinesAux_length_eq, ← hacc1_len, List.length_append, Nat.add_assoc]
      refine ⟨hlen_out, ?_, ?_, h2.2.2.2.1, h2.2.2.2.2⟩
      · have hlen1 := h1.2.1
        have hlen2 := h2.2.1
        have hmul1 : k * (algCore_monoVars base).length ≤ D * D := Nat.mul_le_mul hk_le hbase_le
        have hmul2 : k * (k + 3) ≤ D * (D + 3) :=
          Nat.mul_le_mul hk_le (Nat.add_le_add_right hk_le 3)
        have hstep : k * (algCore_monoVars base).length + k * (k + 3) ≤ 2 * D * D + 3 * D := by
          calc k * (algCore_monoVars base).length + k * (k + 3)
              ≤ D * D + D * (D + 3) := Nat.add_le_add hmul1 hmul2
            _ = 2 * D * D + 3 * D := by ring
        rw [List.length_cons, Nat.succ_mul]
        change (pcLinesAux axioms acc1
          (algCore_pcEmitReduceVar (R := R) v base k r1.2 acc1.length).1).length ≤ _
        have hsum_le : (pcLinesAux axioms acc1
            (algCore_pcEmitReduceVar (R := R) v base k r1.2 acc1.length).1).length ≤
            acc1.length + (2 * D * D + 3 * D) :=
          le_trans hlen2 (by omega)
        dsimp only [D] at hsum_le
        calc (pcLinesAux axioms acc1
                (algCore_pcEmitReduceVar (R := R) v base k r1.2 acc1.length).1).length
            ≤ acc1.length + (2 * (algCore_monoVars τ).length * (algCore_monoVars τ).length +
                3 * (algCore_monoVars τ).length) := hsum_le
          _ ≤ acc.length + vs.length * (2 * (algCore_monoVars τ).length * (algCore_monoVars τ).length +
                3 * (algCore_monoVars τ).length) +
              (2 * (algCore_monoVars τ).length * (algCore_monoVars τ).length +
                3 * (algCore_monoVars τ).length) := Nat.add_le_add_right hlen1 _
          _ = acc.length + (vs.length * (2 * (algCore_monoVars τ).length * (algCore_monoVars τ).length +
                3 * (algCore_monoVars τ).length) +
              (2 * (algCore_monoVars τ).length * (algCore_monoVars τ).length +
                3 * (algCore_monoVars τ).length)) := Nat.add_assoc _ _ _
      · intro q hq
        rcases h2.2.2.1 q hq with hq1 | hq_sz
        · exact h1.2.2.1 q hq1
        · exact Or.inr hq_sz

private noncomputable def algCore_pcEmitReduceDiff {R : Type} [CommRing R] {n : Nat}
    (τ : Fin n →₀ Nat) (nextIdx : Nat) : List (PCStep R n) × Nat :=
  let r := algCore_pcEmitReduceOn τ (List.finRange n) nextIdx (nextIdx + 1)
  (.lincomb 0 0 0 0 :: r.1, r.2)

private theorem algCore_pcEmitReduceDiff_spec {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R))
    (τ : Fin n →₀ Nat) :
    let res := algCore_pcEmitReduceDiff τ acc.length
    let out := pcLinesAux axioms acc res.1
    out.length ≤
      acc.length + 1 + n * (2 * (algCore_monoVars τ).length * (algCore_monoVars τ).length +
        3 * (algCore_monoVars τ).length) ∧
    (∀ q ∈ out, q ∈ acc ∨ polySize q ≤ 2) ∧
    res.2 < out.length ∧
    out.getD res.2 0 =
      MvPolynomial.monomial τ (1 : R) - MvPolynomial.monomial (clampMono τ) 1 := by
  let acc1 := acc ++ [(0 : MvPolynomial (Fin n) R)]
  have hacc1_len : acc1.length = acc.length + 1 := by simp [acc1]
  have hacc1_get : acc1.getD acc.length 0 =
      MvPolynomial.monomial τ (1 : R) - MvPolynomial.monomial τ 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, sub_self]
  have hsub := algCore_pcEmitReduceOn_spec axioms τ (List.finRange n) acc1 acc.length
    (by simp [acc1]) hacc1_get
  dsimp only [algCore_pcEmitReduceDiff, pcLinesAux, pcEvalStep]
  have h0_eq : (0 : R) • acc.getD 0 0 + (0 : R) • acc.getD 0 0 = 0 := by simp
  simp only [h0_eq]
  have hacc1_eq : acc ++ [(0 : MvPolynomial (Fin n) R)] = acc1 := rfl
  rw [hacc1_eq, ← hacc1_len]
  refine ⟨?_, ?_, hsub.2.2.2.1, hsub.2.2.2.2.symm ▸ ?_⟩
  · have hlen := hsub.2.1
    rw [List.length_finRange] at hlen
    omega
  · intro q hq
    rcases hsub.2.2.1 q hq with hq1 | hq_sz
    · rcases List.mem_append.mp hq1 with hq0 | hq_zero
      · exact Or.inl hq0
      · rw [List.mem_singleton] at hq_zero; rw [hq_zero]; exact Or.inr (by simp [polySize])
    · exact Or.inr hq_sz
  · rw [algCore_clampOn_finRange]

/-- Emit `PC` steps adding `(p.coeff μ • X^μ) * line axIdx` onto `line sumIdx` for each
monomial `μ ∈ μs`. -/
noncomputable def algCore_pcEmitTermList {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) (axIdx : Nat) :
    List (Fin n →₀ Nat) → Nat → Nat → List (PCStep R n) × Nat
  | [], sumIdx, _ => ([], sumIdx)
  | μ :: μs, sumIdx, nextIdx =>
      let vs := algCore_monoVars μ
      let stMul := algCore_pcEmitScaledMul (p.coeff μ) axIdx nextIdx vs
      let mulIdx := nextIdx + vs.length
      let newSumIdx := mulIdx + 1
      let recRes := algCore_pcEmitTermList p axIdx μs newSumIdx (newSumIdx + 1)
      (stMul ++ [.lincomb 1 sumIdx 1 mulIdx] ++ recRes.1, recRes.2)

/-- Specification of `algCore_pcEmitTermList` for arbitrary total-degree bound `D` on `p`. -/
theorem algCore_pcEmitTermList_spec {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (p f : MvPolynomial (Fin n) R) (axIdx D : Nat)
    (hp_deg : polyDeg p ≤ D) :
    ∀ (μs : List (Fin n →₀ Nat)),
      (∀ μ ∈ μs, μ ∈ p.support) →
      ∀ (acc : List (MvPolynomial (Fin n) R)) (sumIdx : Nat) (baseSum : MvPolynomial (Fin n) R),
      axIdx < acc.length →
      sumIdx < acc.length →
      acc.getD axIdx 0 = f →
      acc.getD sumIdx 0 = baseSum →
      let res := algCore_pcEmitTermList p axIdx μs sumIdx acc.length
      let out := pcLinesAux axioms acc res.1
      out.length ≤ acc.length + μs.length * (D + 2) ∧
      (∀ q ∈ out, q ∈ acc ∨ ∃ (t : MvPolynomial (Fin n) R),
        polySize q ≤ max (polySize f) (polySize t) ∧
        (polySize t ≤ polySize baseSum + μs.length * polySize f)) ∧
      res.2 < out.length ∧
      out.getD res.2 0 =
        baseSum + (μs.map fun μ => MvPolynomial.monomial μ (p.coeff μ) * f).sum := by
  intro μs
  induction μs with
  | nil =>
      intro _ acc sumIdx baseSum _ hsum _ hsum_eq
      simp only [algCore_pcEmitTermList, List.length_nil, Nat.zero_mul, List.map_nil, List.sum_nil,
        add_zero]
      exact ⟨Nat.le_refl _, fun q hq => Or.inl hq, hsum, hsum_eq⟩
  | cons μ μs ih =>
      intro hsub acc sumIdx baseSum hax hsum hax_eq hsum_eq
      let vs := algCore_monoVars μ
      have hμ_mem : μ ∈ p.support := hsub μ List.mem_cons_self
      have hvs_len : vs.length ≤ D := by
        dsimp only [vs]
        rw [algCore_monoVars_length]
        exact le_trans (Finset.le_sup (f := fun ν : Fin n →₀ Nat => ν.sum fun _ k => k) hμ_mem)
          hp_deg
      have hmul := algCore_pcEmitScaledMul_spec axioms acc (p.coeff μ) axIdx vs
      let acc1 := pcLinesAux axioms acc (algCore_pcEmitScaledMul (p.coeff μ) axIdx acc.length vs)
      have hacc1_len : acc1.length = acc.length + 1 + vs.length := hmul.1
      let mulIdx := acc.length + vs.length
      have hmul_lt : mulIdx < acc1.length := by dsimp only [mulIdx]; omega
      have hmul_val : acc1.getD mulIdx 0 = MvPolynomial.monomial μ (p.coeff μ) * f := by
        rw [hmul.2.2, hax_eq, ← algCore_mono_eq_vars_prod μ, ← smul_mul_assoc,
          MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hsum_pres : acc1.getD sumIdx 0 = baseSum := by
        rw [pcLinesAux_getD_lt axioms acc _ sumIdx hsum, hsum_eq]
      have hax_pres : acc1.getD axIdx 0 = f := by
        rw [pcLinesAux_getD_lt axioms acc _ axIdx hax, hax_eq]
      let nextSum := baseSum + MvPolynomial.monomial μ (p.coeff μ) * f
      let acc2 := acc1 ++ [nextSum]
      have hnextSum_eq : acc1.getD sumIdx 0 + acc1.getD mulIdx 0 = nextSum := by
        rw [hsum_pres, hmul_val]
      let newSumIdx := mulIdx + 1
      have hacc2_len : acc2.length = newSumIdx + 1 := by
        dsimp only [acc2, newSumIdx, mulIdx]
        rw [List.length_append, List.length_singleton, hacc1_len]
        omega
      have hax2 : axIdx < acc2.length := by simp [acc2]; omega
      have hsum2 : newSumIdx < acc2.length := by omega
      have hax2_eq : acc2.getD axIdx 0 = f := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD, hax_pres]
      have hsum2_eq : acc2.getD newSumIdx 0 = nextSum := by
        have heq : acc1.length = newSumIdx := by dsimp only [newSumIdx, mulIdx]; rw [hacc1_len]; omega
        rw [← heq, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hih := ih (fun ν hν => hsub ν (List.mem_cons_of_mem _ hν)) acc2 newSumIdx nextSum
        hax2 hsum2 hax2_eq hsum2_eq
      dsimp only [algCore_pcEmitTermList]
      rw [pcLinesAux_append]
      have hstep12 :
          pcLinesAux axioms acc
            (algCore_pcEmitScaledMul (p.coeff μ) axIdx acc.length vs ++ [.lincomb 1 sumIdx 1 mulIdx]) =
              acc2 := by
        rw [pcLinesAux_append]
        change pcLinesAux axioms acc1 [.lincomb 1 sumIdx 1 mulIdx] = acc2
        simp only [pcLinesAux, pcEvalStep, one_smul, hnextSum_eq, acc2]
      change (pcLinesAux axioms _ _).length ≤ _ ∧ _ ∧ _
      have hacc2_eq : acc2.length = acc.length + (algCore_monoVars μ).length + 1 + 1 := by
        dsimp only [newSumIdx, mulIdx, vs] at hacc2_len
        exact hacc2_len
      rw [hstep12, ← hacc2_eq]
      have hnextSum_sz : polySize nextSum ≤ polySize baseSum + polySize f := by
        dsimp only [nextSum]
        have hm_sz : polySize (MvPolynomial.monomial μ (p.coeff μ) * f) ≤ polySize f := by
          refine le_trans (polySize_mul_le _ f) ?_
          have h1 : polySize (MvPolynomial.monomial μ (p.coeff μ)) ≤ 1 :=
            le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)
          calc polySize (MvPolynomial.monomial μ (p.coeff μ)) * polySize f
              ≤ 1 * polySize f := Nat.mul_le_mul_right (polySize f) h1
            _ = polySize f := Nat.one_mul _
        exact le_trans (polySize_add_le _ _) (Nat.add_le_add_left hm_sz _)
      refine ⟨?_, ?_, hih.2.2.1, ?_⟩
      · have hlen := hih.1
        dsimp only [newSumIdx, mulIdx, vs] at hlen hacc2_len
        dsimp only [vs] at hvs_len
        rw [List.length_cons, Nat.succ_mul]
        omega
      · intro q hq
        rcases hih.2.1 q hq with hq2 | ⟨t, hqt, ht_sz⟩
        · rcases List.mem_append.mp hq2 with hq1 | hq_ns
          · rcases hmul.2.1 q hq1 with hq0 | hq_sz
            · exact Or.inl hq0
            · rw [hax_eq] at hq_sz
              refine Or.inr ⟨0, le_trans hq_sz (le_max_left _ _), Nat.zero_le _⟩
          · rw [List.mem_singleton] at hq_ns; rw [hq_ns]
            refine Or.inr ⟨nextSum, le_max_right _ _, by rw [List.length_cons, Nat.succ_mul]; omega⟩
        · refine Or.inr ⟨t, hqt, ?_⟩
          rw [List.length_cons, Nat.succ_mul]
          omega
      · rw [hih.2.2.2]
        simp [nextSum, List.map_cons, List.sum_cons, add_assoc]

private theorem algCore_list_sum_le_sum {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x List.mem_cons_self)
        (ih fun a ha => h a (List.mem_cons_of_mem x ha))

private theorem algCore_list_sum_map_mul_right {α R : Type} [Semiring R]
    (xs : List α) (f : α → R) (c : R) :
    (xs.map fun x => f x * c).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

private theorem algCore_finset_toList_sum {α M : Type} [AddCommMonoid M]
    (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  dsimp only [Finset.toList]
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
  rfl

private theorem algCore_cnf_length_le_cnfSize {n : Nat} :
    ∀ (cnf : CNF n), cnf.length ≤ cnfSize cnf
  | [] => by simp [cnfSize]
  | c :: cs => by
      have ih := algCore_cnf_length_le_cnfSize cs
      change cs.length + 1 ≤ c.length + 1 + cnfSize cs
      omega

private def algCore_mapFinEquiv {α β : Type} (f : α → β) (xs : List α) :
    Fin (xs.map f).length ≃ Fin xs.length where
  toFun j := ⟨j.val, by simpa using j.isLt⟩
  invFun j := ⟨j.val, by simp⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl

/-- **`PC` `p`-simulates `NS` over any nontrivial commutative ring `R`:**
every `AlgNSRefutation R (cnf.map (clausePoly R))` compiles constructively into a `PCProof` of
size polynomial in `π.size + cnfSize cnf + n + 2`. -/
theorem pc_p_simulates_algNS (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (pcCNFSystem R) (algNSCNFSystem R) := by
  refine ⟨32, 5, fun {n cnf} π => ?_⟩
  change AlgNSRefutation R (cnf.map (clausePoly R)) at π
  let axioms := cnf.map (clausePoly R)
  -- Phase 1: emit `T := ∑ j, mlPoly p_j * clausePoly R cnf[j]`
  let phase1Step :
      ∀ (js : List (Fin cnf.length)) (acc : List (MvPolynomial (Fin n) R))
        (sumIdx : Nat) (curPoly : MvPolynomial (Fin n) R),
        sumIdx < acc.length →
        acc.getD sumIdx 0 = curPoly →
        ∃ (st1 : List (PCStep R n)),
          let out := pcLinesAux axioms acc st1
          out.length ≤ acc.length + js.length + (js.map fun j =>
            let pj := π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)
            let fj := clausePoly R cnf[j.val]
            if mlPoly pj = 0 ∨ fj = 0 then 0 else (mlPoly pj).support.card * (n + 2)).sum ∧
          (∀ q ∈ out, q ∈ acc ∨
            polySize q ≤ polySize curPoly + (js.map fun j =>
              polySize (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
                polySize (clausePoly R cnf[j.val])).sum) ∧
          ∃ sumIdx' < out.length,
            out.getD sumIdx' 0 = curPoly + (js.map fun j =>
              mlPoly (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
                clausePoly R cnf[j.val]).sum := by
    intro js
    induction js with
    | nil =>
        intro acc sumIdx curPoly hsum heq
        refine ⟨[], Nat.le_refl _, fun q hq => Or.inl hq, sumIdx, hsum, ?_⟩
        simp only [pcLinesAux, List.map_nil, List.sum_nil, add_zero]
        exact heq
    | cons j js ih =>
        intro acc sumIdx curPoly hsum heq
        let pj := π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)
        let fj := clausePoly R cnf[j.val]
        by_cases hp0 : mlPoly pj = 0 ∨ fj = 0
        · obtain ⟨st1, hlen1, hsz1, sIdx, hs_lt, hs_eq⟩ := ih acc sumIdx curPoly hsum heq
          refine ⟨st1, ?_, ?_, sIdx, hs_lt, ?_⟩
          · have h0 :
                (let pj1 := π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)
                 let fj1 := clausePoly R cnf[j.val]
                 if mlPoly pj1 = 0 ∨ fj1 = 0 then 0 else (mlPoly pj1).support.card * (n + 2)) = 0 := by
              change (if mlPoly pj = 0 ∨ fj = 0 then 0 else (mlPoly pj).support.card * (n + 2)) = 0
              split_ifs
              rfl
            rw [List.length_cons, List.map_cons, List.sum_cons, h0]
            omega
          · intro q hq
            rcases hsz1 q hq with hq0 | hq_b
            · exact Or.inl hq0
            · refine Or.inr (le_trans hq_b ?_)
              simp only [List.map_cons, List.sum_cons]; omega
          · rw [hs_eq]
            have h0 : mlPoly pj * fj = 0 := by rcases hp0 with h | h <;> simp [h]
            simp [pj, fj, h0]
        · have hp0' : mlPoly pj ≠ 0 := fun h => hp0 (Or.inl h)
          have hfj0' : fj ≠ 0 := fun h => hp0 (Or.inr h)
          have hpj_nz : pj ≠ 0 := fun h => hp0' (by simp [h])
          have hpj_sz : 1 ≤ polySize pj := (MvPolynomial.support_nonempty.mpr hpj_nz).card_pos
          have hfj_sz : 1 ≤ polySize fj := (MvPolynomial.support_nonempty.mpr hfj0').card_pos
          let mlpj := mlPoly pj
          let μs := mlpj.support.toList
          let axIdx := acc.length
          let acc1 := acc ++ [fj]
          have hax1 : axIdx < acc1.length := by simp [acc1, axIdx]
          have hsum1 : sumIdx < acc1.length := by simp [acc1]; omega
          have hax1_eq : acc1.getD axIdx 0 = fj := by
            simp only [acc1, axIdx, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
          have hsum1_eq : acc1.getD sumIdx 0 = curPoly := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hsum,
              ← List.getD_eq_getElem?_getD, heq]
          have ht := algCore_pcEmitTermList_spec axioms mlpj fj axIdx n (mlPoly_support_deg_le pj)
            μs (fun μ hμ => Finset.mem_toList.mp hμ) acc1 sumIdx curPoly
            hax1 hsum1 hax1_eq hsum1_eq
          let stTerm := (algCore_pcEmitTermList mlpj axIdx μs sumIdx acc1.length).1
          let sumIdx1 := (algCore_pcEmitTermList mlpj axIdx μs sumIdx acc1.length).2
          let acc2 := pcLinesAux axioms acc1 stTerm
          have hml_sum : (μs.map fun μ => MvPolynomial.monomial μ (mlpj.coeff μ) * fj).sum =
              mlpj * fj := by
            rw [algCore_list_sum_map_mul_right, algCore_finset_toList_sum, ← MvPolynomial.as_sum mlpj]
          let nextCur := curPoly + mlpj * fj
          have hs2_eq : acc2.getD sumIdx1 0 = nextCur := by
            rw [ht.2.2.2, hml_sum]
          obtain ⟨stRest, hlenR, hszR, sIdxFinal, hsFinal_lt, hsFinal_eq⟩ :=
            ih acc2 sumIdx1 nextCur ht.2.2.1 hs2_eq
          refine ⟨.axiomStep j.val :: (stTerm ++ stRest), ?_, ?_, sIdxFinal, ?_, ?_⟩
          · have hstep_ax : pcLinesAux axioms acc [.axiomStep j.val] = acc1 := by
              have hax_get : axioms.getD j.val 0 = fj := by
                dsimp only [axioms, fj]
                have hj' : j.val < (cnf.map (clausePoly R)).length := by simp
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
                  List.getElem_map]
              simp only [pcLinesAux, pcEvalStep, hax_get, acc1]
            change (pcLinesAux axioms acc ([.axiomStep j.val] ++ (stTerm ++ stRest))).length ≤ _
            rw [pcLinesAux_append, hstep_ax, pcLinesAux_append]
            have h1 := ht.1
            have h2 := hlenR
            have hμ_len : μs.length = mlpj.support.card := Finset.length_toList _
            have hacc1_len : acc1.length = acc.length + 1 := by simp [acc1]
            have hite :
                (let pj1 := π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)
                 let fj1 := clausePoly R cnf[j.val]
                 if mlPoly pj1 = 0 ∨ fj1 = 0 then 0 else (mlPoly pj1).support.card * (n + 2)) =
                  μs.length * (n + 2) := by
              change (if mlPoly pj = 0 ∨ fj = 0 then 0 else mlpj.support.card * (n + 2)) = _
              split_ifs
              exact congrArg (· * (n + 2)) hμ_len.symm
            rw [List.length_cons, List.map_cons, List.sum_cons, hite]
            change acc2.length ≤ acc1.length + μs.length * (n + 2) at h1
            change (pcLinesAux axioms acc2 stRest).length ≤ _
            omega
          · intro q hq
            have hstep_ax : pcLinesAux axioms acc [.axiomStep j.val] = acc1 := by
              have hax_get : axioms.getD j.val 0 = fj := by
                dsimp only [axioms, fj]
                have hj' : j.val < (cnf.map (clausePoly R)).length := by simp
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
                  List.getElem_map]
              simp only [pcLinesAux, pcEvalStep, hax_get, acc1]
            change q ∈ pcLinesAux axioms acc ([.axiomStep j.val] ++ (stTerm ++ stRest)) at hq
            rw [pcLinesAux_append, hstep_ax, pcLinesAux_append] at hq
            have hml_sz_le : μs.length ≤ polySize pj := by
              have hμ_len : μs.length = mlpj.support.card := Finset.length_toList _
              rw [hμ_len]
              exact polySize_mlPoly_le pj
            have hnext_sz : polySize nextCur ≤ polySize curPoly + polySize pj * polySize fj := by
              dsimp only [nextCur]
              refine le_trans (polySize_add_le _ _) ?_
              have hmul_le : polySize (mlpj * fj) ≤ polySize pj * polySize fj :=
                le_trans (polySize_mul_le mlpj fj)
                  (Nat.mul_le_mul_right (polySize fj) (polySize_mlPoly_le pj))
              omega
            rcases hszR q hq with hq2 | hq_rb
            · rcases ht.2.1 q hq2 with hq1 | ⟨t, hqt, ht_sz⟩
              · rcases List.mem_append.mp hq1 with hq0 | hq_fj
                · exact Or.inl hq0
                · rw [List.mem_singleton] at hq_fj; rw [hq_fj]
                  refine Or.inr ?_
                  have hfj_le : polySize fj ≤ polySize pj * polySize fj := by
                    calc polySize fj = 1 * polySize fj := (Nat.one_mul _).symm
                      _ ≤ polySize pj * polySize fj := Nat.mul_le_mul_right _ hpj_sz
                  dsimp only [pj, fj] at hfj_le ⊢
                  simp only [List.map_cons, List.sum_cons]
                  omega
              · refine Or.inr ?_
                have h1 : polySize fj ≤ polySize pj * polySize fj := by
                  calc polySize fj = 1 * polySize fj := (Nat.one_mul _).symm
                    _ ≤ polySize pj * polySize fj := Nat.mul_le_mul_right _ hpj_sz
                have h2 : μs.length * polySize fj ≤ polySize pj * polySize fj :=
                  Nat.mul_le_mul_right _ hml_sz_le
                dsimp only [pj, fj] at h1 h2 hnext_sz ht_sz hqt
                simp only [List.map_cons, List.sum_cons]
                omega
            · refine Or.inr ?_
              dsimp only [pj, fj] at hnext_sz
              simp only [List.map_cons, List.sum_cons]
              omega
          · have hstep_ax : pcLinesAux axioms acc [.axiomStep j.val] = acc1 := by
              have hax_get : axioms.getD j.val 0 = fj := by
                dsimp only [axioms, fj]
                have hj' : j.val < (cnf.map (clausePoly R)).length := by simp
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
                  List.getElem_map]
              simp only [pcLinesAux, pcEvalStep, hax_get, acc1]
            change sIdxFinal < (pcLinesAux axioms acc ([.axiomStep j.val] ++ (stTerm ++ stRest))).length
            rw [pcLinesAux_append, hstep_ax, pcLinesAux_append]
            exact hsFinal_lt
          · have hstep_ax : pcLinesAux axioms acc [.axiomStep j.val] = acc1 := by
              have hax_get : axioms.getD j.val 0 = fj := by
                dsimp only [axioms, fj]
                have hj' : j.val < (cnf.map (clausePoly R)).length := by simp
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
                  List.getElem_map]
              simp only [pcLinesAux, pcEvalStep, hax_get, acc1]
            change (pcLinesAux axioms acc ([.axiomStep j.val] ++ (stTerm ++ stRest))).getD sIdxFinal 0 = _
            rw [pcLinesAux_append, hstep_ax, pcLinesAux_append, hsFinal_eq]
            simp only [nextCur, List.map_cons, List.sum_cons, add_assoc]
            rfl
  -- Combine Phase 1 & Phase 2
  obtain ⟨st1, hlen1, hsz1, sumIdx1, hsum1_lt, hsum1_eq⟩ :=
    phase1Step (List.finRange cnf.length) [0] 0 0 (by simp) rfl
  let acc1 := pcLinesAux axioms [0] st1
  let T : MvPolynomial (Fin n) R :=
    ((List.finRange cnf.length).map fun j =>
      mlPoly (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
        clausePoly R cnf[j.val]).sum
  have hT_eq : acc1.getD sumIdx1 0 = T := by
    rw [hsum1_eq, zero_add]
  have hT_ml : mlPoly T = 1 := by
    have h1 := congrArg mlPoly π.sum_eq_one
    rw [mlPoly_add, mlPoly_sum, mlPoly_sum, mlPoly_one] at h1
    have hbool0 :
        (∑ i : Fin n, mlPoly (π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i))) = 0 :=
      Finset.sum_eq_zero fun i _ => mlPoly_mul_boolAx (π.boolPolys i) i
    rw [hbool0, add_zero] at h1
    dsimp only [T]
    rw [← h1]
    have hsum_fin : (List.finRange cnf.length).map
        (fun j =>
          mlPoly (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
            clausePoly R cnf[j.val]) =
        (List.finRange cnf.length).map
          (fun j : Fin cnf.length =>
            mlPoly (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
              axioms[j.val]'(by dsimp only [axioms]; simp)) := by
      apply List.map_congr_left
      intro j _
      simp [axioms]
    have hfin_sum : ((List.finRange cnf.length).map fun j : Fin cnf.length =>
          mlPoly (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
            axioms[j.val]'(by dsimp only [axioms]; simp)).sum =
        ∑ j : Fin cnf.length,
          mlPoly (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
            axioms[j.val]'(by dsimp only [axioms]; simp) := by
      rw [Fin.sum_univ_def]
    rw [hsum_fin, hfin_sum, mlPoly_sum]
    refine Fintype.sum_equiv (algCore_mapFinEquiv (clausePoly R) cnf).symm _ _ ?_
    intro j
    rw [← mlPoly_mul_left]
    dsimp only [algCore_mapFinEquiv, axioms]
    simp [List.getElem_map]
  have hT_deg : ∀ τ ∈ T.support, (algCore_monoVars τ).length ≤ n + cnfSize cnf := by
    intro τ hτ
    dsimp only [T] at hτ
    have hτ_fin : τ ∈ (∑ j : Fin cnf.length,
        mlPoly (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
          clausePoly R cnf[j.val]).support := by
      rwa [Fin.sum_univ_def]
    rcases Finset.mem_biUnion.mp (Finset.mem_of_subset MvPolynomial.support_sum hτ_fin) with
      ⟨j, _, hτj⟩
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hτj) with ⟨μ, hμ, ν, hν, rfl⟩
    rw [algCore_monoVars_length, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      ← algCore_monoVars_length, ← algCore_monoVars_length]
    have hd_μ : (algCore_monoVars μ).length ≤ n := by
      rw [algCore_monoVars_length]
      exact le_trans (Finset.le_sup (f := fun σ : Fin n →₀ Nat => σ.sum fun _ k => k) hμ)
        (mlPoly_support_deg_le _)
    have hd_ν : (algCore_monoVars ν).length ≤ cnfSize cnf := by
      rw [algCore_monoVars_length]
      have hd_cl := le_trans (Finset.le_sup (f := fun σ : Fin n →₀ Nat => σ.sum fun _ k => k) hν)
        (polyDeg_clausePoly_le R cnf[j.val])
      have hlen_c := length_lt_cnfSize (List.getElem_mem j.isLt)
      omega
    omega
  have hT_sz : polySize T ≤ π.size := by
    dsimp only [AlgNSRefutation.size]
    have hsum_fin : T = ∑ j : Fin cnf.length,
        mlPoly (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
          clausePoly R cnf[j.val] := by
      dsimp only [T]; rw [Fin.sum_univ_def]
    rw [hsum_fin]
    refine le_trans (polySize_sum_le Finset.univ _) ?_
    have hsum_axioms :
        (∑ j : Fin axioms.length,
          polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize axioms[j.val]) =
        ∑ j : Fin cnf.length,
          polySize (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
            polySize (clausePoly R cnf[j.val]) := by
      refine Fintype.sum_equiv (algCore_mapFinEquiv (clausePoly R) cnf) _ _ ?_
      intro j
      dsimp only [algCore_mapFinEquiv, axioms]
      simp [List.getElem_map]
    have hstep_le :
        ∑ j : Fin cnf.length,
          polySize (mlPoly (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
            clausePoly R cnf[j.val]) ≤
        ∑ j : Fin cnf.length,
          polySize (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
            polySize (clausePoly R cnf[j.val]) := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine le_trans (polySize_mul_le _ _) ?_
      exact Nat.mul_le_mul_right _
        (polySize_mlPoly_le (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)))
    rw [← hsum_axioms] at hstep_le
    dsimp only [axioms] at hstep_le
    omega
  let redTerm (τ : Fin n →₀ Nat) : MvPolynomial (Fin n) R :=
    T.coeff τ • (MvPolynomial.monomial τ (1 : R) - MvPolynomial.monomial (clampMono τ) 1)
  have hpartial_sz : ∀ (done : List (Fin n →₀ Nat)),
      (∀ τ ∈ done, τ ∈ T.support) →
      polySize (T - (done.map redTerm).sum) ≤ 2 * polySize T := by
    intro done hdone
    let rem1 := T - (done.map fun τ => MvPolynomial.monomial τ (T.coeff τ)).sum
    let rem2 := (done.map fun τ => MvPolynomial.monomial (clampMono τ) (T.coeff τ)).sum
    have hsplit : T - (done.map redTerm).sum = rem1 + rem2 := by
      have hterm : ∀ τ : Fin n →₀ Nat,
          redTerm τ = MvPolynomial.monomial τ (T.coeff τ) - MvPolynomial.monomial (clampMono τ) (T.coeff τ) := by
        intro τ
        dsimp only [redTerm]
        rw [smul_sub, MvPolynomial.smul_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hsum_red : (done.map redTerm).sum =
          (done.map fun τ => MvPolynomial.monomial τ (T.coeff τ)).sum -
            (done.map fun τ => MvPolynomial.monomial (clampMono τ) (T.coeff τ)).sum := by
        clear hdone rem1 rem2
        induction done with
        | nil => simp
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, hterm, ih]
            ring
      dsimp only [rem1, rem2]
      rw [hsum_red]
      ring
    rw [hsplit]
    have h1_supp : rem1.support ⊆ T.support := by
      intro μ hμ
      have hrem : rem1.support ⊆
          T.support ∪ ((done.map fun τ => MvPolynomial.monomial τ (T.coeff τ)).sum).support := by
        dsimp only [rem1]
        rw [sub_eq_add_neg]
        intro x hx
        rcases Finset.mem_union.mp (MvPolynomial.support_add hx) with hT | hS
        · exact Finset.mem_union_left _ hT
        · have hsupp_neg : (-(done.map fun τ => MvPolynomial.monomial τ (T.coeff τ)).sum).support =
              ((done.map fun τ => MvPolynomial.monomial τ (T.coeff τ)).sum).support := by
            ext m; simp [MvPolynomial.mem_support_iff]
          rw [hsupp_neg] at hS
          exact Finset.mem_union_right _ hS
      rcases Finset.mem_union.mp (hrem hμ) with hμT | hμS
      · exact hμT
      · have hds : ∀ (ds : List (Fin n →₀ Nat)), (∀ τ ∈ ds, τ ∈ T.support) →
            μ ∈ (ds.map fun τ => MvPolynomial.monomial τ (T.coeff τ)).sum.support →
            μ ∈ T.support := by
          intro ds hds hmem
          induction ds with
          | nil => simp at hmem
          | cons x xs ih =>
              rw [List.map_cons, List.sum_cons] at hmem
              rcases Finset.mem_union.mp (MvPolynomial.support_add hmem) with hx | hxs
              · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hx)]
                exact hds x List.mem_cons_self
              · exact ih (fun y hy => hds y (List.mem_cons_of_mem x hy)) hxs
        exact hds done hdone hμS
    have h2_supp : rem2.support ⊆ T.support.image clampMono := by
      dsimp only [rem2]
      intro μ hμ
      have hds : ∀ (ds : List (Fin n →₀ Nat)), (∀ τ ∈ ds, τ ∈ T.support) →
          μ ∈ (ds.map fun τ => MvPolynomial.monomial (clampMono τ) (T.coeff τ)).sum.support →
          μ ∈ T.support.image clampMono := by
        intro ds hds hmem
        induction ds with
        | nil => simp at hmem
        | cons x xs ih =>
            rw [List.map_cons, List.sum_cons] at hmem
            rcases Finset.mem_union.mp (MvPolynomial.support_add hmem) with hx | hxs
            · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hx)]
              exact Finset.mem_image_of_mem clampMono (hds x List.mem_cons_self)
            · exact ih (fun y hy => hds y (List.mem_cons_of_mem x hy)) hxs
      exact hds done hdone hμ
    refine le_trans (polySize_add_le rem1 rem2) ?_
    have hc1 : polySize rem1 ≤ polySize T := Finset.card_le_card h1_supp
    have hc2 : polySize rem2 ≤ polySize T :=
      le_trans (Finset.card_le_card h2_supp) Finset.card_image_le
    omega
  let phase2Step :
      ∀ (τs done : List (Fin n →₀ Nat))
        (hsub : ∀ τ ∈ τs ++ done, τ ∈ T.support)
        (acc : List (MvPolynomial (Fin n) R)) (sumIdx : Nat),
        sumIdx < acc.length →
        acc.getD sumIdx 0 = T - (done.map redTerm).sum →
        ∃ (st2 : List (PCStep R n)),
          let out := pcLinesAux axioms acc st2
          out.length ≤ acc.length + τs.length *
            (2 + n * (2 * (n + cnfSize cnf) * (n + cnfSize cnf) + 3 * (n + cnfSize cnf))) ∧
          (∀ q ∈ out, q ∈ acc ∨ polySize q ≤ max (2 * polySize T) 2) ∧
          ∃ sumIdx' < out.length,
            out.getD sumIdx' 0 = T - ((τs ++ done).map redTerm).sum := by
    intro τs
    induction τs with
    | nil =>
        intro done _ acc sumIdx hsum heq
        exact ⟨[], by simp [pcLinesAux], fun q hq => Or.inl hq, sumIdx, hsum,
          by simpa [pcLinesAux] using heq⟩
    | cons τ rem ih =>
        intro done hsub acc sumIdx hsum heq
        have hτ_mem : τ ∈ T.support := hsub τ (by simp)
        have hdτ := hT_deg τ hτ_mem
        let r := algCore_pcEmitReduceDiff (R := R) τ acc.length
        have hr := algCore_pcEmitReduceDiff_spec axioms acc τ
        let acc1 := pcLinesAux axioms acc r.1
        have hdiff_lt : r.2 < acc1.length := hr.2.2.1
        have hdiff_val : acc1.getD r.2 0 =
            MvPolynomial.monomial τ (1 : R) - MvPolynomial.monomial (clampMono τ) 1 := hr.2.2.2
        have hsum1_val : acc1.getD sumIdx 0 = T - (done.map redTerm).sum := by
          rw [pcLinesAux_getD_lt axioms acc r.1 sumIdx hsum, heq]
        let nextSum := T - ((τ :: done).map redTerm).sum
        let acc2 := acc1 ++ [nextSum]
        have hnext_eq : (1 : R) • acc1.getD sumIdx 0 + (-T.coeff τ) • acc1.getD r.2 0 = nextSum := by
          rw [hsum1_val, hdiff_val]
          dsimp only [nextSum, redTerm]
          simp only [List.map_cons, List.sum_cons, one_smul, neg_smul]
          ring
        have hdone' : ∀ x ∈ τ :: done, x ∈ T.support := fun x hx =>
          hsub x (by simp at hx ⊢; rcases hx with rfl | hx; exact Or.inl rfl; exact Or.inr (Or.inr hx))
        have hnext_sz : polySize nextSum ≤ 2 * polySize T := hpartial_sz (τ :: done) hdone'
        have hsub' : ∀ x ∈ rem ++ (τ :: done), x ∈ T.support := fun x hx =>
          hsub x (by simp at hx ⊢; rcases hx with h | rfl | h <;> tauto)
        have hacc2_lt : acc1.length < acc2.length := by simp [acc2]
        have hacc2_eq : acc2.getD acc1.length 0 = nextSum := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        obtain ⟨stRest, hlenR, hszR, sIdxF, hsF_lt, hsF_eq⟩ :=
          ih (τ :: done) hsub' acc2 acc1.length hacc2_lt hacc2_eq
        refine ⟨r.1 ++ [.lincomb 1 sumIdx (-T.coeff τ) r.2] ++ stRest, ?_, ?_, sIdxF, ?_, ?_⟩
        · have hstep12 : pcLinesAux axioms acc (r.1 ++ [.lincomb 1 sumIdx (-T.coeff τ) r.2]) = acc2 := by
            rw [pcLinesAux_append]
            change pcLinesAux axioms acc1 [.lincomb 1 sumIdx (-T.coeff τ) r.2] = acc2
            simp only [pcLinesAux, pcEvalStep, hnext_eq, acc2]
          change (pcLinesAux axioms acc (r.1 ++ [.lincomb 1 sumIdx (-T.coeff τ) r.2] ++ stRest)).length ≤ _
          rw [pcLinesAux_append, hstep12]
          have h1 := hr.1
          have h2 := hlenR
          have hacc2_len : acc2.length = acc1.length + 1 := by simp [acc2]
          let D := (algCore_monoVars τ).length
          let M := n + cnfSize cnf
          have hsq1 : D * D ≤ M * M := Nat.mul_le_mul hdτ hdτ
          have hsq1' : 2 * D * D ≤ 2 * M * M := by
            calc 2 * D * D = 2 * (D * D) := by ring
              _ ≤ 2 * (M * M) := Nat.mul_le_mul_left 2 hsq1
              _ = 2 * M * M := by ring
          have hsq2 : 3 * D ≤ 3 * M := Nat.mul_le_mul_left 3 hdτ
          have hmul_n : n * (2 * D * D + 3 * D) ≤ n * (2 * M * M + 3 * M) :=
            Nat.mul_le_mul_left n (Nat.add_le_add hsq1' hsq2)
          dsimp only [D, M] at hmul_n
          rw [List.length_cons, Nat.succ_mul]
          change acc1.length ≤ _ at h1
          change _ ≤ _ at h2
          omega
        · intro q hq
          have hstep12 : pcLinesAux axioms acc (r.1 ++ [.lincomb 1 sumIdx (-T.coeff τ) r.2]) = acc2 := by
            rw [pcLinesAux_append]
            change pcLinesAux axioms acc1 [.lincomb 1 sumIdx (-T.coeff τ) r.2] = acc2
            simp only [pcLinesAux, pcEvalStep, hnext_eq, acc2]
          change q ∈ pcLinesAux axioms acc (r.1 ++ [.lincomb 1 sumIdx (-T.coeff τ) r.2] ++ stRest) at hq
          rw [pcLinesAux_append, hstep12] at hq
          rcases hszR q hq with hq2 | hq_sz
          · rcases List.mem_append.mp hq2 with hq1 | hq_ns
            · rcases hr.2.1 q hq1 with hq0 | hq_r
              · exact Or.inl hq0
              · exact Or.inr (le_trans hq_r (le_max_right _ _))
            · rw [List.mem_singleton] at hq_ns; rw [hq_ns]
              exact Or.inr (le_trans hnext_sz (le_max_left _ _))
          · exact Or.inr hq_sz
        · have hstep12 : pcLinesAux axioms acc (r.1 ++ [.lincomb 1 sumIdx (-T.coeff τ) r.2]) = acc2 := by
            rw [pcLinesAux_append]
            change pcLinesAux axioms acc1 [.lincomb 1 sumIdx (-T.coeff τ) r.2] = acc2
            simp only [pcLinesAux, pcEvalStep, hnext_eq, acc2]
          change sIdxF < (pcLinesAux axioms acc (r.1 ++ [.lincomb 1 sumIdx (-T.coeff τ) r.2] ++ stRest)).length
          rw [pcLinesAux_append, hstep12]
          exact hsF_lt
        · have hstep12 : pcLinesAux axioms acc (r.1 ++ [.lincomb 1 sumIdx (-T.coeff τ) r.2]) = acc2 := by
            rw [pcLinesAux_append]
            change pcLinesAux axioms acc1 [.lincomb 1 sumIdx (-T.coeff τ) r.2] = acc2
            simp only [pcLinesAux, pcEvalStep, hnext_eq, acc2]
          change (pcLinesAux axioms acc (r.1 ++ [.lincomb 1 sumIdx (-T.coeff τ) r.2] ++ stRest)).getD sIdxF 0 = _
          rw [pcLinesAux_append, hstep12, hsF_eq]
          have hmap_perm : ((rem ++ (τ :: done)).map redTerm).sum =
              (((τ :: rem) ++ done).map redTerm).sum := by
            simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
            ring
          rw [hmap_perm]
  obtain ⟨st2, hlen2, hsz2, finalIdx, hfin_lt, hfin_eq⟩ :=
    phase2Step T.support.toList [] (fun τ hτ => by simp only [List.append_nil, Finset.mem_toList] at hτ; exact hτ)
      acc1 sumIdx1 hsum1_lt (by simpa using hT_eq)
  let acc2 := pcLinesAux axioms acc1 st2
  have hfinal_one : acc2.getD finalIdx 0 = 1 := by
    rw [hfin_eq, List.append_nil, ← hT_ml, mlPoly_eq_sum]
    have hsum_red : (T.support.toList.map redTerm).sum =
        ∑ τ ∈ T.support, (MvPolynomial.monomial τ (T.coeff τ) - MvPolynomial.monomial (clampMono τ) (T.coeff τ)) := by
      have hcongr : T.support.toList.map redTerm =
          T.support.toList.map (fun τ =>
            MvPolynomial.monomial τ (T.coeff τ) - MvPolynomial.monomial (clampMono τ) (T.coeff τ)) := by
        apply List.map_congr_left
        intro τ _
        dsimp only [redTerm]
        rw [smul_sub, MvPolynomial.smul_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hcongr, algCore_finset_toList_sum]
    rw [hsum_red, Finset.sum_sub_distrib, ← MvPolynomial.as_sum T]
    ring
  let allSteps : List (PCStep R n) := [.lincomb 0 0 0 0] ++ st1 ++ st2 ++ [.lincomb 1 finalIdx 0 0]
  have hlines_0 : pcLinesAux axioms [] [.lincomb (0 : R) 0 0 0] = [0] := by
    simp [pcLinesAux, pcEvalStep]
  have hlines_eq : pcLines axioms allSteps = acc2 ++ [1] := by
    dsimp only [pcLines, allSteps]
    rw [pcLinesAux_append, pcLinesAux_append, pcLinesAux_append, hlines_0]
    change pcLinesAux axioms acc2 [.lincomb 1 finalIdx 0 0] = acc2 ++ [1]
    simp only [pcLinesAux, pcEvalStep, one_smul, zero_smul, add_zero, hfinal_one]
  refine ⟨⟨allSteps, ?_⟩, ?_⟩
  · rw [hlines_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  · change (⟨allSteps, _⟩ : PCProof R axioms).size ≤ 32 * (π.size + cnfSize cnf + n + 2) ^ 5
    dsimp only [PCProof.size]
    rw [hlines_eq]
    let Z := π.size + cnfSize cnf + n + 2
    have hnZ : n ≤ Z := by dsimp only [Z]; omega
    have hCZ : cnfSize cnf ≤ Z := by dsimp only [Z]; omega
    have hpZ : π.size ≤ Z := by dsimp only [Z]; omega
    have hZ2 : 2 ≤ Z := by dsimp only [Z]; omega
    have hlen_acc1 : acc1.length ≤ 2 * Z ^ 2 := by
      have h1 := hlen1
      dsimp only [acc1]
      have hax_map_le : ((List.finRange cnf.length).map fun j : Fin cnf.length =>
          let pj := π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)
          let fj := clausePoly R cnf[j.val]
          if mlPoly pj = 0 ∨ fj = 0 then 0 else (mlPoly pj).support.card * (n + 2)).sum ≤
          π.size * (n + 2) := by
        calc
          ((List.finRange cnf.length).map fun j : Fin cnf.length =>
              let pj := π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)
              let fj := clausePoly R cnf[j.val]
              if mlPoly pj = 0 ∨ fj = 0 then 0 else (mlPoly pj).support.card * (n + 2)).sum ≤
            ((List.finRange cnf.length).map fun j : Fin cnf.length =>
              polySize (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
                polySize (clausePoly R cnf[j.val]) * (n + 2)).sum := by
              refine algCore_list_sum_le_sum _ _ _ fun j _ => ?_
              dsimp only
              split_ifs with h0
              · exact Nat.zero_le _
              · apply Nat.mul_le_mul_right
                have hfj_nz : clausePoly R cnf[j.val] ≠ 0 := fun h => h0 (Or.inr h)
                have hfj_pos : 1 ≤ polySize (clausePoly R cnf[j.val]) :=
                  (MvPolynomial.support_nonempty.mpr hfj_nz).card_pos
                have hml := polySize_mlPoly_le
                  (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt))
                calc (mlPoly (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt))).support.card
                    ≤ polySize (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) := hml
                  _ = polySize (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) * 1 :=
                        (Nat.mul_one _).symm
                  _ ≤ polySize (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
                        polySize (clausePoly R cnf[j.val]) := Nat.mul_le_mul_left _ hfj_pos
          _ = ((List.finRange cnf.length).map fun j =>
                polySize (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
                  polySize (clausePoly R cnf[j.val])).sum * (n + 2) :=
              algCore_list_sum_map_mul_right _ _ _
          _ ≤ π.size * (n + 2) := by
              apply Nat.mul_le_mul_right
              have hfin : ((List.finRange cnf.length).map fun j =>
                  polySize (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
                    polySize (clausePoly R cnf[j.val])).sum =
                  ∑ j : Fin cnf.length,
                    polySize (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
                      polySize (clausePoly R cnf[j.val]) := by
                rw [Fin.sum_univ_def]
              have heq_sum : (∑ j : Fin cnf.length,
                  polySize (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
                    polySize (clausePoly R cnf[j.val])) =
                  ∑ j : Fin axioms.length,
                    polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
                      polySize axioms[j.val] := by
                refine Fintype.sum_equiv (algCore_mapFinEquiv (clausePoly R) cnf).symm _ _ ?_
                intro j
                dsimp only [algCore_mapFinEquiv, axioms]
                simp [List.getElem_map]
              rw [hfin, heq_sum]
              dsimp only [AlgNSRefutation.size, axioms]
              omega
      have hlen_c : cnf.length ≤ cnfSize cnf := algCore_cnf_length_le_cnfSize cnf
      have h_mul_bd : π.size * (n + 2) ≤ Z * Z := Nat.mul_le_mul hpZ (by dsimp only [Z]; omega)
      have hZ_le_ZZ : Z ≤ Z * Z := by
        calc Z = Z * 1 := (Nat.mul_one Z).symm
          _ ≤ Z * Z := Nat.mul_le_mul_left Z (by omega)
      have h1' : acc1.length ≤ 1 + cnf.length + π.size * (n + 2) := by
        simp only [List.length_singleton, List.length_finRange] at h1
        exact le_trans h1 (Nat.add_le_add_left hax_map_le _)
      calc acc1.length ≤ 1 + cnf.length + π.size * (n + 2) := h1'
        _ ≤ Z + Z * Z := by
            have h1c : 1 + cnf.length ≤ Z := by dsimp only [Z]; omega
            exact Nat.add_le_add h1c h_mul_bd
        _ ≤ Z * Z + Z * Z := Nat.add_le_add_right hZ_le_ZZ _
        _ = 2 * Z ^ 2 := by ring
    have hlen_acc2 : acc2.length ≤ 5 * Z ^ 4 := by
      have h2 := hlen2
      change acc2.length ≤ _ at h2
      have h_supp_len : T.support.toList.length ≤ Z := by
        rw [Finset.length_toList]; exact le_trans hT_sz hpZ
      have h_step_bd : 2 + n * (2 * (n + cnfSize cnf) * (n + cnfSize cnf) + 3 * (n + cnfSize cnf)) ≤
          4 * Z ^ 3 := by
        have hnc : n + cnfSize cnf ≤ Z := by dsimp only [Z]; omega
        have hnc2 : (n + cnfSize cnf) * (n + cnfSize cnf) ≤ Z * Z := Nat.mul_le_mul hnc hnc
        have hmul2 : 2 * (n + cnfSize cnf) * (n + cnfSize cnf) =
            2 * ((n + cnfSize cnf) * (n + cnfSize cnf)) := by ring
        have hlin : 2 * (n + cnfSize cnf) * (n + cnfSize cnf) + 3 * (n + cnfSize cnf) ≤
            2 * (Z * Z) + 3 * Z := by omega
        have hprod : n * (2 * (n + cnfSize cnf) * (n + cnfSize cnf) + 3 * (n + cnfSize cnf)) ≤
            Z * (2 * (Z * Z) + 3 * Z) := Nat.mul_le_mul hnZ hlin
        have hZZ : 4 ≤ Z * Z := Nat.mul_le_mul hZ2 hZ2
        have h2Z : 2 * 2 * (Z * Z) ≤ 2 * Z * (Z * Z) :=
          Nat.mul_le_mul_right (Z * Z) (Nat.mul_le_mul_left 2 hZ2)
        have hring1 : Z * (2 * (Z * Z) + 3 * Z) = 2 * Z * (Z * Z) + 3 * (Z * Z) := by ring
        have hring2 : 2 * Z * (Z * Z) + 2 * Z * (Z * Z) = 4 * Z ^ 3 := by ring
        omega
      have h_prod_bd : T.support.toList.length *
          (2 + n * (2 * (n + cnfSize cnf) * (n + cnfSize cnf) + 3 * (n + cnfSize cnf))) ≤
          4 * Z ^ 4 := by
        calc T.support.toList.length *
              (2 + n * (2 * (n + cnfSize cnf) * (n + cnfSize cnf) + 3 * (n + cnfSize cnf)))
            ≤ Z * (4 * Z ^ 3) := Nat.mul_le_mul h_supp_len h_step_bd
          _ = 4 * Z ^ 4 := by ring
      have h4Z2 : 4 ≤ Z ^ 2 := by
        calc 4 = 2 * 2 := rfl
          _ ≤ Z * Z := Nat.mul_le_mul hZ2 hZ2
          _ = Z ^ 2 := (sq Z).symm
      have h2_le_Z2 : 2 ≤ Z ^ 2 := by omega
      have h2Z2 : 2 * Z ^ 2 ≤ Z ^ 4 := by
        calc 2 * Z ^ 2 ≤ Z ^ 2 * Z ^ 2 := Nat.mul_le_mul_right (Z ^ 2) h2_le_Z2
          _ = Z ^ 4 := by ring
      omega
    have hq_acc1_bd : ∀ q ∈ acc1, polySize q ≤ 2 * Z := by
      intro q hq
      rcases hsz1 q hq with hq0 | hqb
      · rw [List.mem_singleton] at hq0; subst hq0; simp [polySize]
      · refine le_trans hqb ?_
        have h0_sz : polySize (0 : MvPolynomial (Fin n) R) = 0 := by simp [polySize]
        rw [h0_sz, zero_add]
        have heq_sum : ((List.finRange cnf.length).map fun j =>
            polySize (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
              polySize (clausePoly R cnf[j.val])).sum ≤ π.size := by
          rw [← Fin.sum_univ_def]
          have heq' : (∑ j : Fin cnf.length,
              polySize (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) *
                polySize (clausePoly R cnf[j.val])) =
              ∑ j : Fin axioms.length,
                polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
                  polySize axioms[j.val] := by
            refine Fintype.sum_equiv (algCore_mapFinEquiv (clausePoly R) cnf).symm _ _ ?_
            intro j
            dsimp only [algCore_mapFinEquiv, axioms]
            simp [List.getElem_map]
          rw [heq']
          dsimp only [AlgNSRefutation.size, axioms]
          omega
        omega
    have hq_all_bd : ∀ q ∈ acc2 ++ [(1 : MvPolynomial (Fin n) R)], polySize q ≤ 2 * Z := by
      intro q hq
      rcases List.mem_append.mp hq with hq2 | hq1
      · rcases hsz2 q hq2 with hq1' | hq_mx
        · exact hq_acc1_bd q hq1'
        · refine le_trans hq_mx ?_
          apply max_le
          · exact Nat.mul_le_mul_left 2 (le_trans hT_sz hpZ)
          · omega
      · rw [List.mem_singleton] at hq1; subst hq1
        have h1_sz : polySize (1 : MvPolynomial (Fin n) R) ≤ 1 := by
          simpa using polySize_C_le (R := R) (n := n) (1 : R)
        omega
    have hsum_bd : ((acc2 ++ [(1 : MvPolynomial (Fin n) R)]).map polySize).sum ≤
        (acc2 ++ [(1 : MvPolynomial (Fin n) R)]).length * (2 * Z) := by
      have hgen : ∀ (xs : List (MvPolynomial (Fin n) R)),
          (∀ q ∈ xs, polySize q ≤ 2 * Z) → (xs.map polySize).sum ≤ xs.length * (2 * Z) := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons x xs ih =>
            rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have hx := hxs x List.mem_cons_self
            have htl := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
            rw [Nat.add_comm (polySize x)]
            exact Nat.add_le_add htl hx
      exact hgen _ hq_all_bd
    have hlen_tot : (acc2 ++ [(1 : MvPolynomial (Fin n) R)]).length ≤ 6 * Z ^ 4 := by
      rw [List.length_append, List.length_singleton]
      have h1Z4 : 1 ≤ Z ^ 4 := Nat.one_le_pow 4 Z (by omega)
      omega
    have hmul_tot : (acc2 ++ [(1 : MvPolynomial (Fin n) R)]).length * (2 * Z) ≤ 12 * Z ^ 5 := by
      calc (acc2 ++ [(1 : MvPolynomial (Fin n) R)]).length * (2 * Z)
          ≤ (6 * Z ^ 4) * (2 * Z) := Nat.mul_le_mul_right (2 * Z) hlen_tot
        _ = 12 * Z ^ 5 := by ring
    have h1Z5 : 1 ≤ Z ^ 5 := Nat.one_le_pow 5 Z (by omega)
    have hZ_pow : (π.size + cnfSize cnf + n + 2) ^ 5 = Z ^ 5 := rfl
    rw [hZ_pow]
    omega

end PSimulationsAndBridges

end AlgebraicProofSystems

end PNP.AlgebraicProofCore

