/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Aichinger-Gruenbacher-Hametner (2023): Absorbing Polynomial Sparsity Core

This module formalizes Section 2 of Erhard Aichinger, Simon Gruenbacher, and Paul Hametner,
*Zero Testing and Equation Solving for Sparse Polynomials on Rectangular Domains*
(`arXiv:2305.19669v1`, Finite Fields and Their Applications 95 (2024), 102379),
using strictly `0`-Real integer arithmetic over commutative and reduced rings:

1. **Rectangular Domains, Absorbing Polynomials, and Monomial Sparsity:**
   Defines rectangular boxes `RectBox K N`, two-point hypercubes `twoPointBox a b`, the absorbing
   predicate `IsAbsorbingAt`, and the exact monomial count `polyMonomCount` (`M(f) = f.support.card`)
   along with algebraic cardinality bounds (`add`, `sub`, `mul`, `pow`, `prod`, and partial
   constant specialization `partialSubst`).
2. **Coordinate Finite Differences and Lemma 2.3 (`lem23_full_monom`):**
   Constructs commuting coordinate shift homomorphisms `shiftVar`, difference operators `diffVar`,
   and the iterated hypercube difference `fullDiff`, proving that `fullDiff` annihilates every
   monomial missing at least one variable and evaluates at `a` to `f(b)` for any absorbing
   polynomial `f`, forcing a monomial divisible by `X_1 * ... * X_N`.
3. **Pigeonhole Tuple-Avoidance Covering (`lem24_avoid_complement`):**
   Proves Lemma 2.4 in `0`-Real integer form: if `|S| * prod (r_i - 1) < prod r_i` for a finite
   subcollection `S` of a Cartesian box `Q` with `r_i = |A_i| >= 2`, then some tuple `q` in `Q`
   agrees with every tuple in `S` on at least one coordinate.
4. **Theorem 2.2 over Reduced Rings (`thm22_absorbing_sparsity_reduced`):**
   Combines Lemma 2.3, Lemma 2.4, residue-shifting monomial reduction, and nilpotence elimination
   over any reduced commutative ring `K` with explicit `r_i >= 2` guards to prove
   `prod r_i <= polyMonomCount f * prod (r_i - 1)`.
-/

set_option autoImplicit false

namespace PNP.Aichinger23AbsorbingSparsityCore

/-! ## Section 1: Rectangular Domains, Absorbing Polynomials, and Monomial Sparsity -/

/-- A rectangular domain `Q = A_1 x ... x A_N` over `K`, represented as a family of finite
coordinate carriers indexed by `Fin N`. -/
abbrev RectBox (K : Type*) (N : Nat) : Type _ := Fin N -> Finset K

/-- Membership predicate `x in A_1 x ... x A_N` for a tuple `x : Fin N -> K` in a rectangular
domain `Q`. -/
def InRectBox {K : Type*} {N : Nat} (Q : RectBox K N) (x : Fin N -> K) : Prop :=
  forall i : Fin N, Membership.mem (Q i) (x i)

/-- The two-point rectangular box `prod_{i=1}^N {a_i, b_i}` determined by two corner tuples
`a, b : Fin N -> K`. -/
def twoPointBox {K : Type*} [DecidableEq K] {N : Nat} (a b : Fin N -> K) : RectBox K N :=
  fun i => ({a i, b i} : Finset K)

/-- A multivariate polynomial `f` is absorbing at `a` for a rectangular domain `Q` if `f(x) = 0`
for every `x` in `Q` that agrees with `a` in at least one coordinate. -/
def IsAbsorbingAt {K : Type*} [CommRing K] {N : Nat}
    (f : MvPolynomial (Fin N) K) (a : Fin N -> K) (Q : RectBox K N) : Prop :=
  forall x : Fin N -> K, InRectBox Q x -> (exists i : Fin N, x i = a i) ->
    MvPolynomial.eval x f = 0

/-- The monomial sparsity `M(f)` of a multivariate polynomial `f`, defined as the cardinality of
its support of exponent vectors with nonzero coefficients. -/
noncomputable def polyMonomCount {K : Type*} [CommSemiring K] {N : Nat}
    (f : MvPolynomial (Fin N) K) : Nat :=
  f.support.card

/-- Membership in `InRectBox Q` coincides with membership in `Fintype.piFinset Q`. -/
theorem inRectBox_iff_mem_piFinset {K : Type*} {N : Nat}
    (Q : RectBox K N) (x : Fin N -> K) :
    InRectBox Q x <-> Membership.mem (Fintype.piFinset Q) x := by
  simp [InRectBox, Fintype.mem_piFinset]

/-- Membership in `twoPointBox a b` means every coordinate equals `a i` or `b i`. -/
theorem inRectBox_twoPointBox_iff {K : Type*} [DecidableEq K] {N : Nat}
    (a b x : Fin N -> K) :
    InRectBox (twoPointBox a b) x <-> forall i : Fin N, x i = a i \/ x i = b i := by
  simp [InRectBox, twoPointBox]

/-- The corner `a` belongs to `twoPointBox a b`. -/
theorem inRectBox_twoPointBox_left {K : Type*} [DecidableEq K] {N : Nat}
    (a b : Fin N -> K) : InRectBox (twoPointBox a b) a := by
  intro i
  simp [twoPointBox]

/-- The corner `b` belongs to `twoPointBox a b`. -/
theorem inRectBox_twoPointBox_right {K : Type*} [DecidableEq K] {N : Nat}
    (a b : Fin N -> K) : InRectBox (twoPointBox a b) b := by
  intro i
  simp [twoPointBox]

/-- When `a i != b i` on every coordinate, a point `x` in `twoPointBox a b` differs from `b` if
and only if `x i = a i` for some coordinate `i`. -/
theorem inRectBox_twoPointBox_ne_iff_exists_eq {K : Type*} [DecidableEq K] {N : Nat}
    {a b x : Fin N -> K} (hab : forall i : Fin N, Ne (a i) (b i))
    (hx : InRectBox (twoPointBox a b) x) :
    Ne x b <-> exists i : Fin N, x i = a i := by
  constructor
  . intro hne
    by_contra hno
    apply hne
    funext i
    have hmem : x i = a i \/ x i = b i := (inRectBox_twoPointBox_iff a b x).mp hx i
    cases hmem with
    | inl hEq => exact False.elim (hno (Exists.intro i hEq))
    | inr hEq => exact hEq
  . intro hEx hEq
    cases hEx with
    | intro i hi =>
        have hcontra : a i = b i := by
          rw [<- hi, hEq]
        exact hab i hcontra

/-- The zero polynomial has monomial count `0`. -/
theorem polyMonomCount_zero {K : Type*} [CommSemiring K] {N : Nat} :
    polyMonomCount (0 : MvPolynomial (Fin N) K) = 0 := by
  simp [polyMonomCount]

/-- A polynomial has monomial count `0` if and only if it is the zero polynomial. -/
theorem polyMonomCount_eq_zero_iff {K : Type*} [CommSemiring K] {N : Nat}
    (f : MvPolynomial (Fin N) K) : polyMonomCount f = 0 <-> f = 0 := by
  simp [polyMonomCount]

/-- Every nonzero polynomial has monomial count at least `1`. -/
theorem polyMonomCount_pos_of_ne_zero {K : Type*} [CommSemiring K] {N : Nat}
    {f : MvPolynomial (Fin N) K} (hf : Ne f 0) : 1 <= polyMonomCount f := by
  have hne : Ne (polyMonomCount f) 0 := by
    intro h0
    exact hf ((polyMonomCount_eq_zero_iff f).mp h0)
  omega

/-- The constant polynomial `1` has monomial count at most `1`. -/
theorem polyMonomCount_one_le {K : Type*} [CommSemiring K] {N : Nat} :
    polyMonomCount (1 : MvPolynomial (Fin N) K) <= 1 := by
  unfold polyMonomCount
  have hsub : (1 : MvPolynomial (Fin N) K).support <=
      ({0} : Finset (Finsupp (Fin N) Nat)) := by
    intro d hd
    have h1 : (1 : MvPolynomial (Fin N) K) = MvPolynomial.monomial 0 1 := rfl
    rw [h1] at hd
    exact MvPolynomial.support_monomial_subset hd
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Any single monomial polynomial `MvPolynomial.monomial d c` has monomial count at most `1`. -/
theorem polyMonomCount_monomial_le {K : Type*} [CommSemiring K] {N : Nat}
    (d : Finsupp (Fin N) Nat) (c : K) :
    polyMonomCount (MvPolynomial.monomial d c : MvPolynomial (Fin N) K) <= 1 := by
  unfold polyMonomCount
  exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)

/-- Any constant polynomial `MvPolynomial.C c` has monomial count at most `1`. -/
theorem polyMonomCount_C_le {K : Type*} [CommSemiring K] {N : Nat} (c : K) :
    polyMonomCount (MvPolynomial.C c : MvPolynomial (Fin N) K) <= 1 := by
  rw [MvPolynomial.C_apply]
  exact polyMonomCount_monomial_le 0 c

/-- Negating a polynomial preserves its monomial count. -/
theorem polyMonomCount_neg {K : Type*} [CommRing K] {N : Nat}
    (f : MvPolynomial (Fin N) K) : polyMonomCount (-f) = polyMonomCount f := by
  simp [polyMonomCount, MvPolynomial.support_neg]

/-- Monomial count is subadditive under polynomial addition. -/
theorem polyMonomCount_add_le {K : Type*} [CommSemiring K] {N : Nat}
    (f g : MvPolynomial (Fin N) K) :
    polyMonomCount (f + g) <= polyMonomCount f + polyMonomCount g := by
  classical
  unfold polyMonomCount
  exact le_trans (Finset.card_le_card MvPolynomial.support_add) (Finset.card_union_le _ _)

/-- Monomial count is subadditive under polynomial subtraction. -/
theorem polyMonomCount_sub_le {K : Type*} [CommRing K] {N : Nat}
    (f g : MvPolynomial (Fin N) K) :
    polyMonomCount (f - g) <= polyMonomCount f + polyMonomCount g := by
  rw [sub_eq_add_neg]
  calc
    polyMonomCount (f + -g) <= polyMonomCount f + polyMonomCount (-g) :=
      polyMonomCount_add_le f (-g)
    _ = polyMonomCount f + polyMonomCount g := by rw [polyMonomCount_neg]

/-- Monomial count is subadditive over finite sums of polynomials. -/
theorem polyMonomCount_sum_le {K : Type*} [CommSemiring K] {N : Nat} {Idx : Type*}
    (s : Finset Idx) (f : Idx -> MvPolynomial (Fin N) K) :
    polyMonomCount (Finset.sum s f) <= Finset.sum s (fun i => polyMonomCount (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyMonomCount_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (polyMonomCount_add_le _ _) (Nat.add_le_add_left ih _)

/-- Monomial count is submultiplicative under polynomial multiplication:
`M(f * g) <= M(f) * M(g)`. -/
theorem polyMonomCount_mul_le {K : Type*} [CommSemiring K] {N : Nat}
    (f g : MvPolynomial (Fin N) K) :
    polyMonomCount (f * g) <= polyMonomCount f * polyMonomCount g := by
  classical
  have hfg : f * g = Finset.sum f.support (fun a =>
      Finset.sum g.support (fun b => MvPolynomial.monomial (a + b) (f.coeff a * g.coeff b))) := by
    conv_lhs => rw [MvPolynomial.as_sum f, MvPolynomial.as_sum g]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    exact MvPolynomial.monomial_mul_monomial
  rw [hfg]
  calc
    polyMonomCount (Finset.sum f.support (fun a =>
        Finset.sum g.support (fun b => MvPolynomial.monomial (a + b) (f.coeff a * g.coeff b))))
      <= Finset.sum f.support (fun a =>
        polyMonomCount (Finset.sum g.support
          (fun b => MvPolynomial.monomial (a + b) (f.coeff a * g.coeff b)))) :=
      polyMonomCount_sum_le _ _
    _ <= Finset.sum f.support (fun _ => g.support.card) := by
      apply Finset.sum_le_sum
      intro a _
      calc
        polyMonomCount (Finset.sum g.support
            (fun b => MvPolynomial.monomial (a + b) (f.coeff a * g.coeff b)))
          <= Finset.sum g.support (fun b =>
            polyMonomCount (MvPolynomial.monomial (a + b) (f.coeff a * g.coeff b))) :=
          polyMonomCount_sum_le _ _
        _ <= Finset.sum g.support (fun _ => 1) := by
          apply Finset.sum_le_sum
          intro b _
          exact polyMonomCount_monomial_le _ _
        _ = g.support.card := by simp
    _ = polyMonomCount f * polyMonomCount g := by
      simp [polyMonomCount]

/-- Monomial count of a power satisfies `M(f ^ k) <= M(f) ^ k` for all `k : Nat`. -/
theorem polyMonomCount_pow_le {K : Type*} [CommSemiring K] {N : Nat}
    (f : MvPolynomial (Fin N) K) (k : Nat) :
    polyMonomCount (f ^ k) <= polyMonomCount f ^ k := by
  induction k with
  | zero =>
      simp only [pow_zero]
      exact polyMonomCount_one_le
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact le_trans (polyMonomCount_mul_le _ _) (Nat.mul_le_mul_right _ ih)

/-- Monomial count is submultiplicative over finite products of polynomials. -/
theorem polyMonomCount_prod_le {K : Type*} [CommSemiring K] {N : Nat} {Idx : Type*}
    (s : Finset Idx) (f : Idx -> MvPolynomial (Fin N) K) :
    polyMonomCount (Finset.prod s f) <= Finset.prod s (fun i => polyMonomCount (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      exact polyMonomCount_one_le
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact le_trans (polyMonomCount_mul_le _ _) (Nat.mul_le_mul_left _ ih)

/-! ## Section 2: Partial Constant Specialization and Sparsity Monotonicity -/

/-- Variable-substitution map sending each coordinate `i : Fin N` either to a new variable
`X m` (when `sel i = some m`) or to a constant `C (a i)` (when `sel i = none`). -/
noncomputable def partialSubstMap {K : Type*} [CommSemiring K] {N k : Nat}
    (a : Fin N -> K) (sel : Fin N -> Option (Fin k)) :
    Fin N -> MvPolynomial (Fin k) K :=
  fun i => match sel i with
    | some m => MvPolynomial.X m
    | none => MvPolynomial.C (a i)

/-- Partial specialization of an `N`-variate polynomial `p` into a `k`-variate polynomial by
substituting `a i` at coordinates with `sel i = none` and renaming coordinates with `sel i = some m`
to variable `m`. -/
noncomputable def partialSubst {K : Type*} [CommSemiring K] {N k : Nat}
    (a : Fin N -> K) (sel : Fin N -> Option (Fin k)) (p : MvPolynomial (Fin N) K) :
    MvPolynomial (Fin k) K :=
  MvPolynomial.aeval (partialSubstMap a sel) p

/-- Lifts a `k`-tuple `x : Fin k -> K` back to an `N`-tuple by placing `x m` at each coordinate
with `sel i = some m` and `a i` at each fixed coordinate with `sel i = none`. -/
def liftTuple {K : Type*} {N k : Nat}
    (a : Fin N -> K) (sel : Fin N -> Option (Fin k)) (x : Fin k -> K) : Fin N -> K :=
  fun i => match sel i with
    | some m => x m
    | none => a i

/-- Evaluating a partially specialized polynomial `partialSubst a sel p` at `x` equals evaluating
`p` at the lifted tuple `liftTuple a sel x`. -/
theorem eval_partialSubst {K : Type*} [CommSemiring K] {N k : Nat}
    (a : Fin N -> K) (sel : Fin N -> Option (Fin k))
    (p : MvPolynomial (Fin N) K) (x : Fin k -> K) :
    MvPolynomial.eval x (partialSubst a sel p) = MvPolynomial.eval (liftTuple a sel x) p := by
  unfold partialSubst
  have hhom :
      (MvPolynomial.aeval x).comp (MvPolynomial.aeval (partialSubstMap a sel)) =
      MvPolynomial.aeval (liftTuple a sel x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, partialSubstMap, liftTuple]
    cases h : sel i with
    | none => simp
    | some m => simp
  have happ := AlgHom.congr_fun hhom p
  simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using happ

-- Single-coordinate exponent projection used to show `partialSubst` maps each monomial to a single
-- monomial.
private noncomputable def coordExp {N k : Nat}
    (sel : Fin N -> Option (Fin k)) (i : Fin N) (e : Nat) : Finsupp (Fin k) Nat :=
  match sel i with
  | some m => Finsupp.single m e
  | none => 0

-- Single-coordinate scalar factor produced when specializing variable `i` to `a i` with
-- exponent `e`.
private def coordConst {K : Type*} [CommSemiring K] {N k : Nat}
    (a : Fin N -> K) (sel : Fin N -> Option (Fin k)) (i : Fin N) (e : Nat) : K :=
  match sel i with
  | some _ => 1
  | none => a i ^ e

-- Exponent projection induced on `Finsupp (Fin N) Nat` by `sel`.
private noncomputable def projExp {N k : Nat}
    (sel : Fin N -> Option (Fin k)) (d : Finsupp (Fin N) Nat) : Finsupp (Fin k) Nat :=
  Finset.sum Finset.univ (fun i : Fin N => coordExp sel i (d i))

private lemma partialSubstMap_pow_eq_monomial {K : Type*} [CommSemiring K] {N k : Nat}
    (a : Fin N -> K) (sel : Fin N -> Option (Fin k)) (i : Fin N) (e : Nat) :
    (partialSubstMap a sel i) ^ e =
      MvPolynomial.monomial (coordExp sel i e) (coordConst a sel i e) := by
  unfold partialSubstMap coordExp coordConst
  cases h : sel i with
  | none =>
      simp only []
      rw [MvPolynomial.C_apply, MvPolynomial.monomial_pow, smul_zero]
  | some m =>
      simp only []
      rw [MvPolynomial.X_pow_eq_monomial]

private lemma prod_monomial_eq {K : Type*} [CommSemiring K] {k : Nat} {Idx : Type*}
    (s : Finset Idx) (e : Idx -> Finsupp (Fin k) Nat) (c : Idx -> K) :
    Finset.prod s (fun i => (MvPolynomial.monomial (e i) (c i) : MvPolynomial (Fin k) K)) =
      MvPolynomial.monomial (Finset.sum s e) (Finset.prod s c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih]
      rw [MvPolynomial.monomial_mul_monomial]

private lemma partialSubst_monomial_eq {K : Type*} [CommSemiring K] {N k : Nat}
    (a : Fin N -> K) (sel : Fin N -> Option (Fin k)) (d : Finsupp (Fin N) Nat) (c : K) :
    partialSubst a sel (MvPolynomial.monomial d c) =
      MvPolynomial.monomial (projExp sel d)
        (c * Finset.prod Finset.univ (fun i : Fin N => coordConst a sel i (d i))) := by
  unfold partialSubst
  rw [MvPolynomial.aeval_monomial]
  have hprod :
      d.prod (fun i e => (partialSubstMap a sel i) ^ e) =
      Finset.prod Finset.univ (fun i : Fin N => (partialSubstMap a sel i) ^ d i) := by
    rw [Finsupp.prod]
    apply Finset.prod_subset (Finset.subset_univ d.support)
    intro i _ hi
    have h0 : d i = 0 := by
      simpa [Finsupp.mem_support_iff] using hi
    simp [h0]
  rw [hprod]
  have hrew :
      Finset.prod Finset.univ (fun i : Fin N => (partialSubstMap a sel i) ^ d i) =
      Finset.prod Finset.univ
        (fun i : Fin N =>
          MvPolynomial.monomial (coordExp sel i (d i)) (coordConst a sel i (d i))) := by
    apply Finset.prod_congr rfl
    intro i _
    exact partialSubstMap_pow_eq_monomial a sel i (d i)
  rw [hrew, prod_monomial_eq]
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial]
  rfl

private lemma support_sum_subset_biUnion {K : Type*} [CommSemiring K] {k : Nat} {Idx : Type*}
    [DecidableEq Idx] (s : Finset Idx) (f : Idx -> MvPolynomial (Fin k) K) :
    (Finset.sum s f).support <= s.biUnion (fun i => (f i).support) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.biUnion_insert]
      intro d hd
      have hmem := MvPolynomial.support_add hd
      rcases Finset.mem_union.mp hmem with h1 | h2
      . exact Finset.mem_union_left _ h1
      . exact Finset.mem_union_right _ (ih h2)

/-- Partial constant specialization never increases the monomial count:
`M(partialSubst a sel p) <= M(p)`. -/
theorem polyMonomCount_partialSubst_le {K : Type*} [CommSemiring K] {N k : Nat}
    (a : Fin N -> K) (sel : Fin N -> Option (Fin k)) (p : MvPolynomial (Fin N) K) :
    polyMonomCount (partialSubst a sel p) <= polyMonomCount p := by
  classical
  unfold polyMonomCount
  have hsub : (partialSubst a sel p).support <= p.support.image (projExp sel) := by
    have hsum : p = Finset.sum p.support (fun d => MvPolynomial.monomial d (p.coeff d)) :=
      MvPolynomial.as_sum p
    have hps :
        partialSubst a sel p =
        Finset.sum p.support
          (fun d => partialSubst a sel (MvPolynomial.monomial d (p.coeff d))) := by
      conv_lhs => rw [hsum]
      unfold partialSubst
      exact map_sum _ _ _
    rw [hps]
    intro e he
    have hbi := support_sum_subset_biUnion p.support
      (fun d => partialSubst a sel (MvPolynomial.monomial d (p.coeff d))) he
    cases Finset.mem_biUnion.mp hbi with
    | intro d hdPair =>
        cases hdPair with
        | intro hd hde =>
            rw [partialSubst_monomial_eq] at hde
            have heq : e = projExp sel d := by
              have hsing := MvPolynomial.support_monomial_subset hde
              exact Finset.mem_singleton.mp hsing
            rw [heq]
            exact Finset.mem_image_of_mem (projExp sel) hd
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-! ## Section 3: Coordinate Shift/Difference Operators and Lemma 2.3 -/

/-- Algebra endomorphism translating variable `X_j` to `X_j + c` while fixing all other
variables. -/
noncomputable def shiftVar {K : Type*} [CommRing K] {N : Nat}
    (j : Fin N) (c : K) : AlgHom K (MvPolynomial (Fin N) K) (MvPolynomial (Fin N) K) :=
  MvPolynomial.aeval (fun i : Fin N =>
    if i = j then MvPolynomial.X j + MvPolynomial.C c else MvPolynomial.X i)

/-- Coordinate finite-difference operator `(tau_{c u_j} - 1) * p = shiftVar j c p - p`. -/
noncomputable def diffVar {K : Type*} [CommRing K] {N : Nat}
    (j : Fin N) (c : K) (p : MvPolynomial (Fin N) K) : MvPolynomial (Fin N) K :=
  shiftVar j c p - p

/-- Iterated coordinate finite-difference operator applying `diffVar j (u j)` sequentially along a
list of coordinates `l`. -/
noncomputable def iterDiff {K : Type*} [CommRing K] {N : Nat}
    (u : Fin N -> K) : List (Fin N) -> MvPolynomial (Fin N) K -> MvPolynomial (Fin N) K
  | [], p => p
  | j :: tl, p => diffVar j (u j) (iterDiff u tl p)

/-- Full hypercube finite-difference operator `prod_{i=1}^N (tau_{(b_i - a_i) u_i} - 1)` from
the proof of Lemma 2.3. -/
noncomputable def fullDiff {K : Type*} [CommRing K] {N : Nat}
    (a b : Fin N -> K) (p : MvPolynomial (Fin N) K) : MvPolynomial (Fin N) K :=
  iterDiff (fun i => b i - a i) (List.finRange N) p

/-- Coordinate shifts commute across any pair of coordinates. -/
theorem shiftVar_comm {K : Type*} [CommRing K] {N : Nat}
    (i j : Fin N) (ci cj : K) (p : MvPolynomial (Fin N) K) :
    shiftVar i ci (shiftVar j cj p) = shiftVar j cj (shiftVar i ci p) := by
  have hcomp : (shiftVar i ci).comp (shiftVar j cj) = (shiftVar j cj).comp (shiftVar i ci) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, shiftVar, MvPolynomial.aeval_X]
    by_cases hkj : k = j
    . subst hkj
      by_cases hki : k = i
      . subst hki
        simp
        ring
      . simp [hki]
    . by_cases hki : k = i
      . subst hki
        simp [hkj]
      . simp [hkj, hki]
  exact AlgHom.congr_fun hcomp p

/-- Coordinate finite-difference operators commute across any pair of coordinates. -/
theorem diffVar_comm {K : Type*} [CommRing K] {N : Nat}
    (i j : Fin N) (ci cj : K) (p : MvPolynomial (Fin N) K) :
    diffVar i ci (diffVar j cj p) = diffVar j cj (diffVar i ci p) := by
  unfold diffVar
  simp only [map_sub]
  rw [shiftVar_comm i j ci cj p]
  ring

/-- `diffVar` maps `0` to `0`. -/
theorem diffVar_zero {K : Type*} [CommRing K] {N : Nat} (j : Fin N) (c : K) :
    diffVar j c (0 : MvPolynomial (Fin N) K) = 0 := by
  simp [diffVar]

/-- `diffVar` is additive. -/
theorem diffVar_add {K : Type*} [CommRing K] {N : Nat}
    (j : Fin N) (c : K) (p q : MvPolynomial (Fin N) K) :
    diffVar j c (p + q) = diffVar j c p + diffVar j c q := by
  unfold diffVar
  rw [map_add]
  ring

/-- `diffVar` commutes with `iterDiff`. -/
theorem diffVar_iterDiff_comm {K : Type*} [CommRing K] {N : Nat}
    (u : Fin N -> K) (j : Fin N) (c : K) (l : List (Fin N)) (p : MvPolynomial (Fin N) K) :
    diffVar j c (iterDiff u l p) = iterDiff u l (diffVar j c p) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      simp only [iterDiff]
      rw [diffVar_comm, ih]

/-- `iterDiff` maps `0` to `0`. -/
theorem iterDiff_zero {K : Type*} [CommRing K] {N : Nat}
    (u : Fin N -> K) (l : List (Fin N)) :
    iterDiff u l (0 : MvPolynomial (Fin N) K) = 0 := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp [iterDiff, ih, diffVar_zero]

/-- `iterDiff` is additive. -/
theorem iterDiff_add {K : Type*} [CommRing K] {N : Nat}
    (u : Fin N -> K) (l : List (Fin N)) (p q : MvPolynomial (Fin N) K) :
    iterDiff u l (p + q) = iterDiff u l p + iterDiff u l q := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp [iterDiff, ih, diffVar_add]

/-- `iterDiff` distributes over finite sums. -/
theorem iterDiff_sum {K : Type*} [CommRing K] {N : Nat} {Idx : Type*}
    (u : Fin N -> K) (l : List (Fin N)) (s : Finset Idx) (f : Idx -> MvPolynomial (Fin N) K) :
    iterDiff u l (Finset.sum s f) = Finset.sum s (fun x => iterDiff u l (f x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterDiff_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, iterDiff_add, ih]

/-- `fullDiff` distributes over finite sums. -/
theorem fullDiff_sum {K : Type*} [CommRing K] {N : Nat} {Idx : Type*}
    (a b : Fin N -> K) (s : Finset Idx) (f : Idx -> MvPolynomial (Fin N) K) :
    fullDiff a b (Finset.sum s f) = Finset.sum s (fun x => fullDiff a b (f x)) :=
  iterDiff_sum _ _ _ _

/-- Shifting variable `X_j` fixes every monomial whose exponent in coordinate `j` is `0`. -/
theorem shiftVar_monomial_of_zero {K : Type*} [CommRing K] {N : Nat}
    (j : Fin N) (c : K) (d : Finsupp (Fin N) Nat) (r : K) (hdj : d j = 0) :
    shiftVar j c (MvPolynomial.monomial d r) = MvPolynomial.monomial d r := by
  unfold shiftVar
  rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
  rw [MvPolynomial.algebraMap_eq]
  congr 1
  apply Finsupp.prod_congr
  intro i hi
  have hij : Ne i j := by
    intro hEq
    subst hEq
    exact (Finsupp.mem_support_iff.mp hi) hdj
  simp [hij]

/-- Equation (2.1) for one coordinate: `diffVar j c` annihilates any monomial with `d j = 0`. -/
theorem diffVar_monomial_of_zero {K : Type*} [CommRing K] {N : Nat}
    (j : Fin N) (c : K) (d : Finsupp (Fin N) Nat) (r : K) (hdj : d j = 0) :
    diffVar j c (MvPolynomial.monomial d r) = 0 := by
  unfold diffVar
  rw [shiftVar_monomial_of_zero j c d r hdj, sub_self]

/-- Equation (2.1) along a list: `iterDiff u l` annihilates any monomial missing a variable
in `l`. -/
theorem iterDiff_monomial_of_zero {K : Type*} [CommRing K] {N : Nat}
    (u : Fin N -> K) (l : List (Fin N)) (d : Finsupp (Fin N) Nat) (r : K)
    (hmiss : exists j : Fin N, Membership.mem l j /\ d j = 0) :
    iterDiff u l (MvPolynomial.monomial d r) = 0 := by
  induction l with
  | nil =>
      cases hmiss with
      | intro j hj => cases hj.1
  | cons hd tl ih =>
      cases hmiss with
      | intro j hj =>
          cases hj with
          | intro hj_mem hdj =>
              cases List.mem_cons.mp hj_mem with
              | inl hEq =>
                  subst hEq
                  simp only [iterDiff]
                  rw [diffVar_iterDiff_comm, diffVar_monomial_of_zero j (u j) d r hdj,
                    iterDiff_zero]
              | inr htl =>
                  simp only [iterDiff]
                  rw [ih (Exists.intro j (And.intro htl hdj)), diffVar_zero]

/-- Equation (2.1): `fullDiff` annihilates every monomial not divisible by `X_1 * ... * X_N`. -/
theorem fullDiff_monomial_of_zero {K : Type*} [CommRing K] {N : Nat}
    (a b : Fin N -> K) (d : Finsupp (Fin N) Nat) (r : K)
    (hmiss : exists j : Fin N, d j = 0) :
    fullDiff a b (MvPolynomial.monomial d r) = 0 := by
  cases hmiss with
  | intro j hdj =>
      exact iterDiff_monomial_of_zero _ _ d r (Exists.intro j (And.intro (List.mem_finRange j) hdj))

/-- Evaluating `shiftVar j c p` at `x` equals evaluating `p` at `Function.update x j (x j + c)`. -/
theorem eval_shiftVar {K : Type*} [CommRing K] {N : Nat}
    (j : Fin N) (c : K) (p : MvPolynomial (Fin N) K) (x : Fin N -> K) :
    MvPolynomial.eval x (shiftVar j c p) =
      MvPolynomial.eval (Function.update x j (x j + c)) p := by
  have hhom :
      (MvPolynomial.aeval x).comp (shiftVar j c) =
      MvPolynomial.aeval (Function.update x j (x j + c)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, shiftVar, MvPolynomial.aeval_X]
    by_cases hij : i = j
    . subst hij
      simp
    . simp [hij]
  have happ := AlgHom.congr_fun hhom p
  simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using happ

/-- Evaluating `diffVar j c p` at `x` equals `p(x + c u_j) - p(x)`. -/
theorem eval_diffVar {K : Type*} [CommRing K] {N : Nat}
    (j : Fin N) (c : K) (p : MvPolynomial (Fin N) K) (x : Fin N -> K) :
    MvPolynomial.eval x (diffVar j c p) =
      MvPolynomial.eval (Function.update x j (x j + c)) p - MvPolynomial.eval x p := by
  unfold diffVar
  rw [map_sub, eval_shiftVar]

-- Updates every coordinate in `l` to `b k`, leaving coordinates outside `l` equal to `x k`.
private def hypercubeCorner {K : Type*} {N : Nat}
    (b : Fin N -> K) (l : List (Fin N)) (x : Fin N -> K) : Fin N -> K :=
  fun k => if Membership.mem l k then b k else x k

private lemma eval_iterDiff_eq_zero_of_vanish {K : Type*} [CommRing K] {N : Nat}
    (a b : Fin N -> K) (p : MvPolynomial (Fin N) K) (l : List (Fin N)) (hl : l.Nodup) :
    forall x : Fin N -> K,
      (forall i : Fin N, Membership.mem l i -> x i = a i) ->
      (forall y : Fin N -> K,
        (forall k : Fin N, Not (Membership.mem l k) -> y k = x k) ->
        (forall k : Fin N, Membership.mem l k -> y k = a k \/ y k = b k) ->
        MvPolynomial.eval y p = 0) ->
      MvPolynomial.eval x (iterDiff (fun i => b i - a i) l p) = 0 := by
  induction l with
  | nil =>
      intro x _ hvan
      simp only [iterDiff]
      apply hvan x
      . intro k _; rfl
      . intro k hk; cases hk
  | cons j tl ih =>
      intro x hxa hvan
      have hnd := List.nodup_cons.mp hl
      have hj_not_mem : Not (Membership.mem tl j) := hnd.1
      have htl_nodup : tl.Nodup := hnd.2
      simp only [iterDiff]
      rw [eval_diffVar]
      have hxj : x j = a j := hxa j (by simp)
      have hshift : x j + (b j - a j) = b j := by rw [hxj]; ring
      rw [hshift]
      have h1 : MvPolynomial.eval (Function.update x j (b j))
          (iterDiff (fun i => b i - a i) tl p) = 0 := by
        apply ih htl_nodup
        . intro i hi
          have hij : Ne i j := fun hEq => hj_not_mem (by rw [<- hEq]; exact hi)
          rw [Function.update_of_ne hij]
          exact hxa i (List.mem_cons_of_mem j hi)
        . intro y hy_out hy_in
          apply hvan y
          . intro k hk
            have hkj : Ne k j := fun hEq => hk (by rw [hEq]; exact List.mem_cons_self)
            have hktl : Not (Membership.mem tl k) := fun hmem => hk (List.mem_cons_of_mem j hmem)
            rw [hy_out k hktl, Function.update_of_ne hkj]
          . intro k hk
            cases List.mem_cons.mp hk with
            | inl hEq =>
                rw [hEq]
                have hyj : y j = Function.update x j (b j) j := hy_out j hj_not_mem
                rw [hyj, Function.update_self]
                exact Or.inr rfl
            | inr hmem => exact hy_in k hmem
      have h2 : MvPolynomial.eval x (iterDiff (fun i => b i - a i) tl p) = 0 := by
        apply ih htl_nodup
        . intro i hi
          exact hxa i (List.mem_cons_of_mem j hi)
        . intro y hy_out hy_in
          apply hvan y
          . intro k hk
            exact hy_out k (fun hmem => hk (List.mem_cons_of_mem j hmem))
          . intro k hk
            cases List.mem_cons.mp hk with
            | inl hEq =>
                rw [hEq]
                rw [hy_out j hj_not_mem, hxj]
                exact Or.inl rfl
            | inr hmem => exact hy_in k hmem
      rw [h1, h2, sub_self]

private lemma eval_iterDiff_absorbing {K : Type*} [CommRing K] {N : Nat}
    (a b : Fin N -> K) (p : MvPolynomial (Fin N) K) (l : List (Fin N)) (hl : l.Nodup) :
    forall x : Fin N -> K,
      (forall i : Fin N, Membership.mem l i -> x i = a i) ->
      (forall y : Fin N -> K,
        (forall k : Fin N, Not (Membership.mem l k) -> y k = x k) ->
        (forall k : Fin N, Membership.mem l k -> y k = a k \/ y k = b k) ->
        (exists k : Fin N, Membership.mem l k /\ y k = a k) ->
        MvPolynomial.eval y p = 0) ->
      MvPolynomial.eval x (iterDiff (fun i => b i - a i) l p) =
        MvPolynomial.eval (hypercubeCorner b l x) p := by
  induction l with
  | nil =>
      intro x _ _
      simp only [iterDiff]
      have hEq : hypercubeCorner b [] x = x := by
        funext k
        simp [hypercubeCorner]
      rw [hEq]
  | cons j tl ih =>
      intro x hxa habs
      have hnd := List.nodup_cons.mp hl
      have hj_not_mem : Not (Membership.mem tl j) := hnd.1
      have htl_nodup : tl.Nodup := hnd.2
      simp only [iterDiff]
      rw [eval_diffVar]
      have hxj : x j = a j := hxa j (by simp)
      have hshift : x j + (b j - a j) = b j := by rw [hxj]; ring
      rw [hshift]
      have h1 :
          MvPolynomial.eval (Function.update x j (b j))
            (iterDiff (fun i => b i - a i) tl p) =
          MvPolynomial.eval (hypercubeCorner b tl (Function.update x j (b j))) p := by
        apply ih htl_nodup
        . intro i hi
          have hij : Ne i j := fun hEq => hj_not_mem (by rw [<- hEq]; exact hi)
          rw [Function.update_of_ne hij]
          exact hxa i (List.mem_cons_of_mem j hi)
        . intro y hy_out hy_in hk0
          cases hk0 with
          | intro k0 hk0Pair =>
              apply habs y
              . intro k hk
                have hkj : Ne k j := fun hEq => hk (by rw [hEq]; exact List.mem_cons_self)
                have hktl : Not (Membership.mem tl k) :=
                  fun hmem => hk (List.mem_cons_of_mem j hmem)
                rw [hy_out k hktl, Function.update_of_ne hkj]
              . intro k hk
                cases List.mem_cons.mp hk with
                | inl hEq =>
                    rw [hEq]
                    rw [hy_out j hj_not_mem, Function.update_self]
                    exact Or.inr rfl
                | inr hmem => exact hy_in k hmem
              . exact Exists.intro k0 (And.intro (List.mem_cons_of_mem j hk0Pair.1) hk0Pair.2)
      have h2 : MvPolynomial.eval x (iterDiff (fun i => b i - a i) tl p) = 0 := by
        apply eval_iterDiff_eq_zero_of_vanish a b p tl htl_nodup x
        . intro i hi
          exact hxa i (List.mem_cons_of_mem j hi)
        . intro y hy_out hy_in
          apply habs y
          . intro k hk
            exact hy_out k (fun hmem => hk (List.mem_cons_of_mem j hmem))
          . intro k hk
            cases List.mem_cons.mp hk with
            | inl hEq =>
                rw [hEq]
                rw [hy_out j hj_not_mem, hxj]
                exact Or.inl rfl
            | inr hmem => exact hy_in k hmem
          . refine Exists.intro j (And.intro List.mem_cons_self ?_)
            rw [hy_out j hj_not_mem, hxj]
      have hcorner : hypercubeCorner b tl (Function.update x j (b j)) =
          hypercubeCorner b (j :: tl) x := by
        funext k
        unfold hypercubeCorner
        by_cases hkj : k = j
        . subst hkj
          simp [hj_not_mem]
        . by_cases hktl : Membership.mem tl k
          . simp [hkj, hktl]
          . simp [hkj, hktl]
      rw [h1, h2, sub_zero, hcorner]

/-- Equation (2.2) consequence: for any polynomial `p` absorbing at `a` on `twoPointBox a b`,
evaluating `fullDiff a b p` at `a` recovers `p(b)`. -/
theorem eval_fullDiff_absorbing {K : Type*} [CommRing K] [DecidableEq K] {N : Nat}
    {a b : Fin N -> K} {p : MvPolynomial (Fin N) K}
    (habs : IsAbsorbingAt p a (twoPointBox a b)) :
    MvPolynomial.eval a (fullDiff a b p) = MvPolynomial.eval b p := by
  unfold fullDiff
  have hev := eval_iterDiff_absorbing a b p (List.finRange N) (List.nodup_finRange N) a
    (fun _ _ => rfl)
    (fun y _ hy_in hk0 => by
      cases hk0 with
      | intro k0 hk0Pair =>
          apply habs y
          . rw [inRectBox_twoPointBox_iff]
            intro i
            exact hy_in i (List.mem_finRange i)
          . exact Exists.intro k0 hk0Pair.2)
  have hcorner : hypercubeCorner b (List.finRange N) a = b := by
    funext k
    simp [hypercubeCorner, List.mem_finRange]
  rw [hev, hcorner]

/-- **Lemma 2.3 (Aichinger-Gruenbacher-Hametner 2023):** If `p in K[X_1, ..., X_N]` over any
commutative ring `K` is absorbing at `a` on `Q = prod {a_i, b_i}` and satisfies `p(b) != 0`, then
`p` contains a monomial divisible by `X_1 * ... * X_N` (every variable has positive exponent). -/
theorem lem23_full_monom {K : Type*} [CommRing K] [DecidableEq K] {N : Nat}
    {a b : Fin N -> K} {p : MvPolynomial (Fin N) K}
    (habs : IsAbsorbingAt p a (twoPointBox a b))
    (hpb : Ne (MvPolynomial.eval b p) 0) :
    exists d : Finsupp (Fin N) Nat, Membership.mem p.support d /\ forall i : Fin N, 1 <= d i := by
  by_contra hno
  have hmiss : forall d : Finsupp (Fin N) Nat,
      Membership.mem p.support d -> exists j : Fin N, d j = 0 := by
    intro d hd
    by_contra hall
    apply hno
    refine Exists.intro d (And.intro hd ?_)
    intro i
    have hne : Ne (d i) 0 := fun h0 => hall (Exists.intro i h0)
    omega
  have hfull_zero : fullDiff a b p = 0 := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [fullDiff_sum]
    apply Finset.sum_eq_zero
    intro d hd
    exact fullDiff_monomial_of_zero a b d (p.coeff d) (hmiss d hd)
  have hev : MvPolynomial.eval b p = 0 := by
    rw [<- eval_fullDiff_absorbing habs, hfull_zero, map_zero]
  exact hpb hev

/-- Paper-signature form of Lemma 2.3 carrying the explicit distinctness hypothesis
`forall i, a i != b i`. -/
theorem lem23_full_monom_distinct {K : Type*} [CommRing K] [DecidableEq K] {N : Nat}
    {a b : Fin N -> K} (_hab : forall i : Fin N, Ne (a i) (b i))
    {p : MvPolynomial (Fin N) K}
    (habs : IsAbsorbingAt p a (twoPointBox a b))
    (hpb : Ne (MvPolynomial.eval b p) 0) :
    exists d : Finsupp (Fin N) Nat, Membership.mem p.support d /\ forall i : Fin N, 1 <= d i :=
  lem23_full_monom habs hpb

/-! ## Section 4: Lemma 2.4 (Pigeonhole Tuple-Avoidance Covering) -/

/-- **Lemma 2.4 (Aichinger-Gruenbacher-Hametner 2023, `0`-Real integer form):** Let
`A_1, ..., A_N` be finite carriers with `r_i = |A_i| > 1`, `Q = A_1 x ... x A_N`, and
`S subset Q` with `|S| * prod (r_i - 1) < prod r_i`. Then there exists `q in Q` such that every
tuple `s in S` agrees with `q` in at least one coordinate. -/
theorem lem24_avoid_complement {Elem : Type*} [DecidableEq Elem] {N : Nat}
    (A : Fin N -> Finset Elem)
    (_hA : forall i : Fin N, 1 < (A i).card)
    (S : Finset (Fin N -> Elem))
    (hSQ : S <= Fintype.piFinset A)
    (hcard : S.card * Finset.prod Finset.univ (fun i : Fin N => (A i).card - 1) <
      Finset.prod Finset.univ (fun i : Fin N => (A i).card)) :
    exists q : Fin N -> Elem, InRectBox A q /\
      forall s : Fin N -> Elem, Membership.mem S s -> exists i : Fin N, q i = s i := by
  let D : (Fin N -> Elem) -> Finset (Fin N -> Elem) :=
    fun s => Fintype.piFinset (fun i : Fin N => (A i).erase (s i))
  have hD_sub : forall s : Fin N -> Elem, Membership.mem S s ->
      D s <= Fintype.piFinset A := by
    intro s _ q hq
    rw [Fintype.mem_piFinset] at hq
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.erase_subset (s i) (A i) (hq i)
  have hD_card : forall s : Fin N -> Elem, Membership.mem S s ->
      (D s).card = Finset.prod Finset.univ (fun i : Fin N => (A i).card - 1) := by
    intro s hs
    have hsQ : Membership.mem (Fintype.piFinset A) s := hSQ hs
    rw [Fintype.mem_piFinset] at hsQ
    dsimp [D]
    rw [Fintype.card_piFinset]
    apply Finset.prod_congr rfl
    intro i _
    exact Finset.card_erase_of_mem (hsQ i)
  have hunion_sub : S.biUnion D <= Fintype.piFinset A := by
    intro q hq
    cases Finset.mem_biUnion.mp hq with
    | intro s hsPair => exact hD_sub s hsPair.1 hsPair.2
  have hunion_card : (S.biUnion D).card < (Fintype.piFinset A).card := by
    calc
      (S.biUnion D).card <= Finset.sum S (fun s => (D s).card) := Finset.card_biUnion_le
      _ = Finset.sum S (fun _ => Finset.prod Finset.univ (fun i : Fin N => (A i).card - 1)) := by
            apply Finset.sum_congr rfl
            intro s hs
            exact hD_card s hs
      _ = S.card * Finset.prod Finset.univ (fun i : Fin N => (A i).card - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ < Finset.prod Finset.univ (fun i : Fin N => (A i).card) := hcard
      _ = (Fintype.piFinset A).card := (Fintype.card_piFinset A).symm
  have hdiff_ne : (Fintype.piFinset A \ S.biUnion D).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset hunion_sub]
    omega
  cases hdiff_ne with
  | intro q hq =>
      have hqPair := Finset.mem_sdiff.mp hq
      have hqQ : Membership.mem (Fintype.piFinset A) q := hqPair.1
      have hq_not_U : Not (Membership.mem (S.biUnion D) q) := hqPair.2
      refine Exists.intro q (And.intro ((inRectBox_iff_mem_piFinset A q).mpr hqQ) ?_)
      intro s hs
      have hq_not_Ds : Not (Membership.mem (D s) q) := by
        intro hmem
        exact hq_not_U (Finset.mem_biUnion.mpr (Exists.intro s (And.intro hs hmem)))
      by_contra hno
      apply hq_not_Ds
      dsimp [D]
      rw [Fintype.mem_piFinset]
      intro i
      apply Finset.mem_erase.mpr
      refine And.intro ?_ ((Fintype.mem_piFinset.mp hqQ) i)
      intro hEq
      exact hno (Exists.intro i hEq)

/-! ## Section 5: Theorem 2.2 (Absorbing Polynomial Sparsity Lower Bound over Reduced Rings) -/

-- Auxiliary evaluation identity for a monomial whose `j`-th coordinate has been replaced by
-- `a j ^ (s j)` and zeroed out in the exponent vector.
private lemma eval_monomial_erase_coord {K : Type*} [CommRing K] {N : Nat}
    (s : Finsupp (Fin N) Nat) (c : K) (j : Fin N) (a x : Fin N -> K)
    (hpow : a j ^ s j = x j ^ s j) :
    MvPolynomial.eval x
        (MvPolynomial.monomial (s.erase j) (c * a j ^ s j)) =
      MvPolynomial.eval x (MvPolynomial.monomial s c) := by
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hprod_upd :
      (s.erase j).prod (fun i e => x i ^ e) =
      Finset.prod Finset.univ (fun i : Fin N => x i ^ (s.erase j i)) := by
    rw [Finsupp.prod]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    have h0 : s.erase j i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [h0]
  have hprod_s :
      s.prod (fun i e => x i ^ e) =
      Finset.prod Finset.univ (fun i : Fin N => x i ^ (s i)) := by
    rw [Finsupp.prod]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    have h0 : s i = 0 := by
      simpa [Finsupp.mem_support_iff] using hi
    simp [h0]
  rw [hprod_upd, hprod_s]
  rw [<- Finset.mul_prod_erase Finset.univ (fun i : Fin N => x i ^ (s.erase j i))
    (Finset.mem_univ j)]
  rw [<- Finset.mul_prod_erase Finset.univ (fun i : Fin N => x i ^ (s i))
    (Finset.mem_univ j)]
  have hrest :
      Finset.prod (Finset.univ.erase j) (fun i : Fin N => x i ^ (s.erase j i)) =
      Finset.prod (Finset.univ.erase j) (fun i : Fin N => x i ^ (s i)) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hij : Ne i j := (Finset.mem_erase.mp hi).1
    rw [Finsupp.erase_ne hij]
  rw [Finsupp.erase_same, pow_zero, one_mul, hrest, hpow]
  ring

-- Auxiliary divisibility step in Theorem 2.2: if `e % r = q` and `q < r`, then `r` divides
-- `(r - q) + e`, so `a ^ r = b ^ r` implies `a ^ ((r - q) + e) = b ^ ((r - q) + e)`.
private lemma pow_shift_add_eq {K : Type*} [CommRing K]
    {a b : K} {r q e : Nat} (hqr : q < r) (hrem : e % r = q) (hpow : a ^ r = b ^ r) :
    a ^ ((r - q) + e) = b ^ ((r - q) + e) := by
  have hdiv : (r - q) + e = r * (1 + e / r) := by
    have hdm := Nat.div_add_mod e r
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [hdiv, pow_mul, pow_mul, hpow]

-- Auxiliary reduced-ring step in Theorem 2.2: if `prod b_i^{e_i} * v = 0`, then `prod b_i * v`
-- is nilpotent, hence `0` in any reduced ring.
private lemma reduced_prod_pow_mul_eq_zero {K : Type*} [CommRing K] [IsReduced K] {N : Nat}
    {b : Fin N -> K} {e : Fin N -> Nat} {v : K}
    (h0 : (Finset.prod Finset.univ (fun i : Fin N => b i ^ e i)) * v = 0) :
    (Finset.prod Finset.univ b) * v = 0 := by
  let k : Nat := 1 + Finset.sup Finset.univ e
  have hk_pos : 1 <= k := Nat.le_add_right 1 _
  have he_le : forall i : Fin N, e i <= k := by
    intro i
    have hsup : e i <= Finset.sup Finset.univ e := Finset.le_sup (Finset.mem_univ i)
    omega
  have hnil : IsNilpotent ((Finset.prod Finset.univ b) * v) := by
    refine Exists.intro k ?_
    rw [mul_pow, <- Finset.prod_pow]
    have hsplit :
        Finset.prod Finset.univ (fun i : Fin N => b i ^ k) =
        Finset.prod Finset.univ (fun i : Fin N => b i ^ (k - e i)) *
        Finset.prod Finset.univ (fun i : Fin N => b i ^ e i) := by
      rw [<- Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [<- pow_add, Nat.sub_add_cancel (he_le i)]
    have hvsplit : v ^ k = v ^ (k - 1) * v := by
      rw [<- pow_succ, Nat.sub_add_cancel hk_pos]
    rw [hsplit, hvsplit]
    calc
      (Finset.prod Finset.univ (fun i : Fin N => b i ^ (k - e i)) *
        Finset.prod Finset.univ (fun i : Fin N => b i ^ e i)) * (v ^ (k - 1) * v)
        = (Finset.prod Finset.univ (fun i : Fin N => b i ^ (k - e i)) * v ^ (k - 1)) *
          ((Finset.prod Finset.univ (fun i : Fin N => b i ^ e i)) * v) := by ring
      _ = 0 := by rw [h0, mul_zero]
  exact IsReduced.eq_zero _ hnil

/-- **Theorem 2.2 (Aichinger-Gruenbacher-Hametner 2023, `0`-Real integer form with explicit
`r_i >= 2` guard):** Let `K` be a reduced commutative ring, `f in K[X_1, ..., X_N]`, and
`a, b : Fin N -> K` with `r_i >= 2` and `a_i^{r_i} = b_i^{r_i}` for every `i`. If `f` is absorbing
at `a` on `Q = prod {a_i, b_i}` and `b_1 * ... * b_N * f(b) != 0`, then
`prod r_i <= M(f) * prod (r_i - 1)`. -/
theorem thm22_absorbing_sparsity_reduced {K : Type*} [CommRing K] [IsReduced K] [DecidableEq K]
    {N : Nat} {f : MvPolynomial (Fin N) K} {a b : Fin N -> K} {r : Fin N -> Nat}
    (hr : forall i : Fin N, 2 <= r i)
    (hpow : forall i : Fin N, a i ^ r i = b i ^ r i)
    (habs : IsAbsorbingAt f a (twoPointBox a b))
    (hnz : Ne ((Finset.prod Finset.univ b) * MvPolynomial.eval b f) 0) :
    Finset.prod Finset.univ r <=
      polyMonomCount f * Finset.prod Finset.univ (fun i : Fin N => r i - 1) := by
  classical
  by_contra hlt
  have hstrict :
      polyMonomCount f * Finset.prod Finset.univ (fun i : Fin N => r i - 1) <
      Finset.prod Finset.univ r := Nat.lt_of_not_ge hlt
  let A : Fin N -> Finset Nat := fun i => Finset.range (r i)
  have hA_card : forall i : Fin N, (A i).card = r i := fun i => Finset.card_range (r i)
  have hA_gt1 : forall i : Fin N, 1 < (A i).card := by
    intro i
    rw [hA_card i]
    have := hr i
    omega
  let remTuple : Finsupp (Fin N) Nat -> (Fin N -> Nat) := fun d i => d i % r i
  let S : Finset (Fin N -> Nat) := f.support.image remTuple
  have hSQ : S <= Fintype.piFinset A := by
    intro u hu
    cases Finset.mem_image.mp hu with
    | intro d hdPair =>
        rw [<- hdPair.2]
        rw [Fintype.mem_piFinset]
        intro i
        apply Finset.mem_range.mpr
        have hpos : 0 < r i := by have := hr i; omega
        exact Nat.mod_lt (d i) hpos
  have hScard :
      S.card * Finset.prod Finset.univ (fun i : Fin N => (A i).card - 1) <
      Finset.prod Finset.univ (fun i : Fin N => (A i).card) := by
    have hle : S.card <= polyMonomCount f := Finset.card_image_le
    have hp1 :
        Finset.prod Finset.univ (fun i : Fin N => (A i).card - 1) =
        Finset.prod Finset.univ (fun i : Fin N => r i - 1) := by
      apply Finset.prod_congr rfl; intro i _; rw [hA_card i]
    have hp2 :
        Finset.prod Finset.univ (fun i : Fin N => (A i).card) =
        Finset.prod Finset.univ r := by
      apply Finset.prod_congr rfl; intro i _; rw [hA_card i]
    rw [hp1, hp2]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hstrict
  cases lem24_avoid_complement A hA_gt1 S hSQ hScard with
  | intro q hqPair =>
      have hqA : InRectBox A q := hqPair.1
      have hq_hit : forall s : Fin N -> Nat, Membership.mem S s ->
          exists i : Fin N, q i = s i := hqPair.2
      have hq_lt : forall i : Fin N, q i < r i := fun i => Finset.mem_range.mp (hqA i)
      have hhit_supp : forall d : Finsupp (Fin N) Nat, Membership.mem f.support d ->
          exists j : Fin N, d j % r j = q j := by
        intro d hd
        have hmem : Membership.mem S (remTuple d) := Finset.mem_image_of_mem remTuple hd
        cases hq_hit (remTuple d) hmem with
        | intro j hj => exact Exists.intro j hj.symm
      let shiftExp : Finsupp (Fin N) Nat := Finsupp.equivFunOnFinite.symm (fun i => r i - q i)
      have hshift_apply : forall i : Fin N, shiftExp i = r i - q i := fun _ => rfl
      let p : MvPolynomial (Fin N) K := MvPolynomial.monomial shiftExp 1 * f
      let pickCoord : Subtype (fun d : Finsupp (Fin N) Nat => Membership.mem f.support d) ->
          Fin N :=
        fun d => Classical.choose (hhit_supp d.1 d.2)
      have hpick_spec : forall d : Subtype (fun d : Finsupp (Fin N) Nat =>
          Membership.mem f.support d),
          d.1 (pickCoord d) % r (pickCoord d) = q (pickCoord d) :=
        fun d => Classical.choose_spec (hhit_supp d.1 d.2)
      let redTerm : Subtype (fun d : Finsupp (Fin N) Nat => Membership.mem f.support d) ->
          MvPolynomial (Fin N) K :=
        fun d =>
          let j := pickCoord d
          let s := shiftExp + d.1
          MvPolynomial.monomial (s.erase j) (f.coeff d.1 * a j ^ s j)
      let p2 : MvPolynomial (Fin N) K := Finset.sum f.support.attach redTerm
      have hp2_eval_eq : forall x : Fin N -> K, InRectBox (twoPointBox a b) x ->
          MvPolynomial.eval x p2 = MvPolynomial.eval x p := by
        intro x hx
        have hp_sum : p = Finset.sum f.support.attach
            (fun d => MvPolynomial.monomial (shiftExp + d.1) (f.coeff d.1)) := by
          dsimp [p]
          conv_lhs => rw [MvPolynomial.as_sum f]
          rw [Finset.mul_sum]
          rw [<- Finset.sum_attach f.support
            (fun d => MvPolynomial.monomial shiftExp 1 * MvPolynomial.monomial d (f.coeff d))]
          apply Finset.sum_congr rfl
          intro d _
          rw [MvPolynomial.monomial_mul_monomial, one_mul]
        rw [hp_sum]
        dsimp [p2]
        rw [map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro d _
        dsimp [redTerm]
        have hrem : d.1 (pickCoord d) % r (pickCoord d) = q (pickCoord d) := hpick_spec d
        have hpow_ab :
            a (pickCoord d) ^ ((shiftExp + d.1) (pickCoord d)) =
            b (pickCoord d) ^ ((shiftExp + d.1) (pickCoord d)) := by
          have hsj : (shiftExp + d.1) (pickCoord d) =
              (r (pickCoord d) - q (pickCoord d)) + d.1 (pickCoord d) := by
            simp [Finsupp.add_apply, hshift_apply]
          rw [hsj]
          exact pow_shift_add_eq (hq_lt (pickCoord d)) hrem (hpow (pickCoord d))
        have hx_pow :
            a (pickCoord d) ^ ((shiftExp + d.1) (pickCoord d)) =
            x (pickCoord d) ^ ((shiftExp + d.1) (pickCoord d)) := by
          cases (inRectBox_twoPointBox_iff a b x).mp hx (pickCoord d) with
          | inl hEq => rw [hEq]
          | inr hEq => rw [hEq, hpow_ab]
        exact eval_monomial_erase_coord (shiftExp + d.1) (f.coeff d.1) (pickCoord d) a x hx_pow
      have hp2_abs : IsAbsorbingAt p2 a (twoPointBox a b) := by
        intro x hx hex
        rw [hp2_eval_eq x hx]
        dsimp [p]
        rw [map_mul, habs x hx hex, mul_zero]
      have hp2_b_nz : Ne (MvPolynomial.eval b p2) 0 := by
        intro hb0
        rw [hp2_eval_eq b (inRectBox_twoPointBox_right a b)] at hb0
        dsimp [p] at hb0
        rw [map_mul, MvPolynomial.eval_monomial, one_mul] at hb0
        have hprod_eq :
            shiftExp.prod (fun i e => b i ^ e) =
            Finset.prod Finset.univ (fun i : Fin N => b i ^ (r i - q i)) := by
          rw [Finsupp.prod]
          have hstep :
              Finset.prod shiftExp.support (fun i : Fin N => b i ^ shiftExp i) =
              Finset.prod Finset.univ (fun i : Fin N => b i ^ shiftExp i) := by
            apply Finset.prod_subset (Finset.subset_univ _)
            intro i _ hi
            have h0 : shiftExp i = 0 := by simpa [Finsupp.mem_support_iff] using hi
            simp [h0]
          rw [hstep]
          apply Finset.prod_congr rfl
          intro i _
          rw [hshift_apply i]
        rw [hprod_eq] at hb0
        exact hnz (reduced_prod_pow_mul_eq_zero hb0)
      cases lem23_full_monom hp2_abs hp2_b_nz with
      | intro e hePair =>
          have hbi := support_sum_subset_biUnion f.support.attach redTerm hePair.1
          cases Finset.mem_biUnion.mp hbi with
          | intro d hdPair =>
              dsimp [redTerm] at hdPair
              have he_eq : e = (shiftExp + d.1).erase (pickCoord d) :=
                Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hdPair.2)
              have hzero : e (pickCoord d) = 0 := by
                rw [he_eq, Finsupp.erase_same]
              have hge1 := hePair.2 (pickCoord d)
              omega

/-- Paper-signature form of Theorem 2.2 carrying the explicit nonzero and distinctness
hypotheses `a_i != 0`, `b_i != 0`, `a_i != b_i`, and `r_i >= 2`. -/
theorem thm22_absorbing_sparsity_reduced_paper {K : Type*} [CommRing K] [IsReduced K] [DecidableEq K]
    {N : Nat} {f : MvPolynomial (Fin N) K} {a b : Fin N -> K} {r : Fin N -> Nat}
    (_ha_nz : forall i : Fin N, Ne (a i) 0)
    (_hb_nz : forall i : Fin N, Ne (b i) 0)
    (_hab : forall i : Fin N, Ne (a i) (b i))
    (hr : forall i : Fin N, 2 <= r i)
    (hpow : forall i : Fin N, a i ^ r i = b i ^ r i)
    (habs : IsAbsorbingAt f a (twoPointBox a b))
    (hnz : Ne ((Finset.prod Finset.univ b) * MvPolynomial.eval b f) 0) :
    Finset.prod Finset.univ r <=
      polyMonomCount f * Finset.prod Finset.univ (fun i : Fin N => r i - 1) :=
  thm22_absorbing_sparsity_reduced hr hpow habs hnz

end PNP.Aichinger23AbsorbingSparsityCore
