/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.PigeonholeTreeResolution
import PNP.PolynomialCalculusPHPCore

/-!
# Potechin–Zhang ('24) Nullstellensatz Total Coefficient Size LP, Weak Duality, & `PHP_n` Lower Bound

Formalizes Sections 2 and 3 of Aaron Potechin and Aaron Zhang (*Bounds on the Total Coefficient
Size of Nullstellensatz Proofs of the Pigeonhole Principle*, ICALP '24, LIPIcs 297, Article 117,
`doi:10.4230/LIPIcs.ICALP.2024.117`), establishing the exact `2^{\Omega(n)}` total coefficient
size (`\ell_1` norm) lower bound for Nullstellensatz proofs of both the relational pigeonhole
principle `PHP_n` and the functional pigeonhole principle `FPHP_n`:

1. **Twin-Variable Monomials, General Nullstellensatz Proofs, & LP Weak Duality (`Section 1`):**
   - `TwinMonomial V`: Boolean twin-variable monomials `∏_{v ∈ pos} x_v · ∏_{v ∈ neg} (1 - x_v)`
     with exact Boolean evaluation `evalBool`, ring evaluation `evalRing`, and product `mul`.
   - `NSGeneralCoeffProof` (`Definition 9`) and `NSWeakeningProof` (`Remark 10`): general
     Nullstellensatz refutations over `MvPolynomial (V ⊕ V) R` with explicit `x_j^2 - x_j` and
     `x_j + \bar{x}_j - 1` multipliers compile via `NSGeneralCoeffProof.toWeakeningProof` without
     increasing `totalCoeffSize` (`∑ |c_W|`).
   - `prop12_weak_duality` (`Proposition 12`): any dual weight `D : (V → Bool) → R` satisfying
     `|\hat{D}(W)| ≤ 1` on all weakenings `W` lower-bounds every proof's `totalCoeffSize` by
     `\hat{D}(1)`.

2. **`PHP_n` / `FPHP_n`, Single-Hole Assignments, & Symmetric Dual `D` (`Section 2`):**
   - `phpTwinAxioms n` and `fphpTwinAxioms n` (`Definition 13`), plus `SingleHoleAssign n`
     (`Fin (n + 1) → Fin n`), on which every pigeon axiom and functionality axiom vanishes.
   - `allDiff`, `jIndicator` (`Definition 14`), `cCoeff`, and `dualD` (`Definition 15`), together
     with the exact pairing telescope `lemma16_expect_dual_mul_of_indep` (`Lemma 16`) and
     `cor17_expect_dual` (`Corollary 17`: `E[D] = n! / n^n`).

3. **Weakening Hole-Set Analysis With Complementary-Literal Guard (`Section 3`):**
   - `hwSet` (`Definition 18`), incorporating the complementary-literal guard (`H_{W, i} = ∅`
     whenever `W` contains both `x_{i, j}` and `\bar{x}_{i, j}`), preserving exact equivalence
     `evalBool_singleHole_iff_forall_mem_hwSet` for arbitrary twin-variable weakenings.
   - `lemma19_expect_dual_weakening_zero` (`Lemma 19`), `flipWeakening` (`Definition 20`),
     `cor21_expect_dual_flip` (`Corollary 21`), `wSign` (`Definition 23`),
     `lemma24_wSign_eq_sum_flip` & `lemma24_expect_dual_wSign` (`Lemma 24`), and
     `lemma25_dual_ratio_ge` (`Lemma 25`).

4. **Second Moment of `D`, Alternating Series, & `Theorem 1` (`Section 4`):**
   - `lemma26_expect_dual_sq` (`Lemma 26`: exact involution `(S, T) ↦ (S, T △ {m_S})`) and
     `cor27_expect_dual_sq_le` (`Corollary 27`: `E[D^2] ≤ (n + 1)! / n^n`).
   - `theorem1_php_fphp_rational_sq_lb`: exact finite-`n` squared lower bound
     `n^2 · 4^{n - 1} · n! / ((n + 1) · n^n) ≤ (totalCoeffSize)^2`.
   - `theorem1_php_fphp_elementary_exp_floor`: elementary rational exponential floor
     `(n^2 / (4 * (n + 1))) · (16 / 11)^n ≤ (totalCoeffSize)^2` via `(1 + 1/k)^k ≤ 11/4`.
   - `theorem1_php_fphp_stirling_lb` (`Theorem 1`): Stirling lower bound
     `c * n^(3/4) * (2 / √e)^n ≤ totalCoeffSize` for both `PHP_n` and `FPHP_n` (`n ≥ 1`).
-/

namespace PNP.PZ24NullstellensatzCoeffLPAndDualCore

open scoped BigOperators
open PNP.PigeonholeTreeResolution

/-! ## Section 1: Twin-Variable Monomials, Nullstellensatz Proofs, & LP Weak Duality -/

/-- A Boolean twin-variable monomial over variable type `V`, representing
`(∏ v ∈ pos, x_v) * (∏ v ∈ neg, (1 - x_v))`. Pairs where `pos` and `neg` overlap contain
complementary literals `x_v` and `1 - x_v` and evaluate identically to `0` on `{0, 1}^V`. -/
@[ext]
structure TwinMonomial (V : Type) [DecidableEq V] where
  pos : Finset V
  neg : Finset V

instance {V : Type} [DecidableEq V] : DecidableEq (TwinMonomial V) := fun a b =>
  decidable_of_iff (a.pos = b.pos ∧ a.neg = b.neg)
    ⟨fun ⟨h1, h2⟩ => by cases a; cases b; simp_all,
     fun h => by subst h; exact ⟨rfl, rfl⟩⟩

/-- A twin-variable monomial is consistent when `pos` and `neg` are disjoint. -/
def TwinMonomial.IsConsistent {V : Type} [DecidableEq V] (m : TwinMonomial V) : Prop :=
  Disjoint m.pos m.neg

/-- Identity twin-variable monomial `1` (empty positive and negative supports). -/
def TwinMonomial.one (V : Type) [DecidableEq V] : TwinMonomial V where
  pos := ∅
  neg := ∅

/-- Single positive literal `x_v`. -/
def TwinMonomial.singlePos {V : Type} [DecidableEq V] (v : V) : TwinMonomial V where
  pos := {v}
  neg := ∅

/-- Single negative (twin) literal `\bar{x}_v = 1 - x_v`. -/
def TwinMonomial.singleNeg {V : Type} [DecidableEq V] (v : V) : TwinMonomial V where
  pos := ∅
  neg := {v}

/-- Boolean product modulo Boolean idempotence `x_v^2 = x_v` and `\bar{x}_v^2 = \bar{x}_v`. -/
def TwinMonomial.mul {V : Type} [DecidableEq V] (m₁ m₂ : TwinMonomial V) : TwinMonomial V where
  pos := m₁.pos ∪ m₂.pos
  neg := m₁.neg ∪ m₂.neg

/-- Boolean `{0, 1}` evaluation of a twin-variable monomial. -/
def TwinMonomial.evalBool {V : Type} [DecidableEq V] (m : TwinMonomial V) (a : V → Bool) : Bool :=
  decide ((∀ v ∈ m.pos, a v = true) ∧ (∀ v ∈ m.neg, a v = false))

/-- Ring evaluation `(∏ v ∈ pos, x v) * (∏ v ∈ neg, (1 - x v))` over `[CommRing R]`. -/
noncomputable def TwinMonomial.evalRing {V R : Type} [DecidableEq V] [CommRing R]
    (m : TwinMonomial V) (x : V → R) : R :=
  (∏ v ∈ m.pos, x v) * (∏ v ∈ m.neg, (1 - x v))

/-- Embedding a Boolean assignment `a : V → Bool` into `{0, 1}^V ⊆ R^V`. -/
def boolToRing {V R : Type} [Zero R] [One R] (a : V → Bool) (v : V) : R :=
  if a v then 1 else 0

/-- `TwinMonomial.evalBool` characterizes truth of `pos` and falsity of `neg`. -/
theorem TwinMonomial.evalBool_eq_true_iff {V : Type} [DecidableEq V]
    (m : TwinMonomial V) (a : V → Bool) :
    m.evalBool a = true ↔ (∀ v ∈ m.pos, a v = true) ∧ (∀ v ∈ m.neg, a v = false) := by
  simp [TwinMonomial.evalBool]

/-- `TwinMonomial.mul` evaluates to the Boolean conjunction of its factors. -/
@[simp] theorem TwinMonomial.evalBool_mul {V : Type} [DecidableEq V]
    (m₁ m₂ : TwinMonomial V) (a : V → Bool) :
    (m₁.mul m₂).evalBool a = (m₁.evalBool a && m₂.evalBool a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [TwinMonomial.evalBool_eq_true_iff, TwinMonomial.mul, Finset.mem_union,
    Bool.and_eq_true]
  constructor
  · rintro ⟨hpos, hneg⟩
    exact ⟨⟨fun v hv => hpos v (Or.inl hv), fun v hv => hneg v (Or.inl hv)⟩,
      ⟨fun v hv => hpos v (Or.inr hv), fun v hv => hneg v (Or.inr hv)⟩⟩
  · rintro ⟨⟨hp1, hn1⟩, ⟨hp2, hn2⟩⟩
    exact ⟨fun v hv => hv.elim (hp1 v) (hp2 v), fun v hv => hv.elim (hn1 v) (hn2 v)⟩

/-- Complementary-literal monomials evaluate identically to `false` on every Boolean assignment. -/
theorem TwinMonomial.evalBool_false_of_not_disjoint {V : Type} [DecidableEq V]
    {m : TwinMonomial V} (h : ¬ m.IsConsistent) (a : V → Bool) :
    m.evalBool a = false := by
  rw [TwinMonomial.IsConsistent, Finset.not_disjoint_iff] at h
  obtain ⟨v, hvp, hvn⟩ := h
  cases hev : m.evalBool a
  · rfl
  · exfalso
    rw [TwinMonomial.evalBool_eq_true_iff] at hev
    have ht := hev.1 v hvp
    have hf := hev.2 v hvn
    rw [ht] at hf
    exact Bool.noConfusion hf

/-- On `{0, 1}^V`, `evalRing` matches the `0/1` indicator of `evalBool`. -/
theorem TwinMonomial.evalRing_boolToRing {V R : Type} [DecidableEq V] [CommRing R]
    (m : TwinMonomial V) (a : V → Bool) :
    m.evalRing (boolToRing a : V → R) = if m.evalBool a then 1 else 0 := by
  classical
  unfold TwinMonomial.evalRing boolToRing
  by_cases hm : m.evalBool a = true
  · simp only [hm, ↓reduceIte]
    rw [TwinMonomial.evalBool_eq_true_iff] at hm
    have hp : (∏ v ∈ m.pos, (if a v then (1 : R) else 0)) = 1 :=
      Finset.prod_eq_one fun v hv => by simp [hm.1 v hv]
    have hn : (∏ v ∈ m.neg, (1 - if a v then (1 : R) else 0)) = 1 :=
      Finset.prod_eq_one fun v hv => by simp [hm.2 v hv]
    rw [hp, hn, mul_one]
  · have hmf : m.evalBool a = false := Bool.eq_false_iff.mpr hm
    rw [hmf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [TwinMonomial.evalBool_eq_true_iff, not_and_or] at hm
    rcases hm with hnp | hnn
    · push Not at hnp
      obtain ⟨v, hv, hav⟩ := hnp
      have havf : a v = false := Bool.eq_false_iff.mpr hav
      have hzero : (∏ u ∈ m.pos, (if a u then (1 : R) else 0)) = 0 :=
        Finset.prod_eq_zero hv (by simp [havf])
      rw [hzero, zero_mul]
    · push Not at hnn
      obtain ⟨v, hv, hav⟩ := hnn
      have havt : a v = true := Bool.not_eq_false _ |>.mp hav
      have hzero : (∏ u ∈ m.neg, (1 - if a u then (1 : R) else 0)) = 0 :=
        Finset.prod_eq_zero hv (by simp [havt])
      rw [hzero, mul_zero]

/-- `TwinMonomial` lifted into `MvPolynomial (V ⊕ V) R` where `Sum.inl v` represents `x_v` and
`Sum.inr v` represents the twin variable `\bar{x}_v`. -/
noncomputable def TwinMonomial.toTwinMv {V R : Type} [DecidableEq V] [CommRing R]
    (m : TwinMonomial V) : MvPolynomial (V ⊕ V) R :=
  (∏ v ∈ m.pos, MvPolynomial.X (Sum.inl v)) * (∏ v ∈ m.neg, MvPolynomial.X (Sum.inr v))

/-- Evaluating `toTwinMv` at `(boolToRing a, 1 - boolToRing a)` agrees with `evalBool`. -/
theorem TwinMonomial.eval_toTwinMv_bool {V R : Type} [DecidableEq V] [CommRing R]
    (m : TwinMonomial V) (a : V → Bool) :
    MvPolynomial.eval (Sum.elim (boolToRing a : V → R) (fun v => 1 - boolToRing a v))
        (m.toTwinMv (R := R)) =
      if m.evalBool a then 1 else 0 := by
  unfold TwinMonomial.toTwinMv
  simp only [map_mul, map_prod, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
  exact m.evalRing_boolToRing a

/-- A weakening term `(coeff, axIdx, mult)` representing `coeff * (mult * axioms[axIdx])`. -/
structure NSWeakeningTerm (R : Type) {V : Type} [DecidableEq V]
    (axioms : List (TwinMonomial V)) where
  coeff : R
  axIdx : Fin axioms.length
  mult : TwinMonomial V

/-- The underlying twin-variable weakening `mult * axioms[axIdx]`. -/
def NSWeakeningTerm.weakening {R : Type} {V : Type} [DecidableEq V]
    {axioms : List (TwinMonomial V)} (t : NSWeakeningTerm R axioms) : TwinMonomial V :=
  t.mult.mul axioms[t.axIdx.val]

/-- Weakening-form Nullstellensatz proof `1 = ∑_W c_W W` (`Remark 10`) over `{0, 1}^V`. -/
structure NSWeakeningProof (R : Type) [CommRing R] {V : Type} [DecidableEq V]
    (axioms : List (TwinMonomial V)) where
  terms : List (NSWeakeningTerm R axioms)
  eval_eq_one : ∀ a : V → Bool,
    (terms.map fun t => if t.weakening.evalBool a then t.coeff else 0).sum = 1

/-- Total coefficient size (`\ell_1` norm `∑ |c_W|`) of an `NSWeakeningProof`. -/
def NSWeakeningProof.totalCoeffSize {R : Type} [CommRing R] [LinearOrder R]
    {V : Type} [DecidableEq V] {axioms : List (TwinMonomial V)}
    (π : NSWeakeningProof R axioms) : R :=
  (π.terms.map fun t => |t.coeff|).sum

/-- Total number of weakening terms in an `NSWeakeningProof`. -/
def NSWeakeningProof.monomialTermCount {R : Type} [CommRing R]
    {V : Type} [DecidableEq V] {axioms : List (TwinMonomial V)}
    (π : NSWeakeningProof R axioms) : Nat :=
  π.terms.length

/-- A twin-variable decomposition of a polynomial `q_i = ∑_r c_{i, r} r` (`Definition 7`). -/
abbrev TwinPolyDecomp (R : Type) {V : Type} [DecidableEq V] := List (R × TwinMonomial V)

/-- Total coefficient size `∑ |c|` of a twin-variable polynomial decomposition. -/
def TwinPolyDecomp.coeffSize {R : Type} [CommRing R] [LinearOrder R]
    {V : Type} [DecidableEq V] (q : TwinPolyDecomp R (V := V)) : R :=
  (q.map fun t => |t.1|).sum

/-- Polynomial in `MvPolynomial (V ⊕ V) R` denoted by a `TwinPolyDecomp`. -/
noncomputable def TwinPolyDecomp.toTwinMv {R : Type} [CommRing R]
    {V : Type} [DecidableEq V] (q : TwinPolyDecomp R (V := V)) : MvPolynomial (V ⊕ V) R :=
  (q.map fun t => MvPolynomial.C t.1 * t.2.toTwinMv).sum

/-- General Nullstellensatz proof with twin-variable polynomial decompositions (`Definition 9`):
`1 = ∑_i p_i q_i + ∑_j (x_j^2 - x_j) g_j + ∑_j (x_j + \bar{x}_j - 1) h_j` in `R[x, \bar{x}]`. -/
structure NSGeneralCoeffProof (R : Type) [CommRing R] {V : Type} [DecidableEq V] [Fintype V]
    (axioms : List (TwinMonomial V)) where
  axDecomps : Fin axioms.length → TwinPolyDecomp R (V := V)
  boolPolys : V → MvPolynomial (V ⊕ V) R
  twinPolys : V → MvPolynomial (V ⊕ V) R
  sum_eq_one :
    (∑ i : Fin axioms.length,
        axioms[i.val].toTwinMv * (axDecomps i).toTwinMv) +
      (∑ j : V,
        (MvPolynomial.X (Sum.inl j) ^ 2 - MvPolynomial.X (Sum.inl j)) * boolPolys j) +
      (∑ j : V,
        (MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j) - 1) * twinPolys j) = 1

/-- Total coefficient size `∑_i coeffSize(q_i)` of an `NSGeneralCoeffProof` (`Definition 9`). -/
def NSGeneralCoeffProof.totalCoeffSize {R : Type} [CommRing R] [LinearOrder R]
    {V : Type} [DecidableEq V] [Fintype V] {axioms : List (TwinMonomial V)}
    (π : NSGeneralCoeffProof R axioms) : R :=
  ∑ i : Fin axioms.length, (π.axDecomps i).coeffSize

private theorem eval_twinPolyDecomp_bool {R : Type} [CommRing R] {V : Type} [DecidableEq V]
    (q : TwinPolyDecomp R (V := V)) (a : V → Bool) :
    MvPolynomial.eval (Sum.elim (boolToRing a : V → R) (fun v => 1 - boolToRing a v))
        q.toTwinMv =
      (q.map fun t => if t.2.evalBool a then t.1 else 0).sum := by
  induction q with
  | nil => simp [TwinPolyDecomp.toTwinMv]
  | cons hd tl ih =>
      simp only [TwinPolyDecomp.toTwinMv, List.map_cons, List.sum_cons, map_add, map_mul,
        MvPolynomial.eval_C, TwinMonomial.eval_toTwinMv_bool] at ih ⊢
      rw [ih]
      congr 1
      cases hd.2.evalBool a <;> simp

private theorem map_sum_finRange_eq {S : Type} [AddCommMonoid S] :
    ∀ {k : Nat} (f : Fin k → S), ((List.finRange k).map f).sum = ∑ i : Fin k, f i
  | 0, _ => by simp
  | k + 1, f => by
      rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ, List.map_map]
      exact congrArg (f 0 + ·) (map_sum_finRange_eq (fun i => f i.succ))

private theorem list_sum_flatMap {α S : Type} [AddCommMonoid S] (l : List α) (g : α → List S) :
    (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Compiles any general `NSGeneralCoeffProof` (`Definition 9`) into an `NSWeakeningProof`
(`Remark 10`) with **identical** `totalCoeffSize`. -/
noncomputable def NSGeneralCoeffProof.toWeakeningProof {R : Type} [CommRing R]
    {V : Type} [DecidableEq V] [Fintype V] {axioms : List (TwinMonomial V)}
    (π : NSGeneralCoeffProof R axioms) : NSWeakeningProof R axioms where
  terms := (List.finRange axioms.length).flatMap fun i =>
    (π.axDecomps i).map fun t => ⟨t.1, i, t.2⟩
  eval_eq_one a := by
    let env : V ⊕ V → R := Sum.elim (boolToRing a) (fun v => 1 - boolToRing a v)
    have hev := congrArg (MvPolynomial.eval env) π.sum_eq_one
    have hbool0 :
        (∑ j : V, MvPolynomial.eval env
          ((MvPolynomial.X (Sum.inl j) ^ 2 - MvPolynomial.X (Sum.inl j)) *
            π.boolPolys j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [map_mul, map_sub, map_pow, MvPolynomial.eval_X, env, Sum.elim_inl]
      have h01 : (boolToRing a j : R) ^ 2 - boolToRing a j = 0 := by
        unfold boolToRing
        cases a j <;> simp
      rw [h01, zero_mul]
    have htwin0 :
        (∑ j : V, MvPolynomial.eval env
          ((MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j) - 1) *
            π.twinPolys j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [map_mul, map_sub, map_add, map_one, MvPolynomial.eval_X, env, Sum.elim_inl,
        Sum.elim_inr]
      have hsum1 : (boolToRing a j : R) + (1 - boolToRing a j) - 1 = 0 := by ring
      rw [hsum1, zero_mul]
    simp only [map_add, map_sum, hbool0, htwin0, add_zero, map_one] at hev
    have hterm :
        (∑ i : Fin axioms.length,
          MvPolynomial.eval env (axioms[i.val].toTwinMv * (π.axDecomps i).toTwinMv)) =
        (((List.finRange axioms.length).flatMap fun i =>
            (π.axDecomps i).map fun t => ⟨t.1, i, t.2⟩).map
          fun t : NSWeakeningTerm R axioms =>
            if t.weakening.evalBool a then t.coeff else 0).sum := by
      rw [← map_sum_finRange_eq, List.map_flatMap, list_sum_flatMap]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      dsimp only [env]
      simp only [map_mul, TwinMonomial.eval_toTwinMv_bool,
        eval_twinPolyDecomp_bool, List.map_map, Function.comp_def]
      change (if axioms[i.val].evalBool a then (1 : R) else 0) *
          ((π.axDecomps i).map fun t => if t.2.evalBool a then t.1 else 0).sum =
        ((π.axDecomps i).map fun x =>
          if (x.2.mul axioms[i.val]).evalBool a then x.1 else 0).sum
      cases hax : axioms[i.val].evalBool a
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]
        symm
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
        simp [TwinMonomial.evalBool_mul, hax]
      · simp only [↓reduceIte, one_mul]
        congr 1
        refine List.map_congr_left fun x _ => ?_
        simp [TwinMonomial.evalBool_mul, hax]
    rw [← hterm]
    exact hev

/-- Compiling `NSGeneralCoeffProof` to `NSWeakeningProof` preserves `totalCoeffSize` exactly. -/
theorem NSGeneralCoeffProof.toWeakeningProof_totalCoeffSize {R : Type}
    [CommRing R] [LinearOrder R] {V : Type} [DecidableEq V] [Fintype V]
    {axioms : List (TwinMonomial V)} (π : NSGeneralCoeffProof R axioms) :
    π.toWeakeningProof.totalCoeffSize = π.totalCoeffSize := by
  unfold NSWeakeningProof.totalCoeffSize NSGeneralCoeffProof.totalCoeffSize
    NSGeneralCoeffProof.toWeakeningProof
  dsimp only
  rw [← map_sum_finRange_eq, List.map_flatMap, list_sum_flatMap]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [TwinPolyDecomp.coeffSize, List.map_map, Function.comp_def]

/-- Linear evaluation `\hat{D}(f) = ∑_{a : V → Bool} D(a) * f(a)` induced by dual weights `D`. -/
def dualHat {R : Type} [CommRing R] {V : Type} [DecidableEq V] [Fintype V]
    (D : (V → Bool) → R) (f : (V → Bool) → R) : R :=
  ∑ a : V → Bool, D a * f a

/-- **`Proposition 12` (LP Weak Duality for Nullstellensatz Total Coefficient Size):**
if `D : (V → Bool) → R` satisfies `|\hat{D}(W)| ≤ 1` for every weakening `W` of an axiom in
`axioms`, then every `NSWeakeningProof R axioms` has `totalCoeffSize ≥ \hat{D}(1)`. -/
theorem prop12_weak_duality {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {V : Type} [DecidableEq V] [Fintype V]
    {axioms : List (TwinMonomial V)} (D : (V → Bool) → R)
    (hdual : ∀ (i : Fin axioms.length) (r : TwinMonomial V),
      |dualHat D (fun a => if (r.mul axioms[i.val]).evalBool a then 1 else 0)| ≤ 1)
    (π : NSWeakeningProof R axioms) :
    dualHat D (fun _ => 1) ≤ π.totalCoeffSize := by
  have hsum_one :
      dualHat D (fun _ => 1) =
        (π.terms.map fun t =>
          t.coeff * dualHat D (fun a => if t.weakening.evalBool a then 1 else 0)).sum := by
    unfold dualHat
    have h1 : ∀ a : V → Bool,
        D a * 1 =
          (π.terms.map fun t =>
            D a * (if t.weakening.evalBool a then t.coeff else 0)).sum := by
      intro a
      rw [mul_one]
      have hev := π.eval_eq_one a
      calc D a = D a * 1 := (mul_one _).symm
        _ = D a * (π.terms.map fun t => if t.weakening.evalBool a then t.coeff else 0).sum := by
          rw [hev]
        _ = (π.terms.map fun t => D a * (if t.weakening.evalBool a then t.coeff else 0)).sum := by
          clear hev
          induction π.terms with
          | nil => simp
          | cons hd tl ih => simp [mul_add, ih]
    simp_rw [h1]
    clear h1
    induction π.terms with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        cases hd.weakening.evalBool a <;> simp [mul_comm]
  rw [hsum_one]
  unfold NSWeakeningProof.totalCoeffSize
  induction π.terms with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hhd : hd.coeff * dualHat D (fun a => if hd.weakening.evalBool a then 1 else 0) ≤
          |hd.coeff| := by
        have hle1 : |dualHat D (fun a => if hd.weakening.evalBool a then 1 else 0)| ≤ 1 :=
          hdual hd.axIdx hd.mult
        calc hd.coeff * dualHat D (fun a => if hd.weakening.evalBool a then 1 else 0)
            ≤ |hd.coeff * dualHat D (fun a => if hd.weakening.evalBool a then 1 else 0)| :=
              le_abs_self _
          _ = |hd.coeff| * |dualHat D (fun a => if hd.weakening.evalBool a then 1 else 0)| :=
              abs_mul _ _
          _ ≤ |hd.coeff| * 1 := mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
          _ = |hd.coeff| := mul_one _
      exact add_le_add hhd ih

/-- Weak duality corollary directly for general `NSGeneralCoeffProof` (`Definition 9`). -/
theorem prop12_weak_duality_general {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {V : Type} [DecidableEq V] [Fintype V]
    {axioms : List (TwinMonomial V)} (D : (V → Bool) → R)
    (hdual : ∀ (i : Fin axioms.length) (r : TwinMonomial V),
      |dualHat D (fun a => if (r.mul axioms[i.val]).evalBool a then 1 else 0)| ≤ 1)
    (π : NSGeneralCoeffProof R axioms) :
    dualHat D (fun _ => 1) ≤ π.totalCoeffSize := by
  rw [← π.toWeakeningProof_totalCoeffSize]
  exact prop12_weak_duality D hdual π.toWeakeningProof

/-! ## Section 2: `PHP_n` / `FPHP_n`, Single-Hole Assignments, & Symmetric Dual `D` -/

/-- Pigeon totality axiom `∏_{j < n} \bar{x}_{i, j} = 0` for pigeon `i : Fin (n + 1)`. -/
def phpPigeonAxiom (n : Nat) (i : Fin (n + 1)) : TwinMonomial (Fin ((n + 1) * n)) where
  pos := ∅
  neg := Finset.univ.image (phpVar n i)

/-- Hole injectivity axiom `x_{i₁, j} x_{i₂, j} = 0` for `i₁, i₂ : Fin (n + 1)` and hole `j`. -/
def phpHoleAxiom (n : Nat) (i₁ i₂ : Fin (n + 1)) (j : Fin n) :
    TwinMonomial (Fin ((n + 1) * n)) where
  pos := {phpVar n i₁ j, phpVar n i₂ j}
  neg := ∅

/-- Functionality axiom `x_{i, j₁} x_{i, j₂} = 0` for pigeon `i` and holes `j₁, j₂`. -/
def fphpFuncAxiom (n : Nat) (i : Fin (n + 1)) (j₁ j₂ : Fin n) :
    TwinMonomial (Fin ((n + 1) * n)) where
  pos := {phpVar n i j₁, phpVar n i j₂}
  neg := ∅

/-- Canonical axiom list of relational `PHP_n` (`n + 1` pigeons, `n` holes) (`Definition 13`). -/
def phpTwinAxioms (n : Nat) : List (TwinMonomial (Fin ((n + 1) * n))) :=
  (List.finRange (n + 1)).map (phpPigeonAxiom n) ++
    (List.finRange (n + 1)).flatMap fun i₁ =>
      ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
        (List.finRange n).map fun j => phpHoleAxiom n i₁ i₂ j

/-- Canonical axiom list of functional `FPHP_n` (`PHP_n` plus at-most-one-hole axioms). -/
def fphpTwinAxioms (n : Nat) : List (TwinMonomial (Fin ((n + 1) * n))) :=
  phpTwinAxioms n ++
    (List.finRange (n + 1)).flatMap fun i =>
      (List.finRange n).flatMap fun j₁ =>
        ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ =>
          fphpFuncAxiom n i j₁ j₂

/-- Membership of every pigeon totality axiom in `phpTwinAxioms n` and `fphpTwinAxioms n`. -/
theorem phpPigeonAxiom_mem_phpTwinAxioms (n : Nat) (i : Fin (n + 1)) :
    phpPigeonAxiom n i ∈ phpTwinAxioms n :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

/-- Membership of every hole injectivity axiom (`i₁ < i₂`) in `phpTwinAxioms n`. -/
theorem phpHoleAxiom_mem_phpTwinAxioms {n : Nat} {i₁ i₂ : Fin (n + 1)}
    (hlt : i₁.val < i₂.val) (j : Fin n) :
    phpHoleAxiom n i₁ i₂ j ∈ phpTwinAxioms n := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁, ?_⟩)
  refine List.mem_flatMap.mpr ⟨i₂, ?_, ?_⟩
  · exact List.mem_filter.mpr ⟨List.mem_finRange i₂, decide_eq_true hlt⟩
  · exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩

/-- Single-hole assignments `f : Fin (n + 1) → Fin n` (`n^ (n + 1)` total). -/
abbrev SingleHoleAssign (n : Nat) := Fin (n + 1) → Fin n

/-- Boolean assignment encoding a `SingleHoleAssign n` (`x_{i, j} = 1 ↔ f i = j`). -/
def singleHoleToBool (n : Nat) (f : SingleHoleAssign n) : Fin ((n + 1) * n) → Bool :=
  fun v => let p := decodePhpVar n v; decide (f p.1 = p.2)

@[simp] private theorem decodePhpVar_phpVar' {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    decodePhpVar n (phpVar n i j) = (i, j) := by
  have h := phpVar_decodePhpVar n (phpVar n i j)
  obtain ⟨hi, hj⟩ := phpVar_inj h
  exact Prod.ext hi hj

/-- `singleHoleToBool n f` is injective: distinct `SingleHoleAssign`s yield distinct Boolean
assignments whenever `1 ≤ n` (in fact for all `n`). -/
theorem singleHoleToBool_injective {n : Nat} : Function.Injective (singleHoleToBool n) := by
  intro f g hfg
  funext i
  have hv := congrFun hfg (phpVar n i (f i))
  simp only [singleHoleToBool, decodePhpVar_phpVar', decide_true] at hv
  exact (decide_eq_true_eq.mp hv.symm).symm

/-- Every pigeon axiom vanishes on every `singleHoleToBool n f`. -/
theorem phpPigeonAxiom_eval_singleHole (n : Nat) (i : Fin (n + 1)) (f : SingleHoleAssign n) :
    (phpPigeonAxiom n i).evalBool (singleHoleToBool n f) = false := by
  cases hev : (phpPigeonAxiom n i).evalBool (singleHoleToBool n f)
  · rfl
  · exfalso
    rw [TwinMonomial.evalBool_eq_true_iff] at hev
    have hmem : phpVar n i (f i) ∈ (phpPigeonAxiom n i).neg :=
      Finset.mem_image.mpr ⟨f i, Finset.mem_univ _, rfl⟩
    have hf := hev.2 _ hmem
    simp [singleHoleToBool] at hf

/-- Every functionality axiom (`j₁ ≠ j₂`) vanishes on every `singleHoleToBool n f`. -/
theorem fphpFuncAxiom_eval_singleHole {n : Nat} (i : Fin (n + 1)) {j₁ j₂ : Fin n}
    (hne : j₁ ≠ j₂) (f : SingleHoleAssign n) :
    (fphpFuncAxiom n i j₁ j₂).evalBool (singleHoleToBool n f) = false := by
  cases hev : (fphpFuncAxiom n i j₁ j₂).evalBool (singleHoleToBool n f)
  · rfl
  · exfalso
    rw [TwinMonomial.evalBool_eq_true_iff] at hev
    have h1 := hev.1 (phpVar n i j₁) (by simp [fphpFuncAxiom])
    have h2 := hev.1 (phpVar n i j₂) (by simp [fphpFuncAxiom])
    simp only [singleHoleToBool, decodePhpVar_phpVar', decide_eq_true_eq] at h1 h2
    exact hne (h1.symm.trans h2)

/-- Every hole injectivity axiom `phpHoleAxiom n i₁ i₂ j` forces `f i₁ = j ∧ f i₂ = j`. -/
theorem phpHoleAxiom_eval_singleHole_iff {n : Nat} (i₁ i₂ : Fin (n + 1)) (j : Fin n)
    (f : SingleHoleAssign n) :
    (phpHoleAxiom n i₁ i₂ j).evalBool (singleHoleToBool n f) = true ↔ f i₁ = j ∧ f i₂ = j := by
  simp [TwinMonomial.evalBool_eq_true_iff, phpHoleAxiom, singleHoleToBool]

/-- Indicator predicate `allDiff S f`: all pigeons in `S` map to distinct holes under `f`. -/
def allDiff {n : Nat} (S : Finset (Fin (n + 1))) (f : SingleHoleAssign n) : Prop :=
  ∀ i₁ ∈ S, ∀ i₂ ∈ S, i₁ ≠ i₂ → f i₁ ≠ f i₂

instance {n : Nat} (S : Finset (Fin (n + 1))) (f : SingleHoleAssign n) :
    Decidable (allDiff S f) :=
  inferInstanceAs (Decidable (∀ i₁ ∈ S, ∀ i₂ ∈ S, i₁ ≠ i₂ → f i₁ ≠ f i₂))

/-- Indicator function `J_S : SingleHoleAssign n → ℚ` (`Definition 14`). -/
def jIndicator (n : Nat) (S : Finset (Fin (n + 1))) (f : SingleHoleAssign n) : ℚ :=
  if allDiff S f then 1 else 0

/-- Proper pigeon subsets `S ⊊ [n + 1]` (`S.card ≤ n`). -/
def properPigeonSubsets (n : Nat) : Finset (Finset (Fin (n + 1))) :=
  Finset.univ.filter fun S => S ≠ Finset.univ

/-- Dual coefficient `c_S = (-1)^{n - |S|} · (n - |S|)! / n^{n - |S|}` (`Definition 15`). -/
def cCoeff (n : Nat) (S : Finset (Fin (n + 1))) : ℚ :=
  ((-1 : ℚ) ^ (n - S.card)) * ((Nat.factorial (n - S.card) : ℚ) / (n : ℚ) ^ (n - S.card))

/-- Unnormalized symmetric dual `D = ∑_{S ⊊ [n + 1]} c_S J_S` (`Definition 15`). -/
def dualD (n : Nat) (f : SingleHoleAssign n) : ℚ :=
  ∑ S ∈ properPigeonSubsets n, cCoeff n S * jIndicator n S f

/-- Uniform expectation `E[F] = (∑ f : SingleHoleAssign n, F f) / n^(n + 1)`. -/
def expQ (n : Nat) (F : SingleHoleAssign n → ℚ) : ℚ :=
  (∑ f : SingleHoleAssign n, F f) / (n : ℚ) ^ (n + 1)

private theorem mem_properPigeonSubsets_iff {n : Nat} (S : Finset (Fin (n + 1))) :
    S ∈ properPigeonSubsets n ↔ S.card ≤ n := by
  simp only [properPigeonSubsets, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  constructor
  · intro hne
    have hlt : S.card < Fintype.card (Fin (n + 1)) :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
    rw [Fintype.card_fin] at hlt
    exact Nat.lt_succ_iff.mp hlt
  · intro hle heq
    have hcard : S.card = n + 1 := by simpa [Fintype.card_fin] using congrArg Finset.card heq
    omega

/-- Splitting a single-hole assignment `f : Fin (n + 1) → Fin n` at pigeon `i`. -/
def splitAtPigeon {n : Nat} (i : Fin (n + 1)) :
    SingleHoleAssign n ≃ Fin n × ({k : Fin (n + 1) // k ≠ i} → Fin n) where
  toFun f := (f i, fun k => f k.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv f := by
    funext j
    dsimp only
    split_ifs with h
    · rw [h]
    · rfl
  right_inv p := by
    refine Prod.ext (by simp) (funext fun x => ?_)
    simp [x.2]

private theorem allDiff_insert_iff {n : Nat} {i : Fin (n + 1)} {T : Finset (Fin (n + 1))}
    (hi : i ∉ T) (f : SingleHoleAssign n) :
    allDiff (insert i T) f ↔ allDiff T f ∧ f i ∉ T.image f := by
  constructor
  · intro h
    refine ⟨fun a ha b hb hab => h a (Finset.mem_insert_of_mem ha) b
        (Finset.mem_insert_of_mem hb) hab, ?_⟩
    intro himg
    obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp himg
    have hne : a ≠ i := fun heq => hi (heq ▸ ha)
    exact h a (Finset.mem_insert_of_mem ha) i (Finset.mem_insert_self i T) hne hfa
  · rintro ⟨hT, hfi⟩ a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | haT
    · rcases Finset.mem_insert.mp hb with rfl | hbT
      · exact absurd rfl hab
      · intro heq
        exact hfi (Finset.mem_image.mpr ⟨b, hbT, heq.symm⟩)
    · rcases Finset.mem_insert.mp hb with rfl | hbT
      · intro heq
        exact hfi (Finset.mem_image.mpr ⟨a, haT, heq⟩)
      · exact hT a haT b hbT hab

private theorem card_image_of_allDiff {n : Nat} {T : Finset (Fin (n + 1))}
    {f : SingleHoleAssign n} (hT : allDiff T f) :
    (T.image f).card = T.card :=
  Finset.card_image_of_injOn fun a ha b hb hfab => by
    by_contra hne
    exact hT a ha b hb hne hfab

private theorem cCoeff_insert {n : Nat} {i : Fin (n + 1)} {T : Finset (Fin (n + 1))}
    (hi : i ∉ T) (hT : T.card < n) :
    cCoeff n (insert i T) = -((n : ℚ) / (n - T.card : ℚ)) * cCoeff n T := by
  have hcard : (insert i T).card = T.card + 1 := Finset.card_insert_of_notMem hi
  have hsub : n - T.card = (n - (T.card + 1)) + 1 := by omega
  have hpos_n : (n : ℚ) ≠ 0 := by
    have : 0 < n := by omega
    exact_mod_cast this.ne'
  have hpos_d : ((n - T.card : Nat) : ℚ) ≠ 0 := by
    have : 0 < n - T.card := by omega
    exact_mod_cast this.ne'
  have hq : ((n - T.card : Nat) : ℚ) = ((n - (T.card + 1) : Nat) : ℚ) + 1 := by
    exact_mod_cast hsub
  have hcast_sub : ((n - T.card : Nat) : ℚ) = (n : ℚ) - (T.card : ℚ) := by
    rw [Nat.cast_sub (by omega)]
  unfold cCoeff
  rw [hcard, hsub, Nat.factorial_succ, pow_succ, pow_succ]
  push_cast
  have hne_pow : (n : ℚ) ^ (n - (T.card + 1)) ≠ 0 := pow_ne_zero _ hpos_n
  rw [← hcast_sub]
  field_simp [hpos_n, hpos_d, hne_pow]
  exact hq

private theorem sum_splitAtPigeon {n : Nat} (i : Fin (n + 1)) (F : SingleHoleAssign n → ℚ) :
    (∑ f : SingleHoleAssign n, F f) =
      ∑ g : ({k : Fin (n + 1) // k ≠ i} → Fin n),
        ∑ h : Fin n, F ((splitAtPigeon i).symm (h, g)) := by
  rw [Fintype.sum_equiv (splitAtPigeon i) F
      (fun p => F ((splitAtPigeon i).symm p)) (fun f => by simp)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

private theorem allDiff_split_indep {n : Nat} {i : Fin (n + 1)} {T : Finset (Fin (n + 1))}
    (hi : i ∉ T) (g : {k : Fin (n + 1) // k ≠ i} → Fin n) (h₁ h₂ : Fin n) :
    allDiff T ((splitAtPigeon i).symm (h₁, g)) ↔
      allDiff T ((splitAtPigeon i).symm (h₂, g)) := by
  have heq : ∀ a ∈ T,
      ((splitAtPigeon i).symm (h₁, g)) a = ((splitAtPigeon i).symm (h₂, g)) a := by
    intro a ha
    have hne : a ≠ i := fun h => hi (h ▸ ha)
    simp [splitAtPigeon, hne]
  constructor <;> intro hd a ha b hb hab <;>
    simpa [heq a ha, heq b hb] using hd a ha b hb hab

private theorem jIndicator_split_indep {n : Nat} {i : Fin (n + 1)} {T : Finset (Fin (n + 1))}
    (hi : i ∉ T) (g : {k : Fin (n + 1) // k ≠ i} → Fin n) (h₁ h₂ : Fin n) :
    jIndicator n T ((splitAtPigeon i).symm (h₁, g)) =
      jIndicator n T ((splitAtPigeon i).symm (h₂, g)) := by
  unfold jIndicator
  simp only [allDiff_split_indep hi g h₁ h₂]

private theorem lemma16_pair_cancel {n : Nat} {i : Fin (n + 1)} {T : Finset (Fin (n + 1))}
    (hi : i ∉ T) (hT : T.card < n) (p : SingleHoleAssign n → ℚ)
    (hp : ∀ f₁ f₂ : SingleHoleAssign n, (∀ k ≠ i, f₁ k = f₂ k) → p f₁ = p f₂) :
    (∑ f : SingleHoleAssign n,
        (cCoeff n T * jIndicator n T f +
          cCoeff n (insert i T) * jIndicator n (insert i T) f) * p f) = 0 := by
  have hn0 : 0 < n := by omega
  let h0 : Fin n := ⟨0, hn0⟩
  rw [sum_splitAtPigeon i]
  refine Finset.sum_eq_zero fun g _ => ?_
  set f₀ : SingleHoleAssign n := (splitAtPigeon i).symm (h0, g)
  have hp_const : ∀ h : Fin n, p ((splitAtPigeon i).symm (h, g)) = p f₀ := fun h =>
    hp _ f₀ fun k hk => by simp [f₀, splitAtPigeon, hk]
  have hJ_const : ∀ h : Fin n,
      jIndicator n T ((splitAtPigeon i).symm (h, g)) = jIndicator n T f₀ := fun h =>
    jIndicator_split_indep hi g h h0
  have hsum_T : (∑ h : Fin n,
      cCoeff n T * jIndicator n T ((splitAtPigeon i).symm (h, g)) *
        p ((splitAtPigeon i).symm (h, g))) =
      (n : ℚ) * (cCoeff n T * jIndicator n T f₀ * p f₀) := by
    simp_rw [hp_const, hJ_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hsum_ins : (∑ h : Fin n,
      cCoeff n (insert i T) * jIndicator n (insert i T) ((splitAtPigeon i).symm (h, g)) *
        p ((splitAtPigeon i).symm (h, g))) =
      ((n - T.card : Nat) : ℚ) * (cCoeff n (insert i T) * jIndicator n T f₀ * p f₀) := by
    by_cases had : allDiff T f₀
    · have had_h : ∀ h : Fin n, allDiff T ((splitAtPigeon i).symm (h, g)) := fun h =>
        (allDiff_split_indep hi g h h0).mpr had
      have himg_eq : ∀ h : Fin n,
          T.image ((splitAtPigeon i).symm (h, g)) = T.image f₀ := fun h =>
        Finset.image_congr fun a ha => by
          have hne : a ≠ i := fun heq => hi (heq ▸ ha)
          simp [f₀, splitAtPigeon, hne]
      have hcard_img : (T.image f₀).card = T.card := card_image_of_allDiff had
      have hval_i : ∀ h : Fin n, ((splitAtPigeon i).symm (h, g)) i = h := fun h => by
        simp [splitAtPigeon]
      have hsum_ind : (∑ h : Fin n, jIndicator n (insert i T) ((splitAtPigeon i).symm (h, g))) =
          ((n - T.card : Nat) : ℚ) := by
        have hcongr : ∀ h : Fin n,
            jIndicator n (insert i T) ((splitAtPigeon i).symm (h, g)) =
              if h ∉ T.image f₀ then (1 : ℚ) else 0 := fun h => by
          unfold jIndicator
          by_cases hm : h ∉ T.image f₀
          · have h1 : allDiff (insert i T) ((splitAtPigeon i).symm (h, g)) :=
              (allDiff_insert_iff hi _).mpr ⟨had_h h, by rw [himg_eq h, hval_i h]; exact hm⟩
            simp only [h1, ↓reduceIte]
            split_ifs
            rfl
          · have h1 : ¬ allDiff (insert i T) ((splitAtPigeon i).symm (h, g)) := fun ha =>
              hm (by simpa [himg_eq h, hval_i h] using ((allDiff_insert_iff hi _).mp ha).2)
            simp only [h1, ↓reduceIte]
            split_ifs <;> first | rfl | contradiction
        simp_rw [hcongr, Finset.sum_boole]
        have hsub_card : (Finset.univ.filter fun h : Fin n => h ∉ T.image f₀).card =
            n - T.card := by
          rw [show (Finset.univ.filter fun h : Fin n => h ∉ T.image f₀) =
              Finset.univ \ T.image f₀ by ext x; simp]
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            hcard_img]
        rw [hsub_card]
      calc (∑ h : Fin n,
              cCoeff n (insert i T) *
                jIndicator n (insert i T) ((splitAtPigeon i).symm (h, g)) *
                p ((splitAtPigeon i).symm (h, g)))
          = cCoeff n (insert i T) * p f₀ *
              (∑ h : Fin n, jIndicator n (insert i T) ((splitAtPigeon i).symm (h, g))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [hp_const h]; ring
        _ = ((n - T.card : Nat) : ℚ) * (cCoeff n (insert i T) * jIndicator n T f₀ * p f₀) := by
            rw [hsum_ind]
            simp only [jIndicator, had, ↓reduceIte, mul_one]
            ring
    · have hzero : ∀ h : Fin n,
          jIndicator n (insert i T) ((splitAtPigeon i).symm (h, g)) = 0 := fun h => by
        have hnotT : ¬ allDiff T ((splitAtPigeon i).symm (h, g)) := fun hT' =>
          had ((allDiff_split_indep hi g h h0).mp hT')
        have hnotIns : ¬ allDiff (insert i T) ((splitAtPigeon i).symm (h, g)) := fun h' =>
          hnotT ((allDiff_insert_iff hi _).mp h').1
        simp only [jIndicator, hnotIns, ↓reduceIte]
      simp_rw [hzero]
      simp only [mul_zero, zero_mul, Finset.sum_const_zero, jIndicator, had, ↓reduceIte]
  have hsplit : (∑ h : Fin n,
      (cCoeff n T * jIndicator n T ((splitAtPigeon i).symm (h, g)) +
        cCoeff n (insert i T) * jIndicator n (insert i T) ((splitAtPigeon i).symm (h, g))) *
        p ((splitAtPigeon i).symm (h, g))) =
      (∑ h : Fin n,
        cCoeff n T * jIndicator n T ((splitAtPigeon i).symm (h, g)) *
          p ((splitAtPigeon i).symm (h, g))) +
      (∑ h : Fin n,
        cCoeff n (insert i T) * jIndicator n (insert i T) ((splitAtPigeon i).symm (h, g)) *
          p ((splitAtPigeon i).symm (h, g))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    ring
  rw [hsplit, hsum_T, hsum_ins, cCoeff_insert hi hT]
  have hpos_d : ((n - T.card : Nat) : ℚ) ≠ 0 := by
    have : 0 < n - T.card := by omega
    exact_mod_cast this.ne'
  have hd_sub : (n : ℚ) - (T.card : ℚ) = ((n - T.card : Nat) : ℚ) := by
    rw [← Nat.cast_sub (by omega)]
  rw [hd_sub]
  field_simp [hpos_d]
  ring

/-- **`Lemma 16` (Potechin–Zhang '24):** If `p : SingleHoleAssign n → ℚ` does not depend on
pigeon `i : Fin (n + 1)`, then `E[D * p] = E[J_{[n + 1] \ {i}} * p]`. -/
theorem lemma16_expect_dual_mul_of_indep {n : Nat} (i : Fin (n + 1))
    (p : SingleHoleAssign n → ℚ)
    (hp : ∀ f₁ f₂ : SingleHoleAssign n, (∀ k ≠ i, f₁ k = f₂ k) → p f₁ = p f₂) :
    expQ n (fun f => dualD n f * p f) =
      expQ n (fun f => jIndicator n (Finset.univ \ {i}) f * p f) := by
  unfold expQ
  congr 1
  let s0 : Finset (Fin (n + 1)) := Finset.univ \ {i}
  let noI : Finset (Finset (Fin (n + 1))) :=
    Finset.univ.filter fun T => i ∉ T ∧ T.card < n
  let withI : Finset (Finset (Fin (n + 1))) := noI.image (insert i)
  have hs0_mem : s0 ∈ properPigeonSubsets n := by
    rw [mem_properPigeonSubsets_iff]
    simp [s0, Finset.card_sdiff_of_subset]
  have hs0_card : s0.card = n := by
    simp [s0, Finset.card_sdiff_of_subset]
  have hs0_coeff : cCoeff n s0 = 1 := by
    simp [cCoeff, hs0_card]
  have hnoI_sub : noI ⊆ properPigeonSubsets n := fun T hT => by
    rw [mem_properPigeonSubsets_iff]
    simp only [noI, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact hT.2.le
  have hwithI_sub : withI ⊆ properPigeonSubsets n := fun S hS => by
    rw [mem_properPigeonSubsets_iff]
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    simp only [noI, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rw [Finset.card_insert_of_notMem hT.1]
    exact hT.2
  have hdisj_nw : Disjoint noI withI := by
    rw [Finset.disjoint_left]
    intro T hT hw
    simp only [noI, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hw
    exact hT.1 (Finset.mem_insert_self i U)
  have hs0_nnoI : s0 ∉ noI := by
    simp [noI, hs0_card]
  have hs0_nwithI : s0 ∉ withI := by
    intro hw
    obtain ⟨T, _, heq⟩ := Finset.mem_image.mp hw
    have hi1 : i ∈ insert i T := Finset.mem_insert_self i T
    rw [heq] at hi1
    simp [s0] at hi1
  have hcover : insert s0 (noI ∪ withI) = properPigeonSubsets n := by
    ext S
    constructor
    · intro hS
      rcases Finset.mem_insert.mp hS with rfl | hrest
      · exact hs0_mem
      · rcases Finset.mem_union.mp hrest with hn | hw
        · exact hnoI_sub hn
        · exact hwithI_sub hw
    · intro hS
      rw [mem_properPigeonSubsets_iff] at hS
      by_cases hiS : i ∈ S
      · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
        refine Finset.mem_image.mpr ⟨S.erase i, ?_, Finset.insert_erase hiS⟩
        simp only [noI, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcard_er : (S.erase i).card + 1 = S.card := Finset.card_erase_add_one hiS
        have hlt : (S.erase i).card < n :=
          lt_of_lt_of_le (by rw [← hcard_er]; exact Nat.lt_succ_self _) hS
        exact ⟨Finset.notMem_erase _ _, hlt⟩
      · by_cases hEq : S.card = n
        · refine Finset.mem_insert.mpr (Or.inl ?_)
          have hsub : S ⊆ s0 := fun x hx =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by
              simp only [Finset.mem_singleton]; intro heq; exact hiS (heq ▸ hx)⟩
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hs0_card, hEq])
        · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
          simp only [noI, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hiS, lt_of_le_of_ne hS hEq⟩
  have hinj : Set.InjOn (insert i) (noI : Set (Finset (Fin (n + 1)))) := by
    intro T₁ hT₁ T₂ hT₂ heq
    simp only [Finset.mem_coe, noI, Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
    have := congrArg (fun S => S.erase i) heq
    simpa [Finset.erase_insert hT₁.1, Finset.erase_insert hT₂.1] using this
  have hdual_split : ∀ f : SingleHoleAssign n,
      dualD n f = jIndicator n s0 f +
        ∑ T ∈ noI, (cCoeff n T * jIndicator n T f +
          cCoeff n (insert i T) * jIndicator n (insert i T) f) := by
    intro f
    unfold dualD
    rw [← hcover, Finset.sum_insert (by simp [hs0_nnoI, hs0_nwithI]),
      Finset.sum_union hdisj_nw, hs0_coeff, one_mul]
    congr 1
    rw [Finset.sum_image hinj, ← Finset.sum_add_distrib]
  have hsplit_fun : ∀ f : SingleHoleAssign n,
      dualD n f * p f = jIndicator n s0 f * p f +
        ∑ T ∈ noI, (cCoeff n T * jIndicator n T f +
          cCoeff n (insert i T) * jIndicator n (insert i T) f) * p f := fun f => by
    rw [hdual_split f, add_mul, Finset.sum_mul]
  simp_rw [hsplit_fun, Finset.sum_add_distrib]
  have hcancel : (∑ f : SingleHoleAssign n,
      ∑ T ∈ noI, (cCoeff n T * jIndicator n T f +
        cCoeff n (insert i T) * jIndicator n (insert i T) f) * p f) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun T hT => ?_
    simp only [noI, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact lemma16_pair_cancel hT.1 hT.2 p hp
  rw [hcancel, add_zero]

/-- Falling factorial `n * (n - 1) * ... * (n - k + 1)`. -/
def fallingFact (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => fallingFact n k * (n - k)

/-- `fallingFact n 0 = 1`. -/
@[simp] theorem fallingFact_zero (n : Nat) : fallingFact n 0 = 1 := rfl

/-- `fallingFact n (k + 1) = fallingFact n k * (n - k)`. -/
@[simp] theorem fallingFact_succ (n k : Nat) :
    fallingFact n (k + 1) = fallingFact n k * (n - k) := rfl

/-- `fallingFact n k * (n - k)! = n!` whenever `k ≤ n`. -/
theorem fallingFact_mul_factorial {n k : Nat} (hk : k ≤ n) :
    fallingFact n k * Nat.factorial (n - k) = Nat.factorial n := by
  induction k with
  | zero => simp
  | succ k' ih =>
      rw [fallingFact_succ, Nat.mul_assoc]
      have hsub : n - k' = (n - (k' + 1)) + 1 := by omega
      have hfac : (n - k') * Nat.factorial (n - (k' + 1)) = Nat.factorial (n - k') := by
        rw [hsub, Nat.factorial_succ]
      rw [hfac]
      exact ih (by omega)

/-- `fallingFact n n = n!`. -/
@[simp] theorem fallingFact_self (n : Nat) : fallingFact n n = Nat.factorial n := by
  have h := fallingFact_mul_factorial (le_refl n)
  simpa [Nat.sub_self] using h

/-- Positivity of `fallingFact n k` for `k ≤ n`. -/
theorem fallingFact_pos {n k : Nat} (hk : k ≤ n) : 0 < fallingFact n k := by
  have hmul : 0 < fallingFact n k * Nat.factorial (n - k) := by
    rw [fallingFact_mul_factorial hk]
    exact Nat.factorial_pos n
  exact Nat.pos_of_mul_pos_right hmul

/-- Exact sum `∑ f, jIndicator n S f * jIndicator n (I ∪ U) f` for `I ⊆ S`, `Disjoint U S`, and
`I.card + U.card ≤ n`. -/
private theorem sum_jIndicator_mul_aux (n : Nat) (S I : Finset (Fin (n + 1)))
    (hIS : I ⊆ S) (hSn : S.card ≤ n) :
    ∀ U : Finset (Fin (n + 1)), Disjoint U S → I.card + U.card ≤ n →
      (∑ f : SingleHoleAssign n, jIndicator n S f * jIndicator n (I ∪ U) f) =
        ((n ^ (n + 1 - S.card - U.card) * fallingFact n S.card *
          fallingFact (n - I.card) U.card : Nat) : ℚ) := by
  intro U hdisj hIU
  induction U using Finset.induction_on with
  | empty =>
      simp only [Finset.union_empty, Finset.card_empty, Nat.sub_zero, fallingFact_zero,
        Nat.mul_one]
      have hprod : ∀ f : SingleHoleAssign n,
          jIndicator n S f * jIndicator n I f = jIndicator n S f := fun f => by
        unfold jIndicator
        by_cases hS : allDiff S f
        · have hI : allDiff I f := fun a ha b hb hab => hS a (hIS ha) b (hIS hb) hab
          simp [hS, hI]
        · simp [hS]
      simp_rw [hprod]
      clear hprod hIU hdisj hIS I
      induction S using Finset.induction_on with
      | empty =>
          simp [jIndicator, allDiff, Fintype.card_fin]
      | @insert i S' hi ih =>
          have hS'n : S'.card ≤ n := by
            rw [Finset.card_insert_of_notMem hi] at hSn
            omega
          have hIHS' := ih hS'n
          rw [Finset.card_insert_of_notMem hi, sum_splitAtPigeon i]
          let h0 : Fin n := ⟨0, by rw [Finset.card_insert_of_notMem hi] at hSn; omega⟩
          have hinner : ∀ g : ({k : Fin (n + 1) // k ≠ i} → Fin n),
              (∑ h : Fin n, jIndicator n (insert i S') ((splitAtPigeon i).symm (h, g))) =
                ((n - S'.card : Nat) : ℚ) *
                  jIndicator n S' ((splitAtPigeon i).symm (h0, g)) := by
            intro g
            set f₀ := (splitAtPigeon i).symm (h0, g)
            by_cases had : allDiff S' f₀
            · have had_h : ∀ h : Fin n, allDiff S' ((splitAtPigeon i).symm (h, g)) := fun h =>
                (allDiff_split_indep hi g h h0).mpr had
              have himg : ∀ h : Fin n,
                  S'.image ((splitAtPigeon i).symm (h, g)) = S'.image f₀ := fun h =>
                Finset.image_congr fun a ha => by
                  have hne : a ≠ i := fun heq => hi (heq ▸ ha)
                  simp [f₀, splitAtPigeon, hne]
              have hcard_img : (S'.image f₀).card = S'.card := card_image_of_allDiff had
              have hval_i : ∀ h : Fin n, ((splitAtPigeon i).symm (h, g)) i = h := fun h => by
                simp [splitAtPigeon]
              have hcongr : ∀ h : Fin n,
                  jIndicator n (insert i S') ((splitAtPigeon i).symm (h, g)) =
                    if h ∉ S'.image f₀ then (1 : ℚ) else 0 := fun h => by
                unfold jIndicator
                by_cases hm : h ∉ S'.image f₀
                · have h1 : allDiff (insert i S') ((splitAtPigeon i).symm (h, g)) :=
                    (allDiff_insert_iff hi _).mpr ⟨had_h h, by rw [himg h, hval_i h]; exact hm⟩
                  simp only [h1, ↓reduceIte]
                  split_ifs
                  rfl
                · have h1 : ¬ allDiff (insert i S') ((splitAtPigeon i).symm (h, g)) := fun ha =>
                    hm (by simpa [himg h, hval_i h] using ((allDiff_insert_iff hi _).mp ha).2)
                  simp only [h1, ↓reduceIte]
                  split_ifs <;> first | rfl | contradiction
              simp_rw [hcongr, Finset.sum_boole]
              have hsub_card : (Finset.univ.filter fun h : Fin n => h ∉ S'.image f₀).card =
                  n - S'.card := by
                rw [show (Finset.univ.filter fun h : Fin n => h ∉ S'.image f₀) =
                    Finset.univ \ S'.image f₀ by ext x; simp]
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                  Fintype.card_fin, hcard_img]
              rw [hsub_card]
              simp only [jIndicator, had, ↓reduceIte, mul_one]
            · have hzero : ∀ h : Fin n,
                  jIndicator n (insert i S') ((splitAtPigeon i).symm (h, g)) = 0 := fun h => by
                have hnot : ¬ allDiff S' ((splitAtPigeon i).symm (h, g)) := fun h' =>
                  had ((allDiff_split_indep hi g h h0).mp h')
                have hnotIns : ¬ allDiff (insert i S') ((splitAtPigeon i).symm (h, g)) :=
                  fun h' => hnot ((allDiff_insert_iff hi _).mp h').1
                simp only [jIndicator, hnotIns, ↓reduceIte]
              simp_rw [hzero]
              simp only [Finset.sum_const_zero, jIndicator, had, ↓reduceIte, mul_zero]
          simp_rw [hinner, ← Finset.mul_sum]
          have hsumS' : (∑ g : ({k : Fin (n + 1) // k ≠ i} → Fin n),
                jIndicator n S' ((splitAtPigeon i).symm (h0, g))) * (n : ℚ) =
              ∑ f : SingleHoleAssign n, jIndicator n S' f := by
            rw [sum_splitAtPigeon i]
            symm
            calc ∑ g, ∑ h : Fin n, jIndicator n S' ((splitAtPigeon i).symm (h, g))
                = ∑ g, (n : ℚ) * jIndicator n S' ((splitAtPigeon i).symm (h0, g)) := by
                  refine Finset.sum_congr rfl fun g _ => ?_
                  simp_rw [jIndicator_split_indep hi g _ h0]
                  simp [nsmul_eq_mul]
              _ = (∑ g, jIndicator n S' ((splitAtPigeon i).symm (h0, g))) * (n : ℚ) := by
                  rw [← Finset.mul_sum, mul_comm]
          have hn0 : (n : ℚ) ≠ 0 := by
            have : 0 < n := by rw [Finset.card_insert_of_notMem hi] at hSn; omega
            exact_mod_cast this.ne'
          have hdiv : (∑ g : ({k : Fin (n + 1) // k ≠ i} → Fin n),
                jIndicator n S' ((splitAtPigeon i).symm (h0, g))) =
              ((n ^ (n + 1 - S'.card) * fallingFact n S'.card : Nat) : ℚ) / (n : ℚ) := by
            rw [← hIHS', ← hsumS', mul_div_cancel_right₀ _ hn0]
          rw [hdiv]
          have hpow : n + 1 - S'.card = (n + 1 - (S'.card + 1)) + 1 := by omega
          rw [hpow, pow_succ, fallingFact_succ]
          push_cast
          field_simp [hn0]
  | @insert i U' hi ih =>
      have hiS : i ∉ S := fun h => (Finset.disjoint_left.mp hdisj) (Finset.mem_insert_self i U') h
      have hdisj' : Disjoint U' S :=
        Finset.disjoint_left.mpr fun x hx => (Finset.disjoint_left.mp hdisj)
          (Finset.mem_insert_of_mem hx)
      have hIU' : I.card + U'.card ≤ n := by
        rw [Finset.card_insert_of_notMem hi] at hIU
        omega
      have hIH := ih hdisj' hIU'
      have hiI : i ∉ I := fun h => hiS (hIS h)
      have hiIU : i ∉ I ∪ U' := by simp [hiI, hi]
      have hSU' : S.card + U'.card ≤ n := by
        have hsub_u : (insert i U' ∪ S).card ≤ n + 1 := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (insert i U' ∪ S)
        have hdisj_ins : Disjoint (insert i U') S := hdisj
        rw [Finset.card_union_of_disjoint hdisj_ins, Finset.card_insert_of_notMem hi] at hsub_u
        omega
      have hn0_nat : 0 < n := by
        have hposU : 0 < (insert i U').card := Finset.card_pos.mpr ⟨i, Finset.mem_insert_self i U'⟩
        omega
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn0_nat.ne'
      let h0 : Fin n := ⟨0, hn0_nat⟩
      rw [Finset.card_insert_of_notMem hi, sum_splitAtPigeon i]
      have hinner : ∀ g : ({k : Fin (n + 1) // k ≠ i} → Fin n),
          (∑ h : Fin n,
            jIndicator n S ((splitAtPigeon i).symm (h, g)) *
              jIndicator n (I ∪ insert i U') ((splitAtPigeon i).symm (h, g))) =
            ((n - (I.card + U'.card) : Nat) : ℚ) *
              (jIndicator n S ((splitAtPigeon i).symm (h0, g)) *
                jIndicator n (I ∪ U') ((splitAtPigeon i).symm (h0, g))) := by
        intro g
        set f₀ := (splitAtPigeon i).symm (h0, g)
        have hS_const : ∀ h : Fin n,
            jIndicator n S ((splitAtPigeon i).symm (h, g)) = jIndicator n S f₀ := fun h =>
          jIndicator_split_indep hiS g h h0
        have hIU_const : ∀ h : Fin n,
            jIndicator n (I ∪ U') ((splitAtPigeon i).symm (h, g)) = jIndicator n (I ∪ U') f₀ :=
          fun h => jIndicator_split_indep hiIU g h h0
        have hins_eq : I ∪ insert i U' = insert i (I ∪ U') := Finset.union_insert i I U'
        simp_rw [hS_const, hins_eq]
        by_cases had : allDiff (I ∪ U') f₀
        · have had_h : ∀ h : Fin n, allDiff (I ∪ U') ((splitAtPigeon i).symm (h, g)) := fun h =>
            (allDiff_split_indep hiIU g h h0).mpr had
          have himg : ∀ h : Fin n,
              (I ∪ U').image ((splitAtPigeon i).symm (h, g)) = (I ∪ U').image f₀ := fun h =>
            Finset.image_congr fun a ha => by
              have hne : a ≠ i := fun heq => hiIU (heq ▸ ha)
              simp [f₀, splitAtPigeon, hne]
          have hdisjIU : Disjoint I U' :=
            Finset.disjoint_left.mpr fun x hx hxU =>
              (Finset.disjoint_left.mp hdisj') hxU (hIS hx)
          have hcardIU : (I ∪ U').card = I.card + U'.card :=
            Finset.card_union_of_disjoint hdisjIU
          have hcard_img : ((I ∪ U').image f₀).card = I.card + U'.card := by
            rw [card_image_of_allDiff had, hcardIU]
          have hval_i : ∀ h : Fin n, ((splitAtPigeon i).symm (h, g)) i = h := fun h => by
            simp [splitAtPigeon]
          have hcongr : ∀ h : Fin n,
              jIndicator n (insert i (I ∪ U')) ((splitAtPigeon i).symm (h, g)) =
                if h ∉ (I ∪ U').image f₀ then (1 : ℚ) else 0 := fun h => by
            unfold jIndicator
            by_cases hm : h ∉ (I ∪ U').image f₀
            · have h1 : allDiff (insert i (I ∪ U')) ((splitAtPigeon i).symm (h, g)) :=
                (allDiff_insert_iff hiIU _).mpr ⟨had_h h, by rw [himg h, hval_i h]; exact hm⟩
              simp only [h1, ↓reduceIte]
              split_ifs
              rfl
            · have h1 : ¬ allDiff (insert i (I ∪ U')) ((splitAtPigeon i).symm (h, g)) := fun ha =>
                hm (by simpa [himg h, hval_i h] using ((allDiff_insert_iff hiIU _).mp ha).2)
              simp only [h1, ↓reduceIte]
              split_ifs <;> first | rfl | contradiction
          simp_rw [← Finset.mul_sum, hcongr, Finset.sum_boole]
          have hsub_card :
              (Finset.univ.filter fun h : Fin n => h ∉ (I ∪ U').image f₀).card =
                n - (I.card + U'.card) := by
            rw [show (Finset.univ.filter fun h : Fin n => h ∉ (I ∪ U').image f₀) =
                Finset.univ \ (I ∪ U').image f₀ by ext x; simp]
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, hcard_img]
          rw [hsub_card]
          simp only [jIndicator, had, ↓reduceIte, mul_one]
          ring
        · have hzero : ∀ h : Fin n,
              jIndicator n (insert i (I ∪ U')) ((splitAtPigeon i).symm (h, g)) = 0 := fun h => by
            have hnot : ¬ allDiff (I ∪ U') ((splitAtPigeon i).symm (h, g)) := fun h' =>
              had ((allDiff_split_indep hiIU g h h0).mp h')
            have hnotIns : ¬ allDiff (insert i (I ∪ U')) ((splitAtPigeon i).symm (h, g)) :=
              fun h' => hnot ((allDiff_insert_iff hiIU _).mp h').1
            simp only [jIndicator, hnotIns, ↓reduceIte]
          simp_rw [hzero]
          simp only [mul_zero, Finset.sum_const_zero, jIndicator, had, ↓reduceIte]
      simp_rw [hinner, ← Finset.mul_sum]
      have hsum_prev :
          (∑ g : ({k : Fin (n + 1) // k ≠ i} → Fin n),
              jIndicator n S ((splitAtPigeon i).symm (h0, g)) *
                jIndicator n (I ∪ U') ((splitAtPigeon i).symm (h0, g))) * (n : ℚ) =
            ∑ f : SingleHoleAssign n, jIndicator n S f * jIndicator n (I ∪ U') f := by
        rw [sum_splitAtPigeon i]
        symm
        calc ∑ g, ∑ h : Fin n,
                jIndicator n S ((splitAtPigeon i).symm (h, g)) *
                  jIndicator n (I ∪ U') ((splitAtPigeon i).symm (h, g))
            = ∑ g, (n : ℚ) *
                (jIndicator n S ((splitAtPigeon i).symm (h0, g)) *
                  jIndicator n (I ∪ U') ((splitAtPigeon i).symm (h0, g))) := by
              refine Finset.sum_congr rfl fun g _ => ?_
              simp_rw [jIndicator_split_indep hiS g _ h0, jIndicator_split_indep hiIU g _ h0]
              simp [nsmul_eq_mul]
          _ = (∑ g, jIndicator n S ((splitAtPigeon i).symm (h0, g)) *
                  jIndicator n (I ∪ U') ((splitAtPigeon i).symm (h0, g))) * (n : ℚ) := by
              rw [← Finset.mul_sum, mul_comm]
      have hdiv :
          (∑ g : ({k : Fin (n + 1) // k ≠ i} → Fin n),
              jIndicator n S ((splitAtPigeon i).symm (h0, g)) *
                jIndicator n (I ∪ U') ((splitAtPigeon i).symm (h0, g))) =
            ((n ^ (n + 1 - S.card - U'.card) * fallingFact n S.card *
              fallingFact (n - I.card) U'.card : Nat) : ℚ) / (n : ℚ) := by
        rw [← hIH, ← hsum_prev, mul_div_cancel_right₀ _ hn0]
      rw [hdiv]
      have hpow : n + 1 - S.card - U'.card = (n + 1 - S.card - (U'.card + 1)) + 1 := by omega
      rw [hpow, pow_succ, fallingFact_succ, show n - (I.card + U'.card) = n - I.card - U'.card by
        omega]
      push_cast
      field_simp [hn0]

/-- Exact expectation `E[J_S]` for `S.card ≤ n` (`1 ≤ n`). -/
theorem expect_jIndicator {n : Nat} (hn : 1 ≤ n) {S : Finset (Fin (n + 1))} (hS : S.card ≤ n) :
    expQ n (jIndicator n S) = (fallingFact n S.card : ℚ) / (n : ℚ) ^ S.card := by
  have hsum := sum_jIndicator_mul_aux n S ∅ (Finset.empty_subset S) hS ∅
    (Finset.disjoint_empty_left S) (by simp)
  simp only [Finset.union_empty, Finset.card_empty, Nat.sub_zero, fallingFact_zero,
    Nat.mul_one] at hsum
  have h1 : ∀ f : SingleHoleAssign n,
      jIndicator n S f * jIndicator n ∅ f = jIndicator n S f := fun f => by
    simp [jIndicator, allDiff]
  simp_rw [h1] at hsum
  unfold expQ
  rw [hsum]
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : 0 < n).ne'
  have hsplit : n + 1 = (n + 1 - S.card) + S.card := by omega
  conv_lhs => rhs; rw [hsplit, pow_add]
  push_cast
  field_simp [hn0]

/-- **`Corollary 17` (Potechin–Zhang '24):** `E[D] = n! / n^n` for all `n ≥ 1`. -/
theorem cor17_expect_dual {n : Nat} (hn : 1 ≤ n) :
    expQ n (dualD n) = (Nat.factorial n : ℚ) / (n : ℚ) ^ n := by
  have hi : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  have h16 := lemma16_expect_dual_mul_of_indep hi (fun _ => (1 : ℚ)) (fun _ _ _ => rfl)
  simp only [mul_one] at h16
  rw [h16]
  have hcard : (Finset.univ \ {hi} : Finset (Fin (n + 1))).card = n := by
    simp [Finset.card_sdiff_of_subset]
  rw [expect_jIndicator hn (by omega), hcard, fallingFact_self]

/-! ## Section 3: Weakening Hole-Set Analysis With Complementary-Literal Guard -/

/-- **`Definition 18` with `[PZ24-E3]` complementary-literal guard:**
`hwSet n W i` is the set of holes `j : Fin n` permitted for pigeon `i` under weakening `W`.
When `W` contains both `x_{i, j}` and `\bar{x}_{i, j}`, the condition `(∀ j', x_{i,j'} ∈ W.pos →
j' = j) ∧ \bar{x}_{i,j} ∉ W.neg` rejects `j` (and any `j' ≠ j`), yielding `hwSet n W i = ∅`. -/
def hwSet (n : Nat) (W : TwinMonomial (Fin ((n + 1) * n))) (i : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun j =>
    (∀ j' : Fin n, phpVar n i j' ∈ W.pos → j' = j) ∧ phpVar n i j ∉ W.neg

/-- Exact characterization of `W` evaluating to `1` on `singleHoleToBool n f` via `hwSet`. -/
theorem evalBool_singleHole_iff_forall_mem_hwSet {n : Nat}
    (W : TwinMonomial (Fin ((n + 1) * n))) (f : SingleHoleAssign n) :
    W.evalBool (singleHoleToBool n f) = true ↔ ∀ i : Fin (n + 1), f i ∈ hwSet n W i := by
  rw [TwinMonomial.evalBool_eq_true_iff]
  constructor
  · rintro ⟨hpos, hneg⟩ i
    simp only [hwSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun j' hj' => ?_, fun hmem => ?_⟩
    · have h := hpos (phpVar n i j') hj'
      simp only [singleHoleToBool, decodePhpVar_phpVar', decide_eq_true_eq] at h
      exact h.symm
    · have h := hneg (phpVar n i (f i)) hmem
      simp [singleHoleToBool] at h
  · intro hall
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rcases hdec : decodePhpVar n v with ⟨i, j'⟩
      have hv_eq : phpVar n i j' = v := by
        have hp := phpVar_decodePhpVar n v
        rw [hdec] at hp
        exact hp
      have hi := hall i
      simp only [hwSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have heq := hi.1 j' (hv_eq.symm ▸ hv)
      simp only [singleHoleToBool, ← hv_eq, decodePhpVar_phpVar', decide_eq_true_eq]
      exact heq.symm
    · rcases hdec : decodePhpVar n v with ⟨i, j⟩
      have hv_eq : phpVar n i j = v := by
        have hp := phpVar_decodePhpVar n v
        rw [hdec] at hp
        exact hp
      have hi := hall i
      simp only [hwSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [singleHoleToBool, ← hv_eq, decodePhpVar_phpVar']
      exact decide_eq_false fun heq => hi.2 (heq ▸ (hv_eq.symm ▸ hv))

/-- `[PZ24-E3]` sanity theorem: if `W` contains complementary literals `x_{i, j}` and `\bar{x}_{i, j}`,
then `hwSet n W i = ∅` and `W` vanishes on every single-hole assignment. -/
theorem pz24_erratum_e3_complementary_guard {n : Nat}
    {W : TwinMonomial (Fin ((n + 1) * n))} {i : Fin (n + 1)} {j : Fin n}
    (hp : phpVar n i j ∈ W.pos) (hn : phpVar n i j ∈ W.neg) :
    hwSet n W i = ∅ ∧ ∀ f : SingleHoleAssign n, W.evalBool (singleHoleToBool n f) = false := by
  have hempty : hwSet n W i = ∅ := by
    ext j'
    simp only [hwSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and]
    intro hall hnot
    have heq := hall j hp
    exact hnot (heq ▸ hn)
  refine ⟨hempty, fun f => ?_⟩
  cases hev : W.evalBool (singleHoleToBool n f)
  · rfl
  · exfalso
    have hm := (evalBool_singleHole_iff_forall_mem_hwSet W f).mp hev i
    rw [hempty] at hm
    exact Finset.notMem_empty _ hm

/-- If `hwSet n W i = Finset.univ`, then `W.evalBool (singleHoleToBool n f)` does not depend on
pigeon `i`. -/
theorem evalBool_singleHole_indep_of_hwSet_univ {n : Nat}
    {W : TwinMonomial (Fin ((n + 1) * n))} {i : Fin (n + 1)}
    (huniv : hwSet n W i = Finset.univ) (f₁ f₂ : SingleHoleAssign n)
    (hagree : ∀ k ≠ i, f₁ k = f₂ k) :
    W.evalBool (singleHoleToBool n f₁) = W.evalBool (singleHoleToBool n f₂) := by
  apply Bool.eq_iff_iff.mpr
  rw [evalBool_singleHole_iff_forall_mem_hwSet, evalBool_singleHole_iff_forall_mem_hwSet]
  constructor <;> intro h k
  · by_cases hk : k = i
    · subst hk; rw [huniv]; exact Finset.mem_univ _
    · rw [← hagree k hk]; exact h k
  · by_cases hk : k = i
    · subst hk; rw [huniv]; exact Finset.mem_univ _
    · rw [hagree k hk]; exact h k

/-- **`Lemma 19` (Potechin–Zhang '24):** If `W` is a weakening of `phpHoleAxiom n i₁ i₂ j`
(`i₁ ≠ i₂`) and some pigeon `i ∉ {i₁, i₂}` satisfies `hwSet n W i = Finset.univ`, then
`E[D * W] = 0`. -/
theorem lemma19_expect_dual_weakening_zero {n : Nat} {i₁ i₂ i : Fin (n + 1)} {j : Fin n}
    (hne : i₁ ≠ i₂) (hi1 : i ≠ i₁) (hi2 : i ≠ i₂)
    (r : TwinMonomial (Fin ((n + 1) * n)))
    (huniv : hwSet n (r.mul (phpHoleAxiom n i₁ i₂ j)) i = Finset.univ) :
    expQ n (fun f =>
      dualD n f * (if (r.mul (phpHoleAxiom n i₁ i₂ j)).evalBool (singleHoleToBool n f) then 1 else 0)) = 0 := by
  set W := r.mul (phpHoleAxiom n i₁ i₂ j)
  have h16 := lemma16_expect_dual_mul_of_indep i
    (fun f => if W.evalBool (singleHoleToBool n f) then (1 : ℚ) else 0)
    (fun f₁ f₂ hag => by
      rw [evalBool_singleHole_indep_of_hwSet_univ huniv f₁ f₂ hag])
  rw [h16]
  unfold expQ
  refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun f _ => ?_))
  by_cases hW : W.evalBool (singleHoleToBool n f) = true
  · have hax : (phpHoleAxiom n i₁ i₂ j).evalBool (singleHoleToBool n f) = true := by
      have hm := (TwinMonomial.evalBool_mul r (phpHoleAxiom n i₁ i₂ j) (singleHoleToBool n f)).symm
      change (r.evalBool (singleHoleToBool n f) &&
          (phpHoleAxiom n i₁ i₂ j).evalBool (singleHoleToBool n f)) =
        W.evalBool (singleHoleToBool n f) at hm
      rw [← hm] at hW
      exact (Bool.and_eq_true _ _ |>.mp hW).2
    obtain ⟨hf1, hf2⟩ := (phpHoleAxiom_eval_singleHole_iff i₁ i₂ j f).mp hax
    have hnot_diff : ¬ allDiff (Finset.univ \ {i}) f := by
      intro had
      have hmem1 : i₁ ∈ (Finset.univ \ {i} : Finset (Fin (n + 1))) := by
        simp [hi1.symm]
      have hmem2 : i₂ ∈ (Finset.univ \ {i} : Finset (Fin (n + 1))) := by
        simp [hi2.symm]
      exact had i₁ hmem1 i₂ hmem2 hne (hf1.trans hf2.symm)
    simp [jIndicator, hnot_diff]
  · simp [hW]

/-- Helper for `Lemma 19` when `2 ≤ n`: `hwSet n W i = Finset.univ` automatically forces
`i ∉ {i₁, i₂}` because `|hwSet n W i₁| ≤ 1 < n`. -/
theorem lemma19_expect_dual_weakening_zero_of_two_le {n : Nat} (hn : 2 ≤ n)
    {i₁ i₂ i : Fin (n + 1)} {j : Fin n} (hne : i₁ ≠ i₂)
    (r : TwinMonomial (Fin ((n + 1) * n)))
    (huniv : hwSet n (r.mul (phpHoleAxiom n i₁ i₂ j)) i = Finset.univ) :
    expQ n (fun f =>
      dualD n f * (if (r.mul (phpHoleAxiom n i₁ i₂ j)).evalBool (singleHoleToBool n f) then 1 else 0)) = 0 := by
  let W := r.mul (phpHoleAxiom n i₁ i₂ j)
  let j' : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hj_ne : j' ≠ j := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [j'] at hval
    have hjlt := j.isLt
    by_cases h1 : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt h1] at hval; omega
    · have : j.val + 1 = n := by omega
      rw [this, Nat.mod_self] at hval; omega
  have hi1 : i ≠ i₁ := by
    intro heq; subst heq
    have hm : j' ∈ hwSet n W i := by rw [huniv]; exact Finset.mem_univ _
    simp only [hwSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hp : phpVar n i j ∈ W.pos := Finset.mem_union_right _ (by simp [phpHoleAxiom])
    exact hj_ne (hm.1 j hp).symm
  have hi2 : i ≠ i₂ := by
    intro heq; subst heq
    have hm : j' ∈ hwSet n W i := by rw [huniv]; exact Finset.mem_univ _
    simp only [hwSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hp : phpVar n i j ∈ W.pos := Finset.mem_union_right _ (by simp [phpHoleAxiom])
    exact hj_ne (hm.1 j hp).symm
  exact lemma19_expect_dual_weakening_zero hne hi1 hi2 r huniv

/-- Explicit realization `WSflip` (`Definition 20`) of flipping `hwSet` on pigeons `S`:
for `i₃ ∈ S`, keep no positive literals on `i₃` and put `\bar{x}_{i₃, j'}` for all `j' ∈ hwSet n W i₃`;
for `i₃ ∉ S`, preserve `W`'s literals on `i₃`. -/
def flipMultiplier (n : Nat) (W : TwinMonomial (Fin ((n + 1) * n)))
    (S : Finset (Fin (n + 1))) : TwinMonomial (Fin ((n + 1) * n)) where
  pos := W.pos.filter fun v => (decodePhpVar n v).1 ∉ S
  neg := (W.neg.filter fun v => (decodePhpVar n v).1 ∉ S) ∪
    (S.biUnion fun i₃ => (hwSet n W i₃).image (phpVar n i₃))

/-- On `S ⊆ [n + 1] \ {i₁, i₂}`, `flipMultiplier n W S * phpHoleAxiom n i₁ i₂ j` flips `hwSet`
precisely on `S` and leaves all pigeons outside `S` unchanged. -/
theorem hwSet_flipMultiplier {n : Nat} {i₁ i₂ : Fin (n + 1)} {j : Fin n}
    (r : TwinMonomial (Fin ((n + 1) * n))) {S : Finset (Fin (n + 1))}
    (hi1 : i₁ ∉ S) (hi2 : i₂ ∉ S) (k : Fin (n + 1)) :
    hwSet n ((flipMultiplier n (r.mul (phpHoleAxiom n i₁ i₂ j)) S).mul (phpHoleAxiom n i₁ i₂ j)) k =
      if k ∈ S then Finset.univ \ hwSet n (r.mul (phpHoleAxiom n i₁ i₂ j)) k
      else hwSet n (r.mul (phpHoleAxiom n i₁ i₂ j)) k := by
  set W := r.mul (phpHoleAxiom n i₁ i₂ j)
  ext h
  by_cases hkS : k ∈ S
  · have hki1 : k ≠ i₁ := fun heq => hi1 (heq ▸ hkS)
    have hki2 : k ≠ i₂ := fun heq => hi2 (heq ▸ hkS)
    simp only [hkS, ↓reduceIte, Finset.mem_sdiff, Finset.mem_univ, true_and]
    simp only [hwSet, Finset.mem_filter, Finset.mem_univ, true_and, TwinMonomial.mul,
      Finset.mem_union, flipMultiplier, phpHoleAxiom, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨_, hneg⟩ hmem
      have hmem' : h ∈ hwSet n W k := by simpa [hwSet] using hmem
      apply hneg
      left; right
      exact Finset.mem_biUnion.mpr ⟨k, hkS, Finset.mem_image.mpr ⟨h, hmem', rfl⟩⟩
    · intro hnmem
      refine ⟨fun j' hj' => ?_, ?_⟩
      · rcases hj' with hj' | hj'
        · exfalso
          simp only [decodePhpVar_phpVar'] at hj'
          exact hj'.2 hkS
        · rcases hj' with heq | heq
          · exact absurd (phpVar_inj heq).1 hki1
          · exact absurd (phpVar_inj heq).1 hki2
      · rintro (hneg1 | hneg2)
        · rcases hneg1 with hneg1a | hneg1b
          · simp only [decodePhpVar_phpVar'] at hneg1a
            exact hneg1a.2 hkS
          · obtain ⟨k', _, hmem'⟩ := Finset.mem_biUnion.mp hneg1b
            obtain ⟨h', hh', heq⟩ := Finset.mem_image.mp hmem'
            obtain ⟨rfl, rfl⟩ := phpVar_inj heq
            exact hnmem (by simpa [hwSet] using hh')
        · exact Finset.notMem_empty _ hneg2
  · simp only [hkS, ↓reduceIte]
    have mem_hwSet : ∀ (M : TwinMonomial (Fin ((n + 1) * n))) (a : Fin (n + 1)) (x : Fin n),
        x ∈ hwSet n M a ↔
          (∀ j' : Fin n, phpVar n a j' ∈ M.pos → j' = x) ∧ phpVar n a x ∉ M.neg := fun M a x => by
      simp [hwSet]
    rw [mem_hwSet, mem_hwSet]
    simp only [TwinMonomial.mul, Finset.mem_union, flipMultiplier, Finset.mem_filter,
      phpHoleAxiom, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]
    have hpos_iff : ∀ j' : Fin n,
        ((phpVar n k j' ∈ W.pos ∧ (decodePhpVar n (phpVar n k j')).1 ∉ S) ∨
          (phpVar n k j' = phpVar n i₁ j ∨ phpVar n k j' = phpVar n i₂ j)) ↔
        phpVar n k j' ∈ W.pos := by
      intro j'
      simp only [decodePhpVar_phpVar', hkS, not_false_eq_true, and_true]
      constructor
      · rintro (h1 | (h2 | h3))
        · exact h1
        · exact h2 ▸ Finset.mem_union_right _ (by simp [phpHoleAxiom])
        · exact h3 ▸ Finset.mem_union_right _ (by simp [phpHoleAxiom])
      · intro h1; exact Or.inl h1
    have hneg_iff :
        ((phpVar n k h ∈ W.neg ∧ (decodePhpVar n (phpVar n k h)).1 ∉ S) ∨
          phpVar n k h ∈ S.biUnion (fun a => (hwSet n W a).image (phpVar n a))) ↔
        phpVar n k h ∈ W.neg := by
      simp only [decodePhpVar_phpVar', hkS, not_false_eq_true, and_true, Finset.mem_biUnion]
      constructor
      · rintro (h1 | ⟨a, haS, haimg⟩)
        · exact h1
        · obtain ⟨h', _, heq⟩ := Finset.mem_image.mp haimg
          have hka : k = a := (phpVar_inj heq).1.symm
          exact absurd (hka ▸ haS) hkS
      · intro h1; exact Or.inl h1
    simp only [hpos_iff, hneg_iff]

private theorem eval_flip_single {n : Nat} {i₁ i₂ i₃ : Fin (n + 1)} {j : Fin n}
    (hi1 : i₁ ≠ i₃) (hi2 : i₂ ≠ i₃) (r : TwinMonomial (Fin ((n + 1) * n)))
    (f : SingleHoleAssign n) :
    ((flipMultiplier n (r.mul (phpHoleAxiom n i₁ i₂ j)) {i₃}).mul (phpHoleAxiom n i₁ i₂ j)).evalBool
        (singleHoleToBool n f) = true ↔
      (∀ k ≠ i₃, f k ∈ hwSet n (r.mul (phpHoleAxiom n i₁ i₂ j)) k) ∧
        f i₃ ∉ hwSet n (r.mul (phpHoleAxiom n i₁ i₂ j)) i₃ := by
  rw [evalBool_singleHole_iff_forall_mem_hwSet]
  have hw := hwSet_flipMultiplier (i₁ := i₁) (i₂ := i₂) (j := j) r (S := {i₃})
    (by simp [hi1]) (by simp [hi2])
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have hkw := hw k
      simp only [Finset.mem_singleton, hk, ↓reduceIte] at hkw
      rw [← hkw]; exact h k
    · have hiw := hw i₃
      simp only [Finset.mem_singleton, ↓reduceIte] at hiw
      have h3 := h i₃
      rw [hiw, Finset.mem_sdiff] at h3
      exact h3.2
  · rintro ⟨hk, hi⟩ k
    rw [hw k]
    by_cases hkeq : k = i₃
    · subst hkeq; simp [hi]
    · simp [hkeq, hk k hkeq]

/-- **`Corollary 21` (Potechin–Zhang '24):** For any weakening `W` of `x_{i₁, j} x_{i₂, j} = 0`
(`i₁ ≠ i₂`) and any `S ⊆ [n + 1] \ {i₁, i₂}`, flipping `W` on `S` multiplies `E[D * W]` by
`(-1)^|S|`. -/
theorem cor21_expect_dual_flip {n : Nat} {i₁ i₂ : Fin (n + 1)} {j : Fin n} (hne : i₁ ≠ i₂)
    (r : TwinMonomial (Fin ((n + 1) * n))) (S : Finset (Fin (n + 1)))
    (hi1 : i₁ ∉ S) (hi2 : i₂ ∉ S) :
    expQ n (fun f => dualD n f *
      (if ((flipMultiplier n (r.mul (phpHoleAxiom n i₁ i₂ j)) S).mul
          (phpHoleAxiom n i₁ i₂ j)).evalBool (singleHoleToBool n f) then 1 else 0)) =
      (-1 : ℚ) ^ S.card * expQ n (fun f => dualD n f *
        (if (r.mul (phpHoleAxiom n i₁ i₂ j)).evalBool (singleHoleToBool n f) then 1 else 0)) := by
  induction S using Finset.induction_on generalizing r with
  | empty =>
      simp only [Finset.card_empty, pow_zero, one_mul]
      congr 1; funext f; congr 1
      have hiff : ((flipMultiplier n (r.mul (phpHoleAxiom n i₁ i₂ j)) ∅).mul
          (phpHoleAxiom n i₁ i₂ j)).evalBool (singleHoleToBool n f) =
          (r.mul (phpHoleAxiom n i₁ i₂ j)).evalBool (singleHoleToBool n f) := by
        apply Bool.eq_iff_iff.mpr
        rw [evalBool_singleHole_iff_forall_mem_hwSet, evalBool_singleHole_iff_forall_mem_hwSet]
        have hw := hwSet_flipMultiplier (i₁ := i₁) (i₂ := i₂) (j := j) r (S := ∅)
          (by simp) (by simp)
        simp only [Finset.notMem_empty, ↓reduceIte] at hw
        constructor <;> intro h k <;> [rw [← hw k]; rw [hw k]] <;> exact h k
      rw [hiff]
  | @insert i₃ S' hi₃ ih =>
      have hi1' : i₁ ∉ S' := fun h => hi1 (Finset.mem_insert_of_mem h)
      have hi2' : i₂ ∉ S' := fun h => hi2 (Finset.mem_insert_of_mem h)
      have h13 : i₁ ≠ i₃ := fun h => hi1 (h ▸ Finset.mem_insert_self i₃ S')
      have h23 : i₂ ≠ i₃ := fun h => hi2 (h ▸ Finset.mem_insert_self i₃ S')
      set W := r.mul (phpHoleAxiom n i₁ i₂ j)
      set r' := flipMultiplier n W {i₃}
      set W' := r'.mul (phpHoleAxiom n i₁ i₂ j)
      set r_erased : TwinMonomial (Fin ((n + 1) * n)) :=
        ⟨W.pos.filter fun v => (decodePhpVar n v).1 ≠ i₃,
         W.neg.filter fun v => (decodePhpVar n v).1 ≠ i₃⟩
      set W_erased := r_erased.mul (phpHoleAxiom n i₁ i₂ j)
      have h_erased_hw : ∀ k : Fin (n + 1),
          hwSet n W_erased k = if k = i₃ then Finset.univ else hwSet n W k := by
        intro k
        ext h
        by_cases hk : k = i₃
        · subst hk
          simp only [↓reduceIte, Finset.mem_univ, iff_true, hwSet, Finset.mem_filter, true_and,
            W_erased, TwinMonomial.mul, Finset.mem_union, r_erased, phpHoleAxiom,
            Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]
          refine ⟨fun j' hj' => ?_, ?_⟩
          · rcases hj' with ⟨_, hne'⟩ | (heq | heq)
            · simp only [decodePhpVar_phpVar'] at hne'
              exact absurd rfl hne'
            · exact absurd (phpVar_inj heq).1 h13.symm
            · exact absurd (phpVar_inj heq).1 h23.symm
          · intro ⟨_, hne'⟩
            simp only [decodePhpVar_phpVar'] at hne'
            exact hne' rfl
        · simp only [hk, ↓reduceIte, hwSet, Finset.mem_filter, Finset.mem_univ, true_and,
            W_erased, TwinMonomial.mul, Finset.mem_union, r_erased, phpHoleAxiom,
            Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false,
            decodePhpVar_phpVar', ne_eq, not_false_eq_true, and_true]
          have hpos_iff : ∀ j' : Fin n,
              (phpVar n k j' ∈ W.pos ∨
                (phpVar n k j' = phpVar n i₁ j ∨ phpVar n k j' = phpVar n i₂ j)) ↔
              phpVar n k j' ∈ W.pos := fun j' => by
            constructor
            · rintro (h1 | (h2 | h3))
              · exact h1
              · exact h2 ▸ Finset.mem_union_right _ (by simp [phpHoleAxiom])
              · exact h3 ▸ Finset.mem_union_right _ (by simp [phpHoleAxiom])
            · exact Or.inl
          simp only [hpos_iff]
      have huniv_erased : hwSet n W_erased i₃ = Finset.univ := by
        simpa using h_erased_hw i₃
      have hsum_step : ∀ f : SingleHoleAssign n,
          (if W_erased.evalBool (singleHoleToBool n f) then (1 : ℚ) else 0) =
            (if W.evalBool (singleHoleToBool n f) then (1 : ℚ) else 0) +
              (if W'.evalBool (singleHoleToBool n f) then (1 : ℚ) else 0) := by
        intro f
        by_cases hall : ∀ k ≠ i₃, f k ∈ hwSet n W k
        · have he : W_erased.evalBool (singleHoleToBool n f) = true := by
            rw [evalBool_singleHole_iff_forall_mem_hwSet]
            intro k
            rw [h_erased_hw k]
            split_ifs with hk
            · exact Finset.mem_univ _
            · exact hall k hk
          by_cases hi3 : f i₃ ∈ hwSet n W i₃
          · have hw1 : W.evalBool (singleHoleToBool n f) = true :=
              (evalBool_singleHole_iff_forall_mem_hwSet W f).mpr fun k =>
                if hk : k = i₃ then hk ▸ hi3 else hall k hk
            have hw2 : W'.evalBool (singleHoleToBool n f) = false :=
              Bool.eq_false_iff.mpr fun h =>
                ((eval_flip_single h13 h23 r f).mp h).2 hi3
            simp [he, hw1, hw2]
          · have hw1 : W.evalBool (singleHoleToBool n f) = false :=
              Bool.eq_false_iff.mpr fun h =>
                hi3 ((evalBool_singleHole_iff_forall_mem_hwSet W f).mp h i₃)
            have hw2 : W'.evalBool (singleHoleToBool n f) = true :=
              (eval_flip_single h13 h23 r f).mpr ⟨hall, hi3⟩
            simp [he, hw1, hw2]
        · push Not at hall
          obtain ⟨k, hkne, hkn⟩ := hall
          have he : W_erased.evalBool (singleHoleToBool n f) = false :=
            Bool.eq_false_iff.mpr fun h => by
              have hm := (evalBool_singleHole_iff_forall_mem_hwSet W_erased f).mp h k
              rw [h_erased_hw k] at hm
              simp only [hkne, ↓reduceIte] at hm
              exact hkn hm
          have hw1 : W.evalBool (singleHoleToBool n f) = false :=
            Bool.eq_false_iff.mpr fun h =>
              hkn ((evalBool_singleHole_iff_forall_mem_hwSet W f).mp h k)
          have hw2 : W'.evalBool (singleHoleToBool n f) = false :=
            Bool.eq_false_iff.mpr fun h =>
              hkn (((eval_flip_single h13 h23 r f).mp h).1 k hkne)
          simp [he, hw1, hw2]
      have hL19 : expQ n (fun f => dualD n f *
          (if W_erased.evalBool (singleHoleToBool n f) then 1 else 0)) = 0 :=
        lemma19_expect_dual_weakening_zero hne h13.symm h23.symm r_erased huniv_erased
      have hW'_neg : expQ n (fun f => dualD n f *
          (if W'.evalBool (singleHoleToBool n f) then 1 else 0)) =
          - expQ n (fun f => dualD n f *
            (if W.evalBool (singleHoleToBool n f) then 1 else 0)) := by
        have hadd : expQ n (fun f => dualD n f *
            (if W_erased.evalBool (singleHoleToBool n f) then 1 else 0)) =
            expQ n (fun f => dualD n f *
              (if W.evalBool (singleHoleToBool n f) then 1 else 0)) +
            expQ n (fun f => dualD n f *
              (if W'.evalBool (singleHoleToBool n f) then 1 else 0)) := by
          unfold expQ
          simp_rw [hsum_step, mul_add, Finset.sum_add_distrib, add_div]
        linarith
      have hsame_hw : expQ n (fun f => dualD n f *
          (if ((flipMultiplier n W (insert i₃ S')).mul
              (phpHoleAxiom n i₁ i₂ j)).evalBool (singleHoleToBool n f) then 1 else 0)) =
          expQ n (fun f => dualD n f *
            (if ((flipMultiplier n W' S').mul
                (phpHoleAxiom n i₁ i₂ j)).evalBool (singleHoleToBool n f) then 1 else 0)) := by
        congr 1; funext f; congr 1
        have hiff : ((flipMultiplier n W (insert i₃ S')).mul
            (phpHoleAxiom n i₁ i₂ j)).evalBool (singleHoleToBool n f) =
            ((flipMultiplier n W' S').mul
              (phpHoleAxiom n i₁ i₂ j)).evalBool (singleHoleToBool n f) := by
          apply Bool.eq_iff_iff.mpr
          rw [evalBool_singleHole_iff_forall_mem_hwSet, evalBool_singleHole_iff_forall_mem_hwSet]
          have hwL := hwSet_flipMultiplier (i₁ := i₁) (i₂ := i₂) (j := j) r hi1 hi2
          have hwR := hwSet_flipMultiplier (i₁ := i₁) (i₂ := i₂) (j := j) r' hi1' hi2'
          have hwM := hwSet_flipMultiplier (i₁ := i₁) (i₂ := i₂) (j := j) r (S := {i₃})
            (by simp [h13]) (by simp [h23])
          constructor <;> intro h k
          · have hkL := h k
            rw [hwL k] at hkL
            rw [hwR k]
            by_cases hkS' : k ∈ S'
            · have hkne : k ≠ i₃ := fun heq => hi₃ (heq ▸ hkS')
              have hkin : k ∈ insert i₃ S' := Finset.mem_insert_of_mem hkS'
              simp only [hkin, ↓reduceIte, hkS'] at hkL ⊢
              have hm := hwM k
              simp only [Finset.mem_singleton, hkne, ↓reduceIte] at hm
              rwa [hm]
            · by_cases hkeq : k = i₃
              · subst hkeq
                simp only [Finset.mem_insert_self, ↓reduceIte, hkS'] at hkL ⊢
                have hm := hwM k
                simp only [Finset.mem_singleton, ↓reduceIte] at hm
                rwa [hm]
              · have hnin : k ∉ insert i₃ S' := by simp [hkS', hkeq]
                simp only [hnin, ↓reduceIte, hkS'] at hkL ⊢
                have hm := hwM k
                simp only [Finset.mem_singleton, hkeq, ↓reduceIte] at hm
                rwa [hm]
          · have hkR := h k
            rw [hwR k] at hkR
            rw [hwL k]
            by_cases hkS' : k ∈ S'
            · have hkne : k ≠ i₃ := fun heq => hi₃ (heq ▸ hkS')
              have hkin : k ∈ insert i₃ S' := Finset.mem_insert_of_mem hkS'
              simp only [hkin, ↓reduceIte, hkS'] at hkR ⊢
              have hm := hwM k
              simp only [Finset.mem_singleton, hkne, ↓reduceIte] at hm
              rwa [← hm]
            · by_cases hkeq : k = i₃
              · subst hkeq
                simp only [Finset.mem_insert_self, ↓reduceIte, hkS'] at hkR ⊢
                have hm := hwM k
                simp only [Finset.mem_singleton, ↓reduceIte] at hm
                rwa [← hm]
              · have hnin : k ∉ insert i₃ S' := by simp [hkS', hkeq]
                simp only [hnin, ↓reduceIte, hkS'] at hkR ⊢
                have hm := hwM k
                simp only [Finset.mem_singleton, hkeq, ↓reduceIte] at hm
                rwa [← hm]
        rw [hiff]
      rw [hsame_hw, ih r' hi1' hi2', hW'_neg, Finset.card_insert_of_notMem hi₃, pow_succ]
      ring

/-- Signed indicator `W_{i₁, i₂}^{\{-1,0,1\}}` (`Definition 23`), incorporating the `[PZ24-E3]`
guard (`f i₁ ∈ hwSet W i₁ ∧ f i₂ ∈ hwSet W i₂`, which equals `f i₁ = j ∧ f i₂ = j` whenever
`W` is consistent at `i₁, i₂`, and `0` identically when `W` has complementary literals on
`i₁` or `i₂`). -/
def wSign (n : Nat) (W : TwinMonomial (Fin ((n + 1) * n))) (i₁ i₂ : Fin (n + 1))
    (f : SingleHoleAssign n) : ℚ :=
  if f i₁ ∈ hwSet n W i₁ ∧ f i₂ ∈ hwSet n W i₂ then
    (-1 : ℚ) ^ (Finset.univ.filter fun i₃ : Fin (n + 1) =>
      i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧ f i₃ ∉ hwSet n W i₃).card
  else 0

/-- **`Lemma 24` Part 1:** `W_{i₁, i₂}^{\{-1,0,1\}} = ∑_{S ⊆ [n + 1] \ {i₁, i₂}} (-1)^|S| W_S^{flip}`. -/
theorem lemma24_wSign_eq_sum_flip {n : Nat} {i₁ i₂ : Fin (n + 1)} {j : Fin n}
    (r : TwinMonomial (Fin ((n + 1) * n))) (f : SingleHoleAssign n) :
    wSign n (r.mul (phpHoleAxiom n i₁ i₂ j)) i₁ i₂ f =
      ∑ S ∈ (Finset.univ \ {i₁, i₂} : Finset (Fin (n + 1))).powerset,
        (-1 : ℚ) ^ S.card *
          (if ((flipMultiplier n (r.mul (phpHoleAxiom n i₁ i₂ j)) S).mul
              (phpHoleAxiom n i₁ i₂ j)).evalBool (singleHoleToBool n f) then 1 else 0) := by
  set W := r.mul (phpHoleAxiom n i₁ i₂ j)
  set base : Finset (Fin (n + 1)) := Finset.univ \ {i₁, i₂}
  set Vset : Finset (Fin (n + 1)) := Finset.univ.filter fun i₃ : Fin (n + 1) =>
    i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧ f i₃ ∉ hwSet n W i₃
  have hV_sub : Vset ∈ base.powerset := by
    rw [Finset.mem_powerset]
    intro x hx
    simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [base, hx.1, hx.2.1]
  by_cases h12 : f i₁ ∈ hwSet n W i₁ ∧ f i₂ ∈ hwSet n W i₂
  · have h_unique : ∀ S ∈ base.powerset,
        (((flipMultiplier n W S).mul (phpHoleAxiom n i₁ i₂ j)).evalBool
          (singleHoleToBool n f) = true) ↔ S = Vset := by
      intro S hS
      rw [Finset.mem_powerset] at hS
      have hi1 : i₁ ∉ S := fun h => by have := hS h; simp [base] at this
      have hi2 : i₂ ∉ S := fun h => by have := hS h; simp [base] at this
      rw [evalBool_singleHole_iff_forall_mem_hwSet]
      have hw := hwSet_flipMultiplier (i₁ := i₁) (i₂ := i₂) (j := j) r hi1 hi2
      constructor
      · intro hall
        ext k
        simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and]
        have hk := hall k
        rw [hw k] at hk
        by_cases hkS : k ∈ S
        · simp only [hkS, ↓reduceIte, Finset.mem_sdiff, Finset.mem_univ, true_and] at hk
          have hk1 : k ≠ i₁ := fun heq => hi1 (heq ▸ hkS)
          have hk2 : k ≠ i₂ := fun heq => hi2 (heq ▸ hkS)
          constructor
          · exact fun _ => ⟨hk1, hk2, hk⟩
          · intro _; exact hkS
        · simp only [hkS, ↓reduceIte] at hk
          constructor
          · intro hmem; exact absurd hmem hkS
          · rintro ⟨_, _, hnin⟩; exact absurd hk hnin
      · rintro rfl k
        rw [hw k]
        by_cases hkV : k ∈ Vset
        · simp only [hkV, ↓reduceIte, Finset.mem_sdiff, Finset.mem_univ, true_and]
          simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and] at hkV
          exact hkV.2.2
        · simp only [hkV, ↓reduceIte]
          by_cases hk1 : k = i₁
          · subst hk1; exact h12.1
          · by_cases hk2 : k = i₂
            · subst hk2; exact h12.2
            · simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and] at hkV
              by_contra hnot
              exact hkV ⟨hk1, hk2, hnot⟩
    have hsum : (∑ S ∈ base.powerset, (-1 : ℚ) ^ S.card *
          (if ((flipMultiplier n W S).mul (phpHoleAxiom n i₁ i₂ j)).evalBool
              (singleHoleToBool n f) then 1 else 0)) =
        (-1 : ℚ) ^ Vset.card := by
      rw [Finset.sum_eq_single Vset]
      · simp [(h_unique Vset hV_sub).mpr rfl]
      · intro S hS hne
        have hfl : ((flipMultiplier n W S).mul (phpHoleAxiom n i₁ i₂ j)).evalBool
            (singleHoleToBool n f) = false :=
          Bool.eq_false_iff.mpr fun ht => hne ((h_unique S hS).mp ht)
        simp [hfl]
      · intro hnin; exact absurd hV_sub hnin
    rw [hsum]
    simp [wSign, h12, Vset, W]
  · have hzero : ∀ S ∈ base.powerset,
        ((flipMultiplier n W S).mul (phpHoleAxiom n i₁ i₂ j)).evalBool
          (singleHoleToBool n f) = false := by
      intro S hS
      rw [Finset.mem_powerset] at hS
      have hi1 : i₁ ∉ S := fun h => by have := hS h; simp [base] at this
      have hi2 : i₂ ∉ S := fun h => by have := hS h; simp [base] at this
      apply Bool.eq_false_iff.mpr
      intro ht
      rw [evalBool_singleHole_iff_forall_mem_hwSet] at ht
      have hw1 := hwSet_flipMultiplier (i₁ := i₁) (i₂ := i₂) (j := j) r hi1 hi2 i₁
      have hw2 := hwSet_flipMultiplier (i₁ := i₁) (i₂ := i₂) (j := j) r hi1 hi2 i₂
      simp only [hi1, hi2, ↓reduceIte] at hw1 hw2
      exact h12 ⟨hw1 ▸ ht i₁, hw2 ▸ ht i₂⟩
    simp only [wSign, W, h12, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [hzero S hS]
    simp

/-- **`Lemma 24` Part 2:** `E[D * W_{i₁, i₂}^{\{-1,0,1\}}] = 2^{n - 1} · E[D * W]`. -/
theorem lemma24_expect_dual_wSign {n : Nat} {i₁ i₂ : Fin (n + 1)} {j : Fin n} (hne : i₁ ≠ i₂)
    (r : TwinMonomial (Fin ((n + 1) * n))) :
    expQ n (fun f => dualD n f * wSign n (r.mul (phpHoleAxiom n i₁ i₂ j)) i₁ i₂ f) =
      (2 : ℚ) ^ (n - 1) * expQ n (fun f => dualD n f *
        (if (r.mul (phpHoleAxiom n i₁ i₂ j)).evalBool (singleHoleToBool n f) then 1 else 0)) := by
  set W := r.mul (phpHoleAxiom n i₁ i₂ j)
  set base : Finset (Fin (n + 1)) := Finset.univ \ {i₁, i₂}
  have hbase_card : base.card = n - 1 := by
    have h12 : ({i₁, i₂} : Finset (Fin (n + 1))).card = 2 := Finset.card_pair hne
    have hsub : ({i₁, i₂} : Finset (Fin (n + 1))) ⊆ Finset.univ := Finset.subset_univ _
    rw [show base = Finset.univ \ {i₁, i₂} from rfl, Finset.card_sdiff_of_subset hsub,
      Finset.card_univ, Fintype.card_fin, h12]
    omega
  have hstep : ∀ f : SingleHoleAssign n,
      dualD n f * wSign n W i₁ i₂ f =
        ∑ S ∈ base.powerset, (-1 : ℚ) ^ S.card * (dualD n f *
          (if ((flipMultiplier n W S).mul (phpHoleAxiom n i₁ i₂ j)).evalBool
              (singleHoleToBool n f) then 1 else 0)) := by
    intro f
    rw [lemma24_wSign_eq_sum_flip r f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  unfold expQ
  simp_rw [hstep]
  rw [Finset.sum_comm, Finset.sum_div]
  have hterm : ∀ S ∈ base.powerset,
      (∑ x : SingleHoleAssign n, (-1 : ℚ) ^ S.card *
        (dualD n x *
          (if ((flipMultiplier n W S).mul (phpHoleAxiom n i₁ i₂ j)).evalBool
              (singleHoleToBool n x) then 1 else 0))) / (n : ℚ) ^ (n + 1) =
      expQ n (fun x => dualD n x *
        (if (r.mul (phpHoleAxiom n i₁ i₂ j)).evalBool (singleHoleToBool n x) then 1 else 0)) := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    have hi1 : i₁ ∉ S := fun h => by have := hS h; simp [base] at this
    have hi2 : i₂ ∉ S := fun h => by have := hS h; simp [base] at this
    rw [← Finset.mul_sum, mul_div_assoc]
    change (-1 : ℚ) ^ S.card * expQ n (fun f => dualD n f *
      (if ((flipMultiplier n W S).mul (phpHoleAxiom n i₁ i₂ j)).evalBool
          (singleHoleToBool n f) then 1 else 0)) = _
    rw [cor21_expect_dual_flip hne r S hi1 hi2, ← mul_assoc, ← mul_pow]
    norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powerset, hbase_card, nsmul_eq_mul]
  push_cast
  rfl

/-- Exact Cauchy–Schwarz norm bound for `wSign`: `E[(W^{\{-1,0,1\}})^2] ≤ 1 / n^2` (`1 ≤ n`). -/
theorem expect_wSign_sq_le {n : Nat} (hn : 1 ≤ n) {i₁ i₂ : Fin (n + 1)} {j : Fin n}
    (hne : i₁ ≠ i₂) (r : TwinMonomial (Fin ((n + 1) * n))) :
    expQ n (fun f => wSign n (r.mul (phpHoleAxiom n i₁ i₂ j)) i₁ i₂ f ^ 2) ≤
      1 / (n : ℚ) ^ 2 := by
  let W := r.mul (phpHoleAxiom n i₁ i₂ j)
  have hpw : ∀ f : SingleHoleAssign n,
      wSign n W i₁ i₂ f ^ 2 ≤ if f i₁ = j ∧ f i₂ = j then (1 : ℚ) else 0 := by
    intro f
    unfold wSign
    split_ifs with h12 hfj
    · rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    · exfalso
      have hm1 := h12.1
      have hm2 := h12.2
      simp only [hwSet, Finset.mem_filter, Finset.mem_univ, true_and, W, TwinMonomial.mul,
        Finset.mem_union] at hm1 hm2
      have hp1 := hm1.1 j (Or.inr (by simp [phpHoleAxiom]))
      have hp2 := hm2.1 j (Or.inr (by simp [phpHoleAxiom]))
      exact hfj ⟨hp1.symm, hp2.symm⟩
    · norm_num
    · rfl
  have hsum_ind : (∑ f : SingleHoleAssign n,
      (if f i₁ = j ∧ f i₂ = j then (1 : ℚ) else 0)) = ((n ^ (n - 1) : Nat) : ℚ) := by
    rw [Finset.sum_boole]
    have hcard_eq : (Finset.univ.filter fun f : SingleHoleAssign n => f i₁ = j ∧ f i₂ = j).card =
        n ^ (n - 1) := by
      let pred : SingleHoleAssign n → Prop := fun f => f i₁ = j ∧ f i₂ = j
      have hbij : (Finset.univ.filter pred).card =
          (Finset.univ.filter fun g : ({k : Fin (n + 1) // k ≠ i₁} → Fin n) =>
            g ⟨i₂, hne.symm⟩ = j).card := by
        refine Finset.card_bij (fun f _ => fun k => f k.1) (fun f hf => ?_) ?_ ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pred] at hf ⊢
          exact hf.2
        · intro f₁ hf₁ f₂ hf₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, pred] at hf₁ hf₂
          funext k
          by_cases hk : k = i₁
          · subst hk; exact hf₁.1.trans hf₂.1.symm
          · exact congrFun heq ⟨k, hk⟩
        · intro g hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
          refine ⟨fun k => if hk : k = i₁ then j else g ⟨k, hk⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pred]
            exact ⟨by simp, by simpa [hne.symm] using hg⟩
          · funext k; simp [k.2]
      rw [hbij]
      let k₂ : {k : Fin (n + 1) // k ≠ i₁} := ⟨i₂, hne.symm⟩
      have hbij2 : (Finset.univ.filter fun g : ({k : Fin (n + 1) // k ≠ i₁} → Fin n) =>
            g k₂ = j).card =
          Fintype.card ({k : {k : Fin (n + 1) // k ≠ i₁} // k ≠ k₂} → Fin n) := by
        refine Finset.card_bij (fun g _ m => g m.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro g₁ hg₁ g₂ hg₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
          funext m
          by_cases hm : m = k₂
          · subst hm; exact hg₁.trans hg₂.symm
          · exact congrFun heq ⟨m, hm⟩
        · intro h _
          refine ⟨fun m => if hm : m = k₂ then j else h ⟨m, hm⟩, ?_, ?_⟩
          · simp
          · funext m; simp [m.2]
      rw [hbij2, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
        Fintype.card_subtype_compl, Fintype.card_fin]
      simp
    rw [hcard_eq]
  have hle1 : expQ n (fun f => wSign n W i₁ i₂ f ^ 2) ≤
      expQ n (fun f => if f i₁ = j ∧ f i₂ = j then (1 : ℚ) else 0) := by
    unfold expQ
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun f _ => hpw f) (by positivity)
  refine le_trans hle1 ?_
  unfold expQ
  rw [hsum_ind]
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : 0 < n).ne'
  have hsplit : n + 1 = (n - 1) + 2 := by omega
  rw [hsplit, pow_add]
  push_cast
  field_simp [hn0]
  exact le_rfl

/-- **`Lemma 25` (Squared Dual-Ratio Bound, Potechin–Zhang '24):** for every weakening `W` of
`phpHoleAxiom n i₁ i₂ j` (`i₁ ≠ i₂`),
`E[D * W]^2 ≤ (1 / (n^2 * 4^{n - 1})) * E[D^2]`. -/
theorem lemma25_expect_dual_weakening_sq_le {n : Nat} (hn : 1 ≤ n)
    {i₁ i₂ : Fin (n + 1)} {j : Fin n} (hne : i₁ ≠ i₂)
    (r : TwinMonomial (Fin ((n + 1) * n))) :
    expQ n (fun f => dualD n f *
      (if (r.mul (phpHoleAxiom n i₁ i₂ j)).evalBool (singleHoleToBool n f) then 1 else 0)) ^ 2 ≤
      (1 / ((n : ℚ) ^ 2 * (4 : ℚ) ^ (n - 1))) * expQ n (fun f => dualD n f ^ 2) := by
  let W := r.mul (phpHoleAxiom n i₁ i₂ j)
  have h24 := lemma24_expect_dual_wSign (j := j) hne r
  have hcs_sum : (∑ f : SingleHoleAssign n, dualD n f * wSign n W i₁ i₂ f) ^ 2 ≤
      (∑ f : SingleHoleAssign n, dualD n f ^ 2) *
        (∑ f : SingleHoleAssign n, wSign n W i₁ i₂ f ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (dualD n) (wSign n W i₁ i₂)
  have hden_pos : (0 : ℚ) < (n : ℚ) ^ (n + 1) := by
    have : 0 < n := by omega
    positivity
  have hcs : expQ n (fun f => dualD n f * wSign n W i₁ i₂ f) ^ 2 ≤
      expQ n (fun f => dualD n f ^ 2) * expQ n (fun f => wSign n W i₁ i₂ f ^ 2) := by
    unfold expQ
    rw [div_pow, div_mul_div_comm, ← pow_two]
    exact div_le_div_of_nonneg_right hcs_sum (sq_nonneg _)
  have hw2 : expQ n (fun f => wSign n W i₁ i₂ f ^ 2) ≤ 1 / (n : ℚ) ^ 2 :=
    expect_wSign_sq_le hn hne r
  have hD2_nn : 0 ≤ expQ n (fun f => dualD n f ^ 2) := by
    unfold expQ
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hcs2 : expQ n (fun f => dualD n f * wSign n W i₁ i₂ f) ^ 2 ≤
      (1 / (n : ℚ) ^ 2) * expQ n (fun f => dualD n f ^ 2) := by
    calc expQ n (fun f => dualD n f * wSign n W i₁ i₂ f) ^ 2
        ≤ expQ n (fun f => dualD n f ^ 2) * expQ n (fun f => wSign n W i₁ i₂ f ^ 2) := hcs
      _ ≤ expQ n (fun f => dualD n f ^ 2) * (1 / (n : ℚ) ^ 2) :=
          mul_le_mul_of_nonneg_left hw2 hD2_nn
      _ = (1 / (n : ℚ) ^ 2) * expQ n (fun f => dualD n f ^ 2) := mul_comm _ _
  have h4pow : ((2 : ℚ) ^ (n - 1)) ^ 2 = (4 : ℚ) ^ (n - 1) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4_pos : (0 : ℚ) < (4 : ℚ) ^ (n - 1) := by positivity
  rw [h24, mul_pow, h4pow] at hcs2
  calc expQ n (fun f => dualD n f *
          (if W.evalBool (singleHoleToBool n f) then 1 else 0)) ^ 2
      = ((4 : ℚ) ^ (n - 1) *
          expQ n (fun f => dualD n f *
            (if W.evalBool (singleHoleToBool n f) then 1 else 0)) ^ 2) / (4 : ℚ) ^ (n - 1) := by
        field_simp [h4_pos.ne']
    _ ≤ ((1 / (n : ℚ) ^ 2) * expQ n (fun f => dualD n f ^ 2)) / (4 : ℚ) ^ (n - 1) :=
        div_le_div_of_nonneg_right hcs2 h4_pos.le
    _ = (1 / ((n : ℚ) ^ 2 * (4 : ℚ) ^ (n - 1))) * expQ n (fun f => dualD n f ^ 2) := by
        ring

/-! ## Section 4: Second Moment of `D`, Alternating Series, & `Theorem 1` -/

private theorem neg_one_pow_n_sub (n k : Nat) (hk : k ≤ n) :
    (-1 : ℚ) ^ (n - k) = (-1 : ℚ) ^ n * (-1 : ℚ) ^ k := by
  have hadd : n = (n - k) + k := by omega
  have h1 : (-1 : ℚ) ^ n = (-1 : ℚ) ^ (n - k) * (-1 : ℚ) ^ k := by
    conv_lhs => rw [hadd, pow_add]
  have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : ℚ) ^ (n - k)
      = (-1 : ℚ) ^ (n - k) * ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) := by rw [hsq, mul_one]
    _ = ((-1 : ℚ) ^ (n - k) * (-1 : ℚ) ^ k) * (-1 : ℚ) ^ k := by ring
    _ = (-1 : ℚ) ^ n * (-1 : ℚ) ^ k := by rw [← h1]

private theorem expect_cCoeff_jIndicator_mul {n : Nat} (hn : 1 ≤ n)
    {S T : Finset (Fin (n + 1))} (hS : S.card ≤ n) (hT : T.card ≤ n) :
    cCoeff n S * cCoeff n T * expQ n (fun f => jIndicator n S f * jIndicator n T f) =
      ((Nat.factorial n : ℚ) / (n : ℚ) ^ n) *
        ((Nat.factorial (n - (S ∩ T).card) : ℚ) / (n : ℚ) ^ (n - (S ∩ T).card)) *
        ((-1 : ℚ) ^ S.card * (-1 : ℚ) ^ T.card) := by
  let I := S ∩ T
  let U := T \ S
  have hIS : I ⊆ S := Finset.inter_subset_left
  have hdisj : Disjoint U S := disjoint_sdiff_self_left
  have hIU_eq : I ∪ U = T := by
    ext x
    simp only [I, U, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hIU_disj : Disjoint I U := Finset.disjoint_left.mpr fun x hx hxU =>
    (Finset.disjoint_left.mp hdisj) hxU (hIS hx)
  have hT_card : T.card = I.card + U.card := by
    rw [← hIU_eq, Finset.card_union_of_disjoint hIU_disj]
  have hIU_le : I.card + U.card ≤ n := hT_card ▸ hT
  have hsum := sum_jIndicator_mul_aux n S I hIS hS U hdisj hIU_le
  rw [hIU_eq] at hsum
  have hSU_le : S.card + U.card ≤ n + 1 := by
    have hsub : (S ∪ U).card ≤ n + 1 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (S ∪ U)
    rw [Finset.card_union_of_disjoint hdisj.symm] at hsub
    exact hsub
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : 0 < n).ne'
  have hpow_tot : n + 1 = (n + 1 - S.card - U.card) + S.card + U.card := by omega
  have hexp : expQ n (fun f => jIndicator n S f * jIndicator n T f) =
      ((fallingFact n S.card : ℚ) / (n : ℚ) ^ S.card) *
        ((fallingFact (n - I.card) U.card : ℚ) / (n : ℚ) ^ U.card) := by
    unfold expQ
    rw [hsum]
    conv_lhs => rhs; rw [hpow_tot, pow_add, pow_add]
    push_cast
    field_simp [hn0]
  have hcS_part : cCoeff n S * ((fallingFact n S.card : ℚ) / (n : ℚ) ^ S.card) =
      (-1 : ℚ) ^ (n - S.card) * ((Nat.factorial n : ℚ) / (n : ℚ) ^ n) := by
    unfold cCoeff
    have hfac := fallingFact_mul_factorial hS
    have hfacQ : ((Nat.factorial (n - S.card) : ℚ) * (fallingFact n S.card : ℚ)) =
        (Nat.factorial n : ℚ) := by
      exact_mod_cast (by rw [Nat.mul_comm]; exact hfac)
    have hpow : (n : ℚ) ^ (n - S.card) * (n : ℚ) ^ S.card = (n : ℚ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hS]
    field_simp [hn0]
    rw [← hpow, ← hfacQ]
    ring
  have hcT_part : cCoeff n T * ((fallingFact (n - I.card) U.card : ℚ) / (n : ℚ) ^ U.card) =
      (-1 : ℚ) ^ (n - T.card) *
        ((Nat.factorial (n - I.card) : ℚ) / (n : ℚ) ^ (n - I.card)) := by
    unfold cCoeff
    have hUle : U.card ≤ n - I.card := by omega
    have hfac := fallingFact_mul_factorial hUle
    have hsub : n - I.card - U.card = n - T.card := by omega
    rw [hsub] at hfac
    have hfacQ : ((Nat.factorial (n - T.card) : ℚ) * (fallingFact (n - I.card) U.card : ℚ)) =
        (Nat.factorial (n - I.card) : ℚ) := by
      exact_mod_cast (by rw [Nat.mul_comm]; exact hfac)
    have hpow : (n : ℚ) ^ (n - T.card) * (n : ℚ) ^ U.card = (n : ℚ) ^ (n - I.card) := by
      rw [← pow_add, show n - T.card + U.card = n - I.card by omega]
    field_simp [hn0]
    rw [← hpow, ← hfacQ]
    ring
  rw [hexp]
  calc cCoeff n S * cCoeff n T *
        (((fallingFact n S.card : ℚ) / (n : ℚ) ^ S.card) *
          ((fallingFact (n - I.card) U.card : ℚ) / (n : ℚ) ^ U.card))
      = (cCoeff n S * ((fallingFact n S.card : ℚ) / (n : ℚ) ^ S.card)) *
          (cCoeff n T * ((fallingFact (n - I.card) U.card : ℚ) / (n : ℚ) ^ U.card)) := by ring
    _ = ((-1 : ℚ) ^ (n - S.card) * ((Nat.factorial n : ℚ) / (n : ℚ) ^ n)) *
          ((-1 : ℚ) ^ (n - T.card) *
            ((Nat.factorial (n - I.card) : ℚ) / (n : ℚ) ^ (n - I.card))) := by
        rw [hcS_part, hcT_part]
    _ = ((Nat.factorial n : ℚ) / (n : ℚ) ^ n) *
          ((Nat.factorial (n - I.card) : ℚ) / (n : ℚ) ^ (n - I.card)) *
          ((-1 : ℚ) ^ (n - S.card) * (-1 : ℚ) ^ (n - T.card)) := by ring
    _ = ((Nat.factorial n : ℚ) / (n : ℚ) ^ n) *
          ((Nat.factorial (n - I.card) : ℚ) / (n : ℚ) ^ (n - I.card)) *
          ((-1 : ℚ) ^ S.card * (-1 : ℚ) ^ T.card) := by
        rw [neg_one_pow_n_sub n S.card hS, neg_one_pow_n_sub n T.card hT]
        have hsq : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        have hmul_sq :
            ((Nat.factorial n : ℚ) / (n : ℚ) ^ n) *
              ((Nat.factorial (n - I.card) : ℚ) / (n : ℚ) ^ (n - I.card)) *
              ((-1 : ℚ) ^ n * (-1 : ℚ) ^ S.card * ((-1 : ℚ) ^ n * (-1 : ℚ) ^ T.card)) =
            ((Nat.factorial n : ℚ) / (n : ℚ) ^ n) *
              ((Nat.factorial (n - I.card) : ℚ) / (n : ℚ) ^ (n - I.card)) *
              (((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) * ((-1 : ℚ) ^ S.card * (-1 : ℚ) ^ T.card)) := by
          ring
        rw [hmul_sq, hsq, one_mul]

/-- Minimum element of `Fin (n + 1)` not belonging to a proper subset `S`. -/
private def minNotIn {n : Nat} (S : Finset (Fin (n + 1))) (hS : S ≠ Finset.univ) : Fin (n + 1) :=
  (Finset.univ \ S).min' (Finset.sdiff_nonempty.mpr (by
    intro hsub
    exact hS (Finset.eq_univ_of_forall fun x => hsub (Finset.mem_univ x))))

private theorem minNotIn_not_mem {n : Nat} (S : Finset (Fin (n + 1))) (hS : S ≠ Finset.univ) :
    minNotIn S hS ∉ S := by
  have h := Finset.min'_mem (Finset.univ \ S) (Finset.sdiff_nonempty.mpr (by
    intro hsub
    exact hS (Finset.eq_univ_of_forall fun x => hsub (Finset.mem_univ x))))
  exact (Finset.mem_sdiff.mp h).2

private def minNotIn? {n : Nat} (S : Finset (Fin (n + 1))) : Fin (n + 1) :=
  if hS : S ≠ Finset.univ then minNotIn S hS else ⟨0, Nat.succ_pos n⟩

private theorem minNotIn?_not_mem {n : Nat} (S : Finset (Fin (n + 1))) (hS : S ≠ Finset.univ) :
    minNotIn? S ∉ S := by
  have heq : minNotIn? S = minNotIn S hS := by
    rw [minNotIn?]
    split_ifs
    rfl
  rw [heq]
  exact minNotIn_not_mem S hS

/-- Symmetric difference toggle `T △ {m_S}` for pairing `(S, T)` in `Lemma 26`. -/
private def toggleElem {α : Type} [DecidableEq α] (m : α) (T : Finset α) : Finset α :=
  if m ∈ T then T.erase m else insert m T

private theorem toggleElem_toggleElem {α : Type} [DecidableEq α] (m : α) (T : Finset α) :
    toggleElem m (toggleElem m T) = T := by
  unfold toggleElem
  by_cases hm : m ∈ T
  · simp [hm, Finset.insert_erase hm]
  · simp [hm]

private theorem toggleElem_inter {α : Type} [DecidableEq α] {m : α} {S T : Finset α}
    (hm : m ∉ S) :
    S ∩ toggleElem m T = S ∩ T := by
  unfold toggleElem
  by_cases hmT : m ∈ T
  · simp only [hmT, ↓reduceIte]
    ext x
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨hxS, _, hxT⟩; exact ⟨hxS, hxT⟩
    · rintro ⟨hxS, hxT⟩; exact ⟨hxS, fun heq => hm (heq ▸ hxS), hxT⟩
  · simp only [hmT, ↓reduceIte]
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hxS, rfl | hxT⟩
      · exact absurd hxS hm
      · exact ⟨hxS, hxT⟩
    · rintro ⟨hxS, hxT⟩; exact ⟨hxS, Or.inr hxT⟩

private theorem neg_one_pow_toggleElem {α : Type} [DecidableEq α] (m : α) (T : Finset α) :
    (-1 : ℚ) ^ (toggleElem m T).card = - (-1 : ℚ) ^ T.card := by
  unfold toggleElem
  by_cases hm : m ∈ T
  · simp only [hm, ↓reduceIte]
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨m, hm⟩
    have h1 : T.card = (T.erase m).card + 1 := (Finset.card_erase_add_one hm).symm
    rw [h1, pow_succ]
    ring
  · simp only [hm, ↓reduceIte, Finset.card_insert_of_notMem hm, pow_succ]
    ring

private theorem toggleElem_eq_univ_iff {n : Nat} {m : Fin (n + 1)} {T : Finset (Fin (n + 1))} :
    toggleElem m T = Finset.univ ↔ T = Finset.univ \ {m} := by
  unfold toggleElem
  by_cases hm : m ∈ T
  · simp only [hm, ↓reduceIte]
    constructor
    · intro h
      have hm_in : m ∈ T.erase m := h ▸ Finset.mem_univ m
      exact absurd hm_in (Finset.notMem_erase m T)
    · intro h
      have hm_in : m ∈ Finset.univ \ {m} := h ▸ hm
      simp at hm_in
  · simp only [hm, ↓reduceIte]
    constructor
    · intro h
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
      constructor
      · intro hx heq; exact hm (heq ▸ hx)
      · intro hne
        have hx : x ∈ insert m T := h ▸ Finset.mem_univ x
        exact (Finset.mem_insert.mp hx).resolve_left hne
    · intro h
      subst h
      ext x
      simp

private theorem inner_pair_sum_lemma26 (n c : Nat) (hc : c ≤ n) :
    (∑ p ∈ (properPigeonSubsets n ×ˢ properPigeonSubsets n).filter
        (fun p => (p.1 ∩ p.2).card = c),
      (-1 : ℚ) ^ p.1.card * (-1 : ℚ) ^ p.2.card) =
      (-1 : ℚ) ^ (n - c) * (Nat.choose (n + 1) c : ℚ) := by
  set pairs := (properPigeonSubsets n ×ˢ properPigeonSubsets n).filter
    (fun p => (p.1 ∩ p.2).card = c)
  set unpaired := pairs.filter (fun p => p.2 = Finset.univ \ {minNotIn? p.1})
  set paired := pairs \ unpaired
  have hunp_sub : unpaired ⊆ pairs := Finset.filter_subset _ _
  have hsplit : (∑ p ∈ pairs, (-1 : ℚ) ^ p.1.card * (-1 : ℚ) ^ p.2.card) =
      (∑ p ∈ paired, (-1 : ℚ) ^ p.1.card * (-1 : ℚ) ^ p.2.card) +
      (∑ p ∈ unpaired, (-1 : ℚ) ^ p.1.card * (-1 : ℚ) ^ p.2.card) := by
    rw [← Finset.sum_sdiff hunp_sub]
  have hpaired_zero : (∑ p ∈ paired, (-1 : ℚ) ^ p.1.card * (-1 : ℚ) ^ p.2.card) = 0 := by
    set inv : (Finset (Fin (n + 1)) × Finset (Fin (n + 1))) →
        (Finset (Fin (n + 1)) × Finset (Fin (n + 1))) := fun p =>
      (p.1, toggleElem (minNotIn? p.1) p.2)
    have hinv_mem : ∀ p ∈ paired, inv p ∈ paired := by
      intro p hp
      simp only [paired, Finset.mem_sdiff, pairs, Finset.mem_filter, Finset.mem_product,
        properPigeonSubsets, Finset.mem_univ, true_and, unpaired] at hp ⊢
      obtain ⟨⟨⟨hS1, hS2⟩, hcard⟩, hn⟩ := hp
      have hmin_nin : minNotIn? p.1 ∉ p.1 := minNotIn?_not_mem p.1 hS1
      have hne_univ : toggleElem (minNotIn? p.1) p.2 ≠ Finset.univ := fun heq =>
        hn ⟨⟨⟨hS1, hS2⟩, hcard⟩, toggleElem_eq_univ_iff.mp heq⟩
      have hne_unp : toggleElem (minNotIn? p.1) p.2 ≠ Finset.univ \ {minNotIn? p.1} := by
        intro heq
        have heq2 := congrArg (toggleElem (minNotIn? p.1)) heq
        rw [toggleElem_toggleElem] at heq2
        have hu : toggleElem (minNotIn? p.1) (Finset.univ \ {minNotIn? p.1}) = Finset.univ :=
          toggleElem_eq_univ_iff.mpr rfl
        rw [hu] at heq2
        exact hS2 heq2
      refine ⟨⟨⟨hS1, hne_univ⟩, ?_⟩, ?_⟩
      · dsimp only [inv]
        rwa [toggleElem_inter hmin_nin]
      · intro ⟨_, hp2⟩
        exact hne_unp hp2
    have hinv_inv : ∀ p ∈ paired, inv (inv p) = p := fun p _ => by
      simp [inv, toggleElem_toggleElem]
    have hinv_neg : ∀ p ∈ paired,
        (-1 : ℚ) ^ (inv p).1.card * (-1 : ℚ) ^ (inv p).2.card =
          - ((-1 : ℚ) ^ p.1.card * (-1 : ℚ) ^ p.2.card) := fun p _ => by
      simp only [inv, neg_one_pow_toggleElem]
      ring
    have hsum_eq : (∑ p ∈ paired, (-1 : ℚ) ^ (inv p).1.card * (-1 : ℚ) ^ (inv p).2.card) =
        ∑ p ∈ paired, (-1 : ℚ) ^ p.1.card * (-1 : ℚ) ^ p.2.card := by
      refine Finset.sum_bij (fun p _ => inv p) hinv_mem ?_ ?_ (fun p hp => rfl)
      · intro p₁ hp₁ p₂ hp₂ heq
        have := congrArg inv heq
        rwa [hinv_inv p₁ hp₁, hinv_inv p₂ hp₂] at this
      · intro p hp
        exact ⟨inv p, hinv_mem p hp, hinv_inv p hp⟩
    have hsum_neg : (∑ p ∈ paired, (-1 : ℚ) ^ (inv p).1.card * (-1 : ℚ) ^ (inv p).2.card) =
        - ∑ p ∈ paired, (-1 : ℚ) ^ p.1.card * (-1 : ℚ) ^ p.2.card := by
      rw [Finset.sum_congr rfl hinv_neg, Finset.sum_neg_distrib]
    linarith
  have hunp_sum : (∑ p ∈ unpaired, (-1 : ℚ) ^ p.1.card * (-1 : ℚ) ^ p.2.card) =
      (-1 : ℚ) ^ (n - c) * (Nat.choose (n + 1) c : ℚ) := by
    set target := (Finset.univ : Finset (Fin (n + 1))).powersetCard c
    have hbij : (∑ p ∈ unpaired, (-1 : ℚ) ^ p.1.card * (-1 : ℚ) ^ p.2.card) =
        ∑ S ∈ target, (-1 : ℚ) ^ (n - c) := by
      refine Finset.sum_bij (fun p _ => p.1) (fun p hp => ?_) ?_ ?_ (fun p hp => ?_)
      · simp only [unpaired, Finset.mem_filter, pairs, Finset.mem_product, properPigeonSubsets,
          Finset.mem_univ, true_and] at hp
        obtain ⟨⟨⟨hS1, _⟩, hcard⟩, hp2⟩ := hp
        have hinter : p.1 ∩ (Finset.univ \ {minNotIn? p.1}) = p.1 := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
            true_and, and_iff_left_iff_imp]
          intro hx heq
          exact minNotIn?_not_mem p.1 hS1 (heq ▸ hx)
        rw [hp2, hinter] at hcard
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [unpaired, Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext heq (by rw [hp₁.2, hp₂.2, heq])
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        have hS_ne : S ≠ Finset.univ := fun heq => by
          have : S.card = n + 1 := by simpa [Fintype.card_fin] using congrArg Finset.card heq
          omega
        let T := Finset.univ \ {minNotIn? S}
        have hT_ne : T ≠ Finset.univ := by
          intro heq
          have : minNotIn? S ∈ T := heq ▸ Finset.mem_univ _
          simp [T] at this
        have hinter : S ∩ T = S := by
          ext x
          simp only [Finset.mem_inter, T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
            true_and, and_iff_left_iff_imp]
          intro hx heq
          exact minNotIn?_not_mem S hS_ne (heq ▸ hx)
        refine ⟨(S, T), ?_, rfl⟩
        simp only [unpaired, Finset.mem_filter, pairs, Finset.mem_product, properPigeonSubsets,
          Finset.mem_univ, true_and]
        exact ⟨⟨⟨hS_ne, hT_ne⟩, by rw [hinter, hS.2]⟩, rfl⟩
      · simp only [unpaired, Finset.mem_filter, pairs, Finset.mem_product, properPigeonSubsets,
          Finset.mem_univ, true_and] at hp
        obtain ⟨⟨⟨hS1, _⟩, hcard⟩, hp2⟩ := hp
        have hinter : p.1 ∩ (Finset.univ \ {minNotIn? p.1}) = p.1 := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
            true_and, and_iff_left_iff_imp]
          intro hx heq
          exact minNotIn?_not_mem p.1 hS1 (heq ▸ hx)
        have hc_eq : p.1.card = c := by rw [← hcard, hp2, hinter]
        have hp2_card : p.2.card = n := by
          rw [hp2, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_singleton]
          omega
        rw [hc_eq, hp2_card, neg_one_pow_n_sub n c hc]
        have hsq : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        calc (-1 : ℚ) ^ c * (-1 : ℚ) ^ n
            = (-1 : ℚ) ^ n * (-1 : ℚ) ^ c := mul_comm _ _
          _ = (-1 : ℚ) ^ n * (-1 : ℚ) ^ c * ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) := by rw [hsq, mul_one]
          _ = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) * ((-1 : ℚ) ^ n * (-1 : ℚ) ^ c) := by ring
          _ = (-1 : ℚ) ^ n * (-1 : ℚ) ^ c := by rw [hsq, one_mul]
    rw [hbij, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]
  rw [hsplit, hpaired_zero, zero_add, hunp_sum]

/-- **`Lemma 26` (Potechin–Zhang '24):**
`E[D^2] = (n! / n^n) * (n + 1)! * ∑_{c=0}^n (-1)^{n - c} / ((n + 1 - c) * n^{n - c} * c!)`. -/
theorem lemma26_expect_dual_sq {n : Nat} (hn : 1 ≤ n) :
    expQ n (fun f => dualD n f ^ 2) =
      ((Nat.factorial n : ℚ) / (n : ℚ) ^ n) * (Nat.factorial (n + 1) : ℚ) *
        ∑ c ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ (n - c) /
            (((n + 1 - c : Nat) : ℚ) * (n : ℚ) ^ (n - c) * (Nat.factorial c : ℚ)) := by
  have hsq : ∀ f : SingleHoleAssign n,
      dualD n f ^ 2 =
        ∑ p ∈ properPigeonSubsets n ×ˢ properPigeonSubsets n,
          cCoeff n p.1 * cCoeff n p.2 * (jIndicator n p.1 f * jIndicator n p.2 f) := by
    intro f
    unfold dualD
    rw [pow_two, Finset.sum_mul_sum,
      ← Finset.sum_product' (s := properPigeonSubsets n) (t := properPigeonSubsets n)
        (f := fun S T => cCoeff n S * jIndicator n S f * (cCoeff n T * jIndicator n T f))]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hexp_split :
      expQ n (fun f => dualD n f ^ 2) =
        ∑ p ∈ properPigeonSubsets n ×ˢ properPigeonSubsets n,
          cCoeff n p.1 * cCoeff n p.2 *
            expQ n (fun f => jIndicator n p.1 f * jIndicator n p.2 f) := by
    unfold expQ
    simp_rw [hsq]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [hexp_split]
  have hterm : ∀ p ∈ properPigeonSubsets n ×ˢ properPigeonSubsets n,
      cCoeff n p.1 * cCoeff n p.2 *
          expQ n (fun f => jIndicator n p.1 f * jIndicator n p.2 f) =
        ((Nat.factorial n : ℚ) / (n : ℚ) ^ n) *
          ((Nat.factorial (n - (p.1 ∩ p.2).card) : ℚ) / (n : ℚ) ^ (n - (p.1 ∩ p.2).card)) *
          ((-1 : ℚ) ^ p.1.card * (-1 : ℚ) ^ p.2.card) := by
    intro p hp
    rw [Finset.mem_product, mem_properPigeonSubsets_iff, mem_properPigeonSubsets_iff] at hp
    exact expect_cCoeff_jIndicator_mul hn hp.1 hp.2
  rw [Finset.sum_congr rfl hterm]
  have hfiber :
      (∑ p ∈ properPigeonSubsets n ×ˢ properPigeonSubsets n,
          ((Nat.factorial n : ℚ) / (n : ℚ) ^ n) *
            ((Nat.factorial (n - (p.1 ∩ p.2).card) : ℚ) / (n : ℚ) ^ (n - (p.1 ∩ p.2).card)) *
            ((-1 : ℚ) ^ p.1.card * (-1 : ℚ) ^ p.2.card)) =
        ∑ c ∈ Finset.range (n + 1),
          ∑ p ∈ (properPigeonSubsets n ×ˢ properPigeonSubsets n).filter
              (fun p => (p.1 ∩ p.2).card = c),
            ((Nat.factorial n : ℚ) / (n : ℚ) ^ n) *
              ((Nat.factorial (n - c) : ℚ) / (n : ℚ) ^ (n - c)) *
              ((-1 : ℚ) ^ p.1.card * (-1 : ℚ) ^ p.2.card) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => (p.1 ∩ p.2).card)
        (t := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    · intro p hp
      rw [Finset.mem_product, mem_properPigeonSubsets_iff, mem_properPigeonSubsets_iff] at hp
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (le_trans (Finset.card_le_card Finset.inter_subset_left) hp.1)
  rw [hfiber]
  have hinner_pull : ∀ c ∈ Finset.range (n + 1),
      (∑ p ∈ (properPigeonSubsets n ×ˢ properPigeonSubsets n).filter
          (fun p => (p.1 ∩ p.2).card = c),
        ((Nat.factorial n : ℚ) / (n : ℚ) ^ n) *
          ((Nat.factorial (n - c) : ℚ) / (n : ℚ) ^ (n - c)) *
          ((-1 : ℚ) ^ p.1.card * (-1 : ℚ) ^ p.2.card)) =
      ((Nat.factorial n : ℚ) / (n : ℚ) ^ n) * (Nat.factorial (n + 1) : ℚ) *
        ((-1 : ℚ) ^ (n - c) /
          (((n + 1 - c : Nat) : ℚ) * (n : ℚ) ^ (n - c) * (Nat.factorial c : ℚ))) := by
    intro c hc
    rw [Finset.mem_range] at hc
    have hcle : c ≤ n := Nat.lt_succ_iff.mp hc
    rw [← Finset.mul_sum, inner_pair_sum_lemma26 n c hcle]
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : c ≤ n + 1)
    have hfac_split : Nat.factorial (n + 1 - c) = (n + 1 - c) * Nat.factorial (n - c) := by
      have h1 : n + 1 - c = (n - c) + 1 := by omega
      rw [h1, Nat.factorial_succ]
    rw [hfac_split] at hch
    have hchQ : (Nat.choose (n + 1) c : ℚ) * ((Nat.factorial (n - c) : ℚ) *
        ((n + 1 - c : Nat) : ℚ) * (Nat.factorial c : ℚ)) = (Nat.factorial (n + 1) : ℚ) := by
      exact_mod_cast (by linarith : Nat.choose (n + 1) c *
        (Nat.factorial (n - c) * (n + 1 - c) * Nat.factorial c) = Nat.factorial (n + 1))
    have hden1 : ((n + 1 - c : Nat) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 0 < n + 1 - c).ne'
    have hden2 : (Nat.factorial c : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos c).ne'
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : 0 < n).ne'
    have hden3 : (n : ℚ) ^ (n - c) ≠ 0 := pow_ne_zero _ hn0
    field_simp [hden1, hden2, hden3, hn0]
    rw [← hchQ]
    ring
  rw [Finset.sum_congr rfl hinner_pull, ← Finset.mul_sum]

private theorem alt_sum_le_last (n : Nat) {f : Nat → ℚ} (hnonneg : ∀ k, 0 ≤ f k)
    (hmono : ∀ k, k < n → f k ≤ f (k + 1)) :
    ∀ k ≤ n, 0 ≤ (∑ c ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - c) * f c) ∧
      (∑ c ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - c) * f c) ≤ f k := by
  intro k hk
  induction k with
  | zero =>
      simp [hnonneg 0]
  | succ k' ih =>
      obtain ⟨ih0, ih_le⟩ := ih (Nat.le_of_succ_le hk)
      have hrec : (∑ c ∈ Finset.range (k' + 1 + 1), (-1 : ℚ) ^ (k' + 1 - c) * f c) =
          f (k' + 1) - ∑ c ∈ Finset.range (k' + 1), (-1 : ℚ) ^ (k' - c) * f c := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, add_comm]
        have hneg : ∀ c ∈ Finset.range (k' + 1),
            (-1 : ℚ) ^ (k' + 1 - c) * f c = - ((-1 : ℚ) ^ (k' - c) * f c) := by
          intro c hc
          rw [Finset.mem_range] at hc
          have hsub : k' + 1 - c = (k' - c) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
        ring
      rw [hrec]
      have hm := hmono k' (Nat.lt_of_succ_le hk)
      constructor <;> linarith

/-- **`Corollary 27` (Potechin–Zhang '24):** `E[D^2] ≤ (n + 1)! / n^n` for all `n ≥ 1`. -/
theorem cor27_expect_dual_sq_le {n : Nat} (hn : 1 ≤ n) :
    expQ n (fun f => dualD n f ^ 2) ≤ (Nat.factorial (n + 1) : ℚ) / (n : ℚ) ^ n := by
  rw [lemma26_expect_dual_sq hn]
  let f : Nat → ℚ := fun c =>
    1 / (((n + 1 - c : Nat) : ℚ) * (n : ℚ) ^ (n - c) * (Nat.factorial c : ℚ))
  have hf_nn : ∀ c, 0 ≤ f c := fun c => by positivity
  have hf_mono : ∀ c, c < n → f c ≤ f (c + 1) := by
    intro c hc
    dsimp only [f]
    have hle1 : (n + 1 - (c + 1) : Nat) ≤ n + 1 - c := by omega
    have h1 : ((n + 1 - (c + 1) : Nat) : ℚ) ≤ ((n + 1 - c : Nat) : ℚ) := by exact_mod_cast hle1
    have hc1 : c + 1 ≤ n := hc
    have hden_pos1 : 0 < ((n + 1 - (c + 1) : Nat) : ℚ) * (n : ℚ) ^ (n - (c + 1)) *
        (Nat.factorial (c + 1) : ℚ) := by
      have : 0 < n + 1 - (c + 1) := by omega
      have : 0 < n := by omega
      positivity
    have hden_pos2 : 0 < ((n + 1 - c : Nat) : ℚ) * (n : ℚ) ^ (n - c) *
        (Nat.factorial c : ℚ) := by
      have : 0 < n + 1 - c := by omega
      have : 0 < n := by omega
      positivity
    rw [one_div_le_one_div hden_pos2 hden_pos1]
    have hsub : n - c = (n - (c + 1)) + 1 := by omega
    have hsucc_sub : n + 1 - (c + 1) = n - c := by omega
    rw [hsub, pow_succ, Nat.factorial_succ, hsucc_sub]
    push_cast
    have hcn : ((c + 1 : Nat) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hc1
    calc ((n - c : Nat) : ℚ) * (n : ℚ) ^ (n - (c + 1)) *
          (((c : ℚ) + 1) * (Nat.factorial c : ℚ))
        ≤ ((n + 1 - c : Nat) : ℚ) * (n : ℚ) ^ (n - (c + 1)) *
            ((n : ℚ) * (Nat.factorial c : ℚ)) := by
          gcongr
          · omega
          · simpa using hcn
      _ = ((n + 1 - c : Nat) : ℚ) * ((n : ℚ) ^ (n - (c + 1)) * (n : ℚ)) *
            (Nat.factorial c : ℚ) := by ring
  have halt := (alt_sum_le_last n hf_nn hf_mono n (le_refl n)).2
  have hsum_eq : (∑ c ∈ Finset.range (n + 1), (-1 : ℚ) ^ (n - c) /
      (((n + 1 - c : Nat) : ℚ) * (n : ℚ) ^ (n - c) * (Nat.factorial c : ℚ))) =
      ∑ c ∈ Finset.range (n + 1), (-1 : ℚ) ^ (n - c) * f c := by
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [f]
    ring
  rw [hsum_eq]
  have hfn : f n = 1 / (Nat.factorial n : ℚ) := by
    dsimp only [f]
    simp
  have hpref_nn : 0 ≤ ((Nat.factorial n : ℚ) / (n : ℚ) ^ n) * (Nat.factorial (n + 1) : ℚ) := by
    positivity
  calc ((Nat.factorial n : ℚ) / (n : ℚ) ^ n) * (Nat.factorial (n + 1) : ℚ) *
        ∑ c ∈ Finset.range (n + 1), (-1 : ℚ) ^ (n - c) * f c
      ≤ ((Nat.factorial n : ℚ) / (n : ℚ) ^ n) * (Nat.factorial (n + 1) : ℚ) * f n :=
        mul_le_mul_of_nonneg_left halt hpref_nn
    _ = (Nat.factorial (n + 1) : ℚ) / (n : ℚ) ^ n := by
        rw [hfn]
        have hfac0 : (Nat.factorial n : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
        field_simp [hfac0]

/-- Rational squared lower-bound quantity `LB^2 = n^2 · 4^{n - 1} · n! / ((n + 1) · n^n)`. -/
def phpDualLowerBoundSq (n : Nat) : ℚ :=
  ((n : ℚ) ^ 2 * (4 : ℚ) ^ (n - 1) * (Nat.factorial n : ℚ)) /
    (((n + 1 : Nat) : ℚ) * (n : ℚ) ^ n)

private theorem dualWeight_dualHat_eq {n : Nat} (_hn : 1 ≤ n) (B : ℝ) (_hB : 0 < B)
    (g : (Fin ((n + 1) * n) → Bool) → ℝ) :
    let D : (Fin ((n + 1) * n) → Bool) → ℝ := fun a =>
      ∑ f : SingleHoleAssign n,
        if singleHoleToBool n f = a then (dualD n f : ℝ) / ((n : ℝ) ^ (n + 1) * B) else 0
    dualHat D g =
      (∑ f : SingleHoleAssign n, (dualD n f : ℝ) * g (singleHoleToBool n f)) /
        ((n : ℝ) ^ (n + 1) * B) := by
  intro D
  unfold dualHat
  simp_rw [D, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ f : SingleHoleAssign n,
      (∑ a : Fin ((n + 1) * n) → Bool,
        (if singleHoleToBool n f = a then (dualD n f : ℝ) / ((n : ℝ) ^ (n + 1) * B) else 0) *
          g a) =
        ((dualD n f : ℝ) * g (singleHoleToBool n f)) / ((n : ℝ) ^ (n + 1) * B) := by
    intro f
    have hsplit : ∀ a : Fin ((n + 1) * n) → Bool,
        (if singleHoleToBool n f = a then (dualD n f : ℝ) / ((n : ℝ) ^ (n + 1) * B) else 0) *
          g a =
        if a = singleHoleToBool n f then
          ((dualD n f : ℝ) * g (singleHoleToBool n f)) / ((n : ℝ) ^ (n + 1) * B)
        else 0 := by
      intro a
      by_cases ha : a = singleHoleToBool n f
      · subst ha; simp [div_mul_eq_mul_div]
      · simp [Ne.symm ha, ha]
    simp only [hsplit, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl (fun f _ => hinner f), ← Finset.sum_div]

private theorem theorem1_dual_bound_aux {n : Nat} (hn : 1 ≤ n)
    {axioms : List (TwinMonomial (Fin ((n + 1) * n)))}
    (hax_cases : ∀ ax ∈ axioms,
      (∃ i : Fin (n + 1), ax = phpPigeonAxiom n i) ∨
      (∃ i₁ i₂ : Fin (n + 1), ∃ j : Fin n, i₁ ≠ i₂ ∧ ax = phpHoleAxiom n i₁ i₂ j) ∨
      (∃ i : Fin (n + 1), ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ ax = fphpFuncAxiom n i j₁ j₂))
    (π : NSWeakeningProof ℝ axioms) :
    (phpDualLowerBoundSq n : ℝ) ≤ π.totalCoeffSize ^ 2 := by
  let denQ : ℚ := (n : ℚ) ^ 2 * (4 : ℚ) ^ (n - 1) * (n : ℚ) ^ n
  let bSqQ : ℚ := (Nat.factorial (n + 1) : ℚ) / denQ
  have hden_pos : (0 : ℚ) < denQ := by
    have : 0 < n := by omega
    positivity
  have hbSq_pos : (0 : ℚ) < bSqQ := div_pos (by exact_mod_cast Nat.factorial_pos (n + 1)) hden_pos
  let B : ℝ := Real.sqrt (bSqQ : ℝ)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by exact_mod_cast hbSq_pos)
  let D : (Fin ((n + 1) * n) → Bool) → ℝ := fun a =>
    ∑ f : SingleHoleAssign n,
      if singleHoleToBool n f = a then (dualD n f : ℝ) / ((n : ℝ) ^ (n + 1) * B) else 0
  have hdual : ∀ (i : Fin axioms.length) (r : TwinMonomial (Fin ((n + 1) * n))),
      |dualHat D (fun a => if (r.mul axioms[i.val]).evalBool a then 1 else 0)| ≤ 1 := by
    intro i r
    rw [dualWeight_dualHat_eq hn B hB_pos]
    rcases hax_cases axioms[i.val] (List.getElem_mem i.isLt) with
      ⟨p, hp⟩ | ⟨i₁, i₂, j, hne, hp⟩ | ⟨p, j₁, j₂, hne, hp⟩
    · have hzero : ∀ f : SingleHoleAssign n,
          (r.mul axioms[i.val]).evalBool (singleHoleToBool n f) = false := fun f => by
        rw [hp, TwinMonomial.evalBool_mul, phpPigeonAxiom_eval_singleHole, Bool.and_false]
      simp [hzero]
    · have hsq_q : expQ n (fun f => dualD n f *
          (if (r.mul axioms[i.val]).evalBool (singleHoleToBool n f) then 1 else 0)) ^ 2 ≤
          bSqQ := by
        rw [hp]
        have h25 := lemma25_expect_dual_weakening_sq_le hn (j := j) hne r
        have h27 := cor27_expect_dual_sq_le hn
        have hpref : 0 ≤ 1 / ((n : ℚ) ^ 2 * (4 : ℚ) ^ (n - 1)) := by positivity
        refine le_trans h25 (le_trans (mul_le_mul_of_nonneg_left h27 hpref) ?_)
        dsimp only [bSqQ, denQ]
        ring_nf
        exact le_rfl
      have hsq_r : ((expQ n (fun f => dualD n f *
          (if (r.mul axioms[i.val]).evalBool (singleHoleToBool n f) then 1 else 0)) : ℚ) : ℝ) ^ 2 ≤
          B ^ 2 := by
        rw [Real.sq_sqrt (by exact_mod_cast hbSq_pos.le)]
        exact_mod_cast hsq_q
      have habs_r : |((expQ n (fun f => dualD n f *
          (if (r.mul axioms[i.val]).evalBool (singleHoleToBool n f) then 1 else 0)) : ℚ) : ℝ)| ≤
          B := by
        have := sq_le_sq.mp hsq_r
        rwa [abs_of_pos hB_pos] at this
      have hcast_eq :
          (∑ f : SingleHoleAssign n, (dualD n f : ℝ) *
            (if (r.mul axioms[i.val]).evalBool (singleHoleToBool n f) then (1 : ℝ) else 0)) /
            ((n : ℝ) ^ (n + 1) * B) =
          ((expQ n (fun f => dualD n f *
            (if (r.mul axioms[i.val]).evalBool (singleHoleToBool n f) then 1 else 0)) : ℚ) : ℝ) /
            B := by
        have hsum_cast : (∑ f : SingleHoleAssign n, (dualD n f : ℝ) *
            (if (r.mul axioms[i.val]).evalBool (singleHoleToBool n f) then (1 : ℝ) else 0)) =
          ((∑ f : SingleHoleAssign n, dualD n f *
            (if (r.mul axioms[i.val]).evalBool (singleHoleToBool n f) then 1 else 0) : ℚ) : ℝ) := by
          push_cast
          refine Finset.sum_congr rfl fun f _ => ?_
          cases (r.mul axioms[i.val]).evalBool (singleHoleToBool n f) <;> simp
        rw [hsum_cast]
        unfold expQ
        push_cast
        have hn0r : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < n).ne'
        field_simp [hn0r, hB_pos.ne']
      rw [hcast_eq, abs_div, abs_of_pos hB_pos]
      exact (div_le_one hB_pos).mpr habs_r
    · have hzero : ∀ f : SingleHoleAssign n,
          (r.mul axioms[i.val]).evalBool (singleHoleToBool n f) = false := fun f => by
        rw [hp, TwinMonomial.evalBool_mul, fphpFuncAxiom_eval_singleHole p hne f, Bool.and_false]
      simp [hzero]
  have hwd := prop12_weak_duality D hdual π
  have hD1 : dualHat D (fun _ => 1) =
      ((Nat.factorial n : ℝ) / (n : ℝ) ^ n) / B := by
    rw [dualWeight_dualHat_eq hn B hB_pos]
    have h17 := cor17_expect_dual hn
    have hsum_cast : (∑ f : SingleHoleAssign n, (dualD n f : ℝ) * 1) =
        ((∑ f : SingleHoleAssign n, dualD n f : ℚ) : ℝ) := by
      push_cast; simp
    rw [hsum_cast]
    have h17r : ((expQ n (dualD n) : ℚ) : ℝ) = (Nat.factorial n : ℝ) / (n : ℝ) ^ n := by
      rw [h17]; push_cast; rfl
    unfold expQ at h17r
    push_cast at h17r
    have hn0r : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < n).ne'
    have hpow_ne : ((n : ℝ) ^ (n + 1)) ≠ 0 := pow_ne_zero _ hn0r
    have hdiv_r : ((∑ f : SingleHoleAssign n, dualD n f : ℚ) : ℝ) / (n : ℝ) ^ (n + 1) =
        (Nat.factorial n : ℝ) / (n : ℝ) ^ n := by
      have hcast_s : ((∑ f : SingleHoleAssign n, dualD n f : ℚ) : ℝ) =
          ∑ f : SingleHoleAssign n, (dualD n f : ℝ) := by push_cast; rfl
      rw [hcast_s]
      simpa [div_eq_mul_inv] using h17r
    calc ((∑ f : SingleHoleAssign n, dualD n f : ℚ) : ℝ) / ((n : ℝ) ^ (n + 1) * B)
        = (((∑ f : SingleHoleAssign n, dualD n f : ℚ) : ℝ) / (n : ℝ) ^ (n + 1)) / B := by ring
      _ = ((Nat.factorial n : ℝ) / (n : ℝ) ^ n) / B := by rw [hdiv_r]
  have hD1_nn : 0 ≤ dualHat D (fun _ => 1) := by
    rw [hD1]; positivity
  have hsq_le : (dualHat D (fun _ => 1)) ^ 2 ≤ π.totalCoeffSize ^ 2 :=
    pow_le_pow_left₀ hD1_nn hwd 2
  have hD1_sq : (dualHat D (fun _ => 1)) ^ 2 = (phpDualLowerBoundSq n : ℝ) := by
    rw [hD1, div_pow, Real.sq_sqrt (by exact_mod_cast hbSq_pos.le)]
    unfold phpDualLowerBoundSq bSqQ denQ
    push_cast
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < n).ne'
    have hfacn : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    have hfac_succ : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac_succ]
    field_simp [hn0, hfacn, hn1, h4]
  rwa [hD1_sq] at hsq_le

private theorem php_fphp_axiom_cases {n : Nat} :
    (∀ ax ∈ phpTwinAxioms n,
      (∃ i : Fin (n + 1), ax = phpPigeonAxiom n i) ∨
      (∃ i₁ i₂ : Fin (n + 1), ∃ j : Fin n, i₁ ≠ i₂ ∧ ax = phpHoleAxiom n i₁ i₂ j) ∨
      (∃ i : Fin (n + 1), ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ ax = fphpFuncAxiom n i j₁ j₂)) ∧
    (∀ ax ∈ fphpTwinAxioms n,
      (∃ i : Fin (n + 1), ax = phpPigeonAxiom n i) ∨
      (∃ i₁ i₂ : Fin (n + 1), ∃ j : Fin n, i₁ ≠ i₂ ∧ ax = phpHoleAxiom n i₁ i₂ j) ∨
      (∃ i : Fin (n + 1), ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ ax = fphpFuncAxiom n i j₁ j₂)) := by
  have hphp : ∀ ax ∈ phpTwinAxioms n,
      (∃ i : Fin (n + 1), ax = phpPigeonAxiom n i) ∨
      (∃ i₁ i₂ : Fin (n + 1), ∃ j : Fin n, i₁ ≠ i₂ ∧ ax = phpHoleAxiom n i₁ i₂ j) ∨
      (∃ i : Fin (n + 1), ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ ax = fphpFuncAxiom n i j₁ j₂) := by
    intro ax hax
    unfold phpTwinAxioms at hax
    rcases List.mem_append.mp hax with htot | hinj
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
      exact Or.inl ⟨i, rfl⟩
    · obtain ⟨i₁, _, hi1⟩ := List.mem_flatMap.mp hinj
      obtain ⟨i₂, hi2_mem, hi2⟩ := List.mem_flatMap.mp hi1
      obtain ⟨_, hi12⟩ := List.mem_filter.mp hi2_mem
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi2
      have hne : i₁ ≠ i₂ := fun heq => by simp [heq] at hi12
      exact Or.inr (Or.inl ⟨i₁, i₂, j, hne, rfl⟩)
  refine ⟨hphp, fun ax hax => ?_⟩
  unfold fphpTwinAxioms at hax
  rcases List.mem_append.mp hax with hleft | hfunc
  · exact hphp ax hleft
  · obtain ⟨i, _, hf1⟩ := List.mem_flatMap.mp hfunc
    obtain ⟨j₁, _, hf2⟩ := List.mem_flatMap.mp hf1
    obtain ⟨j₂, hj2_mem, hf3⟩ := List.mem_map.mp hf2
    obtain ⟨_, hj12⟩ := List.mem_filter.mp hj2_mem
    subst hf3
    have hne : j₁ ≠ j₂ := fun heq => by simp [heq] at hj12
    exact Or.inr (Or.inr ⟨i, j₁, j₂, hne, rfl⟩)

/-- **`Theorem 1` (Exact Finite-`n` Rational Lower Bound for `PHP_n` and `FPHP_n`):**
for every `n ≥ 1`, any Nullstellensatz proof of `phpTwinAxioms n` or `fphpTwinAxioms n` over `ℝ`
satisfies `n^2 · 4^{n - 1} · n! / ((n + 1) · n^n) ≤ π.totalCoeffSize ^ 2`. -/
theorem theorem1_php_fphp_rational_sq_lb {n : Nat} (hn : 1 ≤ n) :
    (∀ π : NSWeakeningProof ℝ (phpTwinAxioms n),
      (phpDualLowerBoundSq n : ℝ) ≤ π.totalCoeffSize ^ 2) ∧
    (∀ π : NSWeakeningProof ℝ (fphpTwinAxioms n),
      (phpDualLowerBoundSq n : ℝ) ≤ π.totalCoeffSize ^ 2) :=
  ⟨fun π => theorem1_dual_bound_aux hn php_fphp_axiom_cases.1 π,
   fun π => theorem1_dual_bound_aux hn php_fphp_axiom_cases.2 π⟩

private theorem factorial_ge_six_mul_four_pow (k : Nat) (hk : 3 ≤ k) :
    6 * 4 ^ (k - 3) ≤ Nat.factorial k := by
  induction k with
  | zero => omega
  | succ k' ih =>
      rcases eq_or_lt_of_le hk with heq | hgt
      · have hk' : k' = 2 := by omega
        subst hk'
        decide
      · have hk'3 : 3 ≤ k' := by omega
        have ih' := ih hk'3
        have hsub : k' + 1 - 3 = (k' - 3) + 1 := by omega
        rw [hsub, pow_succ, Nat.factorial_succ]
        have h4k : 4 ≤ k' + 1 := by omega
        calc 6 * (4 ^ (k' - 3) * 4)
            = (6 * 4 ^ (k' - 3)) * 4 := by ring
          _ ≤ Nat.factorial k' * (k' + 1) := Nat.mul_le_mul ih' h4k
          _ = (k' + 1) * Nat.factorial k' := mul_comm _ _

private theorem fallingFact_le_pow (k j : Nat) : fallingFact k j ≤ k ^ j := by
  induction j with
  | zero => simp
  | succ j' ih =>
      rw [fallingFact_succ, pow_succ]
      exact Nat.mul_le_mul ih (Nat.sub_le k j')

private theorem one_add_inv_pow_le_eleven_fourths {k : Nat} (hk : 1 ≤ k) :
    (1 + 1 / (k : ℚ)) ^ k ≤ 11 / 4 := by
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : 0 < k).ne'
  rw [add_pow]
  have hterm : ∀ m ∈ Finset.range (k + 1),
      (1 : ℚ) ^ m * (1 / (k : ℚ)) ^ (k - m) * (Nat.choose k m : ℚ) =
        (Nat.choose k m : ℚ) / (k : ℚ) ^ (k - m) := by
    intro m _; rw [one_pow, one_mul, one_div, inv_pow]; ring
  rw [Finset.sum_congr rfl hterm]
  have hflip : (∑ m ∈ Finset.range (k + 1), (Nat.choose k m : ℚ) / (k : ℚ) ^ (k - m)) =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℚ) / (k : ℚ) ^ j := by
    rw [← Finset.sum_range_reflect (fun j => (Nat.choose k j : ℚ) / (k : ℚ) ^ j) (k + 1)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hmle : m ≤ k := Nat.lt_succ_iff.mp hm
    simp [Nat.choose_symm hmle]
  rw [hflip]
  have hchoose_le : ∀ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℚ) / (k : ℚ) ^ j ≤ 1 / (Nat.factorial j : ℚ) := by
    intro j _
    by_cases hjk : j ≤ k
    · have hch := Nat.choose_mul_factorial_mul_factorial hjk
      have hff : (fallingFact k j : ℚ) / (k : ℚ) ^ j ≤ 1 := by
        have hkpow_pos : (0 : ℚ) < (k : ℚ) ^ j := by positivity
        exact (div_le_one hkpow_pos).mpr (by exact_mod_cast fallingFact_le_pow k j)
      have hch_ff : (Nat.choose k j : ℚ) = (fallingFact k j : ℚ) / (Nat.factorial j : ℚ) := by
        have hnat : k.choose j * Nat.factorial j = fallingFact k j := by
          have h1 := fallingFact_mul_factorial hjk
          rw [← hch] at h1
          have hpos : 0 < Nat.factorial (k - j) := Nat.factorial_pos _
          exact Nat.eq_of_mul_eq_mul_right hpos h1.symm
        have hj0 : (Nat.factorial j : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
        field_simp [hj0]
        exact_mod_cast hnat
      rw [hch_ff, div_div, mul_comm (Nat.factorial j : ℚ)]
      rw [← div_div]
      exact div_le_div_of_nonneg_right hff (by positivity)
    · have hjgt : k < j := Nat.lt_of_not_ge hjk
      rw [Nat.choose_eq_zero_of_lt hjgt]
      simp only [Nat.cast_zero, zero_div]
      positivity
  have hsum_inv_fac : (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℚ) / (k : ℚ) ^ j) ≤
      ∑ j ∈ Finset.range (k + 1), 1 / (Nat.factorial j : ℚ) :=
    Finset.sum_le_sum hchoose_le
  have htail_bound : ∀ m : Nat,
      (∑ j ∈ Finset.range m, 1 / (Nat.factorial j : ℚ)) ≤
        if m ≤ 3 then (11 / 4 : ℚ) else 8 / 3 + (1 - (1 / 4 : ℚ) ^ (m - 4)) / 18 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m' ih =>
        rw [Finset.sum_range_succ]
        by_cases hm3 : m' + 1 ≤ 3
        · have hm' : m' ≤ 2 := by omega
          interval_cases m' <;> norm_num
        · have hm'3 : 3 ≤ m' := by omega
          by_cases heq3 : m' = 3
          · subst heq3
            norm_num [Finset.sum_range_succ]
          · have hm'4 : 4 ≤ m' := by omega
            have hnot3 : ¬ m' ≤ 3 := by omega
            simp only [hnot3, ↓reduceIte] at ih
            simp only [hm3, ↓reduceIte]
            have hfac := factorial_ge_six_mul_four_pow m' hm'3
            have hinv : 1 / (Nat.factorial m' : ℚ) ≤
                1 / (6 * (4 : ℚ) ^ (m' - 3)) := by
              gcongr
              exact_mod_cast hfac
            have hsub1 : m' + 1 - 4 = (m' - 4) + 1 := by omega
            have hsub2 : m' - 3 = (m' - 4) + 1 := by omega
            rw [hsub2, pow_succ] at hinv
            rw [hsub1, pow_succ]
            have hpow_le : 1 / (6 * ((4 : ℚ) ^ (m' - 4) * 4)) ≤
                ((1 / 4 : ℚ) ^ (m' - 4) - (1 / 4 : ℚ) ^ (m' - 4) * (1 / 4 : ℚ)) / 18 := by
              have hp4 : (1 / 4 : ℚ) ^ (m' - 4) = (1 : ℚ) / (4 : ℚ) ^ (m' - 4) := by
                simp only [one_div, inv_pow]
              rw [hp4]
              have hpos4 : (0 : ℚ) < (4 : ℚ) ^ (m' - 4) := by positivity
              field_simp [hpos4.ne']
              norm_num
            linarith
  have hm_bound := htail_bound (k + 1)
  have hfinal_tail :
      (if k + 1 ≤ 3 then (11 / 4 : ℚ) else 8 / 3 + (1 - (1 / 4 : ℚ) ^ (k + 1 - 4)) / 18) ≤
        11 / 4 := by
    split_ifs with h
    · exact le_rfl
    · have hnn : 0 ≤ (1 / 4 : ℚ) ^ (k + 1 - 4) := by positivity
      linarith
  exact le_trans hsum_inv_fac (le_trans hm_bound hfinal_tail)

/-- Elementary rational factorial floor: `(4 / 11)^n ≤ n! / n^n` for all `n : Nat`. -/
theorem four_elevens_pow_le_factorial_div_pow (n : Nat) :
    (4 / 11 : ℚ) ^ n ≤ (Nat.factorial n : ℚ) / (n : ℚ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; norm_num
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hk0q : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
        have hstep : (Nat.factorial (k + 1) : ℚ) / ((k + 1 : Nat) : ℚ) ^ (k + 1) =
            ((Nat.factorial k : ℚ) / (k : ℚ) ^ k) * (1 / (1 + 1 / (k : ℚ)) ^ k) := by
          rw [Nat.factorial_succ, pow_succ]
          push_cast
          have hadd : (1 + 1 / (k : ℚ)) ^ k = ((k : ℚ) + 1) ^ k / (k : ℚ) ^ k := by
            rw [show (1 + 1 / (k : ℚ)) = ((k : ℚ) + 1) / (k : ℚ) by field_simp [hk0q], div_pow]
          rw [hadd]
          field_simp [hk0q]
        have hpow_pos : 0 < (1 + 1 / (k : ℚ)) ^ k := by positivity
        have hinv : (4 / 11 : ℚ) ≤ 1 / (1 + 1 / (k : ℚ)) ^ k := by
          rw [div_le_div_iff₀ (by norm_num) hpow_pos]
          have h11 := one_add_inv_pow_le_eleven_fourths hk1
          linarith
        rw [hstep, pow_succ]
        exact mul_le_mul ih hinv (by norm_num) (by positivity)

/-- **`Theorem 1` Elementary Rational Exponential Floor:**
for all `n ≥ 1`, `(n^2 / (4 * (n + 1))) * (16 / 11)^n ≤ π.totalCoeffSize ^ 2` for both `PHP_n`
and `FPHP_n` (proved without `Real.exp` or Stirling). -/
theorem theorem1_php_fphp_elementary_exp_floor {n : Nat} (hn : 1 ≤ n) :
    (∀ π : NSWeakeningProof ℝ (phpTwinAxioms n),
      (((n : ℝ) ^ 2 / (4 * ((n + 1 : Nat) : ℝ))) * (16 / 11 : ℝ) ^ n) ≤ π.totalCoeffSize ^ 2) ∧
    (∀ π : NSWeakeningProof ℝ (fphpTwinAxioms n),
      (((n : ℝ) ^ 2 / (4 * ((n + 1 : Nat) : ℝ))) * (16 / 11 : ℝ) ^ n) ≤ π.totalCoeffSize ^ 2) := by
  have hq_floor :
      (((n : ℚ) ^ 2 / (4 * ((n + 1 : Nat) : ℚ))) * (16 / 11 : ℚ) ^ n) ≤
        phpDualLowerBoundSq n := by
    have h411 := four_elevens_pow_le_factorial_div_pow n
    have h16 : (16 / 11 : ℚ) ^ n = (4 : ℚ) ^ n * (4 / 11 : ℚ) ^ n := by
      rw [← mul_pow]; norm_num
    have h4pow : (4 : ℚ) ^ n = 4 * (4 : ℚ) ^ (n - 1) := by
      have hsub : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hsub, pow_succ, mul_comm]
    rw [h16, h4pow]
    unfold phpDualLowerBoundSq
    have hpref : 0 ≤ ((n : ℚ) ^ 2 * (4 : ℚ) ^ (n - 1)) / ((n + 1 : Nat) : ℚ) := by positivity
    calc ((n : ℚ) ^ 2 / (4 * ((n + 1 : Nat) : ℚ))) * (4 * (4 : ℚ) ^ (n - 1) * (4 / 11 : ℚ) ^ n)
        = (((n : ℚ) ^ 2 * (4 : ℚ) ^ (n - 1)) / ((n + 1 : Nat) : ℚ)) * (4 / 11 : ℚ) ^ n := by ring
      _ ≤ (((n : ℚ) ^ 2 * (4 : ℚ) ^ (n - 1)) / ((n + 1 : Nat) : ℚ)) *
            ((Nat.factorial n : ℚ) / (n : ℚ) ^ n) := mul_le_mul_of_nonneg_left h411 hpref
      _ = _ := by ring
  have hr_floor :
      (((n : ℝ) ^ 2 / (4 * ((n + 1 : Nat) : ℝ))) * (16 / 11 : ℝ) ^ n) ≤
        (phpDualLowerBoundSq n : ℝ) := by
    have hq_r : ((((n : ℚ) ^ 2 / (4 * ((n + 1 : Nat) : ℚ))) * (16 / 11 : ℚ) ^ n : ℚ) : ℝ) ≤
        (phpDualLowerBoundSq n : ℝ) := Rat.cast_le.mpr hq_floor
    simpa using hq_r
  obtain ⟨hphp, hfphp⟩ := theorem1_php_fphp_rational_sq_lb hn
  exact ⟨fun π => le_trans hr_floor (hphp π), fun π => le_trans hr_floor (hfphp π)⟩

/-- **`Theorem 1` (Potechin–Zhang '24, Asymptotic `Ω(n^{3/4} (2 / √e)^n)` Lower Bound):**
there is an explicit universal constant `c > 0` such that for all `n ≥ 1`, any Nullstellensatz
proof `π` of `PHP_n` or `FPHP_n` over `ℝ` has total coefficient size at least
`c * n^(3/4) * (2 / √e)^n`. -/
theorem theorem1_php_fphp_stirling_lb :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : Nat}, 1 ≤ n →
        (∀ π : NSWeakeningProof ℝ (phpTwinAxioms n),
          c * (n : ℝ) ^ (3 / 4 : ℝ) * (2 / Real.sqrt (Real.exp 1)) ^ n ≤ π.totalCoeffSize) ∧
        (∀ π : NSWeakeningProof ℝ (fphpTwinAxioms n),
          c * (n : ℝ) ^ (3 / 4 : ℝ) * (2 / Real.sqrt (Real.exp 1)) ^ n ≤ π.totalCoeffSize) := by
  let c : ℝ := Real.sqrt (Real.sqrt (2 * Real.pi)) / (2 * Real.sqrt 2)
  have hc_pos : 0 < c := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  refine ⟨c, hc_pos, fun {n} hn => ?_⟩
  have hst := Stirling.le_factorial_stirling n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_le : ((n + 1 : Nat) : ℝ) ≤ 2 * (n : ℝ) := by
    push_cast; linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h_sq_bound :
      (c * (n : ℝ) ^ (3 / 4 : ℝ) * (2 / Real.sqrt (Real.exp 1)) ^ n) ^ 2 ≤
        (phpDualLowerBoundSq n : ℝ) := by
    have hpow32 : ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
      norm_num
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have h4pow : (4 : ℝ) ^ n = 4 * (4 : ℝ) ^ (n - 1) := by
      have hsub : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hsub, pow_succ, mul_comm]
    have hcsq : c ^ 2 = Real.sqrt (2 * Real.pi) / 8 := by
      dsimp only [c]
      rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    have h2e : ((2 / Real.sqrt (Real.exp 1)) ^ n) ^ 2 = (4 : ℝ) ^ n / (Real.exp 1) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul, div_pow, Real.sq_sqrt he_pos.le,
        show (2 : ℝ) ^ 2 = 4 by norm_num, div_pow]
    have hst_div : Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) / (Real.exp 1) ^ n ≤
        (Nat.factorial n : ℝ) / (n : ℝ) ^ n := by
      have hmul : Real.sqrt (2 * Real.pi * (n : ℝ)) = Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) :=
        Real.sqrt_mul (by positivity) _
      have hpow_div : ((n : ℝ) / Real.exp 1) ^ n = (n : ℝ) ^ n / (Real.exp 1) ^ n := div_pow _ _ _
      rw [hmul, hpow_div] at hst
      calc Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) / (Real.exp 1) ^ n
          = (Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) * ((n : ℝ) ^ n / (Real.exp 1) ^ n)) /
              (n : ℝ) ^ n := by
            have hn_ne : (n : ℝ) ^ n ≠ 0 := pow_ne_zero _ hn_pos.ne'
            field_simp [hn_ne]
        _ ≤ (Nat.factorial n : ℝ) / (n : ℝ) ^ n :=
            div_le_div_of_nonneg_right hst (by positivity)
    have hratio : (n : ℝ) ^ 2 / ((n + 1 : Nat) : ℝ) ≥ (n : ℝ) / 2 := by
      rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [mul_pow, mul_pow, hpow32, hcsq, h2e]
    have hlb : (phpDualLowerBoundSq n : ℝ) =
        ((n : ℝ) ^ 2 * (4 : ℝ) ^ (n - 1) * (Nat.factorial n : ℝ)) /
          (((n : ℝ) + 1) * (n : ℝ) ^ n) := by
      unfold phpDualLowerBoundSq
      push_cast
      ring
    rw [hlb]
    calc (Real.sqrt (2 * Real.pi) / 8) * ((n : ℝ) * Real.sqrt (n : ℝ)) *
            ((4 : ℝ) ^ n / (Real.exp 1) ^ n)
        = (((n : ℝ) / 2) * ((4 : ℝ) ^ n / 4)) *
            (Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) / (Real.exp 1) ^ n) := by ring
      _ ≤ (((n : ℝ) ^ 2 / ((n + 1 : Nat) : ℝ)) * (4 : ℝ) ^ (n - 1)) *
            ((Nat.factorial n : ℝ) / (n : ℝ) ^ n) := by
          refine mul_le_mul ?_ hst_div (by positivity) (by positivity)
          rw [h4pow]
          have h4eq : 4 * (4 : ℝ) ^ (n - 1) / 4 = (4 : ℝ) ^ (n - 1) := by ring
          rw [h4eq]
          exact mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = ((n : ℝ) ^ 2 * (4 : ℝ) ^ (n - 1) * (Nat.factorial n : ℝ)) /
            (((n : ℝ) + 1) * (n : ℝ) ^ n) := by
          have hn1 : ((n + 1 : Nat) : ℝ) ≠ 0 := by positivity
          have hn2 : (n : ℝ) + 1 ≠ 0 := by positivity
          have hnp : (n : ℝ) ^ n ≠ 0 := by positivity
          field_simp [hn1, hn2, hnp]
          push_cast
          ring
  obtain ⟨hphp, hfphp⟩ := theorem1_php_fphp_rational_sq_lb hn
  have hnonneg : 0 ≤ c * (n : ℝ) ^ (3 / 4 : ℝ) * (2 / Real.sqrt (Real.exp 1)) ^ n := by
    positivity
  refine ⟨fun π => ?_, fun π => ?_⟩
  · have hpi0 : 0 ≤ π.totalCoeffSize := by
      unfold NSWeakeningProof.totalCoeffSize
      exact List.sum_nonneg fun x hx => by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
        exact abs_nonneg _
    exact (sq_le_sq₀ hnonneg hpi0).mp (le_trans h_sq_bound (hphp π))
  · have hpi0 : 0 ≤ π.totalCoeffSize := by
      unfold NSWeakeningProof.totalCoeffSize
      exact List.sum_nonneg fun x hx => by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
        exact abs_nonneg _
    exact (sq_le_sq₀ hnonneg hpi0).mp (le_trans h_sq_bound (hfphp π))

/-- Exact dual rational invariants on `n = 1, 2, 3` (`phpDualLowerBoundSq` and `4/11`
elementary floor), verified via `norm_num`. -/
theorem pz24_core_rational_checks :
    phpDualLowerBoundSq 1 = 1 / 2 ∧
    phpDualLowerBoundSq 2 = 8 / 3 ∧
    phpDualLowerBoundSq 3 = 8 ∧
    (4 / 11 : ℚ) ^ 1 ≤ 1 / 1 ∧
    (4 / 11 : ℚ) ^ 2 ≤ 2 / 4 ∧
    (4 / 11 : ℚ) ^ 3 ≤ 6 / 27 := by
  simp only [phpDualLowerBoundSq]
  norm_num [Nat.factorial]

/-- Exhaustive finite Boolean (`decide`) sanity check for `[PZ24-E3]` complementary-literal guard
and `hwSet` / `evalBool` consistency on `PHP_1` and `PHP_2`. -/
theorem pz24_core_finite_checks :
    (∀ f : SingleHoleAssign 1,
      ((TwinMonomial.singlePos (phpVar 1 0 0)).mul
        (TwinMonomial.singleNeg (phpVar 1 0 0))).evalBool (singleHoleToBool 1 f) = false) ∧
    (∀ f : SingleHoleAssign 2,
      ((TwinMonomial.singlePos (phpVar 2 0 1)).mul
        (TwinMonomial.singleNeg (phpVar 2 0 1))).evalBool (singleHoleToBool 2 f) = false) ∧
    ((∀ i : Fin 2, ∀ f : SingleHoleAssign 1,
      (phpPigeonAxiom 1 i).evalBool (singleHoleToBool 1 f) = false)) := by
  decide

end PNP.PZ24NullstellensatzCoeffLPAndDualCore

