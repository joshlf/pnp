/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order
import PNP.PairwiseIndependentSubgroupCodeCore

/-!
# Chan '16: Unconditional Approximation Resistance from Pairwise-Independent Subgroups

This module formalizes the finite, checkable layer of Chan's theorem (*STOC 2013*,
`doi:10.1145/2488608.2488665`; *J. ACM* 63(3):27, 2016, `doi:10.1145/2873054`; `ECCC:TR12-110`):
for every `k ≥ 3` and every predicate `P ⊆ 𝔽₂^k` containing a balanced pairwise-independent
subgroup `H`, distinguishing `(1 - ε)`-satisfiable `Max-CSP(P)` instances from instances of value
at most `|P| / 2^k + ε` is `NP`-hard. The reduction composes an Abelian-subgroup dictatorship test
with the subconstant-error `2`-query `PCP` of Moshkovitz and Raz (*J. ACM* 57(5), 2010,
`doi:10.1145/1754399.1754402`), and therefore does **not** assume the Unique Games Conjecture.

## Main results

1. **Random-assignment threshold.** `card_sat_mul_two_pow` (a uniformly random assignment
   satisfies each injective-scope constraint with probability exactly `|P| / 2^k`) and
   `exists_assignment_ge_density` (every instance has value at least `|P| / 2^k`); hence
   `gap_soundness_ge_density`: no gap reduction can push soundness below the random threshold, so
   Chan's `|P| / 2^k + ε` is optimal.
2. **Fourier layer.** `sum_chi_eq_zero_of_balanced`, `sum_chi_xor_eq_zero_of_pairwiseIndependent`,
   and `deg2_fooled`: pairwise-independent distributions have vanishing degree-`1` and degree-`2`
   Fourier coefficients and are indistinguishable from uniform by every degree-`≤ 2` test
   (`deg2_indistinguishable`); for subgroups this is character orthogonality
   (`sum_chi_f2Dot_eq_zero`, `codeEnc_deg1_char_sum`, `codeEnc_deg2_char_sum`).
3. **Dictatorship test completeness.** `dictator_complete`: Chan's test over the support of a
   pairwise-independent distribution accepts every dictator on every sample.
4. **Hardness interface and the `2k / 2^k + ε` instantiation.** `Chan16Statement` packages the
   external `NP`-hardness theorem as a family of `GapReduction`s; `chan16_hadamard_two_k` shows it
   yields soundness `2k / 2^k + ε` for the Hadamard predicates of
   `PNP.PairwiseIndependentSubgroupCodeCore`.
5. **Mandatory `c = 1` sharpness guard.** For a pure linear predicate `P = H` (given by parity
   checks), exact satisfiability is decided by `𝔽₂` Gaussian elimination (`exactSatDecide_iff`,
   via the live RREF engine `rrefBuild` of `PNP.ResXorLinearAlgebraCore`), so any gap reduction
   with completeness exactly `1` and soundness `< 1` for `P = H` collapses its source language to
   Gaussian elimination (`c1_collapse`). Imperfect completeness `1 - ε` is structurally necessary.
6. **Label Cover versus Unique Games.** `projection_not_unique_decide`: the projection constraints
   of Moshkovitz–Raz Label Cover are genuinely many-to-one, unlike Unique Games constraints.

## Scope and honesty

The `NP`-hardness itself (`PCP` theorem, Moshkovitz–Raz composition, and Chan's invariance-based
soundness analysis) is external and enters only through the explicit hypothesis
`Chan16Statement`; nothing here proves `P ≠ NP`. Everything else is proved from scratch.

## Prior-Art Credit

Complements `https://github.com/cslib-community/cslib-frontier` (`PCP/Approximation/Hastad/*` and
`UniqueGames/*`, which treat Håstad's `3-LIN` and the Unique Games framework) and
`https://github.com/facebookresearch/atlas-lean` (`Payoff.lean`).
-/

set_option autoImplicit false

namespace PNP.Chan16UnconditionalApproxResistanceCore

open PNP.ResXorLinearAlgebraCore
open PNP.PairwiseIndependentSubgroupCodeCore
open Finset

/-! ## Section 1: Boolean CSP Instances with Literal Shifts -/

/-- A `k`-ary constraint on `n` Boolean variables: a scope of variables and literal shifts. -/
structure BConstraint (k n : ℕ) where
  -- Variables read by the constraint.
  scope : Fin k → Fin n
  -- Literal shifts (negations) applied before the predicate.
  shift : Fin k → Bool

/-- The local view `(a_{s_1} ⊕ b_1, …, a_{s_k} ⊕ b_k)` of an assignment through a constraint. -/
def BConstraint.localView {k n : ℕ} (C : BConstraint k n) (a : F2Vec n) : Fin k → Bool :=
  fun i => xor (a (C.scope i)) (C.shift i)

/-- Whether the constraint `C` with predicate `P` is satisfied by `a`. -/
def BConstraint.sat {k n : ℕ} (P : (Fin k → Bool) → Bool) (C : BConstraint k n)
    (a : F2Vec n) : Bool :=
  P (C.localView a)

/-- A `Max-CSP(P)` instance: a list of constraints. -/
structure BInstance (k n : ℕ) where
  -- The constraints of the instance.
  cons : List (BConstraint k n)

/-- Number of constraints satisfied by an assignment. -/
def satCount {k n : ℕ} (P : (Fin k → Bool) → Bool) (I : BInstance k n) (a : F2Vec n) : ℕ :=
  I.cons.countP fun C => C.sat P a

/-- The optimum is at least a `c` fraction of the constraints. -/
def OptAtLeast {k n : ℕ} (P : (Fin k → Bool) → Bool) (I : BInstance k n) (c : ℚ) : Prop :=
  ∃ a : F2Vec n, c * I.cons.length ≤ satCount P I a

/-- Every assignment satisfies at most an `s` fraction of the constraints. -/
def OptAtMost {k n : ℕ} (P : (Fin k → Bool) → Bool) (I : BInstance k n) (s : ℚ) : Prop :=
  ∀ a : F2Vec n, (satCount P I a : ℚ) ≤ s * I.cons.length

/-- Number of accepting inputs `|P|`. -/
def predCard {k : ℕ} (P : (Fin k → Bool) → Bool) : ℕ :=
  (univ.filter fun x : Fin k → Bool => P x = true).card

/-- Density `|P| / 2^k` of a predicate, the random-assignment threshold. -/
def predDensity {k : ℕ} (P : (Fin k → Bool) → Bool) : ℚ := (predCard P : ℚ) / 2 ^ k

/-! ## Section 2: The Random-Assignment Threshold -/

section Random

variable {k n : ℕ}

/-- Lift of a local shift `d` along a scope: `liftAlong s d (s i) = d i` for injective `s`. -/
def liftAlong (s : Fin k → Fin n) (d : Fin k → Bool) : F2Vec n :=
  fun j => (List.finRange k).any fun i => s i == j && d i

/-- `liftAlong` realizes the local shift on an injective scope. -/
theorem liftAlong_apply {s : Fin k → Fin n} (hs : Function.Injective s) (d : Fin k → Bool)
    (i : Fin k) : liftAlong s d (s i) = d i := by
  unfold liftAlong
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨i', _, h⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [← hs h.1]; exact h.2
  · intro h
    exact ⟨i, List.mem_finRange i, by simp [h]⟩

/-- Translating an assignment by `liftAlong` shifts the local view by `d`. -/
theorem localView_translate (C : BConstraint k n) (hs : Function.Injective C.scope)
    (a : F2Vec n) (d : Fin k → Bool) :
    C.localView (f2Add a (liftAlong C.scope d)) = fun i => xor (C.localView a i) (d i) := by
  funext i
  simp only [BConstraint.localView, f2Add, liftAlong_apply hs]
  cases a (C.scope i) <;> cases d i <;> cases C.shift i <;> rfl

/-- All local-view fibers of an injective-scope constraint have the same size. -/
theorem fiber_card_eq (C : BConstraint k n) (hs : Function.Injective C.scope)
    (x y : Fin k → Bool) :
    (univ.filter fun a => C.localView a = x).card =
      (univ.filter fun a => C.localView a = y).card := by
  let t := liftAlong C.scope (fun i => xor (x i) (y i))
  refine card_bij (fun a _ => f2Add a t) (fun a ha => ?_) (fun a₁ _ a₂ _ hh => ?_)
    (fun a ha => ⟨f2Add a t, ?_, ?_⟩)
  · have hx := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [localView_translate C hs, hx]
    funext i; cases x i <;> cases y i <;> rfl
  · have := congrArg (fun z => f2Add z t) hh
    simpa [f2Add_assoc, f2Add_self, f2Add_zero_right] using this
  · have hy := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [localView_translate C hs, hy]
    funext i; cases x i <;> cases y i <;> rfl
  · simp [f2Add_assoc, f2Add_self, f2Add_zero_right]

/-- Each local-view fiber has exactly `2^(n-k)` points: `|fiber| · 2^k = 2^n`. -/
theorem fiber_card_mul (C : BConstraint k n) (hs : Function.Injective C.scope)
    (x : Fin k → Bool) :
    (univ.filter fun a => C.localView a = x).card * 2 ^ k = 2 ^ n := by
  have htot : Fintype.card (F2Vec n) =
      ∑ y : Fin k → Bool, (univ.filter fun a => C.localView a = y).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  rw [sum_congr rfl fun y _ => fiber_card_eq C hs y x] at htot
  simp only [sum_const, card_univ, Fintype.card_pi, Fintype.card_bool, prod_const,
    Fintype.card_fin, smul_eq_mul] at htot
  rw [htot, mul_comm]

/-- **Random assignments meet the density threshold exactly:** for an injective scope,
`#{a | C sat} · 2^k = |P| · 2^n`. -/
theorem card_sat_mul_two_pow (P : (Fin k → Bool) → Bool) (C : BConstraint k n)
    (hs : Function.Injective C.scope) :
    (univ.filter fun a => C.sat P a = true).card * 2 ^ k = predCard P * 2 ^ n := by
  have hsplit : (univ.filter fun a => C.sat P a = true).card =
      ∑ x ∈ univ.filter (fun x : Fin k → Bool => P x = true),
        (univ.filter fun a => C.localView a = x).card := by
    rw [card_eq_sum_card_fiberwise (s := univ.filter fun a => C.sat P a = true) (f := C.localView)
      (t := univ.filter fun x : Fin k → Bool => P x = true)
      (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)]
    refine sum_congr rfl fun x hx => ?_
    have hPx : P x = true := (mem_filter.mp hx).2
    rw [filter_filter]
    refine congrArg card (filter_congr fun a _ => ?_)
    simp only [BConstraint.sat]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; exact hPx, h⟩
  rw [hsplit, sum_mul, sum_congr rfl fun x _ => fiber_card_mul C hs x]
  simp [predCard]

/-- Summing satisfied-constraint counts over all assignments:
`Σ_a satCount(a) · 2^k = |P| · m · 2^n` when every scope is injective. -/
theorem sum_satCount_mul (P : (Fin k → Bool) → Bool) (cs : List (BConstraint k n))
    (hs : ∀ C ∈ cs, Function.Injective C.scope) :
    ∑ a : F2Vec n, (cs.countP fun C => C.sat P a) * 2 ^ k = predCard P * cs.length * 2 ^ n := by
  induction cs with
  | nil => simp
  | cons C cs ih =>
    have hC := card_sat_mul_two_pow P C (hs C List.mem_cons_self)
    have ih' := ih fun C' hC' => hs C' (List.mem_cons_of_mem _ hC')
    simp only [List.countP_cons, List.length_cons, add_mul, sum_add_distrib, ih']
    have hite : ∑ a : F2Vec n, (if C.sat P a = true then 1 else 0) * 2 ^ k =
        (univ.filter fun a => C.sat P a = true).card * 2 ^ k := by
      rw [← sum_mul, sum_boole]; simp
    rw [hite, hC]
    ring

/-- **Every instance meets the random threshold:** with injective scopes, some assignment
satisfies at least `|P| · m / 2^k` constraints. -/
theorem exists_assignment_ge_density (P : (Fin k → Bool) → Bool) (I : BInstance k n)
    (hs : ∀ C ∈ I.cons, Function.Injective C.scope) :
    ∃ a : F2Vec n, predCard P * I.cons.length ≤ satCount P I a * 2 ^ k := by
  by_contra hcon
  push Not at hcon
  have hlt : ∑ a : F2Vec n, satCount P I a * 2 ^ k <
      ∑ _a : F2Vec n, predCard P * I.cons.length :=
    sum_lt_sum_of_nonempty univ_nonempty fun a _ => hcon a
  unfold satCount at hlt
  rw [sum_satCount_mul P I.cons hs] at hlt
  simp only [sum_const, card_univ, Fintype.card_pi, Fintype.card_bool, prod_const,
    Fintype.card_fin, smul_eq_mul] at hlt
  rw [mul_comm (2 ^ n)] at hlt
  exact lt_irrefl _ hlt

/-- The random threshold as an optimum bound: `OptAtLeast P I (|P| / 2^k)`. -/
theorem optAtLeast_density (P : (Fin k → Bool) → Bool) (I : BInstance k n)
    (hs : ∀ C ∈ I.cons, Function.Injective C.scope) : OptAtLeast P I (predDensity P) := by
  obtain ⟨a, ha⟩ := exists_assignment_ge_density P I hs
  refine ⟨a, ?_⟩
  unfold predDensity
  have h2 : (0 : ℚ) < 2 ^ k := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h2]
  exact_mod_cast ha

end Random

/-! ## Section 3: Fourier Analysis of Pairwise-Independent Distributions -/

section Fourier

variable {Ω : Type} [Fintype Ω] {k : ℕ}

/-- The `±1` character `χ(b) = (-1)^b`. -/
def chi (b : Bool) : ℤ := if b then -1 else 1

/-- `χ(b) = 1 - 2 [b]`. -/
theorem chi_eq (b : Bool) : chi b = 1 - 2 * bInt b := by
  cases b <;> simp [chi, bInt]

/-- **Vanishing degree-`1` Fourier coefficients:** under a balanced distribution,
`Σ_ω χ(x_i) = 0`. -/
theorem sum_chi_eq_zero_of_balanced {enc : Ω → Fin k → Bool} (hb : IsBalanced enc)
    (i : Fin k) : ∑ ω, chi (enc ω i) = 0 := by
  simp only [chi_eq, sum_sub_distrib, ← mul_sum, bInt, sum_boole, sum_const, card_univ,
    nsmul_eq_mul, mul_one]
  have := hb i true
  simp only [Fintype.card_bool, coordCount] at this
  have : ((univ.filter fun ω => enc ω i = true).card : ℤ) * 2 = Fintype.card Ω := by
    exact_mod_cast this
  linarith

/-- Pointwise decomposition `[a ⊕ b] = [a ∧ ¬b] + [¬a ∧ b]`. -/
theorem bInt_xor (a b : Bool) : bInt (xor a b) = bInt (a && !b) + bInt (!a && b) := by
  cases a <;> cases b <;> rfl

/-- **Vanishing degree-`2` Fourier coefficients:** under a pairwise-independent distribution,
`Σ_ω χ(x_i) χ(x_j) = Σ_ω χ(x_i ⊕ x_j) = 0` for `i ≠ j`. -/
theorem sum_chi_xor_eq_zero_of_pairwiseIndependent {enc : Ω → Fin k → Bool}
    (h : IsPairwiseIndependent enc) {i j : Fin k} (hij : i ≠ j) :
    ∑ ω, chi (xor (enc ω i) (enc ω j)) = 0 := by
  have hx : ∀ ω, chi (xor (enc ω i) (enc ω j)) =
      1 - 2 * (bInt (enc ω i && !enc ω j) + bInt (!enc ω i && enc ω j)) := fun ω => by
    rw [chi_eq, bInt_xor]
  simp only [hx, sum_sub_distrib, ← mul_sum, sum_add_distrib, bInt, sum_boole,
    sum_const, card_univ, nsmul_eq_mul, mul_one]
  have h1 := h i j hij true false
  have h2 := h i j hij false true
  simp only [Fintype.card_bool, pairCount] at h1 h2
  have e1 : (univ.filter fun ω => (enc ω i && !enc ω j) = true) =
      univ.filter fun ω => enc ω i = true ∧ enc ω j = false := by
    ext ω; simp
  have e2 : (univ.filter fun ω => (!enc ω i && enc ω j) = true) =
      univ.filter fun ω => enc ω i = false ∧ enc ω j = true := by
    ext ω; simp
  rw [e1, e2]
  have h1' : ((univ.filter fun ω => enc ω i = true ∧ enc ω j = false).card : ℤ) * 4 =
      Fintype.card Ω := by exact_mod_cast (by simpa using h1)
  have h2' : ((univ.filter fun ω => enc ω i = false ∧ enc ω j = true).card : ℤ) * 4 =
      Fintype.card Ω := by exact_mod_cast (by simpa using h2)
  linarith

/-- A real polynomial of degree at most `2` in the `±1` characters of `𝔽₂^k`. -/
structure Deg2Poly (k : ℕ) where
  -- Constant coefficient.
  c0 : ℤ
  -- Linear coefficients.
  c1 : Fin k → ℤ
  -- Quadratic coefficients (diagonal entries are ignored).
  c2 : Fin k → Fin k → ℤ

/-- Evaluation `c₀ + Σ_i c_i χ(x_i) + Σ_{i ≠ j} c_{ij} χ(x_i) χ(x_j)`. -/
def Deg2Poly.eval (p : Deg2Poly k) (x : Fin k → Bool) : ℤ :=
  p.c0 + ∑ i, p.c1 i * chi (x i) +
    ∑ i, ∑ j, if i = j then 0 else p.c2 i j * chi (xor (x i) (x j))

/-- **Pairwise independence fools degree-`2` tests:** `Σ_ω p(enc ω) = |Ω| · c₀`. -/
theorem deg2_fooled {enc : Ω → Fin k → Bool} (h : IsPairwiseIndependent enc) (hk : 2 ≤ k)
    (p : Deg2Poly k) : ∑ ω, p.eval (enc ω) = Fintype.card Ω * p.c0 := by
  have hb := balanced_of_pairwiseIndependent h hk
  simp only [Deg2Poly.eval, sum_add_distrib]
  rw [sum_comm (f := fun ω i => p.c1 i * chi (enc ω i))]
  simp only [← mul_sum, sum_chi_eq_zero_of_balanced hb, mul_zero, sum_const_zero]
  rw [sum_comm]
  have hq : ∀ i, ∑ ω, ∑ j, (if i = j then 0 else p.c2 i j * chi (xor (enc ω i) (enc ω j))) =
      0 := by
    intro i
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, ← mul_sum, sum_chi_xor_eq_zero_of_pairwiseIndependent h hij,
        mul_zero]
  simp only [hq, sum_const_zero, add_zero, sum_const, card_univ, nsmul_eq_mul]

/-- The uniform distribution on `𝔽₂^k` is pairwise independent (unit columns are nonzero and
distinct). -/
theorem uniform_pairwiseIndependent (k : ℕ) :
    IsPairwiseIndependent (fun y : F2Vec k => y) := by
  have hcode : (fun y : F2Vec k => y) = codeEnc (fun i => f2Unit k i) := by
    funext y i; simp [codeEnc, f2Dot_unit_left]
  rw [hcode]
  refine codeEnc_pairwiseIndependent (fun i h => ?_) (fun i j h => ?_)
  · have := congrFun h i; simp [f2Unit, f2Zero] at this
  · have := congrFun h i; simpa [f2Unit] using this

/-- **Indistinguishability from uniform:** every degree-`≤ 2` test has the same average under a
pairwise-independent distribution as under the uniform distribution on `𝔽₂^k`. -/
theorem deg2_indistinguishable {enc : Ω → Fin k → Bool} (h : IsPairwiseIndependent enc)
    (hk : 2 ≤ k) (p : Deg2Poly k) :
    (∑ ω, p.eval (enc ω)) * 2 ^ k = Fintype.card Ω * ∑ x : F2Vec k, p.eval x := by
  rw [deg2_fooled h hk p, deg2_fooled (uniform_pairwiseIndependent k) hk p]
  simp [Fintype.card_bool]
  ring

/-- **Character orthogonality on `𝔽₂^m`:** `Σ_y χ(⟨u, y⟩) = 0` for every `u ≠ 0`. -/
theorem sum_chi_f2Dot_eq_zero {m : ℕ} {u : F2Vec m} (hu : u ≠ f2Zero m) :
    ∑ y : F2Vec m, chi (f2Dot u y) = 0 := by
  obtain ⟨l, hl⟩ := exists_true_of_ne_zero hu
  let σ : F2Vec m → F2Vec m := fun y => f2Add y (f2Unit m l)
  have hinv : Function.Involutive σ := fun y => by
    simp [σ, f2Add_assoc, f2Add_self, f2Add_zero_right]
  have hflip : ∀ y, chi (f2Dot u (σ y)) = - chi (f2Dot u y) := by
    intro y
    simp only [σ, f2Dot_add_right, f2Dot_unit_right, hl]
    cases f2Dot u y <;> simp [chi]
  have hsum := Equiv.sum_comp hinv.toPerm (fun y => chi (f2Dot u y))
  simp only [Function.Involutive.coe_toPerm] at hsum
  rw [sum_congr rfl fun y _ => hflip y, sum_neg_distrib] at hsum
  linarith

/-- `f2Add u v = 0` forces `u = v`. -/
theorem eq_of_f2Add_eq_zero {m : ℕ} {u v : F2Vec m} (h : f2Add u v = f2Zero m) : u = v := by
  funext i
  have := congrFun h i
  simp only [f2Add, f2Zero] at this
  cases hu : u i <;> cases hv : v i <;> simp_all

/-- Degree-`1` character sums of a binary linear code vanish on nonzero columns. -/
theorem codeEnc_deg1_char_sum {m : ℕ} {c : Fin k → F2Vec m} {i : Fin k}
    (hi : c i ≠ f2Zero m) : ∑ y, chi (codeEnc c y i) = 0 :=
  sum_chi_f2Dot_eq_zero hi

/-- Degree-`2` character sums of a binary linear code vanish on distinct columns, since
`χ(x_i) χ(x_j) = χ(⟨c_i + c_j, y⟩)` with `c_i + c_j ≠ 0`. -/
theorem codeEnc_deg2_char_sum {m : ℕ} {c : Fin k → F2Vec m} {i j : Fin k}
    (hij : c i ≠ c j) : ∑ y, chi (xor (codeEnc c y i) (codeEnc c y j)) = 0 := by
  have : ∀ y, xor (codeEnc c y i) (codeEnc c y j) = f2Dot (f2Add (c i) (c j)) y := by
    intro y; simp [codeEnc, f2Dot_add_left]
  simp only [this]
  exact sum_chi_f2Dot_eq_zero fun h => hij (eq_of_f2Add_eq_zero h)

end Fourier

/-! ## Section 4: Chan's Abelian-Subgroup Dictatorship Test -/

section Dictator

variable {Ω : Type} [Fintype Ω] {k R : ℕ}

/-- Query points of the test: for each long-code coordinate `r`, an independent sample `ω_r`, and
the `i`-th query is the column `(enc ω_r i)_r ∈ 𝔽₂^R`. -/
def testQueries (enc : Ω → Fin k → Bool) (ωs : Fin R → Ω) (i : Fin k) : F2Vec R :=
  fun r => enc (ωs r) i

/-- The test accepts when the answers of the `k` tables satisfy `P`. -/
def testAccepts (P : (Fin k → Bool) → Bool) (f : Fin k → F2Vec R → Bool)
    (enc : Ω → Fin k → Bool) (ωs : Fin R → Ω) : Bool :=
  P fun i => f i (testQueries enc ωs i)

omit [Fintype Ω] in
/-- **Completeness of the dictatorship test:** if all `k` tables are the dictator of the same
coordinate `ℓ`, every sample is accepted. -/
theorem dictator_complete {P : (Fin k → Bool) → Bool} {enc : Ω → Fin k → Bool}
    (hP : SupportedOn enc P) (ℓ : Fin R) (ωs : Fin R → Ω) :
    testAccepts P (fun _ x => x ℓ) enc ωs = true :=
  hP (ωs ℓ)

/-- Dictators pass with probability exactly `1`. -/
theorem dictator_accept_count {P : (Fin k → Bool) → Bool} {enc : Ω → Fin k → Bool}
    (hP : SupportedOn enc P) (ℓ : Fin R) :
    (univ.filter fun ωs : Fin R → Ω => testAccepts P (fun _ x => x ℓ) enc ωs = true).card =
      Fintype.card (Fin R → Ω) := by
  rw [filter_true_of_mem fun ωs _ => dictator_complete hP ℓ ωs, card_univ]

end Dictator

/-! ## Section 5: Gap Reductions, Chan's Statement, and the `2k / 2^k + ε` Instantiation -/

section Hardness

/-- A size-bounded gap reduction from a language `L` to `Max-CSP(P)` with completeness `c` and
soundness `s`; constraints read distinct variables and instances are nonempty. -/
structure GapReduction (L : List Bool → Bool) (k : ℕ) (P : (Fin k → Bool) → Bool) (c s : ℚ) where
  -- Number of variables of the produced instance.
  nvars : List Bool → ℕ
  -- The produced instance.
  inst : (x : List Bool) → BInstance k (nvars x)
  -- Every constraint reads `k` distinct variables.
  scope_inj : ∀ x, ∀ C ∈ (inst x).cons, Function.Injective C.scope
  -- Instances are nonempty.
  nonempty : ∀ x, 0 < (inst x).cons.length
  -- Completeness: yes-instances map to instances of value at least `c`.
  complete : ∀ x, L x = true → OptAtLeast P (inst x) c
  -- Soundness: no-instances map to instances of value at most `s`.
  sound : ∀ x, L x = false → OptAtMost P (inst x) s
  -- Polynomial size bound.
  sizeBound : ∃ C d : ℕ, ∀ x, nvars x + (inst x).cons.length ≤ C * (x.length + 1) ^ d

/-- **Chan's theorem as a hypothesis:** for every `ε > 0` there is a gap reduction from `L` to
`Max-CSP(P)` with completeness `1 - ε` and soundness `|P| / 2^k + ε`. Chan (`J. ACM` 2016) proves
this for `L = SAT`, every `k ≥ 3`, and every `P` containing a balanced pairwise-independent
subgroup, using the Moshkovitz–Raz `PCP` and no Unique Games assumption. -/
def Chan16Statement (L : List Bool → Bool) (k : ℕ) (P : (Fin k → Bool) → Bool) : Prop :=
  ∀ ε : ℚ, 0 < ε → Nonempty (GapReduction L k P (1 - ε) (predDensity P + ε))

/-- Weakening a gap reduction: lower completeness and higher soundness remain valid. -/
def GapReduction.weaken {L : List Bool → Bool} {k : ℕ} {P : (Fin k → Bool) → Bool}
    {c s c' s' : ℚ} (red : GapReduction L k P c s) (hc : c' ≤ c) (hs : s ≤ s') :
    GapReduction L k P c' s' where
  nvars := red.nvars
  inst := red.inst
  scope_inj := red.scope_inj
  nonempty := red.nonempty
  complete x hx := by
    obtain ⟨a, ha⟩ := red.complete x hx
    exact ⟨a, le_trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) ha⟩
  sound x hx a := le_trans (red.sound x hx a) (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
  sizeBound := red.sizeBound

/-- **Optimality of the soundness threshold:** any gap reduction with a no-instance has
`s ≥ |P| / 2^k`, because random assignments always reach the density threshold. -/
theorem gap_soundness_ge_density {L : List Bool → Bool} {k : ℕ} {P : (Fin k → Bool) → Bool}
    {c s : ℚ} (red : GapReduction L k P c s) {x : List Bool} (hx : L x = false) :
    predDensity P ≤ s := by
  obtain ⟨a, ha⟩ := optAtLeast_density P (red.inst x) (red.scope_inj x)
  have hs := red.sound x hx a
  have hlen : (0 : ℚ) < (red.inst x).cons.length := by exact_mod_cast red.nonempty x
  exact le_of_mul_le_mul_right (le_trans ha hs) hlen

/-- The Hadamard predicate has `|P| = |H_k| ≤ 2k`. -/
theorem predCard_hadamardPred_le (k : ℕ) (hk : 1 ≤ k) : predCard (hadamardPred k) ≤ 2 * k := by
  have : (univ.filter fun x : Fin k → Bool => hadamardPred k x = true) = hadamardSupport k := by
    ext x; simp [hadamardPred]
  rw [predCard, this]
  exact hadamardSupport_card_le_two_mul k hk

/-- The Hadamard density is at most `2k / 2^k`. -/
theorem predDensity_hadamardPred_le (k : ℕ) (hk : 1 ≤ k) :
    predDensity (hadamardPred k) ≤ (2 * k : ℚ) / 2 ^ k := by
  unfold predDensity
  have h2 : (0 : ℚ) < 2 ^ k := by positivity
  rw [div_le_div_iff_of_pos_right h2]
  exact_mod_cast predCard_hadamardPred_le k hk

/-- **Chan '16, `Max-k-CSP_2` form:** Chan's statement for the Hadamard predicate yields, for every
`ε > 0`, a gap reduction with completeness `1 - ε` and soundness `2k / 2^k + ε`. -/
theorem chan16_hadamard_two_k {L : List Bool → Bool} (k : ℕ) (hk : 3 ≤ k)
    (hChan : Chan16Statement L k (hadamardPred k)) (ε : ℚ) (hε : 0 < ε) :
    Nonempty (GapReduction L k (hadamardPred k) (1 - ε) ((2 * k : ℚ) / 2 ^ k + ε)) := by
  obtain ⟨red⟩ := hChan ε hε
  exact ⟨red.weaken le_rfl (by linarith [predDensity_hadamardPred_le k (by omega)])⟩

end Hardness

/-! ## Section 6: The Mandatory `c = 1` Sharpness Guard -/

section ExactLinear

variable {k n : ℕ}

/-- A pure linear (affine) predicate given by parity checks `⟨r, x⟩ = β`. -/
def linPred (rows : List (LinLit k)) (x : Fin k → Bool) : Bool :=
  rows.all fun r => r.eval x

/-- Lift of a parity check along a scope: `Σ_i r_i e_{s_i} ∈ 𝔽₂^n`. -/
def liftVec (s : Fin k → Fin n) (r : F2Vec k) : F2Vec n :=
  (List.finRange k).foldr (fun i acc => if r i then f2Add (f2Unit n (s i)) acc else acc)
    (f2Zero n)

/-- Generic fold identity behind `f2Dot_liftVec`. -/
theorem f2Dot_liftVec_aux (s : Fin k → Fin n) (r : F2Vec k) (a : F2Vec n) (l : List (Fin k)) :
    f2Dot (l.foldr (fun i acc => if r i then f2Add (f2Unit n (s i)) acc else acc) (f2Zero n)) a =
      l.foldr (fun i acc => xor (r i && a (s i)) acc) false := by
  induction l with
  | nil => exact f2Dot_zero_left a
  | cons i l ih =>
    simp only [List.foldr_cons]
    cases hr : r i
    · simpa using ih
    · simp only [↓reduceIte, f2Dot_add_left, f2Dot_unit_left, ih, Bool.true_and]

/-- **Lifting identity:** `⟨liftVec s r, a⟩ = ⟨r, a ∘ s⟩`. -/
theorem f2Dot_liftVec (s : Fin k → Fin n) (r : F2Vec k) (a : F2Vec n) :
    f2Dot (liftVec s r) a = f2Dot r (fun i => a (s i)) :=
  f2Dot_liftVec_aux s r a (List.finRange k)

/-- The global linear equation induced by the parity check `r` on constraint `C`. -/
def rowLit (C : BConstraint k n) (r : LinLit k) : LinLit n :=
  ⟨liftVec C.scope r.vec, xor r.rhs (f2Dot r.vec C.shift)⟩

/-- The induced equation holds iff the parity check holds on the local view. -/
theorem rowLit_eval (C : BConstraint k n) (r : LinLit k) (a : F2Vec n) :
    (rowLit C r).eval a = r.eval (C.localView a) := by
  have hlv : C.localView a = f2Add (fun i => a (C.scope i)) C.shift := rfl
  simp only [rowLit, LinLit.eval, f2Dot_liftVec, hlv, f2Dot_add_right]
  cases f2Dot r.vec (fun i => a (C.scope i)) <;> cases f2Dot r.vec C.shift <;> cases r.rhs <;> rfl

/-- The `𝔽₂` linear system of a linear-predicate instance. -/
def linSystem (rows : List (LinLit k)) (I : BInstance k n) : List (LinLit n) :=
  I.cons.flatMap fun C => rows.map (rowLit C)

/-- The linear system has exactly the satisfying assignments of the instance. -/
theorem linSystem_sat_iff (rows : List (LinLit k)) (I : BInstance k n) (a : F2Vec n) :
    (∀ e ∈ linSystem rows I, e.eval a = true) ↔
      ∀ C ∈ I.cons, C.sat (linPred rows) a = true := by
  simp only [linSystem, List.mem_flatMap, List.mem_map, BConstraint.sat, linPred,
    List.all_eq_true]
  constructor
  · intro h C hC r hr
    rw [← rowLit_eval]
    exact h _ ⟨C, hC, r, hr, rfl⟩
  · rintro h e ⟨C, hC, r, hr, rfl⟩
    rw [rowLit_eval]
    exact h C hC r hr

/-- Gaussian-elimination decision procedure for exact satisfiability. -/
def exactSatDecide (rows : List (LinLit k)) (I : BInstance k n) : Bool :=
  (rrefBuild (List.finRange n) (linSystem rows I)).isSome

/-- **Exact satisfiability of linear-predicate instances is decided by `rrefBuild`.** -/
theorem exactSatDecide_iff (rows : List (LinLit k)) (I : BInstance k n) :
    exactSatDecide rows I = true ↔ ∃ a : F2Vec n, ∀ C ∈ I.cons, C.sat (linPred rows) a = true := by
  have hspec := rrefBuild_spec [] (List.finRange n) (fun i => by simp) (linSystem rows I)
  simp only [List.nil_append] at hspec
  unfold exactSatDecide
  cases hB : rrefBuild (List.finRange n) (linSystem rows I) with
  | none =>
    rw [hB] at hspec
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    intro a ha
    exact hspec a ((linSystem_sat_iff rows I a).mpr ha)
  | some B =>
    rw [hB] at hspec
    simp only [Option.isSome_some, true_iff]
    refine ⟨rrefSolve B (f2Zero n), (linSystem_sat_iff rows I _).mp ?_⟩
    exact (hspec.2.1 _).mp (rrefSolve_sat hspec.1 _)

/-- The RREF basis has at most `n` rows (pivots are distinct), bounding the elimination work by
`O(|equations| · n²)` bit operations. -/
theorem rrefBuild_length_le (rows : List (LinLit k)) (I : BInstance k n)
    {B : List (Fin n × LinLit n)} (hB : rrefBuild (List.finRange n) (linSystem rows I) = some B) :
    B.length ≤ n := by
  have hspec := rrefBuild_spec [] (List.finRange n) (fun i => by simp) (linSystem rows I)
  simp only [List.nil_append] at hspec
  rw [hB] at hspec
  have hnd := hspec.1.1
  have := hnd.length_le_card
  simpa using this

/-- **`c = 1` collapse for linear predicates:** a gap reduction to `Max-CSP(P)` with `P = H`
linear, completeness exactly `1`, and soundness `s < 1` makes its source language decidable by
Gaussian elimination on the produced instance. Hence Chan's theorem needs imperfect completeness
`1 - ε` for subgroup predicates (unless every such `L` is in polynomial time). -/
theorem c1_collapse {L : List Bool → Bool} {rows : List (LinLit k)} {s : ℚ}
    (red : GapReduction L k (linPred rows) 1 s) (hs : s < 1) (x : List Bool) :
    L x = exactSatDecide rows (red.inst x) := by
  have hlen : (0 : ℚ) < (red.inst x).cons.length := by exact_mod_cast red.nonempty x
  cases hx : L x
  · symm
    rw [Bool.eq_false_iff]
    intro hsat
    obtain ⟨a, ha⟩ := (exactSatDecide_iff rows (red.inst x)).mp hsat
    have hall : satCount (linPred rows) (red.inst x) a = (red.inst x).cons.length := by
      unfold satCount
      rw [List.countP_eq_length]
      exact ha
    have := red.sound x hx a
    rw [hall] at this
    nlinarith
  · symm
    rw [exactSatDecide_iff]
    obtain ⟨a, ha⟩ := red.complete x hx
    refine ⟨a, ?_⟩
    have hle : satCount (linPred rows) (red.inst x) a ≤ (red.inst x).cons.length :=
      List.countP_le_length
    have hge : (red.inst x).cons.length ≤ satCount (linPred rows) (red.inst x) a := by
      have : ((red.inst x).cons.length : ℚ) ≤ satCount (linPred rows) (red.inst x) a := by
        simpa using ha
      exact_mod_cast this
    have heq : satCount (linPred rows) (red.inst x) a = (red.inst x).cons.length :=
      le_antisymm hle hge
    exact List.countP_eq_length.mp heq

/-- The even-weight code `{x ∈ 𝔽₂^3 | x₀ ⊕ x₁ ⊕ x₂ = 0}` (the `k = 3` Hadamard code) as a linear
predicate. -/
def evenParity3 : List (LinLit 3) := [⟨fun _ => true, false⟩]

/-- A two-constraint unsatisfiable `3-XOR` instance on one scope with opposite parities. -/
def contradictory3 : BInstance 3 3 :=
  ⟨[⟨id, fun _ => false⟩, ⟨id, fun i => decide (i = 0)⟩]⟩

/-- Gaussian elimination certifies that `contradictory3` is unsatisfiable. -/
theorem contradictory3_unsat_decide : exactSatDecide evenParity3 contradictory3 = false := by
  decide

end ExactLinear

/-! ## Section 7: Projection Label Cover versus Unique Games -/

section LabelCover

/-- A projection constraint of a Label Cover instance from labels `Fin R` to labels `Fin Q`. -/
structure ProjectionConstraint (R Q : ℕ) where
  -- The projection map.
  proj : Fin R → Fin Q

/-- Unique Games constraints are the bijective projection constraints. -/
def ProjectionConstraint.IsUnique {R Q : ℕ} (π : ProjectionConstraint R Q) : Prop :=
  Function.Bijective π.proj

/-- **Moshkovitz–Raz projections are many-to-one:** the `2`-to-`1` projection `Fin 4 → Fin 2`
of the kind produced by parallel-repetition-free Label Cover is not a Unique Games constraint, so
Chan's composition consumes a strictly more general input than Unique Games. -/
theorem projection_not_unique_decide :
    ¬ (ProjectionConstraint.mk (fun r : Fin 4 => (⟨r.1 % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2))).IsUnique := by
  intro h
  have := h.1 (a₁ := 0) (a₂ := 2) rfl
  exact absurd this (by decide)

end LabelCover

end PNP.Chan16UnconditionalApproxResistanceCore
