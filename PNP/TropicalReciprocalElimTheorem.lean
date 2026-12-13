/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ReciprocalLaurentElimCore
import PNP.MonotoneKWAndRazborovBarrier
import PNP.JerrumSnirMonotoneSeparations
import PNP.TropicalSemiringNonSubtractionCore
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tropical Reciprocal Elimination, Duality, Counterexamples, & Lower Bounds (`TR20-178`)

This module formalizes the tropical circuit theorems of Stasys Jukna, Hannes Seiwert, and Igor
Sergeev, *Reciprocal Inputs in Arithmetic and Tropical Circuits* (*ECCC* `TR20-178`,
`https://eccc.weizmann.ac.il/report/2020/178/` , Keldysh preprint DOI `10.20948/mvk-2022-61`):

1. **Minimization Theorem 2 (`trop_min_theorem2`, `Section 1`):**
   - Models `(min, +, -x_i)` circuits `TropMinRecipCirc N` and `(min, +)` circuits
     `TropMinCirc N` over `TropMinRat` with nonnegative finite rational constants on `ℚ_{\ge 0}^N`.
   - Proves via the direct coordinate witness `x_i := 1 + c_b, x_{j≠i} := 0` that any
     non-Laurent `(min, +)` polynomial computed by a `(min, +, -x_i)` circuit of size `s` is
     computed on `ℚ_{\ge 0}^N` by a reciprocal-free `(min, +)` circuit of size `≤ 85 * N * s^2`
     (`1 ≤ N`, or `≤ 85 * N * s^2 + 12 * s` in general).

2. **Maximization Higher Envelope, Lemma 4, Theorem 3, & Dual Corollaries `2–3` (`Section 2`):**
   - Defines `maxDeg` and the higher envelope `higherEnvelope Q` (`⌈Q⌉`) of maximal-degree terms.
   - Proves **Lemma 4** (`lemma4_higherEnvelope`, Claims `1–3`): for homogeneous `P` of degree `m`,
     `⌈Q⌉` is non-Laurent, homogeneous of degree `m`, and equivalent to `P` on `ℚ_{\ge 0}^N`.
   - Proves **Theorem 3** (`trop_max_homog_theorem3`) by syntactic edge deletion at `max` gates
     (size `≤ s`) + `lemma3_nonLaurent_elim` (`≤ 85 * N * s^2` for `1 ≤ N`).
   - Proves **Corollaries 2 and 3** (`trop_corollary2_dual_max_to_min`,
     `trop_corollary3_dual_min_to_max`) on Boolean-cube duals `P^*` (`O(N s^2 + N^3)`).

3. **Tropical Proposition 1 & Non-Homogeneous Fig. 2 Counterexamples (`Section 3`):**
   - Proves **Proposition 1** (`trop_prop1_maxRecip_to_sub`, `trop_prop1_sub_to_maxRecip`): total
     linear-factor equivalence `(min, +, -) ≈ (min, +, max, -x_i)` over `ℚ^N` with arbitrary
     rational constants.
   - Formalizes **Fig. 2** (`fig2_maxRecip_vs_maxPlus_witness`): exact `6`-gate
     `(max, +, -x_i)` vs. `7`-gate `(max, +)` circuit equivalent on `ℚ_{\ge 0}^3` with negative
     exponent `-1` on `z`, breaking at `(0, 0, -3)`, plus `max(2x, x - y, 2y) = max(2x, 2y)` on
     `ℚ_{\ge 0}^2` breaking at `(0, -1)`.

4. **Proposition 2, Unconditional Clique / Permanent / BMM Lower Bounds (`Section 4`):**
   - Proves **Proposition 2** (`tropMinMax_to_monotoneBool_dual`): size-preserving projection of
     `(min, +, max)` circuits to monotone Boolean `(∧, ∨)` circuits, yielding `2^t ≤ C.size`
     (`2^{\Omega(n^{1/8})}`) for `(t^2+1)`-Clique via `razborov_alon_boppana_clique_lower_bound`.
   - Proves `2^((n+2)/3) ≤ 170 * n^3 * Φ.size^2` for `tropPerm` in `(min, +, -x_i)` via
     `perm_rect_card_le` and bridges `finTrop_rect_exact_lb`, `trop_square_cubic_lb`, and
     `tropical_vs_ring_subtraction_contrast`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.TropicalReciprocalElimTheorem

open scoped BigOperators
open PNP.ReciprocalLaurentElimCore
open PNP.MonotoneAlgebraicCore (Monomial MonoAlgWire MonoAlgGate MonotoneAlgCirc
  evalMonotone formalPolyMonoGates monomialSupport IsBalancedRect minkowskiSum
  monotone_size_lower_bound_of_rect_cap homogSlice homogSlice_eq_self_of_homog)
open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation (MonoWire MonoGate MonotoneCircuit evalMonoGates)
open PNP.MonotoneKWAndRazborovBarrier (edgeVar hasClique ComputesClique
  razborov_alon_boppana_clique_lower_bound)
open PNP.JerrumSnirMonotoneSeparations (matIdx matRow matCol permMonomial permMonomial_degree
  permMonomial_exp_matIdx permSupport mem_permSupport card_permSupport perm_rect_card_le)
open PNP.TropicalSemiring

/-! ## Section 1: Tropical Affine Evaluation & Minimization Theorem 2 -/

/-- Reciprocal `(min, +, -x_i)` circuit abbreviation over `TropMinRat`. -/
abbrev TropMinRecipCirc (N : Nat) := RecipCirc TropMinRat N

/-- Reciprocal-free `(min, +)` circuit abbreviation over `TropMinRat`. -/
abbrev TropMinCirc (N : Nat) := PlusMulCirc TropMinRat N

/-- Reciprocal `(max, +, -x_i)` circuit abbreviation over `TropMaxRat`. -/
abbrev TropMaxRecipCirc (N : Nat) := RecipCirc TropMaxRat N

/-- Reciprocal-free `(max, +)` circuit abbreviation over `TropMaxRat`. -/
abbrev TropMaxCirc (N : Nat) := PlusMulCirc TropMaxRat N

/-- Embed `x : Fin N → ℚ` into `Fin N → TropMinRat`. -/
def tropMinVec {N : Nat} (x : Fin N → ℚ) : Fin N → TropMinRat :=
  fun i => .fin (x i)

/-- Embed negated `-x : Fin N → ℚ` (reciprocal `-x_i`) into `Fin N → TropMinRat`. -/
def tropMinNegVec {N : Nat} (x : Fin N → ℚ) : Fin N → TropMinRat :=
  fun i => .fin (-x i)

/-- Embed `x : Fin N → ℚ` into `Fin N → TropMaxRat`. -/
def tropMaxVec {N : Nat} (x : Fin N → ℚ) : Fin N → TropMaxRat :=
  fun i => .fin (x i)

/-- Embed negated `-x : Fin N → ℚ` (reciprocal `-x_i`) into `Fin N → TropMaxRat`. -/
def tropMaxNegVec {N : Nat} (x : Fin N → ℚ) : Fin N → TropMaxRat :=
  fun i => .fin (-x i)

/-- Tropical multiplicative-inverse law `x_i + (-x_i) = 0` in `TropMinRat`. -/
theorem tropMinVec_mul_neg {N : Nat} (x : Fin N → ℚ) :
    ∀ i : Fin N, tropMinVec x i * tropMinNegVec x i = 1 := fun i =>
  congrArg TropMinRat.fin (add_neg_cancel (x i))

/-- Tropical multiplicative-inverse law `x_i + (-x_i) = 0` in `TropMaxRat`. -/
theorem tropMaxVec_mul_neg {N : Nat} (x : Fin N → ℚ) :
    ∀ i : Fin N, tropMaxVec x i * tropMaxNegVec x i = 1 := fun i =>
  congrArg TropMaxRat.fin (add_neg_cancel (x i))

/-- Standard rational inner product `⟨a, x⟩ = ∑ i, a_i * x_i` for a `LaurentMonom N`. -/
def innerProd {N : Nat} (a : LaurentMonom N) (x : Fin N → ℚ) : ℚ :=
  ∑ i : Fin N, (a.exp i : ℚ) * x i

/-- Linearity of `innerProd` under scalar multiplication of `x`. -/
theorem innerProd_smul {N : Nat} (a : LaurentMonom N) (r : ℚ) (x : Fin N → ℚ) :
    innerProd a (fun i => r * x i) = r * innerProd a x := by
  unfold innerProd
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Rational inner product at `x + 1` adds `a.totalDeg`. -/
theorem innerProd_add_one {N : Nat} (a : LaurentMonom N) (x : Fin N → ℚ) :
    innerProd a (fun i => x i + 1) = innerProd a x + (a.totalDeg : ℚ) := by
  unfold innerProd LaurentMonom.totalDeg
  push_cast
  simp_rw [mul_add, mul_one, Finset.sum_add_distrib]

/-- Repeated tropical multiplication `(TropMinRat.fin q) ^ k = .fin (k * q)`. -/
theorem tropMin_pow_fin (q : ℚ) (k : Nat) :
    (TropMinRat.fin q) ^ k = TropMinRat.fin ((k : ℚ) * q) := by
  induction k with
  | zero => simp [show (1 : TropMinRat) = .fin 0 from rfl]
  | succ k ih =>
      rw [pow_succ, ih]
      change TropMinRat.mul (.fin ((k : ℚ) * q)) (.fin q) = .fin (((k + 1 : Nat) : ℚ) * q)
      dsimp [TropMinRat.mul]; congr 1; push_cast; ring

/-- Repeated tropical multiplication `(TropMaxRat.fin q) ^ k = .fin (k * q)`. -/
theorem tropMax_pow_fin (q : ℚ) (k : Nat) : (TropMaxRat.fin q) ^ k = TropMaxRat.fin ((k : ℚ) * q) := by
  induction k with
  | zero => simp [show (1 : TropMaxRat) = .fin 0 from rfl]
  | succ k ih =>
      rw [pow_succ, ih]; change TropMaxRat.mul (.fin ((k : ℚ) * q)) (.fin q) = .fin (((k + 1 : Nat) : ℚ) * q)
      dsimp [TropMaxRat.mul]; congr 1; push_cast; ring
/-- Finite product of `TropMinRat.fin` values adds the rational values. -/
theorem tropMin_finset_prod_fin {α : Type*} (s : Finset α) (f : α → ℚ) :
    (∏ i ∈ s, TropMinRat.fin (f i)) = TropMinRat.fin (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rfl | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]; rfl
/-- Finite product of `TropMaxRat.fin` values adds the rational values. -/
theorem tropMax_finset_prod_fin {α : Type*} (s : Finset α) (f : α → ℚ) :
    (∏ i ∈ s, TropMaxRat.fin (f i)) = TropMaxRat.fin (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rfl | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]; rfl
/-- Evaluating a Laurent monomial in `TropMinRat` yields `.fin (innerProd m x)`. -/
theorem evalLaurentMonom_tropMin {N : Nat} (x : Fin N → ℚ) (m : LaurentMonom N) :
    LaurentPoly.evalLaurentMonom (tropMinVec x) (tropMinNegVec x) m = TropMinRat.fin (innerProd m x) := by
  unfold LaurentPoly.evalLaurentMonom innerProd
  calc (∏ i : Fin N, if 0 ≤ m.exp i then (tropMinVec x i) ^ (m.exp i).toNat
        else (tropMinNegVec x i) ^ (-m.exp i).toNat)
    _ = ∏ i : Fin N, TropMinRat.fin ((m.exp i : ℚ) * x i) := Finset.prod_congr rfl fun i _ => by
        split_ifs with h
        · rw [tropMinVec, tropMin_pow_fin]; congr 1; exact congrArg (· * x i) (by exact_mod_cast Int.toNat_of_nonneg h)
        · rw [tropMinNegVec, tropMin_pow_fin]; congr 1
          have hq : ((-m.exp i).toNat : ℚ) = -(m.exp i : ℚ) := by
            have := Int.toNat_of_nonneg (by omega : 0 ≤ -m.exp i); exact_mod_cast this
          rw [hq]; ring
    _ = TropMinRat.fin (∑ i : Fin N, (m.exp i : ℚ) * x i) := tropMin_finset_prod_fin Finset.univ _
/-- Evaluating a Laurent monomial in `TropMaxRat` yields `.fin (innerProd m x)`. -/
theorem evalLaurentMonom_tropMax {N : Nat} (x : Fin N → ℚ) (m : LaurentMonom N) :
    LaurentPoly.evalLaurentMonom (tropMaxVec x) (tropMaxNegVec x) m = TropMaxRat.fin (innerProd m x) := by
  unfold LaurentPoly.evalLaurentMonom innerProd
  calc (∏ i : Fin N, if 0 ≤ m.exp i then (tropMaxVec x i) ^ (m.exp i).toNat
        else (tropMaxNegVec x i) ^ (-m.exp i).toNat)
    _ = ∏ i : Fin N, TropMaxRat.fin ((m.exp i : ℚ) * x i) := Finset.prod_congr rfl fun i _ => by
        split_ifs with h
        · rw [tropMaxVec, tropMax_pow_fin]; congr 1; exact congrArg (· * x i) (by exact_mod_cast Int.toNat_of_nonneg h)
        · rw [tropMaxNegVec, tropMax_pow_fin]; congr 1
          have hq : ((-m.exp i).toNat : ℚ) = -(m.exp i : ℚ) := by
            have := Int.toNat_of_nonneg (by omega : 0 ≤ -m.exp i); exact_mod_cast this
          rw [hq]; ring
    _ = TropMaxRat.fin (∑ i : Fin N, (m.exp i : ℚ) * x i) := tropMax_finset_prod_fin Finset.univ _
/-- Evaluating a non-negative monomial in `TropMinRat` yields `.fin (innerProd m x)`. -/
theorem evalNonNegMonom_tropMin {N : Nat} (x : Fin N → ℚ) {m : LaurentMonom N} (hm : LaurentMonom.IsNonNegMonom m) :
    LaurentPoly.evalNonNegMonom (tropMinVec x) m = TropMinRat.fin (innerProd m x) := by
  rw [LaurentPoly.evalNonNegMonom_eq_evalLaurentMonom (tropMinVec x) (tropMinNegVec x) hm]
  exact evalLaurentMonom_tropMin x m
/-- Evaluating a non-negative monomial in `TropMaxRat` yields `.fin (innerProd m x)`. -/
theorem evalNonNegMonom_tropMax {N : Nat} (x : Fin N → ℚ) {m : LaurentMonom N} (hm : LaurentMonom.IsNonNegMonom m) :
    LaurentPoly.evalNonNegMonom (tropMaxVec x) m = TropMaxRat.fin (innerProd m x) := by
  rw [LaurentPoly.evalNonNegMonom_eq_evalLaurentMonom (tropMaxVec x) (tropMaxNegVec x) hm]
  exact evalLaurentMonom_tropMax x m

/-- Standard rational order extended to `TropMinRat` (`top = +∞`). -/
def tropMinLe : TropMinRat → TropMinRat → Prop
  | _, .top => True
  | .top, .fin _ => False
  | .fin u, .fin v => u ≤ v

/-- Reflexivity of `tropMinLe`. -/
theorem tropMinLe_refl (a : TropMinRat) : tropMinLe a a := by cases a <;> simp [tropMinLe]
/-- Transitivity of `tropMinLe`. -/
theorem tropMinLe_trans {a b c : TropMinRat} (hab : tropMinLe a b) (hbc : tropMinLe b c) : tropMinLe a c := by
  cases a <;> cases b <;> cases c <;> simp [tropMinLe] at hab hbc ⊢; linarith
/-- Antisymmetry of `tropMinLe`. -/
theorem tropMinLe_antisymm {a b : TropMinRat} (hab : tropMinLe a b) (hba : tropMinLe b a) : a = b := by
  cases a <;> cases b <;> simp [tropMinLe] at hab hba ⊢; linarith
/-- Left-projection `min a b ≤ a` in `TropMinRat`. -/
theorem tropMinLe_add_left : ∀ a b : TropMinRat, tropMinLe (a + b) a
  | .top, .top => trivial | .top, .fin _ => trivial | .fin x, .top => le_refl x | .fin x, .fin y => min_le_left x y
/-- Right-projection `min a b ≤ b` in `TropMinRat`. -/
theorem tropMinLe_add_right : ∀ a b : TropMinRat, tropMinLe (a + b) b
  | .top, .top => trivial | .top, .fin y => le_refl y | .fin _, .top => trivial | .fin x, .fin y => min_le_right x y
/-- Lower bound preserved under `min` in `TropMinRat`. -/
theorem tropMinLe_add : ∀ {c a b : TropMinRat}, tropMinLe c a → tropMinLe c b → tropMinLe c (a + b)
  | .top, .top, .top, _, _ => trivial | .top, .top, .fin _, _, hcb => False.elim hcb
  | .top, .fin _, _, hca, _ => False.elim hca | .fin _, .top, .top, _, _ => trivial
  | .fin _, .top, .fin _, _, hcb => hcb | .fin _, .fin _, .top, hca, _ => hca
  | .fin _, .fin _, .fin _, hca, hcb => le_min hca hcb
/-- Every summand upper-bounds a tropical `min` finite sum. -/
theorem tropMin_sum_le_of_mem {α : Type*} [DecidableEq α] (s : Finset α) (f : α → TropMinRat) {x : α} (hx : x ∈ s) :
    tropMinLe (∑ y ∈ s, f y) (f x) := by
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.notMem_empty _ hx)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]; rcases Finset.mem_insert.mp hx with rfl | hxs
      exacts [tropMinLe_add_left _ _, tropMinLe_trans (tropMinLe_add_right _ _) (ih hxs)]
/-- Lower bound for a tropical `min` finite sum holds when it holds for every summand. -/
theorem tropMin_le_sum_of_forall {α : Type*} [DecidableEq α] (s : Finset α) (f : α → TropMinRat)
    (c : TropMinRat) (h : ∀ y ∈ s, tropMinLe c (f y)) : tropMinLe c (∑ y ∈ s, f y) := by
  induction s using Finset.induction with
  | empty => cases c <;> simp [tropMinLe]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact tropMinLe_add (h a (Finset.mem_insert_self a s)) (ih fun y hy => h y (Finset.mem_insert_of_mem hy))
/-- Any nonempty finite sum in `TropMinRat` attains its value at some summand. -/
theorem tropMin_sum_eq_mem_of_nonempty {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty)
    (f : α → TropMinRat) : ∃ x ∈ s, (∑ y ∈ s, f y) = f x := by
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]; by_cases hse : s.Nonempty
      · obtain ⟨x, hx, hfx⟩ := ih hse; rw [hfx]
        cases ha' : f a with
        | top => exact ⟨x, Finset.mem_insert_of_mem hx, _root_.zero_add _⟩
        | fin qa => cases hx' : f x with
          | top => exact ⟨a, Finset.mem_insert_self _ _, by rw [ha']; rfl⟩
          | fin qx =>
              rcases min_choice qa qx with h | h
              · exact ⟨a, Finset.mem_insert_self _ _, by change TropMinRat.fin (min qa qx) = f a; rw [h, ha']⟩
              · exact ⟨x, Finset.mem_insert_of_mem hx, by change TropMinRat.fin (min qa qx) = f x; rw [h, hx']⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hse]; exact ⟨a, Finset.mem_insert_self _ _, by simp⟩

/-- `TropMinRat.IsNonneg` is closed under `TropMinRat` addition (`min`). -/
theorem tropMinRat_isNonneg_add : ∀ {a b : TropMinRat}, a.IsNonneg → b.IsNonneg → (a + b).IsNonneg
  | .top, _, _, hb => hb
  | .fin _, .top, ha, _ => ha
  | .fin _, .fin _, ha, hb => le_min ha hb

/-- `TropMinRat.IsNonneg` is closed under `TropMinRat` multiplication (`+`). -/
theorem tropMinRat_isNonneg_mul : ∀ {a b : TropMinRat}, a.IsNonneg → b.IsNonneg → (a * b).IsNonneg
  | .top, _, _, _ => trivial
  | .fin _, .top, _, _ => trivial
  | .fin _, .fin _, ha, hb => _root_.add_nonneg ha hb

/-- Generic invariant: any `RecipCirc S N` whose constants satisfy `P` (closed under `0, 1, +, *`)
produces a formal polynomial whose every support monomial has `P`-coefficient. -/
theorem formalPoly_constsSat_recip {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] (P : S → Prop) (hP0 : P 0) (hP1 : P 1)
    (hPadd : ∀ a b, P a → P b → P (a + b)) (hPmul : ∀ a b, P a → P b → P (a * b)) :
    ∀ {N : Nat} (Φ : RecipCirc S N), Φ.ConstsSatisfy P →
      ∀ m ∈ Φ.formalPoly.supp, P (Φ.formalPoly.coeff m) := by
  have hsum : ∀ {α : Type} [DecidableEq α] (s : Finset α) (f : α → S),
      (∀ x ∈ s, P (f x)) → P (∑ x ∈ s, f x) := fun s f hf => by
    induction s using Finset.induction with
    | empty => simpa using hP0
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact hPadd _ _ (hf a (Finset.mem_insert_self _ _)) (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
  intro N Φ hC
  have hwire : ∀ (acc : List (LaurentPoly S N)), (∀ Q ∈ acc, ∀ m ∈ Q.supp, P (Q.coeff m)) →
      ∀ (w : RecipWire S N), w.ConstsSatisfy P →
        ∀ m ∈ (w.formalPoly acc).supp, P ((w.formalPoly acc).coeff m) := fun acc hacc w hw m hm => by
    cases w with
    | const c =>
        rw [RecipWire.formalPoly, LaurentPoly.mem_supp_const] at hm
        dsimp [RecipWire.ConstsSatisfy] at hw
        simp only [RecipWire.formalPoly, LaurentPoly.const, hm.2, ↓reduceIte]; exact hw
    | var _ => rw [RecipWire.formalPoly, LaurentPoly.var, LaurentPoly.coeff_monom]; split_ifs <;> assumption
    | recipVar _ =>
        rw [RecipWire.formalPoly, LaurentPoly.recipVarPoly, LaurentPoly.coeff_monom]; split_ifs <;> assumption
    | gate idx => induction acc generalizing idx with
      | nil => simp [RecipWire.formalPoly, List.getD, LaurentPoly.zero] at hm
      | cons Q _ ih => cases idx with
        | zero => exact hacc Q List.mem_cons_self m hm
        | succ k => exact ih (fun R hR => hacc R (List.mem_cons_of_mem Q hR)) k trivial hm
  have hgates : ∀ (gs : List (RecipGate S N)) (acc : List (LaurentPoly S N)),
      (∀ g ∈ gs, g.ConstsSatisfy P) → (∀ Q ∈ acc, ∀ m ∈ Q.supp, P (Q.coeff m)) →
      ∀ Q ∈ formalPolyRecipGates gs acc, ∀ m ∈ Q.supp, P (Q.coeff m) := by
    intro gs; induction gs with
    | nil => intro _ _ hacc; exact hacc
    | cons g gs ih =>
        intro acc hgs hacc; have hgs0 := hgs g List.mem_cons_self
        have hnz : ∀ (A : LaurentPoly S N), (∀ m ∈ A.supp, P (A.coeff m)) → ∀ m, P (A.coeff m) := fun A hA m =>
          if hm : m ∈ A.supp then hA m hm else by rw [not_not.mp (mt (A.mem_supp_iff m).mpr hm)]; exact hP0
        have hg : ∀ m ∈ (g.formalPoly acc).supp, P ((g.formalPoly acc).coeff m) := by
          cases g with
          | add l r =>
              exact fun m _ => hPadd _ _ (hnz _ (hwire acc hacc l hgs0.1) m) (hnz _ (hwire acc hacc r hgs0.2) m)
          | mul l r =>
              intro m _
              change P (∑ p ∈ (l.formalPoly acc).supp, ∑ q ∈ (r.formalPoly acc).supp,
                if p + q = m then (l.formalPoly acc).coeff p * (r.formalPoly acc).coeff q else 0)
              exact hsum _ _ fun p hp => hsum _ _ fun q hq => by
                split_ifs; exacts [hPmul _ _ (hwire acc hacc l hgs0.1 p hp) (hwire acc hacc r hgs0.2 q hq), hP0]
        change ∀ Q ∈ formalPolyRecipGates gs (acc ++ [g.formalPoly acc]), _
        exact ih _ (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) fun Q hQ => by
          rcases List.mem_append.mp hQ with h1 | h2
          exacts [hacc Q h1, by rw [List.mem_singleton.mp h2]; exact hg]
  exact hwire _ (hgates Φ.gates [] hC.2 (fun _ h => by cases h)) Φ.output hC.1

/-- Generic invariant: any `PlusMulCirc S N` whose constants satisfy `P` (closed under `0, 1, +, *`)
produces a formal polynomial whose every support monomial has `P`-coefficient. -/
theorem formalPoly_constsSat_plusMul {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] (P : S → Prop) (hP0 : P 0) (hP1 : P 1)
    (hPadd : ∀ a b, P a → P b → P (a + b)) (hPmul : ∀ a b, P a → P b → P (a * b)) :
    ∀ {N : Nat} (C : PlusMulCirc S N), C.ConstsSatisfy P →
      ∀ m ∈ C.formalPoly.supp, P (C.formalPoly.coeff m) := by
  have hsum : ∀ {α : Type} [DecidableEq α] (s : Finset α) (f : α → S),
      (∀ x ∈ s, P (f x)) → P (∑ x ∈ s, f x) := fun s f hf => by
    induction s using Finset.induction with
    | empty => simpa using hP0
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact hPadd _ _ (hf a (Finset.mem_insert_self _ _)) (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
  intro N C hC
  have hwire : ∀ (acc : List (LaurentPoly S N)), (∀ Q ∈ acc, ∀ m ∈ Q.supp, P (Q.coeff m)) →
      ∀ (w : PlusMulWire S N), w.ConstsSatisfy P →
        ∀ m ∈ (w.formalPoly acc).supp, P ((w.formalPoly acc).coeff m) := fun acc hacc w hw m hm => by
    cases w with
    | const c =>
        rw [PlusMulWire.formalPoly, LaurentPoly.mem_supp_const] at hm
        dsimp [PlusMulWire.ConstsSatisfy] at hw
        simp only [PlusMulWire.formalPoly, LaurentPoly.const, hm.2, ↓reduceIte]; exact hw
    | var _ => rw [PlusMulWire.formalPoly, LaurentPoly.var, LaurentPoly.coeff_monom]; split_ifs <;> assumption
    | gate idx => induction acc generalizing idx with
      | nil => simp [PlusMulWire.formalPoly, List.getD, LaurentPoly.zero] at hm
      | cons Q _ ih => cases idx with
        | zero => exact hacc Q List.mem_cons_self m hm
        | succ k => exact ih (fun R hR => hacc R (List.mem_cons_of_mem Q hR)) k trivial hm
  have hgates : ∀ (gs : List (PlusMulGate S N)) (acc : List (LaurentPoly S N)),
      (∀ g ∈ gs, g.ConstsSatisfy P) → (∀ Q ∈ acc, ∀ m ∈ Q.supp, P (Q.coeff m)) →
      ∀ Q ∈ formalPolyPlusMulGates gs acc, ∀ m ∈ Q.supp, P (Q.coeff m) := by
    intro gs; induction gs with
    | nil => intro _ _ hacc; exact hacc
    | cons g gs ih =>
        intro acc hgs hacc; have hgs0 := hgs g List.mem_cons_self
        have hnz : ∀ (A : LaurentPoly S N), (∀ m ∈ A.supp, P (A.coeff m)) → ∀ m, P (A.coeff m) := fun A hA m =>
          if hm : m ∈ A.supp then hA m hm else by rw [not_not.mp (mt (A.mem_supp_iff m).mpr hm)]; exact hP0
        have hg : ∀ m ∈ (g.formalPoly acc).supp, P ((g.formalPoly acc).coeff m) := by
          cases g with
          | add l r =>
              exact fun m _ => hPadd _ _ (hnz _ (hwire acc hacc l hgs0.1) m) (hnz _ (hwire acc hacc r hgs0.2) m)
          | mul l r =>
              intro m _
              change P (∑ p ∈ (l.formalPoly acc).supp, ∑ q ∈ (r.formalPoly acc).supp,
                if p + q = m then (l.formalPoly acc).coeff p * (r.formalPoly acc).coeff q else 0)
              exact hsum _ _ fun p hp => hsum _ _ fun q hq => by
                split_ifs; exacts [hPmul _ _ (hwire acc hacc l hgs0.1 p hp) (hwire acc hacc r hgs0.2 q hq), hP0]
        change ∀ Q ∈ formalPolyPlusMulGates gs (acc ++ [g.formalPoly acc]), _
        exact ih _ (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) fun Q hQ => by
          rcases List.mem_append.mp hQ with h1 | h2
          exacts [hacc Q h1, by rw [List.mem_singleton.mp h2]; exact hg]
  exact hwire _ (hgates C.gates [] hC.2 (fun _ h => by cases h)) C.output hC.1

/-- `TropMinRecipCirc` with `ConstsSatisfy IsNonneg` produces nonnegative coefficients. -/
theorem formalPoly_constsNonneg_min {N : Nat} (Φ : TropMinRecipCirc N)
    (hP : Φ.ConstsSatisfy TropMinRat.IsNonneg) :
    ∀ m ∈ Φ.formalPoly.supp, (Φ.formalPoly.coeff m).IsNonneg :=
  formalPoly_constsSat_recip TropMinRat.IsNonneg (show TropMinRat.IsNonneg 0 from trivial) (le_refl 0)
    (fun _ _ => tropMinRat_isNonneg_add) (fun _ _ => tropMinRat_isNonneg_mul) Φ hP

/-- `PlusMulCirc TropMinRat N` with `ConstsSatisfy IsNonneg` produces nonnegative coefficients. -/
theorem formalPoly_constsNonneg_plusMulMin {N : Nat} (C : TropMinCirc N)
    (hP : C.ConstsSatisfy TropMinRat.IsNonneg) :
    ∀ m ∈ C.formalPoly.supp, (C.formalPoly.coeff m).IsNonneg :=
  formalPoly_constsSat_plusMul TropMinRat.IsNonneg (show TropMinRat.IsNonneg 0 from trivial) (le_refl 0)
    (fun _ _ => tropMinRat_isNonneg_add) (fun _ _ => tropMinRat_isNonneg_mul) C hP

/-- Every term `a ∈ P.supp` upper-bounds `(min, +)` non-negative polynomial evaluation. -/
theorem tropMin_mem_le_evalNonNeg {N : Nat} (P : LaurentPoly TropMinRat N)
    (x : Fin N → TropMinRat) {a : LaurentMonom N} (ha : a ∈ P.supp) :
    tropMinLe (P.evalNonNeg x) (P.coeff a * LaurentPoly.evalNonNegMonom x a) :=
  tropMin_sum_le_of_mem P.supp (fun a => P.coeff a * LaurentPoly.evalNonNegMonom x a) ha

/-- Every term `a ∈ P.supp` upper-bounds `(min, +)` Laurent polynomial evaluation. -/
theorem tropMin_mem_le_eval {N : Nat} (P : LaurentPoly TropMinRat N)
    (x rx : Fin N → TropMinRat) {a : LaurentMonom N} (ha : a ∈ P.supp) :
    tropMinLe (P.eval x rx) (P.coeff a * LaurentPoly.evalLaurentMonom x rx a) :=
  tropMin_sum_le_of_mem P.supp (fun a => P.coeff a * LaurentPoly.evalLaurentMonom x rx a) ha

/-- Non-negative `min` polynomial with `IsNonneg` coefficients evaluates to `≥ 0` (`tropMinLe (.fin 0)`)
at every nonnegative input `x : Fin N → ℚ`. -/
theorem evalNonNeg_tropMin_nonneg {N : Nat} (P : LaurentPoly TropMinRat N)
    (hNL : P.IsNonLaurent) (hNN : ∀ a ∈ P.supp, (P.coeff a).IsNonneg)
    {x : Fin N → ℚ} (hx : ∀ i, 0 ≤ x i) :
    tropMinLe (.fin 0) (P.evalNonNeg (tropMinVec x)) := by
  unfold LaurentPoly.evalNonNeg
  refine tropMin_le_sum_of_forall P.supp _ (.fin 0) fun a ha => ?_
  rw [evalNonNegMonom_tropMin x (hNL a ha)]
  have hca_nn := hNN a ha
  cases hc : P.coeff a with
  | top => simp [show TropMinRat.top = (0 : TropMinRat) from rfl, tropMinLe]
  | fin ca =>
      rw [hc] at hca_nn; dsimp [TropMinRat.IsNonneg] at hca_nn
      change tropMinLe (.fin 0) (TropMinRat.fin (ca + innerProd a x))
      simp only [tropMinLe]
      exact add_nonneg hca_nn (Finset.sum_nonneg fun i _ => mul_nonneg (Int.cast_nonneg (hNL a ha i)) (hx i))

/-- **TR20-178 Theorem 2 (`trop_min_theorem2`):**
Every well-formed `(min, +, -x_i)` circuit `Φ` of size `s` with nonnegative constants that
computes a non-Laurent `(min, +)` polynomial `P` on `ℚ_{\ge 0}^N` can be simulated on `ℚ_{\ge 0}^N`
by a well-formed reciprocal-free `(min, +)` circuit `Ψ` of size `≤ 85 * N * s^2` (`1 ≤ N`, or
`≤ 85 * N * s^2 + 12 * s` in general). -/
theorem trop_min_theorem2 {N : Nat} (Φ : TropMinRecipCirc N) (hWF : Φ.WellFormed)
    (hConsts : Φ.ConstsSatisfy TropMinRat.IsNonneg)
    (P : LaurentPoly TropMinRat N) (hP_nl : P.IsNonLaurent)
    (hP_nn : ∀ a ∈ P.supp, (P.coeff a).IsNonneg)
    (heval : ∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
      evalRecipCirc Φ (tropMinVec x) (tropMinNegVec x) = P.evalNonNeg (tropMinVec x)) :
    ∃ Ψ : TropMinCirc N,
      Ψ.WellFormed ∧ Ψ.size ≤ 85 * N * Φ.size ^ 2 + 12 * Φ.size ∧
      (1 ≤ N → Ψ.size ≤ 85 * N * Φ.size ^ 2) ∧ (Φ.size = 0 → Ψ.size = 0) ∧
      Ψ.ConstsSatisfy TropMinRat.IsNonneg ∧ Ψ.formalPoly = Φ.formalPoly ∧
      (∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
        evalPlusMulCirc Ψ (tropMinVec x) = P.evalNonNeg (tropMinVec x)) := by
  have hQ_nn := formalPoly_constsNonneg_min Φ hConsts
  have hNL : Φ.formalPoly.IsNonLaurent := by
    intro b hb i; by_contra hlt
    have hbi : b.exp i ≤ -1 := by omega
    have hnz := (Φ.formalPoly.mem_supp_iff b).mp hb; have hcb_nn := hQ_nn b hb
    cases hc : Φ.formalPoly.coeff b with
    | top => exact hnz hc
    | fin cb =>
        rw [hc] at hcb_nn; dsimp [TropMinRat.IsNonneg] at hcb_nn
        let K : ℚ := 1 + cb
        let x : Fin N → ℚ := fun j => if j = i then K else 0
        have hx : ∀ j, 0 ≤ x j := fun j => by dsimp [x, K]; split_ifs <;> linarith
        have hterm := tropMin_mem_le_eval Φ.formalPoly (tropMinVec x) (tropMinNegVec x) hb
        have hip : innerProd b x = (b.exp i : ℚ) * K := by
          unfold innerProd; rw [Finset.sum_eq_single i]
          · simp [x]
          · intro j _ hj; simp [x, hj]
          · intro hi; exact False.elim (hi (Finset.mem_univ _))
        rw [hc, evalLaurentMonom_tropMin, hip] at hterm
        have hP_ge0 := evalNonNeg_tropMin_nonneg P hP_nl hP_nn hx
        rw [← heval x hx, evalRecipCirc_eq_formalPoly_eval Φ (tropMinVec_mul_neg x)] at hP_ge0
        have hcontra := tropMinLe_trans hP_ge0 hterm
        change (0 : ℚ) ≤ cb + (b.exp i : ℚ) * K at hcontra
        have hprod := mul_le_mul_of_nonneg_right
          (by exact_mod_cast hbi : (b.exp i : ℚ) ≤ -1) (by dsimp [K]; linarith : 0 ≤ K)
        dsimp [K] at hcontra hprod; linarith
  obtain ⟨Ψ, hΨ_WF, hsz, hszN, hsz0, hΨ_C, hΨ_fp⟩ :=
    lemma3_nonLaurent_elim Φ hWF hNL TropMinRat.IsNonneg (show TropMinRat.IsNonneg 0 from trivial)
      (le_refl 0) hConsts
  refine ⟨Ψ, hΨ_WF, hsz, hszN, hsz0, hΨ_C, hΨ_fp, fun x hx => ?_⟩
  rw [evalPlusMulCirc_eq_formalPoly_evalNonNeg Ψ (tropMinVec x), hΨ_fp,
    LaurentPoly.evalNonNeg_eq_eval hNL _ (tropMinNegVec x),
    ← evalRecipCirc_eq_formalPoly_eval Φ (tropMinVec_mul_neg x)]
  exact heval x hx

/-! ## Section 2: Higher Envelope, Lemma 4, Theorem 3, & Dual Corollaries 2–3 -/

/-- Standard rational order extended to `TropMaxRat` (`bot = -∞`). -/
def tropMaxLe : TropMaxRat → TropMaxRat → Prop
  | .bot, _ => True
  | .fin _, .bot => False
  | .fin u, .fin v => u ≤ v

/-- Reflexivity of `tropMaxLe`. -/
theorem tropMaxLe_refl (a : TropMaxRat) : tropMaxLe a a := by cases a <;> simp [tropMaxLe]
/-- Transitivity of `tropMaxLe`. -/
theorem tropMaxLe_trans {a b c : TropMaxRat} (hab : tropMaxLe a b) (hbc : tropMaxLe b c) : tropMaxLe a c := by
  cases a <;> cases b <;> cases c <;> simp [tropMaxLe] at hab hbc ⊢; linarith
/-- Antisymmetry of `tropMaxLe`. -/
theorem tropMaxLe_antisymm {a b : TropMaxRat} (hab : tropMaxLe a b) (hba : tropMaxLe b a) : a = b := by
  cases a <;> cases b <;> simp [tropMaxLe] at hab hba ⊢; linarith
/-- Left inclusion `a ≤ max a b` in `TropMaxRat`. -/
theorem tropMaxLe_add_left : ∀ a b : TropMaxRat, tropMaxLe a (a + b)
  | .bot, _ => trivial | .fin _, .bot => le_refl _ | .fin x, .fin y => le_max_left x y
/-- Right inclusion `b ≤ max a b` in `TropMaxRat`. -/
theorem tropMaxLe_add_right : ∀ a b : TropMaxRat, tropMaxLe b (a + b)
  | .bot, .bot => trivial | .bot, .fin y => le_refl y | .fin _, .bot => trivial | .fin x, .fin y => le_max_right x y
/-- Upper bound preserved under `max` in `TropMaxRat`. -/
theorem tropMaxLe_add : ∀ {a b c : TropMaxRat}, tropMaxLe a c → tropMaxLe b c → tropMaxLe (a + b) c
  | .bot, _, _, _, hbc => hbc | .fin _, .bot, .bot, hac, _ => hac
  | .fin _, .bot, .fin _, hac, _ => hac | .fin _, .fin _, .bot, hac, _ => False.elim hac
  | .fin _, .fin _, .fin _, hac, hbc => max_le hac hbc
/-- Every summand lower-bounds a tropical `max` finite sum. -/
theorem tropMax_mem_le_sum {α : Type*} [DecidableEq α] (s : Finset α) (f : α → TropMaxRat) {x : α} (hx : x ∈ s) :
    tropMaxLe (f x) (∑ y ∈ s, f y) := by
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.notMem_empty _ hx)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]; rcases Finset.mem_insert.mp hx with rfl | hxs
      exacts [tropMaxLe_add_left _ _, tropMaxLe_trans (ih hxs) (tropMaxLe_add_right _ _)]
/-- Upper bound on a tropical `max` finite sum holds when it holds for every summand. -/
theorem tropMax_sum_le_of_forall {α : Type*} [DecidableEq α] (s : Finset α) (f : α → TropMaxRat)
    (c : TropMaxRat) (h : ∀ y ∈ s, tropMaxLe (f y) c) : tropMaxLe (∑ y ∈ s, f y) c := by
  induction s using Finset.induction with
  | empty => simp [tropMaxLe]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact tropMaxLe_add (h a (Finset.mem_insert_self a s)) (ih fun y hy => h y (Finset.mem_insert_of_mem hy))
/-- Any nonempty finite sum in `TropMaxRat` attains its value at some summand. -/
theorem tropMax_sum_eq_mem_of_nonempty {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty)
    (f : α → TropMaxRat) : ∃ x ∈ s, (∑ y ∈ s, f y) = f x := by
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]; by_cases hse : s.Nonempty
      · obtain ⟨x, hx, hfx⟩ := ih hse; rw [hfx]
        cases ha' : f a with
        | bot => exact ⟨x, Finset.mem_insert_of_mem hx, _root_.zero_add _⟩
        | fin qa => cases hx' : f x with
          | bot => exact ⟨a, Finset.mem_insert_self _ _, by rw [ha']; rfl⟩
          | fin qx =>
              rcases max_choice qa qx with h | h
              · exact ⟨a, Finset.mem_insert_self _ _, by change TropMaxRat.fin (max qa qx) = f a; rw [h, ha']⟩
              · exact ⟨x, Finset.mem_insert_of_mem hx, by change TropMaxRat.fin (max qa qx) = f x; rw [h, hx']⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hse]; exact ⟨a, Finset.mem_insert_self _ _, by simp⟩

/-- `TropMaxRat.IsNonneg` is closed under `TropMaxRat` addition (`max`). -/
theorem tropMaxRat_isNonneg_add : ∀ {a b : TropMaxRat}, a.IsNonneg → b.IsNonneg → (a + b).IsNonneg
  | .bot, _, _, hb => hb
  | .fin _, .bot, ha, _ => ha
  | .fin _, .fin _, ha, _ => le_max_iff.mpr (Or.inl ha)

/-- `TropMaxRat.IsNonneg` is closed under `TropMaxRat` multiplication (`+`). -/
theorem tropMaxRat_isNonneg_mul : ∀ {a b : TropMaxRat}, a.IsNonneg → b.IsNonneg → (a * b).IsNonneg
  | .bot, _, _, _ => trivial
  | .fin _, .bot, _, _ => trivial
  | .fin _, .fin _, ha, hb => _root_.add_nonneg ha hb

/-- `TropMaxRecipCirc` with `ConstsSatisfy IsNonneg` produces nonnegative coefficients. -/
theorem formalPoly_constsNonneg_max {N : Nat} (Φ : TropMaxRecipCirc N)
    (hP : Φ.ConstsSatisfy TropMaxRat.IsNonneg) :
    ∀ m ∈ Φ.formalPoly.supp, (Φ.formalPoly.coeff m).IsNonneg :=
  formalPoly_constsSat_recip TropMaxRat.IsNonneg (show TropMaxRat.IsNonneg 0 from trivial) (le_refl 0)
    (fun _ _ => tropMaxRat_isNonneg_add) (fun _ _ => tropMaxRat_isNonneg_mul) Φ hP

/-- Nonnegative rational upper bound `∑ b ∈ P.supp, max 0 c_b` on all finite coefficients of `P`. -/
def coeffUpperMax {N : Nat} (P : LaurentPoly TropMaxRat N) : ℚ :=
  ∑ b ∈ P.supp, match P.coeff b with | .bot => 0 | .fin q => max q 0

/-- Every term `a ∈ P.supp` lower-bounds `(max, +)` non-negative polynomial evaluation. -/
theorem tropMax_mem_le_evalNonNeg {N : Nat} (P : LaurentPoly TropMaxRat N)
    (x : Fin N → TropMaxRat) {a : LaurentMonom N} (ha : a ∈ P.supp) :
    tropMaxLe (P.coeff a * LaurentPoly.evalNonNegMonom x a) (P.evalNonNeg x) :=
  tropMax_mem_le_sum P.supp (fun a => P.coeff a * LaurentPoly.evalNonNegMonom x a) ha

/-- Every term `a ∈ P.supp` lower-bounds `(max, +)` Laurent polynomial evaluation. -/
theorem tropMax_mem_le_eval {N : Nat} (P : LaurentPoly TropMaxRat N)
    (x rx : Fin N → TropMaxRat) {a : LaurentMonom N} (ha : a ∈ P.supp) :
    tropMaxLe (P.coeff a * LaurentPoly.evalLaurentMonom x rx a) (P.eval x rx) :=
  tropMax_mem_le_sum P.supp (fun a => P.coeff a * LaurentPoly.evalLaurentMonom x rx a) ha

/-- `coeffUpperMax P` is nonnegative. -/
theorem coeffUpperMax_nonneg {N : Nat} (P : LaurentPoly TropMaxRat N) : 0 ≤ coeffUpperMax P :=
  Finset.sum_nonneg fun b _ => by
    cases P.coeff b with | bot => exact le_refl 0 | fin q => exact le_max_right q 0

/-- Every finite coefficient in `P.supp` is bounded above by `coeffUpperMax P`. -/
theorem coeff_le_coeffUpperMax {N : Nat} (P : LaurentPoly TropMaxRat N)
    {b : LaurentMonom N} (hb : b ∈ P.supp) {cb : ℚ} (hcb : P.coeff b = .fin cb) :
    cb ≤ coeffUpperMax P := by
  have h1 : cb ≤ match P.coeff b with | .bot => 0 | .fin q => max q 0 := by
    rw [hcb]; exact le_max_left cb 0
  have h2 := Finset.single_le_sum (f := fun d => match P.coeff d with | .bot => 0 | .fin q => max q 0)
    (fun d _ => by cases P.coeff d with | bot => exact le_refl 0 | fin q => exact le_max_right q 0) hb
  exact le_trans h1 h2

/-- Maximum total integer degree `max_{b ∈ Q.supp} b.totalDeg` (`0` when `Q = 0`). -/
def maxDeg {S : Type*} [Zero S] {N : Nat} (Q : LaurentPoly S N) : Int :=
  if h : Q.supp.Nonempty then (Q.supp.image LaurentMonom.totalDeg).max' (h.image _) else 0
/-- Higher envelope `⌈Q⌉` keeping only terms of maximal total degree `maxDeg Q`. -/
def higherEnvelope {S : Type*} [Zero S] {N : Nat} (Q : LaurentPoly S N) : LaurentPoly S N where
  supp := Q.supp.filter (fun b => decide (b.totalDeg = maxDeg Q))
  coeff b := if b.totalDeg = maxDeg Q then Q.coeff b else 0
  mem_supp_iff b := by
    rw [Finset.mem_filter, Q.mem_supp_iff, decide_eq_true_eq]; by_cases h : b.totalDeg = maxDeg Q <;> simp [h]
/-- Coefficient formula for `higherEnvelope Q`. -/
@[simp] theorem coeff_higherEnvelope {S : Type*} [Zero S] {N : Nat} (Q : LaurentPoly S N) (b : LaurentMonom N) :
    (higherEnvelope Q).coeff b = if b.totalDeg = maxDeg Q then Q.coeff b else 0 := rfl
/-- Membership in `(higherEnvelope Q).supp`. -/
@[simp] theorem mem_supp_higherEnvelope {S : Type*} [Zero S] {N : Nat} (Q : LaurentPoly S N) (b : LaurentMonom N) :
    b ∈ (higherEnvelope Q).supp ↔ b ∈ Q.supp ∧ b.totalDeg = maxDeg Q := by simp [higherEnvelope]
/-- Every monomial in `Q.supp` has `totalDeg ≤ maxDeg Q`. -/
theorem totalDeg_le_maxDeg {S : Type*} [Zero S] {N : Nat} {Q : LaurentPoly S N} {b : LaurentMonom N}
    (hb : b ∈ Q.supp) : b.totalDeg ≤ maxDeg Q := by
  have hne : Q.supp.Nonempty := ⟨b, hb⟩; simp only [maxDeg, hne, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hb)
/-- Whenever `Q.supp.Nonempty`, `(higherEnvelope Q).supp` is also nonempty. -/
theorem higherEnvelope_supp_nonempty {S : Type*} [Zero S] {N : Nat} {Q : LaurentPoly S N} (hne : Q.supp.Nonempty) :
    (higherEnvelope Q).supp.Nonempty := by
  obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hne.image LaurentMonom.totalDeg))
  refine ⟨b, (mem_supp_higherEnvelope Q b).mpr ⟨hb, ?_⟩⟩; rw [hbeq]; simp [maxDeg, hne]
/-- `higherEnvelope` fixes `zero`. -/
@[simp] theorem higherEnvelope_zero (S : Type*) [Zero S] (N : Nat) :
    higherEnvelope (LaurentPoly.zero S N) = LaurentPoly.zero S N := by ext b; simp [LaurentPoly.zero]
/-- `higherEnvelope` fixes constants `const N c`. -/
@[simp] theorem higherEnvelope_const {S : Type*} [Zero S] [DecidableEq S] (N : Nat) (c : S) :
    higherEnvelope (LaurentPoly.const N c) = LaurentPoly.const N c := by
  ext b; by_cases hc : c = 0
  · subst hc; simp
  · have hne : (LaurentPoly.const N c).supp.Nonempty := ⟨0, by simp [hc]⟩
    have hmd : maxDeg (LaurentPoly.const N c) = 0 := by simp [maxDeg, hne, LaurentPoly.const, hc]
    by_cases hb : b = 0
    · subst hb; simp [hmd]
    · simp [hb]
/-- `higherEnvelope` fixes single monomials `monom S a`. -/
@[simp] theorem higherEnvelope_monom {S : Type*} [MulZeroOneClass S] [DecidableEq S] [Nontrivial S]
    {N : Nat} (a : LaurentMonom N) : higherEnvelope (LaurentPoly.monom S a) = LaurentPoly.monom S a := by
  ext b; have h1 : (1 : S) ≠ 0 := one_ne_zero
  have hne : (LaurentPoly.monom S a).supp.Nonempty := ⟨a, by simp [LaurentPoly.monom, h1]⟩
  have hmd : maxDeg (LaurentPoly.monom S a) = a.totalDeg := by simp [maxDeg, hne, LaurentPoly.monom, h1]
  by_cases hb : b = a
  · subst hb; simp [hmd]
  · simp [hb]

/-- `maxDeg` adds under multiplication for nonempty polynomials over `IsPosZeroSemiring`. -/
theorem maxDeg_mul {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S] {N : Nat}
    {P Q : LaurentPoly S N} (hP : P.supp.Nonempty) (hQ : Q.supp.Nonempty) :
    maxDeg (P.mul Q) = maxDeg P + maxDeg Q := by
  obtain ⟨p₀, hp₀⟩ := higherEnvelope_supp_nonempty hP
  obtain ⟨q₀, hq₀⟩ := higherEnvelope_supp_nonempty hQ
  rw [mem_supp_higherEnvelope] at hp₀ hq₀
  have hpq_mem : p₀ + q₀ ∈ (P.mul Q).supp := by
    dsimp [LaurentPoly.mul]
    exact Finset.mem_image.mpr ⟨(p₀, q₀), Finset.mem_product.mpr ⟨hp₀.1, hq₀.1⟩, rfl⟩
  have hne : (P.mul Q).supp.Nonempty := ⟨p₀ + q₀, hpq_mem⟩
  refine le_antisymm ?_ ?_
  · simp only [maxDeg, hne, ↓reduceDIte]
    refine Finset.max'_le _ _ _ fun d hd => ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
    dsimp [LaurentPoly.mul] at hm
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_product] at hpq
    rw [LaurentMonom.totalDeg_add]
    exact Int.add_le_add (totalDeg_le_maxDeg hpq.1) (totalDeg_le_maxDeg hpq.2)
  · have hdeg : maxDeg P + maxDeg Q = (p₀ + q₀).totalDeg := by
      rw [LaurentMonom.totalDeg_add, hp₀.2, hq₀.2]
    rw [hdeg]
    exact totalDeg_le_maxDeg hpq_mem

/-- `higherEnvelope` commutes with multiplication over `IsPosZeroSemiring`. -/
theorem higherEnvelope_mul {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P Q : LaurentPoly S N) :
    higherEnvelope (P.mul Q) = (higherEnvelope P).mul (higherEnvelope Q) := by
  by_cases hP : P.supp.Nonempty
  · by_cases hQ : Q.supp.Nonempty
    · have hmd := maxDeg_mul hP hQ
      ext m; rw [coeff_higherEnvelope, hmd]
      by_cases hm : m.totalDeg = maxDeg P + maxDeg Q
      · simp only [hm, ↓reduceIte]
        rw [LaurentPoly.coeff_mul_subset (higherEnvelope P) (higherEnvelope Q)
          (Finset.filter_subset _ P.supp) (Finset.filter_subset _ Q.supp) m]
        refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
        split_ifs with hpq
        · have hple := totalDeg_le_maxDeg hp; have hqle := totalDeg_le_maxDeg hq
          have hsum : p.totalDeg + q.totalDeg = maxDeg P + maxDeg Q := by
            rw [← LaurentMonom.totalDeg_add, hpq, hm]
          simp [show p.totalDeg = maxDeg P by omega, show q.totalDeg = maxDeg Q by omega]
        · rfl
      · simp only [hm, ↓reduceIte]
        change 0 = ∑ p ∈ (higherEnvelope P).supp, ∑ q ∈ (higherEnvelope Q).supp,
          if p + q = m then (higherEnvelope P).coeff p * (higherEnvelope Q).coeff q else 0
        symm; refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
        rw [mem_supp_higherEnvelope] at hp hq
        simp [show p + q ≠ m from fun heq => hm (by rw [← heq, LaurentMonom.totalDeg_add, hp.2, hq.2])]
    · have hQ0 : Q = LaurentPoly.zero S N := by
        ext m; rw [LaurentPoly.zero]; exact not_not.mp fun hne => hQ ⟨m, (Q.mem_supp_iff m).mpr hne⟩
      subst hQ0; ext m; simp [LaurentPoly.mul, LaurentPoly.zero]
  · have hP0 : P = LaurentPoly.zero S N := by
      ext m; rw [LaurentPoly.zero]; exact not_not.mp fun hne => hP ⟨m, (P.mem_supp_iff m).mpr hne⟩
    subst hP0; ext m; simp [LaurentPoly.mul, LaurentPoly.zero]

/-- `maxDeg (P.add Q) = max (maxDeg P) (maxDeg Q)` when both supports are nonempty. -/
theorem maxDeg_add {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S] {N : Nat}
    {P Q : LaurentPoly S N} (hP : P.supp.Nonempty) (hQ : Q.supp.Nonempty) :
    maxDeg (P.add Q) = max (maxDeg P) (maxDeg Q) := by
  obtain ⟨p₀, hp₀⟩ := higherEnvelope_supp_nonempty hP; obtain ⟨q₀, hq₀⟩ := higherEnvelope_supp_nonempty hQ
  rw [mem_supp_higherEnvelope] at hp₀ hq₀
  have hp_add : p₀ ∈ (P.add Q).supp := Finset.mem_union_left _ hp₀.1
  have hq_add : q₀ ∈ (P.add Q).supp := Finset.mem_union_right _ hq₀.1
  have hne : (P.add Q).supp.Nonempty := ⟨p₀, hp_add⟩
  refine le_antisymm ?_ (max_le (by rw [← hp₀.2]; exact totalDeg_le_maxDeg hp_add)
      (by rw [← hq₀.2]; exact totalDeg_le_maxDeg hq_add))
  simp only [maxDeg, hne, ↓reduceDIte]
  exact Finset.max'_le _ _ _ fun (d : Int) hd => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
    rcases Finset.mem_union.mp hm with hmP | hmQ
    · exact le_trans (totalDeg_le_maxDeg hmP) (le_max_left _ _)
    · exact le_trans (totalDeg_le_maxDeg hmQ) (le_max_right _ _)

/-- When `P = 0`, `higherEnvelope (P.add Q) = higherEnvelope Q`. -/
theorem higherEnvelope_add_zero_left {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} (Q : LaurentPoly S N) {P : LaurentPoly S N}
    (hP : ¬ P.supp.Nonempty) : higherEnvelope (P.add Q) = higherEnvelope Q := by
  have hP0 : P = LaurentPoly.zero S N := by
    ext m; rw [LaurentPoly.zero]; exact not_not.mp fun hne => hP ⟨m, (P.mem_supp_iff m).mpr hne⟩
  rw [hP0, LaurentPoly.zero_add]

/-- When `Q = 0`, `higherEnvelope (P.add Q) = higherEnvelope P`. -/
theorem higherEnvelope_add_zero_right {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} (P : LaurentPoly S N) {Q : LaurentPoly S N}
    (hQ : ¬ Q.supp.Nonempty) : higherEnvelope (P.add Q) = higherEnvelope P := by
  rw [LaurentPoly.add_comm]; exact higherEnvelope_add_zero_left P hQ

/-- When `P ≠ 0`, `Q ≠ 0`, and `maxDeg P < maxDeg Q`, `higherEnvelope (P.add Q) = higherEnvelope Q`. -/
theorem higherEnvelope_add_lt {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} {P Q : LaurentPoly S N} (hP : P.supp.Nonempty) (hQ : Q.supp.Nonempty)
    (hlt : maxDeg P < maxDeg Q) : higherEnvelope (P.add Q) = higherEnvelope Q := by
  have hmd : maxDeg (P.add Q) = maxDeg Q := by rw [maxDeg_add hP hQ]; exact max_eq_right (le_of_lt hlt)
  ext m; simp only [coeff_higherEnvelope, hmd]
  by_cases hm : m.totalDeg = maxDeg Q
  · have hmP : m ∉ P.supp := fun hmem => by have hle := totalDeg_le_maxDeg hmem; omega
    simp [hm, not_not.mp (mt (P.mem_supp_iff m).mpr hmP)]
  · simp [hm]

/-- When `P ≠ 0`, `Q ≠ 0`, and `maxDeg Q < maxDeg P`, `higherEnvelope (P.add Q) = higherEnvelope P`. -/
theorem higherEnvelope_add_gt {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} {P Q : LaurentPoly S N} (hP : P.supp.Nonempty) (hQ : Q.supp.Nonempty)
    (hgt : maxDeg Q < maxDeg P) : higherEnvelope (P.add Q) = higherEnvelope P := by
  rw [LaurentPoly.add_comm]; exact higherEnvelope_add_lt hQ hP hgt

/-- When `P ≠ 0`, `Q ≠ 0`, and `maxDeg P = maxDeg Q`, `higherEnvelope` commutes with `add`. -/
theorem higherEnvelope_add_eq {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} {P Q : LaurentPoly S N} (hP : P.supp.Nonempty) (hQ : Q.supp.Nonempty)
    (heq : maxDeg P = maxDeg Q) :
    higherEnvelope (P.add Q) = (higherEnvelope P).add (higherEnvelope Q) := by
  have hmd : maxDeg (P.add Q) = maxDeg P := by rw [maxDeg_add hP hQ, heq, max_self]
  ext m; simp only [coeff_higherEnvelope, hmd, LaurentPoly.coeff_add]
  by_cases hm : m.totalDeg = maxDeg P
  · have hmQ : m.totalDeg = maxDeg Q := by rw [hm, heq]
    simp [hm, hmQ, heq]
  · have hmQ : m.totalDeg ≠ maxDeg Q := by rw [← heq]; exact hm
    simp [hm, hmQ]

/-- **TR20-178 Lemma 4 (`lemma4_higherEnvelope`, Claims 1–3):**
If a `(max, +, -x_i)` polynomial `Q` with nonnegative coefficients agrees on `ℚ_{\ge 0}^N` with a
non-Laurent homogeneous `(max, +)` polynomial `P` of degree `m` (`P ≠ 0`), then `⌈Q⌉` is
non-Laurent, homogeneous of degree `m`, and agrees with `P` (and `Q`) on `ℚ_{\ge 0}^N`. -/
theorem lemma4_higherEnvelope {N : Nat} (Q P : LaurentPoly TropMaxRat N) (m : Nat)
    (hQ_nn : ∀ b ∈ Q.supp, (Q.coeff b).IsNonneg)
    (hP_nl : P.IsNonLaurent) (hP_nn : ∀ a ∈ P.supp, (P.coeff a).IsNonneg)
    (hP_hom : ∀ a ∈ P.supp, a.totalDeg = (m : Int)) (hP_ne : P.supp.Nonempty)
    (heval : ∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
      Q.eval (tropMaxVec x) (tropMaxNegVec x) = P.evalNonNeg (tropMaxVec x)) :
    (higherEnvelope Q).IsNonLaurent ∧ (higherEnvelope Q).supp.Nonempty ∧
    (∀ b ∈ (higherEnvelope Q).supp, b.totalDeg = (m : Int) ∧ ((higherEnvelope Q).coeff b).IsNonneg) ∧
    (∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
      (higherEnvelope Q).evalNonNeg (tropMaxVec x) = P.evalNonNeg (tropMaxVec x)) := by
  have hQ_ne : Q.supp.Nonempty := by
    by_contra hqe
    have h0 : Q.eval (tropMaxVec (fun _ => 0)) (tropMaxNegVec (fun _ => 0)) = .bot := by
      unfold LaurentPoly.eval; rw [Finset.not_nonempty_iff_eq_empty.mp hqe, Finset.sum_empty]; rfl
    obtain ⟨a₀, ha₀⟩ := hP_ne; have hnz := (P.mem_supp_iff a₀).mp ha₀
    have hle := tropMax_mem_le_evalNonNeg P (tropMaxVec (fun _ => 0)) ha₀
    rw [← heval (fun _ => 0) (fun _ => le_refl 0), h0, evalNonNegMonom_tropMax _ (hP_nl a₀ ha₀)] at hle
    cases hca : P.coeff a₀ with | bot => exact hnz hca | fin _ => rw [hca] at hle; exact hle
  let cA : ℚ := coeffUpperMax P; let cB : ℚ := coeffUpperMax Q
  have hcA_nn : 0 ≤ cA := coeffUpperMax_nonneg P; have hcB_nn : 0 ≤ cB := coeffUpperMax_nonneg Q
  have hhom_ip : ∀ a ∈ P.supp, ∀ r : ℚ, innerProd a (fun _ => r) = (m : ℚ) * r := fun a ha r => by
    unfold innerProd; rw [← Finset.sum_mul]; have htd := hP_hom a ha
    rw [show (∑ i : Fin N, (a.exp i : ℚ)) = (m : ℚ) by unfold LaurentMonom.totalDeg at htd; exact_mod_cast htd]
  have hdeg_ip : ∀ b : LaurentMonom N, ∀ r : ℚ, innerProd b (fun _ => r) = (b.totalDeg : ℚ) * r := fun b r => by
    unfold innerProd LaurentMonom.totalDeg; push_cast; rw [Finset.sum_mul]
  have hClaim1 : maxDeg Q = (m : Int) := by
    refine le_antisymm ?_ ?_
    · by_contra hgt; have hge : (m : Int) + 1 ≤ maxDeg Q := by omega
      obtain ⟨b₀, hb₀⟩ := higherEnvelope_supp_nonempty hQ_ne; rw [mem_supp_higherEnvelope] at hb₀
      have hcb_nn := hQ_nn b₀ hb₀.1; have hbnz := (Q.mem_supp_iff b₀).mp hb₀.1
      cases hcb : Q.coeff b₀ with
      | bot => exact hbnz hcb
      | fin cb =>
          rw [hcb] at hcb_nn; dsimp [TropMaxRat.IsNonneg] at hcb_nn
          let r : ℚ := 1 + cA; let x : Fin N → ℚ := fun _ => r
          have hx : ∀ i, 0 ≤ x i := fun _ => by dsimp [x, r]; linarith
          have hQ_lb := tropMax_mem_le_eval Q (tropMaxVec x) (tropMaxNegVec x) hb₀.1
          rw [hcb, evalLaurentMonom_tropMax, hdeg_ip, heval x hx] at hQ_lb
          have hP_ub : tropMaxLe (P.evalNonNeg (tropMaxVec x)) (TropMaxRat.fin ((m : ℚ) * r + cA)) := by
            refine tropMax_sum_le_of_forall P.supp _ _ fun a ha => ?_
            rw [evalNonNegMonom_tropMax x (hP_nl a ha)]
            cases hca : P.coeff a with
            | bot => simp [show TropMaxRat.bot = (0 : TropMaxRat) from rfl, tropMaxLe]
            | fin ca =>
                have hca_le := coeff_le_coeffUpperMax P ha hca
                change ca + innerProd a (fun _ => r) ≤ (m : ℚ) * r + cA
                rw [hhom_ip a ha r]; linarith
          have hcontra := tropMaxLe_trans hQ_lb hP_ub
          change cb + (b₀.totalDeg : ℚ) * r ≤ (m : ℚ) * r + cA at hcontra
          have hmul := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by rw [hb₀.2]; exact hge : (m : Int) + 1 ≤ b₀.totalDeg) :
              (m : ℚ) + 1 ≤ (b₀.totalDeg : ℚ)) (by dsimp [r]; linarith : 0 ≤ r)
          dsimp [r] at hcontra hmul; linarith
    · by_contra hlt; have hle : maxDeg Q ≤ (m : Int) - 1 := by omega
      let r : ℚ := 1 + cB; let x : Fin N → ℚ := fun _ => r
      have hx : ∀ i, 0 ≤ x i := fun _ => by dsimp [x, r]; linarith
      obtain ⟨a₀, ha₀⟩ := hP_ne; have hanz := (P.mem_supp_iff a₀).mp ha₀; have hca_nn := hP_nn a₀ ha₀
      cases hca : P.coeff a₀ with
      | bot => exact hanz hca
      | fin ca =>
          rw [hca] at hca_nn; dsimp [TropMaxRat.IsNonneg] at hca_nn
          have hP_lb := tropMax_mem_le_evalNonNeg P (tropMaxVec x) ha₀
          rw [evalNonNegMonom_tropMax x (hP_nl a₀ ha₀), hca, hhom_ip a₀ ha₀ r, ← heval x hx] at hP_lb
          have hQ_ub : tropMaxLe (Q.eval (tropMaxVec x) (tropMaxNegVec x))
              (TropMaxRat.fin ((m : ℚ) * r - 1)) := by
            refine tropMax_sum_le_of_forall Q.supp _ _ fun b hb => ?_
            rw [evalLaurentMonom_tropMax]
            cases hcb : Q.coeff b with
            | bot => simp [show TropMaxRat.bot = (0 : TropMaxRat) from rfl, tropMaxLe]
            | fin cb =>
                have hmul := mul_le_mul_of_nonneg_right
                  (by exact_mod_cast le_trans (totalDeg_le_maxDeg hb) hle : (b.totalDeg : ℚ) ≤ (m : ℚ) - 1)
                  (by dsimp [r]; linarith : 0 ≤ r)
                have hcb_le := coeff_le_coeffUpperMax Q hb hcb
                change cb + innerProd b (fun _ => r) ≤ (m : ℚ) * r - 1
                rw [hdeg_ip]; dsimp [r] at hcb_le hmul ⊢; linarith
          have hcontra := tropMaxLe_trans hP_lb hQ_ub
          change ca + (m : ℚ) * r ≤ (m : ℚ) * r - 1 at hcontra; linarith
  have hClaim2 : (higherEnvelope Q).IsNonLaurent := by
    intro b hb i₀; rw [mem_supp_higherEnvelope] at hb; by_contra hneg
    have hb_deg : b.totalDeg = (m : Int) := by rw [hb.2, hClaim1]
    have hpos_sum_le : (m : Int) + 1 ≤ ∑ i : Fin N, (if 0 < b.exp i then b.exp i else 0) := by
      have hi0 : b.exp i₀ ≤ -1 := by omega
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (by
        by_cases hi : i = i₀
        · subst hi; simp only [↓reduceIte]; split_ifs <;> omega
        · simp only [hi, ↓reduceIte, Int.add_zero]; split_ifs <;> omega :
          b.exp i ≤ (if 0 < b.exp i then b.exp i else 0) + (if i = i₀ then -1 else 0))
      have hneg_sum : (∑ i : Fin N, if i = i₀ then (-1 : Int) else 0) = -1 := by simp
      rw [Finset.sum_add_distrib, hneg_sum] at hsum; change b.totalDeg ≤ _ at hsum; rw [hb_deg] at hsum; omega
    let r : ℚ := 1 + cA; let x : Fin N → ℚ := fun i => if 0 < b.exp i then r else 0
    have hx : ∀ i, 0 ≤ x i := fun i => by dsimp [x, r]; split_ifs <;> linarith
    have hcb_nn := hQ_nn b hb.1; have hbnz := (Q.mem_supp_iff b).mp hb.1
    cases hcb : Q.coeff b with
    | bot => exact hbnz hcb
    | fin cb =>
        rw [hcb] at hcb_nn; dsimp [TropMaxRat.IsNonneg] at hcb_nn
        have hQ_lb := tropMax_mem_le_eval Q (tropMaxVec x) (tropMaxNegVec x) hb.1
        rw [hcb, evalLaurentMonom_tropMax, heval x hx] at hQ_lb
        have hip_b : innerProd b x = (∑ i : Fin N, ((if 0 < b.exp i then b.exp i else 0 : Int) : ℚ)) * r := by
          unfold innerProd x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
        have hpos_q : (m : ℚ) + 1 ≤ ∑ i : Fin N, ((if 0 < b.exp i then b.exp i else 0 : Int) : ℚ) := by
          have hm1 : (m : ℚ) + 1 = ((m + 1 : Int) : ℚ) := by push_cast; rfl
          rw [hm1, ← Int.cast_sum]; exact_mod_cast hpos_sum_le
        have hip_b_ge := mul_le_mul_of_nonneg_right hpos_q (by dsimp [r]; linarith : 0 ≤ r)
        rw [← hip_b] at hip_b_ge
        have hP_ub : tropMaxLe (P.evalNonNeg (tropMaxVec x)) (TropMaxRat.fin ((m : ℚ) * r + cA)) := by
          refine tropMax_sum_le_of_forall P.supp _ _ fun a ha => ?_
          rw [evalNonNegMonom_tropMax x (hP_nl a ha)]
          cases hca : P.coeff a with
          | bot => simp [show TropMaxRat.bot = (0 : TropMaxRat) from rfl, tropMaxLe]
          | fin ca =>
              have hax_le : innerProd a x ≤ (m : ℚ) * r := calc
                ∑ i : Fin N, (a.exp i : ℚ) * x i
                  ≤ ∑ i : Fin N, (a.exp i : ℚ) * r := Finset.sum_le_sum fun i _ =>
                      mul_le_mul_of_nonneg_left (by dsimp [x]; split_ifs <;> linarith) (Int.cast_nonneg (hP_nl a ha i))
                _ = innerProd a (fun _ => r) := rfl
                _ = (m : ℚ) * r := hhom_ip a ha r
              have hca_le := coeff_le_coeffUpperMax P ha hca
              change ca + innerProd a x ≤ (m : ℚ) * r + cA; linarith
        have hcontra := tropMaxLe_trans hQ_lb hP_ub
        change cb + innerProd b x ≤ (m : ℚ) * r + cA at hcontra; dsimp [r] at hcontra; linarith
  refine ⟨hClaim2, higherEnvelope_supp_nonempty hQ_ne, fun b hb => ?_, fun x hx => ?_⟩
  · rw [mem_supp_higherEnvelope] at hb
    refine ⟨by rw [hb.2, hClaim1], ?_⟩; simp only [coeff_higherEnvelope, hb.2, ↓reduceIte]; exact hQ_nn b hb.1
  · rw [LaurentPoly.evalNonNeg_eq_eval hClaim2 _ (tropMaxNegVec x)]
    have hHE_le_Q : tropMaxLe ((higherEnvelope Q).eval (tropMaxVec x) (tropMaxNegVec x))
        (Q.eval (tropMaxVec x) (tropMaxNegVec x)) := by
      refine tropMax_sum_le_of_forall (higherEnvelope Q).supp _ _ fun b hb => ?_
      have hb' := (mem_supp_higherEnvelope Q b).mp hb
      simp only [coeff_higherEnvelope, hb'.2, ↓reduceIte]
      exact tropMax_mem_le_eval Q (tropMaxVec x) (tropMaxNegVec x) hb'.1
    let x1 : Fin N → ℚ := fun i => x i + 1
    have hx1 : ∀ i, 0 ≤ x1 i := fun i => by dsimp [x1]; linarith [hx i]
    have hP_shift : P.evalNonNeg (tropMaxVec x1) = TropMaxRat.fin (m : ℚ) * P.evalNonNeg (tropMaxVec x) := by
      unfold LaurentPoly.evalNonNeg; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [evalNonNegMonom_tropMax x1 (hP_nl a ha), evalNonNegMonom_tropMax x (hP_nl a ha),
        innerProd_add_one, hP_hom a ha]
      cases P.coeff a with
      | bot => simp [show TropMaxRat.bot = (0 : TropMaxRat) from rfl]
      | fin ca => change TropMaxRat.fin (ca + (innerProd a x + (m : ℚ))) =
            TropMaxRat.fin ((m : ℚ) + (ca + innerProd a x)); congr 1; ring
    have hQx_fin : ∃ qx : ℚ, Q.eval (tropMaxVec x) (tropMaxNegVec x) = .fin qx := by
      obtain ⟨a₀, ha₀⟩ := hP_ne; have hanz := (P.mem_supp_iff a₀).mp ha₀
      have hle := tropMax_mem_le_evalNonNeg P (tropMaxVec x) ha₀
      rw [evalNonNegMonom_tropMax x (hP_nl a₀ ha₀)] at hle
      cases hca : P.coeff a₀ with
      | bot => exact False.elim (hanz hca)
      | fin _ =>
          rw [hca, ← heval x hx] at hle
          cases hqv : Q.eval (tropMaxVec x) (tropMaxNegVec x) with
          | bot => rw [hqv] at hle; exact False.elim hle
          | fin qx => exact ⟨qx, rfl⟩
    obtain ⟨qx, hqx⟩ := hQx_fin
    obtain ⟨b₀, hb₀, hattain⟩ := tropMax_sum_eq_mem_of_nonempty Q.supp hQ_ne
      (fun b => Q.coeff b * LaurentPoly.evalLaurentMonom (tropMaxVec x1) (tropMaxNegVec x1) b)
    have hbnz := (Q.mem_supp_iff b₀).mp hb₀
    cases hcb : Q.coeff b₀ with
    | bot => exact False.elim (hbnz hcb)
    | fin cb =>
        have hEqQ : cb + innerProd b₀ x + (b₀.totalDeg : ℚ) = (m : ℚ) + qx := by
          have h1 : Q.eval (tropMaxVec x1) (tropMaxNegVec x1) =
              TropMaxRat.fin (cb + innerProd b₀ x + (b₀.totalDeg : ℚ)) := by
            unfold LaurentPoly.eval; rw [hattain, hcb, evalLaurentMonom_tropMax, innerProd_add_one]
            change TropMaxRat.fin (cb + (innerProd b₀ x + (b₀.totalDeg : ℚ))) = _; congr 1; ring
          have h2 : Q.eval (tropMaxVec x1) (tropMaxNegVec x1) = TropMaxRat.fin ((m : ℚ) + qx) := by
            rw [heval x1 hx1, hP_shift, ← heval x hx, hqx]; rfl
          injection (h1.symm.trans h2)
        have hle_b0 : cb + innerProd b₀ x ≤ qx := by
          have hm := tropMax_mem_le_eval Q (tropMaxVec x) (tropMaxNegVec x) hb₀
          rw [hcb, evalLaurentMonom_tropMax, hqx] at hm; exact hm
        have hdeg_ge : (m : Int) ≤ b₀.totalDeg := by exact_mod_cast (by linarith : (m : ℚ) ≤ (b₀.totalDeg : ℚ))
        have hdeg_eq : b₀.totalDeg = maxDeg Q := by have := totalDeg_le_maxDeg hb₀; omega
        have hb0_he : b₀ ∈ (higherEnvelope Q).supp := (mem_supp_higherEnvelope Q b₀).mpr ⟨hb₀, hdeg_eq⟩
        have hdeg_m : (b₀.totalDeg : ℚ) = (m : ℚ) := by rw [hdeg_eq, hClaim1]; norm_cast
        have hcb_eq : cb + innerProd b₀ x = qx := by linarith
        have hQx_le_HE : tropMaxLe (Q.eval (tropMaxVec x) (tropMaxNegVec x))
            ((higherEnvelope Q).eval (tropMaxVec x) (tropMaxNegVec x)) := by
          have hm := tropMax_mem_le_eval (higherEnvelope Q) (tropMaxVec x) (tropMaxNegVec x) hb0_he
          simp only [coeff_higherEnvelope, hdeg_eq, ↓reduceIte, hcb, evalLaurentMonom_tropMax] at hm
          change tropMaxLe (TropMaxRat.fin (cb + innerProd b₀ x)) _ at hm
          rwa [hcb_eq, ← hqx] at hm
        exact (tropMaxLe_antisymm hHE_le_Q hQx_le_HE).trans (heval x hx)

/-- Wire index monotonicity for `RecipWire.valid`. -/
theorem recipWire_valid_mono {S : Type*} {N : Nat} {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ {w : RecipWire S N}, w.valid b₁ = true → w.valid b₂ = true
  | .const _, h => h
  | .var _, h => h
  | .recipVar _, h => h
  | .gate _, h => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) hle)

/-- Remap wire indices through the syntactic higher-envelope wire table `wMap`. -/
def mapPruneWire {N : Nat} (wMap : List (RecipWire TropMaxRat N)) :
    RecipWire TropMaxRat N → RecipWire TropMaxRat N
  | .const c => .const c
  | .var i => .var i
  | .recipVar i => .recipVar i
  | .gate idx => wMap.getD idx (.const .bot)

/-- State for syntactic edge-deletion pruning of `TropMaxRecipCirc N`. -/
structure PruneEnvState (N : Nat) where
  -- Original gate polynomials computed so far.
  orig : List (LaurentPoly TropMaxRat N)
  -- Emitted pruned gates so far.
  acc : List (RecipGate TropMaxRat N)
  -- Mapping from each original gate index to a wire in `acc`.
  wMap : List (RecipWire TropMaxRat N)

/-- Syntactic higher-envelope pruning invariant for `PruneEnvState N`. -/
def PruneEnvInv {N : Nat} (st : PruneEnvState N) : Prop :=
  st.wMap.length = st.orig.length ∧
  st.acc.length ≤ st.orig.length ∧
  (∀ (j : Nat) (hj : j < st.acc.length), st.acc[j].valid j = true) ∧
  (∀ g' ∈ st.acc, g'.ConstsSatisfy TropMaxRat.IsNonneg) ∧
  (∀ j : Nat, j < st.orig.length →
    let w' := st.wMap.getD j (.const .bot)
    w'.valid st.acc.length = true ∧
    w'.ConstsSatisfy TropMaxRat.IsNonneg ∧
    higherEnvelope (st.orig.getD j (LaurentPoly.zero TropMaxRat N)) =
      w'.formalPoly (formalPolyRecipGates st.acc []))

/-- Mapping a valid wire preserves validity, `IsNonneg` constants, and `higherEnvelope`. -/
theorem mapPruneWire_spec {N : Nat} {st : PruneEnvState N} (hst : PruneEnvInv st)
    {w : RecipWire TropMaxRat N} (hw : w.valid st.orig.length = true)
    (hwC : w.ConstsSatisfy TropMaxRat.IsNonneg) :
    (mapPruneWire st.wMap w).valid st.acc.length = true ∧
    (mapPruneWire st.wMap w).ConstsSatisfy TropMaxRat.IsNonneg ∧
    higherEnvelope (w.formalPoly st.orig) =
      (mapPruneWire st.wMap w).formalPoly (formalPolyRecipGates st.acc []) := by
  cases w with
  | const _ => exact ⟨rfl, hwC, by simp [mapPruneWire, RecipWire.formalPoly]⟩
  | var i => exact ⟨rfl, trivial, by simp [mapPruneWire, RecipWire.formalPoly, LaurentPoly.var]⟩
  | recipVar i => exact ⟨rfl, trivial, by simp [mapPruneWire, RecipWire.formalPoly, LaurentPoly.recipVarPoly]⟩
  | gate idx =>
      have hidx : idx < st.orig.length := by
        simp only [RecipWire.valid, decide_eq_true_eq] at hw; exact hw
      exact hst.2.2.2.2 idx hidx

/-- Process one `RecipGate TropMaxRat N`, pruning suboptimal `add` (`max`) branches. -/
noncomputable def pruneStep {N : Nat} (st : PruneEnvState N) (g : RecipGate TropMaxRat N) :
    PruneEnvState N := by
  classical
  let P := g.formalPoly st.orig
  exact match g with
  | .mul l r =>
      let g' : RecipGate TropMaxRat N := .mul (mapPruneWire st.wMap l) (mapPruneWire st.wMap r)
      ⟨st.orig ++ [P], st.acc ++ [g'], st.wMap ++ [.gate st.acc.length]⟩
  | .add l r =>
      let QL := l.formalPoly st.orig
      let QR := r.formalPoly st.orig
      let l' := mapPruneWire st.wMap l
      let r' := mapPruneWire st.wMap r
      if ¬ QL.supp.Nonempty then
        ⟨st.orig ++ [P], st.acc, st.wMap ++ [r']⟩
      else if ¬ QR.supp.Nonempty then
        ⟨st.orig ++ [P], st.acc, st.wMap ++ [l']⟩
      else if maxDeg QL < maxDeg QR then
        ⟨st.orig ++ [P], st.acc, st.wMap ++ [r']⟩
      else if maxDeg QR < maxDeg QL then
        ⟨st.orig ++ [P], st.acc, st.wMap ++ [l']⟩
      else
        let g' : RecipGate TropMaxRat N := .add l' r'
        ⟨st.orig ++ [P], st.acc ++ [g'], st.wMap ++ [.gate st.acc.length]⟩

/-- Folding `pruneStep` computes `formalPolyRecipGates gs st.orig` in `orig`. -/
theorem foldl_pruneStep_orig {N : Nat} (gs : List (RecipGate TropMaxRat N)) (st : PruneEnvState N) :
    (gs.foldl pruneStep st).orig = formalPolyRecipGates gs st.orig := by
  induction gs generalizing st with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.foldl_cons]
      have hstep : (pruneStep st g).orig = st.orig ++ [g.formalPoly st.orig] := by
        cases g with | mul _ _ => rfl | add _ _ => dsimp [pruneStep]; split_ifs <;> rfl
      rw [ih, hstep]; rfl

/-- Helper: preserving `PruneEnvInv` across appending an emitted gate `g'` at the end of `st.acc`. -/
theorem pruneEnvInv_emit {N : Nat} {st : PruneEnvState N} (hst : PruneEnvInv st)
    (g : RecipGate TropMaxRat N) (g' : RecipGate TropMaxRat N)
    (hg'_val : g'.valid st.acc.length = true)
    (hg'_C : g'.ConstsSatisfy TropMaxRat.IsNonneg)
    (hg'_env : higherEnvelope (g.formalPoly st.orig) =
      g'.formalPoly (formalPolyRecipGates st.acc [])) :
    PruneEnvInv ⟨st.orig ++ [g.formalPoly st.orig], st.acc ++ [g'],
      st.wMap ++ [.gate st.acc.length]⟩ := by
  refine ⟨by simp [hst.1], by simp only [List.length_append, List.length_singleton]; have := hst.2.1; omega,
    ?_, ?_, ?_⟩
  · intro j hj
    by_cases hlt : j < st.acc.length
    · rw [List.getElem_append_left hlt]; exact hst.2.2.1 j hlt
    · have hj_eq : j = st.acc.length := by simp at hj; omega
      subst hj_eq
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      exact hg'_val
  · intro g'' hg''
    rcases List.mem_append.mp hg'' with h1 | h2
    · exact hst.2.2.2.1 g'' h1
    · rw [List.mem_singleton.mp h2]; exact hg'_C
  · intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < st.orig.length
    · obtain ⟨hwv, hwC, hwe⟩ := hst.2.2.2.2 j hlt
      have hw_get : (st.wMap ++ [RecipWire.gate st.acc.length]).getD j (.const .bot) =
          st.wMap.getD j (.const .bot) := by
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by have := hst.1; omega : j < st.wMap.length)]
      have ho_get : (st.orig ++ [g.formalPoly st.orig]).getD j (LaurentPoly.zero TropMaxRat N) =
          st.orig.getD j (LaurentPoly.zero TropMaxRat N) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      dsimp only; rw [hw_get, ho_get, RecipWire.formalPoly_append st.acc [g'] hwv]
      exact ⟨recipWire_valid_mono (by simp) hwv, hwC, hwe⟩
    · have hj_eq : j = st.orig.length := by omega
      subst hj_eq
      have hw_get : (st.wMap ++ [RecipWire.gate st.acc.length]).getD st.orig.length (.const .bot) =
          .gate st.acc.length := by simp [List.getD_eq_getElem?_getD, hst.1]
      have ho_get : (st.orig ++ [g.formalPoly st.orig]).getD st.orig.length
          (LaurentPoly.zero TropMaxRat N) = g.formalPoly st.orig := by simp [List.getD_eq_getElem?_getD]
      dsimp only; rw [hw_get, ho_get]
      refine ⟨by simp [RecipWire.valid], trivial, ?_⟩
      change _ = (RecipWire.gate st.acc.length).formalPoly (formalPolyRecipGates (st.acc ++ [g']) [])
      rw [RecipWire.formalPoly, formalPolyRecipGates_snoc_getD, hg'_env]

/-- Helper: preserving `PruneEnvInv` when eliding a gate and reusing wire `wNew`. -/
theorem pruneEnvInv_elide {N : Nat} {st : PruneEnvState N} (hst : PruneEnvInv st)
    (g : RecipGate TropMaxRat N) (wNew : RecipWire TropMaxRat N)
    (hw_val : wNew.valid st.acc.length = true)
    (hw_C : wNew.ConstsSatisfy TropMaxRat.IsNonneg)
    (hw_env : higherEnvelope (g.formalPoly st.orig) =
      wNew.formalPoly (formalPolyRecipGates st.acc [])) :
    PruneEnvInv ⟨st.orig ++ [g.formalPoly st.orig], st.acc, st.wMap ++ [wNew]⟩ := by
  refine ⟨by simp [hst.1], by simp only [List.length_append, List.length_singleton]; have := hst.2.1; omega,
    hst.2.2.1, hst.2.2.2.1, ?_⟩
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < st.orig.length
  · have hw_get : (st.wMap ++ [wNew]).getD j (.const .bot) = st.wMap.getD j (.const .bot) := by
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by have := hst.1; omega : j < st.wMap.length)]
    have ho_get : (st.orig ++ [g.formalPoly st.orig]).getD j (LaurentPoly.zero TropMaxRat N) =
        st.orig.getD j (LaurentPoly.zero TropMaxRat N) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    dsimp only; rw [hw_get, ho_get]; exact hst.2.2.2.2 j hlt
  · have hj_eq : j = st.orig.length := by omega
    subst hj_eq
    have hw_get : (st.wMap ++ [wNew]).getD st.orig.length (.const .bot) = wNew := by
      simp [List.getD_eq_getElem?_getD, hst.1]
    have ho_get : (st.orig ++ [g.formalPoly st.orig]).getD st.orig.length
        (LaurentPoly.zero TropMaxRat N) = g.formalPoly st.orig := by simp [List.getD_eq_getElem?_getD]
    dsimp only; rw [hw_get, ho_get]; exact ⟨hw_val, hw_C, hw_env⟩

/-- Single-step preservation of `PruneEnvInv`. -/
theorem pruneStep_inv {N : Nat} {st : PruneEnvState N} (hst : PruneEnvInv st)
    {g : RecipGate TropMaxRat N} (hg_val : g.valid st.orig.length = true)
    (hg_C : g.ConstsSatisfy TropMaxRat.IsNonneg) :
    PruneEnvInv (pruneStep st g) := by
  classical
  cases g with
  | mul l r =>
      simp only [RecipGate.valid, Bool.and_eq_true] at hg_val
      obtain ⟨hl_v, hl_C, hl_e⟩ := mapPruneWire_spec hst hg_val.1 hg_C.1
      obtain ⟨hr_v, hr_C, hr_e⟩ := mapPruneWire_spec hst hg_val.2 hg_C.2
      dsimp [pruneStep]
      refine pruneEnvInv_emit hst (.mul l r) _ (by simp [RecipGate.valid, hl_v, hr_v]) ⟨hl_C, hr_C⟩ ?_
      change higherEnvelope ((l.formalPoly st.orig).mul (r.formalPoly st.orig)) =
        ((mapPruneWire st.wMap l).formalPoly _).mul ((mapPruneWire st.wMap r).formalPoly _)
      rw [higherEnvelope_mul, hl_e, hr_e]
  | add l r =>
      simp only [RecipGate.valid, Bool.and_eq_true] at hg_val
      obtain ⟨hl_v, hl_C, hl_e⟩ := mapPruneWire_spec hst hg_val.1 hg_C.1
      obtain ⟨hr_v, hr_C, hr_e⟩ := mapPruneWire_spec hst hg_val.2 hg_C.2
      dsimp [pruneStep]
      by_cases hL0 : (l.formalPoly st.orig).supp.Nonempty
      · simp only [hL0, not_true_eq_false, ↓reduceIte]
        by_cases hR0 : (r.formalPoly st.orig).supp.Nonempty
        · simp only [hR0, not_true_eq_false, ↓reduceIte]
          by_cases hlt : maxDeg (l.formalPoly st.orig) < maxDeg (r.formalPoly st.orig)
          · simp only [hlt, ↓reduceIte]
            refine pruneEnvInv_elide hst (.add l r) _ hr_v hr_C ?_
            change higherEnvelope ((l.formalPoly st.orig).add (r.formalPoly st.orig)) = _
            rw [higherEnvelope_add_lt hL0 hR0 hlt, hr_e]
          · simp only [hlt, ↓reduceIte]
            by_cases hgt : maxDeg (r.formalPoly st.orig) < maxDeg (l.formalPoly st.orig)
            · simp only [hgt, ↓reduceIte]
              refine pruneEnvInv_elide hst (.add l r) _ hl_v hl_C ?_
              change higherEnvelope ((l.formalPoly st.orig).add (r.formalPoly st.orig)) = _
              rw [higherEnvelope_add_gt hL0 hR0 hgt, hl_e]
            · simp only [hgt, ↓reduceIte]
              refine pruneEnvInv_emit hst (.add l r) _ (by simp [RecipGate.valid, hl_v, hr_v]) ⟨hl_C, hr_C⟩ ?_
              have heq : maxDeg (l.formalPoly st.orig) = maxDeg (r.formalPoly st.orig) := by omega
              change higherEnvelope ((l.formalPoly st.orig).add (r.formalPoly st.orig)) =
                ((mapPruneWire st.wMap l).formalPoly _).add ((mapPruneWire st.wMap r).formalPoly _)
              rw [higherEnvelope_add_eq hL0 hR0 heq, hl_e, hr_e]
        · simp only [hR0, not_false_eq_true, ↓reduceIte]
          refine pruneEnvInv_elide hst (.add l r) _ hl_v hl_C ?_
          change higherEnvelope ((l.formalPoly st.orig).add (r.formalPoly st.orig)) = _
          rw [higherEnvelope_add_zero_right _ hR0, hl_e]
      · simp only [hL0, not_false_eq_true, ↓reduceIte]
        refine pruneEnvInv_elide hst (.add l r) _ hr_v hr_C ?_
        change higherEnvelope ((l.formalPoly st.orig).add (r.formalPoly st.orig)) = _
        rw [higherEnvelope_add_zero_left _ hL0, hr_e]

/-- Inductive preservation of `PruneEnvInv` across any well-formed gate list `gs`. -/
theorem foldl_pruneStep_inv {N : Nat} :
    ∀ (gs : List (RecipGate TropMaxRat N)) (st : PruneEnvState N),
      PruneEnvInv st →
      (∀ (j : Nat) (hj : j < gs.length), gs[j].valid (st.orig.length + j) = true) →
      (∀ g ∈ gs, g.ConstsSatisfy TropMaxRat.IsNonneg) →
      PruneEnvInv (gs.foldl pruneStep st)
  | [], st, hst, _, _ => hst
  | g :: gs, st, hst, hg_val, hg_C => by
      simp only [List.foldl_cons]
      have hg0 : g.valid st.orig.length = true := by
        have h0 := hg_val 0 (by simp); simp only [List.getElem_cons_zero, Nat.add_zero] at h0; exact h0
      have hst' := pruneStep_inv hst hg0 (hg_C g List.mem_cons_self)
      have horig' : (pruneStep st g).orig.length = st.orig.length + 1 := by
        cases g with | mul _ _ => simp [pruneStep] | add _ _ => dsimp [pruneStep]; split_ifs <;> simp
      refine foldl_pruneStep_inv gs (pruneStep st g) hst' ?_
        (fun g' hg' => hg_C g' (List.mem_cons_of_mem g hg'))
      intro j hj
      have hj' := hg_val (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at hj'
      rwa [horig', Nat.add_assoc, Nat.add_comm 1 j]

/-- Syntactically prune suboptimal `max` branches of `Φ : TropMaxRecipCirc N` to realize
`higherEnvelope Φ.formalPoly` in size `≤ Φ.size`. -/
noncomputable def pruneHigherEnv {N : Nat} (Φ : TropMaxRecipCirc N) : TropMaxRecipCirc N :=
  let st := Φ.gates.foldl pruneStep ⟨[], [], []⟩
  ⟨st.acc, mapPruneWire st.wMap Φ.output⟩

/-- Specification of `pruneHigherEnv Φ`: well-formed, `size ≤ Φ.size`, `IsNonneg` constants,
and formal polynomial equal to `higherEnvelope Φ.formalPoly`. -/
theorem pruneHigherEnv_spec {N : Nat} (Φ : TropMaxRecipCirc N) (hWF : Φ.WellFormed)
    (hConsts : Φ.ConstsSatisfy TropMaxRat.IsNonneg) :
    (pruneHigherEnv Φ).WellFormed ∧
    (pruneHigherEnv Φ).size ≤ Φ.size ∧
    (pruneHigherEnv Φ).ConstsSatisfy TropMaxRat.IsNonneg ∧
    (pruneHigherEnv Φ).formalPoly = higherEnvelope Φ.formalPoly := by
  let st0 : PruneEnvState N := ⟨[], [], []⟩
  have hst0 : PruneEnvInv st0 :=
    ⟨rfl, le_refl 0, fun _ h => False.elim (Nat.not_lt_zero _ h),
      (fun _ h => by simp [st0] at h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  have hst := foldl_pruneStep_inv Φ.gates st0 hst0 (fun j hj => by simpa [st0] using hWF.2 j hj) hConsts.2
  have horig : (Φ.gates.foldl pruneStep st0).orig = formalPolyRecipGates Φ.gates [] :=
    foldl_pruneStep_orig Φ.gates st0
  have hlen : (Φ.gates.foldl pruneStep st0).orig.length = Φ.gates.length := by
    rw [horig, formalPolyRecipGates_length, List.length_nil, Nat.zero_add]
  have hw_val : Φ.output.valid (Φ.gates.foldl pruneStep st0).orig.length = true := by
    rw [hlen]; exact hWF.1
  obtain ⟨hout_v, hout_C, hout_env⟩ := mapPruneWire_spec hst hw_val hConsts.1
  refine ⟨⟨hout_v, hst.2.2.1⟩, ?_, ⟨hout_C, hst.2.2.2.1⟩, ?_⟩
  · change (Φ.gates.foldl pruneStep st0).acc.length ≤ Φ.gates.length
    rw [← hlen]; exact hst.2.1
  · change (mapPruneWire _ Φ.output).formalPoly _ = higherEnvelope (Φ.output.formalPoly _)
    rw [← horig]; exact hout_env.symm

/-- **TR20-178 Theorem 3 (`trop_max_homog_theorem3`):**
Every well-formed `(max, +, -x_i)` circuit `Φ` of size `s` with nonnegative constants computing a
homogeneous non-Laurent `(max, +)` polynomial `P` of degree `m` on `ℚ_{\ge 0}^N` can be
simulated on `ℚ_{\ge 0}^N` by a well-formed reciprocal-free `(max, +)` circuit `Ψ` of size
`≤ 85 * N * s^2` (`1 ≤ N`, or `≤ 85 * N * s^2 + 12 * s` in general). -/
theorem trop_max_homog_theorem3 {N : Nat} (Φ : TropMaxRecipCirc N) (hWF : Φ.WellFormed)
    (hConsts : Φ.ConstsSatisfy TropMaxRat.IsNonneg)
    (P : LaurentPoly TropMaxRat N) (m : Nat)
    (hP_nl : P.IsNonLaurent) (hP_nn : ∀ a ∈ P.supp, (P.coeff a).IsNonneg)
    (hP_hom : ∀ a ∈ P.supp, a.totalDeg = (m : Int))
    (heval : ∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
      evalRecipCirc Φ (tropMaxVec x) (tropMaxNegVec x) = P.evalNonNeg (tropMaxVec x)) :
    ∃ Ψ : TropMaxCirc N,
      Ψ.WellFormed ∧ Ψ.size ≤ 85 * N * Φ.size ^ 2 + 12 * Φ.size ∧
      (1 ≤ N → Ψ.size ≤ 85 * N * Φ.size ^ 2) ∧
      (Φ.size = 0 → Ψ.size = 0) ∧
      Ψ.ConstsSatisfy TropMaxRat.IsNonneg ∧
      (∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
        evalPlusMulCirc Ψ (tropMaxVec x) = P.evalNonNeg (tropMaxVec x)) := by
  by_cases hP_ne : P.supp.Nonempty
  · have hQ_nn := formalPoly_constsNonneg_max Φ hConsts
    have heval_Q : ∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
        Φ.formalPoly.eval (tropMaxVec x) (tropMaxNegVec x) = P.evalNonNeg (tropMaxVec x) := by
      intro x hx
      rw [← evalRecipCirc_eq_formalPoly_eval Φ (tropMaxVec_mul_neg x)]
      exact heval x hx
    obtain ⟨hHE_nl, _, _, hHE_eval⟩ := lemma4_higherEnvelope Φ.formalPoly P m
      hQ_nn hP_nl hP_nn hP_hom hP_ne heval_Q
    obtain ⟨hP_WF, hP_sz, hP_C, hP_fp⟩ := pruneHigherEnv_spec Φ hWF hConsts
    have hNL : (pruneHigherEnv Φ).formalPoly.IsNonLaurent := by rw [hP_fp]; exact hHE_nl
    obtain ⟨Ψ, hΨ_WF, hsz, hszN, hsz0, hΨ_C, hΨ_fp⟩ :=
      lemma3_nonLaurent_elim (pruneHigherEnv Φ) hP_WF hNL TropMaxRat.IsNonneg
        (show TropMaxRat.IsNonneg 0 from trivial) (le_refl 0) hP_C
    have hpow : (pruneHigherEnv Φ).size ^ 2 ≤ Φ.size ^ 2 := by rw [pow_two, pow_two]; exact Nat.mul_le_mul hP_sz hP_sz
    have hsz' : Ψ.size ≤ 85 * N * Φ.size ^ 2 + 12 * Φ.size := by
      calc Ψ.size ≤ 85 * N * (pruneHigherEnv Φ).size ^ 2 + 12 * (pruneHigherEnv Φ).size := hsz
        _ ≤ 85 * N * Φ.size ^ 2 + 12 * Φ.size :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hpow) (Nat.mul_le_mul_left _ hP_sz)
    have hszN' : 1 ≤ N → Ψ.size ≤ 85 * N * Φ.size ^ 2 := fun hN =>
      le_trans (hszN hN) (Nat.mul_le_mul_left _ hpow)
    have hsz0' : Φ.size = 0 → Ψ.size = 0 := fun hs0 => hsz0 (by omega)
    refine ⟨Ψ, hΨ_WF, hsz', hszN', hsz0', hΨ_C, fun x hx => ?_⟩
    rw [evalPlusMulCirc_eq_formalPoly_evalNonNeg Ψ (tropMaxVec x), hΨ_fp, hP_fp]
    exact hHE_eval x hx
  · have hP0 : P = LaurentPoly.zero TropMaxRat N := by
      ext a; rw [LaurentPoly.zero]; exact not_not.mp fun hne => hP_ne ⟨a, (P.mem_supp_iff a).mpr hne⟩
    subst hP0
    refine ⟨⟨[], .const .bot⟩, ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩,
      Nat.zero_le _, fun _ => Nat.zero_le _, fun _ => rfl, ⟨trivial, fun _ h => by cases h⟩,
      fun x _ => by simp [evalPlusMulCirc, PlusMulWire.eval, LaurentPoly.evalNonNeg, LaurentPoly.zero]; rfl⟩

/-- Constant-stripping semiring homomorphism `TropMinRat →+* TropMinRat` (`top ↦ top`, `fin _ ↦ fin 0`). -/
def stripCoeffMin : TropMinRat →+* TropMinRat where
  toFun | .top => .top | .fin _ => .fin 0
  map_one' := rfl
  map_mul' a b := by
    cases a <;> cases b <;> first | rfl | (change TropMinRat.fin 0 = TropMinRat.fin (0 + 0); simp)
  map_zero' := rfl
  map_add' a b := by cases a <;> cases b <;> rfl

/-- Constant-stripping semiring homomorphism `TropMaxRat →+* TropMaxRat` (`bot ↦ bot`, `fin _ ↦ fin 0`). -/
def stripCoeffMax : TropMaxRat →+* TropMaxRat where
  toFun | .bot => .bot | .fin _ => .fin 0
  map_one' := rfl
  map_mul' a b := by
    cases a <;> cases b <;> first | rfl | (change TropMaxRat.fin 0 = TropMaxRat.fin (0 + 0); simp)
  map_zero' := rfl
  map_add' a b := by cases a <;> cases b <;> rfl

/-- `stripCoeffMin a = 0 ↔ a = 0`. -/
@[simp] theorem stripCoeffMin_eq_zero_iff (a : TropMinRat) : stripCoeffMin a = 0 ↔ a = 0 := by
  cases a <;> constructor <;> intro h <;> first | rfl | cases h

/-- `stripCoeffMax a = 0 ↔ a = 0`. -/
@[simp] theorem stripCoeffMax_eq_zero_iff (a : TropMaxRat) : stripCoeffMax a = 0 ↔ a = 0 := by
  cases a <;> constructor <;> intro h <;> first | rfl | cases h

/-- Map coefficients of a `LaurentPoly S₁ N` via a zero-preserving semiring homomorphism
with zero-kernel `f a = 0 ↔ a = 0`. -/
def mapPolyHom {S₁ S₂ : Type*} [CommSemiring S₁] [CommSemiring S₂] (f : S₁ →+* S₂)
    (hf0 : ∀ a, f a = 0 ↔ a = 0) {N : Nat} (P : LaurentPoly S₁ N) : LaurentPoly S₂ N where
  supp := P.supp
  coeff m := f (P.coeff m)
  mem_supp_iff m := by rw [P.mem_supp_iff, not_iff_not]; exact (hf0 (P.coeff m)).symm

/-- Mapping `PlusMulWire` constants via `f`. -/
def mapPlusMulWire {S₁ S₂ : Type*} {N : Nat} (f : S₁ → S₂) : PlusMulWire S₁ N → PlusMulWire S₂ N
  | .const c => .const (f c) | .var i => .var i | .gate idx => .gate idx

/-- Mapping `PlusMulGate` constants via `f`. -/
def mapPlusMulGate {S₁ S₂ : Type*} {N : Nat} (f : S₁ → S₂) : PlusMulGate S₁ N → PlusMulGate S₂ N
  | .add l r => .add (mapPlusMulWire f l) (mapPlusMulWire f r)
  | .mul l r => .mul (mapPlusMulWire f l) (mapPlusMulWire f r)

/-- Mapping `PlusMulCirc` constants via `f`. -/
def mapPlusMulCirc {S₁ S₂ : Type*} {N : Nat} (f : S₁ → S₂) (C : PlusMulCirc S₁ N) :
    PlusMulCirc S₂ N :=
  ⟨C.gates.map (mapPlusMulGate f), mapPlusMulWire f C.output⟩

/-- Mapping `PlusMulCirc` preserves `WellFormed`, `size`, and transforms `formalPoly` by `mapPolyHom`. -/
theorem mapPlusMulCirc_spec {S₁ S₂ : Type*} [CommSemiring S₁] [DecidableEq S₁] [IsPosZeroSemiring S₁]
    [CommSemiring S₂] [DecidableEq S₂] [IsPosZeroSemiring S₂] (f : S₁ →+* S₂)
    (hf0 : ∀ a, f a = 0 ↔ a = 0) {N : Nat} (C : PlusMulCirc S₁ N) (hWF : C.WellFormed) :
    (mapPlusMulCirc f C).size = C.size ∧
    (mapPlusMulCirc f C).WellFormed ∧
    (mapPlusMulCirc f C).formalPoly = mapPolyHom f hf0 C.formalPoly := by
  have hwire_v : ∀ (b : Nat) (w : PlusMulWire S₁ N), (mapPlusMulWire f w).valid b = w.valid b :=
    fun _ w => by cases w <;> rfl
  have hgate_v : ∀ (b : Nat) (g : PlusMulGate S₁ N), (mapPlusMulGate f g).valid b = g.valid b :=
    fun _ g => by cases g <;> simp [mapPlusMulGate, PlusMulGate.valid, hwire_v]
  have hWF' : (mapPlusMulCirc f C).WellFormed :=
    ⟨by simpa [mapPlusMulCirc, hwire_v] using hWF.1, fun i hi => by
      simp only [mapPlusMulCirc, List.length_map] at hi
      simp only [mapPlusMulCirc, List.getElem_map, hgate_v]; exact hWF.2 i hi⟩
  have hw_fp : ∀ (acc : List (LaurentPoly S₁ N)) (w : PlusMulWire S₁ N),
      (mapPlusMulWire f w).formalPoly (acc.map (mapPolyHom f hf0)) = mapPolyHom f hf0 (w.formalPoly acc) := by
    intro acc w; cases w with
    | const c => ext m; by_cases hm : m = 0 <;> simp [mapPlusMulWire, PlusMulWire.formalPoly, mapPolyHom, hm]
    | var i => ext m; by_cases hm : m = LaurentMonom.unitMonom i <;>
        simp [mapPlusMulWire, PlusMulWire.formalPoly, LaurentPoly.var, mapPolyHom, hm]
    | gate idx => induction acc generalizing idx with
      | nil => ext m; simp [mapPlusMulWire, PlusMulWire.formalPoly, mapPolyHom, LaurentPoly.zero]
      | cons _ _ ih => cases idx with | zero => rfl | succ k => exact ih k
  have hgs_fp : ∀ (gs : List (PlusMulGate S₁ N)) (acc : List (LaurentPoly S₁ N)),
      formalPolyPlusMulGates (gs.map (mapPlusMulGate f)) (acc.map (mapPolyHom f hf0)) =
        (formalPolyPlusMulGates gs acc).map (mapPolyHom f hf0) := by
    intro gs; induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
        intro acc
        have hg_fp : (mapPlusMulGate f g).formalPoly (acc.map (mapPolyHom f hf0)) =
            mapPolyHom f hf0 (g.formalPoly acc) := by
          cases g with
          | add l r =>
              change ((mapPlusMulWire f l).formalPoly _).add ((mapPlusMulWire f r).formalPoly _) = _
              rw [hw_fp, hw_fp]; ext m; simp [mapPolyHom, PlusMulGate.formalPoly]
          | mul l r =>
              change ((mapPlusMulWire f l).formalPoly _).mul ((mapPlusMulWire f r).formalPoly _) = _
              rw [hw_fp, hw_fp]; ext m
              change ∑ p ∈ (l.formalPoly acc).supp, ∑ q ∈ (r.formalPoly acc).supp,
                  (if p + q = m then f ((l.formalPoly acc).coeff p) * f ((r.formalPoly acc).coeff q) else 0) =
                f (∑ p ∈ (l.formalPoly acc).supp, ∑ q ∈ (r.formalPoly acc).supp,
                  if p + q = m then (l.formalPoly acc).coeff p * (r.formalPoly acc).coeff q else 0)
              rw [map_sum]; refine Finset.sum_congr rfl fun p _ => ?_
              rw [map_sum]; refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
        simp only [List.map_cons, formalPolyPlusMulGates] at ih ⊢
        change formalPolyPlusMulGates (gs.map (mapPlusMulGate f))
            ((acc.map (mapPolyHom f hf0)) ++ [(mapPlusMulGate f g).formalPoly _]) = _
        rw [hg_fp, ← List.map_singleton, ← List.map_append]; exact ih (acc ++ [g.formalPoly acc])
  refine ⟨by simp [mapPlusMulCirc, PlusMulCirc.size], hWF', ?_⟩
  change (mapPlusMulWire f C.output).formalPoly (formalPolyPlusMulGates (C.gates.map _) []) = _
  rw [show ([] : List (LaurentPoly S₂ N)) = ([] : List (LaurentPoly S₁ N)).map (mapPolyHom f hf0) from rfl,
    hgs_fp, hw_fp]; rfl

/-- `mapPlusMulCirc` preserves `ConstsSatisfy P` whenever `∀ c, P (f c)`. -/
theorem mapPlusMulCirc_constsSat {S₁ S₂ : Type*} {N : Nat} (f : S₁ → S₂)
    (P : S₂ → Prop) (hP : ∀ c, P (f c)) (C : PlusMulCirc S₁ N) :
    (mapPlusMulCirc f C).ConstsSatisfy P := by
  have hw : ∀ w : PlusMulWire S₁ N, (mapPlusMulWire f w).ConstsSatisfy P
    | .const _ => hP _ | .var _ => trivial | .gate _ => trivial
  refine ⟨hw C.output, fun g hg => ?_⟩
  rcases List.mem_map.mp hg with ⟨g₀, _, rfl⟩
  cases g₀ with
  | add l r => exact ⟨hw l, hw r⟩
  | mul l r => exact ⟨hw l, hw r⟩

/-- Constant-stripped `(min, +)` circuit keeps computing `0`-constant `P` on `ℚ_{\ge 0}^N`. -/
theorem stripConstsMin_sound {N : Nat} (Φ : TropMinCirc N) (hWF : Φ.WellFormed)
    (hC : Φ.ConstsSatisfy TropMinRat.IsNonneg) (P : LaurentPoly TropMinRat N) (hP_nl : P.IsNonLaurent)
    (hP_zero : ∀ a ∈ P.supp, P.coeff a = .fin 0)
    (heval : ∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
      evalPlusMulCirc Φ (tropMinVec x) = P.evalNonNeg (tropMinVec x)) :
    (mapPlusMulCirc stripCoeffMin Φ).size = Φ.size ∧
    (mapPlusMulCirc stripCoeffMin Φ).WellFormed ∧
    (mapPlusMulCirc stripCoeffMin Φ).ConstsSatisfy (fun c => c = .top ∨ c = .fin 0) ∧
    (∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
      evalPlusMulCirc (mapPlusMulCirc stripCoeffMin Φ) (tropMinVec x) = P.evalNonNeg (tropMinVec x)) := by
  have hQ_nn := formalPoly_constsNonneg_plusMulMin Φ hC
  obtain ⟨hsz, hWF', hfp⟩ := mapPlusMulCirc_spec stripCoeffMin stripCoeffMin_eq_zero_iff Φ hWF
  have hc0 : (mapPlusMulCirc stripCoeffMin Φ).ConstsSatisfy (fun c => c = .top ∨ c = .fin 0) :=
    mapPlusMulCirc_constsSat stripCoeffMin _ (fun c => by cases c <;> simp [stripCoeffMin]) Φ
  refine ⟨hsz, hWF', hc0, fun x hx => ?_⟩
  rw [evalPlusMulCirc_eq_formalPoly_evalNonNeg _ (tropMinVec x), hfp]
  have hev_Φ : Φ.formalPoly.evalNonNeg (tropMinVec x) = P.evalNonNeg (tropMinVec x) := by
    rw [← evalPlusMulCirc_eq_formalPoly_evalNonNeg Φ (tropMinVec x)]; exact heval x hx
  have hle1 : tropMinLe ((mapPolyHom stripCoeffMin stripCoeffMin_eq_zero_iff Φ.formalPoly).evalNonNeg
      (tropMinVec x)) (P.evalNonNeg (tropMinVec x)) := by
    rw [← hev_Φ]; unfold LaurentPoly.evalNonNeg
    refine tropMin_le_sum_of_forall Φ.formalPoly.supp _ _ fun b hb => ?_
    have htm := tropMin_mem_le_evalNonNeg (mapPolyHom stripCoeffMin stripCoeffMin_eq_zero_iff Φ.formalPoly)
      (tropMinVec x) (hb : b ∈ _)
    refine tropMinLe_trans htm ?_
    rw [evalNonNegMonom_tropMin x (Φ.formalPoly_isNonLaurent b hb)]
    have hnz := (Φ.formalPoly.mem_supp_iff b).mp hb; have hnn := hQ_nn b hb
    cases hcb : Φ.formalPoly.coeff b with
    | top => exact False.elim (hnz hcb)
    | fin cb =>
        rw [hcb] at hnn; dsimp [TropMinRat.IsNonneg] at hnn
        simp only [mapPolyHom, hcb, stripCoeffMin]
        change tropMinLe (.fin (0 + innerProd b x)) (.fin (cb + innerProd b x))
        simp only [tropMinLe]; linarith
  have hle2 : tropMinLe (P.evalNonNeg (tropMinVec x))
      ((mapPolyHom stripCoeffMin stripCoeffMin_eq_zero_iff Φ.formalPoly).evalNonNeg (tropMinVec x)) := by
    conv_rhs => unfold LaurentPoly.evalNonNeg
    refine tropMin_le_sum_of_forall Φ.formalPoly.supp _ _ fun b hb => ?_
    rw [evalNonNegMonom_tropMin x (Φ.formalPoly_isNonLaurent b hb)]
    have hnz := (Φ.formalPoly.mem_supp_iff b).mp hb; have hnn := hQ_nn b hb
    cases hcb : Φ.formalPoly.coeff b with
    | top => exact False.elim (hnz hcb)
    | fin cb =>
        rw [hcb] at hnn; dsimp [TropMinRat.IsNonneg] at hnn
        simp only [mapPolyHom, hcb, stripCoeffMin]
        change tropMinLe (P.evalNonNeg (tropMinVec x)) (.fin (0 + innerProd b x)); rw [_root_.zero_add]
        cases hpx : P.evalNonNeg (tropMinVec x) with
        | top =>
            have htm := tropMin_mem_le_evalNonNeg Φ.formalPoly (tropMinVec x) hb
            rw [hev_Φ.trans hpx, hcb, evalNonNegMonom_tropMin x (Φ.formalPoly_isNonLaurent b hb)] at htm
            exact False.elim htm
        | fin pval =>
            simp only [tropMinLe]; by_contra hlt
            have hdelta : 0 < pval - innerProd b x := by linarith
            let r : ℚ := (1 + cb) / (pval - innerProd b x)
            have hr_pos : 0 < r := div_pos (by linarith) hdelta
            let rx : Fin N → ℚ := fun i => r * x i
            have hrx : ∀ i, 0 ≤ rx i := fun i => mul_nonneg (le_of_lt hr_pos) (hx i)
            have hP_ne : P.supp.Nonempty := by
              by_contra hpe
              have hp0 : P.evalNonNeg (tropMinVec x) = .top := by
                unfold LaurentPoly.evalNonNeg; rw [Finset.not_nonempty_iff_eq_empty.mp hpe, Finset.sum_empty]; rfl
              rw [hp0] at hpx; cases hpx
            have hP_scale : P.evalNonNeg (tropMinVec rx) = TropMinRat.fin (r * pval) := by
              obtain ⟨a₀, ha₀, hattain⟩ := tropMin_sum_eq_mem_of_nonempty P.supp hP_ne
                (fun a => P.coeff a * LaurentPoly.evalNonNegMonom (tropMinVec x) a)
              have ha0_eq : innerProd a₀ x = pval := by
                have h1' : P.evalNonNeg (tropMinVec x) = .fin (innerProd a₀ x) := by
                  unfold LaurentPoly.evalNonNeg
                  rw [hattain, hP_zero a₀ ha₀, evalNonNegMonom_tropMin x (hP_nl a₀ ha₀),
                    show (.fin 0 : TropMinRat) = 1 from rfl, _root_.one_mul]
                injection (h1'.symm.trans hpx)
              have h1 : tropMinLe (TropMinRat.fin (r * pval)) (P.evalNonNeg (tropMinVec rx)) := by
                refine tropMin_le_sum_of_forall P.supp _ _ fun a ha => ?_
                rw [hP_zero a ha, evalNonNegMonom_tropMin rx (hP_nl a ha), innerProd_smul]
                have ha_ge : pval ≤ innerProd a x := by
                  have htm := tropMin_mem_le_evalNonNeg P (tropMinVec x) ha
                  rw [hpx, hP_zero a ha, evalNonNegMonom_tropMin x (hP_nl a ha),
                    show (.fin 0 : TropMinRat) = 1 from rfl, _root_.one_mul] at htm
                  simpa [tropMinLe] using htm
                change r * pval ≤ 0 + r * innerProd a x; linarith [mul_le_mul_of_nonneg_left ha_ge (le_of_lt hr_pos)]
              have h2 := tropMin_mem_le_evalNonNeg P (tropMinVec rx) ha₀
              rw [hP_zero a₀ ha₀, evalNonNegMonom_tropMin rx (hP_nl a₀ ha₀), innerProd_smul, ha0_eq,
                show (.fin 0 : TropMinRat) = 1 from rfl, _root_.one_mul] at h2
              exact tropMinLe_antisymm h2 h1
            have hQ_scale := tropMin_mem_le_evalNonNeg Φ.formalPoly (tropMinVec rx) hb
            rw [hcb, evalNonNegMonom_tropMin rx (Φ.formalPoly_isNonLaurent b hb), innerProd_smul,
              ← evalPlusMulCirc_eq_formalPoly_evalNonNeg Φ, heval rx hrx, hP_scale] at hQ_scale
            change r * pval ≤ cb + r * innerProd b x at hQ_scale
            have hmc : r * (pval - innerProd b x) = 1 + cb := div_mul_cancel₀ _ (ne_of_gt hdelta); linarith
  exact tropMinLe_antisymm hle1 hle2

/-- Dualize a `{0, 1}`-exponent monomial `a ↦ 1 - a`. -/
def dualBoolMonom {N : Nat} (a : LaurentMonom N) : LaurentMonom N := ⟨fun i => 1 - a.exp i⟩

/-- Injectivity of `dualBoolMonom`. -/
theorem dualBoolMonom_injective {N : Nat} : Function.Injective (@dualBoolMonom N) := by
  intro a b h; ext i; have hi := congrFun (congrArg LaurentMonom.exp h) i
  dsimp [dualBoolMonom] at hi; omega

/-- Dual `0`-constant polynomial `P^*` on `{0, 1}^N`. -/
def dualBoolPoly (S : Type*) [MulZeroOneClass S] [DecidableEq S] [Nontrivial S] {N : Nat}
    (P : LaurentPoly S N) : LaurentPoly S N where
  supp := P.supp.image dualBoolMonom
  coeff b := if b ∈ P.supp.image dualBoolMonom then 1 else 0
  mem_supp_iff b := by
    by_cases h : b ∈ P.supp.image dualBoolMonom <;> simp [h, (one_ne_zero : (1 : S) ≠ 0)]

/-- Boolean-cube `0/1` exponent predicate with unit (`0`-tropical) coefficients. -/
def IsBoolCubeUnitPoly {S : Type*} [Zero S] [One S] {N : Nat} (P : LaurentPoly S N) : Prop :=
  (∀ a ∈ P.supp, ∀ i : Fin N, a.exp i = 0 ∨ a.exp i = 1) ∧ (∀ a ∈ P.supp, P.coeff a = 1)

/-- Sign-negating isomorphism `TropMaxRat → TropMinRat` (`bot ↦ top`, `fin q ↦ fin (-q)`). -/
def flipMaxToMin : TropMaxRat → TropMinRat | .bot => .top | .fin q => .fin (-q)

/-- Sign-negating isomorphism `TropMinRat → TropMaxRat` (`top ↦ bot`, `fin q ↦ fin (-q)`). -/
def flipMinToMax : TropMinRat → TropMaxRat | .top => .bot | .fin q => .fin (-q)

/-- `flipMaxToMin` sends `max` (`+`) to `min` (`+`). -/
theorem flipMaxToMin_add (a b : TropMaxRat) :
    flipMaxToMin (a + b) = flipMaxToMin a + flipMaxToMin b := by
  cases a with
  | bot => cases b <;> rfl
  | fin x => cases b with
    | bot => rfl
    | fin y =>
        change TropMinRat.fin (-max x y) = TropMinRat.fin (min (-x) (-y)); congr 1
        rcases le_total x y with h | h
        · rw [max_eq_right h, min_eq_right (neg_le_neg h)]
        · rw [max_eq_left h, min_eq_left (neg_le_neg h)]

/-- `flipMaxToMin` sends tropical `+` (`*`) to tropical `+` (`*`). -/
theorem flipMaxToMin_mul (a b : TropMaxRat) :
    flipMaxToMin (a * b) = flipMaxToMin a * flipMaxToMin b := by
  cases a with | bot => cases b <;> rfl | fin x => cases b with
    | bot => rfl | fin y => change TropMinRat.fin (-(x + y)) = TropMinRat.fin (-x + -y); congr 1; ring

/-- `flipMinToMax` sends `min` (`+`) to `max` (`+`). -/
theorem flipMinToMax_add (a b : TropMinRat) :
    flipMinToMax (a + b) = flipMinToMax a + flipMinToMax b := by
  cases a with
  | top => cases b <;> rfl
  | fin x => cases b with
    | top => rfl
    | fin y =>
        change TropMaxRat.fin (-min x y) = TropMaxRat.fin (max (-x) (-y)); congr 1
        rcases le_total x y with h | h
        · rw [min_eq_left h, max_eq_left (neg_le_neg h)]
        · rw [min_eq_right h, max_eq_right (neg_le_neg h)]

/-- `flipMinToMax` sends tropical `+` (`*`) to tropical `+` (`*`). -/
theorem flipMinToMax_mul (a b : TropMinRat) :
    flipMinToMax (a * b) = flipMinToMax a * flipMinToMax b := by
  cases a with | top => cases b <;> rfl | fin x => cases b with
    | top => rfl | fin y => change TropMaxRat.fin (-(x + y)) = TropMaxRat.fin (-x + -y); congr 1; ring

/-- Generic wire-flip map sending `var ↦ recipVar`, `gate ↦ gate`, and `const c ↦ const (fc c)`. -/
def flipWire {S₁ S₂ : Type*} {N : Nat} (fc : S₁ → S₂) : PlusMulWire S₁ N → RecipWire S₂ N
  | .const c => .const (fc c) | .var i => .recipVar i | .gate idx => .gate idx

/-- Dualize a `{0, 1}`-constant `(max, +)` wire to a `(min, +, -x_i)` wire (`var i ↦ recipVar i`). -/
def flipMaxWireToMin {N : Nat} : PlusMulWire TropMaxRat N → RecipWire TropMinRat N :=
  flipWire fun | .bot => .top | .fin _ => .fin 0

/-- Dualize a `{0, 1}`-constant `(min, +)` wire to a `(max, +, -x_i)` wire (`var i ↦ recipVar i`). -/
def flipMinWireToMax {N : Nat} : PlusMulWire TropMinRat N → RecipWire TropMaxRat N :=
  flipWire fun | .top => .bot | .fin _ => .fin 0

/-- Dualize a `PlusMulGate` to a `RecipGate`. -/
def flipGate {S₁ S₂ : Type*} {N : Nat} (fc : S₁ → S₂) : PlusMulGate S₁ N → RecipGate S₂ N
  | .add l r => .add (flipWire fc l) (flipWire fc r)
  | .mul l r => .mul (flipWire fc l) (flipWire fc r)

/-- Generic circuit-flip map `PlusMulCirc S₁ N → RecipCirc S₂ N`. -/
def flipCirc {S₁ S₂ : Type*} {N : Nat} (fc : S₁ → S₂) (C : PlusMulCirc S₁ N) : RecipCirc S₂ N where
  gates := C.gates.map (flipGate fc)
  output := flipWire fc C.output

/-- Dualize a `(max, +)` circuit to a `(min, +, -x_i)` circuit replacing `max ↦ min`, `x_i ↦ -x_i`,
clamping finite constants to `0` (`1`). -/
def flipMaxCircToMin {N : Nat} (C : TropMaxCirc N) : TropMinRecipCirc N :=
  flipCirc (fun | .bot => .top | .fin _ => .fin 0) C

/-- Dualize a `(min, +)` circuit to a `(max, +, -x_i)` circuit replacing `min ↦ max`, `x_i ↦ -x_i`,
clamping finite constants to `0` (`1`). -/
def flipMinCircToMax {N : Nat} (C : TropMinCirc N) : TropMaxRecipCirc N :=
  flipCirc (fun | .top => .bot | .fin _ => .fin 0) C

/-- Structural & evaluation specification for `flipCirc`. -/
theorem flipCirc_spec {S₁ S₂ : Type*} [CommSemiring S₁] [CommSemiring S₂] {N : Nat}
    (fc : S₁ → S₂) (φ : S₁ → S₂) (hadd : ∀ a b, φ (a + b) = φ a + φ b)
    (hmul : ∀ a b, φ (a * b) = φ a * φ b) (hzero : φ 0 = 0)
    (P₁ : S₁ → Prop) (P₂ : S₂ → Prop) (hfcP : ∀ c, P₂ (fc c)) (hfc_eq : ∀ c, P₁ c → fc c = φ c)
    (C : PlusMulCirc S₁ N) :
    (flipCirc fc C).size = C.size ∧
    (C.WellFormed → (flipCirc fc C).WellFormed) ∧
    (flipCirc fc C).ConstsSatisfy P₂ ∧
    (C.ConstsSatisfy P₁ → ∀ (x rx : Fin N → S₂) (vx : Fin N → S₁),
      (∀ i, rx i = φ (vx i)) →
      evalRecipCirc (flipCirc fc C) x rx = φ (evalPlusMulCirc C vx)) := by
  have hwf : C.WellFormed → (flipCirc fc C).WellFormed := fun hWF => by
    have hwv : ∀ (b : Nat) (w : PlusMulWire S₁ N), w.valid b = true → (flipWire fc w).valid b = true
      | _, .const _, _ => rfl | _, .var _, _ => rfl | _, .gate _, hw => hw
    refine ⟨by simp only [flipCirc, List.length_map]; exact hwv _ _ hWF.1, fun i hi => ?_⟩
    simp only [flipCirc, List.length_map] at hi; simp only [flipCirc, List.getElem_map]
    have hg := hWF.2 i hi
    rcases hg0 : C.gates[i] with ⟨l, r⟩ | ⟨l, r⟩ <;> {
      rw [hg0] at hg; simp only [PlusMulGate.valid, Bool.and_eq_true] at hg
      simp only [flipGate, RecipGate.valid, Bool.and_eq_true]; exact ⟨hwv _ _ hg.1, hwv _ _ hg.2⟩ }
  have hc2 : (flipCirc fc C).ConstsSatisfy P₂ := by
    have hwc : ∀ w : PlusMulWire S₁ N, (flipWire fc w).ConstsSatisfy P₂
      | .const _ => hfcP _ | .var _ => trivial | .gate _ => trivial
    refine ⟨hwc C.output, fun g hg => ?_⟩
    rcases List.mem_map.mp hg with ⟨g₀, _, rfl⟩
    rcases g₀ with ⟨l, r⟩ | ⟨l, r⟩ <;> exact ⟨hwc l, hwc r⟩
  refine ⟨by simp [flipCirc, RecipCirc.size, PlusMulCirc.size], hwf, hc2, fun hC x rx vx hvar => ?_⟩
  have hw : ∀ (vals : List S₁) (w : PlusMulWire S₁ N), w.ConstsSatisfy P₁ →
      (flipWire fc w).eval x rx (vals.map φ) = φ (w.eval vx vals) := by
    intro vals w hw1; cases w with
    | const c => exact hfc_eq c hw1
    | var i => exact hvar i
    | gate idx =>
        induction vals generalizing idx with
        | nil => simp [flipWire, RecipWire.eval, PlusMulWire.eval, List.getD, hzero]
        | cons _ _ ih => cases idx with | zero => rfl | succ k => exact ih k trivial
  have hgs : ∀ (gs : List (PlusMulGate S₁ N)) (acc : List S₁), (∀ g ∈ gs, g.ConstsSatisfy P₁) →
      evalRecipGates x rx (gs.map (flipGate fc)) (acc.map φ) = (evalPlusMulGates vx gs acc).map φ := by
    intro gs; induction gs with
    | nil => intro acc _; rfl
    | cons g gs ih =>
        intro acc hg1
        have hg0 := hg1 g List.mem_cons_self
        have hg_eq : (flipGate fc g).eval x rx (acc.map φ) = φ (g.eval vx acc) := by
          rcases g with ⟨l, r⟩ | ⟨l, r⟩ <;>
            simp only [flipGate, RecipGate.eval, PlusMulGate.eval, hadd, hmul, hw acc l hg0.1, hw acc r hg0.2]
        simp only [List.map_cons, evalRecipGates, List.foldl_cons, evalPlusMulGates] at ih ⊢
        change evalRecipGates x rx (gs.map (flipGate fc)) (acc.map φ ++ [_]) = _
        rw [hg_eq, ← List.map_singleton, ← List.map_append]
        exact ih (acc ++ [g.eval vx acc]) fun g' hg' => hg1 g' (List.mem_cons_of_mem g hg')
  unfold evalRecipCirc evalPlusMulCirc flipCirc; dsimp only
  rw [show ([] : List S₂) = ([] : List S₁).map φ from rfl, hgs C.gates [] hC.2]
  exact hw _ C.output hC.1

/-- Evaluation invariant for `flipMaxCircToMin` on `{0, 1}`-constant circuits. -/
theorem eval_flipMaxCircToMin {N : Nat} (C : TropMaxCirc N)
    (h01 : C.ConstsSatisfy (fun c => c = .bot ∨ c = .fin 0)) (x : Fin N → ℚ) :
    evalRecipCirc (flipMaxCircToMin C) (tropMinVec x) (tropMinNegVec x) =
      flipMaxToMin (evalPlusMulCirc C (tropMaxVec x)) :=
  (flipCirc_spec _ flipMaxToMin flipMaxToMin_add flipMaxToMin_mul rfl _ TropMinRat.IsNonneg
    (fun c => by cases c <;> simp [TropMinRat.IsNonneg])
    (fun c hc => by rcases hc with rfl | rfl <;> rfl) C).2.2.2
    h01 (tropMinVec x) (tropMinNegVec x) (tropMaxVec x) (fun _ => rfl)

/-- Evaluation invariant for `flipMinCircToMax` on `{0, 1}`-constant circuits. -/
theorem eval_flipMinCircToMax {N : Nat} (C : TropMinCirc N)
    (h01 : C.ConstsSatisfy (fun c => c = .top ∨ c = .fin 0)) (x : Fin N → ℚ) :
    evalRecipCirc (flipMinCircToMax C) (tropMaxVec x) (tropMaxNegVec x) =
      flipMinToMax (evalPlusMulCirc C (tropMinVec x)) :=
  (flipCirc_spec _ flipMinToMax flipMinToMax_add flipMinToMax_mul rfl _ TropMaxRat.IsNonneg
    (fun c => by cases c <;> simp [TropMaxRat.IsNonneg])
    (fun c hc => by rcases hc with rfl | rfl <;> rfl) C).2.2.2
    h01 (tropMaxVec x) (tropMaxNegVec x) (tropMinVec x) (fun _ => rfl)

/-- Length of `evalRecipGates x rx gs acc`. -/
theorem evalRecipGates_length {S : Type*} [CommSemiring S] {N : Nat} (x rx : Fin N → S) :
    ∀ (gs : List (RecipGate S N)) (acc : List S),
      (evalRecipGates x rx gs acc).length = acc.length + gs.length
  | [], _ => rfl
  | g :: gs, acc => by
      change (evalRecipGates x rx gs (acc ++ [g.eval x rx acc])).length = _
      rw [evalRecipGates_length]; simp; omega

/-- Chain tropical `+` (`mul`) gates computing `x_0 + ... + x_{k-1}` starting at wire index `base`. -/
def sumVarsPrefix {S : Type*} [One S] {N : Nat} (base : Nat) :
    (k : Nat) → k ≤ N → List (RecipGate S N) × RecipWire S N
  | 0, _ => ([], .const 1)
  | 1, hk => ([], .var ⟨0, hk⟩)
  | k + 2, hk =>
      let prev := sumVarsPrefix base (k + 1) (Nat.le_of_succ_le hk)
      (prev.1 ++ [.mul prev.2 (.var ⟨k + 1, hk⟩)], .gate (base + prev.1.length))

/-- Properties of `sumVarsPrefix`: gate validity, length `≤ k`, `{0, 1}` constants, and value `∑ i : Fin k, x i`. -/
theorem sumVarsPrefix_spec {S : Type*} [CommSemiring S] {N : Nat} (base : Nat)
    (P : S → Prop) (hP1 : P 1) :
    ∀ (k : Nat) (hk : k ≤ N),
      let res := sumVarsPrefix (S := S) base k hk
      (k = 0 → res.1.length = 0) ∧ (1 ≤ k → res.1.length = k - 1) ∧
      res.2.valid (base + res.1.length) = true ∧ res.2.ConstsSatisfy P ∧
      (∀ g ∈ res.1, g.ConstsSatisfy P) ∧
      (∀ (j : Nat) (hj : j < res.1.length), res.1[j].valid (base + j) = true) ∧
      (∀ (x rx : Fin N → S) (pre : List (RecipGate S N)), pre.length = base →
        res.2.eval x rx (evalRecipGates x rx (pre ++ res.1) []) =
          ∏ i : Fin k, x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)
  | 0, hk => ⟨fun _ => rfl, fun h => by omega, rfl, hP1, fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ _ _ _ => by simp [sumVarsPrefix, RecipWire.eval]⟩
  | 1, hk => ⟨fun h => by omega, fun _ => rfl, rfl, trivial, fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun x _ _ _ => by simp [sumVarsPrefix, RecipWire.eval, Fin.prod_univ_one]⟩
  | k + 2, hk => by
      have ih := sumVarsPrefix_spec (S := S) base P hP1 (k + 1) (Nat.le_of_succ_le hk)
      dsimp only at ih; obtain ⟨_, hlen1, hwv, hwC, hgC, hgv, heval⟩ := ih
      let prev := sumVarsPrefix (S := S) base (k + 1) (Nat.le_of_succ_le hk)
      refine ⟨fun h => by omega, fun _ => by simp [sumVarsPrefix, hlen1 (by omega)],
        by simp [sumVarsPrefix, RecipWire.valid], trivial, fun g hg => ?_, fun j hj => ?_,
        fun x rx pre hpre => ?_⟩
      · rcases List.mem_append.mp hg with h1 | h2
        · exact hgC g h1
        · rw [List.mem_singleton.mp h2]; exact ⟨hwC, trivial⟩
      · let gs' := prev.1 ++ [RecipGate.mul prev.2 (.var ⟨k + 1, hk⟩)]
        change j < gs'.length at hj; rw [List.length_append, List.length_singleton] at hj
        change gs'[j].valid (base + j) = true
        by_cases hlt : j < prev.1.length
        · rw [List.getElem_append_left hlt]; exact hgv j hlt
        · have hj_eq : j = prev.1.length := by omega
          subst hj_eq; dsimp only [gs']
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
          simp only [RecipGate.valid, Bool.and_eq_true]; exact ⟨hwv, rfl⟩
      · simp only [sumVarsPrefix]
        have hlen_pre : (evalRecipGates x rx (pre ++ prev.1) []).length = base + prev.1.length := by
          rw [evalRecipGates_length, List.length_nil, Nat.zero_add, List.length_append, hpre]
        have hf : evalRecipGates x rx ((pre ++ prev.1) ++ [RecipGate.mul prev.2 (.var ⟨k + 1, hk⟩)]) [] =
            evalRecipGates x rx (pre ++ prev.1) [] ++
              [(RecipGate.mul prev.2 (.var ⟨k + 1, hk⟩)).eval x rx (evalRecipGates x rx (pre ++ prev.1) [])] := by
          simp [evalRecipGates, List.foldl_append]
        change (evalRecipGates x rx (pre ++ (prev.1 ++ [_])) []).getD (base + prev.1.length) 0 = _
        rw [← List.append_assoc, hf, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), hlen_pre, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        change prev.2.eval x rx (evalRecipGates x rx (pre ++ prev.1) []) * x ⟨k + 1, hk⟩ = _
        rw [heval x rx pre hpre]; conv_rhs => rw [Fin.prod_univ_castSucc]
        rfl

/-- Appending `sumVarsPrefix` + `mul` preserves prefix wire values of `C`. -/
theorem evalRecipGates_prefix {S : Type*} [CommSemiring S] {N : Nat} (x rx : Fin N → S) :
    ∀ (gs : List (RecipGate S N)) (acc : List S) (i : Nat),
      i < acc.length → getElem? (evalRecipGates x rx gs acc) i = acc[i]?
  | [], _, _, _ => rfl
  | g :: gs, acc, i, hi => by
      have hi' : i < (acc ++ [g.eval x rx acc]).length := by rw [List.length_append, List.length_singleton]; omega
      exact (evalRecipGates_prefix x rx gs (acc ++ [g.eval x rx acc]) i hi').trans (List.getElem?_append_left hi)

/-- `PlusMulCirc TropMaxRat N` with `ConstsSatisfy IsNonneg` produces nonnegative coefficients. -/
theorem formalPoly_constsNonneg_plusMulMax {N : Nat} (C : TropMaxCirc N)
    (hP : C.ConstsSatisfy TropMaxRat.IsNonneg) :
    ∀ m ∈ C.formalPoly.supp, (C.formalPoly.coeff m).IsNonneg :=
  formalPoly_constsSat_plusMul TropMaxRat.IsNonneg (show TropMaxRat.IsNonneg 0 from trivial) (le_refl 0)
    (fun _ _ => tropMaxRat_isNonneg_add) (fun _ _ => tropMaxRat_isNonneg_mul) C hP

/-- Append a sum-of-variables prefix `(x_0 + ... + x_{N-1})` onto `Φ : RecipCirc S N`. -/
def appendSumVars {S : Type*} [CommSemiring S] {N : Nat} (Φ : RecipCirc S N) : RecipCirc S N :=
  if _hN : N = 0 then Φ
  else
    let res := sumVarsPrefix (S := S) Φ.gates.length N (le_refl N)
    ⟨Φ.gates ++ res.1 ++ [.mul res.2 Φ.output], .gate (Φ.gates.length + res.1.length)⟩

/-- Specification of `appendSumVars Φ`: well-formed, `size ≤ N + Φ.size`, `ConstsSatisfy P`,
and evaluates to `(∏ i, x i) * evalRecipCirc Φ x rx`. -/
theorem appendSumVars_spec {S : Type*} [CommSemiring S] {N : Nat} (Φ : RecipCirc S N)
    (hWF : Φ.WellFormed) (P : S → Prop) (hP1 : P 1) (hC : Φ.ConstsSatisfy P) :
    (appendSumVars Φ).WellFormed ∧ (appendSumVars Φ).size ≤ N + Φ.size ∧
    (appendSumVars Φ).ConstsSatisfy P ∧
    (∀ x rx : Fin N → S, evalRecipCirc (appendSumVars Φ) x rx =
      (∏ i : Fin N, x i) * evalRecipCirc Φ x rx) := by
  by_cases hN : N = 0
  · subst hN; simp only [appendSumVars, ↓reduceDIte]; exact ⟨hWF, by simp, hC, fun x rx => by simp⟩
  · have hNpos : 1 ≤ N := Nat.pos_of_ne_zero hN
    let res := sumVarsPrefix (S := S) Φ.gates.length N (le_refl N)
    obtain ⟨_, hlen1, hwv, hwC, hgC, hgv, heval⟩ :=
      sumVarsPrefix_spec (S := S) Φ.gates.length P hP1 N (le_refl N)
    have hlen_res : res.1.length = N - 1 := hlen1 hNpos
    have happ_eq : appendSumVars Φ =
        ⟨Φ.gates ++ res.1 ++ [.mul res.2 Φ.output], .gate (Φ.gates.length + res.1.length)⟩ := by
      simp [appendSumVars, hN, res]
    have hWF' : (appendSumVars Φ).WellFormed := by
      rw [happ_eq]; refine ⟨by simp [RecipWire.valid], fun i hi => ?_⟩
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hi1 : i < Φ.gates.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi1]; exact hWF.2 i hi1
      · by_cases hi2 : i < Φ.gates.length + res.1.length
        · have hj : i - Φ.gates.length < res.1.length := by omega
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
          simpa [show Φ.gates.length + (i - Φ.gates.length) = i by omega] using hgv (i - Φ.gates.length) hj
        · have hi_eq : i = Φ.gates.length + res.1.length := by omega
          subst hi_eq
          simp only [List.getElem_append_right (show (Φ.gates ++ res.1).length ≤ Φ.gates.length + res.1.length
            by simp), List.length_append, Nat.sub_self, List.getElem_cons_zero, RecipGate.valid,
            Bool.and_eq_true]
          exact ⟨hwv, recipWire_valid_mono (by omega) hWF.1⟩
    have hC' : (appendSumVars Φ).ConstsSatisfy P := by
      rw [happ_eq]; refine ⟨trivial, fun g hg => ?_⟩
      rcases List.mem_append.mp hg with h1 | h2
      · rcases List.mem_append.mp h1 with hΦ | hres
        · exact hC.2 g hΦ
        · exact hgC g hres
      · rw [List.mem_singleton.mp h2]; exact ⟨hwC, hC.1⟩
    refine ⟨hWF', by rw [happ_eq]; simp [RecipCirc.size, hlen_res]; omega, hC', fun x rx => ?_⟩
    rw [happ_eq]; unfold evalRecipCirc; dsimp only
    have hlen_pre : (evalRecipGates x rx (Φ.gates ++ res.1) []).length = Φ.gates.length + res.1.length := by
      rw [evalRecipGates_length, List.length_nil, Nat.zero_add, List.length_append]
    have hfold : evalRecipGates x rx (Φ.gates ++ res.1 ++ [RecipGate.mul res.2 Φ.output]) [] =
        evalRecipGates x rx (Φ.gates ++ res.1) [] ++
          [res.2.eval x rx (evalRecipGates x rx (Φ.gates ++ res.1) []) *
            Φ.output.eval x rx (evalRecipGates x rx (Φ.gates ++ res.1) [])] := by
      simp [evalRecipGates, List.foldl_append]; rfl
    have hlast : (RecipWire.gate (Φ.gates.length + res.1.length)).eval x rx
        (evalRecipGates x rx (Φ.gates ++ res.1 ++ [RecipGate.mul res.2 Φ.output]) []) =
        res.2.eval x rx (evalRecipGates x rx (Φ.gates ++ res.1) []) *
          Φ.output.eval x rx (evalRecipGates x rx (Φ.gates ++ res.1) []) := by
      rw [hfold, RecipWire.eval, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        hlen_pre, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    have hΦ_eq : Φ.output.eval x rx (evalRecipGates x rx (Φ.gates ++ res.1) []) =
        Φ.output.eval x rx (evalRecipGates x rx Φ.gates []) := by
      cases hw : Φ.output with
      | const _ => rfl | var _ => rfl | recipVar _ => rfl
      | gate idx =>
          have hidx : idx < (evalRecipGates x rx Φ.gates []).length := by
            rw [evalRecipGates_length, List.length_nil, Nat.zero_add]
            have hv := hWF.1; rw [hw] at hv; exact of_decide_eq_true hv
          simp only [RecipWire.eval, List.getD_eq_getElem?_getD,
            show evalRecipGates x rx (Φ.gates ++ res.1) [] = evalRecipGates x rx res.1
              (evalRecipGates x rx Φ.gates []) from List.foldl_append]
          rw [evalRecipGates_prefix x rx res.1 _ idx hidx]
    rw [hlast, heval x rx Φ.gates rfl, hΦ_eq]

/-- Shared quadratic size bound helper for Corollaries `2` and `3`: `s₁ ≤ N + s` yields
`85 * N * s₁^2 + 12 * s₁ ≤ 170 * N * s^2 + 170 * N^3 + 12 * s + 12 * N`. -/
theorem dual_size_quad_bound (N s s₁ : Nat) (hs : s₁ ≤ N + s) :
    85 * N * s₁ ^ 2 + 12 * s₁ ≤ 170 * N * s ^ 2 + 170 * N ^ 3 + 12 * s + 12 * N ∧
    (1 ≤ N → ∀ t : Nat, t ≤ 85 * N * s₁ ^ 2 → t ≤ 170 * N * s ^ 2 + 170 * N ^ 3) := by
  have hsq : s₁ ^ 2 ≤ 2 * s ^ 2 + 2 * N ^ 2 := by
    rw [pow_two, pow_two, pow_two]
    have h2nc : 2 * N * s ≤ N * N + s * s := by zify; nlinarith [sq_nonneg ((N : Int) - (s : Int))]
    exact le_trans (Nat.mul_le_mul hs hs) (by linarith)
  have hmul : 85 * N * s₁ ^ 2 ≤ 170 * N * s ^ 2 + 170 * N ^ 3 := calc
    85 * N * s₁ ^ 2 ≤ 85 * N * (2 * s ^ 2 + 2 * N ^ 2) := Nat.mul_le_mul_left _ hsq
    _ = 170 * N * s ^ 2 + 170 * N ^ 3 := by ring
  exact ⟨by omega, fun _ _ ht => le_trans ht hmul⟩

/-- Shared inner-product identity for `dualBoolMonom a`: `⟨1 - a, x⟩ = ∑ x - ⟨a, x⟩`. -/
theorem innerProd_dualBoolMonom {N : Nat} (a : LaurentMonom N) (x : Fin N → ℚ) :
    innerProd (dualBoolMonom a) x = (∑ i : Fin N, x i) - innerProd a x := by
  unfold innerProd dualBoolMonom
  simp only [Int.cast_sub, Int.cast_one, sub_mul, one_mul, Finset.sum_sub_distrib]

/-- **TR20-178 Corollary 2 (`trop_corollary2_dual_max_to_min`):**
If a Boolean-cube polynomial `P(x) = max_{a ∈ A} ⟨a, x⟩` (`A ⊆ {0, 1}^N`, zero constants) is
computed on `ℚ_{\ge 0}^N` by a `(max, +)` circuit `C` of size `s` with nonnegative constants,
then its dual `P^*(x) = min_{a ∈ A} ⟨1 - a, x⟩` is computed by a `(min, +, -x_i)` circuit of
size `≤ N + s` and by a reciprocal-free `(min, +)` circuit of size
`≤ 170 * N * s^2 + 170 * N^3 + 12 * s + 12 * N` (`1 ≤ N → ≤ 170 * N * s^2 + 170 * N^3`). -/
theorem trop_corollary2_dual_max_to_min {N : Nat} (C : TropMaxCirc N) (hWF : C.WellFormed)
    (hConsts : C.ConstsSatisfy TropMaxRat.IsNonneg) (P : LaurentPoly TropMaxRat N)
    (hP_01 : IsBoolCubeUnitPoly P)
    (heval : ∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
      evalPlusMulCirc C (tropMaxVec x) = P.evalNonNeg (tropMaxVec x)) :
    let P_min_stub : LaurentPoly TropMinRat N :=
      ⟨P.supp, fun m => if m ∈ P.supp then 1 else 0, by
        intro m; by_cases h : m ∈ P.supp <;> simp [h, (one_ne_zero : (1 : TropMinRat) ≠ 0)]⟩
    let P_star : LaurentPoly TropMinRat N := dualBoolPoly TropMinRat P_min_stub
    (∃ Φ_star : TropMinRecipCirc N, Φ_star.WellFormed ∧ Φ_star.size ≤ N + C.size ∧
      Φ_star.ConstsSatisfy TropMinRat.IsNonneg ∧
      (∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
        evalRecipCirc Φ_star (tropMinVec x) (tropMinNegVec x) = P_star.evalNonNeg (tropMinVec x))) ∧
    (∃ Ψ_star : TropMinCirc N, Ψ_star.WellFormed ∧
      Ψ_star.size ≤ 170 * N * C.size ^ 2 + 170 * N ^ 3 + 12 * C.size + 12 * N ∧
      (1 ≤ N → Ψ_star.size ≤ 170 * N * C.size ^ 2 + 170 * N ^ 3) ∧
      Ψ_star.ConstsSatisfy TropMinRat.IsNonneg ∧
      (∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
        evalPlusMulCirc Ψ_star (tropMinVec x) = P_star.evalNonNeg (tropMinVec x))) := by
  let P_min_stub : LaurentPoly TropMinRat N := ⟨P.supp, fun m => if m ∈ P.supp then 1 else 0,
    fun m => by by_cases h : m ∈ P.supp <;> simp [h, (one_ne_zero : (1 : TropMinRat) ≠ 0)]⟩
  let P_star : LaurentPoly TropMinRat N := dualBoolPoly TropMinRat P_min_stub
  have hP_nl : P.IsNonLaurent := fun a ha i => by rcases hP_01.1 a ha i with h0 | h1 <;> omega
  have hPstar_nl : P_star.IsNonLaurent := fun b hb i => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hb : b ∈ P.supp.image dualBoolMonom)
    rcases hP_01.1 a ha i with h0 | h1 <;> simp [dualBoolMonom, *]
  have hPstar_nn : ∀ b ∈ P_star.supp, (P_star.coeff b).IsNonneg := fun b hb => by
    dsimp [P_star, dualBoolPoly, P_min_stub] at hb ⊢; simp [hb, TropMinRat.IsNonneg]
  let C_strip := mapPlusMulCirc stripCoeffMax C
  have hCs_spec := mapPlusMulCirc_spec stripCoeffMax stripCoeffMax_eq_zero_iff C hWF
  have hCs_01 : C_strip.ConstsSatisfy (fun c => c = .bot ∨ c = .fin 0) :=
    mapPlusMulCirc_constsSat stripCoeffMax _ (fun c => by cases c <;> simp [stripCoeffMax]) C
  have hCs_fp_eq : C_strip.formalPoly = C.formalPoly := by
    have hQ_nn := formalPoly_constsNonneg_plusMulMax C hConsts
    have hC0 := heval (fun _ => 0) (fun _ => le_refl 0); rw [evalPlusMulCirc_eq_formalPoly_evalNonNeg] at hC0
    rw [show C_strip.formalPoly = mapPolyHom stripCoeffMax stripCoeffMax_eq_zero_iff C.formalPoly from hCs_spec.2.2]
    ext m; by_cases hm : m ∈ C.formalPoly.supp
    · have hmnz := (C.formalPoly.mem_supp_iff m).mp hm; have hmnn := hQ_nn m hm
      cases hc : C.formalPoly.coeff m with
      | bot => exact False.elim (hmnz hc)
      | fin cm =>
          rw [hc] at hmnn; dsimp [TropMaxRat.IsNonneg] at hmnn
          have hle := tropMax_mem_le_evalNonNeg C.formalPoly (tropMaxVec (fun _ => 0)) hm
          rw [hc, evalNonNegMonom_tropMax _ (C.formalPoly_isNonLaurent m hm), hC0] at hle
          by_cases hP_ne : P.supp.Nonempty
          · obtain ⟨a₀, ha₀⟩ := hP_ne
            have hP0 : P.evalNonNeg (tropMaxVec (fun _ => 0)) = .fin 0 := tropMaxLe_antisymm
              (tropMax_sum_le_of_forall P.supp _ _ fun a ha => by
                rw [hP_01.2 a ha, evalNonNegMonom_tropMax _ (hP_nl a ha), _root_.one_mul]
                simp [innerProd, tropMaxLe])
              (by have h2 := tropMax_mem_le_evalNonNeg P (tropMaxVec (fun _ => 0)) ha₀
                  rw [hP_01.2 a₀ ha₀, evalNonNegMonom_tropMax _ (hP_nl a₀ ha₀), _root_.one_mul] at h2
                  simpa [innerProd] using h2)
            rw [hP0] at hle; change cm + innerProd m (fun _ => 0) ≤ 0 at hle
            have hcm0 : cm ≤ 0 := by simpa [innerProd] using hle
            simp [mapPolyHom, hc, show cm = 0 by linarith, show stripCoeffMax (.fin 0) = .fin 0 from rfl]
          · have hP0 : P.evalNonNeg (tropMaxVec (fun _ => 0)) = .bot := by
              unfold LaurentPoly.evalNonNeg; rw [Finset.not_nonempty_iff_eq_empty.mp hP_ne, Finset.sum_empty]; rfl
            rw [hP0] at hle; exact False.elim hle
    · have hm0 : C.formalPoly.coeff m = 0 := not_not.mp (mt (C.formalPoly.mem_supp_iff m).mpr hm)
      simp only [mapPolyHom, hm0, map_zero]
  have hCs_eval : ∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
      evalPlusMulCirc C_strip (tropMaxVec x) = P.evalNonNeg (tropMaxVec x) := fun x hx => by
    rw [evalPlusMulCirc_eq_formalPoly_evalNonNeg, hCs_fp_eq, ← evalPlusMulCirc_eq_formalPoly_evalNonNeg]
    exact heval x hx
  let Φ_flip := flipMaxCircToMin C_strip
  have hfl_spec := flipCirc_spec (fun | TropMaxRat.bot => TropMinRat.top | .fin _ => .fin 0)
    flipMaxToMin flipMaxToMin_add flipMaxToMin_mul rfl (fun c => c = .bot ∨ c = .fin 0) TropMinRat.IsNonneg
    (fun c => by cases c <;> simp [TropMinRat.IsNonneg]) (fun c hc => by rcases hc with rfl | rfl <;> rfl) C_strip
  let Φ_star := appendSumVars Φ_flip
  have hstar_spec := appendSumVars_spec Φ_flip (hfl_spec.2.1 hCs_spec.2.1) TropMinRat.IsNonneg
    (le_refl 0) hfl_spec.2.2.1
  have hΦ_star_eval : ∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
      evalRecipCirc Φ_star (tropMinVec x) (tropMinNegVec x) = P_star.evalNonNeg (tropMinVec x) := fun x hx => by
    rw [hstar_spec.2.2.2, eval_flipMaxCircToMin C_strip hCs_01 x, hCs_eval x hx,
      show (∏ i : Fin N, tropMinVec x i) = ∏ i : Fin N, TropMinRat.fin (x i) from rfl,
      tropMin_finset_prod_fin Finset.univ x]
    by_cases hP_ne : P.supp.Nonempty
    · obtain ⟨a_max, ha_max, hattain⟩ := tropMax_sum_eq_mem_of_nonempty P.supp hP_ne
        (fun a => P.coeff a * LaurentPoly.evalNonNegMonom (tropMaxVec x) a)
      have hP_val : P.evalNonNeg (tropMaxVec x) = TropMaxRat.fin (innerProd a_max x) := by
        unfold LaurentPoly.evalNonNeg
        rw [hattain, hP_01.2 a_max ha_max, evalNonNegMonom_tropMax x (hP_nl a_max ha_max), _root_.one_mul]
      rw [hP_val]; change TropMinRat.fin ((∑ i : Fin N, x i) + -innerProd a_max x) = _
      have hmem : dualBoolMonom a_max ∈ P_star.supp := Finset.mem_image_of_mem _ ha_max
      refine (tropMinLe_antisymm ?_ ?_).symm
      · have htm := tropMin_mem_le_evalNonNeg P_star (tropMinVec x) hmem
        rw [show P_star.coeff (dualBoolMonom a_max) = 1 from by
            simp only [P_star, dualBoolPoly]; split_ifs <;> first | rfl | contradiction,
          _root_.one_mul, evalNonNegMonom_tropMin x (hPstar_nl _ hmem), innerProd_dualBoolMonom] at htm
        simpa [sub_eq_add_neg] using htm
      · refine tropMin_le_sum_of_forall P_star.supp _ _ fun b hb => ?_
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        rw [show P_star.coeff (dualBoolMonom a) = 1 from by
            simp only [P_star, dualBoolPoly]; split_ifs <;> first | rfl | contradiction,
          _root_.one_mul, evalNonNegMonom_tropMin x (hPstar_nl _ hb)]
        have ha_le : innerProd a x ≤ innerProd a_max x := by
          have hm := tropMax_mem_le_evalNonNeg P (tropMaxVec x) ha
          rw [hP_01.2 a ha, evalNonNegMonom_tropMax x (hP_nl a ha), hP_val] at hm; simpa [tropMaxLe] using hm
        change (∑ i : Fin N, x i) + -innerProd a_max x ≤ innerProd (dualBoolMonom a) x
        rw [innerProd_dualBoolMonom]; linarith
    · have hemp : P_star.supp = ∅ := by
        dsimp [P_star, dualBoolPoly, P_min_stub]; rw [Finset.not_nonempty_iff_eq_empty.mp hP_ne, Finset.image_empty]
      rw [show P.evalNonNeg (tropMaxVec x) = .bot by
            unfold LaurentPoly.evalNonNeg; rw [Finset.not_nonempty_iff_eq_empty.mp hP_ne, Finset.sum_empty]; rfl,
          show P_star.evalNonNeg (tropMinVec x) = .top by
            unfold LaurentPoly.evalNonNeg; rw [hemp, Finset.sum_empty]; rfl]; rfl
  have hΦ_sz : Φ_star.size ≤ N + C.size := calc
    Φ_star.size ≤ N + Φ_flip.size := hstar_spec.2.1
    _ = N + C_strip.size := by rw [show Φ_flip.size = C_strip.size from hfl_spec.1]
    _ = N + C.size := by rw [hCs_spec.1]
  refine ⟨⟨Φ_star, hstar_spec.1, hΦ_sz, hstar_spec.2.2.1, hΦ_star_eval⟩, ?_⟩
  obtain ⟨Ψ_star, hΨ_WF, hΨ_sz, hΨ_szN, _, hΨ_C, _, hΨ_eval⟩ :=
    trop_min_theorem2 Φ_star hstar_spec.1 hstar_spec.2.2.1 P_star hPstar_nl hPstar_nn hΦ_star_eval
  have hqb := dual_size_quad_bound N C.size Φ_star.size hΦ_sz
  exact ⟨Ψ_star, hΨ_WF, le_trans hΨ_sz hqb.1, fun hN => hqb.2 hN _ (hΨ_szN hN), hΨ_C, hΨ_eval⟩

/-- **TR20-178 Corollary 3 (`trop_corollary3_dual_min_to_max`):**
If a Boolean-cube polynomial `P(x) = min_{a ∈ A} ⟨a, x⟩` (`A ⊆ {0, 1}^N`, zero constants) is
computed on `ℚ_{\ge 0}^N` by a `(min, +)` circuit `C` of size `s` with nonnegative constants,
then its dual `P^*(x) = max_{a ∈ A} ⟨1 - a, x⟩` is computed by a `(max, +, -x_i)` circuit of
size `≤ N + s`; and if `P` is homogeneous of degree `m`, then `P^*` is computed by a
reciprocal-free `(max, +)` circuit of size `≤ 170 * N * s^2 + 170 * N^3 + 12 * s + 12 * N`
(`1 ≤ N → ≤ 170 * N * s^2 + 170 * N^3`). -/
theorem trop_corollary3_dual_min_to_max {N : Nat} (C : TropMinCirc N) (hWF : C.WellFormed)
    (hConsts : C.ConstsSatisfy TropMinRat.IsNonneg) (P : LaurentPoly TropMinRat N)
    (hP_01 : IsBoolCubeUnitPoly P)
    (heval : ∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
      evalPlusMulCirc C (tropMinVec x) = P.evalNonNeg (tropMinVec x)) :
    let P_max_stub : LaurentPoly TropMaxRat N :=
      ⟨P.supp, fun m => if m ∈ P.supp then 1 else 0, by
        intro m; by_cases h : m ∈ P.supp <;> simp [h, (one_ne_zero : (1 : TropMaxRat) ≠ 0)]⟩
    let P_star : LaurentPoly TropMaxRat N := dualBoolPoly TropMaxRat P_max_stub
    (∃ Φ_star : TropMaxRecipCirc N, Φ_star.WellFormed ∧ Φ_star.size ≤ N + C.size ∧
      Φ_star.ConstsSatisfy TropMaxRat.IsNonneg ∧
      (∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
        evalRecipCirc Φ_star (tropMaxVec x) (tropMaxNegVec x) = P_star.evalNonNeg (tropMaxVec x))) ∧
    (∀ m : Nat, (∀ a ∈ P.supp, a.totalDeg = (m : Int)) →
      ∃ Ψ_star : TropMaxCirc N, Ψ_star.WellFormed ∧
        Ψ_star.size ≤ 170 * N * C.size ^ 2 + 170 * N ^ 3 + 12 * C.size + 12 * N ∧
        (1 ≤ N → Ψ_star.size ≤ 170 * N * C.size ^ 2 + 170 * N ^ 3) ∧
        Ψ_star.ConstsSatisfy TropMaxRat.IsNonneg ∧
        (∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
          evalPlusMulCirc Ψ_star (tropMaxVec x) = P_star.evalNonNeg (tropMaxVec x))) := by
  let P_max_stub : LaurentPoly TropMaxRat N := ⟨P.supp, fun m => if m ∈ P.supp then 1 else 0,
    fun m => by by_cases h : m ∈ P.supp <;> simp [h, (one_ne_zero : (1 : TropMaxRat) ≠ 0)]⟩
  let P_star : LaurentPoly TropMaxRat N := dualBoolPoly TropMaxRat P_max_stub
  have hP_nl : P.IsNonLaurent := fun a ha i => by rcases hP_01.1 a ha i with h0 | h1 <;> omega
  have hPstar_nl : P_star.IsNonLaurent := fun b hb i => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hb : b ∈ P.supp.image dualBoolMonom)
    rcases hP_01.1 a ha i with h0 | h1 <;> simp [dualBoolMonom, *]
  have hPstar_nn : ∀ b ∈ P_star.supp, (P_star.coeff b).IsNonneg := fun b hb => by
    dsimp [P_star, dualBoolPoly, P_max_stub] at hb ⊢; simp [hb, TropMaxRat.IsNonneg]
  obtain ⟨hCs_sz, hCs_WF, hCs_01, hCs_eval⟩ := stripConstsMin_sound C hWF hConsts P hP_nl hP_01.2 heval
  let C_strip := mapPlusMulCirc stripCoeffMin C; let Φ_flip := flipMinCircToMax C_strip
  have hfl_spec := flipCirc_spec (fun | TropMinRat.top => TropMaxRat.bot | .fin _ => .fin 0)
    flipMinToMax flipMinToMax_add flipMinToMax_mul rfl (fun c => c = .top ∨ c = .fin 0) TropMaxRat.IsNonneg
    (fun c => by cases c <;> simp [TropMaxRat.IsNonneg]) (fun c hc => by rcases hc with rfl | rfl <;> rfl) C_strip
  let Φ_star := appendSumVars Φ_flip
  have hstar_spec := appendSumVars_spec Φ_flip (hfl_spec.2.1 hCs_WF) TropMaxRat.IsNonneg
    (le_refl 0) hfl_spec.2.2.1
  have hΦ_star_eval : ∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
      evalRecipCirc Φ_star (tropMaxVec x) (tropMaxNegVec x) = P_star.evalNonNeg (tropMaxVec x) := fun x hx => by
    rw [hstar_spec.2.2.2, eval_flipMinCircToMax C_strip hCs_01 x, hCs_eval x hx,
      show (∏ i : Fin N, tropMaxVec x i) = ∏ i : Fin N, TropMaxRat.fin (x i) from rfl,
      tropMax_finset_prod_fin Finset.univ x]
    by_cases hP_ne : P.supp.Nonempty
    · obtain ⟨a_min, ha_min, hattain⟩ := tropMin_sum_eq_mem_of_nonempty P.supp hP_ne
        (fun a => P.coeff a * LaurentPoly.evalNonNegMonom (tropMinVec x) a)
      have hP_val : P.evalNonNeg (tropMinVec x) = TropMinRat.fin (innerProd a_min x) := by
        unfold LaurentPoly.evalNonNeg
        rw [hattain, hP_01.2 a_min ha_min, evalNonNegMonom_tropMin x (hP_nl a_min ha_min), _root_.one_mul]
      rw [hP_val]; change TropMaxRat.fin ((∑ i : Fin N, x i) + -innerProd a_min x) = _
      have hmem : dualBoolMonom a_min ∈ P_star.supp := Finset.mem_image_of_mem _ ha_min
      refine (tropMaxLe_antisymm ?_ ?_).symm
      · refine tropMax_sum_le_of_forall P_star.supp _ _ fun b hb => ?_
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        rw [show P_star.coeff (dualBoolMonom a) = 1 from by
            simp only [P_star, dualBoolPoly]; split_ifs <;> first | rfl | contradiction,
          _root_.one_mul, evalNonNegMonom_tropMax x (hPstar_nl _ hb)]
        have ha_ge : innerProd a_min x ≤ innerProd a x := by
          have hm := tropMin_mem_le_evalNonNeg P (tropMinVec x) ha
          rw [hP_01.2 a ha, evalNonNegMonom_tropMin x (hP_nl a ha), hP_val] at hm; simpa [tropMinLe] using hm
        change innerProd (dualBoolMonom a) x ≤ (∑ i : Fin N, x i) + -innerProd a_min x
        rw [innerProd_dualBoolMonom]; linarith
      · have htm := tropMax_mem_le_evalNonNeg P_star (tropMaxVec x) hmem
        rw [show P_star.coeff (dualBoolMonom a_min) = 1 from by
            simp only [P_star, dualBoolPoly]; split_ifs <;> first | rfl | contradiction,
          _root_.one_mul, evalNonNegMonom_tropMax x (hPstar_nl _ hmem), innerProd_dualBoolMonom] at htm
        simpa [sub_eq_add_neg] using htm
    · have hemp : P_star.supp = ∅ := by
        dsimp [P_star, dualBoolPoly, P_max_stub]; rw [Finset.not_nonempty_iff_eq_empty.mp hP_ne, Finset.image_empty]
      rw [show P.evalNonNeg (tropMinVec x) = .top by
            unfold LaurentPoly.evalNonNeg; rw [Finset.not_nonempty_iff_eq_empty.mp hP_ne, Finset.sum_empty]; rfl,
          show P_star.evalNonNeg (tropMaxVec x) = .bot by
            unfold LaurentPoly.evalNonNeg; rw [hemp, Finset.sum_empty]; rfl]; rfl
  have hΦ_sz : Φ_star.size ≤ N + C.size := calc
    Φ_star.size ≤ N + Φ_flip.size := hstar_spec.2.1
    _ = N + C_strip.size := by rw [show Φ_flip.size = C_strip.size from hfl_spec.1]
    _ = N + C.size := by rw [hCs_sz]
  refine ⟨⟨Φ_star, hstar_spec.1, hΦ_sz, hstar_spec.2.2.1, hΦ_star_eval⟩, fun m hm => ?_⟩
  have hPstar_hom : ∀ b ∈ P_star.supp, b.totalDeg = ((N - m : Nat) : Int) := by
    intro b hb; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hb : b ∈ P.supp.image dualBoolMonom)
    have ha_le : a.totalDeg ≤ (N : Int) := calc
      ∑ i : Fin N, a.exp i ≤ ∑ _ : Fin N, (1 : Int) :=
        Finset.sum_le_sum fun i _ => by rcases hP_01.1 a ha i with h0 | h1 <;> omega
      _ = (N : Int) := by simp
    have hm_le : m ≤ N := by exact_mod_cast (by rw [← hm a ha]; exact ha_le : (m : Int) ≤ N)
    have htd : (dualBoolMonom a).totalDeg = (N : Int) - a.totalDeg := by
      unfold LaurentMonom.totalDeg dualBoolMonom; rw [Finset.sum_sub_distrib]; simp
    rw [htd, hm a ha]; exact_mod_cast (by omega : (N : Int) - (m : Int) = ((N - m : Nat) : Int))
  obtain ⟨Ψ_star, hΨ_WF, hΨ_sz, hΨ_szN, _, hΨ_C, hΨ_eval⟩ :=
    trop_max_homog_theorem3 Φ_star hstar_spec.1 hstar_spec.2.2.1 P_star (N - m)
      hPstar_nl hPstar_nn hPstar_hom hΦ_star_eval
  have hqb := dual_size_quad_bound N C.size Φ_star.size hΦ_sz
  exact ⟨Ψ_star, hΨ_WF, le_trans hΨ_sz hqb.1, fun hN => hqb.2 hN _ (hΨ_szN hN), hΨ_C, hΨ_eval⟩

/-! ## Section 3: Tropical Proposition 1 & Non-Homogeneous Fig. 2 Counterexamples -/

/-- Wire in a total `(min, +, -)` circuit over `ℚ^N` with arbitrary rational constants. -/
inductive TropSubWire (N : Nat) where
  -- Rational constant input `c : ℚ`.
  | const (c : ℚ)
  -- Variable input `x_i`.
  | var (i : Fin N)
  -- Internal gate wire at topological index `idx`.
  | gate (idx : Nat)
  deriving DecidableEq, Repr

/-- Binary gate in a total `(min, +, -)` circuit (`min`, `+`, `-`). -/
inductive TropSubGate (N : Nat) where
  -- Tropical addition `min l r`.
  | minGate (l r : TropSubWire N)
  -- Tropical multiplication `l + r`.
  | plusGate (l r : TropSubWire N)
  -- Tropical subtraction `l - r`.
  | subGate (l r : TropSubWire N)
  deriving DecidableEq, Repr

/-- Total `(min, +, -)` circuit over `ℚ^N`. -/
structure TropSubCirc (N : Nat) where
  -- Topologically ordered list of binary gates.
  gates : List (TropSubGate N)
  -- Output wire.
  output : TropSubWire N
  deriving DecidableEq, Repr

/-- Gate count of a `TropSubCirc`. -/
def TropSubCirc.size {N : Nat} (C : TropSubCirc N) : Nat := C.gates.length

/-- Wire index validity for `TropSubWire`. -/
def TropSubWire.valid {N : Nat} (bound : Nat) : TropSubWire N → Bool
  | .const _ => true | .var _ => true | .gate idx => decide (idx < bound)

/-- Gate index validity for `TropSubGate`. -/
def TropSubGate.valid {N : Nat} (bound : Nat) : TropSubGate N → Bool
  | .minGate l r => l.valid bound && r.valid bound
  | .plusGate l r => l.valid bound && r.valid bound
  | .subGate l r => l.valid bound && r.valid bound

/-- Well-formedness of a `TropSubCirc`. -/
def TropSubCirc.WellFormed {N : Nat} (C : TropSubCirc N) : Prop :=
  C.output.valid C.gates.length = true ∧
    ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].valid i = true

/-- Evaluate a `TropSubWire`. -/
def TropSubWire.eval {N : Nat} (x : Fin N → ℚ) (vals : List ℚ) : TropSubWire N → ℚ
  | .const c => c | .var i => x i | .gate idx => vals.getD idx 0

/-- Evaluate a `TropSubGate`. -/
def TropSubGate.eval {N : Nat} (x : Fin N → ℚ) (vals : List ℚ) : TropSubGate N → ℚ
  | .minGate l r => min (l.eval x vals) (r.eval x vals)
  | .plusGate l r => l.eval x vals + r.eval x vals
  | .subGate l r => l.eval x vals - r.eval x vals

/-- Sequential gate-list evaluation for `TropSubGate`. -/
def evalTropSubGates {N : Nat} (x : Fin N → ℚ) (gs : List (TropSubGate N)) (acc : List ℚ) :
    List ℚ :=
  gs.foldl (fun vals g => vals ++ [g.eval x vals]) acc

/-- Total evaluation of a `TropSubCirc` on `x : Fin N → ℚ`. -/
def evalTropSubCirc {N : Nat} (C : TropSubCirc N) (x : Fin N → ℚ) : ℚ :=
  C.output.eval x (evalTropSubGates x C.gates [])

/-- Wire in a total `(min, +, max, -x_i)` circuit over `ℚ^N` with arbitrary rational constants. -/
inductive MaxMinRecipWire (N : Nat) where
  -- Rational constant input `c : ℚ`.
  | const (c : ℚ)
  -- Variable input `x_i`.
  | var (i : Fin N)
  -- Reciprocal variable input `-x_i`.
  | recipVar (i : Fin N)
  -- Internal gate wire at topological index `idx`.
  | gate (idx : Nat)
  deriving DecidableEq, Repr

/-- Binary gate in a total `(min, +, max, -x_i)` circuit. -/
inductive MaxMinRecipGate (N : Nat) where
  -- Tropical `min l r`.
  | minGate (l r : MaxMinRecipWire N)
  -- Harmonic-sum / dual tropical `max l r`.
  | maxGate (l r : MaxMinRecipWire N)
  -- Tropical `+` (`l + r`).
  | plusGate (l r : MaxMinRecipWire N)
  deriving DecidableEq, Repr

/-- Total `(min, +, max, -x_i)` circuit over `ℚ^N`. -/
structure MaxMinRecipCirc (N : Nat) where
  -- Topologically ordered list of binary gates.
  gates : List (MaxMinRecipGate N)
  -- Output wire.
  output : MaxMinRecipWire N
  deriving DecidableEq, Repr

/-- Gate count of a `MaxMinRecipCirc`. -/
def MaxMinRecipCirc.size {N : Nat} (C : MaxMinRecipCirc N) : Nat := C.gates.length

/-- Wire index validity for `MaxMinRecipWire`. -/
def MaxMinRecipWire.valid {N : Nat} (bound : Nat) : MaxMinRecipWire N → Bool
  | .const _ => true | .var _ => true | .recipVar _ => true | .gate idx => decide (idx < bound)

/-- Gate index validity for `MaxMinRecipGate`. -/
def MaxMinRecipGate.valid {N : Nat} (bound : Nat) : MaxMinRecipGate N → Bool
  | .minGate l r => l.valid bound && r.valid bound
  | .maxGate l r => l.valid bound && r.valid bound
  | .plusGate l r => l.valid bound && r.valid bound

/-- Well-formedness of a `MaxMinRecipCirc`. -/
def MaxMinRecipCirc.WellFormed {N : Nat} (C : MaxMinRecipCirc N) : Prop :=
  C.output.valid C.gates.length = true ∧
    ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].valid i = true

/-- Evaluate a `MaxMinRecipWire`. -/
def MaxMinRecipWire.eval {N : Nat} (x : Fin N → ℚ) (vals : List ℚ) : MaxMinRecipWire N → ℚ
  | .const c => c | .var i => x i | .recipVar i => -x i | .gate idx => vals.getD idx 0

/-- Evaluate a `MaxMinRecipGate`. -/
def MaxMinRecipGate.eval {N : Nat} (x : Fin N → ℚ) (vals : List ℚ) : MaxMinRecipGate N → ℚ
  | .minGate l r => min (l.eval x vals) (r.eval x vals)
  | .maxGate l r => max (l.eval x vals) (r.eval x vals)
  | .plusGate l r => l.eval x vals + r.eval x vals

/-- Sequential gate-list evaluation for `MaxMinRecipGate`. -/
def evalMaxMinRecipGates {N : Nat} (x : Fin N → ℚ) (gs : List (MaxMinRecipGate N))
    (acc : List ℚ) : List ℚ :=
  gs.foldl (fun vals g => vals ++ [g.eval x vals]) acc

/-- Total evaluation of a `MaxMinRecipCirc` on `x : Fin N → ℚ`. -/
def evalMaxMinRecipCirc {N : Nat} (C : MaxMinRecipCirc N) (x : Fin N → ℚ) : ℚ :=
  C.output.eval x (evalMaxMinRecipGates x C.gates [])

/-- Dual-rail wire translation `(g, -g)` for `TropSubWire N`. -/
def dualRailTropWire {N : Nat} : TropSubWire N → MaxMinRecipWire N × MaxMinRecipWire N
  | .const c => (.const c, .const (-c))
  | .var i => (.var i, .recipVar i)
  | .gate idx => (.gate (2 * idx), .gate (2 * idx + 1))

/-- Dual-rail gate translation emitting two `MaxMinRecipGate`s `(g, -g)` per `TropSubGate`. -/
def dualRailTropGate {N : Nat} : TropSubGate N → List (MaxMinRecipGate N)
  | .minGate l r =>
      let lp := dualRailTropWire l; let rp := dualRailTropWire r
      [.minGate lp.1 rp.1, .maxGate lp.2 rp.2]
  | .plusGate l r =>
      let lp := dualRailTropWire l; let rp := dualRailTropWire r
      [.plusGate lp.1 rp.1, .plusGate lp.2 rp.2]
  | .subGate l r =>
      let lp := dualRailTropWire l; let rp := dualRailTropWire r
      [.plusGate lp.1 rp.2, .plusGate lp.2 rp.1]

/-- Translate `TropSubCirc N` (`(min, +, -)`) to `MaxMinRecipCirc N` (`(min, +, max, -x_i)`)
of exact size `2 * C.size`. -/
def subToMaxMinRecip {N : Nat} (C : TropSubCirc N) : MaxMinRecipCirc N where
  gates := C.gates.flatMap dualRailTropGate
  output := (dualRailTropWire C.output).1

/-- **TR20-178 Proposition 1, Direction 1 (`trop_prop1_sub_to_maxRecip`):**
Every well-formed `(min, +, -)` circuit `C` is simulated on all of `ℚ^N` by a well-formed
`(min, +, max, -x_i)` circuit of exact size `2 * C.size`. -/
theorem trop_prop1_sub_to_maxRecip {N : Nat} (C : TropSubCirc N) (hWF : C.WellFormed) :
    (subToMaxMinRecip C).WellFormed ∧ (subToMaxMinRecip C).size = 2 * C.size ∧
    (∀ x : Fin N → ℚ, evalMaxMinRecipCirc (subToMaxMinRecip C) x = evalTropSubCirc C x) := by
  have hflat_len : ∀ gs : List (TropSubGate N),
      (gs.flatMap dualRailTropGate).length = 2 * gs.length := fun gs => by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
        have h2 : (dualRailTropGate g).length = 2 := by cases g <;> rfl
        simp [List.flatMap_cons, List.length_append, h2, ih]; omega
  have hw_val : ∀ (b : Nat) (w : TropSubWire N), w.valid b = true →
      (dualRailTropWire w).1.valid (2 * b) = true ∧ (dualRailTropWire w).2.valid (2 * b) = true := by
    intro b w hw; cases w with
    | const _ => exact ⟨rfl, rfl⟩ | var _ => exact ⟨rfl, rfl⟩
    | gate idx =>
        have hidx : idx < b := of_decide_eq_true hw
        simp [dualRailTropWire, MaxMinRecipWire.valid, show 2 * idx < 2 * b by omega, show 2 * idx + 1 < 2 * b by omega]
  have hmono_w : ∀ {b₁ b₂ : Nat} (w : MaxMinRecipWire N), b₁ ≤ b₂ → w.valid b₁ = true → w.valid b₂ = true := by
    intro b₁ b₂ w hle hw; cases w <;> simp [MaxMinRecipWire.valid] at hw ⊢; omega
  have hWF' : (subToMaxMinRecip C).WellFormed := by
    refine ⟨by simp only [subToMaxMinRecip, hflat_len]; exact (hw_val C.gates.length C.output hWF.1).1, fun j hj => ?_⟩
    simp only [subToMaxMinRecip, hflat_len] at hj; let i := j / 2; have hi : i < C.gates.length := by omega
    have hgi := hWF.2 i hi; let g := C.gates[i]'hi
    have hsplit : C.gates = C.gates.take i ++ g :: C.gates.drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop i C.gates, List.drop_eq_getElem_cons hi]
    have hlen_pre : ((C.gates.take i).flatMap dualRailTropGate).length = 2 * i := by
      rw [hflat_len, List.length_take_of_le (Nat.le_of_lt hi)]
    have hflat_split : C.gates.flatMap dualRailTropGate = (C.gates.take i).flatMap dualRailTropGate ++
        dualRailTropGate g ++ (C.gates.drop (i + 1)).flatMap dualRailTropGate := by
      have htmp : C.gates.flatMap dualRailTropGate =
          (C.gates.take i ++ g :: C.gates.drop (i + 1)).flatMap dualRailTropGate :=
        congrArg (fun xs : List (TropSubGate N) => xs.flatMap dualRailTropGate) hsplit
      rw [htmp, List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
    have hgi' : g.valid i = true := hgi
    have hg_valid : ∀ g' ∈ dualRailTropGate g, g'.valid (2 * i) = true := by
      rcases hgg : g with ⟨l, r⟩ | ⟨l, r⟩ | ⟨l, r⟩ <;> {
        have hgi'' := hgi'; rw [hgg] at hgi''; simp only [TropSubGate.valid, Bool.and_eq_true] at hgi''
        have hl := hw_val i l hgi''.1; have hr := hw_val i r hgi''.2
        intro g' hg'; simp only [dualRailTropGate, List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl <;> simp [MaxMinRecipGate.valid, hl.1, hl.2, hr.1, hr.2] }
    have hk_lt : j - 2 * i < (dualRailTropGate g).length := by
      have h2 : (dualRailTropGate g).length = 2 := by cases g <;> rfl
      omega
    let flat := C.gates.flatMap dualRailTropGate; let dr := dualRailTropGate g
    have hj_eq : flat[j]'(by simp [flat, hflat_len]; omega) = dr[j - 2 * i]'hk_lt := by
      rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
      dsimp only [flat, dr]; rw [hflat_split]
      rw [List.getElem?_append_left (by simp only [List.length_append, hlen_pre]; omega),
        List.getElem?_append_right (by simp only [hlen_pre]; omega), hlen_pre]
    have hgate_mono : ∀ g' : MaxMinRecipGate N, g'.valid (2 * i) = true → g'.valid j = true := by
      intro g' hg'
      cases g' <;> simp only [MaxMinRecipGate.valid, Bool.and_eq_true] at hg' ⊢ <;>
        exact ⟨@hmono_w (2 * i) j _ (by omega) hg'.1, @hmono_w (2 * i) j _ (by omega) hg'.2⟩
    have hfv : (flat[j]'(by simp [flat, hflat_len]; omega)).valid j = true := by
      rw [hj_eq]; exact hgate_mono _ (hg_valid _ (List.getElem_mem hk_lt))
    exact hfv
  have hev : ∀ x : Fin N → ℚ, evalMaxMinRecipCirc (subToMaxMinRecip C) x = evalTropSubCirc C x := fun x => by
    let encode : List ℚ → List ℚ := List.flatMap fun v => [v, -v]
    have henc_len : ∀ vs : List ℚ, (encode vs).length = 2 * vs.length := fun vs => by
      induction vs with | nil => rfl | cons _ vs ih => simp [encode, ih]; omega
    have hw_eval : ∀ (vs : List ℚ) (w : TropSubWire N),
        (dualRailTropWire w).1.eval x (encode vs) = w.eval x vs ∧
        (dualRailTropWire w).2.eval x (encode vs) = -(w.eval x vs) := fun vs w => by
      cases w with
      | const _ => simp [dualRailTropWire, MaxMinRecipWire.eval, TropSubWire.eval]
      | var _ => simp [dualRailTropWire, MaxMinRecipWire.eval, TropSubWire.eval]
      | gate idx => induction vs generalizing idx with
        | nil => simp [dualRailTropWire, MaxMinRecipWire.eval, TropSubWire.eval, encode, List.getD]
        | cons _ _ ih => cases idx with
          | zero => simp [dualRailTropWire, MaxMinRecipWire.eval, TropSubWire.eval, encode, List.getD]
          | succ k => simpa [dualRailTropWire, MaxMinRecipWire.eval, TropSubWire.eval, encode,
              List.getD, Nat.mul_add, Nat.add_assoc] using ih k
    have hw_app : ∀ (vs : List ℚ) (w : TropSubWire N) (hw : w.valid vs.length = true) (v0 : ℚ),
        (dualRailTropWire w).1.eval x (encode vs ++ [v0]) = w.eval x vs ∧
        (dualRailTropWire w).2.eval x (encode vs ++ [v0]) = -(w.eval x vs) := fun vs w hw v0 => by
      have h12 := hw_val vs.length w hw
      have hst : ∀ dw : MaxMinRecipWire N, dw.valid (2 * vs.length) = true →
          dw.eval x (encode vs ++ [v0]) = dw.eval x (encode vs) := fun dw hdw => by
        cases dw with | const _ => rfl | var _ => rfl | recipVar _ => rfl | gate idx =>
          have hidx : idx < (encode vs).length := by rw [henc_len]; exact of_decide_eq_true hdw
          simp [MaxMinRecipWire.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]
      rw [hst _ h12.1, hst _ h12.2]; exact hw_eval vs w
    have hgs_eval : ∀ (gs : List (TropSubGate N)) (acc : List ℚ),
        (∀ (k : Nat) (hk : k < gs.length), gs[k].valid (acc.length + k) = true) →
        evalMaxMinRecipGates x (gs.flatMap dualRailTropGate) (encode acc) = encode (evalTropSubGates x gs acc) := by
      intro gs; induction gs with
      | nil => intro acc _; rfl
      | cons g gs ih =>
          intro acc hgs
          have hg0 : g.valid acc.length = true := by
            have h0 := hgs 0 (Nat.zero_lt_succ _); rw [List.getElem_cons_zero, Nat.add_zero] at h0; exact h0
          have h2f : ∀ g1 g2 : MaxMinRecipGate N, ∀ a : List ℚ,
              evalMaxMinRecipGates x [g1, g2] a = a ++ [g1.eval x a, g2.eval x (a ++ [g1.eval x a])] :=
            fun g1 g2 a => by simp [evalMaxMinRecipGates]
          have hg2 : evalMaxMinRecipGates x (dualRailTropGate g) (encode acc) = encode (acc ++ [g.eval x acc]) := by
            cases g with
            | minGate l r =>
                simp only [TropSubGate.valid, Bool.and_eq_true] at hg0
                have hl := hw_eval acc l; have hr := hw_eval acc r
                have hnm : -min (l.eval x acc) (r.eval x acc) = max (-l.eval x acc) (-r.eval x acc) := by
                  rcases le_total (l.eval x acc) (r.eval x acc) with hm | hm <;>
                    simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hm, neg_le_neg]
                simp [dualRailTropGate, h2f, MaxMinRecipGate.eval, hl.1, hr.1, hw_app acc l hg0.1,
                  hw_app acc r hg0.2, hnm, encode, List.flatMap_append, TropSubGate.eval]
            | plusGate l r =>
                simp only [TropSubGate.valid, Bool.and_eq_true] at hg0
                have hl := hw_eval acc l; have hr := hw_eval acc r
                simp [dualRailTropGate, h2f, MaxMinRecipGate.eval, hl.1, hr.1, hw_app acc l hg0.1,
                  hw_app acc r hg0.2, encode, List.flatMap_append, TropSubGate.eval]; try ring
            | subGate l r =>
                simp only [TropSubGate.valid, Bool.and_eq_true] at hg0
                have hl := hw_eval acc l; have hr := hw_eval acc r
                simp [dualRailTropGate, h2f, MaxMinRecipGate.eval, hl.1, hr.2, hw_app acc l hg0.1,
                  hw_app acc r hg0.2, sub_eq_add_neg, encode, List.flatMap_append, TropSubGate.eval]; ring
          simp only [List.flatMap_cons, evalMaxMinRecipGates, List.foldl_append, evalTropSubGates, List.foldl_cons]
          change evalMaxMinRecipGates x (gs.flatMap dualRailTropGate)
            (evalMaxMinRecipGates x (dualRailTropGate g) (encode acc)) = _
          rw [hg2]; refine ih (acc ++ [g.eval x acc]) fun k hk => ?_
          have hk' := hgs (k + 1) (by simp; omega); simp only [List.getElem_cons_succ] at hk'
          rwa [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 k]
    unfold evalMaxMinRecipCirc evalTropSubCirc subToMaxMinRecip; dsimp only
    rw [show ([] : List ℚ) = encode [] from rfl, hgs_eval C.gates [] (fun k hk => by simpa using hWF.2 k hk)]
    exact (hw_eval _ C.output).1
  exact ⟨hWF', by simp [subToMaxMinRecip, MaxMinRecipCirc.size, TropSubCirc.size, hflat_len], hev⟩
/-- Compile a `MaxMinRecipWire` into `(min, +, -)` gates (emitting `0 - x_i` for `.recipVar i`). -/
def compileMRWire {N : Nat} (wMap : List (TropSubWire N)) (base : Nat) :
    MaxMinRecipWire N → List (TropSubGate N) × TropSubWire N
  | .const c => ([], .const c) | .var i => ([], .var i)
  | .recipVar i => ([.subGate (.const 0) (.var i)], .gate base) | .gate idx => ([], wMap.getD idx (.const 0))
/-- Compile one `MaxMinRecipGate` using `max(a, b) = (a + b) - min(a, b)`. -/
def compileMRStep {N : Nat} (st : List (TropSubGate N) × List (TropSubWire N))
    (g : MaxMinRecipGate N) : List (TropSubGate N) × List (TropSubWire N) :=
  let acc := st.1; let wMap := st.2
  match g with
  | .minGate l r =>
      let cl := compileMRWire wMap acc.length l; let cr := compileMRWire wMap (acc.length + cl.1.length) r
      (acc ++ cl.1 ++ cr.1 ++ [.minGate cl.2 cr.2], wMap ++ [.gate (acc.length + cl.1.length + cr.1.length)])
  | .plusGate l r =>
      let cl := compileMRWire wMap acc.length l; let cr := compileMRWire wMap (acc.length + cl.1.length) r
      (acc ++ cl.1 ++ cr.1 ++ [.plusGate cl.2 cr.2], wMap ++ [.gate (acc.length + cl.1.length + cr.1.length)])
  | .maxGate l r =>
      let cl := compileMRWire wMap acc.length l; let cr := compileMRWire wMap (acc.length + cl.1.length) r
      let b := acc.length + cl.1.length + cr.1.length
      (acc ++ cl.1 ++ cr.1 ++ [.plusGate cl.2 cr.2, .minGate cl.2 cr.2,
        .subGate (.gate b) (.gate (b + 1))], wMap ++ [.gate (b + 2)])
/-- Translate `MaxMinRecipCirc N` (`(min, +, max, -x_i)`) to `TropSubCirc N` (`(min, +, -)`)
in size `≤ 5 * C.size + 1`. -/
def maxMinRecipToSub {N : Nat} (C : MaxMinRecipCirc N) : TropSubCirc N :=
  let st := C.gates.foldl compileMRStep ([], []); let co := compileMRWire st.2 st.1.length C.output
  ⟨st.1 ++ co.1, co.2⟩
/-- Identity `max a b = (a + b) - min a b` over `ℚ`. -/
theorem rat_max_eq_add_sub_min (a b : ℚ) : max a b = (a + b) - min a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]; ring
/-- Helper: wire-validity monotonicity for `TropSubWire`. -/
theorem tropSubWire_valid_mono {N : Nat} {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ {w : TropSubWire N}, w.valid b₁ = true → w.valid b₂ = true
  | .const _, h => h | .var _, h => h | .gate _, h => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) hle)
/-- Helper: prefix preservation for `evalTropSubGates`. -/
theorem evalTropSubGates_prefix {N : Nat} (x : Fin N → ℚ) :
    ∀ (gs : List (TropSubGate N)) (acc : List ℚ) (i : Nat),
      i < acc.length → getElem? (evalTropSubGates x gs acc) i = acc[i]?
  | [], _, _, _ => rfl
  | g :: gs, acc, i, hi => by
      have hi' : i < (acc ++ [g.eval x acc]).length := by rw [List.length_append, List.length_singleton]; omega
      exact (evalTropSubGates_prefix x gs (acc ++ [g.eval x acc]) i hi').trans (List.getElem?_append_left hi)

/-- Helper: length of `evalTropSubGates x gs a`. -/
theorem evalTropSubGates_length {N : Nat} (x : Fin N → ℚ) :
    ∀ (gs : List (TropSubGate N)) (a : List ℚ), (evalTropSubGates x gs a).length = a.length + gs.length
  | [], _ => rfl
  | g :: gs, a => by
      change (evalTropSubGates x gs (a ++ [g.eval x a])).length = a.length + (g :: gs).length
      rw [evalTropSubGates_length x gs (a ++ [g.eval x a]), List.length_append, List.length_singleton]
      simp only [List.length_cons]; omega

/-- Helper: wire lookup stability under appending `tail` gates to `acc`. -/
theorem tropSubWire_eval_append {N : Nat} (x : Fin N → ℚ) (acc tail : List (TropSubGate N))
    {w : TropSubWire N} (hw : w.valid acc.length = true) :
    w.eval x (evalTropSubGates x (acc ++ tail) []) = w.eval x (evalTropSubGates x acc []) := by
  cases w with
  | const _ => rfl | var _ => rfl
  | gate idx =>
      have hidx : idx < (evalTropSubGates x acc []).length := by
        rw [evalTropSubGates_length, List.length_nil, Nat.zero_add]; exact of_decide_eq_true hw
      simp only [TropSubWire.eval, List.getD_eq_getElem?_getD]
      rw [show evalTropSubGates x (acc ++ tail) [] = evalTropSubGates x tail (evalTropSubGates x acc [])
        from List.foldl_append, evalTropSubGates_prefix x tail _ idx hidx]

/-- Helper: `compileMRWire` emits `≤ 1` valid gate and preserves prefix wire values. -/
theorem compileMRWire_spec {N : Nat} (x : Fin N → ℚ) (acc : List (TropSubGate N)) (wMap : List (TropSubWire N))
    (origVals : List ℚ) (_hlen : wMap.length = origVals.length)
    (hmap_v : ∀ j, j < wMap.length → (wMap.getD j (.const 0)).valid acc.length = true)
    (hmap_e : ∀ j, j < wMap.length → (wMap.getD j (.const 0)).eval x (evalTropSubGates x acc []) = origVals.getD j 0)
    (w : MaxMinRecipWire N) (hw : w.valid wMap.length = true) :
    let res := compileMRWire wMap acc.length w
    res.1.length ≤ 1 ∧ res.2.valid (acc.length + res.1.length) = true ∧
    (∀ (k : Nat) (hk : k < res.1.length), res.1[k].valid (acc.length + k) = true) ∧
    (∀ tail : List (TropSubGate N),
      res.2.eval x (evalTropSubGates x (acc ++ res.1 ++ tail) []) = w.eval x origVals) := by
  cases w with
  | const c => exact ⟨by simp [compileMRWire], rfl, fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ => by simp [compileMRWire, TropSubWire.eval, MaxMinRecipWire.eval]⟩
  | var i => exact ⟨by simp [compileMRWire], rfl, fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ => by simp [compileMRWire, TropSubWire.eval, MaxMinRecipWire.eval]⟩
  | recipVar i =>
      refine ⟨by simp [compileMRWire], by simp [compileMRWire, TropSubWire.valid], fun k hk => ?_, fun tail => ?_⟩
      · have hk0 : k = 0 := by simp [compileMRWire] at hk; omega
        subst hk0; rfl
      · simp only [compileMRWire, TropSubWire.eval, MaxMinRecipWire.eval]
        have hlen_acc : (evalTropSubGates x acc []).length = acc.length := by
          rw [evalTropSubGates_length, List.length_nil, Nat.zero_add]
        let g0 : TropSubGate N := .subGate (.const 0) (.var i); let ev1 := evalTropSubGates x (acc ++ [g0]) []
        have hpref : getElem? (evalTropSubGates x (acc ++ [g0] ++ tail) []) acc.length = ev1[acc.length]? := by
          have hcomp : evalTropSubGates x (acc ++ [g0] ++ tail) [] = evalTropSubGates x tail ev1 := by
            dsimp only [ev1]
            change List.foldl (fun vals g => vals ++ [g.eval x vals]) [] ((acc ++ [g0]) ++ tail) =
              List.foldl (fun vals g => vals ++ [g.eval x vals])
                (List.foldl (fun vals g => vals ++ [g.eval x vals]) [] (acc ++ [g0])) tail
            exact List.foldl_append
          have hle : acc.length < ev1.length := by
            dsimp only [ev1]; rw [evalTropSubGates_length, List.length_nil, Nat.zero_add, List.length_append]
            simp only [List.length_singleton]; omega
          rw [hcomp]; exact evalTropSubGates_prefix x tail ev1 acc.length hle
        have hsnoc : ev1 = evalTropSubGates x acc [] ++ [0 - x i] := by
          dsimp only [ev1]; change List.foldl (fun vals g => vals ++ [g.eval x vals]) [] (acc ++ [g0]) = _
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp only [g0, TropSubGate.eval, TropSubWire.eval]; rfl
        rw [List.getD_eq_getElem?_getD, hpref, hsnoc, List.getElem?_append_right (by rw [hlen_acc]), hlen_acc,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, zero_sub]
  | gate idx =>
      have hidx : idx < wMap.length := of_decide_eq_true hw
      refine ⟨by simp [compileMRWire], hmap_v idx hidx, fun _ h => False.elim (Nat.not_lt_zero _ h), fun tail => ?_⟩
      simp only [compileMRWire, List.append_nil]; rw [tropSubWire_eval_append x acc tail (hmap_v idx hidx)]
      exact hmap_e idx hidx

/-- Helper: length of `evalMaxMinRecipGates x gs a`. -/
theorem evalMaxMinRecipGates_length {N : Nat} (x : Fin N → ℚ) :
    ∀ (gs : List (MaxMinRecipGate N)) (a : List ℚ), (evalMaxMinRecipGates x gs a).length = a.length + gs.length
  | [], _ => rfl
  | g :: gs, a => by
      change (evalMaxMinRecipGates x gs (a ++ [g.eval x a])).length = a.length + (g :: gs).length
      rw [evalMaxMinRecipGates_length x gs (a ++ [g.eval x a]), List.length_append, List.length_singleton]
      simp only [List.length_cons]; omega
/-- **TR20-178 Proposition 1, Direction 2 (`trop_prop1_maxRecip_to_sub`):**
Every well-formed `(min, +, max, -x_i)` circuit `Φ` is simulated on all of `ℚ^N` by a
well-formed `(min, +, -)` circuit of size `≤ 5 * Φ.size + 1`. -/
theorem trop_prop1_maxRecip_to_sub {N : Nat} (Φ : MaxMinRecipCirc N) (hWF : Φ.WellFormed) :
    (maxMinRecipToSub Φ).WellFormed ∧ (maxMinRecipToSub Φ).size ≤ 5 * Φ.size + 1 ∧
    (∀ x : Fin N → ℚ, evalTropSubCirc (maxMinRecipToSub Φ) x = evalMaxMinRecipCirc Φ x) := by
  have hvalid_app : ∀ (g₁ g₂ : List (TropSubGate N)),
      (∀ (j : Nat) (hj : j < g₁.length), g₁[j].valid j = true) →
      (∀ (k : Nat) (hk : k < g₂.length), g₂[k].valid (g₁.length + k) = true) →
      ∀ (j : Nat) (hj : j < (g₁ ++ g₂).length), let g := g₁ ++ g₂; g[j].valid j = true := by
    intro g₁ g₂ h1 h2 j hj; by_cases hlt : j < g₁.length
    · dsimp only; rw [List.getElem_append_left hlt]; exact h1 j hlt
    · have hj2 : j - g₁.length < g₂.length := by rw [List.length_append] at hj; omega
      dsimp only; rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      simpa [show g₁.length + (j - g₁.length) = j by omega] using h2 (j - g₁.length) hj2
  have hinv : ∀ (x : Fin N → ℚ) (gs : List (MaxMinRecipGate N))
      (st : List (TropSubGate N) × List (TropSubWire N)) (origVals : List ℚ),
      st.2.length = origVals.length → st.1.length ≤ 5 * origVals.length →
      (∀ (j : Nat) (hj : j < st.1.length), st.1[j].valid j = true) →
      (∀ j, j < st.2.length → (st.2.getD j (.const 0)).valid st.1.length = true) →
      (∀ j, j < st.2.length →
        (st.2.getD j (.const 0)).eval x (evalTropSubGates x st.1 []) = origVals.getD j 0) →
      (∀ (k : Nat) (hk : k < gs.length), gs[k].valid (origVals.length + k) = true) →
      let st' := gs.foldl compileMRStep st; let ov' := evalMaxMinRecipGates x gs origVals
      st'.2.length = ov'.length ∧ st'.1.length ≤ 5 * ov'.length ∧
      (∀ (j : Nat) (hj : j < st'.1.length), st'.1[j].valid j = true) ∧
      (∀ j, j < st'.2.length → (st'.2.getD j (.const 0)).valid st'.1.length = true) ∧
      (∀ j, j < st'.2.length →
        (st'.2.getD j (.const 0)).eval x (evalTropSubGates x st'.1 []) = ov'.getD j 0) := by
    intro x gs; induction gs with
    | nil => intro st ov h1 h2 h3 h4 h5 _; exact ⟨h1, h2, h3, h4, h5⟩
    | cons g gs ih =>
        intro st ov hlen hsz hgv hmv hme hgs
        have hg0 : g.valid ov.length = true := by
          have h0 := hgs 0 (Nat.zero_lt_succ _); rw [List.getElem_cons_zero, Nat.add_zero] at h0; exact h0
        have hpair : ∀ (l r : MaxMinRecipWire N), l.valid ov.length = true →
            r.valid ov.length = true →
            let cl := compileMRWire st.2 st.1.length l
            let cr := compileMRWire st.2 (st.1.length + cl.1.length) r
            let gpre := st.1 ++ cl.1 ++ cr.1
            cl.1.length ≤ 1 ∧ cr.1.length ≤ 1 ∧
            (∀ (j : Nat) (hj : j < gpre.length), gpre[j].valid j = true) ∧
            cl.2.valid gpre.length = true ∧ cr.2.valid gpre.length = true ∧
            (∀ tail : List (TropSubGate N),
              cl.2.eval x (evalTropSubGates x (gpre ++ tail) []) = l.eval x ov ∧
              cr.2.eval x (evalTropSubGates x (gpre ++ tail) []) = r.eval x ov) := by
          intro l r hl hr
          obtain ⟨hl_len, hl_w, hl_g, hl_e⟩ := compileMRWire_spec x st.1 st.2 ov hlen hmv hme l (by rwa [hlen])
          let acc1 := st.1 ++ (compileMRWire st.2 st.1.length l).1; have h1_gv := hvalid_app st.1 _ hgv hl_g
          have h1_mv : ∀ j, j < st.2.length → (st.2.getD j (.const 0)).valid acc1.length = true :=
            fun j hj => tropSubWire_valid_mono (by simp [acc1]) (hmv j hj)
          have h1_me : ∀ j, j < st.2.length →
              (st.2.getD j (.const 0)).eval x (evalTropSubGates x acc1 []) = ov.getD j 0 :=
            fun j hj => by rw [← hme j hj]; exact tropSubWire_eval_append x st.1 _ (hmv j hj)
          have hcr := compileMRWire_spec x acc1 st.2 ov hlen h1_mv h1_me r (by rwa [hlen])
          dsimp only [acc1] at h1_gv; simp only [acc1, List.length_append] at hcr ⊢
          obtain ⟨hr_len, hr_w, hr_g, hr_e⟩ := hcr
          let cr1 := (compileMRWire st.2 (st.1.length + (compileMRWire st.2 st.1.length l).1.length) r).1
          have hr_g' : ∀ (k : Nat) (hk : k < cr1.length),
              cr1[k].valid ((st.1 ++ (compileMRWire st.2 st.1.length l).1).length + k) = true := by
            simpa only [List.length_append] using hr_g
          have hgv_all := hvalid_app (st.1 ++ (compileMRWire st.2 st.1.length l).1) _ h1_gv hr_g'
          refine ⟨hl_len, hr_len, fun j hj => hgv_all j (by simpa only [List.length_append] using hj),
            tropSubWire_valid_mono (by simp [acc1]) hl_w, hr_w, fun tail => ⟨?_, ?_⟩⟩
          · simpa [List.append_assoc] using
              hl_e ((compileMRWire st.2 (st.1.length + (compileMRWire st.2 st.1.length l).1.length) r).1 ++ tail)
          · simpa [List.append_assoc] using hr_e tail
        have hstep_base : ∀ (l r : MaxMinRecipWire N) (opG : List (TropSubGate N)),
            1 ≤ opG.length → opG.length ≤ 3 →
            (∀ (k : Nat) (hk : k < opG.length),
              let gpre := st.1 ++ (compileMRWire st.2 st.1.length l).1 ++
                (compileMRWire st.2 (st.1.length + (compileMRWire st.2 st.1.length l).1.length) r).1;
              opG[k].valid (gpre.length + k) = true) →
            l.valid ov.length = true → r.valid ov.length = true →
            (let gpre := st.1 ++ (compileMRWire st.2 st.1.length l).1 ++
                (compileMRWire st.2 (st.1.length + (compileMRWire st.2 st.1.length l).1.length) r).1;
              (TropSubWire.gate (gpre.length + (opG.length - 1))).eval x
                (evalTropSubGates x (gpre ++ opG) []) = g.eval x ov) →
            let gpre := st.1 ++ (compileMRWire st.2 st.1.length l).1 ++
              (compileMRWire st.2 (st.1.length + (compileMRWire st.2 st.1.length l).1.length) r).1;
            let st1 := (gpre ++ opG, st.2 ++ [.gate (gpre.length + (opG.length - 1))]);
            st1.2.length = (ov ++ [g.eval x ov]).length ∧
            st1.1.length ≤ 5 * (ov ++ [g.eval x ov]).length ∧
            (∀ (j : Nat) (hj : j < st1.1.length), st1.1[j].valid j = true) ∧
            (∀ j, j < st1.2.length → (st1.2.getD j (.const 0)).valid st1.1.length = true) ∧
            (∀ j, j < st1.2.length →
              (st1.2.getD j (.const 0)).eval x (evalTropSubGates x st1.1 []) = (ov ++ [g.eval x ov]).getD j 0) := by
          intro l r opG ho1 ho3 hop_v hl hr hop_eval
          obtain ⟨hl_1, hr_1, hg_v, _, _⟩ := hpair l r hl hr
          refine ⟨by simp [hlen], ?_, hvalid_app _ opG hg_v hop_v, ?_, ?_⟩
          · dsimp only; simp only [List.length_append, List.length_singleton]; omega
          · intro j hj; simp only [List.length_append, List.length_singleton] at hj
            by_cases hlt : j < st.2.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
              exact tropSubWire_valid_mono (by dsimp only; simp only [List.length_append]; omega) (hmv j hlt)
            · have hjeq : j = st.2.length := by omega
              subst hjeq; dsimp only; simp [List.getD_eq_getElem?_getD, TropSubWire.valid, List.length_append]
              omega
          · intro j hj; simp only [List.length_append, List.length_singleton] at hj
            by_cases hlt : j < st.2.length
            · have hlhs : ∀ n : Nat, (st.2 ++ [TropSubWire.gate n]).getD j (.const 0) = st.2.getD j (.const 0) :=
                fun _ => by simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
              have hrhs : (ov ++ [g.eval x ov]).getD j 0 = ov.getD j 0 := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < ov.length)]
              rw [hlhs, hrhs, show (st.1 ++ (compileMRWire st.2 st.1.length l).1 ++
                (compileMRWire st.2 (st.1.length + (compileMRWire st.2 st.1.length l).1.length) r).1) ++ opG =
                  st.1 ++ ((compileMRWire st.2 st.1.length l).1 ++
                (compileMRWire st.2 (st.1.length + (compileMRWire st.2 st.1.length l).1.length) r).1 ++ opG)
                by simp only [List.append_assoc], tropSubWire_eval_append x st.1 _ (hmv j hlt)]
              exact hme j hlt
            · have hjeq : j = st.2.length := by omega
              subst hjeq
              have hlhs : ∀ n : Nat,
                  (st.2 ++ [TropSubWire.gate n]).getD st.2.length (.const 0) = TropSubWire.gate n := fun _ => by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              have hrhs : (ov ++ [g.eval x ov]).getD st.2.length 0 = g.eval x ov := by
                simp only [List.getD_eq_getElem?_getD, hlen, List.getElem?_append_right (le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              rw [hlhs, hrhs]; exact hop_eval
        have hstep_one : ∀ (l r : MaxMinRecipWire N) (opG : TropSubWire N → TropSubWire N → TropSubGate N)
            (mop : ℚ → ℚ → ℚ), (∀ a b m, (opG a b).valid m = (a.valid m && b.valid m)) →
            (∀ vs a b, (opG a b).eval x vs = mop (a.eval x vs) (b.eval x vs)) →
            l.valid ov.length = true → r.valid ov.length = true → g.eval x ov = mop (l.eval x ov) (r.eval x ov) →
            let cl := compileMRWire st.2 st.1.length l
            let cr := compileMRWire st.2 (st.1.length + cl.1.length) r
            let st1 := (st.1 ++ cl.1 ++ cr.1 ++ [opG cl.2 cr.2],
              st.2 ++ [.gate (st.1.length + cl.1.length + cr.1.length)])
            st1.2.length = (ov ++ [g.eval x ov]).length ∧ st1.1.length ≤ 5 * (ov ++ [g.eval x ov]).length ∧
            (∀ (j : Nat) (hj : j < st1.1.length), st1.1[j].valid j = true) ∧
            (∀ j, j < st1.2.length → (st1.2.getD j (.const 0)).valid st1.1.length = true) ∧
            (∀ j, j < st1.2.length →
              (st1.2.getD j (.const 0)).eval x (evalTropSubGates x st1.1 []) = (ov ++ [g.eval x ov]).getD j 0) := by
          intro l r opG mop hop_v hop_e hl hr heq_g
          obtain ⟨_, _, _, hlw, hrw, hp_e⟩ := hpair l r hl hr
          have hev_p := hp_e []; simp only [List.append_nil] at hev_p
          let cl := compileMRWire st.2 st.1.length l
          let cr := compileMRWire st.2 (st.1.length + cl.1.length) r; let gpre := st.1 ++ cl.1 ++ cr.1
          have hres := hstep_base l r [opG cl.2 cr.2] (le_refl 1) (by simp)
            (fun k hk => by
              have hk0 : k = 0 := by simp at hk; omega
              subst hk0; simp only [List.getElem_cons_zero, hop_v, Bool.and_eq_true, Nat.add_zero]; exact ⟨hlw, hrw⟩)
            hl hr (by
              simp only [List.length_singleton, Nat.sub_self, Nat.add_zero]
              have hlen_p : (evalTropSubGates x gpre []).length = gpre.length := by
                rw [evalTropSubGates_length, List.length_nil, Nat.zero_add]
              have hfold : evalTropSubGates x (gpre ++ [opG cl.2 cr.2]) [] =
                  evalTropSubGates x gpre [] ++ [(opG cl.2 cr.2).eval x (evalTropSubGates x gpre [])] :=
                List.foldl_append
              dsimp only [gpre, cl, cr] at hlen_p hfold ⊢
              rw [TropSubWire.eval, hfold, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (le_of_eq hlen_p), hlen_p, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some, hop_e, hev_p.1, hev_p.2, heq_g])
          simpa only [gpre, cl, cr, List.length_singleton, Nat.sub_self, Nat.add_zero, List.length_append] using hres
        have hstep_ok : (compileMRStep st g).2.length = (ov ++ [g.eval x ov]).length ∧
            (compileMRStep st g).1.length ≤ 5 * (ov ++ [g.eval x ov]).length ∧
            (∀ (j : Nat) (hj : j < (compileMRStep st g).1.length), (compileMRStep st g).1[j].valid j = true) ∧
            (∀ j, j < (compileMRStep st g).2.length →
              ((compileMRStep st g).2.getD j (.const 0)).valid (compileMRStep st g).1.length = true) ∧
            (∀ j, j < (compileMRStep st g).2.length →
              ((compileMRStep st g).2.getD j (.const 0)).eval x
                (evalTropSubGates x (compileMRStep st g).1 []) = (ov ++ [g.eval x ov]).getD j 0) := by
          cases hg_eq : g with
          | minGate l r =>
              rw [hg_eq] at hg0; simp only [MaxMinRecipGate.valid, Bool.and_eq_true] at hg0
              simpa only [compileMRStep, hg_eq] using hstep_one l r .minGate min (fun _ _ _ => rfl)
                (fun _ _ _ => rfl) hg0.1 hg0.2 (by simp only [hg_eq, MaxMinRecipGate.eval])
          | plusGate l r =>
              rw [hg_eq] at hg0; simp only [MaxMinRecipGate.valid, Bool.and_eq_true] at hg0
              simpa only [compileMRStep, hg_eq] using hstep_one l r .plusGate (· + ·) (fun _ _ _ => rfl)
                (fun _ _ _ => rfl) hg0.1 hg0.2 (by simp only [hg_eq, MaxMinRecipGate.eval])
          | maxGate l r =>
              rw [hg_eq] at hg0; simp only [MaxMinRecipGate.valid, Bool.and_eq_true] at hg0
              obtain ⟨_, _, _, hlw, hrw, hp_e⟩ := hpair l r hg0.1 hg0.2
              let gpre := st.1 ++ (compileMRWire st.2 st.1.length l).1 ++
                (compileMRWire st.2 (st.1.length + (compileMRWire st.2 st.1.length l).1.length) r).1
              let clw := (compileMRWire st.2 st.1.length l).2
              let crw := (compileMRWire st.2 (st.1.length + (compileMRWire st.2 st.1.length l).1.length) r).2
              let opG : List (TropSubGate N) :=
                [.plusGate clw crw, .minGate clw crw, .subGate (.gate gpre.length) (.gate (gpre.length + 1))]
              have hres := hstep_base l r opG (by simp [opG]) (by simp [opG]) (fun k hk => by
                rcases (by simp [opG] at hk; omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
                · simp only [opG, TropSubGate.valid, Bool.and_eq_true, List.getElem_cons_zero, Nat.add_zero]
                  exact ⟨hlw, hrw⟩
                · simp only [opG, TropSubGate.valid, Bool.and_eq_true, List.getElem_cons_succ, List.getElem_cons_zero]
                  exact ⟨tropSubWire_valid_mono (Nat.le_succ _) hlw, tropSubWire_valid_mono (Nat.le_succ _) hrw⟩
                · dsimp only [opG, gpre]
                  simp only [TropSubGate.valid, TropSubWire.valid, Bool.and_eq_true,
                    decide_eq_true_eq, List.getElem_cons_succ, List.getElem_cons_zero]
                  omega) hg0.1 hg0.2 (by
                  dsimp only [opG, List.length_cons, List.length_nil]
                  have hlen_p : (evalTropSubGates x gpre []).length = gpre.length := by
                    rw [evalTropSubGates_length, List.length_nil, Nat.zero_add]
                  have hev_app : ∀ gs1 gs2 : List (TropSubGate N),
                      evalTropSubGates x (gs1 ++ gs2) [] =
                        evalTropSubGates x gs2 (evalTropSubGates x gs1 []) := fun _ _ => List.foldl_append
                  have hev0 := hp_e []; simp only [List.append_nil] at hev0; have hev1 := hp_e [.plusGate clw crw]
                  have hs1 : evalTropSubGates x (gpre ++ [.plusGate clw crw]) [] =
                      evalTropSubGates x gpre [] ++ [l.eval x ov + r.eval x ov] := by
                    rw [hev_app]; change evalTropSubGates x gpre [] ++
                      [(TropSubGate.plusGate clw crw).eval x (evalTropSubGates x gpre [])] = _
                    simp only [TropSubGate.eval, show clw.eval x (evalTropSubGates x gpre []) = l.eval x ov
                      from hev0.1, show crw.eval x (evalTropSubGates x gpre []) = r.eval x ov from hev0.2]
                  have hs2 : evalTropSubGates x (gpre ++ [.plusGate clw crw, .minGate clw crw]) [] =
                      evalTropSubGates x gpre [] ++ [l.eval x ov + r.eval x ov, min (l.eval x ov) (r.eval x ov)] := by
                    rw [show gpre ++ [.plusGate clw crw, .minGate clw crw] =
                      (gpre ++ [.plusGate clw crw]) ++ [.minGate clw crw] by simp, hev_app]
                    change evalTropSubGates x (gpre ++ [.plusGate clw crw]) [] ++ [(TropSubGate.minGate clw crw).eval x
                      (evalTropSubGates x (gpre ++ [.plusGate clw crw]) [])] = _
                    rw [hs1]; simp only [TropSubGate.eval]
                    rw [show clw.eval x (evalTropSubGates x gpre [] ++ [l.eval x ov + r.eval x ov]) = l.eval x ov
                      from by rw [← hs1]; exact hev1.1, show crw.eval x (evalTropSubGates x gpre [] ++
                        [l.eval x ov + r.eval x ov]) = r.eval x ov from by rw [← hs1]; exact hev1.2]
                    simp only [List.append_assoc, List.cons_append, List.nil_append]
                  have hs3 : evalTropSubGates x (gpre ++ opG) [] = evalTropSubGates x gpre [] ++
                      [l.eval x ov + r.eval x ov, min (l.eval x ov) (r.eval x ov),
                        max (l.eval x ov) (r.eval x ov)] := by
                    rw [show gpre ++ opG = (gpre ++ [.plusGate clw crw, .minGate clw crw]) ++
                      [.subGate (.gate gpre.length) (.gate (gpre.length + 1))] by simp [opG], hev_app]
                    change evalTropSubGates x (gpre ++ [.plusGate clw crw, .minGate clw crw]) [] ++
                      [(TropSubGate.subGate (.gate gpre.length) (.gate (gpre.length + 1))).eval x
                        (evalTropSubGates x (gpre ++ [.plusGate clw crw, .minGate clw crw]) [])] = _
                    rw [hs2]
                    have hp0 : getElem? (evalTropSubGates x gpre [] ++ [l.eval x ov + r.eval x ov,
                        min (l.eval x ov) (r.eval x ov)]) gpre.length = some (l.eval x ov + r.eval x ov) := by
                      rw [List.getElem?_append_right (le_of_eq hlen_p), hlen_p, Nat.sub_self]; rfl
                    have hp1 : getElem? (evalTropSubGates x gpre [] ++ [l.eval x ov + r.eval x ov,
                        min (l.eval x ov) (r.eval x ov)]) (gpre.length + 1) =
                        some (min (l.eval x ov) (r.eval x ov)) := by
                      rw [List.getElem?_append_right (Nat.le_trans (le_of_eq hlen_p) (Nat.le_succ _)),
                        hlen_p, show gpre.length + 1 - gpre.length = 1 by omega]; rfl
                    simp only [TropSubGate.eval, TropSubWire.eval, List.getD_eq_getElem?_getD, hp0, hp1,
                      Option.getD_some, rat_max_eq_add_sub_min, List.append_assoc, List.cons_append, List.nil_append]
                  dsimp only [gpre] at hs3 hlen_p ⊢
                  rw [hs3, TropSubWire.eval, List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (Nat.le_trans (le_of_eq hlen_p) (Nat.le_add_right _ _)), hlen_p]
                  simp [hg_eq, MaxMinRecipGate.eval, Nat.add_sub_cancel_left])
              simpa [compileMRStep, hg_eq, gpre, clw, crw, opG, List.append_assoc, List.length_append,
                Nat.add_assoc] using hres
        simp only [List.foldl_cons, evalMaxMinRecipGates] at ih ⊢
        refine ih (compileMRStep st g) (ov ++ [g.eval x ov]) hstep_ok.1 hstep_ok.2.1 hstep_ok.2.2.1
          hstep_ok.2.2.2.1 hstep_ok.2.2.2.2 fun k hk => ?_
        have hk' := hgs (k + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at hk'
        rwa [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 k]
  have hst_all : ∀ x : Fin N → ℚ,
      let st := Φ.gates.foldl compileMRStep ([], [])
      let ov := evalMaxMinRecipGates x Φ.gates []
      st.2.length = ov.length ∧ st.1.length ≤ 5 * ov.length ∧
      (∀ (j : Nat) (hj : j < st.1.length), st.1[j].valid j = true) ∧
      (∀ j, j < st.2.length → (st.2.getD j (.const 0)).valid st.1.length = true) ∧
      (∀ j, j < st.2.length → (st.2.getD j (.const 0)).eval x (evalTropSubGates x st.1 []) = ov.getD j 0) :=
    fun x => hinv x Φ.gates ([], []) [] rfl (Nat.zero_le _) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun k hk => by simpa using hWF.2 k hk)
  let st := Φ.gates.foldl compileMRStep ([], [])
  have hlen_ov : ∀ x : Fin N → ℚ, (evalMaxMinRecipGates x Φ.gates []).length = Φ.gates.length := fun x => by
    rw [evalMaxMinRecipGates_length, List.length_nil, Nat.zero_add]
  have hst0 := hst_all (fun _ => 0); dsimp only at hst0
  obtain ⟨ho_len, ho_w, ho_g, _⟩ := compileMRWire_spec (fun _ => 0) st.1 st.2 _ hst0.1 hst0.2.2.2.1 hst0.2.2.2.2
    Φ.output (by rw [hst0.1, hlen_ov]; exact hWF.1)
  refine ⟨⟨by simpa [maxMinRecipToSub, st, List.length_append] using ho_w,
    hvalid_app st.1 _ hst0.2.2.1 ho_g⟩, ?_, fun x => ?_⟩
  · simp only [maxMinRecipToSub, TropSubCirc.size, MaxMinRecipCirc.size, List.length_append]
    have hle5 : st.1.length ≤ 5 * Φ.gates.length := by rw [← hlen_ov (fun _ => 0)]; exact hst0.2.1
    dsimp only [st] at ho_len hle5 ⊢; omega
  · have hstx := hst_all x; dsimp only at hstx
    obtain ⟨_, _, _, ho_ex⟩ := compileMRWire_spec x st.1 st.2 _ hstx.1 hstx.2.2.2.1 hstx.2.2.2.2
      Φ.output (by rw [hstx.1, hlen_ov]; exact hWF.1)
    simpa [evalTropSubCirc, maxMinRecipToSub, evalMaxMinRecipCirc] using ho_ex []

/-- Concrete Fig. 2 `7`-gate `(max, +)` circuit for `max(2x + y + 2z, 3x + z, 2y)`. -/
def fig2PlusCirc : TropMaxCirc 3 where
  gates :=
    [ .mul (.var 0) (.var 0), .mul (.gate 0) (.var 2), .mul (.var 1) (.var 2),
      .add (.gate 2) (.var 0), .mul (.gate 1) (.gate 3), .mul (.var 1) (.var 1),
      .add (.gate 4) (.gate 5) ]
  output := .gate 6

/-- Concrete Fig. 2 `6`-gate `(max, +, -x_i)` circuit `max(y, 2x + 2z) + max(y, x - z)`. -/
def fig2RecipCirc : TropMaxRecipCirc 3 where
  gates :=
    [ .mul (.var 0) (.var 2), .mul (.gate 0) (.gate 0), .mul (.var 0) (.recipVar 2),
      .add (.var 1) (.gate 1), .add (.var 1) (.gate 2), .mul (.gate 3) (.gate 4) ]
  output := .gate 5

/-- **[TR20-E4] Fig. 2 Non-Homogeneous Maximization Counterexamples (`fig2_maxRecip_vs_maxPlus_witness`):**
1. `fig2RecipCirc` (`6` gates) and `fig2PlusCirc` (`7` gates) are well-formed with nonnegative
   constants and evaluate identically on all `v ∈ ℚ_{\ge 0}^3`, yet `fig2RecipCirc` produces a
   negative exponent (`¬ IsNonLaurent`) and fails equivalence at `![0, 0, -3]` (`3 ≠ 0`).
2. `max(2x, x - y, 2y) = max(2x, 2y)` for all `0 ≤ x, 0 ≤ y`, yet fails at `(0, -1)` (`1 ≠ 0`). -/
theorem fig2_maxRecip_vs_maxPlus_witness :
    fig2RecipCirc.WellFormed ∧ fig2PlusCirc.WellFormed ∧
    fig2RecipCirc.ConstsSatisfy TropMaxRat.IsNonneg ∧
    fig2PlusCirc.ConstsSatisfy TropMaxRat.IsNonneg ∧
    fig2RecipCirc.size = 6 ∧ fig2PlusCirc.size = 7 ∧
    ¬ fig2RecipCirc.formalPoly.IsNonLaurent ∧ fig2PlusCirc.formalPoly.IsNonLaurent ∧
    (∀ v : Fin 3 → ℚ, (∀ i, 0 ≤ v i) →
      evalRecipCirc fig2RecipCirc (tropMaxVec v) (tropMaxNegVec v) =
        evalPlusMulCirc fig2PlusCirc (tropMaxVec v)) ∧
    evalRecipCirc fig2RecipCirc (tropMaxVec ![0, 0, -3]) (tropMaxNegVec ![0, 0, -3]) = .fin 3 ∧
    evalPlusMulCirc fig2PlusCirc (tropMaxVec ![0, 0, -3]) = .fin 0 ∧
    (∀ x y : ℚ, 0 ≤ x → 0 ≤ y → max (max (x + x) (x - y)) (y + y) = max (x + x) (y + y)) ∧
    max (max (0 + 0) ((0 : ℚ) - (-1))) ((-1) + (-1)) ≠ max (0 + 0) ((-1 : ℚ) + (-1)) := by
  have hR_WF : fig2RecipCirc.WellFormed := ⟨rfl, fun i hi => by
    rcases (by simp [fig2RecipCirc] at hi; omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl⟩
  have hP_WF : fig2PlusCirc.WellFormed := ⟨rfl, fun i hi => by
    rcases (by simp [fig2PlusCirc] at hi; omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl⟩
  have hR_C : fig2RecipCirc.ConstsSatisfy TropMaxRat.IsNonneg := ⟨trivial, fun g hg => by
    simp only [fig2RecipCirc, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨trivial, trivial⟩⟩
  have hP_C : fig2PlusCirc.ConstsSatisfy TropMaxRat.IsNonneg := ⟨trivial, fun g hg => by
    simp only [fig2PlusCirc, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨trivial, trivial⟩⟩
  have hR_eval : ∀ v : Fin 3 → ℚ, evalRecipCirc fig2RecipCirc (tropMaxVec v) (tropMaxNegVec v) =
      TropMaxRat.fin (max (v 1) (v 0 + v 2 + (v 0 + v 2)) + max (v 1) (v 0 + -v 2)) := fun v => by
    simp [evalRecipCirc, fig2RecipCirc, evalRecipGates, RecipGate.eval, RecipWire.eval,
      tropMaxVec, tropMaxNegVec, List.getD]; rfl
  have hP_eval : ∀ v : Fin 3 → ℚ, evalPlusMulCirc fig2PlusCirc (tropMaxVec v) =
      TropMaxRat.fin (max (v 0 + v 0 + v 2 + max (v 1 + v 2) (v 0)) (v 1 + v 1)) := fun v => by
    simp [evalPlusMulCirc, fig2PlusCirc, evalPlusMulGates, PlusMulGate.eval, PlusMulWire.eval,
      tropMaxVec, List.getD]; rfl
  have hnot_nl : ¬ fig2RecipCirc.formalPoly.IsNonLaurent := by
    intro hnl
    have h0 : fig2RecipCirc.formalPoly.eval (tropMaxVec 0) (tropMaxNegVec 0) = .fin 0 := by
      rw [← evalRecipCirc_eq_formalPoly_eval fig2RecipCirc (tropMaxVec_mul_neg 0), hR_eval]; simp
    have hneg : fig2RecipCirc.formalPoly.eval (tropMaxVec ![0, 0, -3]) (tropMaxNegVec ![0, 0, -3]) = .fin 3 := by
      rw [← evalRecipCirc_eq_formalPoly_eval fig2RecipCirc (tropMaxVec_mul_neg _), hR_eval]; norm_num
    have hle : tropMaxLe (fig2RecipCirc.formalPoly.eval (tropMaxVec ![0, 0, -3])
        (tropMaxNegVec ![0, 0, -3])) (.fin 0) := by
      refine tropMax_sum_le_of_forall fig2RecipCirc.formalPoly.supp _ _ fun m hm => ?_
      rw [evalLaurentMonom_tropMax]; have hmnz := (fig2RecipCirc.formalPoly.mem_supp_iff m).mp hm
      cases hc : fig2RecipCirc.formalPoly.coeff m with
      | bot => exact False.elim (hmnz hc)
      | fin cm =>
          have hm0 := tropMax_mem_le_eval fig2RecipCirc.formalPoly (tropMaxVec 0) (tropMaxNegVec 0) hm
          rw [hc, evalLaurentMonom_tropMax, h0] at hm0
          change cm + innerProd m 0 ≤ 0 at hm0
          have hcm0 : cm ≤ 0 := by simpa [innerProd] using hm0
          have hip : innerProd m ![0, 0, (-3 : ℚ)] ≤ 0 := by
            unfold innerProd; rw [Fin.sum_univ_three]
            have h2q : (0 : ℚ) ≤ (m.exp 2 : ℚ) := Int.cast_nonneg (hnl m hm 2)
            change (m.exp 0 : ℚ) * 0 + (m.exp 1 : ℚ) * 0 + (m.exp 2 : ℚ) * (-3) ≤ 0; linarith
          change cm + innerProd m ![0, 0, (-3 : ℚ)] ≤ 0; exact add_nonpos hcm0 hip
    rw [hneg] at hle; norm_num [tropMaxLe] at hle
  refine ⟨hR_WF, hP_WF, hR_C, hP_C, rfl, rfl, hnot_nl, fig2PlusCirc.formalPoly_isNonLaurent,
    fun v hv => ?_, by rw [hR_eval]; norm_num, by rw [hP_eval]; norm_num, fun x y hx hy => ?_, by norm_num⟩
  · rw [hR_eval, hP_eval]; congr 1
    have h0 := hv 0; have h1 := hv 1; have h2 := hv 2; simp only [max_def]; split_ifs <;> linarith
  · simp only [max_def]; split_ifs <;> linarith

/-! ## Section 4: Proposition 2, Clique, Permanent, & BMM Tropical Lower Bounds -/

/-- Input or internal wire of a subtraction-free `(min, +, max)` circuit over `ℚ_{\ge 0}`. -/
inductive MinMaxTropWire (N : Nat) where
  -- Constant weight `c : ℚ`.
  | const (c : ℚ)
  -- Input variable weight `x_i`.
  | var (i : Fin N)
  -- Internal gate wire at topological index `idx`.
  | gate (idx : Nat)
  deriving DecidableEq, Repr

/-- Binary gate in a `(min, +, max)` circuit. -/
inductive MinMaxTropGate (N : Nat) where
  -- Minimum gate `min l r`.
  | minGate (l r : MinMaxTropWire N)
  -- Maximum gate `max l r`.
  | maxGate (l r : MinMaxTropWire N)
  -- Tropical addition gate `l + r`.
  | plusGate (l r : MinMaxTropWire N)
  deriving DecidableEq, Repr

/-- Subtraction-free `(min, +, max)` circuit over `ℚ_{\ge 0}^N`. -/
structure MinMaxTropCirc (N : Nat) where
  -- Topologically ordered binary gates.
  gates : List (MinMaxTropGate N)
  -- Output wire.
  output : MinMaxTropWire N
  deriving DecidableEq, Repr

/-- Gate count of a `MinMaxTropCirc`. -/
def MinMaxTropCirc.size {N : Nat} (C : MinMaxTropCirc N) : Nat := C.gates.length
/-- Wire index validity for `MinMaxTropWire`. -/
def MinMaxTropWire.valid {N : Nat} (bound : Nat) : MinMaxTropWire N → Bool
  | .const _ => true | .var _ => true | .gate idx => decide (idx < bound)
/-- Gate index validity for `MinMaxTropGate`. -/
def MinMaxTropGate.valid {N : Nat} (bound : Nat) : MinMaxTropGate N → Bool
  | .minGate l r => l.valid bound && r.valid bound | .maxGate l r => l.valid bound && r.valid bound
  | .plusGate l r => l.valid bound && r.valid bound
/-- Well-formedness of a `MinMaxTropCirc`. -/
def MinMaxTropCirc.WellFormed {N : Nat} (C : MinMaxTropCirc N) : Prop :=
  C.output.valid C.gates.length = true ∧ ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].valid i = true
/-- Nonnegativity predicate for `MinMaxTropCirc` constants. -/
def MinMaxTropCirc.NonnegConsts {N : Nat} (C : MinMaxTropCirc N) : Prop :=
  (match C.output with | .const c => 0 ≤ c | _ => True) ∧
  ∀ g ∈ C.gates, match g with
    | .minGate l r | .maxGate l r | .plusGate l r =>
        (match l with | .const c => 0 ≤ c | _ => True) ∧ (match r with | .const c => 0 ≤ c | _ => True)
/-- Evaluate a `MinMaxTropWire`. -/
def MinMaxTropWire.eval {N : Nat} (x : Fin N → ℚ) (vals : List ℚ) : MinMaxTropWire N → ℚ
  | .const c => c | .var i => x i | .gate idx => vals.getD idx 0
/-- Evaluate a `MinMaxTropGate`. -/
def MinMaxTropGate.eval {N : Nat} (x : Fin N → ℚ) (vals : List ℚ) : MinMaxTropGate N → ℚ
  | .minGate l r => min (l.eval x vals) (r.eval x vals)
  | .maxGate l r => max (l.eval x vals) (r.eval x vals) | .plusGate l r => l.eval x vals + r.eval x vals
/-- Sequential gate-list evaluation for `MinMaxTropGate`. -/
def evalMinMaxTropGates {N : Nat} (x : Fin N → ℚ) (gs : List (MinMaxTropGate N)) (acc : List ℚ) : List ℚ :=
  gs.foldl (fun vals g => vals ++ [g.eval x vals]) acc
/-- Evaluate a `MinMaxTropCirc`. -/
def MinMaxTropCirc.eval {N : Nat} (C : MinMaxTropCirc N) (x : Fin N → ℚ) : ℚ :=
  C.output.eval x (evalMinMaxTropGates x C.gates [])
/-- Project `MinMaxTropWire` via threshold `x ↦ decide (0 < x)` to `MonoWire`. -/
def tropToMonoBoolWire {N : Nat} : MinMaxTropWire N → MonoWire N
  | .const c => .const (decide (0 < c)) | .var i => .var i | .gate idx => .gate idx
/-- Project `MinMaxTropGate` to `MonoGate` (`min ↦ and`, `max/+ ↦ or`). -/
def tropToMonoBoolGate {N : Nat} : MinMaxTropGate N → MonoGate N
  | .minGate l r => .and (tropToMonoBoolWire l) (tropToMonoBoolWire r)
  | .maxGate l r => .or (tropToMonoBoolWire l) (tropToMonoBoolWire r)
  | .plusGate l r => .or (tropToMonoBoolWire l) (tropToMonoBoolWire r)
/-- Project `MinMaxTropCirc` to `MonotoneCircuit` (`[TR20-178 Appendix A]`). -/
def tropToMonoBool {N : Nat} (C : MinMaxTropCirc N) : MonotoneCircuit N :=
  ⟨C.gates.map tropToMonoBoolGate, tropToMonoBoolWire C.output⟩
/-- De Morgan dual of a `MonoWire` (`const b ↦ const (!b)`). -/
def dualMonoWire {N : Nat} : MonoWire N → MonoWire N
  | .const b => .const (!b) | .var i => .var i | .gate idx => .gate idx
/-- De Morgan dual of a `MonoGate` (`and ↔ or`). -/
def dualMonoGate {N : Nat} : MonoGate N → MonoGate N
  | .and l r => .or (dualMonoWire l) (dualMonoWire r) | .or l r => .and (dualMonoWire l) (dualMonoWire r)
/-- De Morgan dual of a `MonotoneCircuit` of identical size. -/
def dualMonoCirc {N : Nat} (C : MonotoneCircuit N) : MonotoneCircuit N :=
  ⟨C.gates.map dualMonoGate, dualMonoWire C.output⟩

/-- De Morgan duality identity: `(dualMonoCirc C).eval z = !(C.eval (fun i => !(z i)))`. -/
theorem eval_dualMonoCirc {N : Nat} (C : MonotoneCircuit N) (hWF : C.WellFormed) (z : Assignment N) :
    (dualMonoCirc C).eval z = !(C.eval (fun i => !(z i))) := by
  have hw : ∀ (vals : List Bool) (w : MonoWire N), w.valid vals.length = true →
      (dualMonoWire w).eval z (vals.map Bool.not) = !(w.eval (fun i => !(z i)) vals) := by
    intro vals w hwv; cases w with
    | const _ => rfl
    | var _ => simp [dualMonoWire, MonoWire.eval]
    | gate idx =>
        rw [MonoWire.valid, decide_eq_true_eq] at hwv
        induction vals generalizing idx with
        | nil => simp at hwv
        | cons _ _ ih => cases idx with | zero => rfl | succ k => exact ih k (Nat.lt_of_succ_lt_succ hwv)
  have hgs : ∀ (gs : List (MonoGate N)) (acc : List Bool),
      (∀ (k : Nat) (hk : k < gs.length), gs[k].valid (acc.length + k) = true) →
      evalMonoGates z (gs.map dualMonoGate) (acc.map Bool.not) =
        (evalMonoGates (fun i => !(z i)) gs acc).map Bool.not := by
    intro gs; induction gs with
    | nil => intro acc _; rfl
    | cons g gs ih =>
        intro acc hgv
        have hg0 : g.valid acc.length = true := by
          have h0 := hgv 0 (by simp); simp only [List.getElem_cons_zero, Nat.add_zero] at h0; exact h0
        have hg : (dualMonoGate g).eval z (acc.map Bool.not) = !(g.eval (fun i => !(z i)) acc) := by
          rcases g with ⟨l, r⟩ | ⟨l, r⟩ <;> {
            simp only [MonoGate.valid, Bool.and_eq_true] at hg0
            simp [dualMonoGate, MonoGate.eval, hw _ _ hg0.1, hw _ _ hg0.2] }
        simp only [List.map_cons, evalMonoGates, List.foldl_cons] at ih ⊢
        change evalMonoGates z (gs.map dualMonoGate) (acc.map Bool.not ++ [_]) = _
        rw [hg, ← List.map_singleton, ← List.map_append]
        refine ih (acc ++ [g.eval (fun i => !(z i)) acc]) fun k hk => ?_
        have hk' := hgv (k + 1) (by simp; omega); simp only [List.getElem_cons_succ] at hk'
        rwa [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 k]
  have hel : ∀ (gs : List (MonoGate N)) (acc : List Bool),
      (evalMonoGates (fun i => !(z i)) gs acc).length = acc.length + gs.length := by
    intro gs; induction gs with
    | nil => intro acc; rfl
    | cons g gs ih => intro acc; change (evalMonoGates _ gs (acc ++ [g.eval _ acc])).length = _; rw [ih]; simp; omega
  unfold MonotoneCircuit.eval dualMonoCirc
  rw [show ([] : List Bool) = ([] : List Bool).map Bool.not from rfl,
    hgs C.gates [] (fun k hk => by simpa using hWF.2 k hk)]
  exact hw _ C.output (by simpa [hel] using hWF.1)

/-- Threshold identities for nonnegative rationals under `min`, `max`, and `+`. -/
theorem bool_pos_hom_ops {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    decide (0 < min a b) = (decide (0 < a) && decide (0 < b)) ∧
    decide (0 < max a b) = (decide (0 < a) || decide (0 < b)) ∧
    decide (0 < a + b) = (decide (0 < a) || decide (0 < b)) := by
  rcases lt_or_eq_of_le ha with ha' | rfl <;> rcases lt_or_eq_of_le hb with hb' | rfl
  · simp [ha', hb', lt_min ha' hb', lt_max_iff.mpr (Or.inl ha'), add_pos ha' hb']
  · simp [ha', min_eq_right (le_of_lt ha'), max_eq_left (le_of_lt ha')]
  · simp [hb', min_eq_left (le_of_lt hb'), max_eq_right (le_of_lt hb')]
  · simp

/-- **TR20-178 Proposition 2 (`tropMinMax_to_monotoneBool_dual`):**
Every `C : MinMaxTropCirc N` with nonnegative constants projects via `dualMonoCirc (tropToMonoBool C)`
to a `MonotoneCircuit N` of identical size `C.size` deciding `C.eval (if z i then 0 else 1) = 0`. -/
theorem tropMinMax_to_monotoneBool_dual {N : Nat} (C : MinMaxTropCirc N) (hC : C.NonnegConsts) :
    (dualMonoCirc (tropToMonoBool C)).size = C.size ∧
    (C.WellFormed → (dualMonoCirc (tropToMonoBool C)).WellFormed) ∧
    (∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) → 0 ≤ C.eval x ∧
      decide (0 < C.eval x) = (tropToMonoBool C).eval (fun i => decide (0 < x i))) ∧
    (C.WellFormed → ∀ z : Assignment N, (dualMonoCirc (tropToMonoBool C)).eval z =
      decide (C.eval (fun i => if z i then 0 else 1) = 0)) := by
  have hev_gen : ∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
      0 ≤ C.eval x ∧ decide (0 < C.eval x) = (tropToMonoBool C).eval (fun i => decide (0 < x i)) := by
    intro x hx; let th : ℚ → Bool := fun q => decide (0 < q)
    have hw : ∀ (vals : List ℚ) (_ : ∀ v ∈ vals, 0 ≤ v) (w : MinMaxTropWire N)
        (_ : match w with | .const c => 0 ≤ c | _ => True),
        0 ≤ w.eval x vals ∧ th (w.eval x vals) =
          (tropToMonoBoolWire w).eval (fun i => th (x i)) (vals.map th) := by
      intro vals hvals w hwC; cases w with
      | const c => exact ⟨hwC, rfl⟩ | var i => exact ⟨hx i, rfl⟩
      | gate idx => induction vals generalizing idx with
        | nil => simp [MinMaxTropWire.eval, tropToMonoBoolWire, MonoWire.eval, List.getD, th]
        | cons v _ ih => cases idx with
          | zero => exact ⟨hvals v List.mem_cons_self, rfl⟩
          | succ k => exact ih (fun u hu => hvals u (List.mem_cons_of_mem v hu)) k trivial
    have hgs : ∀ (gs : List (MinMaxTropGate N)) (acc : List ℚ),
        (∀ g ∈ gs, match g with
          | .minGate l r | .maxGate l r | .plusGate l r =>
              (match l with | .const c => 0 ≤ c | _ => True) ∧
              (match r with | .const c => 0 ≤ c | _ => True)) →
        (∀ v ∈ acc, 0 ≤ v) → (∀ v ∈ evalMinMaxTropGates x gs acc, 0 ≤ v) ∧
        evalMonoGates (fun i => th (x i)) (gs.map tropToMonoBoolGate) (acc.map th) =
          (evalMinMaxTropGates x gs acc).map th := by
      intro gs; induction gs with
      | nil => intro acc _ hacc; exact ⟨hacc, rfl⟩
      | cons g gs ih =>
          intro acc hgC hacc; have hg0 := hgC g List.mem_cons_self
          have hg_next : 0 ≤ g.eval x acc ∧
              (tropToMonoBoolGate g).eval (fun i => th (x i)) (acc.map th) = th (g.eval x acc) := by
            cases g with
            | minGate l r =>
                have hl := hw acc hacc l hg0.1; have hr := hw acc hacc r hg0.2
                exact ⟨le_min hl.1 hr.1, by simp [tropToMonoBoolGate, MonoGate.eval, MinMaxTropGate.eval,
                  hl.2, hr.2, (bool_pos_hom_ops hl.1 hr.1).1, th]⟩
            | maxGate l r =>
                have hl := hw acc hacc l hg0.1; have hr := hw acc hacc r hg0.2
                exact ⟨le_max_iff.mpr (Or.inl hl.1), by simp [tropToMonoBoolGate, MonoGate.eval,
                  MinMaxTropGate.eval, hl.2, hr.2, (bool_pos_hom_ops hl.1 hr.1).2.1, th]⟩
            | plusGate l r =>
                have hl := hw acc hacc l hg0.1; have hr := hw acc hacc r hg0.2
                exact ⟨add_nonneg hl.1 hr.1, by simp [tropToMonoBoolGate, MonoGate.eval,
                  MinMaxTropGate.eval, hl.2, hr.2, (bool_pos_hom_ops hl.1 hr.1).2.2, th]⟩
          have hacc' : ∀ v ∈ acc ++ [g.eval x acc], 0 ≤ v := fun v hv => by
            rcases List.mem_append.mp hv with h1 | h2
            exacts [hacc v h1, by rw [List.mem_singleton.mp h2]; exact hg_next.1]
          have ih' := ih (acc ++ [g.eval x acc]) (fun g' hg' => hgC g' (List.mem_cons_of_mem g hg')) hacc'
          refine ⟨ih'.1, ?_⟩
          simp only [List.map_cons, evalMonoGates, List.foldl_cons, evalMinMaxTropGates] at ih' ⊢
          change evalMonoGates (fun i => th (x i)) (gs.map tropToMonoBoolGate) (acc.map th ++ [_]) = _
          rw [hg_next.2, ← List.map_singleton, ← List.map_append]; exact ih'.2
    have hfin := hgs C.gates [] hC.2 (fun _ h => by cases h)
    have hcw := hw (evalMinMaxTropGates x C.gates []) hfin.1 C.output hC.1
    rw [← hfin.2] at hcw; exact hcw
  have hTMB_WF : C.WellFormed → (tropToMonoBool C).WellFormed := fun hWF => by
    have hwv : ∀ (b : Nat) (w : MinMaxTropWire N), w.valid b = true → (tropToMonoBoolWire w).valid b = true
      | _, .const _, _ => rfl | _, .var _, _ => rfl | _, .gate _, hw => hw
    refine ⟨by simpa [tropToMonoBool] using hwv _ _ hWF.1, fun i hi => ?_⟩
    simp only [tropToMonoBool, List.length_map] at hi; simp only [tropToMonoBool, List.getElem_map]
    have hg := hWF.2 i hi
    rcases hg0 : C.gates[i] with ⟨l, r⟩ | ⟨l, r⟩ | ⟨l, r⟩ <;> {
      rw [hg0] at hg; simp only [MinMaxTropGate.valid, Bool.and_eq_true] at hg
      simp [tropToMonoBoolGate, MonoGate.valid, hwv _ _ hg.1, hwv _ _ hg.2] }
  have hDW_WF : ∀ {D : MonotoneCircuit N}, D.WellFormed → (dualMonoCirc D).WellFormed := fun {D} hWF => by
    have hwv : ∀ (b : Nat) (w : MonoWire N), w.valid b = true → (dualMonoWire w).valid b = true
      | _, .const _, _ => rfl | _, .var _, _ => rfl | _, .gate _, hw => hw
    refine ⟨by simpa [dualMonoCirc] using hwv _ _ hWF.1, fun i hi => ?_⟩
    simp only [dualMonoCirc, List.length_map] at hi; simp only [dualMonoCirc, List.getElem_map]
    have hg := hWF.2 i hi
    rcases hg0 : D.gates[i] with ⟨l, r⟩ | ⟨l, r⟩ <;> {
      rw [hg0] at hg; simp only [MonoGate.valid, Bool.and_eq_true] at hg
      simp [dualMonoGate, MonoGate.valid, hwv _ _ hg.1, hwv _ _ hg.2] }
  refine ⟨by simp [dualMonoCirc, tropToMonoBool, MonotoneCircuit.size, MinMaxTropCirc.size],
    fun hWF => hDW_WF (hTMB_WF hWF), hev_gen, fun hWF z => ?_⟩
  · let w_z : Fin N → ℚ := fun i => if z i then 0 else 1
    have hwz : ∀ i, 0 ≤ w_z i := fun i => by dsimp [w_z]; split_ifs <;> norm_num
    have hdual := eval_dualMonoCirc (tropToMonoBool C) (hTMB_WF hWF) z
    have hnot_z : (fun i => !(z i)) = fun i => decide (0 < w_z i) := funext fun i => by
      dsimp [w_z]; by_cases hzi : z i <;> simp [hzi]
    rw [hnot_z, ← (hev_gen w_z hwz).2] at hdual
    have hw_le : 0 ≤ C.eval w_z := (hev_gen w_z hwz).1
    rw [hdual]; dsimp only [w_z] at hw_le ⊢
    rcases lt_or_eq_of_le hw_le with hpos | heq0
    · simp [hpos, ne_of_gt hpos]
    · simp [← heq0]

/-- Specification of a `(min, +, max)` circuit deciding zero-cost `k`-Clique (`min_S ∑ w = 0`)
on all nonnegative edge weights `w : Fin (n * n) → ℚ`. -/
def IsTropMinCliqueCirc (n k : Nat) (C : MinMaxTropCirc (n * n)) : Prop :=
  C.WellFormed ∧ C.NonnegConsts ∧
  ∀ w : Fin (n * n) → ℚ, (∀ e, 0 ≤ w e) →
    (C.eval w = 0 ↔ hasClique n k (fun e => decide (w e = 0)))

/-- Equivalence between `0`-cost `k`-clique edge weight sum and `hasClique` for `w ≥ 0`. -/
theorem cliqueWeightZero_iff_hasClique (n k : Nat) (w : Fin (n * n) → ℚ) (hw : ∀ e, 0 ≤ w e) :
    (∃ S : Finset (Fin n), S.card = k ∧
      (∑ u ∈ S, ∑ v ∈ S, if u ≠ v then w (edgeVar n u v) else 0) = 0) ↔
    hasClique n k (fun e => decide (w e = 0)) := by
  constructor
  · rintro ⟨S, hS, hsum⟩; refine ⟨S, hS, fun u hu v hv huv => ?_⟩
    have h1 : (∑ v' ∈ S, if u ≠ v' then w (edgeVar n u v') else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u' _ => Finset.sum_nonneg fun v' _ => by
        split_ifs <;> first | exact hw _ | exact le_refl 0).mp hsum u hu
    have h2 : (if u ≠ v then w (edgeVar n u v) else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v' _ => by
        split_ifs <;> first | exact hw _ | exact le_refl 0).mp h1 v hv
    exact decide_eq_true (by simpa [huv] using h2)
  · rintro ⟨S, hS, hcl⟩
    refine ⟨S, hS, Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_⟩
    split_ifs with huv; exacts [of_decide_eq_true (hcl u hu v hv huv), rfl]
/-- **Unconditional Exponential `(min, +, max)` Lower Bound for Clique (`tropMinMax_clique_exp_lower_bound`):**
For all `t ≥ 2` and `n ≥ 256 * t^8`, any well-formed `(min, +, max)` circuit with nonnegative
constants computing minimum-weight `(t^2 + 1)`-Clique has size `≥ 2^t`. -/
theorem tropMinMax_clique_exp_lower_bound {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    {C : MinMaxTropCirc (n * n)} (hC : IsTropMinCliqueCirc n (t ^ 2 + 1) C) :
    2 ^ t ≤ C.size := by
  obtain ⟨hsz, _, _, hdual⟩ := tropMinMax_to_monotoneBool_dual C hC.2.1
  have hcomp : ComputesClique n (t ^ 2 + 1) (dualMonoCirc (tropToMonoBool C)) := fun z => by
    rw [hdual hC.1 z, decide_eq_true_eq, hC.2.2 _ (fun e => by split_ifs <;> norm_num)]
    have hpred : (fun e => decide ((if z e then (0 : ℚ) else 1) = 0)) = z := funext fun e => by
      cases z e <;> norm_num
    rw [hpred]
  rw [← hsz]
  exact razborov_alon_boppana_clique_lower_bound ht hn hcomp
/-- Formal `(min, +)` tropical permanent polynomial `tropPerm n`. -/
def tropPermPoly (n : Nat) : LaurentPoly TropMinRat (n * n) where
  supp := (permSupport n).image LaurentMonom.ofMonomial
  coeff m := if m ∈ (permSupport n).image LaurentMonom.ofMonomial then 1 else 0
  mem_supp_iff m := by
    by_cases h : m ∈ (permSupport n).image LaurentMonom.ofMonomial <;>
      simp [h, (one_ne_zero : (1 : TropMinRat) ≠ 0)]
/-- Project a `(min, +)` wire to a `MonoAlgWire`. -/
def tropMinWireToMonoAlg {N : Nat} : PlusMulWire TropMinRat N → MonoAlgWire N
  | .const .top => .const 0
  | .const (.fin _) => .const 1
  | .var i => .var i
  | .gate idx => .gate idx
/-- Project a `(min, +)` gate to a `MonoAlgGate`. -/
def tropMinGateToMonoAlg {N : Nat} : PlusMulGate TropMinRat N → MonoAlgGate N
  | .add l r => .add (tropMinWireToMonoAlg l) (tropMinWireToMonoAlg r)
  | .mul l r => .mul (tropMinWireToMonoAlg l) (tropMinWireToMonoAlg r)
/-- Project a `(min, +)` circuit to a `MonotoneAlgCirc` preserving monomial support. -/
def tropMinToMonoAlg {N : Nat} (C : TropMinCirc N) : MonotoneAlgCirc N :=
  ⟨C.gates.map tropMinGateToMonoAlg, tropMinWireToMonoAlg C.output⟩
/-- Support-matching invariant between `MonoFormalPoly` and `LaurentPoly TropMinRat`. -/
def MonoTropSupportsMatch {N : Nat} (Pm : PNP.MonotoneAlgebraicCore.MonoFormalPoly N)
    (Pt : LaurentPoly TropMinRat N) : Prop :=
  Pm.Valid ∧ Pt.IsNonLaurent ∧
  ∀ m : Monomial N, m ∈ Pm.supp ↔ LaurentMonom.ofMonomial m ∈ Pt.supp

/-- `tropMinToMonoAlg` preserves `size`, `WellFormed`, and monomial support. -/
theorem tropMinToMonoAlg_spec {N : Nat} (C : TropMinCirc N) (hWF : C.WellFormed) :
    (tropMinToMonoAlg C).size = C.size ∧ (tropMinToMonoAlg C).WellFormed ∧
    ∀ m : Monomial N, m ∈ monomialSupport (tropMinToMonoAlg C) ↔
      LaurentMonom.ofMonomial m ∈ C.formalPoly.supp := by
  have hof_inj : Function.Injective (@LaurentMonom.ofMonomial N) := fun _ _ h => by
    ext i; exact Int.ofNat.inj (congrFun (congrArg LaurentMonom.exp h) i)
  have hfa : ∀ {l₁ l₂ : List (PNP.MonotoneAlgebraicCore.MonoFormalPoly N)}
      {r₁ r₂ : List (LaurentPoly TropMinRat N)},
      List.Forall₂ MonoTropSupportsMatch l₁ r₁ → List.Forall₂ MonoTropSupportsMatch l₂ r₂ →
      List.Forall₂ MonoTropSupportsMatch (l₁ ++ l₂) (r₁ ++ r₂) := fun h1 h2 => by
    induction h1 with | nil => exact h2 | cons hx _ ih => exact List.Forall₂.cons hx ih
  have hwire : ∀ (accM : List (PNP.MonotoneAlgebraicCore.MonoFormalPoly N))
      (accT : List (LaurentPoly TropMinRat N)), List.Forall₂ MonoTropSupportsMatch accM accT →
      ∀ w : PlusMulWire TropMinRat N,
        MonoTropSupportsMatch ((tropMinWireToMonoAlg w).formalPoly accM) (w.formalPoly accT) := by
    intro accM accT hall w; cases w with
    | const c => cases c with
      | top => exact ⟨PNP.MonotoneAlgebraicCore.MonoFormalPoly.valid_const 0,
          LaurentPoly.isNonLaurent_const (0 : TropMinRat), fun m => by simp [tropMinWireToMonoAlg,
            PNP.MonotoneAlgebraicCore.MonoAlgWire.formalPoly, PNP.MonotoneAlgebraicCore.MonoFormalPoly.constPoly,
            PlusMulWire.formalPoly, show TropMinRat.top = (0 : TropMinRat) from rfl, LaurentPoly.const]⟩
      | fin q =>
          refine ⟨PNP.MonotoneAlgebraicCore.MonoFormalPoly.valid_const 1,
            LaurentPoly.isNonLaurent_const (.fin q : TropMinRat), fun m => ?_⟩
          simp [tropMinWireToMonoAlg, PNP.MonotoneAlgebraicCore.MonoAlgWire.formalPoly,
            PNP.MonotoneAlgebraicCore.MonoFormalPoly.constPoly, PlusMulWire.formalPoly, LaurentPoly.mem_supp_const]
          exact ⟨fun h => by subst h; ext; rfl, fun h => hof_inj h⟩
    | var i =>
        refine ⟨PNP.MonotoneAlgebraicCore.MonoFormalPoly.valid_var i,
          LaurentPoly.isNonLaurent_monom (LaurentMonom.isNonNegMonom_unit i), fun m => ?_⟩
        simp only [tropMinWireToMonoAlg, PNP.MonotoneAlgebraicCore.MonoAlgWire.formalPoly,
          PNP.MonotoneAlgebraicCore.MonoFormalPoly.varPoly, Finset.mem_singleton, PlusMulWire.formalPoly,
          LaurentPoly.var, LaurentPoly.monom, show (1 : TropMinRat) ≠ 0 from one_ne_zero, ↓reduceIte]
        exact ⟨fun h => by subst h; ext j; simp [LaurentMonom.ofMonomial, LaurentMonom.unitMonom,
            PNP.MonotoneAlgebraicCore.Monomial.single],
          fun h => hof_inj (by rw [h]; ext j; simp [LaurentMonom.ofMonomial, LaurentMonom.unitMonom,
            PNP.MonotoneAlgebraicCore.Monomial.single])⟩
    | gate idx => induction hall generalizing idx with
      | nil => exact ⟨PNP.MonotoneAlgebraicCore.MonoFormalPoly.valid_zero N,
          LaurentPoly.isNonLaurent_zero TropMinRat N, fun m => by simp [tropMinWireToMonoAlg,
            PNP.MonotoneAlgebraicCore.MonoAlgWire.formalPoly, PNP.MonotoneAlgebraicCore.MonoFormalPoly.zeroPoly,
            PlusMulWire.formalPoly, List.getD, LaurentPoly.zero]⟩
      | @cons _ _ _ _ hab _ ih => cases idx with | zero => exact hab | succ k => exact ih k
  have hgs : ∀ (gs : List (PlusMulGate TropMinRat N))
      (accM : List (PNP.MonotoneAlgebraicCore.MonoFormalPoly N)) (accT : List (LaurentPoly TropMinRat N)),
      List.Forall₂ MonoTropSupportsMatch accM accT → List.Forall₂ MonoTropSupportsMatch
        (formalPolyMonoGates (gs.map tropMinGateToMonoAlg) accM) (formalPolyPlusMulGates gs accT) := by
    intro gs; induction gs with
    | nil => intro accM accT h; exact h
    | cons g gs ih =>
        intro accM accT hall
        have hg : MonoTropSupportsMatch ((tropMinGateToMonoAlg g).formalPoly accM) (g.formalPoly accT) := by
          cases g with
          | add l r =>
              have hl := hwire accM accT hall l; have hr := hwire accM accT hall r
              exact ⟨PNP.MonotoneAlgebraicCore.MonoFormalPoly.valid_add hl.1 hr.1,
                LaurentPoly.isNonLaurent_add hl.2.1 hr.2.1, fun m => by simp [tropMinGateToMonoAlg,
                  PNP.MonotoneAlgebraicCore.MonoAlgGate.formalPoly, PNP.MonotoneAlgebraicCore.MonoFormalPoly.addPoly,
                  PlusMulGate.formalPoly, LaurentPoly.add, hl.2.2, hr.2.2]⟩
          | mul l r =>
              have hl := hwire accM accT hall l; have hr := hwire accM accT hall r
              refine ⟨PNP.MonotoneAlgebraicCore.MonoFormalPoly.valid_mul hl.1 hr.1,
                LaurentPoly.isNonLaurent_mul hl.2.1 hr.2.1, fun m => ?_⟩
              simp only [tropMinGateToMonoAlg, PNP.MonotoneAlgebraicCore.MonoAlgGate.formalPoly,
                PNP.MonotoneAlgebraicCore.MonoFormalPoly.mulPoly, PNP.MonotoneAlgebraicCore.mem_minkowskiSum,
                PlusMulGate.formalPoly, LaurentPoly.mul, Finset.mem_image, Finset.mem_product, Prod.exists]
              constructor
              · rintro ⟨a, ha, b, hb, rfl⟩
                exact ⟨_, _, ⟨(hl.2.2 a).mp ha, (hr.2.2 b).mp hb⟩, (LaurentMonom.ofMonomial_add a b).symm⟩
              · rintro ⟨p, q, ⟨hp, hq⟩, hpq⟩
                have ha := LaurentMonom.ofMonomial_toNonNegMonomial (hl.2.1 p hp)
                have hb := LaurentMonom.ofMonomial_toNonNegMonomial (hr.2.1 q hq)
                refine ⟨p.toNonNegMonomial, (hl.2.2 _).mpr (by rwa [ha]), q.toNonNegMonomial,
                  (hr.2.2 _).mpr (by rwa [hb]), hof_inj (by rw [LaurentMonom.ofMonomial_add, ha, hb, hpq])⟩
        exact ih _ _ (hfa hall (List.Forall₂.cons hg List.Forall₂.nil))
  have hWF' : (tropMinToMonoAlg C).WellFormed := by
    have hwv : ∀ (b : Nat) (w : PlusMulWire TropMinRat N), w.valid b = true →
        (tropMinWireToMonoAlg w).valid b = true := fun b w hw => by
      cases w with | const c => cases c <;> rfl | var _ => rfl | gate _ => exact hw
    refine ⟨by simpa [tropMinToMonoAlg] using hwv _ _ hWF.1, fun i hi => ?_⟩
    simp only [tropMinToMonoAlg, List.length_map] at hi; simp only [tropMinToMonoAlg, List.getElem_map]
    have hg := hWF.2 i hi
    rcases hgi : C.gates[i] with ⟨l, r⟩ | ⟨l, r⟩ <;> {
      rw [hgi] at hg; simp only [PlusMulGate.valid, Bool.and_eq_true] at hg
      simp [tropMinGateToMonoAlg, PNP.MonotoneAlgebraicCore.MonoAlgGate.valid, hwv _ _ hg.1, hwv _ _ hg.2] }
  refine ⟨by simp [tropMinToMonoAlg, MonotoneAlgCirc.size, PlusMulCirc.size], hWF', ?_⟩
  exact (hwire _ _ (hgs C.gates [] [] List.Forall₂.nil) C.output).2.2

/-- Public factorial symmetry helpers matching `JerrumSnirMonotoneSeparations`. -/
theorem factorial_prod_mono_left_trop : ∀ (d a n : Nat), 2 * (a + d) ≤ n →
    (a + d).factorial * (n - (a + d)).factorial ≤ a.factorial * (n - a).factorial
  | 0, _, _, _ => by simp
  | d + 1, a, n, h2 => by
      have ih := factorial_prod_mono_left_trop d a n (by omega)
      have hsub : n - (a + d) = (n - (a + d + 1)) + 1 := by omega
      rw [← Nat.add_assoc a d 1, Nat.factorial_succ (a + d)]
      have hle : a + d + 1 ≤ n - (a + d + 1) + 1 := by omega
      calc ((a + d + 1) * (a + d).factorial) * (n - (a + d + 1)).factorial
        _ = (a + d + 1) * ((a + d).factorial * (n - (a + d + 1)).factorial) := by ring
        _ ≤ (n - (a + d + 1) + 1) * ((a + d).factorial * (n - (a + d + 1)).factorial) := Nat.mul_le_mul_right _ hle
        _ = (a + d).factorial * (n - (a + d)).factorial := by rw [hsub, Nat.factorial_succ (n - (a + d + 1))]; ring
        _ ≤ a.factorial * (n - a).factorial := ih
/-- Symmetry interval bound `(k)! * (n-k)! ≤ a! * (n-a)!`. -/
theorem factorial_prod_le_symm_trop {n a k : Nat} (ha_lo : a ≤ k) (ha_hi : k ≤ n - a) :
    k.factorial * (n - k).factorial ≤ a.factorial * (n - a).factorial := by
  by_cases hhalf : 2 * k ≤ n
  · rw [show k = a + (k - a) by omega]; exact factorial_prod_mono_left_trop (k - a) a n (by omega)
  · have hb := factorial_prod_mono_left_trop (n - k - a) a n (by omega)
    rwa [show a + (n - k - a) = n - k by omega, show n - (n - k) = k by omega, mul_comm] at hb
/-- Standard binary lower bound `2^k ≤ n.choose k` for `2 * k ≤ n`. -/
theorem two_pow_le_choose_trop {n k : Nat} (hk : 2 * k ≤ n) : 2 ^ k ≤ n.choose k := by
  have hfact : ∀ (j m : Nat), 2 ^ j * j.factorial * (m + j).factorial ≤ (m + 2 * j).factorial := by
    intro j; induction j with
    | zero => intro m; simp
    | succ j ih =>
        intro m; have hprev := ih m
        have h1 : m + 2 * (j + 1) = (m + 2 * j + 1) + 1 := by omega
        have h2 : m + (j + 1) = (m + j) + 1 := by omega
        rw [pow_succ', Nat.factorial_succ j, h2, Nat.factorial_succ (m + j), h1,
          Nat.factorial_succ (m + 2 * j + 1), Nat.factorial_succ (m + 2 * j)]
        have hmul := Nat.mul_le_mul (by omega : 2 * (j + 1) ≤ m + 2 * j + 2) (by omega : m + j + 1 ≤ m + 2 * j + 1)
        calc 2 * 2 ^ j * ((j + 1) * j.factorial) * ((m + j + 1) * (m + j).factorial)
          _ = ((2 * (j + 1)) * (m + j + 1)) * (2 ^ j * j.factorial * (m + j).factorial) := by ring
          _ ≤ ((m + 2 * j + 2) * (m + 2 * j + 1)) * (m + 2 * j).factorial := Nat.mul_le_mul hmul hprev
          _ = (m + 2 * j + 1 + 1) * ((m + 2 * j + 1) * (m + 2 * j).factorial) := by ring
  have hchoose := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k)))
  calc 2 ^ k * (k.factorial * (n - k).factorial) = 2 ^ k * k.factorial * (n - k).factorial := by ring
    _ ≤ n.factorial := by
        simpa [show n - 2 * k + 2 * k = n by omega, show n - 2 * k + k = n - k by omega] using hfact k (n - 2 * k)
    _ = n.choose k * (k.factorial * (n - k).factorial) := by rw [← hchoose]; ring

/-- **Unconditional Exponential `(min, +, -x_i)` Lower Bound for Tropical Permanent
(`tropPerm_recip_min_exp_lower_bound`):**
Every well-formed `(min, +, -x_i)` circuit `Φ` with nonnegative constants computing `tropPermPoly n`
on `ℚ_{\ge 0}^{n^2}` (`2 ≤ n`) satisfies `2 ^ ((n + 2) / 3) ≤ 170 * n^3 * Φ.size^2`. -/
theorem tropPerm_recip_min_exp_lower_bound {n : Nat} (hn : 2 ≤ n)
    (Φ : TropMinRecipCirc (n * n)) (hWF : Φ.WellFormed)
    (hConsts : Φ.ConstsSatisfy TropMinRat.IsNonneg)
    (heval : ∀ x : Fin (n * n) → ℚ, (∀ e, 0 ≤ x e) →
      evalRecipCirc Φ (tropMinVec x) (tropMinNegVec x) = (tropPermPoly n).evalNonNeg (tropMinVec x)) :
    2 ^ ((n + 2) / 3) ≤ 170 * n ^ 3 * Φ.size ^ 2 := by
  have hP_nl : (tropPermPoly n).IsNonLaurent := fun b hb e => by
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (hb : b ∈ (permSupport n).image LaurentMonom.ofMonomial)
    exact LaurentMonom.isNonNegMonom_ofMonomial m e
  have hP_nn : ∀ a ∈ (tropPermPoly n).supp, ((tropPermPoly n).coeff a).IsNonneg := fun a ha => by
    dsimp [tropPermPoly] at ha ⊢; simp [ha, TropMinRat.IsNonneg]
  obtain ⟨Ψ, hΨ_WF, _, hΨ_szN, _, hΨ_C, _, hΨ_eval⟩ :=
    trop_min_theorem2 Φ hWF hConsts (tropPermPoly n) hP_nl hP_nn heval
  have hΨ_sz : Ψ.size ≤ 85 * (n * n) * Φ.size ^ 2 := hΨ_szN (by nlinarith)
  have hQ_nl := Ψ.formalPoly_isNonLaurent
  have hQ_nn := formalPoly_constsNonneg_plusMulMin Ψ hΨ_C
  have hdeg_ge : ∀ b ∈ Ψ.formalPoly.supp, (n : Int) ≤ b.totalDeg := by
    intro b hb; by_contra hlt
    have hbnz := (Ψ.formalPoly.mem_supp_iff b).mp hb; have hbnn := hQ_nn b hb
    cases hcb : Ψ.formalPoly.coeff b with
    | top => exact hbnz hcb
    | fin cb =>
        rw [hcb] at hbnn; dsimp [TropMinRat.IsNonneg] at hbnn
        let K : ℚ := 1 + cb
        have hx : ∀ _ : Fin (n * n), 0 ≤ K := fun _ => by dsimp [K]; linarith
        have heq := hΨ_eval (fun _ => K) hx; rw [evalPlusMulCirc_eq_formalPoly_evalNonNeg] at heq
        have htm := tropMin_mem_le_evalNonNeg Ψ.formalPoly (tropMinVec (fun _ => K)) hb
        rw [hcb, evalNonNegMonom_tropMin _ (hQ_nl b hb), heq] at htm
        have hP_lb : tropMinLe (TropMinRat.fin ((n : ℚ) * K))
            ((tropPermPoly n).evalNonNeg (tropMinVec (fun _ => K))) :=
          tropMin_le_sum_of_forall (tropPermPoly n).supp _ _ fun a ha => by
            rw [show (tropPermPoly n).coeff a = 1 by dsimp [tropPermPoly] at ha ⊢; simp [ha],
              _root_.one_mul, evalNonNegMonom_tropMin _ (hP_nl a ha)]
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (ha : a ∈ (permSupport n).image LaurentMonom.ofMonomial)
            obtain ⟨σ, rfl⟩ := mem_permSupport.mp hm
            have hip : innerProd (LaurentMonom.ofMonomial (permMonomial σ)) (fun _ => K) = (n : ℚ) * K := by
              unfold innerProd; rw [← Finset.sum_mul]
              have hd : (∑ i : Fin (n * n), ((LaurentMonom.ofMonomial (permMonomial σ)).exp i : ℚ)) = n := by
                simp only [LaurentMonom.ofMonomial]; exact_mod_cast permMonomial_degree σ
              rw [hd]
            rw [hip]; simp [tropMinLe]
        have hcontra := tropMinLe_trans hP_lb htm
        have hip_b : innerProd b (fun _ => K) = (b.totalDeg : ℚ) * K := by
          unfold innerProd LaurentMonom.totalDeg; push_cast; rw [Finset.sum_mul]
        rw [hip_b] at hcontra; change (n : ℚ) * K ≤ cb + (b.totalDeg : ℚ) * K at hcontra
        have hmul := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : b.totalDeg ≤ (n : Int) - 1) : (b.totalDeg : ℚ) ≤ (n : ℚ) - 1)
          (show 0 ≤ K by dsimp [K]; linarith)
        dsimp [K] at hcontra hmul; linarith
  have hslice_sub : ∀ m : Monomial (n * n),
      LaurentMonom.ofMonomial m ∈ Ψ.formalPoly.supp → m.degree = n → m ∈ permSupport n := by
    intro m hm hdeg
    have hmnz := (Ψ.formalPoly.mem_supp_iff _).mp hm; have hmnn := hQ_nn _ hm
    cases hcb : Ψ.formalPoly.coeff (LaurentMonom.ofMonomial m) with
    | top => exact False.elim (hmnz hcb)
    | fin cb =>
        rw [hcb] at hmnn; dsimp [TropMinRat.IsNonneg] at hmnn
        let x : Fin (n * n) → ℚ := fun e => if 0 < m.exp e then 0 else 1 + cb
        have hx : ∀ e, 0 ≤ x e := fun e => by dsimp [x]; split_ifs <;> linarith
        have hQ_le : tropMinLe (Ψ.formalPoly.evalNonNeg (tropMinVec x)) (TropMinRat.fin cb) := by
          have htm := tropMin_mem_le_evalNonNeg Ψ.formalPoly (tropMinVec x) hm
          rw [hcb, evalNonNegMonom_tropMin x (LaurentMonom.isNonNegMonom_ofMonomial m)] at htm
          have hip : innerProd (LaurentMonom.ofMonomial m) x = 0 := by
            unfold innerProd; exact Finset.sum_eq_zero fun e _ => by
              dsimp [LaurentMonom.ofMonomial, x]; split_ifs with hp
              exacts [by simp, by simp [show m.exp e = 0 by omega]]
          rw [hip, show TropMinRat.fin 0 = (1 : TropMinRat) from rfl, _root_.mul_one] at htm; exact htm
        have hP_ne : (tropPermPoly n).supp.Nonempty :=
          ⟨_, Finset.mem_image_of_mem _ (mem_permSupport.mpr ⟨Equiv.refl _, rfl⟩)⟩
        obtain ⟨a₀, ha₀, hatt⟩ := tropMin_sum_eq_mem_of_nonempty (tropPermPoly n).supp hP_ne
          (fun a => (tropPermPoly n).coeff a * LaurentPoly.evalNonNegMonom (tropMinVec x) a)
        have heq := hΨ_eval x hx; rw [evalPlusMulCirc_eq_formalPoly_evalNonNeg] at heq; rw [heq] at hQ_le
        unfold LaurentPoly.evalNonNeg at hQ_le
        rw [hatt, show (tropPermPoly n).coeff a₀ = 1 by dsimp [tropPermPoly] at ha₀ ⊢; simp [ha₀],
          _root_.one_mul, evalNonNegMonom_tropMin x (hP_nl a₀ ha₀)] at hQ_le
        obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp (ha₀ : a₀ ∈ (permSupport n).image LaurentMonom.ofMonomial)
        obtain ⟨σ, rfl⟩ := mem_permSupport.mp hm₀
        have hall_pos : ∀ i : Fin n, 0 < m.exp (matIdx i (σ i)) := fun i => by
          by_contra h0; have hm0 : m.exp (matIdx i (σ i)) = 0 := by omega
          have hxi : x (matIdx i (σ i)) = 1 + cb := by dsimp [x]; simp [hm0]
          have hge_term : 1 + cb ≤ innerProd (LaurentMonom.ofMonomial (permMonomial σ)) x := by
            unfold innerProd
            have := Finset.single_le_sum (f := fun e => ((LaurentMonom.ofMonomial (permMonomial σ)).exp e : ℚ) * x e)
              (fun e _ => mul_nonneg (Int.cast_nonneg (LaurentMonom.isNonNegMonom_ofMonomial _ e)) (hx e))
              (Finset.mem_univ (matIdx i (σ i)))
            simpa [LaurentMonom.ofMonomial, permMonomial_exp_matIdx, hxi] using this
          change innerProd _ x ≤ cb at hQ_le; linarith
        have hle_m : ∀ e : Fin (n * n), (permMonomial σ).exp e ≤ m.exp e := fun e => by
          dsimp [permMonomial]; split_ifs with hp
          · rw [show e = matIdx (matRow e) (σ (matRow e)) by
              rw [← hp]; exact (PNP.JerrumSnirMonotoneSeparations.matIdx_matRow_matCol e).symm]; exact hall_pos _
          · exact Nat.zero_le _
        have heq_exp : ∀ e : Fin (n * n), (permMonomial σ).exp e = m.exp e := fun e => by
          by_contra hne
          have hsum_lt := Finset.sum_lt_sum (fun e' _ => hle_m e')
            ⟨e, Finset.mem_univ e, Nat.lt_of_le_of_ne (hle_m e) hne⟩
          change (permMonomial σ).degree < m.degree at hsum_lt; rw [permMonomial_degree σ, hdeg] at hsum_lt; omega
        exact mem_permSupport.mpr ⟨σ, by ext e; exact heq_exp e⟩
  let M := tropMinToMonoAlg Ψ; obtain ⟨hM_sz, hM_WF, hM_supp⟩ := tropMinToMonoAlg_spec Ψ hΨ_WF
  have hhomog : homogSlice (monomialSupport M) n = permSupport n := by
    ext m; rw [PNP.MonotoneAlgebraicCore.mem_homogSlice]; constructor
    · rintro ⟨hm, hdeg⟩; exact hslice_sub m ((hM_supp m).mp hm) hdeg
    · intro hm; refine ⟨(hM_supp m).mpr ?_, ?_⟩
      · obtain ⟨σ, rfl⟩ := mem_permSupport.mp hm
        let w : Fin (n * n) → ℚ := fun e => if (permMonomial σ).exp e = 0 then (n : ℚ) + 1 else 1
        have hw : ∀ e, 0 ≤ w e := fun e => by dsimp [w]; split_ifs <;> linarith
        have hw1 : ∀ e, 1 ≤ w e := fun e => by dsimp [w]; split_ifs <;> linarith
        have hP_w : (tropPermPoly n).evalNonNeg (tropMinVec w) = TropMinRat.fin (n : ℚ) := by
          refine tropMinLe_antisymm ?_ (tropMin_le_sum_of_forall (tropPermPoly n).supp _ _ fun a ha => ?_)
          · have hm_mem : LaurentMonom.ofMonomial (permMonomial σ) ∈ (tropPermPoly n).supp :=
              Finset.mem_image_of_mem _ (mem_permSupport.mpr ⟨σ, rfl⟩)
            have htm := tropMin_mem_le_evalNonNeg (tropPermPoly n) (tropMinVec w) hm_mem
            rw [show (tropPermPoly n).coeff _ = 1 by dsimp [tropPermPoly]; simp [hm_mem],
              _root_.one_mul, evalNonNegMonom_tropMin w (hP_nl _ hm_mem)] at htm
            have hip : innerProd (LaurentMonom.ofMonomial (permMonomial σ)) w = n := by
              unfold innerProd; simp only [LaurentMonom.ofMonomial, Int.cast_natCast]
              rw [show (∑ e : Fin (n * n), ((permMonomial σ).exp e : ℚ) * w e) =
                  ∑ e : Fin (n * n), ((permMonomial σ).exp e : ℚ) from
                Finset.sum_congr rfl fun e _ => by dsimp [w]; split_ifs with h0 <;> simp [h0]]
              exact_mod_cast permMonomial_degree σ
            rwa [hip] at htm
          · rw [show (tropPermPoly n).coeff a = 1 by dsimp [tropPermPoly] at ha ⊢; simp [ha],
              _root_.one_mul, evalNonNegMonom_tropMin w (hP_nl a ha)]
            obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp (ha : a ∈ (permSupport n).image LaurentMonom.ofMonomial)
            obtain ⟨τ, rfl⟩ := mem_permSupport.mp hm'
            unfold innerProd; simp only [LaurentMonom.ofMonomial, Int.cast_natCast]
            calc (n : ℚ) = ∑ e, ((permMonomial τ).exp e : ℚ) * 1 := by
                  simp only [mul_one]; exact_mod_cast (permMonomial_degree τ).symm
              _ ≤ ∑ e, ((permMonomial τ).exp e : ℚ) * w e := Finset.sum_le_sum fun e _ =>
                  mul_le_mul_of_nonneg_left (hw1 e) (Nat.cast_nonneg _)
        have hQ_ne : Ψ.formalPoly.supp.Nonempty := by
          by_contra hqe; have h0 : Ψ.formalPoly.evalNonNeg (tropMinVec w) = .top := by
            unfold LaurentPoly.evalNonNeg; rw [Finset.not_nonempty_iff_eq_empty.mp hqe, Finset.sum_empty]; rfl
          have heq := hΨ_eval w hw; rw [evalPlusMulCirc_eq_formalPoly_evalNonNeg, h0, hP_w] at heq; cases heq
        obtain ⟨b₀, hb₀, hatt⟩ := tropMin_sum_eq_mem_of_nonempty Ψ.formalPoly.supp hQ_ne
          (fun b => Ψ.formalPoly.coeff b * LaurentPoly.evalNonNegMonom (tropMinVec w) b)
        have heq := hΨ_eval w hw; rw [evalPlusMulCirc_eq_formalPoly_evalNonNeg] at heq
        have hbnz := (Ψ.formalPoly.mem_supp_iff b₀).mp hb₀; have hbnn := hQ_nn b₀ hb₀
        cases hcb : Ψ.formalPoly.coeff b₀ with
        | top => exact False.elim (hbnz hcb)
        | fin cb =>
            rw [hcb] at hbnn; dsimp [TropMinRat.IsNonneg] at hbnn
            have hb_val : cb + innerProd b₀ w = n := by
              have h1 : Ψ.formalPoly.evalNonNeg (tropMinVec w) = TropMinRat.fin (cb + innerProd b₀ w) := by
                unfold LaurentPoly.evalNonNeg; rw [hatt, hcb, evalNonNegMonom_tropMin w (hQ_nl b₀ hb₀)]; rfl
              injection (h1.symm.trans (heq.trans hP_w))
            have hb_le : b₀.totalDeg ≤ (n : Int) := by
              have hq : (b₀.totalDeg : ℚ) ≤ n := calc
                (b₀.totalDeg : ℚ) = ∑ e, (b₀.exp e : ℚ) := by unfold LaurentMonom.totalDeg; push_cast; rfl
                _ ≤ innerProd b₀ w := Finset.sum_le_sum fun e _ => by
                    simpa using mul_le_mul_of_nonneg_left (hw1 e) (Int.cast_nonneg (hQ_nl b₀ hb₀ e))
                _ ≤ cb + innerProd b₀ w := by linarith
                _ = n := hb_val
              exact_mod_cast hq
            have hb_deg : b₀.totalDeg = (n : Int) := le_antisymm hb_le (hdeg_ge b₀ hb₀)
            let m₀ := b₀.toNonNegMonomial
            have hm0_of : LaurentMonom.ofMonomial m₀ = b₀ := LaurentMonom.ofMonomial_toNonNegMonomial (hQ_nl b₀ hb₀)
            have hm0_deg : m₀.degree = n := by
              have : (m₀.degree : Int) = b₀.totalDeg := by
                rw [← hm0_of]; unfold LaurentMonom.totalDeg PNP.MonotoneAlgebraicCore.Monomial.degree
                simp [LaurentMonom.ofMonomial]
              rw [hb_deg] at this; exact_mod_cast this
            obtain ⟨τ, hτ⟩ := mem_permSupport.mp (hslice_sub m₀ (by rwa [hm0_of]) hm0_deg)
            have hτ_eq : τ = σ := by
              by_contra hne; obtain ⟨i₀, hi0⟩ : ∃ i₀ : Fin n, τ i₀ ≠ σ i₀ := by
                by_contra hall; apply hne; ext i; exact congrArg Fin.val (by by_contra hi; exact hall ⟨i, hi⟩)
              let e₀ := matIdx i₀ (τ i₀)
              have he0_w : w e₀ = (n : ℚ) + 1 := by dsimp [w, e₀]; simp [permMonomial_exp_matIdx, hi0]
              have hexp1 : m₀.exp e₀ = 1 := by rw [← hτ]; simp [e₀, permMonomial_exp_matIdx]
              have hrest : (n : ℚ) - 1 ≤ ∑ e ∈ Finset.univ.erase e₀, (m₀.exp e : ℚ) * w e := by
                have hsum_er : (∑ e ∈ Finset.univ.erase e₀, (m₀.exp e : ℚ)) = (n : ℚ) - 1 := by
                  have hs' := Finset.add_sum_erase Finset.univ (fun e => (m₀.exp e : ℚ)) (Finset.mem_univ e₀)
                  have hcast : ∑ e : Fin (n * n), (m₀.exp e : ℚ) = n := by
                    unfold PNP.MonotoneAlgebraicCore.Monomial.degree at hm0_deg; exact_mod_cast hm0_deg
                  rw [hexp1, Nat.cast_one, hcast] at hs'; linarith
                calc (n : ℚ) - 1 = ∑ e ∈ Finset.univ.erase e₀, (m₀.exp e : ℚ) := hsum_er.symm
                  _ ≤ ∑ e ∈ Finset.univ.erase e₀, (m₀.exp e : ℚ) * w e := Finset.sum_le_sum fun e _ => by
                      simpa using mul_le_mul_of_nonneg_left (hw1 e) (Nat.cast_nonneg _)
              have hle_sum : 2 * (n : ℚ) ≤ innerProd b₀ w := by
                rw [← hm0_of]; unfold innerProd
                rw [show ∑ e : Fin (n * n), ((LaurentMonom.ofMonomial m₀).exp e : ℚ) * w e =
                    ((m₀.exp e₀ : ℚ) * w e₀) + ∑ e ∈ Finset.univ.erase e₀, (m₀.exp e : ℚ) * w e by
                  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀)]; rfl]
                rw [hexp1, Nat.cast_one, _root_.one_mul, he0_w]; linarith
              have hnq : (n : ℚ) ≥ 2 := by exact_mod_cast hn
              linarith
            rwa [show LaurentMonom.ofMonomial (permMonomial σ) = b₀ by rw [← hm0_of, ← hτ, hτ_eq]]
      · obtain ⟨σ, rfl⟩ := mem_permSupport.mp hm; exact permMonomial_degree σ
  let lo := (n + 2) / 3; let hi := (2 * n) / 3
  have hcap : ∀ R : Finset (Monomial (n * n)) × Finset (Monomial (n * n)),
      IsBalancedRect n R → minkowskiSum R.1 R.2 ⊆ permSupport n →
        1 * (minkowskiSum R.1 R.2).card ≤ lo.factorial * hi.factorial := by
    rintro ⟨A, B⟩ ⟨hA_ne, hB_ne, k, hk_lo, _, hA_deg, _⟩ hsub
    rw [Nat.one_mul, show hi = n - lo by omega]
    exact Nat.le_trans (perm_rect_card_le hA_ne hB_ne hA_deg hsub) (factorial_prod_le_symm_trop hk_lo (by omega))
  have hmaster := monotone_size_lower_bound_of_rect_cap M hM_WF hn (permSupport n) hhomog
    1 (lo.factorial * hi.factorial) hcap
  rw [Nat.one_mul, card_permSupport, show hi = n - lo by omega] at hmaster
  have hchoose_le : n.choose lo ≤ 2 * M.size * n := Nat.le_of_mul_le_mul_right (by
    calc n.choose lo * (lo.factorial * (n - lo).factorial)
      _ = n.choose lo * lo.factorial * (n - lo).factorial := by ring
      _ = n.factorial := Nat.choose_mul_factorial_mul_factorial (by omega : lo ≤ n)
      _ ≤ (2 * M.size * n) * (lo.factorial * (n - lo).factorial) := hmaster)
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have h2pow := Nat.le_trans (two_pow_le_choose_trop (by omega : 2 * lo ≤ n)) hchoose_le
  calc 2 ^ ((n + 2) / 3) ≤ 2 * Ψ.size * n := by rwa [← hM_sz]
    _ ≤ 2 * (85 * (n * n) * Φ.size ^ 2) * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hΨ_sz)
    _ = 170 * n ^ 3 * Φ.size ^ 2 := by ring
/-- **Tropical BMM Cubic Lower Bound & Ring-Subtraction Contrast (`trop_bmm_cubic_and_contrast`):**
Packages exact `r * p * q` `(min, +)` BMM bounds over both `TropInt` and finite `ℤ` alongside
the `2 × 2` Strassen rank-`7` ring-subtraction contrast. -/
theorem trop_bmm_cubic_and_contrast :
    (∀ (n : Nat) (T : TropCirc n n n), T.ComputesTropMatMul →
      n ^ 3 ≤ T.plusCount ∧ (1 ≤ n → n ^ 2 * (n - 1) ≤ T.minCount)) ∧
    (∀ (r p q : Nat) (hp : 1 ≤ p) (C : FinTropCirc r p q), C.ComputesFinTropMatMul hp →
      r * p * q ≤ C.plusCount ∧ r * q * (p - 1) ≤ C.minCount) ∧
    (∀ {p q K : Nat}, 1 ≤ q → p < 3 * q → ∀ bmmC : ∀ n : Nat, PNP.FM71.BmmCirc n,
      (∀ n : Nat, 1 ≤ n → (bmmC n).gates.length ^ q ≤ K * n ^ p) →
      ∃ N₀ : Nat, ∀ n ≥ N₀, ∀ T : TropCirc n n n, T.ComputesTropMatMul → (bmmC n).gates.length < T.plusCount) :=
  ⟨trop_square_cubic_lb, finTrop_rect_exact_lb, tropical_vs_ring_subtraction_contrast.{0}.2.2.2⟩
/-- Master tropical reciprocal synthesis bundling Theorems `2–3`, Corollaries `2–3`, Props `1–2`,
Fig. `2` counterexamples, and unconditional Clique / Permanent / BMM lower bounds. -/
theorem trop_reciprocal_synthesis :
    (∀ {N : Nat} (Φ : TropMinRecipCirc N), Φ.WellFormed → Φ.ConstsSatisfy TropMinRat.IsNonneg →
      ∀ P : LaurentPoly TropMinRat N, P.IsNonLaurent → (∀ a ∈ P.supp, (P.coeff a).IsNonneg) →
      (∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
        evalRecipCirc Φ (tropMinVec x) (tropMinNegVec x) = P.evalNonNeg (tropMinVec x)) →
      ∃ Ψ : TropMinCirc N, Ψ.WellFormed ∧ Ψ.size ≤ 85 * N * Φ.size ^ 2 + 12 * Φ.size ∧
        (1 ≤ N → Ψ.size ≤ 85 * N * Φ.size ^ 2)) ∧
    (∀ {N : Nat} (Φ : TropMaxRecipCirc N), Φ.WellFormed → Φ.ConstsSatisfy TropMaxRat.IsNonneg →
      ∀ (P : LaurentPoly TropMaxRat N) (m : Nat), P.IsNonLaurent →
      (∀ a ∈ P.supp, (P.coeff a).IsNonneg) → (∀ a ∈ P.supp, a.totalDeg = (m : Int)) →
      (∀ x : Fin N → ℚ, (∀ i, 0 ≤ x i) →
        evalRecipCirc Φ (tropMaxVec x) (tropMaxNegVec x) = P.evalNonNeg (tropMaxVec x)) →
      ∃ Ψ : TropMaxCirc N, Ψ.WellFormed ∧ Ψ.size ≤ 85 * N * Φ.size ^ 2 + 12 * Φ.size) ∧
    (∀ {N : Nat} (C : TropSubCirc N), C.WellFormed →
      ∃ Φ : MaxMinRecipCirc N, Φ.WellFormed ∧ Φ.size = 2 * C.size ∧
        ∀ x, evalMaxMinRecipCirc Φ x = evalTropSubCirc C x) ∧
    (∀ {N : Nat} (Φ : MaxMinRecipCirc N), Φ.WellFormed →
      ∃ C : TropSubCirc N, C.WellFormed ∧ C.size ≤ 5 * Φ.size + 1 ∧
        ∀ x, evalTropSubCirc C x = evalMaxMinRecipCirc Φ x) ∧
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n → ∀ C : MinMaxTropCirc (n * n),
      IsTropMinCliqueCirc n (t ^ 2 + 1) C → 2 ^ t ≤ C.size) ∧
    (∀ {n : Nat}, 2 ≤ n → ∀ Φ : TropMinRecipCirc (n * n), Φ.WellFormed → Φ.ConstsSatisfy TropMinRat.IsNonneg →
      (∀ x : Fin (n * n) → ℚ, (∀ e, 0 ≤ x e) →
        evalRecipCirc Φ (tropMinVec x) (tropMinNegVec x) = (tropPermPoly n).evalNonNeg (tropMinVec x)) →
      2 ^ ((n + 2) / 3) ≤ 170 * n ^ 3 * Φ.size ^ 2) :=
  ⟨fun Φ hW hC P hnl hnn he => (fun ⟨Ψ, h1, h2, h3, _⟩ => ⟨Ψ, h1, h2, h3⟩) (trop_min_theorem2 Φ hW hC P hnl hnn he),
    fun Φ hW hC P m hnl hnn hhm he =>
      (fun ⟨Ψ, h1, h2, _⟩ => ⟨Ψ, h1, h2⟩) (trop_max_homog_theorem3 Φ hW hC P m hnl hnn hhm he),
    fun C hW => ⟨subToMaxMinRecip C, trop_prop1_sub_to_maxRecip C hW⟩,
    fun Φ hW => ⟨maxMinRecipToSub Φ, trop_prop1_maxRecip_to_sub Φ hW⟩,
    fun ht hn _ hC => tropMinMax_clique_exp_lower_bound ht hn hC,
    fun hn Φ hW hC he => tropPerm_recip_min_exp_lower_bound hn Φ hW hC he⟩
end PNP.TropicalReciprocalElimTheorem