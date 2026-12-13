/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import PNP.MonotoneAlgebraicCore
import PNP.JerrumSnirMonotoneSeparations
import PNP.Jukna16MonotoneCountingCore

/-!
# Permanent, Isolation, & Partial-Design Counting Lower Bounds (Jukna '16 §§2–4)

This module formalizes the core counting-circuit lower-bound theorems and repaired examples from
Stasys Jukna, *Lower Bounds for Monotone Counting Circuits*
(`https://eccc.weizmann.ac.il/report/2014/169/`, `https://arxiv.org/abs/1502.01865`,
*Discrete Appl. Math.* **211** (2016), `https://doi.org/10.1016/j.dam.2016.04.024`):

1. **`Claim 14`, `Theorem 8`, & Envelope Monotonicity `Eq. (2)` (`Section 1`):**
   - Formalizes `Claim 14` (`claim14_balanced_in_long_support`) and `Theorem 8` in both
     `ApproxSupPoly` (`jukna16_theorem8_approx`) and `CountsPoly` (`jukna16_theorem8`) forms.
   - Defines `lowerEnvelope f` (`f_{le}`) and `higherEnvelope f` (`f_{he}`) and proves `Eq. (2)`
     (`computingComplexity_lowerEnvelope_le`, `computingComplexity_higherEnvelope_le`) by
     extremal-degree gate pruning over `{+, ×}` without increasing circuit size.

2. **Self-Contained `Corollary 1` (`Per_n`) & `Theorem 3` (`D(f) ≤ n^2` vs `C_{0/1}(f)`) (`Section 2`):**
   - Proves `jukna16_cor1_perm_subset` and `jukna16_cor1_per_exp_lb`: every subset `H` of
     permutations satisfies `C_{0/1}(f_H) ≥ |H| / (r! · (n - r)!)`, yielding the self-contained
     exponential counting bound `C_{0/1}(Per_n) ≥ C(n, r) ≥ 2 ^ ((n + 2) / 3)` for all `n ≥ 2`.
   - Proves `Theorem 3` (`jukna16_theorem3_per_plus_sum`): for `f = Per_n + ∑ x_{ij}` (`n ≥ 4`),
     deciding complexity obeys `D(f) ≤ n^2` while `C_{0/1}(f) ≥ 2 ^ ((n + 2) / 3)`.

3. **Repaired `Corollary 2` (`partial d-(n^2, n, 1)` Designs & `GF(q)` Construction) (`Section 3`):**
   - Enforces the sharp guard `1 ≤ d ∧ d ≤ (m + 2) / 3` (`d ≤ ⌈m / 3⌉`, since both `r` and
     `m - r` lie in `[⌈m / 3⌉, ⌊2m / 3⌋]`), proves `jukna16_cor2_partial_design`, constructs the
     prime-field polynomial-graph design `polyGraphDesign q d` over `ZMod q` with
     `q^d ≤ C_{0/1}(f_𝒜) ≤ q^{d+1}`, and provides explicit `GF(5)` witnesses (`d = 2` valid,
     `d = 3` rejecting the weaker printed guard `t ≤ 2 * m / 3`).

4. **`Theorem 2` (`Per*(x, y)` and Repaired `Isol'_n(x)` + `2 × 2` Rejection) (`Section 4`):**
   - Proves Part A (`Per*(x, y)`): `C_{0/1}(f) ≤ 3 * m^2` while `C(f) ≥ C_{0/1}(f_{he}) ≥ 2 ^ ((m + 2) / 3)`.
   - Proves Part B with the repaired factorized isolation circuit
     `Isol'_m(x) = (∏_i ∑_k x_{ik}) · (∏_j ∑_l x_{lj})`: `C_{0/1}(g) ≤ 2 * m^2` while
     `g_{le} = Per_m`, giving `C(g) ≥ C(g_{le}) ≥ C_{0/1}(g_{le}) ≥ 2 ^ ((m + 2) / 3)`, together
     with the exhaustive `16`-input `{0, 1}` `2 × 2` matrix verification and `{0, 1}` witness
     rejecting Boolean `x + x = x` flattening (`2 ≠ 4`).
-/

namespace PNP.Jukna16IsolPerLowerBoundTheorem

open scoped BigOperators
open PNP.MonotoneAlgebraicCore
open PNP.JerrumSnirMonotoneSeparations
open PNP.Jukna16MonotoneCountingCore

/-! ## Section 1: `Claim 14`, `Theorem 8`, & Envelope Bounds `Eq. (2)` -/

/-- Auxiliary polynomial `polyOfFamily A = ∑_{u ∈ A} ∏_{i ∈ u} x_i` over a set family `A`. -/
def polyOfFamily {N : Nat} (A : Finset (Finset (Fin N))) : MonoFormalPoly N where
  supp := A.image setToMonomial
  coeff m := if m ∈ A.image setToMonomial then 1 else 0

/-- `polyOfFamily A` satisfies `Valid`. -/
theorem polyOfFamily_valid {N : Nat} (A : Finset (Finset (Fin N))) :
    (polyOfFamily A).Valid := by
  intro m
  unfold polyOfFamily
  by_cases hm : m ∈ A.image setToMonomial
  · simp [hm]
  · simp [hm]

/-- `polySup (polyOfFamily A) = A`. -/
@[simp]
theorem polySup_polyOfFamily {N : Nat} (A : Finset (Finset (Fin N))) :
    polySup (polyOfFamily A) = A := by
  ext u
  simp only [mem_polySup, polyOfFamily, Finset.mem_image]
  constructor
  · rintro ⟨m, ⟨v, hv, rfl⟩, rfl⟩
    simpa using hv
  · intro hu
    exact ⟨setToMonomial u, ⟨u, hu, rfl⟩, varSupport_setToMonomial u⟩

/-- Cardinality of `(polyOfFamily A).supp` equals `A.card`. -/
@[simp]
theorem card_polyOfFamily_supp {N : Nat} (A : Finset (Finset (Fin N))) :
    (polyOfFamily A).supp.card = A.card := by
  unfold polyOfFamily
  exact Finset.card_image_of_injective A (setToMonomial_injective N)

/-- **Claim 14 (`claim14_balanced_in_long_support`, Jukna16):**
Suppose `sup(P · Q) ⊆ sup(g) ∪ sup(h)`, every set in `sup(g)` has cardinality `≥ m ≥ 2`, every
set in `sup(h)` satisfies `3 * |v| < m`, and at least one `s ∈ sup(g)` appears `m`-balanced in
`(P, Q)`. Then `sup(P · Q) ⊆ sup(g)` and `|sup(P · Q)| ≤ #_r(g) · #_{m - r}(g)` for some
`m / 3 < r ≤ 2 * m / 3`. -/
theorem claim14_balanced_in_long_support {N : Nat} {m : Nat} (_hm : 2 ≤ m)
    {P_g P_h P Q : MonoFormalPoly N}
    (hg_len : ∀ u ∈ polySup P_g, m ≤ u.card)
    (hh_len : ∀ v ∈ polySup P_h, 3 * v.card < m)
    (hsub : setJoin (polySup P) (polySup Q) ⊆ polySup P_g ∪ polySup P_h)
    (hbal : ∃ s ∈ polySup P_g, AppearsBalancedIn m P Q s) :
    setJoin (polySup P) (polySup Q) ⊆ polySup P_g ∧
      ∃ r : Nat, m / 3 < r ∧ r ≤ (2 * m) / 3 ∧
        (setJoin (polySup P) (polySup Q)).card ≤
          hashDeg r (polySup P_g) * hashDeg (m - r) (polySup P_g) := by
  obtain ⟨_, _, a, ha, _, _, rfl, ha_lo, ha_hi⟩ := hbal
  have hsub_g : setJoin (polySup P) (polySup Q) ⊆ polySup P_g := by
    intro w hw
    obtain ⟨a', ha', b', hb', rfl⟩ := mem_setJoin.mp hw
    by_contra hnot_g
    have hw_h : a' ∪ b' ∈ polySup P_h := by
      rcases Finset.mem_union.mp (hsub (mem_setJoin.mpr ⟨a', ha', b', hb', rfl⟩)) with h | h
      · exact False.elim (hnot_g h)
      · exact h
    have hb'_small : 3 * b'.card < m := by
      have h1 := hh_len (a' ∪ b') hw_h
      have h2 : b'.card ≤ (a' ∪ b').card := Finset.card_le_card Finset.subset_union_right
      omega
    have hab'_mem : a ∪ b' ∈ polySup P_g ∪ polySup P_h :=
      hsub (mem_setJoin.mpr ⟨a, ha, b', hb', rfl⟩)
    rcases Finset.mem_union.mp hab'_mem with h_in_g | h_in_h
    · have hlen_g := hg_len (a ∪ b') h_in_g
      have hcard_un : (a ∪ b').card ≤ a.card + b'.card := Finset.card_union_le a b'
      omega
    · have hlen_h := hh_len (a ∪ b') h_in_h
      have hcard_a : a.card ≤ (a ∪ b').card := Finset.card_le_card Finset.subset_union_left
      omega
  refine ⟨hsub_g, a.card, ha_lo, ha_hi, ?_⟩
  exact lemma13_setJoin_card_le hsub_g (fun x hx => hg_len x (hsub_g hx))
    (Or.inl ⟨a, ha, rfl⟩)

/-- **Theorem 8 (Support-Approximation Form, `jukna16_theorem8_approx`, Jukna16):**
Any well-formed circuit `C` satisfying `ApproxSupPoly C (addPoly g h)` with `|u| ≥ m ≥ 2` on
`sup(g)` and `3 * |v| < m` on `sup(h)` must have size satisfying
`|sup(g)| ≤ C.size * (#_r(g) · #_{m - r}(g))` for some `m / 3 < r ≤ 2 * m / 3`. -/
theorem jukna16_theorem8_approx {N : Nat} {m : Nat} (hm : 2 ≤ m)
    {C : MonotoneAlgCirc N} (hWF : C.WellFormed)
    {P_g P_h : MonoFormalPoly N}
    (happrox : ApproxSupPoly C (MonoFormalPoly.addPoly P_g P_h))
    (hg_len : ∀ u ∈ polySup P_g, m ≤ u.card)
    (hh_len : ∀ v ∈ polySup P_h, 3 * v.card < m) :
    ∃ r : Nat, m / 3 < r ∧ r ≤ (2 * m) / 3 ∧
      (polySup P_g).card ≤
        C.size * (hashDeg r (polySup P_g) * hashDeg (m - r) (polySup P_g)) := by
  classical
  let Rng : Finset Nat := Finset.Icc (m / 3 + 1) ((2 * m) / 3)
  have hRng_lo_hi : m / 3 + 1 ≤ (2 * m) / 3 := by
    by_cases hm2 : m = 2
    · subst hm2; decide
    · have : 3 ≤ m := by omega
      have := Nat.div_add_mod m 3
      have := Nat.div_add_mod (2 * m) 3
      omega
  have hRng_ne : Rng.Nonempty := ⟨m / 3 + 1, Finset.mem_Icc.mpr ⟨le_refl _, hRng_lo_hi⟩⟩
  let cap (r : Nat) : Nat := hashDeg r (polySup P_g) * hashDeg (m - r) (polySup P_g)
  obtain ⟨r₀, hr₀_mem, hr₀_max⟩ := Rng.exists_max_image cap hRng_ne
  have hr₀_bounds := Finset.mem_Icc.mp hr₀_mem
  have hr₀_lo : m / 3 < r₀ := by omega
  have hr₀_hi : r₀ ≤ (2 * m) / 3 := hr₀_bounds.2
  have hdec := lemma6_balanced_decomposition C hWF hm
  let pairs := balancedFactorPairs C m
  let kept := pairs.filter (fun pq => decide (∃ s ∈ polySup P_g, AppearsBalancedIn m pq.1 pq.2 s))
  have hcov :
      polySup P_g ⊆
        kept.foldr (fun pq acc => setJoin (polySup pq.1) (polySup pq.2) ∪ acc) ∅ := by
    intro s hs
    have hs_C : s ∈ polySup C.formalPoly := by
      have happ := happrox
      unfold ApproxSupPoly at happ
      rw [happ, polySup_addPoly]
      exact Finset.mem_union_left _ hs
    obtain ⟨pq, hpq, hbal⟩ := hdec.2.2 s hs_C (hg_len s hs)
    have hkept : pq ∈ kept :=
      List.mem_filter.mpr ⟨hpq, decide_eq_true ⟨s, hs, hbal⟩⟩
    obtain ⟨a, ha, b, hb, rfl, _, _⟩ := hbal
    have hmem_join : a ∪ b ∈ setJoin (polySup pq.1) (polySup pq.2) :=
      mem_setJoin.mpr ⟨a, ha, b, hb, rfl⟩
    suffices hfold : ∀ (ks : List (MonoFormalPoly N × MonoFormalPoly N)),
        pq ∈ ks → a ∪ b ∈ ks.foldr (fun pq acc => setJoin (polySup pq.1) (polySup pq.2) ∪ acc) ∅ from
      hfold kept hkept
    intro ks hks
    induction ks with
    | nil => cases hks
    | cons x xs ih =>
        rcases List.mem_cons.mp hks with rfl | hxs
        · exact Finset.mem_union_left _ hmem_join
        · exact Finset.mem_union_right _ (ih hxs)
  have hkept_cap : ∀ pq ∈ kept, (setJoin (polySup pq.1) (polySup pq.2)).card ≤ cap r₀ := by
    intro pq hpq
    have hpq_p := (List.mem_filter.mp hpq).1
    have hbal : ∃ s ∈ polySup P_g, AppearsBalancedIn m pq.1 pq.2 s :=
      of_decide_eq_true (List.mem_filter.mp hpq).2
    have hsub : setJoin (polySup pq.1) (polySup pq.2) ⊆ polySup P_g ∪ polySup P_h := by
      have h1 := hdec.2.1 pq hpq_p
      unfold ApproxSupPoly at happrox
      rwa [happrox, polySup_addPoly] at h1
    obtain ⟨_, r, hr_lo, hr_hi, hcard⟩ :=
      claim14_balanced_in_long_support hm hg_len hh_len hsub hbal
    have hr_mem : r ∈ Rng := Finset.mem_Icc.mpr ⟨by omega, hr_hi⟩
    exact le_trans hcard (hr₀_max r hr_mem)
  have hfold_le :
      (kept.foldr (fun pq acc => setJoin (polySup pq.1) (polySup pq.2) ∪ acc) ∅).card ≤
        kept.length * cap r₀ := by
    suffices hfold : ∀ (ks : List (MonoFormalPoly N × MonoFormalPoly N)),
        (∀ pq ∈ ks, (setJoin (polySup pq.1) (polySup pq.2)).card ≤ cap r₀) →
        (ks.foldr (fun pq acc => setJoin (polySup pq.1) (polySup pq.2) ∪ acc) ∅).card ≤
          ks.length * cap r₀ from
      hfold kept hkept_cap
    intro ks hks
    induction ks with
    | nil => simp
    | cons pq rest ih =>
        simp only [List.foldr_cons, List.length_cons, Nat.succ_mul]
        have h1 := hks pq List.mem_cons_self
        have h2 := ih (fun x hx => hks x (List.mem_cons_of_mem pq hx))
        exact le_trans (Finset.card_union_le _ _) (by omega)
  have hkept_len : kept.length ≤ C.size :=
    le_trans (List.length_filter_le _ _) hdec.1
  refine ⟨r₀, hr₀_lo, hr₀_hi, ?_⟩
  exact le_trans (Finset.card_le_card hcov)
    (le_trans hfold_le (Nat.mul_le_mul_right _ hkept_len))

/-- **Theorem 8 (`jukna16_theorem8`, Jukna16):**
If `f = g + h` with every monomial of `g` having length `≥ m ≥ 2` and every monomial of `h`
having `3 * |v| < m`, then `|sup(g)| ≤ C_{0/1}(g + h) * (#_r(g) · #_{m - r}(g))` for some
`m / 3 < r ≤ 2 * m / 3`. -/
theorem jukna16_theorem8 {N : Nat} {m : Nat} (hm : 2 ≤ m)
    {P_g P_h : MonoFormalPoly N} (hg_val : P_g.Valid) (hh_val : P_h.Valid)
    (hg_len : ∀ u ∈ polySup P_g, m ≤ u.card)
    (hh_len : ∀ v ∈ polySup P_h, 3 * v.card < m) :
    ∃ r : Nat, m / 3 < r ∧ r ≤ (2 * m) / 3 ∧
      (polySup P_g).card ≤
        countingComplexity (MonoFormalPoly.addPoly P_g P_h) *
          (hashDeg r (polySup P_g) * hashDeg (m - r) (polySup P_g)) := by
  obtain ⟨C, hWF, hcnt, hsz⟩ :=
    exists_optimal_counting_circ (MonoFormalPoly.addPoly P_g P_h)
  have happrox : ApproxSupPoly C (MonoFormalPoly.addPoly P_g P_h) :=
    lemma5_counting_sup_eq (MonoFormalPoly.valid_add hg_val hh_val) hcnt
  obtain ⟨r, hlo, hhi, hle⟩ := jukna16_theorem8_approx hm hWF happrox hg_len hh_len
  exact ⟨r, hlo, hhi, hsz ▸ hle⟩

private def degCmp (isMin : Bool) (a b : Nat) : Prop :=
  if isMin then a ≤ b else b ≤ a

private instance (isMin : Bool) (a b : Nat) : Decidable (degCmp isMin a b) := by
  unfold degCmp; infer_instance

private def degLt (isMin : Bool) (a b : Nat) : Bool :=
  if isMin then decide (a < b) else decide (b < a)

private theorem degCmp_refl (isMin : Bool) (x : Nat) : degCmp isMin x x := by
  cases isMin <;> simp [degCmp]

private theorem degCmp_antisymm {isMin : Bool} {x y : Nat}
    (h1 : degCmp isMin x y) (h2 : degCmp isMin y x) : x = y := by
  cases isMin <;> simp [degCmp] at h1 h2 <;> omega

private theorem degCmp_trans {isMin : Bool} {x y z : Nat}
    (h1 : degCmp isMin x y) (h2 : degCmp isMin y z) : degCmp isMin x z := by
  cases isMin <;> simp [degCmp] at h1 h2 ⊢ <;> omega

private theorem degCmp_add {isMin : Bool} {x₁ y₁ x₂ y₂ : Nat}
    (h1 : degCmp isMin x₁ y₁) (h2 : degCmp isMin x₂ y₂) : degCmp isMin (x₁ + x₂) (y₁ + y₂) := by
  cases isMin <;> simp [degCmp] at h1 h2 ⊢ <;> omega

private theorem not_degCmp_of_degLt {isMin : Bool} {x y : Nat}
    (hlt : degLt isMin x y = true) : ¬degCmp isMin y x := by
  cases isMin <;> simp [degLt, degCmp] at hlt ⊢ <;> omega

private def degEnvelope (isMin : Bool) {N : Nat} (P : MonoFormalPoly N) : MonoFormalPoly N where
  supp := P.supp.filter (fun m => ∀ k ∈ P.supp, degCmp isMin m.degree k.degree)
  coeff m := if ∀ k ∈ P.supp, degCmp isMin m.degree k.degree then P.coeff m else 0

/-- Lower envelope `f_{le}` consisting of all monomials of `P` of minimum total degree. -/
def lowerEnvelope {N : Nat} (P : MonoFormalPoly N) : MonoFormalPoly N :=
  degEnvelope true P

/-- Higher envelope `f_{he}` consisting of all monomials of `P` of maximum total degree. -/
def higherEnvelope {N : Nat} (P : MonoFormalPoly N) : MonoFormalPoly N :=
  degEnvelope false P

private theorem degEnvelope_valid (isMin : Bool) {N : Nat} {P : MonoFormalPoly N} (hP : P.Valid) :
    (degEnvelope isMin P).Valid := by
  intro m
  simp only [degEnvelope, Finset.mem_filter, hP m]
  split_ifs with h
  · exact ⟨fun hm => hm.1, fun hm => ⟨hm, h⟩⟩
  · exact ⟨fun hm => False.elim (h hm.2), fun hm => False.elim (Nat.not_lt_zero _ hm)⟩

/-- `lowerEnvelope P` preserves `Valid`. -/
theorem lowerEnvelope_valid {N : Nat} {P : MonoFormalPoly N} (hP : P.Valid) :
    (lowerEnvelope P).Valid :=
  degEnvelope_valid true hP

/-- Support characterization of `lowerEnvelope`: `m ∈ (lowerEnvelope P).supp ↔ m ∈ P.supp ∧
∀ k ∈ P.supp, m.degree ≤ k.degree`. -/
theorem mem_lowerEnvelope_supp {N : Nat} {P : MonoFormalPoly N} {m : Monomial N} :
    m ∈ (lowerEnvelope P).supp ↔ m ∈ P.supp ∧ ∀ k ∈ P.supp, m.degree ≤ k.degree := by
  simp [lowerEnvelope, degEnvelope, degCmp]

/-- `higherEnvelope P` preserves `Valid`. -/
theorem higherEnvelope_valid {N : Nat} {P : MonoFormalPoly N} (hP : P.Valid) :
    (higherEnvelope P).Valid :=
  degEnvelope_valid false hP

private noncomputable def optDeg (isMin : Bool) {N : Nat} (S : Finset (Monomial N))
    (h : S.Nonempty) : Nat :=
  if isMin then S.inf' h Monomial.degree else S.sup' h Monomial.degree

private noncomputable def optDeg? (isMin : Bool) {N : Nat} (P : MonoFormalPoly N) : Option Nat :=
  if h : P.supp.Nonempty then some (optDeg isMin P.supp h) else none

private theorem optDeg_mem_cmp (isMin : Bool) {N : Nat} {S : Finset (Monomial N)}
    (h : S.Nonempty) {m : Monomial N} (hm : m ∈ S) :
    degCmp isMin (optDeg isMin S h) m.degree := by
  cases isMin <;> simp only [degCmp, optDeg]
  · exact Finset.le_sup' _ hm
  · exact Finset.inf'_le _ hm

private theorem cmp_optDeg_iff (isMin : Bool) {N : Nat} {S : Finset (Monomial N)}
    (h : S.Nonempty) {d : Nat} :
    (∀ k ∈ S, degCmp isMin d k.degree) ↔ degCmp isMin d (optDeg isMin S h) := by
  cases isMin <;> simp [degCmp, optDeg, Finset.le_inf'_iff, Finset.sup'_le_iff]

private theorem exists_mem_eq_optDeg (isMin : Bool) {N : Nat} {S : Finset (Monomial N)}
    (h : S.Nonempty) : ∃ m ∈ S, optDeg isMin S h = m.degree := by
  cases isMin <;> simp only [optDeg]
  · exact Finset.exists_mem_eq_sup' h Monomial.degree
  · exact Finset.exists_mem_eq_inf' h Monomial.degree

private theorem degEnvelope_mem_iff_optDeg? (isMin : Bool) {N : Nat} {P : MonoFormalPoly N}
    {m : Monomial N} :
    m ∈ (degEnvelope isMin P).supp ↔
      ∃ d, optDeg? isMin P = some d ∧ m ∈ P.supp ∧ m.degree = d := by
  unfold degEnvelope optDeg?
  simp only [Finset.mem_filter]
  split_ifs with hne
  · constructor
    · rintro ⟨hm, hcmp⟩
      refine ⟨optDeg isMin P.supp hne, rfl, hm, ?_⟩
      exact (degCmp_antisymm (optDeg_mem_cmp isMin hne hm) ((cmp_optDeg_iff isMin hne).mp hcmp)).symm
    · rintro ⟨d, hdeq, hm, hmd⟩
      have hd : d = optDeg isMin P.supp hne := (Option.some.inj hdeq).symm
      exact ⟨hm, (cmp_optDeg_iff isMin hne).mpr (by rw [hmd, hd]; exact degCmp_refl _ _)⟩
  · constructor
    · rintro ⟨hm, _⟩; exact False.elim (hne ⟨m, hm⟩)
    · rintro ⟨_, h, _, _⟩; cases h

private theorem optDeg?_empty_iff (isMin : Bool) {N : Nat} (P : MonoFormalPoly N) :
    optDeg? isMin P = none ↔ P.supp = ∅ := by
  unfold optDeg?
  split_ifs with h
  · simp [Finset.nonempty_iff_ne_empty.mp h]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Extensional equality of formal polynomials (same coefficients and support). -/
def SamePoly {N : Nat} (P Q : MonoFormalPoly N) : Prop :=
  (∀ m : Monomial N, P.coeff m = Q.coeff m) ∧ P.supp = Q.supp

private theorem samePoly_symm {N : Nat} {P Q : MonoFormalPoly N} (h : SamePoly P Q) :
    SamePoly Q P :=
  ⟨fun m => (h.1 m).symm, h.2.symm⟩

private theorem samePoly_trans {N : Nat} {P Q R : MonoFormalPoly N}
    (h₁ : SamePoly P Q) (h₂ : SamePoly Q R) : SamePoly P R :=
  ⟨fun m => (h₁.1 m).trans (h₂.1 m), h₁.2.trans h₂.2⟩

private theorem samePoly_addPoly {N : Nat} {P₁ P₂ Q₁ Q₂ : MonoFormalPoly N}
    (h₁ : SamePoly P₁ Q₁) (h₂ : SamePoly P₂ Q₂) :
    SamePoly (MonoFormalPoly.addPoly P₁ P₂) (MonoFormalPoly.addPoly Q₁ Q₂) :=
  ⟨fun m => by simp [MonoFormalPoly.addPoly, h₁.1 m, h₂.1 m],
   by simp [MonoFormalPoly.addPoly, h₁.2, h₂.2]⟩

private theorem samePoly_mulPoly {N : Nat} {P₁ P₂ Q₁ Q₂ : MonoFormalPoly N}
    (h₁ : SamePoly P₁ Q₁) (h₂ : SamePoly P₂ Q₂) :
    SamePoly (MonoFormalPoly.mulPoly P₁ P₂) (MonoFormalPoly.mulPoly Q₁ Q₂) := by
  refine ⟨fun m => ?_, by simp [MonoFormalPoly.mulPoly, h₁.2, h₂.2]⟩
  simp only [MonoFormalPoly.mulPoly, h₁.2, h₂.2]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [h₁.1 a, h₂.1 b]

private theorem samePoly_of_empty {N : Nat} {P Q : MonoFormalPoly N}
    (hP : P.Valid) (hQ : Q.Valid) (heP : P.supp = ∅) (heQ : Q.supp = ∅) :
    SamePoly P Q := by
  refine ⟨fun m => ?_, heP.trans heQ.symm⟩
  have h0P : P.coeff m = 0 := Nat.eq_zero_of_not_pos (mt (hP m).mpr (by simp [heP]))
  have h0Q : Q.coeff m = 0 := Nat.eq_zero_of_not_pos (mt (hQ m).mpr (by simp [heQ]))
  rw [h0P, h0Q]

private theorem samePoly_add_zero_right {N : Nat} {P Z : MonoFormalPoly N}
    (hZ : Z.Valid) (heZ : Z.supp = ∅) :
    SamePoly (MonoFormalPoly.addPoly P Z) P := by
  refine ⟨fun m => ?_, by simp [MonoFormalPoly.addPoly, heZ]⟩
  have h0Z : Z.coeff m = 0 := Nat.eq_zero_of_not_pos (mt (hZ m).mpr (by simp [heZ]))
  simp [MonoFormalPoly.addPoly, h0Z]

private theorem samePoly_add_zero_left {N : Nat} {Z P : MonoFormalPoly N}
    (hZ : Z.Valid) (heZ : Z.supp = ∅) :
    SamePoly (MonoFormalPoly.addPoly Z P) P := by
  refine ⟨fun m => ?_, by simp [MonoFormalPoly.addPoly, heZ]⟩
  have h0Z : Z.coeff m = 0 := Nat.eq_zero_of_not_pos (mt (hZ m).mpr (by simp [heZ]))
  simp [MonoFormalPoly.addPoly, h0Z]

private theorem degEnvelope_const (isMin : Bool) {N : Nat} (c : Nat) :
    SamePoly (degEnvelope isMin (MonoFormalPoly.constPoly (N := N) c))
      (MonoFormalPoly.constPoly (N := N) c) := by
  by_cases hc : c = 0
  · refine ⟨fun m => by simp [degEnvelope, MonoFormalPoly.constPoly, hc],
      by ext m; simp [degEnvelope, MonoFormalPoly.constPoly, hc]⟩
  · refine ⟨fun m => ?_, by
      ext m; simp [degEnvelope, MonoFormalPoly.constPoly, hc]
      rintro rfl; simpa using degCmp_refl isMin 0⟩
    by_cases hm : m = 0
    · subst hm; simp [degEnvelope, MonoFormalPoly.constPoly, hc, degCmp_refl]
    · simp [degEnvelope, MonoFormalPoly.constPoly, hc, hm]

private theorem degEnvelope_var (isMin : Bool) {N : Nat} (i : Fin N) :
    SamePoly (degEnvelope isMin (MonoFormalPoly.varPoly i)) (MonoFormalPoly.varPoly i) := by
  refine ⟨fun m => ?_, by
    ext m; simp [degEnvelope, MonoFormalPoly.varPoly]
    rintro rfl; simpa [Monomial.degree_single] using degCmp_refl isMin 1⟩
  by_cases hm : m = Monomial.single i
  · subst hm; simp [degEnvelope, MonoFormalPoly.varPoly, degCmp_refl]
  · simp [degEnvelope, MonoFormalPoly.varPoly, hm]

private theorem degEnvelope_mulPoly (isMin : Bool) {N : Nat} {L R : MonoFormalPoly N}
    (hL : L.Valid) (hR : R.Valid) :
    SamePoly (degEnvelope isMin (MonoFormalPoly.mulPoly L R))
      (MonoFormalPoly.mulPoly (degEnvelope isMin L) (degEnvelope isMin R)) := by
  by_cases hLe : L.supp.Nonempty
  · by_cases hRe : R.supp.Nonempty
    · let dL := optDeg isMin L.supp hLe
      let dR := optDeg isMin R.supp hRe
      have hOptL : optDeg? isMin L = some dL := by simp [optDeg?, hLe, dL]
      have hOptR : optDeg? isMin R = some dR := by simp [optDeg?, hRe, dR]
      obtain ⟨a₀, ha₀, ha₀_deg⟩ := exists_mem_eq_optDeg isMin hLe
      obtain ⟨b₀, hb₀, hb₀_deg⟩ := exists_mem_eq_optDeg isMin hRe
      have hMRe : (MonoFormalPoly.mulPoly L R).supp.Nonempty :=
        ⟨a₀ + b₀, mem_minkowskiSum.mpr ⟨a₀, ha₀, b₀, hb₀, rfl⟩⟩
      have hOptLR_eq : optDeg isMin (MonoFormalPoly.mulPoly L R).supp hMRe = dL + dR := by
        apply degCmp_antisymm (isMin := isMin)
        · have h1 := optDeg_mem_cmp isMin hMRe (mem_minkowskiSum.mpr ⟨a₀, ha₀, b₀, hb₀, rfl⟩)
          rwa [Monomial.degree_add, ← ha₀_deg, ← hb₀_deg] at h1
        · refine (cmp_optDeg_iff isMin hMRe).mp fun m hm => ?_
          obtain ⟨a, ha, b, hb, rfl⟩ := mem_minkowskiSum.mp hm
          rw [Monomial.degree_add]
          exact degCmp_add (optDeg_mem_cmp isMin hLe ha) (optDeg_mem_cmp isMin hRe hb)
      have hOptLR : optDeg? isMin (MonoFormalPoly.mulPoly L R) = some (dL + dR) := by
        simp [optDeg?, hMRe, hOptLR_eq]
      have hsupp : (degEnvelope isMin (MonoFormalPoly.mulPoly L R)).supp =
          (MonoFormalPoly.mulPoly (degEnvelope isMin L) (degEnvelope isMin R)).supp := by
        ext m
        rw [degEnvelope_mem_iff_optDeg?]
        simp only [MonoFormalPoly.mulPoly, mem_minkowskiSum, degEnvelope_mem_iff_optDeg?]
        constructor
        · rintro ⟨d, hdeq, ⟨a, ha, b, hb, rfl⟩, hdeg⟩
          have hd : d = dL + dR := Option.some.inj (hdeq.symm.trans hOptLR)
          have h1 : degCmp isMin dL a.degree := optDeg_mem_cmp isMin hLe ha
          have h2 : degCmp isMin dR b.degree := optDeg_mem_cmp isMin hRe hb
          rw [Monomial.degree_add, hd] at hdeg
          have ha_eq : a.degree = dL := by cases isMin <;> simp [degCmp] at h1 h2 <;> omega
          have hb_eq : b.degree = dR := by omega
          exact ⟨a, ⟨dL, hOptL, ha, ha_eq⟩, b, ⟨dR, hOptR, hb, hb_eq⟩, rfl⟩
        · rintro ⟨a, ⟨d₁, hd₁, ha, hda⟩, b, ⟨d₂, hd₂, hb, hdb⟩, rfl⟩
          have heq1 : d₁ = dL := Option.some.inj (hd₁.symm.trans hOptL)
          have heq2 : d₂ = dR := Option.some.inj (hd₂.symm.trans hOptR)
          refine ⟨dL + dR, hOptLR, ⟨a, ha, b, hb, rfl⟩, ?_⟩
          rw [Monomial.degree_add, hda, hdb, heq1, heq2]
      have hval1 := degEnvelope_valid isMin (MonoFormalPoly.valid_mul hL hR)
      have hval2 := MonoFormalPoly.valid_mul (degEnvelope_valid isMin hL) (degEnvelope_valid isMin hR)
      refine ⟨fun m => ?_, hsupp⟩
      by_cases hm : m ∈ (degEnvelope isMin (MonoFormalPoly.mulPoly L R)).supp
      · obtain ⟨d, hdeq, _, hm_deg⟩ := (degEnvelope_mem_iff_optDeg? isMin).mp hm
        have hd : d = dL + dR := Option.some.inj (hdeq.symm.trans hOptLR)
        subst hd
        have hm_all : ∀ k ∈ (MonoFormalPoly.mulPoly L R).supp,
            degCmp isMin m.degree k.degree := by
          refine (cmp_optDeg_iff isMin hMRe).mpr ?_
          rw [hm_deg, hOptLR_eq]; exact degCmp_refl _ _
        have hc_eq : (degEnvelope isMin (MonoFormalPoly.mulPoly L R)).coeff m =
            (MonoFormalPoly.mulPoly L R).coeff m := by
          dsimp only [degEnvelope]
          exact ite_eq_left_iff.mpr fun hnot => False.elim (hnot hm_all)
        rw [hc_eq]
        unfold MonoFormalPoly.mulPoly
        dsimp only
        have hsubL : (degEnvelope isMin L).supp ⊆ L.supp := Finset.filter_subset _ _
        have hsubR : (degEnvelope isMin R).supp ⊆ R.supp := Finset.filter_subset _ _
        rw [← Finset.sum_subset hsubL]
        · refine Finset.sum_congr rfl fun a ha => ?_
          rw [← Finset.sum_subset hsubR]
          · refine Finset.sum_congr rfl fun b hb => ?_
            split_ifs with hab
            · have ha_cmp : ∀ k ∈ L.supp, degCmp isMin a.degree k.degree :=
                (Finset.mem_filter.mp ha).2
              have hb_cmp : ∀ k ∈ R.supp, degCmp isMin b.degree k.degree :=
                (Finset.mem_filter.mp hb).2
              dsimp only [degEnvelope]
              rw [ite_eq_left_iff.mpr fun h => False.elim (h ha_cmp),
                ite_eq_left_iff.mpr fun h => False.elim (h hb_cmp)]
            · rfl
          · intro b hbR hb_not
            split_ifs with hab
            · exfalso
              have hnot_b : ¬degCmp isMin b.degree dR := fun h =>
                hb_not (Finset.mem_filter.mpr ⟨hbR, (cmp_optDeg_iff isMin hRe).mpr h⟩)
              have h1 := optDeg_mem_cmp isMin hLe (hsubL ha)
              have h2 := optDeg_mem_cmp isMin hRe hbR
              have hsum_deg := congrArg Monomial.degree hab
              rw [Monomial.degree_add] at hsum_deg
              cases isMin <;> simp [degCmp] at h1 h2 hnot_b <;> omega
            · rfl
        · intro a haL ha_not
          refine Finset.sum_eq_zero fun b hbR => ?_
          split_ifs with hab
          · exfalso
            have hnot_a : ¬degCmp isMin a.degree dL := fun h =>
              ha_not (Finset.mem_filter.mpr ⟨haL, (cmp_optDeg_iff isMin hLe).mpr h⟩)
            have h1 := optDeg_mem_cmp isMin hLe haL
            have h2 := optDeg_mem_cmp isMin hRe hbR
            have hsum_deg := congrArg Monomial.degree hab
            rw [Monomial.degree_add] at hsum_deg
            cases isMin <;> simp [degCmp] at h1 h2 hnot_a <;> omega
          · rfl
      · have h01 : (degEnvelope isMin (MonoFormalPoly.mulPoly L R)).coeff m = 0 :=
          Nat.eq_zero_of_not_pos (mt (hval1 m).mpr hm)
        have h02 : (MonoFormalPoly.mulPoly (degEnvelope isMin L)
            (degEnvelope isMin R)).coeff m = 0 :=
          Nat.eq_zero_of_not_pos (mt (hval2 m).mpr (hsupp ▸ hm))
        rw [h01, h02]
    · have hRe0 : R.supp = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRe
      refine samePoly_of_empty (degEnvelope_valid isMin (MonoFormalPoly.valid_mul hL hR))
        (MonoFormalPoly.valid_mul (degEnvelope_valid isMin hL) (degEnvelope_valid isMin hR)) ?_ ?_
      · ext m; simp [degEnvelope, MonoFormalPoly.mulPoly, hRe0]
      · simp [MonoFormalPoly.mulPoly, degEnvelope, hRe0]
  · have hLe0 : L.supp = ∅ := Finset.not_nonempty_iff_eq_empty.mp hLe
    refine samePoly_of_empty (degEnvelope_valid isMin (MonoFormalPoly.valid_mul hL hR))
      (MonoFormalPoly.valid_mul (degEnvelope_valid isMin hL) (degEnvelope_valid isMin hR)) ?_ ?_
    · ext m; simp [degEnvelope, MonoFormalPoly.mulPoly, hLe0]
    · simp [MonoFormalPoly.mulPoly, degEnvelope, hLe0]

private theorem degEnvelope_addPoly_lt (isMin : Bool) {N : Nat} {L R : MonoFormalPoly N}
    (hL : L.Valid) (hR : R.Valid) {dl dr : Nat}
    (hoptL : optDeg? isMin L = some dl) (hoptR : optDeg? isMin R = some dr)
    (hlt : degLt isMin dl dr = true) :
    SamePoly (degEnvelope isMin (MonoFormalPoly.addPoly L R)) (degEnvelope isMin L) := by
  have hLe : L.supp.Nonempty := by
    by_contra h0
    exact absurd ((optDeg?_empty_iff isMin L).mpr (Finset.not_nonempty_iff_eq_empty.mp h0))
      (by simp [hoptL])
  have hRe : R.supp.Nonempty := by
    by_contra h0
    exact absurd ((optDeg?_empty_iff isMin R).mpr (Finset.not_nonempty_iff_eq_empty.mp h0))
      (by simp [hoptR])
  have hdl : optDeg isMin L.supp hLe = dl :=
    Option.some.inj (by simpa [optDeg?, hLe] using hoptL)
  have hdr : optDeg isMin R.supp hRe = dr :=
    Option.some.inj (by simpa [optDeg?, hRe] using hoptR)
  have hsupp : (degEnvelope isMin (MonoFormalPoly.addPoly L R)).supp =
      (degEnvelope isMin L).supp := by
    ext m
    unfold degEnvelope MonoFormalPoly.addPoly
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hmL | hmR, hcmp⟩
      · exact ⟨hmL, fun k hk => hcmp k (Or.inl hk)⟩
      · exfalso
        obtain ⟨a₀, ha₀, ha₀_deg⟩ := exists_mem_eq_optDeg isMin hLe
        have h1 : degCmp isMin m.degree a₀.degree := hcmp a₀ (Or.inl ha₀)
        have h2 : degCmp isMin dr m.degree := hdr ▸ optDeg_mem_cmp isMin hRe hmR
        have h3 : degCmp isMin dr dl := by
          rw [← hdl, ha₀_deg]; exact degCmp_trans h2 h1
        exact not_degCmp_of_degLt hlt h3
    · rintro ⟨hmL, hcmp⟩
      refine ⟨Or.inl hmL, fun k hk => ?_⟩
      rcases hk with hkL | hkR
      · exact hcmp k hkL
      · have h1 : degCmp isMin m.degree dl := hdl ▸ (cmp_optDeg_iff isMin hLe).mp hcmp
        have h2 : degCmp isMin dr k.degree := hdr ▸ optDeg_mem_cmp isMin hRe hkR
        cases isMin <;> simp [degLt, degCmp] at hlt h1 h2 ⊢ <;> omega
  have hval1 := degEnvelope_valid isMin (MonoFormalPoly.valid_add hL hR)
  have hval2 := degEnvelope_valid isMin hL
  refine ⟨fun m => ?_, hsupp⟩
  by_cases hm : m ∈ (degEnvelope isMin (MonoFormalPoly.addPoly L R)).supp
  · have hmL : m ∈ (degEnvelope isMin L).supp := hsupp ▸ hm
    have hm_notR : m ∉ R.supp := fun hmR => by
      obtain ⟨d, hd, _, hmd⟩ := (degEnvelope_mem_iff_optDeg? isMin).mp hmL
      have heqd : d = dl := Option.some.inj (hd.symm.trans hoptL)
      have h2 : degCmp isMin dr m.degree := hdr ▸ optDeg_mem_cmp isMin hRe hmR
      rw [hmd, heqd] at h2
      exact not_degCmp_of_degLt hlt h2
    have h0R : R.coeff m = 0 := Nat.eq_zero_of_not_pos (mt (hR m).mpr hm_notR)
    have h1 : ∀ k ∈ L.supp ∪ R.supp, degCmp isMin m.degree k.degree := (Finset.mem_filter.mp hm).2
    have h2 : ∀ k ∈ L.supp, degCmp isMin m.degree k.degree := (Finset.mem_filter.mp hmL).2
    dsimp only [degEnvelope, MonoFormalPoly.addPoly]
    rw [ite_eq_left_iff.mpr (fun h => False.elim (h h1)),
      ite_eq_left_iff.mpr (fun h => False.elim (h h2)), h0R, add_zero]
  · have h01 : (degEnvelope isMin (MonoFormalPoly.addPoly L R)).coeff m = 0 :=
      Nat.eq_zero_of_not_pos (mt (hval1 m).mpr hm)
    have h02 : (degEnvelope isMin L).coeff m = 0 :=
      Nat.eq_zero_of_not_pos (mt (hval2 m).mpr (hsupp ▸ hm))
    rw [h01, h02]

private theorem degEnvelope_addPoly_eq (isMin : Bool) {N : Nat} {L R : MonoFormalPoly N}
    (hL : L.Valid) (hR : R.Valid) {d : Nat}
    (hoptL : optDeg? isMin L = some d) (hoptR : optDeg? isMin R = some d) :
    SamePoly (degEnvelope isMin (MonoFormalPoly.addPoly L R))
      (MonoFormalPoly.addPoly (degEnvelope isMin L) (degEnvelope isMin R)) := by
  have hLe : L.supp.Nonempty := by
    by_contra h0
    exact absurd ((optDeg?_empty_iff isMin L).mpr (Finset.not_nonempty_iff_eq_empty.mp h0))
      (by simp [hoptL])
  have hRe : R.supp.Nonempty := by
    by_contra h0
    exact absurd ((optDeg?_empty_iff isMin R).mpr (Finset.not_nonempty_iff_eq_empty.mp h0))
      (by simp [hoptR])
  have hdl : optDeg isMin L.supp hLe = d :=
    Option.some.inj (by simpa [optDeg?, hLe] using hoptL)
  have hdr : optDeg isMin R.supp hRe = d :=
    Option.some.inj (by simpa [optDeg?, hRe] using hoptR)
  have hsupp : (degEnvelope isMin (MonoFormalPoly.addPoly L R)).supp =
      (MonoFormalPoly.addPoly (degEnvelope isMin L) (degEnvelope isMin R)).supp := by
    ext m
    unfold degEnvelope MonoFormalPoly.addPoly
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hmL | hmR, hcmp⟩
      · exact Or.inl ⟨hmL, fun k hk => hcmp k (Or.inl hk)⟩
      · exact Or.inr ⟨hmR, fun k hk => hcmp k (Or.inr hk)⟩
    · rintro (⟨hmL, hcmp⟩ | ⟨hmR, hcmp⟩)
      · refine ⟨Or.inl hmL, fun k hk => ?_⟩
        have hm_d : degCmp isMin m.degree d := hdl ▸ (cmp_optDeg_iff isMin hLe).mp hcmp
        rcases hk with hkL | hkR
        · exact hcmp k hkL
        · exact degCmp_trans hm_d (hdr ▸ optDeg_mem_cmp isMin hRe hkR)
      · refine ⟨Or.inr hmR, fun k hk => ?_⟩
        have hm_d : degCmp isMin m.degree d := hdr ▸ (cmp_optDeg_iff isMin hRe).mp hcmp
        rcases hk with hkL | hkR
        · exact degCmp_trans hm_d (hdl ▸ optDeg_mem_cmp isMin hLe hkL)
        · exact hcmp k hkR
  have hval1 := degEnvelope_valid isMin (MonoFormalPoly.valid_add hL hR)
  have hval2 := MonoFormalPoly.valid_add (degEnvelope_valid isMin hL) (degEnvelope_valid isMin hR)
  refine ⟨fun m => ?_, hsupp⟩
  by_cases hm : m ∈ (degEnvelope isMin (MonoFormalPoly.addPoly L R)).supp
  · have hm1 : ∀ k ∈ L.supp ∪ R.supp, degCmp isMin m.degree k.degree := (Finset.mem_filter.mp hm).2
    have hmL : ∀ k ∈ L.supp, degCmp isMin m.degree k.degree :=
      fun k hk => hm1 k (Finset.mem_union_left _ hk)
    have hmR : ∀ k ∈ R.supp, degCmp isMin m.degree k.degree :=
      fun k hk => hm1 k (Finset.mem_union_right _ hk)
    dsimp only [degEnvelope, MonoFormalPoly.addPoly]
    rw [ite_eq_left_iff.mpr (fun h => False.elim (h hm1)),
      ite_eq_left_iff.mpr (fun h => False.elim (h hmL)),
      ite_eq_left_iff.mpr (fun h => False.elim (h hmR))]
  · have h01 : (degEnvelope isMin (MonoFormalPoly.addPoly L R)).coeff m = 0 :=
      Nat.eq_zero_of_not_pos (mt (hval1 m).mpr hm)
    have h02 : (MonoFormalPoly.addPoly (degEnvelope isMin L) (degEnvelope isMin R)).coeff m = 0 :=
      Nat.eq_zero_of_not_pos (mt (hval2 m).mpr (hsupp ▸ hm))
    rw [h01, h02]

private noncomputable def pruneDegGate (isMin : Bool) {N : Nat} (polys : List (MonoFormalPoly N)) :
    MonoAlgGate N → MonoAlgGate N
  | .add l r =>
      match optDeg? isMin (l.formalPoly polys), optDeg? isMin (r.formalPoly polys) with
      | none, _ => .add (.const 0) r
      | _, none => .add l (.const 0)
      | some dl, some dr =>
          if degLt isMin dl dr then .add l (.const 0)
          else if degLt isMin dr dl then .add (.const 0) r
          else .add l r
  | .mul l r => .mul l r

private noncomputable def pruneDegCirc (isMin : Bool) {N : Nat}
    (C : MonotoneAlgCirc N) : MonotoneAlgCirc N where
  gates := C.gates.map (pruneDegGate isMin (formalPolyMonoGates C.gates []))
  output := C.output

private theorem pruneDegGate_valid (isMin : Bool) {N : Nat} (polys : List (MonoFormalPoly N))
    {i : Nat} {g : MonoAlgGate N} (hg : g.valid i = true) :
    (pruneDegGate isMin polys g).valid i = true := by
  cases g with
  | mul l r => simpa [pruneDegGate] using hg
  | add l r =>
      simp only [MonoAlgGate.valid, Bool.and_eq_true] at hg
      unfold pruneDegGate
      dsimp only
      split <;> simp only [MonoAlgGate.valid, Bool.and_eq_true]
      · exact ⟨rfl, hg.2⟩
      · exact ⟨hg.1, rfl⟩
      · split_ifs <;> simp only [Bool.and_eq_true]
        · exact ⟨hg.1, rfl⟩
        · exact ⟨rfl, hg.2⟩
        · exact hg

private theorem pruneDegCirc_wf (isMin : Bool) {N : Nat}
    (C : MonotoneAlgCirc N) (hWF : C.WellFormed) :
    (pruneDegCirc isMin C).WellFormed := by
  refine ⟨?_, fun i hi => ?_⟩
  · simpa [pruneDegCirc] using hWF.1
  · simp only [pruneDegCirc, List.length_map] at hi ⊢
    rw [List.getElem_map]
    exact pruneDegGate_valid isMin _ (hWF.2 i hi)

private theorem formalPolyMonoGates_len_local {N : Nat} :
    ∀ (gs : List (MonoAlgGate N)) (acc : List (MonoFormalPoly N)),
      (formalPolyMonoGates gs acc).length = acc.length + gs.length
  | [], acc => by simp [formalPolyMonoGates]
  | g :: gs, acc => by
      change (formalPolyMonoGates gs (acc ++ [g.formalPoly acc])).length = acc.length + (gs.length + 1)
      rw [formalPolyMonoGates_len_local gs _]
      simp; omega

private theorem formalPolyMonoGates_pref_local {N : Nat} :
    ∀ (gs : List (MonoAlgGate N)) (acc : List (MonoFormalPoly N)) (idx : Nat),
      idx < acc.length →
      (formalPolyMonoGates gs acc).getD idx (MonoFormalPoly.zeroPoly N) =
        acc.getD idx (MonoFormalPoly.zeroPoly N)
  | [], _, _, _ => rfl
  | g :: gs, acc, idx, hidx => by
      have hidx' : idx < (acc ++ [g.formalPoly acc]).length := by simp; omega
      change (formalPolyMonoGates gs (acc ++ [g.formalPoly acc])).getD idx (MonoFormalPoly.zeroPoly N) =
        acc.getD idx (MonoFormalPoly.zeroPoly N)
      rw [formalPolyMonoGates_pref_local gs _ idx hidx', List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]

private theorem formalPolyMonoGates_valid_local {N : Nat} :
    ∀ (gs : List (MonoAlgGate N)) (acc : List (MonoFormalPoly N)),
      (∀ p ∈ acc, p.Valid) →
      ∀ p ∈ formalPolyMonoGates gs acc, p.Valid
  | [], acc, hacc => hacc
  | g :: gs, acc, hacc => by
      apply formalPolyMonoGates_valid_local gs
      intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact hacc p h
      · rw [List.mem_singleton.mp h]
        have hwire : ∀ w : MonoAlgWire N, (w.formalPoly acc).Valid := by
          intro w
          cases w with
          | const c => exact MonoFormalPoly.valid_const c
          | var i => exact MonoFormalPoly.valid_var i
          | gate idx =>
              simp only [MonoAlgWire.formalPoly, List.getD_eq_getElem?_getD]
              cases hget : acc[idx]? with
              | none => exact MonoFormalPoly.valid_zero N
              | some q => exact hacc q (List.mem_of_getElem? hget)
        cases g with
        | add l r => exact MonoFormalPoly.valid_add (hwire l) (hwire r)
        | mul l r => exact MonoFormalPoly.valid_mul (hwire l) (hwire r)

private theorem monoWire_valid_validPoly {N : Nat} (gs : List (MonoAlgGate N))
    (w : MonoAlgWire N) : (w.formalPoly (formalPolyMonoGates gs [])).Valid := by
  cases w with
  | const c => exact MonoFormalPoly.valid_const c
  | var i => exact MonoFormalPoly.valid_var i
  | gate idx =>
      let ps := formalPolyMonoGates gs []
      simp only [MonoAlgWire.formalPoly, List.getD_eq_getElem?_getD]
      cases hget : ps[idx]? with
      | none => exact MonoFormalPoly.valid_zero N
      | some q =>
          exact formalPolyMonoGates_valid_local gs [] (fun _ h => absurd h List.not_mem_nil)
            q (List.mem_of_getElem? hget)

private theorem wire_formalPoly_take_local {N : Nat} (gs : List (MonoAlgGate N))
    {i : Nat} (hi : i < gs.length) {w : MonoAlgWire N} (hw : w.valid i = true) :
    w.formalPoly (formalPolyMonoGates (gs.take i) []) =
      w.formalPoly (formalPolyMonoGates gs []) := by
  cases w with
  | const _ | var _ => rfl
  | gate j =>
      have hj : j < i := of_decide_eq_true hw
      have hlen : (formalPolyMonoGates (gs.take i) []).length = i := by
        rw [formalPolyMonoGates_len_local, List.length_nil, Nat.zero_add,
          List.length_take_of_le (Nat.le_of_lt hi)]
      have hsplit : gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
      simp only [MonoAlgWire.formalPoly]
      conv_rhs => rw [hsplit]
      have hfold : formalPolyMonoGates (gs.take i ++ gs.drop i) [] =
          formalPolyMonoGates (gs.drop i) (formalPolyMonoGates (gs.take i) []) := by
        unfold formalPolyMonoGates; rw [List.foldl_append]
      rw [hfold]
      exact (formalPolyMonoGates_pref_local (gs.drop i) _ j (by omega)).symm

private theorem gate_poly_at_step {N : Nat} :
    ∀ (gs : List (MonoAlgGate N)) (acc : List (MonoFormalPoly N)) (i : Nat) (hi : i < gs.length),
      (formalPolyMonoGates gs acc).getD (acc.length + i) (MonoFormalPoly.zeroPoly N) =
        (gs[i]'hi).formalPoly (formalPolyMonoGates (gs.take i) acc)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | g :: gs, acc, 0, _ => by
      have hlt : acc.length < (acc ++ [g.formalPoly acc]).length := by simp
      change (formalPolyMonoGates gs (acc ++ [g.formalPoly acc])).getD acc.length
        (MonoFormalPoly.zeroPoly N) = g.formalPoly acc
      rw [formalPolyMonoGates_pref_local gs _ acc.length hlt]
      simp [List.getD_eq_getElem?_getD]
  | g :: gs, acc, i + 1, hi => by
      have hlen : acc.length + (i + 1) = (acc ++ [g.formalPoly acc]).length + i := by simp; omega
      change (formalPolyMonoGates gs (acc ++ [g.formalPoly acc])).getD (acc.length + (i + 1))
        (MonoFormalPoly.zeroPoly N) =
        (gs[i]'(Nat.lt_of_succ_lt_succ hi)).formalPoly (formalPolyMonoGates ((g :: gs).take (i + 1)) acc)
      rw [List.take_succ_cons, show formalPolyMonoGates (g :: gs.take i) acc =
        formalPolyMonoGates (gs.take i) (acc ++ [g.formalPoly acc]) from rfl, hlen]
      exact gate_poly_at_step gs (acc ++ [g.formalPoly acc]) i (Nat.lt_of_succ_lt_succ hi)

private theorem samePoly_eval_nat {N : Nat} {P Q : MonoFormalPoly N} (h : SamePoly P Q)
    (x : Fin N → Nat) : P.eval x = Q.eval x := by
  unfold MonoFormalPoly.eval
  rw [h.2]
  refine Finset.sum_congr rfl fun m _ => by rw [h.1 m]

private theorem degEnvelope_congr (isMin : Bool) {N : Nat} {P Q : MonoFormalPoly N}
    (h : SamePoly P Q) :
    SamePoly (degEnvelope isMin P) (degEnvelope isMin Q) := by
  refine ⟨fun m => ?_, by ext m; unfold degEnvelope; simp [h.2]⟩
  dsimp only [degEnvelope]
  by_cases h1 : ∀ k ∈ P.supp, degCmp isMin m.degree k.degree <;>
    by_cases h2 : ∀ k ∈ Q.supp, degCmp isMin m.degree k.degree
  · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h1)),
      ite_eq_left_iff.mpr (fun hn => False.elim (hn h2)), h.1 m]
  · exact False.elim (h2 fun k hk => h1 k (h.2.symm ▸ hk))
  · exact False.elim (h1 fun k hk => h2 k (h.2 ▸ hk))
  · rw [ite_eq_right_iff.mpr (fun hp => False.elim (h1 hp)),
      ite_eq_right_iff.mpr (fun hp => False.elim (h2 hp))]

private theorem pruneDegCirc_spec (isMin : Bool) {N : Nat}
    (C : MonotoneAlgCirc N) (hWF : C.WellFormed) :
    SamePoly (pruneDegCirc isMin C).formalPoly (degEnvelope isMin C.formalPoly) := by
  let polys := formalPolyMonoGates C.gates []
  let polys' := formalPolyMonoGates (pruneDegCirc isMin C).gates []
  have hgates : ∀ i : Nat, i < C.gates.length →
      SamePoly (polys'.getD i (MonoFormalPoly.zeroPoly N))
        (degEnvelope isMin (polys.getD i (MonoFormalPoly.zeroPoly N))) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
        intro hi
        have hi' : i < (pruneDegCirc isMin C).gates.length := by simp [pruneDegCirc, hi]
        have hstep1 : polys.getD i (MonoFormalPoly.zeroPoly N) =
            (C.gates[i]'hi).formalPoly (formalPolyMonoGates (C.gates.take i) []) := by
          simpa [polys] using gate_poly_at_step C.gates [] i hi
        have hstep2 : polys'.getD i (MonoFormalPoly.zeroPoly N) =
            ((pruneDegCirc isMin C).gates[i]'hi').formalPoly
              (formalPolyMonoGates ((pruneDegCirc isMin C).gates.take i) []) := by
          simpa [polys'] using gate_poly_at_step (pruneDegCirc isMin C).gates [] i hi'
        have hwire : ∀ w : MonoAlgWire N, w.valid i = true →
            SamePoly (w.formalPoly polys') (degEnvelope isMin (w.formalPoly polys)) := by
          intro w hw
          cases w with
          | const c => exact samePoly_symm (degEnvelope_const isMin c)
          | var v => exact samePoly_symm (degEnvelope_var isMin v)
          | gate j =>
              have hj : j < i := of_decide_eq_true hw
              exact ih j hj (lt_trans hj hi)
        have hgv := hWF.2 i hi
        have hg_map : (pruneDegCirc isMin C).gates[i]'hi' =
            pruneDegGate isMin polys (C.gates[i]'hi) := by
          simp [pruneDegCirc, polys]
        rw [hstep1, hstep2, hg_map]
        cases hg : C.gates[i]'hi with
        | add l r =>
            rw [hg] at hgv
            simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
            have hl_eq := wire_formalPoly_take_local C.gates hi hgv.1
            have hr_eq := wire_formalPoly_take_local C.gates hi hgv.2
            have hl'_eq := wire_formalPoly_take_local (pruneDegCirc isMin C).gates hi' hgv.1
            have hr'_eq := wire_formalPoly_take_local (pruneDegCirc isMin C).gates hi' hgv.2
            have hl_val := monoWire_valid_validPoly C.gates l
            have hr_val := monoWire_valid_validPoly C.gates r
            have hwl := hwire l hgv.1
            have hwr := hwire r hgv.2
            have hcongr_const0 : SamePoly ((MonoAlgWire.const 0).formalPoly
                (formalPolyMonoGates ((pruneDegCirc isMin C).gates.take i) []))
                (MonoFormalPoly.zeroPoly N) :=
              ⟨fun _ => by simp [MonoAlgWire.formalPoly, MonoFormalPoly.constPoly, MonoFormalPoly.zeroPoly],
                by simp [MonoAlgWire.formalPoly, MonoFormalPoly.constPoly, MonoFormalPoly.zeroPoly]⟩
            dsimp only [MonoAlgGate.formalPoly]
            rw [hl_eq, hr_eq]
            dsimp only [pruneDegGate]
            cases hmL : optDeg? isMin (l.formalPoly polys) with
            | none =>
                have heL : (l.formalPoly polys).supp = ∅ := (optDeg?_empty_iff isMin _).mp hmL
                have hadd := degEnvelope_congr isMin
                  (samePoly_add_zero_left (P := r.formalPoly polys) hl_val heL)
                dsimp only [MonoAlgGate.formalPoly]; rw [hr'_eq]
                exact samePoly_trans (samePoly_addPoly hcongr_const0 hwr) (samePoly_trans
                  (samePoly_add_zero_left (MonoFormalPoly.valid_zero N) rfl) (samePoly_symm hadd))
            | some dl =>
                cases hmR : optDeg? isMin (r.formalPoly polys) with
                | none =>
                    have heR : (r.formalPoly polys).supp = ∅ := (optDeg?_empty_iff isMin _).mp hmR
                    have hadd := degEnvelope_congr isMin
                      (samePoly_add_zero_right (P := l.formalPoly polys) hr_val heR)
                    dsimp only [MonoAlgGate.formalPoly]; rw [hl'_eq]
                    exact samePoly_trans (samePoly_addPoly hwl hcongr_const0) (samePoly_trans
                      (samePoly_add_zero_right (MonoFormalPoly.valid_zero N) rfl) (samePoly_symm hadd))
                | some dr =>
                    dsimp only
                    by_cases hlt1 : degLt isMin dl dr = true
                    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hlt1))]
                      dsimp only [MonoAlgGate.formalPoly]
                      rw [hl'_eq]
                      have hadd := degEnvelope_addPoly_lt isMin hl_val hr_val hmL hmR hlt1
                      exact samePoly_trans (samePoly_addPoly hwl hcongr_const0) (samePoly_trans
                        (samePoly_add_zero_right (MonoFormalPoly.valid_zero N) rfl) (samePoly_symm hadd))
                    · by_cases hlt2 : degLt isMin dr dl = true
                      · rw [ite_eq_right_iff.mpr (fun hp => False.elim (hlt1 hp)),
                          ite_eq_left_iff.mpr (fun hn => False.elim (hn hlt2))]
                        dsimp only [MonoAlgGate.formalPoly]
                        rw [hr'_eq]
                        have hcomm : SamePoly
                            (MonoFormalPoly.addPoly (l.formalPoly polys) (r.formalPoly polys))
                            (MonoFormalPoly.addPoly (r.formalPoly polys) (l.formalPoly polys)) :=
                          ⟨fun m => Nat.add_comm _ _, by simp [MonoFormalPoly.addPoly, Finset.union_comm]⟩
                        have hadd := samePoly_trans (degEnvelope_congr isMin hcomm)
                          (degEnvelope_addPoly_lt isMin hr_val hl_val hmR hmL hlt2)
                        exact samePoly_trans (samePoly_addPoly hcongr_const0 hwr) (samePoly_trans
                          (samePoly_add_zero_left (MonoFormalPoly.valid_zero N) rfl) (samePoly_symm hadd))
                      · have heq : dl = dr := by
                          cases isMin <;> simp [degLt] at hlt1 hlt2 <;> omega
                        subst heq
                        rw [ite_eq_right_iff.mpr (fun hp => False.elim (hlt1 hp)),
                          ite_eq_right_iff.mpr (fun hp => False.elim (hlt2 hp))]
                        dsimp only [MonoAlgGate.formalPoly]
                        rw [hl'_eq, hr'_eq]
                        exact samePoly_trans (samePoly_addPoly hwl hwr)
                          (samePoly_symm (degEnvelope_addPoly_eq isMin hl_val hr_val hmL hmR))
        | mul l r =>
            rw [hg] at hgv
            simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
            have hl_eq := wire_formalPoly_take_local C.gates hi hgv.1
            have hr_eq := wire_formalPoly_take_local C.gates hi hgv.2
            have hl'_eq := wire_formalPoly_take_local (pruneDegCirc isMin C).gates hi' hgv.1
            have hr'_eq := wire_formalPoly_take_local (pruneDegCirc isMin C).gates hi' hgv.2
            simp only [pruneDegGate, MonoAlgGate.formalPoly, hl_eq, hr_eq, hl'_eq, hr'_eq]
            exact samePoly_trans
              (samePoly_mulPoly (hwire l hgv.1) (hwire r hgv.2))
              (samePoly_symm (degEnvelope_mulPoly isMin (monoWire_valid_validPoly C.gates l)
                (monoWire_valid_validPoly C.gates r)))
  unfold MonotoneAlgCirc.formalPoly
  change SamePoly (C.output.formalPoly polys') (degEnvelope isMin (C.output.formalPoly polys))
  cases hout : C.output with
  | const c => exact samePoly_symm (degEnvelope_const isMin c)
  | var v => exact samePoly_symm (degEnvelope_var isMin v)
  | gate idx =>
      have hv := hWF.1; rw [hout] at hv
      exact hgates idx (of_decide_eq_true hv)

private theorem computingComplexity_degEnvelope_le (isMin : Bool) {N : Nat}
    {P : MonoFormalPoly N} (hP : P.Valid) :
    computingComplexity (degEnvelope isMin P) ≤ computingComplexity P := by
  classical
  obtain ⟨C, hWF, hcomp, hsz⟩ := Nat.find_spec
    (let ⟨C, hWF, h⟩ := monoFormalPoly_exists_circ P; ⟨C.size, C, hWF, h, rfl⟩ :
      ∃ s, ∃ C : MonotoneAlgCirc N, C.WellFormed ∧ ComputesPoly C P ∧ C.size = s)
  change C.size = computingComplexity P at hsz
  rw [← hsz]
  have hC_eq := (computesPoly_iff_formalPoly_eq hP).mp hcomp
  have hprune_spec := pruneDegCirc_spec isMin C hWF
  have hcomp_env : ComputesPoly (pruneDegCirc isMin C) (degEnvelope isMin P) := by
    intro a
    have he1 : evalMonotone (pruneDegCirc isMin C) a = (pruneDegCirc isMin C).formalPoly.eval a :=
      evalMonotone_eq_sum_support _ a
    rw [he1, samePoly_eval_nat hprune_spec a]
    unfold degEnvelope
    have hc1 : ∀ m, C.formalPoly.coeff m = P.coeff m := hC_eq.1
    have hs1 : C.formalPoly.supp = P.supp := hC_eq.2
    unfold MonoFormalPoly.eval
    have hsupp_eq : (C.formalPoly.supp.filter fun m => ∀ k ∈ C.formalPoly.supp,
          degCmp isMin m.degree k.degree) =
        P.supp.filter fun m => ∀ k ∈ P.supp, degCmp isMin m.degree k.degree := by
      ext m; simp [hs1]
    rw [hsupp_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [hs1, hc1 m]
  have hle_sz : computingComplexity (degEnvelope isMin P) ≤ (pruneDegCirc isMin C).size :=
    computingComplexity_le_of_exists (pruneDegCirc_wf isMin C hWF) hcomp_env
  have hsz_eq : (pruneDegCirc isMin C).size = C.size := by
    simp [pruneDegCirc, MonotoneAlgCirc.size]
  omega

/-- **Envelope Complexity Inequality `Eq. (2)` (Lower Envelope, `computingComplexity_lowerEnvelope_le`):**
For every valid polynomial `P`, computing its minimum-degree slice `lowerEnvelope P` requires at
most as many `{+, ×}` gates as computing `P`: `C(P_{le}) ≤ C(P)`. -/
theorem computingComplexity_lowerEnvelope_le {N : Nat} {P : MonoFormalPoly N} (hP : P.Valid) :
    computingComplexity (lowerEnvelope P) ≤ computingComplexity P :=
  computingComplexity_degEnvelope_le true hP

/-- **Envelope Complexity Inequality `Eq. (2)` (Higher Envelope, `computingComplexity_higherEnvelope_le`):**
For every valid polynomial `P`, computing its maximum-degree slice `higherEnvelope P` requires at
most as many `{+, ×}` gates as computing `P`: `C(P_{he}) ≤ C(P)`. -/
theorem computingComplexity_higherEnvelope_le {N : Nat} {P : MonoFormalPoly N} (hP : P.Valid) :
    computingComplexity (higherEnvelope P) ≤ computingComplexity P :=
  computingComplexity_degEnvelope_le false hP

private theorem lowerEnvelope_coeff_of_min {N : Nat} {P : MonoFormalPoly N} {m : Monomial N}
    (h : ∀ k ∈ P.supp, m.degree ≤ k.degree) : (lowerEnvelope P).coeff m = P.coeff m := by
  dsimp only [lowerEnvelope, degEnvelope]
  exact ite_eq_left_iff.mpr fun hn => False.elim (hn fun k hk => by simpa [degCmp] using h k hk)

private theorem higherEnvelope_coeff_of_max {N : Nat} {P : MonoFormalPoly N} {m : Monomial N}
    (h : ∀ k ∈ P.supp, k.degree ≤ m.degree) : (higherEnvelope P).coeff m = P.coeff m := by
  dsimp only [higherEnvelope, degEnvelope]
  exact ite_eq_left_iff.mpr fun hn => False.elim (hn fun k hk => by simpa [degCmp] using h k hk)

/-! ## Section 2: Self-Contained `Corollary 1` (`Per_n`) & `Theorem 3` (`D(f) ≤ n^2` vs `C_{0/1}(f)`) -/

/-- Support set `permSet n σ = {matIdx i (σ i) | i : Fin n}` of a permutation monomial. -/
def permSet (n : Nat) (σ : Equiv.Perm (Fin n)) : Finset (Fin (n * n)) :=
  Finset.univ.image (fun i : Fin n => matIdx i (σ i))

/-- `varSupport (permMonomial σ) = permSet n σ`. -/
@[simp]
theorem varSupport_permMonomial (n : Nat) (σ : Equiv.Perm (Fin n)) :
    varSupport (permMonomial σ) = permSet n σ := by
  ext e
  rw [← matIdx_matRow_matCol e]
  simp only [mem_varSupport, permMonomial_exp_matIdx, permSet, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · intro hpos
    split_ifs at hpos with heq
    · exact ⟨matRow e, by rw [← heq, matIdx_matRow_matCol]⟩
    · omega
  · rintro ⟨i, hi⟩
    have hr := congrArg matRow hi
    have hc := congrArg matCol hi
    simp only [matRow_matIdx, matCol_matIdx] at hr hc
    subst hr
    simp [hc]

/-- `(permSet n σ).card = n`. -/
@[simp]
theorem card_permSet (n : Nat) (σ : Equiv.Perm (Fin n)) : (permSet n σ).card = n := by
  unfold permSet
  rw [Finset.card_image_of_injective _ fun i₁ i₂ h => by
    have := congrArg matRow h; simpa [matRow_matIdx] using this]
  exact Finset.card_fin n

/-- `permSet n` is injective on `Equiv.Perm (Fin n)`. -/
theorem permSet_injective (n : Nat) : Function.Injective (permSet n) := by
  intro σ₁ σ₂ heq
  ext i
  have hm : matIdx i (σ₁ i) ∈ permSet n σ₂ := by
    rw [← heq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
  have hr := congrArg matRow hj
  have hc := congrArg matCol hj
  simp only [matRow_matIdx, matCol_matIdx] at hr hc
  rw [hr] at hc
  exact congrArg Fin.val hc.symm

/-- Polynomial `f_H(x) = ∑_{h ∈ H} ∏_{i=1}^n x_{i, h(i)}` associated with a subset `H` of permutations. -/
def permSubsetPoly (n : Nat) (H : Finset (Equiv.Perm (Fin n))) : MonoFormalPoly (n * n) where
  supp := H.image permMonomial
  coeff m := if m ∈ H.image permMonomial then 1 else 0

/-- `permSubsetPoly n H` satisfies `Valid`. -/
theorem permSubsetPoly_valid (n : Nat) (H : Finset (Equiv.Perm (Fin n))) :
    (permSubsetPoly n H).Valid := by
  intro m
  unfold permSubsetPoly
  by_cases hm : m ∈ H.image permMonomial
  · simp [hm]
  · simp [hm]

/-- `polySup (permSubsetPoly n H) = H.image (permSet n)`. -/
@[simp]
theorem polySup_permSubsetPoly (n : Nat) (H : Finset (Equiv.Perm (Fin n))) :
    polySup (permSubsetPoly n H) = H.image (permSet n) := by
  ext u
  simp only [mem_polySup, permSubsetPoly, Finset.mem_image]
  constructor
  · rintro ⟨m, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨σ, hσ, (varSupport_permMonomial n σ).symm⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨permMonomial σ, ⟨σ, hσ, rfl⟩, varSupport_permMonomial n σ⟩

private theorem card_perm_containing_subset {n r : Nat} {H : Finset (Equiv.Perm (Fin n))}
    {b : Finset (Fin (n * n))} (hb : b.card = r) :
    ((H.image (permSet n)).filter (fun a => b ⊆ a)).card ≤ (n - r).factorial := by
  classical
  let Good := H.filter (fun σ => b ⊆ permSet n σ)
  have himg_sub : (H.image (permSet n)).filter (fun a => b ⊆ a) ⊆ Good.image (permSet n) := by
    intro a ha
    obtain ⟨haH, hba⟩ := Finset.mem_filter.mp ha
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp haH
    exact Finset.mem_image.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσ, hba⟩, rfl⟩
  by_cases hG : Good = ∅
  · calc ((H.image (permSet n)).filter (fun a => b ⊆ a)).card
        ≤ (Good.image (permSet n)).card := Finset.card_le_card himg_sub
      _ = 0 := by simp [hG]
      _ ≤ (n - r).factorial := Nat.zero_le _
  · obtain ⟨σ₀, hσ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hG
    have hb₀ : b ⊆ permSet n σ₀ := (Finset.mem_filter.mp hσ₀).2
    let R₁ : Finset (Fin n) := b.image matRow
    let C₁ : Finset (Fin n) := b.image matCol
    have hR₁_inj : Set.InjOn matRow (b : Set (Fin (n * n))) := by
      intro e₁ he₁ e₂ he₂ hr
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (hb₀ he₁)
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (hb₀ he₂)
      simp only [matRow_matIdx] at hr
      subst hr
      rfl
    have hR₁_card : R₁.card = r := by
      rw [← hb]
      exact Finset.card_image_of_injOn hR₁_inj
    have hC₁_inj : Set.InjOn matCol (b : Set (Fin (n * n))) := by
      intro e₁ he₁ e₂ he₂ hc
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (hb₀ he₁)
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (hb₀ he₂)
      simp only [matCol_matIdx] at hc
      have heq := σ₀.injective hc
      subst heq
      rfl
    have hC₁_card : C₁.card = r := by
      rw [← hb]
      exact Finset.card_image_of_injOn hC₁_inj
    have hhr_map : ∀ σ ∈ Good, ∀ e ∈ b, σ (matRow e) = matCol e := by
      intro σ hσ e he
      have hsub := (Finset.mem_filter.mp hσ).2 he
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hsub
      have hr := congrArg matRow hi
      have hc := congrArg matCol hi
      simp only [matRow_matIdx, matCol_matIdx] at hr hc
      rw [← hr, hc]
    have hmaps_to : ∀ σ ∈ Good, ∀ i ∈ R₁ᶜ, σ i ∈ C₁ᶜ := by
      intro σ hσ i hi
      rw [Finset.mem_compl] at hi ⊢
      intro hmemC
      obtain ⟨e, he, hce⟩ := Finset.mem_image.mp hmemC
      have hsame := hhr_map σ hσ e he
      rw [hce] at hsame
      have heq : i = matRow e := σ.injective hsame.symm
      exact hi (heq ▸ Finset.mem_image_of_mem _ he)
    let restr (σ : Equiv.Perm (Fin n)) :
        ({i : Fin n // i ∈ R₁ᶜ} ≃ {j : Fin n // j ∈ C₁ᶜ}) :=
      if h : σ ∈ Good then
        { toFun := fun x => ⟨σ x.1, hmaps_to σ h x.1 x.2⟩
          invFun := fun y => ⟨σ.symm y.1, by
            rw [Finset.mem_compl]
            intro hmemR
            obtain ⟨e, he, hre⟩ := Finset.mem_image.mp hmemR
            have hcol : matCol e = y.1 := by
              have hinv : σ (matRow e) = y.1 := by
                rw [hre]; exact σ.apply_symm_apply y.1
              exact (hhr_map σ h e he).symm.trans hinv
            exact (Finset.mem_compl.mp y.2) (hcol ▸ Finset.mem_image_of_mem _ he)⟩
          left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1) }
      else
        Fintype.equivOfCardEq (by
          have hr_le : r ≤ n := by
            rw [← hb]
            calc b.card ≤ (permSet n σ₀).card := Finset.card_le_card hb₀
              _ = n := card_permSet n σ₀
          simp [hR₁_card, hC₁_card])
    have hinj : Set.InjOn restr (Good : Set (Equiv.Perm (Fin n))) := by
      intro σ₁ h₁ σ₂ h₂ heq
      rw [Finset.mem_coe] at h₁ h₂
      dsimp only [restr] at heq
      simp only [h₁, h₂, ↓reduceDIte] at heq
      ext i
      by_cases hiR : i ∈ R₁
      · obtain ⟨e, he, hre⟩ := Finset.mem_image.mp hiR
        rw [← hre, hhr_map σ₁ h₁ e he, hhr_map σ₂ h₂ e he]
      · have hiRc : i ∈ R₁ᶜ := Finset.mem_compl.mpr hiR
        have hval := congrArg (fun e : ({x : Fin n // x ∈ R₁ᶜ} ≃ {y : Fin n // y ∈ C₁ᶜ}) =>
          (e ⟨i, hiRc⟩).1) heq
        exact congrArg Fin.val hval
    have hr_le : r ≤ n := by
      rw [← hb]
      calc b.card ≤ (permSet n σ₀).card := Finset.card_le_card hb₀
        _ = n := card_permSet n σ₀
    have hcard_Rc : (R₁ᶜ).card = n - r := by
      rw [Finset.card_compl, Fintype.card_fin, hR₁_card]
    have hcard_Cc : (C₁ᶜ).card = n - r := by
      rw [Finset.card_compl, Fintype.card_fin, hC₁_card]
    have hcard_equiv : Fintype.card ({x : Fin n // x ∈ R₁ᶜ} ≃ {y : Fin n // y ∈ C₁ᶜ}) =
        (n - r).factorial := by
      have eR : {x : Fin n // x ∈ R₁ᶜ} ≃ Fin (n - r) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_Rc])
      have eC : {y : Fin n // y ∈ C₁ᶜ} ≃ Fin (n - r) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_Cc])
      rw [Fintype.card_congr (Equiv.equivCongr eR eC), Fintype.card_perm, Fintype.card_fin]
    calc
      ((H.image (permSet n)).filter (fun a => b ⊆ a)).card
          ≤ (Good.image (permSet n)).card := Finset.card_le_card himg_sub
      _ ≤ Good.card := Finset.card_image_le
      _ = (Good.image restr).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card ({x : Fin n // x ∈ R₁ᶜ} ≃ {y : Fin n // y ∈ C₁ᶜ}) := by
          simpa using Finset.card_le_univ (Good.image restr)
      _ = (n - r).factorial := hcard_equiv

/-- `hashDeg r (polySup (permSubsetPoly n H)) ≤ (n - r).factorial`. -/
theorem hashDeg_permSubsetPoly_le {n r : Nat} (H : Finset (Equiv.Perm (Fin n))) :
    hashDeg r (polySup (permSubsetPoly n H)) ≤ (n - r).factorial := by
  rw [polySup_permSubsetPoly]
  refine Finset.sup_le fun b hb => ?_
  have hbc : b.card = r := (Finset.mem_filter.mp hb).2
  exact card_perm_containing_subset hbc

/-- **Corollary 1 (General Permutation Subset, `jukna16_cor1_perm_subset`, Jukna16):**
For every `n ≥ 2` and every subset `H` of permutations of `Fin n`, there exists `n / 3 < r ≤ 2n / 3`
such that `|H| ≤ C_{0/1}(f_H) * (r! · (n - r)!)`. -/
theorem jukna16_cor1_perm_subset {n : Nat} (hn : 2 ≤ n)
    (H : Finset (Equiv.Perm (Fin n))) :
    ∃ r : Nat, n / 3 < r ∧ r ≤ (2 * n) / 3 ∧
      H.card ≤ countingComplexity (permSubsetPoly n H) * (r.factorial * (n - r).factorial) := by
  have hzero_val : (MonoFormalPoly.zeroPoly (n * n)).Valid := MonoFormalPoly.valid_zero _
  have hg_val : (permSubsetPoly n H).Valid := permSubsetPoly_valid n H
  have hg_len : ∀ u ∈ polySup (permSubsetPoly n H), n ≤ u.card := by
    intro u hu
    rw [polySup_permSubsetPoly] at hu
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hu
    rw [card_permSet]
  have hh_len : ∀ v ∈ polySup (MonoFormalPoly.zeroPoly (n * n)), 3 * v.card < n := by
    intro v hv
    simp [polySup, MonoFormalPoly.zeroPoly] at hv
  have hthm8 := jukna16_theorem8 hn hg_val hzero_val hg_len hh_len
  have hadd_eq : MonoFormalPoly.addPoly (permSubsetPoly n H) (MonoFormalPoly.zeroPoly (n * n)) =
      permSubsetPoly n H := by
    unfold MonoFormalPoly.addPoly MonoFormalPoly.zeroPoly
    simp
  rw [hadd_eq] at hthm8
  obtain ⟨r, hr_lo, hr_hi, hle⟩ := hthm8
  have hsup_card : (polySup (permSubsetPoly n H)).card = H.card := by
    rw [polySup_permSubsetPoly]
    exact Finset.card_image_of_injective H (permSet_injective n)
  have hhd1 : hashDeg r (polySup (permSubsetPoly n H)) ≤ (n - r).factorial :=
    hashDeg_permSubsetPoly_le H
  have hhd2 : hashDeg (n - r) (polySup (permSubsetPoly n H)) ≤ (n - (n - r)).factorial :=
    hashDeg_permSubsetPoly_le H
  have hrr : n - (n - r) = r := by omega
  rw [hrr] at hhd2
  have hmul : hashDeg r (polySup (permSubsetPoly n H)) *
      hashDeg (n - r) (polySup (permSubsetPoly n H)) ≤
      r.factorial * (n - r).factorial := by
    rw [Nat.mul_comm r.factorial]
    exact Nat.mul_le_mul hhd1 hhd2
  rw [hsup_card] at hle
  refine ⟨r, hr_lo, hr_hi, le_trans hle (Nat.mul_le_mul_left _ hmul)⟩

/-- Helper lemma: `2 ^ k ≤ n.choose k` when `2 * k ≤ n`. -/
theorem two_pow_le_choose_of_two_mul_le {n k : Nat} (hk : 2 * k ≤ n) :
    2 ^ k ≤ n.choose k := by
  have hfact : ∀ (j m : Nat),
      2 ^ j * j.factorial * (m + j).factorial ≤ (m + 2 * j).factorial := by
    intro j
    induction j with
    | zero => intro m; simp
    | succ j ih =>
        intro m
        have hprev := ih m
        have h1 : m + 2 * (j + 1) = (m + 2 * j + 1) + 1 := by omega
        have h2 : m + (j + 1) = (m + j) + 1 := by omega
        rw [pow_succ', Nat.factorial_succ j, h2, Nat.factorial_succ (m + j),
          h1, Nat.factorial_succ (m + 2 * j + 1), Nat.factorial_succ (m + 2 * j)]
        have hmul_factors : (2 * (j + 1)) * (m + j + 1) ≤
            (m + 2 * j + 2) * (m + 2 * j + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        calc
          2 * 2 ^ j * ((j + 1) * j.factorial) * ((m + j + 1) * (m + j).factorial)
            = ((2 * (j + 1)) * (m + j + 1)) * (2 ^ j * j.factorial * (m + j).factorial) := by ring
          _ ≤ ((m + 2 * j + 2) * (m + 2 * j + 1)) * (m + 2 * j).factorial :=
              Nat.mul_le_mul hmul_factors hprev
          _ = (m + 2 * j + 1 + 1) * ((m + 2 * j + 1) * (m + 2 * j).factorial) := by ring
  let m := n - 2 * k
  have hm_eq : m + 2 * k = n := by omega
  have hmk_eq : m + k = n - k := by omega
  have hmain := hfact k m
  rw [hm_eq, hmk_eq] at hmain
  have hchoose := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
  have hpos : 0 < k.factorial * (n - k).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc
    2 ^ k * (k.factorial * (n - k).factorial)
      = 2 ^ k * k.factorial * (n - k).factorial := by ring
    _ ≤ n.factorial := hmain
    _ = n.choose k * k.factorial * (n - k).factorial := hchoose.symm
    _ = n.choose k * (k.factorial * (n - k).factorial) := by ring

private theorem choose_mono_of_le_half {n a b : Nat} (hab : a ≤ b) (hb : 2 * b ≤ n) :
    n.choose a ≤ n.choose b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact le_refl _
  | succ d ih =>
      have ih1 : n.choose a ≤ n.choose (a + d) := ih (by omega) (by omega)
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : a + d ≤ n)
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : a + d + 1 ≤ n)
      have hfac1 : (a + d + 1).factorial = (a + d + 1) * (a + d).factorial :=
        Nat.factorial_succ _
      have hfac2 : (n - (a + d)).factorial = (n - (a + d)) * (n - (a + d + 1)).factorial := by
        rw [show n - (a + d) = (n - (a + d + 1)) + 1 by omega, Nat.factorial_succ]
      have hpos : 0 < (a + d).factorial * (n - (a + d + 1)).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have hstep_eq : (a + d + 1) * n.choose (a + d + 1) = (n - (a + d)) * n.choose (a + d) := by
        refine Nat.le_antisymm ?_ ?_
        · refine Nat.le_of_mul_le_mul_right (le_of_eq (calc
            (a + d + 1) * n.choose (a + d + 1) * ((a + d).factorial * (n - (a + d + 1)).factorial)
              = n.choose (a + d + 1) * (a + d + 1).factorial * (n - (a + d + 1)).factorial := by
                  rw [hfac1]; ring
            _ = n.factorial := h2
            _ = n.choose (a + d) * (a + d).factorial * (n - (a + d)).factorial := h1.symm
            _ = (n - (a + d)) * n.choose (a + d) *
                  ((a + d).factorial * (n - (a + d + 1)).factorial) := by
                  rw [hfac2]; ring)) hpos
        · refine Nat.le_of_mul_le_mul_right (le_of_eq (calc
            (n - (a + d)) * n.choose (a + d) * ((a + d).factorial * (n - (a + d + 1)).factorial)
              = n.choose (a + d) * (a + d).factorial * (n - (a + d)).factorial := by
                  rw [hfac2]; ring
            _ = n.factorial := h1
            _ = n.choose (a + d + 1) * (a + d + 1).factorial * (n - (a + d + 1)).factorial :=
                  h2.symm
            _ = (a + d + 1) * n.choose (a + d + 1) *
                  ((a + d).factorial * (n - (a + d + 1)).factorial) := by
                  rw [hfac1]; ring)) hpos
      have hle_coef : a + d + 1 ≤ n - (a + d) := by omega
      have hmul : (a + d + 1) * n.choose (a + d) ≤ (a + d + 1) * n.choose (a + d + 1) := by
        calc (a + d + 1) * n.choose (a + d)
            ≤ (n - (a + d)) * n.choose (a + d) := Nat.mul_le_mul_right _ hle_coef
          _ = (a + d + 1) * n.choose (a + d + 1) := hstep_eq.symm
      exact le_trans ih1 (Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos _))

/-- Helper lemma: `n.choose ((n + 2) / 3) ≤ n.choose r` for all `n / 3 < r ≤ 2 * n / 3`. -/
theorem choose_third_le_choose_balanced {n r : Nat} (hn : 2 ≤ n)
    (hlo : n / 3 < r) (hhi : r ≤ (2 * n) / 3) :
    2 ^ ((n + 2) / 3) ≤ n.choose ((n + 2) / 3) ∧
      n.choose ((n + 2) / 3) ≤ n.choose r := by
  let k := (n + 2) / 3
  have hk_two : 2 * k ≤ n := by omega
  have hpow : 2 ^ k ≤ n.choose k := two_pow_le_choose_of_two_mul_le hk_two
  have hk_le_r : k ≤ r := by omega
  have hk_le_nr : k ≤ n - r := by omega
  have hr_le_n : r ≤ n := by omega
  refine ⟨hpow, ?_⟩
  by_cases hhalf : 2 * r ≤ n
  · exact choose_mono_of_le_half hk_le_r hhalf
  · have hsymm : n.choose r = n.choose (n - r) := (Nat.choose_symm hr_le_n).symm
    rw [hsymm]
    exact choose_mono_of_le_half hk_le_nr (by omega)

/-- **Corollary 1 (Self-Contained Exponential Permanent Bound, `jukna16_cor1_per_exp_lb`, Jukna16):**
For every `n ≥ 2`, the counting complexity of the `n × n` permanent polynomial `permSubsetPoly n univ`
satisfies `2 ^ ((n + 2) / 3) ≤ n.choose r ≤ C_{0/1}(Per_n)` for some `n / 3 < r ≤ 2n / 3`. -/
theorem jukna16_cor1_per_exp_lb {n : Nat} (hn : 2 ≤ n) :
    ∃ r : Nat, n / 3 < r ∧ r ≤ (2 * n) / 3 ∧
      2 ^ ((n + 2) / 3) ≤ n.choose r ∧ n.choose r ≤ countingComplexity (permSubsetPoly n Finset.univ) := by
  obtain ⟨r, hlo, hhi, hcard⟩ := jukna16_cor1_perm_subset hn Finset.univ
  have hcard_univ : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
    simp [Fintype.card_perm]
  rw [hcard_univ] at hcard
  have hchoose_eq := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ n)
  have hpos : 0 < r.factorial * (n - r).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hchoose_le : n.choose r ≤ countingComplexity (permSubsetPoly n Finset.univ) := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc
      n.choose r * (r.factorial * (n - r).factorial)
        = n.choose r * r.factorial * (n - r).factorial := by ring
      _ = n.factorial := hchoose_eq
      _ ≤ countingComplexity (permSubsetPoly n Finset.univ) * (r.factorial * (n - r).factorial) := hcard
  have hbound := choose_third_le_choose_balanced hn hlo hhi
  exact ⟨r, hlo, hhi, le_trans hbound.1 hbound.2, hchoose_le⟩

/-- Also relates `permSubsetPoly n Finset.univ` directly to `permFamily.toMonoFormalPoly n` from
`JerrumSnirMonotoneSeparations`. -/
theorem permSubsetPoly_univ_eq_permFamily {n : Nat} :
    ∀ x : Fin (n * n) → Nat,
      (permSubsetPoly n Finset.univ).eval x = (permFamily.toMonoFormalPoly n).eval x := by
  intro x
  unfold permSubsetPoly PolyFamily.toMonoFormalPoly MonoFormalPoly.eval
  have hsupp : (Finset.univ : Finset (Equiv.Perm (Fin n))).image permMonomial = permSupport n := rfl
  simp only [hsupp]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only [permFamily]
  split_ifs <;> simp_all

/-- Linear sum polynomial `∑_{i, j} x_{ij}` over `n * n` variables. -/
def matrixVarSumPoly (n : Nat) : MonoFormalPoly (n * n) where
  supp := Finset.univ.image (fun idx : Fin (n * n) => Monomial.single idx)
  coeff m := if m ∈ Finset.univ.image (fun idx : Fin (n * n) => Monomial.single idx) then 1 else 0

/-- `matrixVarSumPoly n` satisfies `Valid`. -/
theorem matrixVarSumPoly_valid (n : Nat) : (matrixVarSumPoly n).Valid := by
  intro m
  unfold matrixVarSumPoly
  by_cases hm : m ∈ Finset.univ.image (fun idx : Fin (n * n) => Monomial.single idx)
  · simp [hm]
  · simp [hm]

/-- Every set in `polySup (matrixVarSumPoly n)` has cardinality `1`. -/
theorem polySup_matrixVarSumPoly_card (n : Nat) :
    ∀ v ∈ polySup (matrixVarSumPoly n), v.card = 1 := by
  intro v hv
  simp only [mem_polySup, matrixVarSumPoly, Finset.mem_image, Finset.mem_univ, true_and] at hv
  obtain ⟨m, ⟨idx, rfl⟩, rfl⟩ := hv
  rw [varSupport_single]
  simp

private def bigSumNonempty {N : Nat} : List (MonoExpr N) → MonoExpr N
  | [] => .const 0
  | [e] => e
  | e :: e' :: es => .add e (bigSumNonempty (e' :: es))

private def bigProdNonempty {N : Nat} : List (MonoExpr N) → MonoExpr N
  | [] => .const 1
  | [e] => e
  | e :: e' :: es => .mul e (bigProdNonempty (e' :: es))

private theorem bigSumNonempty_eval {N : Nat} {S : Type*} [Semiring S] (x : Fin N → S) :
    ∀ xs : List (MonoExpr N), (bigSumNonempty xs).eval x = (xs.map (MonoExpr.eval x)).sum
  | [] => by simp [bigSumNonempty, MonoExpr.eval]
  | [e] => by simp [bigSumNonempty]
  | e :: e' :: es => by
      simp only [bigSumNonempty, MonoExpr.eval, List.map_cons, List.sum_cons,
        bigSumNonempty_eval x (e' :: es)]

private theorem bigProdNonempty_eval {N : Nat} {S : Type*} [CommSemiring S] (x : Fin N → S) :
    ∀ xs : List (MonoExpr N), (bigProdNonempty xs).eval x = (xs.map (MonoExpr.eval x)).prod
  | [] => by simp [bigProdNonempty, MonoExpr.eval]
  | [e] => by simp [bigProdNonempty]
  | e :: e' :: es => by
      simp only [bigProdNonempty, MonoExpr.eval, List.map_cons, List.prod_cons,
        bigProdNonempty_eval x (e' :: es)]

private theorem bigSumNonempty_gateCount {N : Nat} :
    ∀ xs : List (MonoExpr N), xs ≠ [] →
      (bigSumNonempty xs).gateCount = (xs.map MonoExpr.gateCount).sum + (xs.length - 1)
  | [], h => absurd rfl h
  | [e], _ => by simp [bigSumNonempty]
  | e :: e' :: es, _ => by
      have ih := bigSumNonempty_gateCount (e' :: es) (List.cons_ne_nil _ _)
      simp only [bigSumNonempty, MonoExpr.gateCount, List.map_cons, List.sum_cons,
        List.length_cons] at ih ⊢
      omega

private theorem bigProdNonempty_gateCount {N : Nat} :
    ∀ xs : List (MonoExpr N), xs ≠ [] →
      (bigProdNonempty xs).gateCount = (xs.map MonoExpr.gateCount).sum + (xs.length - 1)
  | [], h => absurd rfl h
  | [e], _ => by simp [bigProdNonempty]
  | e :: e' :: es, _ => by
      have ih := bigProdNonempty_gateCount (e' :: es) (List.cons_ne_nil _ _)
      simp only [bigProdNonempty, MonoExpr.gateCount, List.map_cons, List.sum_cons,
        List.length_cons] at ih ⊢
      omega

/-- **Theorem 3 (`jukna16_theorem3_per_plus_sum`, Jukna16):**
For `f = Per_n + ∑_{i, j} x_{ij}` (`n ≥ 4`), deciding complexity obeys `D(f) ≤ n^2` while
counting complexity remains exponential: `2 ^ ((n + 2) / 3) ≤ C_{0/1}(f)`. -/
theorem jukna16_theorem3_per_plus_sum {n : Nat} (hn : 4 ≤ n) :
    let f : MonoFormalPoly (n * n) :=
      MonoFormalPoly.addPoly (permSubsetPoly n Finset.univ) (matrixVarSumPoly n)
    decidingComplexity f ≤ n * n ∧
      2 ^ ((n + 2) / 3) ≤ countingComplexity f := by
  intro f
  have hvar_sum_eval : ∀ (x : Fin (n * n) → Nat),
      (matrixVarSumPoly n).eval x = ∑ idx : Fin (n * n), x idx := by
    intro x
    unfold matrixVarSumPoly MonoFormalPoly.eval
    dsimp only
    rw [Finset.sum_image (fun i₁ _ i₂ _ h => by
      have := congrArg (fun m : Monomial (n * n) => m.exp i₁) h
      by_cases hi : i₁ = i₂
      · exact hi
      · simp [hi] at this)]
    refine Finset.sum_congr rfl fun idx _ => ?_
    simp [Finset.mem_image]
  have hdec_circ : ∃ C : MonotoneAlgCirc (n * n),
      C.WellFormed ∧ DecidesPoly C f ∧ C.size ≤ n * n := by
    let expr := bigSumNonempty ((List.finRange (n * n)).map MonoExpr.var)
    let C := expr.toCirc
    have hwf := (MonoExpr.toCirc_wf_size expr).1
    have hsz : C.size ≤ n * n := by
      have heq := (MonoExpr.toCirc_wf_size expr).2
      have hne : ((List.finRange (n * n)).map MonoExpr.var) ≠ [] := by
        intro h0
        have hlen := congrArg List.length h0
        simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
        have hpos : 0 < n * n := Nat.mul_pos (by omega) (by omega)
        omega
      have hgc := bigSumNonempty_gateCount ((List.finRange (n * n)).map MonoExpr.var) hne
      have hzeros : (((List.finRange (n * n)).map MonoExpr.var).map MonoExpr.gateCount).sum = 0 := by
        rw [List.map_map]
        exact List.sum_eq_zero fun z hz => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; rfl
      rw [List.length_map, List.length_finRange, hzeros, Nat.zero_add] at hgc
      have hpos : 0 < n * n := Nat.mul_pos (by omega) (by omega)
      exact le_trans (le_of_eq heq) (le_trans (le_of_eq hgc) (Nat.sub_le _ 1))
    refine ⟨C, hwf, fun a => ?_, hsz⟩
    have hevC : evalMonotone C (boolToNatVec a) = ∑ idx : Fin (n * n), boolToNatVec a idx := by
      rw [(MonoExpr.toCirc_spec expr).2.2]
      dsimp only [expr]
      rw [bigSumNonempty_eval, List.map_map, ← Fin.sum_univ_def]
      rfl
    have hperm_zero_of_all_zero : (∑ idx : Fin (n * n), boolToNatVec a idx) = 0 →
        (permSubsetPoly n Finset.univ).eval (boolToNatVec a) = 0 := by
      intro hzero
      have hall : ∀ idx : Fin (n * n), boolToNatVec a idx = 0 := by
        intro idx
        have hle := Finset.single_le_sum (f := fun i => boolToNatVec a i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)
        omega
      unfold permSubsetPoly MonoFormalPoly.eval
      refine Finset.sum_eq_zero fun m hm => ?_
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hm
      have i0 : Fin n := ⟨0, by omega⟩
      have hmat : (permMonomial σ).eval (boolToNatVec a) = 0 := by
        unfold Monomial.eval
        refine Finset.prod_eq_zero (Finset.mem_univ (matIdx i0 (σ i0))) ?_
        simp [hall (matIdx i0 (σ i0)), permMonomial_exp_matIdx]
      simp [hmat]
    have hf_eval : f.eval (boolToNatVec a) =
        (permSubsetPoly n Finset.univ).eval (boolToNatVec a) +
          ∑ idx : Fin (n * n), boolToNatVec a idx := by
      have hadd := MonoFormalPoly.eval_add (permSubsetPoly_valid n Finset.univ)
        (matrixVarSumPoly_valid n) (boolToNatVec a)
      dsimp only [f]
      rw [hadd, hvar_sum_eval]
    rw [hevC, hf_eval]
    constructor
    · intro h0
      rw [h0, hperm_zero_of_all_zero h0]
    · intro h0
      omega
  obtain ⟨C, hwf, hdec, hsz⟩ := hdec_circ
  refine ⟨le_trans (decidingComplexity_le_of_exists hwf hdec) hsz, ?_⟩
  have hg_len : ∀ u ∈ polySup (permSubsetPoly n Finset.univ), n ≤ u.card := by
    intro u hu
    rw [polySup_permSubsetPoly] at hu
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hu
    rw [card_permSet]
  have hh_len : ∀ v ∈ polySup (matrixVarSumPoly n), 3 * v.card < n := by
    intro v hv
    rw [polySup_matrixVarSumPoly_card n v hv]
    omega
  obtain ⟨r, hlo, hhi, hle⟩ :=
    jukna16_theorem8 (by omega : 2 ≤ n) (permSubsetPoly_valid n Finset.univ)
      (matrixVarSumPoly_valid n) hg_len hh_len
  have hsup_card : (polySup (permSubsetPoly n Finset.univ)).card = n.factorial := by
    rw [polySup_permSubsetPoly, Finset.card_image_of_injective _ (permSet_injective n)]
    simp [Fintype.card_perm]
  have hhd1 : hashDeg r (polySup (permSubsetPoly n Finset.univ)) ≤ (n - r).factorial :=
    hashDeg_permSubsetPoly_le Finset.univ
  have hhd2 : hashDeg (n - r) (polySup (permSubsetPoly n Finset.univ)) ≤ (n - (n - r)).factorial :=
    hashDeg_permSubsetPoly_le Finset.univ
  have hrr : n - (n - r) = r := by omega
  rw [hrr] at hhd2
  have hmul : hashDeg r (polySup (permSubsetPoly n Finset.univ)) *
      hashDeg (n - r) (polySup (permSubsetPoly n Finset.univ)) ≤
      r.factorial * (n - r).factorial := by
    rw [Nat.mul_comm r.factorial]
    exact Nat.mul_le_mul hhd1 hhd2
  rw [hsup_card] at hle
  have hle_fac : n.factorial ≤ countingComplexity f * (r.factorial * (n - r).factorial) :=
    le_trans hle (Nat.mul_le_mul_left _ hmul)
  have hchoose_eq := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ n)
  have hpos : 0 < r.factorial * (n - r).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hchoose_le : n.choose r ≤ countingComplexity f := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc
      n.choose r * (r.factorial * (n - r).factorial)
        = n.choose r * r.factorial * (n - r).factorial := by ring
      _ = n.factorial := hchoose_eq
      _ ≤ countingComplexity f * (r.factorial * (n - r).factorial) := hle_fac
  have hbound := choose_third_le_choose_balanced (by omega : 2 ≤ n) hlo hhi
  exact le_trans hbound.1 (le_trans hbound.2 hchoose_le)

/-! ## Section 3: Repaired `Corollary 2` (`partial d-(n^2, n, 1)` Designs & `GF(q)` Witness) -/

/-- A `partial d-(N, m, 1)` design is a family `𝒜` of `m`-element subsets of `Fin N` in which
every `d`-element subset is contained in at most `1` set of `𝒜` (`hashDeg d 𝒜 ≤ 1`). -/
def IsPartialDesign {N : Nat} (d m : Nat) (𝒜 : Finset (Finset (Fin N))) : Prop :=
  (∀ A ∈ 𝒜, A.card = m) ∧ hashDeg d 𝒜 ≤ 1

/-- Monotonicity of `hashDeg`: if `hashDeg d 𝒜 ≤ 1` and `d ≤ s`, then `hashDeg s 𝒜 ≤ 1`. -/
theorem hashDeg_le_one_of_le {N : Nat} {d s : Nat} {𝒜 : Finset (Finset (Fin N))}
    (hd : hashDeg d 𝒜 ≤ 1) (hds : d ≤ s) : hashDeg s 𝒜 ≤ 1 := by
  refine Finset.sup_le fun b hb => ?_
  have hbs : s = b.card := (Finset.mem_filter.mp hb).2.symm
  exact le_trans (card_filter_superset_le_hashDeg (hbs ▸ hds)) hd

/-- **Corollary 2 (Repaired Guard `1 ≤ d ∧ d ≤ (m + 2) / 3`, `jukna16_cor2_partial_design`):**
For any `partial d-(N, m, 1)` design `𝒜` with `2 ≤ m` and `1 ≤ d ≤ (m + 2) / 3`
(`d ≤ ⌈m / 3⌉`), the counting complexity of `polyOfFamily 𝒜` satisfies
`𝒜.card ≤ C_{0/1}(polyOfFamily 𝒜)`. -/
theorem jukna16_cor2_partial_design {N d m : Nat} (hm : 2 ≤ m)
    (hd_pos : 1 ≤ d) (hd_hi : d ≤ (m + 2) / 3)
    {𝒜 : Finset (Finset (Fin N))} (hdes : IsPartialDesign d m 𝒜) :
    𝒜.card ≤ countingComplexity (polyOfFamily 𝒜) := by
  have hzero_val : (MonoFormalPoly.zeroPoly N).Valid := MonoFormalPoly.valid_zero N
  have hg_val : (polyOfFamily 𝒜).Valid := polyOfFamily_valid 𝒜
  have hg_len : ∀ u ∈ polySup (polyOfFamily 𝒜), m ≤ u.card := by
    intro u hu
    rw [polySup_polyOfFamily] at hu
    exact (hdes.1 u hu).ge
  have hh_len : ∀ v ∈ polySup (MonoFormalPoly.zeroPoly N), 3 * v.card < m := by
    intro v hv
    simp [polySup, MonoFormalPoly.zeroPoly] at hv
  have hthm8 := jukna16_theorem8 hm hg_val hzero_val hg_len hh_len
  have hadd_eq : MonoFormalPoly.addPoly (polyOfFamily 𝒜) (MonoFormalPoly.zeroPoly N) =
      polyOfFamily 𝒜 := by
    unfold MonoFormalPoly.addPoly MonoFormalPoly.zeroPoly; simp
  rw [hadd_eq] at hthm8
  obtain ⟨r, hr_lo, hr_hi, hle⟩ := hthm8
  rw [polySup_polyOfFamily] at hle
  have hdr : d ≤ r := by omega
  have hdmr : d ≤ m - r := by omega
  have hhd1 : hashDeg r 𝒜 ≤ 1 := hashDeg_le_one_of_le hdes.2 hdr
  have hhd2 : hashDeg (m - r) 𝒜 ≤ 1 := hashDeg_le_one_of_le hdes.2 hdmr
  have hmul : hashDeg r 𝒜 * hashDeg (m - r) 𝒜 ≤ 1 := by
    calc hashDeg r 𝒜 * hashDeg (m - r) 𝒜 ≤ 1 * 1 := Nat.mul_le_mul hhd1 hhd2
      _ = 1 := rfl
  exact le_trans hle (by simpa using Nat.mul_le_mul_left (countingComplexity (polyOfFamily 𝒜)) hmul)

/-- Polynomial `∑_{k < d} c_k X^k` over `ZMod q` represented by its `d` coefficients `c : Fin d → ZMod q`. -/
noncomputable def zmodPolyOfCoeffs (q d : Nat) (c : Fin d → ZMod q) : Polynomial (ZMod q) :=
  ∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ k.1

private theorem zmodPolyOfCoeffs_coeff (q d : Nat) (c : Fin d → ZMod q) (k : Fin d) :
    (zmodPolyOfCoeffs q d c).coeff k.1 = c k := by
  unfold zmodPolyOfCoeffs
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hne
    have hne' : k.1 ≠ j.1 := fun heq => hne (Fin.ext heq.symm)
    simp [hne']
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private theorem zmodPolyOfCoeffs_natDegree_lt (q d : Nat) (hd : 1 ≤ d) (c : Fin d → ZMod q) :
    (zmodPolyOfCoeffs q d c).natDegree < d := by
  refine lt_of_le_of_lt
    ((Polynomial.natDegree_le_iff_coeff_eq_zero (n := d - 1)).mpr fun N hN => ?_) (by omega)
  unfold zmodPolyOfCoeffs
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun k _ => by
    have hk_ne : N ≠ k.1 := by omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun hp => False.elim (hk_ne hp)), mul_zero]

/-- Block `{(x, p_c(x)) | x ∈ GF(q)} ⊆ Fin (q * q)` associated with polynomial coefficients `c : Fin d → ZMod q`. -/
noncomputable def polyGraphBlock (q d : Nat) [Fact (Nat.Prime q)]
    (c : Fin d → ZMod q) : Finset (Fin (q * q)) :=
  Finset.univ.image fun x : Fin q =>
    let y : ZMod q := (zmodPolyOfCoeffs q d c).eval (x.1 : ZMod q)
    matIdx x ⟨y.val, @ZMod.val_lt q ⟨(Fact.out : Nat.Prime q).ne_zero⟩ y⟩

/-- Prime-field polynomial-graph design `𝒜_{q, d}` consisting of `q^d` blocks of size `q` in `Fin (q * q)`. -/
noncomputable def polyGraphDesign (q d : Nat) [Fact (Nat.Prime q)] :
    Finset (Finset (Fin (q * q))) :=
  Finset.univ.image (polyGraphBlock q d)

/-- Each block `polyGraphBlock q d c` has cardinality `q`. -/
theorem card_polyGraphBlock (q d : Nat) [Fact (Nat.Prime q)] (c : Fin d → ZMod q) :
    (polyGraphBlock q d c).card = q := by
  unfold polyGraphBlock
  rw [Finset.card_image_of_injective _ fun x₁ x₂ h => by
    have := congrArg matRow h
    simpa [matRow_matIdx] using this]
  exact Finset.card_fin q

/-- Distinct coefficient vectors `c₁ ≠ c₂` with `1 ≤ d ≤ q` define distinct blocks in `GF(q)^2`. -/
theorem polyGraphBlock_injective (q d : Nat) [Fact (Nat.Prime q)]
    (hd1 : 1 ≤ d) (hdq : d ≤ q) :
    Function.Injective (polyGraphBlock q d) := by
  intro c₁ c₂ heq
  have heval : ∀ x : Fin q,
      (zmodPolyOfCoeffs q d c₁).eval (x.1 : ZMod q) =
        (zmodPolyOfCoeffs q d c₂).eval (x.1 : ZMod q) := by
    intro x
    let y₁ := (zmodPolyOfCoeffs q d c₁).eval (x.1 : ZMod q)
    let p := matIdx x ⟨y₁.val, @ZMod.val_lt q ⟨(Fact.out : Nat.Prime q).ne_zero⟩ y₁⟩
    have hp1 : p ∈ polyGraphBlock q d c₁ := Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have hp2 : p ∈ polyGraphBlock q d c₂ := heq ▸ hp1
    obtain ⟨x', _, hx'⟩ := Finset.mem_image.mp hp2
    have hrx := congrArg matRow hx'
    have hcx := congrArg matCol hx'
    simp only [p, matRow_matIdx, matCol_matIdx] at hrx hcx
    subst hrx
    have hval := congrArg Fin.val hcx
    dsimp only at hval
    have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
    have hz := congrArg (fun k : Nat => (k : ZMod q)) hval
    simpa [ZMod.natCast_zmod_val] using hz.symm
  have hdiff : zmodPolyOfCoeffs q d c₁ - zmodPolyOfCoeffs q d c₂ = 0 := by
    by_contra hne
    have hdeg : (zmodPolyOfCoeffs q d c₁ - zmodPolyOfCoeffs q d c₂).natDegree < d :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
        (max_lt (zmodPolyOfCoeffs_natDegree_lt q d hd1 c₁)
          (zmodPolyOfCoeffs_natDegree_lt q d hd1 c₂))
    let S : Finset (ZMod q) := Finset.univ.image (fun x : Fin q => (x.1 : ZMod q))
    have hSinj : Function.Injective (fun x : Fin q => (x.1 : ZMod q)) := by
      intro x₁ x₂ h
      have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
      have hval := congrArg ZMod.val h
      simp only [ZMod.val_natCast] at hval
      exact Fin.ext (by
        rw [Nat.mod_eq_of_lt x₁.2, Nat.mod_eq_of_lt x₂.2] at hval
        exact hval)
    have hScard : S.card = q := by
      rw [Finset.card_image_of_injective _ hSinj, Finset.card_fin]
    have hSsub : S ⊆ (zmodPolyOfCoeffs q d c₁ - zmodPolyOfCoeffs q d c₂).roots.toFinset := by
      intro z hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, heval x, sub_self]
    have hroots := Polynomial.card_roots' (zmodPolyOfCoeffs q d c₁ - zmodPolyOfCoeffs q d c₂)
    have hle : S.card ≤ (zmodPolyOfCoeffs q d c₁ - zmodPolyOfCoeffs q d c₂).roots.card :=
      le_trans (Finset.card_le_card hSsub) (Multiset.toFinset_card_le _)
    omega
  ext k
  have h1 := congrArg (fun p : Polynomial (ZMod q) => p.coeff k.1) (sub_eq_zero.mp hdiff)
  simpa [zmodPolyOfCoeffs_coeff] using h1

/-- `polyGraphDesign q d` is a `partial d-(q^2, q, 1)` design of size `q^d`. -/
theorem polyGraphDesign_isPartialDesign (q d : Nat) [Fact (Nat.Prime q)]
    (hd1 : 1 ≤ d) (hdq : d ≤ q) :
    IsPartialDesign d q (polyGraphDesign q d) ∧ (polyGraphDesign q d).card = q ^ d := by
  classical
  have hcards : ∀ A ∈ polyGraphDesign q d, A.card = q := by
    intro A hA
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hA
    exact card_polyGraphBlock q d c
  have hhash : hashDeg d (polyGraphDesign q d) ≤ 1 := by
    refine Finset.sup_le fun b hb => ?_
    have hbc : b.card = d := (Finset.mem_filter.mp hb).2
    refine Finset.card_le_one.mpr fun A₁ hA₁ A₂ hA₂ => ?_
    obtain ⟨hA₁_d, hb₁⟩ := Finset.mem_filter.mp hA₁
    obtain ⟨hA₂_d, hb₂⟩ := Finset.mem_filter.mp hA₂
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hA₁_d
    obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hA₂_d
    suffices hc : c₁ = c₂ by rw [hc]
    have hdiff : zmodPolyOfCoeffs q d c₁ - zmodPolyOfCoeffs q d c₂ = 0 := by
      by_contra hne
      have hdeg : (zmodPolyOfCoeffs q d c₁ - zmodPolyOfCoeffs q d c₂).natDegree < d :=
        lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
          (max_lt (zmodPolyOfCoeffs_natDegree_lt q d hd1 c₁)
            (zmodPolyOfCoeffs_natDegree_lt q d hd1 c₂))
      let X : Finset (ZMod q) := b.image (fun e => ((matRow e).1 : ZMod q))
      have hrow_inj : Set.InjOn (fun e : Fin (q * q) => ((matRow e).1 : ZMod q)) (b : Set (Fin (q * q))) := by
        intro e₁ he₁ e₂ he₂ heq
        obtain ⟨x₁, _, hx₁⟩ := Finset.mem_image.mp (hb₁ he₁)
        obtain ⟨x₂, _, hx₂⟩ := Finset.mem_image.mp (hb₁ he₂)
        have h1 := congrArg matRow hx₁
        have h2 := congrArg matRow hx₂
        simp only [matRow_matIdx] at h1 h2
        have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
        have hval := congrArg ZMod.val heq
        simp only [ZMod.val_natCast] at hval
        rw [Nat.mod_eq_of_lt (matRow e₁).2, Nat.mod_eq_of_lt (matRow e₂).2] at hval
        have hrow_eq : x₁ = x₂ := by rw [h1, h2]; exact Fin.ext hval
        rw [← hx₁, ← hx₂, hrow_eq]
      have hX_card : X.card = d := by
        rw [Finset.card_image_of_injOn hrow_inj, hbc]
      have hX_sub : X ⊆ (zmodPolyOfCoeffs q d c₁ - zmodPolyOfCoeffs q d c₂).roots.toFinset := by
        intro z hz
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨x₁, _, hx₁⟩ := Finset.mem_image.mp (hb₁ he)
        obtain ⟨x₂, _, hx₂⟩ := Finset.mem_image.mp (hb₂ he)
        have hr1 := congrArg matRow hx₁
        have hr2 := congrArg matRow hx₂
        have hc1 := congrArg matCol hx₁
        have hc2 := congrArg matCol hx₂
        simp only [matRow_matIdx, matCol_matIdx] at hr1 hr2 hc1 hc2
        have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
        have hcol_eq :
            ((zmodPolyOfCoeffs q d c₁).eval (x₁.1 : ZMod q)).val =
              ((zmodPolyOfCoeffs q d c₂).eval (x₂.1 : ZMod q)).val := by
          have := congrArg Fin.val (hc1.trans hc2.symm)
          simpa using this
        have hz_eq := congrArg (fun k : Nat => (k : ZMod q)) hcol_eq
        simp only [ZMod.natCast_zmod_val] at hz_eq
        rw [hr1, hr2] at hz_eq
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, hz_eq, sub_self]
      have hroots := Polynomial.card_roots' (zmodPolyOfCoeffs q d c₁ - zmodPolyOfCoeffs q d c₂)
      have hle : X.card ≤ (zmodPolyOfCoeffs q d c₁ - zmodPolyOfCoeffs q d c₂).roots.card :=
        le_trans (Finset.card_le_card hX_sub) (Multiset.toFinset_card_le _)
      omega
    ext k
    have h1 := congrArg (fun p : Polynomial (ZMod q) => p.coeff k.1) (sub_eq_zero.mp hdiff)
    simpa [zmodPolyOfCoeffs_coeff] using h1
  have hcard_design : (polyGraphDesign q d).card = q ^ d := by
    unfold polyGraphDesign
    rw [Finset.card_image_of_injective _ (polyGraphBlock_injective q d hd1 hdq),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  exact ⟨⟨hcards, hhash⟩, hcard_design⟩

private noncomputable def sumSetProductsExpr {N : Nat} (𝒜 : Finset (Finset (Fin N))) : MonoExpr N :=
  bigSumNonempty (𝒜.toList.map fun A => bigProdNonempty (A.toList.map MonoExpr.var))

private theorem sumSetProductsExpr_gateCount {N m : Nat} (hm : 1 ≤ m)
    {𝒜 : Finset (Finset (Fin N))} (hne : 𝒜.Nonempty) (hcards : ∀ A ∈ 𝒜, A.card = m) :
    (sumSetProductsExpr 𝒜).gateCount ≤ 𝒜.card * m := by
  unfold sumSetProductsExpr
  have hne_list : 𝒜.toList ≠ [] := by
    obtain ⟨A, hA⟩ := hne
    exact List.ne_nil_of_mem (Finset.mem_toList.mpr hA)
  have hsum := bigSumNonempty_gateCount (𝒜.toList.map fun A => bigProdNonempty (A.toList.map MonoExpr.var))
    (by simp [hne_list])
  have hsum_terms :
      ((𝒜.toList.map fun A => bigProdNonempty (A.toList.map MonoExpr.var)).map MonoExpr.gateCount).sum ≤
        𝒜.card * (m - 1) := by
    have hmap : ∀ A ∈ 𝒜.toList,
        (bigProdNonempty (A.toList.map MonoExpr.var)).gateCount ≤ m - 1 := by
      intro A hA
      have hAc : A.card = m := hcards A (Finset.mem_toList.mp hA)
      have hAne : A.toList ≠ [] := by
        intro h0
        have hlen := congrArg List.length h0
        simp only [Finset.length_toList, hAc, List.length_nil] at hlen
        omega
      have hbp := bigProdNonempty_gateCount (A.toList.map MonoExpr.var) (by simp [hAne])
      have hzeros : ((A.toList.map MonoExpr.var).map MonoExpr.gateCount).sum = 0 := by
        rw [List.map_map]
        exact List.sum_eq_zero fun z hz => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; rfl
      simp only [List.length_map, Finset.length_toList, hAc, hzeros, Nat.zero_add] at hbp
      omega
    have haux : ∀ (xs : List (Finset (Fin N))),
        (∀ A ∈ xs, (bigProdNonempty (A.toList.map MonoExpr.var)).gateCount ≤ m - 1) →
        ((xs.map fun A => bigProdNonempty (A.toList.map MonoExpr.var)).map MonoExpr.gateCount).sum ≤
          xs.length * (m - 1) := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons A As ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have h1 := hxs A List.mem_cons_self
          have h2 := ih (fun B hB => hxs B (List.mem_cons_of_mem A hB))
          omega
    have hlen : 𝒜.toList.length = 𝒜.card := Finset.length_toList _
    rw [← hlen]
    exact haux 𝒜.toList hmap
  simp only [List.length_map, Finset.length_toList] at hsum
  have hmul_id : 𝒜.card * (m - 1) + 𝒜.card = 𝒜.card * m := by
    calc 𝒜.card * (m - 1) + 𝒜.card = 𝒜.card * (m - 1 + 1) := by ring
      _ = 𝒜.card * m := by congr 1; omega
  omega

/-- Counting upper bound `q^d ≤ C_{0/1}(polyOfFamily 𝒜_{q, d}) ≤ q^{d+1}` for the prime-field design. -/
theorem polyGraphDesign_counting_bounds (q d : Nat) [Fact (Nat.Prime q)]
    (hd1 : 1 ≤ d) (hd_hi : d ≤ (q + 2) / 3) :
    let 𝒜 := polyGraphDesign q d
    q ^ d ≤ countingComplexity (polyOfFamily 𝒜) ∧
      countingComplexity (polyOfFamily 𝒜) ≤ q ^ (d + 1) := by
  intro 𝒜
  have hq2 : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  have hdq : d ≤ q := by omega
  obtain ⟨hdes, hcard⟩ := polyGraphDesign_isPartialDesign q d hd1 hdq
  refine ⟨hcard ▸ jukna16_cor2_partial_design hq2 hd1 hd_hi hdes, ?_⟩
  classical
  have hne : 𝒜.Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Nat.pow_pos (by omega)
  let expr := sumSetProductsExpr 𝒜
  let C := expr.toCirc
  have hwf := (MonoExpr.toCirc_wf_size expr).1
  have hcomp : ComputesPoly C (polyOfFamily 𝒜) := by
    intro a
    rw [(MonoExpr.toCirc_spec expr).2.2]
    dsimp only [expr, sumSetProductsExpr]
    rw [bigSumNonempty_eval, List.map_map]
    have hmap_eq : (𝒜.toList.map ((MonoExpr.eval a) ∘ fun A =>
        bigProdNonempty (A.toList.map MonoExpr.var))).sum =
        ∑ A ∈ 𝒜, ∏ i ∈ A, a i := by
      have h1 : ∀ A ∈ 𝒜.toList,
          (bigProdNonempty (A.toList.map MonoExpr.var)).eval a = ∏ i ∈ A, a i := by
        intro A _
        rw [bigProdNonempty_eval, List.map_map]
        have hlist : ((A.toList.map ((MonoExpr.eval a) ∘ MonoExpr.var)).prod) =
            (A.toList.map a).prod := rfl
        rw [hlist]
        have hfin : (A.toList.map a).prod = (A.val.map a).prod := by
          rw [← Finset.coe_toList A, Multiset.map_coe, Multiset.prod_coe]
        exact hfin
      have hcongr : (𝒜.toList.map fun A =>
          (bigProdNonempty (A.toList.map MonoExpr.var)).eval a) =
          𝒜.toList.map (fun A => ∏ i ∈ A, a i) :=
        List.map_congr_left h1
      change (𝒜.toList.map fun A => (bigProdNonempty (A.toList.map MonoExpr.var)).eval a).sum = _
      rw [hcongr]
      have hfin : ∑ A ∈ 𝒜, (∏ i ∈ A, a i) = (𝒜.val.map fun A => ∏ i ∈ A, a i).sum := rfl
      rw [hfin, ← Finset.coe_toList 𝒜, Multiset.map_coe, Multiset.sum_coe]
    rw [hmap_eq]
    unfold polyOfFamily MonoFormalPoly.eval
    dsimp only
    rw [Finset.sum_image (fun A₁ _ A₂ _ h => setToMonomial_injective (q * q) h)]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hmem : setToMonomial A ∈ 𝒜.image setToMonomial := Finset.mem_image_of_mem _ hA
    rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hmem))]
    simp only [Nat.cast_id, one_mul]
    unfold Monomial.eval
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin (q * q))) (fun i => i ∈ A)]
    have hnot : (∏ i ∈ Finset.univ.filter (fun i : Fin (q * q) => i ∉ A),
        a i ^ (setToMonomial A).exp i) = 1 :=
      Finset.prod_eq_one fun i hi => by
        simp [(Finset.mem_filter.mp hi).2, setToMonomial_exp]
    have hin : (∏ i ∈ Finset.univ.filter (fun i : Fin (q * q) => i ∈ A),
        a i ^ (setToMonomial A).exp i) = ∏ i ∈ A, a i := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.prod_congr rfl fun i hi => by simp [hi, setToMonomial_exp]
    rw [hin, hnot, mul_one]
  have hle_size : C.size ≤ q ^ (d + 1) := by
    have heq := (MonoExpr.toCirc_wf_size expr).2
    have hgc := sumSetProductsExpr_gateCount (by omega : 1 ≤ q) hne hdes.1
    rw [hcard, ← Nat.pow_succ] at hgc
    exact le_trans (le_of_eq heq) hgc
  exact le_trans (countingComplexity_le_of_exists hwf hcomp.toCountsPoly) hle_size

/-- **Concrete `GF(5)` Witness for `[JUK16-E2]`:**
- For `q = 5, d = 2`: `polyGraphDesign 5 2` is a `partial 2-(25, 5, 1)` design (`|𝒜| = 25`,
  `hashDeg 2 𝒜 ≤ 1`), whereas `hashDeg 1 𝒜 ≥ 5 > 1` (five lines pass through `(0, 0)`), rejecting
  a `1-(25, 5, 1)` claim.
- For `q = 5, d = 3`: `d = 3` satisfies Jukna '16's printed `5 / 3 ≤ d ≤ 2 * 5 / 3`
  (`1 ≤ 3 ≤ 3`), yet `hashDeg 2 (polyGraphDesign 5 3) ≥ 5 > 1` (five quadratics `a * x * (x - 1)`
  contain `{(0, 0), (1, 0)}`), demonstrating that `d ≤ (m + 2) / 3` is required for `Cor 2`. -/
theorem gf5_partial_design_witnesses :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    IsPartialDesign 2 5 (polyGraphDesign 5 2) ∧
      (polyGraphDesign 5 2).card = 25 ∧
      5 ≤ hashDeg 1 (polyGraphDesign 5 2) ∧
      (5 / 3 ≤ 3 ∧ 3 ≤ (2 * 5) / 3) ∧
      5 ≤ hashDeg 2 (polyGraphDesign 5 3) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hdes2, hcard2⟩ := polyGraphDesign_isPartialDesign 5 2 (by decide) (by decide)
  refine ⟨hdes2, by simpa using hcard2, ?_, ⟨by decide, by decide⟩, ?_⟩
  · let pt0 : Fin (5 * 5) := matIdx ⟨0, by decide⟩ ⟨0, by decide⟩
    let b1 : Finset (Fin (5 * 5)) := {pt0}
    have hb1_card : b1.card = 1 := Finset.card_singleton pt0
    let lines : ZMod 5 → Finset (Fin (5 * 5)) := fun a =>
      polyGraphBlock 5 2 ![0, a]
    have hinj : Function.Injective lines := by
      intro a₁ a₂ h
      have hcinj := polyGraphBlock_injective 5 2 (by decide) (by decide) h
      exact congrFun hcinj ⟨1, by decide⟩
    have hmem_pt : ∀ a : ZMod 5, pt0 ∈ lines a := by
      intro a
      refine Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, ?_⟩
      simp only [zmodPolyOfCoeffs, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
      have h0 : ((⟨0, by decide⟩ : Fin 5).1 : ZMod 5) = 0 := rfl
      simp [h0, pt0]
    have hsub : (Finset.univ : Finset (ZMod 5)).image lines ⊆
        (polyGraphDesign 5 2).filter (fun A => b1 ⊆ A) := by
      intro A hA
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.singleton_subset_iff.mpr (hmem_pt a)⟩
    have h5 : 5 ≤ ((polyGraphDesign 5 2).filter (fun A => b1 ⊆ A)).card := by
      calc 5 = (Finset.univ : Finset (ZMod 5)).card := (ZMod.card 5).symm
        _ = ((Finset.univ : Finset (ZMod 5)).image lines).card :=
          (Finset.card_image_of_injective _ hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    exact le_trans h5 (card_filter_superset_le_hashDeg (le_of_eq hb1_card.symm))
  · let pt0 : Fin (5 * 5) := matIdx ⟨0, by decide⟩ ⟨0, by decide⟩
    let pt1 : Fin (5 * 5) := matIdx ⟨1, by decide⟩ ⟨0, by decide⟩
    have hne01 : pt0 ≠ pt1 := by
      intro h
      have hr := congrArg matRow h
      simp [pt0, pt1, matRow_matIdx] at hr
    let b2 : Finset (Fin (5 * 5)) := {pt0, pt1}
    have hb2_card : b2.card = 2 := Finset.card_pair hne01
    let quads : ZMod 5 → Finset (Fin (5 * 5)) := fun a =>
      polyGraphBlock 5 3 ![0, -a, a]
    have hinj : Function.Injective quads := by
      intro a₁ a₂ h
      have hcinj := polyGraphBlock_injective 5 3 (by decide) (by decide) h
      exact congrFun hcinj ⟨2, by decide⟩
    have hmem_pts : ∀ a : ZMod 5, b2 ⊆ quads a := by
      intro a p hp
      rcases Finset.mem_insert.mp hp with rfl | hp1
      · refine Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, ?_⟩
        simp only [zmodPolyOfCoeffs, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
        have h0 : ((⟨0, by decide⟩ : Fin 5).1 : ZMod 5) = 0 := rfl
        simp [h0, pt0]
      · rw [Finset.mem_singleton.mp hp1]
        refine Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, ?_⟩
        simp only [zmodPolyOfCoeffs, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
        have h1 : ((⟨1, by decide⟩ : Fin 5).1 : ZMod 5) = 1 := rfl
        have hzero : (0 : ZMod 5).val = 0 := rfl
        simp [h1, hzero, pt1]
    have hsub : (Finset.univ : Finset (ZMod 5)).image quads ⊆
        (polyGraphDesign 5 3).filter (fun A => b2 ⊆ A) := by
      intro A hA
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hmem_pts a⟩
    have h5 : 5 ≤ ((polyGraphDesign 5 3).filter (fun A => b2 ⊆ A)).card := by
      calc 5 = (Finset.univ : Finset (ZMod 5)).card := (ZMod.card 5).symm
        _ = ((Finset.univ : Finset (ZMod 5)).image quads).card :=
          (Finset.card_image_of_injective _ hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    exact le_trans h5 (card_filter_superset_le_hashDeg (le_of_eq hb2_card.symm))

/-! ## Section 4: `Theorem 2` (`Per*(x, y)` and Repaired `Isol'_n(x)` + `2 × 2` Rejection) -/

private def xIdx (m : Nat) (i j : Fin m) : Fin (m * m + m) :=
  ⟨(matIdx i j).1, by have := (matIdx i j).2; omega⟩

private def yIdx (m : Nat) (j : Fin m) : Fin (m * m + m) :=
  ⟨m * m + j.1, by omega⟩

/-- Expression for Jukna '16 `Per*(x, y) = ∏_{i < m} ∑_{j < m} x_{ij} y_j`. -/
def perStarExpr (m : Nat) : MonoExpr (m * m + m) :=
  bigProdNonempty ((List.finRange m).map fun i =>
    bigSumNonempty ((List.finRange m).map fun j =>
      .mul (.var (xIdx m i j)) (.var (yIdx m j))))

/-- Explicit `O(m^2)` circuit for `Per*(x, y)`. -/
def perStarCirc (m : Nat) : MonotoneAlgCirc (m * m + m) :=
  (perStarExpr m).toCirc

private theorem perStarCirc_size_le (m : Nat) (hm : 1 ≤ m) :
    (perStarCirc m).size ≤ 3 * m * m := by
  have hsz := (MonoExpr.toCirc_wf_size (perStarExpr m)).2
  have hne : (List.finRange m).map (fun i =>
      bigSumNonempty ((List.finRange m).map fun j =>
        MonoExpr.mul (.var (xIdx m i j)) (.var (yIdx m j)))) ≠ [] := by
    intro h0
    have hlen := congrArg List.length h0
    simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
    omega
  have hbp := bigProdNonempty_gateCount _ hne
  have hrow_le : ∀ i : Fin m,
      (bigSumNonempty ((List.finRange m).map fun j =>
        MonoExpr.mul (.var (xIdx m i j)) (.var (yIdx m j)))).gateCount ≤ 2 * m - 1 := by
    intro i
    have hr_ne : (List.finRange m).map (fun j =>
        MonoExpr.mul (.var (xIdx m i j)) (.var (yIdx m j))) ≠ [] := by
      intro h0
      have hlen := congrArg List.length h0
      simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
      omega
    have hbs := bigSumNonempty_gateCount _ hr_ne
    have hones : (((List.finRange m).map fun j =>
        MonoExpr.mul (.var (xIdx m i j)) (.var (yIdx m j))).map MonoExpr.gateCount).sum = m := by
      rw [List.map_map]
      have hall : ((List.finRange m).map (MonoExpr.gateCount ∘ fun j =>
          MonoExpr.mul (.var (xIdx m i j)) (.var (yIdx m j)))) = List.replicate m 1 := by
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          simp [MonoExpr.gateCount]
      rw [hall, List.sum_replicate, smul_eq_mul, mul_one]
    simp only [List.length_map, List.length_finRange, hones] at hbs
    omega
  have hsum_rows : (((List.finRange m).map fun i =>
      bigSumNonempty ((List.finRange m).map fun j =>
        MonoExpr.mul (.var (xIdx m i j)) (.var (yIdx m j)))).map MonoExpr.gateCount).sum ≤
      m * (2 * m - 1) := by
    have h1 : ∀ x ∈ (List.finRange m).map fun i =>
        bigSumNonempty ((List.finRange m).map fun j =>
          MonoExpr.mul (.var (xIdx m i j)) (.var (yIdx m j))),
        x.gateCount ≤ 2 * m - 1 := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact hrow_le i
    have hlen : ((List.finRange m).map fun i =>
        bigSumNonempty ((List.finRange m).map fun j =>
          MonoExpr.mul (.var (xIdx m i j)) (.var (yIdx m j)))).length = m := by simp
    have haux : ∀ xs : List (MonoExpr (m * m + m)), (∀ x ∈ xs, x.gateCount ≤ 2 * m - 1) →
        (xs.map MonoExpr.gateCount).sum ≤ xs.length * (2 * m - 1) := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [Nat.add_one_mul as.length (2 * m - 1)]
          have ha := hxs a List.mem_cons_self
          have has := ih (fun b hb => hxs b (List.mem_cons_of_mem a hb))
          omega
    exact le_trans (haux _ h1) (by rw [hlen])
  simp only [List.length_map, List.length_finRange] at hbp
  have hbound : m * (2 * m - 1) + (m - 1) ≤ 3 * m * m := by
    have h1 : m * (2 * m - 1) ≤ m * (2 * m) := Nat.mul_le_mul_left m (Nat.sub_le _ 1)
    have h2 : m - 1 ≤ m := Nat.sub_le m 1
    have h3 : m ≤ m * m := Nat.le_mul_of_pos_left m hm
    nlinarith
  have hgc_prod : (perStarExpr m).gateCount ≤ m * (2 * m - 1) + (m - 1) := by
    unfold perStarExpr; exact le_trans (le_of_eq hbp) (Nat.add_le_add_right hsum_rows _)
  exact le_trans (le_of_eq hsz) (le_trans hgc_prod hbound)

private def perStarChoiceMon (m : Nat) (f : Fin m → Fin m) : Monomial (m * m + m) :=
  ∑ i : Fin m, (Monomial.single (xIdx m i (f i)) + Monomial.single (yIdx m (f i)))

/-- Multilinear polynomial `f(x, y) = lin(Per*(x, y))`. -/
noncomputable def perStarLinPoly (m : Nat) : MonoFormalPoly (m * m + m) :=
  linPoly (perStarCirc m).formalPoly

private def finFunConsEquiv (n m : Nat) : (Fin m × (Fin n → Fin m)) ≃ (Fin (n + 1) → Fin m) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by rcases p with ⟨a, f⟩; simp
  right_inv f := by funext i; refine Fin.cases rfl (fun _ => rfl) i

private theorem prod_univ_sum_fun {n m : Nat} (A : Fin n → Fin m → Nat) :
    (∏ i : Fin n, ∑ j : Fin m, A i j) = ∑ f : Fin n → Fin m, ∏ i : Fin n, A i (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.prod_univ_succ, ih fun i => A i.succ, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type', Fintype.sum_equiv (finFunConsEquiv n m)]
      intro p
      rw [Fin.prod_univ_succ]
      simp [finFunConsEquiv]

private theorem perStarChoice_eval (m : Nat) (x : Fin (m * m + m) → Nat) :
    (perStarCirc m).formalPoly.eval x = ∑ f : Fin m → Fin m, (perStarChoiceMon m f).eval x := by
  have hev : evalMonotone (perStarCirc m) x = (perStarCirc m).formalPoly.eval x :=
    evalMonotone_eq_sum_support (perStarCirc m) x
  rw [← hev]
  unfold perStarCirc
  rw [(MonoExpr.toCirc_spec (perStarExpr m)).2.2]
  unfold perStarExpr
  rw [bigProdNonempty_eval, List.map_map, ← Fin.prod_univ_def]
  have hrow : ∀ i : Fin m,
      ((MonoExpr.eval x ∘ fun i' => bigSumNonempty ((List.finRange m).map fun j =>
        MonoExpr.mul (.var (xIdx m i' j)) (.var (yIdx m j)))) i) =
      ∑ j : Fin m, x (xIdx m i j) * x (yIdx m j) := by
    intro i
    dsimp only [Function.comp_apply]
    rw [bigSumNonempty_eval, List.map_map, ← Fin.sum_univ_def]
    rfl
  simp_rw [hrow, prod_univ_sum_fun]
  refine Finset.sum_congr rfl fun f _ => ?_
  dsimp only [perStarChoiceMon]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction with
  | empty => simp [Monomial.eval_zero]
  | insert i s his ih =>
      rw [Finset.prod_insert his, Finset.sum_insert his, Monomial.eval_add, Monomial.eval_add,
        Monomial.eval_single, Monomial.eval_single, ih]

private theorem perStarChoiceMon_support_card (m : Nat) (f : Fin m → Fin m) :
    (varSupport (perStarChoiceMon m f)).card = m + (Finset.univ.image f).card := by
  have hvs : varSupport (perStarChoiceMon m f) =
      (Finset.univ.image fun i : Fin m => xIdx m i (f i)) ∪
        (Finset.univ.image fun j : Fin m => yIdx m (f j)) := by
    ext z
    unfold perStarChoiceMon
    suffices h : ∀ s : Finset (Fin m),
        z ∈ varSupport (∑ i ∈ s, (Monomial.single (xIdx m i (f i)) + Monomial.single (yIdx m (f i)))) ↔
          z ∈ (s.image fun i => xIdx m i (f i)) ∪ (s.image fun j => yIdx m (f j)) from
      h Finset.univ
    intro s
    induction s using Finset.induction with
    | empty => simp [varSupport]
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha, varSupport_add, varSupport_single, ih,
          Finset.image_insert, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
  rw [hvs, Finset.card_union_of_disjoint]
  · congr 1
    · rw [Finset.card_image_of_injective _ fun i₁ i₂ h => by
        have hlt1 := (matIdx i₁ (f i₁)).2
        have hlt2 := (matIdx i₂ (f i₂)).2
        have hval := congrArg Fin.val h
        have hmat : matIdx i₁ (f i₁) = matIdx i₂ (f i₂) := Fin.ext hval
        have := congrArg matRow hmat
        simpa [matRow_matIdx] using this]
      exact Finset.card_fin m
    · rw [show (Finset.univ.image fun j : Fin m => yIdx m (f j)) =
          (Finset.univ.image f).image (yIdx m) by ext z; simp]
      exact Finset.card_image_of_injective _ fun j₁ j₂ h =>
        Fin.ext (by have := congrArg Fin.val h; simp only [yIdx] at this; omega)
  · rw [Finset.disjoint_left]
    intro z hzx hzy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzx
    obtain ⟨j, _, hy⟩ := Finset.mem_image.mp hzy
    have hlt := (matIdx i (f i)).2
    have hval := congrArg Fin.val hy
    simp [xIdx, yIdx] at hval
    omega

private def plugTailOnes {N K : Nat} (C : MonotoneAlgCirc (N + K)) : MonotoneAlgCirc N where
  gates := C.gates.map fun
    | .add l r => .add (mapTailOneWire l) (mapTailOneWire r)
    | .mul l r => .mul (mapTailOneWire l) (mapTailOneWire r)
  output := mapTailOneWire C.output
where
  mapTailOneWire : MonoAlgWire (N + K) → MonoAlgWire N
    | .const c => .const c
    | .var i => if h : i.1 < N then .var ⟨i.1, h⟩ else .const 1
    | .gate idx => .gate idx

private theorem plugTailOnes_spec {N K : Nat} (C : MonotoneAlgCirc (N + K)) (hWF : C.WellFormed) :
    (plugTailOnes C).WellFormed ∧ (plugTailOnes C).size = C.size ∧
      ∀ {S : Type*} [Semiring S] (x : Fin N → S),
        evalMonotone (plugTailOnes C) x =
          evalMonotone C (Fin.append x (fun _ : Fin K => (1 : S))) := by
  have hmap_valid : ∀ (b : Nat) (w : MonoAlgWire (N + K)),
      w.valid b = true → (plugTailOnes.mapTailOneWire w).valid b = true := by
    intro b w hw
    cases w with
    | const _ => rfl
    | var i =>
        dsimp only [plugTailOnes.mapTailOneWire]
        split_ifs <;> rfl
    | gate idx => exact hw
  have hwf' : (plugTailOnes C).WellFormed := by
    refine ⟨?_, fun i hi => ?_⟩
    · simpa [plugTailOnes] using hmap_valid C.gates.length C.output hWF.1
    · simp only [plugTailOnes, List.length_map] at hi ⊢
      rw [List.getElem_map]
      have hgv := hWF.2 i hi
      cases hg : C.gates[i] with
      | add l r =>
          rw [hg] at hgv
          simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
          exact (Bool.and_eq_true _ _).mpr ⟨hmap_valid i l hgv.1, hmap_valid i r hgv.2⟩
      | mul l r =>
          rw [hg] at hgv
          simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
          exact (Bool.and_eq_true _ _).mpr ⟨hmap_valid i l hgv.1, hmap_valid i r hgv.2⟩
  refine ⟨hwf', by simp [plugTailOnes, MonotoneAlgCirc.size], fun {S} _ x => ?_⟩
  let x' : Fin (N + K) → S := Fin.append x (fun _ => 1)
  have hwire_val : ∀ (vals : List S) (w : MonoAlgWire (N + K)),
      (plugTailOnes.mapTailOneWire w).eval x vals = w.eval x' vals := by
    intro vals w
    cases w with
    | const c => rfl
    | gate idx => rfl
    | var i =>
        dsimp only [plugTailOnes.mapTailOneWire]
        split_ifs with hlt
        · have hi_eq : Fin.castAdd K ⟨i.1, hlt⟩ = i := Fin.ext rfl
          have h1 := Fin.append_left x (fun _ : Fin K => (1 : S)) ⟨i.1, hlt⟩
          rw [hi_eq] at h1
          simpa [MonoAlgWire.eval, x'] using h1.symm
        · have hge : N ≤ i.1 := Nat.le_of_not_lt hlt
          have := Fin.append_right x (fun _ : Fin K => (1 : S)) ⟨i.1 - N, by omega⟩
          have hi_eq : Fin.natAdd N ⟨i.1 - N, by omega⟩ = i := Fin.ext (by simp; omega)
          rw [hi_eq] at this
          simpa [MonoAlgWire.eval, x'] using this.symm
  have hgates : ∀ (gs : List (MonoAlgGate (N + K))) (acc : List S),
      evalMonoAlgGates x (gs.map fun
        | .add l r => .add (plugTailOnes.mapTailOneWire l) (plugTailOnes.mapTailOneWire r)
        | .mul l r => .mul (plugTailOnes.mapTailOneWire l) (plugTailOnes.mapTailOneWire r)) acc =
      evalMonoAlgGates x' gs acc := by
    intro gs
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
        intro acc
        have hg : (match g with
          | .add l r => MonoAlgGate.add (plugTailOnes.mapTailOneWire l) (plugTailOnes.mapTailOneWire r)
          | .mul l r => MonoAlgGate.mul (plugTailOnes.mapTailOneWire l) (plugTailOnes.mapTailOneWire r)).eval x acc =
            g.eval x' acc := by
          cases g <;> simp [MonoAlgGate.eval, hwire_val]
        change evalMonoAlgGates x (_ :: _) acc = evalMonoAlgGates x' (g :: gs) acc
        simp only [evalMonoAlgGates, List.foldl_cons, hg]
        exact ih _
  unfold evalMonotone plugTailOnes
  dsimp only
  rw [hgates, hwire_val]

/-- **Theorem 2 Part A (`Per*(x, y)`, `jukna16_theorem2_perStar`, Jukna16):**
For `m ≥ 2` and `f = lin(Per*(x, y))` over `m^2 + m` variables,
`C_{0/1}(f) ≤ 3 * m^2`, whereas the higher envelope `f_{he}` requires
`2 ^ ((m + 2) / 3) ≤ C_{0/1}(f_{he}) ≤ C(f_{he}) ≤ C(f)`. -/
theorem jukna16_theorem2_perStar {m : Nat} (hm : 2 ≤ m) :
    let f := perStarLinPoly m
    countingComplexity f ≤ 3 * m * m ∧
      2 ^ ((m + 2) / 3) ≤ countingComplexity (higherEnvelope f) ∧
      countingComplexity (higherEnvelope f) ≤ computingComplexity (higherEnvelope f) ∧
      computingComplexity (higherEnvelope f) ≤ computingComplexity f := by
  intro f
  have hwfC := (MonoExpr.toCirc_wf_size (perStarExpr m)).1
  have hC_val : (perStarCirc m).formalPoly.Valid := fun z => mem_monomialSupport_iff_coeff_pos _ z
  have hf_val : f.Valid := linPoly_valid hC_val
  have hcntC : CountsPoly (perStarCirc m) f := by
    intro a
    have he : evalMonotone (perStarCirc m) (boolToNatVec a) =
        (perStarCirc m).formalPoly.eval (boolToNatVec a) :=
      evalMonotone_eq_sum_support (perStarCirc m) (boolToNatVec a)
    dsimp only [f, perStarLinPoly]
    rw [he, ← linPoly_eval_bool (perStarCirc m).formalPoly a]
  have hlb_upper : countingComplexity f ≤ 3 * m * m :=
    le_trans (countingComplexity_le_of_exists hwfC hcntC) (perStarCirc_size_le m (by omega))
  -- Identify `supp` of `(perStarCirc m).formalPoly` via `perStarChoice_eval`.
  let P_choice : MonoFormalPoly (m * m + m) :=
    ⟨Finset.univ.image (perStarChoiceMon m),
      fun k => ∑ fn : Fin m → Fin m, if perStarChoiceMon m fn = k then 1 else 0⟩
  have hPc_val : P_choice.Valid := by
    intro k
    dsimp only [P_choice]
    rw [Finset.mem_image]
    constructor
    · rintro ⟨fn, _, rfl⟩
      exact Nat.lt_of_lt_of_le (by simp)
        (Finset.single_le_sum (f := fun g : Fin m → Fin m =>
          if perStarChoiceMon m g = perStarChoiceMon m fn then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ fn))
    · intro hpos
      by_contra hno
      have h0 : (∑ fn : Fin m → Fin m, if perStarChoiceMon m fn = k then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun fn _ => ite_eq_right_iff.mpr fun heq => False.elim (hno ⟨fn, Finset.mem_univ _, heq⟩)
      omega
  have hPc_eval : ∀ x : Fin (m * m + m) → Nat, P_choice.eval x = (perStarCirc m).formalPoly.eval x := by
    intro x
    rw [perStarChoice_eval]
    unfold MonoFormalPoly.eval P_choice
    dsimp only
    calc
      ∑ k ∈ Finset.univ.image (perStarChoiceMon m),
          (∑ fn : Fin m → Fin m, if perStarChoiceMon m fn = k then 1 else 0) * k.eval x
        = ∑ k ∈ Finset.univ.image (perStarChoiceMon m),
            ∑ fn : Fin m → Fin m, if perStarChoiceMon m fn = k then (perStarChoiceMon m fn).eval x else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun fn _ => ?_
          split_ifs with heq
          · simp [heq]
          · simp
      _ = ∑ fn : Fin m → Fin m, ∑ k ∈ Finset.univ.image (perStarChoiceMon m),
            if perStarChoiceMon m fn = k then (perStarChoiceMon m fn).eval x else 0 := Finset.sum_comm
      _ = ∑ fn : Fin m → Fin m, (perStarChoiceMon m fn).eval x := by
          refine Finset.sum_congr rfl fun fn _ => ?_
          rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun hn =>
            False.elim (hn (Finset.mem_image_of_mem _ (Finset.mem_univ fn)))]
  have heq_iso := formalPoly_ext_of_eval_nat hC_val hPc_val (fun x => (hPc_eval x).symm)
  have heq_supp := heq_iso.2
  -- Check `polySup f` degrees and `(higherEnvelope f)`.
  have hlin_deg : ∀ k ∈ f.supp, k.degree ≤ 2 * m ∧
      (k.degree = 2 * m ↔ ∃ σ : Equiv.Perm (Fin m),
        k = setToMonomial (varSupport (perStarChoiceMon m σ))) := by
    intro k hk
    unfold f perStarLinPoly linPoly at hk
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨m₀, hm₀, rfl⟩ := mem_polySup.mp hu
    rw [heq_supp] at hm₀
    obtain ⟨fn, _, rfl⟩ := Finset.mem_image.mp hm₀
    rw [degree_setToMonomial, perStarChoiceMon_support_card]
    have himg_le : (Finset.univ.image fn).card ≤ m :=
      le_trans Finset.card_image_le (by simp)
    constructor
    · omega
    · constructor
      · intro hdeg
        have himg_eq : (Finset.univ.image fn).card = m := by omega
        have hinj : Function.Injective fn := by
          have hcard_f : (Finset.univ : Finset (Fin m)).card = m := Finset.card_fin m
          have hinjOn := Finset.card_image_iff.mp (himg_eq.trans hcard_f.symm)
          intro x y hxy
          exact hinjOn (Finset.mem_coe.mpr (Finset.mem_univ x))
            (Finset.mem_coe.mpr (Finset.mem_univ y)) hxy
        let σ : Equiv.Perm (Fin m) := Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hinj)
        have hfn_eq : fn = σ := rfl
        exact ⟨σ, by rw [hfn_eq]⟩
      · rintro ⟨σ, hkeq⟩
        have hcard_σ : (Finset.univ.image (fun i : Fin m => σ i)).card = m := by
          rw [Finset.card_image_of_injective _ σ.injective, Finset.card_fin]
        have heq_deg := congrArg Monomial.degree hkeq
        simp only [degree_setToMonomial, perStarChoiceMon_support_card, hcard_σ] at heq_deg
        omega
  have hmem_he : ∀ k : Monomial (m * m + m),
      k ∈ (higherEnvelope f).supp ↔ ∃ σ : Equiv.Perm (Fin m),
        k = setToMonomial (varSupport (perStarChoiceMon m σ)) := by
    intro k
    unfold higherEnvelope degEnvelope
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hk, hmax⟩
      let σ₀ : Equiv.Perm (Fin m) := Equiv.refl (Fin m)
      have hσ₀_in : setToMonomial (varSupport (perStarChoiceMon m σ₀)) ∈ f.supp := by
        unfold f perStarLinPoly linPoly
        refine Finset.mem_image.mpr ⟨_, mem_polySup.mpr ⟨_, ?_, rfl⟩, rfl⟩
        rw [heq_supp]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ (σ₀ : Fin m → Fin m))
      have h2m_le : 2 * m ≤ k.degree := by
        have h1 : (setToMonomial (varSupport (perStarChoiceMon m σ₀))).degree ≤ k.degree := by
          simpa [degCmp] using hmax _ hσ₀_in
        have h2 : (setToMonomial (varSupport (perStarChoiceMon m σ₀))).degree = 2 * m := by
          rw [degree_setToMonomial, perStarChoiceMon_support_card,
            Finset.card_image_of_injective _ σ₀.injective, Finset.card_fin]
          omega
        omega
      have hle_2m := (hlin_deg k hk).1
      exact (hlin_deg k hk).2.mp (by omega)
    · rintro ⟨σ, rfl⟩
      have hin : setToMonomial (varSupport (perStarChoiceMon m σ)) ∈ f.supp := by
        unfold f perStarLinPoly linPoly
        refine Finset.mem_image.mpr ⟨_, mem_polySup.mpr ⟨_, ?_, rfl⟩, rfl⟩
        rw [heq_supp]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ (σ : Fin m → Fin m))
      have hdeg_eq : (setToMonomial (varSupport (perStarChoiceMon m σ))).degree = 2 * m :=
        (hlin_deg _ hin).2.mpr ⟨σ, rfl⟩
      exact ⟨hin, fun k' hk' => by
        simpa [degCmp] using le_trans (hlin_deg k' hk').1 hdeg_eq.symm.le⟩
  have hchoice_inj : Function.Injective (fun fn : Fin m → Fin m =>
      setToMonomial (varSupport (perStarChoiceMon m fn))) := by
    intro fn₁ fn₂ heq
    have hvs : varSupport (perStarChoiceMon m fn₁) = varSupport (perStarChoiceMon m fn₂) := by
      have := congrArg varSupport heq
      simpa using this
    ext i
    have hmem1 : xIdx m i (fn₁ i) ∈ varSupport (perStarChoiceMon m fn₁) := by
      rw [mem_varSupport]
      unfold perStarChoiceMon
      have hle : (Monomial.single (xIdx m i (fn₁ i)) + Monomial.single (yIdx m (fn₁ i))).exp
          (xIdx m i (fn₁ i)) ≤
          (∑ i' : Fin m, (Monomial.single (xIdx m i' (fn₁ i')) +
            Monomial.single (yIdx m (fn₁ i')))).exp (xIdx m i (fn₁ i)) := by
        clear * -
        have hsum_exp : ∀ (s : Finset (Fin m)) (g : Fin m → Monomial (m * m + m)) (z : Fin (m * m + m)),
            (∑ a ∈ s, g a).exp z = ∑ a ∈ s, (g a).exp z := by
          intro s g z
          induction s using Finset.induction with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        rw [hsum_exp]
        exact Finset.single_le_sum (f := fun a =>
          (Monomial.single (xIdx m a (fn₁ a)) + Monomial.single (yIdx m (fn₁ a))).exp
            (xIdx m i (fn₁ i))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hne_y : xIdx m i (fn₁ i) ≠ yIdx m (fn₁ i) := by
        intro h
        have hlt := (matIdx i (fn₁ i)).2
        have hval := congrArg Fin.val h
        simp [xIdx, yIdx] at hval
        omega
      simp only [Monomial.add_exp, Monomial.single_exp, ↓reduceIte, hne_y] at hle
      omega
    rw [hvs, mem_varSupport] at hmem1
    have hsum_exp : ∀ (s : Finset (Fin m)) (g : Fin m → Monomial (m * m + m)) (z : Fin (m * m + m)),
        (∑ a ∈ s, g a).exp z = ∑ a ∈ s, (g a).exp z := by
      intro s g z
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    unfold perStarChoiceMon at hmem1
    rw [hsum_exp] at hmem1
    have hex : ∃ i' : Fin m,
        0 < (Monomial.single (xIdx m i' (fn₂ i')) + Monomial.single (yIdx m (fn₂ i'))).exp
          (xIdx m i (fn₁ i)) := by
      by_contra hno
      push Not at hno
      have h0 : (∑ a : Fin m, (Monomial.single (xIdx m a (fn₂ a)) +
          Monomial.single (yIdx m (fn₂ a))).exp (xIdx m i (fn₁ i))) = 0 :=
        Finset.sum_eq_zero fun a _ => Nat.eq_zero_of_le_zero (hno a)
      omega
    obtain ⟨i', hi'⟩ := hex
    simp only [Monomial.add_exp, Monomial.single_exp] at hi'
    have hne_y : xIdx m i (fn₁ i) ≠ yIdx m (fn₂ i') := by
      intro h
      have hlt := (matIdx i (fn₁ i)).2
      have hval := congrArg Fin.val h
      simp [xIdx, yIdx] at hval
      omega
    rw [ite_eq_right_iff.mpr (fun h => False.elim (hne_y h)), add_zero] at hi'
    split_ifs at hi' with heq_x
    · have hval := congrArg Fin.val heq_x
      have hmat : matIdx i (fn₁ i) = matIdx i' (fn₂ i') := Fin.ext hval
      have hr := congrArg matRow hmat
      have hc := congrArg matCol hmat
      simp only [matRow_matIdx, matCol_matIdx] at hr hc
      subst hr
      exact congrArg Fin.val hc
    · omega
  have hhe_coeff_one : ∀ σ : Equiv.Perm (Fin m),
      (higherEnvelope f).coeff (setToMonomial (varSupport (perStarChoiceMon m σ))) = 1 := by
    intro σ
    have hmax : ∀ k ∈ f.supp, k.degree ≤
        (setToMonomial (varSupport (perStarChoiceMon m σ))).degree := by
      intro k hk
      have h1 := (hlin_deg k hk).1
      have hin : setToMonomial (varSupport (perStarChoiceMon m σ)) ∈ f.supp := by
        unfold f perStarLinPoly linPoly
        refine Finset.mem_image.mpr ⟨_, mem_polySup.mpr ⟨_, ?_, rfl⟩, rfl⟩
        rw [heq_supp]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ (σ : Fin m → Fin m))
      have h2 := (hlin_deg _ hin).2.mpr ⟨σ, rfl⟩
      omega
    rw [higherEnvelope_coeff_of_max hmax]
    unfold f perStarLinPoly linPoly
    dsimp only
    rw [heq_supp]
    have hcirc_c : ∀ m' ∈ P_choice.supp,
        (if setToMonomial (varSupport m') = setToMonomial (varSupport (perStarChoiceMon m σ))
          then (perStarCirc m).formalPoly.coeff m' else 0) =
        if setToMonomial (varSupport m') = setToMonomial (varSupport (perStarChoiceMon m σ))
          then P_choice.coeff m' else 0 := fun m' _ => by rw [heq_iso.1 m']
    have hPc_c : ∀ m' ∈ P_choice.supp,
        (if setToMonomial (varSupport m') = setToMonomial (varSupport (perStarChoiceMon m σ))
          then P_choice.coeff m' else 0) =
        if m' = perStarChoiceMon m σ then 1 else 0 := by
      intro m' hm'
      obtain ⟨fn, _, rfl⟩ := Finset.mem_image.mp hm'
      by_cases hfn : fn = σ
      · subst hfn
        simp only [↓reduceIte]
        have hc1 : P_choice.coeff (perStarChoiceMon m σ) = 1 := by
          dsimp only [P_choice]
          rw [Finset.sum_eq_single (σ : Fin m → Fin m)]
          · simp
          · intro g _ hne
            exact ite_eq_right_iff.mpr fun hg =>
              False.elim (hne (hchoice_inj (congrArg (fun q => setToMonomial (varSupport q)) hg)))
          · intro hno; exact False.elim (hno (Finset.mem_univ _))
        exact hc1
      · have hne_sm : setToMonomial (varSupport (perStarChoiceMon m fn)) ≠
            setToMonomial (varSupport (perStarChoiceMon m σ)) := fun h => hfn (hchoice_inj h)
        have hne_m : perStarChoiceMon m fn ≠ perStarChoiceMon m σ :=
          fun h => hfn (hchoice_inj (congrArg (fun q => setToMonomial (varSupport q)) h))
        simp [hne_sm, hne_m]
    rw [Finset.sum_congr rfl hcirc_c, Finset.sum_congr rfl hPc_c]
    have hmem_σ : perStarChoiceMon m σ ∈ P_choice.supp :=
      Finset.mem_image_of_mem _ (Finset.mem_univ (σ : Fin m → Fin m))
    simp [hmem_σ]
  obtain ⟨C_he, hwf_he, hcnt_he, hsz_he⟩ := exists_optimal_counting_circ (higherEnvelope f)
  let C_perm := plugTailOnes C_he
  have hplug := plugTailOnes_spec C_he hwf_he
  have hcnt_perm : CountsPoly C_perm (permSubsetPoly m Finset.univ) := by
    intro a
    rw [hplug.2.2 (boolToNatVec a)]
    have happend : Fin.append (boolToNatVec a) (fun _ : Fin m => (1 : Nat)) =
        boolToNatVec (Fin.append a (fun _ : Fin m => true)) := by
      funext idx
      by_cases hlt : idx.1 < m * m
      · have h1 := Fin.append_left (boolToNatVec a) (fun _ : Fin m => (1 : Nat)) ⟨idx.1, hlt⟩
        have h2 := Fin.append_left a (fun _ : Fin m => true) ⟨idx.1, hlt⟩
        have hi : Fin.castAdd m ⟨idx.1, hlt⟩ = idx := Fin.ext rfl
        rw [hi] at h1 h2
        change (Fin.append (boolToNatVec a) (fun _ => 1)) idx =
          if (Fin.append a (fun _ => true)) idx = true then 1 else 0
        rw [h1, h2]
        rfl
      · have hge : m * m ≤ idx.1 := Nat.le_of_not_lt hlt
        have h1 := Fin.append_right (boolToNatVec a) (fun _ : Fin m => (1 : Nat))
          ⟨idx.1 - m * m, by omega⟩
        have h2 := Fin.append_right a (fun _ : Fin m => true) ⟨idx.1 - m * m, by omega⟩
        have hi : Fin.natAdd (m * m) ⟨idx.1 - m * m, by omega⟩ = idx :=
          Fin.ext (by simp; omega)
        rw [hi] at h1 h2
        change (Fin.append (boolToNatVec a) (fun _ => 1)) idx =
          if (Fin.append a (fun _ => true)) idx = true then 1 else 0
        rw [h1, h2]
        rfl
    rw [happend, hcnt_he (Fin.append a (fun _ => true))]
    unfold MonoFormalPoly.eval
    have hsupp_he : (higherEnvelope f).supp =
        (Finset.univ : Finset (Equiv.Perm (Fin m))).image
          (fun σ : Equiv.Perm (Fin m) => setToMonomial (varSupport (perStarChoiceMon m σ))) := by
      ext k
      rw [hmem_he k]
      simp [Finset.mem_image, eq_comm]
    rw [hsupp_he]
    have hσ_inj : Function.Injective (fun σ : Equiv.Perm (Fin m) =>
        setToMonomial (varSupport (perStarChoiceMon m σ))) :=
      fun σ₁ σ₂ h => by ext i; exact congrArg Fin.val (congrFun (hchoice_inj h) i)
    rw [Finset.sum_image (fun _ _ _ _ h => hσ_inj h)]
    unfold permSubsetPoly
    dsimp only
    rw [Finset.sum_image (fun _ _ _ _ h => permMonomial_injective m h)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hm_in : permMonomial σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).image permMonomial :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [hhe_coeff_one σ, ite_eq_left_iff.mpr (fun h => False.elim (h hm_in)), Nat.cast_one,
      one_mul, one_mul]
    rw [monomial_eval_boolToNatVec, monomial_eval_boolToNatVec, varSupport_setToMonomial,
      varSupport_permMonomial]
    have hiff : (∀ z ∈ varSupport (perStarChoiceMon m σ),
        (Fin.append a (fun _ : Fin m => true)) z = true) ↔
        (∀ e ∈ permSet m σ, a e = true) := by
      have hvs : varSupport (perStarChoiceMon m σ) =
          (Finset.univ.image fun i : Fin m => xIdx m i (σ i)) ∪
            (Finset.univ.image fun j : Fin m => yIdx m (σ j)) := by
        ext z
        unfold perStarChoiceMon
        suffices h : ∀ s : Finset (Fin m),
            z ∈ varSupport (∑ i ∈ s,
              (Monomial.single (xIdx m i (σ i)) + Monomial.single (yIdx m (σ i)))) ↔
              z ∈ (s.image fun i => xIdx m i (σ i)) ∪ (s.image fun j => yIdx m (σ j)) from
          h Finset.univ
        intro s
        induction s using Finset.induction with
        | empty => simp [varSupport]
        | insert a₀ s ha₀ ih =>
            rw [Finset.sum_insert ha₀, varSupport_add, varSupport_add, varSupport_single,
              varSupport_single, Finset.image_insert, Finset.image_insert]
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, ih]
            tauto
      rw [hvs]
      constructor
      · intro hall e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        have hz := hall (xIdx m i (σ i))
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        have hax : (Fin.append a (fun _ : Fin m => true)) (xIdx m i (σ i)) =
            a (matIdx i (σ i)) := by
          have h1 := Fin.append_left a (fun _ : Fin m => true) (matIdx i (σ i))
          have hi : Fin.castAdd m (matIdx i (σ i)) = xIdx m i (σ i) := Fin.ext rfl
          rw [hi] at h1
          exact h1
        rw [hax] at hz
        exact hz
      · intro hall z hz
        rcases Finset.mem_union.mp hz with hzx | hzy
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzx
          have hax : (Fin.append a (fun _ : Fin m => true)) (xIdx m i (σ i)) =
              a (matIdx i (σ i)) := by
            have h1 := Fin.append_left a (fun _ : Fin m => true) (matIdx i (σ i))
            have hi : Fin.castAdd m (matIdx i (σ i)) = xIdx m i (σ i) := Fin.ext rfl
            rw [hi] at h1
            exact h1
          rw [hax]
          exact hall (matIdx i (σ i)) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzy
          have h1 := Fin.append_right a (fun _ : Fin m => true) (σ j)
          have hi : Fin.natAdd (m * m) (σ j) = yIdx m (σ j) := Fin.ext rfl
          rw [hi] at h1
          exact h1
    by_cases hcond : ∀ e ∈ permSet m σ, a e = true
    · rw [ite_eq_left_iff.mpr (fun h => False.elim (h (hiff.mpr hcond))),
        ite_eq_left_iff.mpr (fun h => False.elim (h hcond))]
    · rw [ite_eq_right_iff.mpr (fun h => False.elim (hcond (hiff.mp h))),
        ite_eq_right_iff.mpr (fun h => False.elim (hcond h))]
  have hcnt_le : countingComplexity (permSubsetPoly m Finset.univ) ≤
      countingComplexity (higherEnvelope f) := by
    calc countingComplexity (permSubsetPoly m Finset.univ)
        ≤ C_perm.size := countingComplexity_le_of_exists hplug.1 hcnt_perm
      _ = C_he.size := hplug.2.1
      _ = countingComplexity (higherEnvelope f) := hsz_he
  obtain ⟨_, _, _, h2pow, hchoose⟩ := jukna16_cor1_per_exp_lb hm
  have hexp : 2 ^ ((m + 2) / 3) ≤ countingComplexity (permSubsetPoly m Finset.univ) :=
    le_trans h2pow hchoose
  refine ⟨hlb_upper, le_trans hexp hcnt_le,
    countingComplexity_le_computingComplexity (higherEnvelope f),
    computingComplexity_higherEnvelope_le hf_val⟩

/-- Isolated bipartite edge expression `Isol'_m(x) = (∏_i ∑_k x_{ik}) · (∏_j ∑_l x_{lj})`. -/
def isolPrimeExpr (m : Nat) : MonoExpr (m * m) :=
  .mul
    (bigProdNonempty ((List.finRange m).map fun i =>
      bigSumNonempty ((List.finRange m).map fun k => .var (matIdx i k))))
    (bigProdNonempty ((List.finRange m).map fun j =>
      bigSumNonempty ((List.finRange m).map fun l => .var (matIdx l j))))

/-- Factorized `O(m^2)` isolation circuit `[JUK16-E1]`. -/
def isolPrimeCirc (m : Nat) : MonotoneAlgCirc (m * m) :=
  (isolPrimeExpr m).toCirc

private theorem isolPrimeCirc_size_le (m : Nat) (hm : 1 ≤ m) :
    (isolPrimeCirc m).size ≤ 2 * m * m := by
  have hsz := (MonoExpr.toCirc_wf_size (isolPrimeExpr m)).2
  have hsum_var_gc : ∀ (g : Fin m → Fin (m * m)),
      (bigSumNonempty ((List.finRange m).map fun k => MonoExpr.var (g k))).gateCount ≤ m - 1 := by
    intro g
    have hne : (List.finRange m).map (fun k => MonoExpr.var (g k)) ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp only [List.length_map, List.length_finRange, List.length_nil] at this
      omega
    have hbs := bigSumNonempty_gateCount _ hne
    have hzero : (((List.finRange m).map fun k => MonoExpr.var (g k)).map MonoExpr.gateCount).sum = 0 := by
      rw [List.map_map]
      have hall : ((List.finRange m).map (MonoExpr.gateCount ∘ fun k => MonoExpr.var (g k))) =
          List.replicate m 0 := by
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2; simp [MonoExpr.gateCount]
      rw [hall, List.sum_replicate, smul_eq_mul, mul_zero]
    simp only [List.length_map, List.length_finRange, hzero] at hbs
    omega
  have hprod_le : ∀ (row : Fin m → MonoExpr (m * m)),
      (∀ i, (row i).gateCount ≤ m - 1) →
      (bigProdNonempty ((List.finRange m).map row)).gateCount ≤ m * (m - 1) + (m - 1) := by
    intro row hrow
    have hne : (List.finRange m).map row ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp only [List.length_map, List.length_finRange, List.length_nil] at this
      omega
    have hbp := bigProdNonempty_gateCount _ hne
    have hsum : (((List.finRange m).map row).map MonoExpr.gateCount).sum ≤ m * (m - 1) := by
      have haux : ∀ xs : List (MonoExpr (m * m)), (∀ x ∈ xs, x.gateCount ≤ m - 1) →
          (xs.map MonoExpr.gateCount).sum ≤ xs.length * (m - 1) := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have ha := hxs a List.mem_cons_self
            have has := ih (fun b hb => hxs b (List.mem_cons_of_mem a hb))
            omega
      have h1 : ∀ x ∈ (List.finRange m).map row, x.gateCount ≤ m - 1 := by
        intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hrow i
      simpa using haux _ h1
    simp only [List.length_map, List.length_finRange] at hbp
    omega
  have hL := hprod_le (fun i => bigSumNonempty ((List.finRange m).map fun k => .var (matIdx i k)))
    (fun i => hsum_var_gc (fun k => matIdx i k))
  have hR := hprod_le (fun j => bigSumNonempty ((List.finRange m).map fun l => .var (matIdx l j)))
    (fun j => hsum_var_gc (fun l => matIdx l j))
  have hgc : (isolPrimeExpr m).gateCount ≤ 1 + (m * (m - 1) + (m - 1)) + (m * (m - 1) + (m - 1)) := by
    unfold isolPrimeExpr MonoExpr.gateCount
    omega
  have hm_ge : 1 + (m * (m - 1) + (m - 1)) + (m * (m - 1) + (m - 1)) ≤ 2 * m * m := by
    have h1 : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le _ 1)
    have h2 : m - 1 ≤ m := Nat.sub_le m 1
    have h3 : 2 * m - 1 + 1 = 2 * m := by omega
    have h4 : 1 + (m * (m - 1) + (m - 1)) + (m * (m - 1) + (m - 1)) =
        2 * (m * (m - 1)) + 2 * (m - 1) + 1 := by ring
    have h5 : m * (m - 1) + m = m * m := by
      calc m * (m - 1) + m = m * (m - 1 + 1) := by ring
        _ = m * m := by congr 1; omega
    nlinarith
  have hgc_top : (isolPrimeExpr m).gateCount ≤
      1 + (m * (m - 1) + (m - 1)) + (m * (m - 1) + (m - 1)) := by
    unfold isolPrimeExpr MonoExpr.gateCount
    omega
  exact le_trans (le_of_eq hsz) (le_trans hgc_top hm_ge)

private def isolChoiceMon (m : Nat) (f g : Fin m → Fin m) : Monomial (m * m) :=
  (∑ i : Fin m, Monomial.single (matIdx i (f i))) +
    (∑ j : Fin m, Monomial.single (matIdx (g j) j))

/-- Multilinear polynomial `g(x) = lin(Isol'_m(x))`. -/
noncomputable def isolPrimeLinPoly (m : Nat) : MonoFormalPoly (m * m) :=
  linPoly (isolPrimeCirc m).formalPoly

private theorem isolPrimeChoice_eval (m : Nat) (x : Fin (m * m) → Nat) :
    (isolPrimeCirc m).formalPoly.eval x =
      ∑ p : (Fin m → Fin m) × (Fin m → Fin m), (isolChoiceMon m p.1 p.2).eval x := by
  have hev : evalMonotone (isolPrimeCirc m) x = (isolPrimeCirc m).formalPoly.eval x :=
    evalMonotone_eq_sum_support (isolPrimeCirc m) x
  rw [← hev]
  unfold isolPrimeCirc
  rw [(MonoExpr.toCirc_spec (isolPrimeExpr m)).2.2]
  unfold isolPrimeExpr MonoExpr.eval
  rw [bigProdNonempty_eval, bigProdNonempty_eval, List.map_map, List.map_map,
    ← Fin.prod_univ_def, ← Fin.prod_univ_def]
  have hrow : ∀ i : Fin m,
      ((MonoExpr.eval x ∘ fun i' =>
        bigSumNonempty ((List.finRange m).map fun k => .var (matIdx i' k))) i) =
      ∑ k : Fin m, x (matIdx i k) := by
    intro i; dsimp only [Function.comp_apply]
    rw [bigSumNonempty_eval, List.map_map, ← Fin.sum_univ_def]; rfl
  have hcol : ∀ j : Fin m,
      ((MonoExpr.eval x ∘ fun j' =>
        bigSumNonempty ((List.finRange m).map fun l => .var (matIdx l j'))) j) =
      ∑ l : Fin m, x (matIdx l j) := by
    intro j; dsimp only [Function.comp_apply]
    rw [bigSumNonempty_eval, List.map_map, ← Fin.sum_univ_def]; rfl
  simp_rw [hrow, hcol, prod_univ_sum_fun]
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  dsimp only [isolChoiceMon]
  rw [Monomial.eval_add]
  congr 1
  · induction (Finset.univ : Finset (Fin m)) using Finset.induction with
    | empty => simp [Monomial.eval_zero]
    | insert i s his ih =>
        rw [Finset.prod_insert his, Finset.sum_insert his, Monomial.eval_add, Monomial.eval_single, ih]
  · induction (Finset.univ : Finset (Fin m)) using Finset.induction with
    | empty => simp [Monomial.eval_zero]
    | insert j s hjs ih =>
        rw [Finset.prod_insert hjs, Finset.sum_insert hjs, Monomial.eval_add, Monomial.eval_single, ih]

private theorem isolChoiceMon_support (m : Nat) (f g : Fin m → Fin m) :
    varSupport (isolChoiceMon m f g) =
      (Finset.univ.image fun i : Fin m => matIdx i (f i)) ∪
        (Finset.univ.image fun j : Fin m => matIdx (g j) j) := by
  ext e
  unfold isolChoiceMon
  rw [varSupport_add]
  suffices h : (e ∈ varSupport (∑ i : Fin m, Monomial.single (matIdx i (f i))) ↔
      e ∈ Finset.univ.image fun i : Fin m => matIdx i (f i)) ∧
      (e ∈ varSupport (∑ j : Fin m, Monomial.single (matIdx (g j) j)) ↔
      e ∈ Finset.univ.image fun j : Fin m => matIdx (g j) j) by
    simp only [Finset.mem_union, h.1, h.2]
  constructor
  · suffices hs : ∀ s : Finset (Fin m),
        e ∈ varSupport (∑ i ∈ s, Monomial.single (matIdx i (f i))) ↔
          e ∈ s.image fun i => matIdx i (f i) from hs Finset.univ
    intro s
    induction s using Finset.induction with
    | empty => simp [varSupport]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, varSupport_add, varSupport_single, Finset.image_insert]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, ih]
        try tauto
  · suffices hs : ∀ s : Finset (Fin m),
        e ∈ varSupport (∑ j ∈ s, Monomial.single (matIdx (g j) j)) ↔
          e ∈ s.image fun j => matIdx (g j) j from hs Finset.univ
    intro s
    induction s using Finset.induction with
    | empty => simp [varSupport]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, varSupport_add, varSupport_single, Finset.image_insert]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, ih]
        try tauto

private theorem isolChoiceMon_support_card_ge (m : Nat) (f g : Fin m → Fin m) :
    m ≤ (varSupport (isolChoiceMon m f g)).card := by
  rw [isolChoiceMon_support]
  have hsub : Finset.univ.image (fun i : Fin m => matIdx i (f i)) ⊆
      (Finset.univ.image fun i : Fin m => matIdx i (f i)) ∪
        (Finset.univ.image fun j : Fin m => matIdx (g j) j) := Finset.subset_union_left
  calc m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
    _ = (Finset.univ.image (fun i : Fin m => matIdx i (f i))).card := by
        rw [Finset.card_image_of_injective _ fun i₁ i₂ h => by
          have := congrArg matRow h; simpa [matRow_matIdx] using this]
    _ ≤ _ := Finset.card_le_card hsub

private theorem isolChoiceMon_support_card_eq_iff (m : Nat) (f g : Fin m → Fin m) :
    (varSupport (isolChoiceMon m f g)).card = m ↔
      ∃ σ : Equiv.Perm (Fin m), f = σ ∧ g = σ.symm := by
  constructor
  · intro hcard
    rw [isolChoiceMon_support] at hcard
    have hR_card : (Finset.univ.image (fun i : Fin m => matIdx i (f i))).card = m := by
      rw [Finset.card_image_of_injective _ fun i₁ i₂ h => by
        have := congrArg matRow h; simpa [matRow_matIdx] using this]
      exact Finset.card_fin m
    have heq_set : Finset.univ.image (fun i : Fin m => matIdx i (f i)) =
        (Finset.univ.image fun i : Fin m => matIdx i (f i)) ∪
          (Finset.univ.image fun j : Fin m => matIdx (g j) j) :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    have hfg : ∀ j : Fin m, f (g j) = j := by
      intro j
      have hmem : matIdx (g j) j ∈ Finset.univ.image (fun i : Fin m => matIdx i (f i)) := by
        rw [heq_set]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      have hr := congrArg matRow hi
      have hc := congrArg matCol hi
      simp only [matRow_matIdx, matCol_matIdx] at hr hc
      rw [← hr]
      exact hc
    have hsurj : Function.Surjective f := fun j => ⟨g j, hfg j⟩
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj)
    refine ⟨σ, rfl, ?_⟩
    funext j
    exact σ.injective (by
      have hj : (σ : Fin m → Fin m) (g j) = f (g j) := rfl
      rw [hj, hfg j, σ.apply_symm_apply])
  · rintro ⟨σ, rfl, rfl⟩
    rw [isolChoiceMon_support]
    have hsub : (Finset.univ.image fun j : Fin m => matIdx (σ.symm j) j) ⊆
        (Finset.univ.image fun i : Fin m => matIdx i (σ i)) := by
      intro e he
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_image.mpr ⟨σ.symm j, Finset.mem_univ _, by rw [σ.apply_symm_apply]⟩
    rw [Finset.union_eq_left.mpr hsub, Finset.card_image_of_injective _ fun i₁ i₂ h => by
      have := congrArg matRow h; simpa [matRow_matIdx] using this]
    exact Finset.card_fin m

private noncomputable def isolChoicePoly (m : Nat) : MonoFormalPoly (m * m) where
  supp := Finset.univ.image
    (fun p : (Fin m → Fin m) × (Fin m → Fin m) => isolChoiceMon m p.1 p.2)
  coeff k := ∑ p : (Fin m → Fin m) × (Fin m → Fin m),
    if isolChoiceMon m p.1 p.2 = k then 1 else 0

private theorem isolPrime_formalPoly_eq (m : Nat) :
    SamePoly (isolPrimeCirc m).formalPoly (isolChoicePoly m) := by
  have hPi_val : (isolChoicePoly m).Valid := by
    intro k
    dsimp only [isolChoicePoly]
    rw [Finset.mem_image]
    constructor
    · rintro ⟨p, _, rfl⟩
      exact Nat.lt_of_lt_of_le (by simp)
        (Finset.single_le_sum (f := fun q : (Fin m → Fin m) × (Fin m → Fin m) =>
          if isolChoiceMon m q.1 q.2 = isolChoiceMon m p.1 p.2 then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ p))
    · intro hpos
      by_contra hno
      have h0 : (∑ p : (Fin m → Fin m) × (Fin m → Fin m),
          if isolChoiceMon m p.1 p.2 = k then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun p _ =>
          ite_eq_right_iff.mpr fun heq => False.elim (hno ⟨p, Finset.mem_univ _, heq⟩)
      omega
  have hC_val : (isolPrimeCirc m).formalPoly.Valid :=
    fun z => mem_monomialSupport_iff_coeff_pos _ z
  have hPi_eval : ∀ x : Fin (m * m) → Nat,
      (isolChoicePoly m).eval x = (isolPrimeCirc m).formalPoly.eval x := by
    intro x
    rw [isolPrimeChoice_eval]
    unfold MonoFormalPoly.eval isolChoicePoly
    dsimp only
    calc
      ∑ k ∈ Finset.univ.image (fun p : (Fin m → Fin m) × (Fin m → Fin m) =>
          isolChoiceMon m p.1 p.2),
          (∑ p : (Fin m → Fin m) × (Fin m → Fin m),
            if isolChoiceMon m p.1 p.2 = k then 1 else 0) * k.eval x
        = ∑ k ∈ Finset.univ.image (fun p : (Fin m → Fin m) × (Fin m → Fin m) =>
            isolChoiceMon m p.1 p.2),
            ∑ p : (Fin m → Fin m) × (Fin m → Fin m),
              if isolChoiceMon m p.1 p.2 = k then (isolChoiceMon m p.1 p.2).eval x else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs with heq
          · simp [heq]
          · simp
      _ = ∑ p : (Fin m → Fin m) × (Fin m → Fin m),
            ∑ k ∈ Finset.univ.image (fun q : (Fin m → Fin m) × (Fin m → Fin m) =>
              isolChoiceMon m q.1 q.2),
              if isolChoiceMon m p.1 p.2 = k then (isolChoiceMon m p.1 p.2).eval x else 0 :=
          Finset.sum_comm
      _ = ∑ p : (Fin m → Fin m) × (Fin m → Fin m), (isolChoiceMon m p.1 p.2).eval x := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun hn =>
            False.elim (hn (Finset.mem_image_of_mem _ (Finset.mem_univ p)))]
  exact formalPoly_ext_of_eval_nat hC_val hPi_val (fun x => (hPi_eval x).symm)

private theorem isolChoiceMon_perm_support (m : Nat) (σ : Equiv.Perm (Fin m)) :
    varSupport (isolChoiceMon m σ σ.symm) = permSet m σ := by
  rw [isolChoiceMon_support]
  have hsub : (Finset.univ.image fun j : Fin m => matIdx (σ.symm j) j) ⊆ permSet m σ := by
    intro e he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨σ.symm j, Finset.mem_univ _, by rw [σ.apply_symm_apply]⟩
  exact Finset.union_eq_left.mpr hsub

private theorem setToMonomial_permSet (m : Nat) (σ : Equiv.Perm (Fin m)) :
    setToMonomial (permSet m σ) = permMonomial σ := by
  rw [← varSupport_permMonomial m σ]
  ext e
  simp only [setToMonomial_exp, varSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases he : 0 < (permMonomial σ).exp e
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h he))]
    have hle : (permMonomial σ).exp e ≤ 1 := by
      rw [← matIdx_matRow_matCol e, permMonomial_exp_matIdx]
      split_ifs <;> omega
    omega
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (he h))]; omega

private theorem isolPrimeLinPoly_lowerEnvelope_eq (m : Nat) :
    SamePoly (lowerEnvelope (isolPrimeLinPoly m)) (permSubsetPoly m Finset.univ) := by
  have heq_iso := isolPrime_formalPoly_eq m
  have hC_val : (isolPrimeCirc m).formalPoly.Valid :=
    fun z => mem_monomialSupport_iff_coeff_pos _ z
  let g := isolPrimeLinPoly m
  have hmem_choice : ∀ fn₁ fn₂ : Fin m → Fin m,
      isolChoiceMon m fn₁ fn₂ ∈ (isolChoicePoly m).supp := fun fn₁ fn₂ =>
    Finset.mem_image_of_mem (fun p : (Fin m → Fin m) × (Fin m → Fin m) =>
      isolChoiceMon m p.1 p.2) (Finset.mem_univ (fn₁, fn₂))
  have hg_deg : ∀ k ∈ g.supp, m ≤ k.degree ∧
      (k.degree = m ↔ ∃ σ : Equiv.Perm (Fin m), k = permMonomial σ) := by
    intro k hk
    unfold g isolPrimeLinPoly linPoly at hk
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨m₀, hm₀, rfl⟩ := mem_polySup.mp hu
    rw [heq_iso.2] at hm₀
    obtain ⟨⟨fn₁, fn₂⟩, _, rfl⟩ := Finset.mem_image.mp hm₀
    rw [degree_setToMonomial]
    refine ⟨isolChoiceMon_support_card_ge m fn₁ fn₂, ?_⟩
    constructor
    · intro hcard
      obtain ⟨σ, rfl, rfl⟩ := (isolChoiceMon_support_card_eq_iff m fn₁ fn₂).mp hcard
      exact ⟨σ, by rw [isolChoiceMon_perm_support, setToMonomial_permSet]⟩
    · rintro ⟨σ, hkeq⟩
      have heq_deg := congrArg Monomial.degree hkeq
      rw [degree_setToMonomial, permMonomial_degree] at heq_deg
      exact heq_deg
  have hle_supp : ∀ k : Monomial (m * m),
      k ∈ (lowerEnvelope g).supp ↔ k ∈ (permSubsetPoly m Finset.univ).supp := by
    intro k
    unfold lowerEnvelope degEnvelope permSubsetPoly
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hk, hmin⟩
      have hσ₀_in : permMonomial (Equiv.refl (Fin m)) ∈ g.supp := by
        unfold g isolPrimeLinPoly linPoly
        refine Finset.mem_image.mpr ⟨permSet m (Equiv.refl (Fin m)),
          mem_polySup.mpr ⟨isolChoiceMon m (Equiv.refl (Fin m)) (Equiv.refl (Fin m)),
            heq_iso.2 ▸ hmem_choice (Equiv.refl (Fin m)) (Equiv.refl (Fin m)),
            isolChoiceMon_perm_support m (Equiv.refl (Fin m))⟩,
          setToMonomial_permSet m (Equiv.refl (Fin m))⟩
      have hk_le : k.degree ≤ m := by
        have h1 : k.degree ≤ (permMonomial (Equiv.refl (Fin m))).degree := by
          simpa [degCmp] using hmin _ hσ₀_in
        rwa [permMonomial_degree] at h1
      have hge := (hg_deg k hk).1
      obtain ⟨σ, rfl⟩ := (hg_deg k hk).2.mp (by omega)
      exact Finset.mem_image_of_mem _ (Finset.mem_univ σ)
    · intro hk
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hk
      have hin : permMonomial σ ∈ g.supp := by
        unfold g isolPrimeLinPoly linPoly
        refine Finset.mem_image.mpr ⟨permSet m σ,
          mem_polySup.mpr ⟨isolChoiceMon m σ σ.symm,
            heq_iso.2 ▸ hmem_choice σ σ.symm, isolChoiceMon_perm_support m σ⟩,
          setToMonomial_permSet m σ⟩
      exact ⟨hin, fun k' hk' => by simpa [degCmp, permMonomial_degree] using (hg_deg k' hk').1⟩
  refine ⟨fun k => ?_, by ext k; exact hle_supp k⟩
  by_cases hk_in : k ∈ (permSubsetPoly m Finset.univ).supp
  · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hk_in
    have hperm_in : permMonomial σ ∈ (permSubsetPoly m Finset.univ).supp :=
      Finset.mem_image_of_mem _ (Finset.mem_univ σ)
    have hperm_le : permMonomial σ ∈ (lowerEnvelope g).supp := (hle_supp _).mpr hperm_in
    have hc_perm : (permSubsetPoly m Finset.univ).coeff (permMonomial σ) = 1 := by
      dsimp only [permSubsetPoly]
      exact ite_eq_left_iff.mpr fun hn => False.elim (hn hperm_in)
    have hmin : ∀ k' ∈ g.supp, (permMonomial σ).degree ≤ k'.degree := by
      unfold lowerEnvelope degEnvelope at hperm_le
      intro k' hk'
      simpa [degCmp] using (Finset.mem_filter.mp hperm_le).2 k' hk'
    rw [hc_perm, lowerEnvelope_coeff_of_min hmin]
    unfold g isolPrimeLinPoly linPoly
    dsimp only
    rw [heq_iso.2]
    have hterm : ∀ m₀ ∈ (isolChoicePoly m).supp,
        (if setToMonomial (varSupport m₀) = permMonomial σ
          then (isolChoicePoly m).coeff m₀ else 0) =
        if m₀ = isolChoiceMon m σ σ.symm then 1 else 0 := by
      intro m₀ hm₀
      obtain ⟨⟨f₁, f₂⟩, _, rfl⟩ := Finset.mem_image.mp hm₀
      by_cases heq_sm : setToMonomial (varSupport (isolChoiceMon m f₁ f₂)) = permMonomial σ
      · have hcard : (varSupport (isolChoiceMon m f₁ f₂)).card = m := by
          have := congrArg Monomial.degree heq_sm
          rw [degree_setToMonomial, permMonomial_degree] at this
          exact this
        obtain ⟨σ', rfl, rfl⟩ := (isolChoiceMon_support_card_eq_iff m f₁ f₂).mp hcard
        have hperm_eq : permSet m σ' = permSet m σ := by
          have h1 := congrArg varSupport heq_sm
          rwa [varSupport_setToMonomial, isolChoiceMon_perm_support,
            varSupport_permMonomial] at h1
        have hσ_eq : σ' = σ := permSet_injective m hperm_eq
        subst hσ_eq
        have hc1 : (isolChoicePoly m).coeff (isolChoiceMon m σ' σ'.symm) = 1 := by
          dsimp only [isolChoicePoly]
          rw [Finset.sum_eq_single ((σ' : Fin m → Fin m), (σ'.symm : Fin m → Fin m))]
          · simp
          · rintro ⟨a₁, a₂⟩ _ hne
            refine ite_eq_right_iff.mpr fun hmon => False.elim (hne ?_)
            have hvs := congrArg varSupport hmon
            rw [isolChoiceMon_perm_support] at hvs
            have hcard' : (varSupport (isolChoiceMon m a₁ a₂)).card = m := by
              rw [hvs, card_permSet]
            obtain ⟨τ, rfl, rfl⟩ := (isolChoiceMon_support_card_eq_iff m a₁ a₂).mp hcard'
            have hτ_eq : τ = σ' := permSet_injective m (by
              rwa [isolChoiceMon_perm_support] at hvs)
            subst hτ_eq; rfl
          · intro hno; exact False.elim (hno (Finset.mem_univ _))
        simp [heq_sm, hc1]
      · have hne_m : isolChoiceMon m f₁ f₂ ≠ isolChoiceMon m σ σ.symm := by
          intro hmon
          apply heq_sm
          rw [hmon, isolChoiceMon_perm_support, setToMonomial_permSet]
        simp [heq_sm, hne_m]
    have hcirc_c : ∀ m' ∈ (isolChoicePoly m).supp,
        (if setToMonomial (varSupport m') = permMonomial σ
          then (isolPrimeCirc m).formalPoly.coeff m' else 0) =
        if setToMonomial (varSupport m') = permMonomial σ
          then (isolChoicePoly m).coeff m' else 0 := fun m' _ => by rw [heq_iso.1 m']
    rw [Finset.sum_congr rfl hcirc_c, Finset.sum_congr rfl hterm]
    have hmem_m : isolChoiceMon m σ σ.symm ∈ (isolChoicePoly m).supp :=
      hmem_choice σ σ.symm
    simp [hmem_m]
  · have hnot_le : k ∉ (lowerEnvelope g).supp := fun h => hk_in ((hle_supp k).mp h)
    have hg_le_val := lowerEnvelope_valid (linPoly_valid hC_val)
    have hp_val := permSubsetPoly_valid m Finset.univ
    have hzero1 : (lowerEnvelope g).coeff k = 0 :=
      Nat.eq_zero_of_not_pos (mt (hg_le_val k).mpr hnot_le)
    have hzero2 : (permSubsetPoly m Finset.univ).coeff k = 0 :=
      Nat.eq_zero_of_not_pos (mt (hp_val k).mpr hk_in)
    rw [hzero1, hzero2]

private theorem computingComplexity_samePoly {N : Nat} {P Q : MonoFormalPoly N}
    (h : SamePoly P Q) :
    computingComplexity P = computingComplexity Q := by
  have heqv : ∀ C : MonotoneAlgCirc N, ComputesPoly C P ↔ ComputesPoly C Q := by
    intro C
    constructor
    · intro hC a; rw [hC a, samePoly_eval_nat h a]
    · intro hC a; rw [hC a, samePoly_eval_nat (samePoly_symm h) a]
  unfold computingComplexity
  congr 1
  funext s
  exact propext (exists_congr fun C => ⟨fun ⟨hwf, hc, hsz⟩ => ⟨hwf, (heqv C).mp hc, hsz⟩,
    fun ⟨hwf, hc, hsz⟩ => ⟨hwf, (heqv C).mpr hc, hsz⟩⟩)

/-- **Theorem 2 Part B (`Isol'_n`, `jukna16_theorem2_isolPrime`, `[JUK16-E1]`):**
For `m ≥ 2` and `g = lin(Isol'_m)` over `m^2` variables, `C_{0/1}(g) ≤ 2 * m^2`,
`g_{le} = Per_m`, and `2 ^ ((m + 2) / 3) ≤ C_{0/1}(Per_m) ≤ C(Per_m) ≤ C(g)`. -/
theorem jukna16_theorem2_isolPrime {m : Nat} (hm : 2 ≤ m) :
    let g := isolPrimeLinPoly m
    countingComplexity g ≤ 2 * m * m ∧
      SamePoly (lowerEnvelope g) (permSubsetPoly m Finset.univ) ∧
      2 ^ ((m + 2) / 3) ≤ countingComplexity (permSubsetPoly m Finset.univ) ∧
      countingComplexity (permSubsetPoly m Finset.univ) ≤
        computingComplexity (permSubsetPoly m Finset.univ) ∧
      computingComplexity (permSubsetPoly m Finset.univ) ≤ computingComplexity g := by
  intro g
  have hwf := (MonoExpr.toCirc_wf_size (isolPrimeExpr m)).1
  have hC_val : (isolPrimeCirc m).formalPoly.Valid :=
    fun z => mem_monomialSupport_iff_coeff_pos _ z
  have hg_val : g.Valid := linPoly_valid hC_val
  have hcnt : CountsPoly (isolPrimeCirc m) g := by
    intro a
    have he : evalMonotone (isolPrimeCirc m) (boolToNatVec a) =
        (isolPrimeCirc m).formalPoly.eval (boolToNatVec a) :=
      evalMonotone_eq_sum_support (isolPrimeCirc m) (boolToNatVec a)
    dsimp only [g, isolPrimeLinPoly]
    rw [he, ← linPoly_eval_bool (isolPrimeCirc m).formalPoly a]
  have hcnt_upper : countingComplexity g ≤ 2 * m * m :=
    le_trans (countingComplexity_le_of_exists hwf hcnt) (isolPrimeCirc_size_le m (by omega))
  have hsame := isolPrimeLinPoly_lowerEnvelope_eq m
  have hcomp_eq : computingComplexity (permSubsetPoly m Finset.univ) =
      computingComplexity (lowerEnvelope g) :=
    computingComplexity_samePoly (samePoly_symm hsame)
  obtain ⟨_, _, _, h2pow, hchoose⟩ := jukna16_cor1_per_exp_lb hm
  refine ⟨hcnt_upper, hsame, le_trans h2pow hchoose,
    countingComplexity_le_computingComplexity (permSubsetPoly m Finset.univ), ?_⟩
  rw [hcomp_eq]
  exact computingComplexity_lowerEnvelope_le hg_val

/-- Boolean `{∨, ∧}` evaluation of a `MonoExpr` (`+` as `||`, `*` as `&&`, `0 < c`). -/
def evalBoolMono {N : Nat} (e : MonoExpr N) (a : Fin N → Bool) : Bool :=
  match e with
  | .const c => decide (0 < c)
  | .var i => a i
  | .add l r => evalBoolMono l a || evalBoolMono r a
  | .mul l r => evalBoolMono l a && evalBoolMono r a

private theorem isol2_grid_concrete (b0 b1 b2 b3 : Bool) :
    evalMonotone (isolPrimeCirc 2) (boolToNatVec ![b0, b1, b2, b3]) =
      ((if b0 then 1 else 0) + (if b1 then 1 else 0)) *
        ((if b2 then 1 else 0) + (if b3 then 1 else 0)) *
      (((if b0 then 1 else 0) + (if b2 then 1 else 0)) *
        ((if b1 then 1 else 0) + (if b3 then 1 else 0))) := by
  unfold isolPrimeCirc
  rw [(MonoExpr.toCirc_spec (isolPrimeExpr 2)).2.2]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- **Exhaustive `2 × 2` Grid Witness (`isol2_2x2_grid_exact`):**
Across all `16` `{0, 1}` matrices `a : Fin 4 → Bool`, `isolPrimeCirc 2` agrees with
`isolPrimeLinPoly 2` and evaluates to `(x₀₀+x₀₁)(x₁₀+x₁₁)(x₀₀+x₁₀)(x₀₁+x₁₁)`. -/
theorem isol2_2x2_grid_exact (a : Fin 4 → Bool) :
    evalMonotone (isolPrimeCirc 2) (boolToNatVec a) =
      (isolPrimeLinPoly 2).eval (boolToNatVec a) ∧
    evalMonotone (isolPrimeCirc 2) (boolToNatVec a) =
      ((if a 0 then 1 else 0) + (if a 1 then 1 else 0)) *
        ((if a 2 then 1 else 0) + (if a 3 then 1 else 0)) *
      (((if a 0 then 1 else 0) + (if a 2 then 1 else 0)) *
        ((if a 1 then 1 else 0) + (if a 3 then 1 else 0))) := by
  have ha : a = ![a 0, a 1, a 2, a 3] := by
    ext i; fin_cases i <;> rfl
  refine ⟨?_, ?_⟩
  · have he : evalMonotone (isolPrimeCirc 2) (boolToNatVec a) =
        (isolPrimeCirc 2).formalPoly.eval (boolToNatVec a) :=
      evalMonotone_eq_sum_support (isolPrimeCirc 2) (boolToNatVec a)
    dsimp only [isolPrimeLinPoly]
    rw [he, ← linPoly_eval_bool (isolPrimeCirc 2).formalPoly a]
  · rw [ha]
    exact isol2_grid_concrete (a 0) (a 1) (a 2) (a 3)

private theorem isol2_choiceMon_support (f₁ f₂ : Fin 2 → Fin 2) :
    varSupport (isolChoiceMon 2 f₁ f₂) =
      {matIdx (0 : Fin 2) (f₁ 0), matIdx (1 : Fin 2) (f₁ 1),
        matIdx (f₂ 0) (0 : Fin 2), matIdx (f₂ 1) (1 : Fin 2)} := by
  rw [isolChoiceMon_support]
  ext e
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_two]
  constructor
  · rintro ((h | h) | (h | h))
    · left; exact h.symm
    · right; left; exact h.symm
    · right; right; left; exact h.symm
    · right; right; right; exact h.symm
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private theorem polyOfFamily_eval_a0_of_spec (F : Finset (Finset (Fin 4)))
    (hF : ∀ u : Finset (Fin 4), u ∈ F ↔ ∃ f₁ f₂ : Fin 2 → Fin 2,
      u = {matIdx (0 : Fin 2) (f₁ 0), matIdx (1 : Fin 2) (f₁ 1),
        matIdx (f₂ 0) (0 : Fin 2), matIdx (f₂ 1) (1 : Fin 2)}) :
    (polyOfFamily F).eval (boolToNatVec ![false, true, true, true]) = 2 := by
  let a₀ : Fin 4 → Bool := ![false, true, true, true]
  unfold polyOfFamily MonoFormalPoly.eval
  dsimp only [polyOfFamily]
  rw [Finset.sum_image (fun u₁ _ u₂ _ h => setToMonomial_injective 4 h)]
  have hsum : (∑ u ∈ F,
      (if setToMonomial u ∈ F.image setToMonomial then 1 else 0) *
        (setToMonomial u).eval (boolToNatVec a₀)) =
      (F.filter fun u => ∀ i ∈ u, a₀ i = true).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu_in : setToMonomial u ∈ F.image setToMonomial := Finset.mem_image_of_mem _ hu
    rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hu_in)), one_mul,
      monomial_eval_boolToNatVec, varSupport_setToMonomial]
  simp only [Nat.cast_id]
  rw [hsum]
  let u₁₂ : Finset (Fin 4) := {⟨1, by decide⟩, ⟨2, by decide⟩}
  let u₁₂₃ : Finset (Fin 4) := {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩}
  have h2cases : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  have hflt : F.filter (fun u => ∀ i ∈ u, a₀ i = true) = ({u₁₂, u₁₂₃} : Finset (Finset (Fin 4))) := by
    ext u
    rw [Finset.mem_filter, hF u]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨f₁, f₂, rfl⟩, hall⟩
      have h0_f : a₀ ⟨0, by decide⟩ = false := rfl
      have hf1_0 : f₁ 0 = 1 := by
        rcases h2cases (f₁ 0) with h0 | h1
        · have hmem : (0 : Fin 4) ∈ ({matIdx (0 : Fin 2) (f₁ 0), matIdx (1 : Fin 2) (f₁ 1),
              matIdx (f₂ 0) (0 : Fin 2), matIdx (f₂ 1) (1 : Fin 2)} : Finset (Fin 4)) := by
            simp [h0, matIdx]
          have ht := hall 0 hmem
          rw [show (0 : Fin 4) = ⟨0, by decide⟩ from rfl, h0_f] at ht
          cases ht
        · exact h1
      have hf2_0 : f₂ 0 = 1 := by
        rcases h2cases (f₂ 0) with h0 | h1
        · have hmem : (0 : Fin 4) ∈ ({matIdx (0 : Fin 2) (f₁ 0), matIdx (1 : Fin 2) (f₁ 1),
              matIdx (f₂ 0) (0 : Fin 2), matIdx (f₂ 1) (1 : Fin 2)} : Finset (Fin 4)) := by
            simp [h0, matIdx]
          have ht := hall 0 hmem
          rw [show (0 : Fin 4) = ⟨0, by decide⟩ from rfl, h0_f] at ht
          cases ht
        · exact h1
      rcases h2cases (f₁ 1) with h1 | h1 <;> rcases h2cases (f₂ 1) with h2 | h2 <;>
        simp only [hf1_0, hf2_0, h1, h2]
      · left; decide
      · right; decide
      · right; decide
      · right; decide
    · rintro (rfl | rfl)
      · exact ⟨⟨![1, 0], ![1, 0], by decide⟩, by decide⟩
      · exact ⟨⟨![1, 1], ![1, 1], by decide⟩, by decide⟩
  rw [hflt]
  decide

/-- **Boolean-Flattening Rejection (`isol2_boolean_flattening_rejected`):**
On `a₀ = ![false, true, true, true]`, `Isol'_2(a₀) = 4`, whereas the Boolean-flattened
support polynomial `polyOfFamily (polySup (isolPrimeLinPoly 2))` evaluates to `2 ≠ 4`
and `{∨, ∧}` Boolean evaluation gives `1 ≠ 4`. -/
theorem isol2_boolean_flattening_rejected :
    let a₀ : Fin 4 → Bool := ![false, true, true, true]
    evalMonotone (isolPrimeCirc 2) (boolToNatVec a₀) = 4 ∧
      (isolPrimeLinPoly 2).eval (boolToNatVec a₀) = 4 ∧
      (polyOfFamily (polySup (isolPrimeLinPoly 2))).eval (boolToNatVec a₀) = 2 ∧
      (if evalBoolMono (isolPrimeExpr 2) a₀ then 1 else 0) = 1 := by
  intro a₀
  have h1 : evalMonotone (isolPrimeCirc 2) (boolToNatVec a₀) = 4 := by
    have h := (isol2_2x2_grid_exact a₀).2
    simpa [a₀] using h
  have h2 : (isolPrimeLinPoly 2).eval (boolToNatVec a₀) = 4 := by
    rw [← (isol2_2x2_grid_exact a₀).1, h1]
  have h4 : (if evalBoolMono (isolPrimeExpr 2) a₀ then 1 else 0) = 1 := by decide
  have h3 : (polyOfFamily (polySup (isolPrimeLinPoly 2))).eval (boolToNatVec a₀) = 2 := by
    have heq_iso := isolPrime_formalPoly_eq 2
    refine polyOfFamily_eval_a0_of_spec (polySup (isolPrimeLinPoly 2)) fun u => ?_
    rw [isolPrimeLinPoly, polySup_linPoly (isolPrimeCirc 2).formalPoly, mem_polySup]
    simp only [heq_iso.2, isolChoicePoly, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨m₀, ⟨⟨f₁, f₂⟩, rfl⟩, rfl⟩
      exact ⟨f₁, f₂, isol2_choiceMon_support f₁ f₂⟩
    · rintro ⟨f₁, f₂, rfl⟩
      exact ⟨isolChoiceMon 2 f₁ f₂, ⟨(f₁, f₂), rfl⟩, isol2_choiceMon_support f₁ f₂⟩
  exact ⟨h1, h2, h3, h4⟩

end PNP.Jukna16IsolPerLowerBoundTheorem



