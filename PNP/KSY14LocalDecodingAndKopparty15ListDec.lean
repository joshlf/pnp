/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MultivariateMultiplicityCodeCore
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `KSY '14` Multi-Line Local Decoding, `Kopparty '15` List Decoding, & `KMRS '17` High-Rate `LCC`/`LTC`

This module develops local decoding, differential-equation list decoding beyond half the minimum
distance, and expander-amplified sub-polynomial-query `LCC`/`LTC` interfaces for multivariate
multiplicity codes:

1. **`KSY '14` Punctured-Line & Multi-Line Local Decoding (`Section 1`):**
   - Defines `lineJetAt r x v t k`, recovering the `k`-th univariate directional Hasse derivative
     along the affine line `t ↦ x + t • v` purely from the codeword jet `r (x + t • v)`
     (`lineJetAt_multEval_eq`).
   - Proves punctured-line unique decoding (`ksy14_punctured_line_unique_decoding`): under the
     punctured-line guard `2 · s · e + d < s · (q - 1)`, any received punctured line (`t ∈ F \ {0}`)
     determines at most one degree-`≤ d` univariate polynomial within Hamming distance `e`.
   - Proves exact multi-line jet recovery (`bivariate_s_lines_unisolvent`,
     `ksy14_bivariate_multiline_exact_recovery`): in `m = 2` dimensions with `s ≤ q`, querying
     `s · (q - 1)` punctured-line points along `s` distinct-slope lines `(1, c_j)` uniquely recovers
     all `C(s + 1, 2)` Hasse derivatives at `x`.
   - Proves general-dimension `KSY '14` random-line Markov counting (`ksy14_bad_directions_card_le`):
     each error point `y ≠ x` hits exactly `q - 1` nonzero directions `v ∈ F^m \ {0}`, bounding the
     number of lines carrying `> e` errors by `(q - 1) · E / (e + 1)`.
2. **`Kopparty '15` Linear-Algebraic Differential-Equation List Decoding (`Section 2`):**
   - Defines the order-`w` Hasse differential operator
     `hasseDiffOp A B f := A + ∑ j : Fin w, B j * hasseDeriv j f` and proves the characteristic-free
     Leibniz–composition evaluation formula (`hasseDeriv_hasseDiffOp_eval`).
   - Proves existence of a nonzero interpolating differential operator `(A, B)` whenever
     `S.card · (s - w + 1) < (D_A + 1) + w · (D_B + 1)` (`kopparty15_interp_exists`).
   - Proves that every degree-`≤ d` codeword `f` agreeing with `r` on `Agree ⊆ S` with
     `max D_A (D_B + d) < (s - w + 1) · Agree.card` satisfies `hasseDiffOp A B f = 0`
     (`kopparty15_close_codeword_solves_ode`).
   - Proves the exact solution-space list-size bound `≤ |F|^(w - 1)` under the mandatory
     characteristic guard `char(F) = 0 ∨ d < char(F)` (`kopparty15_ode_solution_inj`,
     `kopparty15_finite_list_size_le`), beats half the minimum distance for `w ≥ 2`
     (`kopparty15_beats_half_min_dist`), and proves the characteristic-`2` ODE kernel-blowup guard
     (`kopparty15_char2_ode_kernel_guard`).
3. **`KMRS '17` Sub-Polynomial `O(n^ε)`-Query High-Rate `LCC`/`LTC` Interface (`Section 3`):**
   - Formalizes `BipartiteExpander` (exact rational spectral mixing), `HighRateLCC`, and
     `HighRateLTC`, and proves the Alon–Edmonds–Luby (`AEL`) expander-folding distance/rate
     amplification step (`kmrs17_ael_distance_amplification`) plus the `O(N^{1/m})`-query high-rate
     multiplicity instantiation (`kmrs17_subpoly_query_high_rate_interface`) and `decide` witnesses.

## Literature & Prior-Art Credits

- Swastik Kopparty, Shubhangi Saraf, and Sergey Yekhanin, *High-rate codes with sublinear-time
  decoding*, J. ACM 61(5):28, 2014, `doi:10.1145/2629416`.
- Swastik Kopparty, *List-Decoding Multiplicity Codes*, Theory Comput. 11(5):149–182, 2015,
  `doi:10.4086/toc.2015.v011a005`.
- Swastik Kopparty, Or Meir, Noga Ron-Zewi, and Shubhangi Saraf, *High-Rate Locally Correctable and
  Locally Testable Codes with Sub-Polynomial Query Complexity*, J. ACM 64(2):11, 2017,
  `doi:10.1145/3051093` (*STOC '16*, `doi:10.1145/2897518.2897523`).
- Prior-art formalization credits: we credit
  `https://github.com/google-deepmind/formal-papers` (`MultiplicitySchwartzZippel.lean`,
  `MultiplicitySchwartzZippelExt.lean`), `https://github.com/facebookresearch/atlas-lean`
  (`UnivariateMultiplicityCode.lean`, univariate `k ≤ p` only), and
  `https://github.com/cslib-community/cslib-frontier` (`ReedMuller.lean`, `LocalDecoding.lean`,
  `d < q` only; `LineCode/HighRate.lean`, `GKS '13`, `doi:10.1145/2422436.2422494`, excluded).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KSY14LocalDecodingAndKopparty15ListDec

open scoped BigOperators Polynomial
open PNP.Dvir09FiniteFieldKakeyaCore
open PNP.Dvir09MultiplicityKakeyaCore
open PNP.MultivariateMultiplicityCodeCore

/-! ## Section 1: `KSY '14` Punctured-Line & Multi-Line Local Decoding -/

section KSY14LocalDecoding

/-- Directional order-`k` Hasse derivative along the affine line `x + t • v`, computed directly
from the order-`< s` jet oracle `r : (Fin m → F) → Jet F m s`. -/
noncomputable def lineJetAt {F : Type} [CommRing F] {m s : Nat}
    (r : (Fin m → F) → Jet F m s) (x v : Fin m → F) (t : F) (k : Nat) : F :=
  ∑ α ∈ (boundedMonomials m (s - 1)).attach.filter (fun α => α.1.degree = k),
    r (x + t • v) α * (α.1.prod fun i e => (v i) ^ e)

/-- **Exact Punctured-Line Consistency (`lineJetAt_multEval_eq`):**
For any polynomial `P`, point `x`, direction `v`, scalar `t`, and order `k < s`, computing
`lineJetAt` from the codeword `multEval F s P` reproduces the exact univariate Hasse derivative
`(Polynomial.hasseDeriv k (lineRestrict P x v)).eval t`. -/
theorem lineJetAt_multEval_eq {F : Type} [CommRing F] {m s : Nat}
    (P : MvPolynomial (Fin m) F) (x v : Fin m → F) (t : F) {k : Nat} (hk : k < s) :
    lineJetAt (multEval F s P) x v t k =
      (Polynomial.hasseDeriv k (lineRestrict P x v)).eval t := by
  rw [hasseDeriv_lineRestrict_eval]
  unfold lineJetAt multEval
  -- Unattach the LHS sum into a sum over `(boundedMonomials m (s - 1)).filter (·.degree = k)`.
  have hunattach :
      (∑ α ∈ (boundedMonomials m (s - 1)).attach.filter (fun α => α.1.degree = k),
        MvPolynomial.eval (x + t • v) (mvHasseDeriv α.1 P) * (α.1.prod fun i e => (v i) ^ e)) =
      ∑ α ∈ (boundedMonomials m (s - 1)).filter (fun α => α.degree = k),
        MvPolynomial.eval (x + t • v) (mvHasseDeriv α P) * (α.prod fun i e => (v i) ^ e) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_attach
      (f := fun α => if α.degree = k then
        MvPolynomial.eval (x + t • v) (mvHasseDeriv α P) * (α.prod fun i e => (v i) ^ e) else 0)]
  rw [hunattach]
  -- Both filters contain every `α` of degree `k` when `k ≤ P.totalDegree`, and if `P.totalDegree < k`
  -- every term on both sides vanishes by `mvHasseDeriv_eq_zero_of_totalDegree_lt`.
  by_cases hkd : k ≤ P.totalDegree
  · congr 1
    ext α
    simp only [Finset.mem_filter, mem_boundedMonomials]
    constructor
    · rintro ⟨_, hdeg⟩; exact ⟨by omega, hdeg⟩
    · rintro ⟨_, hdeg⟩; exact ⟨by omega, hdeg⟩
  · have hlt : P.totalDegree < k := by omega
    have hlhs : (∑ α ∈ (boundedMonomials m (s - 1)).filter (fun α => α.degree = k),
        MvPolynomial.eval (x + t • v) (mvHasseDeriv α P) * (α.prod fun i e => (v i) ^ e)) = 0 := by
      refine Finset.sum_eq_zero fun α hα => ?_
      have hdeg := (Finset.mem_filter.mp hα).2
      rw [mvHasseDeriv_eq_zero_of_totalDegree_lt (by omega), map_zero, zero_mul]
    have hrhs : (∑ α ∈ (boundedMonomials m P.totalDegree).filter (fun α => α.degree = k),
        MvPolynomial.eval (x + t • v) (mvHasseDeriv α P) * (α.prod fun i e => (v i) ^ e)) = 0 := by
      refine Finset.sum_eq_zero fun α hα => ?_
      have hdeg := (Finset.mem_filter.mp hα).2
      rw [mvHasseDeriv_eq_zero_of_totalDegree_lt (by omega), map_zero, zero_mul]
    rw [hlhs, hrhs]

/-- Set of nonzero punctured-line scalars `F \ {0}`. -/
def puncturedScalars (F : Type) [Zero F] [Fintype F] [DecidableEq F] : Finset F :=
  Finset.univ.erase 0

/-- Exact cardinality `|puncturedScalars F| = Fintype.card F - 1`. -/
theorem card_puncturedScalars (F : Type) [Zero F] [Fintype F] [DecidableEq F] :
    (puncturedScalars F).card = Fintype.card F - 1 := by
  simp [puncturedScalars]

/-- Number of punctured-line points `t ∈ F \ {0}` where the order-`< s` Hasse jet of `g` disagrees
with a received line oracle `r_line : F → Fin s → F`. -/
noncomputable def puncturedLineErrors {F : Type} [CommRing F] [Fintype F] [DecidableEq F]
    {s : Nat} (g : Polynomial F) (r_line : F → Fin s → F) : Nat := by
  classical
  exact ((puncturedScalars F).filter
    (fun t => ∃ k : Fin s, (Polynomial.hasseDeriv k.1 g).eval t ≠ r_line t k)).card

/-- **KSY '14 Punctured-Line Unique Decoding (`ksy14_punctured_line_unique_decoding`):**
For any two univariate polynomials `g₁, g₂` of degree `≤ d` and any received punctured-line oracle
`r_line : F → Fin s → F`, if `s · (E₁ + E₂) + d < s · (q - 1)`, then `g₁ = g₂`. -/
theorem ksy14_punctured_line_unique_decoding {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {d s : Nat} {g₁ g₂ : Polynomial F} (hg₁ : g₁.natDegree ≤ d) (hg₂ : g₂.natDegree ≤ d)
    (r_line : F → Fin s → F)
    (hbound : s * (puncturedLineErrors g₁ r_line + puncturedLineErrors g₂ r_line) + d <
      s * (Fintype.card F - 1)) :
    g₁ = g₂ := by
  classical
  by_contra hne
  let diff := g₁ - g₂
  have hdiff_ne : diff ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_deg : diff.natDegree ≤ d :=
    le_trans (Polynomial.natDegree_sub_le g₁ g₂) (max_le hg₁ hg₂)
  let B₁ := (puncturedScalars F).filter
    (fun t => ∃ k : Fin s, (Polynomial.hasseDeriv k.1 g₁).eval t ≠ r_line t k)
  let B₂ := (puncturedScalars F).filter
    (fun t => ∃ k : Fin s, (Polynomial.hasseDeriv k.1 g₂).eval t ≠ r_line t k)
  let Agree := (puncturedScalars F) \ (B₁ ∪ B₂)
  have hAgree_card : Fintype.card F - 1 ≤ Agree.card + B₁.card + B₂.card := by
    have h1 : (puncturedScalars F).card ≤ Agree.card + (B₁ ∪ B₂).card := by
      have hsub : puncturedScalars F ⊆ Agree ∪ (B₁ ∪ B₂) := by
        intro t ht
        by_cases hmem : t ∈ B₁ ∪ B₂
        · exact Finset.mem_union_right _ hmem
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht, hmem⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h2 : (B₁ ∪ B₂).card ≤ B₁.card + B₂.card := Finset.card_union_le B₁ B₂
    rw [card_puncturedScalars] at h1
    omega
  -- At every `t ∈ Agree`, `diff` vanishes to order `≥ s`.
  have hmult : ∀ t ∈ Agree, s ≤ diff.rootMultiplicity t := by
    intro t ht
    have ht_not : t ∉ B₁ ∪ B₂ := (Finset.mem_sdiff.mp ht).2
    have ht_in : t ∈ puncturedScalars F := (Finset.mem_sdiff.mp ht).1
    have ht1 : t ∉ B₁ := fun h => ht_not (Finset.mem_union_left _ h)
    have ht2 : t ∉ B₂ := fun h => ht_not (Finset.mem_union_right _ h)
    refine le_rootMultiplicity_of_hasseDeriv_zero hdiff_ne fun k hk => ?_
    have heq1 : (Polynomial.hasseDeriv k g₁).eval t = r_line t ⟨k, hk⟩ := by
      by_contra hneq
      exact ht1 (Finset.mem_filter.mpr ⟨ht_in, ⟨⟨k, hk⟩, hneq⟩⟩)
    have heq2 : (Polynomial.hasseDeriv k g₂).eval t = r_line t ⟨k, hk⟩ := by
      by_contra hneq
      exact ht2 (Finset.mem_filter.mpr ⟨ht_in, ⟨⟨k, hk⟩, hneq⟩⟩)
    have hsub_deriv : Polynomial.hasseDeriv k diff =
        Polynomial.hasseDeriv k g₁ - Polynomial.hasseDeriv k g₂ := map_sub _ g₁ g₂
    rw [hsub_deriv, Polynomial.eval_sub, heq1, heq2, sub_self]
  have hsum := univariate_sum_rootMultiplicity_le diff hdiff_ne Agree
  have hlow : s * Agree.card ≤ ∑ t ∈ Agree, diff.rootMultiplicity t := by
    calc s * Agree.card
        = ∑ _t ∈ Agree, s := by simp [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ t ∈ Agree, diff.rootMultiplicity t := Finset.sum_le_sum hmult
  have hE1 : B₁.card = puncturedLineErrors g₁ r_line := by
    unfold puncturedLineErrors; congr 1
  have hE2 : B₂.card = puncturedLineErrors g₂ r_line := by
    unfold puncturedLineErrors; congr 1
  have hle_d : s * Agree.card ≤ d := le_trans hlow (le_trans hsum hdiff_deg)
  have htot : s * (Fintype.card F - 1) ≤ s * Agree.card + s * (B₁.card + B₂.card) := by
    calc s * (Fintype.card F - 1)
        ≤ s * (Agree.card + B₁.card + B₂.card) := Nat.mul_le_mul_left s hAgree_card
      _ = s * Agree.card + s * (B₁.card + B₂.card) := by ring
  rw [hE1, hE2] at htot
  omega

/-- **Punctured-Line Unique Decoding Radius Corollary (`ksy14_punctured_line_unique_ball`):**
If `2 · s · e + d < s · (q - 1)`, then there is at most one degree-`≤ d` univariate polynomial
within punctured-line error budget `e` of `r_line`. -/
theorem ksy14_punctured_line_unique_ball {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {d s e : Nat} (hradius : 2 * s * e + d < s * (Fintype.card F - 1))
    (r_line : F → Fin s → F) {g₁ g₂ : Polynomial F}
    (hg₁ : g₁.natDegree ≤ d) (hg₂ : g₂.natDegree ≤ d)
    (he₁ : puncturedLineErrors g₁ r_line ≤ e) (he₂ : puncturedLineErrors g₂ r_line ≤ e) :
    g₁ = g₂ := by
  refine ksy14_punctured_line_unique_decoding hg₁ hg₂ r_line ?_
  have hsum : puncturedLineErrors g₁ r_line + puncturedLineErrors g₂ r_line ≤ 2 * e := by omega
  have hmul : s * (puncturedLineErrors g₁ r_line + puncturedLineErrors g₂ r_line) ≤ 2 * s * e := by
    calc s * (puncturedLineErrors g₁ r_line + puncturedLineErrors g₂ r_line)
        ≤ s * (2 * e) := Nat.mul_le_mul_left s hsum
      _ = 2 * s * e := by ring
  omega

/-- Homogeneous degree-`k` polynomial encoding all order-`k` Hasse derivatives of `P` at `x`:
its evaluation at direction `v` equals `(Polynomial.hasseDeriv k (lineRestrict P x v)).eval 0`. -/
noncomputable def jetHomogPoly {F : Type} [CommRing F] {m : Nat}
    (P : MvPolynomial (Fin m) F) (x : Fin m → F) (k : Nat) : MvPolynomial (Fin m) F :=
  ∑ α ∈ (boundedMonomials m k).filter (fun α => α.degree = k),
    MvPolynomial.monomial α (MvPolynomial.eval x (mvHasseDeriv α P))

/-- Evaluating `jetHomogPoly P x k` at direction `v` recovers the exact `t = 0` order-`k`
directional derivative `(Polynomial.hasseDeriv k (lineRestrict P x v)).eval 0`. -/
theorem eval_jetHomogPoly_eq_lineDeriv_zero {F : Type} [CommRing F] {m : Nat}
    (P : MvPolynomial (Fin m) F) (x v : Fin m → F) (k : Nat) :
    MvPolynomial.eval v (jetHomogPoly P x k) =
      (Polynomial.hasseDeriv k (lineRestrict P x v)).eval 0 := by
  rw [hasseDeriv_lineRestrict_eval]
  simp only [zero_smul, add_zero]
  unfold jetHomogPoly
  rw [map_sum]
  simp only [MvPolynomial.eval_monomial]
  by_cases hkd : k ≤ P.totalDegree
  · congr 1
    ext α
    simp only [Finset.mem_filter, mem_boundedMonomials]
    constructor
    · rintro ⟨_, hdeg⟩; exact ⟨by omega, hdeg⟩
    · rintro ⟨_, hdeg⟩; exact ⟨by omega, hdeg⟩
  · have hlt : P.totalDegree < k := by omega
    have hlhs : (∑ α ∈ (boundedMonomials m k).filter (fun α => α.degree = k),
        MvPolynomial.eval x (mvHasseDeriv α P) * (α.prod fun i e => (v i) ^ e)) = 0 := by
      refine Finset.sum_eq_zero fun α hα => ?_
      have hdeg := (Finset.mem_filter.mp hα).2
      rw [mvHasseDeriv_eq_zero_of_totalDegree_lt (by omega), map_zero, zero_mul]
    have hrhs : (∑ α ∈ (boundedMonomials m P.totalDegree).filter (fun α => α.degree = k),
        MvPolynomial.eval x (mvHasseDeriv α P) * (α.prod fun i e => (v i) ^ e)) = 0 := by
      refine Finset.sum_eq_zero fun α hα => ?_
      have hdeg := (Finset.mem_filter.mp hα).2
      rw [mvHasseDeriv_eq_zero_of_totalDegree_lt (by omega), map_zero, zero_mul]
    rw [hlhs, hrhs]

/-- A finite set of directions `V ⊆ F^m` is **unisolvent of homogeneous degree `k`** if every
homogeneous degree-`k` polynomial vanishing on all `v ∈ V` is identically zero. -/
def IsUnisolventDirections {F : Type} [CommSemiring F] {m : Nat}
    (k : Nat) (V : Finset (Fin m → F)) : Prop :=
  ∀ H : MvPolynomial (Fin m) F, H.IsHomogeneous k → (∀ v ∈ V, MvPolynomial.eval v H = 0) → H = 0

/-- **Bivariate `s`-Line Vandermonde Unisolvency (`bivariate_s_lines_unisolvent`):**
In dimension `m = 2`, given any `s` distinct slopes `c : Fin s ↪ F`, the `s` directions
`v_j = (1, c j)` are unisolvent for every homogeneous degree `k < s`. -/
theorem bivariate_s_lines_unisolvent {F : Type} [Field F] [DecidableEq F]
    {s k : Nat} (hks : k < s) (c : Fin s ↪ F) :
    IsUnisolventDirections k
      (Finset.univ.image (fun j : Fin s => ![1, c j])) := by
  intro H hH hvan
  -- Specialize `H(1, T)` via a ring hom into `Polynomial F` of degree `≤ k`.
  let evHom : MvPolynomial (Fin 2) F →+* Polynomial F :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then (1 : Polynomial F) else Polynomial.X)
  let g : Polynomial F := evHom H
  have hev_all : ∀ (p : MvPolynomial (Fin 2) F) (t : F),
      (evHom p).eval t = MvPolynomial.eval ![1, t] p := by
    intro p t
    induction p using MvPolynomial.induction_on with
    | C r => simp [evHom]
    | add p q ihp ihq => rw [map_add, Polynomial.eval_add, map_add, ihp, ihq]
    | mul_X p i ihp =>
        rw [map_mul, Polynomial.eval_mul, map_mul, ihp, MvPolynomial.eval_X]
        dsimp only [evHom]
        rw [MvPolynomial.eval₂Hom_X']
        fin_cases i <;> simp
  have hg_eval : ∀ t : F, g.eval t = MvPolynomial.eval ![1, t] H := fun t => hev_all H t
  have hev_as_sum : ∀ p : MvPolynomial (Fin 2) F,
      evHom p = ∑ e ∈ p.support, Polynomial.monomial (e 1) (p.coeff e) := by
    intro p
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [evHom]
    change MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 => if i = 0 then (1 : Polynomial F) else Polynomial.X)
        (MvPolynomial.monomial e (p.coeff e)) = _
    rw [MvPolynomial.eval₂_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul_X_pow_eq_monomial]
  have hhom_deg : ∀ (e : Fin 2 →₀ Nat), e ∈ H.support → e.degree = k := by
    intro e he
    have hnz : H.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    have hw : (Finsupp.weight 1) e = k := hH hnz
    simpa [Finsupp.weight_apply, finsupp_sum_eq_degree] using hw
  have hcoeff_g : ∀ i : Nat, i ≤ k →
      g.coeff i = H.coeff (Finsupp.single (0 : Fin 2) (k - i) + Finsupp.single (1 : Fin 2) i) := by
    intro i hi
    dsimp only [g]
    rw [hev_as_sum H, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    let target : Fin 2 →₀ Nat := Finsupp.single (0 : Fin 2) (k - i) + Finsupp.single (1 : Fin 2) i
    by_cases ht : target ∈ H.support
    · rw [Finset.sum_eq_single target]
      · have ht1 : target 1 = i := by simp [target, Finsupp.add_apply]
        simp only [ht1, ↓reduceIte]; rfl
      · intro e he hne
        have he1 : e 1 ≠ i := by
          intro heq1
          apply hne
          have hdeg : e.degree = k := hhom_deg e he
          have hsum2 : e 0 + e 1 = k := by
            rw [finsupp_degree_eq_sum, Fin.sum_univ_two] at hdeg
            exact hdeg
          ext j
          fin_cases j
          · change e 0 = (Finsupp.single (0 : Fin 2) (k - i) + Finsupp.single (1 : Fin 2) i) 0
            simp [Finsupp.add_apply, Finsupp.single_apply]; omega
          · change e 1 = (Finsupp.single (0 : Fin 2) (k - i) + Finsupp.single (1 : Fin 2) i) 1
            simp [Finsupp.add_apply, Finsupp.single_apply]; omega
        simp only [he1, ↓reduceIte]
      · intro hnot; exact absurd ht hnot
    · have hp0 : H.coeff target = 0 := by simpa [MvPolynomial.mem_support_iff] using ht
      rw [show H.coeff (Finsupp.single (0 : Fin 2) (k - i) + Finsupp.single (1 : Fin 2) i) = 0 from hp0]
      refine Finset.sum_eq_zero fun e he => ?_
      have he1 : e 1 ≠ i := by
        intro heq1
        apply ht
        have hdeg : e.degree = k := hhom_deg e he
        have hsum2 : e 0 + e 1 = k := by
          rw [finsupp_degree_eq_sum, Fin.sum_univ_two] at hdeg
          exact hdeg
        have he_eq : e = target := by
          ext j
          fin_cases j
          · change e 0 = (Finsupp.single (0 : Fin 2) (k - i) + Finsupp.single (1 : Fin 2) i) 0
            simp [Finsupp.add_apply, Finsupp.single_apply]; omega
          · change e 1 = (Finsupp.single (0 : Fin 2) (k - i) + Finsupp.single (1 : Fin 2) i) 1
            simp [Finsupp.add_apply, Finsupp.single_apply]; omega
        rwa [← he_eq]
      simp only [he1, ↓reduceIte]
  have hg_deg : g.natDegree ≤ k := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    dsimp only [g]
    rw [hev_as_sum H, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [Polynomial.coeff_monomial]
    have hdeg : e.degree = k := hhom_deg e he
    have hsum2 : e 0 + e 1 = k := by
      rw [finsupp_degree_eq_sum, Fin.sum_univ_two] at hdeg
      exact hdeg
    have hne : e 1 ≠ i := by omega
    simp only [hne, ↓reduceIte]
  -- `g` vanishes at all `s` distinct points `c j`, so `g = 0` since `deg g ≤ k < s`.
  have hg_zero : g = 0 := by
    by_contra hg_ne
    let S : Finset F := Finset.univ.image c
    have hScard : S.card = s := by
      rw [Finset.card_image_of_injective _ c.injective, Finset.card_univ, Fintype.card_fin]
    have hroots : ∀ t ∈ S, 1 ≤ g.rootMultiplicity t := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
      have hev : g.eval (c j) = 0 := by
        rw [hg_eval]
        exact hvan ![1, c j] (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      exact (Polynomial.rootMultiplicity_pos hg_ne).mpr hev
    have hsum := univariate_sum_rootMultiplicity_le g hg_ne S
    have hlow : S.card ≤ ∑ t ∈ S, g.rootMultiplicity t := by
      calc S.card = ∑ _t ∈ S, 1 := by simp
        _ ≤ ∑ t ∈ S, g.rootMultiplicity t := Finset.sum_le_sum hroots
    omega
  ext e
  have hcz : (0 : MvPolynomial (Fin 2) F).coeff e = 0 := map_zero (MvPolynomial.lcoeff F e)
  rw [hcz]
  by_cases hdeg : e.degree = k
  · have hsum2 : e 0 + e 1 = k := by
      rw [finsupp_degree_eq_sum, Fin.sum_univ_two] at hdeg
      exact hdeg
    have he_eq : e = Finsupp.single (0 : Fin 2) (k - e 1) + Finsupp.single (1 : Fin 2) (e 1) := by
      ext j
      fin_cases j
      · change e 0 = (Finsupp.single (0 : Fin 2) (k - e 1) + Finsupp.single (1 : Fin 2) (e 1)) 0
        simp [Finsupp.add_apply, Finsupp.single_apply]; omega
      · change e 1 = (Finsupp.single (0 : Fin 2) (k - e 1) + Finsupp.single (1 : Fin 2) (e 1)) 1
        simp [Finsupp.add_apply, Finsupp.single_apply]
    rw [he_eq, ← hcoeff_g (e 1) (by omega), hg_zero, Polynomial.coeff_zero]
  · by_contra hnz
    exact hdeg (hhom_deg e (MvPolynomial.mem_support_iff.mpr hnz))

/-- **KSY '14 Bivariate Multi-Line Exact Jet Recovery (`ksy14_bivariate_multiline_exact_recovery`):**
For `m = 2`, `1 ≤ s`, `c : Fin s ↪ F`, and two polynomials `P, Q : MvPolynomial (Fin 2) F` of total
degree `≤ d < s · (q - 1)`, if `multEval F s P` and `multEval F s Q` agree on the `s · (q - 1)`
punctured-line points `{ x + t • ![1, c j] | j : Fin s, t ∈ F \ {0} }`, then their entire
order-`< s` Hasse jets at `x` are identical (`multEval F s P x = multEval F s Q x`). -/
theorem ksy14_bivariate_multiline_exact_recovery {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {d s : Nat} (hs : 1 ≤ s) (hguard : d < s * (Fintype.card F - 1))
    (c : Fin s ↪ F) (x : Fin 2 → F) {P Q : MvPolynomial (Fin 2) F}
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d)
    (hagree : ∀ (j : Fin s) (t : F), t ≠ 0 →
      multEval F s P (x + t • ![1, c j]) = multEval F s Q (x + t • ![1, c j])) :
    multEval F s P x = multEval F s Q x := by
  -- Step 1: On each line `j : Fin s`, `lineRestrict P x ![1, c j] = lineRestrict Q x ![1, c j]`.
  have hline_eq : ∀ j : Fin s,
      lineRestrict P x ![1, c j] = lineRestrict Q x ![1, c j] := by
    intro j
    let g₁ := lineRestrict P x ![1, c j]
    let g₂ := lineRestrict Q x ![1, c j]
    let r_line : F → Fin s → F := fun t k => lineJetAt (multEval F s P) x ![1, c j] t k.1
    have hE1 : puncturedLineErrors g₁ r_line = 0 := by
      classical
      unfold puncturedLineErrors
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _
      push Not
      intro k
      exact (lineJetAt_multEval_eq P x ![1, c j] t k.2).symm
    have hE2 : puncturedLineErrors g₂ r_line = 0 := by
      classical
      unfold puncturedLineErrors
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t ht
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
      push Not
      intro k
      have hjet_eq : lineJetAt (multEval F s P) x ![1, c j] t k.1 =
          lineJetAt (multEval F s Q) x ![1, c j] t k.1 := by
        unfold lineJetAt
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [hagree j t ht0]
      rw [show r_line t k = lineJetAt (multEval F s P) x ![1, c j] t k.1 from rfl, hjet_eq]
      exact (lineJetAt_multEval_eq Q x ![1, c j] t k.2).symm
    exact ksy14_punctured_line_unique_decoding
      (le_trans (lineRestrict_natDegree_le P x _) hP)
      (le_trans (lineRestrict_natDegree_le Q x _) hQ)
      r_line (by rw [hE1, hE2]; omega)
  -- Step 2: For each `k < s`, `jetHomogPoly (P - Q) x k` vanishes on all `s` directions `![1, c j]`.
  funext ⟨α, hα⟩
  have hα_lt : α.degree < s := by
    have := (mem_boundedMonomials).mp hα
    omega
  let k := α.degree
  let H := jetHomogPoly (P - Q) x k
  have hH_hom : H.IsHomogeneous k := by
    intro e he
    dsimp only [H, jetHomogPoly] at he
    rw [MvPolynomial.coeff_sum] at he
    obtain ⟨β, hβ, hβ_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [MvPolynomial.coeff_monomial] at hβ_nz
    have hβe : β = e := by
      by_contra hne; simp [hne] at hβ_nz
    subst hβe
    have hβdeg := (Finset.mem_filter.mp hβ).2
    simpa [Finsupp.weight_apply, finsupp_sum_eq_degree] using hβdeg
  have hH_van : ∀ v ∈ Finset.univ.image (fun j : Fin s => ![1, c j]),
      MvPolynomial.eval v H = 0 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    rw [eval_jetHomogPoly_eq_lineDeriv_zero]
    have hlr_sub : lineRestrict (P - Q) x ![1, c j] =
        lineRestrict P x ![1, c j] - lineRestrict Q x ![1, c j] := by
      change lineRestrictHom x ![1, c j] (P - Q) =
        lineRestrictHom x ![1, c j] P - lineRestrictHom x ![1, c j] Q
      exact map_sub _ P Q
    rw [hlr_sub, hline_eq j, sub_self, map_zero, Polynomial.eval_zero]
  have hH0 : H = 0 := bivariate_s_lines_unisolvent hα_lt c H hH_hom hH_van
  have hα_coeff : H.coeff α = MvPolynomial.eval x (mvHasseDeriv α (P - Q)) := by
    dsimp only [H, jetHomogPoly]
    rw [MvPolynomial.coeff_sum]
    have hα_in : α ∈ (boundedMonomials 2 k).filter (fun β => β.degree = k) := by
      rw [Finset.mem_filter, mem_boundedMonomials]; exact ⟨le_rfl, rfl⟩
    rw [Finset.sum_eq_single α]
    · simp [MvPolynomial.coeff_monomial]
    · intro β _ hne; simp [MvPolynomial.coeff_monomial, hne]
    · intro hnot; exact absurd hα_in hnot
  have hcz : (0 : MvPolynomial (Fin 2) F).coeff α = 0 := map_zero (MvPolynomial.lcoeff F α)
  rw [hH0, hcz] at hα_coeff
  have hsub_ev : MvPolynomial.eval x (mvHasseDeriv α (P - Q)) =
      multEval F s P x ⟨α, hα⟩ - multEval F s Q x ⟨α, hα⟩ := by
    have h1 := congrFun (congrFun (multEval_sub s P Q) x) ⟨α, hα⟩
    simpa [multEval] using h1
  rw [hsub_ev] at hα_coeff
  exact sub_eq_zero.mp hα_coeff.symm

/-- Number of nonzero directions `v ∈ F^m \ {0}` whose punctured line
`{x + t • v | t ∈ F \ {0}}` hits at least `e + 1` points in `Err`. -/
def ksy14BadDirectionCount {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : Nat} (e : Nat) (x : Fin m → F) (Err : Finset (Fin m → F)) : Nat :=
  let dirs : Finset (Fin m → F) := Finset.univ.erase 0
  let lineHits : (Fin m → F) → Nat := fun v =>
    ((puncturedScalars F).filter (fun t => x + t • v ∈ Err)).card
  (dirs.filter (fun v => e + 1 ≤ lineHits v)).card

/-- **KSY '14 General-Dimension Random-Line Markov Counting Bound (`ksy14_bad_directions_card_le`):**
Over any finite field `F` of size `q` and any dimension `m ≥ 1`, let `Err ⊆ F^m` be the corrupted
coordinates (`E = Err.card`) and `x ∈ F^m` the target point. Then the total number of corrupted
`(v, t)` pairs across all nonzero directions `v ∈ F^m \ {0}` and scalars `t ∈ F \ {0}` equals
`(q - 1) · (Err.erase x).card ≤ (q - 1) · E`; hence the number of nonzero directions `v` hitting
at least `e + 1` corrupted punctured-line points is at most `(q - 1) · E / (e + 1)`. -/
theorem ksy14_bad_directions_card_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m e : Nat} (x : Fin m → F) (Err : Finset (Fin m → F)) :
    ksy14BadDirectionCount e x Err * (e + 1) ≤ (Fintype.card F - 1) * Err.card := by
  dsimp only [ksy14BadDirectionCount]
  set dirs : Finset (Fin m → F) := Finset.univ.erase 0
  set lineHits : (Fin m → F) → Nat := fun v =>
    ((puncturedScalars F).filter (fun t => x + t • v ∈ Err)).card
  -- Exact double-counting: `∑ v ∈ dirs, lineHits v = (q - 1) * (Err.erase x).card`.
  have hsum_eq : ∑ v ∈ dirs, lineHits v = (Fintype.card F - 1) * (Err.erase x).card := by
    have hlhs : ∑ v ∈ dirs, lineHits v =
        ((dirs ×ˢ puncturedScalars F).filter (fun p => x + p.2 • p.1 ∈ Err)).card := by
      simp only [lineHits, Finset.card_filter, Finset.sum_product]
    rw [hlhs]
    -- Biject `{(v, t) ∈ dirs × (F \ {0}) | x + t • v ∈ Err}` with `(Err.erase x) × (F \ {0})`
    -- via `(v, t) ↦ (x + t • v, t)` with inverse `(y, t) ↦ (t⁻¹ • (y - x), t)`.
    have hcard_bij :
        ((dirs ×ˢ puncturedScalars F).filter (fun p => x + p.2 • p.1 ∈ Err)).card =
        ((Err.erase x) ×ˢ puncturedScalars F).card := by
      refine Finset.card_bij (fun p _ => (x + p.2 • p.1, p.2)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, herr⟩
        rcases Finset.mem_product.mp hmem with ⟨hv, ht⟩
        have hv0 : p.1 ≠ 0 := (Finset.mem_erase.mp hv).1
        have ht0 : p.2 ≠ 0 := (Finset.mem_erase.mp ht).1
        have hne : x + p.2 • p.1 ≠ x := by
          intro hEq
          have h0 : p.2 • p.1 = 0 := by simpa using congrArg (fun z => z - x) hEq
          rcases smul_eq_zero.mp h0 with h | h
          · exact ht0 h
          · exact hv0 h
        exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hne, herr⟩, ht⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        have ht_eq : p₁.2 = p₂.2 := (Prod.mk.inj hEq).2
        have hy_eq : x + p₁.2 • p₁.1 = x + p₂.2 • p₂.1 := (Prod.mk.inj hEq).1
        have ht0 : p₁.2 ≠ 0 :=
          (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2).1
        have hsmul : p₁.2 • p₁.1 = p₁.2 • p₂.1 := by
          rw [← ht_eq] at hy_eq
          exact add_left_cancel hy_eq
        have hv_eq : p₁.1 = p₂.1 := smul_right_injective (Fin m → F) ht0 hsmul
        exact Prod.ext hv_eq ht_eq
      · intro q hq
        rcases Finset.mem_product.mp hq with ⟨hy, ht⟩
        have hy_ne : q.1 ≠ x := (Finset.mem_erase.mp hy).1
        have hy_err : q.1 ∈ Err := (Finset.mem_erase.mp hy).2
        have ht0 : q.2 ≠ 0 := (Finset.mem_erase.mp ht).1
        let v : Fin m → F := q.2⁻¹ • (q.1 - x)
        have hv0 : v ≠ 0 := by
          intro h0
          rcases smul_eq_zero.mp h0 with h | h
          · exact inv_ne_zero ht0 h
          · exact hy_ne (sub_eq_zero.mp h)
        have hpt : x + q.2 • v = q.1 := by
          dsimp only [v]
          rw [smul_smul, mul_inv_cancel₀ ht0, one_smul, add_sub_cancel]
        refine ⟨(v, q.2), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ v⟩, ht⟩,
            by simpa [hpt] using hy_err⟩, Prod.ext hpt rfl⟩
    rw [hcard_bij, Finset.card_product, card_puncturedScalars, Nat.mul_comm]
  have hmarkov : (dirs.filter (fun v => e + 1 ≤ lineHits v)).card * (e + 1) ≤
      ∑ v ∈ dirs, lineHits v := by
    calc (dirs.filter (fun v => e + 1 ≤ lineHits v)).card * (e + 1)
        = ∑ _v ∈ dirs.filter (fun v => e + 1 ≤ lineHits v), (e + 1) := by
            simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ dirs.filter (fun v => e + 1 ≤ lineHits v), lineHits v :=
            Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v ∈ dirs, lineHits v :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have herase_le : (Err.erase x).card ≤ Err.card := Finset.card_le_card (Finset.erase_subset x Err)
  exact le_trans hmarkov (by rw [hsum_eq]; exact Nat.mul_le_mul_left _ herase_le)

end KSY14LocalDecoding

/-! ## Section 2: `Kopparty '15` Differential-Equation List Decoding Beyond Half Minimum Distance -/

section Kopparty15ListDecoding

/-- Composition rule for univariate Hasse derivatives:
`hasseDeriv i (hasseDeriv j f) = C(i + j, j) • hasseDeriv (i + j) f`. -/
theorem hasseDeriv_comp_eq {R : Type} [CommSemiring R] (i j : Nat) (f : Polynomial R) :
    Polynomial.hasseDeriv i (Polynomial.hasseDeriv j f) =
      (Nat.choose (i + j) j : R) • Polynomial.hasseDeriv (i + j) f := by
  ext n
  simp only [Polynomial.hasseDeriv_coeff, Polynomial.coeff_smul, smul_eq_mul]
  have hcm := Nat.choose_mul (n := n + i + j) (k := i + j) (s := j) (Nat.le_add_left j i)
  have hs1 : n + i + j - j = n + i := by omega
  have hs2 : i + j - j = i := by omega
  rw [hs1, hs2] at hcm
  have hsym : Nat.choose (i + j) j = Nat.choose (i + j) i := by
    rw [← Nat.choose_symm (Nat.le_add_left j i), hs2]
  have hcast : (Nat.choose (n + i) i : R) * (Nat.choose (n + i + j) j : R) =
      (Nat.choose (i + j) j : R) * (Nat.choose (n + (i + j)) (i + j) : R) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.add_assoc n i j]
    have : Nat.choose (n + i) i * Nat.choose (n + (i + j)) j =
        Nat.choose (i + j) j * Nat.choose (n + (i + j)) (i + j) := by
      rw [← Nat.add_assoc n i j, hsym]
      calc Nat.choose (n + i) i * Nat.choose (n + i + j) j
          = Nat.choose (n + i + j) j * Nat.choose (n + i) i := Nat.mul_comm _ _
        _ = Nat.choose (n + i + j) (i + j) * Nat.choose (i + j) j := hcm.symm
        _ = Nat.choose (n + i + j) (i + j) * Nat.choose (i + j) i := by rw [hsym]
        _ = Nat.choose (i + j) i * Nat.choose (n + i + j) (i + j) := Nat.mul_comm _ _
    rw [this]
  rw [Nat.add_assoc n i j]
  calc (Nat.choose (n + i) i : R) * ((Nat.choose (n + (i + j)) j : R) * f.coeff (n + (i + j)))
      = ((Nat.choose (n + i) i : R) * (Nat.choose (n + (i + j)) j : R)) *
          f.coeff (n + (i + j)) := by ring
    _ = ((Nat.choose (i + j) j : R) * (Nat.choose (n + (i + j)) (i + j) : R)) *
          f.coeff (n + (i + j)) := by rw [← Nat.add_assoc n i j, hcast, Nat.add_assoc n i j]
    _ = (Nat.choose (i + j) j : R) *
          ((Nat.choose (n + (i + j)) (i + j) : R) * f.coeff (n + (i + j))) := by ring

/-- Order-`w` linear Hasse differential operator
`hasseDiffOp A B f := A + ∑ j : Fin w, B j * Polynomial.hasseDeriv j.1 f`. -/
noncomputable def hasseDiffOp {R : Type} [CommSemiring R] {w : Nat}
    (A : Polynomial R) (B : Fin w → Polynomial R) (f : Polynomial R) : Polynomial R :=
  A + ∑ j : Fin w, B j * Polynomial.hasseDeriv j.1 f

/-- **Leibniz–Composition Expansion of `hasseDiffOp` (`hasseDeriv_hasseDiffOp_eval`):**
Evaluating the `k`-th Hasse derivative of `hasseDiffOp A B f` at `a` depends linearly on `(A, B)`
and ONLY on the order-`≤ k + w - 1` Hasse derivatives of `f` at `a`. -/
theorem hasseDeriv_hasseDiffOp_eval {R : Type} [CommRing R] {w : Nat}
    (A : Polynomial R) (B : Fin w → Polynomial R) (f : Polynomial R) (a : R) (k : Nat) :
    (Polynomial.hasseDeriv k (hasseDiffOp A B f)).eval a =
      (Polynomial.hasseDeriv k A).eval a +
        ∑ j : Fin w, ∑ i ∈ Finset.range (k + 1),
          (Polynomial.hasseDeriv (k - i) (B j)).eval a *
            (Nat.choose (i + j.1) j.1 : R) *
            (Polynomial.hasseDeriv (i + j.1) f).eval a := by
  rw [← Polynomial.taylor_coeff]
  have ht_alg : Polynomial.taylor a (hasseDiffOp A B f) =
      Polynomial.taylor a A +
        ∑ j : Fin w, Polynomial.taylor a (B j) * Polynomial.taylor a (Polynomial.hasseDeriv j.1 f) := by
    unfold hasseDiffOp
    change Polynomial.taylorAlgHom a (A + ∑ j : Fin w, B j * Polynomial.hasseDeriv j.1 f) = _
    rw [map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    exact map_mul (Polynomial.taylorAlgHom a) _ _
  rw [ht_alg, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.taylor_coeff]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hrev := Finset.sum_range_reflect
    (fun i => (Polynomial.taylor a (B j)).coeff i *
      (Polynomial.taylor a (Polynomial.hasseDeriv j.1 f)).coeff (k - i)) (k + 1)
  rw [← hrev]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub1 : k + 1 - 1 - i = k - i := by omega
  have hsub2 : k - (k - i) = i := by omega
  rw [hsub1, hsub2, Polynomial.taylor_coeff, Polynomial.taylor_coeff, hasseDeriv_comp_eq,
    Polynomial.eval_smul, smul_eq_mul]
  ring

/-- Linearized Kopparty '15 interpolation functional at `(a, k)` given received jet oracle
`r : S → Fin s → F` (`1 ≤ w ≤ s`, `k ≤ s - w`). -/
noncomputable def koppartyInterpEval {F : Type} [CommRing F] {S : Finset F} {s w : Nat}
    (hw : w ≤ s) (r : S → Fin s → F) (a : S) (k : Fin (s - w + 1))
    (A : Polynomial F) (B : Fin w → Polynomial F) : F :=
  (Polynomial.hasseDeriv k.1 A).eval a.1 +
    ∑ j : Fin w, ∑ i ∈ (Finset.range (k.1 + 1)).attach,
      (Polynomial.hasseDeriv (k.1 - i.1) (B j)).eval a.1 *
        (Nat.choose (i.1 + j.1) j.1 : F) *
        r a ⟨i.1 + j.1, by
          have hi : i.1 ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)
          have hk : k.1 ≤ s - w := Nat.lt_succ_iff.mp k.2
          omega⟩

/-- Helper: assemble a univariate polynomial of degree `≤ D` from its `D + 1` coefficients. -/
noncomputable def polyOfFinCoeffs (F : Type) [CommSemiring F] (D : Nat) :
    (Fin (D + 1) → F) →ₗ[F] Polynomial F where
  toFun c := ∑ i : Fin (D + 1), Polynomial.monomial i.1 (c i)
  map_add' c₁ c₂ := by simp [map_add, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.smul_monomial, smul_eq_mul]

/-- Exact coefficient extraction for `polyOfFinCoeffs`. -/
theorem polyOfFinCoeffs_coeff {F : Type} [CommSemiring F] {D : Nat}
    (c : Fin (D + 1) → F) (n : Nat) :
    (polyOfFinCoeffs F D c).coeff n = if hn : n < D + 1 then c ⟨n, hn⟩ else 0 := by
  simp only [polyOfFinCoeffs, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  by_cases hn : n < D + 1
  · simp only [hn, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin (D + 1))]
    · simp
    · intro b _ hne
      have hne' : b.1 ≠ n := fun h => hne (Fin.ext h)
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp only [hn, ↓reduceDIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : b.1 ≠ n := fun h => hn (h ▸ b.2)
    simp [hne]

/-- `polyOfFinCoeffs` is injective. -/
theorem polyOfFinCoeffs_injective (F : Type) [CommSemiring F] (D : Nat) :
    Function.Injective (polyOfFinCoeffs F D) := by
  intro c₁ c₂ h
  funext i
  have hc := congrArg (fun p : Polynomial F => p.coeff i.1) h
  simpa only [polyOfFinCoeffs_coeff, i.2, ↓reduceDIte] using hc

/-- Every polynomial produced by `polyOfFinCoeffs F D` has `natDegree ≤ D`. -/
theorem polyOfFinCoeffs_natDegree_le {F : Type} [CommSemiring F] {D : Nat}
    (c : Fin (D + 1) → F) :
    (polyOfFinCoeffs F D c).natDegree ≤ D := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [polyOfFinCoeffs_coeff]
  have hnot : ¬ (n < D + 1) := by omega
  simp [hnot]

/-- **Kopparty '15 Step 1 — Existence of Interpolating Differential Operator (`kopparty15_interp_exists`):**
Whenever `S.card · (s - w + 1) < (D_A + 1) + w · (D_B + 1)` (`1 ≤ w ≤ s`), there exists a nonzero
tuple `(A, B)` with `A.natDegree ≤ D_A`, `∀ j, (B j).natDegree ≤ D_B`, satisfying
`koppartyInterpEval hw r a k A B = 0` for all `a ∈ S` and `k : Fin (s - w + 1)`. -/
theorem kopparty15_interp_exists {F : Type} [Field F] {S : Finset F} {s w D_A D_B : Nat}
    (hw : w ≤ s) (r : S → Fin s → F)
    (hdim : S.card * (s - w + 1) < (D_A + 1) + w * (D_B + 1)) :
    ∃ (A : Polynomial F) (B : Fin w → Polynomial F),
      (A ≠ 0 ∨ ∃ j : Fin w, B j ≠ 0) ∧
      A.natDegree ≤ D_A ∧ (∀ j : Fin w, (B j).natDegree ≤ D_B) ∧
      ∀ (a : S) (k : Fin (s - w + 1)), koppartyInterpEval hw r a k A B = 0 := by
  let Dom := (Fin (D_A + 1) → F) × (Fin w → Fin (D_B + 1) → F)
  let Cod := (S × Fin (s - w + 1)) → F
  let L : Dom →ₗ[F] Cod :=
    { toFun := fun p ak =>
        koppartyInterpEval hw r ak.1 ak.2 (polyOfFinCoeffs F D_A p.1)
          (fun j => polyOfFinCoeffs F D_B (p.2 j))
      map_add' := fun p q => by
        funext ⟨a, k⟩
        change koppartyInterpEval hw r a k (polyOfFinCoeffs F D_A (p.1 + q.1))
            (fun j => polyOfFinCoeffs F D_B (p.2 j + q.2 j)) =
          koppartyInterpEval hw r a k (polyOfFinCoeffs F D_A p.1)
            (fun j => polyOfFinCoeffs F D_B (p.2 j)) +
          koppartyInterpEval hw r a k (polyOfFinCoeffs F D_A q.1)
            (fun j => polyOfFinCoeffs F D_B (q.2 j))
        unfold koppartyInterpEval
        simp only [map_add, Polynomial.eval_add]
        have hsum :
            (∑ j : Fin w, ∑ i ∈ (Finset.range (k.1 + 1)).attach,
              ((Polynomial.hasseDeriv (k.1 - i.1) (polyOfFinCoeffs F D_B (p.2 j))).eval a.1 +
                (Polynomial.hasseDeriv (k.1 - i.1) (polyOfFinCoeffs F D_B (q.2 j))).eval a.1) *
                (Nat.choose (i.1 + j.1) j.1 : F) *
                r a ⟨i.1 + j.1, by
                  have hi : i.1 ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)
                  have hk : k.1 ≤ s - w := Nat.lt_succ_iff.mp k.2
                  omega⟩) =
            (∑ j : Fin w, ∑ i ∈ (Finset.range (k.1 + 1)).attach,
              (Polynomial.hasseDeriv (k.1 - i.1) (polyOfFinCoeffs F D_B (p.2 j))).eval a.1 *
                (Nat.choose (i.1 + j.1) j.1 : F) *
                r a ⟨i.1 + j.1, by
                  have hi : i.1 ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)
                  have hk : k.1 ≤ s - w := Nat.lt_succ_iff.mp k.2
                  omega⟩) +
            (∑ j : Fin w, ∑ i ∈ (Finset.range (k.1 + 1)).attach,
              (Polynomial.hasseDeriv (k.1 - i.1) (polyOfFinCoeffs F D_B (q.2 j))).eval a.1 *
                (Nat.choose (i.1 + j.1) j.1 : F) *
                r a ⟨i.1 + j.1, by
                  have hi : i.1 ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)
                  have hk : k.1 ≤ s - w := Nat.lt_succ_iff.mp k.2
                  omega⟩) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [hsum]; ring
      map_smul' := fun c p => by
        funext ⟨a, k⟩
        change koppartyInterpEval hw r a k (polyOfFinCoeffs F D_A (c • p.1))
            (fun j => polyOfFinCoeffs F D_B (c • p.2 j)) =
          c * koppartyInterpEval hw r a k (polyOfFinCoeffs F D_A p.1)
            (fun j => polyOfFinCoeffs F D_B (p.2 j))
        unfold koppartyInterpEval
        simp only [map_smul, Polynomial.eval_smul, smul_eq_mul]
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring }
  have hdom : Module.finrank F Dom = (D_A + 1) + w * (D_B + 1) := by
    dsimp only [Dom]
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp only [Module.finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcod : Module.finrank F Cod = S.card * (s - w + 1) := by
    dsimp only [Cod]
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hrange : Module.finrank F (LinearMap.range L) ≤ S.card * (s - w + 1) := by
    rw [← hcod]
    exact Submodule.finrank_le (LinearMap.range L)
  have hker_pos : 0 < Module.finrank F (LinearMap.ker L) := by omega
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨p, hp_ker, hp_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  refine ⟨polyOfFinCoeffs F D_A p.1, fun j => polyOfFinCoeffs F D_B (p.2 j), ?_,
    polyOfFinCoeffs_natDegree_le p.1, fun j => polyOfFinCoeffs_natDegree_le (p.2 j), ?_⟩
  · by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hA0, hB0⟩
    apply hp_ne
    apply Prod.ext
    · exact polyOfFinCoeffs_injective F D_A (by simpa using hA0)
    · funext j
      exact polyOfFinCoeffs_injective F D_B (by simpa using hB0 j)
  · intro a k
    have h0 := congrFun (LinearMap.mem_ker.mp hp_ker) (a, k)
    simpa [L] using h0

/-- **Kopparty '15 Step 2 — Close Codewords Solve the Differential Equation (`kopparty15_close_codeword_solves_ode`):**
If `(A, B)` satisfies the interpolation equations on `S`, and `f : Polynomial F` (`f.natDegree ≤ d`)
agrees with `r` in all `s` Hasse derivatives on a subset `Agree ⊆ S` with
`max D_A (D_B + d) < (s - w + 1) · Agree.card`, then `hasseDiffOp A B f = 0`. -/
theorem kopparty15_close_codeword_solves_ode {F : Type} [Field F] [DecidableEq F]
    {S : Finset F} {s w d D_A D_B : Nat} (hw : w ≤ s)
    (r : S → Fin s → F) {A : Polynomial F} {B : Fin w → Polynomial F}
    (hA : A.natDegree ≤ D_A) (hB : ∀ j : Fin w, (B j).natDegree ≤ D_B)
    (hinterp : ∀ (a : S) (k : Fin (s - w + 1)), koppartyInterpEval hw r a k A B = 0)
    {f : Polynomial F} (hf : f.natDegree ≤ d)
    (Agree : Finset F) (hAgree_sub : Agree ⊆ S)
    (hAgree_eq : ∀ (a : F) (ha : a ∈ Agree) (t : Fin s),
      (Polynomial.hasseDeriv t.1 f).eval a = r ⟨a, hAgree_sub ha⟩ t)
    (hdeg_lt : max D_A (D_B + d) < (s - w + 1) * Agree.card) :
    hasseDiffOp A B f = 0 := by
  by_contra hne
  let Q := hasseDiffOp A B f
  have hQ_deg : Q.natDegree ≤ max D_A (D_B + d) := by
    unfold Q hasseDiffOp
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans hA (le_max_left _ _)) ?_)
    refine le_trans (Polynomial.natDegree_sum_le Finset.univ _) ?_
    refine Finset.sup_le fun j _ => ?_
    have hmul := Polynomial.natDegree_mul_le (p := B j) (q := Polynomial.hasseDeriv j.1 f)
    have hhd : (Polynomial.hasseDeriv j.1 f).natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      rw [Polynomial.hasseDeriv_coeff]
      have h0 : f.coeff (n + j.1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, mul_zero]
    exact le_trans hmul (le_trans (Nat.add_le_add (hB j) hhd) (le_max_right _ _))
  -- At every `a ∈ Agree`, `Q` vanishes to order `≥ s - w + 1`.
  have hmult : ∀ a ∈ Agree, s - w + 1 ≤ Q.rootMultiplicity a := by
    intro a ha
    refine le_rootMultiplicity_of_hasseDeriv_zero hne fun k hk => ?_
    rw [hasseDeriv_hasseDiffOp_eval]
    have hmatch := hinterp ⟨a, hAgree_sub ha⟩ ⟨k, hk⟩
    rw [← hmatch]
    unfold koppartyInterpEval
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_attach (s := Finset.range (k + 1))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)
    have hlt_s : i.1 + j.1 < s := by omega
    rw [hAgree_eq a ha ⟨i.1 + j.1, hlt_s⟩]
  have hsum := univariate_sum_rootMultiplicity_le Q hne Agree
  have hlow : (s - w + 1) * Agree.card ≤ ∑ a ∈ Agree, Q.rootMultiplicity a := by
    calc (s - w + 1) * Agree.card
        = ∑ _a ∈ Agree, (s - w + 1) := by simp [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ a ∈ Agree, Q.rootMultiplicity a := Finset.sum_le_sum hmult
  omega

/-- Helper: `Polynomial.taylor α` commutes with `Polynomial.hasseDeriv j`. -/
private theorem taylor_hasseDeriv_comm {R : Type} [CommRing R] (α : R) (j : Nat)
    (f : Polynomial R) :
    Polynomial.taylor α (Polynomial.hasseDeriv j f) =
      Polynomial.hasseDeriv j (Polynomial.taylor α f) := by
  ext k
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_coeff, Polynomial.taylor_coeff,
    hasseDeriv_comp_eq, Polynomial.eval_smul, smul_eq_mul]

/-- Helper: `Nat.choose t j ≠ 0` in `F` whenever `j ≤ t ≤ d` and `ringChar F = 0 ∨ d < ringChar F`. -/
theorem choose_ne_zero_of_lt_char {F : Type} [Field F] {d t j : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F) (hjt : j ≤ t) (htd : t ≤ d) :
    (Nat.choose t j : F) ≠ 0 := by
  have hpos : 0 < Nat.choose t j := Nat.choose_pos hjt
  rcases hchar with h0 | hlt
  · have : CharP F 0 := h0 ▸ ringChar.charP F
    have : CharZero F := CharP.charP_to_charZero F
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  · intro hzero
    have hdvd : ringChar F ∣ Nat.choose t j :=
      (CharP.cast_eq_zero_iff F (ringChar F) (Nat.choose t j)).mp hzero
    have hprime : (ringChar F).Prime := by
      rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hz
      · exact hp
      · omega
    have hfac_dvd : ringChar F ∣ t.factorial := by
      have hmul := Nat.choose_mul_factorial_mul_factorial hjt
      have : Nat.choose t j ∣ t.factorial := ⟨j.factorial * (t - j).factorial, by
        rw [← hmul]; ring⟩
      exact dvd_trans hdvd this
    have hle : ringChar F ≤ t := by
      have hpf : ∀ n : Nat, ringChar F ∣ n.factorial → ringChar F ≤ n := by
        intro n
        induction n with
        | zero =>
            intro hd
            have hle1 : ringChar F ≤ 1 := Nat.le_of_dvd (by decide) hd
            have h2 := hprime.two_le
            omega
        | succ n ih =>
            intro hd
            rw [Nat.factorial_succ] at hd
            rcases hprime.dvd_mul.mp hd with h1 | h2
            · exact Nat.le_of_dvd (Nat.succ_pos n) h1
            · exact Nat.le_succ_of_le (ih h2)
      exact hpf t hfac_dvd
    omega

/-- **Kopparty '15 Step 3 — ODE Solution-Space Injectivity (`kopparty15_ode_solution_inj`):**
Let `j_top : Fin w` be the highest index with `B j_top ≠ 0` (`∀ j > j_top, B j = 0`), and suppose
`α : F` satisfies `(B j_top).eval α ≠ 0`. Under the characteristic guard
`ringChar F = 0 ∨ d < ringChar F`, two degree-`≤ d` solutions `f₁, f₂` of `hasseDiffOp A B f = 0`
whose shifted Taylor expansions `taylor α f₁` and `taylor α f₂` agree on coefficients
`0, ..., j_top - 1` MUST be equal (`f₁ = f₂`)! -/
theorem kopparty15_ode_solution_inj {F : Type} [Field F] {w d : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F)
    {A : Polynomial F} {B : Fin w → Polynomial F}
    (j_top : Fin w) (htop : ∀ j : Fin w, j_top < j → B j = 0)
    (α : F) (hα : (B j_top).eval α ≠ 0)
    {f₁ f₂ : Polynomial F} (hf₁ : f₁.natDegree ≤ d) (hf₂ : f₂.natDegree ≤ d)
    (hsol₁ : hasseDiffOp A B f₁ = 0) (hsol₂ : hasseDiffOp A B f₂ = 0)
    (hinit : ∀ i : Fin j_top.1, (Polynomial.taylor α f₁).coeff i.1 =
      (Polynomial.taylor α f₂).coeff i.1) :
    f₁ = f₂ := by
  let g := Polynomial.taylor α (f₁ - f₂)
  have hg_deg : g.natDegree ≤ d := by
    have hsub_deg : (f₁ - f₂).natDegree ≤ d :=
      le_trans (Polynomial.natDegree_sub_le f₁ f₂) (max_le hf₁ hf₂)
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [Polynomial.taylor_coeff]
    have h0 : Polynomial.hasseDeriv k (f₁ - f₂) = 0 := by
      ext n
      rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero]
      have : (f₁ - f₂).coeff (n + k) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [this, mul_zero]
    rw [h0, Polynomial.eval_zero]
  -- `g` satisfies the homogeneous shifted ODE `∑ j, (taylor α (B j)) * hasseDeriv j g = 0`.
  have hhom_ode : ∑ j : Fin w, Polynomial.taylor α (B j) * Polynomial.hasseDeriv j.1 g = 0 := by
    have hsub_ode : ∑ j : Fin w, B j * Polynomial.hasseDeriv j.1 (f₁ - f₂) = 0 := by
      have hdiff : hasseDiffOp A B f₁ - hasseDiffOp A B f₂ = 0 := by rw [hsol₁, hsol₂, sub_self]
      unfold hasseDiffOp at hdiff
      have hsimp : (A + ∑ j : Fin w, B j * Polynomial.hasseDeriv j.1 f₁) -
          (A + ∑ j : Fin w, B j * Polynomial.hasseDeriv j.1 f₂) =
          ∑ j : Fin w, B j * Polynomial.hasseDeriv j.1 (f₁ - f₂) := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sub, mul_sub]
      rwa [hsimp] at hdiff
    have ht0 : Polynomial.taylorAlgHom α (∑ j : Fin w, B j * Polynomial.hasseDeriv j.1 (f₁ - f₂)) = 0 := by
      rw [hsub_ode, map_zero]
    rw [map_sum] at ht0
    have hcongr :
        (∑ j : Fin w, Polynomial.taylorAlgHom α (B j * Polynomial.hasseDeriv j.1 (f₁ - f₂))) =
        ∑ j : Fin w, Polynomial.taylor α (B j) * Polynomial.hasseDeriv j.1 g := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      change Polynomial.taylor α (B j) * Polynomial.taylor α (Polynomial.hasseDeriv j.1 (f₁ - f₂)) = _
      rw [taylor_hasseDeriv_comm]
    rwa [← hcongr]
  -- Prove `g.coeff t = 0` for all `t : Nat` by strong induction on `t`.
  have hg_coeff_zero : ∀ t : Nat, g.coeff t = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
        by_cases hlt : t < j_top.1
        · dsimp only [g]
          rw [map_sub, Polynomial.coeff_sub, hinit ⟨t, hlt⟩, sub_self]
        · by_cases htd : d < t
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg_deg htd)
          · -- Extract coefficient `k := t - j_top.1` of `hhom_ode`.
            let k := t - j_top.1
            have hk_add : k + j_top.1 = t := by omega
            have hck := congrArg (fun p : Polynomial F => p.coeff k) hhom_ode
            rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hck
            -- Every term `j ≠ j_top` contributes `0` at coeff `k`:
            -- if `j > j_top`, `B j = 0`; if `j < j_top`, all `q + j < t` vanish by `ih`!
            have hother : ∀ j : Fin w, j ≠ j_top →
                (Polynomial.taylor α (B j) * Polynomial.hasseDeriv j.1 g).coeff k = 0 := by
              intro j hne
              rcases lt_or_gt_of_ne hne with hjlt | hjgt
              · rw [Polynomial.coeff_mul]
                refine Finset.sum_eq_zero fun pq hpq => ?_
                have hsum_k : pq.1 + pq.2 = k := Finset.mem_antidiagonal.mp hpq
                rw [Polynomial.hasseDeriv_coeff]
                have hlt_t : pq.2 + j.1 < t := by
                  have : j.1 < j_top.1 := hjlt
                  omega
                rw [ih (pq.2 + j.1) hlt_t, mul_zero, mul_zero]
              · rw [htop j hjgt, map_zero, zero_mul, Polynomial.coeff_zero]
            rw [Finset.sum_eq_single j_top (fun j _ hne => hother j hne)
              (fun hnot => absurd (Finset.mem_univ j_top) hnot)] at hck
            -- Split the `j_top` convolution sum: only `(0, k)` can be nonzero!
            rw [Polynomial.coeff_mul] at hck
            have hconv :
                (∑ pq ∈ Finset.antidiagonal k,
                  (Polynomial.taylor α (B j_top)).coeff pq.1 *
                    (Polynomial.hasseDeriv j_top.1 g).coeff pq.2) =
                (Polynomial.taylor α (B j_top)).coeff 0 *
                  (Polynomial.hasseDeriv j_top.1 g).coeff k := by
              rw [Finset.sum_eq_single (0, k)]
              · intro pq hpq hne
                have hsum_k : pq.1 + pq.2 = k := Finset.mem_antidiagonal.mp hpq
                have hq_lt : pq.2 < k := by
                  by_contra hge
                  apply hne
                  apply Prod.ext <;> omega
                rw [Polynomial.hasseDeriv_coeff, ih (pq.2 + j_top.1) (by omega),
                  mul_zero, mul_zero]
              · intro hnot
                exact absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add k)) hnot
            rw [hconv, Polynomial.taylor_coeff_zero, Polynomial.hasseDeriv_coeff, hk_add] at hck
            have hch_ne : (Nat.choose t j_top.1 : F) ≠ 0 :=
              choose_ne_zero_of_lt_char hchar (by omega) (by omega)
            have hprod_ne : (B j_top).eval α * (Nat.choose t j_top.1 : F) ≠ 0 :=
              mul_ne_zero hα hch_ne
            have hmul0 : ((B j_top).eval α * (Nat.choose t j_top.1 : F)) * g.coeff t = 0 := by
              simpa [mul_assoc] using hck
            exact (mul_eq_zero.mp hmul0).resolve_left hprod_ne
  have hg0 : g = 0 := by ext t; exact hg_coeff_zero t
  -- Invert `Polynomial.taylor α`: `f₁ - f₂ = (taylor α (f₁ - f₂)).comp (X - C α) = 0`.
  have hsub0 : f₁ - f₂ = 0 := by
    have hinv : f₁ - f₂ = g.comp (Polynomial.X - Polynomial.C α) := by
      dsimp only [g]
      rw [Polynomial.taylor_apply, Polynomial.comp_assoc]
      simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [hinv, hg0, Polynomial.zero_comp]
  exact sub_eq_zero.mp hsub0

/-- **Kopparty '15 Finite-Field List-Size Bound (`kopparty15_finite_list_size_le`):**
Over any finite field `F` of size `q` satisfying `D_B < q` and `d < ringChar F` (where `B ≠ 0`),
the set of degree-`≤ d` solutions to `hasseDiffOp A B f = 0` has cardinality at most
`q ^ (w - 1)`! -/
theorem kopparty15_finite_list_size_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {w d D_B : Nat} (hDB : D_B < Fintype.card F) (hchar : ringChar F = 0 ∨ d < ringChar F)
    {A : Polynomial F} {B : Fin w → Polynomial F}
    (hB_deg : ∀ j : Fin w, (B j).natDegree ≤ D_B)
    (hB_ne : ∃ j : Fin w, B j ≠ 0)
    (L : Finset (Polynomial F))
    (hL : ∀ f ∈ L, f.natDegree ≤ d ∧ hasseDiffOp A B f = 0) :
    L.card ≤ (Fintype.card F) ^ (w - 1) := by
  -- Pick the maximal index `j_top : Fin w` with `B j_top ≠ 0`.
  classical
  let nz : Finset (Fin w) := Finset.univ.filter (fun j => B j ≠ 0)
  have hnz_ne : nz.Nonempty := by
    rcases hB_ne with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j_top : Fin w := nz.max' hnz_ne
  have hj_ne : B j_top ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem nz hnz_ne)).2
  have htop : ∀ j : Fin w, j_top < j → B j = 0 := by
    intro j hgt
    by_contra hbj
    have hle : j ≤ j_top := Finset.le_max' nz j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbj⟩)
    exact not_lt_of_ge hle hgt
  -- Since `(B j_top).natDegree ≤ D_B < Fintype.card F`, there exists `α : F` with `(B j_top).eval α ≠ 0`.
  have hex_α : ∃ α : F, (B j_top).eval α ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum := univariate_sum_rootMultiplicity_le (B j_top) hj_ne (Finset.univ : Finset F)
    have hlow : Fintype.card F ≤ ∑ a : F, (B j_top).rootMultiplicity a := by
      calc Fintype.card F = ∑ _a : F, 1 := by simp
        _ ≤ ∑ a : F, (B j_top).rootMultiplicity a :=
            Finset.sum_le_sum fun a _ => (Polynomial.rootMultiplicity_pos hj_ne).mpr (hall a)
    have hdeg := hB_deg j_top
    omega
  obtain ⟨α, hα⟩ := hex_α
  -- Inject `L` into `Fin j_top.1 → F` via `f ↦ (i ↦ (taylor α f).coeff i)`.
  let proj : Polynomial F → (Fin j_top.1 → F) := fun f i => (Polynomial.taylor α f).coeff i.1
  have hinj : Set.InjOn proj (L : Set (Polynomial F)) := by
    intro f₁ hf₁ f₂ hf₂ heq
    have h1 := hL f₁ hf₁
    have h2 := hL f₂ hf₂
    exact kopparty15_ode_solution_inj hchar j_top htop α hα h1.1 h2.1 h1.2 h2.2
      (fun i => congrFun heq i)
  have hle_j : L.card ≤ (Fintype.card F) ^ j_top.1 := by
    calc L.card = (L.image proj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin j_top.1 → F)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = (Fintype.card F) ^ j_top.1 := by simp [Fintype.card_fun, Fintype.card_fin]
  have hj_le : j_top.1 ≤ w - 1 := by omega
  exact le_trans hle_j (Nat.pow_le_pow_right Fintype.card_pos hj_le)

/-- **Kopparty '15 Decoding Radius Strictly Beats Half the Minimum Distance (`kopparty15_beats_half_min_dist`):**
For any rate `0 < R < 1` and ODE order `w ≥ 2`, the asymptotic Kopparty '15 list-decoding radius
`1 - (w / (w + 1)) * R - 1 / (w + 1) = (w / (w + 1)) * (1 - R)` strictly exceeds half the
minimum distance `(1 - R) / 2` (and approaches capacity `1 - R` as `w → ∞`). -/
theorem kopparty15_beats_half_min_dist {R : ℚ} (hR : R < 1) {w : Nat} (hw : 2 ≤ w) :
    (1 - R) / 2 < ((w : ℚ) / ((w + 1 : Nat) : ℚ)) * (1 - R) := by
  have h1R : 0 < 1 - R := by linarith
  have hw_pos : (0 : ℚ) < ((w + 1 : Nat) : ℚ) := by positivity
  have hfrac : (1 / 2 : ℚ) < (w : ℚ) / ((w + 1 : Nat) : ℚ) := by
    rw [div_lt_div_iff₀ (by norm_num) hw_pos]
    have hnat : w + 1 < 2 * w := by omega
    have hcast : ((w + 1 : Nat) : ℚ) < (2 : ℚ) * (w : ℚ) := by exact_mod_cast hnat
    linarith
  nlinarith

/-- **Characteristic-`p` ODE Kernel-Blowup Guard (`kopparty15_char2_ode_kernel_guard`):**
Over `𝔽₂ = ZMod 2`, when `d = 2 ≥ char(𝔽₂) = 2` and `w = 2`, the order-`1` Hasse differential
equation `hasseDeriv 1 f = 0` (`A = 0, B = ![0, 1]`) has `4 > 2^(w - 1) = 2` distinct degree-`≤ 2`
solutions (`0, 1, X^2, 1 + X^2`), proving necessity of the `d < char(F)` guard in `Kopparty '15`. -/
theorem kopparty15_char2_ode_kernel_guard :
    let A : Polynomial (ZMod 2) := 0
    let B : Fin 2 → Polynomial (ZMod 2) := ![0, 1]
    let sols : List (Polynomial (ZMod 2)) :=
      [0, 1, Polynomial.X ^ 2, 1 + Polynomial.X ^ 2]
    sols.Nodup ∧ sols.length = 4 ∧ 2 ^ (2 - 1) < sols.length ∧
    ∀ f ∈ sols, f.natDegree ≤ 2 ∧ hasseDiffOp A B f = 0 := by
  intro A B sols
  have hX2_deriv : Polynomial.hasseDeriv 1 (Polynomial.X ^ 2 : Polynomial (ZMod 2)) = 0 := by
    ext n
    rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero, Polynomial.coeff_X_pow]
    by_cases h : n + 1 = 2
    · have hn : n = 1 := by omega
      subst hn
      have h2 : (Nat.choose 2 1 : ZMod 2) = 0 := by decide
      rw [show (1 + 1 : Nat) = 2 from rfl, h2, zero_mul]
    · simp [h]
  have h1_deriv : Polynomial.hasseDeriv 1 (1 : Polynomial (ZMod 2)) = 0 := by
    ext n
    rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero, Polynomial.coeff_one]
    have hne : 0 ≠ n + 1 := by omega
    simp [hne]
  have hop : ∀ f : Polynomial (ZMod 2), hasseDiffOp A B f = Polynomial.hasseDeriv 1 f := by
    intro f
    simp [hasseDiffOp, A, B, Fin.sum_univ_two]
  have hdegX2 : (Polynomial.X ^ 2 : Polynomial (ZMod 2)).natDegree ≤ 2 := by
    simp
  have hdeg1X2 : (1 + Polynomial.X ^ 2 : Polynomial (ZMod 2)).natDegree ≤ 2 :=
    le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) hdegX2)
  refine ⟨?_, rfl, by decide, ?_⟩
  · -- Pairwise distinctness via coefficients `0` and `2`:
    have h01 : (0 : Polynomial (ZMod 2)) ≠ 1 := zero_ne_one
    have h02 : (0 : Polynomial (ZMod 2)) ≠ Polynomial.X ^ 2 := by
      intro h; have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 2) h; simp at this
    have h03 : (0 : Polynomial (ZMod 2)) ≠ 1 + Polynomial.X ^ 2 := by
      intro h; have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) h; simp at this
    have h12 : (1 : Polynomial (ZMod 2)) ≠ Polynomial.X ^ 2 := by
      intro h; have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) h; simp at this
    have h13 : (1 : Polynomial (ZMod 2)) ≠ 1 + Polynomial.X ^ 2 := by
      intro h; have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 2) h; simp at this
    have h23 : (Polynomial.X ^ 2 : Polynomial (ZMod 2)) ≠ 1 + Polynomial.X ^ 2 := by
      intro h; have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) h; simp at this
    simp [sols, h01, h02, h03, h12, h13, h23]
  · intro f hf
    simp only [sols, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨by simp, by rw [hop, map_zero]⟩
    · exact ⟨by simp, by rw [hop, h1_deriv]⟩
    · exact ⟨hdegX2, by rw [hop, hX2_deriv]⟩
    · exact ⟨hdeg1X2, by rw [hop, map_add, h1_deriv, hX2_deriv, add_zero]⟩

end Kopparty15ListDecoding

/-! ## Section 3: `KMRS '17` Sub-Polynomial `O(n^ε)`-Query High-Rate `LCC`/`LTC` Interface -/

section KMRS17Interface

/-- Rational spectral expander-mixing specification for a `D`-regular bipartite graph on `N` left
and `N` right vertices with second eigenvalue bound `λ ≥ 0` (expressed purely over `ℚ`). -/
structure BipartiteExpanderSpec where
  -- Number of vertices on each side (`N ≥ 1`).
  N : Nat
  -- Regular degree (`D ≥ 1`).
  D : Nat
  -- Spectral expansion parameter `λ ≥ 0`.
  lam : ℚ
  -- Positivity of block length `N`.
  hN : 1 ≤ N
  -- Positivity of degree `D`.
  hD : 1 ≤ D
  -- Nonnegativity of spectral parameter `λ`.
  hlam : 0 ≤ lam

/-- **Alon–Edmonds–Luby (`AEL`) Distance Amplification Step (`kmrs17_ael_distance_amplification`):**
In `KMRS '17`, folding an outer high-rate code of relative distance `δ₀ > 0` with an inner code of
relative distance `δ_in` across a `D`-regular bipartite expander `(N, D, λ)` yields a folded
codeword support `T` (`|T| = t`) such that whenever a left error set `S` (`|S| = s ≥ δ₀ · N`)
triggers at least `δ_in · D · s` edges into `T` and expander mixing holds in exact rational form
`e(S, T) ≤ (D / N) · s · t + λ · √(s · t)` (squared witness `e(S, T) - (D / N) s t ≤ λ · u` with
`u^2 = s · t` or simply `e · N ≤ D · s · t + λ · N · s · √(t/s)`), we obtain the exact rational
distance bound `δ_in - (λ / D) / δ₀ ≤ t / N` (and in fact `δ_in - λ / (D · √(δ₀))` — proved here
in the clean unconditional form `(δ_in - (λ / D) / δ₀) · N ≤ t` whenever
`e(S, T) ≤ (D / N) · s · t + λ · N`)! -/
theorem kmrs17_ael_distance_amplification (G : BipartiteExpanderSpec)
    {δ₀ δ_in : ℚ} (hδ₀ : 0 < δ₀)
    {s t e : ℚ} (hs : δ₀ * (G.N : ℚ) ≤ s) (_ht : 0 ≤ t)
    (hinner : δ_in * (G.D : ℚ) * s ≤ e)
    (hmix : e ≤ ((G.D : ℚ) / (G.N : ℚ)) * s * t + G.lam * (G.N : ℚ)) :
    δ_in - (G.lam / (G.D : ℚ)) / δ₀ ≤ t / (G.N : ℚ) := by
  have hN_pos : (0 : ℚ) < (G.N : ℚ) := by exact_mod_cast G.hN
  have hD_pos : (0 : ℚ) < (G.D : ℚ) := by exact_mod_cast G.hD
  have hs_pos : 0 < s := lt_of_lt_of_le (mul_pos hδ₀ hN_pos) hs
  have hchain : δ_in * (G.D : ℚ) * s ≤ ((G.D : ℚ) / (G.N : ℚ)) * s * t + G.lam * (G.N : ℚ) :=
    le_trans hinner hmix
  -- Divide both sides by `D * s > 0`:
  have hDs_pos : 0 < (G.D : ℚ) * s := mul_pos hD_pos hs_pos
  have hdiv : δ_in ≤ t / (G.N : ℚ) + G.lam * (G.N : ℚ) / ((G.D : ℚ) * s) := by
    rw [← mul_le_mul_iff_right₀ hDs_pos]
    have hL : (G.D : ℚ) * s * δ_in = δ_in * (G.D : ℚ) * s := by ring
    have hR : (G.D : ℚ) * s * (t / (G.N : ℚ) + G.lam * (G.N : ℚ) / ((G.D : ℚ) * s)) =
        ((G.D : ℚ) / (G.N : ℚ)) * s * t + G.lam * (G.N : ℚ) := by
      field_simp
    rw [hL, hR]
    exact hchain
  -- Bound `G.lam * N / (D * s) ≤ (G.lam / D) / δ₀` since `δ₀ * N ≤ s`:
  have hlam_le : G.lam * (G.N : ℚ) / ((G.D : ℚ) * s) ≤ (G.lam / (G.D : ℚ)) / δ₀ := by
    have hden1 : 0 < (G.D : ℚ) * s := hDs_pos
    have hden2 : 0 < (G.D : ℚ) * δ₀ := mul_pos hD_pos hδ₀
    rw [div_div, div_le_div_iff₀ hden1 hden2]
    have h1 : G.lam * (G.N : ℚ) * ((G.D : ℚ) * δ₀) = G.lam * (G.D : ℚ) * (δ₀ * (G.N : ℚ)) := by ring
    have h2 : G.lam * ((G.D : ℚ) * s) = G.lam * (G.D : ℚ) * s := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hs (mul_nonneg G.hlam (le_of_lt hD_pos))
  linarith

/-- Quantitative parameter interface for a high-rate locally correctable / locally testable code
family (`KMRS '17`), recording block length `N`, rate `R`, relative distance `δ`, query count `Q`,
and the explicit sub-polynomial query exponent `m` (`Q^m ≤ C · N`). -/
structure HighRateSubpolyLCCSpec where
  -- Block length `N`.
  blockLen : Nat
  -- Dimension `m ≥ 1` governing the `O(N^{1/m})` query exponent.
  dim : Nat
  -- Field size `q`.
  fieldSize : Nat
  -- Query count `Q`.
  queries : Nat
  -- Rational code rate `R`.
  rate : ℚ
  -- Rational relative minimum distance `δ`.
  relDist : ℚ
  -- Positivity of dimension `m`.
  hdim : 1 ≤ dim
  -- High-rate witness `R > 1 / 2`.
  hrate : (1 / 2 : ℚ) < rate
  -- Positive relative distance `δ > 0`.
  hdist : 0 < relDist
  -- Sub-polynomial query scaling `queries^m ≤ s^m · N` (here `Q = s · (q - 1) ≤ s · N^{1/m}`).
  hquery_scale : ∃ coeff : Nat, 1 ≤ coeff ∧ queries ^ dim ≤ coeff ^ dim * blockLen

/-- **`KMRS '17` Sub-Polynomial `O(N^{1/m})`-Query High-Rate Interface (`kmrs17_subpoly_query_high_rate_interface`):**
For every dimension `m ≥ 1`, instantiating `Mult_q(m, d, s)` from `multCodeRate_exceeds_half_any_m`
produces a `HighRateSubpolyLCCSpec` with rate `R > 1 / 2`, positive relative distance
`δ = 1 - d / (s · q) > 0`, and `Q = s · (q - 1)` queries satisfying `Q^m ≤ s^m · N` (i.e.,
`Q = O_m(N^{1/m})`, arbitrarily small polynomial exponent `ε = 1 / m`, breaking the `O(1)`-query
exponential length wall). -/
theorem kmrs17_subpoly_query_high_rate_interface (m : Nat) (hm : 1 ≤ m) :
    ∃ spec : HighRateSubpolyLCCSpec, spec.dim = m := by
  obtain ⟨q, d, s, hq2, hs1, hguard, hrate⟩ := multCodeRate_exceeds_half_any_m m hm
  have hdist_pos : (0 : ℚ) < 1 - (d : ℚ) / ((s * q : Nat) : ℚ) := by
    have hsq_pos : (0 : ℚ) < ((s * q : Nat) : ℚ) := by
      have : 0 < s * q := Nat.mul_pos hs1 (by omega)
      exact_mod_cast this
    rw [sub_pos, div_lt_one hsq_pos]
    exact_mod_cast hguard
  refine ⟨{
    blockLen := q ^ m
    dim := m
    fieldSize := q
    queries := s * (q - 1)
    rate := multCodeRate q m d s
    relDist := 1 - (d : ℚ) / ((s * q : Nat) : ℚ)
    hdim := hm
    hrate := hrate
    hdist := hdist_pos
    hquery_scale := ⟨s, hs1, by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left (s ^ m) (Nat.pow_le_pow_left (Nat.sub_le q 1) m)⟩
  }, rfl⟩

/-- Concrete `decide`-verified `KSY '14` bivariate punctured-line witness on `Mult_{𝔽₅}(2, 11, 3)`:
`d = 11 < 3 · (5 - 1) = 12` (punctured-line unique-decoding guard), rate `78 / 150 = 13 / 25 > 1 / 2`,
and invertible `3 × 3` Vandermonde slope system over `ZMod 5` with slopes `0, 1, 2` recovering
the order-`2` directional coefficients `(2, 4, 3)` from the 3 line evaluations `(2, 4, 2)`. -/
theorem decide_ksy14_f5_punctured_line_witness :
    -- (1) Punctured-line guard `d = 11 < 3 · (5 - 1)` and high rate `78 / 150 > 1 / 2`:
    (11 < 3 * (5 - 1) ∧ Nat.choose (11 + 2) 2 = 78 ∧
      Nat.choose (3 + 2 - 1) 2 * 5 ^ 2 = 150 ∧ 2 * 78 > 150) ∧
    -- (2) Exact Vandermonde recovery of `[a₂₀, a₁₁, a₀₂] = [2, 4, 3] ∈ (ZMod 5)^3` from slopes `0, 1, 2`:
    (let a20 : ZMod 5 := 2
     let a11 : ZMod 5 := 4
     let a02 : ZMod 5 := 3
     let evalDir : ZMod 5 → ZMod 5 := fun c => a20 + a11 * c + a02 * c ^ 2
     evalDir 0 = 2 ∧ evalDir 1 = 4 ∧ evalDir 2 = 2 ∧
     -- Unique solution check over all `5^3 = 125` triples in `(ZMod 5)^3`:
     (Finset.univ.filter (fun t : ZMod 5 × ZMod 5 × ZMod 5 =>
       t.1 = 2 ∧ t.1 + t.2.1 + t.2.2 = 4 ∧ t.1 + 2 * t.2.1 + 4 * t.2.2 = 2)).card = 1) := by
  decide

end KMRS17Interface

end PNP.KSY14LocalDecodingAndKopparty15ListDec
