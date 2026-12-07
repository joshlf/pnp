/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Gal01SelfAvoidingAndCriticalCore
import PNP.StronglyExpMonotoneSpanAtlas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Prime.Basic

/-!
# Unconditional Explicit Superpolynomial Monotone Span Program Lower Bounds Over Every Field

This module constructs an explicit, 100% elementary monotone Boolean function family
`gal01ExplicitFn (n : Nat) : Assignment n → Bool` and proves unconditionally over **every** field
`F` (arbitrary characteristic) that its monotone span program size grows superpolynomially in `n`
(at rate `n^{Ω(log n / log log n)}`), together with immediate corollaries for linear
secret-sharing schemes, monotone formulas, monotone symmetric branching programs, and an explicit
characteristic-`2` versus odd/zero characteristic separation:

1. **Explicit Symplectic Lagrangian Family `LG(c, 2c; 𝔽_q)` (Section 1):**
   For `1 ≤ c` and any prime `q > c`, we consider the `2c`-dimensional symplectic vector space
   `SympPt c q := (Fin c → ZMod q) × (Fin c → ZMod q)` of size `n = q^{2c}` equipped with the
   standard symplectic form `ω((x, y), (x', y')) = ∑ j, (x j * y' j - y j * x' j)`. Each symmetric
   `c × c` matrix `A` over `𝔽_q` defines a nonzero graph-Lagrangian set
   `H_A = {(x, A x) | x ≠ 0}` of size `q^c - 1` with `c`-element basis core
   `D(H_A) = {(e_j, A e_j) | j : Fin c}`. Using only elementary coordinate counting (no character
   sums or Weil bounds), every `t ∉ H_B` with `t.1 ≠ 0` has at most `q^{c - 1} - 1` orthogonal
   nonzero vectors in `H_B`; since `c < q`, a union of at most `c` hyperplanes cannot cover
   `H_B`. Hence the `q^{c(c+1)/2}` Lagrangian sets form a **self-avoiding family** on `q^{2c}`
   variables (`lagrangianFamily_isSelfAvoiding`), forcing
   `q ^ (c * (c + 1) / 2) ≤ minMSPSize F (lagrangianFn c q)` and
   `n ^ (c + 1) ≤ (minMSPSize F (lagrangianFn c q)) ^ 4` over **every** field `F`
   (`lagrangianFn_msp_lb`, `lagrangianFn_msp_lb_pow4`).

2. **Explicit Indexed Family `gal01ExplicitFn n` & Superpolynomial Lower Bound (Section 2):**
   Using Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), for every `n : Nat` we pick
   the largest `c` with `(2 * c) ^ (2 * c) ≤ n` and the least prime `q` with `c < q ≤ 2 * c`, and
   pad `lagrangianFn c q` from `q ^ (2 * c) ≤ n` variables to `n` variables. We prove that
   `gal01ExplicitFn n` is a valid monotone access structure (`gal01ExplicitFn_isValidAccessStructure`)
   and satisfies the unconditional superpolynomial lower bound
   `∀ d : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, n ^ d < minMSPSize F (gal01ExplicitFn n)` over **every**
   field `F` (`gal01_explicit_superpoly_msp_lb`), with explicit threshold
   `n₀ = (2 * (8 * d + 1)) ^ (2 * (8 * d + 1))` and exact asymptotic exponent
   `Ω(log n / log log n)`.

3. **Immediate Unconditional Corollaries (Section 3):**
   - Superpolynomial **Linear Secret-Sharing Scheme (`LSSS`)** total share-size lower bound over
     every field `F` (`gal01_explicit_superpoly_lsss_lb`),
   - Superpolynomial **Monotone Formula** leaf-size and super-logarithmic **Monotone `NC¹`** depth
     lower bounds (`gal01_explicit_superpoly_formula_lb`, `gal01_explicit_formula_depth_lb`),
   - Superpolynomial **Monotone Symmetric Branching Program (`mSBP`)** lower bound
     (`gal01_explicit_superpoly_msbp_lb`).

4. **Field-Characteristic Contrast (Section 4):**
   - Proves an unconditional exact characteristic-`2` versus characteristic-`≠ 2` separation on the
     6-variable **Fano matroid access structure** `fanoAccessFn : Assignment 6 → Bool`:
     `minMSPSize F fanoAccessFn = 6` whenever `(2 : F) = 0`, whereas
     `7 ≤ minMSPSize F fanoAccessFn` whenever `(2 : F) ≠ 0`
     (`fano_char2_vs_odd_char_separation`).
   - Contrasts our all-field unconditional superpolynomial bound with published
     `PNP.StronglyExpMonotoneSpanAtlas.explicit_expander_lifted_tseitin` (linear `𝔽₂`-MSP size vs.
     linear Nullstellensatz degree lower bound over fields of characteristic `≠ 2`).

## References

- Anna Gál, *A characterization of span program size and improved lower bounds for monotone span
  programs*, Computational Complexity 10(4):277–296, 2001, `doi:10.1007/s000370100001`.
- Amos Beimel, Anna Gál, and Mike Paterson, *Lower bounds for monotone span programs*, FOCS 1995,
  674–681, `doi:10.1109/sfcs.1995.492669`.
- László Babai, Anna Gál, and Avi Wigderson, *Superpolynomial lower bounds for monotone span
  programs*, Combinatorica 19(3):301–319, 1999, `doi:10.1007/s004930050058`.
-/

namespace PNP.Gal01SuperpolyMonoSpanLBTheorem

open scoped BigOperators
open PNP.FiniteSearch
open PNP.GKRSTFNPBlackBoxAndMonotoneSeps (MonotoneSpanProgram mspAccepts mspRejects_of_dual)
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula)
open PNP.MonotoneSpanProgramAndKWCore (IsMonotoneFn MSPComputes varLeaves
  exists_dual_of_not_mspAccepts formula_lb_of_msp_lb varLeaves_le_two_pow_depth)
open PNP.Gal01SpanSizeCharCore (minMSPSize minLSSSSize IsValidAccessStructure
  minMSPSize_le_of_computes le_minMSPSize_of_lb minLSSSSize_eq_minMSPSize
  MonoSymmetricBP msbp_lb_of_msp_lb)
open PNP.Gal01SelfAvoidingAndCriticalCore (chi chi_eq_true_iff chi_eq_false_iff
  fnOfFamily fnOfFamily_isMonotone fnOfFamily_isValidAccessStructure
  IsSelfAvoiding selfAvoiding_msp_lb graph_clique_selfAvoiding)

/-! ## Section 1: Explicit Symplectic Lagrangian Family `LG(c, 2c; 𝔽_q)` -/

section SymplecticLagrangian

/-- Point of the `2c`-dimensional symplectic vector space over `𝔽_q = ZMod q`. -/
abbrev SympPt (c q : Nat) : Type :=
  (Fin c → ZMod q) × (Fin c → ZMod q)

/-- Standard non-degenerate symplectic bilinear form on `SympPt c q`:
`ω((x, y), (x', y')) = ∑ j, (x j * y' j - y j * x' j)`. -/
def sympForm {c q : Nat} (p₁ p₂ : SympPt c q) : ZMod q :=
  ∑ j : Fin c, (p₁.1 j * p₂.2 j - p₁.2 j * p₂.1 j)

/-- Upper-triangular index pairs `(i, j)` with `i.val ≤ j.val` in `Fin c × Fin c`. -/
abbrev UpperIdx (c : Nat) : Type :=
  {p : Fin c × Fin c // p.1.val ≤ p.2.val}

/-- Exact count of upper-triangular pairs: `Fintype.card (UpperIdx c) = c * (c + 1) / 2`. -/
theorem card_upperIdx (c : Nat) : Fintype.card (UpperIdx c) = c * (c + 1) / 2 := by
  classical
  let sLe : Finset (Fin c × Fin c) := Finset.univ.filter fun p => p.1.val ≤ p.2.val
  let sGe : Finset (Fin c × Fin c) := Finset.univ.filter fun p => p.2.val ≤ p.1.val
  have hcard_le : Fintype.card (UpperIdx c) = sLe.card := by
    rw [Fintype.card_subtype]
  have hsymm : sGe.card = sLe.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [sGe, sLe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; cases p₁; cases p₂; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [sGe, sLe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
  have hunion : sLe ∪ sGe = Finset.univ := by
    ext p
    simp only [sLe, sGe, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Nat.le_total p.1.val p.2.val
  have hinter : sLe ∩ sGe = Finset.univ.image (fun i : Fin c => (i, i)) := by
    ext p
    simp only [sLe, sGe, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨p.1, Prod.ext rfl (Fin.ext (Nat.le_antisymm h1 h2))⟩
    · rintro ⟨i, rfl⟩
      exact ⟨le_rfl, le_rfl⟩
  have hdiag : (sLe ∩ sGe).card = c := by
    rw [hinter, Finset.card_image_of_injective]
    · simp
    · intro i j h; exact (Prod.mk.inj h).1
  have hsum := Finset.card_union_add_card_inter sLe sGe
  rw [hunion, hdiag, hsymm, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsum
  have h2 : 2 * sLe.card = c * (c + 1) := by
    have : c * c + c = c * (c + 1) := by ring
    omega
  rw [hcard_le]
  omega

/-- Symmetric `c × c` matrix over `ZMod q` determined by its upper-triangular entries
`a : UpperIdx c → ZMod q`. -/
def symMatOfUpper {c q : Nat} (a : UpperIdx c → ZMod q) : Matrix (Fin c) (Fin c) (ZMod q) :=
  Matrix.of fun i j => if h : i.val ≤ j.val then a ⟨(i, j), h⟩ else a ⟨(j, i), Nat.le_of_not_ge h⟩

/-- `symMatOfUpper a` is symmetric: entry `(i, j)` equals entry `(j, i)`. -/
theorem symMatOfUpper_symm {c q : Nat} (a : UpperIdx c → ZMod q) (i j : Fin c) :
    symMatOfUpper a i j = symMatOfUpper a j i := by
  unfold symMatOfUpper
  simp only [Matrix.of_apply]
  by_cases h1 : i.val ≤ j.val
  · by_cases h2 : j.val ≤ i.val
    · have hij : i = j := Fin.ext (Nat.le_antisymm h1 h2)
      subst hij
      simp
    · simp [h1, h2]
  · have h2 : j.val ≤ i.val := by omega
    simp [h1, h2]

/-- The upper-triangular parameterization `symMatOfUpper` is injective. -/
theorem symMatOfUpper_injective {c q : Nat} :
    Function.Injective (symMatOfUpper (c := c) (q := q)) := by
  intro a b hab
  funext idx
  have h := congrFun (congrFun hab idx.1.1) idx.1.2
  simp only [symMatOfUpper, Matrix.of_apply, idx.2, ↓reduceDIte] at h
  exact h

/-- Symmetry of `symMatOfUpper a` implies `∑ j, (A x) j * y j = ∑ j, x j * (A y) j`. -/
theorem symMatOfUpper_mulVec_dot {c q : Nat} (a : UpperIdx c → ZMod q)
    (x y : Fin c → ZMod q) :
    (∑ j : Fin c, (symMatOfUpper a).mulVec x j * y j) =
      ∑ j : Fin c, x j * (symMatOfUpper a).mulVec y j := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [symMatOfUpper_symm a j i]
  ring

/-- Every graph-Lagrangian subspace `{(x, A x)}` for symmetric `A` is totally isotropic under
`sympForm`. -/
theorem sympForm_graph_eq_zero {c q : Nat} (a : UpperIdx c → ZMod q) (x y : Fin c → ZMod q) :
    sympForm (x, (symMatOfUpper a).mulVec x) (y, (symMatOfUpper a).mulVec y) = 0 := by
  unfold sympForm
  rw [Finset.sum_sub_distrib, symMatOfUpper_mulVec_dot a x y, sub_self]

/-- Cardinality of `SympPt c q` is `q ^ (2 * c)` whenever `q ≠ 0`. -/
theorem card_sympPt (c q : Nat) [NeZero q] :
    Fintype.card (SympPt c q) = q ^ (2 * c) := by
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add, two_mul]

/-- Explicit bijection indexing `SympPt c q` by `Fin (q ^ (2 * c))`. -/
noncomputable def sympPtEquiv (c q : Nat) [NeZero q] : SympPt c q ≃ Fin (q ^ (2 * c)) :=
  (Fintype.equivFin (SympPt c q)).trans (finCongr (card_sympPt c q))

/-- Nonzero graph-Lagrangian subset `H_a ⊆ SympPt c q` associated with symmetric matrix
`symMatOfUpper a`: `{(x, A x) | x ≠ 0}`. -/
def lagrangianPtSet (c q : Nat) [NeZero q] (a : UpperIdx c → ZMod q) : Finset (SympPt c q) :=
  ((Finset.univ : Finset (Fin c → ZMod q)).erase 0).image
    fun x => (x, (symMatOfUpper a).mulVec x)

/-- Core subset `D(H_a) ⊆ H_a` consisting of the `c` standard basis images `(e_j, A e_j)`. -/
def lagrangianPtCore (c q : Nat) (a : UpperIdx c → ZMod q) : Finset (SympPt c q) :=
  Finset.univ.image fun j : Fin c =>
    (Pi.single j (1 : ZMod q), (symMatOfUpper a).mulVec (Pi.single j (1 : ZMod q)))

/-- Every graph-Lagrangian set `lagrangianPtSet c q a` has exact cardinality `q ^ c - 1`. -/
theorem card_lagrangianPtSet (c q : Nat) [NeZero q] (a : UpperIdx c → ZMod q) :
    (lagrangianPtSet c q a).card = q ^ c - 1 := by
  unfold lagrangianPtSet
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  · intro x y h
    exact (Prod.mk.inj h).1

/-- For prime `q`, every core `lagrangianPtCore c q a` is a subset of `lagrangianPtSet c q a`. -/
theorem lagrangianPtCore_subset (c q : Nat) [NeZero q] (hq : Nat.Prime q)
    (a : UpperIdx c → ZMod q) :
    lagrangianPtCore c q a ⊆ lagrangianPtSet c q a := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  intro p hp
  simp only [lagrangianPtCore, Finset.mem_image, Finset.mem_univ, true_and] at hp
  obtain ⟨j, rfl⟩ := hp
  simp only [lagrangianPtSet, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  refine ⟨Pi.single j (1 : ZMod q), ?_, rfl⟩
  intro h0
  have hj := congrFun h0 j
  simp only [Pi.single_eq_same, Pi.zero_apply] at hj
  exact one_ne_zero hj

/-- Every core `lagrangianPtCore c q a` has cardinality at most `c`. -/
theorem card_lagrangianPtCore_le (c q : Nat) (a : UpperIdx c → ZMod q) :
    (lagrangianPtCore c q a).card ≤ c := by
  unfold lagrangianPtCore
  exact Finset.card_image_le.trans (by simp)

/-- Every point `t ∈ lagrangianPtCore c q a` has nonzero first component `t.1 ≠ 0`. -/
theorem lagrangianPtCore_fst_ne_zero (c q : Nat) (hq : Nat.Prime q)
    (a : UpperIdx c → ZMod q) {t : SympPt c q} (ht : t ∈ lagrangianPtCore c q a) :
    t.1 ≠ 0 := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  simp only [lagrangianPtCore, Finset.mem_image, Finset.mem_univ, true_and] at ht
  obtain ⟨j, rfl⟩ := ht
  intro h0
  have hj := congrFun h0 j
  simp only [Pi.single_eq_same, Pi.zero_apply] at hj
  exact one_ne_zero hj

/-- **Core Uniqueness:** if `lagrangianPtCore c q a ⊆ lagrangianPtSet c q b`, then `a = b`. -/
theorem lagrangianPtCore_unique (c q : Nat) [NeZero q] {a b : UpperIdx c → ZMod q}
    (hsub : lagrangianPtCore c q a ⊆ lagrangianPtSet c q b) : a = b := by
  apply symMatOfUpper_injective
  ext i j
  have hmem : (Pi.single j (1 : ZMod q), (symMatOfUpper a).mulVec (Pi.single j (1 : ZMod q))) ∈
      lagrangianPtSet c q b :=
    hsub (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  simp only [lagrangianPtSet, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hmem
  obtain ⟨x, _, hx⟩ := hmem
  have hx1 : x = Pi.single j (1 : ZMod q) := (Prod.mk.inj hx).1
  have hx2 : (symMatOfUpper b).mulVec x = (symMatOfUpper a).mulVec (Pi.single j (1 : ZMod q)) :=
    (Prod.mk.inj hx).2
  rw [hx1] at hx2
  have hi := congrFun hx2 i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi.symm

/-- `a ↦ lagrangianPtSet c q a` is injective for prime `q`. -/
theorem lagrangianPtSet_injective (c q : Nat) [NeZero q] (hq : Nat.Prime q) :
    Function.Injective (lagrangianPtSet c q) := by
  intro a b hab
  have hsub : lagrangianPtCore c q a ⊆ lagrangianPtSet c q b := by
    rw [← hab]
    exact lagrangianPtCore_subset c q hq a
  exact lagrangianPtCore_unique c q hsub

/-- **Elementary Hyperplane Counting Lemma (`symp_orth_nonzero_card_le`):**
For prime `q`, any symmetric matrix `b`, and any point `t : SympPt c q` with `t.1 ≠ 0` and
`t ∉ lagrangianPtSet c q b`, the set of nonzero vectors `x : Fin c → ZMod q` such that
`sympForm (x, (symMatOfUpper b).mulVec x) t = 0` has cardinality at most `q ^ (c - 1) - 1`. -/
theorem symp_orth_nonzero_card_le {c q : Nat} [NeZero q] (hq : Nat.Prime q)
    (b : UpperIdx c → ZMod q) (t : SympPt c q) (ht1 : t.1 ≠ 0)
    (htnot : t ∉ lagrangianPtSet c q b) :
    ((Finset.univ.erase (0 : Fin c → ZMod q)).filter
      fun x => sympForm (x, (symMatOfUpper b).mulVec x) t = 0).card ≤ q ^ (c - 1) - 1 := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  let w : Fin c → ZMod q := fun j => t.2 j - (symMatOfUpper b).mulVec t.1 j
  have hform : ∀ x : Fin c → ZMod q,
      sympForm (x, (symMatOfUpper b).mulVec x) t = ∑ j : Fin c, x j * w j := by
    intro x
    unfold sympForm
    rw [Finset.sum_sub_distrib, symMatOfUpper_mulVec_dot b x t.1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by simp only [w]; ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply htnot
    simp only [lagrangianPtSet, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨t.1, ht1, Prod.ext rfl ?_⟩
    funext j
    have hj := congrFun hw0 j
    exact (sub_eq_zero.mp hj).symm
  have hex_j0 : ∃ j₀ : Fin c, w j₀ ≠ 0 := by
    by_contra hall
    apply hw_ne
    funext j
    exact Classical.not_not.mp fun h => hall ⟨j, h⟩
  obtain ⟨j₀, hj₀⟩ := hex_j0
  let sK : Finset (Fin c → ZMod q) :=
    (Finset.univ.erase 0).filter fun x => sympForm (x, (symMatOfUpper b).mulVec x) t = 0
  let Rest : Type := {j : Fin c // j ≠ j₀}
  let π : (Fin c → ZMod q) → (Rest → ZMod q) := fun x j => x j.1
  have hcard_rest : Fintype.card Rest = c - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {j : Fin c // j = j₀} = 1 := Fintype.card_unique
    omega
  have hmaps : ∀ x ∈ sK, π x ∈ (Finset.univ : Finset (Rest → ZMod q)).erase 0 := by
    intro x hx
    simp only [sK, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro hπ0
    apply hx.1
    funext j
    by_cases hjj : j = j₀
    · subst hjj
      have hdot : (∑ k : Fin c, x k * w k) = 0 := by rw [← hform x]; exact hx.2
      have hsingle : (∑ k : Fin c, x k * w k) = x j * w j := by
        rw [Finset.sum_eq_single j]
        · intro k _ hkj
          have hk0 : x k = 0 := congrFun hπ0 ⟨k, hkj⟩
          rw [hk0, zero_mul]
        · intro habs; exact absurd (Finset.mem_univ j) habs
      rw [hsingle] at hdot
      exact (mul_eq_zero.mp hdot).resolve_right hj₀
    · exact congrFun hπ0 ⟨j, hjj⟩
  have hinj : Set.InjOn π (sK : Set (Fin c → ZMod q)) := by
    intro x₁ hx₁ x₂ hx₂ hπeq
    simp only [Finset.mem_coe, sK, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true] at hx₁ hx₂
    funext j
    by_cases hjj : j = j₀
    · subst hjj
      have hd1 : (∑ k : Fin c, x₁ k * w k) = 0 := by rw [← hform x₁]; exact hx₁.2
      have hd2 : (∑ k : Fin c, x₂ k * w k) = 0 := by rw [← hform x₂]; exact hx₂.2
      have hdiff : (∑ k : Fin c, (x₁ k - x₂ k) * w k) = 0 := by
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, hd1, hd2, sub_self]
      have hsingle : (∑ k : Fin c, (x₁ k - x₂ k) * w k) = (x₁ j - x₂ j) * w j := by
        rw [Finset.sum_eq_single j]
        · intro k _ hkj
          have hkeq : x₁ k = x₂ k := congrFun hπeq ⟨k, hkj⟩
          rw [hkeq, sub_self, zero_mul]
        · intro habs; exact absurd (Finset.mem_univ j) habs
      rw [hsingle] at hdiff
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hj₀)
    · exact congrFun hπeq ⟨j, hjj⟩
  calc sK.card ≤ ((Finset.univ : Finset (Rest → ZMod q)).erase 0).card :=
        Finset.card_le_card_of_injOn π hmaps hinj
    _ = q ^ (c - 1) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
          ZMod.card, hcard_rest]

/-- **Anti-domination in `SympPt c q` (`lagrangian_anti_domination`):**
Whenever `1 ≤ c < q` with `q` prime, for any symmetric matrices `a, b` and any subset
`T ⊆ lagrangianPtCore c q a` disjoint from `lagrangianPtSet c q b`, there exists a point
`p ∈ lagrangianPtSet c q b` not symplectically orthogonal to any `t ∈ T`. -/
theorem lagrangian_anti_domination {c q : Nat} [NeZero q] (hc : 1 ≤ c) (hq : Nat.Prime q)
    (hcq : c < q) (a b : UpperIdx c → ZMod q) (T : Finset (SympPt c q))
    (hTsub : T ⊆ lagrangianPtCore c q a)
    (hdisj : Disjoint (lagrangianPtSet c q b) T) :
    ∃ p ∈ lagrangianPtSet c q b, ∀ t ∈ T, sympForm p t ≠ 0 := by
  let nonZero : Finset (Fin c → ZMod q) := Finset.univ.erase 0
  let bad : Finset (Fin c → ZMod q) :=
    T.biUnion fun t => nonZero.filter fun x => sympForm (x, (symMatOfUpper b).mulVec x) t = 0
  have hTcard : T.card ≤ c :=
    (Finset.card_le_card hTsub).trans (card_lagrangianPtCore_le c q a)
  have hbad_le : bad.card ≤ c * (q ^ (c - 1) - 1) := by
    calc bad.card
        ≤ ∑ t ∈ T, (nonZero.filter fun x =>
            sympForm (x, (symMatOfUpper b).mulVec x) t = 0).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ T, (q ^ (c - 1) - 1) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht1 : t.1 ≠ 0 := lagrangianPtCore_fst_ne_zero c q hq a (hTsub ht)
            have htnot : t ∉ lagrangianPtSet c q b := Finset.disjoint_right.mp hdisj ht
            exact symp_orth_nonzero_card_le hq b t ht1 htnot
      _ = T.card * (q ^ (c - 1) - 1) := by simp
      _ ≤ c * (q ^ (c - 1) - 1) := Nat.mul_le_mul_right _ hTcard
  have hpow_pos : 1 ≤ q ^ (c - 1) := Nat.one_le_pow _ _ hq.pos
  have hqpow : q * q ^ (c - 1) = q ^ c := by
    conv_rhs => rw [← Nat.sub_add_cancel hc, pow_succ']
  have hstrict : c * (q ^ (c - 1) - 1) < q ^ c - 1 := by
    have hmul : c * (q ^ (c - 1) - 1) + c = c * q ^ (c - 1) := by
      have h1 : (q ^ (c - 1) - 1) + 1 = q ^ (c - 1) := Nat.sub_add_cancel hpow_pos
      calc c * (q ^ (c - 1) - 1) + c = c * ((q ^ (c - 1) - 1) + 1) := by ring
        _ = c * q ^ (c - 1) := by rw [h1]
    have hle : (c + 1) * q ^ (c - 1) ≤ q * q ^ (c - 1) :=
      Nat.mul_le_mul_right _ hcq
    have hadd : c * q ^ (c - 1) + q ^ (c - 1) = (c + 1) * q ^ (c - 1) := by ring
    omega
  have hnz_card : nonZero.card = q ^ c - 1 := by
    simp [nonZero, Finset.card_erase_of_mem, ZMod.card]
  have hlt : bad.card < nonZero.card := by
    rw [hnz_card]
    exact lt_of_le_of_lt hbad_le hstrict
  have hne : (nonZero \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : nonZero ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨x, hx⟩ := hne
  rw [Finset.mem_sdiff] at hx
  refine ⟨(x, (symMatOfUpper b).mulVec x), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨x, hx.1, rfl⟩
  · intro t ht hzero
    apply hx.2
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hx.1, hzero⟩⟩

/-- The explicit symplectic Lagrangian family `ℱ_{c, q}` mapped onto coordinate indices
`Fin (q ^ (2 * c))`. -/
noncomputable def lagrangianFamily (c q : Nat) [NeZero q] :
    Finset (Finset (Fin (q ^ (2 * c)))) :=
  Finset.univ.image fun a : UpperIdx c → ZMod q =>
    (lagrangianPtSet c q a).map (sympPtEquiv c q).toEmbedding

/-- Exact cardinality of the symplectic Lagrangian family:
`(lagrangianFamily c q).card = q ^ (c * (c + 1) / 2)`. -/
theorem card_lagrangianFamily (c q : Nat) [NeZero q] (hq : Nat.Prime q) :
    (lagrangianFamily c q).card = q ^ (c * (c + 1) / 2) := by
  unfold lagrangianFamily
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_fun, ZMod.card, card_upperIdx]
  · intro a b hab
    have hpt : lagrangianPtSet c q a = lagrangianPtSet c q b :=
      Finset.map_injective (sympPtEquiv c q).toEmbedding hab
    exact lagrangianPtSet_injective c q hq hpt

/-- **Self-avoidingness of the symplectic Lagrangian family (`lagrangianFamily_isSelfAvoiding`):**
For every `1 ≤ c < q` with `q` prime, `lagrangianFamily c q` is a self-avoiding family on
`q ^ (2 * c)` variables. -/
theorem lagrangianFamily_isSelfAvoiding {c q : Nat} [NeZero q] (hc : 1 ≤ c) (hq : Nat.Prime q)
    (hcq : c < q) :
    IsSelfAvoiding (lagrangianFamily c q) := by
  classical
  let e : SympPt c q ≃ Fin (q ^ (2 * c)) := sympPtEquiv c q
  let adj : Fin (q ^ (2 * c)) → Fin (q ^ (2 * c)) → Prop :=
    fun u v => u ≠ v ∧ sympForm (e.symm u) (e.symm v) = 0
  let D : Finset (Fin (q ^ (2 * c))) → Finset (Fin (q ^ (2 * c))) := fun H =>
    if h : ∃ a : UpperIdx c → ZMod q, (lagrangianPtSet c q a).map e.toEmbedding = H then
      (lagrangianPtCore c q (Classical.choose h)).map e.toEmbedding
    else ∅
  have hD_eq : ∀ a : UpperIdx c → ZMod q,
      D ((lagrangianPtSet c q a).map e.toEmbedding) = (lagrangianPtCore c q a).map e.toEmbedding := by
    intro a
    have hex : ∃ a' : UpperIdx c → ZMod q,
        (lagrangianPtSet c q a').map e.toEmbedding = (lagrangianPtSet c q a).map e.toEmbedding :=
      ⟨a, rfl⟩
    simp only [D, hex, ↓reduceDIte]
    have ha' : Classical.choose hex = a :=
      lagrangianPtSet_injective c q hq (Finset.map_injective e.toEmbedding (Classical.choose_spec hex))
    rw [ha']
  have hk : 1 ≤ q ^ c - 1 := by
    have h2 : 2 ≤ q ^ c := by
      calc 2 ≤ q := hq.two_le
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ c := Nat.pow_le_pow_right hq.pos hc
    omega
  refine graph_clique_selfAvoiding hk adj (lagrangianFamily c q) D ?_ ?_ ?_ ?_ ?_
  · intro H hH
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hH
    rw [Finset.card_map, card_lagrangianPtSet]
  · intro H hH x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hH
    refine ⟨hxy, ?_⟩
    rw [Finset.mem_map] at hx hy
    obtain ⟨px, hpx, rfl⟩ := hx
    obtain ⟨py, hpy, rfl⟩ := hy
    simp only [e, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    simp only [lagrangianPtSet, Finset.mem_image] at hpx hpy
    obtain ⟨vx, _, rfl⟩ := hpx
    obtain ⟨vy, _, rfl⟩ := hpy
    exact sympForm_graph_eq_zero a vx vy
  · intro H hH
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hH
    rw [hD_eq a]
    exact Finset.map_subset_map.mpr (lagrangianPtCore_subset c q hq a)
  · intro H hH G hG hDG
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hG
    rw [hD_eq a] at hDG
    have hsub : lagrangianPtCore c q a ⊆ lagrangianPtSet c q b :=
      Finset.map_subset_map.mp hDG
    rw [lagrangianPtCore_unique c q hsub]
  · intro H hH T hTD _ G hG hdisj
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hG
    rw [hD_eq a] at hTD
    let Tpt : Finset (SympPt c q) := T.map e.symm.toEmbedding
    have hTpt_sub : Tpt ⊆ lagrangianPtCore c q a := by
      intro p hp
      rw [Finset.mem_map] at hp
      obtain ⟨u, huT, rfl⟩ := hp
      have huD := hTD huT
      rw [Finset.mem_map] at huD
      obtain ⟨p', hp', heq⟩ := huD
      have : e.symm u = p' := by rw [← heq]; simp
      simpa [this] using hp'
    have hdisj_pt : Disjoint (lagrangianPtSet c q b) Tpt := by
      rw [Finset.disjoint_left]
      intro p hpB hpT
      rw [Finset.mem_map] at hpT
      obtain ⟨u, huT, rfl⟩ := hpT
      have huG : u ∈ (lagrangianPtSet c q b).map e.toEmbedding := by
        rw [Finset.mem_map]
        exact ⟨e.symm u, hpB, by simp⟩
      exact Finset.disjoint_left.mp hdisj huG huT
    obtain ⟨p, hpB, hpno⟩ := lagrangian_anti_domination hc hq hcq a b Tpt hTpt_sub hdisj_pt
    refine ⟨e p, Finset.mem_map.mpr ⟨p, hpB, rfl⟩, fun t ht hadj => ?_⟩
    have htTpt : e.symm t ∈ Tpt := Finset.mem_map.mpr ⟨t, ht, rfl⟩
    have hform0 : sympForm p (e.symm t) = 0 := by
      simpa [adj, e] using hadj.2
    exact hpno (e.symm t) htTpt hform0

/-- The explicit monotone Boolean function on `q ^ (2 * c)` variables generated by the symplectic
Lagrangian family `LG(c, 2c; 𝔽_q)`. -/
noncomputable def lagrangianFn (c q : Nat) [NeZero q] : Assignment (q ^ (2 * c)) → Bool :=
  fnOfFamily (lagrangianFamily c q)

/-- `lagrangianFn c q` is a valid monotone access structure whenever `1 ≤ c < q` and `q` is prime. -/
theorem lagrangianFn_isValidAccessStructure {c q : Nat} [NeZero q] (hc : 1 ≤ c) (hq : Nat.Prime q)
    (hcq : c < q) :
    IsValidAccessStructure (lagrangianFn c q) :=
  fnOfFamily_isValidAccessStructure (lagrangianFamily_isSelfAvoiding hc hq hcq).empty_not_mem

/-- **Unconditional All-Field Lower Bound on `lagrangianFn c q` (`lagrangianFn_msp_lb`):**
Over **every** field `F` (arbitrary characteristic), for `1 ≤ c < q` with `q` prime,
`q ^ (c * (c + 1) / 2) ≤ minMSPSize F (lagrangianFn c q)`. -/
theorem lagrangianFn_msp_lb (F : Type) [Field F] {c q : Nat} [NeZero q] (hc : 1 ≤ c)
    (hq : Nat.Prime q) (hcq : c < q) :
    q ^ (c * (c + 1) / 2) ≤ minMSPSize F (lagrangianFn c q) := by
  rw [← card_lagrangianFamily c q hq]
  exact selfAvoiding_msp_lb (lagrangianFamily_isSelfAvoiding hc hq hcq)

/-- Quantitative `n^{(c + 1) / 4}` form on `n = q ^ (2 * c)` variables:
`n ^ (c + 1) ≤ (minMSPSize F (lagrangianFn c q)) ^ 4` over every field `F`. -/
theorem lagrangianFn_msp_lb_pow4 (F : Type) [Field F] {c q : Nat} [NeZero q] (hc : 1 ≤ c)
    (hq : Nat.Prime q) (hcq : c < q) :
    (q ^ (2 * c)) ^ (c + 1) ≤ (minMSPSize F (lagrangianFn c q)) ^ 4 := by
  have hlb := lagrangianFn_msp_lb F hc hq hcq
  have heven : 2 ∣ c * (c + 1) := Nat.even_mul_succ_self c |>.two_dvd
  have hexp : 2 * c * (c + 1) = c * (c + 1) / 2 * 4 := by
    obtain ⟨k, hk⟩ := heven
    calc 2 * c * (c + 1) = 2 * (c * (c + 1)) := by ring
      _ = 2 * (2 * k) := by rw [hk]
      _ = 2 * k / 2 * 4 := by omega
      _ = c * (c + 1) / 2 * 4 := by rw [← hk]
  calc (q ^ (2 * c)) ^ (c + 1)
      = q ^ (2 * c * (c + 1)) := by rw [← pow_mul]
    _ = q ^ (c * (c + 1) / 2 * 4) := by rw [hexp]
    _ = (q ^ (c * (c + 1) / 2)) ^ 4 := by rw [pow_mul]
    _ ≤ (minMSPSize F (lagrangianFn c q)) ^ 4 := Nat.pow_le_pow_left hlb 4

end SymplecticLagrangian

/-! ## Section 2: Explicit Indexed Family `gal01ExplicitFn n` & Superpolynomial Lower Bound -/

section ExplicitFamily

/-- Largest parameter `c ≤ n` with `1 ≤ c` and `(2 * c) ^ (2 * c) ≤ n` (or `0` when `n < 4`). -/
def galParamC (n : Nat) : Nat :=
  let s := (Finset.range (n + 1)).filter fun c => 1 ≤ c ∧ (2 * c) ^ (2 * c) ≤ n
  if h : s.Nonempty then s.max' h else 0

/-- For `4 ≤ n`, `galParamC n` satisfies `1 ≤ galParamC n` and
`(2 * galParamC n) ^ (2 * galParamC n) ≤ n`. -/
theorem galParamC_spec {n : Nat} (hn : 4 ≤ n) :
    1 ≤ galParamC n ∧ (2 * galParamC n) ^ (2 * galParamC n) ≤ n := by
  unfold galParamC
  have h1mem : 1 ∈ (Finset.range (n + 1)).filter fun c => 1 ≤ c ∧ (2 * c) ^ (2 * c) ≤ n := by
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, le_rfl, ?_⟩
    norm_num
    omega
  have hne : ((Finset.range (n + 1)).filter fun c => 1 ≤ c ∧ (2 * c) ^ (2 * c) ≤ n).Nonempty :=
    ⟨1, h1mem⟩
  simp only [hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2

/-- Monotonicity of `galParamC`: if `1 ≤ c` and `(2 * c) ^ (2 * c) ≤ n`, then `c ≤ galParamC n`. -/
theorem le_galParamC {n c : Nat} (hc : 1 ≤ c) (hle : (2 * c) ^ (2 * c) ≤ n) :
    c ≤ galParamC n := by
  have hcn : c < n + 1 := by
    have h1 : 2 * c ≤ (2 * c) ^ (2 * c) :=
      Nat.le_self_pow (by omega) (2 * c)
    omega
  have hmem : c ∈ (Finset.range (n + 1)).filter fun k => 1 ≤ k ∧ (2 * k) ^ (2 * k) ≤ n := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hcn, hc, hle⟩
  unfold galParamC
  have hne : ((Finset.range (n + 1)).filter fun k => 1 ≤ k ∧ (2 * k) ^ (2 * k) ≤ n).Nonempty :=
    ⟨c, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_max' _ c hmem

/-- Maximality of `galParamC`: for every `n`, `n < (2 * (galParamC n + 1)) ^ (2 * (galParamC n + 1))`. -/
theorem lt_pow_succ_galParamC (n : Nat) :
    n < (2 * (galParamC n + 1)) ^ (2 * (galParamC n + 1)) := by
  by_contra hnot
  have hle : (2 * (galParamC n + 1)) ^ (2 * (galParamC n + 1)) ≤ n := Nat.le_of_not_lt hnot
  have := le_galParamC (by omega : 1 ≤ galParamC n + 1) hle
  omega

/-- Least prime `q` with `c < q ≤ 2 * c` (for `c ≥ 1`, guaranteed to exist by Bertrand's postulate). -/
noncomputable def galParamQ (c : Nat) : Nat :=
  if h : 1 ≤ c then
    Nat.find (Nat.exists_prime_lt_and_le_two_mul c (by omega))
  else 2

/-- Specification of `galParamQ c` for `1 ≤ c`: it is prime and satisfies `c < galParamQ c ≤ 2 * c`. -/
theorem galParamQ_spec {c : Nat} (hc : 1 ≤ c) :
    Nat.Prime (galParamQ c) ∧ c < galParamQ c ∧ galParamQ c ≤ 2 * c := by
  unfold galParamQ
  simp only [hc, ↓reduceDIte]
  exact Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul c (by omega))

/-- For `4 ≤ n`, the active coordinate count `galParamQ (galParamC n) ^ (2 * galParamC n)` fits
inside `n`. -/
theorem galParam_active_le {n : Nat} (hn : 4 ≤ n) :
    galParamQ (galParamC n) ^ (2 * galParamC n) ≤ n := by
  obtain ⟨hc, hle⟩ := galParamC_spec hn
  obtain ⟨_, _, hqle⟩ := galParamQ_spec hc
  exact (Nat.pow_le_pow_left hqle _).trans hle

/-- **Explicit Monotone Function Family `gal01ExplicitFn n : Assignment n → Bool`:**
For `n ≥ 4`, evaluates the symplectic Lagrangian function `lagrangianFn c q` (with
`c = galParamC n` and `q = galParamQ c`, where `q ^ (2 * c) ≤ n`) on the first `q ^ (2 * c)`
coordinates; for `n < 4`, returns `false`. -/
noncomputable def gal01ExplicitFn (n : Nat) : Assignment n → Bool :=
  if h : 4 ≤ n then
    let c := galParamC n
    let q := galParamQ c
    haveI : NeZero q := ⟨(galParamQ_spec (galParamC_spec h).1).1.ne_zero⟩
    fun u => lagrangianFn c q fun i => u ⟨i.val, lt_of_lt_of_le i.isLt (galParam_active_le h)⟩
  else
    fun _ => false

/-- `gal01ExplicitFn n` is a valid monotone access structure for every `n : Nat`. -/
theorem gal01ExplicitFn_isValidAccessStructure (n : Nat) :
    IsValidAccessStructure (gal01ExplicitFn n) := by
  unfold gal01ExplicitFn
  split_ifs with h
  · have hc := (galParamC_spec h).1
    obtain ⟨hq, hcq, _⟩ := galParamQ_spec hc
    have : NeZero (galParamQ (galParamC n)) := ⟨hq.ne_zero⟩
    have hval := lagrangianFn_isValidAccessStructure hc hq hcq
    refine ⟨fun x y hle hx => ?_, ?_⟩
    · exact hval.1 _ _ (fun i hi => hle _ hi) hx
    · exact hval.2
  · exact ⟨fun _ _ _ hx => hx, rfl⟩

/-- Padding a monotone function on `k ≤ n` variables to `n` variables does not decrease its
minimum monotone span program size over any field `F`. -/
theorem minMSPSize_pad_ge (F : Type) [Field F] {k n : Nat} (hkn : k ≤ n)
    (g : Assignment k → Bool) :
    minMSPSize F g ≤
      minMSPSize F (fun u : Assignment n => g fun i => u ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩) := by
  let f : Assignment n → Bool := fun u => g fun i => u ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩
  by_cases hg : IsMonotoneFn g
  · have hf : IsMonotoneFn f := fun x y hle hx => hg _ _ (fun i hi => hle _ hi) hx
    refine le_minMSPSize_of_lb hf fun P hP => ?_
    -- Restrict `P` to inputs whose coordinates `≥ k` are set to `false`.
    let sAct : Finset (Fin P.rows) := Finset.univ.filter fun r : Fin P.rows => (P.label r).val < k
    let eR : {r : Fin P.rows // r ∈ sAct} ≃ Fin sAct.card :=
      (Fintype.equivFin _).trans (finCongr (Fintype.card_coe sAct))
    let Q' : MonotoneSpanProgram F k :=
      { rows := sAct.card
        cols := P.cols
        label := fun r' => ⟨(P.label (eR.symm r').1).val, (Finset.mem_filter.mp (eR.symm r').2).2⟩
        mat := fun r' => P.mat (eR.symm r').1
        target := P.target }
    have hQcomp : MSPComputes Q' g := by
      intro x
      let xExt : Assignment n := fun j => if hj : j.val < k then x ⟨j.val, hj⟩ else false
      have hfext : f xExt = g x := by
        simp only [f, xExt]
        congr 1
        funext i
        simp [i.isLt]
      rw [← hfext, ← hP xExt]
      constructor
      · rintro ⟨c, hsupp, hspan⟩
        refine ⟨fun r => if hr : r ∈ sAct then c (eR ⟨r, hr⟩) else 0, ?_, ?_⟩
        · intro r hrf
          by_cases hr : r ∈ sAct
          · simp only [hr, ↓reduceDIte]
            apply hsupp (eR ⟨r, hr⟩)
            have hlt : (P.label r).val < k := (Finset.mem_filter.mp hr).2
            have he : eR.symm (eR ⟨r, hr⟩) = ⟨r, hr⟩ := Equiv.symm_apply_apply eR ⟨r, hr⟩
            simpa [Q', he, xExt, hlt] using hrf
          · simp [hr]
        · intro col
          rw [← hspan col]
          have hsub : (∑ r : Fin P.rows,
                (if hr : r ∈ sAct then c (eR ⟨r, hr⟩) else 0) * P.mat r col) =
              ∑ r ∈ sAct, (if hr : r ∈ sAct then c (eR ⟨r, hr⟩) else 0) * P.mat r col := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
            simp [hr]
          rw [hsub]
          have hsub2 : (∑ r ∈ sAct,
                (if hr : r ∈ sAct then c (eR ⟨r, hr⟩) else 0) * P.mat r col) =
              ∑ a : {r : Fin P.rows // r ∈ sAct}, c (eR a) * P.mat a.1 col := by
            rw [Finset.sum_subtype sAct (fun _ => Iff.rfl)
              (fun r => (if hr : r ∈ sAct then c (eR ⟨r, hr⟩) else 0) * P.mat r col)]
            refine Finset.sum_congr rfl fun a _ => by simp [a.2]
          rw [hsub2, ← Equiv.sum_comp eR]
          refine Finset.sum_congr rfl fun a _ => by simp [Q']
      · rintro ⟨c, hsupp, hspan⟩
        refine ⟨fun r' => c (eR.symm r').1, ?_, ?_⟩
        · intro r' hr'
          apply hsupp (eR.symm r').1
          have hlt : (P.label (eR.symm r').1).val < k := (Finset.mem_filter.mp (eR.symm r').2).2
          simpa [Q', xExt, hlt] using hr'
        · intro col
          rw [← hspan col]
          have hsub : (∑ r : Fin P.rows, c r * P.mat r col) =
              ∑ r ∈ sAct, c r * P.mat r col := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
            have hnlt : ¬ (P.label r).val < k := by simpa [sAct] using hr
            have hx0 : xExt (P.label r) = false := by simp [xExt, hnlt]
            rw [hsupp r hx0, zero_mul]
          rw [hsub, Finset.sum_subtype sAct (fun _ => Iff.rfl) (fun r => c r * P.mat r col),
            ← Equiv.sum_comp eR]
          refine Finset.sum_congr rfl fun a _ => by simp [Q']
    have hQle : Q'.size ≤ P.size := by
      calc Q'.size = sAct.card := rfl
        _ ≤ (Finset.univ : Finset (Fin P.rows)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = P.size := by simp [MonotoneSpanProgram.size]
    exact (minMSPSize_le_of_computes hQcomp).trans hQle
  · -- If `g` is not monotone, then `{m | MSPSizeLE F g m} = ∅`, so `minMSPSize F g = 0`.
    have hempty : {m : Nat | PNP.MonotoneSpanProgramAndKWCore.MSPSizeLE F g m} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨P, hP, -⟩
      exact hg hP.isMonotone
    simp [minMSPSize, hempty]

/-- Quantitative lower bound for `gal01ExplicitFn n` at every `n ≥ 4`:
`galParamQ (galParamC n) ^ (galParamC n * (galParamC n + 1) / 2) ≤ minMSPSize F (gal01ExplicitFn n)`. -/
theorem gal01ExplicitFn_msp_lb_exact (F : Type) [Field F] {n : Nat} (hn : 4 ≤ n) :
    galParamQ (galParamC n) ^ (galParamC n * (galParamC n + 1) / 2) ≤
      minMSPSize F (gal01ExplicitFn n) := by
  have hc := (galParamC_spec hn).1
  obtain ⟨hq, hcq, _⟩ := galParamQ_spec hc
  have : NeZero (galParamQ (galParamC n)) := ⟨hq.ne_zero⟩
  have hlag := lagrangianFn_msp_lb F hc hq hcq
  have hpad := minMSPSize_pad_ge F (galParam_active_le hn) (lagrangianFn (galParamC n) (galParamQ (galParamC n)))
  have hfn : gal01ExplicitFn n =
      fun u : Assignment n =>
        lagrangianFn (galParamC n) (galParamQ (galParamC n))
          fun i => u ⟨i.val, lt_of_lt_of_le i.isLt (galParam_active_le hn)⟩ := by
    unfold gal01ExplicitFn
    simp [hn]
  rw [hfn]
  exact hlag.trans hpad

/-- **Unconditional Explicit Superpolynomial Monotone Span Program Lower Bound Over Every Field
(`gal01_explicit_superpoly_msp_lb`):**
Over **every** field `F` (arbitrary characteristic) and for every polynomial degree `d : Nat`,
with explicit threshold `n₀ = (2 * (8 * d + 1)) ^ (2 * (8 * d + 1))`, every `n ≥ n₀` satisfies
`n ^ d < minMSPSize F (gal01ExplicitFn n)`. -/
theorem gal01_explicit_superpoly_msp_lb (F : Type) [Field F] :
    ∀ d : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, n ^ d < minMSPSize F (gal01ExplicitFn n) := by
  intro d
  let c₀ : Nat := 8 * d + 1
  refine ⟨(2 * c₀) ^ (2 * c₀), fun n hn => ?_⟩
  have hc0_pos : 1 ≤ c₀ := by omega
  have hn4 : 4 ≤ n := by
    have h4 : 4 ≤ (2 * c₀) ^ (2 * c₀) := by
      have hbase : 2 ≤ 2 * c₀ := by omega
      have hexp : 2 ≤ 2 * c₀ := by omega
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (2 * c₀) ^ 2 := Nat.pow_le_pow_left hbase 2
        _ ≤ (2 * c₀) ^ (2 * c₀) := Nat.pow_le_pow_right (by omega) hexp
    exact h4.trans hn
  let c : Nat := galParamC n
  have hc_ge : c₀ ≤ c := le_galParamC hc0_pos hn
  have hc1 : 1 ≤ c := hc0_pos.trans hc_ge
  obtain ⟨hq, hcq, _⟩ := galParamQ_spec hc1
  have hlt_n : n < (2 * (c + 1)) ^ (2 * (c + 1)) := lt_pow_succ_galParamC n
  have h2c_le : 2 * (c + 1) ≤ (c + 1) ^ 2 := by
    have : 2 ≤ c + 1 := by omega
    calc 2 * (c + 1) ≤ (c + 1) * (c + 1) := Nat.mul_le_mul_right (c + 1) this
      _ = (c + 1) ^ 2 := (sq (c + 1)).symm
  have hn_lt_pow : n < (c + 1) ^ (4 * (c + 1)) := by
    calc n < (2 * (c + 1)) ^ (2 * (c + 1)) := hlt_n
      _ ≤ ((c + 1) ^ 2) ^ (2 * (c + 1)) := Nat.pow_le_pow_left h2c_le _
      _ = (c + 1) ^ (2 * (2 * (c + 1))) := by rw [← pow_mul]
      _ = (c + 1) ^ (4 * (c + 1)) := by ring_nf
  have hnd_lt : n ^ d < (c + 1) ^ (c * (c + 1) / 2) := by
    by_cases hd : d = 0
    · subst hd
      have hexp_pos : 1 ≤ c * (c + 1) / 2 := by
        have h2 : 2 ≤ c * (c + 1) := by
          calc 2 = 1 * 2 := by norm_num
            _ ≤ c * (c + 1) := Nat.mul_le_mul hc1 (by omega)
        omega
      calc n ^ 0 = 1 := pow_zero n
        _ < 2 ^ 1 := by norm_num
        _ ≤ (c + 1) ^ 1 := Nat.pow_le_pow_left (by omega) 1
        _ ≤ (c + 1) ^ (c * (c + 1) / 2) := Nat.pow_le_pow_right (by omega) hexp_pos
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
      have hnd_lt1 : n ^ d < ((c + 1) ^ (4 * (c + 1))) ^ d :=
        Nat.pow_lt_pow_left hn_lt_pow hd
      have hexp_le : 4 * (c + 1) * d ≤ c * (c + 1) / 2 := by
        have h8 : 8 * d ≤ c := by omega
        have hmul : 2 * (4 * (c + 1) * d) ≤ c * (c + 1) := by
          calc 2 * (4 * (c + 1) * d) = 8 * d * (c + 1) := by ring
            _ ≤ c * (c + 1) := Nat.mul_le_mul_right (c + 1) h8
        omega
      calc n ^ d < ((c + 1) ^ (4 * (c + 1))) ^ d := hnd_lt1
        _ = (c + 1) ^ (4 * (c + 1) * d) := by rw [← pow_mul]
        _ ≤ (c + 1) ^ (c * (c + 1) / 2) := Nat.pow_le_pow_right (by omega) hexp_le
  have hq_ge : c + 1 ≤ galParamQ c := hcq
  have hpow_le : (c + 1) ^ (c * (c + 1) / 2) ≤ galParamQ c ^ (c * (c + 1) / 2) :=
    Nat.pow_le_pow_left hq_ge _
  exact lt_of_lt_of_le hnd_lt (hpow_le.trans (gal01ExplicitFn_msp_lb_exact F hn4))

end ExplicitFamily

/-! ## Section 3: Unconditional Corollaries (LSSS, Monotone Formulas / `mNC¹`, `mSBP`) -/

section Corollaries

/-- **Superpolynomial Linear Secret-Sharing Scheme (`LSSS`) Lower Bound Over Every Field:**
Over every field `F`, the explicit monotone access structure `gal01ExplicitFn n` requires
superpolynomial total share size in every linear secret-sharing scheme over `F`. -/
theorem gal01_explicit_superpoly_lsss_lb (F : Type) [Field F] :
    ∀ d : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, n ^ d < minLSSSSize F (gal01ExplicitFn n) := by
  intro d
  obtain ⟨n₀, hn₀⟩ := gal01_explicit_superpoly_msp_lb F d
  refine ⟨n₀, fun n hn => ?_⟩
  rw [minLSSSSize_eq_minMSPSize (gal01ExplicitFn_isValidAccessStructure n)]
  exact hn₀ n hn

/-- **Superpolynomial Monotone Formula Size Lower Bound:**
Every monotone formula computing `gal01ExplicitFn n` has superpolynomially many variable leaves. -/
theorem gal01_explicit_superpoly_formula_lb :
    ∀ d : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀,
      ∀ φ : MonoFormula n, (∀ u, φ.eval u = gal01ExplicitFn n u) → n ^ d < varLeaves φ := by
  intro d
  obtain ⟨n₀, hn₀⟩ := gal01_explicit_superpoly_msp_lb (ZMod 2) d
  refine ⟨n₀, fun n hn φ hφ => ?_⟩
  have hle : minMSPSize (ZMod 2) (gal01ExplicitFn n) ≤ varLeaves φ :=
    formula_lb_of_msp_lb (F := ZMod 2)
      (fun _ hP => minMSPSize_le_of_computes hP) φ hφ
  exact lt_of_lt_of_le (hn₀ n hn) hle

/-- **Super-Logarithmic Monotone Formula Depth (`mNC¹`) Lower Bound:**
Every monotone formula computing `gal01ExplicitFn n` satisfies `n ^ d < 2 ^ φ.depth` for `n ≥ n₀`
(ruling out `O(log n)` monotone depth). -/
theorem gal01_explicit_formula_depth_lb :
    ∀ d : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀,
      ∀ φ : MonoFormula n, (∀ u, φ.eval u = gal01ExplicitFn n u) → n ^ d < 2 ^ φ.depth := by
  intro d
  obtain ⟨n₀, hn₀⟩ := gal01_explicit_superpoly_formula_lb d
  exact ⟨n₀, fun n hn φ hφ => lt_of_lt_of_le (hn₀ n hn φ hφ) (varLeaves_le_two_pow_depth φ)⟩

/-- **Superpolynomial Monotone Symmetric Branching Program (`mSBP`) Lower Bound:**
Every monotone symmetric branching program computing `gal01ExplicitFn n` has superpolynomial
contact size. -/
theorem gal01_explicit_superpoly_msbp_lb :
    ∀ d : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀,
      ∀ B : MonoSymmetricBP n, B.Computes (gal01ExplicitFn n) → n ^ d < B.size := by
  intro d
  obtain ⟨n₀, hn₀⟩ := gal01_explicit_superpoly_msp_lb (ZMod 2) d
  exact ⟨n₀, fun n hn B hB => lt_of_lt_of_le (hn₀ n hn) (msbp_lb_of_msp_lb (ZMod 2) B hB)⟩

end Corollaries

/-! ## Section 4: Field-Characteristic Contrast (`char 2` vs. `char ≠ 2`) -/

section CharContrast

/-- The 7 minterms of the 6-party Fano matroid access structure (minimal subsets of the 6 nonzero
vectors of `𝔽₂³ \ {(1,0,0)}` spanning `(1,0,0)` over `𝔽₂`). -/
def fanoMinterms : Finset (Finset (Fin 6)) :=
  { {0, 3}, {1, 4}, {2, 5}, {0, 1, 5}, {0, 2, 4}, {1, 2, 3}, {3, 4, 5} }

/-- The explicit 6-variable **Fano matroid access structure** `fanoAccessFn`. -/
def fanoAccessFn : Assignment 6 → Bool :=
  fnOfFamily fanoMinterms

/-- `fanoAccessFn` is a valid monotone access structure on `6` variables. -/
theorem fanoAccessFn_isValidAccessStructure : IsValidAccessStructure fanoAccessFn :=
  fnOfFamily_isValidAccessStructure (by decide)

/-- The 6-row, 3-column monotone span program representing the Fano matroid over characteristic `2`. -/
def fanoMSP (F : Type) [Field F] : MonotoneSpanProgram F 6 where
  rows := 6
  cols := 3
  label := id
  mat := fun i k =>
    match i.val, k.val with
    | 0, 1 => 1
    | 1, 2 => 1
    | 2, 1 => 1
    | 2, 2 => 1
    | 3, 0 => 1
    | 3, 1 => 1
    | 4, 0 => 1
    | 4, 2 => 1
    | 5, 0 => 1
    | 5, 1 => 1
    | 5, 2 => 1
    | _, _ => 0
  target := fun k => if k.val = 0 then 1 else 0

/-- Every `0`-input of `fanoAccessFn` is coordinatewise dominated by one of the four maximal
unauthorized Fano triples `{0,1,2}`, `{0,4,5}`, `{1,3,5}`, `{2,3,4}`. -/
private theorem fano_zero_inputs_covered :
    ∀ u : Assignment 6, fanoAccessFn u = false →
      (u 3 = false ∧ u 4 = false ∧ u 5 = false) ∨
      (u 1 = false ∧ u 2 = false ∧ u 3 = false) ∨
      (u 0 = false ∧ u 2 = false ∧ u 4 = false) ∨
      (u 0 = false ∧ u 1 = false ∧ u 5 = false) := by
  decide

/-- Over every field `F` with `(2 : F) = 0`, `fanoMSP F` computes `fanoAccessFn` with exact size `6`. -/
theorem fanoMSP_computes_of_char2 {F : Type} [Field F] (h2 : (2 : F) = 0) :
    MSPComputes (fanoMSP F) fanoAccessFn := by
  have h11 : (1 : F) + 1 = 0 := by
    have : (1 : F) + 1 = 2 := one_add_one_eq_two
    rw [this, h2]
  intro u
  constructor
  · intro hacc
    by_contra hne
    have hf : fanoAccessFn u = false := Bool.eq_false_iff.mpr hne
    rcases fano_zero_inputs_covered u hf with
      ⟨h3, h4, h5⟩ | ⟨h1, h2', h3⟩ | ⟨h0, h2', h4⟩ | ⟨h0, h1, h5⟩
    · refine mspRejects_of_dual (fanoMSP F) u (fun k : Fin 3 => if k.val = 0 then 1 else 0) ?_ ?_ hacc
      · change (∑ k : Fin 3, (fanoMSP F).target k * (if k.val = 0 then (1 : F) else 0)) ≠ 0
        rw [Fin.sum_univ_three]
        simp [fanoMSP]
      · intro (i : Fin 6) hi
        change (∑ k : Fin 3, (fanoMSP F).mat i k * (if k.val = 0 then (1 : F) else 0)) = 0
        rw [Fin.sum_univ_three]
        fin_cases i <;> simp_all [fanoMSP]
    · refine mspRejects_of_dual (fanoMSP F) u (fun k : Fin 3 => if k.val = 1 then 0 else 1) ?_ ?_ hacc
      · change (∑ k : Fin 3, (fanoMSP F).target k * (if k.val = 1 then (0 : F) else 1)) ≠ 0
        rw [Fin.sum_univ_three]
        simp [fanoMSP]
      · intro (i : Fin 6) hi
        change (∑ k : Fin 3, (fanoMSP F).mat i k * (if k.val = 1 then (0 : F) else 1)) = 0
        rw [Fin.sum_univ_three]
        fin_cases i <;> simp_all [fanoMSP]
    · refine mspRejects_of_dual (fanoMSP F) u (fun k : Fin 3 => if k.val = 2 then 0 else 1) ?_ ?_ hacc
      · change (∑ k : Fin 3, (fanoMSP F).target k * (if k.val = 2 then (0 : F) else 1)) ≠ 0
        rw [Fin.sum_univ_three]
        simp [fanoMSP]
      · intro (i : Fin 6) hi
        change (∑ k : Fin 3, (fanoMSP F).mat i k * (if k.val = 2 then (0 : F) else 1)) = 0
        rw [Fin.sum_univ_three]
        fin_cases i <;> simp_all [fanoMSP]
    · refine mspRejects_of_dual (fanoMSP F) u (fun _ : Fin 3 => 1) ?_ ?_ hacc
      · change (∑ k : Fin 3, (fanoMSP F).target k * (1 : F)) ≠ 0
        rw [Fin.sum_univ_three]
        simp [fanoMSP]
      · intro (i : Fin 6) hi
        change (∑ k : Fin 3, (fanoMSP F).mat i k * (1 : F)) = 0
        rw [Fin.sum_univ_three]
        fin_cases i <;> simp_all [fanoMSP]
  · intro ht
    have hmem := (PNP.Gal01SelfAvoidingAndCriticalCore.fnOfFamily_eq_true_iff fanoMinterms u).mp ht
    obtain ⟨H, hH, hHu⟩ := hmem
    simp only [fanoMinterms, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun i : Fin 6 => if i.val = 0 ∨ i.val = 3 then 1 else 0, fun (i : Fin 6) hi => ?_,
        fun (k : Fin 3) => ?_⟩
      · fin_cases i <;> simp_all [fanoMSP]
      · change (∑ i : Fin 6, (if i.val = 0 ∨ i.val = 3 then (1 : F) else 0) *
          (fanoMSP F).mat i k) = (fanoMSP F).target k
        rw [Fin.sum_univ_six]
        fin_cases k <;> dsimp [fanoMSP] <;> simp [h11]
    · refine ⟨fun i : Fin 6 => if i.val = 1 ∨ i.val = 4 then 1 else 0, fun (i : Fin 6) hi => ?_,
        fun (k : Fin 3) => ?_⟩
      · fin_cases i <;> simp_all [fanoMSP]
      · change (∑ i : Fin 6, (if i.val = 1 ∨ i.val = 4 then (1 : F) else 0) *
          (fanoMSP F).mat i k) = (fanoMSP F).target k
        rw [Fin.sum_univ_six]
        fin_cases k <;> dsimp [fanoMSP] <;> simp [h11]
    · refine ⟨fun i : Fin 6 => if i.val = 2 ∨ i.val = 5 then 1 else 0, fun (i : Fin 6) hi => ?_,
        fun (k : Fin 3) => ?_⟩
      · fin_cases i <;> simp_all [fanoMSP]
      · change (∑ i : Fin 6, (if i.val = 2 ∨ i.val = 5 then (1 : F) else 0) *
          (fanoMSP F).mat i k) = (fanoMSP F).target k
        rw [Fin.sum_univ_six]
        fin_cases k <;> dsimp [fanoMSP] <;> simp [h11]
    · refine ⟨fun i : Fin 6 => if i.val = 0 ∨ i.val = 1 ∨ i.val = 5 then 1 else 0,
        fun (i : Fin 6) hi => ?_, fun (k : Fin 3) => ?_⟩
      · fin_cases i <;> simp_all [fanoMSP]
      · change (∑ i : Fin 6, (if i.val = 0 ∨ i.val = 1 ∨ i.val = 5 then (1 : F) else 0) *
          (fanoMSP F).mat i k) = (fanoMSP F).target k
        rw [Fin.sum_univ_six]
        fin_cases k <;> dsimp [fanoMSP] <;> simp [h11]
    · refine ⟨fun i : Fin 6 => if i.val = 0 ∨ i.val = 2 ∨ i.val = 4 then 1 else 0,
        fun (i : Fin 6) hi => ?_, fun (k : Fin 3) => ?_⟩
      · fin_cases i <;> simp_all [fanoMSP]
      · change (∑ i : Fin 6, (if i.val = 0 ∨ i.val = 2 ∨ i.val = 4 then (1 : F) else 0) *
          (fanoMSP F).mat i k) = (fanoMSP F).target k
        rw [Fin.sum_univ_six]
        fin_cases k <;> dsimp [fanoMSP] <;> simp [h11]
    · refine ⟨fun i : Fin 6 => if i.val = 1 ∨ i.val = 2 ∨ i.val = 3 then 1 else 0,
        fun (i : Fin 6) hi => ?_, fun (k : Fin 3) => ?_⟩
      · fin_cases i <;> simp_all [fanoMSP]
      · change (∑ i : Fin 6, (if i.val = 1 ∨ i.val = 2 ∨ i.val = 3 then (1 : F) else 0) *
          (fanoMSP F).mat i k) = (fanoMSP F).target k
        rw [Fin.sum_univ_six]
        fin_cases k <;> dsimp [fanoMSP] <;> simp [h11]
    · refine ⟨fun i : Fin 6 => if i.val = 3 ∨ i.val = 4 ∨ i.val = 5 then 1 else 0,
        fun (i : Fin 6) hi => ?_, fun (k : Fin 3) => ?_⟩
      · fin_cases i <;> simp_all [fanoMSP]
      · change (∑ i : Fin 6, (if i.val = 3 ∨ i.val = 4 ∨ i.val = 5 then (1 : F) else 0) *
          (fanoMSP F).mat i k) = (fanoMSP F).target k
        rw [Fin.sum_univ_six]
        fin_cases k <;> dsimp [fanoMSP] <;> simp [h11]

/-- Complementary partner in the Fano matroid 2-element minterms `{0,3}`, `{1,4}`, `{2,5}`. -/
private def fanoPartner : Fin 6 → Fin 6
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 2

private theorem fanoPartner_pair (i : Fin 6) :
    fanoAccessFn (chi ({i, fanoPartner i} : Finset (Fin 6))) = true := by
  fin_cases i <;> decide

private theorem fanoPartner_single (i : Fin 6) :
    fanoAccessFn (chi ({fanoPartner i} : Finset (Fin 6))) = false := by
  fin_cases i <;> decide

/-- Every monotone span program computing `fanoAccessFn` has surjective row labels. -/
private theorem fanoAccessFn_label_surjective {F : Type} [Field F] {P : MonotoneSpanProgram F 6}
    (hP : MSPComputes P fanoAccessFn) : Function.Surjective P.label := by
  intro i
  by_contra hnot
  have hnone : ∀ r : Fin P.rows, P.label r ≠ i := fun r h => hnot ⟨r, h⟩
  obtain ⟨c, hsupp, hspan⟩ := (hP _).mpr (fanoPartner_pair i)
  have hacc_j : mspAccepts P (chi ({fanoPartner i} : Finset (Fin 6))) := by
    refine ⟨c, fun r hr => hsupp r ?_, hspan⟩
    rw [chi_eq_false_iff] at hr ⊢
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with heq | heq
    · exact hnone r heq
    · exact hr (Finset.mem_singleton.mpr heq)
  have ht := (hP _).mp hacc_j
  rw [fanoPartner_single i] at ht
  exact Bool.false_ne_true ht

/-- Over every field `F`, every monotone span program computing `fanoAccessFn` has at least `6`
rows (every party is relevant). -/
theorem fanoAccessFn_msp_ge_six {F : Type} [Field F] {P : MonotoneSpanProgram F 6}
    (hP : MSPComputes P fanoAccessFn) : 6 ≤ P.size := by
  have := Fintype.card_le_of_surjective P.label (fanoAccessFn_label_surjective hP)
  simpa [MonotoneSpanProgram.size] using this

/-- Over every field `F` with `(2 : F) = 0`, `minMSPSize F fanoAccessFn = 6`. -/
theorem fanoAccessFn_minMSPSize_char2 {F : Type} [Field F] (h2 : (2 : F) = 0) :
    minMSPSize F fanoAccessFn = 6 :=
  le_antisymm
    (minMSPSize_le_of_computes (fanoMSP_computes_of_char2 h2))
    (le_minMSPSize_of_lb fanoAccessFn_isValidAccessStructure.1 fun _ hP =>
      fanoAccessFn_msp_ge_six hP)

/-- **Unconditional Characteristic-`≠ 2` Lower Bound on the Fano Access Structure:**
Over every field `F` with `(2 : F) ≠ 0`, every monotone span program computing `fanoAccessFn`
requires at least `7` rows (`7 ≤ minMSPSize F fanoAccessFn`). -/
theorem fanoAccessFn_minMSPSize_charNe2 {F : Type} [Field F] (h2 : (2 : F) ≠ 0) :
    7 ≤ minMSPSize F fanoAccessFn := by
  refine le_minMSPSize_of_lb fanoAccessFn_isValidAccessStructure.1 fun P hP => ?_
  by_contra hlt
  have hle6 : P.rows ≤ 6 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
  have hge6 : 6 ≤ P.rows := fanoAccessFn_msp_ge_six hP
  have hrows : P.rows = 6 := le_antisymm hle6 hge6
  have hbij : Function.Bijective P.label :=
    (Fintype.bijective_iff_surjective_and_card P.label).mpr
      ⟨fanoAccessFn_label_surjective hP, by simp [hrows]⟩
  let e : Fin 6 ≃ Fin P.rows := (Equiv.ofBijective P.label hbij).symm
  have he_lab : ∀ i : Fin 6, P.label (e i) = i := fun i =>
    Equiv.apply_symm_apply (Equiv.ofBijective P.label hbij) i
  let row : Fin 6 → Fin P.cols → F := fun i => P.mat (e i)
  -- Helper: accepting a subset `S` yields coefficients on `Fin 6` supported on `S`.
  have hacc_vec : ∀ S : Finset (Fin 6), fanoAccessFn (chi S) = true →
      ∃ c : Fin 6 → F, (∀ i : Fin 6, i ∉ S → c i = 0) ∧
        ∀ k : Fin P.cols, (∑ i : Fin 6, c i * row i k) = P.target k := by
    intro S hS
    obtain ⟨c, hsupp, hspan⟩ := (hP (chi S)).mpr hS
    refine ⟨fun i => c (e i), fun i hi => ?_, fun k => ?_⟩
    · apply hsupp (e i)
      rw [he_lab i, chi_eq_false_iff]
      exact hi
    · rw [← hspan k, ← Equiv.sum_comp e]
  -- Helper: rejecting a subset `S` yields a dual vector orthogonal to `row i` for `i ∈ S`.
  have hrej_dual : ∀ S : Finset (Fin 6), fanoAccessFn (chi S) = false →
      ∃ ψ : Fin P.cols → F,
        (∑ k : Fin P.cols, P.target k * ψ k) = 1 ∧
        ∀ i ∈ S, (∑ k : Fin P.cols, row i k * ψ k) = 0 := by
    intro S hS
    have hnot : ¬ mspAccepts P (chi S) := fun h => by
      have ht := (hP _).mp h
      rw [hS] at ht
      exact Bool.false_ne_true ht
    obtain ⟨ψ, h1, h0⟩ := exists_dual_of_not_mspAccepts P (chi S) hnot
    refine ⟨ψ, h1, fun i hi => h0 (e i) ?_⟩
    rw [he_lab i, chi_eq_true_iff]
    exact hi
  -- Extract linear combinations for `{0,3}`, `{1,4}`, `{2,5}`, `{0,1,5}`.
  obtain ⟨c03, hc03_supp, hc03_span⟩ := hacc_vec {0, 3} (by decide)
  obtain ⟨c14, hc14_supp, hc14_span⟩ := hacc_vec {1, 4} (by decide)
  obtain ⟨c25, hc25_supp, hc25_span⟩ := hacc_vec {2, 5} (by decide)
  obtain ⟨c015, hc015_supp, hc015_span⟩ := hacc_vec {0, 1, 5} (by decide)
  have h03 : ∀ k, c03 0 * row 0 k + c03 3 * row 3 k = P.target k := fun k => by
    have h := hc03_span k
    rw [Fin.sum_univ_six] at h
    have h1 : c03 1 = 0 := hc03_supp 1 (by decide)
    have h2' : c03 2 = 0 := hc03_supp 2 (by decide)
    have h4 : c03 4 = 0 := hc03_supp 4 (by decide)
    have h5 : c03 5 = 0 := hc03_supp 5 (by decide)
    simpa [h1, h2', h4, h5] using h
  have h14 : ∀ k, c14 1 * row 1 k + c14 4 * row 4 k = P.target k := fun k => by
    have h := hc14_span k
    rw [Fin.sum_univ_six] at h
    have h0 : c14 0 = 0 := hc14_supp 0 (by decide)
    have h2' : c14 2 = 0 := hc14_supp 2 (by decide)
    have h3 : c14 3 = 0 := hc14_supp 3 (by decide)
    have h5 : c14 5 = 0 := hc14_supp 5 (by decide)
    simpa [h0, h2', h3, h5] using h
  have h25 : ∀ k, c25 2 * row 2 k + c25 5 * row 5 k = P.target k := fun k => by
    have h := hc25_span k
    rw [Fin.sum_univ_six] at h
    have h0 : c25 0 = 0 := hc25_supp 0 (by decide)
    have h1 : c25 1 = 0 := hc25_supp 1 (by decide)
    have h3 : c25 3 = 0 := hc25_supp 3 (by decide)
    have h4 : c25 4 = 0 := hc25_supp 4 (by decide)
    simpa [h0, h1, h3, h4] using h
  have h015 : ∀ k, c015 0 * row 0 k + c015 1 * row 1 k + c015 5 * row 5 k = P.target k := fun k => by
    have h := hc015_span k
    rw [Fin.sum_univ_six] at h
    have h2' : c015 2 = 0 := hc015_supp 2 (by decide)
    have h3 : c015 3 = 0 := hc015_supp 3 (by decide)
    have h4 : c015 4 = 0 := hc015_supp 4 (by decide)
    simpa [h2', h3, h4, add_assoc] using h
  -- Dot helper for evaluating a linear identity against any dual vector `ψ`.
  let dot : (Fin P.cols → F) → (Fin P.cols → F) → F := fun u ψ => ∑ k : Fin P.cols, u k * ψ k
  have hdot03 : ∀ ψ, c03 0 * dot (row 0) ψ + c03 3 * dot (row 3) ψ = dot P.target ψ := by
    intro ψ
    simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by rw [← h03 k]; ring
  have hdot14 : ∀ ψ, c14 1 * dot (row 1) ψ + c14 4 * dot (row 4) ψ = dot P.target ψ := by
    intro ψ
    simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by rw [← h14 k]; ring
  have hdot25 : ∀ ψ, c25 2 * dot (row 2) ψ + c25 5 * dot (row 5) ψ = dot P.target ψ := by
    intro ψ
    simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by rw [← h25 k]; ring
  have hdot015 : ∀ ψ,
      c015 0 * dot (row 0) ψ + c015 1 * dot (row 1) ψ + c015 5 * dot (row 5) ψ =
        dot P.target ψ := by
    intro ψ
    simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by rw [← h015 k]; ring
  -- Apply the four unauthorized triples `{0,1,2}`, `{0,4,5}`, `{1,3,5}`, `{2,3,4}`.
  obtain ⟨ψA, hA1, hA0⟩ := hrej_dual {0, 1, 2} (by decide)
  obtain ⟨ψB, hB1, hB0⟩ := hrej_dual {0, 4, 5} (by decide)
  obtain ⟨ψC, hC1, hC0⟩ := hrej_dual {1, 3, 5} (by decide)
  obtain ⟨ψD, hD1, hD0⟩ := hrej_dual {2, 3, 4} (by decide)
  -- From `ψA` (`{0,1,2}`): `c25 5 * dot (row 5) ψA = 1` and `c015 5 * dot (row 5) ψA = 1`, so `c015 5 = c25 5`.
  have hA_r5 : c25 5 * dot (row 5) ψA = 1 := by
    have h := hdot25 ψA
    have h20 : dot (row 2) ψA = 0 := hA0 2 (by decide)
    rw [h20, mul_zero, zero_add] at h
    exact h.trans hA1
  have hA_c5 : c015 5 * dot (row 5) ψA = 1 := by
    have h := hdot015 ψA
    have h00 : dot (row 0) ψA = 0 := hA0 0 (by decide)
    have h10 : dot (row 1) ψA = 0 := hA0 1 (by decide)
    rw [h00, h10, mul_zero, mul_zero, add_zero, zero_add] at h
    exact h.trans hA1
  have hc5_eq : c015 5 = c25 5 := by
    have hne : dot (row 5) ψA ≠ 0 := right_ne_zero_of_mul_eq_one hA_r5
    exact mul_right_cancel₀ hne (hA_c5.trans hA_r5.symm)
  -- From `ψB` (`{0,4,5}`): `c14 1 * dot (row 1) ψB = 1` and `c015 1 * dot (row 1) ψB = 1`, so `c015 1 = c14 1`.
  have hB_r1 : c14 1 * dot (row 1) ψB = 1 := by
    have h := hdot14 ψB
    have h40 : dot (row 4) ψB = 0 := hB0 4 (by decide)
    rw [h40, mul_zero, add_zero] at h
    exact h.trans hB1
  have hB_c1 : c015 1 * dot (row 1) ψB = 1 := by
    have h := hdot015 ψB
    have h00 : dot (row 0) ψB = 0 := hB0 0 (by decide)
    have h50 : dot (row 5) ψB = 0 := hB0 5 (by decide)
    rw [h00, h50, mul_zero, mul_zero, zero_add, add_zero] at h
    exact h.trans hB1
  have hc1_eq : c015 1 = c14 1 := by
    have hne : dot (row 1) ψB ≠ 0 := right_ne_zero_of_mul_eq_one hB_r1
    exact mul_right_cancel₀ hne (hB_c1.trans hB_r1.symm)
  -- From `ψC` (`{1,3,5}`): `c03 0 * dot (row 0) ψC = 1` and `c015 0 * dot (row 0) ψC = 1`, so `c015 0 = c03 0`.
  have hC_r0 : c03 0 * dot (row 0) ψC = 1 := by
    have h := hdot03 ψC
    have h30 : dot (row 3) ψC = 0 := hC0 3 (by decide)
    rw [h30, mul_zero, add_zero] at h
    exact h.trans hC1
  have hC_c0 : c015 0 * dot (row 0) ψC = 1 := by
    have h := hdot015 ψC
    have h10 : dot (row 1) ψC = 0 := hC0 1 (by decide)
    have h50 : dot (row 5) ψC = 0 := hC0 5 (by decide)
    rw [h10, h50, mul_zero, mul_zero, add_zero, add_zero] at h
    exact h.trans hC1
  have hc0_eq : c015 0 = c03 0 := by
    have hne : dot (row 0) ψC ≠ 0 := right_ne_zero_of_mul_eq_one hC_r0
    exact mul_right_cancel₀ hne (hC_c0.trans hC_r0.symm)
  -- From `ψD` (`{2,3,4}`): `c03 0 * dot (row 0) ψD = 1`, `c14 1 * dot (row 1) ψD = 1`, `c25 5 * dot (row 5) ψD = 1`.
  have hD_r0 : c03 0 * dot (row 0) ψD = 1 := by
    have h := hdot03 ψD
    have h30 : dot (row 3) ψD = 0 := hD0 3 (by decide)
    rw [h30, mul_zero, add_zero] at h
    exact h.trans hD1
  have hD_r1 : c14 1 * dot (row 1) ψD = 1 := by
    have h := hdot14 ψD
    have h40 : dot (row 4) ψD = 0 := hD0 4 (by decide)
    rw [h40, mul_zero, add_zero] at h
    exact h.trans hD1
  have hD_r5 : c25 5 * dot (row 5) ψD = 1 := by
    have h := hdot25 ψD
    have h20 : dot (row 2) ψD = 0 := hD0 2 (by decide)
    rw [h20, mul_zero, zero_add] at h
    exact h.trans hD1
  have hD_sum := hdot015 ψD
  rw [hc0_eq, hc1_eq, hc5_eq, hD_r0, hD_r1, hD_r5] at hD_sum
  have hD_sum' : (1 : F) + 1 + 1 = 1 := hD_sum.trans hD1
  -- `1 + 1 + 1 = 1` in `F`, hence `(2 : F) = 0`, contradicting `h2`.
  apply h2
  have h2eq : (2 : F) = 1 + 1 := one_add_one_eq_two.symm
  rw [h2eq]
  linear_combination hD_sum'

/-- **Unconditional Characteristic-`2` vs. Characteristic-`≠ 2` Separation (`fano_char2_vs_odd_char_separation`):**
For every field `F` with `(2 : F) ≠ 0`, `minMSPSize (ZMod 2) fanoAccessFn = 6 < 7 ≤ minMSPSize F fanoAccessFn`. -/
theorem fano_char2_vs_odd_char_separation (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    minMSPSize (ZMod 2) fanoAccessFn = 6 ∧ 7 ≤ minMSPSize F fanoAccessFn :=
  ⟨fanoAccessFn_minMSPSize_char2 (by decide), fanoAccessFn_minMSPSize_charNe2 h2⟩

/-- **Asymptotic Characteristic Contrast (`gal01_vs_tseitin_characteristic_contrast`):**
Pairs the unconditional all-field superpolynomial monotone span program lower bound
`gal01_explicit_superpoly_msp_lb` with the characteristic-sensitive lifted expander Tseitin result
`PNP.StronglyExpMonotoneSpanAtlas.explicit_expander_lifted_tseitin` (linear `𝔽₂`-MSP upper bound
versus linear Nullstellensatz degree lower bound over every field with `2 ≠ 0`). -/
theorem gal01_vs_tseitin_characteristic_contrast :
    (∀ (F : Type) [Field F] (d : Nat), ∃ n₀ : Nat, ∀ n ≥ n₀,
      n ^ d < minMSPSize F (gal01ExplicitFn n)) ∧
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
      minMSPSize (ZMod 2) fanoAccessFn = 6 ∧ 7 ≤ minMSPSize F fanoAccessFn) ∧
    (type_of% @PNP.StronglyExpMonotoneSpanAtlas.explicit_expander_lifted_tseitin) :=
  ⟨fun F _ => gal01_explicit_superpoly_msp_lb F,
   fun F _ h2 => fano_char2_vs_odd_char_separation F h2,
   @PNP.StronglyExpMonotoneSpanAtlas.explicit_expander_lifted_tseitin⟩

end CharContrast

end PNP.Gal01SuperpolyMonoSpanLBTheorem
