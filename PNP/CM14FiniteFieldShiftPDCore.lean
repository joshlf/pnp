/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CM14AlonNogaAndLovaszShifts
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Finite-Field Depth-3 Derivative Collapse Core (`CM14` Section 4 & Parameter Calibration)

This module formalizes the derivative-space collapse of unrestricted `Depth3SPS` (`ΣΠΣ`) circuits
over fixed finite fields `𝔽_q` (`q ≥ 2`, including `𝔽_2`), incorporating all four primary-text repairs
for Chillara–Mukhopadhyay (`arXiv:1401.0189v1`, Section 4 & Lemma 8):

1. **Homogeneous Linear-Part Rank (`Section 1`):**
   - Defines `gateLinSpace F G ≤ (Fin N → F)` and `gateLinRank F G` using only the homogeneous linear
     parts `L.coeffs` (avoiding the false affine `F_q^{N+1}` rank bug where `x_0` and `x_0 + 1` have
     no common zero despite augmented rank `2`).
   - Proves `exists_linIndep_factors` selecting an exact basis of `gateLinRank F G` factors.
2. **Low-Rank Gates: Formal `∂^I` Before `x^q = x` Reduction (`Section 2`):**
   - Proves every formal partial derivative of any order of a low-rank gate (`gateLinRank ≤ r₀`)
     remains in the polynomial subalgebra `gateSubalg F G B` *before* applying functional reduction
     `x^q = x` over `𝔽_q^N → 𝔽_q`, bounding the evaluated derivative dimension by `q ^ r₀`.
3. **High-Rank Gates & `(n + 1)`-Term Binomial Tail (`Section 3`):**
   - Proves `linEvalMap_surjective` and exact uniform fiber counts `affineEval_fiber_card` for
     linearly independent linear parts, together with `eval_tuplePDeriv_prod_eq_zero_of_many_zeros`
     (derivatives of order `≤ n` vanish whenever `> n` factors vanish).
   - Proves the exact `(n + 1)`-term binomial tail bound `binomial_tail_le_of_mul_le` under the
     repaired monotonicity condition `q * n ≤ r`.
4. **Uniform Base-2 Calibration (`Section 4`, `Lemma 8` & Covering Contradiction Bridge):**
   - Defines pure-integer base-2 parameters `cm14K q := Nat.clog 2 q`, `cm14L0 q := 320 * q * cm14K q`,
     `cm14R0 q n := (n * Nat.log 2 n) / (10 * cm14K q)`, and `cm14DeltaDenom q := 80 * q * cm14K q`
     working uniformly for all `q ≥ 2`.
   - Proves `cm14_depth3_error_set_lemma` (Lemma 8) and `cm14_downwardClosed_depth3_dim_le`,
     bounding `M.card ≤ N * q * C.size * q ^ (cm14R0 q n)` for any downward-closed multilinear
     family `M` contained in `pdSpaceLe F n C.toMvPoly`.
-/

set_option autoImplicit false

namespace PNP.CM14FiniteFieldShiftPDCore

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.CM14AlonNogaAndLovaszShifts

/-! ## Section 1: Homogeneous Linear-Part Rank of `Depth3SPS` Gates -/

/-- Homogeneous linear-part subspace `span_F { L.coeffs | L ∈ G.factors } ≤ (Fin N → F)` of a
`Depth3ProdGate`. Using `Fin N → F` rather than `Fin (N + 1) → F` ensures affine translations
like `x_0` and `x_0 + 1` do not inflate linear-part rank. -/
noncomputable def gateLinSpace (F : Type) [Field F] {N : Nat} (G : Depth3ProdGate F N) :
    Submodule F (Fin N → F) :=
  Submodule.span F (Set.range fun j : Fin G.factors.length => G.factors[j].coeffs)

/-- Homogeneous linear-part rank of a `Depth3ProdGate`. -/
noncomputable def gateLinRank (F : Type) [Field F] {N : Nat} (G : Depth3ProdGate F N) : Nat :=
  Module.finrank F (gateLinSpace F G)

/-- Extending a linearly independent family on `B : Finset ι` by `a ∉ B` with `v a ∉ span (v '' B)`
preserves linear independence. -/
private theorem linearIndependent_insert_of_notMem_span {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {ι : Type*} [DecidableEq ι] (v : ι → V) {B : Finset ι} {a : ι}
    (haB : a ∉ B) (hli : LinearIndependent F (fun b : B => v b.1))
    (hmem : v a ∉ Submodule.span F (v '' (B : Set ι))) :
    LinearIndependent F (fun b : (insert a B : Finset ι) => v b.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let c' : ι → F := fun b => if hb : b ∈ insert a B then c ⟨b, hb⟩ else 0
  have hsplit : (∑ b : (insert a B : Finset ι), c b • v b.1) =
      c ⟨a, Finset.mem_insert_self a B⟩ • v a +
        ∑ b : B, c ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • v b.1 := by
    have hs1 : (∑ b : (insert a B : Finset ι), c b • v b.1) =
        ∑ b ∈ insert a B, c' b • v b := by
      rw [← Finset.sum_coe_sort (insert a B) (fun b => c' b • v b)]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [c']
      split_ifs with hb
      · rfl
      · exact absurd b.2 hb
    have hs2 : (∑ b : B, c ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • v b.1) =
        ∑ b ∈ B, c' b • v b := by
      rw [← Finset.sum_coe_sort B (fun b => c' b • v b)]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [c']
      split_ifs with hb
      · rfl
      · exact absurd (Finset.mem_insert_of_mem b.2) hb
    rw [hs1, Finset.sum_insert haB, ← hs2]
    dsimp only [c']
    split_ifs with ha
    · rfl
    · exact absurd (Finset.mem_insert_self a B) ha
  rw [hsplit] at hc
  have hca : c ⟨a, Finset.mem_insert_self a B⟩ = 0 := by
    by_contra hne
    have hvis : v a ∈ Submodule.span F (v '' (B : Set ι)) := by
      have heq : v a = -(c ⟨a, Finset.mem_insert_self a B⟩)⁻¹ •
          ∑ b : B, c ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • v b.1 := by
        have h1 : c ⟨a, Finset.mem_insert_self a B⟩ • v a =
            -(∑ b : B, c ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • v b.1) :=
          eq_neg_of_add_eq_zero_left hc
        calc v a = (c ⟨a, Finset.mem_insert_self a B⟩)⁻¹ •
              (c ⟨a, Finset.mem_insert_self a B⟩ • v a) := by
                rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (c ⟨a, Finset.mem_insert_self a B⟩)⁻¹ •
              (-(∑ b : B, c ⟨b.1, Finset.mem_insert_of_mem b.2⟩ • v b.1)) := by rw [h1]
          _ = _ := by rw [smul_neg, neg_smul]
      rw [heq]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨b.1, b.2, rfl⟩
    exact hmem hvis
  rw [hca, zero_smul, zero_add] at hc
  have hcB := (Fintype.linearIndependent_iff.mp hli)
    (fun b : B => c ⟨b.1, Finset.mem_insert_of_mem b.2⟩) hc
  intro b
  by_cases hba : b.1 = a
  · have hb : b = ⟨a, Finset.mem_insert_self a B⟩ := Subtype.ext hba
    rw [hb]; exact hca
  · have hbB : b.1 ∈ B := (Finset.mem_insert.mp b.2).resolve_left hba
    exact hcB ⟨b.1, hbB⟩

/-- Inductive greedy extraction of a linearly independent spanning subset from any finite family. -/
private theorem exists_linIndep_subset_span {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {ι : Type*} [DecidableEq ι] (v : ι → V) :
    ∀ S : Finset ι, ∃ B : Finset ι, B ⊆ S ∧
      LinearIndependent F (fun b : B => v b.1) ∧
      Submodule.span F (v '' (B : Set ι)) = Submodule.span F (v '' (S : Set ι)) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨∅, Finset.Subset.refl _, ?_, by simp⟩
      exact linearIndependent_empty_type
  | insert a S ha ih =>
      obtain ⟨B, hBS, hli, hspan⟩ := ih
      by_cases hmem : v a ∈ Submodule.span F (v '' (B : Set ι))
      · refine ⟨B, hBS.trans (Finset.subset_insert a S), hli, ?_⟩
        rw [hspan, Finset.coe_insert, Set.image_insert_eq]
        apply le_antisymm
        · exact Submodule.span_mono (Set.subset_insert _ _)
        · rw [Submodule.span_le]
          rintro y (rfl | hy)
          · rwa [← hspan]
          · exact Submodule.subset_span hy
      · have haB : a ∉ B := fun h => ha (hBS h)
        refine ⟨insert a B, Finset.insert_subset_insert a hBS,
          linearIndependent_insert_of_notMem_span v haB hli hmem, ?_⟩
        rw [Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq, Set.image_insert_eq,
          Submodule.span_insert, Submodule.span_insert, hspan]

/-- Every `Depth3ProdGate` admits a subset `B` of factor indices of cardinality `gateLinRank F G`
whose homogeneous linear parts form a basis of `gateLinSpace F G`. -/
theorem exists_linIndep_factors (F : Type) [Field F] {N : Nat} (G : Depth3ProdGate F N) :
    ∃ B : Finset (Fin G.factors.length),
      B.card = gateLinRank F G ∧
      LinearIndependent F (fun b : B => G.factors[b.1].coeffs) ∧
      Submodule.span F (Set.range fun b : B => G.factors[b.1].coeffs) = gateLinSpace F G := by
  obtain ⟨B, _, hli, hspan⟩ :=
    exists_linIndep_subset_span (F := F) (V := Fin N → F)
      (fun j : Fin G.factors.length => G.factors[j].coeffs) Finset.univ
  have hrangeB : Set.range (fun b : B => G.factors[b.1].coeffs) =
      (fun j : Fin G.factors.length => G.factors[j].coeffs) '' (B : Set (Fin G.factors.length)) := by
    ext y
    constructor
    · rintro ⟨b, rfl⟩; exact ⟨b.1, b.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hrangeU : Set.range (fun j : Fin G.factors.length => G.factors[j].coeffs) =
      (fun j : Fin G.factors.length => G.factors[j].coeffs) ''
        ((Finset.univ : Finset (Fin G.factors.length)) : Set (Fin G.factors.length)) := by
    ext y
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and]
  rw [← hrangeB, ← hrangeU] at hspan
  refine ⟨B, ?_, hli, hspan⟩
  rw [gateLinRank, gateLinSpace, ← hspan, finrank_span_eq_card hli, Fintype.card_coe]

/-! ## Section 2: Low-Rank Gates — Formal Differentiation Before `x^q = x` Reduction -/

/-- Formal polynomial subalgebra of `MvPolynomial (Fin N) F` generated by the affine linear forms
indexed by `B : Finset (Fin G.factors.length)`. -/
noncomputable def gateSubalg (F : Type) [Field F] {N : Nat} (G : Depth3ProdGate F N)
    (B : Finset (Fin G.factors.length)) : Subalgebra F (MvPolynomial (Fin N) F) :=
  Algebra.adjoin F (Set.range fun b : B => G.factors[b.1].toMvPoly)

/-- Any factor whose linear part lies in the span of `B`'s linear parts belongs formally to
`gateSubalg F G B` (via constant adjustment `const_j - ∑ c_b * const_b`). -/
theorem factor_mem_gateSubalg (F : Type) [Field F] {N : Nat} (G : Depth3ProdGate F N)
    (B : Finset (Fin G.factors.length))
    (hspan : Submodule.span F (Set.range fun b : B => G.factors[b.1].coeffs) = gateLinSpace F G)
    (j : Fin G.factors.length) :
    G.factors[j].toMvPoly ∈ gateSubalg F G B := by
  have hj : G.factors[j].coeffs ∈
      Submodule.span F (Set.range fun b : B => G.factors[b.1].coeffs) := by
    rw [hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hj
  obtain ⟨c, hc⟩ := hj
  let d : F := G.factors[j].const - ∑ b : B, c b * G.factors[b.1].const
  have hpoly : G.factors[j].toMvPoly =
      algebraMap F (MvPolynomial (Fin N) F) d +
        ∑ b : B, MvPolynomial.C (c b) * G.factors[b.1].toMvPoly := by
    have hlin : (∑ i : Fin N, MvPolynomial.C (G.factors[j].coeffs i) * MvPolynomial.X i) =
        ∑ b : B, MvPolynomial.C (c b) *
          (∑ i : Fin N, MvPolynomial.C (G.factors[b.1].coeffs i) * MvPolynomial.X i) := by
      have hcoord : ∀ i : Fin N,
          G.factors[j].coeffs i = ∑ b : B, c b * G.factors[b.1].coeffs i := by
        intro i
        have := congrFun hc i
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this.symm
      simp_rw [hcoord, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    simp only [LinearForm.toMvPoly, MvPolynomial.algebraMap_eq, d, map_sub, map_sum, map_mul,
      mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [hlin]
    simp only [Finset.mul_sum, ← mul_assoc, ← map_mul]
    ring
  rw [hpoly]
  refine Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ d) ?_
  refine Subalgebra.sum_mem _ fun b _ => ?_
  rw [← MvPolynomial.algebraMap_eq]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (c b)) ?_
  exact Algebra.subset_adjoin ⟨b, rfl⟩

private theorem list_map_prod_eq_fin_prod {α β : Type*} [CommMonoid β]
    (f : α → β) : ∀ (l : List α), (l.map f).prod = ∏ j : Fin l.length, f l[j]
  | [] => by simp
  | a :: as => by
      rw [List.map_cons, List.prod_cons, list_map_prod_eq_fin_prod f as]
      symm
      exact (Fin.prod_univ_succ fun j : Fin (as.length + 1) => f (a :: as)[j.1])

/-- The full formal polynomial `G.toMvPoly` belongs to `gateSubalg F G B`. -/
theorem gate_toMvPoly_mem_gateSubalg (F : Type) [Field F] {N : Nat} (G : Depth3ProdGate F N)
    (B : Finset (Fin G.factors.length))
    (hspan : Submodule.span F (Set.range fun b : B => G.factors[b.1].coeffs) = gateLinSpace F G) :
    G.toMvPoly ∈ gateSubalg F G B := by
  unfold Depth3ProdGate.toMvPoly
  rw [← MvPolynomial.algebraMap_eq]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ G.coeff) ?_
  rw [list_map_prod_eq_fin_prod LinearForm.toMvPoly G.factors]
  exact Subalgebra.prod_mem _ fun j _ => factor_mem_gateSubalg F G B hspan j

/-- `gateSubalg F G B` is closed under formal partial differentiation `MvPolynomial.pderiv i`
before any finite-field functional reduction. -/
theorem pderiv_mem_gateSubalg (F : Type) [Field F] {N : Nat} (G : Depth3ProdGate F N)
    (B : Finset (Fin G.factors.length)) (i : Fin N) {p : MvPolynomial (Fin N) F}
    (hp : p ∈ gateSubalg F G B) :
    MvPolynomial.pderiv i p ∈ gateSubalg F G B := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨b, rfl⟩
    rw [linearForm_pderiv_toMvPoly, ← MvPolynomial.algebraMap_eq]
    exact Subalgebra.algebraMap_mem _ _
  · intro r
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C]
    exact Subalgebra.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Subalgebra.add_mem _ hx hy
  · intro x y hx_mem hy_mem hx hy
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Subalgebra.add_mem _
      (Subalgebra.mul_mem _ hx_mem hy)
      (Subalgebra.mul_mem _ hy_mem hx)

/-- Every iterated formal partial derivative `tuplePDeriv w G.toMvPoly` (of arbitrary order `k`)
lies formally in `gateSubalg F G B`. -/
theorem tuplePDeriv_gate_mem_gateSubalg (F : Type) [Field F] {N : Nat} (G : Depth3ProdGate F N)
    (B : Finset (Fin G.factors.length))
    (hspan : Submodule.span F (Set.range fun b : B => G.factors[b.1].coeffs) = gateLinSpace F G) :
    {k : Nat} → (w : Fin k → Fin N) → tuplePDeriv w G.toMvPoly ∈ gateSubalg F G B
  | 0, _ => gate_toMvPoly_mem_gateSubalg F G B hspan
  | _ + 1, w => by
      rw [tuplePDeriv_succ]
      exact pderiv_mem_gateSubalg F G B (w 0)
        (tuplePDeriv_gate_mem_gateSubalg F G B hspan (fun j => w j.succ))

/-- Canonical exponent reduction into `Fin q` modulo `y^q = y` (`q = Fintype.card F ≥ 2`). -/
def reduceExpFin (q e : Nat) (hq : 2 ≤ q) : Fin q :=
  if e = 0 then ⟨0, by omega⟩ else ⟨1 + (e - 1) % (q - 1), by
    have hm := Nat.mod_lt (e - 1) (by omega : 0 < q - 1)
    omega⟩

/-- Functional `x^q = x` power identity over any finite field `F`:
`y ^ e = y ^ (reduceExpFin q e).val`. -/
theorem finiteField_pow_reduceExpFin (F : Type) [Field F] [Fintype F] (y : F) (e : Nat) :
    y ^ e = y ^ (reduceExpFin (Fintype.card F) e (two_le_card_finiteField F)).val := by
  have hq : 2 ≤ Fintype.card F := two_le_card_finiteField F
  dsimp only [reduceExpFin]
  split_ifs with he
  · subst he; simp
  · have hdiv : e = 1 + (e - 1) % (Fintype.card F - 1) +
        (Fintype.card F - 1) * ((e - 1) / (Fintype.card F - 1)) := by
      have hm := Nat.div_add_mod (e - 1) (Fintype.card F - 1)
      omega
    by_cases hy : y = 0
    · subst hy
      have hp1 : 0 < e := Nat.pos_of_ne_zero he
      have hp2 : 0 < 1 + (e - 1) % (Fintype.card F - 1) := by omega
      rw [zero_pow hp1.ne', zero_pow hp2.ne']
    · nth_rw 1 [hdiv]
      rw [pow_add, pow_mul, FiniteField.pow_card_sub_one_eq_one y hy, one_pow, mul_one]

/-- Span of the `q ^ B.card` reduced power-products `∏ b : B, (L_b(x)) ^ (e b)` in `(Fin N → F) → F`. -/
noncomputable def lowRankEvalSpan (F : Type) [Field F] [Fintype F] {N : Nat}
    (G : Depth3ProdGate F N) (B : Finset (Fin G.factors.length)) :
    Submodule F ((Fin N → F) → F) :=
  Submodule.span F (Set.range fun e : B → Fin (Fintype.card F) =>
    fun x : Fin N → F => ∏ b : B, (MvPolynomial.eval x G.factors[b.1].toMvPoly) ^ (e b).val)

/-- Dimension of `lowRankEvalSpan F G B` is at most `(Fintype.card F) ^ B.card`. -/
theorem finrank_lowRankEvalSpan_le (F : Type) [Field F] [Fintype F] {N : Nat}
    (G : Depth3ProdGate F N) (B : Finset (Fin G.factors.length)) :
    Module.finrank F (lowRankEvalSpan F G B) ≤ (Fintype.card F) ^ B.card := by
  classical
  unfold lowRankEvalSpan
  refine (finrank_span_le_card _).trans ?_
  calc (Set.range fun e : B → Fin (Fintype.card F) =>
          fun x : Fin N → F => ∏ b : B, (MvPolynomial.eval x G.factors[b.1].toMvPoly) ^ (e b).val).toFinset.card
      ≤ Fintype.card (B → Fin (Fintype.card F)) := by
        rw [Set.toFinset_card]
        exact Fintype.card_range_le _
    _ = (Fintype.card F) ^ B.card := by simp

/-- Every polynomial `p ∈ gateSubalg F G B` evaluates as a function `Fin N → F → F` inside
`lowRankEvalSpan F G B`. -/
theorem evalLinear_mem_lowRankEvalSpan (F : Type) [Field F] [Fintype F] {N : Nat}
    (G : Depth3ProdGate F N) (B : Finset (Fin G.factors.length))
    {p : MvPolynomial (Fin N) F} (hp : p ∈ gateSubalg F G B) :
    evalLinear F N p ∈ lowRankEvalSpan F G B := by
  classical
  have hq : 2 ≤ Fintype.card F := two_le_card_finiteField F
  have hone : (1 : (Fin N → F) → F) ∈ lowRankEvalSpan F G B := by
    have heq : (1 : (Fin N → F) → F) =
        fun x => ∏ b : B, (MvPolynomial.eval x G.factors[b.1].toMvPoly) ^
          ((fun _ : B => (⟨0, by omega⟩ : Fin (Fintype.card F))) b).val := by
      funext x; simp
    rw [heq]
    exact Submodule.subset_span ⟨_, rfl⟩
  have hmul : ∀ {f g : (Fin N → F) → F},
      f ∈ lowRankEvalSpan F G B → g ∈ lowRankEvalSpan F G B →
      f * g ∈ lowRankEvalSpan F G B := by
    intro f g hf hg
    induction hf using Submodule.span_induction with
    | mem u hu =>
        obtain ⟨e₁, rfl⟩ := hu
        induction hg using Submodule.span_induction with
        | mem v hv =>
            obtain ⟨e₂, rfl⟩ := hv
            let e₃ : B → Fin (Fintype.card F) :=
              fun b => reduceExpFin (Fintype.card F) ((e₁ b).val + (e₂ b).val) hq
            have heq : (fun x : Fin N → F =>
                  ∏ b : B, (MvPolynomial.eval x G.factors[b.1].toMvPoly) ^ (e₁ b).val) *
                (fun x : Fin N → F =>
                  ∏ b : B, (MvPolynomial.eval x G.factors[b.1].toMvPoly) ^ (e₂ b).val) =
                fun x : Fin N → F =>
                  ∏ b : B, (MvPolynomial.eval x G.factors[b.1].toMvPoly) ^ (e₃ b).val := by
              funext x
              simp only [Pi.mul_apply, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun b _ => ?_
              rw [← pow_add, finiteField_pow_reduceExpFin]
            rw [heq]
            exact Submodule.subset_span ⟨e₃, rfl⟩
        | zero => simp
        | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
        | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨b, rfl⟩
    let e_b : B → Fin (Fintype.card F) :=
      fun b' => if b' = b then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have heq : evalLinear F N G.factors[b.1].toMvPoly =
        fun x : Fin N → F =>
          ∏ b' : B, (MvPolynomial.eval x G.factors[b'.1].toMvPoly) ^ (e_b b').val := by
      funext x
      simp only [evalLinear_apply, e_b]
      rw [Finset.prod_eq_single b]
      · simp
      · intro b' _ hne
        simp [hne]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [heq]
    exact Submodule.subset_span ⟨e_b, rfl⟩
  · intro r
    have heq : evalLinear F N (algebraMap F (MvPolynomial (Fin N) F) r) =
        r • (1 : (Fin N → F) → F) := by
      funext x; simp [MvPolynomial.algebraMap_eq]
    rw [heq]
    exact Submodule.smul_mem _ r hone
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro x y _ _ hx hy
    have hxy : evalLinear F N (x * y) = evalLinear F N x * evalLinear F N y :=
      (evalAlgHom F N).map_mul x y
    rw [hxy]
    exact hmul hx hy

/-- **Low-Rank Gate Functional Derivative Bound (`[CM14-E2]`):**
For any `G : Depth3ProdGate F N` with `gateLinRank F G ≤ r₀`, all formal partial derivatives
`tuplePDeriv w G.toMvPoly` (of arbitrary order `k`) evaluate inside a single subspace `V_G` of
dimension at most `(Fintype.card F) ^ r₀`. -/
theorem low_rank_gate_pd_eval_dim_le (F : Type) [Field F] [Fintype F] {N : Nat}
    (G : Depth3ProdGate F N) {r₀ : Nat} (hr : gateLinRank F G ≤ r₀) :
    ∃ V : Submodule F ((Fin N → F) → F),
      Module.finrank F V ≤ (Fintype.card F) ^ r₀ ∧
      ∀ (k : Nat) (w : Fin k → Fin N), evalLinear F N (tuplePDeriv w G.toMvPoly) ∈ V := by
  obtain ⟨B, hBcard, _, hBspan⟩ := exists_linIndep_factors F G
  refine ⟨lowRankEvalSpan F G B, ?_, ?_⟩
  · refine (finrank_lowRankEvalSpan_le F G B).trans ?_
    rw [hBcard]
    exact Nat.pow_le_pow_right (Nat.le_trans (by decide : 1 ≤ 2) (two_le_card_finiteField F)) hr
  · intro k w
    exact evalLinear_mem_lowRankEvalSpan F G B (tuplePDeriv_gate_mem_gateSubalg F G B hBspan w)

/-! ## Section 3: High-Rank Gates, Surjectivity, and `(n + 1)`-Term Binomial Tail -/

/-- Homogeneous linear evaluation map `x ↦ (b ↦ ∑ i, (L b).coeffs i * x i)`. -/
def linEvalMap (F : Type) [CommSemiring F] {N r : Nat} (L : Fin r → LinearForm F N) :
    (Fin N → F) →ₗ[F] (Fin r → F) where
  toFun x b := ∑ i : Fin N, (L b).coeffs i * x i
  map_add' x y := by
    funext b; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- If the homogeneous linear parts `(L b).coeffs` are linearly independent in `Fin N → F`,
then `linEvalMap F L` is surjective onto `Fin r → F`. -/
theorem linEvalMap_surjective (F : Type) [Field F] {N r : Nat} (L : Fin r → LinearForm F N)
    (hli : LinearIndependent F (fun b => (L b).coeffs)) :
    Function.Surjective (linEvalMap F L) := by
  classical
  intro y
  let v : Fin r → (Fin N → F) := fun b => (L b).coeffs
  let S : Submodule F (Fin N → F) := Submodule.span F (Set.range v)
  let bas : Module.Basis (Fin r) F S := Module.Basis.span hli
  let φ₀ : S →ₗ[F] F := bas.constr F y
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl S
  let proj : (Fin N → F) →ₗ[F] S := Submodule.projectionOnto S K hK
  let φ : (Fin N → F) →ₗ[F] F := φ₀.comp proj
  refine ⟨fun i => φ (Pi.single i 1), ?_⟩
  funext b
  dsimp only [linEvalMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hsum : (∑ i : Fin N, v b i * φ (Pi.single i 1)) = φ (v b) := by
    have hv : v b = ∑ i : Fin N, v b i • Pi.single i (1 : F) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Ne.symm hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    conv_rhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [hsum]
  have hvbS : v b ∈ S := Submodule.subset_span ⟨b, rfl⟩
  have hproj : proj (v b) = ⟨v b, hvbS⟩ := Submodule.projectionOnto_apply_left hK ⟨v b, hvbS⟩
  have hbas : (⟨v b, hvbS⟩ : S) = bas b :=
    (Module.Basis.span_apply hli b).symm
  dsimp only [φ, LinearMap.comp_apply]
  rw [hproj, hbas]
  exact bas.constr_basis F y b

/-- Affine evaluation `x ↦ (b ↦ MvPolynomial.eval x (L b).toMvPoly)`. -/
noncomputable def affEvalMap (F : Type) [CommSemiring F] {N r : Nat} (L : Fin r → LinearForm F N)
    (x : Fin N → F) : Fin r → F :=
  fun b => MvPolynomial.eval x (L b).toMvPoly

/-- `affEvalMap F L x` splits as `(const + linEvalMap F L x)`. -/
theorem affEvalMap_eq (F : Type) [CommSemiring F] {N r : Nat} (L : Fin r → LinearForm F N)
    (x : Fin N → F) :
    affEvalMap F L x = (fun b => (L b).const) + linEvalMap F L x := by
  funext b
  simp [affEvalMap, linEvalMap, LinearForm.toMvPoly]

open Classical in
/-- Exact uniform fiber cardinality identity: for linearly independent `L : Fin r → LinearForm F N`
and any `BadY : Finset (Fin r → F)`,
`q ^ r * (univ.filter (fun x => affEvalMap F L x ∈ BadY)).card = BadY.card * q ^ N`. -/
theorem affineEval_fiber_card (F : Type) [Field F] [Fintype F] {N r : Nat}
    (L : Fin r → LinearForm F N) (hli : LinearIndependent F (fun b => (L b).coeffs))
    (BadY : Finset (Fin r → F)) :
    (Fintype.card F) ^ r *
        (Finset.univ.filter fun x : Fin N → F => affEvalMap F L x ∈ BadY).card =
      BadY.card * (Fintype.card F) ^ N := by
  classical
  let q := Fintype.card F
  have hsurj := linEvalMap_surjective F L hli
  let K := LinearMap.ker (linEvalMap F L)
  have hfib : ∀ y : Fin r → F,
      (Finset.univ.filter fun x : Fin N → F => affEvalMap F L x = y).card = Fintype.card K := by
    intro y
    obtain ⟨x₀, hx₀⟩ := hsurj (y - fun b => (L b).const)
    have hx₀_aff : affEvalMap F L x₀ = y := by
      rw [affEvalMap_eq, hx₀, add_sub_cancel]
    have hbij : (Finset.univ.filter fun x : Fin N → F => affEvalMap F L x = y) =
        Finset.image (fun k : K => k.1 + x₀) Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx
        have hlin : linEvalMap F L (x - x₀) = 0 := by
          rw [map_sub]
          have h1 := congrArg (· - fun b => (L b).const) hx
          have h2 := congrArg (· - fun b => (L b).const) hx₀_aff
          simp only [affEvalMap_eq, add_sub_cancel_left] at h1 h2
          rw [h1, h2, sub_self]
        exact ⟨⟨x - x₀, hlin⟩, sub_add_cancel x x₀⟩
      · rintro ⟨k, rfl⟩
        rw [affEvalMap_eq, map_add, LinearMap.mem_ker.mp k.2, zero_add, ← affEvalMap_eq]
        exact hx₀_aff
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro k₁ k₂ h
      exact Subtype.ext (add_right_cancel h)
  have huniv : (Finset.univ : Finset (Fin N → F)).card = q ^ r * Fintype.card K := by
    have hpart : (Finset.univ : Finset (Fin N → F)) =
        Finset.biUnion Finset.univ
          (fun y : Fin r → F => Finset.univ.filter fun x => affEvalMap F L x = y) := by
      ext x; simp
    rw [hpart, Finset.card_biUnion]
    · simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        smul_eq_mul]
      rfl
    · intro y₁ _ y₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx₁ hx₂
      exact hne (hx₁.symm.trans hx₂)
  have hbad : (Finset.univ.filter fun x : Fin N → F => affEvalMap F L x ∈ BadY).card =
      BadY.card * Fintype.card K := by
    have hpart : (Finset.univ.filter fun x : Fin N → F => affEvalMap F L x ∈ BadY) =
        BadY.biUnion (fun y => Finset.univ.filter fun x => affEvalMap F L x = y) := by
      ext x; simp
    rw [hpart, Finset.card_biUnion]
    · simp_rw [hfib, Finset.sum_const, smul_eq_mul]
    · intro y₁ _ y₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx₁ hx₂
      exact hne (hx₁.symm.trans hx₂)
  have hN : (Finset.univ : Finset (Fin N → F)).card = q ^ N := by simp [q]
  rw [hbad, ← hN, huniv]
  dsimp only [q]
  ring

/-- `tuplePDeriv w` commutes with `MvPolynomial.pderiv i`. -/
private theorem tuplePDeriv_pderiv_comm {F : Type} [CommSemiring F] {N : Nat} :
    {k : Nat} → (w : Fin k → Fin N) → (i : Fin N) → (p : MvPolynomial (Fin N) F) →
      tuplePDeriv w (MvPolynomial.pderiv i p) = MvPolynomial.pderiv i (tuplePDeriv w p)
  | 0, _, _, _ => rfl
  | _ + 1, w, i, p => by
      simp only [tuplePDeriv_succ]
      rw [tuplePDeriv_pderiv_comm (fun j => w j.succ) i p, pderiv_comm]

/-- First partial derivative of a list product of `LinearForm`s. -/
private theorem pderiv_list_linearForm_prod {F : Type} [CommSemiring F] {N : Nat} (i : Fin N) :
    ∀ (fs : List (LinearForm F N)),
      MvPolynomial.pderiv i (fs.map LinearForm.toMvPoly).prod =
        ∑ j : Fin fs.length,
          MvPolynomial.C (fs[j].coeffs i) * ((fs.eraseIdx j.val).map LinearForm.toMvPoly).prod
  | [] => by simp
  | L :: ls => by
      simp only [List.map_cons, List.prod_cons, Derivation.leibniz, linearForm_pderiv_toMvPoly,
        smul_eq_mul, pderiv_list_linearForm_prod i ls, Fin.sum_univ_succ, List.length_cons,
        Fin.val_zero, List.eraseIdx_zero, List.tail_cons, Fin.val_succ,
        List.eraseIdx_cons_succ, Finset.mul_sum]
      rw [add_comm]
      congr 1
      · rw [mul_comm]; rfl
      · refine Finset.sum_congr rfl fun j _ => ?_
        change (L.toMvPoly * (MvPolynomial.C (ls[j.1].coeffs i) *
            ((ls.eraseIdx j.1).map LinearForm.toMvPoly).prod)) =
          MvPolynomial.C (ls[j.1].coeffs i) *
            (L.toMvPoly * ((ls.eraseIdx j.1).map LinearForm.toMvPoly).prod)
        ring

/-- Distributing `tuplePDeriv w` over `Finset.sum`. -/
private theorem tuplePDeriv_finset_sum {F : Type} [CommSemiring F] {N : Nat} {ι : Type*} :
    ∀ (k : Nat) (wk : Fin k → Fin N) (s : Finset ι) (f : ι → MvPolynomial (Fin N) F),
      tuplePDeriv wk (∑ j ∈ s, f j) = ∑ j ∈ s, tuplePDeriv wk (f j)
  | 0, _, _, _ => rfl
  | k + 1, wk, s, f => by
      simp only [tuplePDeriv_succ]
      rw [tuplePDeriv_finset_sum k (fun j => wk j.succ) s f, map_sum]

/-- If strictly more than `k` factors in `fs` vanish at `x`, then every `k`-th partial derivative
of `(fs.map LinearForm.toMvPoly).prod` vanishes at `x`. -/
theorem eval_tuplePDeriv_prod_eq_zero_of_many_zeros (F : Type) [CommSemiring F] {N : Nat} :
    ∀ (k : Nat) (w : Fin k → Fin N) (fs : List (LinearForm F N)) (x : Fin N → F)
      (S : Finset (Fin fs.length)),
      k < S.card →
      (∀ j ∈ S, MvPolynomial.eval x fs[j.1].toMvPoly = 0) →
      MvPolynomial.eval x (tuplePDeriv w (fs.map LinearForm.toMvPoly).prod) = 0
  | 0, _, fs, x, S, hcard, hzero => by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      simp only [tuplePDeriv_zero, map_list_prod, List.map_map]
      exact List.prod_eq_zero (List.mem_map.mpr ⟨fs[j.1], List.getElem_mem j.2, hzero j hj⟩)
  | k + 1, w, fs, x, S, hcard, hzero => by
      classical
      have hcomm : tuplePDeriv w (fs.map LinearForm.toMvPoly).prod =
          tuplePDeriv (fun t : Fin k => w t.succ)
            (MvPolynomial.pderiv (w 0) (fs.map LinearForm.toMvPoly).prod) := by
        rw [tuplePDeriv_succ, tuplePDeriv_pderiv_comm]
      rw [hcomm, pderiv_list_linearForm_prod]
      have hsum : tuplePDeriv (fun t : Fin k => w t.succ)
            (∑ j : Fin fs.length, MvPolynomial.C (fs[j].coeffs (w 0)) *
              ((fs.eraseIdx j.1).map LinearForm.toMvPoly).prod) =
          ∑ j : Fin fs.length, MvPolynomial.C (fs[j].coeffs (w 0)) *
            tuplePDeriv (fun t : Fin k => w t.succ)
              (((fs.eraseIdx j.1).map LinearForm.toMvPoly).prod) := by
        rw [tuplePDeriv_finset_sum]
        refine Finset.sum_congr rfl fun j _ => tuplePDeriv_C_mul _ _ _
      rw [hsum, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_mul]
      refine mul_eq_zero_of_right _ ?_
      have hlen_lt : ∀ m : Fin fs.length, m ≠ j →
          (if m.1 < j.1 then m.1 else m.1 - 1) < (fs.eraseIdx j.1).length := by
        intro m hmj
        have hm := m.isLt
        have hjlt := j.isLt
        rw [List.length_eraseIdx, ite_eq_left hjlt]
        have hne : m.1 ≠ j.1 := fun h => hmj (Fin.ext h)
        split_ifs <;> omega
      let S' : Finset (Fin (fs.eraseIdx j.1).length) :=
        (S.erase j).attach.image fun m =>
          ⟨if m.1.1 < j.1 then m.1.1 else m.1.1 - 1,
            hlen_lt m.1 (Finset.ne_of_mem_erase m.2)⟩
      have hS'_card : k < S'.card := by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_attach]
          by_cases hjS : j ∈ S
          · rw [Finset.card_erase_of_mem hjS]; omega
          · rw [Finset.erase_eq_of_notMem hjS]; omega
        · intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ heq
          apply Subtype.ext
          apply Fin.ext
          have h1 := Finset.ne_of_mem_erase hm₁
          have h2 := Finset.ne_of_mem_erase hm₂
          have h1ne : m₁.1 ≠ j.1 := fun h => h1 (Fin.ext h)
          have h2ne : m₂.1 ≠ j.1 := fun h => h2 (Fin.ext h)
          have hv : (if m₁.1 < j.1 then m₁.1 else m₁.1 - 1) =
              (if m₂.1 < j.1 then m₂.1 else m₂.1 - 1) := congrArg Fin.val heq
          let a := m₁.1
          let b := m₂.1
          let c := j.1
          change a = b
          have hv' : (if a < c then a else a - 1) = (if b < c then b else b - 1) := hv
          have ha_ne : a ≠ c := h1ne
          have hb_ne : b ≠ c := h2ne
          by_cases hlt1 : a < c <;> by_cases hlt2 : b < c <;>
            simp only [hlt1, hlt2, ↓reduceIte] at hv'
          · exact hv'
          · omega
          · omega
          · omega
      refine eval_tuplePDeriv_prod_eq_zero_of_many_zeros F k (fun t : Fin k => w t.succ)
        (fs.eraseIdx j.1) x S' hS'_card fun m' hm' => ?_
      obtain ⟨⟨m, hm⟩, _, rfl⟩ := Finset.mem_image.mp hm'
      have hmS : m ∈ S := Finset.mem_of_mem_erase hm
      have hmj : m.1 ≠ j.1 := fun h => Finset.ne_of_mem_erase hm (Fin.ext h)
      have hget : (fs.eraseIdx j.1)[if m.1 < j.1 then m.1 else m.1 - 1]'(hlen_lt m
          (Finset.ne_of_mem_erase hm)) = fs[m.1] := by
        have hlen_eq : (fs.eraseIdx j.1).length = fs.length - 1 := by
          rw [List.length_eraseIdx, ite_eq_left j.isLt]
        split_ifs with hlt
        · exact List.getElem_eraseIdx_of_lt (by rw [hlen_eq]; omega) hlt
        · have hgt : j.1 < m.1 := by omega
          rw [List.getElem_eraseIdx_of_ge (by rw [hlen_eq]; omega) (by omega)]
          congr 1
          omega
      rw [hget]
      exact hzero m hmS

/-- Bad tuples `y : Fin r → F` having at most `n` zero coordinates. -/
noncomputable def badYSet (F : Type) [Field F] [Fintype F] (r n : Nat) : Finset (Fin r → F) := by
  classical
  exact Finset.univ.filter fun y : Fin r → F => (Finset.univ.filter fun b => y b = 0).card ≤ n

/-- Cardinality of `badYSet F r n` is bounded by the `(n + 1)`-term binomial tail sum
`∑ i ∈ Finset.range (n + 1), Nat.choose r i * (q - 1) ^ (r - i)`. -/
theorem badYSet_card_le (F : Type) [Field F] [Fintype F] (r n : Nat) :
    (badYSet F r n).card ≤
      ∑ i ∈ Finset.range (n + 1), Nat.choose r i * (Fintype.card F - 1) ^ (r - i) := by
  classical
  let q := Fintype.card F
  let fiber (I : Finset (Fin r)) : Finset (Fin r → F) :=
    Finset.univ.filter fun y : Fin r → F => (Finset.univ.filter fun b => y b = 0) = I
  have hpart : badYSet F r n =
      ((Finset.univ : Finset (Finset (Fin r))).filter fun I => I.card ≤ n).biUnion fiber := by
    ext y
    simp only [badYSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiber]
    constructor
    · intro hy
      exact ⟨Finset.univ.filter fun b => y b = 0, hy, rfl⟩
    · rintro ⟨I, hI, rfl⟩
      exact hI
  have hfib_card : ∀ I : Finset (Fin r), (fiber I).card ≤ (q - 1) ^ (r - I.card) := by
    intro I
    let rest := Finset.univ \ I
    have hrest_card : rest.card = r - I.card := by
      simp [rest, Finset.card_sdiff]
    let nonzeros := Finset.univ.filter fun z : F => z ≠ 0
    have hnz_card : nonzeros.card = q - 1 := by
      have h0 : nonzeros = Finset.univ.erase (0 : F) := by
        ext z; simp [nonzeros]
      rw [h0, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    let g : (rest → F) → (Fin r → F) := fun f b => if hb : b ∈ rest then f ⟨b, hb⟩ else 0
    have hsub : fiber I ⊆ (Fintype.piFinset (fun _ : rest => nonzeros)).image g := by
      intro y hy
      rw [Finset.mem_filter] at hy
      have hy_eq : (Finset.univ.filter fun b => y b = 0) = I := hy.2
      rw [Finset.mem_image]
      refine ⟨fun b => y b.1, Fintype.mem_piFinset.mpr fun b => ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun h0 => ?_⟩
        have hbI : b.1 ∈ I := by
          rw [← hy_eq, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, h0⟩
        exact (Finset.mem_sdiff.mp b.2).2 hbI
      · funext b
        dsimp only [g]
        split_ifs with hb
        · rfl
        · have hbI : b ∈ I := by
            have := Finset.mem_sdiff (s := Finset.univ) (t := I) (a := b)
            have hbu : b ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ b
            tauto
          rw [← hy_eq, Finset.mem_filter] at hbI
          exact hbI.2.symm
    calc (fiber I).card
        ≤ ((Fintype.piFinset (fun _ : rest => nonzeros)).image g).card := Finset.card_le_card hsub
      _ ≤ (Fintype.piFinset (fun _ : rest => nonzeros)).card := Finset.card_image_le
      _ = (q - 1) ^ rest.card := by
            rw [Fintype.card_piFinset, Finset.prod_const, hnz_card, Finset.card_univ, Fintype.card_coe]
      _ = (q - 1) ^ (r - I.card) := by rw [hrest_card]
  have hfilt_eq : ((Finset.univ : Finset (Finset (Fin r))).filter fun I => I.card ≤ n) =
      (Finset.range (n + 1)).biUnion
        (fun i => (Finset.univ : Finset (Fin r)).powersetCard i) := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h; exact ⟨I.card, Nat.lt_succ_of_le h, rfl⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [hpart, Finset.card_biUnion]
  · calc (∑ I ∈ (Finset.univ : Finset (Finset (Fin r))).filter (fun I => I.card ≤ n),
            (fiber I).card)
        ≤ ∑ I ∈ (Finset.univ : Finset (Finset (Fin r))).filter (fun I => I.card ≤ n),
            (q - 1) ^ (r - I.card) := Finset.sum_le_sum fun I _ => hfib_card I
      _ = ∑ I ∈ (Finset.range (n + 1)).biUnion
              (fun i => (Finset.univ : Finset (Fin r)).powersetCard i),
            (q - 1) ^ (r - I.card) := by rw [hfilt_eq]
      _ = ∑ i ∈ Finset.range (n + 1),
            ∑ I ∈ (Finset.univ : Finset (Fin r)).powersetCard i,
              (q - 1) ^ (r - I.card) := by
          rw [Finset.sum_biUnion]
          intro i _ j _ hij
          simp only [Function.onFun, Finset.disjoint_left, Finset.mem_powersetCard]
          intro I hIi hIj
          exact hij (hIi.2.symm.trans hIj.2)
      _ = ∑ i ∈ Finset.range (n + 1), Nat.choose r i * (q - 1) ^ (r - i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hcon : (∑ I ∈ (Finset.univ : Finset (Fin r)).powersetCard i,
              (q - 1) ^ (r - I.card)) =
              ∑ _I ∈ (Finset.univ : Finset (Fin r)).powersetCard i,
                (q - 1) ^ (r - i) := by
            refine Finset.sum_congr rfl fun I hI => ?_
            rw [(Finset.mem_powersetCard.mp hI).2]
          rw [hcon, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
  · intro I₁ _ I₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, fiber, Finset.mem_filter]
    intro y hy₁ hy₂
    exact hne (hy₁.2.symm.trans hy₂.2)

/-- **Repaired Binomial Tail Monotonicity (`[CM14-E3]`):**
Whenever `2 ≤ q` and `q * n ≤ r`, the binomial tail terms `Nat.choose r i * (q - 1) ^ (r - i)` are
monotonically non-decreasing for `i ≤ n`, giving the `(n + 1)`-term upper bound
`(n + 1) * Nat.choose r n * (q - 1) ^ (r - n)`. -/
theorem binomial_tail_le_of_mul_le {q r n : Nat} (hq : 2 ≤ q) (hr : q * n ≤ r) :
    (∑ i ∈ Finset.range (n + 1), Nat.choose r i * (q - 1) ^ (r - i)) ≤
      (n + 1) * Nat.choose r n * (q - 1) ^ (r - n) := by
  have hstep : ∀ i : Nat, i < n →
      Nat.choose r i * (q - 1) ^ (r - i) ≤ Nat.choose r (i + 1) * (q - 1) ^ (r - (i + 1)) := by
    intro i hi
    have hir : i + 1 ≤ r := by
      have : i + 1 ≤ n := hi
      have : n ≤ q * n := Nat.le_mul_of_pos_left n (by omega)
      omega
    have hpow : (q - 1) ^ (r - i) = (q - 1) * (q - 1) ^ (r - (i + 1)) := by
      rw [show r - i = (r - (i + 1)) + 1 by omega, pow_succ']
    have hch : (i + 1) * Nat.choose r (i + 1) = (r - i) * Nat.choose r i := by
      have h := Nat.choose_succ_right_eq r i
      linarith
    have hlin : (i + 1) * (q - 1) ≤ r - i := by
      have h1 : (i + 1) * q ≤ n * q := Nat.mul_le_mul_right q hi
      have h2 : n * q ≤ r := by rw [Nat.mul_comm]; exact hr
      have h3 : (i + 1) * (q - 1) + (i + 1) = (i + 1) * q := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have : i + 1 ≤ (i + 1) * q := Nat.le_mul_of_pos_right _ (by omega)
        omega
      omega
    have hmul : (i + 1) * (Nat.choose r i * (q - 1) ^ (r - i)) ≤
        (i + 1) * (Nat.choose r (i + 1) * (q - 1) ^ (r - (i + 1))) := by
      calc (i + 1) * (Nat.choose r i * (q - 1) ^ (r - i))
          = ((i + 1) * (q - 1)) * (Nat.choose r i * (q - 1) ^ (r - (i + 1))) := by
              rw [hpow]; ring
        _ ≤ (r - i) * (Nat.choose r i * (q - 1) ^ (r - (i + 1))) :=
              Nat.mul_le_mul_right _ hlin
        _ = ((r - i) * Nat.choose r i) * (q - 1) ^ (r - (i + 1)) := by ring
        _ = ((i + 1) * Nat.choose r (i + 1)) * (q - 1) ^ (r - (i + 1)) := by rw [← hch]
        _ = (i + 1) * (Nat.choose r (i + 1) * (q - 1) ^ (r - (i + 1))) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos i)
  have hmono : ∀ i : Nat, i ≤ n →
      Nat.choose r i * (q - 1) ^ (r - i) ≤ Nat.choose r n * (q - 1) ^ (r - n) := by
    intro i hi
    suffices hgap : ∀ d : Nat, ∀ m : Nat, m + d ≤ n →
        Nat.choose r m * (q - 1) ^ (r - m) ≤ Nat.choose r (m + d) * (q - 1) ^ (r - (m + d)) by
      have h := hgap (n - i) i (by omega)
      rwa [Nat.add_sub_cancel' hi] at h
    intro d
    induction d with
    | zero => intro m _; simp
    | succ d ih =>
        intro m hm
        exact (ih m (by omega)).trans (hstep (m + d) (by omega))
  calc (∑ i ∈ Finset.range (n + 1), Nat.choose r i * (q - 1) ^ (r - i))
      ≤ ∑ _i ∈ Finset.range (n + 1), Nat.choose r n * (q - 1) ^ (r - n) :=
          Finset.sum_le_sum fun i hi => hmono i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = (n + 1) * Nat.choose r n * (q - 1) ^ (r - n) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]

/-! ## Section 4: Uniform Base-2 Calibration (`Lemma 8`) & Covering Dimension Bound -/

/-- Base-2 ceiling bit-length `⌈log₂ q⌉ = Nat.clog 2 q`. -/
def cm14K (q : Nat) : Nat :=
  Nat.clog 2 q

/-- Uniform base-2 threshold exponent `L₀(q) = 320 * q * ⌈log₂ q⌉` (`[CM14-E4]`). -/
def cm14L0 (q : Nat) : Nat :=
  320 * q * cm14K q

/-- Low-rank threshold `r₀(q, n) = ⌊n * ⌊log₂ n⌋ / (10 * ⌈log₂ q⌉)⌋`. -/
def cm14R0 (q n : Nat) : Nat :=
  (n * Nat.log 2 n) / (10 * cm14K q)

/-- Denominator `80 * q * ⌈log₂ q⌉` for the depth-3 circuit size exponent `δ₂ = 1 / cm14DeltaDenom q`. -/
def cm14DeltaDenom (q : Nat) : Nat :=
  80 * q * cm14K q

/-- For every `q ≥ 2`, `2 * (q - 1) ^ q ≤ q ^ q`. -/
theorem two_mul_pred_pow_le_pow {q : Nat} (hq : 2 ≤ q) :
    2 * (q - 1) ^ q ≤ q ^ q := by
  have hsplit : q = (q - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ q)).symm
  have hadd : ((q - 1) + 1) ^ q =
      ∑ j ∈ Finset.range (q + 1), (q - 1) ^ j * 1 ^ (q - j) * Nat.choose q j :=
    add_pow (q - 1) 1 q
  rw [← hsplit] at hadd
  let f : Nat → Nat := fun j => (q - 1) ^ j * 1 ^ (q - j) * Nat.choose q j
  have hsub : ({q - 1, q} : Finset Nat) ⊆ Finset.range (q + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]
    rcases hj with rfl | rfl <;> omega
  have hne : q - 1 ≠ q := by omega
  have hsum : (∑ j ∈ ({q - 1, q} : Finset Nat), f j) ≤ ∑ j ∈ Finset.range (q + 1), f j :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hne] at hsum
  have hf1 : f (q - 1) = q * (q - 1) ^ (q - 1) := by
    dsimp only [f]
    rw [one_pow, mul_one, show Nat.choose q (q - 1) = q by
      rw [← Nat.choose_symm (by omega : q - 1 ≤ q), Nat.sub_sub_self (by omega : 1 ≤ q),
        Nat.choose_one_right], mul_comm]
  have hf2 : f q = (q - 1) ^ q := by
    simp [f]
  have hpow : (q - 1) ^ q = (q - 1) * (q - 1) ^ (q - 1) := by
    conv_lhs => rhs; rw [hsplit]
    rw [pow_succ']
  have hle : 2 * (q - 1) ^ q ≤ q * (q - 1) ^ (q - 1) + (q - 1) ^ q := by
    rw [hpow]
    have h2q : 2 * (q - 1) ≤ q + (q - 1) := by omega
    calc 2 * ((q - 1) * (q - 1) ^ (q - 1))
        = (2 * (q - 1)) * (q - 1) ^ (q - 1) := by ring
      _ ≤ (q + (q - 1)) * (q - 1) ^ (q - 1) := Nat.mul_le_mul_right _ h2q
      _ = q * (q - 1) ^ (q - 1) + (q - 1) * (q - 1) ^ (q - 1) := by ring
  exact hle.trans (by rw [← hf1, ← hf2]; exact hsum.trans_eq hadd.symm)

/-- Elementary factorial power bound `2 ^ (j - 1) ≤ j!` for `1 ≤ j`. -/
private theorem two_pow_pred_le_factorial : ∀ j : Nat, 1 ≤ j → 2 ^ (j - 1) ≤ j.factorial
  | 0, h => by omega
  | 1, _ => by decide
  | j + 2, _ => by
      have ih := two_pow_pred_le_factorial (j + 1) (by omega)
      rw [Nat.factorial_succ, show j + 2 - 1 = (j + 1 - 1) + 1 by omega, Nat.pow_succ']
      exact Nat.mul_le_mul (by omega) ih

/-- Exact geometric sum `∑ j ∈ Finset.Icc 1 k, 2 ^ (k + 1 - j) + 2 = 2 ^ (k + 1)`. -/
private theorem sum_Icc_two_pow_add_two (k : Nat) :
    (∑ j ∈ Finset.Icc 1 k, 2 ^ (k + 1 - j)) + 2 = 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hshift : (∑ j ∈ Finset.Icc 1 k, 2 ^ (k + 1 + 1 - j)) =
          2 * ∑ j ∈ Finset.Icc 1 k, 2 ^ (k + 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_Icc.mp hj
        rw [show k + 1 + 1 - j = (k + 1 - j) + 1 by omega, Nat.pow_succ']
      rw [hshift, show k + 1 + 1 - (k + 1) = 1 by omega, Nat.pow_one]
      calc 2 + 2 * (∑ j ∈ Finset.Icc 1 k, 2 ^ (k + 1 - j)) + 2
          = 2 * ((∑ j ∈ Finset.Icc 1 k, 2 ^ (k + 1 - j)) + 2) := by ring
        _ = 2 * 2 ^ (k + 1) := by rw [ih]
        _ = 2 ^ (k + 1 + 1) := by rw [Nat.pow_succ]; ring

/-- Sum of powers of `2`: `∑ j ∈ Finset.Icc 1 k, 2 ^ (k + 1 - j) ≤ 2 * 2 ^ k`. -/
private theorem sum_Icc_two_pow_le (k : Nat) :
    (∑ j ∈ Finset.Icc 1 k, 2 ^ (k + 1 - j)) ≤ 2 * 2 ^ k := by
  have h := sum_Icc_two_pow_add_two k
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  omega

/-- Elementary integer bound `(k + 1) ^ k ≤ 3 * k ^ k` for all `k : Nat`. -/
theorem succ_pow_le_three_mul : ∀ k : Nat, (k + 1) ^ k ≤ 3 * k ^ k
  | 0 => by decide
  | k + 1 => by
      let m := k + 1
      have hm : 1 ≤ m := by omega
      have h2m : 0 < 2 ^ m := Nat.pow_pos (by decide)
      have hadd : (m + 1) ^ m =
          ∑ j ∈ Finset.range (m + 1), 1 ^ j * m ^ (m - j) * Nat.choose m j := by
        rw [Nat.add_comm m 1, add_pow 1 m m, Nat.add_comm 1 m]
        simp only [Nat.cast_id]
      have hterm0 : 2 ^ m * (1 ^ 0 * m ^ (m - 0) * Nat.choose m 0) = 2 ^ m * m ^ m := by
        simp [m]
      have hterm_pos : ∀ j ∈ Finset.Icc 1 m,
          2 ^ m * (1 ^ j * m ^ (m - j) * Nat.choose m j) ≤ 2 ^ (m + 1 - j) * m ^ m := by
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hfac : 2 ^ (j - 1) * Nat.choose m j ≤ m ^ j := by
          have h1 := Nat.mul_le_mul_right (Nat.choose m j) (two_pow_pred_le_factorial j hj'.1)
          have h2 : j.factorial * Nat.choose m j = Nat.descFactorial m j :=
            (Nat.descFactorial_eq_factorial_mul_choose m j).symm
          exact h1.trans (h2 ▸ Nat.descFactorial_le_pow m j)
        have hsplit2 : 2 ^ m = 2 ^ (m + 1 - j) * 2 ^ (j - 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hsplitm : m ^ j * m ^ (m - j) = m ^ m := by
          rw [← pow_add]; congr 1; omega
        calc 2 ^ m * (1 ^ j * m ^ (m - j) * Nat.choose m j)
            = 2 ^ (m + 1 - j) * (2 ^ (j - 1) * Nat.choose m j) * m ^ (m - j) := by
                rw [hsplit2, one_pow, one_mul]; ring
          _ ≤ 2 ^ (m + 1 - j) * m ^ j * m ^ (m - j) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfac)
          _ = 2 ^ (m + 1 - j) * (m ^ j * m ^ (m - j)) := by ring
          _ = 2 ^ (m + 1 - j) * m ^ m := by rw [hsplitm]
      have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0not : 0 ∉ Finset.Icc 1 m := by simp
      have hmul : 2 ^ m * (m + 1) ^ m ≤ 2 ^ m * (3 * m ^ m) := by
        rw [hadd, hrange, Finset.sum_insert h0not, mul_add, hterm0, Finset.mul_sum]
        calc 2 ^ m * m ^ m + ∑ j ∈ Finset.Icc 1 m, 2 ^ m * (1 ^ j * m ^ (m - j) * Nat.choose m j)
            ≤ 2 ^ m * m ^ m + ∑ j ∈ Finset.Icc 1 m, 2 ^ (m + 1 - j) * m ^ m :=
              Nat.add_le_add_left (Finset.sum_le_sum hterm_pos) _
          _ = (2 ^ m + ∑ j ∈ Finset.Icc 1 m, 2 ^ (m + 1 - j)) * m ^ m := by
              rw [add_mul, Finset.sum_mul]
          _ ≤ (2 ^ m + 2 * 2 ^ m) * m ^ m :=
              Nat.mul_le_mul_right _ (Nat.add_le_add_left (sum_Icc_two_pow_le m) _)
          _ = 2 ^ m * (3 * m ^ m) := by ring
      exact Nat.le_of_mul_le_mul_left hmul h2m

/-- Factorial lower bound `n ^ n ≤ 3 ^ n * n!`. -/
theorem pow_le_three_pow_mul_factorial : ∀ n : Nat, n ^ n ≤ 3 ^ n * n.factorial
  | 0 => by decide
  | n + 1 => by
      have ih := pow_le_three_pow_mul_factorial n
      have hs := succ_pow_le_three_mul n
      calc (n + 1) ^ (n + 1)
          = (n + 1) * (n + 1) ^ n := by rw [pow_succ']
        _ ≤ (n + 1) * (3 * n ^ n) := Nat.mul_le_mul_left _ hs
        _ ≤ (n + 1) * (3 * (3 ^ n * n.factorial)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
        _ = 3 ^ (n + 1) * (n + 1).factorial := by
              rw [Nat.factorial_succ, pow_succ']; ring

/-- Binomial upper bound `Nat.choose r n * n ^ n ≤ (3 * r) ^ n`. -/
theorem choose_mul_pow_le_three_mul_pow (r n : Nat) :
    Nat.choose r n * n ^ n ≤ (3 * r) ^ n := by
  calc Nat.choose r n * n ^ n
      ≤ Nat.choose r n * (3 ^ n * n.factorial) :=
        Nat.mul_le_mul_left _ (pow_le_three_pow_mul_factorial n)
    _ = (n.factorial * Nat.choose r n) * 3 ^ n := by ring
    _ = Nat.descFactorial r n * 3 ^ n := by rw [← Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ r ^ n * 3 ^ n := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow r n)
    _ = (3 * r) ^ n := by rw [Nat.mul_pow, mul_comm]

/-- For all `t ≥ 10`, `32 * t + 32 ≤ 2 ^ t`. -/
private theorem linear32_le_two_pow : ∀ t : Nat, 10 ≤ t → 32 * t + 32 ≤ 2 ^ t
  | 10, _ => by decide
  | t + 11, _ => by
      have ih := linear32_le_two_pow (t + 10) (by omega)
      rw [show t + 11 = (t + 10) + 1 by omega, Nat.pow_succ']
      omega

/-- For all `u ≥ 320`, `Nat.clog 2 (u + 1) ≤ u / 32`. -/
theorem clog_succ_le_div32 {u : Nat} (hu : 320 ≤ u) : Nat.clog 2 (u + 1) ≤ u / 32 := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  have h10 : 10 ≤ u / 32 := (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr (by omega)
  have hlin := linear32_le_two_pow (u / 32) h10
  have hdiv := Nat.div_add_mod u 32
  have hmod : u % 32 < 32 := Nat.mod_lt u (by decide)
  omega

/-- Helper: `a * (b / d) ≤ (a * b) / d` for `0 < d`. -/
private theorem mul_div_le_mul_div (a b d : Nat) (hd : 0 < d) : a * (b / d) ≤ (a * b) / d := by
  rw [Nat.le_div_iff_mul_le hd]
  calc a * (b / d) * d = a * (b / d * d) := by ring
    _ ≤ a * b := Nat.mul_le_mul_left a (Nat.div_mul_le_self b d)

/-- Helper: `3 * ((n * l) / (10 * K) + 1) ≤ n * q * (u + 1)` when `l < q * K * (u + 1)`. -/
private theorem cm14_r1_bound {q K l n u : Nat} (hK : 1 ≤ K) (hnq : 30 ≤ n * q * (u + 1))
    (hl : l ≤ q * K * (u + 1)) :
    3 * ((n * l) / (10 * K) + 1) ≤ n * q * (u + 1) := by
  have hdiv : (n * l) / (10 * K) ≤ (n * q * (u + 1)) / 10 := by
    have hnl : n * l ≤ (n * q * (u + 1)) * K := by
      calc n * l ≤ n * (q * K * (u + 1)) := Nat.mul_le_mul_left n hl
        _ = (n * q * (u + 1)) * K := by ring
    have h1 := Nat.div_le_div_right (c := 10 * K) hnl
    rwa [Nat.mul_div_mul_right _ 10 hK] at h1
  omega

/-- Helper: `(n * u) / 16 ≤ ((n * l) / (10 * K) + 1 - n) / q`. -/
private theorem cm14_m_ge {q K l n u : Nat} (hq : 2 ≤ q) (hK : 1 ≤ K) (hu : 320 ≤ u)
    (hl : q * K * u ≤ l) :
    (n * u) / 16 ≤ ((n * l) / (10 * K) + 1 - n) / q := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hr0_lb : (n * q * u) / 10 ≤ (n * l) / (10 * K) := by
    have h1 : (n * q * u) * K ≤ n * l := by
      calc (n * q * u) * K = n * (q * K * u) := by ring
        _ ≤ n * l := Nat.mul_le_mul_left n hl
    have h2 := Nat.div_le_div_right (c := 10 * K) h1
    rwa [Nat.mul_div_mul_right _ 10 hK] at h2
  have hq_div : q * ((n * u) / 16) ≤ (n * q * u) / 16 := by
    calc q * ((n * u) / 16) ≤ (q * (n * u)) / 16 := mul_div_le_mul_div q (n * u) 16 (by decide)
      _ = (n * q * u) / 16 := by ring_nf
  have hnqu : 640 * n ≤ n * q * u := by
    calc 640 * n = n * 2 * 320 := by ring
      _ ≤ n * q * u := Nat.mul_le_mul (Nat.mul_le_mul_left n hq) hu
  have hgap : (n * q * u) / 16 + n ≤ (n * q * u) / 10 := by omega
  rw [Nat.mul_comm ((n * u) / 16) q]
  omega

/-- Helper: `(n * l) / (80 * q * K) ≤ (n * u) / 64`. -/
private theorem cm14_hs_exp_le {q K l n u : Nat} (hq : 1 ≤ q) (hK : 1 ≤ K) (hu : 320 ≤ u)
    (hl : l ≤ q * K * (u + 1)) :
    (n * l) / (80 * q * K) ≤ (n * u) / 64 := by
  have hqK : 0 < q * K := Nat.mul_pos hq hK
  have h1 : (n * l) / (80 * q * K) ≤ (n * (u + 1)) / 80 := by
    have hnl : n * l ≤ (n * (u + 1)) * (q * K) := by
      calc n * l ≤ n * (q * K * (u + 1)) := Nat.mul_le_mul_left n hl
        _ = (n * (u + 1)) * (q * K) := by ring
    have hdiv := Nat.div_le_div_right (c := 80 * (q * K)) hnl
    rw [Nat.mul_div_mul_right _ 80 hqK, show 80 * (q * K) = 80 * q * K by ring] at hdiv
    exact hdiv
  have hnu : 320 * n ≤ n * u := by
    calc 320 * n = n * 320 := by ring
      _ ≤ n * u := Nat.mul_le_mul_left n hu
  have hnu1 : n * (u + 1) = n * u + n := by ring
  omega

/-- Helper: decay `2 ^ ((r - n) / q) * (q - 1) ^ (r - n) ≤ q ^ (r - n)` for `2 ≤ q`. -/
private theorem cm14_decay_step {q r n : Nat} (hq : 2 ≤ q) :
    2 ^ ((r - n) / q) * (q - 1) ^ (r - n) ≤ q ^ (r - n) := by
  let m := (r - n) / q
  have h2q : 2 * (q - 1) ^ q ≤ q ^ q := two_mul_pred_pow_le_pow hq
  have hqm : 2 ^ m * (q - 1) ^ (q * m) ≤ q ^ (q * m) := by
    calc 2 ^ m * (q - 1) ^ (q * m)
        = 2 ^ m * ((q - 1) ^ q) ^ m := by rw [Nat.pow_mul]
      _ = (2 * (q - 1) ^ q) ^ m := by rw [Nat.mul_pow]
      _ ≤ (q ^ q) ^ m := Nat.pow_le_pow_left h2q m
      _ = q ^ (q * m) := (Nat.pow_mul q q m).symm
  have hrem : q * m + (r - n) % q = r - n := Nat.div_add_mod (r - n) q
  have hrem_pow : (q - 1) ^ ((r - n) % q) ≤ q ^ ((r - n) % q) :=
    Nat.pow_le_pow_left (by omega) _
  calc 2 ^ m * (q - 1) ^ (r - n)
      = (2 ^ m * (q - 1) ^ (q * m)) * (q - 1) ^ ((r - n) % q) := by
          conv_lhs => rw [← hrem, pow_add]
          ring
    _ ≤ q ^ (q * m) * q ^ ((r - n) % q) := Nat.mul_le_mul hqm hrem_pow
    _ = q ^ (r - n) := by rw [← pow_add, hrem]

/-- Helper: `n + 1 ≤ 2 ^ n` from `l = Nat.log 2 n ≥ 5`. -/
private theorem cm14_succ_le_two_pow {n : Nat} (hl : 5 ≤ Nat.log 2 n) (hn : 0 < n) :
    n + 1 ≤ 2 ^ n := by
  have hstep : ∀ t : Nat, 5 ≤ t → t + 1 < 2 ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht iht => rw [Nat.pow_succ']; omega
  have hlt1 : Nat.log 2 n + 1 < 2 ^ Nat.log 2 n := hstep _ hl
  have hle_n : Nat.log 2 n + 1 ≤ n :=
    le_of_lt (lt_of_lt_of_le hlt1 (Nat.pow_log_le_self 2 hn.ne'))
  calc n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hle_n

/-- **Uniform High-Rank Tail Bound (`[CM14-E4]`):**
For every finite field `F` (`q := Fintype.card F ≥ 2`), `2 ^ cm14L0 q ≤ n`, and top fan-in
`s ≤ 2 ^ ((n * Nat.log 2 n) / cm14DeltaDenom q)`, letting `r₁ := cm14R0 q n + 1`, we have
`q * n ≤ r₁` and `2 * s * (badYSet F r₁ n).card ≤ q ^ r₁`. -/
theorem cm14_badY_bound (F : Type) [Field F] [Fintype F] {n s : Nat}
    (hn : 2 ^ cm14L0 (Fintype.card F) ≤ n)
    (hs : s ≤ 2 ^ ((n * Nat.log 2 n) / cm14DeltaDenom (Fintype.card F))) :
    let q := Fintype.card F
    let r₁ := cm14R0 q n + 1
    q * n ≤ r₁ ∧ 2 * s * (badYSet F r₁ n).card ≤ q ^ r₁ := by
  intro q r₁
  have hq : 2 ≤ q := two_le_card_finiteField F
  have hK : 1 ≤ cm14K q := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hqK_pos : 0 < q * cm14K q := Nat.mul_pos (by omega) hK
  have h2L0_pos : 0 < 2 ^ cm14L0 q := Nat.pow_pos (by decide)
  have hn_pos : 0 < n := lt_of_lt_of_le h2L0_pos hn
  have hlog : cm14L0 q ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn_pos.ne').mpr hn
  let l := Nat.log 2 n
  have hl_ge : 320 * q * cm14K q ≤ l := hlog
  have hr0_ge : 32 * q * n ≤ cm14R0 q n := by
    unfold cm14R0
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc (32 * q * n) * (10 * cm14K q) = n * (320 * q * cm14K q) := by ring
      _ ≤ n * l := Nat.mul_le_mul_left n hl_ge
  have hqn_le_r1 : q * n ≤ r₁ := by
    dsimp only [r₁]
    nlinarith
  refine ⟨hqn_le_r1, ?_⟩
  have hbad_tail : (badYSet F r₁ n).card ≤ (n + 1) * Nat.choose r₁ n * (q - 1) ^ (r₁ - n) :=
    (badYSet_card_le F r₁ n).trans (binomial_tail_le_of_mul_le hq hqn_le_r1)
  let u := l / (q * cm14K q)
  have hu_ge : 320 ≤ u := by
    dsimp only [u]
    rw [Nat.le_div_iff_mul_le hqK_pos]
    calc 320 * (q * cm14K q) = 320 * q * cm14K q := by ring
      _ ≤ l := hl_ge
  have hl_le : l ≤ q * cm14K q * (u + 1) := by
    dsimp only [u]
    have hdm := Nat.div_add_mod l (q * cm14K q)
    have hmod := Nat.mod_lt l hqK_pos
    nlinarith
  have hl_lb : q * cm14K q * u ≤ l := Nat.mul_div_le l (q * cm14K q)
  have hr1_bound : 3 * r₁ ≤ n * q * (u + 1) :=
    cm14_r1_bound hK (by nlinarith) hl_le
  have hchoose_pow : Nat.choose r₁ n * n ^ n ≤ (q ^ n) * (u + 1) ^ n * n ^ n := by
    have hch := choose_mul_pow_le_three_mul_pow r₁ n
    have h3r : (3 * r₁) ^ n ≤ (q * (u + 1) * n) ^ n :=
      Nat.pow_le_pow_left (by calc 3 * r₁ ≤ n * q * (u + 1) := hr1_bound
        _ = q * (u + 1) * n := by ring) n
    calc Nat.choose r₁ n * n ^ n ≤ (3 * r₁) ^ n := hch
      _ ≤ (q * (u + 1) * n) ^ n := h3r
      _ = q ^ n * (u + 1) ^ n * n ^ n := by rw [Nat.mul_pow, Nat.mul_pow]
  have hchoose : Nat.choose r₁ n ≤ q ^ n * (u + 1) ^ n :=
    Nat.le_of_mul_le_mul_right hchoose_pow (Nat.pow_pos hn_pos)
  let m := (r₁ - n) / q
  have hm_ge : (n * u) / 16 ≤ m := cm14_m_ge hq hK hu_ge hl_lb
  have hq_decay : 2 ^ m * (q - 1) ^ (r₁ - n) ≤ q ^ (r₁ - n) := cm14_decay_step hq
  have hs_exp : (n * l) / cm14DeltaDenom q ≤ (n * u) / 64 :=
    cm14_hs_exp_le (by omega) hK hu_ge hl_le
  have hn1_pow : n + 1 ≤ 2 ^ n := by
    have hl5 : 5 ≤ l := by
      have : 640 ≤ 320 * q * cm14K q := by
        calc 640 = 320 * 2 * 1 := by decide
          _ ≤ 320 * q * cm14K q := Nat.mul_le_mul (Nat.mul_le_mul_left 320 hq) hK
      exact (by decide : 5 ≤ 640).trans (this.trans hl_ge)
    exact cm14_succ_le_two_pow hl5 hn_pos
  have hu1_pow : (u + 1) ^ n ≤ 2 ^ ((n * u) / 32) := by
    have hp : u + 1 ≤ 2 ^ (u / 32) :=
      (Nat.clog_le_iff_le_pow (by decide)).mp (clog_succ_le_div32 hu_ge)
    calc (u + 1) ^ n ≤ (2 ^ (u / 32)) ^ n := Nat.pow_le_pow_left hp n
      _ = 2 ^ (n * (u / 32)) := by rw [← Nat.pow_mul, mul_comm]
      _ ≤ 2 ^ ((n * u) / 32) :=
            Nat.pow_le_pow_right (by decide) (mul_div_le_mul_div n u 32 (by decide))
  have hexp_sum : 1 + (n * u) / 64 + n + (n * u) / 32 ≤ m := by
    have hnu : 320 * n ≤ n * u := by
      calc 320 * n = n * 320 := by ring
        _ ≤ n * u := Nat.mul_le_mul_left n hu_ge
    have hsum16 : 1 + (n * u) / 64 + n + (n * u) / 32 ≤ (n * u) / 16 := by omega
    exact hsum16.trans hm_ge
  have htwo : 2 * s * (n + 1) * (u + 1) ^ n ≤ 2 ^ m := by
    have hs_le : s ≤ 2 ^ ((n * u) / 64) :=
      hs.trans (Nat.pow_le_pow_right (by decide) hs_exp)
    calc 2 * s * (n + 1) * (u + 1) ^ n
        ≤ 2 ^ 1 * 2 ^ ((n * u) / 64) * 2 ^ n * 2 ^ ((n * u) / 32) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs_le) hn1_pow) hu1_pow
      _ = 2 ^ (1 + (n * u) / 64 + n + (n * u) / 32) := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hexp_sum
  calc 2 * s * (badYSet F r₁ n).card
      ≤ 2 * s * ((n + 1) * Nat.choose r₁ n * (q - 1) ^ (r₁ - n)) :=
          Nat.mul_le_mul_left _ hbad_tail
    _ ≤ 2 * s * ((n + 1) * (q ^ n * (u + 1) ^ n) * (q - 1) ^ (r₁ - n)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hchoose))
    _ = q ^ n * ((2 * s * (n + 1) * (u + 1) ^ n) * (q - 1) ^ (r₁ - n)) := by ring
    _ ≤ q ^ n * (2 ^ m * (q - 1) ^ (r₁ - n)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ htwo)
    _ ≤ q ^ n * q ^ (r₁ - n) := Nat.mul_le_mul_left _ hq_decay
    _ = q ^ r₁ := by
          rw [← pow_add]
          congr 1
          have : n ≤ q * n := Nat.le_mul_of_pos_left n (by omega)
          omega

/-- **High-Rank Gate Error Set:** For a single high-rank gate `G` (`r₀ + 1 ≤ gateLinRank F G`),
produces an error set `E_G` of cardinality satisfying `2 * s * E_G.card ≤ q ^ N` outside of which
all derivatives of `G` of order `≤ n` vanish. -/
private theorem high_rank_gate_error_set (F : Type) [Field F] [Fintype F] {N n s : Nat}
    (G : Depth3ProdGate F N)
    (hn : 2 ^ cm14L0 (Fintype.card F) ≤ n)
    (hs : s ≤ 2 ^ ((n * Nat.log 2 n) / cm14DeltaDenom (Fintype.card F)))
    (hr : cm14R0 (Fintype.card F) n + 1 ≤ gateLinRank F G) :
    ∃ E_G : Finset (Fin N → F),
      2 * s * E_G.card ≤ (Fintype.card F) ^ N ∧
      ∀ x : Fin N → F, x ∉ E_G →
        ∀ (k : Nat), k ≤ n → ∀ (w : Fin k → Fin N),
          MvPolynomial.eval x (tuplePDeriv w G.toMvPoly) = 0 := by
  classical
  let q := Fintype.card F
  let r₁ := cm14R0 q n + 1
  obtain ⟨_, hbad⟩ := cm14_badY_bound F hn hs
  obtain ⟨B, hBcard, hBli, _⟩ := exists_linIndep_factors F G
  have hr1_le_B : r₁ ≤ B.card := by rw [hBcard]; exact hr
  let eB := (B.equivFin).symm
  let emb : Fin r₁ → Fin G.factors.length := fun b => (eB (b.castLE hr1_le_B)).1
  have hemb_inj : Function.Injective emb := by
    intro b₁ b₂ h
    have h1 : eB (b₁.castLE hr1_le_B) = eB (b₂.castLE hr1_le_B) := Subtype.ext h
    have h2 := eB.injective h1
    exact Fin.ext (congrArg (Fin.val : Fin B.card → Nat) h2)
  let L : Fin r₁ → LinearForm F N := fun b => G.factors[emb b]
  have hli : LinearIndependent F (fun b => (L b).coeffs) := by
    let f : Fin r₁ → B := fun b => eB (b.castLE hr1_le_B)
    have hf : Function.Injective f :=
      fun b₁ b₂ h => Fin.ext (congrArg (Fin.val : Fin B.card → Nat) (eB.injective h))
    exact hBli.comp f hf
  let E_G : Finset (Fin N → F) := Finset.univ.filter fun x => affEvalMap F L x ∈ badYSet F r₁ n
  have hEG_card : 2 * s * E_G.card ≤ q ^ N := by
    have hfib := affineEval_fiber_card F L hli (badYSet F r₁ n)
    have hqr_pos : 0 < q ^ r₁ :=
      Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) (two_le_card_finiteField F))
    have hmul : q ^ r₁ * (2 * s * E_G.card) ≤ q ^ r₁ * q ^ N := by
      calc q ^ r₁ * (2 * s * E_G.card) = 2 * s * (q ^ r₁ * E_G.card) := by ring
        _ = 2 * s * ((badYSet F r₁ n).card * q ^ N) := by rw [hfib]
        _ = (2 * s * (badYSet F r₁ n).card) * q ^ N := by ring
        _ ≤ q ^ r₁ * q ^ N := Nat.mul_le_mul_right _ hbad
    exact Nat.le_of_mul_le_mul_left hmul hqr_pos
  refine ⟨E_G, hEG_card, fun x hx k hk w => ?_⟩
  have hx_not_bad : affEvalMap F L x ∉ badYSet F r₁ n := by
    intro hmem
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmem⟩)
  simp only [badYSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx_not_bad
  let Z : Finset (Fin r₁) := Finset.univ.filter fun b => affEvalMap F L x b = 0
  have hZ_card : n + 1 ≤ Z.card := hx_not_bad
  let S : Finset (Fin G.factors.length) := Z.image emb
  have hS_card : k < S.card := by
    rw [Finset.card_image_of_injective Z hemb_inj]
    omega
  have hS_zero : ∀ j ∈ S, MvPolynomial.eval x G.factors[j.1].toMvPoly = 0 := by
    intro j hj
    obtain ⟨b, hbZ, rfl⟩ := Finset.mem_image.mp hj
    have hb0 := (Finset.mem_filter.mp hbZ).2
    simpa [affEvalMap, L, emb] using hb0
  unfold Depth3ProdGate.toMvPoly
  rw [tuplePDeriv_C_mul, map_mul, eval_tuplePDeriv_prod_eq_zero_of_many_zeros F k w G.factors x S
    hS_card hS_zero, mul_zero]

/-- **Lemma 8 (`CM14`, `cm14_depth3_error_set_lemma`):**
Over any finite field `F` (`q := Fintype.card F ≥ 2`), for `n ≥ 2 ^ cm14L0 q` and any `C : Depth3SPS F N`
with `C.size ≤ 2 ^ ((n * Nat.log 2 n) / cm14DeltaDenom q)`, there exist a good set `A ⊆ F^N` with
`q ^ N ≤ 2 * A.card` and a subspace `W ≤ (A → F)` of `finrank F W ≤ C.size * q ^ (cm14R0 q n)`
containing the restriction to `A` of every partial derivative of `C.toMvPoly` of order `≤ n`. -/
theorem cm14_depth3_error_set_lemma (F : Type) [Field F] [Fintype F] {N n : Nat}
    (hn : 2 ^ cm14L0 (Fintype.card F) ≤ n) (C : Depth3SPS F N)
    (hs : C.size ≤ 2 ^ ((n * Nat.log 2 n) / cm14DeltaDenom (Fintype.card F))) :
    ∃ (A : Finset (Fin N → F)) (W : Submodule F (A → F)),
      Fintype.card (Fin N → F) ≤ 2 * A.card ∧
      Module.finrank F W ≤ C.size * (Fintype.card F) ^ (cm14R0 (Fintype.card F) n) ∧
      ∀ (k : Nat), k ≤ n → ∀ (w : Fin k → Fin N),
        (fun a : A => MvPolynomial.eval a.1 (tuplePDeriv w C.toMvPoly)) ∈ W := by
  classical
  let q := Fintype.card F
  let r₀ := cm14R0 q n
  let resMap (A : Finset (Fin N → F)) : ((Fin N → F) → F) →ₗ[F] (A → F) :=
    { toFun := fun f a => f a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  by_cases hC0 : C.size = 0
  · have hgates0 : C.gates = [] := List.length_eq_zero_iff.mp hC0
    have hpoly0 : C.toMvPoly = 0 := by simp [Depth3SPS.toMvPoly, hgates0]
    refine ⟨Finset.univ, ⊥, ?_, by simp, fun k _ w => ?_⟩
    · simp only [Finset.card_univ]
      exact Nat.le_mul_of_pos_left _ (by decide)
    · simp only [hpoly0, tuplePDeriv_zero_poly, map_zero]
      exact Submodule.zero_mem _
  · have hC_pos : 0 < C.size := Nat.pos_of_ne_zero hC0
    have haux : ∀ (gs : List (Depth3ProdGate F N)),
        ∃ (E : Finset (Fin N → F)) (V : Submodule F ((Fin N → F) → F)),
          2 * C.size * E.card ≤ gs.length * q ^ N ∧
          Module.finrank F V ≤ gs.length * q ^ r₀ ∧
          ∀ (k : Nat), k ≤ n → ∀ (w : Fin k → Fin N),
            ∃ v ∈ V, ∀ x : Fin N → F, x ∉ E →
              MvPolynomial.eval x (tuplePDeriv w (gs.map Depth3ProdGate.toMvPoly).sum) = v x := by
      intro gs
      induction gs with
      | nil =>
          refine ⟨∅, ⊥, by simp, by simp, fun k _ w => ?_⟩
          refine ⟨0, Submodule.zero_mem _, fun x _ => ?_⟩
          simp [tuplePDeriv_zero_poly]
      | cons G tl ih =>
          obtain ⟨E₁, V₁, hE₁, hV₁, hpd₁⟩ := ih
          by_cases hr : gateLinRank F G ≤ r₀
          · obtain ⟨V_G, hVG_dim, hVG_mem⟩ := low_rank_gate_pd_eval_dim_le F G hr
            have hVG_dim' : Module.finrank F V_G ≤ q ^ r₀ := hVG_dim
            refine ⟨E₁, V_G ⊔ V₁, ?_, ?_, fun k hk w => ?_⟩
            · rw [List.length_cons, Nat.add_mul, Nat.one_mul]
              exact hE₁.trans (Nat.le_add_right _ _)
            · have hsup : Module.finrank F (↥(V_G ⊔ V₁)) ≤
                  Module.finrank F V_G + Module.finrank F V₁ := by
                have h := Submodule.finrank_sup_add_finrank_inf_eq V_G V₁
                omega
              rw [List.length_cons, Nat.add_mul, Nat.one_mul]
              linarith
            · obtain ⟨v₁, hv₁, hagree⟩ := hpd₁ k hk w
              refine ⟨evalLinear F N (tuplePDeriv w G.toMvPoly) + v₁,
                Submodule.add_mem _ (Submodule.mem_sup_left (hVG_mem k w))
                  (Submodule.mem_sup_right hv₁),
                fun x hx => ?_⟩
              simp only [List.map_cons, List.sum_cons, tuplePDeriv_add, map_add, Pi.add_apply,
                evalLinear_apply]
              rw [hagree x hx]
          · have hr1 : cm14R0 q n + 1 ≤ gateLinRank F G := by omega
            obtain ⟨E_G, hEG_card, hEG_zero⟩ := high_rank_gate_error_set F G hn hs hr1
            have hEG_card' : 2 * C.size * E_G.card ≤ q ^ N := hEG_card
            refine ⟨E_G ∪ E₁, V₁, ?_, ?_, fun k hk w => ?_⟩
            · have hcard : (E_G ∪ E₁).card ≤ E_G.card + E₁.card := Finset.card_union_le E_G E₁
              have hmul : 2 * C.size * (E_G ∪ E₁).card ≤
                  2 * C.size * E_G.card + 2 * C.size * E₁.card := by
                calc 2 * C.size * (E_G ∪ E₁).card
                    ≤ 2 * C.size * (E_G.card + E₁.card) := Nat.mul_le_mul_left _ hcard
                  _ = 2 * C.size * E_G.card + 2 * C.size * E₁.card := by ring
              rw [List.length_cons, Nat.add_mul, Nat.one_mul]
              linarith
            · rw [List.length_cons, Nat.add_mul, Nat.one_mul]
              exact hV₁.trans (Nat.le_add_right _ _)
            · obtain ⟨v₁, hv₁, hagree⟩ := hpd₁ k hk w
              refine ⟨v₁, hv₁, fun x hx => ?_⟩
              have hxG : x ∉ E_G := fun h => hx (Finset.mem_union_left E₁ h)
              have hx₁ : x ∉ E₁ := fun h => hx (Finset.mem_union_right E_G h)
              simp only [List.map_cons, List.sum_cons, tuplePDeriv_add, map_add]
              rw [hEG_zero x hxG k hk w, zero_add, hagree x hx₁]
    obtain ⟨E, V, hE, hV, hpd⟩ := haux C.gates
    have hE2 : 2 * E.card ≤ q ^ N := by
      have hC_eq : C.gates.length = C.size := rfl
      rw [hC_eq] at hE
      have hmul : C.size * (2 * E.card) ≤ C.size * q ^ N := by
        calc C.size * (2 * E.card) = 2 * C.size * E.card := by ring
          _ ≤ C.size * q ^ N := hE
      exact Nat.le_of_mul_le_mul_left hmul hC_pos
    let A : Finset (Fin N → F) := Finset.univ \ E
    have hA_card : Fintype.card (Fin N → F) ≤ 2 * A.card := by
      have hcardG : Fintype.card (Fin N → F) = q ^ N := by simp [q]
      have hAE : A.card + E.card = Fintype.card (Fin N → F) := by
        rw [← Finset.card_univ (α := Fin N → F)]
        dsimp only [A]
        have hpart := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin N → F)) E
        rwa [Finset.univ_inter] at hpart
      rw [hcardG] at hAE ⊢
      omega
    refine ⟨A, Submodule.map (resMap A) V, hA_card, ?_, fun k hk w => ?_⟩
    · have hrng : LinearMap.range ((resMap A).domRestrict V) = Submodule.map (resMap A) V := by
        ext y
        simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map,
          Subtype.exists, exists_prop]
      calc Module.finrank F ↥(Submodule.map (resMap A) V)
          = Module.finrank F ↥(LinearMap.range ((resMap A).domRestrict V)) := by rw [hrng]
        _ ≤ Module.finrank F V := LinearMap.finrank_range_le ((resMap A).domRestrict V)
        _ ≤ C.size * q ^ r₀ := hV
    · obtain ⟨v, hv, hagree⟩ := hpd k hk w
      refine ⟨v, hv, ?_⟩
      funext a
      have haE : a.1 ∉ E := (Finset.mem_sdiff.mp a.2).2
      exact (hagree a.1 haE).symm

/-- **Downward-Closed Derivative Subspace Size Ceiling (`CM14` Covering Contradiction Core):**
If `1 ≤ N`, `2 ^ cm14L0 q ≤ n`, `C : Depth3SPS F N` has size `≤ 2 ^ ((n * Nat.log 2 n) /
cm14DeltaDenom q)`, and `M` is a downward-closed set of multilinear monomials lying in
`pdSpaceLe F n C.toMvPoly`, then `M.card ≤ N * q * C.size * q ^ (cm14R0 q n)`. -/
theorem cm14_downwardClosed_depth3_dim_le (F : Type) [Field F] [Fintype F] {N n : Nat}
    (hN : 1 ≤ N) (hn : 2 ^ cm14L0 (Fintype.card F) ≤ n)
    {M : Finset (Finset (Fin N))} (hM : DownwardClosed M)
    (C : Depth3SPS F N)
    (hs : C.size ≤ 2 ^ ((n * Nat.log 2 n) / cm14DeltaDenom (Fintype.card F)))
    (hsub : ∀ S ∈ M, monoPoly F S ∈ pdSpaceLe F n C.toMvPoly) :
    M.card ≤ N * Fintype.card F * C.size * (Fintype.card F) ^ (cm14R0 (Fintype.card F) n) := by
  classical
  let q := Fintype.card F
  obtain ⟨A, W, hA, hW_dim, hW_mem⟩ := cm14_depth3_error_set_lemma F hn C hs
  let resA : MvPolynomial (Fin N) F →ₗ[F] (A → F) :=
    { toFun := fun p a => MvPolynomial.eval a.1 p
      map_add' := fun p q => by funext a; simp
      map_smul' := fun c p => by funext a; simp }
  have hpd_sub : pdSpaceLe F n C.toMvPoly ≤ Submodule.comap resA W := by
    refine iSup₂_le fun r hr => ?_
    rw [pdSpaceEq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact hW_mem r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) w
  let resFn : ((Fin N → F) → F) →ₗ[F] (A → F) :=
    { toFun := fun f a => f a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsub_W : monoSubspace F M ≤ Submodule.comap resFn W := by
    rw [monoSubspace, Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    change monoFn F S.1 ∈ Submodule.comap resFn W
    rw [Submodule.mem_comap]
    have hS : resA (monoPoly F S.1) ∈ W := hpd_sub (hsub S.1 S.2)
    simpa [resA, resFn, eval_monoPoly] using hS
  let resM : monoSubspace F M →ₗ[F] (A → F) := resFn.domRestrict (monoSubspace F M)
  have hker : LinearMap.ker resM = ⨅ a ∈ A, vanishSubspace M a := by
    ext f
    simp only [LinearMap.mem_ker, Submodule.mem_iInf, mem_vanishSubspace, resM, resFn,
      LinearMap.domRestrict_apply, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hf a ha
      exact congrFun hf ⟨a, ha⟩
    · intro hf
      funext a
      exact hf a.1 a.2
  have hrange : LinearMap.range resM ≤ W := by
    rintro y ⟨f, rfl⟩
    exact hsub_W f.2
  have hcodim : codim (⨅ a ∈ A, vanishSubspace M a) ≤ C.size * q ^ cm14R0 q n := by
    dsimp only [codim]
    rw [← hker, (LinearMap.quotKerEquivRange resM).finrank_eq]
    exact (Submodule.finrank_mono hrange).trans hW_dim
  obtain ⟨S, hScard, _, hcover⟩ := exists_shift_cover_log_free F hN A hA
  have hcov_dim := downwardClosed_covering_dim_bound F hM A S hcover
  calc M.card
      ≤ S.card * codim (⨅ a ∈ A, vanishSubspace M a) := hcov_dim
    _ ≤ (N * q) * (C.size * q ^ cm14R0 q n) := Nat.mul_le_mul hScard hcodim
    _ = N * q * C.size * q ^ cm14R0 q n := by ring

/-- **`[CM14-E1]` Finite-Field Witness (`𝔽_3^3`):**
The affine forms `L₀(x) = x₀` and `L₁(x) = x₀ + 1` in `3` variables over `ZMod 3` have
linear-part rank `gateLinRank = 1` (not `2` as viewing `(const, coeffs) ∈ 𝔽_3^{3+1}` would give)
and zero common roots in `𝔽_3^3`. -/
theorem cm14_e1_zmod3_rank_one_disjoint_witness :
    let L0 : LinearForm (ZMod 3) 3 := ⟨0, ![1, 0, 0]⟩
    let L1 : LinearForm (ZMod 3) 3 := ⟨1, ![1, 0, 0]⟩
    let G : Depth3ProdGate (ZMod 3) 3 := ⟨1, [L0, L1]⟩
    gateLinRank (ZMod 3) G = 1 ∧
    ∀ x : Fin 3 → ZMod 3,
      ¬ (MvPolynomial.eval x L0.toMvPoly = 0 ∧ MvPolynomial.eval x L1.toMvPoly = 0) := by
  intro L0 L1 G
  refine ⟨?_, ?_⟩
  · have hspan : gateLinSpace (ZMod 3) G =
        Submodule.span (ZMod 3) { (![1, 0, 0] : Fin 3 → ZMod 3) } := by
      unfold gateLinSpace
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro v ⟨j, rfl⟩
        fin_cases j
        · exact Submodule.subset_span rfl
        · exact Submodule.subset_span rfl
      · rw [Submodule.span_le]
        rintro v (rfl : v = ![1, 0, 0])
        exact Submodule.subset_span ⟨⟨0, by decide⟩, rfl⟩
    rw [gateLinRank, hspan, finrank_span_singleton]
    intro h0
    have := congrFun h0 0
    simp at this
  · intro x ⟨hx0, hx1⟩
    simp only [L0, L1, LinearForm.toMvPoly, map_add, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, zero_mul, add_zero, one_mul, zero_add] at hx0 hx1
    rw [hx0, add_zero] at hx1
    exact absurd hx1 (by decide)
