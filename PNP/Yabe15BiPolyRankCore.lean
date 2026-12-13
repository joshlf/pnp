/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CaiChenLiCharNe2HessianCore
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Yabe (2015) Bi-Polynomial Rank Core & Weak-Duality SDP Certificates

This module formalizes the foundational theory of bi-polynomial rank (`bRank`) from Akihiro Yabe
(2015), *"Bi-polynomial rank and determinantal complexity"* (`arXiv:1504.00151`, Sections 1, 2.1,
4.1, and Lemma 5.6), using a spectral-theorem-free ordered-field development:

1. **Monomial Basis & Bi-Polynomial Rank (`Section 1`):**
   - Defines degree-`k` exponent tuples `MonomIdx sigma k`, monomial basis polynomials
     `monomPoly R k I`, bilinear monomial quadratic forms `monomQuad R k Q`, and bi-polynomial rank
     `bRank R k p` via `HasBRankDecomp R k n p`.
   - Proves `card_monomIdx` (`Nat.choose (Fintype.card sigma + k - 1) k`), `card_monomIdx_le_pow`
     (`<= D ^ k`), `lem5_6_homog_factor_basis`, `prop2_6_bRank_le_card_monom`, and `bRank`
     subadditivity, negation, scalar invariance, and product bounds.
2. **Matrix Rank Characterization (`Section 2`):**
   - Proves Theorem 2.1 (`thm2_1_bRank_eq_min_rank`): over every field `K`, `bRank K k p` equals
     the minimum matrix rank of `Q` satisfying `monomQuad K k Q = p`.
   - Proves Corollary 2.2 (`cor2_2_symm_rank_le_two_mul_bRank`): over any field of characteristic
     `!= 2`, symmetrizing achieves `Q.rank <= 2 * bRank F k p`.
3. **Congruence Diagonalization, PSD Cone & Corollary 2.3 (`Section 3`):**
   - Defines symmetric PSD (`IsSymmPSD`) and PD (`IsSymmPD`) predicates over arbitrary ordered
     fields `[Field F] [LinearOrder F] [IsStrictOrderedRing F]`, with bridges to `Matrix.PosSemidef`
     and `Matrix.PosDef` whenever `[StarRing F] [TrivialStar F]`.
   - Proves finite algebraic congruence diagonalization (`symm_congruence_diagonal`) without
     eigenvalues, yielding `isSymmPSD_trace_mul_nonneg` (`tr(P * Q) >= 0`) and Corollary 2.3
     (`cor2_3_bRank_ge_half_psd_rank`: splitting `Q = Q_+ - Q_-` with `rank Q = rank Q_+ + rank Q_-`).
4. **SDP Weak-Duality & Finite-Hull Rank Certificates (`Section 4`):**
   - Proves `lem4_1_rank_gt_iff_mu_pos`, `cor4_3_sdp_weak_duality`, variational `mu` over `Real`
     (`prop4_2_mu_variational_sdp`, `cor4_4_mu_concave`), finite convex-hull rank lower bound
     (`thm4_5_concave_min_rank_lower_bound`), `prop1_8_brank_concave_cert`, and
     `cor4_6_brank_sdp_dual_cert`.
-/

set_option autoImplicit false

namespace PNP.Yabe15BiPolyRankCore

open scoped BigOperators Matrix
open PNP.CaiChenLiCharNe2HessianCore

private theorem ite_pos {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_neg {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

/-! ## Section 1: Monomial Basis, Quadratic Forms & Bi-Polynomial Rank -/

/-- Degree-`k` exponent tuples over a finite variable type `sigma`, valued in `Fin (k + 1)` so
that `Fintype` and `DecidableEq` instances synthesize automatically. -/
abbrev MonomIdx (sigma : Type*) [Fintype sigma] (k : ℕ) :=
  { e : sigma → Fin (k + 1) // ∑ s : sigma, (e s).val = k }

/-- Conversion from `MonomIdx sigma k` to finitely supported exponent vectors `sigma ->0 Nat`. -/
noncomputable def monomIdxToFinsupp {sigma : Type*} [Fintype sigma] {k : ℕ}
    (I : MonomIdx sigma k) : sigma →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun s => (I.1 s).val)

/-- `monomIdxToFinsupp` is injective. -/
theorem monomIdxToFinsupp_injective {sigma : Type*} [Fintype sigma] {k : ℕ} :
    Function.Injective (monomIdxToFinsupp (sigma := sigma) (k := k)) := by
  intro I J h
  apply Subtype.ext
  ext s
  exact congrFun (Finsupp.equivFunOnFinite.symm.injective h) s

/-- The degree of `monomIdxToFinsupp I` equals `k`. -/
theorem monomIdxToFinsupp_degree {sigma : Type*} [Fintype sigma] {k : ℕ}
    (I : MonomIdx sigma k) : (monomIdxToFinsupp I).degree = k := by
  classical
  change (Finsupp.equivFunOnFinite.symm (fun s => (I.1 s).val)).sum (fun _ c => c) = k
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simpa using I.2

/-- Equivalence between `MonomIdx sigma k` and `{ d : sigma ->0 Nat // d.degree = k }`. -/
noncomputable def monomIdxEquivFinsupp (sigma : Type*) [Fintype sigma] (k : ℕ) :
    MonomIdx sigma k ≃ { d : sigma →₀ ℕ // d.degree = k } where
  toFun I := ⟨monomIdxToFinsupp I, monomIdxToFinsupp_degree I⟩
  invFun d :=
    ⟨fun s => ⟨Finsupp.equivFunOnFinite d.1 s, by
      have hd := d.2
      change d.1.sum (fun _ c => c) = k at hd
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd
      have hle : d.1 s ≤ ∑ u : sigma, d.1 u :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      change d.1 s < k + 1
      omega⟩, by
      have hd := d.2
      change d.1.sum (fun _ c => c) = k at hd
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd⟩
  left_inv I := by
    apply Subtype.ext
    ext s
    simp [monomIdxToFinsupp]
  right_inv d := by
    apply Subtype.ext
    ext s
    simp [monomIdxToFinsupp]

/-- Exact cardinality of `MonomIdx (Fin D) k` for all `D, k : Nat`. -/
theorem card_monomIdx_fin (D k : ℕ) :
    Fintype.card (MonomIdx (Fin D) k) = Nat.choose (D + k - 1) k := by
  induction D generalizing k with
  | zero =>
    cases k with
    | zero =>
      have : Unique (MonomIdx (Fin 0) 0) :=
        ⟨⟨⟨Fin.elim0, by simp⟩⟩, fun x => Subtype.ext (funext fun i => i.elim0)⟩
      simp
    | succ k =>
      have hemp : IsEmpty (MonomIdx (Fin 0) (k + 1)) :=
        ⟨fun x => by have := x.2; simp at this⟩
      rw [Fintype.card_eq_zero]
      have hlt : 0 + (k + 1) - 1 < k + 1 := by omega
      exact (Nat.choose_eq_zero_of_lt hlt).symm
  | succ D ih =>
    induction k with
    | zero =>
      have : Unique (MonomIdx (Fin (D + 1)) 0) :=
        ⟨⟨⟨0, by simp⟩⟩, fun x => by
          apply Subtype.ext
          ext i
          have h0 : ∑ s : Fin (D + 1), (x.1 s).val = 0 := x.2
          have hi : (x.1 i).val = 0 :=
            (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
          exact hi⟩
      simp
    | succ k ihk =>
      -- Partition `MonomIdx (Fin (D + 1)) (k + 1)` by whether `(e 0).val = 0` or `>= 1`.
      let toF : MonomIdx (Fin (D + 1)) (k + 1) →
          MonomIdx (Fin D) (k + 1) ⊕ MonomIdx (Fin (D + 1)) k := fun x =>
        if hx : (x.1 0).val = 0 then
          Sum.inl ⟨fun i => x.1 i.succ, by
            have h := x.2
            rw [Fin.sum_univ_succ, hx, zero_add] at h
            exact h⟩
        else
          Sum.inr ⟨fun i =>
            if hi : i = 0 then ⟨(x.1 0).val - 1, by omega⟩
            else ⟨(x.1 i).val, by
              have h := x.2
              have h0 : 1 ≤ (x.1 0).val := Nat.one_le_iff_ne_zero.mpr hx
              have hle : (x.1 0).val + (x.1 i).val ≤ k + 1 := by
                have hsum := Finset.add_sum_erase Finset.univ (fun s => (x.1 s).val)
                  (Finset.mem_univ 0)
                have hs := Finset.single_le_sum
                  (f := fun s : Fin (D + 1) => (x.1 s).val)
                  (fun _ _ => Nat.zero_le _)
                  (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
                omega
              omega⟩, by
            have h := x.2
            rw [Fin.sum_univ_succ] at h ⊢
            simp only [↓reduceDIte, Fin.succ_ne_zero]
            omega⟩
      let invF : MonomIdx (Fin D) (k + 1) ⊕ MonomIdx (Fin (D + 1)) k →
          MonomIdx (Fin (D + 1)) (k + 1) := fun y => match y with
        | Sum.inl u => ⟨Fin.cons 0 u.1, by
            rw [Fin.sum_univ_succ]
            simp [u.2]⟩
        | Sum.inr v => ⟨fun i =>
            if hi : i = 0 then ⟨(v.1 0).val + 1, by omega⟩
            else ⟨(v.1 i).val, by omega⟩, by
            have hv := v.2
            rw [Fin.sum_univ_succ] at hv ⊢
            simp only [↓reduceDIte, Fin.succ_ne_zero]
            omega⟩
      let eSplit : MonomIdx (Fin (D + 1)) (k + 1) ≃
          MonomIdx (Fin D) (k + 1) ⊕ MonomIdx (Fin (D + 1)) k :=
        { toFun := toF
          invFun := invF
          left_inv := fun x => by
            dsimp only [toF, invF]
            by_cases hx : (x.1 0).val = 0
            · simp only [hx, ↓reduceDIte]
              apply Subtype.ext
              ext i
              refine Fin.cases ?_ (fun j => rfl) i
              simp [hx]
            · simp only [hx, ↓reduceDIte]
              apply Subtype.ext
              ext i
              by_cases hi : i = 0
              · subst hi; simp only [↓reduceDIte]; omega
              · simp [hi]
          right_inv := fun y => match y with
            | Sum.inl u => by
              dsimp only [toF, invF]
              simp only [Fin.cons_zero, Fin.val_zero, ↓reduceDIte]
              congr 1
            | Sum.inr v => by
              let x := invF (Sum.inr v)
              have hx : ¬((x.1 0).val = 0) := by
                have h0 : (x.1 0).val = (v.1 0).val + 1 := by simp [x, invF]
                omega
              have hdite : ∀ (P : Prop) [inst : Decidable P]
                  (a : P → MonomIdx (Fin D) (k + 1) ⊕ MonomIdx (Fin (D + 1)) k)
                  (b : ¬P → MonomIdx (Fin D) (k + 1) ⊕ MonomIdx (Fin (D + 1)) k)
                  (hp : ¬P), dite P a b = b hp := fun P inst a b hp => by
                cases inst with
                | isTrue hP => exact absurd hP hp
                | isFalse _ => rfl
              change toF x = Sum.inr v
              dsimp only [toF]
              rw [hdite _ _ _ hx]
              congr 1
              apply Subtype.ext
              funext i
              apply Fin.ext
              by_cases hi : i = 0
              · subst hi; simp [x, invF]
              · simp [x, invF, hi] }
      rw [Fintype.card_congr eSplit, Fintype.card_sum, ih (k + 1), ihk]
      have h1 : D + (k + 1) - 1 = D + k := by omega
      have h2 : D + 1 + k - 1 = D + k := by omega
      have h3 : D + 1 + (k + 1) - 1 = D + k + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (D + k) k, add_comm]

/-- Exact cardinality of `MonomIdx sigma k` for any finite type `sigma`. -/
theorem card_monomIdx (sigma : Type*) [Fintype sigma] [DecidableEq sigma] (k : ℕ) :
    Fintype.card (MonomIdx sigma k) = Nat.choose (Fintype.card sigma + k - 1) k := by
  classical
  let e : sigma ≃ Fin (Fintype.card sigma) := Fintype.equivFin sigma
  let eM : MonomIdx sigma k ≃ MonomIdx (Fin (Fintype.card sigma)) k :=
    { toFun := fun I => ⟨fun i => I.1 (e.symm i), by
        calc ∑ i : Fin (Fintype.card sigma), (I.1 (e.symm i)).val
            = ∑ s : sigma, (I.1 s).val :=
              Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
          _ = k := I.2⟩
      invFun := fun J => ⟨fun s => J.1 (e s), by
        calc ∑ s : sigma, (J.1 (e s)).val
            = ∑ i : Fin (Fintype.card sigma), (J.1 i).val :=
              Fintype.sum_equiv e _ _ (fun _ => rfl)
          _ = k := J.2⟩
      left_inv := fun I => by apply Subtype.ext; ext s; simp
      right_inv := fun J => by apply Subtype.ext; ext i; simp }
  rw [Fintype.card_congr eM, card_monomIdx_fin]

/-- Helper: every `MonomIdx sigma k` arises as the histogram of some tuple `Fin k -> sigma`. -/
private theorem exists_tuple_with_counts {sigma : Type*} [Fintype sigma] [DecidableEq sigma]
    {k : ℕ} (I : MonomIdx sigma k) :
    ∃ f : Fin k → sigma,
      ∀ s : sigma, (Finset.univ.filter fun i : Fin k => f i = s).card = (I.1 s).val := by
  classical
  rcases I with ⟨c, hc⟩
  have hex : ∀ (t : ℕ) (g : sigma → ℕ), ∑ s : sigma, g s = t →
      ∃ f : Fin t → sigma,
        ∀ s : sigma, (Finset.univ.filter fun i : Fin t => f i = s).card = g s := by
    intro t
    induction t with
    | zero =>
      intro g hg
      refine ⟨Fin.elim0, fun s => ?_⟩
      have hs : g s = 0 := (Finset.sum_eq_zero_iff.mp hg) s (Finset.mem_univ s)
      simp [hs]
    | succ t ih =>
      intro g hg
      have hne : ∃ s₀ : sigma, 0 < g s₀ := by
        by_contra hall
        push Not at hall
        have h0 : ∑ s : sigma, g s = 0 :=
          Finset.sum_eq_zero fun s _ => Nat.eq_zero_of_le_zero (hall s)
        omega
      obtain ⟨s₀, hs₀⟩ := hne
      let g' : sigma → ℕ := fun s => if s = s₀ then g s - 1 else g s
      have hg' : ∑ s : sigma, g' s = t := by
        have hsplit := Finset.add_sum_erase Finset.univ g (Finset.mem_univ s₀)
        have hsplit' := Finset.add_sum_erase Finset.univ g' (Finset.mem_univ s₀)
        have hrest : ∑ s ∈ Finset.univ.erase s₀, g' s = ∑ s ∈ Finset.univ.erase s₀, g s :=
          Finset.sum_congr rfl fun s hs => ite_neg (Finset.mem_erase.mp hs).1
        rw [hrest] at hsplit'
        have hg'0 : g' s₀ = g s₀ - 1 := ite_pos rfl
        omega
      obtain ⟨f', hf'⟩ := ih g' hg'
      let f : Fin (t + 1) → sigma := Fin.cons (α := fun _ => sigma) s₀ f'
      refine ⟨f, fun s => ?_⟩
      have hcard :
          (Finset.univ.filter fun i : Fin (t + 1) => f i = s).card =
          (if s₀ = s then 1 else 0) +
            (Finset.univ.filter fun i : Fin t => f' i = s).card := by
        let filt := Finset.univ.filter (fun i : Fin (t + 1) => f i = s)
        let filt' := Finset.univ.filter (fun i : Fin t => f' i = s)
        have hbi : filt'.card = (filt.erase 0).card := by
          refine Finset.card_bij (fun i _ => i.succ) ?_ ?_ ?_
          · intro i hi
            simp only [filt, filt', Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
              true_and] at hi ⊢
            exact ⟨Fin.succ_ne_zero i, by simpa [f] using hi⟩
          · intro a _ b _ hab; exact Fin.succ_injective t hab
          · intro j hj
            simp only [filt, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj.1
            exact ⟨i, by simpa [filt', f] using hj.2, rfl⟩
        by_cases hs : s₀ = s
        · subst hs
          have h0mem : (0 : Fin (t + 1)) ∈ filt := by simp [filt, f]
          have hsucc := Finset.card_erase_add_one h0mem
          rw [← hbi] at hsucc
          dsimp only [filt, filt'] at hsucc
          rw [ite_pos rfl, ← hsucc, add_comm]
        · have h0not : (0 : Fin (t + 1)) ∉ filt := by simp [filt, f, hs]
          have her : filt.erase 0 = filt := Finset.erase_eq_of_notMem h0not
          rw [her] at hbi
          dsimp only [filt, filt'] at hbi
          rw [ite_neg hs, zero_add, hbi]
      rw [hcard, hf' s]
      by_cases hs : s = s₀
      · subst hs; simp only [↓reduceIte, g']; omega
      · have hne' : s₀ ≠ s := Ne.symm hs
        simp [hne', g', hs]
  exact hex k (fun s => (c s).val) hc

/-- Upper bound `|MonomIdx sigma k| <= |sigma| ^ k` for all `sigma` and `k`. -/
theorem card_monomIdx_le_pow (sigma : Type*) [Fintype sigma] [DecidableEq sigma] (k : ℕ) :
    Fintype.card (MonomIdx sigma k) ≤ (Fintype.card sigma) ^ k := by
  classical
  let mapFn : (Fin k → sigma) → MonomIdx sigma k := fun f =>
    ⟨fun s => ⟨(Finset.univ.filter fun i : Fin k => f i = s).card, by
      have hle : (Finset.univ.filter fun i : Fin k => f i = s).card ≤ k := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun i => f i = s)
      omega⟩, by
      have hpart :
          ∑ s : sigma, (Finset.univ.filter fun i : Fin k => f i = s).card =
          ∑ i : Fin k, ∑ s : sigma, if f i = s then 1 else 0 := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hpart]
      have h1 : ∀ i : Fin k, (∑ s : sigma, if f i = s then 1 else 0) = 1 := fun i => by
        rw [Finset.sum_eq_single (f i)]
        · simp
        · intro s _ hs; simp [hs.symm]
        · intro h; exact absurd (Finset.mem_univ (f i)) h
      simp [h1]⟩
  have hsurj : Function.Surjective mapFn := fun I => by
    obtain ⟨f, hf⟩ := exists_tuple_with_counts I
    exact ⟨f, Subtype.ext (funext fun s => Fin.ext (hf s))⟩
  simpa using Fintype.card_le_of_surjective mapFn hsurj

/-- The monomial basis polynomial `prod_s X_s ^ (I s)` for `I : MonomIdx sigma k`. -/
noncomputable def monomPoly (R : Type*) [CommRing R] {sigma : Type*} [Fintype sigma]
    (k : ℕ) (I : MonomIdx sigma k) : MvPolynomial sigma R :=
  ∏ s : sigma, (MvPolynomial.X s) ^ (I.1 s).val

/-- `monomPoly R k I` equals `MvPolynomial.monomial (monomIdxToFinsupp I) 1`. -/
theorem monomPoly_eq_monomial (R : Type*) [CommRing R] {sigma : Type*} [Fintype sigma]
    (k : ℕ) (I : MonomIdx sigma k) :
    monomPoly R k I = MvPolynomial.monomial (monomIdxToFinsupp I) (1 : R) := by
  classical
  have h1 : ∀ s : sigma,
      (MvPolynomial.X s : MvPolynomial sigma R) ^ (I.1 s).val =
      MvPolynomial.monomial (Finsupp.single s (I.1 s).val) (1 : R) := fun s =>
    MvPolynomial.X_pow_eq_monomial
  have hprod : ∀ (S : Finset sigma),
      (∏ s ∈ S, MvPolynomial.monomial (Finsupp.single s (I.1 s).val) (1 : R)) =
      MvPolynomial.monomial (∑ s ∈ S, Finsupp.single s (I.1 s).val) (1 : R) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul_monomial,
        one_mul]
  calc monomPoly R k I
      = ∏ s : sigma, MvPolynomial.monomial (Finsupp.single s (I.1 s).val) (1 : R) :=
        Finset.prod_congr rfl fun s _ => h1 s
    _ = MvPolynomial.monomial (∑ s : sigma, Finsupp.single s (I.1 s).val) (1 : R) :=
        hprod Finset.univ
    _ = MvPolynomial.monomial (monomIdxToFinsupp I) (1 : R) := by
        refine congrArg (fun d => MvPolynomial.monomial d (1 : R)) (Finsupp.ext fun s => ?_)
        rw [Finsupp.finsetSum_apply]
        simp [Finsupp.single_apply, monomIdxToFinsupp]

/-- Every `monomPoly R k I` is homogeneous of degree `k`. -/
theorem isHomogeneous_monomPoly (R : Type*) [CommRing R] {sigma : Type*} [Fintype sigma]
    (k : ℕ) (I : MonomIdx sigma k) :
    (monomPoly R k I).IsHomogeneous k := by
  rw [monomPoly_eq_monomial]
  exact MvPolynomial.isHomogeneous_monomial 1 (monomIdxToFinsupp_degree I)

/-- Any degree-`k` homogeneous polynomial expands uniquely in the `monomPoly R k` basis. -/
theorem homog_eq_sum_monomPoly {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    {k : ℕ} {f : MvPolynomial sigma R} (hf : f.IsHomogeneous k) :
    f = ∑ I : MonomIdx sigma k,
      MvPolynomial.C (f.coeff (monomIdxToFinsupp I)) * monomPoly R k I := by
  classical
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff f]
  have hsub : f.support ⊆ Finset.univ.image (monomIdxToFinsupp (sigma := sigma) (k := k)) := by
    intro d hd
    have hdeg : d.degree = k := by
      rw [Finsupp.degree_eq_weight_one]
      exact hf (MvPolynomial.mem_support_iff.mp hd)
    let I : MonomIdx sigma k := (monomIdxEquivFinsupp sigma k).symm ⟨d, hdeg⟩
    refine Finset.mem_image.mpr ⟨I, Finset.mem_univ I, ?_⟩
    exact congrArg Subtype.val ((monomIdxEquivFinsupp sigma k).apply_symm_apply ⟨d, hdeg⟩)
  trans ∑ d ∈ Finset.univ.image (monomIdxToFinsupp (sigma := sigma) (k := k)),
      MvPolynomial.monomial d (f.coeff d)
  · refine Finset.sum_subset hsub fun d _ hd => ?_
    simp [MvPolynomial.notMem_support_iff.mp hd]
  · rw [Finset.sum_image (fun a _ b _ hab => monomIdxToFinsupp_injective hab)]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [monomPoly_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]

/-- Quadratic form `v(x)^T Q v(x)` associated to an `s_k x s_k` matrix `Q`. -/
noncomputable def monomQuad (R : Type*) [CommRing R] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    (k : ℕ) (Q : Matrix (MonomIdx sigma k) (MonomIdx sigma k) R) : MvPolynomial sigma R :=
  ∑ I : MonomIdx sigma k, ∑ J : MonomIdx sigma k,
    MvPolynomial.C (Q I J) * (monomPoly R k I * monomPoly R k J)

/-- Every `monomQuad R k Q` is homogeneous of degree `2 * k`. -/
theorem isHomogeneous_monomQuad (R : Type*) [CommRing R] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    (k : ℕ) (Q : Matrix (MonomIdx sigma k) (MonomIdx sigma k) R) :
    (monomQuad R k Q).IsHomogeneous (2 * k) := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun I _ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun J _ => ?_
  have hmul : (monomPoly R k I * monomPoly R k J).IsHomogeneous (2 * k) := by
    rw [two_mul]
    exact (isHomogeneous_monomPoly R k I).mul (isHomogeneous_monomPoly R k J)
  exact hmul.C_mul (Q I J)

/-- Transposing `Q` leaves `monomQuad R k Q` unchanged. -/
theorem monomQuad_transpose (R : Type*) [CommRing R] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    (k : ℕ) (Q : Matrix (MonomIdx sigma k) (MonomIdx sigma k) R) :
    monomQuad R k Qᵀ = monomQuad R k Q := by
  simp only [monomQuad, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [mul_comm (monomPoly R k J) (monomPoly R k I)]

/-- Linearity of `monomQuad` under matrix addition. -/
theorem monomQuad_add (R : Type*) [CommRing R] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    (k : ℕ) (P Q : Matrix (MonomIdx sigma k) (MonomIdx sigma k) R) :
    monomQuad R k (P + Q) = monomQuad R k P + monomQuad R k Q := by
  simp only [monomQuad, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- Linearity of `monomQuad` under matrix subtraction. -/
theorem monomQuad_sub (R : Type*) [CommRing R] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    (k : ℕ) (P Q : Matrix (MonomIdx sigma k) (MonomIdx sigma k) R) :
    monomQuad R k (P - Q) = monomQuad R k P - monomQuad R k Q := by
  simp only [monomQuad, Matrix.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

/-- Linearity of `monomQuad` under scalar multiplication. -/
theorem monomQuad_smul (R : Type*) [CommRing R] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    (k : ℕ) (c : R) (Q : Matrix (MonomIdx sigma k) (MonomIdx sigma k) R) :
    monomQuad R k (c • Q) = MvPolynomial.C c * monomQuad R k Q := by
  simp only [monomQuad, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring

/-- Bilinear degree-`k` decomposition of `p` of width `n`:
`p = sum_{i < n} f_i * g_i` with every `f_i, g_i` homogeneous of degree `k`. -/
def HasBRankDecomp (R : Type*) [CommRing R] {sigma : Type*}
    (k n : ℕ) (p : MvPolynomial sigma R) : Prop :=
  ∃ (f g : Fin n → MvPolynomial sigma R),
    (∀ i, (f i).IsHomogeneous k) ∧
    (∀ i, (g i).IsHomogeneous k) ∧
    p = ∑ i : Fin n, f i * g i

/-- Bi-polynomial rank `bRank R k p`: the minimum width `n` of a degree-`k` bilinear decomposition
of `p` (`0` if no decomposition exists). -/
noncomputable def bRank (R : Type*) [CommRing R] {sigma : Type*}
    (k : ℕ) (p : MvPolynomial sigma R) : ℕ :=
  sInf { n : ℕ | HasBRankDecomp R k n p }

/-- Any `HasBRankDecomp R k n p` yields `bRank R k p <= n`. -/
theorem bRank_le_of_hasBRankDecomp {R : Type*} [CommRing R] {sigma : Type*}
    {k n : ℕ} {p : MvPolynomial sigma R} (h : HasBRankDecomp R k n p) :
    bRank R k p ≤ n :=
  Nat.sInf_le h

/-- Whenever `p` admits some degree-`k` bilinear decomposition, `bRank R k p` itself is
realized by a decomposition. -/
theorem hasBRankDecomp_bRank {R : Type*} [CommRing R] {sigma : Type*}
    {k : ℕ} {p : MvPolynomial sigma R} (hne : ∃ n, HasBRankDecomp R k n p) :
    HasBRankDecomp R k (bRank R k p) p :=
  Nat.sInf_mem hne

/-- `bRank R k 0 = 0`. -/
@[simp]
theorem bRank_zero (R : Type*) [CommRing R] {sigma : Type*} (k : ℕ) :
    bRank R k (0 : MvPolynomial sigma R) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine bRank_le_of_hasBRankDecomp ?_
  refine ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

/-- `HasBRankDecomp` is closed under addition with summed widths. -/
theorem hasBRankDecomp_add {R : Type*} [CommRing R] {sigma : Type*} {k n₁ n₂ : ℕ}
    {p₁ p₂ : MvPolynomial sigma R}
    (h₁ : HasBRankDecomp R k n₁ p₁) (h₂ : HasBRankDecomp R k n₂ p₂) :
    HasBRankDecomp R k (n₁ + n₂) (p₁ + p₂) := by
  rcases h₁ with ⟨f₁, g₁, hf₁, hg₁, hp₁⟩
  rcases h₂ with ⟨f₂, g₂, hf₂, hg₂, hp₂⟩
  refine ⟨Fin.addCases f₁ f₂, Fin.addCases g₁ g₂, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left a => simpa using hf₁ a
    | right b => simpa using hf₂ b
  · intro i
    induction i using Fin.addCases with
    | left a => simpa using hg₁ a
    | right b => simpa using hg₂ b
  · rw [hp₁, hp₂, Fin.sum_univ_add]
    simp

/-- `HasBRankDecomp` is preserved under negation. -/
theorem hasBRankDecomp_neg {R : Type*} [CommRing R] {sigma : Type*} {k n : ℕ}
    {p : MvPolynomial sigma R} (h : HasBRankDecomp R k n p) :
    HasBRankDecomp R k n (-p) := by
  rcases h with ⟨f, g, hf, hg, hp⟩
  refine ⟨fun i => -f i, g, fun i => (hf i).neg, hg, ?_⟩
  simp [hp, Finset.sum_neg_distrib]

/-- `HasBRankDecomp` is preserved under constant scalar multiplication. -/
theorem hasBRankDecomp_C_mul {R : Type*} [CommRing R] {sigma : Type*} {k n : ℕ}
    (c : R) {p : MvPolynomial sigma R} (h : HasBRankDecomp R k n p) :
    HasBRankDecomp R k n (MvPolynomial.C c * p) := by
  rcases h with ⟨f, g, hf, hg, hp⟩
  refine ⟨fun i => MvPolynomial.C c * f i, g, fun i => (hf i).C_mul c, hg, ?_⟩
  simp [hp, Finset.mul_sum, mul_assoc]

/-- Subadditivity of `bRank` for sums of two decomposable polynomials. -/
theorem bRank_add_le {R : Type*} [CommRing R] {sigma : Type*} {k : ℕ}
    {p₁ p₂ : MvPolynomial sigma R}
    (h₁ : ∃ n₁, HasBRankDecomp R k n₁ p₁) (h₂ : ∃ n₂, HasBRankDecomp R k n₂ p₂) :
    bRank R k (p₁ + p₂) ≤ bRank R k p₁ + bRank R k p₂ :=
  bRank_le_of_hasBRankDecomp
    (hasBRankDecomp_add (hasBRankDecomp_bRank h₁) (hasBRankDecomp_bRank h₂))

/-- Negation invariance of `bRank`: `bRank R k (-p) = bRank R k p`. -/
theorem bRank_neg (R : Type*) [CommRing R] {sigma : Type*} (k : ℕ) (p : MvPolynomial sigma R) :
    bRank R k (-p) = bRank R k p := by
  have heq : { n : ℕ | HasBRankDecomp R k n (-p) } = { n : ℕ | HasBRankDecomp R k n p } := by
    ext n
    exact ⟨fun h => by simpa using hasBRankDecomp_neg h, fun h => hasBRankDecomp_neg h⟩
  simp only [bRank, heq]

/-- Scalar multiplication cannot increase `bRank`. -/
theorem bRank_C_mul_le {R : Type*} [CommRing R] {sigma : Type*} {k : ℕ}
    (c : R) {p : MvPolynomial sigma R} (hp : ∃ n, HasBRankDecomp R k n p) :
    bRank R k (MvPolynomial.C c * p) ≤ bRank R k p :=
  bRank_le_of_hasBRankDecomp (hasBRankDecomp_C_mul c (hasBRankDecomp_bRank hp))

/-- **Lemma 5.6 (`lem5_6_homog_factor_basis`):**
Every homogeneous polynomial `p` of degree `k` and every `m <= k` have a representation
`p = sum_{I : MonomIdx sigma m} monomPoly R m I * g I` with each `g I` homogeneous of degree
`k - m`. -/
theorem lem5_6_homog_factor_basis {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    {k m : ℕ} (hm : m ≤ k) {p : MvPolynomial sigma R} (hp : p.IsHomogeneous k) :
    ∃ g : MonomIdx sigma m → MvPolynomial sigma R,
      (∀ I, (g I).IsHomogeneous (k - m)) ∧
      p = ∑ I : MonomIdx sigma m, monomPoly R m I * g I := by
  classical
  -- Helper: split any Finsupp `d` of degree >= `m` into `I + r` with `I : MonomIdx sigma m`.
  have hsplit_fin : ∀ (t : ℕ) (d : sigma →₀ ℕ), d.degree = t → m ≤ t →
      ∃ (I : MonomIdx sigma m) (r : sigma →₀ ℕ),
        monomIdxToFinsupp I + r = d ∧ r.degree = t - m := by
    intro t
    induction t with
    | zero =>
      intro d hd hmt
      have hm0 : m = 0 := by omega
      subst hm0
      refine ⟨(monomIdxEquivFinsupp sigma 0).symm ⟨0, by simp⟩, d, ?_, by simpa using hd⟩
      have h0 : monomIdxToFinsupp ((monomIdxEquivFinsupp sigma 0).symm ⟨0, by simp⟩) = 0 :=
        congrArg Subtype.val ((monomIdxEquivFinsupp sigma 0).apply_symm_apply ⟨0, by simp⟩)
      rw [h0, zero_add]
    | succ t ih =>
      intro d hd hmt
      by_cases hm_eq : m = t + 1
      · subst hm_eq
        refine ⟨(monomIdxEquivFinsupp sigma (t + 1)).symm ⟨d, hd⟩, 0, ?_, by simp⟩
        have hI : monomIdxToFinsupp ((monomIdxEquivFinsupp sigma (t + 1)).symm ⟨d, hd⟩) = d :=
          congrArg Subtype.val ((monomIdxEquivFinsupp sigma (t + 1)).apply_symm_apply ⟨d, hd⟩)
        rw [hI, add_zero]
      · have hmt' : m ≤ t := by omega
        have hd_ne : d ≠ 0 := by
          intro h0
          rw [h0] at hd
          simp at hd
        obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hd_ne
        have hds : 1 ≤ d s := Finsupp.mem_support_iff.mp hs |> Nat.one_le_iff_ne_zero.mpr
        let d' : sigma →₀ ℕ := d - Finsupp.single s 1
        have hd'_add : d' + Finsupp.single s 1 = d := by
          ext u
          simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hus
          · subst hus; exact Nat.sub_add_cancel hds
          · omega
        have hd'_deg : d'.degree = t := by
          have hdeg_add : ∀ a b : sigma →₀ ℕ, (a + b).degree = a.degree + b.degree := fun a b => by
            simp only [Finsupp.degree_eq_weight_one, map_add]
          have h1 : d.degree = d'.degree + (Finsupp.single s 1).degree := by
            rw [← hd'_add, hdeg_add]
          rw [Finsupp.degree_single] at h1
          omega
        obtain ⟨I, r, hIr, hrdeg⟩ := ih d' hd'_deg hmt'
        refine ⟨I, r + Finsupp.single s 1, ?_, ?_⟩
        · rw [← add_assoc, hIr, hd'_add]
        · have hdeg_add : ∀ a b : sigma →₀ ℕ, (a + b).degree = a.degree + b.degree := fun a b => by
            simp only [Finsupp.degree_eq_weight_one, map_add]
          rw [hdeg_add, Finsupp.degree_single, hrdeg]
          omega
  -- Choose a canonical decomposition `(I d, r d)` for each `d` in `p.support`.
  have hchoose : ∀ d : p.support,
      ∃ (I : MonomIdx sigma m) (r : sigma →₀ ℕ),
        monomIdxToFinsupp I + r = d.1 ∧ r.degree = k - m := by
    intro d
    have hdeg : d.1.degree = k := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (MvPolynomial.mem_support_iff.mp d.2)
    exact hsplit_fin k d.1 hdeg hm
  choose Iof rof hIof_sum hrof_deg using hchoose
  let g : MonomIdx sigma m → MvPolynomial sigma R := fun I =>
    ∑ d : p.support, if Iof d = I then MvPolynomial.monomial (rof d) (p.coeff d.1) else 0
  refine ⟨g, ?_, ?_⟩
  · intro I
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d _ => ?_
    split_ifs
    · exact MvPolynomial.isHomogeneous_monomial (p.coeff d.1) (hrof_deg d)
    · exact MvPolynomial.isHomogeneous_zero sigma R (k - m)
  · simp only [g, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ d : p.support,
        (∑ I : MonomIdx sigma m,
          monomPoly R m I *
            (if Iof d = I then MvPolynomial.monomial (rof d) (p.coeff d.1) else 0)) =
        MvPolynomial.monomial d.1 (p.coeff d.1) := by
      intro d
      rw [Finset.sum_eq_single (Iof d)]
      · rw [ite_pos rfl, monomPoly_eq_monomial, MvPolynomial.monomial_mul_monomial,
          one_mul, hIof_sum d]
      · intro I _ hI
        rw [ite_neg hI.symm, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ (Iof d)) h
    simp_rw [hterm]
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
    exact (Finset.sum_coe_sort p.support (fun d => MvPolynomial.monomial d (p.coeff d))).symm

/-- **Proposition 2.6 (`prop2_6_bRank_le_card_monom`):**
Every degree-`(2 * k)` homogeneous polynomial `p` over `R` admits a bilinear decomposition of
width at most `s_k = Fintype.card (MonomIdx sigma k) = Nat.choose (|sigma| + k - 1) k`, hence
`bRank R k p <= Fintype.card (MonomIdx sigma k) <= (Fintype.card sigma) ^ k`. -/
theorem prop2_6_hasBRankDecomp {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    (k : ℕ) {p : MvPolynomial sigma R} (hp : p.IsHomogeneous (2 * k)) :
    HasBRankDecomp R k (Fintype.card (MonomIdx sigma k)) p := by
  classical
  obtain ⟨g, hg_hom, hp_eq⟩ := lem5_6_homog_factor_basis (by omega : k ≤ 2 * k) hp
  let e : MonomIdx sigma k ≃ Fin (Fintype.card (MonomIdx sigma k)) := Fintype.equivFin _
  refine ⟨fun i => monomPoly R k (e.symm i), fun i => g (e.symm i), ?_, ?_, ?_⟩
  · intro i; exact isHomogeneous_monomPoly R k (e.symm i)
  · intro i; simpa [two_mul] using hg_hom (e.symm i)
  · rw [hp_eq]
    exact (e.symm.sum_comp (fun I => monomPoly R k I * g I)).symm

/-- Corollary of Proposition 2.6: `bRank R k p <= Fintype.card (MonomIdx sigma k)`. -/
theorem prop2_6_bRank_le_card_monom {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    (k : ℕ) {p : MvPolynomial sigma R} (hp : p.IsHomogeneous (2 * k)) :
    bRank R k p ≤ Fintype.card (MonomIdx sigma k) :=
  bRank_le_of_hasBRankDecomp (prop2_6_hasBRankDecomp k hp)

/-- Upper bound `bRank R k p <= (Fintype.card sigma) ^ k` for homogeneous degree-`2 * k`
polynomials. -/
theorem prop2_6_bRank_le_pow {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    (k : ℕ) {p : MvPolynomial sigma R} (hp : p.IsHomogeneous (2 * k)) :
    bRank R k p ≤ (Fintype.card sigma) ^ k :=
  le_trans (prop2_6_bRank_le_card_monom k hp) (card_monomIdx_le_pow sigma k)

/-- Existence of a finite bilinear decomposition for every homogeneous degree-`2 * k`
polynomial over a finite variable set. -/
theorem exists_hasBRankDecomp_of_isHomogeneous {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma] {k : ℕ} {p : MvPolynomial sigma R}
    (hp : p.IsHomogeneous (2 * k)) :
    ∃ n, HasBRankDecomp R k n p :=
  ⟨Fintype.card (MonomIdx sigma k), prop2_6_hasBRankDecomp k hp⟩

/-- Product bound (`lem5_7_mul_bRank_le`): if `f` is homogeneous of degree `t` (`t <= k`) and
`g` is homogeneous of degree `2 * k - t`, then
`bRank R k (f * g) <= Fintype.card (MonomIdx sigma (k - t))`. -/
theorem bRank_mul_le_of_homog {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    {k t : ℕ} (ht : t ≤ k) {f g : MvPolynomial sigma R}
    (hf : f.IsHomogeneous t) (hg : g.IsHomogeneous (2 * k - t)) :
    bRank R k (f * g) ≤ Fintype.card (MonomIdx sigma (k - t)) := by
  classical
  have hkt : k - t ≤ 2 * k - t := by omega
  obtain ⟨h, hh_hom, hg_eq⟩ := lem5_6_homog_factor_basis hkt hg
  let e : MonomIdx sigma (k - t) ≃ Fin (Fintype.card (MonomIdx sigma (k - t))) := Fintype.equivFin _
  refine bRank_le_of_hasBRankDecomp ?_
  refine ⟨fun i => f * monomPoly R (k - t) (e.symm i), fun i => h (e.symm i), ?_, ?_, ?_⟩
  · intro i
    have hm := hf.mul (isHomogeneous_monomPoly R (k - t) (e.symm i))
    have hdeg : t + (k - t) = k := by omega
    rwa [hdeg] at hm
  · intro i
    have hdeg : 2 * k - t - (k - t) = k := by omega
    simpa [hdeg] using hh_hom (e.symm i)
  · rw [hg_eq, Finset.mul_sum]
    calc ∑ I : MonomIdx sigma (k - t), f * (monomPoly R (k - t) I * h I)
        = ∑ I : MonomIdx sigma (k - t), (f * monomPoly R (k - t) I) * h I :=
          Finset.sum_congr rfl fun I _ => (mul_assoc _ _ _).symm
      _ = ∑ i : Fin (Fintype.card (MonomIdx sigma (k - t))),
            (f * monomPoly R (k - t) (e.symm i)) * h (e.symm i) :=
          (e.symm.sum_comp (fun I => (f * monomPoly R (k - t) I) * h I)).symm

/-! ## Section 2: Matrix Rank Minimization Characterization (Theorem 2.1 & Corollary 2.2) -/

/-- Local matrix rank subadditivity `(M + N).rank <= M.rank + N.rank`. -/
private theorem mat_rank_add_le {K : Type*} [Field K] {alpha beta : Type*} [Fintype beta]
    (M N : Matrix alpha beta K) :
    (M + N).rank ≤ M.rank + N.rank := by
  classical
  have hle : LinearMap.range (M + N).mulVecLin ≤
      LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin := by
    rintro y ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hfin1 : Module.Finite K (LinearMap.range M.mulVecLin) := Module.Finite.range M.mulVecLin
  have hfin2 : Module.Finite K (LinearMap.range N.mulVecLin) := Module.Finite.range N.mulVecLin
  have h1 : Module.finrank K (LinearMap.range (M + N).mulVecLin) ≤
      Module.finrank K (LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin :
        Submodule K (alpha → K)) :=
    Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range M.mulVecLin) (LinearMap.range N.mulVecLin)
  simp only [Matrix.rank]
  omega

/-- Local rank bound for a rank-1 outer product `Matrix.vecMulVec u w`. -/
private theorem mat_rank_vecMulVec_le_one {K : Type*} [Field K] {alpha beta : Type*} [Fintype beta]
    (u : alpha → K) (w : beta → K) :
    (Matrix.vecMulVec u w).rank ≤ 1 := by
  let g : (Fin 1 → K) →ₗ[K] (alpha → K) := Fintype.linearCombination K (fun _ : Fin 1 => u)
  have hle : LinearMap.range (Matrix.vecMulVec u w).mulVecLin ≤ LinearMap.range g := by
    rintro y ⟨x, rfl⟩
    refine ⟨fun _ => dotProduct w x, ?_⟩
    ext a
    simp only [g, Fintype.linearCombination_apply, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    calc (∑ b : beta, w b * x b) * u a
        = u a * ∑ b : beta, w b * x b := mul_comm _ _
      _ = ∑ b : beta, u a * (w b * x b) := Finset.mul_sum _ _ _
      _ = ∑ b : beta, u a * w b * x b := Finset.sum_congr rfl fun b _ => (mul_assoc _ _ _).symm
  have h1 := Submodule.finrank_mono hle
  have h2 : Module.finrank K (LinearMap.range g) ≤ Module.finrank K (Fin 1 → K) :=
    LinearMap.finrank_range_le g
  have h3 : Module.finrank K (Fin 1 → K) = 1 := by simp
  rw [h3] at h2
  exact le_trans h1 h2

/-- Local rank bound for finite sums of matrices. -/
private theorem mat_rank_sum_le {K : Type*} [Field K] {alpha beta iota : Type*} [Fintype beta]
    (s : Finset iota) (M : iota → Matrix alpha beta K) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact le_trans (mat_rank_add_le _ _) (Nat.add_le_add_left ih _)

/-- Helper: expanding a sum of products `(sum_I C (u t I) * m_I) * (sum_J C (w t J) * m_J)`
equals `monomQuad R k (sum_t vecMulVec (u t) (w t))`. -/
private theorem sum_lin_mul_eq_monomQuad {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma] {k n : ℕ}
    (u w : Fin n → MonomIdx sigma k → R) :
    (∑ t : Fin n,
      (∑ I : MonomIdx sigma k, MvPolynomial.C (u t I) * monomPoly R k I) *
      (∑ J : MonomIdx sigma k, MvPolynomial.C (w t J) * monomPoly R k J)) =
    monomQuad R k (∑ t : Fin n, Matrix.vecMulVec (u t) (w t)) := by
  classical
  have h1 : ∀ {m : ℕ} (a b : Fin m → MonomIdx sigma k → R) (t : Fin m),
      (∑ I : MonomIdx sigma k, MvPolynomial.C (a t I) * monomPoly R k I) *
      (∑ J : MonomIdx sigma k, MvPolynomial.C (b t J) * monomPoly R k J) =
      monomQuad R k (Matrix.vecMulVec (a t) (b t)) := by
    intro m a b t
    calc (∑ I : MonomIdx sigma k, MvPolynomial.C (a t I) * monomPoly R k I) *
          (∑ J : MonomIdx sigma k, MvPolynomial.C (b t J) * monomPoly R k J)
        = ∑ I : MonomIdx sigma k,
            (MvPolynomial.C (a t I) * monomPoly R k I) *
              (∑ J : MonomIdx sigma k, MvPolynomial.C (b t J) * monomPoly R k J) :=
          Finset.sum_mul _ _ _
      _ = ∑ I : MonomIdx sigma k, ∑ J : MonomIdx sigma k,
            (MvPolynomial.C (a t I) * monomPoly R k I) *
              (MvPolynomial.C (b t J) * monomPoly R k J) :=
          Finset.sum_congr rfl fun I _ => Finset.mul_sum _ _ _
      _ = monomQuad R k (Matrix.vecMulVec (a t) (b t)) := by
          refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
          simp only [Matrix.vecMulVec_apply, map_mul]
          ring
  induction n with
  | zero => simp [monomQuad]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, monomQuad_add,
      ih (fun t => u t.castSucc) (fun t => w t.castSucc), h1]

/-- Any matrix `Q` realizing `monomQuad K k Q = p` gives `bRank K k p <= Q.rank`. -/
theorem thm2_1_bRank_le_rank {K : Type*} [Field K] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    {k : ℕ} {p : MvPolynomial sigma K}
    (Q : Matrix (MonomIdx sigma k) (MonomIdx sigma k) K)
    (hQ : monomQuad K k Q = p) :
    bRank K k p ≤ Q.rank := by
  classical
  let r : ℕ := Q.rank
  let b : Module.Basis (Fin r) K (LinearMap.range Q.mulVecLin) :=
    Module.finBasisOfFinrankEq K (LinearMap.range Q.mulVecLin) rfl
  let vCol : MonomIdx sigma k → LinearMap.range Q.mulVecLin := fun J =>
    ⟨Q *ᵥ Pi.single J (1 : K), ⟨Pi.single J (1 : K), rfl⟩⟩
  let u : Fin r → MonomIdx sigma k → K := fun t I => (b t).val I
  let w : Fin r → MonomIdx sigma k → K := fun t J => b.repr (vCol J) t
  let f : Fin r → MvPolynomial sigma K := fun t =>
    ∑ I : MonomIdx sigma k, MvPolynomial.C (u t I) * monomPoly K k I
  let g : Fin r → MvPolynomial sigma K := fun t =>
    ∑ J : MonomIdx sigma k, MvPolynomial.C (w t J) * monomPoly K k J
  refine bRank_le_of_hasBRankDecomp ⟨f, g, ?_, ?_, ?_⟩
  · intro t
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun I _ =>
      (isHomogeneous_monomPoly K k I).C_mul _
  · intro t
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun J _ =>
      (isHomogeneous_monomPoly K k J).C_mul _
  · have hQ_eq : Q = ∑ t : Fin r, Matrix.vecMulVec (u t) (w t) := by
      have hsum : ∀ (S : Finset (Fin r)) (I J : MonomIdx sigma k),
          (∑ t ∈ S, Matrix.vecMulVec (u t) (w t)) I J = ∑ t ∈ S, u t I * w t J := by
        intro S I J
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih => simp [Finset.sum_insert ha, ih, Matrix.vecMulVec_apply]
      ext I J
      rw [hsum]
      have hlin : (∑ t : Fin r, b.repr (vCol J) t • (b t).val) = (vCol J).val := by
        calc ∑ t : Fin r, b.repr (vCol J) t • (b t).val
            = (LinearMap.range Q.mulVecLin).subtype (∑ t : Fin r, b.repr (vCol J) t • b t) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [map_smul]; rfl
          _ = (LinearMap.range Q.mulVecLin).subtype (vCol J) :=
              congrArg (LinearMap.range Q.mulVecLin).subtype (b.sum_repr (vCol J))
          _ = (vCol J).val := rfl
      have hcoord := congrFun hlin I
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vCol, Matrix.mulVec,
        dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hcoord
      rw [← hcoord]
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    calc p = monomQuad K k Q := hQ.symm
      _ = monomQuad K k (∑ t : Fin r, Matrix.vecMulVec (u t) (w t)) :=
          congrArg (monomQuad K k) hQ_eq
      _ = ∑ t : Fin r, f t * g t :=
          (sum_lin_mul_eq_monomQuad u w).symm

/-- Any width-`n` bilinear decomposition gives a matrix `Q` of rank `<= n` with
`monomQuad K k Q = p`. -/
theorem thm2_1_exists_matrix_of_hasBRankDecomp {K : Type*} [Field K] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma] {k n : ℕ} {p : MvPolynomial sigma K}
    (h : HasBRankDecomp K k n p) :
    ∃ Q : Matrix (MonomIdx sigma k) (MonomIdx sigma k) K,
      monomQuad K k Q = p ∧ Q.rank ≤ n := by
  classical
  rcases h with ⟨f, g, hf, hg, hp⟩
  let u : Fin n → MonomIdx sigma k → K := fun t I => (f t).coeff (monomIdxToFinsupp I)
  let w : Fin n → MonomIdx sigma k → K := fun t J => (g t).coeff (monomIdxToFinsupp J)
  let Q : Matrix (MonomIdx sigma k) (MonomIdx sigma k) K :=
    ∑ t : Fin n, Matrix.vecMulVec (u t) (w t)
  refine ⟨Q, ?_, ?_⟩
  · rw [← sum_lin_mul_eq_monomQuad u w, hp]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← homog_eq_sum_monomPoly (hf t), ← homog_eq_sum_monomPoly (hg t)]
  · calc Q.rank
        ≤ ∑ t : Fin n, (Matrix.vecMulVec (u t) (w t)).rank := mat_rank_sum_le Finset.univ _
      _ ≤ ∑ _t : Fin n, 1 := Finset.sum_le_sum fun t _ => mat_rank_vecMulVec_le_one _ _
      _ = n := by simp

/-- **Theorem 2.1 (`thm2_1_bRank_eq_min_rank`):**
Over every field `K`, for any homogeneous degree-`2 * k` polynomial `p`, `bRank K k p` equals the
minimum matrix rank over `{ Q | monomQuad K k Q = p }`, and that minimum is attained. -/
theorem thm2_1_bRank_eq_min_rank {K : Type*} [Field K] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma]
    {k : ℕ} {p : MvPolynomial sigma K} (hp : p.IsHomogeneous (2 * k)) :
    (∃ Q : Matrix (MonomIdx sigma k) (MonomIdx sigma k) K,
      monomQuad K k Q = p ∧ Q.rank = bRank K k p) ∧
    bRank K k p = sInf { r : ℕ | ∃ Q : Matrix (MonomIdx sigma k) (MonomIdx sigma k) K,
      monomQuad K k Q = p ∧ Q.rank = r } := by
  have hne := exists_hasBRankDecomp_of_isHomogeneous hp
  obtain ⟨Q₀, hQ₀_eq, hQ₀_rk⟩ := thm2_1_exists_matrix_of_hasBRankDecomp (hasBRankDecomp_bRank hne)
  have hQ₀_rk_eq : Q₀.rank = bRank K k p :=
    le_antisymm hQ₀_rk (thm2_1_bRank_le_rank Q₀ hQ₀_eq)
  refine ⟨⟨Q₀, hQ₀_eq, hQ₀_rk_eq⟩, ?_⟩
  apply le_antisymm
  · refine le_csInf ⟨Q₀.rank, Q₀, hQ₀_eq, rfl⟩ ?_
    rintro r ⟨Q, hQ_eq, rfl⟩
    exact thm2_1_bRank_le_rank Q hQ_eq
  · exact Nat.sInf_le ⟨Q₀, hQ₀_eq, hQ₀_rk_eq⟩

/-- **Corollary 2.2 (`cor2_2_symm_rank_le_two_mul_bRank`):**
Over any field `F` with `(2 : F) != 0`, every homogeneous degree-`2 * k` polynomial `p` admits a
symmetric matrix `Q` with `monomQuad F k Q = p` and `Q.rank <= 2 * bRank F k p` (so
`bRank F k p >= min_symm_rank / 2`). -/
theorem cor2_2_symm_rank_le_two_mul_bRank {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {sigma : Type*} [Fintype sigma] [DecidableEq sigma] {k : ℕ} {p : MvPolynomial sigma F}
    (hp : p.IsHomogeneous (2 * k)) :
    ∃ Q : Matrix (MonomIdx sigma k) (MonomIdx sigma k) F,
      Q.IsSymm ∧ monomQuad F k Q = p ∧ Q.rank ≤ 2 * bRank F k p := by
  obtain ⟨Q', hQ'_eq, hQ'_rk⟩ := (thm2_1_bRank_eq_min_rank hp).1
  let Q : Matrix (MonomIdx sigma k) (MonomIdx sigma k) F := (2⁻¹ : F) • (Q' + Q'ᵀ)
  refine ⟨Q, ?_, ?_, ?_⟩
  · ext I J
    simp [Q, Matrix.transpose_apply, add_comm]
  · rw [show Q = (2⁻¹ : F) • (Q' + Q'ᵀ) from rfl, monomQuad_smul, monomQuad_add,
      monomQuad_transpose, hQ'_eq, ← two_mul, ← mul_assoc]
    have h2c : (MvPolynomial.C (2⁻¹ : F) : MvPolynomial sigma F) * 2 = 1 := by
      rw [← map_ofNat MvPolynomial.C 2, ← map_mul, inv_mul_cancel₀ h2, map_one]
    rw [h2c, one_mul]
  · have hsm : Q = Matrix.scalar (MonomIdx sigma k) (2⁻¹ : F) * (Q' + Q'ᵀ) := by
      ext I J; simp [Q, Matrix.scalar_apply]; ring
    calc Q.rank
        ≤ (Q' + Q'ᵀ).rank := by rw [hsm]; exact Matrix.rank_mul_le_right _ _
      _ ≤ Q'.rank + Q'ᵀ.rank := mat_rank_add_le _ _
      _ = 2 * Q'.rank := by rw [Matrix.rank_transpose, two_mul]
      _ = 2 * bRank F k p := by rw [hQ'_rk]

/-! ## Section 3: Algebraic Congruence Diagonalization, PSD Cone & Corollary 2.3 -/

/-- Symmetric positive semidefinite predicate over an ordered ring `F` (`M^T = M` and
`0 <= x . (M *v x)` for all `x`). Avoids spectral-theorem dependencies and works uniformly over
both `Rat` and `Real`. -/
def IsSymmPSD {F : Type*} [CommRing F] [PartialOrder F] {iota : Type*} [Fintype iota]
    (M : Matrix iota iota F) : Prop :=
  M.IsSymm ∧ ∀ x : iota → F, 0 ≤ x ⬝ᵥ (M *ᵥ x)

/-- Symmetric positive definite predicate over an ordered ring `F` (`M^T = M` and
`0 < x . (M *v x)` for all nonzero `x`). -/
def IsSymmPD {F : Type*} [CommRing F] [PartialOrder F] {iota : Type*} [Fintype iota]
    (M : Matrix iota iota F) : Prop :=
  M.IsSymm ∧ ∀ x : iota → F, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)

/-- Bridge from `IsSymmPSD` to `Matrix.PosSemidef` whenever `F` carries a trivial star. -/
theorem isSymmPSD_iff_posSemidef {F : Type*} [CommRing F] [PartialOrder F] [StarRing F]
    [TrivialStar F] {iota : Type*} [Fintype iota] (M : Matrix iota iota F) :
    IsSymmPSD M ↔ M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  simp [IsSymmPSD]

/-- Bridge from `IsSymmPD` to `Matrix.PosDef` whenever `F` carries a trivial star. -/
theorem isSymmPD_iff_posDef {F : Type*} [CommRing F] [PartialOrder F] [StarRing F]
    [TrivialStar F] {iota : Type*} [Fintype iota] (M : Matrix iota iota F) :
    IsSymmPD M ↔ M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  simp [IsSymmPD]

/-- Every `IsSymmPD` matrix is `IsSymmPSD`. -/
theorem IsSymmPD.isSymmPSD {F : Type*} [CommRing F] [PartialOrder F] {iota : Type*}
    [Fintype iota] {M : Matrix iota iota F} (hM : IsSymmPD M) : IsSymmPSD M :=
  ⟨hM.1, fun x => by
    by_cases hx : x = 0
    · subst hx; simp
    · exact le_of_lt (hM.2 x hx)⟩

/-- `0` is `IsSymmPSD`. -/
theorem isSymmPSD_zero {F : Type*} [CommRing F] [PartialOrder F] {iota : Type*} [Fintype iota] :
    IsSymmPSD (0 : Matrix iota iota F) :=
  ⟨Matrix.isSymm_zero, fun _ => by simp⟩

/-- `1` is `IsSymmPSD` in any ordered commutative ring with `0 <= 1` and squares nonnegative. -/
theorem isSymmPSD_one {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {iota : Type*} [Fintype iota] [DecidableEq iota] :
    IsSymmPSD (1 : Matrix iota iota F) :=
  ⟨Matrix.isSymm_one, fun x => by
    simpa [dotProduct] using Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)⟩

/-- A diagonal matrix with nonnegative diagonal entries is `IsSymmPSD`. -/
theorem isSymmPSD_diagonal {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {iota : Type*} [Fintype iota] [DecidableEq iota] {d : iota → F} (hd : ∀ i, 0 ≤ d i) :
    IsSymmPSD (Matrix.diagonal d) := by
  refine ⟨Matrix.isSymm_diagonal d, fun x => ?_⟩
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_nonneg fun i _ => ?_
  calc 0 ≤ x i * x i * d i := mul_nonneg (mul_self_nonneg (x i)) (hd i)
    _ = x i * (d i * x i) := by ring

/-- Every `IsSymmPSD` matrix has nonnegative diagonal entries. -/
theorem IsSymmPSD.diag_nonneg {F : Type*} [CommRing F] [PartialOrder F] {iota : Type*}
    [Fintype iota] [DecidableEq iota] {M : Matrix iota iota F} (hM : IsSymmPSD M) (i : iota) :
    0 ≤ M i i := by
  have h := hM.2 (Pi.single i (1 : F))
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

/-- `IsSymmPSD` is closed under addition. -/
theorem IsSymmPSD.add {F : Type*} [CommRing F] [PartialOrder F] [AddLeftMono F]
    {iota : Type*} [Fintype iota] {A B : Matrix iota iota F}
    (hA : IsSymmPSD A) (hB : IsSymmPSD B) : IsSymmPSD (A + B) :=
  ⟨hA.1.add hB.1, fun x => by
    simpa [Matrix.add_mulVec, dotProduct_add] using add_nonneg (hA.2 x) (hB.2 x)⟩

/-- `IsSymmPSD` is closed under nonnegative scalar multiplication. -/
theorem IsSymmPSD.smul {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {iota : Type*} [Fintype iota] {A : Matrix iota iota F} (hA : IsSymmPSD A) {c : F}
    (hc : 0 ≤ c) : IsSymmPSD (c • A) := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j; simp [Matrix.transpose_apply, hA.1.apply i j]
  · have hdot : x ⬝ᵥ ((c • A) *ᵥ x) = c * (x ⬝ᵥ (A *ᵥ x)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hdot]
    exact mul_nonneg hc (hA.2 x)

/-- `IsSymmPSD` is closed under congruence `U^T * M * U`. -/
theorem IsSymmPSD.congr_transpose {F : Type*} [CommRing F] [PartialOrder F]
    {iota kappa : Type*} [Fintype iota] [Fintype kappa]
    {M : Matrix iota iota F} (hM : IsSymmPSD M) (U : Matrix iota kappa F) :
    IsSymmPSD (Uᵀ * M * U) := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply]
    calc ∑ a : iota, (∑ b : iota, U b j * M b a) * U a i
        = ∑ a : iota, ∑ b : iota, U b j * M b a * U a i :=
          Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
      _ = ∑ b : iota, ∑ a : iota, U b j * M b a * U a i := Finset.sum_comm
      _ = ∑ b : iota, ∑ a : iota, U a i * M a b * U b j := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          have hm : M b a = M a b := hM.1.apply a b
          rw [hm]; ring
      _ = ∑ b : iota, (∑ a : iota, U a i * M a b) * U b j :=
          Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
  · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    exact hM.2 (U *ᵥ x)

/-- `IsSymmPSD` is closed under congruence `U * M * U^T`. -/
theorem IsSymmPSD.congr_right_transpose {F : Type*} [CommRing F] [PartialOrder F]
    {iota kappa : Type*} [Fintype iota] [Fintype kappa]
    {M : Matrix iota iota F} (hM : IsSymmPSD M) (U : Matrix kappa iota F) :
    IsSymmPSD (U * M * Uᵀ) := by
  simpa using hM.congr_transpose Uᵀ

/-- A rank-1 outer product `vecMulVec u u` is `IsSymmPSD`. -/
theorem isSymmPSD_vecMulVec_self {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {iota : Type*} [Fintype iota] (u : iota → F) :
    IsSymmPSD (Matrix.vecMulVec u u) := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j; simp [Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]
  · have hq : x ⬝ᵥ (Matrix.vecMulVec u u *ᵥ x) = (u ⬝ᵥ x) * (u ⬝ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hq]
    exact mul_self_nonneg _

/-- Block-diagonal matrix `fromBlocks A 0 0 B` is `IsSymmPSD` iff `A` and `B` are `IsSymmPSD`. -/
theorem isSymmPSD_fromBlocks_diag {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {iota kappa : Type*} [Fintype iota] [Fintype kappa]
    (A : Matrix iota iota F) (B : Matrix kappa kappa F) :
    IsSymmPSD (Matrix.fromBlocks A 0 0 B) ↔ IsSymmPSD A ∧ IsSymmPSD B := by
  constructor
  · rintro ⟨hsym, hquad⟩
    refine ⟨⟨?_, fun x => ?_⟩, ⟨?_, fun y => ?_⟩⟩
    · ext i j
      simpa using hsym.apply (Sum.inl i) (Sum.inl j)
    · have h := hquad (Sum.elim x 0)
      simpa [dotProduct, Matrix.mulVec, Matrix.fromBlocks] using h
    · ext i j
      simpa using hsym.apply (Sum.inr i) (Sum.inr j)
    · have h := hquad (Sum.elim 0 y)
      simpa [dotProduct, Matrix.mulVec, Matrix.fromBlocks] using h
  · rintro ⟨⟨hAs, hAq⟩, ⟨hBs, hBq⟩⟩
    refine ⟨?_, fun v => ?_⟩
    · ext x y
      cases x <;> cases y <;> simp [Matrix.transpose_apply, hAs.apply, hBs.apply]
    · have hsplit :
          v ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ v) =
          (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) + (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr)) := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks]
      rw [hsplit]
      exact add_nonneg (hAq _) (hBq _)

/-- Finite sums of `IsSymmPSD` matrices are `IsSymmPSD`. -/
theorem isSymmPSD_sum {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {iota alpha : Type*} [Fintype iota] (s : Finset alpha) (M : alpha → Matrix iota iota F)
    (h : ∀ a ∈ s, IsSymmPSD (M a)) :
    IsSymmPSD (∑ a ∈ s, M a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isSymmPSD_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- Helper: in `Fin (n + 1)`, if a symmetric matrix `Q` has `Q 0 0 != 0`, it factors as
`L^T * blockDiag(a, S) * L` with `L.det = 1`. -/
private theorem symm_peel_zero {F : Type*} [Field F] {n : ℕ}
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hQ : Q.IsSymm) (ha : Q 0 0 ≠ 0) :
    ∃ (L : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (S : Matrix (Fin n) (Fin n) F),
      L.det = 1 ∧ S.IsSymm ∧
      Q = Lᵀ * (Matrix.of fun i j : Fin (n + 1) =>
        if hi : i = 0 then (if j = 0 then Q 0 0 else 0)
        else (if hj : j = 0 then 0 else S (i.pred hi) (j.pred hj))) * L := by
  let a : F := Q 0 0
  let b : Fin n → F := fun j => Q 0 j.succ
  let S : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => Q i.succ j.succ - a⁻¹ * (b i * b j)
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
    Matrix.of fun i j =>
      if i = 0 then (if hj : j = 0 then 1 else a⁻¹ * b (j.pred hj))
      else (if i = j then 1 else 0)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
    Matrix.of fun i j =>
      if hi : i = 0 then (if j = 0 then a else 0)
      else (if hj : j = 0 then 0 else S (i.pred hi) (j.pred hj))
  refine ⟨L, S, ?_, ?_, ?_⟩
  · have htri : L.BlockTriangular (fun x : Fin (n + 1) => x) := by
      intro i j hij
      have hij' : j.val < i.val := hij
      have hi0 : i ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero _ hij'
      have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hij'
      simp [L, hi0, hne]
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i = 0 <;> simp [L, hi]
  · ext i j
    have hq : Q j.succ i.succ = Q i.succ j.succ := hQ.apply i.succ j.succ
    simp only [Matrix.transpose_apply, S, Matrix.of_apply, hq]
    ring
  · change Q = Lᵀ * M * L
    ext r c
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    -- Compute `(L^T * M) r k` for each `r, k : Fin (n + 1)`.
    have hLTM0 : ∀ r : Fin (n + 1),
        (∑ x : Fin (n + 1), L x r * M x 0) = L 0 r * a := by
      intro r
      rw [Finset.sum_eq_single 0]
      · simp [M]
      · intro x _ hx; simp [M, hx]
      · intro h; exact absurd (Finset.mem_univ (0 : Fin (n + 1))) h
    have hLTM_nz : ∀ r : Fin (n + 1), ∀ (k : Fin (n + 1)) (hk : k ≠ 0),
        (∑ x : Fin (n + 1), L x r * M x k) =
          if hr : r = 0 then 0 else S (r.pred hr) (k.pred hk) := by
      intro r k hk
      by_cases hr : r = 0
      · subst hr; simp only [↓reduceDIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x = 0 <;> simp [L, M, hx, hk]
      · simp only [hr, ↓reduceDIte]
        rw [Finset.sum_eq_single r]
        · simp [M, hr, hk, L]
        · intro x _ hxr
          by_cases hx0 : x = 0
          · subst hx0; simp [M, hk]
          · simp [L, hx0, hxr]
        · intro h; exact absurd (Finset.mem_univ r) h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))), hLTM0]
    by_cases hc : c = 0
    · subst hc
      have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin (n + 1)),
          (∑ x : Fin (n + 1), L x r * M x k) * L k 0 = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
          simp [L, hk0]
      rw [hrest, add_zero]
      by_cases hr : r = 0
      · subst hr; simp [L, a]
      · have hsym := hQ.apply 0 r
        have hpred : (r.pred hr).succ = r := Fin.succ_pred r hr
        have hLr : L 0 r = a⁻¹ * b (r.pred hr) := by simp [L, hr]
        have hL00 : L 0 0 = 1 := by simp [L]
        rw [hLr, hL00, mul_one]
        calc Q r 0 = Q 0 r := by simpa using hsym
          _ = b (r.pred hr) := by simp [b, hpred]
          _ = b (r.pred hr) * (a⁻¹ * a) := by rw [inv_mul_cancel₀ ha, mul_one]
          _ = a⁻¹ * b (r.pred hr) * a := by ring
    · have hc_mem : c ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
        Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩
      rw [← Finset.add_sum_erase _ _ hc_mem]
      have hrest : ∑ k ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase c,
          (∑ x : Fin (n + 1), L x r * M x k) * L k c = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hkc : k ≠ c := (Finset.mem_erase.mp hk).1
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [L, hk0, hkc]
      rw [hrest, add_zero, hLTM_nz r c hc]
      have hLc : L c c = 1 := by simp [L, hc]
      have hL0c : L 0 c = a⁻¹ * b (c.pred hc) := by simp [L, hc]
      rw [hLc, mul_one, hL0c]
      by_cases hr : r = 0
      · subst hr
        have hL00 : L 0 0 = 1 := by simp [L]
        have hif : (if hr' : (0 : Fin (n + 1)) = 0 then (0 : F)
            else S ((0 : Fin (n + 1)).pred hr') (c.pred hc)) = 0 := by simp
        rw [hL00, one_mul, hif, add_zero, mul_inv_cancel_left₀ ha]
        simp [b, Fin.succ_pred c hc]
      · have hif : (if hr' : r = 0 then (0 : F) else S (r.pred hr') (c.pred hc)) =
            S (r.pred hr) (c.pred hc) := by simp [hr]
        have hL0r : L 0 r = a⁻¹ * b (r.pred hr) := by simp [L, hr]
        rw [hif, hL0r]
        simp only [S, Matrix.of_apply, Fin.succ_pred]
        calc Q r c
            = a⁻¹ * b (r.pred hr) * a * (a⁻¹ * b (c.pred hc)) +
                (Q r c - a⁻¹ * (b (r.pred hr) * b (c.pred hc))) := by
              rw [mul_assoc (a⁻¹ * b (r.pred hr)) a (a⁻¹ * b (c.pred hc)),
                ← mul_assoc a a⁻¹ (b (c.pred hc)), mul_inv_cancel₀ ha, one_mul]
              ring

/-- **Spectral-Theorem-Free Congruence Diagonalization (`symm_congruence_diagonal`):**
Over every field `F` with `(2 : F) != 0`, every symmetric matrix `Q : Matrix (Fin n) (Fin n) F`
satisfies `Q = U^T * diagonal d * U` for an invertible matrix `U` and vector `d : Fin n -> F`. -/
theorem symm_congruence_diagonal {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    ∀ {n : ℕ} (Q : Matrix (Fin n) (Fin n) F), Q.IsSymm →
      ∃ (U : Matrix (Fin n) (Fin n) F) (d : Fin n → F),
        IsUnit U.det ∧ Q = Uᵀ * Matrix.diagonal d * U := by
  intro n
  induction n with
  | zero =>
    intro Q _
    refine ⟨1, 0, by simp, ?_⟩
    ext i j; exact i.elim0
  | succ n ih =>
    intro Q hQ
    -- Sub-helper: reduce a symmetric matrix with nonzero diagonal entry `Q' 0 0 != 0`.
    have hdiag0 : ∀ (Q' : Matrix (Fin (n + 1)) (Fin (n + 1)) F), Q'.IsSymm → Q' 0 0 ≠ 0 →
        ∃ (U : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (d : Fin (n + 1) → F),
          IsUnit U.det ∧ Q' = Uᵀ * Matrix.diagonal d * U := by
      intro Q' hQ' h0
      obtain ⟨L, S, hL_det, hS_sym, hQ'_eq⟩ := symm_peel_zero Q' hQ' h0
      obtain ⟨U₁, d₁, hU₁_unit, hS_eq⟩ := ih S hS_sym
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) F := Matrix.of fun i j =>
        if hi : i = 0 then (if j = 0 then Q' 0 0 else 0)
        else (if hj : j = 0 then 0 else S (i.pred hi) (j.pred hj))
      let U₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) F := Matrix.of fun i j =>
        if hi : i = 0 then (if j = 0 then 1 else 0)
        else (if hj : j = 0 then 0 else U₁ (i.pred hi) (j.pred hj))
      have hU₂_det : U₂.det = U₁.det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have hrest : ∑ i : Fin n, (-1 : F) ^ (i.succ : ℕ) *
            U₂ 0 i.succ * (U₂.submatrix Fin.succ i.succ.succAbove).det = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [U₂]
        rw [hrest, add_zero]
        have hsub : U₂.submatrix Fin.succ Fin.succ = U₁ := by
          ext i j; simp [U₂]
        simp [U₂, hsub]
      have hM_eq : M = U₂ᵀ * Matrix.diagonal (Fin.cons (Q' 0 0) d₁) * U₂ := by
        ext r c
        have hUt_row0 : ∀ (r : Fin (n + 1)),
            (∑ k : Fin (n + 1), U₂ k r * Matrix.diagonal (Fin.cons (Q' 0 0) d₁) k 0) =
            if r = 0 then Q' 0 0 else 0 := by
          intro r
          rw [Finset.sum_eq_single 0]
          · by_cases hr : r = 0 <;> simp [U₂, hr]
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_univ (0 : Fin (n + 1))) h
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        by_cases hr : r = 0 <;> by_cases hc : c = 0
        · subst hr hc
          rw [Finset.sum_eq_single 0]
          · rw [hUt_row0 0]; simp [M, U₂]
          · intro k _ hk; simp [U₂, hk]
          · intro h; exact absurd (Finset.mem_univ (0 : Fin (n + 1))) h
        · subst hr
          have hzero : (∑ x : Fin (n + 1),
              (∑ k : Fin (n + 1), U₂ k 0 * Matrix.diagonal (Fin.cons (Q' 0 0) d₁) k x) *
                U₂ x c) = 0 :=
            Finset.sum_eq_zero fun x _ => by
              by_cases hx : x = 0
              · subst hx; simp [U₂, hc]
              · have hk0 : (∑ k : Fin (n + 1), U₂ k 0 *
                    Matrix.diagonal (Fin.cons (Q' 0 0) d₁) k x) = 0 :=
                  Finset.sum_eq_zero fun k _ => by
                    by_cases hk : k = 0
                    · subst hk; simp [Ne.symm hx]
                    · simp [U₂, hk]
                rw [hk0, zero_mul]
          rw [hzero]; simp [M, hc]
        · subst hc
          have hzero : (∑ x : Fin (n + 1),
              (∑ k : Fin (n + 1), U₂ k r * Matrix.diagonal (Fin.cons (Q' 0 0) d₁) k x) *
                U₂ x 0) = 0 :=
            Finset.sum_eq_zero fun x _ => by
              by_cases hx : x = 0
              · subst hx
                rw [hUt_row0 r, ite_neg hr, zero_mul]
              · simp [U₂, hx]
          rw [hzero]; simp [M, hr]
        · rw [Fin.sum_univ_succ]
          have h0 : (∑ k : Fin (n + 1), U₂ k r *
              Matrix.diagonal (Fin.cons (Q' 0 0) d₁) k 0) * U₂ 0 c = 0 := by
            simp [U₂, hc]
          rw [h0, zero_add]
          have hS : M r c = S (r.pred hr) (c.pred hc) := by simp [M, hr, hc]
          rw [hS, hS_eq]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj0 : j.succ ≠ 0 := Fin.succ_ne_zero j
          have hU2c : U₂ j.succ c = U₁ j (c.pred hc) := by simp [U₂, hj0, hc]
          rw [hU2c]
          congr 1
          rw [Fin.sum_univ_succ]
          have h0' : U₂ 0 r *
              (if (0 : Fin (n + 1)) = j.succ then
                Fin.cons (α := fun _ => F) (Q' 0 0) d₁ 0 else 0) = 0 := by
            simp [U₂, hr]
          rw [h0', zero_add]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk0 : k.succ ≠ 0 := Fin.succ_ne_zero k
          have hU2r : U₂ k.succ r = U₁ k (r.pred hr) := by simp [U₂, hk0, hr]
          rw [hU2r]
          by_cases hkj : k = j
          · subst hkj; simp
          · have hkjs : k.succ ≠ j.succ := fun h => hkj (Fin.succ_injective n h)
            simp [hkj, hkjs]
      refine ⟨U₂ * L, Fin.cons (Q' 0 0) d₁, ?_, ?_⟩
      · rw [Matrix.det_mul, hU₂_det, hL_det, mul_one]
        exact hU₁_unit
      · calc Q' = Lᵀ * M * L := hQ'_eq
          _ = Lᵀ * (U₂ᵀ * Matrix.diagonal (Fin.cons (Q' 0 0) d₁) * U₂) * L := by rw [hM_eq]
          _ = (U₂ * L)ᵀ * Matrix.diagonal (Fin.cons (Q' 0 0) d₁) * (U₂ * L) := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    -- Reduce any symmetric matrix with some nonzero diagonal entry `Q' i i != 0`.
    have hdiag_any : ∀ (Q' : Matrix (Fin (n + 1)) (Fin (n + 1)) F), Q'.IsSymm →
        (∃ i, Q' i i ≠ 0) →
        ∃ (U : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (d : Fin (n + 1) → F),
          IsUnit U.det ∧ Q' = Uᵀ * Matrix.diagonal d * U := by
      intro Q' hQ' ⟨i, hi⟩
      let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
      let P : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        Matrix.of fun r c => if σ r = c then 1 else 0
      have hPPt : P * Pᵀ = 1 := by
        ext r c
        simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (σ r)]
        · by_cases hrc : r = c
          · subst hrc; simp
          · have hne : σ c ≠ σ r := fun h => hrc (σ.injective h).symm
            simp [hrc, hne]
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ (σ r)) h
      have hPtP : Pᵀ * P = 1 := by
        ext r c
        simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (σ.symm r)]
        · by_cases hrc : r = c
          · subst hrc; simp
          · have hne : σ (σ.symm r) ≠ c := by simpa using hrc
            simp [hrc]
        · intro x _ hx
          have hne : σ x ≠ r := fun h => hx (by rw [← h, Equiv.symm_apply_apply])
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ (σ.symm r)) h
      have hP_unit : IsUnit P.det := by
        refine IsUnit.of_mul_eq_one Pᵀ.det ?_
        rw [← Matrix.det_mul, hPPt, Matrix.det_one]
      let Q'' : Matrix (Fin (n + 1)) (Fin (n + 1)) F := Pᵀ * Q' * P
      have hQ''_sym : Q''.IsSymm := by
        ext r c
        simp only [Q'', Matrix.transpose_apply, Matrix.mul_apply]
        calc ∑ a, (∑ b, P b c * Q' b a) * P a r
            = ∑ a, ∑ b, P b c * Q' b a * P a r :=
              Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
          _ = ∑ b, ∑ a, P b c * Q' b a * P a r := Finset.sum_comm
          _ = ∑ b, ∑ a, P a r * Q' a b * P b c := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
              have hm : Q' b a = Q' a b := hQ'.apply a b
              rw [hm]; ring
          _ = ∑ b, (∑ a, P a r * Q' a b) * P b c :=
              Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
      have hQ''0 : Q'' 0 0 ≠ 0 := by
        have hval : Q'' 0 0 = Q' i i := by
          simp only [Q'', Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply]
          rw [Finset.sum_eq_single (σ 0)]
          · simp only [σ, Equiv.swap_apply_self, ↓reduceIte, mul_one]
            rw [Finset.sum_eq_single (σ 0)]
            · simp [σ]
            · intro x _ hx
              have hne : σ x ≠ 0 := fun h => hx (by rw [← h, Equiv.swap_apply_self 0 i x])
              have hzero : (if σ x = 0 then (1 : F) else 0) = 0 :=
                ite_eq_right_iff.mpr fun h => absurd h hne
              rw [hzero, zero_mul]
            · intro h; exact absurd (Finset.mem_univ (σ 0)) h
          · intro x _ hx
            have h1 : (∑ y : Fin (n + 1), (if σ y = 0 then (1 : F) else 0) * Q' y x) *
                (if σ x = 0 then 1 else 0) = 0 := by
              have hne : σ x ≠ 0 := fun h => hx (by rw [← h, Equiv.swap_apply_self 0 i x])
              have hzero : (if σ x = 0 then (1 : F) else 0) = 0 :=
                ite_eq_right_iff.mpr fun h => absurd h hne
              rw [hzero, mul_zero]
            exact h1
          · intro h; exact absurd (Finset.mem_univ (σ 0)) h
        rwa [hval]
      obtain ⟨U', d, hU'_unit, hQ''_eq⟩ := hdiag0 Q'' hQ''_sym hQ''0
      refine ⟨U' * Pᵀ, d, ?_, ?_⟩
      · rw [Matrix.det_mul, Matrix.det_transpose]
        exact hU'_unit.mul hP_unit
      · have hQ'_rec : Q' = P * Q'' * Pᵀ := by
          calc Q' = 1 * Q' * 1 := by simp
            _ = (P * Pᵀ) * Q' * (P * Pᵀ) := by rw [hPPt]
            _ = P * Q'' * Pᵀ := by simp only [Q'', Matrix.mul_assoc]
        rw [hQ'_rec, hQ''_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
    by_cases hQ0 : Q = 0
    · subst hQ0
      refine ⟨1, 0, by simp, by simp⟩
    · by_cases hdiag : ∃ i, Q i i ≠ 0
      · exact hdiag_any Q hQ hdiag
      · push Not at hdiag
        have hne : ∃ i j : Fin (n + 1), i ≠ j ∧ Q i j ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hQ0
          ext i j
          by_cases hij : i = j
          · subst hij; exact hdiag i
          · exact hall i j hij
        obtain ⟨i, j, hij, hQij⟩ := hne
        let T : Matrix (Fin (n + 1)) (Fin (n + 1)) F := 1 + Matrix.single j i (1 : F)
        let Tinv : Matrix (Fin (n + 1)) (Fin (n + 1)) F := 1 - Matrix.single j i (1 : F)
        have hsq : Matrix.single j i (1 : F) * Matrix.single j i (1 : F) = 0 := by
          ext r c
          simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases h1 : j = r ∧ i = x <;> by_cases h2 : j = x ∧ i = c
          · exact absurd (h1.2.trans h2.1.symm) hij
          · simp [h2]
          · simp [h1]
          · simp [h1]
        have hTTinv : T * Tinv = 1 := by
          simp only [T, Tinv, mul_sub, add_mul, Matrix.one_mul, Matrix.mul_one, hsq]
          abel
        have hTinvT : Tinv * T = 1 := by
          simp only [T, Tinv, sub_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hsq]
          abel
        have hT_unit : IsUnit T.det :=
          IsUnit.of_mul_eq_one Tinv.det (by rw [← Matrix.det_mul, hTTinv, Matrix.det_one])
        let Q' : Matrix (Fin (n + 1)) (Fin (n + 1)) F := Tᵀ * Q * T
        have hQ'_sym : Q'.IsSymm := by
          ext r c
          simp only [Q', Matrix.transpose_apply, Matrix.mul_apply]
          calc ∑ a, (∑ b, T b c * Q b a) * T a r
              = ∑ a, ∑ b, T b c * Q b a * T a r :=
                Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
            _ = ∑ b, ∑ a, T b c * Q b a * T a r := Finset.sum_comm
            _ = ∑ b, ∑ a, T a r * Q a b * T b c := by
                refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
                have hm : Q b a = Q a b := hQ.apply a b
                rw [hm]; ring
            _ = ∑ b, (∑ a, T a r * Q a b) * T b c :=
                Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
        have hQ'ii : Q' i i ≠ 0 := by
          have hval : Q' i i = 2 * Q i j := by
            have hQi : Q i i = 0 := hdiag i
            have hQj : Q j j = 0 := hdiag j
            have hQji : Q j i = Q i j := by simpa using hQ.apply i j
            have hTcol : ∀ r : Fin (n + 1), T r i = if r = i then 1 else if r = j then 1 else 0 := by
              intro r
              simp only [T, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
              by_cases hri : r = i <;> by_cases hrj : r = j
              · exact absurd (hri.symm.trans hrj) hij
              · subst hri; simp [Ne.symm hij]
              · subst hrj; simp [Ne.symm hij]
              · simp [hri, hrj, Ne.symm hrj]
            simp only [Q', Matrix.mul_apply, Matrix.transpose_apply]
            have hrow : ∀ x : Fin (n + 1),
                (∑ a : Fin (n + 1), T a i * Q a x) = Q i x + Q j x := by
              intro x
              simp_rw [hTcol]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_pos rfl, one_mul,
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
                ite_neg hij.symm, ite_pos rfl, one_mul]
              have hrest : ∑ a ∈ (Finset.univ.erase i).erase j,
                  (if a = i then (1 : F) else if a = j then 1 else 0) * Q a x = 0 :=
                Finset.sum_eq_zero fun a ha => by
                  have haj : a ≠ j := (Finset.mem_erase.mp ha).1
                  have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
                  simp [hai, haj]
              rw [hrest, add_zero]
            simp_rw [hrow, hTcol]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_pos rfl, mul_one,
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
              ite_neg hij.symm, ite_pos rfl, mul_one]
            have hrest : ∑ x ∈ (Finset.univ.erase i).erase j,
                (Q i x + Q j x) * (if x = i then (1 : F) else if x = j then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun x hx => by
                have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
                have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                simp [hxi, hxj]
            rw [hrest, add_zero, hQi, hQj, hQji]
            ring
          rw [hval]
          exact mul_ne_zero h2 hQij
        obtain ⟨U', d, hU'_unit, hQ'_eq⟩ := hdiag_any Q' hQ'_sym ⟨i, hQ'ii⟩
        refine ⟨U' * Tinv, d, ?_, ?_⟩
        · have hTinv_unit : IsUnit Tinv.det :=
            IsUnit.of_mul_eq_one T.det (by rw [← Matrix.det_mul, hTinvT, Matrix.det_one])
          rw [Matrix.det_mul]
          exact hU'_unit.mul hTinv_unit
        · have hQ_rec : Q = Tinvᵀ * Q' * Tinv := by
            have h1 : T * Tinv = 1 := hTTinv
            have h2' : Tinvᵀ * Tᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
            calc Q = 1 * Q * 1 := by simp
              _ = (Tinvᵀ * Tᵀ) * Q * (T * Tinv) := by rw [h2', h1]
              _ = Tinvᵀ * Q' * Tinv := by simp only [Q', Matrix.mul_assoc]
          rw [hQ_rec, hQ'_eq, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]

/-- Helper: trace of `P * Q` is nonnegative for any two `IsSymmPSD` matrices over an ordered
field (`[Field F] [LinearOrder F] [IsStrictOrderedRing F]`). -/
theorem isSymmPSD_trace_mul_nonneg {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {P Q : Matrix iota iota F} (hP : IsSymmPSD P) (hQ : IsSymmPSD Q) :
    0 ≤ (P * Q).trace := by
  classical
  let e : Fin (Fintype.card iota) ≃ iota := (Fintype.equivFin iota).symm
  let P' : Matrix (Fin (Fintype.card iota)) (Fin (Fintype.card iota)) F := P.submatrix e e
  let Q' : Matrix (Fin (Fintype.card iota)) (Fin (Fintype.card iota)) F := Q.submatrix e e
  have htr : (P * Q).trace = (P' * Q').trace := by
    have hmul : P' * Q' = (P * Q).submatrix e e := by
      ext i j
      simp only [P', Q', Matrix.mul_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv e (fun x => P (e i) (e x) * Q (e x) (e j))
        (fun x => P (e i) x * Q x (e j)) (fun _ => rfl)
    rw [hmul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact (Fintype.sum_equiv e (fun x => (P * Q) (e x) (e x))
      (fun x => (P * Q) x x) (fun _ => rfl)).symm
  have hP' : IsSymmPSD P' := by
    refine ⟨?_, fun x => ?_⟩
    · ext i j; simpa [P'] using hP.1.apply (e i) (e j)
    · have h := hP.2 (fun y => x (e.symm y))
      have hdot : x ⬝ᵥ (P' *ᵥ x) = (fun y => x (e.symm y)) ⬝ᵥ (P *ᵥ fun y => x (e.symm y)) := by
        simp only [dotProduct, Matrix.mulVec, P', Matrix.submatrix_apply]
        refine Fintype.sum_equiv e _ _ fun i => ?_
        congr 1
        · simp
        · exact Fintype.sum_equiv e _ _ fun j => by simp
      rw [hdot]; exact h
  have hQ' : IsSymmPSD Q' := by
    refine ⟨?_, fun x => ?_⟩
    · ext i j; simpa [Q'] using hQ.1.apply (e i) (e j)
    · have h := hQ.2 (fun y => x (e.symm y))
      have hdot : x ⬝ᵥ (Q' *ᵥ x) = (fun y => x (e.symm y)) ⬝ᵥ (Q *ᵥ fun y => x (e.symm y)) := by
        simp only [dotProduct, Matrix.mulVec, Q', Matrix.submatrix_apply]
        refine Fintype.sum_equiv e _ _ fun i => ?_
        congr 1
        · simp
        · exact Fintype.sum_equiv e _ _ fun j => by simp
      rw [hdot]; exact h
  rw [htr]
  have h2 : (2 : F) ≠ 0 := by norm_num
  obtain ⟨U, d, hU, hP'_eq⟩ := symm_congruence_diagonal h2 P' hP'.1
  -- Since `P' = U^T * diag d * U` is PSD and `U` is invertible, every `d i >= 0`.
  have hd_nonneg : ∀ i, 0 ≤ d i := by
    intro i
    let v : Fin (Fintype.card iota) → F := U⁻¹ *ᵥ Pi.single i (1 : F)
    have hUv : U *ᵥ v = Pi.single i (1 : F) := by
      simp only [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hU, Matrix.one_mulVec]
    have hv := hP'.2 v
    have hcalc : v ⬝ᵥ (P' *ᵥ v) = d i := by
      calc v ⬝ᵥ (P' *ᵥ v)
          = v ⬝ᵥ ((Uᵀ * (Matrix.diagonal d * U)) *ᵥ v) := by
            rw [hP'_eq, Matrix.mul_assoc]
        _ = v ⬝ᵥ (Uᵀ *ᵥ ((Matrix.diagonal d * U) *ᵥ v)) := by
            rw [← Matrix.mulVec_mulVec]
        _ = (U *ᵥ v) ⬝ᵥ (Matrix.diagonal d *ᵥ (U *ᵥ v)) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
        _ = Pi.single i (1 : F) ⬝ᵥ (Matrix.diagonal d *ᵥ Pi.single i (1 : F)) := by
            rw [hUv]
        _ = d i := by
            simp only [Matrix.mulVec_diagonal, dotProduct]
            rw [Finset.sum_eq_single i]
            · simp
            · intro x _ hxi; simp [hxi]
            · intro h; exact absurd (Finset.mem_univ i) h
    rwa [← hcalc]
  have hUQUT : IsSymmPSD (U * Q' * Uᵀ) := hQ'.congr_right_transpose U
  have htr_eq : (P' * Q').trace = ∑ i, d i * (U * Q' * Uᵀ) i i := by
    calc (P' * Q').trace
        = (Uᵀ * (Matrix.diagonal d * U * Q')).trace := by
          rw [hP'_eq]; simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal d * (U * Q' * Uᵀ)).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = ∑ i, d i * (U * Q' * Uᵀ) i i := by
          simp [Matrix.trace, Matrix.diagonal_mul]
  rw [htr_eq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hd_nonneg i) (hUQUT.diag_nonneg i)

/-- **Algebraic PSD Difference Decomposition (`cor2_3_symm_psd_diff_rank`):**
Over every ordered field `[Field F] [LinearOrder F] [IsStrictOrderedRing F]`, every symmetric
matrix `Q : Matrix (Fin n) (Fin n) F` splits as `Q = Q_+ - Q_-` where `Q_+, Q_-` are `IsSymmPSD`
and `Q.rank = Q_+.rank + Q_-.rank`. -/
theorem cor2_3_symm_psd_diff_rank {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) F) (hQ : Q.IsSymm) :
    ∃ (Q_pos Q_neg : Matrix (Fin n) (Fin n) F),
      IsSymmPSD Q_pos ∧ IsSymmPSD Q_neg ∧
      Q = Q_pos - Q_neg ∧ Q.rank = Q_pos.rank + Q_neg.rank := by
  have h2 : (2 : F) ≠ 0 := by norm_num
  obtain ⟨U, d, hU, hQ_eq⟩ := symm_congruence_diagonal h2 Q hQ
  let dPos : Fin n → F := fun i => if 0 < d i then d i else 0
  let dNeg : Fin n → F := fun i => if d i < 0 then -d i else 0
  let Q_pos : Matrix (Fin n) (Fin n) F := Uᵀ * Matrix.diagonal dPos * U
  let Q_neg : Matrix (Fin n) (Fin n) F := Uᵀ * Matrix.diagonal dNeg * U
  have hdPos : ∀ i, 0 ≤ dPos i := fun i => by
    dsimp [dPos]; split_ifs with h <;> linarith
  have hdNeg : ∀ i, 0 ≤ dNeg i := fun i => by
    dsimp [dNeg]; split_ifs with h <;> linarith
  have hrank_mul_congr : ∀ M : Matrix (Fin n) (Fin n) F, (Uᵀ * M * U).rank = M.rank := by
    intro M
    have hUt : IsUnit Uᵀ.det := by rwa [Matrix.det_transpose]
    have h1 : (Uᵀ * M * U).rank ≤ M.rank :=
      le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
    have h2' : M.rank ≤ (Uᵀ * M * U).rank := by
      have hinv : M = (Uᵀ)⁻¹ * (Uᵀ * M * U) * U⁻¹ := by
        calc M = 1 * M * 1 := by simp
          _ = ((Uᵀ)⁻¹ * Uᵀ) * M * (U * U⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ hUt, Matrix.mul_nonsing_inv _ hU]
          _ = (Uᵀ)⁻¹ * (Uᵀ * M * U) * U⁻¹ := by simp only [Matrix.mul_assoc]
      conv_lhs => rw [hinv]
      exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
    exact le_antisymm h1 h2'
  have hrank_diag : ∀ w : Fin n → F,
      (Matrix.diagonal w).rank = (Finset.univ.filter fun i : Fin n => w i ≠ 0).card := by
    intro w
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => w i ≠ 0
    let g : S → (Fin n → F) := fun i => Pi.single i.1 (1 : F)
    have hrange : LinearMap.range (Matrix.diagonal w).mulVecLin = Submodule.span F (Set.range g) := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        have hdecomp : (Matrix.diagonal w).mulVecLin v = ∑ i : S, (w i.1 * v i.1) • g i := by
          ext j
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, g, Pi.single_apply]
          by_cases hw : w j = 0
          · rw [hw, zero_mul]
            symm
            refine Finset.sum_eq_zero fun i _ => ?_
            have hij : i.1 ≠ j := fun h => by
              have := (Finset.mem_filter.mp i.2).2
              exact this (h ▸ hw)
            simp [hij.symm]
          · let jS : S := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hw⟩⟩
            rw [Finset.sum_eq_single jS]
            · simp [jS]
            · intro i _ hij
              have hij' : j ≠ i.1 := fun h => hij (Subtype.ext h.symm)
              simp [hij']
            · intro h; exact absurd (Finset.mem_univ jS) h
        rw [hdecomp]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine ⟨Pi.single i.1 (w i.1)⁻¹, ?_⟩
        ext j
        have hwi : w i.1 ≠ 0 := (Finset.mem_filter.mp i.2).2
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, g, Pi.single_apply]
        by_cases hij : i.1 = j
        · subst hij; simp [mul_inv_cancel₀ hwi]
        · simp [Ne.symm hij]
    rw [Matrix.rank, hrange]
    have hli : LinearIndependent F g := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hcoord := congrFun hc i.1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g, Pi.single_apply,
        Pi.zero_apply] at hcoord
      rw [Finset.sum_eq_single i] at hcoord
      · simpa using hcoord
      · intro j _ hji
        have : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  refine ⟨Q_pos, Q_neg,
    (isSymmPSD_diagonal hdPos).congr_transpose U,
    (isSymmPSD_diagonal hdNeg).congr_transpose U, ?_, ?_⟩
  · have hdiag_sub : Matrix.diagonal d = Matrix.diagonal dPos - Matrix.diagonal dNeg := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, dPos, dNeg]
        rcases lt_trichotomy (d i) 0 with hlt | heq | hgt
        · simp [hlt, not_lt_of_gt hlt]
        · simp [heq]
        · simp [hgt, not_lt_of_gt hgt]
      · simp [hij]
    rw [hQ_eq, hdiag_sub, Matrix.mul_sub, Matrix.sub_mul]
  · rw [hQ_eq, hrank_mul_congr, hrank_mul_congr, hrank_mul_congr,
      hrank_diag, hrank_diag, hrank_diag]
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin n => dPos i ≠ 0)
        (Finset.univ.filter fun i : Fin n => dNeg i ≠ 0) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dPos, dNeg] at hi1 hi2
      by_cases h1 : 0 < d i
      · have h2' : ¬ d i < 0 := not_lt_of_gt h1
        simp [h2'] at hi2
      · simp [h1] at hi1
    have hunion :
        (Finset.univ.filter fun i : Fin n => d i ≠ 0) =
        (Finset.univ.filter fun i : Fin n => dPos i ≠ 0) ∪
          (Finset.univ.filter fun i : Fin n => dNeg i ≠ 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, dPos, dNeg]
      rcases lt_trichotomy (d i) 0 with hlt | heq | hgt
      · simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
      · simp [heq]
      · simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
    rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Helper: reindexing a square matrix by an equivalence preserves rank. -/
private theorem mat_rank_submatrix_equiv {F : Type*} [Field F] {alpha beta : Type*}
    [Fintype alpha] [Fintype beta] (f : alpha ≃ beta) (M : Matrix alpha alpha F) :
    (M.submatrix f.symm f.symm).rank = M.rank := by
  classical
  let P : Matrix beta alpha F := Matrix.of fun b a => if f.symm b = a then 1 else 0
  let Pinv : Matrix alpha beta F := Matrix.of fun a b => if f a = b then 1 else 0
  have hPPinv : P * Pinv = 1 := by
    ext b₁ b₂
    simp only [Matrix.mul_apply, P, Pinv, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (f.symm b₁)]
    · simp [f.apply_symm_apply]
    · intro a _ ha; simp [ha.symm]
    · intro h; exact absurd (Finset.mem_univ (f.symm b₁)) h
  have hPinvP : Pinv * P = 1 := by
    ext a₁ a₂
    simp only [Matrix.mul_apply, P, Pinv, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (f a₁)]
    · simp [f.symm_apply_apply]
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ (f a₁)) h
  have hMsub : M.submatrix f.symm f.symm = P * M * Pinv := by
    ext b₁ b₂
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, P, Pinv, Matrix.of_apply]
    rw [Finset.sum_eq_single (f.symm b₂)]
    · simp only [f.apply_symm_apply, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (f.symm b₁)]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro h; exact absurd (Finset.mem_univ (f.symm b₁)) h
    · intro a _ ha
      have hne : f a ≠ b₂ := fun heq => ha (by rw [← heq, f.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ (f.symm b₂)) h
  have hMrec : M = Pinv * (M.submatrix f.symm f.symm) * P := by
    calc M = 1 * M * 1 := by simp
      _ = (Pinv * P) * M * (Pinv * P) := by rw [hPinvP]
      _ = Pinv * (P * M * Pinv) * P := by simp only [Matrix.mul_assoc]
      _ = Pinv * (M.submatrix f.symm f.symm) * P := by rw [← hMsub]
  refine le_antisymm ?_ ?_
  · rw [hMsub]; exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [hMrec]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)

/-- **Corollary 2.3 (`cor2_3_bRank_ge_half_psd_rank`):**
Over every ordered field `[Field F] [LinearOrder F] [IsStrictOrderedRing F]`, every degree-`2 * k`
homogeneous polynomial `p` satisfies `p = monomQuad F k (Q_+ - Q_-)` for `IsSymmPSD` matrices
`Q_+, Q_-` with `Q_+.rank + Q_-.rank <= 2 * bRank F k p` (equivalently `bRank >= min_psd_rank / 2`). -/
theorem cor2_3_bRank_ge_half_psd_rank {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {sigma : Type*} [Fintype sigma] [DecidableEq sigma] {k : ℕ} {p : MvPolynomial sigma F}
    (hp : p.IsHomogeneous (2 * k)) :
    ∃ Q_pos Q_neg : Matrix (MonomIdx sigma k) (MonomIdx sigma k) F,
      IsSymmPSD Q_pos ∧ IsSymmPSD Q_neg ∧
      monomQuad F k (Q_pos - Q_neg) = p ∧
      Q_pos.rank + Q_neg.rank ≤ 2 * bRank F k p := by
  classical
  have h2 : (2 : F) ≠ 0 := by norm_num
  obtain ⟨Q, hQ_sym, hQ_eq, hQ_rk⟩ := cor2_2_symm_rank_le_two_mul_bRank h2 hp
  let e : Fin (Fintype.card (MonomIdx sigma k)) ≃ MonomIdx sigma k :=
    (Fintype.equivFin (MonomIdx sigma k)).symm
  let Q' : Matrix (Fin (Fintype.card (MonomIdx sigma k)))
      (Fin (Fintype.card (MonomIdx sigma k))) F := Q.submatrix e e
  have hQ'_sym : Q'.IsSymm := by
    ext i j; simpa [Q'] using hQ_sym.apply (e i) (e j)
  obtain ⟨P_pos, P_neg, hP_pos, hP_neg, hP_diff, hP_rk⟩ := cor2_3_symm_psd_diff_rank Q' hQ'_sym
  let Q_pos : Matrix (MonomIdx sigma k) (MonomIdx sigma k) F := P_pos.submatrix e.symm e.symm
  let Q_neg : Matrix (MonomIdx sigma k) (MonomIdx sigma k) F := P_neg.submatrix e.symm e.symm
  have hsub_psd : ∀ P : Matrix (Fin (Fintype.card (MonomIdx sigma k)))
      (Fin (Fintype.card (MonomIdx sigma k))) F,
      IsSymmPSD P → IsSymmPSD (P.submatrix e.symm e.symm) := by
    intro P hP
    refine ⟨?_, fun x => ?_⟩
    · ext I J; simpa using hP.1.apply (e.symm I) (e.symm J)
    · have h := hP.2 (fun i => x (e i))
      have hdot : x ⬝ᵥ ((P.submatrix e.symm e.symm) *ᵥ x) =
          (fun i => x (e i)) ⬝ᵥ (P *ᵥ fun i => x (e i)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
        rw [← e.symm.sum_comp]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← e.symm.sum_comp]
        simp
      rw [hdot]; exact h
  have hQ_sub : Q = Q_pos - Q_neg := by
    ext I J
    have hsub : Q' (e.symm I) (e.symm J) = P_pos (e.symm I) (e.symm J) - P_neg (e.symm I) (e.symm J) :=
      congrFun (congrFun hP_diff (e.symm I)) (e.symm J)
    simpa [Q', Q_pos, Q_neg, Equiv.apply_symm_apply] using hsub
  refine ⟨Q_pos, Q_neg, hsub_psd P_pos hP_pos, hsub_psd P_neg hP_neg, ?_, ?_⟩
  · rw [← hQ_sub, hQ_eq]
  · have hQ_rk_eq : Q'.rank = Q.rank := by
      have hsub_eq : Q = Q'.submatrix e.symm e.symm := by
        ext I J; simp [Q']
      conv_rhs => rw [hsub_eq]
      exact (mat_rank_submatrix_equiv e Q').symm
    rw [mat_rank_submatrix_equiv e P_pos, mat_rank_submatrix_equiv e P_neg, ← hP_rk, hQ_rk_eq]
    exact hQ_rk

/-! ## Section 4: SDP Weak Duality, Variational `mu`, Concavity & Convex-Hull Certificates -/

/-- Helper: Cauchy-Schwarz (Lagrange identity) over any ordered commutative ring. -/
private theorem sum_mul_sq_le_sq_mul_sq_ring {F : Type*} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (a b : Fin n → F) :
    (∑ i : Fin n, a i * b i) ^ 2 ≤ (∑ i : Fin n, a i ^ 2) * (∑ j : Fin n, b j ^ 2) := by
  have hid :
      2 * ((∑ i : Fin n, a i ^ 2) * (∑ j : Fin n, b j ^ 2) - (∑ i : Fin n, a i * b i) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (a i * b j - a j * b i) ^ 2 := by
    have h1 : (∑ i : Fin n, a i ^ 2) * (∑ j : Fin n, b j ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, a i ^ 2 * b j ^ 2 := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    have h2 : (∑ i : Fin n, a i * b i) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (a i * b i) * (a j * b j) := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    have h3 : (∑ i : Fin n, ∑ j : Fin n, a i ^ 2 * b j ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, a j ^ 2 * b i ^ 2 := Finset.sum_comm
    calc 2 * ((∑ i : Fin n, a i ^ 2) * (∑ j : Fin n, b j ^ 2) - (∑ i : Fin n, a i * b i) ^ 2)
        = ((∑ i : Fin n, ∑ j : Fin n, a i ^ 2 * b j ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n, a j ^ 2 * b i ^ 2)) -
            2 * ∑ i : Fin n, ∑ j : Fin n, (a i * b i) * (a j * b j) := by
          rw [h1, ← h3, h2]; ring
      _ = ∑ i : Fin n, ∑ j : Fin n,
            (a i ^ 2 * b j ^ 2 + a j ^ 2 * b i ^ 2 - 2 * ((a i * b i) * (a j * b j))) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ j : Fin n, (a i * b j - a j * b i) ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hnonneg : 0 ≤ 2 * ((∑ i : Fin n, a i ^ 2) * (∑ j : Fin n, b j ^ 2) -
      (∑ i : Fin n, a i * b i) ^ 2) := by
    rw [hid]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

/-- Dot product of a vector with itself is strictly positive iff the vector is nonzero over any
ordered ring (`[CommRing F] [LinearOrder F] [IsStrictOrderedRing F]`). -/
private theorem dotProduct_self_pos_of_ne_zero {F : Type*} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {iota : Type*} [Fintype iota] {x : iota → F} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  have hnonneg : ∀ i, 0 ≤ x i * x i := fun i => mul_self_nonneg (x i)
  have hex : ∃ i, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  exact lt_of_lt_of_le (mul_self_pos.mpr hi₀)
    (Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ i₀))

/-- Helper: symmetry `M^T = M` flips `x . (M *v y) = (M *v x) . y`. -/
private theorem dotProduct_mulVec_symm {F : Type*} [CommRing F] {iota : Type*} [Fintype iota]
    {M : Matrix iota iota F} (hM : M.IsSymm) (x y : iota → F) :
    x ⬝ᵥ (M *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  have hsym : M = Mᵀ := hM.symm
  conv_lhs => rw [hsym]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Helper: reindexing `IsSymmPSD` by an equivalence `e : alpha <-> beta`. -/
private theorem isSymmPSD_submatrix_equiv {F : Type*} [CommRing F] [PartialOrder F]
    {alpha beta : Type*} [Fintype alpha] [Fintype beta] (e : alpha ≃ beta)
    {M : Matrix beta beta F} (hM : IsSymmPSD M) :
    IsSymmPSD (M.submatrix e e) := by
  refine ⟨by ext i j; simpa using hM.1.apply (e i) (e j), fun x => ?_⟩
  have hdot : x ⬝ᵥ (M.submatrix e e *ᵥ x) =
      (fun y => x (e.symm y)) ⬝ᵥ (M *ᵥ fun y => x (e.symm y)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
    refine Fintype.sum_equiv e (fun i => x i * ∑ j, M (e i) (e j) * x j)
      (fun y => x (e.symm y) * ∑ z, M y z * x (e.symm z)) fun i => ?_
    simp only [Equiv.symm_apply_apply]
    congr 1
    exact Fintype.sum_equiv e (fun j => M (e i) (e j) * x j)
      (fun z => M (e i) z * x (e.symm z)) fun j => by simp
  rw [hdot]; exact hM.2 _

/-- Helper: trace of matrix product is invariant under `submatrix e e`. -/
private theorem submatrix_trace_mul {F : Type*} [CommRing F] {alpha beta : Type*}
    [Fintype alpha] [Fintype beta] (e : alpha ≃ beta) (A B : Matrix beta beta F) :
    (A.submatrix e e * B.submatrix e e).trace = (A * B).trace := by
  have hmul : A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e (fun x => A (e i) (e x) * B (e x) (e j))
      (fun x => A (e i) x * B x (e j)) fun _ => rfl
  rw [hmul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e (fun x => (A * B) (e x) (e x)) (fun x => (A * B) x x) fun _ => rfl

/-- Helper: trace of `(vecMulVec u u) * X` equals `u . (X *v u)`. -/
private theorem vecMulVec_trace_mul {F : Type*} [CommRing F] {iota : Type*} [Fintype iota]
    (u : iota → F) (X : Matrix iota iota F) :
    (Matrix.vecMulVec u u * X).trace = u ⬝ᵥ (X *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- Helper: expanding `(sum_i a_i * u_i) . (X *v sum_j a_j * u_j)` into Gram quadratic form. -/
private theorem quad_sum_basis {F : Type*} [CommRing F] {n k : ℕ}
    (u : Fin k → (Fin n → F)) (X : Matrix (Fin n) (Fin n) F) (a : Fin k → F) :
    (∑ i : Fin k, a i • u i) ⬝ᵥ (X *ᵥ ∑ j : Fin k, a j • u j) =
    a ⬝ᵥ ((Matrix.of fun i j => u i ⬝ᵥ (X *ᵥ u j)) *ᵥ a) := by
  symm
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  calc ∑ i : Fin k, a i * ∑ j : Fin k, (∑ x : Fin n, u i x * ∑ y : Fin n, X x y * u j y) * a j
      = ∑ i : Fin k, ∑ j : Fin k, ∑ x : Fin n, ∑ y : Fin n,
          (a i * u i x) * (X x y * (a j * u j y)) := by
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        calc a i * ((u i x * ∑ y : Fin n, X x y * u j y) * a j)
            = (a i * u i x * a j) * ∑ y : Fin n, X x y * u j y := by ring
          _ = ∑ y : Fin n, (a i * u i x * a j) * (X x y * u j y) := Finset.mul_sum _ _ _
          _ = ∑ y : Fin n, (a i * u i x) * (X x y * (a j * u j y)) :=
              Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ i : Fin k, ∑ j : Fin k,
          (a i * u i x) * (X x y * (a j * u j y)) := by
        calc ∑ i : Fin k, ∑ j : Fin k, ∑ x : Fin n, ∑ y : Fin n,
              (a i * u i x) * (X x y * (a j * u j y))
            = ∑ i : Fin k, ∑ x : Fin n, ∑ j : Fin k, ∑ y : Fin n,
                (a i * u i x) * (X x y * (a j * u j y)) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ x : Fin n, ∑ i : Fin k, ∑ j : Fin k, ∑ y : Fin n,
                (a i * u i x) * (X x y * (a j * u j y)) := Finset.sum_comm
          _ = ∑ x : Fin n, ∑ i : Fin k, ∑ y : Fin n, ∑ j : Fin k,
                (a i * u i x) * (X x y * (a j * u j y)) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ x : Fin n, ∑ y : Fin n, ∑ i : Fin k, ∑ j : Fin k,
                (a i * u i x) * (X x y * (a j * u j y)) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x : Fin n, (∑ i : Fin k, a i * u i x) *
          ∑ y : Fin n, X x y * ∑ j : Fin k, a j * u j y := by
        refine Finset.sum_congr rfl fun x _ => ?_
        calc ∑ y : Fin n, ∑ i : Fin k, ∑ j : Fin k, (a i * u i x) * (X x y * (a j * u j y))
            = ∑ i : Fin k, ∑ y : Fin n, ∑ j : Fin k, (a i * u i x) * (X x y * (a j * u j y)) :=
              Finset.sum_comm
          _ = ∑ i : Fin k, ∑ y : Fin n, (a i * u i x) * ∑ j : Fin k, X x y * (a j * u j y) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ =>
                (Finset.mul_sum _ _ _).symm
          _ = ∑ i : Fin k, (a i * u i x) * ∑ y : Fin n, ∑ j : Fin k, X x y * (a j * u j y) :=
              Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ i : Fin k, (a i * u i x) * ∑ y : Fin n, X x y * ∑ j : Fin k, a j * u j y :=
              Finset.sum_congr rfl fun i _ => congrArg ((a i * u i x) * ·)
                (Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm)
          _ = (∑ i : Fin k, a i * u i x) * ∑ y : Fin n, X x y * ∑ j : Fin k, a j * u j y :=
              (Finset.sum_mul _ _ _).symm

/-- If `M` is `IsSymmPD`, then there exists `eps > 0` with `IsSymmPSD (M - eps * I)`. -/
theorem isSymmPD_exists_lower_bound {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (hM : IsSymmPD M) :
    ∃ eps : F, 0 < eps ∧ IsSymmPSD (M - eps • (1 : Matrix (Fin n) (Fin n) F)) := by
  cases n with
  | zero =>
    exact ⟨1, one_pos, ⟨by ext i j; exact i.elim0, fun x => by simp⟩⟩
  | succ m =>
    have h2 : (2 : F) ≠ 0 := by norm_num
    obtain ⟨U, d, hU, hM_eq⟩ := symm_congruence_diagonal h2 M hM.1
    have hd_pos : ∀ i : Fin (m + 1), 0 < d i := by
      intro i
      let v : Fin (m + 1) → F := U⁻¹ *ᵥ Pi.single i (1 : F)
      have hUv : U *ᵥ v = Pi.single i (1 : F) := by
        simp only [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hU, Matrix.one_mulVec]
      have hv_ne : v ≠ 0 := fun hv0 => by
        have h0 : U *ᵥ v = 0 := by simp [hv0]
        rw [h0] at hUv; exact (zero_ne_one : (0 : F) ≠ 1) (by simpa using (congrFun hUv i).symm)
      have hcalc : v ⬝ᵥ (M *ᵥ v) = d i := by
        calc v ⬝ᵥ (M *ᵥ v)
            = v ⬝ᵥ ((Uᵀ * (Matrix.diagonal d * U)) *ᵥ v) := by rw [hM_eq, Matrix.mul_assoc]
          _ = v ⬝ᵥ (Uᵀ *ᵥ ((Matrix.diagonal d * U) *ᵥ v)) := by rw [← Matrix.mulVec_mulVec]
          _ = (U *ᵥ v) ⬝ᵥ (Matrix.diagonal d *ᵥ (U *ᵥ v)) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
          _ = Pi.single i (1 : F) ⬝ᵥ (Matrix.diagonal d *ᵥ Pi.single i (1 : F)) := by rw [hUv]
          _ = d i := by
              simp only [Matrix.mulVec_diagonal, dotProduct]
              rw [Finset.sum_eq_single i]
              · simp
              · intro x _ hxi; simp [hxi]
              · intro h; exact absurd (Finset.mem_univ i) h
      rw [← hcalc]; exact hM.2 v hv_ne
    let dMin : F := Finset.univ.inf' Finset.univ_nonempty d
    have hdMin_pos : 0 < dMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hd_pos i
    have hdMin_le : ∀ i, dMin ≤ d i := fun i => Finset.inf'_le d (Finset.mem_univ i)
    let C : F := 1 + ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (U⁻¹ i j) ^ 2
    have hC_ge_one : 1 ≤ C := by
      have hnonneg : 0 ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (U⁻¹ i j) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      linarith
    have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC_ge_one
    refine ⟨dMin / C, div_pos hdMin_pos hC_pos, ⟨?_, fun y => ?_⟩⟩
    · ext i j
      simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, hM.1.apply i j]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    · let x : Fin (m + 1) → F := U *ᵥ y
      have hy_eq : y = U⁻¹ *ᵥ x := by
        simp only [x, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U hU, Matrix.one_mulVec]
      have hquad : y ⬝ᵥ (M *ᵥ y) = ∑ i : Fin (m + 1), d i * x i ^ 2 := by
        calc y ⬝ᵥ (M *ᵥ y)
            = y ⬝ᵥ ((Uᵀ * (Matrix.diagonal d * U)) *ᵥ y) := by rw [hM_eq, Matrix.mul_assoc]
          _ = x ⬝ᵥ (Matrix.diagonal d *ᵥ x) := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
                ← Matrix.mulVec_mulVec]
          _ = ∑ i : Fin (m + 1), d i * x i ^ 2 := by
              simp only [dotProduct, Matrix.mulVec_diagonal]
              exact Finset.sum_congr rfl fun i _ => by ring
      have hy_norm : y ⬝ᵥ y ≤ C * (x ⬝ᵥ x) := by
        have hcoord : ∀ i : Fin (m + 1),
            y i ^ 2 ≤ (∑ j : Fin (m + 1), (U⁻¹ i j) ^ 2) * (x ⬝ᵥ x) := by
          intro i
          have hyi : y i = ∑ j : Fin (m + 1), U⁻¹ i j * x j := by
            simpa [Matrix.mulVec, dotProduct] using congrFun hy_eq i
          rw [hyi]
          calc (∑ j : Fin (m + 1), U⁻¹ i j * x j) ^ 2
              ≤ (∑ j : Fin (m + 1), (U⁻¹ i j) ^ 2) * (∑ j : Fin (m + 1), x j ^ 2) :=
                sum_mul_sq_le_sq_mul_sq_ring (fun j => U⁻¹ i j) x
            _ = (∑ j : Fin (m + 1), (U⁻¹ i j) ^ 2) * (x ⬝ᵥ x) := by simp only [dotProduct, sq]
        calc y ⬝ᵥ y = ∑ i : Fin (m + 1), y i ^ 2 := by simp only [dotProduct, sq]
          _ ≤ ∑ i : Fin (m + 1), (∑ j : Fin (m + 1), (U⁻¹ i j) ^ 2) * (x ⬝ᵥ x) :=
              Finset.sum_le_sum fun i _ => hcoord i
          _ = (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (U⁻¹ i j) ^ 2) * (x ⬝ᵥ x) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ C * (x ⬝ᵥ x) := by
              have hxx : 0 ≤ x ⬝ᵥ x := by
                simpa [dotProduct] using Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
              exact mul_le_mul_of_nonneg_right (by linarith) hxx
      have hM_ge : dMin * (x ⬝ᵥ x) ≤ y ⬝ᵥ (M *ᵥ y) := by
        rw [hquad]
        calc dMin * (x ⬝ᵥ x) = ∑ i : Fin (m + 1), dMin * x i ^ 2 := by
              simp only [dotProduct, sq, Finset.mul_sum]
          _ ≤ ∑ i : Fin (m + 1), d i * x i ^ 2 :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdMin_le i) (sq_nonneg _)
      have hC_bound : (dMin / C) * (y ⬝ᵥ y) ≤ dMin * (x ⬝ᵥ x) := by
        calc (dMin / C) * (y ⬝ᵥ y)
            ≤ (dMin / C) * (C * (x ⬝ᵥ x)) :=
              mul_le_mul_of_nonneg_left hy_norm (div_nonneg (le_of_lt hdMin_pos) (le_of_lt hC_pos))
          _ = dMin * (x ⬝ᵥ x) := by field_simp [ne_of_gt hC_pos]
      have hsub : y ⬝ᵥ ((M - (dMin / C) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F)) *ᵥ y) =
          y ⬝ᵥ (M *ᵥ y) - (dMin / C) * (y ⬝ᵥ y) := by
        calc y ⬝ᵥ ((M - (dMin / C) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F)) *ᵥ y)
            = ∑ i, y i * ((∑ j, M i j * y j) - (dMin / C) * y i) := by
              simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
                smul_eq_mul, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_zero,
                ite_mul, mul_one, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          _ = ∑ i, (y i * (∑ j, M i j * y j) - (dMin / C) * (y i * y i)) :=
              Finset.sum_congr rfl fun i _ => by ring
          _ = y ⬝ᵥ (M *ᵥ y) - (dMin / C) * (y ⬝ᵥ y) := by
              simp only [Finset.sum_sub_distrib, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [hsub]; linarith

/-- Root-free Gram-Schmidt orthonormalization: every submodule `S <= (Fin n -> F)` admits a
pairwise orthogonal nonzero basis of length `Module.finrank F S` spanning `S`, over any ordered
field `[Field F] [LinearOrder F] [IsStrictOrderedRing F]`. -/
theorem exists_ortho_basis_submodule {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (S : Submodule F (Fin n → F)) :
    ∃ u : Fin (Module.finrank F S) → (Fin n → F),
      (∀ i, u i ∈ S) ∧
      (∀ i, u i ≠ 0) ∧
      (∀ i j, i ≠ j → u i ⬝ᵥ u j = 0) ∧
      Submodule.span F (Set.range u) = S := by
  have hgen : ∀ (k : ℕ) (V : Submodule F (Fin n → F)), Module.finrank F V = k →
      ∃ u : Fin k → (Fin n → F),
        (∀ i, u i ∈ V) ∧ (∀ i, u i ≠ 0) ∧ (∀ i j, i ≠ j → u i ⬝ᵥ u j = 0) ∧
        Submodule.span F (Set.range u) = V := by
    intro k
    induction k with
    | zero =>
      intro V hV
      have hbot : V = ⊥ := by
        rw [eq_bot_iff]
        intro v hv
        by_contra hne
        have hli : LinearIndependent F (fun _ : Unit => (⟨v, hv⟩ : V)) := by
          rw [Fintype.linearIndependent_iff]
          intro c hc _
          have h0 : c () • v = 0 := by simpa using congrArg Subtype.val hc
          exact (smul_eq_zero.mp h0).resolve_right hne
        have h1 : 1 ≤ Module.finrank F V := by simpa using hli.fintype_card_le_finrank
        omega
      subst hbot
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
    | succ k ih =>
      intro V hV
      have hne_bot : V ≠ ⊥ := fun h => by subst h; simp at hV
      obtain ⟨w, hwV, hw0⟩ : ∃ w : Fin n → F, w ∈ V ∧ w ≠ 0 := by
        by_contra hall; push Not at hall; exact hne_bot (eq_bot_iff.mpr fun v hv => hall v hv)
      let V' : Submodule F (Fin n → F) :=
        { carrier := { v | v ∈ V ∧ w ⬝ᵥ v = 0 }
          add_mem' := fun ha hb => ⟨V.add_mem ha.1 hb.1, by simp [dotProduct_add, ha.2, hb.2]⟩
          zero_mem' := ⟨V.zero_mem, by simp⟩
          smul_mem' := fun c _ ha => ⟨V.smul_mem c ha.1, by simp [dotProduct_smul, ha.2]⟩ }
      have hww : w ⬝ᵥ w ≠ 0 := ne_of_gt (dotProduct_self_pos_of_ne_zero hw0)
      have hsup : V' ⊔ Submodule.span F {w} = V := by
        apply le_antisymm (sup_le (fun v hv => hv.1) (Submodule.span_le.mpr (by simpa using hwV)))
        intro v hv
        let c : F := (w ⬝ᵥ v) / (w ⬝ᵥ w)
        have hv' : v - c • w ∈ V' := by
          refine ⟨V.sub_mem hv (V.smul_mem c hwV), ?_⟩
          simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, c]
          rw [div_mul_cancel₀ _ hww, sub_self]
        rw [show v = (v - c • w) + c • w by abel]
        exact Submodule.add_mem_sup hv' (Submodule.smul_mem _ c (Submodule.subset_span rfl))
      have hdisj : Disjoint V' (Submodule.span F {w}) := by
        rw [disjoint_iff, eq_bot_iff]
        intro v ⟨hv1, hv2⟩
        rcases Submodule.mem_span_singleton.mp hv2 with ⟨c, rfl⟩
        have h0 : w ⬝ᵥ (c • w) = 0 := hv1.2
        rw [dotProduct_smul, smul_eq_mul, mul_eq_zero] at h0
        rcases h0 with hc | hww0
        · simp [hc]
        · exact absurd hww0 hww
      have hrk_sum := Submodule.finrank_sup_add_finrank_inf_eq V' (Submodule.span F {w})
      rw [hsup, hdisj.eq_bot, hV, finrank_span_singleton hw0] at hrk_sum
      have hV'_rk : Module.finrank F V' = k := by simpa using hrk_sum.symm
      obtain ⟨u', hu'V', hu'0, hu'ortho, hu'span⟩ := ih V' hV'_rk
      refine ⟨Fin.cons w u', ?_, ?_, ?_, ?_⟩
      · intro i; exact Fin.cases hwV (fun j => (hu'V' j).1) i
      · intro i; exact Fin.cases hw0 (fun j => hu'0 j) i
      · intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ b => exact (hu'V' b).2
        | succ a =>
          induction j using Fin.cases with
          | zero => rw [Fin.cons_succ, Fin.cons_zero, dotProduct_comm]; exact (hu'V' a).2
          | succ b => exact hu'ortho a b fun he => hij (congrArg Fin.succ he)
      · have hrange : Set.range (Fin.cons w u') = insert w (Set.range u') := by
          ext x
          simp only [Set.mem_range, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ,
            Set.mem_insert_iff, eq_comm]
        rw [hrange, Submodule.span_insert, hu'span, sup_comm]
        exact hsup
  exact hgen (Module.finrank F S) S rfl

/-- Orthogonal projector associated to a nonzero pairwise-orthogonal tuple `u : Fin m -> (iota -> F)`. -/
noncomputable def orthoProj {F : Type*} [Field F] {iota : Type*} [Fintype iota] {m : ℕ}
    (u : Fin m → (iota → F)) : Matrix iota iota F :=
  ∑ i : Fin m, (u i ⬝ᵥ u i)⁻¹ • Matrix.vecMulVec (u i) (u i)

/-- Every orthogonal projector `orthoProj u` is `IsSymmPSD`. -/
theorem orthoProj_isSymmPSD {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {iota : Type*} [Fintype iota] {m : ℕ} (u : Fin m → (iota → F)) :
    IsSymmPSD (orthoProj u) := by
  refine isSymmPSD_sum Finset.univ _ fun i _ => ?_
  have hnonneg : 0 ≤ (u i ⬝ᵥ u i)⁻¹ :=
    inv_nonneg.mpr (by simpa [dotProduct] using Finset.sum_nonneg fun x _ => mul_self_nonneg (u i x))
  exact (isSymmPSD_vecMulVec_self (u i)).smul hnonneg

/-- Helper: `orthoProj u *v u j = u j` when `u` is pairwise orthogonal and nonzero. -/
private theorem orthoProj_mulVec_basis {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {iota : Type*} [Fintype iota] {m : ℕ}
    {u : Fin m → (iota → F)} (hu0 : ∀ i, u i ≠ 0) (huo : ∀ i j, i ≠ j → u i ⬝ᵥ u j = 0)
    (j : Fin m) :
    orthoProj u *ᵥ u j = u j := by
  ext x
  simp only [orthoProj, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_mul]
  calc ∑ y : iota, ∑ i : Fin m, (u i ⬝ᵥ u i)⁻¹ * (u i x * u i y) * u j y
      = ∑ i : Fin m, ∑ y : iota, (u i ⬝ᵥ u i)⁻¹ * (u i x * u i y) * u j y := Finset.sum_comm
    _ = ∑ i : Fin m, ((u i ⬝ᵥ u i)⁻¹ * u i x) * (u i ⬝ᵥ u j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = ((u j ⬝ᵥ u j)⁻¹ * u j x) * (u j ⬝ᵥ u j) := by
        rw [Finset.sum_eq_single j]
        · intro i _ hij; rw [huo i j hij, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
    _ = u j x := by
        have hjj : u j ⬝ᵥ u j ≠ 0 := ne_of_gt (dotProduct_self_pos_of_ne_zero (hu0 j))
        rw [mul_assoc, mul_comm (u j x) _, ← mul_assoc, inv_mul_cancel₀ hjj, one_mul]

/-- Helper: `orthoProj u *v v` lies in `Submodule.span F (Set.range u)`. -/
private theorem orthoProj_mulVec_mem_span {F : Type*} [Field F] {iota : Type*} [Fintype iota]
    {m : ℕ} (u : Fin m → (iota → F)) (v : iota → F) :
    orthoProj u *ᵥ v ∈ Submodule.span F (Set.range u) := by
  have heq : orthoProj u *ᵥ v = ∑ i : Fin m, ((u i ⬝ᵥ u i)⁻¹ * (u i ⬝ᵥ v)) • u i := by
    ext x
    simp only [orthoProj, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
    calc ∑ y : iota, (∑ i : Fin m, (u i ⬝ᵥ u i)⁻¹ * (u i x * u i y)) * v y
        = ∑ y : iota, ∑ i : Fin m, (u i ⬝ᵥ u i)⁻¹ * (u i x * u i y) * v y :=
          Finset.sum_congr rfl fun y _ => Finset.sum_mul _ _ _
      _ = ∑ i : Fin m, ∑ y : iota, (u i ⬝ᵥ u i)⁻¹ * (u i x * u i y) * v y := Finset.sum_comm
      _ = ∑ i : Fin m, (u i ⬝ᵥ u i)⁻¹ * (∑ y : iota, u i y * v y) * u i x := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by ring
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Helper: projection, orthogonality, `(1 - P)` PSD, and trace of `orthoProj u`. -/
private theorem orthoProj_proj_props {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {iota : Type*} [Fintype iota] [DecidableEq iota] {m : ℕ} {u : Fin m → (iota → F)}
    (hu0 : ∀ i, u i ≠ 0) (huo : ∀ i j, i ≠ j → u i ⬝ᵥ u j = 0) :
    (∀ z ∈ Submodule.span F (Set.range u), orthoProj u *ᵥ z = z) ∧
    (∀ v : iota → F, ∀ z ∈ Submodule.span F (Set.range u), z ⬝ᵥ (v - orthoProj u *ᵥ v) = 0) ∧
    IsSymmPSD (1 - orthoProj u) ∧
    (orthoProj u).trace = (m : F) := by
  have hfix : ∀ z ∈ Submodule.span F (Set.range u), orthoProj u *ᵥ z = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact orthoProj_mulVec_basis hu0 huo j
    | zero => simp
    | add x y _ _ ihx ihy => rw [Matrix.mulVec_add, ihx, ihy]
    | smul c x _ ihx => rw [Matrix.mulVec_smul, ihx]
  have hortho : ∀ v : iota → F, ∀ z ∈ Submodule.span F (Set.range u),
      z ⬝ᵥ (v - orthoProj u *ᵥ v) = 0 := by
    intro v z hz
    rw [dotProduct_sub, dotProduct_mulVec_symm (orthoProj_isSymmPSD u).1 z v, hfix z hz, sub_self]
  have h1mP : IsSymmPSD (1 - orthoProj u) := by
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      simp only [Matrix.transpose_apply, Matrix.sub_apply, (orthoProj_isSymmPSD u).1.apply i j,
        Matrix.one_apply, eq_comm]
    · let r := v - orthoProj u *ᵥ v
      have hPr_0 : (orthoProj u *ᵥ v) ⬝ᵥ r = 0 := hortho v _ (orthoProj_mulVec_mem_span u v)
      have hv_split : v = orthoProj u *ᵥ v + r := by simp [r]
      have hquad : v ⬝ᵥ ((1 - orthoProj u) *ᵥ v) = r ⬝ᵥ r := by
        calc v ⬝ᵥ ((1 - orthoProj u) *ᵥ v)
            = v ⬝ᵥ r := by simp [r, Matrix.sub_mulVec]
          _ = (orthoProj u *ᵥ v + r) ⬝ᵥ r := by conv_lhs => rw [hv_split]
          _ = r ⬝ᵥ r := by rw [add_dotProduct, hPr_0, zero_add]
      rw [hquad]
      simpa [dotProduct] using Finset.sum_nonneg fun x _ => mul_self_nonneg (r x)
  have htr : (orthoProj u).trace = (m : F) := by
    calc (orthoProj u).trace
        = ∑ i : Fin m, ((u i ⬝ᵥ u i)⁻¹ • Matrix.vecMulVec (u i) (u i)).trace := by
          simp only [orthoProj, Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
          exact Finset.sum_comm
      _ = ∑ i : Fin m, (1 : F) := Finset.sum_congr rfl fun i _ => by
          have hii : u i ⬝ᵥ u i ≠ 0 := ne_of_gt (dotProduct_self_pos_of_ne_zero (hu0 i))
          have htr1 : ((u i ⬝ᵥ u i)⁻¹ • Matrix.vecMulVec (u i) (u i)).trace =
              (u i ⬝ᵥ u i)⁻¹ * (u i ⬝ᵥ u i) := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
              smul_eq_mul, dotProduct, Finset.mul_sum]
          rw [htr1, inv_mul_cancel₀ hii]
      _ = (m : F) := by simp
  exact ⟨hfix, hortho, h1mP, htr⟩

/-- SDP feasibility predicate `0 <= W <= I, tr(W) = d` for `W : Matrix iota iota F`. -/
def SdpFeasible {F : Type*} [CommRing F] [PartialOrder F]
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    (d : ℕ) (W : Matrix iota iota F) : Prop :=
  IsSymmPSD W ∧ IsSymmPSD (1 - W) ∧ W.trace = (d : F)

/-- Universal lower bound certificate `SdpMuLowerBound X d delta`:
every `SdpFeasible d W` satisfies `delta <= (W * X).trace`. -/
def SdpMuLowerBound {F : Type*} [CommRing F] [PartialOrder F]
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    (X : Matrix iota iota F) (d : ℕ) (delta : F) : Prop :=
  ∀ W : Matrix iota iota F, SdpFeasible d W → delta ≤ (W * X).trace

/-- Helper: reindexing `SdpFeasible d` along `e : Fin n <-> iota`. -/
private theorem sdpFeasible_submatrix_iff {F : Type*} [CommRing F] [PartialOrder F]
    {iota : Type*} [Fintype iota] [DecidableEq iota] {n d : ℕ}
    (e : Fin n ≃ iota) (W : Matrix iota iota F) :
    SdpFeasible d W ↔ SdpFeasible d (W.submatrix e e) := by
  have hsub_tr : (W.submatrix e e).trace = W.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e (fun x => W (e x) (e x)) (fun x => W x x) fun _ => rfl
  have h1m : (1 - W).submatrix e e = 1 - W.submatrix e e := by
    ext i j; simp [Matrix.one_apply, e.injective.eq_iff]
  constructor
  · rintro ⟨hW, h1mW, hWtr⟩
    exact ⟨isSymmPSD_submatrix_equiv e hW, by rw [← h1m]; exact isSymmPSD_submatrix_equiv e h1mW,
      by rw [hsub_tr, hWtr]⟩
  · rintro ⟨hW, h1mW, hWtr⟩
    have hW_rec : W = (W.submatrix e e).submatrix e.symm e.symm := by ext i j; simp
    have h1m_rec : 1 - W = (1 - W.submatrix e e).submatrix e.symm e.symm := by
      rw [← h1m]; ext i j; simp
    exact ⟨by rw [hW_rec]; exact isSymmPSD_submatrix_equiv e.symm hW,
      by rw [h1m_rec]; exact isSymmPSD_submatrix_equiv e.symm h1mW,
      by rw [← hsub_tr, hWtr]⟩

/-- **Corollary 4.3 (`cor4_3_sdp_weak_duality`):**
Any dual pair `(t, Z)` with `IsSymmPSD Z` and `IsSymmPSD (X - t * 1 + Z)` certifies
`SdpMuLowerBound X d (t * d - Z.trace)` over every ordered field `[Field F] [LinearOrder F]
[IsStrictOrderedRing F]`. -/
theorem cor4_3_sdp_weak_duality {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {X Z : Matrix iota iota F} {d : ℕ} {t : F}
    (hZ : IsSymmPSD Z) (hXZ : IsSymmPSD (X - t • (1 : Matrix iota iota F) + Z)) :
    SdpMuLowerBound X d (t * (d : F) - Z.trace) := by
  intro W ⟨hW, h1mW, hWtr⟩
  have h1 : 0 ≤ (W * (X - t • (1 : Matrix iota iota F) + Z)).trace :=
    isSymmPSD_trace_mul_nonneg hW hXZ
  have h2 : 0 ≤ ((1 - W) * Z).trace := isSymmPSD_trace_mul_nonneg h1mW hZ
  have htr1 : (W * (X - t • (1 : Matrix iota iota F) + Z)).trace =
      (W * X).trace - t * W.trace + (W * Z).trace := by
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  have htr2 : ((1 - W) * Z).trace = Z.trace - (W * Z).trace := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  rw [htr1, hWtr] at h1
  rw [htr2] at h2
  linarith

/-- Helper: for any `IsSymmPSD` matrix `X`, `y . (X *v y) = 0` iff `X *v y = 0`. -/
private theorem isSymmPSD_mulVec_eq_zero_of_dot_eq_zero {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {iota : Type*} [Fintype iota] {X : Matrix iota iota F}
    (hX : IsSymmPSD X) {y : iota → F} (hy : y ⬝ᵥ (X *ᵥ y) = 0) :
    X *ᵥ y = 0 := by
  by_contra hnz
  let z : iota → F := X *ᵥ y
  have hz_dot : 0 < z ⬝ᵥ z := dotProduct_self_pos_of_ne_zero hnz
  let b : F := z ⬝ᵥ (X *ᵥ z)
  have hb : 0 ≤ b := hX.2 z
  let t : F := -(z ⬝ᵥ z) / (b + 1)
  have hden : 0 < b + 1 := by linarith
  have hnonneg : 0 ≤ (y + t • z) ⬝ᵥ (X *ᵥ (y + t • z)) := hX.2 (y + t • z)
  have hzy : z ⬝ᵥ (X *ᵥ y) = z ⬝ᵥ z := rfl
  have hyz : y ⬝ᵥ (X *ᵥ z) = z ⬝ᵥ z := by
    rw [dotProduct_mulVec_symm hX.1 y z, dotProduct_comm]
  have hexp : (y + t • z) ⬝ᵥ (X *ᵥ (y + t • z)) = 2 * t * (z ⬝ᵥ z) + t ^ 2 * b := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hy, hyz, hzy]
    rw [show z ⬝ᵥ (X *ᵥ z) = b from rfl]
    ring
  rw [hexp] at hnonneg
  have hneg : 2 * t * (z ⬝ᵥ z) + t ^ 2 * b < 0 := by
    have hcalc : 2 * t * (z ⬝ᵥ z) + t ^ 2 * b = -((z ⬝ᵥ z) ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
      simp only [t]; field_simp [ne_of_gt hden]; ring
    rw [hcalc]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (pow_pos hz_dot 2) (by linarith)))
      (pow_pos hden 2)
  exact not_lt_of_ge hnonneg hneg

/-- **Lemma 4.1 (`lem4_1_rank_gt_iff_mu_pos`):**
For any `IsSymmPSD` matrix `X : Matrix iota iota F` over an ordered field `[Field F] [LinearOrder F]
[IsStrictOrderedRing F]` and any `r <= Fintype.card iota`,
`r < X.rank` if and only if there exists `delta > 0` with `SdpMuLowerBound X (card iota - r) delta`. -/
theorem lem4_1_rank_gt_iff_mu_pos {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {X : Matrix iota iota F} (hX : IsSymmPSD X) {r : ℕ} (hr : r ≤ Fintype.card iota) :
    r < X.rank ↔ ∃ delta : F, 0 < delta ∧ SdpMuLowerBound X (Fintype.card iota - r) delta := by
  classical
  let n : ℕ := Fintype.card iota
  let e : Fin n ≃ iota := (Fintype.equivFin iota).symm
  let X' : Matrix (Fin n) (Fin n) F := X.submatrix e e
  have hX' : IsSymmPSD X' := isSymmPSD_submatrix_equiv e hX
  have hX'_rk : X'.rank = X.rank := by
    have hsub : X = X'.submatrix e.symm e.symm := by ext I J; simp [X']
    conv_rhs => rw [hsub]
    exact (mat_rank_submatrix_equiv e X').symm
  constructor
  · intro hr_lt
    let R : Submodule F (Fin n → F) := LinearMap.range X'.mulVecLin
    have hR_rk : Module.finrank F R = X'.rank := rfl
    obtain ⟨u, huR, hu0, huo, huspan⟩ := exists_ortho_basis_submodule R
    let k : ℕ := Module.finrank F R
    have hk_gt : r < k := by change r < Module.finrank F R; rw [hR_rk, hX'_rk]; exact hr_lt
    let P : Matrix (Fin n) (Fin n) F := orthoProj u
    obtain ⟨_, hP_ortho, h1mP, hP_tr⟩ := orthoProj_proj_props hu0 huo
    let M : Matrix (Fin k) (Fin k) F := Matrix.of fun i j => u i ⬝ᵥ (X' *ᵥ u j)
    have hM : IsSymmPD M := by
      refine ⟨?_, fun c hc0 => ?_⟩
      · ext i j
        simp only [Matrix.transpose_apply, M, Matrix.of_apply]
        rw [dotProduct_mulVec_symm hX'.1, dotProduct_comm]
      · let z : Fin n → F := ∑ i : Fin k, c i • u i
        have hzR : z ∈ R := Submodule.sum_mem _ fun i _ => R.smul_mem (c i) (huR i)
        have hz0 : z ≠ 0 := by
          intro hz
          obtain ⟨i₀, hi₀⟩ : ∃ i₀, c i₀ ≠ 0 := by
            by_contra hall; push Not at hall; exact hc0 (funext hall)
          have hdot0 : u i₀ ⬝ᵥ z = 0 := by rw [hz]; simp
          have hdot_calc : u i₀ ⬝ᵥ z = c i₀ * (u i₀ ⬝ᵥ u i₀) := by
            simp only [z, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            rw [Finset.sum_comm, Finset.sum_eq_single i₀]
            · exact Finset.sum_congr rfl fun x _ => by ring
            · intro j _ hj
              have h0 : ∑ x : Fin n, u i₀ x * (c j * u j x) = c j * (u i₀ ⬝ᵥ u j) := by
                simp only [dotProduct, Finset.mul_sum]
                exact Finset.sum_congr rfl fun x _ => by ring
              rw [h0, huo i₀ j hj.symm, mul_zero]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          rw [hdot_calc, mul_eq_zero] at hdot0
          exact hdot0.elim hi₀ (ne_of_gt (dotProduct_self_pos_of_ne_zero (hu0 i₀)))
        have hXz0 : X' *ᵥ z ≠ 0 := by
          intro hXz
          obtain ⟨y, hy⟩ := hzR
          change X' *ᵥ y = z at hy
          have hdot0 : z ⬝ᵥ z = 0 := by
            calc z ⬝ᵥ z = (X' *ᵥ y) ⬝ᵥ z := by rw [← hy]
              _ = y ⬝ᵥ (X' *ᵥ z) := (dotProduct_mulVec_symm hX'.1 y z).symm
              _ = 0 := by rw [hXz]; simp
          exact ne_of_gt (dotProduct_self_pos_of_ne_zero hz0) hdot0
        have hz_pos : 0 < z ⬝ᵥ (X' *ᵥ z) :=
          (lt_or_eq_of_le (hX'.2 z)).resolve_right fun h =>
            hXz0 (isSymmPSD_mulVec_eq_zero_of_dot_eq_zero hX' h.symm)
        rwa [← quad_sum_basis u X' c]
    obtain ⟨eps, heps, hMeps⟩ := isSymmPD_exists_lower_bound M hM
    let normMax : F := 1 + ∑ i : Fin k, (u i ⬝ᵥ u i)
    have hnormMax_pos : 0 < normMax := by
      have hnonneg : 0 ≤ ∑ i : Fin k, (u i ⬝ᵥ u i) :=
        Finset.sum_nonneg fun i _ => le_of_lt (dotProduct_self_pos_of_ne_zero (hu0 i))
      linarith
    have hnorm_le : ∀ i : Fin k, u i ⬝ᵥ u i ≤ normMax := fun i => by
      have h1 := Finset.single_le_sum (f := fun j => u j ⬝ᵥ u j)
        (fun j _ => le_of_lt (dotProduct_self_pos_of_ne_zero (hu0 j))) (Finset.mem_univ i)
      linarith
    let delta : F := eps / normMax
    have hdelta_pos : 0 < delta := div_pos heps hnormMax_pos
    have hX'_ge_P : IsSymmPSD (X' - delta • P) := by
      refine ⟨?_, fun v => ?_⟩
      · ext i j
        simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
          hX'.1.apply i j]
        have hp : P j i = P i j := (orthoProj_isSymmPSD u).1.apply i j
        rw [hp]
      · let rVec : Fin n → F := v - P *ᵥ v
        have hXr : X' *ᵥ rVec = 0 := by
          apply isSymmPSD_mulVec_eq_zero_of_dot_eq_zero hX'
          have hmem : X' *ᵥ rVec ∈ Submodule.span F (Set.range u) := huspan.symm ▸ ⟨rVec, rfl⟩
          rw [dotProduct_comm]; exact hP_ortho v (X' *ᵥ rVec) hmem
        have hXv_eq : v ⬝ᵥ (X' *ᵥ v) = (P *ᵥ v) ⬝ᵥ (X' *ᵥ (P *ᵥ v)) := by
          have hv_split : v = P *ᵥ v + rVec := by simp [rVec]
          calc v ⬝ᵥ (X' *ᵥ v)
              = (P *ᵥ v + rVec) ⬝ᵥ (X' *ᵥ (P *ᵥ v + rVec)) := by conv_lhs => rw [hv_split]
            _ = (P *ᵥ v + rVec) ⬝ᵥ (X' *ᵥ (P *ᵥ v)) := by rw [Matrix.mulVec_add, hXr, add_zero]
            _ = (P *ᵥ v) ⬝ᵥ (X' *ᵥ (P *ᵥ v)) + rVec ⬝ᵥ (X' *ᵥ (P *ᵥ v)) := add_dotProduct _ _ _
            _ = (P *ᵥ v) ⬝ᵥ (X' *ᵥ (P *ᵥ v)) := by
                have hmem : X' *ᵥ (P *ᵥ v) ∈ Submodule.span F (Set.range u) :=
                  huspan.symm ▸ ⟨P *ᵥ v, rfl⟩
                rw [dotProduct_comm rVec _, hP_ortho v _ hmem, add_zero]
        let a : Fin k → F := fun i => (u i ⬝ᵥ u i)⁻¹ * (u i ⬝ᵥ v)
        have hPv_eq : P *ᵥ v = ∑ i : Fin k, a i • u i := by
          ext x
          simp only [P, orthoProj, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
            Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, a]
          calc ∑ y : Fin n, (∑ i : Fin k, (u i ⬝ᵥ u i)⁻¹ * (u i x * u i y)) * v y
              = ∑ y : Fin n, ∑ i : Fin k, (u i ⬝ᵥ u i)⁻¹ * (u i x * u i y) * v y :=
                Finset.sum_congr rfl fun y _ => Finset.sum_mul _ _ _
            _ = ∑ i : Fin k, ∑ y : Fin n, (u i ⬝ᵥ u i)⁻¹ * (u i x * u i y) * v y := Finset.sum_comm
            _ = ∑ i : Fin k, ((u i ⬝ᵥ u i)⁻¹ * (∑ y : Fin n, u i y * v y)) * u i x := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun y _ => by ring
        have hPv_quad : (P *ᵥ v) ⬝ᵥ (X' *ᵥ (P *ᵥ v)) = a ⬝ᵥ (M *ᵥ a) := by
          rw [hPv_eq]; exact quad_sum_basis u X' a
        have hMeps_a : eps * (a ⬝ᵥ a) ≤ a ⬝ᵥ (M *ᵥ a) := by
          have ha := hMeps.2 a
          have hsub_a : a ⬝ᵥ ((M - eps • (1 : Matrix (Fin k) (Fin k) F)) *ᵥ a) =
              a ⬝ᵥ (M *ᵥ a) - eps * (a ⬝ᵥ a) := by
            calc a ⬝ᵥ ((M - eps • (1 : Matrix (Fin k) (Fin k) F)) *ᵥ a)
                = ∑ i, a i * ((∑ j, M i j * a j) - eps * a i) := by
                  simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
                    smul_eq_mul, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib, mul_ite,
                    mul_zero, ite_mul, mul_one, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
                    ↓reduceIte]
              _ = ∑ i, (a i * (∑ j, M i j * a j) - eps * (a i * a i)) :=
                  Finset.sum_congr rfl fun i _ => by ring
              _ = a ⬝ᵥ (M *ᵥ a) - eps * (a ⬝ᵥ a) := by
                  simp only [Finset.sum_sub_distrib, dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [hsub_a] at ha; linarith
        have hPv_dot : v ⬝ᵥ (P *ᵥ v) = ∑ i : Fin k, a i ^ 2 * (u i ⬝ᵥ u i) := by
          have hvP_eq : v ⬝ᵥ (P *ᵥ v) = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
            calc v ⬝ᵥ (P *ᵥ v) = (P *ᵥ v + rVec) ⬝ᵥ (P *ᵥ v) := by
                  conv_lhs => arg 1; rw [show v = P *ᵥ v + rVec by simp [rVec]]
              _ = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
                  rw [add_dotProduct, dotProduct_comm rVec,
                    hP_ortho v (P *ᵥ v) (orthoProj_mulVec_mem_span u v), add_zero]
          rw [hvP_eq, hPv_eq]
          simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          calc ∑ x : Fin n, (∑ i : Fin k, a i * u i x) * (∑ j : Fin k, a j * u j x)
              = ∑ i : Fin k, ∑ j : Fin k, a i * a j * (u i ⬝ᵥ u j) := by
                rw [Finset.sum_congr rfl fun x _ => Finset.sum_mul _ _ _, Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _, Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                simp only [dotProduct, Finset.mul_sum]
                exact Finset.sum_congr rfl fun x _ => by ring
            _ = ∑ i : Fin k, a i ^ 2 * (u i ⬝ᵥ u i) :=
                Finset.sum_congr rfl fun i _ => by
                  rw [Finset.sum_eq_single i]
                  · ring
                  · intro j _ hij; rw [huo i j hij.symm, mul_zero]
                  · intro h; exact absurd (Finset.mem_univ i) h
        have hdelta_le : delta * (v ⬝ᵥ (P *ᵥ v)) ≤ eps * (a ⬝ᵥ a) := by
          rw [hPv_dot]
          calc delta * ∑ i : Fin k, a i ^ 2 * (u i ⬝ᵥ u i)
              = ∑ i : Fin k, a i ^ 2 * (delta * (u i ⬝ᵥ u i)) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
            _ ≤ ∑ i : Fin k, a i ^ 2 * eps :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
                  calc delta * (u i ⬝ᵥ u i) = eps * ((u i ⬝ᵥ u i) / normMax) := by
                        simp only [delta]; ring
                    _ ≤ eps * 1 := mul_le_mul_of_nonneg_left
                          ((div_le_one hnormMax_pos).mpr (hnorm_le i)) (le_of_lt heps)
                    _ = eps := mul_one eps) (sq_nonneg _)
            _ = eps * (a ⬝ᵥ a) := by
                simp only [dotProduct, sq, Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring
        have hsub : v ⬝ᵥ ((X' - delta • P) *ᵥ v) = v ⬝ᵥ (X' *ᵥ v) - delta * (v ⬝ᵥ (P *ᵥ v)) := by
          calc v ⬝ᵥ ((X' - delta • P) *ᵥ v)
              = ∑ x, (v x * (∑ y, X' x y * v y) - delta * (v x * ∑ y, P x y * v y)) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
                  smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
                rw [mul_sub]
                congr 1
                calc v x * ∑ y, delta * P x y * v y
                    = ∑ y, v x * (delta * P x y * v y) := Finset.mul_sum _ _ _
                  _ = ∑ y, delta * (v x * (P x y * v y)) :=
                      Finset.sum_congr rfl fun y _ => by ring
                  _ = delta * ∑ y, v x * (P x y * v y) := (Finset.mul_sum _ _ _).symm
                  _ = delta * (v x * ∑ y, P x y * v y) :=
                      congrArg (delta * ·) (Finset.mul_sum _ _ _).symm
            _ = v ⬝ᵥ (X' *ᵥ v) - delta * (v ⬝ᵥ (P *ᵥ v)) := by
                simp only [Finset.sum_sub_distrib, dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [hsub, hXv_eq, hPv_quad]; linarith
    refine ⟨delta, hdelta_pos, fun W hW => ?_⟩
    let W' : Matrix (Fin n) (Fin n) F := W.submatrix e e
    obtain ⟨hW'_psd, h1mW'_psd, hW'_tr⟩ := (sdpFeasible_submatrix_iff e W).mp hW
    rw [← submatrix_trace_mul e W X]
    have hWP_ge : 0 ≤ (W' * (X' - delta • P)).trace := isSymmPSD_trace_mul_nonneg hW'_psd hX'_ge_P
    have h1W1P : 0 ≤ ((1 - W') * (1 - P)).trace := isSymmPSD_trace_mul_nonneg h1mW'_psd h1mP
    have htr_sub1 : (W' * (X' - delta • P)).trace = (W' * X').trace - delta * (W' * P).trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have htr_sub2 : ((1 - W') * (1 - P)).trace = (n : F) - W'.trace - P.trace + (W' * P).trace := by
      calc ((1 - W') * (1 - P)).trace
          = ((1 : Matrix (Fin n) (Fin n) F) - W' - P + W' * P).trace := by
            congr 1; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
        _ = (1 : Matrix (Fin n) (Fin n) F).trace - W'.trace - P.trace + (W' * P).trace := by
            simp only [Matrix.trace_add, Matrix.trace_sub]
        _ = (n : F) - W'.trace - P.trace + (W' * P).trace := by
            simp only [Matrix.trace_one, Fintype.card_fin]
    rw [htr_sub1] at hWP_ge
    rw [htr_sub2, hW'_tr, hP_tr, Nat.cast_sub hr] at h1W1P
    have hk_sub : (1 : F) ≤ (k : F) - (r : F) := by
      have hcast : ((r + 1 : ℕ) : F) ≤ (k : F) := Nat.cast_le.mpr hk_gt
      push_cast at hcast; linarith
    have hWP_tr_ge : 1 ≤ (W' * P).trace := by linarith
    have hdelta_le : delta ≤ delta * (W' * P).trace := by
      calc delta = delta * 1 := (mul_one delta).symm
        _ ≤ delta * (W' * P).trace := mul_le_mul_of_nonneg_left hWP_tr_ge (le_of_lt hdelta_pos)
    linarith
  · rintro ⟨delta, hdelta, hmu⟩
    by_contra hle; push Not at hle
    let K : Submodule F (Fin n → F) := LinearMap.ker X'.mulVecLin
    have hK_rk : Module.finrank F K + X'.rank = n := by
      have hrk := LinearMap.finrank_range_add_finrank_ker X'.mulVecLin
      rw [add_comm] at hrk
      simpa [K, Matrix.rank] using hrk
    have hK_ge : n - r ≤ Module.finrank F K := by rw [hX'_rk] at hK_rk; omega
    obtain ⟨v, hvK, hv0, hvo, _⟩ := exists_ortho_basis_submodule K
    let d : ℕ := n - r
    let vSub : Fin d → (Fin n → F) := fun i => v ⟨i.val, lt_of_lt_of_le i.isLt hK_ge⟩
    have hvSub0 : ∀ i, vSub i ≠ 0 := fun i => hv0 _
    have hvSub_o : ∀ i j, i ≠ j → vSub i ⬝ᵥ vSub j = 0 := fun i j hij =>
      hvo _ _ fun h => hij (Fin.ext (congrArg (Fin.val : Fin (Module.finrank F K) → ℕ) h))
    let W' : Matrix (Fin n) (Fin n) F := orthoProj vSub
    obtain ⟨_, _, h1mW', hW'_tr⟩ := orthoProj_proj_props hvSub0 hvSub_o
    have hW'_feas : SdpFeasible d W' := ⟨orthoProj_isSymmPSD vSub, h1mW', hW'_tr⟩
    let W : Matrix iota iota F := W'.submatrix e.symm e.symm
    have hW'_eq : W' = W.submatrix e e := by ext i j; simp [W]
    have hW_feas : SdpFeasible d W := (sdpFeasible_submatrix_iff e W).mpr (by rwa [← hW'_eq])
    have htr_zero : (W * X).trace = 0 := by
      rw [← submatrix_trace_mul e W X, ← hW'_eq]
      calc (W' * X').trace
          = ∑ i : Fin d, ((vSub i ⬝ᵥ vSub i)⁻¹ • Matrix.vecMulVec (vSub i) (vSub i) * X').trace := by
            simp only [W', orthoProj, Finset.sum_mul, Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
            exact Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero fun i _ => by
            have hker : X' *ᵥ vSub i = 0 := LinearMap.mem_ker.mp (hvK _)
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, vecMulVec_trace_mul, hker]
            simp
    have hbad := hmu W hW_feas
    rw [htr_zero] at hbad
    exact not_lt_of_ge hbad hdelta

/-- Variational SDP quantity `muSdp X d = inf { tr(W X) | SdpFeasible d W }` over `R`. -/
noncomputable def muSdp {iota : Type*} [Fintype iota] [DecidableEq iota]
    (X : Matrix iota iota ℝ) (d : ℕ) : ℝ :=
  sInf { v : ℝ | ∃ W : Matrix iota iota ℝ, SdpFeasible d W ∧ v = (W * X).trace }

/-- Variational orthonormal-frame quantity `muVar X d = inf { sum_i u_i . (X *v u_i) }` over `R`. -/
noncomputable def muVar {iota : Type*} [Fintype iota] [DecidableEq iota]
    (X : Matrix iota iota ℝ) (d : ℕ) : ℝ :=
  sInf { v : ℝ | ∃ u : Fin d → (iota → ℝ),
    (∀ i, u i ⬝ᵥ u i = 1) ∧ (∀ i j, i ≠ j → u i ⬝ᵥ u j = 0) ∧
    v = ∑ i : Fin d, u i ⬝ᵥ (X *ᵥ u i) }

/-- Helper: every entry of `W` with `0 <= W <= I` satisfies `|W i j| <= 1`. -/
private theorem sdpFeasible_entry_abs_le_one {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {iota : Type*} [Fintype iota] [DecidableEq iota]
    {W : Matrix iota iota F} (hW : IsSymmPSD W) (h1mW : IsSymmPSD (1 - W)) (i j : iota) :
    |W i j| ≤ 1 := by
  have hdiag_le : ∀ k : iota, W k k ≤ 1 := fun k => by
    have hd := h1mW.diag_nonneg k; simp only [Matrix.sub_apply, Matrix.one_apply_eq] at hd; linarith
  have hadd := hW.2 (Pi.single i (1 : F) + Pi.single j 1)
  have hsub := hW.2 (Pi.single i (1 : F) - Pi.single j 1)
  have hsym : W j i = W i j := hW.1.apply i j
  have hexp_add : (Pi.single i (1 : F) + Pi.single j 1) ⬝ᵥ
      (W *ᵥ (Pi.single i 1 + Pi.single j 1)) = W i i + W j j + 2 * W i j := by
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply, add_mul, mul_add,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsym]; ring
  have hexp_sub : (Pi.single i (1 : F) - Pi.single j 1) ⬝ᵥ
      (W *ᵥ (Pi.single i 1 - Pi.single j 1)) = W i i + W j j - 2 * W i j := by
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Pi.single_apply, sub_mul, mul_sub,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsym]; ring
  rw [hexp_add] at hadd
  rw [hexp_sub] at hsub
  have hi := hdiag_le i; have hj := hdiag_le j
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Helper: `{ (W * X).trace | SdpFeasible d W }` is bounded below over `R`. -/
private theorem sdpFeasible_trace_bddBelow {iota : Type*} [Fintype iota] [DecidableEq iota]
    (X : Matrix iota iota ℝ) (d : ℕ) :
    BddBelow { v : ℝ | ∃ W : Matrix iota iota ℝ, SdpFeasible d W ∧ v = (W * X).trace } := by
  refine ⟨-(∑ i : iota, ∑ j : iota, |X j i|), ?_⟩
  rintro _ ⟨W, ⟨hW, h1mW, _⟩, rfl⟩
  have htr : (W * X).trace = ∑ i : iota, ∑ j : iota, W i j * X j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [htr]
  have hterm : ∀ i j : iota, -|X j i| ≤ W i j * X j i := fun i j => by
    have h1 : |W i j * X j i| ≤ 1 * |X j i| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (sdpFeasible_entry_abs_le_one hW h1mW i j) (abs_nonneg _)
    linarith [(abs_le.mp h1).1]
  calc -(∑ i : iota, ∑ j : iota, |X j i|) = ∑ i : iota, ∑ j : iota, -|X j i| := by
        simp [Finset.sum_neg_distrib]
    _ ≤ ∑ i : iota, ∑ j : iota, W i j * X j i :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j

/-- Helper: `{ (W * X).trace | SdpFeasible d W }` is nonempty whenever `d <= Fintype.card iota`. -/
private theorem sdpFeasible_nonempty {iota : Type*} [Fintype iota] [DecidableEq iota]
    (X : Matrix iota iota ℝ) {d : ℕ} (hd : d ≤ Fintype.card iota) :
    { v : ℝ | ∃ W : Matrix iota iota ℝ, SdpFeasible d W ∧ v = (W * X).trace }.Nonempty := by
  let e : iota ≃ Fin (Fintype.card iota) := Fintype.equivFin iota
  let W : Matrix iota iota ℝ := Matrix.diagonal fun i => if (e i).val < d then 1 else 0
  refine ⟨(W * X).trace, W, ⟨isSymmPSD_diagonal fun i => by split_ifs <;> norm_num, ?_, ?_⟩, rfl⟩
  · have h1m : 1 - W = Matrix.diagonal fun i => if (e i).val < d then 0 else 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, W]
        split_ifs <;> norm_num
      · simp [W, hij]
    rw [h1m]; exact isSymmPSD_diagonal fun i => by split_ifs <;> norm_num
  · calc W.trace = ∑ i : iota, if (e i).val < d then (1 : ℝ) else 0 := by simp [W, Matrix.trace]
      _ = ∑ j : Fin (Fintype.card iota), if j.val < d then (1 : ℝ) else 0 :=
          Fintype.sum_equiv e _ _ fun _ => rfl
      _ = (d : ℝ) := by
          have hcard : (Finset.univ.filter fun j : Fin (Fintype.card iota) => j.val < d).card = d := by
            have hbi : (Finset.univ.filter fun j : Fin (Fintype.card iota) => j.val < d).card =
                (Finset.univ : Finset (Fin d)).card := by
              refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a _ b _ hab
                exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) hab)
              · intro x _
                exact ⟨⟨x.val, lt_of_lt_of_le x.isLt hd⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, Fin.ext rfl⟩
            simpa using hbi
          simp [Finset.sum_boole, hcard]

/-- Spectral-theorem-free compactness proof over `R`: every real symmetric matrix on `Fin n` admits
a sorted orthonormal eigenbasis `(u, lam)` directly from finite-dimensional compactness. -/
private theorem real_symm_orthonormal_decomp {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : X.IsSymm) :
    ∃ (u : Fin n → (Fin n → ℝ)) (lam : Fin n → ℝ),
      (∀ i, u i ⬝ᵥ u i = 1) ∧ (∀ i j, i ≠ j → u i ⬝ᵥ u j = 0) ∧
      (∀ i, X *ᵥ u i = lam i • u i) ∧ (∀ i j, i ≤ j → lam i ≤ lam j) := by
  have hgen : ∀ (m : ℕ) (V : Submodule ℝ (Fin n → ℝ)), Module.finrank ℝ V = m →
      (∀ v ∈ V, X *ᵥ v ∈ V) →
      ∃ (u : Fin m → (Fin n → ℝ)) (lam : Fin m → ℝ),
        (∀ i, u i ∈ V) ∧ (∀ i, u i ⬝ᵥ u i = 1) ∧ (∀ i j, i ≠ j → u i ⬝ᵥ u j = 0) ∧
        (∀ i, X *ᵥ u i = lam i • u i) ∧ (∀ i j, i ≤ j → lam i ≤ lam j) ∧
        Submodule.span ℝ (Set.range u) = V := by
    intro m
    induction m with
    | zero =>
      intro V hV _
      have hbot : V = ⊥ := by
        rw [eq_bot_iff]; intro v hv; by_contra hne
        have hli : LinearIndependent ℝ (fun _ : Unit => (⟨v, hv⟩ : V)) := by
          rw [Fintype.linearIndependent_iff]; intro c hc _
          have h0 : c () • v = 0 := by simpa using congrArg Subtype.val hc
          exact (smul_eq_zero.mp h0).resolve_right hne
        have h1 : 1 ≤ Module.finrank ℝ V := by simpa using hli.fintype_card_le_finrank
        omega
      subst hbot
      exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, by simp⟩
    | succ m ih =>
      intro V hV hV_inv
      have hne_bot : V ≠ ⊥ := fun h => by subst h; simp at hV
      obtain ⟨w, hwV, hw0⟩ : ∃ w : Fin n → ℝ, w ∈ V ∧ w ≠ 0 := by
        by_contra hall; push Not at hall; exact hne_bot (eq_bot_iff.mpr fun v hv => hall v hv)
      obtain ⟨q, hqV, hq0, hqo, hqspan⟩ := exists_ortho_basis_submodule V
      let projDiff : (Fin n → ℝ) → (Fin n → ℝ) := fun v => v - orthoProj q *ᵥ v
      have hV_closed : IsClosed (V : Set (Fin n → ℝ)) := by
        have hfix := (orthoProj_proj_props hq0 hqo).1
        have hset : (V : Set (Fin n → ℝ)) = projDiff ⁻¹' {(0 : Fin n → ℝ)} := by
          ext v; simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff, projDiff]
          constructor
          · intro hv; rw [hfix v (hqspan.symm ▸ hv), sub_self]
          · intro h0
            have hv_mem : orthoProj q *ᵥ v ∈ Submodule.span ℝ (Set.range q) :=
              orthoProj_mulVec_mem_span q v
            rw [hqspan] at hv_mem
            rwa [sub_eq_zero.mp h0]
        have hcont : Continuous projDiff :=
          continuous_id.sub (continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
            continuous_const.mul (continuous_apply j))
        rw [hset]; exact isClosed_singleton.preimage hcont
      let K : Set (Fin n → ℝ) := (V : Set (Fin n → ℝ)) ∩ ((fun v : Fin n → ℝ => v ⬝ᵥ v) ⁻¹' {1})
      have hK_closed : IsClosed K :=
        hV_closed.inter (isClosed_singleton.preimage
          (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).mul (continuous_apply i)))
      have hK_sub : K ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1 := by
        intro v hv i _
        have hle : v i ^ 2 ≤ 1 := by
          rw [← hv.2, sq]
          exact Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
        exact abs_le.mp (by nlinarith [abs_nonneg (v i), sq_abs (v i)])
      have hK_compact : IsCompact K :=
        (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hK_closed hK_sub
      have hK_ne : K.Nonempty := by
        have hww : 0 < w ⬝ᵥ w := dotProduct_self_pos_of_ne_zero hw0
        have hsqrt_pos : 0 < Real.sqrt (w ⬝ᵥ w) := Real.sqrt_pos.mpr hww
        have hsq : Real.sqrt (w ⬝ᵥ w) * Real.sqrt (w ⬝ᵥ w) = w ⬝ᵥ w :=
          Real.mul_self_sqrt (le_of_lt hww)
        refine ⟨(Real.sqrt (w ⬝ᵥ w))⁻¹ • w, V.smul_mem _ hwV, ?_⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, dotProduct_smul, smul_dotProduct,
          smul_eq_mul]
        field_simp [ne_of_gt hsqrt_pos]
        rw [sq, hsq]
      have hf_cont : Continuous fun v : Fin n → ℝ => v ⬝ᵥ (X *ᵥ v) := by
        have hmul : Continuous fun v : Fin n → ℝ => X *ᵥ v :=
          continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
            continuous_const.mul (continuous_apply j)
        exact continuous_finsetSum Finset.univ fun i _ =>
          (continuous_apply i).mul ((continuous_apply i).comp hmul)
      obtain ⟨v₀, hv₀K, hv₀Min⟩ := hK_compact.exists_isMinOn hK_ne hf_cont.continuousOn
      have hv₀V : v₀ ∈ V := hv₀K.1
      have hv₀_dot : v₀ ⬝ᵥ v₀ = 1 := hv₀K.2
      have hv₀0 : v₀ ≠ 0 := fun h => by rw [h] at hv₀_dot; simp at hv₀_dot
      let lam₀ : ℝ := v₀ ⬝ᵥ (X *ᵥ v₀)
      have hbound_all : ∀ v ∈ V, lam₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (X *ᵥ v) := by
        intro v hv
        by_cases hvz : v = 0
        · subst hvz; simp
        · have hvv : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hvz
          let r := Real.sqrt (v ⬝ᵥ v)
          have hr_pos : 0 < r := Real.sqrt_pos.mpr hvv
          have hsq : r * r = v ⬝ᵥ v := Real.mul_self_sqrt (le_of_lt hvv)
          have hvK : (r⁻¹ • v) ∈ K := by
            refine ⟨V.smul_mem r⁻¹ hv, ?_⟩
            simp only [Set.mem_preimage, Set.mem_singleton_iff, dotProduct_smul, smul_dotProduct,
              smul_eq_mul, r]
            field_simp [ne_of_gt hr_pos]
            rw [sq]; exact hsq.symm
          have hmin : lam₀ ≤ (r⁻¹ • v) ⬝ᵥ (X *ᵥ (r⁻¹ • v)) := hv₀Min hvK
          have hexp : (r⁻¹ • v) ⬝ᵥ (X *ᵥ (r⁻¹ • v)) = (v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ (X *ᵥ v)) := by
            simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
            rw [← mul_assoc, ← mul_inv, hsq]
          rw [hexp] at hmin
          calc lam₀ * (v ⬝ᵥ v) ≤ ((v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ (X *ᵥ v))) * (v ⬝ᵥ v) :=
                mul_le_mul_of_nonneg_right hmin (le_of_lt hvv)
            _ = v ⬝ᵥ (X *ᵥ v) := by field_simp [ne_of_gt hvv]
      have hX_v₀ : X *ᵥ v₀ = lam₀ • v₀ := by
        let z : Fin n → ℝ := X *ᵥ v₀ - lam₀ • v₀
        have hzV : z ∈ V := V.sub_mem (hV_inv v₀ hv₀V) (V.smul_mem lam₀ hv₀V)
        have hv₀z : v₀ ⬝ᵥ z = 0 := by
          simp only [z, dotProduct_sub, dotProduct_smul, smul_eq_mul, hv₀_dot, mul_one]; exact sub_self _
        have hortho_y : ∀ y ∈ V, v₀ ⬝ᵥ y = 0 → y ⬝ᵥ (X *ᵥ v₀) = 0 := by
          intro y hyV hy0
          let a : ℝ := y ⬝ᵥ (X *ᵥ v₀)
          let b : ℝ := y ⬝ᵥ (X *ᵥ y) - lam₀ * (y ⬝ᵥ y)
          have hquad : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * b := fun t => by
            have hle := hbound_all (v₀ + t • y) (V.add_mem hv₀V (V.smul_mem t hyV))
            have hyXv₀ : v₀ ⬝ᵥ (X *ᵥ y) = a := by rw [dotProduct_mulVec_symm hX, dotProduct_comm]
            have hdiag_dot : v₀ ⬝ᵥ (X *ᵥ v₀) = lam₀ := rfl
            have ha_dot : y ⬝ᵥ (X *ᵥ v₀) = a := rfl
            have hy0' : y ⬝ᵥ v₀ = 0 := by rw [dotProduct_comm, hy0]
            have h1 : (v₀ + t • y) ⬝ᵥ (v₀ + t • y) = 1 + t ^ 2 * (y ⬝ᵥ y) := by
              simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
                smul_eq_mul, hv₀_dot, hy0, hy0']; ring
            have h2 : (v₀ + t • y) ⬝ᵥ (X *ᵥ (v₀ + t • y)) =
                lam₀ + 2 * t * a + t ^ 2 * (y ⬝ᵥ (X *ᵥ y)) := by
              simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
                smul_dotProduct, dotProduct_smul, smul_eq_mul, hyXv₀, hdiag_dot, ha_dot]; ring
            rw [h1, h2] at hle; linarith
          by_contra ha0
          let t : ℝ := -a / (|b| + 1)
          have hden : 0 < |b| + 1 := by linarith [abs_nonneg b]
          have hneg : 2 * t * a + t ^ 2 * b < 0 := by
            have hcalc : 2 * t * a + t ^ 2 * b = -(a ^ 2 * (2 * (|b| + 1) - b)) / (|b| + 1) ^ 2 := by
              simp only [t]; field_simp [ne_of_gt hden]; ring
            rw [hcalc]
            have hb_le : b ≤ |b| := le_abs_self b
            exact div_neg_of_neg_of_pos
              (neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero ha0) (by linarith))) (pow_pos hden 2)
          exact not_lt_of_ge (hquad t) hneg
        have hzz : z ⬝ᵥ z = 0 := by
          have hzX : z ⬝ᵥ (X *ᵥ v₀) = 0 := hortho_y z hzV hv₀z
          have hzv₀ : z ⬝ᵥ v₀ = 0 := by rw [dotProduct_comm, hv₀z]
          simp only [z, dotProduct_sub, dotProduct_smul, smul_eq_mul, hzX, hzv₀, mul_zero, sub_zero]
        have hz0 : z = 0 := by
          by_contra hnz; exact ne_of_gt (dotProduct_self_pos_of_ne_zero hnz) hzz
        exact sub_eq_zero.mp hz0
      let V' : Submodule ℝ (Fin n → ℝ) :=
        { carrier := { v | v ∈ V ∧ v₀ ⬝ᵥ v = 0 }
          add_mem' := fun ha hb => ⟨V.add_mem ha.1 hb.1, by simp [dotProduct_add, ha.2, hb.2]⟩
          zero_mem' := ⟨V.zero_mem, by simp⟩
          smul_mem' := fun c _ ha => ⟨V.smul_mem c ha.1, by simp [dotProduct_smul, ha.2]⟩ }
      have hsup : V' ⊔ Submodule.span ℝ {v₀} = V := by
        apply le_antisymm (sup_le (fun v hv => hv.1) (Submodule.span_le.mpr (by simpa using hv₀V)))
        intro v hv
        let c := v₀ ⬝ᵥ v
        have hv' : v - c • v₀ ∈ V' := ⟨V.sub_mem hv (V.smul_mem c hv₀V), by
          simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hv₀_dot, mul_one, c]; exact sub_self _⟩
        rw [show v = (v - c • v₀) + c • v₀ by abel]
        exact Submodule.add_mem_sup hv' (Submodule.smul_mem _ c (Submodule.subset_span rfl))
      have hdisj : Disjoint V' (Submodule.span ℝ {v₀}) := by
        rw [disjoint_iff, eq_bot_iff]; intro v ⟨hv1, hv2⟩
        rcases Submodule.mem_span_singleton.mp hv2 with ⟨c, rfl⟩
        have h0 : v₀ ⬝ᵥ (c • v₀) = 0 := hv1.2
        rw [dotProduct_smul, smul_eq_mul, hv₀_dot, mul_one] at h0; simp [h0]
      have hV'_rk : Module.finrank ℝ V' = m := by
        have hrk := Submodule.finrank_sup_add_finrank_inf_eq V' (Submodule.span ℝ {v₀})
        rw [hsup, hdisj.eq_bot, hV, finrank_span_singleton hv₀0] at hrk; simpa using hrk.symm
      have hV'_inv : ∀ v ∈ V', X *ᵥ v ∈ V' := fun v hv => ⟨hV_inv v hv.1, by
        rw [dotProduct_mulVec_symm hX, hX_v₀, smul_dotProduct, smul_eq_mul, hv.2, mul_zero]⟩
      obtain ⟨u', lam', hu'V', hu'dot, hu'o, hu'eig, hu'mono, hu'span⟩ := ih V' hV'_rk hV'_inv
      refine ⟨Fin.cons v₀ u', Fin.cons lam₀ lam', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; exact Fin.cases hv₀V (fun j => (hu'V' j).1) i
      · intro i; exact Fin.cases hv₀_dot (fun j => hu'dot j) i
      · intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ b => exact (hu'V' b).2
        | succ a =>
          induction j using Fin.cases with
          | zero => rw [Fin.cons_succ, Fin.cons_zero, dotProduct_comm]; exact (hu'V' a).2
          | succ b => exact hu'o a b fun he => hij (congrArg Fin.succ he)
      · intro i; exact Fin.cases hX_v₀ (fun j => hu'eig j) i
      · intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact le_rfl
          | succ b =>
            have h1 := hbound_all (u' b) (hu'V' b).1
            rwa [hu'dot b, mul_one, hu'eig b, dotProduct_smul, smul_eq_mul, hu'dot b, mul_one] at h1
        | succ a =>
          induction j using Fin.cases with
          | zero => exact absurd hij (Nat.not_lt_zero _)
          | succ b => exact hu'mono a b (Fin.succ_le_succ_iff.mp hij)
      · have hrange : Set.range (Fin.cons v₀ u') = insert v₀ (Set.range u') := by
          ext x
          simp only [Set.mem_range, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ,
            Set.mem_insert_iff, eq_comm]
        rw [hrange, Submodule.span_insert, hu'span, sup_comm]; exact hsup
  obtain ⟨u, lam, _, hudot, huo, hueig, humono, _⟩ :=
    hgen n ⊤ (by simp) (fun _ _ => Submodule.mem_top)
  exact ⟨u, lam, hudot, huo, hueig, humono⟩

/-- **Proposition 4.2 (`prop4_2_mu_variational_sdp`):**
Over `R`, for every symmetric matrix `X` and `d <= Fintype.card iota`, the SDP infimum `muSdp X d`
equals the variational orthonormal-frame infimum `muVar X d` (and both are attained). -/
theorem prop4_2_mu_variational_sdp {iota : Type*} [Fintype iota] [DecidableEq iota]
    {X : Matrix iota iota ℝ} (hX : X.IsSymm) {d : ℕ} (hd : d ≤ Fintype.card iota) :
    muSdp X d = muVar X d := by
  classical
  let n : ℕ := Fintype.card iota
  let e : Fin n ≃ iota := (Fintype.equivFin iota).symm
  let X' : Matrix (Fin n) (Fin n) ℝ := X.submatrix e e
  have hX' : X'.IsSymm := by ext i j; simpa [X'] using hX.apply (e i) (e j)
  obtain ⟨u, lam, hudot, huo, hueig, humono⟩ := real_symm_orthonormal_decomp X' hX'
  let target : ℝ := ∑ i : Fin d, lam ⟨i.val, lt_of_lt_of_le i.isLt hd⟩
  let uIota : Fin d → (iota → ℝ) := fun i x => u ⟨i.val, lt_of_lt_of_le i.isLt hd⟩ (e.symm x)
  have huIota_dot : ∀ i, uIota i ⬝ᵥ uIota i = 1 := fun i => by
    have hdot : uIota i ⬝ᵥ uIota i =
        u ⟨i.val, lt_of_lt_of_le i.isLt hd⟩ ⬝ᵥ u ⟨i.val, lt_of_lt_of_le i.isLt hd⟩ := by
      simp only [dotProduct, uIota]
      exact (Fintype.sum_equiv e (fun j => u _ j * u _ j)
        (fun x => u _ (e.symm x) * u _ (e.symm x)) fun _ => by simp).symm
    rw [hdot, hudot]
  have huIota_o : ∀ i j, i ≠ j → uIota i ⬝ᵥ uIota j = 0 := fun i j hij => by
    have hdot : uIota i ⬝ᵥ uIota j =
        u ⟨i.val, lt_of_lt_of_le i.isLt hd⟩ ⬝ᵥ u ⟨j.val, lt_of_lt_of_le j.isLt hd⟩ := by
      simp only [dotProduct, uIota]
      exact (Fintype.sum_equiv e _ _ fun _ => by simp).symm
    rw [hdot]
    exact huo _ _ fun h => hij (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
  have huIota_val : (∑ i : Fin d, uIota i ⬝ᵥ (X *ᵥ uIota i)) = target := by
    refine Finset.sum_congr rfl fun i _ => ?_
    let idx : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hd⟩
    have hdot : uIota i ⬝ᵥ (X *ᵥ uIota i) = u idx ⬝ᵥ (X' *ᵥ u idx) := by
      simp only [dotProduct, Matrix.mulVec, uIota, X', Matrix.submatrix_apply]
      refine (Fintype.sum_equiv e (fun k => u idx k * ∑ l, X (e k) (e l) * u idx l)
        (fun x => u idx (e.symm x) * ∑ y, X x y * u idx (e.symm y)) fun k => ?_).symm
      simp only [Equiv.symm_apply_apply]
      congr 1
      exact Fintype.sum_equiv e (fun l => X (e k) (e l) * u idx l)
        (fun y => X (e k) y * u idx (e.symm y)) fun l => by simp
    rw [hdot, hueig idx, dotProduct_smul, smul_eq_mul, hudot idx, mul_one]
  have hSdp_ge_target : ∀ W : Matrix iota iota ℝ, SdpFeasible d W → target ≤ (W * X).trace := by
    intro W hW_feas
    let W' : Matrix (Fin n) (Fin n) ℝ := W.submatrix e e
    obtain ⟨hW'_psd, h1mW'_psd, hW'_tr⟩ := (sdpFeasible_submatrix_iff e W).mp hW_feas
    have hli : LinearIndependent ℝ u := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have h0 : u i ⬝ᵥ (∑ j : Fin n, c j • u j) = 0 := by rw [hc]; simp
      simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul] at h0
      rw [Finset.sum_eq_single i] at h0
      · simpa [hudot i] using h0
      · intro l _ hli'; rw [huo i l hli'.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have htop_eq : Submodule.span ℝ (Set.range u) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin]; simp)
    have hP_id : ∑ i : Fin n, Matrix.vecMulVec (u i) (u i) = 1 := by
      have hu0 : ∀ i, u i ≠ 0 := fun i h => by have := hudot i; rw [h] at this; simp at this
      have hfix := (orthoProj_proj_props hu0 huo).1
      have hP_one : orthoProj u = 1 := by
        ext i j
        let ej : Fin n → ℝ := Pi.single j (1 : ℝ)
        have hcol : orthoProj u *ᵥ ej = ej := hfix _ (htop_eq ▸ Submodule.mem_top)
        calc orthoProj u i j = orthoProj u i j * ej j := by
              dsimp only [ej]; rw [Pi.single_eq_same, mul_one]
          _ = ∑ x, orthoProj u i x * ej x := by
              symm
              refine Finset.sum_eq_single j (fun x _ hxj => ?_) (fun h => absurd (Finset.mem_univ j) h)
              dsimp only [ej]; rw [Pi.single_eq_of_ne hxj, mul_zero]
          _ = (orthoProj u *ᵥ ej) i := rfl
          _ = ej i := congrFun hcol i
          _ = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
              dsimp only [ej]; rw [Matrix.one_apply, Pi.single_apply]
      calc ∑ i : Fin n, Matrix.vecMulVec (u i) (u i)
          = orthoProj u := by simp only [orthoProj]; exact Finset.sum_congr rfl fun i _ => by simp [hudot i]
        _ = 1 := hP_one
    have hX'_eq : X' = ∑ i : Fin n, lam i • Matrix.vecMulVec (u i) (u i) := by
      ext i j
      have hcol : ∀ k : Fin n,
          (∑ l : Fin n, lam l • Matrix.vecMulVec (u l) (u l)) *ᵥ u k = X' *ᵥ u k := fun k => by
        rw [hueig k]; ext a
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, smul_eq_mul, Pi.smul_apply]
        calc ∑ b : Fin n, (∑ l : Fin n, lam l * (u l a * u l b)) * u k b
            = ∑ l : Fin n, lam l * u l a * (u l ⬝ᵥ u k) := by
              rw [Finset.sum_congr rfl fun b _ => Finset.sum_mul _ _ _, Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          _ = lam k * u k a := by
              rw [Finset.sum_eq_single k]
              · simp [hudot k]
              · intro l _ hlk; rw [huo l k hlk, mul_zero]
              · intro h; exact absurd (Finset.mem_univ k) h
      let ej : Fin n → ℝ := Pi.single j (1 : ℝ)
      have hev : (∑ l : Fin n, lam l • Matrix.vecMulVec (u l) (u l)) *ᵥ ej = X' *ᵥ ej := by
        have hmem : ej ∈ Submodule.span ℝ (Set.range u) := htop_eq ▸ Submodule.mem_top
        refine Submodule.span_induction (p := fun z _ =>
          (∑ l : Fin n, lam l • Matrix.vecMulVec (u l) (u l)) *ᵥ z = X' *ᵥ z)
          (fun z hz => by obtain ⟨k, rfl⟩ := hz; exact hcol k)
          (by simp) (fun a b _ _ iha ihb => by simp only [Matrix.mulVec_add, iha, ihb])
          (fun c a _ iha => by simp only [Matrix.mulVec_smul, iha]) hmem
      calc X' i j = X' i j * ej j := by dsimp only [ej]; rw [Pi.single_eq_same, mul_one]
        _ = ∑ x, X' i x * ej x := by
            symm
            refine Finset.sum_eq_single j (fun x _ hxj => ?_) (fun h => absurd (Finset.mem_univ j) h)
            dsimp only [ej]; rw [Pi.single_eq_of_ne hxj, mul_zero]
        _ = (X' *ᵥ ej) i := rfl
        _ = ((∑ l : Fin n, lam l • Matrix.vecMulVec (u l) (u l)) *ᵥ ej) i := (congrFun hev i).symm
        _ = ∑ x, (∑ l : Fin n, lam l • Matrix.vecMulVec (u l) (u l)) i x * ej x := rfl
        _ = (∑ l : Fin n, lam l • Matrix.vecMulVec (u l) (u l)) i j * ej j := by
            refine Finset.sum_eq_single j (fun x _ hxj => ?_) (fun h => absurd (Finset.mem_univ j) h)
            dsimp only [ej]; rw [Pi.single_eq_of_ne hxj, mul_zero]
        _ = (∑ l : Fin n, lam l • Matrix.vecMulVec (u l) (u l)) i j := by
            dsimp only [ej]; rw [Pi.single_eq_same, mul_one]
    let alpha : Fin n → ℝ := fun i => u i ⬝ᵥ (W' *ᵥ u i)
    have halpha_bounds : ∀ i, 0 ≤ alpha i ∧ alpha i ≤ 1 := fun i => by
      have h0 : 0 ≤ u i ⬝ᵥ (W' *ᵥ u i) := hW'_psd.2 (u i)
      have h1 : 0 ≤ u i ⬝ᵥ ((1 - W') *ᵥ u i) := h1mW'_psd.2 (u i)
      simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hudot i] at h1
      exact ⟨h0, by linarith⟩
    have halpha_sum : (∑ i : Fin n, alpha i) = (d : ℝ) := by
      have h1 : (∑ i : Fin n, alpha i) = W'.trace := by
        calc ∑ i : Fin n, alpha i
            = ∑ i : Fin n, (Matrix.vecMulVec (u i) (u i) * W').trace :=
              Finset.sum_congr rfl fun i _ => (vecMulVec_trace_mul (u i) W').symm
          _ = ((∑ i : Fin n, Matrix.vecMulVec (u i) (u i)) * W').trace := by
              rw [Matrix.sum_mul]
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
              exact Finset.sum_comm
          _ = (1 * W').trace := by rw [hP_id]
          _ = W'.trace := by rw [Matrix.one_mul]
      rw [h1, hW'_tr]
    have hWX'_eq : (W' * X').trace = ∑ i : Fin n, lam i * alpha i := by
      rw [hX'_eq, Matrix.mul_sum]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply,
        Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
      calc ∑ x : Fin n, ∑ i : Fin n, lam i * (W' * Matrix.vecMulVec (u i) (u i)) x x
          = ∑ i : Fin n, lam i * (W' * Matrix.vecMulVec (u i) (u i)).trace := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]; rfl
        _ = ∑ i : Fin n, lam i * (Matrix.vecMulVec (u i) (u i) * W').trace :=
            Finset.sum_congr rfl fun i _ => by rw [Matrix.trace_mul_comm]
        _ = ∑ i : Fin n, lam i * alpha i :=
            Finset.sum_congr rfl fun i _ => by rw [vecMulVec_trace_mul]
    rw [← submatrix_trace_mul e W X, hWX'_eq]
    cases d with
    | zero =>
      have hall0 : ∀ i : Fin n, alpha i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => (halpha_bounds j).1).mp
          (by simpa using halpha_sum) i (Finset.mem_univ i)
      simp [target, hall0]
    | succ d' =>
      let mu : ℝ := lam ⟨d', by omega⟩
      let Slt : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < d' + 1
      have hSlt_sum : (∑ i ∈ Slt, lam i) = target :=
        Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ hab => Fin.ext (congrArg (Fin.val : Fin (d' + 1) → ℕ) hab))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hd⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      have hdiff : (∑ i : Fin n, lam i * alpha i) - ∑ i ∈ Slt, lam i =
          (∑ i ∈ Slt, (mu - lam i) * (1 - alpha i)) +
          (∑ i ∈ Finset.univ \ Slt, (lam i - mu) * alpha i) := by
        have hpart1 : ∑ i : Fin n, lam i * alpha i =
            (∑ i ∈ Slt, lam i * alpha i) + ∑ i ∈ Finset.univ \ Slt, lam i * alpha i := by
          rw [← Finset.sum_sdiff (Finset.subset_univ Slt), add_comm]
        have hpart2 : (∑ i : Fin n, alpha i) =
            (∑ i ∈ Slt, alpha i) + ∑ i ∈ Finset.univ \ Slt, alpha i := by
          rw [← Finset.sum_sdiff (Finset.subset_univ Slt), add_comm]
        have hcard : (Slt.card : ℝ) = ((d' + 1 : ℕ) : ℝ) := by
          have hc : Slt.card = (Finset.univ : Finset (Fin (d' + 1))).card :=
            Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ hab => Fin.ext (congrArg (Fin.val : Fin (d' + 1) → ℕ) hab))
              (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hd⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
          simp at hc; simp [hc]
        have hbal : (∑ i ∈ Finset.univ \ Slt, mu * alpha i) - (∑ i ∈ Slt, mu * (1 - alpha i)) = 0 := by
          have h1 : ∑ i ∈ Finset.univ \ Slt, mu * alpha i = mu * ∑ i ∈ Finset.univ \ Slt, alpha i :=
            (Finset.mul_sum _ _ _).symm
          have h2 : ∑ i ∈ Slt, mu * (1 - alpha i) = mu * ((Slt.card : ℝ) - ∑ i ∈ Slt, alpha i) := by
            simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
              ← Finset.mul_sum]; ring
          rw [h1, h2, hcard, ← halpha_sum, hpart2]; ring
        have hs1 : ∑ i ∈ Slt, (mu - lam i) * (1 - alpha i) =
            (∑ i ∈ Slt, mu * (1 - alpha i)) - (∑ i ∈ Slt, lam i) + (∑ i ∈ Slt, lam i * alpha i) := by
          simp only [sub_mul, mul_sub, mul_one, Finset.sum_sub_distrib]; ring
        have hs2 : ∑ i ∈ Finset.univ \ Slt, (lam i - mu) * alpha i =
            (∑ i ∈ Finset.univ \ Slt, lam i * alpha i) - ∑ i ∈ Finset.univ \ Slt, mu * alpha i := by
          simp only [sub_mul, Finset.sum_sub_distrib]
        rw [hpart1]; linarith
      have hnonneg1 : 0 ≤ ∑ i ∈ Slt, (mu - lam i) * (1 - alpha i) :=
        Finset.sum_nonneg fun i hi => mul_nonneg
          (sub_nonneg.mpr (humono i ⟨d', by omega⟩ (Nat.le_of_lt_succ (Finset.mem_filter.mp hi).2)))
          (sub_nonneg.mpr (halpha_bounds i).2)
      have hnonneg2 : 0 ≤ ∑ i ∈ Finset.univ \ Slt, (lam i - mu) * alpha i :=
        Finset.sum_nonneg fun i hi => by
          have hnot : ¬ (i.val < d' + 1) := fun hlt =>
            (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          exact mul_nonneg (sub_nonneg.mpr (humono ⟨d', by omega⟩ i (show d' ≤ i.val by omega)))
            (halpha_bounds i).1
      rw [← hSlt_sum]; linarith
  have hVar_ge_Sdp : ∀ u' : Fin d → (iota → ℝ),
      (∀ i, u' i ⬝ᵥ u' i = 1) → (∀ i j, i ≠ j → u' i ⬝ᵥ u' j = 0) →
      muSdp X d ≤ ∑ i : Fin d, u' i ⬝ᵥ (X *ᵥ u' i) := by
    intro u' hu'1 hu'o
    let W' : Matrix iota iota ℝ := orthoProj u'
    have hu'0 : ∀ i, u' i ≠ 0 := fun i h => by have := hu'1 i; rw [h] at this; simp at this
    obtain ⟨_, _, h1mW', hW'tr⟩ := orthoProj_proj_props hu'0 hu'o
    have htr_val : (W' * X).trace = ∑ i : Fin d, u' i ⬝ᵥ (X *ᵥ u' i) := by
      calc (W' * X).trace
          = ∑ i : Fin d, ((u' i ⬝ᵥ u' i)⁻¹ • Matrix.vecMulVec (u' i) (u' i) * X).trace := by
            simp only [W', orthoProj, Finset.sum_mul, Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
            exact Finset.sum_comm
        _ = ∑ i : Fin d, u' i ⬝ᵥ (X *ᵥ u' i) := Finset.sum_congr rfl fun i _ => by
            rw [hu'1 i, inv_one, one_smul, vecMulVec_trace_mul]
    rw [← htr_val]
    exact csInf_le (sdpFeasible_trace_bddBelow X d) ⟨W', ⟨orthoProj_isSymmPSD u', h1mW', hW'tr⟩, rfl⟩
  have hmuSdp_eq : muSdp X d = target :=
    le_antisymm (le_trans (hVar_ge_Sdp uIota huIota_dot huIota_o) (le_of_eq huIota_val))
      (le_csInf (sdpFeasible_nonempty X hd) (by rintro v ⟨W, hW, rfl⟩; exact hSdp_ge_target W hW))
  have hVar_bdd : BddBelow { v : ℝ | ∃ u : Fin d → (iota → ℝ),
      (∀ i, u i ⬝ᵥ u i = 1) ∧ (∀ i j, i ≠ j → u i ⬝ᵥ u j = 0) ∧
      v = ∑ i : Fin d, u i ⬝ᵥ (X *ᵥ u i) } :=
    ⟨muSdp X d, by rintro _ ⟨u', hu'1, hu'o, rfl⟩; exact hVar_ge_Sdp u' hu'1 hu'o⟩
  have hmuVar_eq : muVar X d = target :=
    le_antisymm (huIota_val ▸ csInf_le hVar_bdd ⟨uIota, huIota_dot, huIota_o, rfl⟩)
      (hmuSdp_eq ▸ le_csInf ⟨target, uIota, huIota_dot, huIota_o, huIota_val.symm⟩
        (by rintro _ ⟨u', hu'1, hu'o, rfl⟩; exact hVar_ge_Sdp u' hu'1 hu'o))
  exact hmuSdp_eq.trans hmuVar_eq.symm

/-- **Corollary 4.4 (`cor4_4_mu_concave`):**
`muSdp _ d` is concave and superadditive over `R` whenever `d <= Fintype.card iota`. -/
theorem cor4_4_mu_concave {iota : Type*} [Fintype iota] [DecidableEq iota]
    {d : ℕ} (hd : d ≤ Fintype.card iota) (X Y : Matrix iota iota ℝ) {theta : ℝ}
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) :
    (1 - theta) * muSdp X d + theta * muSdp Y d ≤ muSdp ((1 - theta) • X + theta • Y) d := by
  have hsmul : ∀ (c : ℝ) (M : Matrix iota iota ℝ), 0 ≤ c → c * muSdp M d ≤ muSdp (c • M) d := by
    intro c M hc
    refine le_csInf (sdpFeasible_nonempty (c • M) hd) ?_
    rintro _ ⟨W, hW, rfl⟩
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (csInf_le (sdpFeasible_trace_bddBelow M d) ⟨W, hW, rfl⟩) hc
  have hadd : ∀ A B : Matrix iota iota ℝ, muSdp A d + muSdp B d ≤ muSdp (A + B) d := by
    intro A B
    refine le_csInf (sdpFeasible_nonempty (A + B) hd) ?_
    rintro _ ⟨W, hW, rfl⟩
    rw [Matrix.mul_add, Matrix.trace_add]
    exact add_le_add (csInf_le (sdpFeasible_trace_bddBelow A d) ⟨W, hW, rfl⟩)
      (csInf_le (sdpFeasible_trace_bddBelow B d) ⟨W, hW, rfl⟩)
  calc (1 - theta) * muSdp X d + theta * muSdp Y d
      ≤ muSdp ((1 - theta) • X) d + muSdp (theta • Y) d :=
        add_le_add (hsmul (1 - theta) X (by linarith)) (hsmul theta Y ht0)
    _ ≤ muSdp ((1 - theta) • X + theta • Y) d := hadd _ _

/-- Concavity of `muSdp _ d` over finite convex combinations `sum_i w_i * Y_i`. -/
theorem cor4_4_mu_concave_fin {iota : Type*} [Fintype iota] [DecidableEq iota]
    {d : ℕ} (hd : d ≤ Fintype.card iota) {m : ℕ}
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (Y : Fin m → Matrix iota iota ℝ) :
    (∑ i : Fin m, w i * muSdp (Y i) d) ≤ muSdp (∑ i : Fin m, w i • Y i) d := by
  refine le_csInf (sdpFeasible_nonempty (∑ i : Fin m, w i • Y i) hd) ?_
  rintro _ ⟨W, hW, rfl⟩
  have htr : (W * ∑ i : Fin m, w i • Y i).trace = ∑ i : Fin m, w i * (W * Y i).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply,
      Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [htr]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (csInf_le (sdpFeasible_trace_bddBelow (Y i) d) ⟨W, hW, rfl⟩) (hw i)

/-- Finite convex hull membership: `X` is a convex combination of `Y : Fin m -> alpha`. -/
def InFiniteConvHull (F : Type*) [CommRing F] [PartialOrder F] {alpha : Type*}
    [AddCommMonoid alpha] [Module F alpha]
    (X : alpha) (m : ℕ) (Y : Fin m → alpha) : Prop :=
  ∃ w : Fin m → F, (∀ i, 0 ≤ w i) ∧ (∑ i : Fin m, w i) = 1 ∧ X = ∑ i : Fin m, w i • Y i

/-- **Theorem 4.5 (`thm4_5_concave_min_rank_lower_bound`):**
If `f` is superadditive-concave on `IsSymmPSD` matrices and certifies
`IsSymmPSD M -> 0 < f M -> r < M.rank`, then every `X` in `InFiniteConvHull R _ m Y` with
`0 < f (Y i)` satisfies `r < X.rank`. -/
theorem thm4_5_concave_min_rank_lower_bound {iota : Type*} [Fintype iota] [DecidableEq iota]
    {r m : ℕ} {Y : Fin m → Matrix iota iota ℝ} {X : Matrix iota iota ℝ}
    (hY_psd : ∀ i, IsSymmPSD (Y i))
    (hHull : InFiniteConvHull ℝ X m Y)
    (f : Matrix iota iota ℝ → ℝ)
    (hf_conv : ∀ (w : Fin m → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∑ i : Fin m, w i * f (Y i)) ≤ f (∑ i : Fin m, w i • Y i))
    (hf_rank : ∀ M : Matrix iota iota ℝ, IsSymmPSD M → 0 < f M → r < M.rank)
    (hf_pos : ∀ i : Fin m, 0 < f (Y i)) :
    r < X.rank := by
  rcases hHull with ⟨w, hw0, hw1, rfl⟩
  have hX_psd : IsSymmPSD (∑ i : Fin m, w i • Y i) :=
    isSymmPSD_sum Finset.univ (fun i => w i • Y i) fun i _ => (hY_psd i).smul (hw0 i)
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    simp at hw1
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  let fMin : ℝ := Finset.univ.inf' hne fun i => f (Y i)
  have hfMin_pos : 0 < fMin := (Finset.lt_inf'_iff hne).mpr fun i _ => hf_pos i
  have hf_sum : fMin ≤ ∑ i : Fin m, w i * f (Y i) := by
    calc fMin = (∑ i : Fin m, w i) * fMin := by rw [hw1, one_mul]
      _ = ∑ i : Fin m, w i * fMin := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin m, w i * f (Y i) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) (hw0 i)
  exact hf_rank _ hX_psd (lt_of_lt_of_le hfMin_pos (le_trans hf_sum (hf_conv w hw0 hw1)))

/-- Rank of a block-diagonal matrix `fromBlocks A 0 0 B` over any field `K` equals
`A.rank + B.rank`. -/
theorem rank_fromBlocks_diag {K : Type*} [Field K] {iota kappa : Type*}
    [Fintype iota] [Fintype kappa]
    (A : Matrix iota iota K) (B : Matrix kappa kappa K) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let M : Matrix (iota ⊕ kappa) (iota ⊕ kappa) K := Matrix.fromBlocks A 0 0 B
  have hsplit : ∀ v : iota ⊕ kappa → K,
      M *ᵥ v = Sum.elim (A *ᵥ (v ∘ Sum.inl)) (B *ᵥ (v ∘ Sum.inr)) := fun v => by
    ext x
    cases x <;> simp only [M, Matrix.mulVec, dotProduct, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, Function.comp_apply]
  let φ : (LinearMap.range A.mulVecLin × LinearMap.range B.mulVecLin) →ₗ[K]
      LinearMap.range M.mulVecLin :=
    { toFun := fun ⟨x, z⟩ =>
        ⟨Sum.elim x.1 z.1, by
          obtain ⟨vx, hvx⟩ := x.2
          obtain ⟨vz, hvz⟩ := z.2
          refine ⟨Sum.elim vx vz, ?_⟩
          rw [Matrix.mulVecLin_apply, hsplit]
          have h1 : Sum.elim vx vz ∘ Sum.inl = vx := by ext i; rfl
          have h2 : Sum.elim vx vz ∘ Sum.inr = vz := by ext j; rfl
          rw [h1, h2, ← Matrix.mulVecLin_apply A vx, ← Matrix.mulVecLin_apply B vz, hvx, hvz]⟩
      map_add' := fun a b => by apply Subtype.ext; ext x; cases x <;> rfl
      map_smul' := fun c a => by apply Subtype.ext; ext x; cases x <;> rfl }
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b hab => ?_, fun ⟨y, v, hv⟩ => ?_⟩
    · have hval := congrArg Subtype.val hab
      ext x
      · exact congrFun hval (Sum.inl x)
      · exact congrFun hval (Sum.inr x)
    · refine ⟨(⟨y ∘ Sum.inl, v ∘ Sum.inl, by
          ext i; exact (congrFun (hv.symm.trans (hsplit v)) (Sum.inl i)).symm⟩,
        ⟨y ∘ Sum.inr, v ∘ Sum.inr, by
          ext j; exact (congrFun (hv.symm.trans (hsplit v)) (Sum.inr j)).symm⟩), ?_⟩
      apply Subtype.ext; ext x; cases x <;> rfl
  calc M.rank = Module.finrank K (LinearMap.range M.mulVecLin) := rfl
    _ = Module.finrank K (LinearMap.range A.mulVecLin × LinearMap.range B.mulVecLin) :=
        (LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ hbij)).symm
    _ = A.rank + B.rank := Module.finrank_prod

/-- Scaling a matrix by a nonzero scalar preserves its rank over any field. -/
theorem rank_smul_ne_zero {K : Type*} [Field K] {alpha beta : Type*} [Fintype beta]
    [DecidableEq beta] {c : K} (hc : c ≠ 0) (M : Matrix alpha beta K) :
    (c • M).rank = M.rank := by
  have h1 : ∀ (a : K) (N : Matrix alpha beta K), (a • N).rank ≤ N.rank := fun a N => by
    have hsm : a • N = N * Matrix.diagonal fun _ : beta => a := by
      ext i j; simp [Matrix.mul_diagonal]; ring
    rw [hsm]; exact Matrix.rank_mul_le_left N (Matrix.diagonal fun _ : beta => a)
  apply le_antisymm (h1 c M)
  have hrec : M = c⁻¹ • (c • M) := by simp [smul_smul, inv_mul_cancel₀ hc]
  conv_lhs => rw [hrec]
  exact h1 c⁻¹ (c • M)

/-- **Proposition 1.8 (`prop1_8_brank_concave_cert`):**
Concave lower bound criterion for bi-polynomial rank over `R`: if every normalized PSD block
decomposition `fromBlocks Q_+ 0 0 Q_-` of `p` lies in a finite convex hull where `muSdp _ (2*N - r)`
is positive at every vertex, then `r < 2 * bRank R k p`. -/
theorem prop1_8_brank_concave_cert {sigma : Type*} [Fintype sigma] [DecidableEq sigma]
    {k r : ℕ} {p : MvPolynomial sigma ℝ} (hp : p.IsHomogeneous (2 * k))
    (hr : r ≤ 2 * Fintype.card (MonomIdx sigma k))
    (hcert : ∀ Q_pos Q_neg : Matrix (MonomIdx sigma k) (MonomIdx sigma k) ℝ,
      IsSymmPSD Q_pos → IsSymmPSD Q_neg →
      monomQuad ℝ k (Q_pos - Q_neg) = p →
      Q_pos.rank + Q_neg.rank ≤ 2 * bRank ℝ k p →
      ∃ (c : ℝ) (m : ℕ) (Y : Fin m →
          Matrix (MonomIdx sigma k ⊕ MonomIdx sigma k)
                 (MonomIdx sigma k ⊕ MonomIdx sigma k) ℝ),
        0 < c ∧ (∀ i, IsSymmPSD (Y i)) ∧
        (∀ i, 0 < muSdp (Y i) (2 * Fintype.card (MonomIdx sigma k) - r)) ∧
        InFiniteConvHull ℝ (c • Matrix.fromBlocks Q_pos 0 0 Q_neg) m Y) :
    r < 2 * bRank ℝ k p := by
  obtain ⟨Q_pos, Q_neg, hQp, hQn, hdiff, hrk⟩ := cor2_3_bRank_ge_half_psd_rank hp
  obtain ⟨c, m, Y, hc, hY_psd, hY_pos, hHull⟩ := hcert Q_pos Q_neg hQp hQn hdiff hrk
  have hd : 2 * Fintype.card (MonomIdx sigma k) - r ≤
      Fintype.card (MonomIdx sigma k ⊕ MonomIdx sigma k) := by
    rw [Fintype.card_sum, ← two_mul]; exact Nat.sub_le _ _
  have hM_rk : r < (c • Matrix.fromBlocks Q_pos 0 0 Q_neg).rank := by
    refine thm4_5_concave_min_rank_lower_bound hY_psd hHull
      (fun M => muSdp M (2 * Fintype.card (MonomIdx sigma k) - r))
      (fun w hw _ => cor4_4_mu_concave_fin hd w hw Y)
      (fun M hM hmu => by
        have hmu' : SdpMuLowerBound M (Fintype.card (MonomIdx sigma k ⊕ MonomIdx sigma k) - r)
            (muSdp M (2 * Fintype.card (MonomIdx sigma k) - r)) := fun W hW =>
          csInf_le (sdpFeasible_trace_bddBelow M _)
            ⟨W, by rwa [Fintype.card_sum, ← two_mul] at hW, rfl⟩
        exact (lem4_1_rank_gt_iff_mu_pos hM (by rw [Fintype.card_sum, ← two_mul]; exact hr)).mpr
          ⟨_, hmu, hmu'⟩)
      hY_pos
  rw [rank_smul_ne_zero (ne_of_gt hc), rank_fromBlocks_diag] at hM_rk
  exact lt_of_lt_of_le hM_rk hrk

/-- **Corollary 4.6 (`cor4_6_brank_sdp_dual_cert`):**
Over every ordered field `[Field F] [LinearOrder F] [IsStrictOrderedRing F]`, an explicit dual
matrix certificate `(t, Z)` against finite generating vertices `Y` proves `r < 2 * bRank F k p`. -/
theorem cor4_6_brank_sdp_dual_cert {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {sigma : Type*} [Fintype sigma] [DecidableEq sigma]
    {k r : ℕ} {p : MvPolynomial sigma F} (hp : p.IsHomogeneous (2 * k))
    (hr : r ≤ 2 * Fintype.card (MonomIdx sigma k))
    (hcert : ∀ Q_pos Q_neg : Matrix (MonomIdx sigma k) (MonomIdx sigma k) F,
      IsSymmPSD Q_pos → IsSymmPSD Q_neg →
      monomQuad F k (Q_pos - Q_neg) = p →
      Q_pos.rank + Q_neg.rank ≤ 2 * bRank F k p →
      ∃ (c t : F) (m : ℕ)
        (Y : Fin m →
          Matrix (MonomIdx sigma k ⊕ MonomIdx sigma k)
                 (MonomIdx sigma k ⊕ MonomIdx sigma k) F)
        (Z : Matrix (MonomIdx sigma k ⊕ MonomIdx sigma k)
                    (MonomIdx sigma k ⊕ MonomIdx sigma k) F),
        0 < c ∧ 0 < m ∧ IsSymmPSD Z ∧
        (∀ i : Fin m, IsSymmPSD (Y i - t • (1 : _) + Z)) ∧
        Z.trace < t * ((2 * Fintype.card (MonomIdx sigma k) - r : ℕ) : F) ∧
        InFiniteConvHull F (c • Matrix.fromBlocks Q_pos 0 0 Q_neg) m Y) :
    r < 2 * bRank F k p := by
  obtain ⟨Q_pos, Q_neg, hQp, hQn, hdiff, hrk⟩ := cor2_3_bRank_ge_half_psd_rank hp
  obtain ⟨c, t, m, Y, Z, hc, hm, hZ_psd, hYZ_psd, hZtr, ⟨w, hw0, hw1, hHull⟩⟩ :=
    hcert Q_pos Q_neg hQp hQn hdiff hrk
  let M : Matrix (MonomIdx sigma k ⊕ MonomIdx sigma k)
                 (MonomIdx sigma k ⊕ MonomIdx sigma k) F :=
    c • Matrix.fromBlocks Q_pos 0 0 Q_neg
  have hM_psd : IsSymmPSD M :=
    ((isSymmPSD_fromBlocks_diag Q_pos Q_neg).mpr ⟨hQp, hQn⟩).smul (le_of_lt hc)
  have hMZ_psd : IsSymmPSD (M - t • (1 : _) + Z) := by
    have heq : M - t • (1 : _) + Z = ∑ i : Fin m, w i • (Y i - t • (1 : _) + Z) := by
      dsimp only [M]
      rw [hHull]
      simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_smul, hw1, one_smul]
    rw [heq]; exact isSymmPSD_sum Finset.univ _ fun i _ => (hYZ_psd i).smul (hw0 i)
  have hcard : Fintype.card (MonomIdx sigma k ⊕ MonomIdx sigma k) - r =
      2 * Fintype.card (MonomIdx sigma k) - r := by rw [Fintype.card_sum, ← two_mul]
  have hweak := cor4_3_sdp_weak_duality (d := 2 * Fintype.card (MonomIdx sigma k) - r) hZ_psd hMZ_psd
  have hdelta_pos : 0 < t * ((2 * Fintype.card (MonomIdx sigma k) - r : ℕ) : F) - Z.trace :=
    sub_pos.mpr hZtr
  have hM_rk : r < M.rank :=
    (lem4_1_rank_gt_iff_mu_pos hM_psd (by rw [Fintype.card_sum, ← two_mul]; exact hr)).mpr
      ⟨t * ((2 * Fintype.card (MonomIdx sigma k) - r : ℕ) : F) - Z.trace,
       hdelta_pos, by rwa [hcard]⟩
  have hM_eq : M.rank = Q_pos.rank + Q_neg.rank := by
    simp only [M, rank_smul_ne_zero (ne_of_gt hc), rank_fromBlocks_diag]
  omega

end PNP.Yabe15BiPolyRankCore
