/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IdealProofSystemAndValiant
import PNP.AlgebraicNisanWigdersonHSG
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Monic Affine Coordinate Shift & Characteristic-Zero Multiplicity Elimination

This module establishes the preprocessing pipeline for Kaltofen's (*STOC 1986* / *SICOMP* 1989),
Bürgisser's (*Completeness and Reduction in Algebraic Complexity Theory*, Springer, 2000), and
Chou–Kumar–Solomon's (*FOCS 2018*, pp. 1039–1050) multivariate polynomial factoring algorithm over
any characteristic-zero field `[Field F] [CharZero F] [DecidableEq F]`:

1. **Monic Affine Coordinate Transformation (`Section 1`):**
   - Formalizes the invertible affine shear `monicShiftHom a` sending `X_0 ↦ X_0` and
     `X_{j+1} ↦ X_{j+1} + a_j · X_0` (and ring equivalence `monicShiftEquiv a`), together with
     linear-overhead circuits `monicShiftCircuit` and `scaleCircuit` preserving `formalDegree`.
   - Proves `exists_monicShift_factor_pair` via top-homogeneous projection `topYCoeffPoly` and
     `schwartz_zippel_charZero_exists`, showing that for any nonzero `f = g · h`, after shearing by
     `a` and scalar normalization, `f`, `g`, and `h` become simultaneously **monic in `Y = X_0`**
     with `natDegree = totalDegree`.

2. **Characteristic-Zero Multiplicity Elimination via Iterated `Y`-Derivatives (`Section 2`):**
   - Proves exact prime-power factorization `f = g^e · q` (`¬ g ∣ q`) for irreducible `g`
     (`exists_exact_power_of_irreducible`) and shows that `e - 1` formal partial derivatives in
     `Y` reduce `g^e ‖ f` to a simple-factor product `g · H` with `¬ (g ∣ H)`
     (`iterate_derivative_exact_power`), preserving monicity after scalar rescaling
     (`monic_scale_iterate_derivative`).
   - Compiles the reduced polynomial into a polynomial-size circuit via `derivWCircuit`
     (`AlgebraicNisanWigdersonHSG`), independent of the multiplicity `e`.

3. **Coprime Base-Point Specialization & Combined Preprocessing (`Section 3`):**
   - Uses Gauss's lemma over `FractionRing (MvPolynomial (Fin ℓ) F)` and denominator clearing to
     obtain a nonzero resultant witness `R₀ ≠ 0`, picking a good base point `b : Fin ℓ → F` where
     `g(Y, b)` and `h(Y, b)` are monic and coprime in `F[Y]` (`exists_coprime_eval_point`).
   - Shifts `z ↦ z + b` via `shiftZCircuitRec` (`AlgebraicNisanWigdersonHSG`) to center the coprime
     base point at `z = 0`, packaging both `monic_shift_and_multiplicity_elim` (irreducible `g`,
     arbitrary multiplicity `g^e ‖ f`) and `monic_shift_coprime_elim` (`IsRelPrime g h`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MonicShiftAndMultiplicityElimCore

open scoped Polynomial BigOperators
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.AlgebraicNisanWigdersonHSG

/-! ## Section 1: Monic Affine Coordinate Shift & Degree Preservation -/

section MonicShift

private theorem mv_totalDegree_X_le {R : Type} [CommRing R] {σ : Type} (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  by_cases h : (1 : R) = 0
  · have h0 : (MvPolynomial.X i : MvPolynomial σ R) = 0 := by
      rw [← one_mul (MvPolynomial.X i), ← MvPolynomial.C_1, h, MvPolynomial.C_0, zero_mul]
    rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le 1
  · have : Nontrivial R := ⟨⟨1, 0, h⟩⟩
    rw [MvPolynomial.totalDegree_X]

private theorem mv_finSuccEquiv_C {R : Type} [CommRing R] {ℓ : Nat} (c : R) :
    MvPolynomial.finSuccEquiv R ℓ (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  have h := (MvPolynomial.finSuccEquiv R ℓ).commutes c
  simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using h

/-- Total degree of a product of nonzero multivariate polynomials over a domain equals the sum of
their total degrees. -/
theorem totalDegree_mul_eq_of_ne_zero {R : Type} [CommRing R] [IsDomain R] {σ : Type}
    [DecidableEq σ] {p q : MvPolynomial σ R} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  refine le_antisymm (MvPolynomial.totalDegree_mul p q) ?_
  have hcomp_nz : ∀ f : MvPolynomial σ R, f ≠ 0 →
      MvPolynomial.homogeneousComponent f.totalDegree f ≠ 0 := by
    intro f hf
    have hmax : ∃ s₀ ∈ f.support, s₀.degree = f.totalDegree := by
      obtain ⟨s₀, hs₀, heq⟩ := Finset.exists_mem_eq_sup f.support
        (MvPolynomial.support_nonempty.mpr hf) (fun t => t.sum fun _ e => e)
      exact ⟨s₀, hs₀, heq.symm⟩
    obtain ⟨s₀, hs₀, hdeg₀⟩ := hmax
    intro h0
    have hc := congrArg (fun u : MvPolynomial σ R => u.coeff s₀) h0
    rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero] at hc
    simp only [hdeg₀, ↓reduceIte] at hc
    exact (MvPolynomial.mem_support_iff.mp hs₀) hc
  have hprod_hom : MvPolynomial.homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) =
      MvPolynomial.homogeneousComponent p.totalDegree p *
        MvPolynomial.homogeneousComponent q.totalDegree q := by
    ext s
    rw [MvPolynomial.coeff_homogeneousComponent]
    have hdeg_p : ∀ a ∈ p.support, a.degree ≤ p.totalDegree := fun a ha =>
      MvPolynomial.le_totalDegree ha
    have hdeg_q : ∀ b ∈ q.support, b.degree ≤ q.totalDegree := fun b hb =>
      MvPolynomial.le_totalDegree hb
    by_cases hsk : s.degree = p.totalDegree + q.totalDegree
    · simp only [hsk, ↓reduceIte]
      symm
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hadd : ab.1 + ab.2 = s := Finset.mem_antidiagonal.mp hab
      have hdeg_sum : ab.1.degree + ab.2.degree = p.totalDegree + q.totalDegree := by
        rw [← hsk, ← hadd, map_add]
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases ha : ab.1 ∈ p.support <;> by_cases hb : ab.2 ∈ q.support
      · have h1 := hdeg_p ab.1 ha
        have h2 := hdeg_q ab.2 hb
        have he1 : ab.1.degree = p.totalDegree := by omega
        have he2 : ab.2.degree = q.totalDegree := by omega
        simp only [he1, he2, ↓reduceIte]
      · have hb0 : q.coeff ab.2 = 0 := MvPolynomial.notMem_support_iff.mp hb
        simp [hb0]
      · have ha0 : p.coeff ab.1 = 0 := MvPolynomial.notMem_support_iff.mp ha
        simp [ha0]
      · have ha0 : p.coeff ab.1 = 0 := MvPolynomial.notMem_support_iff.mp ha
        simp [ha0]
    · simp only [hsk, ↓reduceIte]
      symm
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hadd : ab.1 + ab.2 = s := Finset.mem_antidiagonal.mp hab
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      split_ifs with h1 h2
      · exfalso
        apply hsk
        rw [← hadd, map_add, h1, h2]
      · simp
      · simp
      · simp
  have hp_hom := hcomp_nz p hp
  have hq_hom := hcomp_nz q hq
  have hmul_nz : MvPolynomial.homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) ≠ 0 := by
    rw [hprod_hom]
    exact mul_ne_zero hp_hom hq_hom
  by_contra hlt
  push Not at hlt
  exact hmul_nz (MvPolynomial.homogeneousComponent_eq_zero _ (p * q) hlt)

/-- If `P : MvPolynomial (Fin (ℓ + 1)) R`, then for every `i`, the `i`-th `Y`-coefficient of
`MvPolynomial.finSuccEquiv R ℓ P` has total degree at most `P.totalDegree - i`. -/
theorem finSuccEquiv_coeff_totalDegree_add_le {R : Type} [CommRing R] {ℓ : Nat}
    (P : MvPolynomial (Fin (ℓ + 1)) R) (i : Nat) :
    ((MvPolynomial.finSuccEquiv R ℓ P).coeff i).totalDegree ≤ P.totalDegree - i := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs => ?_
  have hc : ((MvPolynomial.finSuccEquiv R ℓ P).coeff i).coeff s ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hc
  have hmem : Finsupp.cons i s ∈ P.support := MvPolynomial.mem_support_iff.mpr hc
  have hle := MvPolynomial.le_totalDegree hmem
  have hsum : (Finsupp.cons i s).sum (fun _ e => e) = i + s.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]
    simp [Finsupp.sum_fintype]
  omega

/-- For any `P : MvPolynomial (Fin (ℓ + 1)) R`, every `Y`-coefficient has total degree at most
`P.totalDegree`. -/
theorem finSuccEquiv_coeff_totalDegree_le {R : Type} [CommRing R] {ℓ : Nat}
    (P : MvPolynomial (Fin (ℓ + 1)) R) (i : Nat) :
    ((MvPolynomial.finSuccEquiv R ℓ P).coeff i).totalDegree ≤ P.totalDegree :=
  le_trans (finSuccEquiv_coeff_totalDegree_add_le P i) (Nat.sub_le _ _)

/-- Univariate `Y`-degree of `MvPolynomial.finSuccEquiv R ℓ P` is at most `P.totalDegree`. -/
theorem finSuccEquiv_natDegree_le_totalDegree {R : Type} [CommRing R] {ℓ : Nat}
    (P : MvPolynomial (Fin (ℓ + 1)) R) :
    (MvPolynomial.finSuccEquiv R ℓ P).natDegree ≤ P.totalDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  ext s
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, AddMonoidAlgebra.coeff_zero]
  by_contra hnz
  have hmem : Finsupp.cons i s ∈ P.support := MvPolynomial.mem_support_iff.mpr hnz
  have hle := MvPolynomial.le_totalDegree hmem
  have hsum : (Finsupp.cons i s).sum (fun _ e => e) = i + s.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]
    simp [Finsupp.sum_fintype]
  omega

/-- Every irreducible multivariate polynomial over a field has positive total degree
(`1 ≤ g.totalDegree`). -/
theorem one_le_totalDegree_of_irreducible {F : Type} [Field F] {n : Nat}
    {g : MvPolynomial (Fin n) F} (hg : Irreducible g) : 1 ≤ g.totalDegree := by
  by_contra hlt
  have h0 : g.totalDegree = 0 := by omega
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  have hcnz : g.coeff 0 ≠ 0 := by
    intro hc0
    rw [hc0, map_zero] at hC
    exact hg.ne_zero hC
  have hu : IsUnit g := by
    rw [hC]
    exact (IsUnit.mk0 (g.coeff 0) hcnz).map MvPolynomial.C
  exact hg.not_isUnit hu

/-- Affine shear algebra endomorphism `monicShiftHom a` on `MvPolynomial (Fin (ℓ + 1)) R`,
sending `X_0 ↦ X_0` and `X_{j+1} ↦ X_{j+1} + a_j · X_0`. -/
noncomputable def monicShiftHom {R : Type} [CommRing R] {ℓ : Nat} (a : Fin ℓ → R) :
    MvPolynomial (Fin (ℓ + 1)) R →ₐ[R] MvPolynomial (Fin (ℓ + 1)) R :=
  MvPolynomial.bind₁
    (Fin.cons (α := fun _ => MvPolynomial (Fin (ℓ + 1)) R) (MvPolynomial.X 0)
      (fun j : Fin ℓ => MvPolynomial.X j.succ + MvPolynomial.C (a j) * MvPolynomial.X 0))

/-- Applying `monicShiftHom (-a)` cancels `monicShiftHom a`. -/
theorem monicShiftHom_neg_comp {R : Type} [CommRing R] {ℓ : Nat} (a : Fin ℓ → R)
    (P : MvPolynomial (Fin (ℓ + 1)) R) :
    monicShiftHom (-a) (monicShiftHom a P) = P := by
  have heq : (monicShiftHom (-a)).comp (monicShiftHom a) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro v
    refine Fin.cases ?_ (fun j => ?_) v
    · simp [monicShiftHom]
    · simp only [AlgHom.coe_comp, Function.comp_apply, monicShiftHom, MvPolynomial.bind₁_X_right,
        Fin.cons_succ, map_add, map_mul, MvPolynomial.bind₁_C_right, Fin.cons_zero,
        Pi.neg_apply, map_neg, AlgHom.id_apply]
      ring
  exact AlgHom.congr_fun heq P

/-- Applying `monicShiftHom a` cancels `monicShiftHom (-a)`. -/
theorem monicShiftHom_comp_neg {R : Type} [CommRing R] {ℓ : Nat} (a : Fin ℓ → R)
    (P : MvPolynomial (Fin (ℓ + 1)) R) :
    monicShiftHom a (monicShiftHom (-a) P) = P := by
  simpa only [neg_neg] using monicShiftHom_neg_comp (-a) P

/-- `monicShiftHom a` packaged as a ring equivalence with inverse `monicShiftHom (-a)`. -/
noncomputable def monicShiftEquiv {R : Type} [CommRing R] {ℓ : Nat} (a : Fin ℓ → R) :
    MvPolynomial (Fin (ℓ + 1)) R ≃+* MvPolynomial (Fin (ℓ + 1)) R where
  toFun := monicShiftHom a
  invFun := monicShiftHom (-a)
  left_inv := monicShiftHom_neg_comp a
  right_inv := monicShiftHom_comp_neg a
  map_mul' := map_mul (monicShiftHom a)
  map_add' := map_add (monicShiftHom a)

/-- `monicShiftHom a` is injective. -/
theorem monicShiftHom_injective {R : Type} [CommRing R] {ℓ : Nat} (a : Fin ℓ → R) :
    Function.Injective
      (monicShiftHom a : MvPolynomial (Fin (ℓ + 1)) R → MvPolynomial (Fin (ℓ + 1)) R) :=
  (monicShiftEquiv a).injective

/-- `monicShiftHom a` preserves irreducibility. -/
theorem monicShiftHom_irreducible {R : Type} [CommRing R] {ℓ : Nat} (a : Fin ℓ → R)
    {P : MvPolynomial (Fin (ℓ + 1)) R} (hP : Irreducible P) :
    Irreducible (monicShiftHom a P) := by
  refine ⟨fun hu => hP.not_isUnit ?_, fun x y hxy => ?_⟩
  · have h := (monicShiftEquiv a).symm.toRingHom.isUnit_map hu
    change IsUnit (monicShiftHom (-a) (monicShiftHom a P)) at h
    rwa [monicShiftHom_neg_comp] at h
  · have hxy' := congrArg (monicShiftHom (-a)) hxy
    rw [monicShiftHom_neg_comp, map_mul] at hxy'
    rcases hP.isUnit_or_isUnit hxy' with hx | hy
    · left
      have hx' := (monicShiftEquiv a).toRingHom.isUnit_map hx
      change IsUnit (monicShiftHom a (monicShiftHom (-a) x)) at hx'
      rwa [monicShiftHom_comp_neg] at hx'
    · right
      have hy' := (monicShiftEquiv a).toRingHom.isUnit_map hy
      change IsUnit (monicShiftHom a (monicShiftHom (-a) y)) at hy'
      rwa [monicShiftHom_comp_neg] at hy'

/-- `monicShiftHom a` preserves total degree (`≤`). -/
theorem totalDegree_monicShiftHom_le {R : Type} [CommRing R] {ℓ : Nat} (a : Fin ℓ → R)
    (P : MvPolynomial (Fin (ℓ + 1)) R) :
    (monicShiftHom a P).totalDegree ≤ P.totalDegree := by
  let f : Fin (ℓ + 1) → MvPolynomial (Fin (ℓ + 1)) R :=
    Fin.cons (α := fun _ => MvPolynomial (Fin (ℓ + 1)) R) (MvPolynomial.X 0)
      (fun j : Fin ℓ => MvPolynomial.X j.succ + MvPolynomial.C (a j) * MvPolynomial.X 0)
  have hx_le : ∀ v : Fin (ℓ + 1), (f v).totalDegree ≤ 1 := by
    intro v
    refine Fin.cases ?_ (fun j => ?_) v
    · simp only [f, Fin.cons_zero]
      exact mv_totalDegree_X_le 0
    · simp only [f, Fin.cons_succ]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (mv_totalDegree_X_le j.succ) ?_)
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, Nat.zero_add]
      exact mv_totalDegree_X_le 0
  simpa [monicShiftHom, f, Nat.mul_one] using totalDegree_bind₁_le f 1 hx_le P

/-- `monicShiftHom a` preserves exact total degree. -/
theorem totalDegree_monicShiftHom {R : Type} [CommRing R] {ℓ : Nat} (a : Fin ℓ → R)
    (P : MvPolynomial (Fin (ℓ + 1)) R) :
    (monicShiftHom a P).totalDegree = P.totalDegree := by
  refine le_antisymm (totalDegree_monicShiftHom_le a P) ?_
  calc P.totalDegree
      = (monicShiftHom (-a) (monicShiftHom a P)).totalDegree := by rw [monicShiftHom_neg_comp]
    _ ≤ (monicShiftHom a P).totalDegree := totalDegree_monicShiftHom_le (-a) _

private def emitMonicShiftVars {R : Type} [CommRing R] {ℓ : Nat} (a : Fin ℓ → R)
    (yWire : Nat) (b : AlgBuilder R (ℓ + 1)) : List (Fin ℓ) → AlgBuilder R (ℓ + 1) × List Nat
  | [] => (b, [])
  | j :: js =>
      let s1 := b.emitVar j.succ
      let s2 := s1.1.emitConst (a j)
      let s3 := s2.1.emitMul s2.2 yWire
      let s4 := s3.1.emitAdd s1.2 s3.2
      let rest := emitMonicShiftVars a yWire s4.1 js
      (rest.1, s4.2 :: rest.2)

private theorem emitMonicShiftVars_spec {R : Type} [CommRing R] {ℓ : Nat} (a : Fin ℓ → R)
    (yWire : Nat) :
    ∀ (js : List (Fin ℓ)) (b : AlgBuilder R (ℓ + 1)),
      yWire < b.gates.length → b.evalWire MvPolynomial.C MvPolynomial.X yWire = MvPolynomial.X 0 →
      b.wireDeg yWire ≤ 1 →
      let res := emitMonicShiftVars a yWire b js
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + 4 * js.length ∧
      res.2.length = js.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      res.2.map (res.1.evalWire MvPolynomial.C MvPolynomial.X) =
        js.map (fun j => MvPolynomial.X j.succ + MvPolynomial.C (a j) * MvPolynomial.X 0) ∧
      (∀ w ∈ res.2, res.1.wireDeg w ≤ 1)
  | [], b, _, _, _ => by
      refine ⟨AlgBuilder.IsPrefix.refl b, (Nat.add_zero _).symm, rfl, ?_, rfl, ?_⟩
      · intro _ h; simp [emitMonicShiftVars] at h
      · intro _ h; simp [emitMonicShiftVars] at h
  | j :: js, b, hy_lt, hy_ev, hy_deg => by
      have h1 := b.emitVar_spec j.succ MvPolynomial.C MvPolynomial.X
      set s1 := b.emitVar j.succ
      have h2 := s1.1.emitConst_spec (a j) MvPolynomial.C MvPolynomial.X
      set s2 := s1.1.emitConst (a j)
      have h3 := s2.1.emitMul_spec s2.2 yWire MvPolynomial.C MvPolynomial.X
      set s3 := s2.1.emitMul s2.2 yWire
      have h4 := s3.1.emitAdd_spec s1.2 s3.2 MvPolynomial.C MvPolynomial.X
      set s4 := s3.1.emitAdd s1.2 s3.2
      have hpre : b.IsPrefix s4.1 := h1.1.trans (h2.1.trans (h3.1.trans h4.1))
      have hy_lt4 : yWire < s4.1.gates.length := Nat.lt_of_lt_of_le hy_lt hpre.length_le
      have hy_ev4 : s4.1.evalWire MvPolynomial.C MvPolynomial.X yWire = MvPolynomial.X 0 := by
        rw [hpre.evalWire_eq hy_lt]; exact hy_ev
      have hy_deg4 : s4.1.wireDeg yWire ≤ 1 := by
        rw [hpre.wireDeg_eq hy_lt]; exact hy_deg
      have hih := emitMonicShiftVars_spec a yWire js s4.1 hy_lt4 hy_ev4 hy_deg4
      have hdef : emitMonicShiftVars a yWire b (j :: js) =
          let rest := emitMonicShiftVars a yWire s4.1 js
          (rest.1, s4.2 :: rest.2) := rfl
      rw [hdef]; dsimp only
      refine ⟨hpre.trans hih.1,
        by rw [hih.2.1, h4.2.1, h3.2.1, h2.2.1, h1.2.1]; simp only [List.length_cons]; omega,
        by simp [hih.2.2.1], ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le h4.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hw'
      · simp only [List.map_cons]
        rw [hih.1.evalWire_eq h4.2.2.1, h4.2.2.2.1,
          (h2.1.trans h3.1).evalWire_eq h1.2.2.1, h1.2.2.2.1, h3.2.2.2.1,
          h2.2.2.2.1, (h1.1.trans h2.1).evalWire_eq hy_lt, hy_ev, hih.2.2.2.2.1]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · rw [hih.1.wireDeg_eq h4.2.2.1, h4.2.2.2.2,
            (h2.1.trans h3.1).wireDeg_eq h1.2.2.1, h1.2.2.2.2, h3.2.2.2.2,
            h2.2.2.2.2, (h1.1.trans h2.1).wireDeg_eq hy_lt]
          omega
        · exact hih.2.2.2.2.2 w hw'

/-- Circuit compiler for the affine coordinate shear `monicShiftHom a` (`X_0 ↦ X_0`,
`X_{j+1} ↦ X_{j+1} + a_j · X_0`) with `4 · ℓ + 4` extra gates and unchanged formal degree. -/
def monicShiftCircuit {R : Type} [CommRing R] {ℓ : Nat}
    (a : Fin ℓ → R) (C : AlgCircuit R (ℓ + 1)) : AlgCircuit R (ℓ + 1) :=
  let b0 := AlgBuilder.init R (ℓ + 1)
  let sy := b0.emitVar 0
  let sZ := emitMonicShiftVars a sy.2 sy.1 (List.finRange ℓ)
  let varWires : Fin (ℓ + 1) → Nat := Fin.cases sy.2 (fun j => sZ.2.getD j.val 0)
  let sOut := sZ.1.embedCircuit C varWires
  sOut.1.toCircuit sOut.2

/-- Exact specification of `monicShiftCircuit`. -/
theorem monicShiftCircuit_spec {R : Type} [CommRing R] {ℓ : Nat}
    (a : Fin ℓ → R) (C : AlgCircuit R (ℓ + 1)) :
    (monicShiftCircuit a C).toMvPoly = monicShiftHom a C.toMvPoly ∧
    (monicShiftCircuit a C).numGates = C.numGates + 4 * ℓ + 4 ∧
    (monicShiftCircuit a C).formalDegree ≤ C.formalDegree := by
  let b0 := AlgBuilder.init R (ℓ + 1)
  have hinit := AlgBuilder.init_seeded R (ℓ + 1)
  let sy := b0.emitVar 0
  have hsy := b0.emitVar_spec 0 MvPolynomial.C MvPolynomial.X
  let sZ := emitMonicShiftVars a sy.2 sy.1 (List.finRange ℓ)
  have hsZ := emitMonicShiftVars_spec a sy.2 (List.finRange ℓ) sy.1
    hsy.2.2.1 hsy.2.2.2.1 (le_of_eq hsy.2.2.2.2)
  have hzLen : sZ.2.length = ℓ := by rw [hsZ.2.2.1, List.length_finRange]
  let varWires : Fin (ℓ + 1) → Nat := Fin.cases sy.2 (fun j => sZ.2.getD j.val 0)
  have hz_eq : ∀ j : Fin ℓ, varWires j.succ = sZ.2[j.val]'(hzLen.symm ▸ j.isLt) := fun j => by
    have hlt : j.val < sZ.2.length := hzLen.symm ▸ j.isLt
    simp only [varWires, Fin.cases_succ, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some]
  have hvar_lt : ∀ v : Fin (ℓ + 1), varWires v < sZ.1.gates.length := fun v =>
    Fin.cases (Nat.lt_of_lt_of_le hsy.2.2.1 hsZ.1.length_le)
      (fun j => by rw [hz_eq j]; exact hsZ.2.2.2.1 _ (List.getElem_mem _)) v
  have hvar_val : ∀ v : Fin (ℓ + 1),
      sZ.1.evalWire MvPolynomial.C MvPolynomial.X (varWires v) =
        Fin.cons (α := fun _ => MvPolynomial (Fin (ℓ + 1)) R) (MvPolynomial.X 0)
          (fun j : Fin ℓ => MvPolynomial.X j.succ + MvPolynomial.C (a j) * MvPolynomial.X 0) v := by
    intro v
    refine Fin.cases ?_ (fun j => ?_) v
    · simp only [varWires, Fin.cases_zero, Fin.cons_zero]
      rw [hsZ.1.evalWire_eq hsy.2.2.1]; exact hsy.2.2.2.1
    · rw [hz_eq j]
      simp only [Fin.cons_succ]
      have hm := congrArg (fun l => l[j.val]?) hsZ.2.2.2.2.1
      have hlt1 : j.val < sZ.2.length := hzLen.symm ▸ j.isLt
      have hlt2 : j.val < (List.finRange ℓ).length := by simp
      rw [List.getElem?_map, List.getElem?_eq_getElem hlt1,
        List.getElem?_map, List.getElem?_eq_getElem hlt2] at hm
      simp only [Option.map_some, Option.some.injEq, List.getElem_finRange] at hm
      exact hm
  have hvar_deg : ∀ v : Fin (ℓ + 1), sZ.1.wireDeg (varWires v) ≤ 1 := fun v =>
    Fin.cases (by simp only [varWires, Fin.cases_zero]; rw [hsZ.1.wireDeg_eq hsy.2.2.1, hsy.2.2.2.2])
      (fun j => by rw [hz_eq j]; exact hsZ.2.2.2.2.2 _ (List.getElem_mem _)) v
  have hsOut := AlgBuilder.embedCircuit_spec ((hinit.1.mono hsy.1).mono hsZ.1) C varWires hvar_lt
    MvPolynomial.C MvPolynomial.X
  refine ⟨?_, ?_, ?_⟩
  · change (sZ.1.embedCircuit C varWires).1.evalWire MvPolynomial.C MvPolynomial.X
      (sZ.1.embedCircuit C varWires).2 = _
    rw [hsOut.2.2.2.1, ← C.eval₂Hom_toMvPoly]
    change MvPolynomial.bind₁ _ C.toMvPoly = _
    unfold monicShiftHom
    rw [funext hvar_val]
  · change (sZ.1.embedCircuit C varWires).1.gates.length = _
    rw [hsOut.2.1, hsZ.2.1, List.length_finRange, hsy.2.1, hinit.2]; omega
  · change (sZ.1.embedCircuit C varWires).1.wireDeg (sZ.1.embedCircuit C varWires).2 ≤ _
    simpa only [Nat.mul_one] using hsOut.2.2.2.2 1 hvar_deg

private def emitInputVars {R : Type} {n : Nat} (b : AlgBuilder R n) :
    List (Fin n) → AlgBuilder R n × List Nat
  | [] => (b, [])
  | v :: vs =>
      let s1 := b.emitVar v
      let s2 := emitInputVars s1.1 vs
      (s2.1, s1.2 :: s2.2)

private theorem emitInputVars_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    ∀ (vs : List (Fin n)) (b : AlgBuilder R n),
      let res := emitInputVars b vs
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + vs.length ∧
      res.2.length = vs.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      res.2.map (res.1.evalWire ι x) = vs.map x ∧
      (∀ w ∈ res.2, res.1.wireDeg w = 1)
  | [], b => by
      refine ⟨AlgBuilder.IsPrefix.refl b, (Nat.add_zero _).symm, rfl, ?_, rfl, ?_⟩
      · intro _ h; simp [emitInputVars] at h
      · intro _ h; simp [emitInputVars] at h
  | v :: vs, b => by
      have hv := b.emitVar_spec v ι x
      have hih := emitInputVars_spec ι x vs (b.emitVar v).1
      dsimp only [emitInputVars]
      refine ⟨hv.1.trans hih.1, by rw [hih.2.1, hv.2.1]; simp only [List.length_cons]; omega,
        by simp [hih.2.2.1], ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le hv.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hw'
      · simp only [List.map_cons]
        rw [hih.1.evalWire_eq hv.2.2.1, hv.2.2.2.1, hih.2.2.2.2.1]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · rw [hih.1.wireDeg_eq hv.2.2.1, hv.2.2.2.2]
        · exact hih.2.2.2.2.2 w hw'

/-- Scalar-multiplication circuit `c • C` adding `n + 5` gates and preserving `formalDegree`. -/
def scaleCircuit {R : Type} [CommRing R] {n : Nat} (c : R) (C : AlgCircuit R n) : AlgCircuit R n :=
  let b0 := AlgBuilder.init R n
  let sV := emitInputVars b0 (List.finRange n)
  let varWires : Fin n → Nat := fun v => sV.2.getD v.val 0
  let sC := sV.1.embedCircuit C varWires
  let sc := sC.1.emitConst c
  let sm := sc.1.emitMul sc.2 sC.2
  sm.1.toCircuit sm.2

/-- Exact specification of `scaleCircuit`. -/
theorem scaleCircuit_spec {R : Type} [CommRing R] {n : Nat} (c : R) (C : AlgCircuit R n) :
    (scaleCircuit c C).toMvPoly = MvPolynomial.C c * C.toMvPoly ∧
    (scaleCircuit c C).numGates = C.numGates + n + 5 ∧
    (scaleCircuit c C).formalDegree ≤ C.formalDegree := by
  let b0 := AlgBuilder.init R n
  have hinit := AlgBuilder.init_seeded R n
  let sV := emitInputVars b0 (List.finRange n)
  have hsV := emitInputVars_spec MvPolynomial.C MvPolynomial.X (List.finRange n) b0
  have hvLen : sV.2.length = n := by rw [hsV.2.2.1, List.length_finRange]
  let varWires : Fin n → Nat := fun v => sV.2.getD v.val 0
  have hv_eq : ∀ v : Fin n, varWires v = sV.2[v.val]'(hvLen.symm ▸ v.isLt) := fun v => by
    have hlt : v.val < sV.2.length := hvLen.symm ▸ v.isLt
    simp only [varWires, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hvar_lt : ∀ v : Fin n, varWires v < sV.1.gates.length := fun v => by
    rw [hv_eq v]; exact hsV.2.2.2.1 _ (List.getElem_mem _)
  have hvar_val : ∀ v : Fin n, sV.1.evalWire MvPolynomial.C MvPolynomial.X (varWires v) =
      MvPolynomial.X v := fun v => by
    rw [hv_eq v]
    have hm := congrArg (fun l => l[v.val]?) hsV.2.2.2.2.1
    have hlt1 : v.val < sV.2.length := hvLen.symm ▸ v.isLt
    have hlt2 : v.val < (List.finRange n).length := by simp
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt1,
      List.getElem?_map, List.getElem?_eq_getElem hlt2] at hm
    simp only [Option.map_some, Option.some.injEq, List.getElem_finRange] at hm
    exact hm
  have hvar_deg : ∀ v : Fin n, sV.1.wireDeg (varWires v) ≤ 1 := fun v => by
    rw [hv_eq v]; exact le_of_eq (hsV.2.2.2.2.2 _ (List.getElem_mem _))
  have hsC := AlgBuilder.embedCircuit_spec (hinit.1.mono hsV.1) C varWires hvar_lt
    MvPolynomial.C MvPolynomial.X
  set sC := sV.1.embedCircuit C varWires
  have hsc := sC.1.emitConst_spec c MvPolynomial.C MvPolynomial.X
  set sc := sC.1.emitConst c
  have hsm := sc.1.emitMul_spec sc.2 sC.2 MvPolynomial.C MvPolynomial.X
  refine ⟨?_, ?_, ?_⟩
  · change (sc.1.emitMul sc.2 sC.2).1.evalWire MvPolynomial.C MvPolynomial.X
      (sc.1.emitMul sc.2 sC.2).2 = _
    rw [hsm.2.2.2.1, hsc.2.2.2.1, hsc.1.evalWire_eq hsC.2.2.1, hsC.2.2.2.1, funext hvar_val]
    rfl
  · change (sc.1.emitMul sc.2 sC.2).1.gates.length = _
    rw [hsm.2.1, hsc.2.1, hsC.2.1, hsV.2.1, List.length_finRange, hinit.2]; omega
  · change (sc.1.emitMul sc.2 sC.2).1.wireDeg (sc.1.emitMul sc.2 sC.2).2 ≤ _
    rw [hsm.2.2.2.2, hsc.2.2.2.2, hsc.1.wireDeg_eq hsC.2.2.1, Nat.zero_add]
    simpa only [Nat.mul_one] using hsC.2.2.2.2 1 hvar_deg

/-- Top-degree `Y`-coefficient polynomial in the shift parameters `a : Fin ℓ → R`:
substitutes `X_0 ↦ 1` and `X_{j+1} ↦ X_j` into the top homogeneous component of `P`. -/
noncomputable def topYCoeffPoly {R : Type} [CommRing R] {ℓ : Nat}
    (P : MvPolynomial (Fin (ℓ + 1)) R) : MvPolynomial (Fin ℓ) R :=
  MvPolynomial.eval₂ MvPolynomial.C
    (Fin.cons (α := fun _ => MvPolynomial (Fin ℓ) R) 1 MvPolynomial.X)
    (MvPolynomial.homogeneousComponent P.totalDegree P)

/-- `topYCoeffPoly P` is nonzero whenever `P ≠ 0`. -/
theorem topYCoeffPoly_ne_zero {R : Type} [CommRing R] {ℓ : Nat}
    {P : MvPolynomial (Fin (ℓ + 1)) R} (hP : P ≠ 0) :
    topYCoeffPoly P ≠ 0 := by
  obtain ⟨s₀, hs₀, heq₀⟩ := Finset.exists_mem_eq_sup P.support
    (MvPolynomial.support_nonempty.mpr hP) (fun t => t.sum fun _ e => e)
  have hdeg₀ : s₀.degree = P.totalDegree := heq₀.symm
  let t₀ : Fin ℓ →₀ Nat := Finsupp.tail s₀
  have hcoeff_nz : (topYCoeffPoly P).coeff t₀ ≠ 0 := by
    unfold topYCoeffPoly
    set P_hom := MvPolynomial.homogeneousComponent P.totalDegree P
    have hsum : P_hom = ∑ s ∈ P_hom.support, MvPolynomial.monomial s (P_hom.coeff s) :=
      P_hom.as_sum
    rw [hsum, MvPolynomial.eval₂_sum]
    simp only [MvPolynomial.eval₂_monomial, MvPolynomial.coeff_sum]
    have hterm : ∀ s ∈ P_hom.support,
        (MvPolynomial.C (P_hom.coeff s) *
          Finsupp.prod s (fun v e =>
            (Fin.cons (α := fun _ => MvPolynomial (Fin ℓ) R) 1 MvPolynomial.X v) ^ e)).coeff t₀ =
        if s = s₀ then P.coeff s₀ else 0 := by
      intro s hs
      have hdeg_s : s.degree = P.totalDegree := by
        have hmem := MvPolynomial.mem_support_iff.mp hs
        rw [MvPolynomial.coeff_homogeneousComponent] at hmem
        by_contra hne
        simp [hne] at hmem
      have hprod : Finsupp.prod s (fun v e =>
          (Fin.cons (α := fun _ => MvPolynomial (Fin ℓ) R) 1 MvPolynomial.X v) ^ e) =
          MvPolynomial.monomial (Finsupp.tail s) (1 : R) := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
        simp only [Fin.cons_zero, one_pow, one_mul, Fin.cons_succ]
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rfl
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      by_cases htail : Finsupp.tail s = t₀ <;> by_cases heq : s = s₀
      · subst heq
        simp [htail, P_hom, MvPolynomial.coeff_homogeneousComponent, hdeg₀]
      · exfalso
        apply heq
        have hsum_deg : ∀ {m : Nat} (u : Fin m →₀ Nat), u.degree = ∑ i : Fin m, u i := by
          intro m u
          exact (show u.sum (fun _ e => e) = ∑ i, u i from
            Finsupp.sum_fintype _ _ (fun _ => rfl))
        have hsum_s : s.degree = s 0 + (Finsupp.tail s).degree := by
          rw [hsum_deg s, hsum_deg (Finsupp.tail s), Fin.sum_univ_succ]
          rfl
        have hsum_s0 : s₀.degree = s₀ 0 + (Finsupp.tail s₀).degree := by
          rw [hsum_deg s₀, hsum_deg (Finsupp.tail s₀), Fin.sum_univ_succ]
          rfl
        have h0_eq : s 0 = s₀ 0 := by
          have htail' : Finsupp.tail s = Finsupp.tail s₀ := htail
          rw [htail'] at hsum_s
          omega
        ext v
        refine Fin.cases h0_eq (fun j => ?_) v
        exact congrArg (fun f : Fin ℓ →₀ Nat => f j) htail
      · exfalso
        apply htail
        subst heq
        rfl
      · simp [htail, heq]
    rw [Finset.sum_congr rfl hterm]
    have hs0_mem : s₀ ∈ P_hom.support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent]
      simp only [hdeg₀, ↓reduceIte]
      exact MvPolynomial.mem_support_iff.mp hs₀
    rw [Finset.sum_eq_single s₀]
    · simp only [↓reduceIte]; exact MvPolynomial.mem_support_iff.mp hs₀
    · intro s _ hne; simp [hne]
    · intro hnot; exact absurd hs0_mem hnot
  intro h0
  rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff_nz
  exact hcoeff_nz rfl

/-- The top `Y`-coefficient (`coeff P.totalDegree`) of `monicShiftHom a P` is the constant
`MvPolynomial.C (MvPolynomial.eval a (topYCoeffPoly P))`. -/
theorem finSuccEquiv_monicShiftHom_coeff_top {R : Type} [CommRing R] {ℓ : Nat}
    (a : Fin ℓ → R) (P : MvPolynomial (Fin (ℓ + 1)) R) :
    (MvPolynomial.finSuccEquiv R ℓ (monicShiftHom a P)).coeff P.totalDegree =
      MvPolynomial.C (MvPolynomial.eval a (topYCoeffPoly P)) := by
  let D := P.totalDegree
  have hdeg_coeff : ((MvPolynomial.finSuccEquiv R ℓ (monicShiftHom a P)).coeff D).totalDegree = 0 := by
    have hle := finSuccEquiv_coeff_totalDegree_add_le (monicShiftHom a P) D
    rw [totalDegree_monicShiftHom] at hle
    exact Nat.eq_zero_of_le_zero (by simpa [D] using hle)
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg_coeff]
  congr 1
  have hcoeff0 : ((MvPolynomial.finSuccEquiv R ℓ (monicShiftHom a P)).coeff D).coeff 0 =
      MvPolynomial.eval 0 ((MvPolynomial.finSuccEquiv R ℓ (monicShiftHom a P)).coeff D) := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  rw [hcoeff0]
  let ev0 : MvPolynomial (Fin ℓ) R →+* R := MvPolynomial.eval 0
  have hmap_eval : ∀ Q : MvPolynomial (Fin (ℓ + 1)) R,
      (MvPolynomial.finSuccEquiv R ℓ Q).map ev0 =
        MvPolynomial.eval₂ Polynomial.C (Fin.cons (α := fun _ => Polynomial R) Polynomial.X 0) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
        rw [mv_finSuccEquiv_C, Polynomial.map_C]
        simp [ev0]
    | add p q ihp ihq =>
        rw [map_add, Polynomial.map_add, MvPolynomial.eval₂_add, ihp, ihq]
    | mul_X q v ih =>
        rw [map_mul, Polynomial.map_mul, MvPolynomial.eval₂_mul, ih, MvPolynomial.eval₂_X]
        congr 1
        refine Fin.cases ?_ (fun j => ?_) v
        · simp [MvPolynomial.finSuccEquiv_X_zero]
        · simp [MvPolynomial.finSuccEquiv_X_succ, ev0]
  have hc0 : MvPolynomial.eval 0 ((MvPolynomial.finSuccEquiv R ℓ (monicShiftHom a P)).coeff D) =
      ((MvPolynomial.finSuccEquiv R ℓ (monicShiftHom a P)).map ev0).coeff D := by
    rw [Polynomial.coeff_map]
  rw [hc0, hmap_eval (monicShiftHom a P)]
  have hshift_eval : MvPolynomial.eval₂ Polynomial.C
      (Fin.cons (α := fun _ => Polynomial R) Polynomial.X 0) (monicShiftHom a P) =
      MvPolynomial.eval₂ Polynomial.C
        (fun v : Fin (ℓ + 1) => Polynomial.C (Fin.cons (α := fun _ => R) 1 a v) * Polynomial.X) P := by
    unfold monicShiftHom
    have haux : ∀ Q : MvPolynomial (Fin (ℓ + 1)) R,
        MvPolynomial.eval₂ Polynomial.C
          (Fin.cons (α := fun _ => Polynomial R) Polynomial.X 0)
          (MvPolynomial.bind₁
            (Fin.cons (α := fun _ => MvPolynomial (Fin (ℓ + 1)) R) (MvPolynomial.X 0)
              (fun j : Fin ℓ => MvPolynomial.X j.succ + MvPolynomial.C (a j) * MvPolynomial.X 0))
            Q) =
        MvPolynomial.eval₂ Polynomial.C
          (fun v : Fin (ℓ + 1) => Polynomial.C (Fin.cons (α := fun _ => R) 1 a v) * Polynomial.X) Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq =>
          rw [map_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, ihp, ihq]
      | mul_X q v ih =>
          rw [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, ih, MvPolynomial.bind₁_X_right]
          congr 1
          refine Fin.cases ?_ (fun j => ?_) v
          · simp
          · simp
    exact haux P
  rw [hshift_eval]
  conv_lhs => rw [P.as_sum, MvPolynomial.eval₂_sum]
  simp only [MvPolynomial.eval₂_monomial, Polynomial.finsetSum_coeff]
  have hterm : ∀ s ∈ P.support,
      (Polynomial.C (P.coeff s) *
        Finsupp.prod s (fun v e => (Polynomial.C (Fin.cons (α := fun _ => R) 1 a v) * Polynomial.X) ^ e)).coeff D =
      if s.degree = D then P.coeff s * Finsupp.prod s (fun v e => Fin.cons (α := fun _ => R) 1 a v ^ e) else 0 := by
    intro s _
    have hprod : Finsupp.prod s
        (fun v e => (Polynomial.C (Fin.cons (α := fun _ => R) 1 a v) * Polynomial.X) ^ e) =
        Polynomial.C (Finsupp.prod s (fun v e => Fin.cons (α := fun _ => R) 1 a v ^ e)) *
          Polynomial.X ^ s.degree := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, map_prod, Finset.prod_pow_eq_pow_sum]
      have hdeg_sum : ∑ i : Fin (ℓ + 1), s i = s.degree :=
        (show s.sum (fun _ e => e) = ∑ i : Fin (ℓ + 1), s i from
          Finsupp.sum_fintype _ _ (fun _ => rfl)).symm
      rw [hdeg_sum]
    rw [hprod, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases hsd : s.degree = D
    · simp [hsd]
    · simp [hsd, Ne.symm hsd]
  rw [Finset.sum_congr rfl hterm]
  unfold topYCoeffPoly
  rw [MvPolynomial.eval_eval₂]
  have hcomp : (MvPolynomial.eval a).comp MvPolynomial.C = RingHom.id R := by
    ext r; simp
  rw [hcomp]
  have harg : (fun x => MvPolynomial.eval a
      (Fin.cons (α := fun _ => MvPolynomial (Fin ℓ) R) 1 MvPolynomial.X x)) =
      Fin.cons (α := fun _ => R) 1 a := by
    funext v
    refine Fin.cases ?_ (fun j => ?_) v <;> simp
  rw [harg]
  have hhom_sum : MvPolynomial.homogeneousComponent D P =
      ∑ s ∈ P.support, if s.degree = D then MvPolynomial.monomial s (P.coeff s) else 0 := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext t
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases htd : t.degree = D <;> by_cases hsd : s.degree = D
    · simp [htd, hsd]
    · simp only [htd, hsd, ↓reduceIte, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · subst heq; exact absurd htd hsd
      · rfl
    · simp only [htd, hsd, ↓reduceIte, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · subst heq; exact absurd hsd htd
      · rfl
    · simp [htd, hsd]
  rw [hhom_sum, MvPolynomial.eval₂_sum]
  symm
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hsd : s.degree = D
  · simp [hsd, MvPolynomial.eval₂_monomial]
  · simp [hsd]

/-- If `(MvPolynomial.finSuccEquiv R ℓ Q).coeff D = 1` and `Q.totalDegree ≤ D` over a nontrivial
ring `R`, then `MvPolynomial.finSuccEquiv R ℓ Q` is `Monic` of `natDegree = D`. -/
theorem monic_finSuccEquiv_of_coeff_top {R : Type} [CommRing R] [Nontrivial R] {ℓ D : Nat}
    {Q : MvPolynomial (Fin (ℓ + 1)) R} (hdeg : Q.totalDegree ≤ D)
    (htop : (MvPolynomial.finSuccEquiv R ℓ Q).coeff D = 1) :
    (MvPolynomial.finSuccEquiv R ℓ Q).Monic ∧
    (MvPolynomial.finSuccEquiv R ℓ Q).natDegree = D := by
  have hnd_le : (MvPolynomial.finSuccEquiv R ℓ Q).natDegree ≤ D :=
    le_trans (finSuccEquiv_natDegree_le_totalDegree Q) hdeg
  have htop_nz : (MvPolynomial.finSuccEquiv R ℓ Q).coeff D ≠ 0 := by
    rw [htop]; exact one_ne_zero
  have hle_nd : D ≤ (MvPolynomial.finSuccEquiv R ℓ Q).natDegree :=
    Polynomial.le_natDegree_of_ne_zero htop_nz
  have hnd : (MvPolynomial.finSuccEquiv R ℓ Q).natDegree = D := le_antisymm hnd_le hle_nd
  refine ⟨?_, hnd⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd, htop]

/-- **Monic Affine Coordinate Shift Theorem (`exists_monicShift_factor_pair`):**
For any nonzero `f, g, h : MvPolynomial (Fin (ℓ + 1)) F` over `[Field F] [CharZero F] [DecidableEq F]`
with `f = g * h`, there exist a shift `a : Fin ℓ → F` and nonzero scalars `c_g, c_h : F` such that
the normalized sheared polynomials `f' := C (c_g * c_h)⁻¹ * monicShiftHom a f`,
`g' := C c_g⁻¹ * monicShiftHom a g`, and `h' := C c_h⁻¹ * monicShiftHom a h` satisfy `f' = g' * h'`,
have unchanged total degrees, and are simultaneously **monic in `Y = X_0`** with
`natDegree = totalDegree`. -/
theorem exists_monicShift_factor_pair {F : Type} [Field F] [CharZero F] [DecidableEq F] {ℓ : Nat}
    {f g h : MvPolynomial (Fin (ℓ + 1)) F} (_hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (hprod : f = g * h) :
    ∃ (a : Fin ℓ → F) (c_g c_h : F), c_g ≠ 0 ∧ c_h ≠ 0 ∧
      let f' := MvPolynomial.C (c_g * c_h)⁻¹ * monicShiftHom a f
      let g' := MvPolynomial.C c_g⁻¹ * monicShiftHom a g
      let h' := MvPolynomial.C c_h⁻¹ * monicShiftHom a h
      f' = g' * h' ∧
      f'.totalDegree = f.totalDegree ∧
      g'.totalDegree = g.totalDegree ∧
      h'.totalDegree = h.totalDegree ∧
      (MvPolynomial.finSuccEquiv F ℓ f').Monic ∧
      (MvPolynomial.finSuccEquiv F ℓ f').natDegree = f.totalDegree ∧
      (MvPolynomial.finSuccEquiv F ℓ g').Monic ∧
      (MvPolynomial.finSuccEquiv F ℓ g').natDegree = g.totalDegree ∧
      (MvPolynomial.finSuccEquiv F ℓ h').Monic ∧
      (MvPolynomial.finSuccEquiv F ℓ h').natDegree = h.totalDegree := by
  let P_nz : MvPolynomial (Fin ℓ) F := topYCoeffPoly g * topYCoeffPoly h
  have hP_nz : P_nz ≠ 0 := mul_ne_zero (topYCoeffPoly_ne_zero hg) (topYCoeffPoly_ne_zero hh)
  obtain ⟨a, _, ha_nz⟩ := schwartz_zippel_charZero_exists hP_nz
  rw [map_mul, mul_ne_zero_iff] at ha_nz
  let c_g : F := MvPolynomial.eval a (topYCoeffPoly g)
  let c_h : F := MvPolynomial.eval a (topYCoeffPoly h)
  have hcg : c_g ≠ 0 := ha_nz.1
  have hch : c_h ≠ 0 := ha_nz.2
  refine ⟨a, c_g, c_h, hcg, hch, ?_⟩
  dsimp only
  let f' := MvPolynomial.C (c_g * c_h)⁻¹ * monicShiftHom a f
  let g' := MvPolynomial.C c_g⁻¹ * monicShiftHom a g
  let h' := MvPolynomial.C c_h⁻¹ * monicShiftHom a h
  have hmul : f' = g' * h' := by
    dsimp only [f', g', h']
    rw [hprod, map_mul, mul_inv, map_mul]
    ring
  have htot_g : g'.totalDegree = g.totalDegree := by
    calc g'.totalDegree
        = (monicShiftHom a g).totalDegree := by
            refine le_antisymm ?_ ?_
            · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
              rw [MvPolynomial.totalDegree_C, Nat.zero_add]
            · have heq : monicShiftHom a g = MvPolynomial.C c_g * g' := by
                dsimp only [g']
                rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hcg, map_one, one_mul]
              conv_lhs => rw [heq]
              refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
              rw [MvPolynomial.totalDegree_C, Nat.zero_add]
      _ = g.totalDegree := totalDegree_monicShiftHom a g
  have htot_h : h'.totalDegree = h.totalDegree := by
    calc h'.totalDegree
        = (monicShiftHom a h).totalDegree := by
            refine le_antisymm ?_ ?_
            · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
              rw [MvPolynomial.totalDegree_C, Nat.zero_add]
            · have heq : monicShiftHom a h = MvPolynomial.C c_h * h' := by
                dsimp only [h']
                rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hch, map_one, one_mul]
              conv_lhs => rw [heq]
              refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
              rw [MvPolynomial.totalDegree_C, Nat.zero_add]
      _ = h.totalDegree := totalDegree_monicShiftHom a h
  have htot_f : f'.totalDegree = f.totalDegree := by
    have hcf : c_g * c_h ≠ 0 := mul_ne_zero hcg hch
    calc f'.totalDegree
        = (monicShiftHom a f).totalDegree := by
            refine le_antisymm ?_ ?_
            · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
              rw [MvPolynomial.totalDegree_C, Nat.zero_add]
            · have heq : monicShiftHom a f = MvPolynomial.C (c_g * c_h) * f' := by
                dsimp only [f']
                rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hcf, map_one, one_mul]
              conv_lhs => rw [heq]
              refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
              rw [MvPolynomial.totalDegree_C, Nat.zero_add]
      _ = f.totalDegree := totalDegree_monicShiftHom a f
  have hg_top : (MvPolynomial.finSuccEquiv F ℓ g').coeff g.totalDegree = 1 := by
    dsimp only [g']
    rw [map_mul, mv_finSuccEquiv_C, Polynomial.coeff_C_mul, finSuccEquiv_monicShiftHom_coeff_top,
      ← map_mul, inv_mul_cancel₀ hcg, map_one]
  have hh_top : (MvPolynomial.finSuccEquiv F ℓ h').coeff h.totalDegree = 1 := by
    dsimp only [h']
    rw [map_mul, mv_finSuccEquiv_C, Polynomial.coeff_C_mul, finSuccEquiv_monicShiftHom_coeff_top,
      ← map_mul, inv_mul_cancel₀ hch, map_one]
  have hg_mon := monic_finSuccEquiv_of_coeff_top (le_of_eq htot_g) hg_top
  have hh_mon := monic_finSuccEquiv_of_coeff_top (le_of_eq htot_h) hh_top
  have hf_mon : (MvPolynomial.finSuccEquiv F ℓ f').Monic ∧
      (MvPolynomial.finSuccEquiv F ℓ f').natDegree = f.totalDegree := by
    rw [hmul, map_mul]
    have hmon := hg_mon.1.mul hh_mon.1
    have hdeg : ((MvPolynomial.finSuccEquiv F ℓ g') * (MvPolynomial.finSuccEquiv F ℓ h')).natDegree =
        f.totalDegree := by
      rw [hg_mon.1.natDegree_mul hh_mon.1, hg_mon.2, hh_mon.2, hprod,
        totalDegree_mul_eq_of_ne_zero hg hh]
    exact ⟨hmon, hdeg⟩
  exact ⟨hmul, htot_f, htot_g, htot_h, hf_mon.1, hf_mon.2, hg_mon.1, hg_mon.2, hh_mon.1, hh_mon.2⟩

end MonicShift

/-! ## Section 2: Characteristic-Zero Multiplicity Elimination via `Y`-Derivatives -/

section MultiplicityElimination

/-- Every irreducible factor `g` dividing a nonzero `f : MvPolynomial (Fin n) F` has an exact
multiplicity `1 ≤ e ≤ f.totalDegree` and cofactor `q ≠ 0` such that `f = g^e * q` and `¬ (g ∣ q)`. -/
theorem exists_exact_power_of_irreducible {F : Type} [Field F] {n : Nat} :
    ∀ (d : Nat) (f g : MvPolynomial (Fin n) F),
      f.totalDegree ≤ d → f ≠ 0 → Irreducible g → g ∣ f →
      ∃ (e : Nat) (q : MvPolynomial (Fin n) F),
        1 ≤ e ∧ e ≤ f.totalDegree ∧ q ≠ 0 ∧ f = g ^ e * q ∧ ¬ (g ∣ q)
  | 0, f, g, hdeg, hf, hg_irr, hdvd => by
      exfalso
      rcases hdvd with ⟨q, rfl⟩
      have hgnz : g ≠ 0 := hg_irr.ne_zero
      have hqnz : q ≠ 0 := right_ne_zero_of_mul hf
      have hg1 := one_le_totalDegree_of_irreducible hg_irr
      have hmul := totalDegree_mul_eq_of_ne_zero hgnz hqnz
      omega
  | d + 1, f, g, hdeg, hf, hg_irr, hdvd => by
      rcases hdvd with ⟨q₁, hq₁⟩
      have hgnz : g ≠ 0 := hg_irr.ne_zero
      have hq₁_nz : q₁ ≠ 0 := by intro h0; rw [h0, mul_zero] at hq₁; exact hf hq₁
      have hg1 := one_le_totalDegree_of_irreducible hg_irr
      have htot := totalDegree_mul_eq_of_ne_zero hgnz hq₁_nz
      rw [← hq₁] at htot
      by_cases hdvd2 : g ∣ q₁
      · obtain ⟨e', q, he'1, he'le, hqnz, hq_eq, hnot⟩ :=
          exists_exact_power_of_irreducible d q₁ g (by omega) hq₁_nz hg_irr hdvd2
        refine ⟨e' + 1, q, by omega, by omega, hqnz, ?_, hnot⟩
        rw [hq₁, hq_eq, pow_succ', mul_assoc]
      · refine ⟨1, q₁, le_refl 1, by omega, hq₁_nz, ?_, hdvd2⟩
        rw [pow_one, hq₁]

/-- Over any characteristic-zero domain `A`, a monic polynomial `G : A[X]` of `natDegree ≥ 1` has
nonzero derivative and cannot divide its own derivative (`¬ (G ∣ G.derivative)`). -/
theorem not_dvd_derivative_of_monic {A : Type} [CommRing A] [IsDomain A] [CharZero A]
    {G : Polynomial A} (hG : G.Monic) (hdeg : 1 ≤ G.natDegree) :
    G.derivative ≠ 0 ∧ ¬ (G ∣ G.derivative) := by
  have hdnz : G.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  refine ⟨hdnz, ?_⟩
  rintro ⟨W, hW⟩
  have hwnz : W ≠ 0 := fun h0 => hdnz (by rw [hW, h0, mul_zero])
  have hlt : G.derivative.natDegree < G.natDegree := Polynomial.natDegree_derivative_lt (by omega)
  have hmul : (G * W).natDegree = G.natDegree + W.natDegree :=
    Polynomial.natDegree_mul hG.ne_zero hwnz
  rw [← hW] at hmul
  omega

/-- **Exact Power Derivative Reduction (`iterate_derivative_exact_power`):**
Over any characteristic-zero domain `A`, if `G` is prime of `natDegree ≥ 1` with `¬ (G ∣ G.derivative)`
and `¬ (G ∣ Q)`, then for every `k < e`, `∂^k (G^e * Q) = G^(e - k) * Q_k` with `¬ (G ∣ Q_k)`.
In particular (`k = e - 1`), `∂^{e-1} (G^e * Q) = G * H` with `¬ (G ∣ H)`. -/
theorem iterate_derivative_exact_power {A : Type} [CommRing A] [IsDomain A] [CharZero A]
    (G Q : Polynomial A) (hGp : Prime G) (hGdeg : 1 ≤ G.natDegree)
    (hGder : ¬ (G ∣ G.derivative)) (hQ : ¬ (G ∣ Q)) :
    ∀ e k : Nat, 1 ≤ e → k < e →
      ∃ Q_k : Polynomial A,
        Polynomial.derivative^[k] (G ^ e * Q) = G ^ (e - k) * Q_k ∧ ¬ (G ∣ Q_k) := by
  intro e k he
  induction k with
  | zero =>
      intro _
      exact ⟨Q, by simp, hQ⟩
  | succ k ih =>
      intro hlt
      obtain ⟨Q_k, hQk_eq, hQk_ndvd⟩ := ih (Nat.lt_of_succ_lt hlt)
      set m := e - (k + 1)
      have hm_add : e - k = m + 1 := by omega
      have hstep : Polynomial.derivative^[k + 1] (G ^ e * Q) =
          G ^ m * (Polynomial.C ((m + 1 : Nat) : A) * G.derivative * Q_k + G * Q_k.derivative) := by
        rw [Function.iterate_succ_apply', hQk_eq, hm_add]
        rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Nat.add_sub_cancel]
        ring
      let Q_next := Polynomial.C ((m + 1 : Nat) : A) * G.derivative * Q_k + G * Q_k.derivative
      refine ⟨Q_next, hstep, ?_⟩
      intro hdvd
      have hdvd_first : G ∣ Polynomial.C ((m + 1 : Nat) : A) * G.derivative * Q_k := by
        have h1 : G ∣ Q_next - G * Q_k.derivative := dvd_sub hdvd (dvd_mul_right G _)
        simpa [Q_next] using h1
      rcases hGp.dvd_or_dvd hdvd_first with hc | hQk
      · rcases hGp.dvd_or_dvd hc with hc_const | hder
        · have hcnz : ((m + 1 : Nat) : A) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rcases hc_const with ⟨W, hW⟩
          have hwnz : W ≠ 0 := fun h0 => by
            rw [h0, mul_zero] at hW
            exact (Polynomial.C_ne_zero.mpr hcnz) hW
          have hmul : (G * W).natDegree = G.natDegree + W.natDegree :=
            Polynomial.natDegree_mul hGp.ne_zero hwnz
          rw [← hW, Polynomial.natDegree_C] at hmul
          omega
        · exact hGder hder
      · exact hQk_ndvd hQk

private theorem natDegree_and_top_coeff_iterate_deriv {A : Type} [CommRing A] :
    ∀ (k d : Nat) (P : Polynomial A), P.natDegree ≤ d → k ≤ d →
      (Polynomial.derivative^[k] P).natDegree ≤ d - k ∧
      (Polynomial.derivative^[k] P).coeff (d - k) = (Nat.descFactorial d k : A) * P.coeff d
  | 0, d, P, hdeg, _ => by simp [hdeg]
  | k + 1, d, P, hdeg, hk => by
      have hih := natDegree_and_top_coeff_iterate_deriv k d P hdeg (Nat.le_of_succ_le hk)
      set R := Polynomial.derivative^[k] P
      have hstep_eq : Polynomial.derivative^[k + 1] P = R.derivative :=
        Function.iterate_succ_apply' Polynomial.derivative k P
      rw [hstep_eq]
      have hd_eq : d - k = (d - (k + 1)) + 1 := by omega
      refine ⟨?_, ?_⟩
      · by_cases hR0 : R.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hR0, Polynomial.derivative_C, Polynomial.natDegree_zero]
          exact Nat.zero_le _
        · have hlt := Polynomial.natDegree_derivative_lt hR0
          have h1 := hih.1
          omega
      · rw [Polynomial.coeff_derivative, ← hd_eq, hih.2, Nat.descFactorial_succ, Nat.cast_mul]
        have hk_nat : (d - (k + 1)) + 1 = d - k := by omega
        have hcast : ((d - (k + 1) : Nat) : A) + 1 = ((d - k : Nat) : A) := by
          rw [← hk_nat, Nat.cast_add, Nat.cast_one]
        rw [hcast]
        ring

/-- **Monic Derivative Normalization (`monic_scale_iterate_derivative`):**
If `P : (MvPolynomial (Fin ℓ) F)[Y]` is monic of degree `d_f` over `[Field F] [CharZero F]` and
`k ≤ d_f`, then `c_der := (Nat.descFactorial d_f k : F) ≠ 0` and
`Polynomial.C (MvPolynomial.C c_der⁻¹) * Polynomial.derivative^[k] P` is monic of degree `d_f - k`. -/
theorem monic_scale_iterate_derivative {F : Type} [Field F] [CharZero F] {ℓ : Nat}
    {P : Polynomial (MvPolynomial (Fin ℓ) F)} (hP : P.Monic) (k : Nat) (hk : k ≤ P.natDegree) :
    let d_f := P.natDegree
    let c_der : F := (Nat.descFactorial d_f k : F)
    c_der ≠ 0 ∧
    (Polynomial.C (MvPolynomial.C c_der⁻¹) * Polynomial.derivative^[k] P).Monic ∧
    (Polynomial.C (MvPolynomial.C c_der⁻¹) * Polynomial.derivative^[k] P).natDegree = d_f - k := by
  intro d_f c_der
  have hdesc_pos : 0 < Nat.descFactorial d_f k := Nat.descFactorial_pos.mpr hk
  have hc_nz : c_der ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdesc_pos)
  have hnd := natDegree_and_top_coeff_iterate_deriv k d_f P (le_refl d_f) hk
  have hlead_P : P.coeff d_f = 1 := hP.leadingCoeff
  have hcoeff_top :
      (Polynomial.C (MvPolynomial.C c_der⁻¹) * Polynomial.derivative^[k] P).coeff (d_f - k) = 1 := by
    rw [Polynomial.coeff_C_mul, hnd.2, hlead_P, mul_one]
    have hcast : (Nat.descFactorial d_f k : MvPolynomial (Fin ℓ) F) = MvPolynomial.C c_der := by
      simp [c_der]
    rw [hcast, ← map_mul, inv_mul_cancel₀ hc_nz, map_one]
  have hdeg_le :
      (Polynomial.C (MvPolynomial.C c_der⁻¹) * Polynomial.derivative^[k] P).natDegree ≤ d_f - k :=
    le_trans (Polynomial.natDegree_C_mul_le _ _) hnd.1
  have hdeg_ge :
      d_f - k ≤ (Polynomial.C (MvPolynomial.C c_der⁻¹) * Polynomial.derivative^[k] P).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact one_ne_zero)
  have hdeg_eq :
      (Polynomial.C (MvPolynomial.C c_der⁻¹) * Polynomial.derivative^[k] P).natDegree = d_f - k :=
    le_antisymm hdeg_le hdeg_ge
  refine ⟨hc_nz, ?_, hdeg_eq⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff_top]

/-- Iterated `Y`-differentiation reduces `totalDegree` by at least `k` (`≤ P.totalDegree - k`). -/
theorem totalDegree_iterate_deriv_Y_sub_le {R : Type} [CommRing R] {ℓ : Nat}
    (P : MvPolynomial (Fin (ℓ + 1)) R) (k : Nat) :
    ((MvPolynomial.finSuccEquiv R ℓ).symm
      (Polynomial.derivative^[k] (MvPolynomial.finSuccEquiv R ℓ P))).totalDegree ≤
      P.totalDegree - k := by
  have hstep : ∀ Q : MvPolynomial (Fin (ℓ + 1)) R,
      ((MvPolynomial.finSuccEquiv R ℓ).symm
        ((MvPolynomial.finSuccEquiv R ℓ Q).derivative)).totalDegree ≤ Q.totalDegree - 1 := by
    intro Q
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun s hs => ?_
    have hc : ((MvPolynomial.finSuccEquiv R ℓ).symm
        (MvPolynomial.finSuccEquiv R ℓ Q).derivative).coeff s ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hs
    have hcoeff_eq : ∀ u : Fin (ℓ + 1) →₀ Nat,
        ((MvPolynomial.finSuccEquiv R ℓ).symm (MvPolynomial.finSuccEquiv R ℓ Q).derivative).coeff u =
          ((u 0 + 1 : Nat) : R) * Q.coeff (Finsupp.cons (u 0 + 1) (Finsupp.tail u)) := by
      intro u
      have hu : u = Finsupp.cons (u 0) (Finsupp.tail u) := by
        ext v; refine Fin.cases rfl (fun j => rfl) v
      conv_lhs => rw [hu]
      rw [← MvPolynomial.finSuccEquiv_coeff_coeff]
      simp only [AlgEquiv.apply_symm_apply, Polynomial.coeff_derivative]
      have hnat : ((u 0 : MvPolynomial (Fin ℓ) R) + 1) =
          MvPolynomial.C ((u 0 + 1 : Nat) : R) := by
        rw [← map_natCast (MvPolynomial.C : R →+* MvPolynomial (Fin ℓ) R),
          ← map_one (MvPolynomial.C : R →+* MvPolynomial (Fin ℓ) R),
          ← map_add (MvPolynomial.C : R →+* MvPolynomial (Fin ℓ) R),
          Nat.cast_add, Nat.cast_one]
      rw [hnat, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.finSuccEquiv_coeff_coeff]
    rw [hcoeff_eq s] at hc
    have hq_nz : Q.coeff (Finsupp.cons (s 0 + 1) (Finsupp.tail s)) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hc; exact hc rfl
    have hmem : Finsupp.cons (s 0 + 1) (Finsupp.tail s) ∈ Q.support :=
      MvPolynomial.mem_support_iff.mpr hq_nz
    have hle := MvPolynomial.le_totalDegree hmem
    have hsum1 : s.sum (fun _ e => e) = s 0 + (Finsupp.tail s).sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ,
        Finsupp.sum_fintype _ _ (fun _ => rfl)]
      rfl
    have hsum2 : (Finsupp.cons (s 0 + 1) (Finsupp.tail s)).sum (fun _ e => e) =
        (s 0 + 1) + (Finsupp.tail s).sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ,
        Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp
    omega
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      set Q := (MvPolynomial.finSuccEquiv R ℓ).symm
        (Polynomial.derivative^[k] (MvPolynomial.finSuccEquiv R ℓ P))
      have heq : (MvPolynomial.finSuccEquiv R ℓ).symm
          (Polynomial.derivative^[k] (MvPolynomial.finSuccEquiv R ℓ P)).derivative =
          (MvPolynomial.finSuccEquiv R ℓ).symm
            ((MvPolynomial.finSuccEquiv R ℓ Q).derivative) := by
        dsimp only [Q]
        rw [AlgEquiv.apply_symm_apply]
      rw [heq]
      exact le_trans (hstep Q) (by omega)

/-- Iterated `Y`-differentiation does not increase multivariate `totalDegree`. -/
theorem totalDegree_iterate_deriv_Y_le {R : Type} [CommRing R] {ℓ : Nat}
    (P : MvPolynomial (Fin (ℓ + 1)) R) (k : Nat) :
    ((MvPolynomial.finSuccEquiv R ℓ).symm
      (Polynomial.derivative^[k] (MvPolynomial.finSuccEquiv R ℓ P))).totalDegree ≤ P.totalDegree :=
  le_trans (totalDegree_iterate_deriv_Y_sub_le P k) (Nat.sub_le _ _)

/-- Multiplicity-elimination circuit compiler: computes `c_der⁻¹ * ∂_Y^{e-1} C_f'(Y, z)` using
`derivWCircuit` and `scaleCircuit`, with size completely independent of multiplicity `e`. -/
noncomputable def multiplicityElimCircuit {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {ℓ : Nat} (e d_f : Nat) (C_f' : AlgCircuit F (ℓ + 1)) : AlgCircuit F (ℓ + 1) :=
  let c_der : F := (Nat.descFactorial d_f (e - 1) : F)
  scaleCircuit c_der⁻¹ (derivWCircuit C_f'.formalDegree (e - 1) C_f')

/-- Exact specification of `multiplicityElimCircuit`. -/
theorem multiplicityElimCircuit_spec {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {ℓ : Nat} (e d_f : Nat) (C_f' : AlgCircuit F (ℓ + 1)) :
    let c_der : F := (Nat.descFactorial d_f (e - 1) : F)
    MvPolynomial.finSuccEquiv F ℓ (multiplicityElimCircuit e d_f C_f').toMvPoly =
      Polynomial.C (MvPolynomial.C c_der⁻¹) *
        Polynomial.derivative^[e - 1] (MvPolynomial.finSuccEquiv F ℓ C_f'.toMvPoly) ∧
    (multiplicityElimCircuit e d_f C_f').numGates ≤
      (C_f'.formalDegree + 1) * (C_f'.numGates + 3 * C_f'.formalDegree + 4) + 2 * ℓ + 10 ∧
    (multiplicityElimCircuit e d_f C_f').formalDegree ≤ 2 * C_f'.formalDegree := by
  intro c_der
  have hder := derivWCircuit_spec C_f'.formalDegree (e - 1) C_f' (le_refl _)
  have hsc := scaleCircuit_spec c_der⁻¹ (derivWCircuit C_f'.formalDegree (e - 1) C_f')
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [multiplicityElimCircuit]
    rw [hsc.1, map_mul, mv_finSuccEquiv_C, hder.1]
  · change (scaleCircuit c_der⁻¹ (derivWCircuit C_f'.formalDegree (e - 1) C_f')).numGates ≤ _
    rw [hsc.2.1]
    have h2 := hder.2.1
    omega
  · change (scaleCircuit c_der⁻¹ (derivWCircuit C_f'.formalDegree (e - 1) C_f')).formalDegree ≤ _
    exact le_trans hsc.2.2 (by have h2 := hder.2.2; omega)

end MultiplicityElimination

/-! ## Section 3: Coprime Base-Point Specialization & Combined Preprocessing -/

section CoprimeSpecialization

/-- If `G, H : A[Y]` with `G.Monic` and `¬ (G ∣ H)`, then `G` does not divide `H` over
`FractionRing A`. -/
theorem not_dvd_fractionRing_of_monic_not_dvd {A : Type} [CommRing A] [IsDomain A]
    {G H : Polynomial A} (hGm : G.Monic) (hndvd : ¬ (G ∣ H)) :
    ¬ (G.map (algebraMap A (FractionRing A)) ∣ H.map (algebraMap A (FractionRing A))) := by
  rintro ⟨q, hq⟩
  have hGmK : (G.map (algebraMap A (FractionRing A))).Monic := hGm.map _
  have hmodK : H.map (algebraMap A (FractionRing A)) %ₘ G.map (algebraMap A (FractionRing A)) = 0 := by
    have hdeg0 : (0 : Polynomial (FractionRing A)).degree <
        (G.map (algebraMap A (FractionRing A))).degree := by
      rw [Polynomial.degree_zero]
      exact WithBot.bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hGmK.ne_zero)
    exact (Polynomial.div_modByMonic_unique q 0 hGmK ⟨by rw [zero_add, hq], hdeg0⟩).2
  rw [← Polynomial.map_modByMonic (algebraMap A (FractionRing A)) hGm] at hmodK
  have hmodA : H %ₘ G = 0 :=
    Polynomial.map_injective (algebraMap A (FractionRing A)) (IsFractionRing.injective A _)
      (by simpa using hmodK)
  have hdvd : G ∣ H := ⟨H /ₘ G, by
    have h := Polynomial.modByMonic_add_div H G
    rw [hmodA, zero_add] at h
    exact h.symm⟩
  exact hndvd hdvd

/-- Over `A = MvPolynomial (Fin ℓ) F`, if `G, H : A[Y]` satisfy `G.Monic` and `IsRelPrime G H`,
then `G` and `H` are coprime over `K = FractionRing A`. -/
theorem isCoprime_fractionRing_of_isRelPrime {F : Type} [Field F] {ℓ : Nat}
    {G H : Polynomial (MvPolynomial (Fin ℓ) F)} (hGm : G.Monic) (hrel : IsRelPrime G H) :
    IsCoprime (G.map (algebraMap (MvPolynomial (Fin ℓ) F) (FractionRing (MvPolynomial (Fin ℓ) F))))
      (H.map (algebraMap (MvPolynomial (Fin ℓ) F) (FractionRing (MvPolynomial (Fin ℓ) F)))) := by
  let A := MvPolynomial (Fin ℓ) F
  let K := FractionRing A
  let : NormalizedGCDMonoid A := Classical.arbitrary _
  apply IsRelPrime.isCoprime
  intro d hdG hdH
  have hd_nz : d ≠ 0 := ne_zero_of_dvd_ne_zero (hGm.map (algebraMap A K)).ne_zero hdG
  let d_int : Polynomial A := IsLocalization.integerNormalization (nonZeroDivisors A) d
  obtain ⟨c, hc_mem, hc_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) d
  have hc_nz : c ≠ 0 := nonZeroDivisors.ne_zero hc_mem
  have hc_k_nz : algebraMap A K c ≠ 0 := fun h =>
    hc_nz ((injective_iff_map_eq_zero (algebraMap A K)).mp (IsFractionRing.injective A K) c h)
  have hd_int_nz : d_int ≠ 0 := by
    intro h0
    have hsmul : c • d = 0 := by
      dsimp only [d_int] at h0
      rw [← hc_eq, h0, Polynomial.map_zero]
    rw [Algebra.smul_def] at hsmul
    have hC_nz : (algebraMap A (Polynomial K) c) ≠ 0 := by
      intro h0'
      have : Polynomial.C (algebraMap A K c) = 0 := h0'
      exact hc_k_nz (Polynomial.C_eq_zero.mp this)
    exact hd_nz (eq_zero_of_ne_zero_of_mul_left_eq_zero hC_nz hsmul)
  let pA : Polynomial A := d_int.primPart
  have hpA_prim : pA.IsPrimitive := Polynomial.isPrimitive_primPart d_int
  have hcontent_nz : d_int.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hd_int_nz
  have hpA_map_eq : pA.map (algebraMap A K) * Polynomial.C (algebraMap A K d_int.content) =
      Polynomial.C (algebraMap A K c) * d := by
    have heq := d_int.eq_C_content_mul_primPart
    have hmap : d_int.map (algebraMap A K) =
        Polynomial.C (algebraMap A K d_int.content) * pA.map (algebraMap A K) := by
      conv_lhs => rw [heq]
      rw [Polynomial.map_mul, Polynomial.map_C]
    have hsm : c • d = Polynomial.C (algebraMap A K c) * d := by
      rw [Algebra.smul_def]; rfl
    rw [mul_comm (pA.map (algebraMap A K)), ← hmap]
    exact hc_eq.trans hsm
  have hc_u : IsUnit (Polynomial.C (algebraMap A K c)) :=
    Polynomial.isUnit_C.mpr (Ne.isUnit hc_k_nz)
  have hpA_dvd_K_G : pA.map (algebraMap A K) ∣ G.map (algebraMap A K) := by
    rcases hdG with ⟨w, hw⟩
    refine ⟨Polynomial.C (algebraMap A K d_int.content) * (Polynomial.C (algebraMap A K c)⁻¹ * w), ?_⟩
    calc G.map (algebraMap A K)
        = (Polynomial.C (algebraMap A K c) * d) * (Polynomial.C (algebraMap A K c)⁻¹ * w) := by
            rw [hw]
            calc d * w = (Polynomial.C (algebraMap A K c) * Polynomial.C (algebraMap A K c)⁻¹) * (d * w) := by
                    rw [← Polynomial.C_mul, mul_inv_cancel₀ hc_k_nz, Polynomial.C_1, one_mul]
              _ = Polynomial.C (algebraMap A K c) * d * (Polynomial.C (algebraMap A K c)⁻¹ * w) := by ring
      _ = (pA.map (algebraMap A K) * Polynomial.C (algebraMap A K d_int.content)) *
            (Polynomial.C (algebraMap A K c)⁻¹ * w) := by rw [hpA_map_eq]
      _ = pA.map (algebraMap A K) *
            (Polynomial.C (algebraMap A K d_int.content) * (Polynomial.C (algebraMap A K c)⁻¹ * w)) := by
            ring
  have hpA_dvd_K_H : pA.map (algebraMap A K) ∣ H.map (algebraMap A K) := by
    rcases hdH with ⟨w, hw⟩
    refine ⟨Polynomial.C (algebraMap A K d_int.content) * (Polynomial.C (algebraMap A K c)⁻¹ * w), ?_⟩
    calc H.map (algebraMap A K)
        = (Polynomial.C (algebraMap A K c) * d) * (Polynomial.C (algebraMap A K c)⁻¹ * w) := by
            rw [hw]
            calc d * w = (Polynomial.C (algebraMap A K c) * Polynomial.C (algebraMap A K c)⁻¹) * (d * w) := by
                    rw [← Polynomial.C_mul, mul_inv_cancel₀ hc_k_nz, Polynomial.C_1, one_mul]
              _ = Polynomial.C (algebraMap A K c) * d * (Polynomial.C (algebraMap A K c)⁻¹ * w) := by ring
      _ = (pA.map (algebraMap A K) * Polynomial.C (algebraMap A K d_int.content)) *
            (Polynomial.C (algebraMap A K c)⁻¹ * w) := by rw [hpA_map_eq]
      _ = pA.map (algebraMap A K) *
            (Polynomial.C (algebraMap A K d_int.content) * (Polynomial.C (algebraMap A K c)⁻¹ * w)) := by
            ring
  have hpA_dvd_G : pA ∣ G := hpA_prim.dvd_of_fraction_map_dvd_fraction_map hpA_dvd_K_G
  have hpA_dvd_H : pA ∣ H := hpA_prim.dvd_of_fraction_map_dvd_fraction_map hpA_dvd_K_H
  have hpA_unit : IsUnit pA := hrel hpA_dvd_G hpA_dvd_H
  have hpA_map_unit : IsUnit (pA.map (algebraMap A K)) :=
    (Polynomial.mapRingHom (algebraMap A K)).isUnit_map hpA_unit
  have hd_prod_unit : IsUnit (Polynomial.C (algebraMap A K c) * d) := by
    rw [← hpA_map_eq]
    refine hpA_map_unit.mul (Polynomial.isUnit_C.mpr (Ne.isUnit ?_))
    exact fun h => hcontent_nz ((injective_iff_map_eq_zero (algebraMap A K)).mp
      (IsFractionRing.injective A K) d_int.content h)
  exact isUnit_of_mul_isUnit_right hd_prod_unit

/-- Over `A = MvPolynomial (Fin ℓ) F`, if `G` is prime, monic, and `¬ (G ∣ H)`, then `G` and `H`
are coprime over `FractionRing A`. -/
theorem isCoprime_fractionRing_of_prime_not_dvd {F : Type} [Field F] {ℓ : Nat}
    {G H : Polynomial (MvPolynomial (Fin ℓ) F)} (hGp : Prime G) (hGm : G.Monic)
    (hndvd : ¬ (G ∣ H)) :
    IsCoprime (G.map (algebraMap (MvPolynomial (Fin ℓ) F) (FractionRing (MvPolynomial (Fin ℓ) F))))
      (H.map (algebraMap (MvPolynomial (Fin ℓ) F) (FractionRing (MvPolynomial (Fin ℓ) F)))) := by
  apply isCoprime_fractionRing_of_isRelPrime hGm
  intro d hdG hdH
  rcases hdG with ⟨w, hw⟩
  rcases hGp.irreducible.isUnit_or_isUnit hw with hu | hwu
  · exact hu
  · exfalso
    rcases hwu with ⟨u, hu⟩
    apply hndvd
    exact dvd_trans ⟨(u⁻¹ : (Polynomial (MvPolynomial (Fin ℓ) F))ˣ), by
      rw [hw, mul_assoc, ← hu, Units.mul_inv, mul_one]⟩ hdH

private theorem clear_poly_denominators {A : Type} [CommRing A] [IsDomain A] :
    ∀ (N : Nat) (p : Polynomial (FractionRing A)), p.natDegree ≤ N →
      ∃ (r : A) (p' : Polynomial A), r ≠ 0 ∧
        p'.map (algebraMap A (FractionRing A)) = Polynomial.C (algebraMap A (FractionRing A) r) * p
  | 0, p, hdeg => by
      have hpC : p = Polynomial.C (p.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
      obtain ⟨num, den, hden, hdiv⟩ := IsFractionRing.div_surjective A (p.coeff 0)
      have hden_nz : den ≠ 0 := nonZeroDivisors.ne_zero hden
      have hdenK : algebraMap A (FractionRing A) den ≠ 0 := fun h =>
        hden_nz ((injective_iff_map_eq_zero (algebraMap A (FractionRing A))).mp
          (IsFractionRing.injective A (FractionRing A)) den h)
      refine ⟨den, Polynomial.C num, hden_nz, ?_⟩
      rw [Polynomial.map_C, hpC, ← Polynomial.C_mul, ← hdiv]
      congr 1
      rw [mul_div_cancel₀ _ hdenK]
  | N + 1, p, hdeg => by
      let q := p.erase (N + 1)
      have hq_deg : q.natDegree ≤ N := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro m hm
        by_cases hm1 : m = N + 1
        · subst hm1; simp [q]
        · rw [Polynomial.coeff_erase]
          simp only [hm1, ↓reduceIte]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      obtain ⟨r₁, q', hr₁, hq'⟩ := clear_poly_denominators N q hq_deg
      obtain ⟨num, den, hden, hdiv⟩ := IsFractionRing.div_surjective A (p.coeff (N + 1))
      have hden_nz : den ≠ 0 := nonZeroDivisors.ne_zero hden
      have hdenK : algebraMap A (FractionRing A) den ≠ 0 := fun h =>
        hden_nz ((injective_iff_map_eq_zero (algebraMap A (FractionRing A))).mp
          (IsFractionRing.injective A (FractionRing A)) den h)
      have hp_decomp : p = q + Polynomial.C (p.coeff (N + 1)) * Polynomial.X ^ (N + 1) := by
        ext m
        rw [Polynomial.coeff_add, Polynomial.coeff_erase, Polynomial.coeff_C_mul_X_pow]
        by_cases hm : m = N + 1
        · subst hm; simp
        · simp [hm, Ne.symm hm]
      refine ⟨den * r₁, Polynomial.C den * q' + Polynomial.C (r₁ * num) * Polynomial.X ^ (N + 1),
        mul_ne_zero hden_nz hr₁, ?_⟩
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, hq']
      conv_rhs => rw [hp_decomp]
      rw [map_mul (algebraMap A (FractionRing A)), map_mul Polynomial.C, mul_add]
      congr 1
      · rw [map_mul (algebraMap A (FractionRing A)), Polynomial.C_mul]
        ring
      · rw [← hdiv]
        have heq : algebraMap A (FractionRing A) den *
            (algebraMap A (FractionRing A) num / algebraMap A (FractionRing A) den) =
            algebraMap A (FractionRing A) num := mul_div_cancel₀ _ hdenK
        rw [map_mul (algebraMap A (FractionRing A)), map_mul Polynomial.C]
        calc Polynomial.C (algebraMap A (FractionRing A) r₁) *
                Polynomial.C (algebraMap A (FractionRing A) num) * Polynomial.X ^ (N + 1)
            = Polynomial.C (algebraMap A (FractionRing A) r₁) *
                Polynomial.C (algebraMap A (FractionRing A) den *
                  (algebraMap A (FractionRing A) num / algebraMap A (FractionRing A) den)) *
                Polynomial.X ^ (N + 1) := by rw [heq]
          _ = (Polynomial.C (algebraMap A (FractionRing A) den) *
                Polynomial.C (algebraMap A (FractionRing A) r₁)) *
                (Polynomial.C (algebraMap A (FractionRing A) num / algebraMap A (FractionRing A) den) *
                  Polynomial.X ^ (N + 1)) := by rw [map_mul Polynomial.C]; ring

/-- Lift a coprime pair over `FractionRing A` to an explicit polynomial Bézout identity
`U * G + V * H = C R₀` over `A` with `R₀ ≠ 0`. -/
theorem exists_coprime_bezout_lift {A : Type} [CommRing A] [IsDomain A] {G H : Polynomial A}
    (hcop : IsCoprime (G.map (algebraMap A (FractionRing A)))
      (H.map (algebraMap A (FractionRing A)))) :
    ∃ (R₀ : A) (U V : Polynomial A), R₀ ≠ 0 ∧ U * G + V * H = Polynomial.C R₀ := by
  obtain ⟨U_K, V_K, hUV⟩ := hcop
  obtain ⟨r₁, U₁, hr₁, hU₁⟩ := clear_poly_denominators U_K.natDegree U_K (le_refl _)
  obtain ⟨r₂, V₁, hr₂, hV₁⟩ := clear_poly_denominators V_K.natDegree V_K (le_refl _)
  refine ⟨r₁ * r₂, Polynomial.C r₂ * U₁, Polynomial.C r₁ * V₁, mul_ne_zero hr₁ hr₂, ?_⟩
  apply Polynomial.map_injective (algebraMap A (FractionRing A)) (IsFractionRing.injective A (FractionRing A))
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, hU₁, hV₁]
  have hring : Polynomial.C (algebraMap A (FractionRing A) r₂) *
        (Polynomial.C (algebraMap A (FractionRing A) r₁) * U_K) *
        G.map (algebraMap A (FractionRing A)) +
      Polynomial.C (algebraMap A (FractionRing A) r₁) *
        (Polynomial.C (algebraMap A (FractionRing A) r₂) * V_K) *
        H.map (algebraMap A (FractionRing A)) =
      Polynomial.C (algebraMap A (FractionRing A) (r₁ * r₂)) *
        (U_K * G.map (algebraMap A (FractionRing A)) +
         V_K * H.map (algebraMap A (FractionRing A))) := by
    rw [map_mul, Polynomial.C_mul]; ring
  rw [hring, hUV, mul_one]

/-- **Coprime Specialization Point (`exists_coprime_eval_point`):**
Given monic `G, H : (MvPolynomial (Fin ℓ) F)[Y]` over `[Field F] [CharZero F] [DecidableEq F]`
that are coprime over `FractionRing (MvPolynomial (Fin ℓ) F)`, there exists `b : Fin ℓ → F` such
that `G.map (MvPolynomial.eval b)` and `H.map (MvPolynomial.eval b)` are monic of unchanged degrees
and coprime in `F[Y]`. -/
theorem exists_coprime_eval_point {F : Type} [Field F] [CharZero F] [DecidableEq F] {ℓ : Nat}
    {G H : Polynomial (MvPolynomial (Fin ℓ) F)} (hGm : G.Monic) (hHm : H.Monic)
    (hcop : IsCoprime (G.map (algebraMap (MvPolynomial (Fin ℓ) F) (FractionRing (MvPolynomial (Fin ℓ) F))))
      (H.map (algebraMap (MvPolynomial (Fin ℓ) F) (FractionRing (MvPolynomial (Fin ℓ) F))))) :
    ∃ b : Fin ℓ → F,
      let g₀ := G.map (MvPolynomial.eval b : MvPolynomial (Fin ℓ) F →+* F)
      let h₀ := H.map (MvPolynomial.eval b : MvPolynomial (Fin ℓ) F →+* F)
      g₀.Monic ∧ g₀.natDegree = G.natDegree ∧
      h₀.Monic ∧ h₀.natDegree = H.natDegree ∧
      IsCoprime g₀ h₀ := by
  obtain ⟨R₀, U, V, hR₀_nz, hUV⟩ := exists_coprime_bezout_lift hcop
  obtain ⟨b, _, hb_nz⟩ := schwartz_zippel_charZero_exists hR₀_nz
  let ev : MvPolynomial (Fin ℓ) F →+* F := MvPolynomial.eval b
  have hbv : ev R₀ ≠ 0 := hb_nz
  refine ⟨b, hGm.map ev, hGm.natDegree_map ev, hHm.map ev, hHm.natDegree_map ev, ?_⟩
  refine ⟨Polynomial.C (ev R₀)⁻¹ * U.map ev, Polynomial.C (ev R₀)⁻¹ * V.map ev, ?_⟩
  have hmap := congrArg (Polynomial.map ev) hUV
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C] at hmap
  calc (Polynomial.C (ev R₀)⁻¹ * U.map ev) * G.map ev +
        (Polynomial.C (ev R₀)⁻¹ * V.map ev) * H.map ev
      = Polynomial.C (ev R₀)⁻¹ * (U.map ev * G.map ev + V.map ev * H.map ev) := by ring
    _ = Polynomial.C (ev R₀)⁻¹ * Polynomial.C (ev R₀) := by rw [hmap]
    _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hbv, Polynomial.C_1]

/-- Apply `shiftHom b` coefficient-wise to `MvPolynomial (Fin (ℓ + 1)) R` and verify commutation
with `finSuccEquiv`. -/
noncomputable def shiftZPoly {R : Type} [CommRing R] {ℓ : Nat} (b : Fin ℓ → R)
    (P : MvPolynomial (Fin (ℓ + 1)) R) : MvPolynomial (Fin (ℓ + 1)) R :=
  (MvPolynomial.finSuccEquiv R ℓ).symm
    ((MvPolynomial.finSuccEquiv R ℓ P).map (shiftHom b).toRingHom)

/-- `shiftZPoly b` as a ring equivalence with inverse `shiftZPoly (-b)`. -/
noncomputable def shiftZEquiv {R : Type} [CommRing R] {ℓ : Nat} (b : Fin ℓ → R) :
    MvPolynomial (Fin (ℓ + 1)) R ≃+* MvPolynomial (Fin (ℓ + 1)) R where
  toFun := shiftZPoly b
  invFun := shiftZPoly (-b)
  left_inv := fun P => by
    unfold shiftZPoly
    rw [AlgEquiv.apply_symm_apply, Polynomial.map_map]
    have hcomp : (shiftHom (-b)).toRingHom.comp (shiftHom b).toRingHom = RingHom.id _ := by
      ext r
      · simp
      · simp [shiftHom]
    rw [hcomp, Polynomial.map_id, AlgEquiv.symm_apply_apply]
  right_inv := fun P => by
    unfold shiftZPoly
    rw [AlgEquiv.apply_symm_apply, Polynomial.map_map]
    have hcomp : (shiftHom b).toRingHom.comp (shiftHom (-b)).toRingHom = RingHom.id _ := by
      ext r
      · simp
      · simp [shiftHom]
    rw [hcomp, Polynomial.map_id, AlgEquiv.symm_apply_apply]
  map_mul' := fun P Q => by
    unfold shiftZPoly
    simp only [map_mul, Polynomial.map_mul]
  map_add' := fun P Q => by
    unfold shiftZPoly
    simp only [map_add, Polynomial.map_add]

/-- `shiftZPoly b` commutes with `finSuccEquiv`. -/
@[simp] theorem finSuccEquiv_shiftZPoly {R : Type} [CommRing R] {ℓ : Nat} (b : Fin ℓ → R)
    (P : MvPolynomial (Fin (ℓ + 1)) R) :
    MvPolynomial.finSuccEquiv R ℓ (shiftZPoly b P) =
      (MvPolynomial.finSuccEquiv R ℓ P).map (shiftHom b).toRingHom := by
  simp [shiftZPoly]

/-- `shiftZPoly b` preserves total degree. -/
theorem totalDegree_shiftZPoly {R : Type} [CommRing R] {ℓ : Nat} (b : Fin ℓ → R)
    (P : MvPolynomial (Fin (ℓ + 1)) R) :
    (shiftZPoly b P).totalDegree = P.totalDegree := by
  have hle : ∀ (c : Fin ℓ → R) (Q : MvPolynomial (Fin (ℓ + 1)) R),
      (shiftZPoly c Q).totalDegree ≤ Q.totalDegree := by
    intro c Q
    have hbind : shiftZPoly c Q = MvPolynomial.bind₁
        (Fin.cons (α := fun _ => MvPolynomial (Fin (ℓ + 1)) R) (MvPolynomial.X 0)
          (fun j : Fin ℓ => MvPolynomial.X j.succ + MvPolynomial.C (c j))) Q := by
      apply (MvPolynomial.finSuccEquiv R ℓ).injective
      rw [finSuccEquiv_shiftZPoly]
      induction Q using MvPolynomial.induction_on with
      | C r =>
          rw [mv_finSuccEquiv_C, Polynomial.map_C, MvPolynomial.bind₁_C_right, mv_finSuccEquiv_C]
          simp
      | add q₁ q₂ ih₁ ih₂ =>
          rw [map_add, Polynomial.map_add, map_add, map_add, ih₁, ih₂]
      | mul_X q v ih =>
          rw [map_mul, Polynomial.map_mul, map_mul, map_mul, ih, MvPolynomial.bind₁_X_right]
          congr 1
          refine Fin.cases ?_ (fun j => ?_) v
          · simp [MvPolynomial.finSuccEquiv_X_zero]
          · simp [MvPolynomial.finSuccEquiv_X_succ, shiftHom, mv_finSuccEquiv_C]
    rw [hbind]
    have hdeg1 : ∀ v : Fin (ℓ + 1),
        (Fin.cons (α := fun _ => MvPolynomial (Fin (ℓ + 1)) R) (MvPolynomial.X 0)
          (fun j : Fin ℓ => MvPolynomial.X j.succ + MvPolynomial.C (c j)) v).totalDegree ≤ 1 := by
      intro v
      refine Fin.cases ?_ (fun j => ?_) v
      · exact mv_totalDegree_X_le 0
      · simp only [Fin.cons_succ]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (mv_totalDegree_X_le j.succ) ?_)
        rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
    simpa [Nat.mul_one] using totalDegree_bind₁_le _ 1 hdeg1 Q
  refine le_antisymm (hle b P) ?_
  calc P.totalDegree
      = (shiftZPoly (-b) (shiftZPoly b P)).totalDegree := by
          rw [show shiftZPoly (-b) (shiftZPoly b P) = P from (shiftZEquiv b).left_inv P]
    _ ≤ (shiftZPoly b P).totalDegree := hle (-b) _

/-- Specializing `shiftZPoly b P` at `z = 0` equals specializing `P` at `z = b`. -/
theorem eval0_finSuccEquiv_shiftZPoly {R : Type} [CommRing R] {ℓ : Nat}
    (b : Fin ℓ → R) (P : MvPolynomial (Fin (ℓ + 1)) R) :
    (MvPolynomial.finSuccEquiv R ℓ (shiftZPoly b P)).map (MvPolynomial.eval 0 : _ →+* R) =
      (MvPolynomial.finSuccEquiv R ℓ P).map (MvPolynomial.eval b : _ →+* R) := by
  rw [finSuccEquiv_shiftZPoly, Polynomial.map_map]
  congr 1
  ext r
  · simp
  · simp [shiftHom]

/-- `shiftZCircuitRec b C` computes `shiftZPoly b C.toMvPoly`. -/
theorem shiftZCircuitRec_toMvPoly {F : Type} [CommRing F] {ℓ : Nat}
    (b : Fin ℓ → F) (C : AlgCircuit F (ℓ + 1)) :
    (shiftZCircuitRec b C).toMvPoly = shiftZPoly b C.toMvPoly := by
  apply (MvPolynomial.finSuccEquiv F ℓ).injective
  rw [finSuccEquiv_shiftZPoly]
  exact (shiftZCircuitRec_spec b C).1

/-- Circuit inverse of `shiftZPoly b` + unscaling + inverse monic shift: transforms a circuit for
`g_t = shiftZPoly b (C c_g⁻¹ * monicShiftHom a g)` back into an exact circuit for `g`, adding
`8 * ℓ + 14` gates and preserving `formalDegree`. -/
def unpreprocessFactorCircuit {F : Type} [CommRing F] {ℓ : Nat}
    (a b : Fin ℓ → F) (c_g : F) (C_gt : AlgCircuit F (ℓ + 1)) : AlgCircuit F (ℓ + 1) :=
  monicShiftCircuit (-a) (scaleCircuit c_g (shiftZCircuitRec (-b) C_gt))

/-- Exact specification of `unpreprocessFactorCircuit`. -/
theorem unpreprocessFactorCircuit_spec {F : Type} [Field F] {ℓ : Nat}
    (a b : Fin ℓ → F) {c_g : F} (hcg : c_g ≠ 0)
    (g : MvPolynomial (Fin (ℓ + 1)) F) (C_gt : AlgCircuit F (ℓ + 1))
    (hgt : C_gt.toMvPoly = shiftZPoly b (MvPolynomial.C c_g⁻¹ * monicShiftHom a g)) :
    (unpreprocessFactorCircuit a b c_g C_gt).toMvPoly = g ∧
    (unpreprocessFactorCircuit a b c_g C_gt).numGates = C_gt.numGates + 8 * ℓ + 14 ∧
    (unpreprocessFactorCircuit a b c_g C_gt).formalDegree ≤ C_gt.formalDegree := by
  dsimp only [unpreprocessFactorCircuit]
  have hm := monicShiftCircuit_spec (-a) (scaleCircuit c_g (shiftZCircuitRec (-b) C_gt))
  have hs := scaleCircuit_spec c_g (shiftZCircuitRec (-b) C_gt)
  have hz := shiftZCircuitRec_spec (-b) C_gt
  have hz_mv : (shiftZCircuitRec (-b) C_gt).toMvPoly =
      MvPolynomial.C c_g⁻¹ * monicShiftHom a g := by
    rw [shiftZCircuitRec_toMvPoly (-b) C_gt, hgt]
    exact (shiftZEquiv b).left_inv _
  refine ⟨?_, ?_, ?_⟩
  · rw [hm.1, hs.1, hz_mv, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcg, map_one, one_mul,
      monicShiftHom_neg_comp]
  · rw [hm.2.1, hs.2.1, hz.2.1]; omega
  · exact le_trans hm.2.2 (le_trans hs.2.2 hz.2.2)

private theorem totalDegree_pow_eq_mul_of_ne_zero {R : Type} [CommRing R] [IsDomain R] {σ : Type}
    [DecidableEq σ] {p : MvPolynomial σ R} (hp : p ≠ 0) :
    ∀ e : Nat, 1 ≤ e → (p ^ e).totalDegree = e * p.totalDegree
  | 0, he => absurd he (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := totalDegree_pow_eq_mul_of_ne_zero hp (k + 1) (Nat.succ_pos _)
      rw [pow_succ', totalDegree_mul_eq_of_ne_zero hp (pow_ne_zero _ hp), ih]
      ring

/-- **Combined Irreducible Multiplicity-Elimination & Monic Shift Preprocessing
(`monic_shift_and_multiplicity_elim`):**
Given `[Field F] [CharZero F] [DecidableEq F]`, a nonzero polynomial `f : MvPolynomial (Fin (ℓ + 1)) F`
computed by `C_f`, and an irreducible divisor `g ∣ f`, produces affine shifts `a, b : Fin ℓ → F`,
nonzero `c_g : F`, monic `g_t, h_t, f_t` with `f_t = g_t * h_t`, coprime `z = 0` specializations
`g_0, h_0` in `F[Y]`, and a polynomial-size circuit `C_red` computing `f_t`. -/
theorem monic_shift_and_multiplicity_elim {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {ℓ : Nat} (C_f : AlgCircuit F (ℓ + 1)) {f g : MvPolynomial (Fin (ℓ + 1)) F}
    (hCf : C_f.toMvPoly = f) (hf : f ≠ 0) (hg_irr : Irreducible g) (hdvd : g ∣ f) :
    ∃ (a b : Fin ℓ → F) (c_g : F) (g_t h_t f_t : MvPolynomial (Fin (ℓ + 1)) F)
      (C_red : AlgCircuit F (ℓ + 1)),
      c_g ≠ 0 ∧
      g_t = shiftZPoly b (MvPolynomial.C c_g⁻¹ * monicShiftHom a g) ∧
      f_t = g_t * h_t ∧
      g_t.totalDegree = g.totalDegree ∧
      f_t.totalDegree ≤ f.totalDegree ∧
      1 ≤ (MvPolynomial.finSuccEquiv F ℓ g_t).natDegree ∧
      (MvPolynomial.finSuccEquiv F ℓ g_t).Monic ∧
      (MvPolynomial.finSuccEquiv F ℓ g_t).natDegree = g.totalDegree ∧
      (MvPolynomial.finSuccEquiv F ℓ h_t).Monic ∧
      (MvPolynomial.finSuccEquiv F ℓ f_t).Monic ∧
      (MvPolynomial.finSuccEquiv F ℓ f_t).natDegree = f_t.totalDegree ∧
      IsCoprime ((MvPolynomial.finSuccEquiv F ℓ g_t).map (MvPolynomial.eval 0 : _ →+* F))
        ((MvPolynomial.finSuccEquiv F ℓ h_t).map (MvPolynomial.eval 0 : _ →+* F)) ∧
      C_red.toMvPoly = f_t ∧
      C_red.numGates ≤ (C_f.formalDegree + 1) * (C_f.numGates + 5 * ℓ + 3 * C_f.formalDegree + 14) +
        5 * ℓ + 14 ∧
      C_red.formalDegree ≤ 2 * C_f.formalDegree := by
  obtain ⟨e, q, he1, _, hq_nz, hfq, hndvd_q⟩ :=
    exists_exact_power_of_irreducible f.totalDegree f g (le_refl _) hf hg_irr hdvd
  have hgnz : g ≠ 0 := hg_irr.ne_zero
  obtain ⟨a, c_g, c_q, hcg, hcq, hmon_gq⟩ :=
    exists_monicShift_factor_pair (mul_ne_zero hgnz hq_nz) hgnz hq_nz rfl
  dsimp only at hmon_gq
  let g_sh := monicShiftHom a g
  let q_sh := monicShiftHom a q
  let g' : MvPolynomial (Fin (ℓ + 1)) F := MvPolynomial.C c_g⁻¹ * g_sh
  let q' : MvPolynomial (Fin (ℓ + 1)) F := MvPolynomial.C c_q⁻¹ * q_sh
  have hg'_tot : g'.totalDegree = g.totalDegree := hmon_gq.2.2.1
  have hq'_tot : q'.totalDegree = q.totalDegree := hmon_gq.2.2.2.1
  have hg'_mon : (MvPolynomial.finSuccEquiv F ℓ g').Monic := hmon_gq.2.2.2.2.2.2.1
  have hg'_nd : (MvPolynomial.finSuccEquiv F ℓ g').natDegree = g.totalDegree :=
    hmon_gq.2.2.2.2.2.2.2.1
  have hq'_mon : (MvPolynomial.finSuccEquiv F ℓ q').Monic := hmon_gq.2.2.2.2.2.2.2.2.1
  have hq'_nd : (MvPolynomial.finSuccEquiv F ℓ q').natDegree = q.totalDegree :=
    hmon_gq.2.2.2.2.2.2.2.2.2
  let c_f : F := c_g ^ e * c_q
  have hcf_nz : c_f ≠ 0 := mul_ne_zero (pow_ne_zero e hcg) hcq
  let f' : MvPolynomial (Fin (ℓ + 1)) F := MvPolynomial.C c_f⁻¹ * monicShiftHom a f
  have hf'_eq : f' = g' ^ e * q' := by
    dsimp only [f', g', q', g_sh, q_sh, c_f]
    rw [hfq, map_mul, map_pow, mul_pow, ← map_pow, mul_inv, ← inv_pow, map_mul, map_pow]
    ring
  have hf'_tot : f'.totalDegree = f.totalDegree := by
    calc f'.totalDegree
        = (monicShiftHom a f).totalDegree := by
            refine le_antisymm ?_ ?_
            · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
              rw [MvPolynomial.totalDegree_C, Nat.zero_add]
            · have heq : monicShiftHom a f = MvPolynomial.C c_f * f' := by
                dsimp only [f']
                rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hcf_nz, map_one, one_mul]
              conv_lhs => rw [heq]
              refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
              rw [MvPolynomial.totalDegree_C, Nat.zero_add]
      _ = f.totalDegree := totalDegree_monicShiftHom a f
  let G' := MvPolynomial.finSuccEquiv F ℓ g'
  let Q' := MvPolynomial.finSuccEquiv F ℓ q'
  let F' := MvPolynomial.finSuccEquiv F ℓ f'
  have hF'_eq : F' = G' ^ e * Q' := by
    dsimp only [F', G', Q']
    rw [hf'_eq, map_mul, map_pow]
  have hF'_mon : F'.Monic := by
    rw [hF'_eq]
    exact (hg'_mon.pow e).mul hq'_mon
  have hF'_nd : F'.natDegree = f.totalDegree := by
    have hge_nz : g ^ e ≠ 0 := pow_ne_zero e hgnz
    have hge_deg : (g ^ e).totalDegree = e * g.totalDegree :=
      totalDegree_pow_eq_mul_of_ne_zero hgnz e he1
    rw [hF'_eq, (hg'_mon.pow e).natDegree_mul hq'_mon, hg'_mon.natDegree_pow, hg'_nd, hq'_nd,
      ← hge_deg, hfq, totalDegree_mul_eq_of_ne_zero hge_nz hq_nz]
  have hg'_irr : Irreducible g' := by
    have hsh_irr : Irreducible g_sh := monicShiftHom_irreducible a hg_irr
    have hu : IsUnit (MvPolynomial.C c_g⁻¹ : MvPolynomial (Fin (ℓ + 1)) F) :=
      (Ne.isUnit (inv_ne_zero hcg)).map MvPolynomial.C
    exact Associated.irreducible (associated_unit_mul_left _ _ hu).symm hsh_irr
  have hG'_irr : Irreducible G' := by
    refine ⟨fun hu => hg'_irr.not_isUnit ?_, fun x y hxy => ?_⟩
    · have h := (MvPolynomial.finSuccEquiv F ℓ).symm.toRingHom.isUnit_map hu
      change IsUnit ((MvPolynomial.finSuccEquiv F ℓ).symm (MvPolynomial.finSuccEquiv F ℓ g')) at h
      rwa [AlgEquiv.symm_apply_apply] at h
    · have hxy' := congrArg (MvPolynomial.finSuccEquiv F ℓ).symm hxy
      rw [AlgEquiv.symm_apply_apply, map_mul] at hxy'
      rcases hg'_irr.isUnit_or_isUnit hxy' with hx | hy
      · left
        have hx' := (MvPolynomial.finSuccEquiv F ℓ).toRingHom.isUnit_map hx
        change IsUnit ((MvPolynomial.finSuccEquiv F ℓ) ((MvPolynomial.finSuccEquiv F ℓ).symm x)) at hx'
        rwa [AlgEquiv.apply_symm_apply] at hx'
      · right
        have hy' := (MvPolynomial.finSuccEquiv F ℓ).toRingHom.isUnit_map hy
        change IsUnit ((MvPolynomial.finSuccEquiv F ℓ) ((MvPolynomial.finSuccEquiv F ℓ).symm y)) at hy'
        rwa [AlgEquiv.apply_symm_apply] at hy'
  have hG'_prime : Prime G' := hG'_irr.prime
  have hG'_deg1 : 1 ≤ G'.natDegree := by
    change 1 ≤ (MvPolynomial.finSuccEquiv F ℓ g').natDegree
    rw [hg'_nd]; exact one_le_totalDegree_of_irreducible hg_irr
  have hG'_der := not_dvd_derivative_of_monic hg'_mon hG'_deg1
  have hg'_ndvd_q' : ¬ (g' ∣ q') := by
    rintro ⟨w, hw⟩
    apply hndvd_q
    have h1 : g_sh ∣ q_sh := by
      refine ⟨MvPolynomial.C (c_g⁻¹ * c_q) * w, ?_⟩
      have hq_eq : q_sh = MvPolynomial.C c_q * q' := by
        dsimp only [q']; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hcq, map_one, one_mul]
      rw [hq_eq, hw]
      dsimp only [g']
      rw [map_mul]
      ring
    rcases h1 with ⟨u, hu⟩
    have hu' := congrArg (monicShiftHom (-a)) hu
    rw [monicShiftHom_neg_comp, map_mul, monicShiftHom_neg_comp] at hu'
    exact ⟨monicShiftHom (-a) u, hu'⟩
  have hG'_ndvd : ¬ (G' ∣ Q') := by
    rintro ⟨w, hw⟩
    apply hg'_ndvd_q'
    have hw' := congrArg (MvPolynomial.finSuccEquiv F ℓ).symm hw
    rw [AlgEquiv.symm_apply_apply, map_mul, AlgEquiv.symm_apply_apply] at hw'
    exact ⟨(MvPolynomial.finSuccEquiv F ℓ).symm w, hw'⟩
  obtain ⟨H_raw, hH_raw_eq, hH_raw_ndvd⟩ :=
    iterate_derivative_exact_power G' Q' hG'_prime hG'_deg1 hG'_der.2 hG'_ndvd e (e - 1) he1 (by omega)
  have he_le_df : e - 1 ≤ F'.natDegree := by
    have hq'_nz : Q' ≠ 0 := hq'_mon.ne_zero
    have hmul_deg : F'.natDegree = (G' ^ e).natDegree + Q'.natDegree := by
      rw [hF'_eq]; exact Polynomial.natDegree_mul (pow_ne_zero e hg'_mon.ne_zero) hq'_nz
    have hpow_deg : (G' ^ e).natDegree = e * G'.natDegree := hg'_mon.natDegree_pow e
    have h1 : e ≤ e * G'.natDegree := Nat.le_mul_of_pos_right e hG'_deg1
    omega
  have hnorm_der := monic_scale_iterate_derivative hF'_mon (e - 1) he_le_df
  dsimp only at hnorm_der
  set c_der : F := (Nat.descFactorial F'.natDegree (e - 1) : F)
  have hc_der_nz : c_der ≠ 0 := hnorm_der.1
  let F_red := Polynomial.C (MvPolynomial.C c_der⁻¹) * Polynomial.derivative^[e - 1] F'
  let H_red := Polynomial.C (MvPolynomial.C c_der⁻¹) * H_raw
  have hF_red_eq : F_red = G' * H_red := by
    dsimp only [F_red, H_red]
    rw [← hF'_eq] at hH_raw_eq
    have he1' : e - (e - 1) = 1 := by omega
    rw [he1', pow_one] at hH_raw_eq
    rw [hH_raw_eq]
    ring
  have hF_red_mon : F_red.Monic := hnorm_der.2.1
  have hH_red_mon : H_red.Monic := by
    rw [hF_red_eq] at hF_red_mon
    exact Polynomial.Monic.of_mul_monic_left hg'_mon hF_red_mon
  have hG'_ndvd_H : ¬ (G' ∣ H_red) := by
    intro hdvdH
    apply hH_raw_ndvd
    rcases hdvdH with ⟨w, hw⟩
    refine ⟨Polynomial.C (MvPolynomial.C c_der) * w, ?_⟩
    calc H_raw = Polynomial.C (MvPolynomial.C c_der) * H_red := by
            dsimp only [H_red]
            rw [← mul_assoc, ← Polynomial.C_mul, ← map_mul, mul_inv_cancel₀ hc_der_nz,
              map_one, Polynomial.C_1, one_mul]
      _ = Polynomial.C (MvPolynomial.C c_der) * (G' * w) := by rw [hw]
      _ = G' * (Polynomial.C (MvPolynomial.C c_der) * w) := by ring
  have hcopK := isCoprime_fractionRing_of_prime_not_dvd hG'_prime hg'_mon hG'_ndvd_H
  obtain ⟨b, _, _, _, _, hb_cop⟩ :=
    exists_coprime_eval_point hg'_mon hH_red_mon hcopK
  let f_red : MvPolynomial (Fin (ℓ + 1)) F := (MvPolynomial.finSuccEquiv F ℓ).symm F_red
  let h_red : MvPolynomial (Fin (ℓ + 1)) F := (MvPolynomial.finSuccEquiv F ℓ).symm H_red
  let g_t := shiftZPoly b g'
  let h_t := shiftZPoly b h_red
  let f_t := shiftZPoly b f_red
  -- Compile `C_red` from `C_f`.
  let C_f_sh : AlgCircuit F (ℓ + 1) := scaleCircuit c_f⁻¹ (monicShiftCircuit a C_f)
  have hCf_sh_mv : C_f_sh.toMvPoly = f' := by
    dsimp only [C_f_sh, f']
    rw [(scaleCircuit_spec _ _).1, (monicShiftCircuit_spec _ _).1, hCf]
  have hCf_sh_sz : C_f_sh.numGates = C_f.numGates + 5 * ℓ + 10 := by
    dsimp only [C_f_sh]
    rw [(scaleCircuit_spec _ _).2.1, (monicShiftCircuit_spec _ _).2.1]
    omega
  have hCf_sh_deg : C_f_sh.formalDegree ≤ C_f.formalDegree :=
    le_trans (scaleCircuit_spec _ _).2.2 (monicShiftCircuit_spec _ _).2.2
  let C_der := multiplicityElimCircuit e F'.natDegree C_f_sh
  have hCder_sp := multiplicityElimCircuit_spec e F'.natDegree C_f_sh
  have hCder_mv : C_der.toMvPoly = f_red := by
    apply (MvPolynomial.finSuccEquiv F ℓ).injective
    have h1 := hCder_sp.1
    rw [hCf_sh_mv] at h1
    simpa [f_red, F_red, F', c_der] using h1
  let C_red := shiftZCircuitRec b C_der
  have hCred_sp := shiftZCircuitRec_spec b C_der
  have hCred_mv : C_red.toMvPoly = f_t := by
    dsimp only [C_red, f_t]
    rw [shiftZCircuitRec_toMvPoly b C_der, hCder_mv]
  have hft_eq : f_t = g_t * h_t := by
    dsimp only [f_t, g_t, h_t]
    have hf_red_eq : f_red = g' * h_red := by
      apply (MvPolynomial.finSuccEquiv F ℓ).injective
      simpa [f_red, h_red, G'] using hF_red_eq
    rw [hf_red_eq]
    exact (shiftZEquiv b).map_mul g' h_red
  have hfr_tot_sub : f_red.totalDegree ≤ f.totalDegree - (e - 1) := by
    have h1 : f_red = MvPolynomial.C c_der⁻¹ *
        (MvPolynomial.finSuccEquiv F ℓ).symm (Polynomial.derivative^[e - 1] F') := by
      apply (MvPolynomial.finSuccEquiv F ℓ).injective
      simp [f_red, F_red, mv_finSuccEquiv_C]
    rw [h1]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, Nat.zero_add, ← hf'_tot]
    exact totalDegree_iterate_deriv_Y_sub_le f' (e - 1)
  have hft_tot : f_t.totalDegree ≤ f.totalDegree := by
    rw [totalDegree_shiftZPoly]
    exact le_trans hfr_tot_sub (Nat.sub_le _ _)
  have hft_mon : (MvPolynomial.finSuccEquiv F ℓ f_t).Monic ∧
      (MvPolynomial.finSuccEquiv F ℓ f_t).natDegree = f_t.totalDegree := by
    have hmon_ft : (MvPolynomial.finSuccEquiv F ℓ f_t).Monic := by
      dsimp only [f_t]
      rw [finSuccEquiv_shiftZPoly]
      simp only [f_red, AlgEquiv.apply_symm_apply]
      exact hF_red_mon.map _
    have hft_nd_eq : (MvPolynomial.finSuccEquiv F ℓ f_t).natDegree = F_red.natDegree := by
      dsimp only [f_t]
      rw [finSuccEquiv_shiftZPoly]
      simp only [f_red, AlgEquiv.apply_symm_apply]
      exact hF_red_mon.natDegree_map _
    have hnd_le : F_red.natDegree ≤ f_t.totalDegree := by
      rw [← hft_nd_eq]; exact finSuccEquiv_natDegree_le_totalDegree f_t
    have htot_le : f_t.totalDegree ≤ F_red.natDegree := by
      rw [totalDegree_shiftZPoly, hnorm_der.2.2, hF'_nd]
      exact hfr_tot_sub
    exact ⟨hmon_ft, hft_nd_eq.trans (le_antisymm hnd_le htot_le)⟩
  refine ⟨a, b, c_g, g_t, h_t, f_t, C_red, hcg, rfl, hft_eq, ?_, hft_tot, ?_, ?_, ?_, ?_,
    hft_mon.1, hft_mon.2, ?_, hCred_mv, ?_, ?_⟩
  · dsimp only [g_t]; rw [totalDegree_shiftZPoly, hg'_tot]
  · dsimp only [g_t]
    rw [finSuccEquiv_shiftZPoly, hg'_mon.natDegree_map]
    exact hG'_deg1
  · dsimp only [g_t]; rw [finSuccEquiv_shiftZPoly]; exact hg'_mon.map _
  · dsimp only [g_t]; rw [finSuccEquiv_shiftZPoly, hg'_mon.natDegree_map, hg'_nd]
  · dsimp only [h_t]
    rw [finSuccEquiv_shiftZPoly]
    simp only [h_red, AlgEquiv.apply_symm_apply]
    exact hH_red_mon.map _
  · dsimp only [g_t, h_t]
    rw [eval0_finSuccEquiv_shiftZPoly, eval0_finSuccEquiv_shiftZPoly]
    simpa [G', h_red] using hb_cop
  · have hCder_le : C_der.numGates ≤
        (C_f_sh.formalDegree + 1) * (C_f_sh.numGates + 3 * C_f_sh.formalDegree + 4) + 2 * ℓ + 10 :=
      hCder_sp.2.1
    have hmul_le : (C_f_sh.formalDegree + 1) * (C_f_sh.numGates + 3 * C_f_sh.formalDegree + 4) ≤
        (C_f.formalDegree + 1) * (C_f.numGates + 5 * ℓ + 3 * C_f.formalDegree + 14) := by
      refine Nat.mul_le_mul (Nat.add_le_add_right hCf_sh_deg 1) (by omega)
    have hCred_eq : C_red.numGates = C_der.numGates + 3 * ℓ + 4 := hCred_sp.2.1
    omega
  · have hCder_deg : C_der.formalDegree ≤ 2 * C_f_sh.formalDegree := hCder_sp.2.2
    have hCred_deg : C_red.formalDegree ≤ C_der.formalDegree := hCred_sp.2.2
    omega

/-- **Coprime Factor Preprocessing (`monic_shift_coprime_elim`):**
Given `f = g * h` (`f ≠ 0`) with `IsRelPrime g h` over `[Field F] [CharZero F] [DecidableEq F]`,
produces affine shifts `a, b : Fin ℓ → F`, nonzero `c_g : F`, monic `g_t, h_t, f_t` with
`f_t = g_t * h_t`, coprime `z = 0` specializations `g_0, h_0` in `F[Y]`, and a shifted circuit
`C_t` computing `f_t` with `numGates = C_f.numGates + 8 * ℓ + 14` and `formalDegree ≤ C_f.formalDegree`. -/
theorem monic_shift_coprime_elim {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {ℓ : Nat} (C_f : AlgCircuit F (ℓ + 1)) {f g h : MvPolynomial (Fin (ℓ + 1)) F}
    (hCf : C_f.toMvPoly = f) (hf : f ≠ 0) (hprod : f = g * h) (hrel : IsRelPrime g h) :
    ∃ (a b : Fin ℓ → F) (c_g : F) (g_t h_t f_t : MvPolynomial (Fin (ℓ + 1)) F)
      (C_t : AlgCircuit F (ℓ + 1)),
      c_g ≠ 0 ∧
      g_t = shiftZPoly b (MvPolynomial.C c_g⁻¹ * monicShiftHom a g) ∧
      f_t = g_t * h_t ∧
      g_t.totalDegree = g.totalDegree ∧
      f_t.totalDegree = f.totalDegree ∧
      (MvPolynomial.finSuccEquiv F ℓ g_t).Monic ∧
      (MvPolynomial.finSuccEquiv F ℓ g_t).natDegree = g.totalDegree ∧
      (MvPolynomial.finSuccEquiv F ℓ h_t).Monic ∧
      (MvPolynomial.finSuccEquiv F ℓ h_t).natDegree = h.totalDegree ∧
      (MvPolynomial.finSuccEquiv F ℓ f_t).Monic ∧
      (MvPolynomial.finSuccEquiv F ℓ f_t).natDegree = f.totalDegree ∧
      IsCoprime ((MvPolynomial.finSuccEquiv F ℓ g_t).map (MvPolynomial.eval 0 : _ →+* F))
        ((MvPolynomial.finSuccEquiv F ℓ h_t).map (MvPolynomial.eval 0 : _ →+* F)) ∧
      C_t.toMvPoly = f_t ∧
      C_t.numGates = C_f.numGates + 8 * ℓ + 14 ∧
      C_t.formalDegree ≤ C_f.formalDegree := by
  have hg : g ≠ 0 := fun h0 => hf (by rw [hprod, h0, zero_mul])
  have hh : h ≠ 0 := fun h0 => hf (by rw [hprod, h0, mul_zero])
  obtain ⟨a, c_g, c_h, hcg, hch, hmon⟩ := exists_monicShift_factor_pair hf hg hh hprod
  dsimp only at hmon
  let f' := MvPolynomial.C (c_g * c_h)⁻¹ * monicShiftHom a f
  let g' := MvPolynomial.C c_g⁻¹ * monicShiftHom a g
  let h' := MvPolynomial.C c_h⁻¹ * monicShiftHom a h
  have hrel' : IsRelPrime (MvPolynomial.finSuccEquiv F ℓ g') (MvPolynomial.finSuccEquiv F ℓ h') := by
    have hrel_sh : IsRelPrime (monicShiftHom a g) (monicShiftHom a h) := by
      intro d hd1 hd2
      have hd1' : monicShiftHom (-a) d ∣ g := by
        rcases hd1 with ⟨w, hw⟩
        have hw' := congrArg (monicShiftHom (-a)) hw
        rw [monicShiftHom_neg_comp, map_mul] at hw'
        exact ⟨monicShiftHom (-a) w, hw'⟩
      have hd2' : monicShiftHom (-a) d ∣ h := by
        rcases hd2 with ⟨w, hw⟩
        have hw' := congrArg (monicShiftHom (-a)) hw
        rw [monicShiftHom_neg_comp, map_mul] at hw'
        exact ⟨monicShiftHom (-a) w, hw'⟩
      have hu := hrel hd1' hd2'
      have hu' := (monicShiftEquiv a).toRingHom.isUnit_map hu
      change IsUnit (monicShiftHom a (monicShiftHom (-a) d)) at hu'
      rwa [monicShiftHom_comp_neg] at hu'
    have hrel_sc : IsRelPrime g' h' := by
      intro d hd1 hd2
      have hd1' : d ∣ monicShiftHom a g := by
        rcases hd1 with ⟨w, hw⟩
        exact ⟨MvPolynomial.C c_g * w, by
          calc monicShiftHom a g = MvPolynomial.C c_g * g' := by
                  dsimp only [g']; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hcg, map_one, one_mul]
            _ = MvPolynomial.C c_g * (d * w) := by rw [hw]
            _ = d * (MvPolynomial.C c_g * w) := by ring⟩
      have hd2' : d ∣ monicShiftHom a h := by
        rcases hd2 with ⟨w, hw⟩
        exact ⟨MvPolynomial.C c_h * w, by
          calc monicShiftHom a h = MvPolynomial.C c_h * h' := by
                  dsimp only [h']; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hch, map_one, one_mul]
            _ = MvPolynomial.C c_h * (d * w) := by rw [hw]
            _ = d * (MvPolynomial.C c_h * w) := by ring⟩
      exact hrel_sh hd1' hd2'
    intro d hd1 hd2
    let d' := (MvPolynomial.finSuccEquiv F ℓ).symm d
    have hd1' : d' ∣ g' := by
      rcases hd1 with ⟨w, hw⟩
      have hw' := congrArg (MvPolynomial.finSuccEquiv F ℓ).symm hw
      rw [AlgEquiv.symm_apply_apply, map_mul] at hw'
      exact ⟨(MvPolynomial.finSuccEquiv F ℓ).symm w, hw'⟩
    have hd2' : d' ∣ h' := by
      rcases hd2 with ⟨w, hw⟩
      have hw' := congrArg (MvPolynomial.finSuccEquiv F ℓ).symm hw
      rw [AlgEquiv.symm_apply_apply, map_mul] at hw'
      exact ⟨(MvPolynomial.finSuccEquiv F ℓ).symm w, hw'⟩
    have hu := hrel_sc hd1' hd2'
    have hu' := (MvPolynomial.finSuccEquiv F ℓ).toRingHom.isUnit_map hu
    change IsUnit ((MvPolynomial.finSuccEquiv F ℓ) ((MvPolynomial.finSuccEquiv F ℓ).symm d)) at hu'
    rwa [AlgEquiv.apply_symm_apply] at hu'
  have hcopK := isCoprime_fractionRing_of_isRelPrime hmon.2.2.2.2.2.2.1 hrel'
  obtain ⟨b, hb_g0_mon, hb_g0_deg, hb_h0_mon, hb_h0_deg, hb_cop⟩ :=
    exists_coprime_eval_point hmon.2.2.2.2.2.2.1 hmon.2.2.2.2.2.2.2.2.1 hcopK
  let g_t := shiftZPoly b g'
  let h_t := shiftZPoly b h'
  let f_t := shiftZPoly b f'
  let C_sh : AlgCircuit F (ℓ + 1) := scaleCircuit (c_g * c_h)⁻¹ (monicShiftCircuit a C_f)
  let C_t : AlgCircuit F (ℓ + 1) := shiftZCircuitRec b C_sh
  have hCsh_mv : C_sh.toMvPoly = f' := by
    dsimp only [C_sh, f']
    rw [(scaleCircuit_spec _ _).1, (monicShiftCircuit_spec _ _).1, hCf]
  have hCt_sp := shiftZCircuitRec_spec b C_sh
  have hCt_mv : C_t.toMvPoly = f_t := by
    dsimp only [C_t, f_t]
    rw [shiftZCircuitRec_toMvPoly b C_sh, hCsh_mv]
  refine ⟨a, b, c_g, g_t, h_t, f_t, C_t, hcg, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hCt_mv, ?_, ?_⟩
  · dsimp only [f_t, g_t, h_t]
    have hf'_eq : f' = g' * h' := hmon.1
    rw [hf'_eq]
    exact (shiftZEquiv b).map_mul g' h'
  · dsimp only [g_t]; rw [totalDegree_shiftZPoly, hmon.2.2.1]
  · dsimp only [f_t]; rw [totalDegree_shiftZPoly, hmon.2.1]
  · dsimp only [g_t]; rw [finSuccEquiv_shiftZPoly]; exact hmon.2.2.2.2.2.2.1.map _
  · dsimp only [g_t]; rw [finSuccEquiv_shiftZPoly, hmon.2.2.2.2.2.2.1.natDegree_map,
      hmon.2.2.2.2.2.2.2.1]
  · dsimp only [h_t]; rw [finSuccEquiv_shiftZPoly]; exact hmon.2.2.2.2.2.2.2.2.1.map _
  · dsimp only [h_t]; rw [finSuccEquiv_shiftZPoly, hmon.2.2.2.2.2.2.2.2.1.natDegree_map,
      hmon.2.2.2.2.2.2.2.2.2]
  · dsimp only [f_t]; rw [finSuccEquiv_shiftZPoly]; exact hmon.2.2.2.2.1.map _
  · dsimp only [f_t]; rw [finSuccEquiv_shiftZPoly, hmon.2.2.2.2.1.natDegree_map,
      hmon.2.2.2.2.2.1]
  · dsimp only [g_t, h_t]
    rw [eval0_finSuccEquiv_shiftZPoly, eval0_finSuccEquiv_shiftZPoly]
    exact hb_cop
  · dsimp only [C_t, C_sh]
    rw [hCt_sp.2.1, (scaleCircuit_spec _ _).2.1, (monicShiftCircuit_spec _ _).2.1]
    omega
  · dsimp only [C_t, C_sh]
    exact le_trans hCt_sp.2.2 (le_trans (scaleCircuit_spec _ _).2.2 (monicShiftCircuit_spec _ _).2.2)

end CoprimeSpecialization

end PNP.MonicShiftAndMultiplicityElimCore
