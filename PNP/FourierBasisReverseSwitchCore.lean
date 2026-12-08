/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SokolovGadgetSymmetrySoSLB
import PNP.AlgebraicProofSimulations
import PNP.PCRMultilinearizationCore

/-!
# Reverse `{±1} → {0, 1}` Basis Switching for `PCR` and `SoS` (`Sokolov Lemma 3.7`)

Formalizes both directions of Sokolov's `{±1} ↔ {0, 1}` affine basis switch (*STOC* '20,
Lemma 3.7 and Remark 3.8):

1. **Reverse `{±1} → {0, 1}` `PCR` Basis Switch (`Section 1`):**
   - `fourierPCRML_to_pc_switch`: compiles any `FourierPCRMLProof F (cnf.map (mlClause F))` over
     any field `F` with `(2 : F) ≠ 0` into `PCProof F (cnf.map (clausePoly F))` of degree
     `≤ max π.deg (cnfMaxLen cnf) + 1` and size `O(n² (d + w) S³ 2^(2d + 6w))`.
   - `fourierPCRML_equiv_pc_deg_and_size`, `fourierPCRML_deg_lb_of_pc_deg_lb`, and
     `fourierPCRML_size_lb_of_pcr_size_lb`.
2. **Reverse `{±1} → {0, 1}` `SoS` Basis Switch (`Section 2`):**
   - `fourier_to_bool_sos_switch`: compiles any `FourierSoSProof ℝ axioms []` into a
     `RealSoSRefutation` over `{0, 1}` preserving degree `≤ π.deg` with explicit `2^d` size control.
   - `fourier_to_bool_sos_cnf_switch_nodup`, `fourier_to_bool_sos_cnf_switch`, and
     `fourierSoS_equiv_realSoS` establishing bidirectional `{±1} ↔ {0, 1}` `SoS` equivalence.

## References

- Dmitry Sokolov (*STOC* '20, `doi:10.1145/3357713.3384288`).
-/

set_option autoImplicit false

namespace PNP.FourierBasisReverseSwitchCore

open Classical in
attribute [local instance] Classical.propDecidable

open Finset BigOperators
open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (cnfSize PSimulates)
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations (pcr_p_simulates_pc)
open PNP.PCRMultilinearizationCore (cnfMaxLen length_le_cnfMaxLen)
open PNP.PCXORSubstitutionCore
open PNP.BerkholzPCSoSSASeparationCore
open PNP.FourierBasisQuadRepProofCore
open PNP.SokolovGadgetSymmetrySoSLB

/-! ## Section 1: Reverse `{±1} → {0, 1}` `PCR` Basis Switch (`Sokolov Lemma 3.7`) -/

section ReversePCRBasisSwitch

open PNP.FourierBasisQuadRepProofCore.FourierMLPoly

private theorem polyDeg_add_le' {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p + q) ≤ max (polyDeg p) (polyDeg q) :=
  MvPolynomial.totalDegree_add p q

private theorem polyDeg_mul_le' {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p * q) ≤ polyDeg p + polyDeg q :=
  MvPolynomial.totalDegree_mul p q

private theorem polyDeg_smul_le' {R : Type} [CommRing R] {n : Nat}
    (a : R) (p : MvPolynomial (Fin n) R) : polyDeg (a • p) ≤ polyDeg p :=
  MvPolynomial.totalDegree_smul_le a p

private theorem polyDeg_boolAx_le {R : Type} [CommRing R] {n : Nat} (v : Fin n) :
    polyDeg (MvPolynomial.X v ^ 2 - MvPolynomial.X v : MvPolynomial (Fin n) R) ≤ 2 := by
  rw [sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · rw [pow_two]
    exact le_trans (MvPolynomial.totalDegree_mul _ _)
      (Nat.add_le_add (PNP.AlgebraicProofCore.polyDeg_X_le v)
        (PNP.AlgebraicProofCore.polyDeg_X_le v))
  · change polyDeg (-MvPolynomial.X v : MvPolynomial (Fin n) R) ≤ 2
    rw [show polyDeg (-MvPolynomial.X v : MvPolynomial (Fin n) R) =
        polyDeg (MvPolynomial.X v : MvPolynomial (Fin n) R) by simp [polyDeg]]
    exact le_trans (PNP.AlgebraicProofCore.polyDeg_X_le v) (by decide)

private theorem polySize_neg' {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : polySize (-p) = polySize p := by
  simp [polySize]

private theorem polySize_monomial_mul_le' {R : Type} [CommRing R] {n : Nat}
    (μ : Fin n →₀ Nat) (r : R) (p : MvPolynomial (Fin n) R) :
    polySize (MvPolynomial.monomial μ r * p) ≤ polySize p := by
  dsimp only [polySize]
  have hsub : (MvPolynomial.monomial μ r * p).support ⊆ p.support.image (μ + ·) := by
    intro ν hν
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν) with ⟨a, ha, b, hb, rfl⟩
    have ha0 : a = μ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)
    exact Finset.mem_image.mpr ⟨b, hb, by rw [ha0]⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

private theorem polySize_mul_X_le {R : Type} [CommRing R] {n : Nat}
    (v : Fin n) (p : MvPolynomial (Fin n) R) :
    polySize (MvPolynomial.X v * p) ≤ polySize p := by
  rw [← pow_one (MvPolynomial.X v : MvPolynomial (Fin n) R), MvPolynomial.X_pow_eq_monomial]
  exact polySize_monomial_mul_le' _ 1 p

private theorem polySize_boolAx_le {R : Type} [CommRing R] {n : Nat} (v : Fin n) :
    polySize (MvPolynomial.X v ^ 2 - MvPolynomial.X v : MvPolynomial (Fin n) R) ≤ 2 := by
  rw [sub_eq_add_neg]
  refine le_trans (polySize_add_le _ _) ?_
  have h1 := PNP.AlgebraicProofCore.polySize_X_le (R := R) v
  have h2 : polySize (MvPolynomial.X v ^ 2 : MvPolynomial (Fin n) R) ≤ 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]; dsimp only [polySize]
    exact Finset.card_le_one.mpr fun a ha b hb => by
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha),
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
  have h3 : polySize (-MvPolynomial.X v : MvPolynomial (Fin n) R) ≤ 1 := by
    rw [polySize_neg']; exact h1
  omega

private theorem sum_coeff {R : Type} [CommRing R] {n : Nat} {ι : Type*} (s : Finset ι)
    (f : ι → FourierMLPoly R n) (U : Finset (Fin n)) :
    (∑ x ∈ s, f x).coeff U = ∑ x ∈ s, (f x).coeff U := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, add_coeff, ih]

private theorem notMem_supp_iff' {R : Type} [CommRing R] {n : Nat} {p : FourierMLPoly R n}
    {U : Finset (Fin n)} : U ∉ p.supp ↔ p.coeff U = 0 := by
  rw [mem_supp_iff, not_not]

private theorem msize_pos_of_ne_zero {R : Type} [CommRing R] {n : Nat} {p : FourierMLPoly R n}
    (hp : p ≠ 0) : 1 ≤ p.msize :=
  Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun h =>
    hp (by ext U; exact notMem_supp_iff'.mp (h ▸ Finset.notMem_empty U)))

private theorem foldl_max_le_iff_sokolov {α : Type} (xs : List α) (f : α → Nat) (B : Nat) :
    (xs.map f).foldl max 0 ≤ B ↔ ∀ x ∈ xs, f x ≤ B := by
  suffices h : ∀ init : Nat, (xs.map f).foldl max init ≤ B ↔ init ≤ B ∧ ∀ x ∈ xs, f x ≤ B by
    simpa [Nat.zero_le] using h 0
  induction xs with
  | nil => intro init; simp
  | cons x rest ih =>
      intro init; simp only [List.map_cons, List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [ih (max init (f x)), Nat.max_le]; tauto

private theorem list_getLast?_getElem' {α : Type} (xs : List α) (hne : xs ≠ []) (v : α)
    (hl : xs.getLast? = some v) :
    xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) = v := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
      cases rest with
      | nil => simpa using hl
      | cons y ys => simpa using ih (List.cons_ne_nil _ _) (by simpa using hl)

private theorem list_sum_map_le_mul {α : Type} (f : α → Nat) (M : Nat)
    (xs : List α) (h : ∀ x ∈ xs, f x ≤ M) :
    (xs.map f).sum ≤ M * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ,
        Nat.add_comm (M * xs.length) M]
      exact Nat.add_le_add (h x List.mem_cons_self)
        (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem fourierMLToMv_mono' {R : Type} [CommRing R] {n : Nat} (S : Finset (Fin n)) :
    fourierMLToMv R n (mono S) = ∏ i ∈ S, MvPolynomial.X i := by
  dsimp only [fourierMLToMv, LinearMap.coe_mk, AddHom.coe_mk, mono]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hne; simp [hne]
  · intro hnin; exact absurd (Finset.mem_univ S) hnin

private theorem fourierMLPcLinesAux_append {F : Type} [CommRing F] {n : Nat}
    (axioms acc : List (FourierMLPoly F n)) (s₁ s₂ : List (FourierMLPCStep F n)) :
    fourierMLPcLinesAux axioms acc (s₁ ++ s₂) =
      fourierMLPcLinesAux axioms (fourierMLPcLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons s rest ih => exact ih _

private theorem fourierMLPcLinesAux_prefix_mem {F : Type} [CommRing F] {n : Nat}
    (axioms : List (FourierMLPoly F n)) (ss : List (FourierMLPCStep F n))
    (acc : List (FourierMLPoly F n)) (p : FourierMLPoly F n) (hp : p ∈ acc) :
    p ∈ fourierMLPcLinesAux axioms acc ss := by
  induction ss generalizing acc with
  | nil => exact hp
  | cons s rest ih => exact ih _ (List.mem_append_left _ hp)

private theorem pcLinesAux_drop_eq {R : Type} [CommRing R] {n : Nat}
    (axioms acc : List (MvPolynomial (Fin n) R)) (steps : List (PCStep R n)) :
    ∃ tl : List (MvPolynomial (Fin n) R),
      pcLinesAux axioms acc steps = acc ++ tl ∧
      tl.length = steps.length ∧
      (pcLinesAux axioms acc steps).drop acc.length = tl := by
  induction steps generalizing acc with
  | nil => exact ⟨[], (List.append_nil acc).symm, rfl, by simp only [pcLinesAux, List.drop_length]⟩
  | cons s rest ih =>
      let pnew := pcEvalStep axioms acc s
      obtain ⟨tl, htl, htlen, _⟩ := ih (acc ++ [pnew])
      refine ⟨pnew :: tl, ?_, by simp [htlen], ?_⟩
      · simpa [pcLinesAux, pnew, List.append_assoc] using htl
      · have heq : pcLinesAux axioms acc (s :: rest) = acc ++ (pnew :: tl) := by
          simpa [pcLinesAux, pnew, List.append_assoc] using htl
        rw [heq, List.drop_left' rfl]

private theorem polySize_fourierToBoolHom_le {F : Type} [Field F] {n : Nat}
    (p : MvPolynomial (Fin n) F) :
    polySize (fourierToBoolHom F n p) ≤ polySize p * 2 ^ polyDeg p := by
  refine polySize_aeval_le_of_size_two _ (fun i => ?_) p
  have h1 : polySize (1 : MvPolynomial (Fin n) F) ≤ 1 := by
    rw [← MvPolynomial.C_1]; exact PNP.AlgebraicProofCore.polySize_C_le 1
  rw [sub_eq_add_neg]
  refine le_trans (polySize_add_le _ _) ?_
  rw [polySize_neg']
  exact Nat.add_le_add h1 (le_trans (polySize_smul_le _ _) (PNP.AlgebraicProofCore.polySize_X_le i))

private theorem polyDeg_fourierClausePoly_le {F : Type} [Field F] {n : Nat} (c : Clause n) :
    polyDeg (fourierClausePoly F c) ≤ c.length ∧ polySize (fourierClausePoly F c) ≤ 2 ^ c.length := by
  induction c with
  | nil =>
      refine ⟨by simp [fourierClausePoly, polyDeg], ?_⟩
      have h1 : fourierClausePoly F ([] : Clause n) = MvPolynomial.C 1 := by simp [fourierClausePoly]
      rw [h1]; exact le_trans (@PNP.AlgebraicProofCore.polySize_C_le F _ n 1) (by simp)
  | cons l ls ih =>
      have hl_deg : polyDeg (fourierLitPoly F l) ≤ 1 := by
        dsimp only [fourierLitPoly]
        refine le_trans (polyDeg_smul_le' _ _) (le_trans (polyDeg_add_le' _ _) ?_)
        refine max_le (by simp [polyDeg]) ?_
        exact le_trans (polyDeg_smul_le' _ _) (PNP.AlgebraicProofCore.polyDeg_X_le l.var)
      have hl_sz : polySize (fourierLitPoly F l) ≤ 2 := by
        dsimp only [fourierLitPoly]
        refine le_trans (polySize_smul_le _ _) (le_trans (polySize_add_le _ _) ?_)
        have h1 : polySize (1 : MvPolynomial (Fin n) F) ≤ 1 := by
          rw [← MvPolynomial.C_1]; exact PNP.AlgebraicProofCore.polySize_C_le 1
        exact Nat.add_le_add h1
          (le_trans (polySize_smul_le _ _) (PNP.AlgebraicProofCore.polySize_X_le l.var))
      rw [fourierClausePoly, List.map_cons, List.prod_cons]
      change polyDeg (fourierLitPoly F l * fourierClausePoly F ls) ≤ ls.length + 1 ∧
        polySize (fourierLitPoly F l * fourierClausePoly F ls) ≤ 2 ^ (ls.length + 1)
      refine ⟨le_trans (polyDeg_mul_le' _ _) (by omega), ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm _ 2]
      exact le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hl_sz ih.2)

private theorem mvPoly_sub_fourierMLToMv_ideal_with_size {F : Type} [Field F] {n : Nat}
    (p : MvPolynomial (Fin n) F) :
    ∃ qs : Fin n → MvPolynomial (Fin n) F,
      (∀ i, (qs i = 0 ∨ polyDeg (qs i) + 2 ≤ polyDeg p) ∧ polySize (qs i) ≤ polySize p * polyDeg p) ∧
      p - fourierMLToMv F n (mvToFourierML F n p) = ∑ i : Fin n, qs i * (MvPolynomial.X i ^ 2 - 1) := by
  have hmono_reduce : ∀ (e : Fin n →₀ Nat) (k : Nat), e.sum (fun _ v => v) = k →
      ∃ (S : Finset (Fin n)) (qs : Fin n → MvPolynomial (Fin n) F),
        (∀ i, (qs i = 0 ∨ polyDeg (qs i) + 2 ≤ k) ∧ polySize (qs i) ≤ k) ∧
        MvPolynomial.monomial e (1 : F) - ∏ i ∈ S, MvPolynomial.X i =
          ∑ i : Fin n, qs i * (MvPolynomial.X i ^ 2 - 1) ∧
        mvToFourierML F n (MvPolynomial.monomial e (1 : F)) = mono S := by
    intro e k
    induction k using Nat.strong_induction_on generalizing e with
    | h k ih =>
        intro hk
        by_cases hle1 : ∀ i : Fin n, e i ≤ 1
        · let S := e.support
          have hS_eq : (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) F)) =
              MvPolynomial.monomial e (1 : F) := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
            refine Finset.prod_congr rfl fun i hi => ?_
            have hpos : 0 < e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
            rw [Nat.le_antisymm (hle1 i) hpos, pow_one]
          refine ⟨S, fun _ => 0, fun _ => ⟨Or.inl rfl, by simp [polySize]⟩, by simp [hS_eq], ?_⟩
          rw [← hS_eq, map_prod, mono_eq_prod_var]
          exact Finset.prod_congr rfl fun i _ => mvToFourierML_X i
        · push Not at hle1; obtain ⟨i₀, hi₀⟩ := hle1
          let e' := e - Finsupp.single i₀ 2
          have he_eq : e = e' + Finsupp.single i₀ 2 := by
            ext j; by_cases hj : j = i₀
            · subst hj; simp [e']; omega
            · simp [e', hj]
          have hsum_e' : e'.sum (fun _ v => v) = k - 2 := by
            have hadd := congrArg (fun f : Fin n →₀ Nat => f.sum fun _ v => v) he_eq
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_single_index rfl, hk] at hadd; omega
          have h2le : 2 ≤ k := by
            have := Finset.single_le_sum (f := fun i => e i) (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr (by omega : e i₀ ≠ 0))
            have hse : e.sum (fun _ v => v) = ∑ i ∈ e.support, e i := rfl
            omega
          obtain ⟨S, qs, hqs, hid, hml⟩ := ih (k - 2) (by omega) e' hsum_e'
          let q : MvPolynomial (Fin n) F := MvPolynomial.monomial e' 1
          have hq_deg : polyDeg q ≤ k - 2 :=
            le_trans (MvPolynomial.totalDegree_monomial_le _ _) (le_of_eq hsum_e')
          have hq_sz : polySize q ≤ 1 := by
            dsimp only [q, polySize]
            exact Finset.card_le_one.mpr fun a ha b hb => by
              rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha),
                Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
          have hid_e : MvPolynomial.monomial e (1 : F) - ∏ i ∈ S, MvPolynomial.X i =
              ∑ i : Fin n, (qs i + if i = i₀ then q else 0) * (MvPolynomial.X i ^ 2 - 1) := by
            have hsplit_e : MvPolynomial.monomial e (1 : F) =
                q * (MvPolynomial.X i₀ ^ 2 - 1) + MvPolynomial.monomial e' (1 : F) := by
              have hmul_e : MvPolynomial.monomial e (1 : F) = q * MvPolynomial.X i₀ ^ 2 := by
                rw [he_eq, ← mul_one (1 : F), ← MvPolynomial.monomial_mul_monomial,
                  ← MvPolynomial.X_pow_eq_monomial]
              rw [hmul_e]; change q * MvPolynomial.X i₀ ^ 2 = q * (MvPolynomial.X i₀ ^ 2 - 1) + q; ring
            have hsum_add : ∑ i : Fin n, (qs i + if i = i₀ then q else 0) * (MvPolynomial.X i ^ 2 - 1) =
                (∑ i : Fin n, qs i * (MvPolynomial.X i ^ 2 - 1)) +
                  q * (MvPolynomial.X i₀ ^ 2 - 1) := by
              simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
                Finset.mem_univ, ↓reduceIte]
            rw [hsum_add, ← hid, hsplit_e]; ring
          refine ⟨S, fun i => qs i + if i = i₀ then q else 0, fun i => ?_, hid_e, ?_⟩
          · by_cases hi : i = i₀
            · subst hi; simp only [↓reduceIte]; refine ⟨Or.inr ?_, ?_⟩
              · rcases (hqs i).1 with hb0 | hbd
                · rw [hb0, zero_add]; exact Nat.le_sub_iff_add_le h2le |>.mp hq_deg
                · have := polyDeg_add_le' (qs i) q; omega
              · refine le_trans (polySize_add_le _ _) ?_
                have := (hqs i).2; omega
            · simp only [hi, ↓reduceIte, add_zero]; refine ⟨?_, by have := (hqs i).2; omega⟩
              rcases (hqs i).1 with hb0 | hbd
              · exact Or.inl hb0
              · exact Or.inr (by omega)
          · rw [he_eq, ← mul_one (1 : F), ← MvPolynomial.monomial_mul_monomial, map_mul, hml,
              ← MvPolynomial.X_pow_eq_monomial, map_pow, mvToFourierML_X, var_sq, mul_one]
  choose S_of qs_of hspec using fun e : Fin n →₀ Nat => hmono_reduce e (e.sum fun _ v => v) rfl
  let qs : Fin n → MvPolynomial (Fin n) F := fun i =>
    ∑ e ∈ p.support, MvPolynomial.C (p.coeff e) * qs_of e i
  have hml_p : fourierMLToMv F n (mvToFourierML F n p) =
      ∑ e ∈ p.support, MvPolynomial.C (p.coeff e) * ∏ i ∈ S_of e, MvPolynomial.X i := by
    nth_rw 1 [MvPolynomial.as_sum p, map_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hme : MvPolynomial.monomial e (p.coeff e) =
        MvPolynomial.C (p.coeff e) * MvPolynomial.monomial e (1 : F) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hme, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul, LinearMap.map_smul,
      (hspec e).2.2, fourierMLToMv_mono', Algebra.smul_def, MvPolynomial.algebraMap_eq]
  refine ⟨qs, fun i => ⟨?_, ?_⟩, ?_⟩
  · have hdeg_sum : ∀ T : Finset (Fin n →₀ Nat), (∀ e ∈ T, e ∈ p.support) →
        (∑ e ∈ T, MvPolynomial.C (p.coeff e) * qs_of e i) = 0 ∨
          polyDeg (∑ e ∈ T, MvPolynomial.C (p.coeff e) * qs_of e i) + 2 ≤ polyDeg p := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => exact Or.inl rfl
      | @insert e T he ih =>
          rw [Finset.sum_insert he]
          have ih' := ih fun x hx => hT x (Finset.mem_insert_of_mem hx)
          have he_supp := hT e (Finset.mem_insert_self e T)
          have he_deg : e.sum (fun _ v => v) ≤ polyDeg p :=
            Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ v => v) he_supp
          have hterm : MvPolynomial.C (p.coeff e) * qs_of e i = 0 ∨
              polyDeg (MvPolynomial.C (p.coeff e) * qs_of e i) + 2 ≤ polyDeg p := by
            rcases ((hspec e).1 i).1 with h0 | hbd
            · exact Or.inl (by simp [h0])
            · right
              have hd := polyDeg_mul_le' (MvPolynomial.C (p.coeff e)) (qs_of e i)
              have hcd : polyDeg (MvPolynomial.C (p.coeff e) : MvPolynomial (Fin n) F) = 0 := by
                simp [polyDeg]
              rw [hcd, Nat.zero_add] at hd
              omega
          rcases hterm with hz | hdt
          · rw [hz, zero_add]; exact ih'
          · rcases ih' with hs0 | hds
            · right; rw [hs0, add_zero]; exact hdt
            · right; have := polyDeg_add_le' (MvPolynomial.C (p.coeff e) * qs_of e i)
                (∑ x ∈ T, MvPolynomial.C (p.coeff x) * qs_of x i); omega
    exact hdeg_sum p.support fun _ h => h
  · dsimp only [qs]
    refine le_trans (polySize_sum_le p.support _) ?_
    calc ∑ e ∈ p.support, polySize (MvPolynomial.C (p.coeff e) * qs_of e i)
        ≤ ∑ e ∈ p.support, polySize (qs_of e i) := Finset.sum_le_sum fun e _ => by
          rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]; exact polySize_smul_le _ _
      _ ≤ ∑ e ∈ p.support, e.sum (fun _ v => v) :=
          Finset.sum_le_sum fun e _ => ((hspec e).1 i).2
      _ ≤ ∑ _e ∈ p.support, polyDeg p := Finset.sum_le_sum fun e he =>
          Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ v => v) he
      _ = polySize p * polyDeg p := by simp [polySize]
  · rw [hml_p]
    nth_rw 1 [MvPolynomial.as_sum p]
    rw [← Finset.sum_sub_distrib]
    calc ∑ e ∈ p.support,
            (MvPolynomial.monomial e (p.coeff e) -
              MvPolynomial.C (p.coeff e) * ∏ i ∈ S_of e, MvPolynomial.X i)
        = ∑ e ∈ p.support, MvPolynomial.C (p.coeff e) *
            (MvPolynomial.monomial e 1 - ∏ i ∈ S_of e, MvPolynomial.X i) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [mul_sub, MvPolynomial.C_mul_monomial, mul_one]
      _ = ∑ e ∈ p.support, MvPolynomial.C (p.coeff e) *
            ∑ i : Fin n, qs_of e i * (MvPolynomial.X i ^ 2 - 1) :=
          Finset.sum_congr rfl fun e _ => congrArg _ (hspec e).2.1
      _ = ∑ e ∈ p.support, ∑ i : Fin n,
            (MvPolynomial.C (p.coeff e) * qs_of e i) * (MvPolynomial.X i ^ 2 - 1) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, qs i * (MvPolynomial.X i ^ 2 - 1) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm

private theorem nat_le_two_pow (k : Nat) : k ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ, Nat.mul_two]; omega

private theorem fourierClausePoly_boolSub_mlClause {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {n : Nat} (cnf : CNF n) {c : Clause n} (hc : c ∈ cnf) :
    ∃ bs : Fin n → MvPolynomial (Fin n) F,
      (∀ i, (bs i = 0 ∨ polyDeg (bs i) + 2 ≤ c.length) ∧
        polySize (bs i) ≤ 2 ^ (3 * cnfMaxLen cnf)) ∧
      clausePoly F c - fourierToBoolHom F n (fourierMLToMv F n (mlClause F c)) =
        ∑ i : Fin n, bs i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
  let fc := fourierClausePoly F c
  have hfc := polyDeg_fourierClausePoly_le (F := F) c
  have hmax : c.length ≤ cnfMaxLen cnf := length_le_cnfMaxLen hc
  obtain ⟨qs, hqs, hid⟩ := mvPoly_sub_fourierMLToMv_ideal_with_size fc
  dsimp only [fc] at hqs hid
  let bs : Fin n → MvPolynomial (Fin n) F := fun i => (4 : F) • fourierToBoolHom F n (qs i)
  refine ⟨bs, fun i => ⟨?_, ?_⟩, ?_⟩
  · rcases (hqs i).1 with hz | hbd
    · exact Or.inl (by simp [bs, hz])
    · right
      have hd1 : polyDeg (bs i) ≤ polyDeg (qs i) :=
        le_trans (polyDeg_smul_le' _ _) (polyDeg_fourierToBoolHom_le F _)
      omega
  · refine le_trans (polySize_smul_le _ _) (le_trans (polySize_fourierToBoolHom_le (qs i)) ?_)
    rcases (hqs i).1 with hz | hbd
    · simp [hz, polySize]
    · have hq_deg : polyDeg (qs i) ≤ cnfMaxLen cnf := by omega
      have hq_sz : polySize (qs i) ≤ 2 ^ c.length * c.length :=
        le_trans (hqs i).2 (Nat.mul_le_mul hfc.2 hfc.1)
      have h2m : 2 ^ c.length ≤ 2 ^ cnfMaxLen cnf := Nat.pow_le_pow_right (by decide) hmax
      have hkm : c.length ≤ 2 ^ cnfMaxLen cnf := le_trans hmax (nat_le_two_pow _)
      have hqd : 2 ^ polyDeg (qs i) ≤ 2 ^ cnfMaxLen cnf := Nat.pow_le_pow_right (by decide) hq_deg
      rw [show 3 * cnfMaxLen cnf = cnfMaxLen cnf + cnfMaxLen cnf + cnfMaxLen cnf by omega,
        Nat.pow_add, Nat.pow_add]
      exact Nat.mul_le_mul (le_trans hq_sz (Nat.mul_le_mul h2m hkm)) hqd
  · have hcomp := congrArg (fourierToBoolHom F n) hid
    have hml_eq : mvToFourierML F n (fourierClausePoly F c) = mlClause F c := rfl
    rw [map_sub, map_sum] at hcomp
    nth_rw 1 [← boolToFourierHom_clausePoly h2 c] at hcomp
    rw [fourierToBoolHom_comp_boolToFourierHom h2, hml_eq] at hcomp
    rw [hcomp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, fourierToBoolHom_fourierAx]
    dsimp only [bs]
    rw [smul_mul_assoc, Algebra.mul_smul_comm]

/-- Formal Boolean derivative with respect to Fourier variable `v` in `FourierMLPoly R n`: extracts
the coefficient polynomial of `Y_v`, leaving `Y_v` absent from every monomial in the support. -/
def derivVarML {R : Type} [CommRing R] {n : Nat} (v : Fin n) (p : FourierMLPoly R n) :
    FourierMLPoly R n :=
  ⟨fun U => if v ∈ U then 0 else p.coeff (insert v U)⟩

/-- Coefficient formula for `derivVarML`. -/
@[simp] theorem derivVarML_coeff {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    (p : FourierMLPoly R n) (U : Finset (Fin n)) :
    (derivVarML v p).coeff U = if v ∈ U then 0 else p.coeff (insert v U) := rfl

private theorem coeff_var_mul {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    (q : FourierMLPoly R n) (U : Finset (Fin n)) :
    (var v * q).coeff U = q.coeff (symmDiff {v} U) := by
  conv_lhs => rw [as_sum_supp q]
  rw [Finset.mul_sum, sum_coeff]
  have hterm : ∀ S ∈ q.supp,
      (var v * (q.coeff S • (mono S : FourierMLPoly R n))).coeff U =
      if symmDiff {v} U = S then q.coeff S else 0 := fun S _ => by
    rw [Algebra.mul_smul_comm, smul_coeff, show var v = mono {v} from rfl, mono_mul_mono, mono_coeff]
    have hiff : U = symmDiff {v} S ↔ symmDiff {v} U = S := by
      constructor <;> (intro h; subst h; simp [symmDiff_symmDiff_cancel_left])
    by_cases h : symmDiff {v} U = S
    · simp [hiff, h]
    · simp [hiff, h]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : symmDiff {v} U ∈ q.supp
  · rw [Finset.sum_eq_single (symmDiff {v} U)]
    · simp
    · intro S _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd hmem hm
  · rw [Finset.sum_eq_zero]
    · exact (notMem_supp_iff'.mp hmem).symm
    · intro S hS; simp only [ite_eq_right_iff]; intro he; exact absurd (he ▸ hS) hmem

private theorem supp_derivVarML_subset {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    (p : FourierMLPoly R n) :
    (derivVarML v p).supp ⊆ p.supp.image (Finset.erase · v) := by
  intro U hU; rw [mem_supp_iff, derivVarML_coeff] at hU
  by_cases hv : v ∈ U
  · simp [hv] at hU
  · simp only [hv, ↓reduceIte] at hU
    exact Finset.mem_image.mpr ⟨insert v U, mem_supp_iff.mpr hU, Finset.erase_insert hv⟩

private theorem notMem_supp_derivVarML {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    (p : FourierMLPoly R n) {U : Finset (Fin n)} (hU : U ∈ (derivVarML v p).supp) : v ∉ U := by
  intro hv; rw [mem_supp_iff, derivVarML_coeff] at hU; simp [hv] at hU

private theorem notMem_supp_restrictVarML {R : Type} [CommRing R] {n : Nat} (v : Fin n) (α : R)
    (p : FourierMLPoly R n) {U : Finset (Fin n)} (hU : U ∈ (restrictVarML v α p).supp) :
    v ∉ U := by
  intro hv; rw [mem_supp_iff, restrictVarML_coeff] at hU; simp [hv] at hU

private theorem deg_derivVarML_add_one_le {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    (p : FourierMLPoly R n) (hnz : derivVarML v p ≠ 0) :
    (derivVarML v p).deg + 1 ≤ p.deg := by
  have hne : (derivVarML v p).supp.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he; apply hnz; ext U
    exact notMem_supp_iff'.mp (he ▸ Finset.notMem_empty U)
  obtain ⟨U, hU, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  change (derivVarML v p).deg = U.card at hmax
  have hvU : v ∉ U := notMem_supp_derivVarML v p hU
  have hins : insert v U ∈ p.supp := by
    rw [mem_supp_iff]; rw [mem_supp_iff, derivVarML_coeff] at hU; simpa [hvU] using hU
  have hle : (insert v U).card ≤ p.deg := Finset.le_sup (f := Finset.card) hins
  rw [Finset.card_insert_of_notMem hvU] at hle; omega

private theorem msize_derivVarML_le {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    (p : FourierMLPoly R n) : (derivVarML v p).msize ≤ p.msize :=
  le_trans (Finset.card_le_card (supp_derivVarML_subset v p)) Finset.card_image_le

private theorem split_varML {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    (p : FourierMLPoly R n) : p = restrictVarML v 0 p + var v * derivVarML v p := by
  ext U; rw [add_coeff, restrictVarML_coeff, coeff_var_mul, derivVarML_coeff, zero_mul, add_zero]
  by_cases hv : v ∈ U
  · have hsd : symmDiff {v} U = U.erase v := by
      ext x; by_cases hxv : x = v <;> simp [mem_symmDiff, hv, hxv]
    have hvn : v ∉ U.erase v := Finset.notMem_erase v U
    rw [hsd]; simp only [hv, ↓reduceIte, zero_add, hvn, Finset.insert_erase hv]
  · have hsd : symmDiff {v} U = insert v U := by
      ext x; by_cases hxv : x = v <;> simp [mem_symmDiff, hv, hxv]
    have hvs : v ∈ symmDiff {v} U := by rw [hsd]; exact Finset.mem_insert_self v U
    simp only [hv, ↓reduceIte, hvs, add_zero]

private theorem fourierMLToMv_var_mul_of_notMem {F : Type} [Field F] {n : Nat} (v : Fin n)
    (q : FourierMLPoly F n) (hq : ∀ U ∈ q.supp, v ∉ U) :
    fourierMLToMv F n (var v * q) = MvPolynomial.X v * fourierMLToMv F n q := by
  conv_lhs => rw [as_sum_supp q]
  conv_rhs => rw [as_sum_supp q]
  rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hvU := hq U hU
  have hsd : symmDiff {v} U = insert v U := by
    ext x; by_cases hxv : x = v <;> simp [mem_symmDiff, hvU, hxv]
  rw [Algebra.mul_smul_comm, map_smul, map_smul, Algebra.mul_smul_comm]
  congr 1
  rw [show var v = mono {v} from rfl, mono_mul_mono, hsd, fourierMLToMv_mono',
    fourierMLToMv_mono', Finset.prod_insert hvU]

private theorem fourierMLToMv_mul_var_sub {F : Type} [Field F] {n : Nat} (v : Fin n)
    (p : FourierMLPoly F n) :
    MvPolynomial.X v * fourierMLToMv F n p - fourierMLToMv F n (var v * p) =
      fourierMLToMv F n (derivVarML v p) * (MvPolynomial.X v ^ 2 - 1) := by
  let L := fourierMLToMv F n
  have hsp := split_varML v p
  have hvp : var v * p = var v * restrictVarML v 0 p + derivVarML v p := by
    conv_lhs => rw [hsp]
    rw [mul_add, show var v * (var v * derivVarML v p) = var v ^ 2 * derivVarML v p by ring,
      var_sq, one_mul]
  have h1 := fourierMLToMv_var_mul_of_notMem (F := F) v _ (fun _ h => notMem_supp_restrictVarML v 0 p h)
  have h2 := fourierMLToMv_var_mul_of_notMem (F := F) v _ (fun _ h => notMem_supp_derivVarML v p h)
  have hLp : L p = L (restrictVarML v 0 p) + MvPolynomial.X v * L (derivVarML v p) := by
    conv_lhs => rw [hsp]; rw [map_add, h2]
  have hLvp : L (var v * p) = MvPolynomial.X v * L (restrictVarML v 0 p) + L (derivVarML v p) := by
    conv_lhs => rw [hvp]; rw [map_add, h1]
  change MvPolynomial.X v * L p - L (var v * p) = L (derivVarML v p) * (MvPolynomial.X v ^ 2 - 1)
  rw [hLp, hLvp]; ring

private theorem algCore_pcEmitMulVars_drop_bd {R : Type} [CommRing R] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) R)) :
    ∀ (vs : List (Fin m)) (acc : List (MvPolynomial (Fin m) R)) (idx : Nat),
      ∀ r ∈ (pcLinesAux axioms acc (algCore_pcEmitMulVars idx acc.length vs)).drop acc.length,
        polyDeg r ≤ vs.length + polyDeg (acc.getD idx 0) ∧ polySize r ≤ polySize (acc.getD idx 0)
  | [], acc, _, r, hr => by simp [algCore_pcEmitMulVars, pcLinesAux] at hr
  | v :: vs, acc, idx, r, hr => by
      let p1 := MvPolynomial.X v * acc.getD idx 0; let acc1 := acc ++ [p1]
      have hlen1 : acc1.length = acc.length + 1 := by simp [acc1]
      have hstep : pcLinesAux axioms acc (algCore_pcEmitMulVars idx acc.length (v :: vs)) =
          pcLinesAux axioms acc1 (algCore_pcEmitMulVars acc.length acc1.length vs) := by
        dsimp only [algCore_pcEmitMulVars, pcLinesAux, pcEvalStep]; rw [hlen1]
      obtain ⟨tl, htl, _, hdrop1⟩ :=
        pcLinesAux_drop_eq axioms acc1 (algCore_pcEmitMulVars acc.length acc1.length vs)
      have hdrop : (pcLinesAux axioms acc (algCore_pcEmitMulVars idx acc.length (v :: vs))).drop
          acc.length = p1 :: tl := by rw [hstep, htl]; simp [acc1, List.append_assoc]
      rw [hdrop, List.mem_cons] at hr
      have hd1 : polyDeg p1 ≤ 1 + polyDeg (acc.getD idx 0) :=
        le_trans (polyDeg_mul_le' _ _) (Nat.add_le_add_right (PNP.AlgebraicProofCore.polyDeg_X_le v) _)
      have hs1 : polySize p1 ≤ polySize (acc.getD idx 0) := polySize_mul_X_le v _
      rcases hr with rfl | hrt
      · exact ⟨by simp only [List.length_cons]; omega, hs1⟩
      · have ih := algCore_pcEmitMulVars_drop_bd axioms vs acc1 acc.length r (hdrop1 ▸ hrt)
        rw [show acc1.getD acc.length 0 = p1 by simp [acc1]] at ih
        exact ⟨by simp only [List.length_cons]; omega, le_trans ih.2 hs1⟩

private theorem algCore_pcEmitScaledMul_drop_bd {R : Type} [CommRing R] {m : Nat}
    (axioms acc : List (MvPolynomial (Fin m) R)) (c : R) (baseIdx : Nat) (vs : List (Fin m)) :
    ∀ r ∈ (pcLinesAux axioms acc (algCore_pcEmitScaledMul c baseIdx acc.length vs)).drop acc.length,
      polyDeg r ≤ vs.length + polyDeg (acc.getD baseIdx 0) ∧
      polySize r ≤ polySize (acc.getD baseIdx 0) := by
  let p0 := c • acc.getD baseIdx 0; let acc1 := acc ++ [p0]
  have hlen1 : acc1.length = acc.length + 1 := by simp [acc1]
  have hstep : pcLinesAux axioms acc (algCore_pcEmitScaledMul c baseIdx acc.length vs) =
      pcLinesAux axioms acc1 (algCore_pcEmitMulVars acc.length acc1.length vs) := by
    dsimp only [algCore_pcEmitScaledMul, pcLinesAux, pcEvalStep]; rw [zero_smul, add_zero, hlen1]
  obtain ⟨tl, htl, _, hdrop1⟩ := pcLinesAux_drop_eq axioms acc1 (algCore_pcEmitMulVars acc.length acc1.length vs)
  have hdrop : (pcLinesAux axioms acc (algCore_pcEmitScaledMul c baseIdx acc.length vs)).drop
      acc.length = p0 :: tl := by rw [hstep, htl]; simp [acc1, List.append_assoc]
  intro r hr; rw [hdrop, List.mem_cons] at hr
  have hd0 : polyDeg p0 ≤ polyDeg (acc.getD baseIdx 0) := polyDeg_smul_le' c _
  have hs0 : polySize p0 ≤ polySize (acc.getD baseIdx 0) := polySize_smul_le c _
  rcases hr with rfl | hrt
  · exact ⟨by omega, hs0⟩
  · have ih := algCore_pcEmitMulVars_drop_bd axioms vs acc1 acc.length r (hdrop1 ▸ hrt)
    rw [show acc1.getD acc.length 0 = p0 by simp [acc1]] at ih
    exact ⟨by omega, le_trans ih.2 hs0⟩

private theorem algCore_pcEmitTermList_drop_bd {R : Type} [CommRing R] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) R)) (p f : MvPolynomial (Fin m) R) (axIdx D : Nat)
    (hp_deg : polyDeg p ≤ D) :
    ∀ (μs : List (Fin m →₀ Nat)) (_ : ∀ μ ∈ μs, μ ∈ p.support)
      (acc : List (MvPolynomial (Fin m) R)) (sumIdx : Nat) (baseSum : MvPolynomial (Fin m) R)
      (_ : axIdx < acc.length) (_ : sumIdx < acc.length)
      (_ : acc.getD axIdx 0 = f) (_ : acc.getD sumIdx 0 = baseSum),
      ∀ r ∈ (pcLinesAux axioms acc (algCore_pcEmitTermList p axIdx μs sumIdx acc.length).1).drop
          acc.length,
        polyDeg r ≤ max (polyDeg baseSum) (D + polyDeg f) ∧
        polySize r ≤ max (polySize f) (polySize baseSum + μs.length * polySize f)
  | [], _, acc, _, _, _, _, _, _, r, hr => by simp [algCore_pcEmitTermList, pcLinesAux] at hr
  | μ :: μs, hμ, acc, sumIdx, baseSum, hax, hsum, hax_eq, hsum_eq, r, hr => by
      let vs := algCore_monoVars μ
      have hvs_len : vs.length ≤ D := by
        dsimp only [vs]; rw [algCore_monoVars_length]
        exact le_trans (Finset.le_sup (f := fun ν : Fin m →₀ Nat => ν.sum fun _ k => k)
          (hμ μ List.mem_cons_self)) hp_deg
      have hmul := algCore_pcEmitScaledMul_spec axioms acc (p.coeff μ) axIdx vs
      have hmul_bd := algCore_pcEmitScaledMul_drop_bd axioms acc (p.coeff μ) axIdx vs
      let acc1 := pcLinesAux axioms acc (algCore_pcEmitScaledMul (p.coeff μ) axIdx acc.length vs)
      have hacc1_len : acc1.length = acc.length + 1 + vs.length := hmul.1
      let mulIdx := acc.length + vs.length
      have hmul_val : acc1.getD mulIdx 0 = MvPolynomial.monomial μ (p.coeff μ) * f := by
        rw [hmul.2.2, hax_eq, ← algCore_mono_eq_vars_prod μ, ← smul_mul_assoc,
          MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hsum_pres : acc1.getD sumIdx 0 = baseSum := by
        rw [pcLinesAux_getD_lt axioms acc _ sumIdx hsum, hsum_eq]
      let nextSum := baseSum + MvPolynomial.monomial μ (p.coeff μ) * f
      let acc2 := acc1 ++ [nextSum]; let newSumIdx := mulIdx + 1
      have hacc2_len : acc2.length = newSumIdx + 1 := by
        dsimp only [acc2, newSumIdx, mulIdx]; rw [List.length_append, List.length_singleton, hacc1_len]; omega
      have hax2_eq : acc2.getD axIdx 0 = f := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD, pcLinesAux_getD_lt axioms acc _ axIdx hax, hax_eq]
      have hsum2_eq : acc2.getD newSumIdx 0 = nextSum := by
        have heq : acc1.length = newSumIdx := by dsimp only [newSumIdx, mulIdx]; rw [hacc1_len]; omega
        rw [← heq, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have hstep12 : pcLinesAux axioms acc (algCore_pcEmitScaledMul (p.coeff μ) axIdx acc.length vs ++
          [.lincomb 1 sumIdx 1 mulIdx]) = acc2 := by
        rw [pcLinesAux_append]; change pcLinesAux axioms acc1 [.lincomb 1 sumIdx 1 mulIdx] = acc2
        simp only [pcLinesAux, pcEvalStep, one_smul, hsum_pres, hmul_val, nextSum, acc2]
      obtain ⟨tl1, htl1, _, hdrop1⟩ := pcLinesAux_drop_eq axioms acc
        (algCore_pcEmitScaledMul (p.coeff μ) axIdx acc.length vs)
      obtain ⟨tl2, htl2, _, hdrop2⟩ := pcLinesAux_drop_eq axioms acc2
        (algCore_pcEmitTermList p axIdx μs newSumIdx acc2.length).1
      have hdrop_tot : (pcLinesAux axioms acc (algCore_pcEmitTermList p axIdx (μ :: μs) sumIdx
          acc.length).1).drop acc.length = tl1 ++ [nextSum] ++ tl2 := by
        dsimp only [algCore_pcEmitTermList]; rw [pcLinesAux_append, hstep12]
        have hacc2_eq : acc2 = acc ++ (tl1 ++ [nextSum]) := by
          dsimp only [acc2]; rw [show acc1 = acc ++ tl1 from htl1, List.append_assoc]
        change (pcLinesAux axioms acc2 (algCore_pcEmitTermList p axIdx μs newSumIdx
          (acc.length + vs.length + 1 + 1)).1).drop acc.length = _
        rw [← hacc2_len, htl2, hacc2_eq, List.append_assoc, List.drop_left' rfl]
      rw [hdrop_tot, List.mem_append, List.mem_append, List.mem_singleton] at hr
      have hmon_d : polyDeg (MvPolynomial.monomial μ (p.coeff μ) * f) ≤ D + polyDeg f :=
        le_trans (polyDeg_mul_le' _ _) (Nat.add_le_add
          (le_trans (MvPolynomial.totalDegree_monomial_le μ (p.coeff μ))
            (by change μ.sum (fun _ k => k) ≤ D; rw [← algCore_monoVars_length μ]; exact hvs_len)) le_rfl)
      have hns_d : polyDeg nextSum ≤ max (polyDeg baseSum) (D + polyDeg f) :=
        le_trans (polyDeg_add_le' _ _) (max_le (le_max_left _ _) (le_trans hmon_d (le_max_right _ _)))
      have hns_s : polySize nextSum ≤ polySize baseSum + polySize f :=
        le_trans (polySize_add_le _ _) (Nat.add_le_add_left (polySize_monomial_mul_le' μ _ f) _)
      rcases hr with (hr1 | rfl) | hr2
      · obtain ⟨hd, hs⟩ := hmul_bd r (hdrop1 ▸ hr1); rw [hax_eq] at hd hs
        exact ⟨le_trans hd (le_trans (Nat.add_le_add_right hvs_len _) (le_max_right _ _)),
          le_trans hs (le_max_left _ _)⟩
      · exact ⟨hns_d, le_trans hns_s (le_trans (Nat.add_le_add_left
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _) (le_max_right _ _))⟩
      · have ih := algCore_pcEmitTermList_drop_bd axioms p f axIdx D hp_deg μs
          (fun ν hν => hμ ν (List.mem_cons_of_mem _ hν)) acc2 newSumIdx nextSum
          (by simp [acc2]; omega) (by rw [hacc2_len]; omega) hax2_eq hsum2_eq r (hdrop2 ▸ hr2)
        refine ⟨le_trans ih.1 (max_le hns_d (le_max_right _ _)), le_trans ih.2 (max_le (le_max_left _ _) ?_)⟩
        exact le_trans (Nat.add_le_add_right hns_s _) (le_trans (by simp [Nat.add_assoc, Nat.succ_mul]; omega)
          (le_max_right _ _))

private noncomputable def pcEmitPolyMul {R : Type} [CommRing R] {m : Nat}
    (p : MvPolynomial (Fin m) R) (axIdx nextIdx : Nat) : List (PCStep R m) × Nat :=
  let r := algCore_pcEmitTermList p axIdx p.support.toList nextIdx (nextIdx + 1)
  (.lincomb 0 0 0 0 :: r.1, r.2)

private theorem pcEmitPolyMul_spec {R : Type} [CommRing R] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) R)) (p : MvPolynomial (Fin m) R)
    (acc : List (MvPolynomial (Fin m) R)) (axIdx : Nat) (hax : axIdx < acc.length) :
    let f := acc.getD axIdx 0; let res := pcEmitPolyMul p axIdx acc.length
    let out := pcLinesAux axioms acc res.1
    res.2 < out.length ∧ out.getD res.2 0 = p * f ∧
    res.1.length ≤ polySize p * (polyDeg p + 2) + 1 ∧
    (∀ r ∈ out.drop acc.length, polyDeg r ≤ polyDeg p + polyDeg f ∧ polySize r ≤ max 1 (polySize p) * polySize f) := by
  let f := acc.getD axIdx 0; let acc1 := acc ++ [(0 : MvPolynomial (Fin m) R)]
  have hlen1 : acc1.length = acc.length + 1 := by simp [acc1]
  have hstep0 : pcLinesAux axioms acc [.lincomb (0 : R) 0 0 0] = acc1 := by
    simp only [pcLinesAux, pcEvalStep, zero_smul, add_zero, acc1]
  have hax1_eq : acc1.getD axIdx 0 = f := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hax, ← List.getD_eq_getElem?_getD]
  have ht := algCore_pcEmitTermList_spec axioms p f axIdx (polyDeg p) le_rfl p.support.toList
    (fun _ h => Finset.mem_toList.mp h) acc1 acc.length 0 (by rw [hlen1]; omega) (by rw [hlen1]; omega)
    hax1_eq (by simp [acc1])
  have hbd := algCore_pcEmitTermList_drop_bd axioms p f axIdx (polyDeg p) le_rfl p.support.toList
    (fun _ h => Finset.mem_toList.mp h) acc1 acc.length 0 (by rw [hlen1]; omega) (by rw [hlen1]; omega)
    hax1_eq (by simp [acc1])
  have hout_eq : pcLinesAux axioms acc (pcEmitPolyMul p axIdx acc.length).1 =
      pcLinesAux axioms acc1 (algCore_pcEmitTermList p axIdx p.support.toList acc.length acc1.length).1 := by
    dsimp only [pcEmitPolyMul]; rw [← List.singleton_append, pcLinesAux_append, hstep0, hlen1]
  obtain ⟨tl, htl, _, hdrop1⟩ := pcLinesAux_drop_eq axioms acc1
    (algCore_pcEmitTermList p axIdx p.support.toList acc.length acc1.length).1
  have hsum_pf : (p.support.toList.map fun μ => MvPolynomial.monomial μ (p.coeff μ) * f).sum = p * f := by
    have hr : ∀ xs : List (Fin m →₀ Nat),
        (xs.map fun μ => MvPolynomial.monomial μ (p.coeff μ) * f).sum =
          (xs.map fun μ => MvPolynomial.monomial μ (p.coeff μ)).sum * f := fun xs => by
      induction xs with | nil => simp | cons _ _ ih => simp [add_mul, ih]
    rw [hr, ← List.sum_toFinset _ p.support.nodup_toList,
      show p.support.toList.toFinset = p.support by ext x; simp, ← MvPolynomial.as_sum p]
  have hr_eq : (pcEmitPolyMul p axIdx acc.length).2 =
      (algCore_pcEmitTermList p axIdx p.support.toList acc.length acc1.length).2 := by
    dsimp only [pcEmitPolyMul]; rw [← hlen1]
  refine ⟨by rw [hout_eq, hr_eq]; exact ht.2.2.1,
    by rw [hout_eq, hr_eq, ht.2.2.2, zero_add, hsum_pf], ?_, ?_⟩
  · have hlen_t' : acc1.length +
        (algCore_pcEmitTermList p axIdx p.support.toList acc.length acc1.length).1.length ≤
        acc1.length + p.support.card * (polyDeg p + 2) := by
      simpa only [pcLinesAux_length_eq, Finset.length_toList] using ht.1
    dsimp only [pcEmitPolyMul, polySize]; rw [List.length_cons, ← hlen1]; omega
  · intro r hr
    have hdrop_tot : (pcLinesAux axioms acc (pcEmitPolyMul p axIdx acc.length).1).drop acc.length = [0] ++ tl := by
      rw [hout_eq, htl]; simp [acc1, List.append_assoc]
    rw [hdrop_tot, List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | hrt
    · simp [polyDeg, polySize]
    · obtain ⟨hd, hs⟩ := hbd r (hdrop1 ▸ hrt)
      simp only [show polyDeg (0 : MvPolynomial (Fin m) R) = 0 by simp [polyDeg], Nat.zero_max,
        show polySize (0 : MvPolynomial (Fin m) R) = 0 by simp [polySize], Nat.zero_add,
        Finset.length_toList] at hd hs
      exact ⟨hd, le_trans hs (max_le (Nat.le_mul_of_pos_left _ (le_max_left 1 (polySize p)))
        (Nat.mul_le_mul_right _ (le_max_right 1 (polySize p))))⟩

private noncomputable def pcEmitSumPolyMul {R : Type} [CommRing R] {m : Nat}
    (bs : Fin m → MvPolynomial (Fin m) R) (mkQ : Fin m → PCStep R m) :
    List (Fin m) → Nat → Nat → List (PCStep R m) × Nat
  | [], sumIdx, _ => ([], sumIdx)
  | i :: rest, sumIdx, nextIdx =>
      let m1 := pcEmitPolyMul (bs i) nextIdx (nextIdx + 1)
      let n1 := nextIdx + 1 + m1.1.length
      let recRes := pcEmitSumPolyMul bs mkQ rest n1 (n1 + 1)
      ([mkQ i] ++ m1.1 ++ [.lincomb 1 sumIdx 1 m1.2] ++ recRes.1, recRes.2)

private theorem pcEmitSumPolyMul_spec {R : Type} [CommRing R] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) R)) (bs : Fin m → MvPolynomial (Fin m) R)
    (qOf : Fin m → MvPolynomial (Fin m) R) (mkQ : Fin m → PCStep R m)
    (hmkQ : ∀ acc' i, pcEvalStep axioms acc' (mkQ i) = qOf i) (D B Mq : Nat)
    (hB : ∀ i, polyDeg (bs i) + polyDeg (qOf i) ≤ D ∧ polySize (bs i) ≤ B)
    (hMq : ∀ i, polyDeg (qOf i) ≤ D ∧ polySize (qOf i) ≤ Mq) :
    ∀ (xs : List (Fin m)) (acc : List (MvPolynomial (Fin m) R))
      (sumIdx k₀ : Nat) (base : MvPolynomial (Fin m) R),
      sumIdx < acc.length → acc.getD sumIdx 0 = base →
      polyDeg base ≤ D → polySize base ≤ k₀ * max 1 B * max 1 Mq →
      let res := pcEmitSumPolyMul bs mkQ xs sumIdx acc.length
      let out := pcLinesAux axioms acc res.1
      res.2 < out.length ∧ out.getD res.2 0 = base + (xs.map fun i => bs i * qOf i).sum ∧
      res.1.length ≤ xs.length * (B * (D + 2) + 3) ∧
      (∀ r ∈ out.drop acc.length, polyDeg r ≤ D ∧ polySize r ≤ (k₀ + xs.length) * max 1 B * max 1 Mq)
  | [], acc, sumIdx, _, _, hsum, hval, _, _ => by simp [pcEmitSumPolyMul, pcLinesAux]; exact ⟨hsum, hval⟩
  | i :: rest, acc, sumIdx, k₀, base, hsum, hval, hbD, hbS => by
      let accQ := acc ++ [qOf i]
      have haccQ_eq : pcLinesAux axioms acc [mkQ i] = accQ := by simp only [pcLinesAux, hmkQ, accQ]
      have hlenQ : accQ.length = acc.length + 1 := by simp [accQ]
      have hqVal : accQ.getD acc.length 0 = qOf i := by simp [accQ]
      have hm := pcEmitPolyMul_spec axioms (bs i) accQ acc.length (by simp [accQ])
      rw [hqVal] at hm
      let m1 := pcEmitPolyMul (bs i) acc.length accQ.length
      let acc1 := pcLinesAux axioms accQ m1.1
      have hlen1 : acc1.length = accQ.length + m1.1.length := pcLinesAux_length_eq _ _ _
      have hsum1_val : acc1.getD sumIdx 0 = base := by
        rw [pcLinesAux_getD_lt axioms accQ _ sumIdx (by rw [hlenQ]; omega),
          List.getD_eq_getElem?_getD, List.getElem?_append_left hsum, ← List.getD_eq_getElem?_getD, hval]
      let nextBase := base + bs i * qOf i; let combStep : PCStep R m := .lincomb 1 sumIdx 1 m1.2
      have hcomb_val : pcEvalStep axioms acc1 combStep = nextBase := by
        dsimp only [combStep, pcEvalStep]; rw [hsum1_val, hm.2.1, one_smul, one_smul]
      let acc2 := acc1 ++ [nextBase]; have hlen2 : acc2.length = acc1.length + 1 := by simp [acc2]
      have hnbD : polyDeg nextBase ≤ D :=
        le_trans (polyDeg_add_le' _ _) (max_le hbD (le_trans (polyDeg_mul_le' _ _) (hB i).1))
      have hmul_sz : polySize (bs i * qOf i) ≤ max 1 B * max 1 Mq :=
        le_trans (polySize_mul_le _ _)
          (Nat.mul_le_mul (le_trans (hB i).2 (le_max_right _ _)) (le_trans (hMq i).2 (le_max_right _ _)))
      have hnbS : polySize nextBase ≤ (k₀ + 1) * max 1 B * max 1 Mq := by
        calc polySize nextBase ≤ polySize base + polySize (bs i * qOf i) := polySize_add_le _ _
          _ ≤ k₀ * max 1 B * max 1 Mq + max 1 B * max 1 Mq := Nat.add_le_add hbS hmul_sz
          _ = (k₀ + 1) * max 1 B * max 1 Mq := by ring
      have ih := pcEmitSumPolyMul_spec axioms bs qOf mkQ hmkQ D B Mq hB hMq rest acc2
        acc1.length (k₀ + 1) nextBase (by rw [hlen2]; omega) (by simp [acc2]) hnbD hnbS
      have hpref : pcLinesAux axioms acc ([mkQ i] ++ m1.1 ++ [combStep]) = acc2 := by
        rw [pcLinesAux_append, pcLinesAux_append, haccQ_eq]
        change pcLinesAux axioms acc1 [combStep] = acc2; simp only [pcLinesAux, hcomb_val, acc2]
      have hfold : pcLinesAux axioms acc (pcEmitSumPolyMul bs mkQ (i :: rest) sumIdx acc.length).1 =
          pcLinesAux axioms acc2 (pcEmitSumPolyMul bs mkQ rest acc1.length acc2.length).1 := by
        dsimp only [pcEmitSumPolyMul]; rw [show acc.length + 1 = accQ.length from hlenQ.symm]
        change pcLinesAux axioms acc (([mkQ i] ++ m1.1 ++ [combStep]) ++
            (pcEmitSumPolyMul bs mkQ rest (accQ.length + m1.1.length) (accQ.length + m1.1.length + 1)).1) = _
        rw [pcLinesAux_append, hpref, ← hlen1, ← hlen2]
      have hres2_eq : (pcEmitSumPolyMul bs mkQ (i :: rest) sumIdx acc.length).2 =
          (pcEmitSumPolyMul bs mkQ rest acc1.length acc2.length).2 := by
        dsimp only [pcEmitSumPolyMul]; rw [← hlenQ, ← hlen1, ← hlen2]
      refine ⟨by rw [hfold, hres2_eq]; exact ih.1,
        by rw [hfold, hres2_eq, ih.2.1]; simp [nextBase, List.map_cons, List.sum_cons, add_assoc], ?_, ?_⟩
      · dsimp only [pcEmitSumPolyMul]; rw [← hlenQ]
        have hmL : m1.1.length ≤ B * (D + 2) + 1 := by
          have := (hB i).1; have := (hB i).2
          exact le_trans hm.2.2.1 (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1)
        have hrL : (pcEmitSumPolyMul bs mkQ rest (accQ.length + m1.1.length)
            (accQ.length + m1.1.length + 1)).1.length ≤ rest.length * (B * (D + 2) + 3) := by
          simpa only [← hlen1, ← hlen2] using ih.2.2.1
        change (([mkQ i] ++ m1.1 ++ [combStep]) ++ (pcEmitSumPolyMul bs mkQ rest
          (accQ.length + m1.1.length) (accQ.length + m1.1.length + 1)).1).length ≤ _
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_mul, Nat.one_mul]; omega
      · intro r hr; rw [hfold] at hr
        obtain ⟨tl1, htl1, _, hdrop1⟩ := pcLinesAux_drop_eq axioms accQ m1.1
        obtain ⟨tl2, htl2, _, hdrop2⟩ := pcLinesAux_drop_eq axioms acc2
          (pcEmitSumPolyMul bs mkQ rest acc1.length acc2.length).1
        have hdrop_tot : (pcLinesAux axioms acc2
            (pcEmitSumPolyMul bs mkQ rest acc1.length acc2.length).1).drop acc.length =
            [qOf i] ++ tl1 ++ [nextBase] ++ tl2 := by
          have ha2 : acc2 = acc ++ ([qOf i] ++ tl1 ++ [nextBase]) := by
            dsimp only [acc2]; rw [show acc1 = accQ ++ tl1 from htl1]; simp [accQ, List.append_assoc]
          rw [htl2, ha2, List.append_assoc, List.drop_left' rfl]
        rw [hdrop_tot, List.mem_append, List.mem_append, List.mem_append, List.mem_singleton,
          List.mem_singleton] at hr
        have hmul_max : 1 * max 1 B * max 1 Mq ≤ (k₀ + (i :: rest).length) * max 1 B * max 1 Mq :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp; omega))
        rcases hr with ((rfl | hr1) | rfl) | hr2
        · refine ⟨(hMq i).1, le_trans ?_ hmul_max⟩
          calc polySize (qOf i) ≤ max 1 Mq := le_trans (hMq i).2 (le_max_right 1 Mq)
            _ = 1 * 1 * max 1 Mq := by ring
            _ ≤ 1 * max 1 B * max 1 Mq := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1 (le_max_left 1 B))
        · obtain ⟨hd, hs⟩ := hm.2.2.2 r (hdrop1 ▸ hr1)
          refine ⟨le_trans hd (hB i).1, le_trans hs (le_trans ?_ hmul_max)⟩
          exact le_trans (Nat.mul_le_mul (max_le_max_left 1 (hB i).2) (le_trans (hMq i).2 (le_max_right _ _)))
            (by rw [one_mul])
        · exact ⟨hnbD, le_trans hnbS (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp)))⟩
        · obtain ⟨hd, hs⟩ := ih.2.2.2 r (hdrop2 ▸ hr2)
          exact ⟨hd, le_trans hs (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp; omega)))⟩

private def simLinesAux {Src Step : Type} (sEval : List Src → Step → Src) :
    List Src → List Step → List Src
  | acc, [] => acc
  | acc, s :: ss => simLinesAux sEval (acc ++ [sEval acc s]) ss

private theorem simLinesAux_fourier {F : Type} [Field F] {n : Nat} (fAx : List (FourierMLPoly F n)) :
    ∀ ss acc, fourierMLPcLinesAux fAx acc ss = simLinesAux (fourierMLPcEvalStep fAx) acc ss
  | [], _ => rfl
  | _ :: ss, acc => simLinesAux_fourier fAx ss (acc ++ [fourierMLPcEvalStep fAx acc _])

private theorem simLinesAux_drop_step {Src Step : Type} (sEval : List Src → Step → Src)
    (s : Step) (ss : List Step) (sAcc : List Src) :
    (simLinesAux sEval sAcc (s :: ss)).drop sAcc.length =
      [sEval sAcc s] ++ (simLinesAux sEval (sAcc ++ [sEval sAcc s]) ss).drop (sAcc.length + 1) := by
  have htl : ∀ (ts : List Step) (bs : List Src), ∃ tl, simLinesAux sEval bs ts = bs ++ tl := by
    intro ts; induction ts with
    | nil => intro bs; exact ⟨[], by simp [simLinesAux]⟩
    | cons a as ih =>
        intro bs; obtain ⟨t, ht⟩ := ih (bs ++ [sEval bs a])
        exact ⟨sEval bs a :: t, by simpa [simLinesAux, List.append_assoc] using ht⟩
  obtain ⟨tl, htl'⟩ := htl ss (sAcc ++ [sEval sAcc s])
  dsimp only [simLinesAux]
  have h1 : (sAcc ++ [sEval sAcc s] ++ tl).drop sAcc.length = [sEval sAcc s] ++ tl := by
    rw [List.append_assoc, List.drop_left' rfl]
  have h2 : (sAcc ++ [sEval sAcc s] ++ tl).drop (sAcc.length + 1) = tl := by
    rw [show sAcc.length + 1 = (sAcc ++ [sEval sAcc s]).length by simp, List.drop_left' rfl]
  rw [htl', h1, h2]

private theorem simStepCompile {R Src Step : Type} [CommRing R] {m : Nat}
    (sEval : List Src → Step → Src) (sZero : Src) (trgAx : List (MvPolynomial (Fin m) R))
    (φ : Src → MvPolynomial (Fin m) R) (srcSz : Src → Nat) (inv : List Src → Prop) (D K : Nat)
    (hstep : ∀ (s : Step) (ss : List Step) (sAcc : List Src)
      (pAcc : List (MvPolynomial (Fin m) R)) (imap : List Nat),
      imap.length = sAcc.length →
      (∀ i < sAcc.length, imap.getD i 0 < pAcc.length ∧ pAcc.getD (imap.getD i 0) 0 = φ (sAcc.getD i sZero)) →
      inv (simLinesAux sEval sAcc (s :: ss)) → (∀ r ∈ pAcc, polyDeg r ≤ D) →
      ∃ (chunk : List (PCStep R m)) (newIdx : Nat),
        let pOut := pcLinesAux trgAx pAcc chunk
        newIdx < pOut.length ∧ pOut.getD newIdx 0 = φ (sEval sAcc s) ∧
        (∀ r ∈ pOut.drop pAcc.length, polyDeg r ≤ D) ∧
        ((pOut.drop pAcc.length).map polySize).sum ≤ K * srcSz (sEval sAcc s)) :
    ∀ (ss : List Step) (sAcc : List Src) (pAcc : List (MvPolynomial (Fin m) R)) (imap : List Nat),
      imap.length = sAcc.length →
      (∀ i < sAcc.length, imap.getD i 0 < pAcc.length ∧ pAcc.getD (imap.getD i 0) 0 = φ (sAcc.getD i sZero)) →
      inv (simLinesAux sEval sAcc ss) → (∀ r ∈ pAcc, polyDeg r ≤ D) →
      ∃ out : List (PCStep R m) × List Nat,
        let pOut := pcLinesAux trgAx pAcc out.1
        out.2.length = (simLinesAux sEval sAcc ss).length ∧
        (∀ i < (simLinesAux sEval sAcc ss).length, out.2.getD i 0 < pOut.length ∧
          pOut.getD (out.2.getD i 0) 0 = φ ((simLinesAux sEval sAcc ss).getD i sZero)) ∧
        (∀ r ∈ pOut, polyDeg r ≤ D) ∧
        ((pOut.drop pAcc.length).map polySize).sum ≤
          K * ((simLinesAux sEval sAcc ss).drop sAcc.length |>.map srcSz).sum
  | [], _, pAcc, imap, hl, hinv, _, hpdeg => by
      simp only [simLinesAux, List.drop_length, List.map_nil, List.sum_nil, Nat.mul_zero]
      exact ⟨([], imap), hl, hinv, hpdeg, by simp [pcLinesAux]⟩
  | s :: rest, sAcc, pAcc, imap, hl, hinv, hinvS, hpdeg => by
      obtain ⟨chunk, newIdx, hnewLt, hnewVal, hnewDeg, hnewSum⟩ :=
        hstep s rest sAcc pAcc imap hl hinv hinvS hpdeg
      let q_new := sEval sAcc s; let sAcc' := sAcc ++ [q_new]
      let pAcc' := pcLinesAux trgAx pAcc chunk; let imap' := imap ++ [newIdx]
      have hinv' : ∀ i < sAcc'.length, imap'.getD i 0 < pAcc'.length ∧
          pAcc'.getD (imap'.getD i 0) 0 = φ (sAcc'.getD i sZero) := fun i hi => by
        rw [List.length_append, List.length_singleton] at hi; simp only [imap', sAcc', List.getD_eq_getElem?_getD]
        by_cases hilt : i < sAcc.length
        · rw [List.getElem?_append_left (hl ▸ hilt), List.getElem?_append_left hilt]
          have h1 := hinv i hilt; simp only [List.getD_eq_getElem?_getD] at h1
          have hg := pcLinesAux_getD_lt trgAx pAcc chunk (imap[i]?.getD 0) h1.1
          simp only [List.getD_eq_getElem?_getD] at hg
          exact ⟨lt_of_lt_of_le h1.1 (pcLinesAux_length_ge trgAx pAcc chunk), by rw [hg, h1.2]⟩
        · obtain rfl : i = sAcc.length := by omega
          rw [List.getElem?_append_right (Nat.le_of_eq hl), hl, Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some]
          exact ⟨hnewLt, hnewVal⟩
      have hpdeg' : ∀ r ∈ pAcc', polyDeg r ≤ D := fun r hr => by
        obtain ⟨tl, htl, _, hdrop⟩ := pcLinesAux_drop_eq trgAx pAcc chunk
        change r ∈ pcLinesAux trgAx pAcc chunk at hr; rw [htl, List.mem_append] at hr
        rcases hr with hr0 | hr1; exact hpdeg r hr0; exact hnewDeg r (hdrop ▸ hr1)
      obtain ⟨⟨restOut, outMap⟩, houtL, houtI, houtD, houtS⟩ :=
        simStepCompile sEval sZero trgAx φ srcSz inv D K hstep rest sAcc' pAcc' imap'
          (by simp [imap', sAcc', hl]) hinv' hinvS hpdeg'
      have hdrop_tot : (pcLinesAux trgAx pAcc (chunk ++ restOut)).drop pAcc.length =
          (pAcc'.drop pAcc.length) ++ ((pcLinesAux trgAx pAcc' restOut).drop pAcc'.length) := by
        obtain ⟨tl1, htl1, _, hdrop1⟩ := pcLinesAux_drop_eq trgAx pAcc chunk
        obtain ⟨tl2, htl2, _, hdrop2⟩ := pcLinesAux_drop_eq trgAx pAcc' restOut
        rw [pcLinesAux_append]; change (pcLinesAux trgAx pAcc' restOut).drop pAcc.length = _
        rw [hdrop2, htl2, hdrop1, show pAcc' = pAcc ++ tl1 from htl1, List.append_assoc, List.drop_left' rfl]
      refine ⟨(chunk ++ restOut, outMap), houtL,
        by simpa [pAcc', pcLinesAux_append, sAcc', simLinesAux] using houtI,
        by simpa [pAcc', pcLinesAux_append] using houtD, ?_⟩
      rw [hdrop_tot, simLinesAux_drop_step, List.map_append, List.sum_append, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton, Nat.mul_add]
      exact Nat.add_le_add hnewSum (by simpa [pAcc', pcLinesAux_append, sAcc', simLinesAux,
        show sAcc'.length = sAcc.length + 1 by simp [sAcc']] using houtS)

/-- `{±1} → {0, 1}` `PCR` basis switch (`fourierPCRML_to_pc_switch`): translates
`FourierPCRMLProof F (cnf.map (mlClause F))` over any field with `(2 : F) ≠ 0` into a standard
`{0, 1}` `PCProof F (cnf.map (clausePoly F))` of degree `≤ max π.deg (cnfMaxLen cnf) + 1` and
size `O(n^2 * (π.deg + cnfMaxLen cnf) * π.size^3 * 2 ^ (2 * π.deg + 6 * cnfMaxLen cnf))`. -/
theorem fourierPCRML_to_pc_switch {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    {cnf : CNF n} (π : FourierPCRMLProof F (cnf.map (mlClause F))) :
    ∃ π' : PCProof F (cnf.map (clausePoly F)),
      π'.deg ≤ max π.deg (cnfMaxLen cnf) + 1 ∧
      π'.size ≤ (n + 1) ^ 2 * (π.deg + cnfMaxLen cnf + 4) * (π.size + 2) ^ 3 *
        2 ^ (2 * π.deg + 6 * cnfMaxLen cnf + 6) + 1 := by
  let L := fourierMLToMv F n
  let φmv : FourierMLPoly F n → MvPolynomial (Fin n) F := fun p => fourierToBoolHom F n (L p)
  let fAx := cnf.map (mlClause F); let pAx := cnf.map (clausePoly F)
  let D := max π.deg (cnfMaxLen cnf) + 1
  have hφ_deg : ∀ p, polyDeg (φmv p) ≤ p.deg := fun p =>
    le_trans (polyDeg_fourierToBoolHom_le F _) (polyDeg_fourierMLToMv_le p)
  have hφ_sz : ∀ p, polySize (φmv p) ≤ p.msize * 2 ^ p.deg := fun p =>
    le_trans (polySize_fourierToBoolHom_le _)
      (Nat.mul_le_mul (polySize_fourierMLToMv_le p) (Nat.pow_le_pow_right (by decide) (polyDeg_fourierMLToMv_le p)))
  let Lbd := (n + 1) * (D + 3) * (π.size + 1) * 2 ^ (π.deg + 3 * cnfMaxLen cnf + 3)
  let Msz := 2 * (n + 1) * (π.size + 1) * 2 ^ (π.deg + 3 * cnfMaxLen cnf)
  let K := Lbd * Msz
  have hLbd1 : 1 ≤ Lbd := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by simp) (by simp)) (by simp)) Nat.one_le_two_pow
  have hinv_bd : ∀ (lines : List (FourierMLPoly F n)), (∀ q ∈ lines, q.deg ≤ π.deg ∧ q.msize ≤ π.size) →
      ∀ (s : FourierMLPCStep F n) (ss : List (FourierMLPCStep F n)) (sAcc : List (FourierMLPoly F n))
        (pAcc : List (MvPolynomial (Fin n) F)) (imap : List Nat), imap.length = sAcc.length →
      (∀ i < sAcc.length, imap.getD i 0 < pAcc.length ∧ pAcc.getD (imap.getD i 0) 0 = φmv (sAcc.getD i 0)) →
      (∀ q ∈ simLinesAux (fourierMLPcEvalStep fAx) sAcc (s :: ss), q.deg ≤ π.deg ∧ q.msize ≤ π.size) →
      (∀ r ∈ pAcc, polyDeg r ≤ D) →
      ∃ (chunk : List (PCStep F n)) (newIdx : Nat),
        let pOut := pcLinesAux pAx pAcc chunk
        newIdx < pOut.length ∧ pOut.getD newIdx 0 = φmv (fourierMLPcEvalStep fAx sAcc s) ∧
        (∀ r ∈ pOut.drop pAcc.length, polyDeg r ≤ D) ∧
        ((pOut.drop pAcc.length).map polySize).sum ≤ K * (fourierMLPcEvalStep fAx sAcc s).msize := by
    intro _ _ s ss sAcc pAcc imap hl hinv hfbd _
    let q_new := fourierMLPcEvalStep fAx sAcc s
    by_cases hqz : q_new = 0
    · refine ⟨[.lincomb 0 0 0 0], pAcc.length, by simp [pcLinesAux],
        by dsimp only [φmv]; rw [show fourierMLPcEvalStep fAx sAcc s = 0 from hqz, map_zero, map_zero]
           simp [pcLinesAux, pcEvalStep],
        fun r hr => by
          simp only [pcLinesAux, pcEvalStep, zero_smul, add_zero, List.drop_left' rfl, List.mem_singleton] at hr
          subst hr; simp [polyDeg],
        by simp [pcLinesAux, pcEvalStep, polySize]⟩
    · have hqms1 : 1 ≤ q_new.msize := msize_pos_of_ne_zero hqz
      have hq_mem : q_new ∈ simLinesAux (fourierMLPcEvalStep fAx) sAcc (s :: ss) := by
        rw [← simLinesAux_fourier]; exact fourierMLPcLinesAux_prefix_mem fAx ss (sAcc ++ [q_new]) q_new (by simp)
      have hq_deg := (hfbd q_new hq_mem).1; have hq_ms := (hfbd q_new hq_mem).2
      have hpow_m_deg : 2 ^ cnfMaxLen cnf ≤ 2 ^ (π.deg + 3 * cnfMaxLen cnf) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hpow_d_deg : 2 ^ π.deg ≤ 2 ^ (π.deg + 3 * cnfMaxLen cnf) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow_3m : 2 ^ (3 * cnfMaxLen cnf) ≤ 2 ^ (π.deg + 3 * cnfMaxLen cnf) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hφq_msz : polySize (φmv q_new) ≤ Msz := by
        have h1 := le_trans (hφ_sz q_new) (Nat.mul_le_mul (by omega : q_new.msize ≤ π.size + 1)
          (Nat.pow_le_pow_right (by decide) (le_trans hq_deg (by omega : π.deg ≤ π.deg + 3 * cnfMaxLen cnf))))
        dsimp only [Msz]; rw [← one_mul ((π.size + 1) * _)] at h1
        calc polySize (φmv q_new) ≤ 1 * ((π.size + 1) * 2 ^ (π.deg + 3 * cnfMaxLen cnf)) := h1
          _ ≤ (2 * (n + 1)) * ((π.size + 1) * 2 ^ (π.deg + 3 * cnfMaxLen cnf)) := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
      suffices hnz : ∃ (chunk : List (PCStep F n)) (newIdx : Nat),
          let pOut := pcLinesAux pAx pAcc chunk
          newIdx < pOut.length ∧ pOut.getD newIdx 0 = φmv q_new ∧
          (∀ r ∈ pOut.drop pAcc.length, polyDeg r ≤ D ∧ polySize r ≤ Msz) ∧ chunk.length ≤ Lbd by
        obtain ⟨chunk, newIdx, hlt, hval, hbd, hlen⟩ := hnz
        refine ⟨chunk, newIdx, hlt, hval, fun r hr => (hbd r hr).1, ?_⟩
        obtain ⟨tl, _, htlen, hdrop⟩ := pcLinesAux_drop_eq pAx pAcc chunk
        rw [hdrop]
        have hkl : Msz * tl.length ≤ K := (Nat.mul_le_mul_left Msz (htlen ▸ hlen)).trans (Nat.mul_comm Msz Lbd).le
        exact (list_sum_map_le_mul polySize Msz tl fun r hr => (hbd r (hdrop ▸ hr)).2).trans
          (hkl.trans (Nat.le_mul_of_pos_right K hqms1))
      cases hs_eq : s with
      | axiomStep j =>
          by_cases hj : j < cnf.length
          · let c := cnf[j]; have hc : c ∈ cnf := List.getElem_mem hj
            obtain ⟨bs, hbs1, hbs2⟩ := fourierClausePoly_boolSub_mlClause h2 cnf hc
            have hq_ax : q_new = mlClause F c := by
              dsimp only [q_new]; rw [hs_eq]; dsimp only [fourierMLPcEvalStep, fAx, c]
              rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
                Option.map_some, Option.getD_some]
            have hcl_deg : polyDeg (clausePoly F c) ≤ D :=
              le_trans (PNP.AlgebraicProofCore.polyDeg_clausePoly_le F c) (le_trans (length_le_cnfMaxLen hc) (by omega))
            have hcl_sz : polySize (clausePoly F c) ≤ Msz := by
              have h1 := le_trans (PNP.AlgebraicProofCore.polySize_clausePoly_le F c)
                (Nat.pow_le_pow_right (by decide) (length_le_cnfMaxLen hc))
              have hmul : 1 ≤ 2 * (n + 1) * (π.size + 1) := Nat.mul_pos (by omega) (by simp)
              dsimp only [Msz]
              calc
                polySize (clausePoly F c) ≤ 1 * 2 ^ (π.deg + 3 * cnfMaxLen cnf) := by
                  rw [one_mul]; exact le_trans h1 hpow_m_deg
                _ ≤ (2 * (n + 1) * (π.size + 1)) * 2 ^ (π.deg + 3 * cnfMaxLen cnf) := Nat.mul_le_mul_right _ hmul
                _ = 2 * (n + 1) * (π.size + 1) * 2 ^ (π.deg + 3 * cnfMaxLen cnf) := by ring
            let sAx : PCStep F n := .axiomStep j; let pacc1 := pAcc ++ [clausePoly F c]
            have hp1_eq : pcLinesAux pAx pAcc [sAx] = pacc1 := by
              simp only [pcLinesAux, sAx, pcEvalStep, pAx]
              rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
                Option.map_some, Option.getD_some]
            by_cases hc2 : 2 ≤ c.length
            · let pacc2 := pacc1 ++ [(0 : MvPolynomial (Fin n) F)]
              have hp2_0 : pacc2.getD pacc1.length 0 = 0 := by simp [pacc2]
              let errRes := pcEmitSumPolyMul bs (fun i => .boolStep i) (List.finRange n) pacc1.length pacc2.length
              have hmax_c : c.length ≤ cnfMaxLen cnf := length_le_cnfMaxLen hc
              have herr := pcEmitSumPolyMul_spec pAx bs (fun i => MvPolynomial.X i ^ 2 - MvPolynomial.X i)
                (fun i => .boolStep i) (fun _ _ => rfl) (cnfMaxLen cnf) (2 ^ (3 * cnfMaxLen cnf)) 2
                (fun i => ⟨by
                  rcases (hbs1 i).1 with h0 | hbd
                  · rw [h0, show polyDeg (0 : MvPolynomial (Fin n) F) = 0 by simp [polyDeg], Nat.zero_add]
                    exact le_trans (polyDeg_boolAx_le (R := F) i) (le_trans hc2 hmax_c)
                  · have := polyDeg_boolAx_le (R := F) i; omega, (hbs1 i).2⟩)
                (fun i => ⟨by have := polyDeg_boolAx_le (R := F) i; omega, polySize_boolAx_le i⟩)
                (List.finRange n) pacc2 pacc1.length 0 0 (by simp [pacc2]) hp2_0
                (by simp [polyDeg]) (by simp [polySize])
              let pacc3 := pcLinesAux pAx pacc2 errRes.1
              let combStep : PCStep F n := .lincomb 1 pAcc.length (-1) errRes.2
              have hax_val3 : pacc3.getD pAcc.length 0 = clausePoly F c := by
                obtain ⟨tl, htl, _, _⟩ := pcLinesAux_drop_eq pAx pacc2 errRes.1
                change (pcLinesAux pAx pacc2 errRes.1).getD pAcc.length 0 = _
                rw [htl, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [pacc2, pacc1]),
                  ← List.getD_eq_getElem?_getD]; simp [pacc2, pacc1]
              have hcomb_val : pcEvalStep pAx pacc3 combStep = φmv q_new := by
                have herr3 : pacc3.getD errRes.2 0 = ∑ i : Fin n, bs i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
                  have h := herr.2.1; rw [zero_add] at h; rw [Fin.sum_univ_def]; exact h
                dsimp only [combStep, pcEvalStep]
                rw [hax_val3, herr3, one_smul, neg_smul, one_smul, hq_ax, ← hbs2]; ring
              let full := [sAx, .lincomb 0 0 0 0] ++ errRes.1 ++ [combStep]
              have hpref2 : pcLinesAux pAx pAcc [sAx, .lincomb 0 0 0 0] = pacc2 := by
                rw [← List.singleton_append, pcLinesAux_append, hp1_eq]; simp [pcLinesAux, pcEvalStep, pacc2]
              refine ⟨full, pacc3.length, ?_, ?_, ?_, ?_⟩
              · rw [show full = [sAx, .lincomb 0 0 0 0] ++ errRes.1 ++ [combStep] from rfl,
                  pcLinesAux_append, pcLinesAux_append, hpref2]
                change pacc3.length < (pacc3 ++ _).length; simp
              · rw [show full = [sAx, .lincomb 0 0 0 0] ++ errRes.1 ++ [combStep] from rfl,
                  pcLinesAux_append, pcLinesAux_append, hpref2]
                change (pacc3 ++ [pcEvalStep pAx pacc3 combStep]).getD pacc3.length 0 = _
                rw [hcomb_val, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
              · intro r hr; obtain ⟨tl2, htl2, _, hdrop2⟩ := pcLinesAux_drop_eq pAx pacc2 errRes.1
                have hdrop : (pcLinesAux pAx pAcc full).drop pAcc.length =
                    [clausePoly F c, 0] ++ tl2 ++ [φmv q_new] := by
                  rw [show full = [sAx, .lincomb 0 0 0 0] ++ errRes.1 ++ [combStep] from rfl,
                    pcLinesAux_append, pcLinesAux_append, hpref2]
                  change (pacc3 ++ [pcEvalStep pAx pacc3 combStep]).drop pAcc.length = _
                  rw [hcomb_val, show pacc3 = pAcc ++ ([clausePoly F c, 0] ++ tl2) by
                    change pcLinesAux pAx pacc2 errRes.1 = _; rw [htl2]; simp [pacc2, pacc1, List.append_assoc],
                    List.append_assoc, List.drop_left' rfl]
                rw [hdrop, List.mem_append, List.mem_append, List.mem_cons,
                  List.mem_singleton, List.mem_singleton] at hr
                rcases hr with ((rfl | rfl) | hr2) | rfl
                · exact ⟨hcl_deg, hcl_sz⟩
                · exact ⟨by simp [polyDeg], by simp [polySize]⟩
                · obtain ⟨hd, hs⟩ := herr.2.2.2 r (hdrop2 ▸ hr2)
                  refine ⟨by omega, le_trans hs ?_⟩
                  simp only [List.length_finRange, Nat.zero_add, max_eq_right (Nat.one_le_two_pow :
                    1 ≤ 2 ^ (3 * cnfMaxLen cnf)), show max 1 (2 : Nat) = 2 by decide]
                  dsimp only [Msz]
                  calc n * 2 ^ (3 * cnfMaxLen cnf) * 2 ≤ 2 * (n + 1) * 2 ^ (3 * cnfMaxLen cnf) := by
                        have := Nat.mul_le_mul_right (2 ^ (3 * cnfMaxLen cnf)) (show n ≤ n + 1 by omega); nlinarith
                    _ = 2 * (n + 1) * 1 * 2 ^ (3 * cnfMaxLen cnf) := by ring
                    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_pos _)) hpow_3m
                · exact ⟨by have := hφ_deg q_new; omega, hφq_msz⟩
              · simp only [full, List.length_append, List.length_cons, List.length_nil]
                have herr_l : errRes.1.length ≤ n * (2 ^ (3 * cnfMaxLen cnf) * (cnfMaxLen cnf + 2) + 3) := by
                  simpa only [List.length_finRange] using herr.2.2.1
                have h1 : 2 ^ (3 * cnfMaxLen cnf) * (cnfMaxLen cnf + 2) + 3 ≤
                    (D + 3) * 2 ^ (3 * cnfMaxLen cnf) + 3 :=
                  Nat.add_le_add_right (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)) 3
                have hpow8 : 4 * 2 ^ (3 * cnfMaxLen cnf) ≤ 2 ^ (π.deg + 3 * cnfMaxLen cnf + 3) := by
                  rw [show π.deg + 3 * cnfMaxLen cnf + 3 = (π.deg + 3) + 3 * cnfMaxLen cnf by omega, Nat.pow_add]
                  exact Nat.mul_le_mul_right _ (le_trans (by decide : 4 ≤ 2 ^ 2)
                    (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ π.deg + 3)))
                have h3a : 3 ≤ (D + 3) * 2 ^ (3 * cnfMaxLen cnf) :=
                  le_trans (by omega : 3 ≤ D + 3) (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
                have h3b : 3 ≤ (n + 1) * (D + 3) * 2 ^ (3 * cnfMaxLen cnf) := by
                  rw [Nat.mul_assoc]; exact le_trans h3a (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
                have hmul3 : n * (2 ^ (3 * cnfMaxLen cnf) * (cnfMaxLen cnf + 2) + 3) + 3 ≤ Lbd := by
                  have ha : n * (2 ^ (3 * cnfMaxLen cnf) * (cnfMaxLen cnf + 2) + 3) + 3 ≤
                      (n + 1) * ((D + 3) * 2 ^ (3 * cnfMaxLen cnf) + 3) + 3 :=
                    Nat.add_le_add_right (Nat.mul_le_mul (by omega) h1) 3
                  have hb : (n + 1) * ((D + 3) * 2 ^ (3 * cnfMaxLen cnf) + 3) + 3 ≤
                      (n + 1) * (D + 3) * (3 * 2 ^ (3 * cnfMaxLen cnf)) := by
                    nlinarith [Nat.mul_le_mul_left (n + 1) h3a, h3b]
                  have hc : (n + 1) * (D + 3) * (3 * 2 ^ (3 * cnfMaxLen cnf)) ≤
                      (n + 1) * (D + 3) * 2 ^ (π.deg + 3 * cnfMaxLen cnf + 3) :=
                    Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4)) hpow8)
                  have hd : (n + 1) * (D + 3) * 2 ^ (π.deg + 3 * cnfMaxLen cnf + 3) ≤ Lbd := by
                    dsimp only [Lbd]
                    have := Nat.mul_le_mul_right (2 ^ (π.deg + 3 * cnfMaxLen cnf + 3))
                      (Nat.mul_le_mul_left ((n + 1) * (D + 3)) (by omega : 1 ≤ π.size + 1))
                    simpa only [mul_one] using this
                  exact le_trans ha (le_trans hb (le_trans hc hd))
                omega
            · have hbs0 : ∀ i, bs i = 0 := fun i => (hbs1 i).1.resolve_right fun h => by omega
              have hcb_eq : clausePoly F c = φmv q_new := by
                have hsum0 : ∑ i : Fin n, bs i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) = 0 :=
                  Finset.sum_eq_zero fun i _ => by simp [hbs0 i]
                rw [hsum0, sub_eq_zero] at hbs2; rw [hq_ax, hbs2]
              refine ⟨[sAx], pAcc.length, by rw [hp1_eq]; simp [pacc1], by rw [hp1_eq, ← hcb_eq]; simp [pacc1],
                fun r hr => by rw [hp1_eq] at hr; simp only [pacc1, List.drop_left' rfl, List.mem_singleton] at hr
                               subst hr; exact ⟨hcl_deg, hcl_sz⟩, by simp [hLbd1]⟩
          · exfalso; apply hqz; dsimp only [q_new]; rw [hs_eq]; dsimp only [fourierMLPcEvalStep, fAx]
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_lt hj),
              Option.map_none, Option.getD_none]
      | lincomb α idx₁ β idx₂ =>
          let α' := if idx₁ < sAcc.length then α else 0; let j₁ := if idx₁ < sAcc.length then imap.getD idx₁ 0 else 0
          let β' := if idx₂ < sAcc.length then β else 0; let j₂ := if idx₂ < sAcc.length then imap.getD idx₂ 0 else 0
          have hval : ∀ idx (c : F), (if idx < sAcc.length then c else 0) •
              pAcc.getD (if idx < sAcc.length then imap.getD idx 0 else 0) 0 =
                c • φmv (sAcc.getD idx 0) := fun idx c => by
            by_cases hi : idx < sAcc.length
            · simp only [hi, ↓reduceIte, (hinv idx hi).2]
            · simp only [hi, ↓reduceIte, zero_smul]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                Option.getD_none, show φmv 0 = 0 by simp [φmv], smul_zero]
          have hev : pcEvalStep pAx pAcc (.lincomb α' j₁ β' j₂) = φmv q_new := by
            simp only [pcEvalStep, α', j₁, β', j₂, hval, q_new, hs_eq,
              fourierMLPcEvalStep, φmv, map_add, _root_.map_smul]
          refine ⟨[.lincomb α' j₁ β' j₂], pAcc.length, by simp [pcLinesAux], by simp [pcLinesAux, hev],
            fun r hr => by simp only [pcLinesAux, hev, List.drop_left' rfl, List.mem_singleton] at hr
                           subst hr; exact ⟨by have := hφ_deg q_new; omega, hφq_msz⟩, by simp [hLbd1]⟩
      | mulVar idx v =>
          by_cases hi : idx < sAcc.length
          · let q := sAcc.getD idx 0
            have hq_in : q ∈ simLinesAux (fourierMLPcEvalStep fAx) sAcc (s :: ss) := by
              rw [← simLinesAux_fourier]; refine fourierMLPcLinesAux_prefix_mem fAx (s :: ss) sAcc q ?_
              dsimp only [q]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
              exact List.getElem_mem hi
            have hqd := (hfbd q hq_in).1; have hqms := (hfbd q hq_in).2
            let j := imap.getD idx 0; have hj_lt := (hinv idx hi).1; have hj_val := (hinv idx hi).2
            have hφq_msz' : polySize (φmv q) ≤ π.size * 2 ^ π.deg :=
              le_trans (hφ_sz q) (Nat.mul_le_mul hqms (Nat.pow_le_pow_right (by decide) hqd))
            have hmulX_deg : polyDeg (MvPolynomial.X v * φmv q) ≤ D := by
              have hx := PNP.AlgebraicProofCore.polyDeg_X_le (R := F) v; have hφ := hφ_deg q
              exact le_trans (polyDeg_mul_le' _ _) (by dsimp only [D]; omega)
            have hsub_id : (1 - (2 : F) • MvPolynomial.X v) * φmv q =
                φmv q + (-2 : F) • (MvPolynomial.X v * φmv q) := by
              rw [sub_mul, one_mul, Algebra.smul_mul_assoc, neg_smul, sub_eq_add_neg]
            have hcomb1_deg : polyDeg ((1 - (2 : F) • MvPolynomial.X v) * φmv q) ≤ D := by
              rw [hsub_id]; exact le_trans (polyDeg_add_le' _ _)
                (max_le (by have := hφ_deg q; omega) (le_trans (polyDeg_smul_le' _ _) hmulX_deg))
            have hφq_msz_M : π.size * 2 ^ π.deg ≤ Msz := by
              dsimp only [Msz]
              calc π.size * 2 ^ π.deg ≤ 1 * ((π.size + 1) * 2 ^ (π.deg + 3 * cnfMaxLen cnf)) := by
                    simpa using Nat.mul_le_mul (by simp) hpow_d_deg
                _ ≤ (2 * (n + 1)) * ((π.size + 1) * 2 ^ (π.deg + 3 * cnfMaxLen cnf)) :=
                    Nat.mul_le_mul_right _ (by omega)
                _ = _ := by ring
            have hcomb1_sz : polySize ((1 - (2 : F) • MvPolynomial.X v) * φmv q) ≤ Msz := by
              rw [hsub_id]
              have h1 : polySize (φmv q + (-2 : F) • (MvPolynomial.X v * φmv q)) ≤ 2 * (π.size * 2 ^ π.deg) :=
                (polySize_add_le _ _).trans (by
                  have ht : polySize ((-2 : F) • (MvPolynomial.X v * φmv q)) ≤ polySize (φmv q) :=
                    (polySize_smul_le (-2 : F) _).trans (polySize_mul_X_le v _)
                  omega)
              dsimp only [Msz]; calc _ ≤ 2 * (π.size * 2 ^ π.deg) := h1
                _ ≤ 2 * ((n + 1) * ((π.size + 1) * 2 ^ (π.deg + 3 * cnfMaxLen cnf))) :=
                    Nat.mul_le_mul_left 2 (le_trans (Nat.mul_le_mul (Nat.le_succ _) hpow_d_deg)
                      (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)))
                _ = _ := by ring
            have hid_mv := congrArg (fourierToBoolHom F n) (fourierMLToMv_mul_var_sub v q)
            rw [map_sub, map_mul (f := fourierToBoolHom F n), map_mul (f := fourierToBoolHom F n),
              fourierToBoolHom_X, fourierToBoolHom_fourierAx] at hid_mv
            let dq := φmv (derivVarML v q); let pacc1 := pAcc ++ [MvPolynomial.X v * φmv q]
            let pacc2 := pacc1 ++ [(1 - (2 : F) • MvPolynomial.X v) * φmv q]
            have hs1_eq : pcLinesAux pAx pAcc [PCStep.mulVar j v, PCStep.lincomb 1 j (-2) pAcc.length] = pacc2 := by
              have hp1 : pcLinesAux pAx pAcc [PCStep.mulVar j v] = pacc1 := by
                simp only [pcLinesAux, pcEvalStep, pacc1]; rw [hj_val]
              rw [← List.singleton_append, pcLinesAux_append, hp1]; simp only [pcLinesAux, pcEvalStep, pacc1, pacc2]
              have hg1 : pacc1.getD j 0 = φmv q := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj_lt, ← List.getD_eq_getElem?_getD, hj_val]
              rw [hg1, show pacc1.getD pAcc.length 0 = MvPolynomial.X v * φmv q by simp [pacc1], one_smul]
              congr 2; exact hsub_id.symm
            by_cases hdz : derivVarML v q = 0
            · have hφq_eq : (1 - (2 : F) • MvPolynomial.X v) * φmv q = φmv q_new := by
                change (1 - (2 : F) • MvPolynomial.X v) * φmv q - φmv (var v * q) = _ at hid_mv
                have hL0 : fourierToBoolHom F n (L (derivVarML v q)) = 0 := by simp [hdz]
                rw [hL0, zero_mul, sub_eq_zero] at hid_mv; simpa [q_new, hs_eq, fourierMLPcEvalStep, q] using hid_mv
              refine ⟨[.mulVar j v, .lincomb 1 j (-2) pAcc.length], pAcc.length + 1,
                by rw [hs1_eq]; simp [pacc2, pacc1], by rw [hs1_eq, ← hφq_eq]; simp [pacc2, pacc1], ?_, ?_⟩
              · intro r hr; rw [hs1_eq] at hr
                rw [show pacc2.drop pAcc.length =
                    [MvPolynomial.X v * φmv q, (1 - (2 : F) • MvPolynomial.X v) * φmv q] by
                  simp [pacc2, pacc1, List.append_assoc], List.mem_cons, List.mem_singleton] at hr
                rcases hr with rfl | rfl
                · exact ⟨hmulX_deg, (polySize_mul_X_le v _).trans (hφq_msz'.trans hφq_msz_M)⟩
                · exact ⟨hcomb1_deg, hcomb1_sz⟩
              · simp only [List.length_cons, List.length_nil]; dsimp only [Lbd]
                exact le_trans (le_trans (by decide : 2 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega)))
                  (Nat.le_mul_of_pos_left _
                    (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)))
            · have hqdeg1 := deg_derivVarML_add_one_le v q hdz; have hqdeg_pos : 1 ≤ π.deg := by omega
              have hD2 : 2 ≤ D := by omega
              have hdq_deg : polyDeg ((-4 : F) • dq) ≤ π.deg - 1 := by
                have := (polyDeg_smul_le' (-4 : F) dq).trans (hφ_deg (derivVarML v q)); omega
              have hdq_sz : polySize ((-4 : F) • dq) ≤ π.size * 2 ^ π.deg :=
                (polySize_smul_le _ _).trans ((hφ_sz (derivVarML v q)).trans
                  (Nat.mul_le_mul ((msize_derivVarML_le v q).trans hqms) (Nat.pow_le_pow_right (by decide) (by omega))))
              let pacc3 := pacc2 ++ [MvPolynomial.X v ^ 2 - MvPolynomial.X v]
              have hs3_eq : pcLinesAux pAx pAcc
                  [PCStep.mulVar j v, PCStep.lincomb 1 j (-2) pAcc.length, PCStep.boolStep v] = pacc3 := by
                rw [show ([PCStep.mulVar j v, PCStep.lincomb 1 j (-2) pAcc.length,
                    PCStep.boolStep v] : List (PCStep F n)) =
                    [PCStep.mulVar j v, PCStep.lincomb 1 j (-2) pAcc.length] ++ [PCStep.boolStep v] from rfl,
                  pcLinesAux_append, hs1_eq]; rfl
              let m := pcEmitPolyMul ((-4 : F) • dq) (pAcc.length + 2) pacc3.length
              have hp3_len : pacc3.length = pAcc.length + 3 := by simp [pacc3, pacc2, pacc1]
              have hm := pcEmitPolyMul_spec pAx ((-4 : F) • dq) pacc3 (pAcc.length + 2) (by rw [hp3_len]; omega)
              let pacc4 := pcLinesAux pAx pacc3 m.1
              have hp3_get2 : pacc3.getD (pAcc.length + 2) 0 = MvPolynomial.X v ^ 2 - MvPolynomial.X v := by
                simp [pacc3, pacc2, pacc1, List.append_assoc]
              have hp4_comb : pacc4.getD (pAcc.length + 1) 0 = (1 - (2 : F) • MvPolynomial.X v) * φmv q := by
                obtain ⟨tl, htl, _, _⟩ := pcLinesAux_drop_eq pAx pacc3 m.1
                change (pcLinesAux pAx pacc3 m.1).getD (pAcc.length + 1) 0 = _
                rw [htl, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hp3_len]; omega),
                  ← List.getD_eq_getElem?_getD]; simp [pacc3, pacc2, pacc1, List.append_assoc]
              let finStep : PCStep F n := .lincomb 1 (pAcc.length + 1) 1 m.2
              have hfin_val : pcEvalStep pAx pacc4 finStep = φmv q_new := by
                have hp4_m2 : pacc4.getD m.2 0 = ((-4 : F) • dq) * (MvPolynomial.X v ^ 2 - MvPolynomial.X v) := by
                  have := hm.2.1; rw [hp3_get2] at this; exact this
                dsimp only [finStep, pcEvalStep]; rw [hp4_comb, hp4_m2, one_smul, one_smul]
                change (1 - (2 : F) • MvPolynomial.X v) * φmv q - φmv (var v * q) =
                    dq * ((4 : F) • (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) at hid_mv
                have halg : ((-4 : F) • dq) * (MvPolynomial.X v ^ 2 - MvPolynomial.X v) =
                    -(dq * ((4 : F) • (MvPolynomial.X v ^ 2 - MvPolynomial.X v))) := by
                  rw [smul_mul_assoc, Algebra.mul_smul_comm, neg_smul]
                rw [halg, ← hid_mv, show q_new = var v * q by dsimp only [q_new, fourierMLPcEvalStep]; rw [hs_eq]]; ring
              let full := [.mulVar j v, .lincomb 1 j (-2) pAcc.length, .boolStep v] ++ m.1 ++ [finStep]
              refine ⟨full, pacc4.length, ?_, ?_, ?_, ?_⟩
              · rw [show full = _ ++ [finStep] from rfl, pcLinesAux_append, pcLinesAux_append, hs3_eq]
                simp [pcLinesAux]; exact le_rfl
              · rw [show full = _ ++ [finStep] from rfl, pcLinesAux_append, pcLinesAux_append, hs3_eq]
                change (pacc4 ++ [pcEvalStep pAx pacc4 finStep]).getD pacc4.length 0 = _
                rw [hfin_val, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
              · intro r hr; obtain ⟨tl, htl, _, hdrop_m⟩ := pcLinesAux_drop_eq pAx pacc3 m.1
                have hdrop : (pcLinesAux pAx pAcc full).drop pAcc.length =
                    [MvPolynomial.X v * φmv q, (1 - (2 : F) • MvPolynomial.X v) * φmv q,
                      MvPolynomial.X v ^ 2 - MvPolynomial.X v] ++ tl ++ [φmv q_new] := by
                  rw [show full = _ ++ [finStep] from rfl, pcLinesAux_append, pcLinesAux_append, hs3_eq]
                  change (pacc4 ++ [pcEvalStep pAx pacc4 finStep]).drop pAcc.length = _
                  rw [hfin_val, show pacc4 = pAcc ++ ([MvPolynomial.X v * φmv q,
                      (1 - (2 : F) • MvPolynomial.X v) * φmv q, MvPolynomial.X v ^ 2 - MvPolynomial.X v] ++ tl) by
                    change pcLinesAux pAx pacc3 m.1 = _; rw [htl]; simp [pacc3, pacc2, pacc1, List.append_assoc],
                    List.append_assoc, List.drop_left' rfl]
                rw [hdrop, List.mem_append, List.mem_append, List.mem_cons, List.mem_cons,
                  List.mem_singleton, List.mem_singleton] at hr
                rcases hr with ((rfl | rfl | rfl) | hrm) | rfl
                · exact ⟨hmulX_deg, (polySize_mul_X_le v _).trans (hφq_msz'.trans hφq_msz_M)⟩
                · exact ⟨hcomb1_deg, hcomb1_sz⟩
                · refine ⟨(polyDeg_boolAx_le v).trans hD2, (polySize_boolAx_le v).trans ?_⟩
                  dsimp only [Msz]; have h1' : 1 ≤ (n + 1) * (π.size + 1) * 2 ^ (π.deg + 3 * cnfMaxLen cnf) :=
                    Nat.mul_pos (Nat.mul_pos (by simp) (by simp)) Nat.one_le_two_pow
                  calc 2 = 2 * 1 := by ring
                    _ ≤ _ := Nat.mul_le_mul_left 2 h1'
                    _ = _ := by ring
                · obtain ⟨hd, hs⟩ := hm.2.2.2 r (hdrop_m ▸ hrm); rw [hp3_get2] at hd hs
                  refine ⟨hd.trans ((Nat.add_le_add hdq_deg (polyDeg_boolAx_le (R := F) v)).trans (by omega)),
                    hs.trans ?_⟩
                  have hmx : max 1 (polySize ((-4 : F) • dq)) ≤ (π.size + 1) * 2 ^ π.deg :=
                    max_le (Nat.mul_pos (by simp) Nat.one_le_two_pow) (hdq_sz.trans (Nat.mul_le_mul_right _ (by simp)))
                  have hmul1 := Nat.mul_le_mul hmx (polySize_boolAx_le (R := F) v)
                  dsimp only [Msz]; calc max 1 _ * polySize _ ≤ (π.size + 1) * 2 ^ π.deg * 2 := hmul1
                    _ = 2 * 1 * ((π.size + 1) * 2 ^ π.deg) := by ring
                    _ ≤ 2 * (n + 1) * ((π.size + 1) * 2 ^ (π.deg + 3 * cnfMaxLen cnf)) :=
                        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by simp)) (Nat.mul_le_mul_left _ hpow_d_deg)
                    _ = _ := by ring
                · exact ⟨by have := hφ_deg q_new; omega, hφq_msz⟩
              · have hlen_full : full.length = m.1.length + 4 := by
                  dsimp only [full]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
                rw [hlen_full]
                have h1 : polySize ((-4 : F) • dq) * (polyDeg ((-4 : F) • dq) + 2) + 1 ≤
                    (π.size * 2 ^ π.deg) * (D + 1) + 1 :=
                  Nat.add_le_add_right (Nat.mul_le_mul hdq_sz (by omega)) 1
                have hpow3 : 8 * 2 ^ π.deg ≤ 2 ^ (π.deg + 3 * cnfMaxLen cnf + 3) := by
                  rw [show π.deg + 3 * cnfMaxLen cnf + 3 = 3 + (π.deg + 3 * cnfMaxLen cnf) by omega, Nat.pow_add]
                  exact Nat.mul_le_mul_left 8 hpow_d_deg
                have h5 : 5 ≤ (D + 3) * (π.size + 1) * 2 ^ π.deg :=
                  (le_trans (by omega : 5 ≤ D + 3) (Nat.le_mul_of_pos_right _ (by simp))).trans
                    (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
                dsimp only [Lbd]
                have hmL : m.1.length ≤ polySize ((-4 : F) • dq) * (polyDeg ((-4 : F) • dq) + 2) + 1 := hm.2.2.1
                calc m.1.length + 4 ≤ π.size * 2 ^ π.deg * (D + 1) + 5 := by omega
                  _ ≤ (π.size + 1) * 2 ^ π.deg * (D + 3) + (D + 3) * (π.size + 1) * 2 ^ π.deg := by gcongr <;> omega
                  _ = 2 * ((D + 3) * (π.size + 1) * 2 ^ π.deg) := by ring
                  _ ≤ (n + 1) * (D + 3) * (π.size + 1) * (8 * 2 ^ π.deg) := by
                      calc 2 * ((D + 3) * (π.size + 1) * 2 ^ π.deg)
                          ≤ ((n + 1) * 8) * ((D + 3) * (π.size + 1) * 2 ^ π.deg) :=
                            Nat.mul_le_mul_right _ (by omega)
                        _ = _ := by ring
                  _ ≤ _ := Nat.mul_le_mul_left _ hpow3
          · exfalso; apply hqz; dsimp only [q_new]; rw [hs_eq]; dsimp only [fourierMLPcEvalStep]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none, mul_zero]
  have hfbd : ∀ q ∈ simLinesAux (fourierMLPcEvalStep fAx) [] π.steps, q.deg ≤ π.deg ∧ q.msize ≤ π.size := fun q hq => by
    rw [← simLinesAux_fourier] at hq
    exact ⟨(foldl_max_le_iff_sokolov _ FourierMLPoly.deg π.deg).mp le_rfl q hq,
      le_trans (List.le_sum_of_mem (List.mem_map_of_mem hq)) (Nat.le_succ _)⟩
  obtain ⟨⟨steps', outMap⟩, _, houtI, houtD, houtS⟩ :=
    simStepCompile (fourierMLPcEvalStep fAx) 0 pAx φmv msize (fun ls => ∀ q ∈ ls, q.deg ≤ π.deg ∧ q.msize ≤ π.size) D K
      (hinv_bd (simLinesAux (fourierMLPcEvalStep fAx) [] π.steps) hfbd)
      π.steps [] [] [] rfl (fun _ h => by simp at h) hfbd (fun _ h => by cases h)
  have hne : fourierMLPcLines fAx π.steps ≠ [] := fun h0 => by have hl := π.last_one; rw [h0] at hl; simp at hl
  have hlast_idx : (fourierMLPcLines fAx π.steps).length - 1 < (fourierMLPcLines fAx π.steps).length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
  have hlast_one : (fourierMLPcLines fAx π.steps).getD ((fourierMLPcLines fAx π.steps).length - 1) 0 = 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_idx, Option.getD_some]
    exact list_getLast?_getElem' _ hne 1 π.last_one
  let jOne := outMap.getD ((fourierMLPcLines fAx π.steps).length - 1) 0
  have hsim_eq : simLinesAux (fourierMLPcEvalStep fAx) [] π.steps = fourierMLPcLines fAx π.steps :=
    (simLinesAux_fourier fAx π.steps []).symm
  have hfin_val : (pcLines pAx steps').getD jOne 0 = 1 := by
    rw [hsim_eq] at houtI; have h2' := (houtI ((fourierMLPcLines fAx π.steps).length - 1) hlast_idx).2
    change (pcLines pAx steps').getD jOne 0 = φmv ((fourierMLPcLines fAx π.steps).getD _ 0) at h2'
    have hL1 : fourierMLToMv F n (1 : FourierMLPoly F n) = 1 := by
      dsimp only [fourierMLToMv, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single ∅]
      · simp [one_coeff]
      · intro S _ hne; simp [one_coeff, hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rw [hlast_one, show φmv 1 = 1 by dsimp only [φmv, L]; rw [hL1, map_one]] at h2'; exact h2'
  let finalSteps := steps' ++ [.lincomb 1 jOne 0 0]
  have hfl : pcLines pAx finalSteps = pcLines pAx steps' ++ [1] := by
    dsimp only [pcLines, finalSteps]; rw [pcLinesAux_append, pcLinesAux]
    dsimp only [pcEvalStep]; rw [one_smul, zero_smul, add_zero]
    exact congrArg (pcLinesAux pAx [] steps' ++ [·]) hfin_val
  refine ⟨⟨finalSteps, by rw [hfl, List.getLast?_concat]⟩, ?_, ?_⟩
  · dsimp only [PCProof.deg]; rw [foldl_max_le_iff_sokolov, hfl]; intro r hr
    rcases List.mem_append.mp hr with ha | hs; exact houtD r ha; rw [List.mem_singleton.mp hs]; simp [polyDeg]
  · dsimp only [PCProof.size]; rw [hfl, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    simp only [show polySize (1 : MvPolynomial (Fin n) F) = 1 by simp [polySize]]
    simp only [List.drop_zero, List.length_nil] at houtS; rw [hsim_eq] at houtS
    change ((pcLines pAx steps').map polySize).sum ≤ K * ((fourierMLPcLines fAx π.steps).map msize).sum at houtS
    have hK1 : 1 ≤ K := Nat.mul_pos hLbd1
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by simp)) (by simp)) Nat.one_le_two_pow)
    have hS : ((pcLines pAx steps').map polySize).sum + 1 + 1 ≤
        K * (((fourierMLPcLines fAx π.steps).map msize).sum + 1) + 1 := by
      rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_le_add_right (Nat.add_le_add houtS hK1) 1
    have hK_le : K ≤ (n + 1) ^ 2 * (π.deg + cnfMaxLen cnf + 4) * (π.size + 2) ^ 2 *
        2 ^ (2 * π.deg + 6 * cnfMaxLen cnf + 6) := by
      dsimp only [K, Lbd, Msz]
      have hpow : 2 ^ (π.deg + 3 * cnfMaxLen cnf + 3) * 2 ^ (π.deg + 3 * cnfMaxLen cnf) * 2 =
          2 ^ (2 * π.deg + 6 * cnfMaxLen cnf + 4) := by rw [← Nat.pow_add, ← Nat.pow_succ]; congr 1; omega
      calc (n + 1) * (D + 3) * (π.size + 1) * 2 ^ (π.deg + 3 * cnfMaxLen cnf + 3) *
            (2 * (n + 1) * (π.size + 1) * 2 ^ (π.deg + 3 * cnfMaxLen cnf))
          = (n + 1) ^ 2 * (D + 3) * (π.size + 1) ^ 2 *
              (2 ^ (π.deg + 3 * cnfMaxLen cnf + 3) * 2 ^ (π.deg + 3 * cnfMaxLen cnf) * 2) := by ring
        _ ≤ _ := by rw [hpow]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by dsimp only [D]; omega))
            (Nat.pow_le_pow_left (by simp) 2)) (Nat.pow_le_pow_right (by decide) (by omega))
    have hfin := Nat.mul_le_mul hK_le (show π.size ≤ π.size + 2 by simp)
    have hps_eq : ((n + 1) ^ 2 * (π.deg + cnfMaxLen cnf + 4) * (π.size + 2) ^ 2 *
        2 ^ (2 * π.deg + 6 * cnfMaxLen cnf + 6)) * (π.size + 2) =
        (n + 1) ^ 2 * (π.deg + cnfMaxLen cnf + 4) * (π.size + 2) ^ 3 *
          2 ^ (2 * π.deg + 6 * cnfMaxLen cnf + 6) := by ring
    rw [hps_eq] at hfin; change ((pcLines pAx steps').map polySize).sum + 1 + 1 ≤ K * π.size + 1 at hS; omega


/-- **Bidirectional `{0, 1} ↔ {±1}` `PCR` Basis-Switch Equivalence (Sokolov Lemma 3.7):**
Over any field `F` with `(2 : F) ≠ 0`:
1. every `PCRProof F cnf` compiles to `FourierPCRMLProof F (cnf.map (mlClause F))` of degree
   `≤ π.deg` and size `≤ 3 * π.size * 2 ^ π.deg`;
2. conversely, every `FourierPCRMLProof F (cnf.map (mlClause F))` compiles back to
   `PCProof F (cnf.map (clausePoly F))` of degree `≤ max π.deg (cnfMaxLen cnf) + 1` and size
   `O(n² (π.deg + cnfMaxLen cnf) (π.size + 2)³ 2 ^ (2 * π.deg + 6 * cnfMaxLen cnf))`,
   and thence to `PCRProof F cnf` of size `O(n¹⁴ (π.deg + cnfMaxLen cnf)⁷ (π.size + 2)²¹ 2 ^ (14 * π.deg))`. -/
theorem fourierPCRML_equiv_pc_deg_and_size {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {n : Nat} (cnf : CNF n) :
    (∀ π : PCRProof F cnf, ∃ π' : FourierPCRMLProof F (cnf.map (mlClause F)),
      π'.deg ≤ π.deg ∧ π'.size ≤ 3 * π.size * 2 ^ π.deg) ∧
    (∀ π : FourierPCRMLProof F (cnf.map (mlClause F)),
      ∃ π' : PCProof F (cnf.map (clausePoly F)),
        π'.deg ≤ max π.deg (cnfMaxLen cnf) + 1 ∧
        π'.size ≤ (n + 1) ^ 2 * (π.deg + cnfMaxLen cnf + 4) * (π.size + 2) ^ 3 *
          2 ^ (2 * π.deg + 6 * cnfMaxLen cnf + 6) + 1) :=
  ⟨fun π => pcr_to_fourierPCRML_switch h2 π, fun π => fourierPCRML_to_pc_switch h2 π⟩

/-- Degree lower-bound transfer: if every `PCProof F (cnf.map (clausePoly F))` requires
degree `≥ W` (strictly exceeding `cnfMaxLen cnf`), then every `{±1}` quotient proof
`FourierPCRMLProof F (cnf.map (mlClause F))` over any field `(2 : F) ≠ 0` requires degree
at least `W - 1`. -/
theorem fourierPCRML_deg_lb_of_pc_deg_lb {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {n W : Nat} {cnf : CNF n} (hW : cnfMaxLen cnf + 1 < W)
    (hPC : ∀ π : PCProof F (cnf.map (clausePoly F)), W ≤ π.deg)
    (π : FourierPCRMLProof F (cnf.map (mlClause F))) :
    W - 1 ≤ π.deg := by
  obtain ⟨π', hdeg, _⟩ := fourierPCRML_to_pc_switch h2 π
  have h1 := hPC π'
  omega

/-- Sublinear-degree exponential size lower-bound transfer for `{±1}` `PCR`: there exist
universal polynomial-simulation constants `c k : Nat` (depending only on `F`) such that
whenever every `PCRProof F cnf` requires monomial size `≥ 2 ^ E` and `(2 : F) ≠ 0`, every
`π : FourierPCRMLProof F (cnf.map (mlClause F))` satisfies
`2 ^ E ≤ c * (((n + 1) ^ 2 * (π.deg + cnfMaxLen cnf + 4) * (π.size + 2) ^ 3 *
  2 ^ (2 * π.deg + 6 * cnfMaxLen cnf + 6) + 1) + cnfSize cnf + n + 2) ^ k`. -/
theorem fourierPCRML_size_lb_of_pcr_size_lb (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    ∃ c k : Nat, ∀ {n E : Nat} {cnf : CNF n},
      (∀ π₀ : PCRProof F cnf, 2 ^ E ≤ π₀.size) →
      ∀ π : FourierPCRMLProof F (cnf.map (mlClause F)),
        2 ^ E ≤ c * (((n + 1) ^ 2 * (π.deg + cnfMaxLen cnf + 4) * (π.size + 2) ^ 3 *
          2 ^ (2 * π.deg + 6 * cnfMaxLen cnf + 6) + 1) + cnfSize cnf + n + 2) ^ k := by
  obtain ⟨c, k, hsim⟩ := pcr_p_simulates_pc F
  refine ⟨c, k, fun {n E cnf} hPCR π => ?_⟩
  obtain ⟨π_pc, _, hsz_pc⟩ := fourierPCRML_to_pc_switch h2 π
  obtain ⟨π_pcr, hsz_pcr⟩ := hsim π_pc
  have h1 := hPCR π_pcr
  have hpow : (((pcCNFSystem F).size π_pc + cnfSize cnf + n + 2) ^ k) ≤
      (((n + 1) ^ 2 * (π.deg + cnfMaxLen cnf + 4) * (π.size + 2) ^ 3 *
        2 ^ (2 * π.deg + 6 * cnfMaxLen cnf + 6) + 1) + cnfSize cnf + n + 2) ^ k := by
    apply Nat.pow_le_pow_left
    change π_pc.size + cnfSize cnf + n + 2 ≤ _
    omega
  exact le_trans h1 (le_trans hsz_pcr (Nat.mul_le_mul_left c hpow))

end ReversePCRBasisSwitch

/-! ## Section 2: Reverse `{±1} → {0, 1}` `SoS` Basis Switch (`Sokolov Lemma 3.7 / Remark 3.8`) -/

section ReverseSoSBasisSwitch

open FourierMLPoly

private theorem polyDeg_neg_sos {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : polyDeg (-p) = polyDeg p := by
  simp [polyDeg]

private theorem fourierMLToMv_mvToFourierML_of_multilinear {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) (hml : ∀ μ ∈ p.support, ∀ i : Fin n, μ i ≤ 1) :
    fourierMLToMv R n (mvToFourierML R n p) = p := by
  suffices h : ∀ T : Finset (Fin n →₀ Nat), (∀ μ ∈ T, ∀ i : Fin n, μ i ≤ 1) →
      fourierMLToMv R n (mvToFourierML R n (∑ μ ∈ T, MvPolynomial.monomial μ (p.coeff μ))) =
        ∑ μ ∈ T, MvPolynomial.monomial μ (p.coeff μ) by
    conv_rhs => rw [MvPolynomial.as_sum p]
    rw [← h p.support hml, ← MvPolynomial.as_sum p]
  intro T hT
  induction T using Finset.induction_on with
  | empty => simp
  | @insert μ rest hμ ih =>
      rw [Finset.sum_insert hμ, map_add, map_add, ih (fun ν hν => hT ν (Finset.mem_insert_of_mem hν))]
      congr 1
      have hm1 : MvPolynomial.monomial μ (p.coeff μ) =
          MvPolynomial.C (p.coeff μ) * ∏ i ∈ μ.support, MvPolynomial.X i := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod]; congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have h1 : μ i = 1 := Nat.le_antisymm (hT μ (Finset.mem_insert_self μ rest) i) hpos
        rw [h1, pow_one]
      rw [hm1, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, map_prod]
      simp only [mvToFourierML_X, ← mono_eq_prod_var, algebraMap_eq_C, C_mul_eq_smul, map_smul]
      rw [MvPolynomial.smul_eq_C_mul]
      congr 1
      dsimp only [fourierMLToMv, LinearMap.coe_mk, AddHom.coe_mk]
      simp [mono_coeff, ite_mul, one_mul, zero_mul]

private theorem fourierClausePoly_multilinear {F : Type} [Field F] {n : Nat} :
    ∀ c : Clause n, (c.map Lit.var).Nodup →
      (∀ μ ∈ (fourierClausePoly F c).support, ∀ i : Fin n, μ i ≤ 1) ∧
      (∀ μ ∈ (fourierClausePoly F c).support, ∀ i : Fin n, i ∉ c.map Lit.var → μ i = 0)
  | [], _ => ⟨fun μ hμ i => by
      have h0 : μ = 0 := by
        have : μ ∈ (1 : MvPolynomial (Fin n) F).support := by simpa [fourierClausePoly] using hμ
        simpa using MvPolynomial.support_one.subset this
      simp [h0], fun μ hμ i _ => by
      have h0 : μ = 0 := by
        have : μ ∈ (1 : MvPolynomial (Fin n) F).support := by simpa [fourierClausePoly] using hμ
        simpa using MvPolynomial.support_one.subset this
      simp [h0]⟩
  | l :: ls, hnd => by
      rw [List.map_cons, List.nodup_cons] at hnd
      have ih := fourierClausePoly_multilinear (F := F) ls hnd.2
      have hlit_supp : ∀ μ ∈ (PNP.PCXORSubstitutionCore.fourierLitPoly F l).support,
          μ = 0 ∨ μ = Finsupp.single l.var 1 := fun μ hμ => by
        dsimp only [PNP.PCXORSubstitutionCore.fourierLitPoly] at hμ
        rw [MvPolynomial.smul_eq_C_mul] at hμ
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ) with ⟨a, ha, b, hb, rfl⟩
        have ha0 : a = 0 := by
          by_contra hne
          have hne' : ¬ (0 : Fin n →₀ Nat) = a := Ne.symm hne
          simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, hne', ↓reduceIte] at ha
          exact ha rfl
        subst ha0; rw [zero_add]
        rcases Finset.mem_union.mp (MvPolynomial.support_add hb) with h1 | hX
        · exact Or.inl (Finset.mem_singleton.mp (MvPolynomial.support_one.subset h1))
        · rw [MvPolynomial.smul_eq_C_mul] at hX
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hX) with ⟨c, hc, d, hd, rfl⟩
          have hc0 : c = 0 := by
            by_contra hne
            have hne' : ¬ (0 : Fin n →₀ Nat) = c := Ne.symm hne
            simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, hne', ↓reduceIte] at hc
            exact hc rfl
          have hd0 : d = Finsupp.single l.var 1 :=
            Finset.mem_singleton.mp (MvPolynomial.support_X.subset hd)
          exact Or.inr (by simp [hc0, hd0])
      have hprod : fourierClausePoly F (l :: ls) =
          PNP.PCXORSubstitutionCore.fourierLitPoly F l * fourierClausePoly F ls := by
        simp [fourierClausePoly]
      rw [hprod]
      refine ⟨fun μ hμ i => ?_, fun μ hμ i hni => ?_⟩
      · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ) with ⟨a, ha, b, hb, rfl⟩
        have hb0 : a = 0 ∨ a = Finsupp.single l.var 1 := hlit_supp a ha
        have hbn : a l.var ≤ 1 ∧ (∀ j, j ≠ l.var → a j = 0) := by
          rcases hb0 with rfl | rfl
          · exact ⟨by simp, fun _ _ => rfl⟩
          · exact ⟨by simp, fun j hj => by simp [hj.symm]⟩
        have hbi := ih.1 b hb i
        have hbv : b l.var = 0 := ih.2 b hb l.var hnd.1
        by_cases hi : i = l.var
        · subst hi; simp [Finsupp.add_apply, hbv]; exact hbn.1
        · simp [Finsupp.add_apply, hbn.2 i hi]; exact hbi
      · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ) with ⟨a, ha, b, hb, rfl⟩
        have hb0 : a = 0 ∨ a = Finsupp.single l.var 1 := hlit_supp a ha
        have hbn : ∀ j, j ≠ l.var → a j = 0 := by
          rcases hb0 with rfl | rfl
          · exact fun _ _ => rfl
          · exact fun j hj => by simp [hj.symm]
        have hne : i ≠ l.var := fun h => hni (by simp [h])
        have hni' : i ∉ ls.map Lit.var := fun h => hni (by simp [h])
        simp [Finsupp.add_apply, hbn i hne, ih.2 b hb i hni']

private theorem fourierMLToMv_mlClause_nodup {F : Type} [Field F] {n : Nat}
    (c : Clause n) (hnd : (c.map Lit.var).Nodup) :
    fourierMLToMv F n (mlClause F c) = fourierClausePoly F c :=
  fourierMLToMv_mvToFourierML_of_multilinear _ (fourierClausePoly_multilinear c hnd).1

private theorem list_sum_bool_terms_polyDeg_sos {F : Type} [Field F] {n : Nat} (B : Nat)
    (ts : List (Fin n → MvPolynomial (Fin n) F))
    (hts : ∀ b ∈ ts, ∀ i, b i = 0 ∨ polyDeg (b i) + 2 ≤ B) :
    ∀ i : Fin n, (ts.map fun b => b i).sum = 0 ∨
      polyDeg ((ts.map fun b => b i).sum) + 2 ≤ B := by
  intro i
  induction ts with
  | nil => exact Or.inl rfl
  | cons b rest ih =>
      have ih1 := ih (fun x hx => hts x (List.mem_cons_of_mem _ hx))
      have hb := hts b List.mem_cons_self i
      simp only [List.map_cons, List.sum_cons] at ih1 ⊢
      rcases hb with h0 | hdb
      · rw [h0, zero_add]; exact ih1
      · rcases ih1 with r0 | hdr
        · right; rw [r0, add_zero]; exact hdb
        · right; have := polyDeg_add_le' (b i) ((rest.map fun x => x i).sum); omega

/-- Reverse `{±1} → {0, 1}` `SoS` basis switch (**Sokolov Lemma 3.7 / Remark 3.8**): translates
`FourierSoSProof ℝ axioms []` into `RealSoSRefutation` over `{0, 1}` variables `x_i = (1 - y_i)/2`
with degree `≤ π.deg` and `2 ^ π.deg * poly(n, π.size, axioms)` size. -/
theorem fourier_to_bool_sos_switch {n : Nat} {axioms : List (FourierMLPoly ℝ n)}
    (π : FourierSoSProof ℝ axioms []) :
    ∃ π' : RealSoSRefutation (axioms.map fun f => fourierToBoolHom ℝ n (fourierMLToMv ℝ n f)),
      π'.deg ≤ π.deg ∧
      realSoSSize π' ≤
        ((π.eqTerms.map fun t => t.2.msize * (axioms.getD t.1 0).msize).sum + π.qSize) *
          (n * 2 ^ π.deg) + π.size * 2 ^ π.deg + 1 := by
  let L := fourierMLToMv ℝ n
  let φmv : FourierMLPoly ℝ n → MvPolynomial (Fin n) ℝ := fun p => fourierToBoolHom ℝ n (L p)
  let eqs_bool := axioms.map φmv
  have hφ_deg : ∀ p, polyDeg (φmv p) ≤ p.deg := fun p =>
    le_trans (polyDeg_fourierToBoolHom_le ℝ _) (polyDeg_fourierMLToMv_le p)
  have hφ_size : ∀ p, polySize (φmv p) ≤ p.msize * 2 ^ p.deg := fun p => by
    refine le_trans (polySize_fourierToBoolHom_le _) ?_
    exact Nat.mul_le_mul (polySize_fourierMLToMv_le p)
      (Nat.pow_le_pow_right (by decide) (polyDeg_fourierMLToMv_le p))
  have heq_err : ∀ t : Nat × FourierMLPoly ℝ n,
      ∃ b : Fin n → MvPolynomial (Fin n) ℝ,
        (t ∈ π.eqTerms →
          (∀ i, (b i = 0 ∨ polyDeg (b i) + 2 ≤ π.deg) ∧
            polySize (b i) ≤ t.2.msize * (axioms.getD t.1 0).msize * 2 ^ π.deg) ∧
          φmv t.2 * φmv (axioms.getD t.1 0) - φmv (t.2 * axioms.getD t.1 0) =
            ∑ i : Fin n, b i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) := by
    intro t
    by_cases ht : t ∈ π.eqTerms
    · have hπd := ((π.deg_le_iff π.deg).mp le_rfl).1 t ht
      obtain ⟨bs, hbs, hbsid⟩ := fourierMLToMv_mul_sub t.2 (axioms.getD t.1 0)
      refine ⟨fun i => (4 : ℝ) • fourierToBoolHom ℝ n (bs i), fun _ => ⟨fun i => ?_, ?_⟩⟩
      · refine ⟨?_, ?_⟩
        · rcases (hbs i).1 with h0 | hbd
          · exact Or.inl (by simp [h0])
          · right; dsimp only
            have hd := le_trans (polyDeg_smul_le' (4 : ℝ) _) (polyDeg_fourierToBoolHom_le ℝ (bs i))
            omega
        · refine le_trans (polySize_smul_le _ _) (le_trans (polySize_fourierToBoolHom_le _) ?_)
          rcases (hbs i).1 with h0 | hbd
          · simp [h0, polySize]
          · exact Nat.mul_le_mul (hbs i).2 (Nat.pow_le_pow_right (by decide) (by omega))
      · have hid := congrArg (fourierToBoolHom ℝ n) hbsid
        rw [map_sub, map_mul, map_sum] at hid
        conv_rhs at hid => simp only [map_mul, fourierToBoolHom_fourierAx]
        change φmv t.2 * φmv (axioms.getD t.1 0) - φmv (t.2 * axioms.getD t.1 0) = _
        rw [hid]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        rw [Algebra.mul_smul_comm, smul_mul_assoc]
    · exact ⟨fun _ => 0, fun h => absurd h ht⟩
  have hsq_err : ∀ t : FourierSoSSqTerm ℝ n,
      ∃ b : Fin n → MvPolynomial (Fin n) ℝ,
        (t ∈ π.sqTerms →
          (∀ i, (b i = 0 ∨ polyDeg (b i) + 2 ≤ π.deg) ∧
            polySize (b i) ≤ t.poly.msize * t.poly.msize * 2 ^ π.deg) ∧
          MvPolynomial.C t.coeff * (φmv t.poly) ^ 2 - φmv (t.coeff • (t.poly ^ 2 * 1)) =
            ∑ i : Fin n, b i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) := by
    intro t
    by_cases ht : t ∈ π.sqTerms
    · have hπd := ((π.deg_le_iff π.deg).mp le_rfl).2 t ht
      have hnone : t.ineqIdx = none := by
        cases hidx : t.ineqIdx with
        | none => rfl
        | some v => exact absurd (π.sqValid t ht v hidx) (by simp)
      dsimp only [ineqAt] at hπd
      rw [hnone] at hπd
      dsimp only at hπd
      rw [deg_one, add_zero] at hπd
      obtain ⟨bs, hbs, hbsid⟩ := fourierMLToMv_mul_sub t.poly t.poly
      refine ⟨fun i => (4 * t.coeff : ℝ) • fourierToBoolHom ℝ n (bs i), fun _ => ⟨fun i => ?_, ?_⟩⟩
      · refine ⟨?_, ?_⟩
        · rcases (hbs i).1 with h0 | hbd
          · exact Or.inl (by simp [h0])
          · right; dsimp only
            have hd := le_trans (polyDeg_smul_le' (4 * t.coeff : ℝ) _)
              (polyDeg_fourierToBoolHom_le ℝ (bs i))
            omega
        · refine le_trans (polySize_smul_le _ _) (le_trans (polySize_fourierToBoolHom_le _) ?_)
          rcases (hbs i).1 with h0 | hbd
          · simp [h0, polySize]
          · exact Nat.mul_le_mul (hbs i).2 (Nat.pow_le_pow_right (by decide) (by omega))
      · have hid := congrArg (fourierToBoolHom ℝ n) hbsid
        rw [map_sub, map_mul, map_sum] at hid
        conv_rhs at hid => simp only [map_mul, fourierToBoolHom_fourierAx]
        have hlhs : MvPolynomial.C t.coeff * (φmv t.poly) ^ 2 -
              φmv (t.coeff • (t.poly ^ 2 * 1)) =
            MvPolynomial.C t.coeff *
              (fourierToBoolHom ℝ n (L t.poly) * fourierToBoolHom ℝ n (L t.poly) -
                fourierToBoolHom ℝ n (L (t.poly * t.poly))) := by
          dsimp only [φmv]
          rw [mul_one, L.map_smul, map_smul, MvPolynomial.smul_eq_C_mul, pow_two]
          ring
        rw [hlhs, hid, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        rw [← MvPolynomial.smul_eq_C_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          mul_comm t.coeff 4]
    · exact ⟨fun _ => 0, fun h => absurd h ht⟩
  let bEqList : List (Fin n → MvPolynomial (Fin n) ℝ) := π.eqTerms.map fun t => (heq_err t).choose
  let bSqList : List (Fin n → MvPolynomial (Fin n) ℝ) := π.sqTerms.map fun t => (hsq_err t).choose
  let boolFns : Fin n → MvPolynomial (Fin n) ℝ := fun i =>
    -(((bEqList ++ bSqList).map fun b => b i).sum)
  have hbFns_deg : ∀ i, boolFns i = 0 ∨ polyDeg (boolFns i) + 2 ≤ π.deg := fun i => by
    have hs := list_sum_bool_terms_polyDeg_sos π.deg (bEqList ++ bSqList) (fun b hb j => by
      rcases List.mem_append.mp hb with h1 | h2
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h1; exact (((heq_err t).choose_spec ht).1 j).1
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2; exact (((hsq_err t).choose_spec ht).1 j).1) i
    rcases hs with h0 | hd
    · exact Or.inl (by dsimp only [boolFns]; rw [h0, neg_zero])
    · right; dsimp only [boolFns]; rw [polyDeg_neg_sos]; exact hd
  have hbFns_size : ∀ i, polySize (boolFns i) ≤
      ((π.eqTerms.map fun t => t.2.msize * (axioms.getD t.1 0).msize).sum + π.qSize) * 2 ^ π.deg := by
    intro i
    dsimp only [boolFns]; rw [polySize_neg, List.map_append, List.sum_append]
    have hsum1 : polySize ((bEqList.map fun b => b i).sum) ≤
        (π.eqTerms.map fun t => t.2.msize * (axioms.getD t.1 0).msize).sum * 2 ^ π.deg := by
      dsimp only [bEqList]; rw [List.map_map]; dsimp only [Function.comp_def]
      suffices h : ∀ ts : List (Nat × FourierMLPoly ℝ n), (∀ t ∈ ts, t ∈ π.eqTerms) →
          polySize ((ts.map fun t => (heq_err t).choose i).sum) ≤
            (ts.map fun t => t.2.msize * (axioms.getD t.1 0).msize).sum * 2 ^ π.deg from
        h π.eqTerms fun _ hx => hx
      intro ts hts; induction ts with
      | nil => simp [polySize]
      | cons t rest ih =>
          have ih1 := ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
          have hb := (((heq_err t).choose_spec (hts t List.mem_cons_self)).1 i).2
          simp only [List.map_cons, List.sum_cons, Nat.add_mul]
          exact le_trans (polySize_add_le _ _) (Nat.add_le_add hb ih1)
    have hsum2 : polySize ((bSqList.map fun b => b i).sum) ≤ π.qSize * 2 ^ π.deg := by
      dsimp only [bSqList, FourierSoSProof.qSize]; rw [List.map_map]; dsimp only [Function.comp_def]
      have hs : polySize ((π.sqTerms.map fun t => (hsq_err t).choose i).sum) ≤
          (π.sqTerms.map fun t => t.poly.msize * t.poly.msize).sum * 2 ^ π.deg := by
        suffices h : ∀ ts : List (FourierSoSSqTerm ℝ n), (∀ t ∈ ts, t ∈ π.sqTerms) →
            polySize ((ts.map fun t => (hsq_err t).choose i).sum) ≤
              (ts.map fun t => t.poly.msize * t.poly.msize).sum * 2 ^ π.deg from
          h π.sqTerms fun _ hx => hx
        intro ts hts; induction ts with
        | nil => simp [polySize]
        | cons t rest ih =>
            have ih1 := ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
            have hb := (((hsq_err t).choose_spec (hts t List.mem_cons_self)).1 i).2
            simp only [List.map_cons, List.sum_cons, Nat.add_mul]
            exact le_trans (polySize_add_le _ _) (Nat.add_le_add hb ih1)
      have hle : (π.sqTerms.map fun t => t.poly.msize * t.poly.msize).sum ≤ π.qSize := by
        dsimp only [FourierSoSProof.qSize]; exact Nat.le_add_left _ _
      exact le_trans hs (Nat.mul_le_mul_right _ (by
        dsimp only [FourierSoSProof.qSize] at *; omega))
    have hadd := polySize_add_le ((bEqList.map fun b => b i).sum) ((bSqList.map fun b => b i).sum)
    rw [Nat.add_mul]; omega
  let sqTerms' : List (RealSoSSqTerm n) :=
    π.sqTerms.map fun t => ⟨t.coeff, t.coeff_nonneg, φmv t.poly⟩
  let axTerms' : List (Nat × MvPolynomial (Fin n) ℝ) :=
    π.eqTerms.map fun t => (t.1, φmv t.2)
  let boolTerms' : List (Fin n × MvPolynomial (Fin n) ℝ) :=
    (List.finRange n).filterMap fun i => if boolFns i = 0 then none else some (i, boolFns i)
  have hsum_ax : (axTerms'.map fun t => t.2 * eqs_bool.getD t.1 0).sum =
      (π.eqTerms.map fun t => φmv t.2 * φmv (axioms.getD t.1 0)).sum := by
    dsimp only [axTerms']; rw [List.map_map]
    suffices h : ∀ ts : List (Nat × FourierMLPoly ℝ n), (∀ t ∈ ts, t.1 < axioms.length) →
        (ts.map (fun t => φmv t.2 * eqs_bool.getD t.1 0)).sum =
          (ts.map fun t => φmv t.2 * φmv (axioms.getD t.1 0)).sum from h π.eqTerms π.eqValid
    intro ts hts; induction ts with
    | nil => simp
    | cons t rest ih =>
        have hlt := hts t List.mem_cons_self
        have hget : eqs_bool.getD t.1 0 = φmv (axioms.getD t.1 0) := by
          dsimp only [eqs_bool]; rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        simp only [List.map_cons, List.sum_cons, hget, ih fun u hu => hts u (List.mem_cons_of_mem _ hu)]
  have hsum_sq : (sqTerms'.map fun t => t.coeff • (t.poly ^ 2)).sum =
      (π.sqTerms.map fun t => MvPolynomial.C t.coeff * (φmv t.poly) ^ 2).sum := by
    dsimp only [sqTerms']; rw [List.map_map]; congr 1
    refine List.map_congr_left fun t _ => ?_
    simp [MvPolynomial.smul_eq_C_mul]
  have hsum_bool : (boolTerms'.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum =
      ∑ i : Fin n, boolFns i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
    dsimp only [boolTerms']
    rw [Fin.sum_univ_def]
    induction (List.finRange n) with
    | nil => simp
    | cons i rest ih =>
        dsimp only [List.filterMap_cons]
        split_ifs with h0
        · simp only [List.map_cons, List.sum_cons, ih, h0, zero_mul, zero_add]
        · simp only [List.map_cons, List.sum_cons, ih]
  have heq_diff : (π.eqTerms.map fun t => φmv t.2 * φmv (axioms.getD t.1 0)).sum -
        φmv (π.eqTerms.map fun t => t.2 * axioms.getD t.1 0).sum =
      ∑ i : Fin n, (bEqList.map fun b => b i).sum * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
    have hmul_sum : ∀ ts : List (Fin n → MvPolynomial (Fin n) ℝ),
        (ts.map fun b => ∑ i : Fin n, b i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)).sum =
          ∑ i : Fin n, (ts.map fun b => b i).sum * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := fun ts => by
      induction ts with
      | nil => simp
      | cons b rest ih => simp only [List.map_cons, List.sum_cons, ih, add_mul, Finset.sum_add_distrib]
    rw [← hmul_sum]
    suffices h : ∀ ts : List (Nat × FourierMLPoly ℝ n), (∀ t ∈ ts, t ∈ π.eqTerms) →
        (ts.map fun t => φmv t.2 * φmv (axioms.getD t.1 0)).sum -
          φmv (ts.map fun t => t.2 * axioms.getD t.1 0).sum =
        ((ts.map fun t => (heq_err t).choose).map fun b =>
          ∑ i : Fin n, b i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)).sum from
      h π.eqTerms fun _ hx => hx
    intro ts hts; induction ts with
    | nil => simp [φmv]
    | cons t rest ih =>
        have ih1 := ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
        have htid := ((heq_err t).choose_spec (hts t List.mem_cons_self)).2
        simp only [List.map_cons, List.sum_cons] at ih1 ⊢
        have hφ_add : ∀ a b : FourierMLPoly ℝ n, φmv (a + b) = φmv a + φmv b := fun a b => by
          dsimp only [φmv]; rw [map_add, map_add]
        rw [hφ_add]
        calc (φmv t.2 * φmv (axioms.getD t.1 0) +
                  (rest.map fun x => φmv x.2 * φmv (axioms.getD x.1 0)).sum) -
                (φmv (t.2 * axioms.getD t.1 0) + φmv (rest.map fun x => x.2 * axioms.getD x.1 0).sum)
            = (φmv t.2 * φmv (axioms.getD t.1 0) - φmv (t.2 * axioms.getD t.1 0)) +
                ((rest.map fun x => φmv x.2 * φmv (axioms.getD x.1 0)).sum -
                  φmv (rest.map fun x => x.2 * axioms.getD x.1 0).sum) := by ring
          _ = _ := by rw [← htid, ih1]
  have hsq_diff : (π.sqTerms.map fun t => MvPolynomial.C t.coeff * (φmv t.poly) ^ 2).sum -
        φmv (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 * 1)).sum =
      ∑ i : Fin n, (bSqList.map fun b => b i).sum * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
    have hmul_sum : ∀ ts : List (Fin n → MvPolynomial (Fin n) ℝ),
        (ts.map fun b => ∑ i : Fin n, b i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)).sum =
          ∑ i : Fin n, (ts.map fun b => b i).sum * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := fun ts => by
      induction ts with
      | nil => simp
      | cons b rest ih => simp only [List.map_cons, List.sum_cons, ih, add_mul, Finset.sum_add_distrib]
    rw [← hmul_sum]
    suffices h : ∀ ts : List (FourierSoSSqTerm ℝ n), (∀ t ∈ ts, t ∈ π.sqTerms) →
        (ts.map fun t => MvPolynomial.C t.coeff * (φmv t.poly) ^ 2).sum -
          φmv (ts.map fun t => t.coeff • (t.poly ^ 2 * 1)).sum =
        ((ts.map fun t => (hsq_err t).choose).map fun b =>
          ∑ i : Fin n, b i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)).sum from
      h π.sqTerms fun _ hx => hx
    intro ts hts; induction ts with
    | nil => simp [φmv]
    | cons t rest ih =>
        have ih1 := ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
        have htid := ((hsq_err t).choose_spec (hts t List.mem_cons_self)).2
        simp only [List.map_cons, List.sum_cons] at ih1 ⊢
        have hφ_add : ∀ a b : FourierMLPoly ℝ n, φmv (a + b) = φmv a + φmv b := fun a b => by
          dsimp only [φmv]; rw [map_add, map_add]
        rw [hφ_add]
        calc (MvPolynomial.C t.coeff * (φmv t.poly) ^ 2 +
                  (rest.map fun x => MvPolynomial.C x.coeff * (φmv x.poly) ^ 2).sum) -
                (φmv (t.coeff • (t.poly ^ 2 * 1)) +
                  φmv (rest.map fun x => x.coeff • (x.poly ^ 2 * 1)).sum)
            = (MvPolynomial.C t.coeff * (φmv t.poly) ^ 2 - φmv (t.coeff • (t.poly ^ 2 * 1))) +
                ((rest.map fun x => MvPolynomial.C x.coeff * (φmv x.poly) ^ 2).sum -
                  φmv (rest.map fun x => x.coeff • (x.poly ^ 2 * 1)).sum) := by ring
          _ = _ := by rw [← htid, ih1]
  have hsq_rew : (π.sqTerms.map fun t =>
      t.coeff • (t.poly ^ 2 *
        (match t.ineqIdx with
        | none => (1 : FourierMLPoly ℝ n)
        | some v => ([] : List (FourierMLPoly ℝ n)).getD v 0))) =
      π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 * 1) := by
    refine List.map_congr_left fun t ht => ?_
    cases hidx : t.ineqIdx with
    | none => rfl
    | some v => have := π.sqValid t ht v hidx; simp at this
  have hφ_neg1 : φmv (-1 : FourierMLPoly ℝ n) = -1 := by
    dsimp only [φmv]; rw [map_neg]
    have hL1 : L (1 : FourierMLPoly ℝ n) = 1 := by
      dsimp only [L, fourierMLToMv, LinearMap.coe_mk, AddHom.coe_mk]; simp [one_coeff]
    rw [hL1, map_neg, map_one]
  have hφ_sum_eq_neg1 :
      φmv (π.eqTerms.map fun t => t.2 * axioms.getD t.1 0).sum +
        φmv (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 * 1)).sum = -1 := by
    have hadd : φmv (π.eqTerms.map fun t => t.2 * axioms.getD t.1 0).sum +
          φmv (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 * 1)).sum =
        φmv ((π.eqTerms.map fun t => t.2 * axioms.getD t.1 0).sum +
          (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 * 1)).sum) := by
      dsimp only [φmv]; rw [← map_add, ← map_add]
    have h1 : (π.eqTerms.map fun t => t.2 * axioms.getD t.1 0).sum +
        (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 * 1)).sum = -1 := by
      rw [← π.sum_eq_neg_one]; congr 2; exact hsq_rew.symm
    rw [hadd, h1, hφ_neg1]
  have hident : (sqTerms'.map fun t => t.coeff • (t.poly ^ 2)).sum +
      (axTerms'.map fun t => t.2 * eqs_bool.getD t.1 0).sum +
      (boolTerms'.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum = -1 := by
    rw [hsum_sq, hsum_ax, hsum_bool]
    have hbool_rw : (∑ i : Fin n, boolFns i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) =
        -((∑ i : Fin n, (bEqList.map fun b => b i).sum * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) +
          ∑ i : Fin n, (bSqList.map fun b => b i).sum * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) := by
      dsimp only [boolFns]
      simp_rw [List.map_append, List.sum_append, neg_mul, add_mul, Finset.sum_neg_distrib,
        Finset.sum_add_distrib]
    rw [hbool_rw, ← heq_diff, ← hsq_diff, ← sub_eq_add_neg]
    calc ((π.sqTerms.map fun t => MvPolynomial.C t.coeff * (φmv t.poly) ^ 2).sum +
            (π.eqTerms.map fun t => φmv t.2 * φmv (axioms.getD t.1 0)).sum) -
          (((π.eqTerms.map fun t => φmv t.2 * φmv (axioms.getD t.1 0)).sum -
              φmv (π.eqTerms.map fun t => t.2 * axioms.getD t.1 0).sum) +
            ((π.sqTerms.map fun t => MvPolynomial.C t.coeff * (φmv t.poly) ^ 2).sum -
              φmv (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 * 1)).sum))
        = φmv (π.eqTerms.map fun t => t.2 * axioms.getD t.1 0).sum +
            φmv (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 * 1)).sum := by ring
      _ = -1 := hφ_sum_eq_neg1
  let π' : RealSoSRefutation eqs_bool :=
    { sqTerms := sqTerms'
      axTerms := axTerms'
      axValid := fun t ht => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        dsimp only [eqs_bool]; rw [List.length_map]; exact π.eqValid u hu
      boolTerms := boolTerms'
      sum_eq_neg_one := hident }
  refine ⟨π', ?_, ?_⟩
  · dsimp only [RealSoSRefutation.deg, π']
    refine max_le ((foldl_max_le_iff_sokolov _ _ π.deg).mpr fun t ht => ?_)
      (max_le ((foldl_max_le_iff_sokolov _ _ π.deg).mpr fun t ht => ?_)
        ((foldl_max_le_iff_sokolov _ _ π.deg).mpr fun t ht => ?_))
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      have hπd := ((π.deg_le_iff π.deg).mp le_rfl).2 u hu
      have hnone : u.ineqIdx = none := by
        cases hidx : u.ineqIdx with
        | none => rfl
        | some v => exact absurd (π.sqValid u hu v hidx) (by simp)
      dsimp only [ineqAt] at hπd; rw [hnone] at hπd; dsimp only at hπd; rw [deg_one, add_zero] at hπd
      have hd := hφ_deg u.poly
      dsimp only; omega
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      have hlt := π.eqValid u hu
      have hget : eqs_bool.getD u.1 0 = φmv (axioms.getD u.1 0) := by
        dsimp only [eqs_bool]; rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      have hπd := ((π.deg_le_iff π.deg).mp le_rfl).1 u hu
      have hd1 := hφ_deg u.2; have hd2 := hφ_deg (axioms.getD u.1 0)
      rw [hget]; dsimp only; omega
    · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp ht
      by_cases h0 : boolFns i = 0
      · simp [h0] at hi
      · simp only [h0, ↓reduceIte, Option.some.injEq] at hi
        rw [← hi]; dsimp only
        rcases hbFns_deg i with hb0 | hbd
        · exact absurd hb0 h0
        · exact hbd
  · dsimp only [realSoSSize, π', FourierSoSProof.size]
    have hax_sz : (axTerms'.map fun t => polySize t.2).sum ≤
        (π.eqTerms.map fun t => t.2.msize).sum * 2 ^ π.deg := by
      dsimp only [axTerms']; rw [List.map_map]
      suffices h : ∀ ts : List (Nat × FourierMLPoly ℝ n), (∀ t ∈ ts, t ∈ π.eqTerms) →
          (ts.map fun t => polySize (φmv t.2)).sum ≤ (ts.map fun t => t.2.msize).sum * 2 ^ π.deg from
        h π.eqTerms fun _ hx => hx
      intro ts hts; induction ts with
      | nil => simp
      | cons t rest ih =>
          have ih1 := ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
          have hπd := ((π.deg_le_iff π.deg).mp le_rfl).1 t (hts t List.mem_cons_self)
          have ht_le : t.2.deg ≤ π.deg := by omega
          have hst := le_trans (hφ_size t.2)
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht_le))
          simp only [List.map_cons, List.sum_cons, Nat.add_mul]; omega
    have hsq_sz : (sqTerms'.map fun t => polySize t.poly).sum ≤
        (π.sqTerms.map fun t => t.poly.msize).sum * 2 ^ π.deg := by
      dsimp only [sqTerms']; rw [List.map_map]
      suffices h : ∀ ts : List (FourierSoSSqTerm ℝ n), (∀ t ∈ ts, t ∈ π.sqTerms) →
          (ts.map fun t => polySize (φmv t.poly)).sum ≤
            (ts.map fun t => t.poly.msize).sum * 2 ^ π.deg from
        h π.sqTerms fun _ hx => hx
      intro ts hts; induction ts with
      | nil => simp
      | cons t rest ih =>
          have ih1 := ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
          have hmt := hts t List.mem_cons_self
          have hπd := ((π.deg_le_iff π.deg).mp le_rfl).2 t hmt
          have hnone : t.ineqIdx = none := by
            cases hidx : t.ineqIdx with
            | none => rfl
            | some v => exact absurd (π.sqValid t hmt v hidx) (by simp)
          dsimp only [ineqAt] at hπd; rw [hnone] at hπd; dsimp only at hπd; rw [deg_one, add_zero] at hπd
          have ht_le : t.poly.deg ≤ π.deg := by omega
          have hst := le_trans (hφ_size t.poly)
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht_le))
          simp only [List.map_cons, List.sum_cons, Nat.add_mul]; omega
    have hbool_sz : (boolTerms'.map fun t => polySize t.2).sum ≤
        ((π.eqTerms.map fun t => t.2.msize * (axioms.getD t.1 0).msize).sum + π.qSize) *
          (n * 2 ^ π.deg) := by
      let B := ((π.eqTerms.map fun t => t.2.msize * (axioms.getD t.1 0).msize).sum + π.qSize) * 2 ^ π.deg
      have hfm : ∀ xs : List (Fin n),
          ((xs.filterMap fun i => if boolFns i = 0 then none else some (i, boolFns i)).map
            fun t => polySize t.2).sum ≤ xs.length * B := fun xs => by
        induction xs with
        | nil => simp
        | cons i rest ih =>
            rw [List.filterMap_cons, List.length_cons, Nat.succ_mul]
            split_ifs with h0
            · exact le_trans ih (Nat.le_add_right _ _)
            · simp only [List.map_cons, List.sum_cons]
              have hbi := hbFns_size i
              change polySize (boolFns i) ≤ B at hbi
              omega
      have hl := hfm (List.finRange n)
      simp only [List.length_finRange] at hl
      calc (boolTerms'.map fun t => polySize t.2).sum
          ≤ n * (((π.eqTerms.map fun t => t.2.msize * (axioms.getD t.1 0).msize).sum + π.qSize) *
              2 ^ π.deg) := hl
        _ = _ := by ring
    have h1pow : 1 ≤ 2 ^ π.deg := Nat.one_le_two_pow
    simp only [Nat.add_mul, one_mul] at hax_sz hsq_sz hbool_sz ⊢
    omega

/-- CNF specialization of `fourier_to_bool_sos_switch` for duplicate-free clauses (`Nodup` vars):
exact `π'.deg ≤ π.deg`. -/
theorem fourier_to_bool_sos_cnf_switch_nodup {n : Nat} {cnf : CNF n}
    (hnd : ∀ c ∈ cnf, (c.map Lit.var).Nodup)
    (π : FourierSoSProof ℝ (cnf.map (mlClause ℝ)) []) :
    ∃ π' : RealSoSRefutation (cnf.map (clausePoly ℝ)),
      π'.deg ≤ π.deg ∧
      realSoSSize π' ≤
        ((π.eqTerms.map fun t => t.2.msize * ((cnf.map (mlClause ℝ)).getD t.1 0).msize).sum +
          π.qSize) * (n * 2 ^ π.deg) + π.size * 2 ^ π.deg + 1 := by
  have hmap : (cnf.map (mlClause ℝ)).map (fun f => fourierToBoolHom ℝ n (fourierMLToMv ℝ n f)) =
      cnf.map (clausePoly ℝ) := by
    rw [List.map_map]; refine List.map_congr_left fun c hc => ?_
    dsimp only [Function.comp_def]
    rw [fourierMLToMv_mlClause_nodup c (hnd c hc), ← boolToFourierHom_clausePoly two_ne_zero,
      fourierToBoolHom_comp_boolToFourierHom two_ne_zero]
  obtain ⟨π', hd, hs⟩ := fourier_to_bool_sos_switch π
  let π'' : RealSoSRefutation (cnf.map (clausePoly ℝ)) :=
    { sqTerms := π'.sqTerms
      axTerms := π'.axTerms
      axValid := fun t ht => by simpa [hmap] using π'.axValid t ht
      boolTerms := π'.boolTerms
      sum_eq_neg_one := by simpa [hmap] using π'.sum_eq_neg_one }
  have hd'' : π''.deg ≤ π.deg := by
    dsimp only [RealSoSRefutation.deg, π'']
    rw [← hmap]
    exact hd
  exact ⟨π'', hd'', hs⟩

private theorem mem_support_C_eq_zero {R : Type} [CommRing R] {n : Nat} (r : R)
    {a : Fin n →₀ Nat} (ha : a ∈ (MvPolynomial.C r : MvPolynomial (Fin n) R).support) :
    a = 0 := by
  by_contra hne
  have hne' : ¬ (0 : Fin n →₀ Nat) = a := Ne.symm hne
  simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, hne', ↓reduceIte] at ha
  exact ha rfl

private theorem fourierClausePoly_sub_mlClause {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat} :
    ∀ c : Clause n,
      ∃ bs : Fin n → MvPolynomial (Fin n) F,
        (∀ i, (bs i = 0 ∨ polyDeg (bs i) + 2 ≤ c.length) ∧ polySize (bs i) ≤ 2 ^ (2 * c.length)) ∧
        fourierClausePoly F c - fourierMLToMv F n (mlClause F c) =
          ∑ i : Fin n, bs i * (MvPolynomial.X i ^ 2 - 1)
  | [] => ⟨fun _ => 0, fun _ => ⟨Or.inl rfl, by simp [polySize]⟩, by
      simp [fourierClausePoly, mlClause, fourierMLToMv, one_coeff]⟩
  | l :: ls => by
      obtain ⟨bsR, hbsR, hidR⟩ := fourierClausePoly_sub_mlClause h2 ls
      let litMv : MvPolynomial (Fin n) F := PNP.PCXORSubstitutionCore.fourierLitPoly F l
      let litML : FourierMLPoly F n := mvToFourierML F n litMv
      have hlit_deg : polyDeg litMv ≤ 1 := by
        dsimp only [litMv, PNP.PCXORSubstitutionCore.fourierLitPoly]
        refine le_trans (polyDeg_smul_le' _ _) (le_trans (polyDeg_add_le' _ _) (max_le (by simp [polyDeg]) ?_))
        exact le_trans (polyDeg_smul_le' _ _) (PNP.AlgebraicProofCore.polyDeg_X_le _)
      have hlit_sz : polySize litMv ≤ 2 := by
        dsimp only [litMv, PNP.PCXORSubstitutionCore.fourierLitPoly]
        have h1 : polySize (1 : MvPolynomial (Fin n) F) ≤ 1 := by
          rw [← MvPolynomial.C_1]; exact polySize_C_le 1
        exact le_trans (polySize_smul_le _ _) (le_trans (polySize_add_le _ _)
          (Nat.add_le_add h1 (le_trans (polySize_smul_le _ _) (polySize_X_le _))))
      have hlit_ml_eq : fourierMLToMv F n litML = litMv := by
        apply fourierMLToMv_mvToFourierML_of_multilinear
        intro μ hμ i
        dsimp only [litMv, PNP.PCXORSubstitutionCore.fourierLitPoly] at hμ
        rw [MvPolynomial.smul_eq_C_mul] at hμ
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ) with ⟨a, ha, b, hb, rfl⟩
        have ha0 := mem_support_C_eq_zero _ ha
        subst ha0; rw [zero_add]
        rcases Finset.mem_union.mp (MvPolynomial.support_add hb) with h1 | hX
        · have hb0 := Finset.mem_singleton.mp (MvPolynomial.support_one.subset h1)
          simp [hb0]
        · rw [MvPolynomial.smul_eq_C_mul] at hX
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hX) with ⟨c, hc, d, hd, rfl⟩
          have hc0 := mem_support_C_eq_zero _ hc
          have hd0 := Finset.mem_singleton.mp (MvPolynomial.support_X.subset hd)
          simp only [hc0, zero_add, hd0]
          by_cases he : i = l.var <;> simp [he]
      obtain ⟨bsM, hbsM, hidM⟩ := fourierMLToMv_mul_sub litML (mlClause F ls)
      have hlit_ml_deg : litML.deg ≤ 1 := le_trans (deg_mvToFourierML_le _) hlit_deg
      have hlit_ml_sz : litML.msize ≤ 2 := le_trans (msize_mvToFourierML_le _) hlit_sz
      have hcls_deg : (mlClause F ls).deg ≤ ls.length := by
        dsimp only [mlClause]
        exact le_trans (deg_mvToFourierML_le _) (by
          rw [← boolToFourierHom_clausePoly h2]
          exact le_trans (polyDeg_boolToFourierHom_le F _)
            (PNP.AlgebraicProofCore.polyDeg_clausePoly_le F ls))
      have hcls_sz : (mlClause F ls).msize ≤ 2 ^ ls.length := by
        dsimp only [mlClause]
        refine le_trans (msize_mvToFourierML_le _) ?_
        have hs : ∀ xs : Clause n, polySize (fourierClausePoly F xs) ≤ 2 ^ xs.length := fun xs => by
          induction xs with
          | nil =>
              dsimp only [fourierClausePoly]; simp only [List.map_nil, List.prod_nil, List.length_nil]
              rw [← MvPolynomial.C_1]; exact le_trans (polySize_C_le 1) (by decide)
          | cons y ys ihy =>
              have hp : fourierClausePoly F (y :: ys) =
                  PNP.PCXORSubstitutionCore.fourierLitPoly F y * fourierClausePoly F ys := by
                simp [fourierClausePoly]
              rw [hp, List.length_cons, Nat.pow_succ, Nat.mul_comm]
              have hy2 : polySize (PNP.PCXORSubstitutionCore.fourierLitPoly F y) ≤ 2 := by
                dsimp only [PNP.PCXORSubstitutionCore.fourierLitPoly]
                have h1 : polySize (1 : MvPolynomial (Fin n) F) ≤ 1 := by
                  rw [← MvPolynomial.C_1]; exact polySize_C_le 1
                exact le_trans (polySize_smul_le _ _) (le_trans (polySize_add_le _ _)
                  (Nat.add_le_add h1 (le_trans (polySize_smul_le _ _) (polySize_X_le _))))
              exact le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hy2 ihy)
        exact hs ls
      refine ⟨fun i => litMv * bsR i + bsM i, fun i => ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · dsimp only
          have h1 : litMv * bsR i = 0 ∨ polyDeg (litMv * bsR i) + 2 ≤ (l :: ls).length := by
            rcases (hbsR i).1 with h0 | hd
            · exact Or.inl (by simp [h0])
            · right; have hdm := polyDeg_mul_le' litMv (bsR i); simp only [List.length_cons]; omega
          have h2' : bsM i = 0 ∨ polyDeg (bsM i) + 2 ≤ (l :: ls).length := by
            rcases (hbsM i).1 with h0 | hd
            · exact Or.inl h0
            · right; simp only [List.length_cons]; omega
          rcases h1 with h10 | hd1
          · rw [h10, zero_add]; exact h2'
          · rcases h2' with h20 | hd2
            · right; rw [h20, add_zero]; exact hd1
            · right; have := polyDeg_add_le' (litMv * bsR i) (bsM i); omega
        · dsimp only
          have hsz1 : polySize (litMv * bsR i) ≤ 2 * 2 ^ (2 * ls.length) :=
            le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hlit_sz (hbsR i).2)
          have hsz2 : polySize (bsM i) ≤ 2 * 2 ^ ls.length :=
            le_trans (hbsM i).2 (Nat.mul_le_mul hlit_ml_sz hcls_sz)
          have hp2 : 2 ^ ls.length ≤ 2 ^ (2 * ls.length) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have hadd := polySize_add_le (litMv * bsR i) (bsM i)
          have hexp : 2 ^ (2 * (l :: ls).length) = 4 * 2 ^ (2 * ls.length) := by
            simp only [List.length_cons, Nat.mul_add, Nat.pow_add]; ring
          omega
      · have hprod_f : fourierClausePoly F (l :: ls) = litMv * fourierClausePoly F ls := by
          simp [fourierClausePoly, litMv]
        have hprod_ml : mlClause F (l :: ls) = litML * mlClause F ls := by
          dsimp only [mlClause, litML, litMv]; rw [hprod_f, map_mul]
        rw [hprod_f, hprod_ml]
        calc litMv * fourierClausePoly F ls - fourierMLToMv F n (litML * mlClause F ls)
            = litMv * (fourierClausePoly F ls - fourierMLToMv F n (mlClause F ls)) +
                (fourierMLToMv F n litML * fourierMLToMv F n (mlClause F ls) -
                  fourierMLToMv F n (litML * mlClause F ls)) := by rw [hlit_ml_eq]; ring
          _ = litMv * (∑ i : Fin n, bsR i * (MvPolynomial.X i ^ 2 - 1)) +
                ∑ i : Fin n, bsM i * (MvPolynomial.X i ^ 2 - 1) := by rw [hidR, hidM]
          _ = ∑ i : Fin n, (litMv * bsR i + bsM i) * (MvPolynomial.X i ^ 2 - 1) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring

private theorem fourierClausePoly_boolSub_mlClause_sos {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (cnf : CNF n) {c : Clause n} (hc : c ∈ cnf) :
    ∃ bs : Fin n → MvPolynomial (Fin n) F,
      (∀ i, (bs i = 0 ∨ polyDeg (bs i) + 2 ≤ cnfMaxLen cnf) ∧
        polySize (bs i) ≤ 2 ^ (3 * cnfMaxLen cnf)) ∧
      fourierToBoolHom F n (fourierMLToMv F n (mlClause F c)) - clausePoly F c =
        ∑ i : Fin n, bs i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
  obtain ⟨bs, hbs, hid⟩ := fourierClausePoly_sub_mlClause h2 c
  have hcl_le := length_le_cnfMaxLen hc
  refine ⟨fun i => (-4 : F) • fourierToBoolHom F n (bs i), fun i => ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rcases (hbs i).1 with h0 | hbd
      · exact Or.inl (by simp [h0])
      · right; dsimp only
        have hd := le_trans (polyDeg_smul_le' (-4 : F) _) (polyDeg_fourierToBoolHom_le F (bs i))
        omega
    · refine le_trans (polySize_smul_le _ _) (le_trans (polySize_fourierToBoolHom_le _) ?_)
      rcases (hbs i).1 with h0 | hbd
      · simp [h0, polySize]
      · calc polySize (bs i) * 2 ^ polyDeg (bs i)
            ≤ 2 ^ (2 * c.length) * 2 ^ c.length :=
              Nat.mul_le_mul (hbs i).2 (Nat.pow_le_pow_right (by decide) (by omega))
          _ = 2 ^ (3 * c.length) := by rw [← Nat.pow_add]; congr 1; omega
          _ ≤ 2 ^ (3 * cnfMaxLen cnf) := Nat.pow_le_pow_right (by decide) (by omega)
  · have hid2 := congrArg (fourierToBoolHom F n) hid
    rw [map_sub, map_sum] at hid2
    simp_rw [map_mul, fourierToBoolHom_fourierAx] at hid2
    have hcb : fourierToBoolHom F n (fourierClausePoly F c) = clausePoly F c := by
      rw [← boolToFourierHom_clausePoly h2, fourierToBoolHom_comp_boolToFourierHom h2]
    rw [hcb] at hid2
    calc fourierToBoolHom F n (fourierMLToMv F n (mlClause F c)) - clausePoly F c
        = -(clausePoly F c - (fourierToBoolHom F n) (fourierMLToMv F n (mlClause F c))) := by ring
      _ = -∑ i : Fin n, fourierToBoolHom F n (bs i) *
            ((4 : F) • (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) := by rw [hid2]
      _ = ∑ i : Fin n, ((-4 : F) • fourierToBoolHom F n (bs i)) *
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Algebra.mul_smul_comm, smul_mul_assoc]; simp [neg_smul]

/-- Generic CNF `{±1} → {0, 1}` `SoS` basis switch (including arbitrary repeated variables inside
clauses): compiles `FourierSoSProof ℝ (cnf.map (mlClause ℝ)) []` to `RealSoSRefutation (cnf.map
(clausePoly ℝ))` of degree `≤ π.deg + cnfMaxLen cnf` and `2^(π.deg + cnfMaxLen cnf) * poly(n,
π.size, 2^cnfMaxLen cnf)` size. -/
theorem fourier_to_bool_sos_cnf_switch {n : Nat} {cnf : CNF n}
    (π : FourierSoSProof ℝ (cnf.map (mlClause ℝ)) []) :
    ∃ π' : RealSoSRefutation (cnf.map (clausePoly ℝ)),
      π'.deg ≤ π.deg + cnfMaxLen cnf ∧
      realSoSSize π' ≤
        (n + 1) ^ 2 * (2 * π.size ^ 2 + 2) * 2 ^ (π.deg + 4 * cnfMaxLen cnf) + 1 := by
  let L := fourierMLToMv ℝ n
  let φmv : FourierMLPoly ℝ n → MvPolynomial (Fin n) ℝ := fun p => fourierToBoolHom ℝ n (L p)
  obtain ⟨π₀, hdeg₀, hsz₀⟩ := fourier_to_bool_sos_switch π
  let hcl_fix := fun (c : Clause n) (hc : c ∈ cnf) =>
    fourierClausePoly_boolSub_mlClause_sos (F := ℝ) two_ne_zero cnf hc
  let errAxFn : Nat × MvPolynomial (Fin n) ℝ → Fin n → MvPolynomial (Fin n) ℝ := fun t i =>
    if h : t.1 < cnf.length then t.2 * (hcl_fix cnf[t.1] (List.getElem_mem h)).choose i else 0
  have herr_deg : ∀ t ∈ π₀.axTerms, ∀ i,
      errAxFn t i = 0 ∨ polyDeg (errAxFn t i) + 2 ≤ π.deg + cnfMaxLen cnf := fun t ht i => by
    have hlt : t.1 < cnf.length := by simpa using π₀.axValid t ht
    have ht_deg : polyDeg t.2 ≤ π.deg := by
      have h0d := (foldl_max_le_iff_sokolov _ _ π₀.deg).mp
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) le_rfl)) t ht
      change polyDeg t.2 + polyDeg (((cnf.map (mlClause ℝ)).map φmv).getD t.1 0) ≤ π₀.deg at h0d
      omega
    have hci := ((hcl_fix cnf[t.1] (List.getElem_mem hlt)).choose_spec.1 i).1
    dsimp only [errAxFn]; simp only [hlt, ↓reduceDIte]
    rcases hci with h0 | hbd
    · exact Or.inl (by simp [h0])
    · right; have hdm := polyDeg_mul_le' t.2 ((hcl_fix cnf[t.1] (List.getElem_mem hlt)).choose i); omega
  have herr_sz : ∀ t ∈ π₀.axTerms, ∀ i,
      polySize (errAxFn t i) ≤ polySize t.2 * 2 ^ (3 * cnfMaxLen cnf) := fun t ht i => by
    have hlt : t.1 < cnf.length := by simpa using π₀.axValid t ht
    have hci := ((hcl_fix cnf[t.1] (List.getElem_mem hlt)).choose_spec.1 i).2
    dsimp only [errAxFn]; simp only [hlt, ↓reduceDIte]
    exact le_trans (polySize_mul_le _ _) (Nat.mul_le_mul_left _ hci)
  let extraBools : List (Fin n × MvPolynomial (Fin n) ℝ) :=
    (List.finRange n).filterMap fun i =>
      let p := (π₀.axTerms.map fun t => errAxFn t i).sum
      if p = 0 then none else some (i, p)
  have hextra_sum : (extraBools.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum =
      (π₀.axTerms.map fun t =>
        t.2 * ((cnf.map (mlClause ℝ)).map φmv).getD t.1 0 -
          t.2 * (cnf.map (clausePoly ℝ)).getD t.1 0).sum := by
    have hlhs : (extraBools.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum =
        ∑ i : Fin n, (π₀.axTerms.map fun t => errAxFn t i).sum *
          (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
      dsimp only [extraBools]; rw [Fin.sum_univ_def]
      clear * -; induction (List.finRange n) with
      | nil => simp
      | cons i rest ih =>
          dsimp only [List.filterMap_cons]
          split_ifs with h0
          · simp only [List.map_cons, List.sum_cons, ih, h0, zero_mul, zero_add]
          · simp only [List.map_cons, List.sum_cons, ih]
    rw [hlhs]
    have hswap : (∑ i : Fin n, (π₀.axTerms.map fun t => errAxFn t i).sum *
          (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) =
        (π₀.axTerms.map fun t => ∑ i : Fin n, errAxFn t i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)).sum := by
      clear * -; induction π₀.axTerms with
      | nil => simp
      | cons t rest ih => simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
    rw [hswap]; congr 1
    refine List.map_congr_left fun t ht => ?_
    have hlt : t.1 < cnf.length := by simpa using π₀.axValid t ht
    have hg1 : ((cnf.map (mlClause ℝ)).map φmv).getD t.1 0 = φmv (mlClause ℝ cnf[t.1]) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.map_some, Option.getD_some]
    have hg2 : (cnf.map (clausePoly ℝ)).getD t.1 0 = clausePoly ℝ cnf[t.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
    rw [hg1, hg2, ← mul_sub]
    have hid := (hcl_fix cnf[t.1] (List.getElem_mem hlt)).choose_spec.2
    rw [hid, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [errAxFn]; simp only [hlt, ↓reduceDIte]; ring
  let π' : RealSoSRefutation (cnf.map (clausePoly ℝ)) :=
    { sqTerms := π₀.sqTerms
      axTerms := π₀.axTerms
      axValid := fun t ht => by have := π₀.axValid t ht; simpa using this
      boolTerms := π₀.boolTerms ++ extraBools
      sum_eq_neg_one := by
        rw [List.map_append, List.sum_append]
        have hsum0 := π₀.sum_eq_neg_one
        have hdiff : (π₀.axTerms.map fun t => t.2 * (cnf.map (clausePoly ℝ)).getD t.1 0).sum +
            (extraBools.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum =
            (π₀.axTerms.map fun t => t.2 * ((cnf.map (mlClause ℝ)).map φmv).getD t.1 0).sum := by
          rw [hextra_sum]
          clear * -; induction π₀.axTerms with
          | nil => simp
          | cons t rest ih => simp only [List.map_cons, List.sum_cons]; linear_combination ih
        linear_combination hsum0 + hdiff }
  refine ⟨π', ?_, ?_⟩
  · dsimp only [RealSoSRefutation.deg, π']
    refine max_le ?_ (max_le ?_ ?_)
    · have hs0 : (π₀.sqTerms.map fun t => 2 * polyDeg t.poly).foldl max 0 ≤ π₀.deg :=
        le_trans (le_max_left _ _) le_rfl
      exact le_trans hs0 (le_trans hdeg₀ (Nat.le_add_right _ _))
    · rw [foldl_max_le_iff_sokolov]; intro t ht
      have hlt : t.1 < cnf.length := by simpa using π₀.axValid t ht
      have h0d := (foldl_max_le_iff_sokolov _ _ π₀.deg).mp
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) le_rfl)) t ht
      have ht2_deg : polyDeg t.2 ≤ π.deg := by
        change polyDeg t.2 + polyDeg (((cnf.map (mlClause ℝ)).map φmv).getD t.1 0) ≤ π₀.deg at h0d
        omega
      have hc_deg : polyDeg ((cnf.map (clausePoly ℝ)).getD t.1 0) ≤ cnfMaxLen cnf := by
        have hg : (cnf.map (clausePoly ℝ)).getD t.1 0 = clausePoly ℝ cnf[t.1] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
        rw [hg]
        exact le_trans (PNP.AlgebraicProofCore.polyDeg_clausePoly_le ℝ cnf[t.1])
          (length_le_cnfMaxLen (List.getElem_mem hlt))
      omega
    · rw [foldl_max_le_iff_sokolov]; intro t ht
      rcases List.mem_append.mp ht with h0 | h1
      · have hd := (foldl_max_le_iff_sokolov _ _ π₀.deg).mp
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) le_rfl)) t h0
        omega
      · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h1
        dsimp only at hi
        by_cases hz : (π₀.axTerms.map fun t => errAxFn t i).sum = 0
        · simp [hz] at hi
        · simp only [hz, ↓reduceIte, Option.some.injEq] at hi
          rw [← hi]
          have hsum_deg : ∀ ts : List (Nat × MvPolynomial (Fin n) ℝ), (∀ u ∈ ts, u ∈ π₀.axTerms) →
              (ts.map fun u => errAxFn u i).sum = 0 ∨
                polyDeg ((ts.map fun u => errAxFn u i).sum) + 2 ≤ π.deg + cnfMaxLen cnf := by
            intro ts hts; induction ts with
            | nil => exact Or.inl rfl
            | cons u rest ih =>
                have ih1 := ih fun x hx => hts x (List.mem_cons_of_mem _ hx)
                have hu := herr_deg u (hts u List.mem_cons_self) i
                rw [List.map_cons, List.sum_cons]
                rcases hu with hu0 | hud
                · rw [hu0, zero_add]; exact ih1
                · rcases ih1 with hr0 | hrd
                  · right; rw [hr0, add_zero]; exact hud
                  · right; have := polyDeg_add_le' (errAxFn u i) ((rest.map fun x => errAxFn x i).sum); omega
          rcases hsum_deg π₀.axTerms fun _ hx => hx with hs0 | hsd
          · exact absurd hs0 hz
          · exact hsd
  · have hextra_sz : (extraBools.map fun t => polySize t.2).sum ≤
        n * ((π₀.axTerms.map fun t => polySize t.2).sum * 2 ^ (3 * cnfMaxLen cnf)) := by
      let C := (π₀.axTerms.map fun t => polySize t.2).sum * 2 ^ (3 * cnfMaxLen cnf)
      have hfm : ∀ xs : List (Fin n),
          ((xs.filterMap fun i => let p := (π₀.axTerms.map fun t => errAxFn t i).sum
            if p = 0 then none else some (i, p)).map fun t => polySize t.2).sum ≤ xs.length * C := by
        intro xs; induction xs with
        | nil => simp
        | cons i rest ih =>
            rw [List.filterMap_cons, List.length_cons, Nat.succ_mul]
            dsimp only; split_ifs with h0
            · exact le_trans ih (Nat.le_add_right _ _)
            · simp only [List.map_cons, List.sum_cons]
              have hsum_sz : polySize ((π₀.axTerms.map fun t => errAxFn t i).sum) ≤ C := by
                suffices h : ∀ ts : List (Nat × MvPolynomial (Fin n) ℝ), (∀ u ∈ ts, u ∈ π₀.axTerms) →
                    polySize ((ts.map fun u => errAxFn u i).sum) ≤
                      (ts.map fun u => polySize u.2).sum * 2 ^ (3 * cnfMaxLen cnf) from
                  h π₀.axTerms fun _ hx => hx
                intro ts hts; induction ts with
                | nil => simp [polySize]
                | cons u rest ihu =>
                    have hu := herr_sz u (hts u List.mem_cons_self) i
                    have ihr := ihu fun x hx => hts x (List.mem_cons_of_mem _ hx)
                    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
                    exact le_trans (polySize_add_le _ _) (Nat.add_le_add hu ihr)
              exact (Nat.add_le_add hsum_sz ih).trans (Nat.le_of_eq (Nat.add_comm _ _))
      simpa [extraBools] using hfm (List.finRange n)
    have hax_ms_le :
        (π.eqTerms.map fun t => t.2.msize * ((cnf.map (mlClause ℝ)).getD t.1 0).msize).sum ≤
          π.size * 2 ^ cnfMaxLen cnf := by
      have hm : ∀ c ∈ cnf, (mlClause ℝ c).msize ≤ 2 ^ cnfMaxLen cnf := fun c hc => by
        dsimp only [mlClause]; refine le_trans (msize_mvToFourierML_le _) ?_
        have hs : ∀ xs : Clause n, polySize (fourierClausePoly ℝ xs) ≤ 2 ^ xs.length := fun xs => by
          induction xs with
          | nil =>
              dsimp only [fourierClausePoly]; simp only [List.map_nil, List.prod_nil, List.length_nil]
              rw [← MvPolynomial.C_1]; exact le_trans (polySize_C_le 1) (by decide)
          | cons y ys ihy =>
              have hp : fourierClausePoly ℝ (y :: ys) =
                  PNP.PCXORSubstitutionCore.fourierLitPoly ℝ y * fourierClausePoly ℝ ys := by
                simp [fourierClausePoly]
              rw [hp, List.length_cons, Nat.pow_succ, Nat.mul_comm]
              have hy2 : polySize (PNP.PCXORSubstitutionCore.fourierLitPoly ℝ y) ≤ 2 := by
                dsimp only [PNP.PCXORSubstitutionCore.fourierLitPoly]
                have h1 : polySize (1 : MvPolynomial (Fin n) ℝ) ≤ 1 := by
                  rw [← MvPolynomial.C_1]; exact polySize_C_le 1
                exact le_trans (polySize_smul_le _ _) (le_trans (polySize_add_le _ _)
                  (Nat.add_le_add h1 (le_trans (polySize_smul_le _ _) (polySize_X_le _))))
              exact le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hy2 ihy)
        exact le_trans (hs c) (Nat.pow_le_pow_right (by decide) (length_le_cnfMaxLen hc))
      suffices h : ∀ ts : List (Nat × FourierMLPoly ℝ n), (∀ t ∈ ts, t.1 < cnf.length) →
          (ts.map fun t => t.2.msize * ((cnf.map (mlClause ℝ)).getD t.1 0).msize).sum ≤
            (ts.map fun t => t.2.msize).sum * 2 ^ cnfMaxLen cnf by
        have hlt : ∀ t ∈ π.eqTerms, t.1 < cnf.length := fun t ht => by simpa using π.eqValid t ht
        refine le_trans (h π.eqTerms hlt) (Nat.mul_le_mul_right _ ?_)
        dsimp only [FourierSoSProof.size]; omega
      intro ts hts; induction ts with
      | nil => simp
      | cons t rest ih =>
          have hlt := hts t List.mem_cons_self
          have hg : (cnf.map (mlClause ℝ)).getD t.1 0 = mlClause ℝ cnf[t.1] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
          have hmc := hm cnf[t.1] (List.getElem_mem hlt)
          have ihr := ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
          simp only [List.map_cons, List.sum_cons, Nat.add_mul, hg]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ hmc) ihr
    have hsz₀' : realSoSSize π₀ ≤
        (π.size * 2 ^ cnfMaxLen cnf + π.size ^ 2) * (n * 2 ^ π.deg) + π.size * 2 ^ π.deg + 1 :=
      le_trans hsz₀ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _
        (Nat.add_le_add hax_ms_le π.qSize_le_size_sq)) _) _)
    have hax₀ : (π₀.axTerms.map fun t => polySize t.2).sum ≤ realSoSSize π₀ := by
      dsimp only [realSoSSize]; omega
    have h1pow : 1 ≤ 2 ^ π.deg := Nat.one_le_two_pow
    have hc1pow : 1 ≤ 2 ^ cnfMaxLen cnf := Nat.one_le_two_pow
    have hextra_le : (extraBools.map fun t => polySize t.2).sum ≤
        n * (realSoSSize π₀ * 2 ^ (3 * cnfMaxLen cnf)) :=
      le_trans hextra_sz (Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ hax₀))
    have hpi1 : 1 ≤ π.size := by dsimp only [FourierSoSProof.size]; omega
    have hmul_rs0 : realSoSSize π₀ ≤
        (n + 1) * (2 * π.size ^ 2 + 2) * 2 ^ (π.deg + cnfMaxLen cnf) := by
      have hps : π.size ≤ π.size ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hpi1
      have h1 : π.size * 2 ^ cnfMaxLen cnf ≤ π.size ^ 2 * 2 ^ cnfMaxLen cnf :=
        Nat.mul_le_mul_right (2 ^ cnfMaxLen cnf) hps
      have h2 : (π.size * 2 ^ cnfMaxLen cnf + π.size ^ 2) * (n * 2 ^ π.deg) ≤
          (2 * π.size ^ 2) * 2 ^ (π.deg + cnfMaxLen cnf) * n := by
        have hsum : π.size * 2 ^ cnfMaxLen cnf + π.size ^ 2 ≤
            2 * π.size ^ 2 * 2 ^ cnfMaxLen cnf := by
          calc π.size * 2 ^ cnfMaxLen cnf + π.size ^ 2
              ≤ π.size ^ 2 * 2 ^ cnfMaxLen cnf + π.size ^ 2 * 2 ^ cnfMaxLen cnf :=
                Nat.add_le_add h1 (Nat.le_mul_of_pos_right _ hc1pow)
            _ = 2 * π.size ^ 2 * 2 ^ cnfMaxLen cnf := by ring
        calc (π.size * 2 ^ cnfMaxLen cnf + π.size ^ 2) * (n * 2 ^ π.deg)
            ≤ (2 * π.size ^ 2 * 2 ^ cnfMaxLen cnf) * (n * 2 ^ π.deg) :=
              Nat.mul_le_mul_right _ hsum
          _ = 2 * π.size ^ 2 * (2 ^ π.deg * 2 ^ cnfMaxLen cnf) * n := by ring
          _ = 2 * π.size ^ 2 * 2 ^ (π.deg + cnfMaxLen cnf) * n := by rw [← Nat.pow_add]
      have h3 : π.size * 2 ^ π.deg + 1 ≤ 2 * 2 ^ (π.deg + cnfMaxLen cnf) +
          π.size ^ 2 * 2 ^ (π.deg + cnfMaxLen cnf) := by
        have hdc : 2 ^ π.deg ≤ 2 ^ (π.deg + cnfMaxLen cnf) :=
          Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
        have h1dc : 1 ≤ 2 ^ (π.deg + cnfMaxLen cnf) := Nat.one_le_two_pow
        have hs1 : π.size * 2 ^ π.deg ≤ π.size ^ 2 * 2 ^ (π.deg + cnfMaxLen cnf) :=
          Nat.mul_le_mul hps hdc
        omega
      calc realSoSSize π₀
          ≤ (π.size * 2 ^ cnfMaxLen cnf + π.size ^ 2) * (n * 2 ^ π.deg) + π.size * 2 ^ π.deg + 1 := hsz₀'
        _ ≤ 2 * π.size ^ 2 * 2 ^ (π.deg + cnfMaxLen cnf) * n +
              (2 * 2 ^ (π.deg + cnfMaxLen cnf) + π.size ^ 2 * 2 ^ (π.deg + cnfMaxLen cnf)) := by omega
        _ = (2 * π.size ^ 2 * n + π.size ^ 2 + 2) * 2 ^ (π.deg + cnfMaxLen cnf) := by ring
        _ ≤ (n + 1) * (2 * π.size ^ 2 + 2) * 2 ^ (π.deg + cnfMaxLen cnf) := by
              refine Nat.mul_le_mul_right _ ?_
              have hex : (n + 1) * (2 * π.size ^ 2 + 2) =
                  2 * π.size ^ 2 * n + 2 * n + 2 * π.size ^ 2 + 2 := by ring
              omega
    have hpow_big : 2 ^ (π.deg + cnfMaxLen cnf) * 2 ^ (3 * cnfMaxLen cnf) =
        2 ^ (π.deg + 4 * cnfMaxLen cnf) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hextra_fin : (extraBools.map fun t => polySize t.2).sum ≤
        n * (n + 1) * (2 * π.size ^ 2 + 2) * 2 ^ (π.deg + 4 * cnfMaxLen cnf) := by
      calc (extraBools.map fun t => polySize t.2).sum
          ≤ n * (((n + 1) * (2 * π.size ^ 2 + 2) * 2 ^ (π.deg + cnfMaxLen cnf)) *
              2 ^ (3 * cnfMaxLen cnf)) :=
            le_trans hextra_le (Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ hmul_rs0))
        _ = n * (n + 1) * (2 * π.size ^ 2 + 2) * 2 ^ (π.deg + 4 * cnfMaxLen cnf) := by
            rw [Nat.mul_assoc ((n + 1) * (2 * π.size ^ 2 + 2)), hpow_big]; ring
    have hhalf1 : 2 ^ (π.deg + cnfMaxLen cnf) ≤ 2 ^ (π.deg + 4 * cnfMaxLen cnf) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [realSoSSize, π']
    rw [List.map_append, List.sum_append]
    calc (π₀.axTerms.map fun t => polySize t.2).sum + (π₀.sqTerms.map fun t => polySize t.poly).sum +
          ((π₀.boolTerms.map fun t => polySize t.2).sum +
            (extraBools.map fun t => polySize t.2).sum) + 1
        = realSoSSize π₀ + (extraBools.map fun t => polySize t.2).sum := by
          dsimp only [realSoSSize]; omega
      _ ≤ (n + 1) * (2 * π.size ^ 2 + 2) * 2 ^ (π.deg + 4 * cnfMaxLen cnf) +
            n * (n + 1) * (2 * π.size ^ 2 + 2) * 2 ^ (π.deg + 4 * cnfMaxLen cnf) :=
          Nat.add_le_add (le_trans hmul_rs0 (Nat.mul_le_mul_left _ hhalf1)) hextra_fin
      _ = (n + 1) ^ 2 * (2 * π.size ^ 2 + 2) * 2 ^ (π.deg + 4 * cnfMaxLen cnf) := by ring
      _ ≤ (n + 1) ^ 2 * (2 * π.size ^ 2 + 2) * 2 ^ (π.deg + 4 * cnfMaxLen cnf) + 1 :=
          Nat.le_add_right _ 1

/-- **Bidirectional `{±1} ↔ {0, 1}` `SoS` Basis Equivalence (`fourierSoS_equiv_realSoS`, Sokolov
*STOC* '20 Lemma 3.7 / Remark 3.8):** Over `ℝ`, for every CNF `cnf : CNF n`:
1. `{0, 1} → {±1}`: every `RealSoSRefutation (cnf.map (clausePoly ℝ))` compiles to a
   `FourierSoSProof ℝ (cnf.map (mlClause ℝ)) []` of degree `≤ π.deg` and size
   `≤ realSoSSize π * 2 ^ π.deg`.
2. `{±1} → {0, 1}`: every `FourierSoSProof ℝ (cnf.map (mlClause ℝ)) []` compiles to a
   `RealSoSRefutation (cnf.map (clausePoly ℝ))` of degree `≤ π.deg + cnfMaxLen cnf` and size
   `≤ (n + 1) ^ 2 * (2 * π.size ^ 2 + 2) * 2 ^ (π.deg + 4 * cnfMaxLen cnf) + 1` (and degree
   `≤ π.deg` when every clause has duplicate-free variables). -/
theorem fourierSoS_equiv_realSoS {n : Nat} (cnf : CNF n) :
    (∀ π : RealSoSRefutation (cnf.map (clausePoly ℝ)),
      ∃ π' : FourierSoSProof ℝ (cnf.map (mlClause ℝ)) [],
        π'.deg ≤ π.deg ∧ π'.redDeg ≤ π.deg ∧ π'.size ≤ realSoSSize π * 2 ^ π.deg) ∧
    (∀ π : FourierSoSProof ℝ (cnf.map (mlClause ℝ)) [],
      ∃ π' : RealSoSRefutation (cnf.map (clausePoly ℝ)),
        π'.deg ≤ π.deg + cnfMaxLen cnf ∧
        realSoSSize π' ≤
          (n + 1) ^ 2 * (2 * π.size ^ 2 + 2) * 2 ^ (π.deg + 4 * cnfMaxLen cnf) + 1) :=
  ⟨fun π => bool_to_fourier_sos_cnf_switch π, fun π => fourier_to_bool_sos_cnf_switch π⟩

end ReverseSoSBasisSwitch

end PNP.FourierBasisReverseSwitchCore
