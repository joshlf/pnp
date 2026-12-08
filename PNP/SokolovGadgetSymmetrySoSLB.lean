/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FourierBasisQuadRepProofCore
import PNP.GrigorievPositivstellensatzAndCharSep

/-!
# Sokolov Gadget-Symmetry `{±1}` SoS & PCR Lower Bounds (`Theorem 1.1`, `Theorem 4.4`)

Formalizes the core `{±1}` Sum-of-Squares (`SOS_{±1}`) and `{±1}` Polynomial Calculus (`PCR^F_{±1}`)
lower-bound architecture from Sokolov (*STOC* 2020, §§3–4 & App. A.2,
`doi:10.1145/3357713.3384288`):

1. **Reverse `{±1} → {0, 1}` `SoS` Bridge (§1, `Lemma 3.7` / `Remark 3.8`):**
   - `fourierMLToMv_mul_sub`, `fourierSoS_to_fourierPsatz`, and
     `fourierSoS_to_fourierPsatz_squarefree`, compiling `FourierSoSProof F (eqs.map mvToFourierML) []`
     into `PsatzRefutation F (fourierBools F n) eqs` over any ordered field (while the full
     `RealSoSRefutation` reverse switch lives alongside `PCR` basis switching in the separation
     atlas).
2. **`{±1}` Berkholz Simulation (`§2`, `Theorem 4.4`):**
   - Constructive backward weight-propagation compiler `berkholz_fourier_pcr_to_sos` from
     `FourierPCRMLProof F axioms` (`size = S, deg = d`) to `FourierSoSProof F axioms []` of
     degree `≤ 2d`, reduced degree `≤ 2d`, and size `≤ 2 * S ^ 2 + 1` over any ordered field.
3. **`{±1}` Gluing & Reduced-Degree Drop (`§3`, `Lemma 3.1` & `Corollary 3.2`):**
   - Idempotent gluing `sos_glue_var_redDeg` (`redDeg ≤ r + 2`) and variable-restriction
     reduced-degree control `sos_redDeg_drop_le_three`.
4. **Compliant Gadgets, Swap-Symmetrization, & Symmetry Lifting (`§4`, `Theorems 4.1–4.2`, `Cor. 4.3`):**
   - `SymmGadget`, `IsCompliantGadget`, `maj3_isCompliant`, `not_parity3_isCompliant`,
     block-lifted `{±1}` systems, `evenPart`/`oddPart` quadratic cross-term cancellation, adaptive
     collapse `sokolov_thm_4_1`, exponential lower bound `sokolov_thm_4_2` (`exp(Ω((d₁ - d₀)² / n))`)
     for `SOS_{±1}`, and `sokolov_cor_4_3` for `PCR^ℝ_{±1}`.
5. **Tseitin ∘ `MAJ_3` Exponential Separation & `𝔽₂` Characteristic Contrast (§5):**
   - Bridges `PNP.GrigorievPositivstellensatzAndCharSep` to prove `exp(Ω(n))` `SOS_{±1}` and
     `PCR^ℝ_{±1}` lower bounds for explicit expander Tseitin lifted by `maj3`.

## References

- Dmitry Sokolov (*STOC* '20, `doi:10.1145/3357713.3384288`).
- Christoph Berkholz (*STACS* '18, `doi:10.4230/LIPIcs.STACS.2018.11`).
- Albert Atserias and Tuomas Hakoniemi (*SICOMP* '21).
-/

set_option autoImplicit false

namespace PNP.SokolovGadgetSymmetrySoSLB

open Classical in
attribute [local instance] Classical.propDecidable

open Finset BigOperators
open PNP.PigeonholeTreeResolution hiding Word
open PNP.AlgebraicProofCore (polySize polyDeg polySize_sum_le polySize_C_le)
open PNP.GrigorievPositivstellensatzAndCharSep (PsatzRefutation
  grigoriev_explicit_tseitin_sos_degree_lb ns_f2_not_simulated_by_sos_or_charNe2_pc)
open PNP.GrigorievLinearNSAndPCLowerBound (fourierBools
  explicitTseitinGraph explicit_grigorievHyp numE_pos_of_connected)
open PNP.GrigorievTseitinFourierCosetCore (fourierEdgePoly fourierVertexPoly tseitinFourierSys)
open PNP.AlekhnovichRazborovTseitinWidthLB (explicit_mgt_tseitin_dagRes_exp_lb)
open PNP.DAGResolutionWidthSize (TseitinGraph incEdges totalCharge tseitinCNF)
open PNP.FourierBasisQuadRepProofCore
open PNP.FourierBasisQuadRepProofCore.FourierMLPoly

/-! ## Section 1: Reverse `{±1} → {0, 1}` Basis Switching & `PsatzRefutation` Bridge -/

section ReverseBasisSwitch

private theorem polyDeg_add_le' {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p + q) ≤ max (polyDeg p) (polyDeg q) :=
  MvPolynomial.totalDegree_add p q

private theorem polyDeg_sub_le' {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p - q) ≤ max (polyDeg p) (polyDeg q) := by
  rw [sub_eq_add_neg]; exact le_trans (MvPolynomial.totalDegree_add p (-q)) (by simp [polyDeg])

private theorem polyDeg_mul_le' {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p * q) ≤ polyDeg p + polyDeg q :=
  MvPolynomial.totalDegree_mul p q

private theorem polyDeg_C_eq_zero' {R : Type} [CommRing R] {n : Nat} (r : R) :
    polyDeg (MvPolynomial.C r : MvPolynomial (Fin n) R) = 0 := by
  simp [polyDeg]

private theorem polyDeg_neg' {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : polyDeg (-p) = polyDeg p := by
  simp [polyDeg]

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

private theorem prod_X_eq_monomial' {R : Type} [CommRing R] {n : Nat} (S : Finset (Fin n)) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) R)) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
  induction S using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← pow_one (MvPolynomial.X i),
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]

private theorem prod_X_mul_eq {R : Type} [CommRing R] {n : Nat} (S T : Finset (Fin n)) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) R)) * (∏ i ∈ T, MvPolynomial.X i) =
      (∏ i ∈ symmDiff S T, MvPolynomial.X i) * (∏ i ∈ S ∩ T, MvPolynomial.X i ^ 2) := by
  have hS : S = (S \ T) ∪ (S ∩ T) := by
    ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hT : T = (T \ S) ∪ (S ∩ T) := by
    ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hd1 : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd2 : Disjoint (T \ S) (S ∩ T) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hd3 : Disjoint (S \ T) (T \ S) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  conv_lhs => arg 1; rw [hS]
  conv_lhs => arg 2; rw [hT]
  rw [Finset.prod_union hd1, Finset.prod_union hd2, Finset.symmDiff_def, Finset.prod_union hd3]
  have hsq : (∏ i ∈ S ∩ T, (MvPolynomial.X i : MvPolynomial (Fin n) R)) *
      (∏ i ∈ S ∩ T, MvPolynomial.X i) = ∏ i ∈ S ∩ T, MvPolynomial.X i ^ 2 := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => (pow_two _).symm
  calc ((∏ i ∈ S \ T, MvPolynomial.X i) * ∏ i ∈ S ∩ T, MvPolynomial.X i) *
          ((∏ i ∈ T \ S, MvPolynomial.X i) * ∏ i ∈ S ∩ T, MvPolynomial.X i)
      = ((∏ i ∈ S \ T, MvPolynomial.X i) * ∏ i ∈ T \ S, MvPolynomial.X i) *
          ((∏ i ∈ S ∩ T, MvPolynomial.X i) * ∏ i ∈ S ∩ T, MvPolynomial.X i) := by ring
    _ = _ := by rw [hsq]

private theorem card_symmDiff_add_two_inter {α : Type} [DecidableEq α] (S T : Finset α) :
    (symmDiff S T).card + 2 * (S ∩ T).card = S.card + T.card := by
  have h1 := Finset.card_sdiff_add_card_inter S T
  have h2 := Finset.card_sdiff_add_card_inter T S
  have h3 : (symmDiff S T).card = (S \ T).card + (T \ S).card := by
    rw [Finset.symmDiff_def]
    exact Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1)
  have h4 : (T ∩ S).card = (S ∩ T).card := by rw [Finset.inter_comm]
  omega

private theorem prod_X_sq_sub_one_decomp {R : Type} [CommRing R] {n : Nat} (K : Finset (Fin n)) :
    ∃ bs : Fin n → MvPolynomial (Fin n) R,
      (∀ i, (i ∉ K → bs i = 0) ∧ (bs i = 0 ∨ polyDeg (bs i) + 2 ≤ 2 * K.card) ∧
        polySize (bs i) ≤ 1) ∧
      (∏ i ∈ K, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ 2) - 1 =
        ∑ i : Fin n, bs i * (MvPolynomial.X i ^ 2 - 1) := by
  induction K using Finset.induction_on with
  | empty =>
      refine ⟨fun _ => 0, fun _ => ⟨fun _ => rfl, Or.inl rfl, by simp [polySize]⟩, by simp⟩
  | @insert j K' hj ih =>
      obtain ⟨bs, hbs, hid⟩ := ih
      let bs' : Fin n → MvPolynomial (Fin n) R := fun i =>
        if i = j then 1 else MvPolynomial.X j ^ 2 * bs i
      refine ⟨bs', fun i => ?_, ?_⟩
      · dsimp only [bs']
        split_ifs with heq
        · subst heq
          refine ⟨fun hnot => absurd (Finset.mem_insert_self i K') hnot, Or.inr ?_, ?_⟩
          · rw [polyDeg, MvPolynomial.totalDegree_one, Finset.card_insert_of_notMem hj]; omega
          · rw [← MvPolynomial.C_1]; exact polySize_C_le 1
        · obtain ⟨hnot, hdeg, hsz⟩ := hbs i
          refine ⟨fun hnin => by
              have : i ∉ K' := fun hk => hnin (Finset.mem_insert_of_mem hk)
              simp [hnot this], ?_, ?_⟩
          · rcases hdeg with h0 | hd
            · exact Or.inl (by simp [h0])
            · right
              have hx2 : polyDeg (MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) R) ≤ 2 := by
                rw [pow_two]; exact le_trans (polyDeg_mul_le' _ _)
                  (Nat.add_le_add (PNP.AlgebraicProofCore.polyDeg_X_le j)
                    (PNP.AlgebraicProofCore.polyDeg_X_le j))
              have hmul := polyDeg_mul_le' (MvPolynomial.X j ^ 2) (bs i)
              rw [Finset.card_insert_of_notMem hj]; omega
          · rw [MvPolynomial.X_pow_eq_monomial]
            exact le_trans (polySize_monomial_mul_le' _ _ _) hsz
      · rw [Finset.prod_insert hj]
        have hid' : (∏ i ∈ K', (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ 2) =
            1 + ∑ i : Fin n, bs i * (MvPolynomial.X i ^ 2 - 1) := by
          rw [← hid]; ring
        have hbj : bs j = 0 := (hbs j).1 hj
        have hsum_split : ∑ i : Fin n, bs' i * (MvPolynomial.X i ^ 2 - 1) =
            (MvPolynomial.X j ^ 2 - 1) +
              MvPolynomial.X j ^ 2 * ∑ i : Fin n, bs i * (MvPolynomial.X i ^ 2 - 1) := by
          rw [Finset.mul_sum]
          have hstep : ∀ i : Fin n, bs' i * (MvPolynomial.X i ^ 2 - 1) =
              (if i = j then MvPolynomial.X j ^ 2 - 1 else 0) +
                MvPolynomial.X j ^ 2 * (bs i * (MvPolynomial.X i ^ 2 - 1)) := fun i => by
            dsimp only [bs']; split_ifs with hi
            · subst hi; simp [hbj]
            · simp [mul_assoc]
          have hite_j : (∑ i : Fin n, if i = j then (MvPolynomial.X j ^ 2 - 1 : MvPolynomial (Fin n) R)
              else 0) = MvPolynomial.X j ^ 2 - 1 := by
            rw [Finset.sum_ite_eq']; simp
          calc ∑ i : Fin n, bs' i * (MvPolynomial.X i ^ 2 - 1)
              = (∑ i : Fin n, if i = j then MvPolynomial.X j ^ 2 - 1 else 0) +
                  ∑ i : Fin n, MvPolynomial.X j ^ 2 * (bs i * (MvPolynomial.X i ^ 2 - 1)) := by
                  simp_rw [hstep, Finset.sum_add_distrib]
            _ = (MvPolynomial.X j ^ 2 - 1) +
                  ∑ i : Fin n, MvPolynomial.X j ^ 2 * (bs i * (MvPolynomial.X i ^ 2 - 1)) := by
                  rw [hite_j]
        rw [hsum_split, hid']; ring

/-- Ideal-quotient error expansion for lifting `p * q` via `fourierMLToMv F n`:
`L(p) * L(q) - L(p * q) = ∑ i, bs i * (X_i^2 - 1)` where each `bs i` has `polySize ≤ p.msize * q.msize`
and `polyDeg + 2 ≤ p.deg + q.deg` whenever nonzero. -/
theorem fourierMLToMv_mul_sub {R : Type} [CommRing R] {n : Nat} (p q : FourierMLPoly R n) :
    ∃ bs : Fin n → MvPolynomial (Fin n) R,
      (∀ i, (bs i = 0 ∨ polyDeg (bs i) + 2 ≤ p.deg + q.deg) ∧ polySize (bs i) ≤ p.msize * q.msize) ∧
      fourierMLToMv R n p * fourierMLToMv R n q - fourierMLToMv R n (p * q) =
        ∑ i : Fin n, bs i * (MvPolynomial.X i ^ 2 - 1) := by
  have hterm : ∀ S T : Finset (Fin n),
      ∃ bt : Fin n → MvPolynomial (Fin n) R,
        (S ∈ p.supp → T ∈ q.supp →
          (∀ i, (bt i = 0 ∨ polyDeg (bt i) + 2 ≤ p.deg + q.deg) ∧ polySize (bt i) ≤ 1) ∧
          MvPolynomial.C (p.coeff S * q.coeff T) *
              ((∏ i ∈ S, MvPolynomial.X i) * (∏ i ∈ T, MvPolynomial.X i) -
                ∏ i ∈ symmDiff S T, MvPolynomial.X i) =
            ∑ i : Fin n, bt i * (MvPolynomial.X i ^ 2 - 1)) := by
    intro S T
    by_cases hST : S ∈ p.supp ∧ T ∈ q.supp
    · obtain ⟨hS, hT⟩ := hST
      obtain ⟨bsK, hbsK, hidK⟩ := prod_X_sq_sub_one_decomp (R := R) (S ∩ T)
      let μ : Fin n →₀ Nat := ∑ i ∈ symmDiff S T, Finsupp.single i 1
      let mult : MvPolynomial (Fin n) R := MvPolynomial.monomial μ (p.coeff S * q.coeff T)
      have hmult_eq : MvPolynomial.C (p.coeff S * q.coeff T) *
          (∏ i ∈ symmDiff S T, (MvPolynomial.X i : MvPolynomial (Fin n) R)) = mult := by
        rw [prod_X_eq_monomial', MvPolynomial.C_mul_monomial, mul_one]
      have hμ_deg : polyDeg mult ≤ (symmDiff S T).card := by
        dsimp only [mult, polyDeg, μ]
        refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
        clear * -; induction symmDiff S T using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
            rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
              Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_single_index rfl]
            dsimp only [id_eq] at ih ⊢; omega
      have hS_le : S.card ≤ p.deg := Finset.le_sup hS
      have hT_le : T.card ≤ q.deg := Finset.le_sup hT
      have hcard := card_symmDiff_add_two_inter S T
      refine ⟨fun i => mult * bsK i, fun _ _ => ⟨fun i => ?_, ?_⟩⟩
      · refine ⟨?_, le_trans (polySize_monomial_mul_le' _ _ _) (hbsK i).2.2⟩
        rcases (hbsK i).2.1 with h0 | hd
        · exact Or.inl (by simp [h0])
        · right; dsimp only
          have hdm : polyDeg (mult * bsK i) ≤ polyDeg mult + polyDeg (bsK i) :=
            polyDeg_mul_le' mult (bsK i)
          omega
      · calc MvPolynomial.C (p.coeff S * q.coeff T) *
                ((∏ i ∈ S, MvPolynomial.X i) * (∏ i ∈ T, MvPolynomial.X i) -
                  ∏ i ∈ symmDiff S T, MvPolynomial.X i)
            = mult * ((∏ i ∈ S ∩ T, MvPolynomial.X i ^ 2) - 1) := by
                rw [prod_X_mul_eq, ← hmult_eq]; ring
          _ = mult * ∑ i : Fin n, bsK i * (MvPolynomial.X i ^ 2 - 1) := by rw [hidK]
          _ = ∑ i : Fin n, (mult * bsK i) * (MvPolynomial.X i ^ 2 - 1) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    · exact ⟨fun _ => 0, fun hS hT => absurd ⟨hS, hT⟩ hST⟩
  choose bt hbt using hterm
  let B : Fin n → MvPolynomial (Fin n) R := fun i =>
    ∑ S ∈ p.supp, ∑ T ∈ q.supp, bt S T i
  have hp_sub : fourierMLToMv R n p =
      ∑ S ∈ p.supp, MvPolynomial.C (p.coeff S) * ∏ i ∈ S, MvPolynomial.X i := by
    dsimp only [fourierMLToMv, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finset.sum_subset (Finset.subset_univ p.supp)]
    intro S _ hnin
    have h0 : p.coeff S = 0 := by by_contra hnz; exact hnin (mem_supp_iff.mpr hnz)
    simp [h0]
  have hq_sub : fourierMLToMv R n q =
      ∑ T ∈ q.supp, MvPolynomial.C (q.coeff T) * ∏ i ∈ T, MvPolynomial.X i := by
    dsimp only [fourierMLToMv, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finset.sum_subset (Finset.subset_univ q.supp)]
    intro T _ hnin
    have h0 : q.coeff T = 0 := by by_contra hnz; exact hnin (mem_supp_iff.mpr hnz)
    simp [h0]
  have hmul_sub : fourierMLToMv R n (p * q) =
      ∑ S ∈ p.supp, ∑ T ∈ q.supp, MvPolynomial.C (p.coeff S * q.coeff T) *
        ∏ i ∈ symmDiff S T, MvPolynomial.X i := by
    dsimp only [fourierMLToMv, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [mul_coeff, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hrew : ∀ S : Finset (Fin n),
        (∑ U : Finset (Fin n),
          MvPolynomial.C (p.coeff S * q.coeff (symmDiff S U)) * ∏ i ∈ U, MvPolynomial.X i) =
        ∑ T : Finset (Fin n),
          MvPolynomial.C (p.coeff S * q.coeff T) * ∏ i ∈ symmDiff S T, MvPolynomial.X i := fun S => by
      let e : Finset (Fin n) ≃ Finset (Fin n) :=
        { toFun := fun U => symmDiff S U, invFun := fun T => symmDiff S T
          left_inv := fun U => by ext i; by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ U <;> simp [h2]
          right_inv := fun T => by ext i; by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp [h2] }
      refine Fintype.sum_equiv e _ _ fun U => ?_
      dsimp only [e, Equiv.coe_fn_mk]
      have hss : symmDiff S (symmDiff S U) = U := by
        ext i; by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ U <;> simp [h2]
      rw [hss]
    simp_rw [hrew]
    rw [← Finset.sum_subset (Finset.subset_univ p.supp) (fun S _ hnin => by
      have h0 : p.coeff S = 0 := by by_contra hnz; exact hnin (mem_supp_iff.mpr hnz)
      simp [h0])]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ q.supp) (fun T _ hnin => by
      have h0 : q.coeff T = 0 := by by_contra hnz; exact hnin (mem_supp_iff.mpr hnz)
      simp [h0])]
  refine ⟨B, fun i => ?_, ?_⟩
  · have hdeg_step : ∀ (A : Finset (Finset (Fin n))) (f : Finset (Fin n) → MvPolynomial (Fin n) R),
        (∀ x ∈ A, f x = 0 ∨ polyDeg (f x) + 2 ≤ p.deg + q.deg) →
        (∑ x ∈ A, f x) = 0 ∨ polyDeg (∑ x ∈ A, f x) + 2 ≤ p.deg + q.deg := by
      intro A f hf
      induction A using Finset.induction_on with
      | empty => exact Or.inl rfl
      | @insert x s hx ih =>
          rw [Finset.sum_insert hx]
          have ih' := ih fun y hy => hf y (Finset.mem_insert_of_mem hy)
          rcases hf x (Finset.mem_insert_self x s) with h0 | hdx
          · rw [h0, zero_add]; exact ih'
          · rcases ih' with hs0 | hds
            · right; rw [hs0, add_zero]; exact hdx
            · right; have := polyDeg_add_le' (f x) (∑ y ∈ s, f y); omega
    dsimp only [B]
    refine ⟨?_, ?_⟩
    · refine hdeg_step p.supp _ fun S hS => ?_
      refine hdeg_step q.supp _ fun T hT => (hbt S T hS hT).1 i |>.1
    · refine le_trans (polySize_sum_le p.supp _) ?_
      calc ∑ S ∈ p.supp, polySize (∑ T ∈ q.supp, bt S T i)
          ≤ ∑ S ∈ p.supp, ∑ T ∈ q.supp, polySize (bt S T i) :=
            Finset.sum_le_sum fun S _ => polySize_sum_le q.supp _
        _ ≤ ∑ S ∈ p.supp, ∑ T ∈ q.supp, 1 :=
            Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun T hT => (hbt S T hS hT).1 i |>.2
        _ = p.msize * q.msize := by simp [msize]
  · rw [hp_sub, hq_sub, hmul_sub, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc ∑ S ∈ p.supp, ∑ T ∈ q.supp,
            ((MvPolynomial.C (p.coeff S) * ∏ i ∈ S, MvPolynomial.X i) *
              (MvPolynomial.C (q.coeff T) * ∏ i ∈ T, MvPolynomial.X i) -
              MvPolynomial.C (p.coeff S * q.coeff T) * ∏ i ∈ symmDiff S T, MvPolynomial.X i)
        = ∑ S ∈ p.supp, ∑ T ∈ q.supp, ∑ i : Fin n, bt S T i * (MvPolynomial.X i ^ 2 - 1) := by
            refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T hT => ?_
            have hid := (hbt S T hS hT).2
            rw [← hid]; simp only [map_mul]; ring
      _ = ∑ i : Fin n, (∑ S ∈ p.supp, ∑ T ∈ q.supp, bt S T i) * (MvPolynomial.X i ^ 2 - 1) := by
            simp_rw [Finset.sum_comm (s := q.supp)]; rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _ = ∑ i : Fin n, B i * (MvPolynomial.X i ^ 2 - 1) := rfl

private theorem foldl_max_le_iff_sokolov {α : Type} (xs : List α) (f : α → Nat) (B : Nat) :
    (xs.map f).foldl max 0 ≤ B ↔ ∀ x ∈ xs, f x ≤ B := by
  suffices h : ∀ init : Nat, (xs.map f).foldl max init ≤ B ↔ init ≤ B ∧ ∀ x ∈ xs, f x ≤ B by
    simpa [Nat.zero_le] using h 0
  induction xs with
  | nil => intro init; simp
  | cons x rest ih =>
      intro init; simp only [List.map_cons, List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [ih (max init (f x)), Nat.max_le]; tauto

private theorem list_sum_bool_terms_polyDeg {F : Type} [Field F] {n : Nat} (B : Nat)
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

private theorem list_sum_bool_terms_sum {R : Type} [CommRing R] {n : Nat}
    (ts : List (Fin n → MvPolynomial (Fin n) R)) :
    (ts.map fun b => ∑ i : Fin n, b i * (MvPolynomial.X i ^ 2 - 1)).sum =
      ∑ i : Fin n, (ts.map fun b => b i).sum * (MvPolynomial.X i ^ 2 - 1) := by
  induction ts with
  | nil => simp
  | cons b rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul, Finset.sum_add_distrib]

/-- Compile any `{±1}` `FourierSoSProof` of `eqs_mv.map (mvToFourierML F n)` into a static
`PsatzRefutation F (fourierBools F n) eqs_mv` over any ordered field `[Field F] [LinearOrder F]
[IsStrictOrderedRing F]`. -/
theorem fourierSoS_to_fourierPsatz {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : Nat} (eqs_mv : List (MvPolynomial (Fin n) F))
    (π : FourierSoSProof F (eqs_mv.map (mvToFourierML F n)) [])
    (B : Nat) (hπ : π.deg ≤ B)
    (heqB : ∀ j (_hj : j < eqs_mv.length), mvToFourierML F n eqs_mv[j] ≠ 0 →
      ∀ t ∈ π.eqTerms, t.1 = j → t.2.deg + polyDeg eqs_mv[j] ≤ B) :
    ∃ π' : PsatzRefutation F (fourierBools F n) eqs_mv, π'.deg ≤ B := by
  let L := fourierMLToMv F n
  let mlEqs := eqs_mv.map (mvToFourierML F n)
  let eqValidTerms : List (Nat × FourierMLPoly F n) :=
    π.eqTerms.filter fun t => decide (mlEqs.getD t.1 0 ≠ 0)
  have hdrop_eqSum : (eqValidTerms.map fun t => t.2 * mlEqs.getD t.1 0).sum =
      (π.eqTerms.map fun t => t.2 * mlEqs.getD t.1 0).sum := by
    dsimp only [eqValidTerms]
    suffices h : ∀ ts : List (Nat × FourierMLPoly F n),
        ((ts.filter fun t => decide (mlEqs.getD t.1 0 ≠ 0)).map fun t => t.2 * mlEqs.getD t.1 0).sum =
          (ts.map fun t => t.2 * mlEqs.getD t.1 0).sum from h π.eqTerms
    intro ts; induction ts with
    | nil => simp
    | cons t rest ih =>
        rw [List.filter_cons]
        split_ifs with hdec
        · simp only [List.map_cons, List.sum_cons, ih]
        · have hz : mlEqs.getD t.1 0 = 0 := by
            simp only [decide_eq_true_eq, not_not] at hdec
            exact hdec
          rw [List.map_cons, List.sum_cons, hz, mul_zero, zero_add, ih]
  let axPolys : List (MvPolynomial (Fin n) F) :=
    (List.finRange eqs_mv.length).map fun j =>
      ((eqValidTerms.filter fun t => decide (t.1 = j.val)).map fun t => L t.2).sum
  have haxLen : axPolys.length = eqs_mv.length := by simp [axPolys]
  have heqValid_lt : ∀ t ∈ eqValidTerms, t.1 < eqs_mv.length := fun t ht => by
    have hmem := (List.mem_filter.mp ht).1
    have hlt := π.eqValid t hmem
    simpa [mlEqs] using hlt
  have hax_eq_sum :
      (∑ j : Fin eqs_mv.length,
        (axPolys[j.val]'(by rw [haxLen]; exact j.isLt)) * eqs_mv[j.val]) =
      (eqValidTerms.map fun t => L t.2 * eqs_mv.getD t.1 0).sum := by
    have hsum_filt : ∀ (ts : List (Nat × FourierMLPoly F n)),
        (∀ t ∈ ts, t.1 < eqs_mv.length) →
        (∑ j : Fin eqs_mv.length,
          ((ts.filter fun t => decide (t.1 = j.val)).map fun t => L t.2).sum * eqs_mv[j.val]) =
        (ts.map fun t => L t.2 * eqs_mv.getD t.1 0).sum := fun ts hts => by
      induction ts with
      | nil => simp
      | cons t rest ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [← ih (fun u hu => hts u (List.mem_cons_of_mem _ hu))]
          have hlt := hts t List.mem_cons_self
          have hget : eqs_mv.getD t.1 0 = eqs_mv[t.1] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          rw [hget]
          have hfilt_cons : ∀ j : Fin eqs_mv.length,
              (((t :: rest).filter fun x => decide (x.1 = j.val)).map fun x => L x.2).sum * eqs_mv[j.val] =
              (if j.val = t.1 then L t.2 * eqs_mv[j.val] else 0) +
                ((rest.filter fun x => decide (x.1 = j.val)).map fun x => L x.2).sum * eqs_mv[j.val] := by
            intro j; rw [List.filter_cons]; by_cases hj : j.val = t.1
            · have hdec : decide (t.1 = j.val) = true := decide_eq_true hj.symm
              simp [hj, add_mul]
            · have hdec : decide (t.1 = j.val) = false := decide_eq_false (fun h => hj h.symm)
              simp [hdec, hj]
          have hsplit : (∑ j : Fin eqs_mv.length,
              if j.val = t.1 then L t.2 * eqs_mv[j.val] else 0) = L t.2 * eqs_mv[t.1] := by
            rw [Finset.sum_eq_single ⟨t.1, hlt⟩]
            · simp
            · intro j _ hjne; have hne : j.val ≠ t.1 := fun h => hjne (Fin.ext h); simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hfilt_cons, Finset.sum_add_distrib, hsplit]
    have hcongr : (∑ j : Fin eqs_mv.length,
        (axPolys[j.val]'(by rw [haxLen]; exact j.isLt)) * eqs_mv[j.val]) =
        ∑ j : Fin eqs_mv.length,
          ((eqValidTerms.filter fun t => decide (t.1 = j.val)).map fun t => L t.2).sum * eqs_mv[j.val] :=
      Finset.sum_congr rfl fun j _ => by simp [axPolys]
    rw [hcongr]
    exact hsum_filt eqValidTerms heqValid_lt
  have heqTerm_err : ∀ t,
      ∃ bt : Fin n → MvPolynomial (Fin n) F,
        (t ∈ eqValidTerms →
          (∀ i, bt i = 0 ∨ polyDeg (bt i) + 2 ≤ B) ∧
          L t.2 * eqs_mv.getD t.1 0 - L (t.2 * mlEqs.getD t.1 0) =
            ∑ i : Fin n, bt i * (MvPolynomial.X i ^ 2 - 1)) := by
    intro t
    by_cases ht : t ∈ eqValidTerms
    · have hmem := (List.mem_filter.mp ht).1
      have hnz : mlEqs.getD t.1 0 ≠ 0 := by simpa using (List.mem_filter.mp ht).2
      have hlt := heqValid_lt t ht
      have hget_mv : eqs_mv.getD t.1 0 = eqs_mv[t.1] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      have hget_ml : mlEqs.getD t.1 0 = mvToFourierML F n eqs_mv[t.1] := by
        dsimp only [mlEqs]; rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
      have hnz' : mvToFourierML F n eqs_mv[t.1] ≠ 0 := by rwa [← hget_ml]
      have hB_term : t.2.deg + polyDeg eqs_mv[t.1] ≤ B := heqB t.1 hlt hnz' t hmem rfl
      have hπd := ((π.deg_le_iff B).mp hπ).1 t hmem
      change t.2.deg + (mlEqs.getD t.1 0).deg ≤ B at hπd
      obtain ⟨r, hr, hrid⟩ := mvPolynomial_sub_fourierMLToMv_ideal eqs_mv[t.1]
      obtain ⟨bs, hbs, hbsid⟩ := fourierMLToMv_mul_sub t.2 (mlEqs.getD t.1 0)
      refine ⟨fun i => L t.2 * r i + bs i, fun _ => ⟨fun i => ?_, ?_⟩⟩
      · dsimp only
        have hLt2 : polyDeg (L t.2) ≤ t.2.deg := polyDeg_fourierMLToMv_le t.2
        have h1 : L t.2 * r i = 0 ∨ polyDeg (L t.2 * r i) + 2 ≤ B := by
          rcases hr i with hr0 | hrd
          · exact Or.inl (by simp [hr0])
          · right; have hdm : polyDeg (L t.2 * r i) ≤ polyDeg (L t.2) + polyDeg (r i) :=
              polyDeg_mul_le' _ _; omega
        have h2 : bs i = 0 ∨ polyDeg (bs i) + 2 ≤ B := by
          rcases (hbs i).1 with hb0 | hbd
          · exact Or.inl hb0
          · right; omega
        rcases h1 with h10 | hd1
        · rw [h10, zero_add]; exact h2
        · rcases h2 with h20 | hd2
          · right; rw [h20, add_zero]; exact hd1
          · right; have := polyDeg_add_le' (L t.2 * r i) (bs i); omega
      · rw [hget_mv]
        calc L t.2 * eqs_mv[t.1] - L (t.2 * mlEqs.getD t.1 0)
            = L t.2 * (eqs_mv[t.1] - L (mvToFourierML F n eqs_mv[t.1])) +
                (L t.2 * L (mlEqs.getD t.1 0) - L (t.2 * mlEqs.getD t.1 0)) := by
                rw [hget_ml]; ring
          _ = L t.2 * (∑ i : Fin n, r i * (MvPolynomial.X i ^ 2 - 1)) +
                ∑ i : Fin n, bs i * (MvPolynomial.X i ^ 2 - 1) := by rw [hrid, hbsid]
          _ = ∑ i : Fin n, (L t.2 * r i + bs i) * (MvPolynomial.X i ^ 2 - 1) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
    · exact ⟨fun _ => 0, fun h => absurd h ht⟩
  have hsqTerm_err : ∀ t : FourierSoSSqTerm F n,
      ∃ bt : Fin n → MvPolynomial (Fin n) F,
        (t ∈ π.sqTerms →
          (∀ i, bt i = 0 ∨ polyDeg (bt i) + 2 ≤ B) ∧
          MvPolynomial.C t.coeff * (L t.poly) ^ 2 - L (t.coeff • (t.poly ^ 2 * 1)) =
            ∑ i : Fin n, bt i * (MvPolynomial.X i ^ 2 - 1)) := by
    intro t
    by_cases ht : t ∈ π.sqTerms
    · have hπd := ((π.deg_le_iff B).mp hπ).2 t ht
      have hnone : t.ineqIdx = none := by
        cases hidx : t.ineqIdx with
        | none => rfl
        | some v => exact absurd (π.sqValid t ht v hidx) (by simp)
      dsimp only [ineqAt] at hπd
      rw [hnone] at hπd
      dsimp only at hπd
      rw [deg_one, add_zero] at hπd
      obtain ⟨bs, hbs, hbsid⟩ := fourierMLToMv_mul_sub t.poly t.poly
      refine ⟨fun i => MvPolynomial.C t.coeff * bs i, fun _ => ⟨fun i => ?_, ?_⟩⟩
      · dsimp only
        rcases (hbs i).1 with hb0 | hbd
        · exact Or.inl (by simp [hb0])
        · right
          have hdm : polyDeg (MvPolynomial.C t.coeff * bs i) ≤
              polyDeg (MvPolynomial.C t.coeff : MvPolynomial (Fin n) F) + polyDeg (bs i) :=
            polyDeg_mul_le' _ _
          rw [polyDeg_C_eq_zero', zero_add] at hdm; omega
      · rw [mul_one, map_smul, MvPolynomial.smul_eq_C_mul, pow_two, pow_two]
        calc MvPolynomial.C t.coeff * (L t.poly * L t.poly) -
                MvPolynomial.C t.coeff * L (t.poly * t.poly)
            = MvPolynomial.C t.coeff * (L t.poly * L t.poly - L (t.poly * t.poly)) := by ring
          _ = MvPolynomial.C t.coeff * ∑ i : Fin n, bs i * (MvPolynomial.X i ^ 2 - 1) := by rw [hbsid]
          _ = ∑ i : Fin n, (MvPolynomial.C t.coeff * bs i) * (MvPolynomial.X i ^ 2 - 1) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    · exact ⟨fun _ => 0, fun h => absurd h ht⟩
  let eqErrFn : Nat × FourierMLPoly F n → Fin n → MvPolynomial (Fin n) F := fun t =>
    (heqTerm_err t).choose
  let sqErrFn : FourierSoSSqTerm F n → Fin n → MvPolynomial (Fin n) F := fun t =>
    (hsqTerm_err t).choose
  let bEqList : List (Fin n → MvPolynomial (Fin n) F) := eqValidTerms.map eqErrFn
  let bSqList : List (Fin n → MvPolynomial (Fin n) F) := π.sqTerms.map sqErrFn
  let boolPolys : Fin n → MvPolynomial (Fin n) F := fun i =>
    -(((bEqList ++ bSqList).map fun b => b i).sum)
  have hbPolys_deg : ∀ i, boolPolys i = 0 ∨ polyDeg (boolPolys i) + 2 ≤ B := fun i => by
    have hsum := list_sum_bool_terms_polyDeg B (bEqList ++ bSqList) (fun b hb j => by
      rcases List.mem_append.mp hb with h1 | h2
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h1; exact ((heqTerm_err t).choose_spec ht).1 j
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2; exact ((hsqTerm_err t).choose_spec ht).1 j) i
    rcases hsum with h0 | hd
    · exact Or.inl (by dsimp only [boolPolys]; rw [h0, neg_zero])
    · right; dsimp only [boolPolys]; rw [polyDeg_neg']; exact hd
  have hsum_eq_err :
      (eqValidTerms.map fun t => L t.2 * eqs_mv.getD t.1 0).sum -
        L (eqValidTerms.map fun t => t.2 * mlEqs.getD t.1 0).sum =
      ∑ i : Fin n, (bEqList.map fun b => b i).sum * (MvPolynomial.X i ^ 2 - 1) := by
    rw [← list_sum_bool_terms_sum]
    suffices hl : ∀ ts : List (Nat × FourierMLPoly F n), (∀ t ∈ ts, t ∈ eqValidTerms) →
        (ts.map fun t => L t.2 * eqs_mv.getD t.1 0).sum -
          L (ts.map fun t => t.2 * mlEqs.getD t.1 0).sum =
        ((ts.map eqErrFn).map fun b => ∑ i : Fin n, b i * (MvPolynomial.X i ^ 2 - 1)).sum from
      hl eqValidTerms fun _ h => h
    intro ts hts; induction ts with
    | nil => simp
    | cons t rest ih =>
        have ih' := ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
        have htid := ((heqTerm_err t).choose_spec (hts t List.mem_cons_self)).2
        simp only [List.map_cons, List.sum_cons, map_add] at ih' ⊢
        calc (L t.2 * eqs_mv.getD t.1 0 + (rest.map fun x => L x.2 * eqs_mv.getD x.1 0).sum) -
                (L (t.2 * mlEqs.getD t.1 0) + L (rest.map fun x => x.2 * mlEqs.getD x.1 0).sum)
            = (L t.2 * eqs_mv.getD t.1 0 - L (t.2 * mlEqs.getD t.1 0)) +
                ((rest.map fun x => L x.2 * eqs_mv.getD x.1 0).sum -
                  L (rest.map fun x => x.2 * mlEqs.getD x.1 0).sum) := by ring
          _ = _ := by rw [← htid, ih']
  have hsum_sq_err :
      ((π.sqTerms.map fun t => (t.coeff, L t.poly)).map fun p =>
          MvPolynomial.C p.1 * p.2 ^ 2).sum -
        L (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 * 1)).sum =
      ∑ i : Fin n, (bSqList.map fun b => b i).sum * (MvPolynomial.X i ^ 2 - 1) := by
    rw [← list_sum_bool_terms_sum]
    suffices hl : ∀ ts : List (FourierSoSSqTerm F n), (∀ t ∈ ts, t ∈ π.sqTerms) →
        ((ts.map fun t => (t.coeff, L t.poly)).map fun p => MvPolynomial.C p.1 * p.2 ^ 2).sum -
          L (ts.map fun t => t.coeff • (t.poly ^ 2 * 1)).sum =
        ((ts.map sqErrFn).map fun b => ∑ i : Fin n, b i * (MvPolynomial.X i ^ 2 - 1)).sum from
      hl π.sqTerms fun _ h => h
    intro ts hts; induction ts with
    | nil => simp
    | cons t rest ih =>
        have ih' := ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
        have htid := ((hsqTerm_err t).choose_spec (hts t List.mem_cons_self)).2
        simp only [List.map_cons, List.sum_cons, map_add] at ih' ⊢
        calc (MvPolynomial.C t.coeff * L t.poly ^ 2 +
                  ((rest.map fun x => (x.coeff, L x.poly)).map fun p =>
                    MvPolynomial.C p.1 * p.2 ^ 2).sum) -
                (L (t.coeff • (t.poly ^ 2 * 1)) +
                  L (rest.map fun x => x.coeff • (x.poly ^ 2 * 1)).sum)
            = (MvPolynomial.C t.coeff * L t.poly ^ 2 - L (t.coeff • (t.poly ^ 2 * 1))) +
                (((rest.map fun x => (x.coeff, L x.poly)).map fun p =>
                    MvPolynomial.C p.1 * p.2 ^ 2).sum -
                  L (rest.map fun x => x.coeff • (x.poly ^ 2 * 1)).sum) := by ring
          _ = _ := by rw [← htid, ih']
  have hL_neg_one : L (-1 : FourierMLPoly F n) = -1 := by
    rw [map_neg]; congr 1
    dsimp only [L, fourierMLToMv, LinearMap.coe_mk, AddHom.coe_mk]; simp [one_coeff]
  have hsq_list_rew : (π.sqTerms.map fun t =>
      t.coeff • (t.poly ^ 2 *
        (match t.ineqIdx with
        | none => (1 : FourierMLPoly F n)
        | some v => ([] : List (FourierMLPoly F n)).getD v 0))) =
      π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 * 1) := by
    refine List.map_congr_left fun t ht => ?_
    cases hidx : t.ineqIdx with
    | none => rfl
    | some v => have := π.sqValid t ht v hidx; simp at this
  have hsum_all_neg1 : L (eqValidTerms.map fun t => t.2 * mlEqs.getD t.1 0).sum +
      L (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 * 1)).sum = -1 := by
    have h1 : (eqValidTerms.map fun t => t.2 * mlEqs.getD t.1 0).sum +
        (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 * 1)).sum = -1 := by
      rw [hdrop_eqSum, ← hsq_list_rew]; exact π.sum_eq_neg_one
    rw [← map_add, h1, hL_neg_one]
  let sqList := π.sqTerms.map fun t => (t.coeff, L t.poly)
  have hbool_id : (∑ i : Fin n, boolPolys i * fourierBools F n i) =
      -((∑ i : Fin n, (bEqList.map fun b => b i).sum * (MvPolynomial.X i ^ 2 - 1)) +
        ∑ i : Fin n, (bSqList.map fun b => b i).sum * (MvPolynomial.X i ^ 2 - 1)) := by
    dsimp only [boolPolys, fourierBools]
    simp_rw [List.map_append, List.sum_append, neg_mul, add_mul, Finset.sum_neg_distrib,
      Finset.sum_add_distrib]
  have hident : (sqList.map fun p => MvPolynomial.C p.1 * p.2 ^ 2).sum +
      (∑ j : Fin eqs_mv.length,
        (axPolys[j.val]'(by rw [haxLen]; exact j.isLt)) * eqs_mv[j.val]) +
      (∑ i : Fin n, boolPolys i * fourierBools F n i) = -1 := by
    rw [hax_eq_sum, hbool_id]
    have hs1 := hsum_eq_err
    have hs2 := hsum_sq_err
    have hsq_m : (sqList.map fun p => MvPolynomial.C p.1 * p.2 ^ 2) =
        π.sqTerms.map fun t => MvPolynomial.C t.coeff * L t.poly ^ 2 := by
      dsimp only [sqList]; rw [List.map_map]; rfl
    rw [hsq_m, ← hs1]
    have hs2' : (π.sqTerms.map fun t => MvPolynomial.C t.coeff * L t.poly ^ 2).sum -
        L (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 * 1)).sum =
        ∑ i : Fin n, (bSqList.map fun b => b i).sum * (MvPolynomial.X i ^ 2 - 1) := by
      have hsub : (π.sqTerms.map fun t => MvPolynomial.C t.coeff * L t.poly ^ 2) =
          (π.sqTerms.map fun t => (t.coeff, L t.poly)).map fun p => MvPolynomial.C p.1 * p.2 ^ 2 := by
        rw [List.map_map]; rfl
      rw [hsub]; exact hs2
    rw [← hs2', ← sub_eq_add_neg]
    calc ((π.sqTerms.map fun t => MvPolynomial.C t.coeff * L t.poly ^ 2).sum +
            (eqValidTerms.map fun t => L t.2 * eqs_mv.getD t.1 0).sum) -
          (((eqValidTerms.map fun t => L t.2 * eqs_mv.getD t.1 0).sum -
              L (eqValidTerms.map fun t => t.2 * mlEqs.getD t.1 0).sum) +
            ((π.sqTerms.map fun t => MvPolynomial.C t.coeff * L t.poly ^ 2).sum -
              L (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 * 1)).sum))
        = L (eqValidTerms.map fun t => t.2 * mlEqs.getD t.1 0).sum +
            L (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 * 1)).sum := by ring
      _ = -1 := hsum_all_neg1
  let π' : PsatzRefutation F (fourierBools F n) eqs_mv :=
    { sq := sqList
      sq_nonneg := fun p hp => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp; exact t.coeff_nonneg
      axPolys := axPolys
      axLen := haxLen
      boolPolys := boolPolys
      identity := hident }
  refine ⟨π', ?_⟩
  dsimp only [PsatzRefutation.deg, π']
  refine max_le ((foldl_max_le_iff_sokolov _ _ B).mpr fun p hp => ?_) (max_le ?_ ?_)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    have hπd := ((π.deg_le_iff B).mp hπ).2 t ht
    have hnone : t.ineqIdx = none := by
      cases hidx : t.ineqIdx with
      | none => rfl
      | some v => exact absurd (π.sqValid t ht v hidx) (by simp)
    dsimp only [ineqAt] at hπd
    rw [hnone] at hπd
    dsimp only at hπd
    rw [deg_one, add_zero] at hπd
    have hLt : polyDeg (L t.poly) ≤ t.poly.deg := polyDeg_fourierMLToMv_le t.poly
    dsimp only; omega
  · refine Finset.sup_le fun j _ => ?_
    split_ifs with h0
    · exact Nat.zero_le B
    · push Not at h0
      let axP := axPolys[j.val]'(by rw [haxLen]; exact j.isLt)
      have hax_eq : axP = ((eqValidTerms.filter fun t => decide (t.1 = j.val)).map fun t => L t.2).sum := by
        simp [axP, axPolys]
      have hnz : mvToFourierML F n eqs_mv[j.val] ≠ 0 := by
        intro hmlz; apply h0.1; change axP = 0; rw [hax_eq]
        have he : eqValidTerms.filter (fun t => decide (t.1 = j.val)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro t ht hdec
          have hjeq : t.1 = j.val := by simpa using hdec
          have hnz_ml : mlEqs.getD t.1 0 ≠ 0 := by simpa using (List.mem_filter.mp ht).2
          apply hnz_ml
          dsimp only [mlEqs]; rw [hjeq, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem j.isLt, Option.map_some, Option.getD_some]
          exact hmlz
        simp [he]
      have hsum_deg : ∀ ts : List (Nat × FourierMLPoly F n),
          (∀ t ∈ ts, t ∈ π.eqTerms ∧ t.1 = j.val) →
          (ts.map fun t => L t.2).sum = 0 ∨
            polyDeg ((ts.map fun t => L t.2).sum) + polyDeg eqs_mv[j.val] ≤ B := fun ts hts => by
        induction ts with
        | nil => exact Or.inl rfl
        | cons t rest ih =>
            have htm := hts t List.mem_cons_self
            have ih1 := ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
            have hdeg_t : polyDeg (L t.2) + polyDeg eqs_mv[j.val] ≤ B := by
              have hLt : polyDeg (L t.2) ≤ t.2.deg := polyDeg_fourierMLToMv_le t.2
              have htb := heqB j.val j.isLt hnz t htm.1 htm.2
              omega
            rw [List.map_cons, List.sum_cons]
            rcases ih1 with hr0 | hdr
            · right; rw [hr0, add_zero]; exact hdeg_t
            · right; have := polyDeg_add_le' (L t.2) ((rest.map fun x => L x.2).sum); omega
      have hres := hsum_deg (eqValidTerms.filter fun t => decide (t.1 = j.val)) fun t ht =>
        ⟨(List.mem_filter.mp (List.mem_filter.mp ht).1).1, by
          simpa using (List.mem_filter.mp ht).2⟩
      rcases hres with hsum0 | hsumd
      · exfalso; apply h0.1; change axP = 0; rw [hax_eq]; exact hsum0
      · change polyDeg axP + polyDeg eqs_mv[j.val] ≤ B; rw [hax_eq]; exact hsumd
  · refine Finset.sup_le fun i _ => ?_
    split_ifs with h0
    · exact Nat.zero_le B
    · rcases hbPolys_deg i with hb0 | hbd
      · exact absurd hb0 h0
      · have hfb : polyDeg (fourierBools F n i) ≤ 2 := by
          dsimp only [fourierBools]
          refine le_trans (polyDeg_sub_le' _ _) (max_le ?_ (by simp [polyDeg]))
          rw [pow_two]; exact le_trans (polyDeg_mul_le' _ _)
            (Nat.add_le_add (PNP.AlgebraicProofCore.polyDeg_X_le i)
              (PNP.AlgebraicProofCore.polyDeg_X_le i))
        omega

/-- Specialization of `fourierSoS_to_fourierPsatz` when every equality axiom `f` with
`mvToFourierML F n f ≠ 0` is degree-tight (`polyDeg f ≤ (mvToFourierML F n f).deg`): preserves
`π'.deg ≤ π.deg` identically. -/
theorem fourierSoS_to_fourierPsatz_squarefree
    {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}
    (eqs_mv : List (MvPolynomial (Fin n) F))
    (hsq : ∀ f ∈ eqs_mv, mvToFourierML F n f ≠ 0 → polyDeg f ≤ (mvToFourierML F n f).deg)
    (π : FourierSoSProof F (eqs_mv.map (mvToFourierML F n)) []) :
    ∃ π' : PsatzRefutation F (fourierBools F n) eqs_mv, π'.deg ≤ π.deg := by
  refine fourierSoS_to_fourierPsatz eqs_mv π π.deg le_rfl fun j hj hnz t ht htj => ?_
  have hπd := ((π.deg_le_iff π.deg).mp le_rfl).1 t ht
  have hml_get : (eqs_mv.map (mvToFourierML F n)).getD t.1 0 = mvToFourierML F n eqs_mv[j] := by
    rw [htj, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  have hf := hsq eqs_mv[j] (List.getElem_mem hj) hnz
  rw [hml_get] at hπd; omega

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

private theorem fourierMLPcLinesAux_len {R : Type} [CommRing R] {n : Nat}
    (ax : List (FourierMLPoly R n)) :
    ∀ ss acc, (fourierMLPcLinesAux ax acc ss).length = acc.length + ss.length
  | [], acc => by simp [fourierMLPcLinesAux]
  | _ :: ss, acc => by
      rw [fourierMLPcLinesAux, fourierMLPcLinesAux_len ax ss]; simp; omega

end ReverseBasisSwitch

/-! ## Section 2: `{±1}` Berkholz Simulation (`Theorem 4.4`) -/

section FourierBerkholzSimulation

private theorem list_getLast?_getElem_sokolov {α : Type} (xs : List α) (hne : xs ≠ []) (v : α)
    (hl : xs.getLast? = some v) :
    xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) = v := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
      cases rest with
      | nil => simpa using hl
      | cons y ys => simpa using ih (List.cons_ne_nil _ _) (by simpa using hl)

private theorem fourierMLPcLinesAux_getD_step {R : Type} [CommRing R] {n : Nat}
    (axioms : List (FourierMLPoly R n)) :
    ∀ (ss : List (FourierMLPCStep R n)) (acc : List (FourierMLPoly R n)) (k : Nat)
      (hlo : acc.length ≤ k) (hhi : k < acc.length + ss.length),
      let L := fourierMLPcLinesAux axioms acc ss
      L.getD k 0 = fourierMLPcEvalStep axioms (L.take k) (ss[k - acc.length]'(by omega)) := by
  have htail : ∀ (xs : List (FourierMLPCStep R n)) (a : List (FourierMLPoly R n)),
      ∃ tl, fourierMLPcLinesAux axioms a xs = a ++ tl := by
    intro xs; induction xs with
    | nil => intro a; exact ⟨[], by simp [fourierMLPcLinesAux]⟩
    | cons x rest ihx =>
        intro a
        obtain ⟨tl, htl⟩ := ihx (a ++ [fourierMLPcEvalStep axioms a x])
        exact ⟨fourierMLPcEvalStep axioms a x :: tl, by
          simpa [fourierMLPcLinesAux, List.append_assoc] using htl⟩
  intro ss; induction ss with
  | nil => intro acc k hlo hhi; simp at hhi; omega
  | cons s rest ih =>
      intro acc k hlo hhi
      let pnew := fourierMLPcEvalStep axioms acc s
      let acc' := acc ++ [pnew]
      by_cases hEq : k = acc.length
      · subst hEq
        obtain ⟨tl, htl⟩ := htail rest acc'
        dsimp only [fourierMLPcLinesAux]
        change (fourierMLPcLinesAux axioms acc' rest).getD acc.length 0 = _
        rw [htl]
        have hg : (acc' ++ tl).getD acc.length 0 = pnew := by
          simp [acc', List.getD_eq_getElem?_getD]
        have htk : (acc' ++ tl).take acc.length = acc := by
          simp [acc', List.append_assoc]
        let ss' := s :: rest
        have hlen_ss' : ss'.length = rest.length + 1 := rfl
        have hidx0 : ss'[acc.length - acc.length]'(by omega) = s :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem, Nat.sub_self]; rfl)
        rw [hg, htk, hidx0]
      · have hlen_acc' : acc'.length = acc.length + 1 := by simp [acc']
        have hlen_sr : (s :: rest).length = rest.length + 1 := rfl
        have hlo' : acc'.length ≤ k := by omega
        have hhi' : k < acc'.length + rest.length := by omega
        have hrec := ih acc' k hlo' hhi'
        have hsub : k - acc.length = (k - acc'.length) + 1 := by omega
        let ss' := s :: rest
        have hlen_ss' : ss'.length = rest.length + 1 := rfl
        have hss_lt : k - acc.length < ss'.length := by omega
        have hget : rest[k - acc'.length]'(by omega) = ss'[k - acc.length]'hss_lt := by
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hsub]
          rfl
        show (fourierMLPcLinesAux axioms acc' rest).getD k 0 =
          fourierMLPcEvalStep axioms ((fourierMLPcLinesAux axioms acc' rest).take k)
            (ss'[k - acc.length]'hss_lt)
        rw [← hget]
        exact hrec

private theorem fourierMLPcLines_take_getD {R : Type} [CommRing R] {n : Nat}
    (L : List (FourierMLPoly R n)) (k idx : Nat) :
    (L.take k).getD idx 0 = if idx < k then L.getD idx 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> simp

private theorem sum_range_scale_add {F : Type} [Field F] {n : Nat}
    (k : Nat) (a b : F) (w₁ w₂ : Nat → F) (g : Nat → FourierMLPoly F n) :
    ∑ v ∈ Finset.range k, (a * w₁ v + b * w₂ v) • g v =
      a • (∑ v ∈ Finset.range k, w₁ v • g v) + b • (∑ v ∈ Finset.range k, w₂ v • g v) := by
  simp_rw [add_smul, mul_smul]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]

private theorem sum_range_eq_of_zero_above {F : Type} [Field F] {n : Nat}
    (N k : Nat) (hk : k ≤ N) (w : Nat → F) (g : Nat → FourierMLPoly F n)
    (hw : ∀ v ≥ k, w v = 0) :
    ∑ v ∈ Finset.range N, w v • g v = ∑ v ∈ Finset.range k, w v • g v := by
  symm
  exact Finset.sum_subset (Finset.range_mono hk) fun _ _ hvk => by
    simp only [Finset.mem_range, not_lt] at hvk
    simp [hw _ hvk]

/-- **Sokolov Theorem 4.4 / `{±1}` Berkholz Simulation (`berkholz_fourier_pcr_to_sos`):**
Over any ordered field `F`, any `FourierPCRMLProof F axioms` of degree `d` and size `S`
compiles constructively into a `FourierSoSProof F axioms []` of degree `≤ 2 * d`, reduced degree
`≤ 2 * d`, and size `≤ 2 * S ^ 2 + 1`. -/
theorem berkholz_fourier_pcr_to_sos {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : Nat} {axioms : List (FourierMLPoly F n)} (π : FourierPCRMLProof F axioms) :
    ∃ π' : FourierSoSProof F axioms [],
      π'.deg ≤ 2 * π.deg ∧ π'.redDeg ≤ 2 * π.deg ∧ π'.size ≤ 2 * π.size ^ 2 + 1 := by
  let S := π.steps
  let L := fourierMLPcLines axioms S
  have hLen : L.length = S.length := by
    simpa [L, fourierMLPcLines] using fourierMLPcLinesAux_len axioms S []
  have hL_deg : ∀ v, (L.getD v 0).deg ≤ π.deg := fun v => by
    by_cases hv : v < L.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
      exact (foldl_max_le_iff_sokolov _ FourierMLPoly.deg π.deg).mp le_rfl _ (List.getElem_mem hv)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hv),
        Option.getD_none, deg_zero]; exact Nat.zero_le _
  have hL_step : ∀ k (hk : k < S.length),
      L.getD k 0 = fourierMLPcEvalStep axioms (L.take k) (S[k]'hk) := fun k hk => by
    simpa [L, S, fourierMLPcLines] using fourierMLPcLinesAux_getD_step axioms S [] k (by simp) (by simpa)
  let eqTermAt (v : Nat) : FourierMLPoly F n := -(L.getD v 0)
  let sqTermAt (v : Nat) : FourierMLPoly F n :=
    match S[v]? with
    | some (.lincomb α idx₁ β idx₂) =>
        α • (if idx₁ < v then L.getD idx₁ 0 else 0) -
        β • (if idx₂ < v then L.getD idx₂ 0 else 0)
    | _ => 0
  have hsq_deg : ∀ v, (sqTermAt v).deg ≤ π.deg := fun v => by
    dsimp only [sqTermAt]; split
    · rw [sub_eq_add_neg]
      refine le_trans (deg_add_le _ _) (max_le
        (le_trans (deg_smul_le _ _) (by split_ifs <;> [exact hL_deg _; simp])) ?_)
      rw [deg_neg]
      exact le_trans (deg_smul_le _ _) (by split_ifs <;> [exact hL_deg _; simp])
    · simp
  have hsq_ms : ∀ v, (sqTermAt v).msize ≤ 2 * (L.map msize).sum := fun v => by
    have hget : ∀ idx, (L.getD idx 0).msize ≤ (L.map msize).sum := fun idx => by
      by_cases hi : idx < L.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hi))
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
          Option.getD_none, msize_zero]; exact Nat.zero_le _
    dsimp only [sqTermAt]; split
    · rw [sub_eq_add_neg, Nat.two_mul]
      refine le_trans (msize_add_le _ _) (Nat.add_le_add ?_ ?_)
      · refine le_trans (msize_smul_le _ _) ?_
        split_ifs <;> [exact hget _; simp]
      · rw [msize_neg]
        refine le_trans (msize_smul_le _ _) ?_
        split_ifs <;> [exact hget _; simp]
    · simp
  have hmk : ∀ k < S.length, ∃ ew sw : Nat → F,
      (∀ v, 0 ≤ sw v) ∧
      (∀ v ≥ k + 1, ew v = 0 ∧ sw v = 0) ∧
      (∀ v, L.getD v 0 = 0 → ew v = 0 ∧ sw v = 0) ∧
      (∀ v, ew v ≠ 0 → ∃ j < axioms.length,
        S[v]? = some (.axiomStep j) ∧ L.getD v 0 = axioms.getD j 0) ∧
      (∑ v ∈ Finset.range (k + 1), ew v • (eqTermAt v * L.getD v 0)) +
      (∑ v ∈ Finset.range (k + 1), sw v • (sqTermAt v ^ 2)) = -(L.getD k 0 ^ 2) := by
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        by_cases hpz : L.getD k 0 = 0
        · refine ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ _ => ⟨rfl, rfl⟩,
            fun _ _ => ⟨rfl, rfl⟩, fun _ h => absurd rfl h, ?_⟩
          rw [hpz, zero_pow (by decide), neg_zero]; simp
        · have heval := hL_step k hk
          cases hSk : S[k] with
          | axiomStep j =>
              have hj : j < axioms.length := by
                by_contra hj'; apply hpz; rw [heval, hSk]; dsimp only [fourierMLPcEvalStep]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj'),
                  Option.getD_none]
              have hL_ax : L.getD k 0 = axioms.getD j 0 := by
                rw [heval, hSk]; rfl
              refine ⟨fun v => if v = k then 1 else 0, fun _ => 0, fun _ => le_rfl, ?_, ?_, ?_, ?_⟩
              · intro v hv; dsimp only; split_ifs with hvk
                · omega
                · exact ⟨rfl, rfl⟩
              · intro v hv0; refine ⟨?_, rfl⟩; dsimp only; split_ifs with hvk
                · exfalso; exact hpz (hvk ▸ hv0)
                · rfl
              · intro v hv
                by_cases hvk : v = k
                · subst hvk; exact ⟨j, hj, by rw [List.getElem?_eq_getElem hk, hSk], hL_ax⟩
                · simp [hvk] at hv
              · simp only [zero_smul, Finset.sum_const_zero, add_zero]
                rw [Finset.sum_eq_single k]
                · simp only [↓reduceIte, one_smul, eqTermAt]; ring
                · intro b _ hbk; simp [hbk]
                · intro hmem; simp at hmem
          | mulVar idx v =>
              have hidx : idx < k := by
                by_contra hi; apply hpz; rw [heval, hSk]; dsimp only [fourierMLPcEvalStep]
                rw [fourierMLPcLines_take_getD]; simp [hi]
              have hLk : L.getD k 0 = var v * L.getD idx 0 := by
                rw [heval, hSk]; dsimp only [fourierMLPcEvalStep]
                rw [fourierMLPcLines_take_getD]; simp [hidx]
              have hsq_eq : L.getD k 0 ^ 2 = L.getD idx 0 ^ 2 := by
                rw [hLk, mul_pow, var_sq, one_mul]
              obtain ⟨ew, sw, hsw, hzero, hnz0, hax, hsum⟩ := ih idx hidx (by omega)
              refine ⟨ew, sw, hsw, fun u hu => hzero u (by omega), hnz0, hax, ?_⟩
              rw [sum_range_eq_of_zero_above (k + 1) (idx + 1) (by omega) ew _
                  (fun u hu => (hzero u hu).1),
                sum_range_eq_of_zero_above (k + 1) (idx + 1) (by omega) sw _
                  (fun u hu => (hzero u hu).2), hsum, hsq_eq]
          | lincomb α idx₁ β idx₂ =>
              have hLk : L.getD k 0 = α • (if idx₁ < k then L.getD idx₁ 0 else 0) +
                  β • (if idx₂ < k then L.getD idx₂ 0 else 0) := by
                rw [heval, hSk]; dsimp only [fourierMLPcEvalStep]
                rw [fourierMLPcLines_take_getD, fourierMLPcLines_take_getD]
              have hbr : ∀ idx : Nat, ∃ ewi swi : Nat → F, (∀ u, 0 ≤ swi u) ∧
                  (∀ u ≥ k, ewi u = 0 ∧ swi u = 0) ∧
                  (∀ u, L.getD u 0 = 0 → ewi u = 0 ∧ swi u = 0) ∧
                  (∀ u, ewi u ≠ 0 → ∃ j < axioms.length,
                    S[u]? = some (.axiomStep j) ∧ L.getD u 0 = axioms.getD j 0) ∧
                  (∑ u ∈ Finset.range k, ewi u • (eqTermAt u * L.getD u 0)) +
                  (∑ u ∈ Finset.range k, swi u • (sqTermAt u ^ 2)) =
                    -((if idx < k then L.getD idx 0 else 0) ^ 2) := fun idx => by
                by_cases hi : idx < k
                · obtain ⟨ewi, swi, ha, hb, hc, hd, he⟩ := ih idx hi (by omega)
                  refine ⟨ewi, swi, ha, fun u hu => hb u (by omega), hc, hd, ?_⟩
                  rw [← sum_range_eq_of_zero_above k (idx + 1) (by omega) ewi _
                      (fun u hu => (hb u hu).1),
                    ← sum_range_eq_of_zero_above k (idx + 1) (by omega) swi _
                      (fun u hu => (hb u hu).2)] at he
                  simpa [hi] using he
                · refine ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ _ => ⟨rfl, rfl⟩,
                    fun _ _ => ⟨rfl, rfl⟩, fun _ h => absurd rfl h, by simp [hi]⟩
              obtain ⟨ew1, sw1, hsw1, hz1, hnz1, hax1, hsum1⟩ := hbr idx₁
              obtain ⟨ew2, sw2, hsw2, hz2, hnz2, hax2, hsum2⟩ := hbr idx₂
              let ew : Nat → F := fun u =>
                if u < k then (2 * α ^ 2) * ew1 u + (2 * β ^ 2) * ew2 u else 0
              let sw : Nat → F := fun u =>
                if u = k then 1 else if u < k then
                  (2 * α ^ 2) * sw1 u + (2 * β ^ 2) * sw2 u else 0
              have ha2 : 0 ≤ (2 : F) * α ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
              have hb2 : 0 ≤ (2 : F) * β ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
              refine ⟨ew, sw, fun u => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, ?_⟩
              · dsimp only [sw]; split_ifs with huk huk'
                · norm_num
                · exact add_nonneg (mul_nonneg ha2 (hsw1 u)) (mul_nonneg hb2 (hsw2 u))
                · exact le_rfl
              · refine ⟨?_, ?_⟩
                · dsimp only [ew]; split_ifs <;> first | omega | rfl
                · dsimp only [sw]; split_ifs <;> first | omega | rfl
              · refine ⟨?_, ?_⟩
                · dsimp only [ew]; split_ifs with huk
                  · rw [(hnz1 u hu).1, (hnz2 u hu).1, mul_zero, mul_zero, add_zero]
                  · rfl
                · dsimp only [sw]; split_ifs with huk huk'
                  · exfalso; exact hpz (huk ▸ hu)
                  · rw [(hnz1 u hu).2, (hnz2 u hu).2, mul_zero, mul_zero, add_zero]
                  · rfl
              · dsimp only [ew] at hu; split_ifs at hu with huk
                · by_cases h1 : ew1 u ≠ 0
                  · exact hax1 u h1
                  · have h2' : ew2 u ≠ 0 := fun h2' => hu (by rw [not_not.mp h1, h2']; ring)
                    exact hax2 u h2'
                · exact absurd rfl hu
              · have hew_eq : ∑ u ∈ Finset.range (k + 1), ew u • (eqTermAt u * L.getD u 0) =
                    (2 * α ^ 2) • ∑ u ∈ Finset.range k, ew1 u • (eqTermAt u * L.getD u 0) +
                    (2 * β ^ 2) • ∑ u ∈ Finset.range k, ew2 u • (eqTermAt u * L.getD u 0) := by
                  rw [Finset.sum_range_succ]
                  have hk0 : ew k = 0 := by dsimp only [ew]; simp
                  rw [hk0, zero_smul, add_zero, ← sum_range_scale_add]
                  exact Finset.sum_congr rfl fun u hu => by
                    dsimp only [ew]; simp [Finset.mem_range.mp hu]
                have hsw_eq : ∑ u ∈ Finset.range (k + 1), sw u • (sqTermAt u ^ 2) =
                    ((2 * α ^ 2) • ∑ u ∈ Finset.range k, sw1 u • (sqTermAt u ^ 2) +
                     (2 * β ^ 2) • ∑ u ∈ Finset.range k, sw2 u • (sqTermAt u ^ 2)) +
                      sqTermAt k ^ 2 := by
                  rw [Finset.sum_range_succ]
                  have hk1 : sw k = 1 := by dsimp only [sw]; simp
                  rw [hk1, one_smul, ← sum_range_scale_add]; congr 1
                  exact Finset.sum_congr rfl fun u hu => by
                    have hlt := Finset.mem_range.mp hu
                    dsimp only [sw]; simp [Nat.ne_of_lt hlt, hlt]
                have hsqk_val : sqTermAt k = α • (if idx₁ < k then L.getD idx₁ 0 else 0) -
                    β • (if idx₂ < k then L.getD idx₂ 0 else 0) := by
                  dsimp only [sqTermAt]; rw [List.getElem?_eq_getElem hk, hSk]
                rw [hew_eq, hsw_eq]
                calc ((2 * α ^ 2) • ∑ u ∈ Finset.range k, ew1 u • (eqTermAt u * L.getD u 0) +
                        (2 * β ^ 2) • ∑ u ∈ Finset.range k, ew2 u • (eqTermAt u * L.getD u 0)) +
                      (((2 * α ^ 2) • ∑ u ∈ Finset.range k, sw1 u • (sqTermAt u ^ 2) +
                        (2 * β ^ 2) • ∑ u ∈ Finset.range k, sw2 u • (sqTermAt u ^ 2)) +
                        sqTermAt k ^ 2)
                    = (2 * α ^ 2) • ((∑ u ∈ Finset.range k, ew1 u • (eqTermAt u * L.getD u 0)) +
                        (∑ u ∈ Finset.range k, sw1 u • (sqTermAt u ^ 2))) +
                      (2 * β ^ 2) • ((∑ u ∈ Finset.range k, ew2 u • (eqTermAt u * L.getD u 0)) +
                        (∑ u ∈ Finset.range k, sw2 u • (sqTermAt u ^ 2))) + sqTermAt k ^ 2 := by
                        simp only [smul_add]; abel
                  _ = (2 * α ^ 2) • (-((if idx₁ < k then L.getD idx₁ 0 else 0) ^ 2)) +
                      (2 * β ^ 2) • (-((if idx₂ < k then L.getD idx₂ 0 else 0) ^ 2)) +
                      (α • (if idx₁ < k then L.getD idx₁ 0 else 0) -
                       β • (if idx₂ < k then L.getD idx₂ 0 else 0)) ^ 2 := by
                        rw [hsum1, hsum2, hsqk_val]
                  _ = -(α • (if idx₁ < k then L.getD idx₁ 0 else 0) +
                        β • (if idx₂ < k then L.getD idx₂ 0 else 0)) ^ 2 := by
                        simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat]; ring
                  _ = -(L.getD k 0 ^ 2) := by rw [← hLk]
  have hne : S ≠ [] := fun h0 => by
    have hl := π.last_one
    change (fourierMLPcLinesAux axioms [] S).getLast? = some 1 at hl
    rw [h0, fourierMLPcLinesAux] at hl
    simp at hl
  have hL_ne : L ≠ [] := fun h0 => by
    have hlen0 := congrArg List.length h0
    rw [hLen, List.length_nil] at hlen0
    exact hne (List.length_eq_zero_iff.mp hlen0)
  have hlast_lt : L.length - 1 < S.length := by
    rw [hLen]; exact Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
  have hlast_one : L.getD (L.length - 1) 0 = 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hLen ▸ hlast_lt), Option.getD_some]
    exact list_getLast?_getElem_sokolov L hL_ne 1 π.last_one
  obtain ⟨ew, sw, hsw, _, hnz0, hax, hsum⟩ := hmk (L.length - 1) hlast_lt
  rw [hlast_one, one_pow, show L.length - 1 + 1 = L.length by
    rw [hLen]; have := List.length_pos_of_ne_nil hne; omega] at hsum
  let eqTerms : List (Nat × FourierMLPoly F n) :=
    (List.range L.length).filterMap fun v =>
      if ew v = 0 then none
      else if L.getD v 0 = 0 then none
      else match S[v]? with
        | some (.axiomStep j) => some (j, ew v • eqTermAt v)
        | _ => none
  let sqTerms : List (FourierSoSSqTerm F n) :=
    (List.range L.length).filterMap fun v =>
      if sw v = 0 then none
      else if L.getD v 0 = 0 then none
      else some ⟨sw v, hsw v, none, sqTermAt v⟩
  have heq_sum : (eqTerms.map fun t => t.2 * axioms.getD t.1 0).sum =
      ∑ v ∈ Finset.range L.length, ew v • (eqTermAt v * L.getD v 0) := by
    clear hsum hlast_one
    have hfold : ∀ (xs : List Nat), xs.Nodup →
        ((xs.filterMap fun v => if ew v = 0 then none else if L.getD v 0 = 0 then none
          else match S[v]? with | some (.axiomStep j) => some (j, ew v • eqTermAt v) | _ => none).map
          fun t => t.2 * axioms.getD t.1 0).sum =
        ∑ v ∈ xs.toFinset, ew v • (eqTermAt v * L.getD v 0) := fun xs hnd => by
      induction xs with
      | nil => simp
      | cons v rest ih =>
          obtain ⟨hv, hrest⟩ := List.nodup_cons.mp hnd
          have ih' := ih hrest
          rw [List.toFinset_cons, Finset.sum_insert (by simpa using hv), List.filterMap_cons]
          by_cases hew0 : ew v = 0
          · simp only [hew0, ↓reduceIte, zero_smul, zero_add]
            exact ih'
          · obtain ⟨j, hj, hSv, hLav⟩ := hax v hew0
            have hv0 : L.getD v 0 ≠ 0 := fun h0 => hew0 (hnz0 v h0).1
            simp only [hew0, ↓reduceIte, hv0, hSv, List.map_cons, List.sum_cons]
            rw [Algebra.smul_mul_assoc, ← hLav, ih']
    have hset : (List.range L.length).toFinset = Finset.range L.length := by ext x; simp
    rw [← hset]; exact hfold (List.range L.length) List.nodup_range
  have hsq_sum : (sqTerms.map fun t =>
        t.coeff • (t.poly ^ 2 * match t.ineqIdx with
          | none => 1 | some w => ([] : List (FourierMLPoly F n)).getD w 0)).sum =
      ∑ v ∈ Finset.range L.length, sw v • (sqTermAt v ^ 2) := by
    have hfold : ∀ (xs : List Nat), xs.Nodup →
        ((xs.filterMap fun v => if sw v = 0 then none else if L.getD v 0 = 0 then none
          else some (⟨sw v, hsw v, none, sqTermAt v⟩ : FourierSoSSqTerm F n)).map fun t =>
          t.coeff • (t.poly ^ 2 * match t.ineqIdx with
            | none => 1 | some w => ([] : List (FourierMLPoly F n)).getD w 0)).sum =
        ∑ v ∈ xs.toFinset, sw v • (sqTermAt v ^ 2) := fun xs hnd => by
      induction xs with
      | nil => simp
      | cons v rest ih =>
          obtain ⟨hv, hrest⟩ := List.nodup_cons.mp hnd
          have ih' := ih hrest
          rw [List.toFinset_cons, Finset.sum_insert (by simpa using hv), List.filterMap_cons]
          by_cases hsw0 : sw v = 0
          · simp only [hsw0, ↓reduceIte, zero_smul, zero_add]
            exact ih'
          · have hv0 : L.getD v 0 ≠ 0 := fun h0 => hsw0 (hnz0 v h0).2
            simp only [hsw0, hv0, ↓reduceIte, List.map_cons, List.sum_cons, mul_one]
            rw [ih']
    have hset : (List.range L.length).toFinset = Finset.range L.length := by ext x; simp
    rw [← hset]; exact hfold (List.range L.length) List.nodup_range
  let π' : FourierSoSProof F axioms [] :=
    { eqTerms := eqTerms
      eqValid := fun t ht => by
        obtain ⟨v, _, hv⟩ := List.mem_filterMap.mp ht
        by_cases hew : ew v = 0
        · simp only [hew, ↓reduceIte] at hv; simp at hv
        · by_cases hv0 : L.getD v 0 = 0
          · simp only [hew, hv0, ↓reduceIte] at hv; simp at hv
          · simp only [hew, hv0, ↓reduceIte] at hv
            obtain ⟨j, hj, hSv, _⟩ := hax v hew
            rw [hSv] at hv; simp only [Option.some.injEq] at hv; rw [← hv]; exact hj
      sqTerms := sqTerms
      sqValid := fun t ht w hw => by
        obtain ⟨v, _, hv⟩ := List.mem_filterMap.mp ht
        by_cases hswv : sw v = 0
        · simp only [hswv, ↓reduceIte] at hv; simp at hv
        · by_cases hv0 : L.getD v 0 = 0
          · simp only [hswv, hv0, ↓reduceIte] at hv; simp at hv
          · simp only [hswv, hv0, ↓reduceIte, Option.some.injEq] at hv
            rw [← hv] at hw; simp at hw
      sum_eq_neg_one := by
        have hcomb : (eqTerms.map fun t => t.2 * axioms.getD t.1 0).sum +
            (sqTerms.map fun t =>
              t.coeff • (t.poly ^ 2 * match t.ineqIdx with
                | none => 1 | some w => ([] : List (FourierMLPoly F n)).getD w 0)).sum =
            (∑ v ∈ Finset.range L.length, ew v • (eqTermAt v * L.getD v 0)) +
            (∑ v ∈ Finset.range L.length, sw v • (sqTermAt v ^ 2)) :=
          congrArg₂ (· + ·) heq_sum hsq_sum
        exact hcomb.trans hsum }
  have hred_eq : ∀ t ∈ eqTerms, t.2.deg ≤ π.deg ∧ (axioms.getD t.1 0).deg ≤ π.deg := fun t ht => by
    obtain ⟨v, _, hv⟩ := List.mem_filterMap.mp ht
    by_cases hew : ew v = 0
    · simp only [hew, ↓reduceIte] at hv; simp at hv
    · by_cases hv0 : L.getD v 0 = 0
      · simp only [hew, hv0, ↓reduceIte] at hv; simp at hv
      · simp only [hew, hv0, ↓reduceIte] at hv
        obtain ⟨j, _, hSv, hLav⟩ := hax v hew
        rw [hSv] at hv; simp only [Option.some.injEq] at hv; rw [← hv]
        refine ⟨le_trans (deg_smul_le _ _) (by rw [deg_neg]; exact hL_deg v),
          by rw [← hLav]; exact hL_deg v⟩
  have hsq_bd : ∀ t ∈ sqTerms, t.poly.deg ≤ π.deg ∧
      (ineqAt ([] : List (FourierMLPoly F n)) t.ineqIdx).deg = 0 := fun t ht => by
    obtain ⟨v, _, hv⟩ := List.mem_filterMap.mp ht
    by_cases hswv : sw v = 0
    · simp only [hswv, ↓reduceIte] at hv; simp at hv
    · by_cases hv0 : L.getD v 0 = 0
      · simp only [hswv, hv0, ↓reduceIte] at hv; simp at hv
      · simp only [hswv, hv0, ↓reduceIte, Option.some.injEq] at hv
        rw [← hv]; exact ⟨hsq_deg v, by simp [ineqAt]⟩
  refine ⟨π', ?_, ?_, ?_⟩
  · rw [π'.deg_le_iff]; refine ⟨fun t ht => by have := hred_eq t ht; omega,
      fun t ht => by have := hsq_bd t ht; dsimp only [ineqAt] at this ⊢; omega⟩
  · rw [π'.redDeg_le_iff]; refine ⟨fun t ht => by have := (hred_eq t ht).1; omega,
      fun t ht => by have := (hsq_bd t ht).1; omega⟩
  · dsimp only [FourierSoSProof.size, π']
    let nzCount := (List.range L.length).countP fun v => decide (L.getD v 0 ≠ 0)
    have hfinL : (L.map msize).sum = ∑ v ∈ Finset.range L.length, (L.getD v 0).msize := by
      have hgoL : ∀ xs : List (FourierMLPoly F n),
          (xs.map msize).sum = ∑ v ∈ Finset.range xs.length, (xs.getD v 0).msize := by
        intro xs; induction xs with
        | nil => simp
        | cons a as iha =>
            rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
              List.getElem?_cons_succ] at iha ⊢
            rw [iha, Nat.add_comm]
      exact hgoL L
    have hnz_le : nzCount ≤ (L.map msize).sum := by
      have hgo : ∀ (xs : List Nat), (∀ v ∈ xs, v < L.length) → xs.Nodup →
          xs.countP (fun v => decide (L.getD v 0 ≠ 0)) ≤ (L.map msize).sum := by
        intro xs hlt hnd
        have hsub : (xs.map fun v => if L.getD v 0 ≠ 0 then 1 else 0).sum ≤
            (xs.map fun v => (L.getD v 0).msize).sum := by
          clear hlt hnd; induction xs with
          | nil => simp
          | cons v vs ih =>
              simp only [List.map_cons, List.sum_cons]
              refine Nat.add_le_add ?_ ih
              split_ifs with h0
              · exact msize_pos_of_ne_zero h0
              · exact Nat.zero_le _
        have hcount : xs.countP (fun v => decide (L.getD v 0 ≠ 0)) =
            (xs.map fun v => if L.getD v 0 ≠ 0 then 1 else 0).sum := by
          clear hlt hnd hsub; induction xs with
          | nil => simp
          | cons v vs ih =>
              rw [List.countP_cons, List.map_cons, List.sum_cons, ih]
              by_cases h0 : L.getD v 0 = 0
              · have hd : decide (L.getD v 0 ≠ 0) = false :=
                  decide_eq_false (not_not.mpr h0)
                have hi : (if L.getD v 0 ≠ 0 then 1 else 0) = 0 := by rw [h0]; simp
                rw [hd, hi]; simp
              · have hd : decide (L.getD v 0 ≠ 0) = true := decide_eq_true h0
                have hi : (if L.getD v 0 ≠ 0 then 1 else 0) = 1 := by split_ifs; rfl; contradiction
                rw [hd, hi]; simp [Nat.add_comm]
        have hsum_all : (xs.map fun v => (L.getD v 0).msize).sum ≤ (L.map msize).sum := by
          clear hsub hcount
          have hfin : (xs.map fun v => (L.getD v 0).msize).sum =
              ∑ v ∈ xs.toFinset, (L.getD v 0).msize := by
            rw [← List.sum_toFinset _ hnd]
          rw [hfin, hfinL]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => by
            rw [Finset.mem_range]; exact hlt v (List.mem_toFinset.mp hv)) (fun _ _ _ => Nat.zero_le _)
        rw [hcount]; exact le_trans hsub hsum_all
      exact hgo (List.range L.length) (fun _ h => List.mem_range.mp h) List.nodup_range
    have heq_sz : (eqTerms.map fun t => t.2.msize).sum ≤ (L.map msize).sum := by
      have hsub : (eqTerms.map fun t => t.2.msize).sum ≤
          ((List.range L.length).map fun v => (L.getD v 0).msize).sum := by
        have hgo : ∀ xs : List Nat,
            ((xs.filterMap fun v => if ew v = 0 then none else if L.getD v 0 = 0 then none
              else match S[v]? with
                | some (.axiomStep j) => some (j, ew v • eqTermAt v) | _ => none).map
              fun t => t.2.msize).sum ≤ (xs.map fun v => (L.getD v 0).msize).sum := fun xs => by
          induction xs with
          | nil => simp
          | cons v vs ih =>
              rw [List.filterMap_cons, List.map_cons, List.sum_cons]
              by_cases hew : ew v = 0
              · simp only [hew, ↓reduceIte]; omega
              · by_cases hv0 : L.getD v 0 = 0
                · simp only [hew, ↓reduceIte, hv0]; omega
                · cases S[v]? with
                  | none => simp only [hew, ↓reduceIte, hv0]; omega
                  | some st => cases st with
                    | axiomStep j =>
                        simp only [hew, ↓reduceIte, hv0, List.map_cons, List.sum_cons]
                        have hm : (ew v • eqTermAt v).msize ≤ (L.getD v 0).msize := by
                          dsimp only [eqTermAt]; rw [← msize_neg (L.getD v 0)]
                          exact msize_smul_le _ _
                        omega
                    | mulVar _ _ => simp only [hew, ↓reduceIte, hv0]; omega
                    | lincomb _ _ _ _ => simp only [hew, ↓reduceIte, hv0]; omega
        exact hgo (List.range L.length)
      have hfinR : ((List.range L.length).map fun v => (L.getD v 0).msize).sum = (L.map msize).sum := by
        rw [← List.sum_toFinset _ List.nodup_range]
        have h1 : (List.range L.length).toFinset = Finset.range L.length := by ext x; simp
        rw [h1, ← hfinL]
      rw [← hfinR]; exact hsub
    have hsq_sz : (sqTerms.map fun t => t.poly.msize).sum ≤ 2 * (L.map msize).sum ^ 2 := by
      have hgo : ∀ xs : List Nat,
          ((xs.filterMap fun v => if sw v = 0 then none else if L.getD v 0 = 0 then none
            else some (⟨sw v, hsw v, none, sqTermAt v⟩ : FourierSoSSqTerm F n)).map
            fun t => t.poly.msize).sum ≤
          (xs.countP fun v => decide (L.getD v 0 ≠ 0)) * (2 * (L.map msize).sum) := fun xs => by
        induction xs with
        | nil => simp
        | cons v vs ih =>
            rw [List.filterMap_cons, List.countP_cons]
            by_cases hsw0 : sw v = 0
            · simp only [hsw0, ↓reduceIte]
              refine le_trans ih (Nat.mul_le_mul_right _ ?_)
              cases decide (L.getD v 0 ≠ 0) <;> simp
            · by_cases hv0 : L.getD v 0 = 0
              · simp only [hsw0, ↓reduceIte, hv0]
                refine le_trans ih (Nat.mul_le_mul_right _ ?_)
                cases decide (L.getD v 0 ≠ 0) <;> simp
              · have hdec : decide (L.getD v 0 ≠ 0) = true := decide_eq_true hv0
                simp only [hsw0, ↓reduceIte, hv0, hdec, List.map_cons,
                  List.sum_cons, Nat.add_mul, Nat.one_mul]
                have := hsq_ms v; omega
      have h1 := hgo (List.range L.length)
      have h2 := Nat.mul_le_mul_right (2 * (L.map msize).sum) hnz_le
      nlinarith
    have hS_def : π.size = (L.map msize).sum + 1 := rfl
    nlinarith

end FourierBerkholzSimulation

/-! ## Section 3: `{±1}` Gluing & Reduced-Degree Drop (`Lemma 3.1`, `Corollary 3.2`) -/

section FourierGluingAndDrop

/-- Signed `{±1}` Boolean idempotent `e_i(s) = (1 + s • Y_i)/2` for `s ∈ {1, -1}`. -/
noncomputable def eSign {F : Type} [Field F] {n : Nat} (i : Fin n) (s : F) : FourierMLPoly F n :=
  (2⁻¹ : F) • (1 + s • var i)

/-- Positive-branch `{±1}` Boolean idempotent `e⁺_i = (1 + Y_i)/2`. -/
noncomputable abbrev ePlus {F : Type} [Field F] {n : Nat} (i : Fin n) : FourierMLPoly F n :=
  eSign i 1

/-- Negative-branch `{±1}` Boolean idempotent `e⁻_i = (1 - Y_i)/2`. -/
noncomputable abbrev eMinus {F : Type} [Field F] {n : Nat} (i : Fin n) : FourierMLPoly F n :=
  eSign i (-1)

private theorem eSign_pos_add_neg {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat} (i : Fin n) :
    ePlus i + eMinus i = (1 : FourierMLPoly F n) := by
  dsimp only [ePlus, eMinus, eSign]; rw [← smul_add]
  have h1 : (1 + (1 : F) • var i : FourierMLPoly F n) + (1 + (-1 : F) • var i) = (2 : F) • 1 := by
    rw [one_smul, neg_one_smul, Algebra.smul_def, map_ofNat]; ring
  rw [h1, smul_smul, inv_mul_cancel₀ h2, one_smul]

private theorem eSign_sq {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat} (i : Fin n)
    {s : F} (hs : s ^ 2 = 1) : (eSign i s : FourierMLPoly F n) ^ 2 = eSign i s := by
  dsimp only [eSign]; rw [sq, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hss : s * s = 1 := by rw [← sq]; exact hs
  have h1 : (1 + s • var i : FourierMLPoly F n) * (1 + s • var i) = (2 : F) • (1 + s • var i) := by
    calc (1 + s • var i : FourierMLPoly F n) * (1 + s • var i)
        = 1 + (s • var i + s • var i) + (s * s) • (var i ^ 2) := by
            simp only [Algebra.smul_def, map_mul]; ring
      _ = 1 + (s • var i + s • var i) + 1 := by rw [hss, var_sq, one_smul]
      _ = (2 : F) • (1 + s • var i) := by
            simp only [Algebra.smul_def, map_ofNat]; ring
  rw [h1, smul_smul, mul_assoc, inv_mul_cancel₀ h2, mul_one]

private theorem deg_eSign_le {F : Type} [Field F] {n : Nat} (i : Fin n) (s : F) :
    (eSign (F := F) i s).deg ≤ 1 := by
  dsimp only [eSign]
  exact le_trans (deg_smul_le _ _)
    (le_trans (deg_add_le _ _) (max_le (by simp) (le_trans (deg_smul_le _ _) (deg_var_le i))))

private theorem restrictVarML_mono_notMem {F : Type} [Field F] {n : Nat} (i : Fin n) (α : F)
    (S : Finset (Fin n)) (hi : i ∉ S) : restrictVarML i α (mono S) = mono S := by
  ext U; rw [restrictVarML_coeff, mono_coeff]
  by_cases hu : i ∈ U
  · simp [hu]; intro he; subst he; exact hi hu
  · simp [hu]; intro h; exact absurd (h ▸ Finset.mem_insert_self i U) hi

private theorem eSign_mul_restrict {F : Type} [Field F] {n : Nat} (i : Fin n)
    {s : F} (hs : s ^ 2 = 1) (p : FourierMLPoly F n) :
    eSign i s * restrictVarML i s p = eSign i s * p := by
  have hev : (eSign (F := F) i s) * var i = s • eSign i s := by
    dsimp only [eSign]; rw [smul_mul_assoc, smul_comm]; congr 1
    calc ((1 : FourierMLPoly F n) + s • var i) * var i = var i + s • (var i ^ 2) := by
            rw [add_mul, one_mul, smul_mul_assoc, sq]
      _ = var i + s • (1 : FourierMLPoly F n) := by rw [var_sq]
      _ = s • ((1 : FourierMLPoly F n) + s • var i) := by
            rw [smul_add, smul_smul, ← sq, hs, one_smul, add_comm]
  have hmon : ∀ S : Finset (Fin n), eSign i s * restrictVarML i s (mono S) = eSign i s * mono S := fun S => by
    by_cases hi : i ∈ S
    · have hS : mono S = (var i : FourierMLPoly F n) * mono (S.erase i) := by
        rw [show (var i : FourierMLPoly F n) = mono {i} from rfl, mono_mul_mono]
        congr 1; ext x; by_cases hx : x = i <;> simp [mem_symmDiff, hi, hx]
      rw [hS, restrictVarML_mul hs, restrictVarML_var_self, C_mul_eq_smul,
        restrictVarML_mono_notMem i s (S.erase i) (Finset.notMem_erase i S),
        Algebra.mul_smul_comm, ← mul_assoc, hev, smul_mul_assoc]
    · rw [restrictVarML_mono_notMem i s S hi]
  conv_lhs => rw [as_sum_supp p]
  conv_rhs => rw [as_sum_supp p]
  rw [map_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by rw [map_smul, Algebra.mul_smul_comm, Algebra.mul_smul_comm, hmon S]

/-- **Sokolov Lemma 3.1 (`sos_glue_var_redDeg`):**
If both `Y_i = 1` and `Y_i = -1` restrictions of `(eqs, ineqs)` admit `{±1}` `SOS` refutations,
gluing them with `e⁺_i` and `e⁻_i` produces a refutation of `(eqs, ineqs)` of reduced degree
`≤ max πPos.redDeg πNeg.redDeg + 2`. -/
theorem sos_glue_var_redDeg {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : Nat} (i : Fin n) (eqs ineqs : List (FourierMLPoly F n))
    (πPos : FourierSoSProof F (eqs.map (restrictVarML i 1)) (ineqs.map (restrictVarML i 1)))
    (πNeg : FourierSoSProof F (eqs.map (restrictVarML i (-1))) (ineqs.map (restrictVarML i (-1)))) :
    ∃ π : FourierSoSProof F eqs ineqs, π.redDeg ≤ max πPos.redDeg πNeg.redDeg + 2 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have heq_mul : ∀ (s : F) (_ : s ^ 2 = 1) (ts : List (Nat × FourierMLPoly F n)),
      (∀ t ∈ ts, t.1 < eqs.length) →
      ((ts.map fun t => (t.1, eSign i s * t.2)).map fun t => t.2 * eqs.getD t.1 0).sum =
        eSign i s * (ts.map fun t => t.2 * (eqs.map (restrictVarML i s)).getD t.1 0).sum := by
    intro s hs ts hval; induction ts with
    | nil => simp
    | cons t _ ih =>
        have hlt := hval t List.mem_cons_self
        have hg : (eqs.map (restrictVarML i s)).getD t.1 0 = restrictVarML i s (eqs.getD t.1 0) := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hlt]; simp
        simp only [List.map_cons, List.sum_cons, ih fun u hu => hval u (List.mem_cons_of_mem _ hu), mul_add]
        congr 1; rw [hg]
        calc (eSign i s * t.2) * eqs.getD t.1 0 = t.2 * (eSign i s * eqs.getD t.1 0) := by ring
          _ = t.2 * (eSign i s * restrictVarML i s (eqs.getD t.1 0)) := by rw [eSign_mul_restrict i hs]
          _ = eSign i s * (t.2 * restrictVarML i s (eqs.getD t.1 0)) := by ring
  have hsq_mul : ∀ (s : F) (hs : s ^ 2 = 1) (ts : List (FourierSoSSqTerm F n)),
      (∀ t ∈ ts, ∀ v, t.ineqIdx = some v → v < ineqs.length) →
      ((ts.map fun t => (⟨t.coeff, t.coeff_nonneg, t.ineqIdx, eSign i s * t.poly⟩ :
          FourierSoSSqTerm F n)).map fun t => t.coeff • (t.poly ^ 2 *
          match t.ineqIdx with | none => 1 | some v => ineqs.getD v 0)).sum =
        eSign i s * (ts.map fun t => t.coeff • (t.poly ^ 2 *
          match t.ineqIdx with | none => 1 | some v => (ineqs.map (restrictVarML i s)).getD v 0)).sum := by
    intro s hs ts hval; induction ts with
    | nil => simp
    | cons t _ ih =>
        simp only [List.map_cons, List.sum_cons, ih fun u hu => hval u (List.mem_cons_of_mem _ hu), mul_add]
        congr 1; rw [mul_pow, eSign_sq h2 i hs, Algebra.mul_smul_comm]; congr 1
        cases hidx : t.ineqIdx with
        | none => dsimp only; simp only [mul_one]
        | some v =>
            have hlt := hval t List.mem_cons_self v hidx
            have hg : (ineqs.map (restrictVarML i s)).getD v 0 = restrictVarML i s (ineqs.getD v 0) := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hlt]; simp
            dsimp only; rw [hg]
            calc eSign i s * t.poly ^ 2 * ineqs.getD v 0 =
                  t.poly ^ 2 * (eSign i s * ineqs.getD v 0) := by ring
              _ = t.poly ^ 2 * (eSign i s * restrictVarML i s (ineqs.getD v 0)) := by rw [eSign_mul_restrict i hs]
              _ = eSign i s * (t.poly ^ 2 * restrictVarML i s (ineqs.getD v 0)) := by ring
  let eqP := πPos.eqTerms.map fun t => (t.1, ePlus i * t.2)
  let eqN := πNeg.eqTerms.map fun t => (t.1, eMinus i * t.2)
  let sqP : List (FourierSoSSqTerm F n) :=
    πPos.sqTerms.map fun t => ⟨t.coeff, t.coeff_nonneg, t.ineqIdx, ePlus i * t.poly⟩
  let sqN : List (FourierSoSSqTerm F n) :=
    πNeg.sqTerms.map fun t => ⟨t.coeff, t.coeff_nonneg, t.ineqIdx, eMinus i * t.poly⟩
  have heq_pos := heq_mul 1 (one_pow 2) πPos.eqTerms fun t ht => by simpa using πPos.eqValid t ht
  have heq_neg := heq_mul (-1) neg_one_sq πNeg.eqTerms fun t ht => by simpa using πNeg.eqValid t ht
  have hsq_pos := hsq_mul 1 (one_pow 2) πPos.sqTerms fun t ht v hv => by simpa using πPos.sqValid t ht v hv
  have hsq_neg := hsq_mul (-1) neg_one_sq πNeg.sqTerms fun t ht v hv => by simpa using πNeg.sqValid t ht v hv
  let π : FourierSoSProof F eqs ineqs :=
    { eqTerms := eqP ++ eqN
      eqValid := fun t ht => by
        rcases List.mem_append.mp ht with h1 | h2'
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1; have := πPos.eqValid u hu; simpa using this
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2'; have := πNeg.eqValid u hu; simpa using this
      sqTerms := sqP ++ sqN
      sqValid := fun t ht v hv => by
        rcases List.mem_append.mp ht with h1 | h2'
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1; have := πPos.sqValid u hu v hv; simpa using this
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2'; have := πNeg.sqValid u hu v hv; simpa using this
      sum_eq_neg_one := by
        simp only [List.map_append, List.sum_append]
        have htot := congrArg₂ (· + ·) (congrArg₂ (· + ·) heq_pos heq_neg) (congrArg₂ (· + ·) hsq_pos hsq_neg)
        set Ep := (πPos.eqTerms.map fun t => t.2 * (eqs.map (restrictVarML i 1)).getD t.1 0).sum
        set En := (πNeg.eqTerms.map fun t => t.2 * (eqs.map (restrictVarML i (-1))).getD t.1 0).sum
        set Sp := (πPos.sqTerms.map fun t => t.coeff • (t.poly ^ 2 *
          match t.ineqIdx with | none => 1 | some v => (ineqs.map (restrictVarML i 1)).getD v 0)).sum
        set Sn := (πNeg.sqTerms.map fun t => t.coeff • (t.poly ^ 2 *
          match t.ineqIdx with | none => 1 | some v => (ineqs.map (restrictVarML i (-1))).getD v 0)).sum
        have hp1 : Ep + Sp = -1 := πPos.sum_eq_neg_one; have hn1 : En + Sn = -1 := πNeg.sum_eq_neg_one
        refine htot.trans ?_
        calc ePlus i * Ep + eMinus i * En + (ePlus i * Sp + eMinus i * Sn)
            = ePlus i * (Ep + Sp) + eMinus i * (En + Sn) := by ring
          _ = (ePlus i + eMinus i) * (-1) := by rw [hp1, hn1]; ring
          _ = -1 := by rw [eSign_pos_add_neg h2, one_mul] }
  have hpR := (πPos.redDeg_le_iff πPos.redDeg).mp le_rfl; have hnR := (πNeg.redDeg_le_iff πNeg.redDeg).mp le_rfl
  refine ⟨π, ?_⟩; rw [π.redDeg_le_iff]
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rcases List.mem_append.mp ht with h1 | h2'
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1
      have h1' : (ePlus (F := F) i).deg ≤ 1 := deg_eSign_le i 1; have h2'' := hpR.1 u hu
      dsimp only; exact le_trans (deg_mul_le _ _) (by omega)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2'
      have h1' : (eMinus (F := F) i).deg ≤ 1 := deg_eSign_le i (-1); have h2'' := hnR.1 u hu
      dsimp only; exact le_trans (deg_mul_le _ _) (by omega)
  · rcases List.mem_append.mp ht with h1 | h2'
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1; have hu2 := hpR.2 u hu
      have h1' : (ePlus (F := F) i).deg ≤ 1 := deg_eSign_le i 1
      have hdeg := le_trans (deg_mul_le (ePlus i) u.poly) (Nat.add_le_add h1' le_rfl); dsimp only; omega
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2'; have hu2 := hnR.2 u hu
      have h1' : (eMinus (F := F) i).deg ≤ 1 := deg_eSign_le i (-1)
      have hdeg := le_trans (deg_mul_le (eMinus i) u.poly) (Nat.add_le_add h1' le_rfl); dsimp only; omega

/-- **Sokolov Corollary 3.2 (`sos_redDeg_drop_le_three`):**
If `(eqs, ineqs)` requires `{±1}` `SOS` reduced degree `≥ d`, then for every variable `i : Fin n`
there exists `b : Bool` (`+1` or `-1`) whose restriction still requires reduced degree `≥ d - 3`. -/
theorem sos_redDeg_drop_le_three {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : Nat} (i : Fin n) (eqs ineqs : List (FourierMLPoly F n)) (d : Nat)
    (hlb : ∀ π : FourierSoSProof F eqs ineqs, d ≤ π.redDeg) :
    ∃ b : Bool, ∀ π' : FourierSoSProof F
        (eqs.map (restrictVarML i (if b then 1 else -1)))
        (ineqs.map (restrictVarML i (if b then 1 else -1))),
      d - 3 ≤ π'.redDeg := by
  by_contra h; push Not at h
  have hPos' : ∃ π' : FourierSoSProof F (eqs.map (restrictVarML i 1)) (ineqs.map (restrictVarML i 1)),
      π'.redDeg < d - 3 := by simpa using h true
  have hNeg' : ∃ π' : FourierSoSProof F (eqs.map (restrictVarML i (-1))) (ineqs.map (restrictVarML i (-1))),
      π'.redDeg < d - 3 := by simpa using h false
  obtain ⟨πPos, hPos⟩ := hPos'; obtain ⟨πNeg, hNeg⟩ := hNeg'
  obtain ⟨π, hred⟩ := sos_glue_var_redDeg i eqs ineqs πPos πNeg
  have hpi := hlb π; omega

end FourierGluingAndDrop

/-! ## Section 4: Compliant Gadgets, Swap-Symmetrization, & Symmetry Lifting -/

section GadgetSymmetryLifting

/-- Boolean-to-`{±1}` scalar encoding `true ↦ 1`, `false ↦ -1`. -/
def pmVal (F : Type) [CommRing F] (b : Bool) : F := if b then 1 else -1

/-- The `{±1}` encoding squares to `1`. -/
@[simp] theorem pmVal_sq (F : Type) [CommRing F] (b : Bool) : pmVal F b ^ 2 = 1 := by cases b <;> simp [pmVal]

/-- Negating the Boolean negates its `{±1}` encoding. -/
@[simp] theorem pmVal_not (F : Type) [CommRing F] (b : Bool) : pmVal F (!b) = -pmVal F b := by
  cases b <;> simp [pmVal]

private theorem prod_symmDiff_of_sq_one' {F : Type} [CommRing F] {m : Nat}
    {y : Fin m → F} (hy : ∀ i, y i ^ 2 = 1) (S T : Finset (Fin m)) :
    (∏ i ∈ S, y i) * (∏ i ∈ T, y i) = ∏ i ∈ symmDiff S T, y i := by
  have hd1 : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd2 : Disjoint (T \ S) (S ∩ T) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hd3 : Disjoint (S \ T) (T \ S) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hS : S = (S \ T) ∪ (S ∩ T) := by ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hT : T = (T \ S) ∪ (S ∩ T) := by ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  conv_lhs => arg 1; rw [hS]
  conv_lhs => arg 2; rw [hT]
  rw [Finset.prod_union hd1, Finset.prod_union hd2, Finset.symmDiff_def, Finset.prod_union hd3]
  have hsq : (∏ i ∈ S ∩ T, y i) * (∏ i ∈ S ∩ T, y i) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ => by rw [← sq, hy i]
  calc ((∏ i ∈ S \ T, y i) * ∏ i ∈ S ∩ T, y i) * ((∏ i ∈ T \ S, y i) * ∏ i ∈ S ∩ T, y i)
      = ((∏ i ∈ S \ T, y i) * ∏ i ∈ T \ S, y i) * ((∏ i ∈ S ∩ T, y i) * ∏ i ∈ S ∩ T, y i) := by ring
    _ = _ := by rw [hsq, mul_one]

private theorem sum_pmVal_prod_eq {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (U : Finset (Fin n)) :
    (∑ α : Fin n → Bool, ∏ i ∈ U, pmVal F (α i)) = if U = ∅ then (2 : F) ^ n else 0 := by
  by_cases hU : U = ∅
  · subst hU; simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool]
  · simp only [hU, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hU
    let flip : (Fin n → Bool) → (Fin n → Bool) := fun α j => if j = i₀ then !α j else α j
    have hinv : Function.Involutive flip := fun α => by ext j; dsimp only [flip]; by_cases hj : j = i₀ <;> simp [hj]
    let e : Equiv.Perm (Fin n → Bool) := ⟨flip, flip, hinv, hinv⟩
    set S := ∑ α : Fin n → Bool, ∏ i ∈ U, pmVal F (α i)
    have hneg : ∑ α : Fin n → Bool, ∏ i ∈ U, pmVal F (e α i) = -S := by
      dsimp only [S]; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.mul_prod_erase U (fun i => pmVal F (e α i)) hi₀,
        ← Finset.mul_prod_erase U (fun i => pmVal F (α i)) hi₀]
      have hfst : pmVal F (e α i₀) = -pmVal F (α i₀) := by change pmVal F (flip α i₀) = _; simp [flip]
      have hrest : ∏ x ∈ U.erase i₀, pmVal F (e α x) = ∏ x ∈ U.erase i₀, pmVal F (α x) :=
        Finset.prod_congr rfl fun x hx => by
          have hne : x ≠ i₀ := Finset.ne_of_mem_erase hx; change pmVal F (flip α x) = _; simp [flip, hne]
      rw [hfst, hrest, neg_mul]
    have hsame : ∑ α : Fin n → Bool, ∏ i ∈ U, pmVal F (e α i) = S := Fintype.sum_equiv e _ _ fun _ => rfl
    rw [hsame] at hneg
    have h2S : (2 : F) * S = 0 := by
      calc (2 : F) * S = S + S := two_mul S
        _ = S + -S := by conv_rhs => rw [← hneg]
        _ = 0 := add_neg_cancel S
    exact (mul_eq_zero.mp h2S).resolve_left h2

/-- **Multilinear Uniqueness over `{±1}^n` (`fourierML_eq_of_eval_eq`):** over any field with
`2 ≠ 0`, two polynomials in `FourierMLPoly F n` that agree on all `{±1}` inputs are equal. -/
theorem fourierML_eq_of_eval_eq {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    {p q : FourierMLPoly F n} (h : ∀ y : Fin n → F, (∀ i, y i ^ 2 = 1) → eval y p = eval y q) :
    p = q := by
  have hd : ∀ α : Fin n → Bool, eval (fun i => pmVal F (α i)) (p - q) = 0 := fun α => by
    rw [sub_eq_add_neg, eval_add, eval_neg, h _ fun i => pmVal_sq F (α i), add_neg_cancel]
  ext T
  have hsum : (∑ α : Fin n → Bool, eval (fun i => pmVal F (α i)) (p - q) *
      ∏ i ∈ T, pmVal F (α i)) = 0 := Finset.sum_eq_zero fun α _ => by simp [hd α]
  have hswap : (∑ α : Fin n → Bool, eval (fun i => pmVal F (α i)) (p - q) *
      ∏ i ∈ T, pmVal F (α i)) = (p - q).coeff T * (2 : F) ^ n := by
    simp only [eval, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ S : Finset (Fin n), ∑ α : Fin n → Bool,
          (p - q).coeff S * (∏ i ∈ S, pmVal F (α i)) * (∏ i ∈ T, pmVal F (α i))
        = ∑ S : Finset (Fin n), (p - q).coeff S * ∑ α : Fin n → Bool,
            ∏ i ∈ symmDiff S T, pmVal F (α i) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [mul_assoc, prod_symmDiff_of_sq_one' (fun i => pmVal_sq F (α i))]
      _ = ∑ S : Finset (Fin n), (p - q).coeff S * if S = T then (2 : F) ^ n else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          have hs := sum_pmVal_prod_eq h2 (symmDiff S T)
          simp only [symmDiff_eq_empty] at hs; rw [hs]
      _ = (p - q).coeff T * (2 : F) ^ n := by simp
  rw [hswap, mul_eq_zero] at hsum
  have hcoeff0 : (p - q).coeff T = 0 := hsum.resolve_right (pow_ne_zero n h2)
  rw [sub_eq_add_neg, add_coeff, neg_coeff] at hcoeff0
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hcoeff0)

/-- Symmetric Boolean gadget `g : {±1}^k → {±1}` (represented on `Fin k → Bool`), invariant
under every coordinate permutation `Equiv.Perm (Fin k)`. -/
structure SymmGadget (k : Nat) where
  -- Boolean truth table on `k` Boolean variables.
  eval : (Fin k → Bool) → Bool
  -- Symmetry under all coordinate permutations.
  symm : ∀ (σ : Equiv.Perm (Fin k)) (x : Fin k → Bool), eval (x ∘ σ) = eval x

/-- Parity of a `k`-bit input (`true` iff the number of `true` inputs is odd). -/
def parityBool {k : Nat} (x : Fin k → Bool) : Bool :=
  decide ((Finset.univ.filter fun i => x i = true).card % 2 = 1)

/-- **Sokolov Definition 2.1 (`IsCompliantGadget`):** a symmetric gadget `g` is compliant iff:
1. `2 ≤ k` and `g` is neither parity nor negated parity (`¬ ∃ a, ∀ x, g(x) = a ⊕ parity(x)`);
2. for every target bit `b : Bool`, there exists `β` with `β 0 ≠ β 1` and `g(β) = b`. -/
def IsCompliantGadget {k : Nat} (g : SymmGadget k) : Prop :=
  2 ≤ k ∧
  (¬ ∃ a : Bool, ∀ x : Fin k → Bool, g.eval x = xor a (parityBool x)) ∧
  (∀ (b : Bool) (h0 : 0 < k) (h1 : 1 < k), ∃ β : Fin k → Bool, β ⟨0, h0⟩ ≠ β ⟨1, h1⟩ ∧ g.eval β = b)

/-- Permuting a swap witness of a compliant gadget places the disagreeing pair at any distinct
coordinates `j₁ ≠ j₂`. -/
theorem IsCompliantGadget.swap_witness {k : Nat} {g : SymmGadget k} (hg : IsCompliantGadget g)
    (b : Bool) {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) :
    ∃ β : Fin k → Bool, β j₁ ≠ β j₂ ∧ g.eval β = b := by
  obtain ⟨hk, _, hsw⟩ := hg
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  obtain ⟨β₀, hβne, hβev⟩ := hsw b i0.isLt i1.isLt
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp only [i0, i1] at this; omega
  let σ₁ := Equiv.swap j₁ i0
  let σ₂ := Equiv.swap (σ₁ j₂) i1
  refine ⟨β₀ ∘ ⇑(σ₂ * σ₁), ?_, (g.symm (σ₂ * σ₁) β₀).trans hβev⟩
  change β₀ ((σ₂ * σ₁) j₁) ≠ β₀ ((σ₂ * σ₁) j₂)
  simp only [Equiv.Perm.mul_apply]
  have h1a : σ₁ j₁ = i0 := Equiv.swap_apply_left j₁ i0
  have hne1 : i0 ≠ σ₁ j₂ := fun h => hne (σ₁.injective (h1a.trans h))
  have h1 : σ₂ (σ₁ j₁) = i0 := by rw [h1a]; exact Equiv.swap_apply_of_ne_of_ne hne1 h01
  have h2 : σ₂ (σ₁ j₂) = i1 := Equiv.swap_apply_left (σ₁ j₂) i1
  rw [h1, h2]; exact hβne

/-- Every compliant gadget admits inputs `β, γ` of identical parity with `g(β) = true` and
`g(γ) = false`. -/
theorem IsCompliantGadget.exists_same_parity_pair {k : Nat} {g : SymmGadget k}
    (hg : IsCompliantGadget g) :
    ∃ β γ : Fin k → Bool, parityBool β = parityBool γ ∧ g.eval β = true ∧ g.eval γ = false := by
  obtain ⟨hk, hnonpar, hsw⟩ := hg
  have hex : ∃ x y : Fin k → Bool, parityBool x = parityBool y ∧ g.eval x ≠ g.eval y := by
    by_contra h; push Not at h
    let x₀ : Fin k → Bool := fun _ => false
    let x₁ : Fin k → Bool := fun i => decide (i.val = 0)
    have hp0 : parityBool x₀ = false := by simp [parityBool, x₀]
    have hp1 : parityBool x₁ = true := by
      have hf : Finset.univ.filter (fun i : Fin k => x₁ i = true) = {⟨0, by omega⟩} := by
        ext i; simp [x₁, Fin.ext_iff]
      simp [parityBool, hf]
    by_cases heq : g.eval x₀ = g.eval x₁
    · obtain ⟨βt, _, hbt⟩ := hsw true (by omega) (by omega)
      obtain ⟨βf, _, hbf⟩ := hsw false (by omega) (by omega)
      have hall : ∀ x : Fin k → Bool, g.eval x = g.eval x₀ := fun x => by
        cases hpx : parityBool x
        · exact h x x₀ (hpx.trans hp0.symm)
        · exact (h x x₁ (hpx.trans hp1.symm)).trans heq.symm
      rw [hall βt] at hbt; rw [hall βf] at hbf; rw [hbt] at hbf; cases hbf
    · apply hnonpar; refine ⟨g.eval x₀, fun x => ?_⟩
      cases hpx : parityBool x
      · rw [h x x₀ (hpx.trans hp0.symm)]; cases g.eval x₀ <;> rfl
      · rw [h x x₁ (hpx.trans hp1.symm)]
        cases h0 : g.eval x₀ <;> cases h1 : g.eval x₁ <;> simp_all
  obtain ⟨x, y, hpar, hne⟩ := hex
  cases hx : g.eval x
  · exact ⟨y, x, hpar.symm, by cases hy : g.eval y <;> simp_all, hx⟩
  · exact ⟨x, y, hpar, hx, by cases hy : g.eval y <;> simp_all⟩

private theorem card_filter_perm_eq {k : Nat} (σ : Equiv.Perm (Fin k)) (x : Fin k → Bool) :
    (Finset.univ.filter fun i => x (σ i) = true).card =
      (Finset.univ.filter fun i => x i = true).card := by
  refine Finset.card_bij (fun i _ => σ i) ?_ (fun _ _ _ _ h => σ.injective h) ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, by simp⟩

/-- `3`-bit majority gadget `MAJ_3`. -/
def maj3 : SymmGadget 3 where
  eval x := decide (2 ≤ (Finset.univ.filter fun i => x i = true).card)
  symm σ x := by simp only [Function.comp_def, card_filter_perm_eq σ x]

/-- `maj3` is compliant (`IsCompliantGadget maj3`). -/
theorem maj3_isCompliant : IsCompliantGadget maj3 := by
  refine ⟨by decide, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    have h0 := ha (fun _ => false)
    have h1 := ha (fun i => decide (i.val = 0))
    have hc0 : maj3.eval (fun _ => false) = false := by decide
    have hc1 : maj3.eval (fun i => decide (i.val = 0)) = false := by decide
    have hp0 : parityBool (fun _ : Fin 3 => false) = false := by decide
    have hp1 : parityBool (fun i : Fin 3 => decide (i.val = 0)) = true := by decide
    rw [hc0, hp0] at h0; rw [hc1, hp1] at h1
    cases a <;> simp at h0 h1
  · intro b h0 h1; cases b
    · exact ⟨![true, false, false], by rw [show (⟨0, h0⟩ : Fin 3) = 0 from rfl,
        show (⟨1, h1⟩ : Fin 3) = 1 from rfl]; decide, by decide⟩
    · exact ⟨![true, false, true], by rw [show (⟨0, h0⟩ : Fin 3) = 0 from rfl,
        show (⟨1, h1⟩ : Fin 3) = 1 from rfl]; decide, by decide⟩

/-- `3`-bit parity gadget `PARITY_3`. -/
def parity3 : SymmGadget 3 where
  eval := parityBool
  symm σ x := by simp only [Function.comp_def, parityBool, card_filter_perm_eq σ x]

/-- `parity3` is NOT compliant (`¬ IsCompliantGadget parity3`). -/
theorem not_parity3_isCompliant : ¬ IsCompliantGadget parity3 := by
  rintro ⟨_, hnonpar, _⟩
  exact hnonpar ⟨false, fun x => by change parityBool x = _; cases parityBool x <;> rfl⟩

/-- Canonical `R`-algebra lift `algLiftAlg φ hφ : FourierMLPoly F a →ₐ[F] FourierMLPoly F b`
sending `var i ↦ φ i` whenever `∀ i, φ i ^ 2 = 1` over a field with `2 ≠ 0`. -/
noncomputable def algLiftLin {F : Type} [Field F] {a b : Nat}
    (φ : Fin a → FourierMLPoly F b) : FourierMLPoly F a →ₗ[F] FourierMLPoly F b where
  toFun p := ∑ S ∈ p.supp, p.coeff S • ∏ i ∈ S, φ i
  map_add' p q := by
    have hs : ∀ (T : Finset (Finset (Fin a))) (r : FourierMLPoly F a), r.supp ⊆ T →
        (∑ S ∈ r.supp, r.coeff S • ∏ i ∈ S, φ i) = ∑ S ∈ T, r.coeff S • ∏ i ∈ S, φ i :=
      fun T r hsub => Finset.sum_subset hsub fun S _ hnin => by
        have hc0 := notMem_supp_iff'.mp hnin; simp [hc0]
    rw [hs (p.supp ∪ q.supp) (p + q) (supp_add_subset p q),
      hs (p.supp ∪ q.supp) p Finset.subset_union_left,
      hs (p.supp ∪ q.supp) q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_; rw [add_coeff, add_smul]
  map_smul' c p := by
    have hs : (∑ S ∈ (c • p).supp, (c • p).coeff S • ∏ i ∈ S, φ i) =
        ∑ S ∈ p.supp, (c • p).coeff S • ∏ i ∈ S, φ i :=
      Finset.sum_subset (supp_smul_subset c p) fun S _ hnin => by
        rw [notMem_supp_iff'.mp hnin, zero_smul]
    rw [hs, Finset.smul_sum]; simp only [RingHom.id_apply]
    refine Finset.sum_congr rfl fun S _ => ?_; rw [smul_coeff, mul_smul]

private theorem eval_algLiftLin {F : Type} [Field F] {a b : Nat}
    (φ : Fin a → FourierMLPoly F b) {y : Fin b → F} (hy : ∀ j, y j ^ 2 = 1)
    (p : FourierMLPoly F a) :
    eval y (algLiftLin φ p) = eval (fun i => eval y (φ i)) p := by
  dsimp only [algLiftLin, LinearMap.coe_mk, AddHom.coe_mk]
  have hpr : ∀ T : Finset (Fin a), eval y (∏ i ∈ T, φ i) = ∏ i ∈ T, eval y (φ i) := fun T => by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i rest hi ih =>
        rw [Finset.prod_insert hi, eval_mul_of_pm_one hy (φ i), Finset.prod_insert hi, ih]
  have hev_sum : eval y (∑ S ∈ p.supp, p.coeff S • ∏ i ∈ S, φ i) =
      ∑ S ∈ p.supp, p.coeff S * ∏ i ∈ S, eval y (φ i) := by
    induction p.supp using Finset.induction_on with
    | empty => simp
    | @insert S rest hS ih =>
        rw [Finset.sum_insert hS, eval_add, ih, eval_smul, hpr S, Finset.sum_insert hS]
  rw [hev_sum]
  change ∑ S ∈ p.supp, p.coeff S * ∏ i ∈ S, eval y (φ i) =
    ∑ S : Finset (Fin a), p.coeff S * ∏ i ∈ S, eval y (φ i)
  have hsub : (∑ S ∈ p.supp, p.coeff S * ∏ i ∈ S, eval y (φ i)) =
      ∑ S : Finset (Fin a), p.coeff S * ∏ i ∈ S, eval y (φ i) :=
    Finset.sum_subset (Finset.subset_univ p.supp) fun S _ hnin => by
      rw [notMem_supp_iff'.mp hnin, zero_mul]
  exact hsub

/-- Algebra endomorphism/homomorphism promotion of `algLiftLin` when `(2 : F) ≠ 0` and
`∀ i, φ i ^ 2 = 1`. -/
noncomputable def algLiftAlg {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {a b : Nat}
    (φ : Fin a → FourierMLPoly F b) (hsq : ∀ i, φ i ^ 2 = 1) :
    FourierMLPoly F a →ₐ[F] FourierMLPoly F b where
  toFun := algLiftLin φ
  map_one' := by
    apply fourierML_eq_of_eval_eq h2; intro y hy
    rw [eval_algLiftLin φ hy, eval_one, eval_one]
  map_mul' p q := by
    apply fourierML_eq_of_eval_eq h2; intro y hy
    have hpy : ∀ i, eval y (φ i) ^ 2 = 1 := fun i => by
      rw [sq, ← eval_mul_of_pm_one hy, ← sq, hsq i, eval_one]
    rw [eval_mul_of_pm_one hy, eval_algLiftLin φ hy, eval_algLiftLin φ hy,
      eval_algLiftLin φ hy, eval_mul_of_pm_one hpy]
  map_zero' := (algLiftLin φ).map_zero
  map_add' := (algLiftLin φ).map_add
  commutes' c := by
    apply fourierML_eq_of_eval_eq h2; intro y hy
    rw [algebraMap_eq_C, algebraMap_eq_C, eval_algLiftLin φ hy, eval_C, eval_C]

/-- The lifted algebra map sends each variable `var i` to its image `φ i`. -/
@[simp] theorem algLiftAlg_var {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {a b : Nat}
    (φ : Fin a → FourierMLPoly F b) (hsq : ∀ i, φ i ^ 2 = 1) (i : Fin a) :
    algLiftAlg h2 φ hsq (var i) = φ i := by
  apply fourierML_eq_of_eval_eq h2; intro y hy
  rw [algLiftAlg, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    eval_algLiftLin φ hy, eval_var]

/-- Multilinear `{±1}` polynomial representing symmetric gadget `g : SymmGadget k`. -/
noncomputable def gadgetML {F : Type} [Field F] {k : Nat} (g : SymmGadget k) : FourierMLPoly F k :=
  ∑ α : Fin k → Bool, pmVal F (g.eval α) •
    ∏ j : Fin k, (2⁻¹ : F) • (1 + pmVal F (α j) • var j)

/-- On `{±1}` points, `gadgetML g` evaluates to the `{±1}` encoding of `g`. -/
theorem eval_gadgetML {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {k : Nat}
    (g : SymmGadget k) (x : Fin k → Bool) :
    eval (fun j => pmVal F (x j)) (gadgetML g) = pmVal F (g.eval x) := by
  have hy : ∀ j, pmVal F (x j) ^ 2 = 1 := fun j => pmVal_sq F (x j)
  have hprod : ∀ α : Fin k → Bool,
      eval (fun j => pmVal F (x j)) (∏ j : Fin k, (2⁻¹ : F) • (1 + pmVal F (α j) • var j)) =
        if α = x then 1 else 0 := fun α => by
    have hmul : ∀ (s : Finset (Fin k)) (f : Fin k → FourierMLPoly F k),
        eval (fun j => pmVal F (x j)) (∏ j ∈ s, f j) =
          ∏ j ∈ s, eval (fun j => pmVal F (x j)) (f j) := fun s f => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih => rw [Finset.prod_insert hj, eval_mul_of_pm_one hy (f j), Finset.prod_insert hj, ih]
    rw [hmul]
    have hterm : ∀ j, eval (fun m => pmVal F (x m)) ((2⁻¹ : F) • (1 + pmVal F (α j) • var j)) =
        if α j = x j then (1 : F) else 0 := fun j => by
      rw [eval_smul, eval_add, eval_one, eval_smul, eval_var]
      cases α j <;> cases x j <;> dsimp [pmVal] <;> ring_nf <;> simp [inv_mul_cancel₀ h2]
    simp_rw [hterm]
    by_cases hax : α = x
    · subst hax; simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hax
      simp only [hax, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hsum_eval : ∀ (s : Finset (Fin k → Bool)),
      eval (fun j => pmVal F (x j)) (∑ α ∈ s, pmVal F (g.eval α) •
        ∏ j : Fin k, (2⁻¹ : F) • (1 + pmVal F (α j) • var j)) =
      ∑ α ∈ s, pmVal F (g.eval α) * (if α = x then 1 else 0) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert α rest hα ih => rw [Finset.sum_insert hα, eval_add, ih, eval_smul, hprod α, Finset.sum_insert hα]
  dsimp only [gadgetML]; rw [hsum_eval]; simp

/-- The gadget polynomial `gadgetML g` squares to `1` (it is `{±1}`-valued). -/
theorem gadgetML_sq {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {k : Nat} (g : SymmGadget k) :
    (gadgetML g : FourierMLPoly F k) ^ 2 = 1 := by
  apply fourierML_eq_of_eval_eq h2; intro y hy
  have hpts : ∃ x : Fin k → Bool, y = fun j => pmVal F (x j) := by
    have h1 : ∀ j, ∃ b : Bool, y j = pmVal F b := fun j => by
      rcases sq_eq_one_iff.mp (hy j) with h | h
      · exact ⟨true, by simp [pmVal, h]⟩
      · exact ⟨false, by simp [pmVal, h]⟩
    exact ⟨fun j => (h1 j).choose, funext fun j => (h1 j).choose_spec⟩
  obtain ⟨x, rfl⟩ := hpts
  rw [sq, eval_mul_of_pm_one (fun j => pmVal_sq F (x j)), eval_gadgetML h2 g x, ← sq,
    pmVal_sq, eval_one]

/-- Block-variable index `(i, j) ↦ finProdFinEquiv (i, j)`. -/
abbrev blkIdx {n k : Nat} (i : Fin n) (j : Fin k) : Fin (n * k) :=
  finProdFinEquiv (i, j)

/-- Set of all `k` variables belonging to block `i`. -/
def blkSet {n k : Nat} (i : Fin n) : Finset (Fin (n * k)) :=
  Finset.univ.image (blkIdx i)

/-- Blocks strictly partially touched by `T : Finset (Fin (n * k))` (containing at least one and
omitting at least one coordinate of block `i`). -/
def touchSet {n k : Nat} (T : Finset (Fin (n * k))) : Finset (Fin n) :=
  Finset.univ.filter fun i => (∃ j, blkIdx i j ∈ T) ∧ (∃ j, blkIdx i j ∉ T)

private theorem mem_blkSet_iff {n k : Nat} {i : Fin n} {u : Fin (n * k)} :
    u ∈ blkSet i ↔ (finProdFinEquiv.symm u).1 = i := by
  simp only [blkSet, Finset.mem_image, Finset.mem_univ, true_and, blkIdx]
  constructor
  · rintro ⟨j, rfl⟩; simp
  · intro h; refine ⟨(finProdFinEquiv.symm u).2, ?_⟩
    rw [← h, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]

private theorem mem_touchSet_iff {n k : Nat} {T : Finset (Fin (n * k))} {i : Fin n} :
    i ∈ touchSet T ↔ (∃ j, blkIdx i j ∈ T) ∧ (∃ j, blkIdx i j ∉ T) := by
  simp [touchSet]

private theorem touchSet_sdiff_subset {n k : Nat} (T : Finset (Fin (n * k))) (i₀ : Fin n) :
    touchSet (T \ blkSet i₀) ⊆ touchSet T := by
  intro i hi; rw [mem_touchSet_iff] at hi ⊢
  obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ := hi
  have hi_ne : i ≠ i₀ := fun heq => by
    subst heq; exact (Finset.mem_sdiff.mp hj₁).2
      ((mem_blkSet_iff (n := n) (k := k)).mpr (by simp [blkIdx]))
  have hnin : ∀ j : Fin k, blkIdx i j ∉ blkSet i₀ := fun j hm =>
    hi_ne (by simpa [blkIdx] using (mem_blkSet_iff (n := n) (k := k)).mp hm)
  exact ⟨⟨j₁, (Finset.mem_sdiff.mp hj₁).1⟩, ⟨j₂, fun hm => hj₂ (Finset.mem_sdiff.mpr ⟨hm, hnin j₂⟩)⟩⟩

/-- Block-lifting algebra homomorphism `liftPolyML g : FourierMLPoly F n →ₐ[F] FourierMLPoly F (n * k)`
replacing each variable `Y_i` with `g(Z_{i,0}, …, Z_{i,k-1})`. -/
noncomputable def liftPolyML {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n k : Nat}
    (g : SymmGadget k) : FourierMLPoly F n →ₐ[F] FourierMLPoly F (n * k) :=
  let embedBlk : Fin n → FourierMLPoly F (n * k) := fun i =>
    algLiftAlg h2 (fun j : Fin k => var (blkIdx i j)) (fun j => var_sq _) (gadgetML g)
  algLiftAlg h2 embedBlk fun i => by
    change (algLiftAlg h2 (fun j : Fin k => var (blkIdx i j)) _ (gadgetML g)) ^ 2 = 1
    rw [← map_pow, gadgetML_sq h2 g, map_one]

private theorem eval_permuteML {F : Type} [Field F] {m : Nat}
    (σ : Equiv.Perm (Fin m)) (y : Fin m → F) (p : FourierMLPoly F m) :
    eval y (permuteML σ p) = eval (y ∘ σ) p := by
  dsimp only [eval, permuteML_coeff]
  let e : Finset (Fin m) ≃ Finset (Fin m) :=
    { toFun := Finset.map σ.symm.toEmbedding, invFun := Finset.map σ.toEmbedding,
      left_inv := fun S => by ext u; simp, right_inv := fun T => by ext u; simp }
  refine Fintype.sum_equiv e _ _ fun U => ?_
  dsimp only [e, Equiv.coe_fn_mk]; congr 1; symm
  rw [Finset.prod_map]; exact Finset.prod_congr rfl fun u _ => by simp

private theorem eval_restrictVarML {F : Type} [Field F] {m : Nat}
    (u : Fin m) (s : F) (y : Fin m → F) (p : FourierMLPoly F m) :
    eval y (restrictVarML u s p) = eval (Function.update y u s) p := by
  have hmon : ∀ S : Finset (Fin m),
      eval y (restrictVarML u s (mono S)) = eval (Function.update y u s) (mono S) := fun S => by
    by_cases hu : u ∈ S
    · have h1 : restrictVarML u s (mono S) = s • mono (S.erase u) := by
        ext U; rw [restrictVarML_coeff, mono_coeff, smul_coeff, mono_coeff]
        by_cases hU : u ∈ U
        · have hne' : U ≠ S.erase u := fun h => Finset.notMem_erase u S (h ▸ hU)
          simp [hU, hne']
        · have hne : U ≠ S := fun h => hU (h ▸ hu)
          have hiff : insert u U = S ↔ U = S.erase u :=
            ⟨fun h => h ▸ (Finset.erase_insert hU).symm, fun h => h ▸ Finset.insert_erase hu⟩
          simp only [hU, ↓reduceIte, hne, hiff]; by_cases hU' : U = S.erase u <;> simp [hU']
      rw [h1, eval_smul, eval_mono, eval_mono, ← Finset.mul_prod_erase S (Function.update y u s) hu]
      simp only [Function.update_self]; congr 1
      exact Finset.prod_congr rfl fun x hx => (Function.update_of_ne (Finset.ne_of_mem_erase hx) s y).symm
    · rw [restrictVarML_mono_notMem u s S hu, eval_mono, eval_mono]
      exact Finset.prod_congr rfl fun x hx => (Function.update_of_ne (fun h => hu (by subst h; exact hx)) s y).symm
  conv_lhs => rw [as_sum p, map_sum]
  have hlin : ∀ T : Finset (Finset (Fin m)),
      eval y (∑ S ∈ T, p.coeff S • restrictVarML u s (mono S)) =
        ∑ S ∈ T, p.coeff S * eval y (restrictVarML u s (mono S)) := fun T => by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert S rest hS ih => rw [Finset.sum_insert hS, eval_add, ih, eval_smul, Finset.sum_insert hS]
  have hlin2 : eval y (∑ S : Finset (Fin m), restrictVarML u s (p.coeff S • mono S)) =
      ∑ S : Finset (Fin m), p.coeff S * eval (Function.update y u s) (mono S) := by
    simp_rw [map_smul]; rw [hlin]; exact Finset.sum_congr rfl fun S _ => by rw [hmon S]
  rw [hlin2]; simp_rw [eval_mono]; rfl

private theorem eval_restrictListML {F : Type} [Field F] {m : Nat}
    (ρ : List (Fin m × F)) (y : Fin m → F) (p : FourierMLPoly F m) :
    eval y (restrictListML ρ p) =
      eval (ρ.foldr (fun x acc => Function.update acc x.1 x.2) y) p := by
  induction ρ generalizing p with
  | nil => rfl
  | cons x rest ih =>
      simp only [restrictListML, LinearMap.comp_apply, List.foldr_cons]
      rw [ih (restrictVarML x.1 x.2 p), eval_restrictVarML]

private theorem foldr_update_of_nodup {F : Type} {m : Nat} :
    ∀ (l : List (Fin m × F)), (l.map Prod.fst).Nodup → ∀ (y : Fin m → F) (u : Fin m),
      (l.foldr (fun x acc => Function.update acc x.1 x.2) y) u =
        match l.find? (fun x => decide (x.1 = u)) with
        | some x => x.2
        | none => y u
  | [], _, y, _ => rfl
  | (v, s) :: rest, hnd, y, u => by
      obtain ⟨_, hrest⟩ := List.nodup_cons.mp hnd
      rw [List.foldr_cons, List.find?_cons]
      by_cases hvu : v = u
      · subst hvu; simp
      · have hdec : decide ((v, s).1 = u) = false := decide_eq_false hvu
        simp only [hdec, Function.update_of_ne (Ne.symm hvu)]
        exact foldr_update_of_nodup rest hrest y u

/-- Block-swap permutation `blkSwap i j₁ j₂` swapping `(i, j₁)` and `(i, j₂)` while fixing all
other coordinates. -/
def blkSwap {n k : Nat} (i : Fin n) (j₁ j₂ : Fin k) : Equiv.Perm (Fin (n * k)) :=
  Equiv.swap (blkIdx i j₁) (blkIdx i j₂)

private theorem eval_liftPolyML_eq {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n k : Nat}
    (g : SymmGadget k) {y : Fin (n * k) → F} (hy : ∀ u, y u ^ 2 = 1)
    (p : FourierMLPoly F n) :
    eval y (liftPolyML h2 g p) =
      eval (fun i => eval (fun j => y (blkIdx i j)) (gadgetML g)) p := by
  dsimp only [liftPolyML, algLiftAlg]
  change eval y (algLiftLin _ p) = _
  rw [eval_algLiftLin _ hy]; congr 1; ext i
  change eval y (algLiftLin _ (gadgetML g)) = _
  rw [eval_algLiftLin _ hy]; congr 1; ext j; rw [eval_var]

/-- Every lifted polynomial `liftPolyML g p` is invariant under any intra-block coordinate swap
`blkSwap i j₁ j₂`. -/
theorem permuteML_blkSwap_liftPolyML {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n k : Nat}
    (g : SymmGadget k) (i : Fin n) (j₁ j₂ : Fin k) (p : FourierMLPoly F n) :
    permuteML (blkSwap i j₁ j₂) (liftPolyML h2 g p) = liftPolyML h2 g p := by
  apply fourierML_eq_of_eval_eq h2; intro y hy
  have hyσ : ∀ u, (y ∘ blkSwap i j₁ j₂) u ^ 2 = 1 := fun u => hy _
  rw [eval_permuteML, eval_liftPolyML_eq h2 g hyσ p, eval_liftPolyML_eq h2 g hy p]
  congr 1; ext i'
  by_cases hii : i' = i
  · subst hii
    let σk : Equiv.Perm (Fin k) := Equiv.swap j₁ j₂
    have hev : (fun j => y (blkSwap i' j₁ j₂ (blkIdx i' j))) =
        (fun j => y (blkIdx i' j)) ∘ σk := by
      ext j; dsimp only [blkSwap, Function.comp_def, σk]
      by_cases h1 : j = j₁
      · subst h1; simp
      · by_cases h2' : j = j₂
        · subst h2'; simp
        · have hn1 : blkIdx i' j ≠ blkIdx i' j₁ := fun h => h1 (finProdFinEquiv.injective h |> congrArg Prod.snd)
          have hn2 : blkIdx i' j ≠ blkIdx i' j₂ := fun h => h2' (finProdFinEquiv.injective h |> congrArg Prod.snd)
          rw [Equiv.swap_apply_of_ne_of_ne hn1 hn2, Equiv.swap_apply_of_ne_of_ne h1 h2']
    have hpts : ∃ x : Fin k → Bool, (fun j => y (blkIdx i' j)) = fun j => pmVal F (x j) := by
      have h1 : ∀ j, ∃ b : Bool, y (blkIdx i' j) = pmVal F b := fun j => by
        rcases sq_eq_one_iff.mp (hy (blkIdx i' j)) with h | h
        · exact ⟨true, by simp [pmVal, h]⟩
        · exact ⟨false, by simp [pmVal, h]⟩
      exact ⟨fun j => (h1 j).choose, funext fun j => (h1 j).choose_spec⟩
    obtain ⟨x, hx⟩ := hpts
    change eval (fun j => y (blkSwap i' j₁ j₂ (blkIdx i' j))) (gadgetML g) =
      eval (fun j => y (blkIdx i' j)) (gadgetML g)
    rw [hev, hx]
    change eval (fun j => pmVal F ((x ∘ σk) j)) (gadgetML g) =
      eval (fun j => pmVal F (x j)) (gadgetML g)
    rw [eval_gadgetML h2 g (x ∘ σk), eval_gadgetML h2 g x, g.symm σk x]
  · congr 1; ext j; dsimp only [blkSwap, Function.comp_def]
    have hn1 : blkIdx i' j ≠ blkIdx i j₁ := fun h =>
      hii (congrArg Prod.fst (finProdFinEquiv.injective h))
    have hn2 : blkIdx i' j ≠ blkIdx i j₂ := fun h =>
      hii (congrArg Prod.fst (finProdFinEquiv.injective h))
    rw [Equiv.swap_apply_of_ne_of_ne hn1 hn2]

/-- Whole-block restriction list assigning block `i`'s `k` coordinates according to `β`. -/
def blkAssign (F : Type) [CommRing F] {n k : Nat} (i : Fin n) (β : Fin k → Bool) :
    List (Fin (n * k) × F) :=
  (List.finRange k).map fun j => (blkIdx i j, pmVal F (β j))

private theorem blkAssign_nodup (F : Type) [CommRing F] {n k : Nat} (i : Fin n) (β : Fin k → Bool) :
    ((blkAssign F i β).map Prod.fst).Nodup := by
  dsimp only [blkAssign]; rw [List.map_map]
  exact (List.nodup_finRange k).map fun j₁ j₂ h =>
    congrArg Prod.snd (finProdFinEquiv.injective h)

private theorem list_find?_fst_eq {α β : Type} [DecidableEq α] :
    ∀ (l : List (α × β)) (u : α) (x : α × β),
      l.find? (fun p => decide (p.1 = u)) = some x → x.1 = u
  | [], _, _, h => by simp at h
  | a :: rest, u, x, h => by
      rw [List.find?_cons] at h
      by_cases ha : a.1 = u
      · simp only [ha, decide_true, Option.some.injEq] at h; rw [← h]; exact ha
      · simp only [decide_eq_false ha] at h; exact list_find?_fst_eq rest u x h

private theorem blkAssign_find_eq (F : Type) [CommRing F] {n k : Nat}
    (i : Fin n) (β : Fin k → Bool) (u : Fin (n * k)) :
    ((blkAssign F i β).find? fun x => decide (x.1 = u)).map Prod.snd =
      if u ∈ blkSet i then some (pmVal F (β (finProdFinEquiv.symm u).2)) else none := by
  split_ifs with hu
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    have hmem : (blkIdx i j, pmVal F (β j)) ∈ blkAssign F i β :=
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    cases hfd : (blkAssign F i β).find? fun x => decide (x.1 = blkIdx i j) with
    | none => exact absurd (List.find?_eq_none.mp hfd _ hmem) (by simp)
    | some x =>
        have hdec := list_find?_fst_eq _ _ _ hfd
        obtain ⟨j', _, hx⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hfd)
        rw [← hx] at hdec ⊢
        have heq : j' = j := congrArg Prod.snd (finProdFinEquiv.injective hdec)
        subst heq; simp [blkIdx]
  · cases hfd : (blkAssign F i β).find? fun x => decide (x.1 = u) with
    | none => rfl
    | some x =>
        have hdec := list_find?_fst_eq _ _ _ hfd
        obtain ⟨j', _, hx⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hfd)
        rw [← hx] at hdec
        exact absurd (hdec ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j')) hu

private theorem blkAssign_foldr_eq (F : Type) [CommRing F] {n k : Nat}
    (i : Fin n) (β : Fin k → Bool) (y : Fin (n * k) → F) (u : Fin (n * k)) :
    ((blkAssign F i β).foldr (fun x acc => Function.update acc x.1 x.2) y) u =
      if u ∈ blkSet i then pmVal F (β (finProdFinEquiv.symm u).2) else y u := by
  rw [foldr_update_of_nodup _ (blkAssign_nodup F i β)]
  have hfd := blkAssign_find_eq F i β u
  cases hfind : (blkAssign F i β).find? fun x => decide (x.1 = u) with
  | none =>
      rw [hfind, Option.map_none] at hfd
      split_ifs with hu
      · simp [hu] at hfd
      · rfl
  | some x =>
      rw [hfind, Option.map_some] at hfd
      split_ifs with hu
      · simp only [hu, ↓reduceIte, Option.some.injEq] at hfd; exact hfd
      · simp [hu] at hfd

private theorem restrictListML_blkAssign_liftPolyML {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {n k : Nat} (g : SymmGadget k) (i : Fin n) (β : Fin k → Bool) (p : FourierMLPoly F n) :
    restrictListML (blkAssign F i β) (liftPolyML h2 g p) =
      liftPolyML h2 g (restrictVarML i (pmVal F (g.eval β)) p) := by
  apply fourierML_eq_of_eval_eq h2; intro y hy
  have hy' : ∀ u, ((blkAssign F i β).foldr (fun x acc => Function.update acc x.1 x.2) y) u ^ 2 = 1 := by
    intro u; rw [blkAssign_foldr_eq]; split_ifs
    · exact pmVal_sq F _
    · exact hy u
  rw [eval_restrictListML, eval_liftPolyML_eq h2 g hy', eval_liftPolyML_eq h2 g hy, eval_restrictVarML]
  congr 1; ext i'
  by_cases hii : i' = i
  · subst hii; rw [Function.update_self]
    have hvec : (fun j => ((blkAssign F i' β).foldr (fun x acc => Function.update acc x.1 x.2) y)
        (blkIdx i' j)) = fun j => pmVal F (β j) := by
      ext j; rw [blkAssign_foldr_eq]
      have hmem : blkIdx i' j ∈ blkSet i' := mem_blkSet_iff.mpr (by simp [blkIdx])
      simp [hmem, blkIdx]
    rw [hvec, eval_gadgetML h2 g β]
  · rw [Function.update_of_ne hii]; congr 1; ext j; rw [blkAssign_foldr_eq]
    have hnin : blkIdx i' j ∉ blkSet i := fun hm => hii (by simpa [blkIdx] using mem_blkSet_iff.mp hm)
    simp [hnin]

private theorem restrictBlk_mono_eq {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n k : Nat}
    (i : Fin n) (β : Fin k → Bool) (S : Finset (Fin (n * k))) :
    restrictListML (blkAssign F i β) (mono S) =
      (∏ j ∈ Finset.univ.filter (fun j => blkIdx i j ∈ S), pmVal F (β j)) • mono (S \ blkSet i) := by
  apply fourierML_eq_of_eval_eq h2; intro y _
  rw [eval_restrictListML, eval_mono, eval_smul, eval_mono]
  simp_rw [blkAssign_foldr_eq]
  have hsp : S = (S ∩ blkSet i) ∪ (S \ blkSet i) := by
    ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdis : Disjoint (S ∩ blkSet i) (S \ blkSet i) := Finset.disjoint_left.mpr fun _ h1 h2' =>
    (Finset.mem_sdiff.mp h2').2 (Finset.mem_inter.mp h1).2
  conv_lhs => rw [hsp, Finset.prod_union hdis]
  have h1 : (∏ u ∈ S ∩ blkSet i, if u ∈ blkSet i then pmVal F (β (finProdFinEquiv.symm u).2) else y u) =
      ∏ j ∈ Finset.univ.filter (fun j => blkIdx i j ∈ S), pmVal F (β j) := by
    refine Finset.prod_bij (fun u _ => (finProdFinEquiv.symm u).2) ?_ ?_ ?_ ?_
    · intro u hu; obtain ⟨hS, hb⟩ := Finset.mem_inter.mp hu
      have hfst : (finProdFinEquiv.symm u).1 = i := mem_blkSet_iff.mp hb
      have heq : blkIdx i (finProdFinEquiv.symm u).2 = u := by
        dsimp [blkIdx]; nth_rw 1 [← hfst]; exact finProdFinEquiv.apply_symm_apply u
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, heq.symm ▸ hS⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1' := mem_blkSet_iff.mp (Finset.mem_inter.mp hu₁).2
      have h2' := mem_blkSet_iff.mp (Finset.mem_inter.mp hu₂).2
      exact finProdFinEquiv.symm.injective (Prod.ext (h1'.trans h2'.symm) heq)
    · intro j hj; refine ⟨blkIdx i j, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).2,
        mem_blkSet_iff.mpr (by simp [blkIdx])⟩, by simp [blkIdx]⟩
    · intro u hu; simp [(Finset.mem_inter.mp hu).2]
  have h2' : (∏ u ∈ S \ blkSet i, if u ∈ blkSet i then pmVal F (β (finProdFinEquiv.symm u).2) else y u) =
      ∏ u ∈ S \ blkSet i, y u := Finset.prod_congr rfl fun u hu => by simp [(Finset.mem_sdiff.mp hu).2]
  rw [h1, h2']

private theorem blkSwap_sdiff_blkSet {n k : Nat} (i : Fin n) (j₁ j₂ : Fin k)
    (S : Finset (Fin (n * k))) :
    S.map (blkSwap i j₁ j₂).toEmbedding \ blkSet i = S \ blkSet i := by
  ext u; simp only [Finset.mem_sdiff, Finset.mem_map, Equiv.coe_toEmbedding]
  have hfix_iff : ∀ v ∉ blkSet i, blkSwap i j₁ j₂ v = v := fun v hv =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hv (h ▸ mem_blkSet_iff.mpr (by simp [blkIdx])))
      (fun h => hv (h ▸ mem_blkSet_iff.mpr (by simp [blkIdx])))
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hn⟩
    have hv_n : v ∉ blkSet i := fun hm => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
      apply hn; dsimp only [blkSwap]
      by_cases h1 : blkIdx i j = blkIdx i j₁
      · rw [h1, Equiv.swap_apply_left]; exact mem_blkSet_iff.mpr (by simp [blkIdx])
      · by_cases h2' : blkIdx i j = blkIdx i j₂
        · rw [h2', Equiv.swap_apply_right]; exact mem_blkSet_iff.mpr (by simp [blkIdx])
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2']; exact mem_blkSet_iff.mpr (by simp [blkIdx])
    rw [hfix_iff v hv_n]; exact ⟨hv, hv_n⟩
  · rintro ⟨hu, hn⟩; exact ⟨⟨u, hu, hfix_iff u hn⟩, hn⟩

private theorem permuteML_mono' {R : Type} [CommRing R] {m : Nat} (σ : Equiv.Perm (Fin m))
    (S : Finset (Fin m)) : permuteML σ (mono S : FourierMLPoly R m) = mono (S.map σ.toEmbedding) := by
  ext U; rw [permuteML_coeff, mono_coeff, mono_coeff]
  have hiff : U.map σ.symm.toEmbedding = S ↔ U = S.map σ.toEmbedding := by
    constructor
    · intro h; rw [← h]; ext u; simp
    · intro h; subst h; ext u; simp
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · rfl

private theorem restrict_symm_pair {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n k : Nat}
    (i : Fin n) {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) {β : Fin k → Bool} (hβ : β j₁ ≠ β j₂)
    (S : Finset (Fin (n * k))) :
    ((blkIdx i j₁ ∈ S ↔ blkIdx i j₂ ∈ S) →
      permuteML (blkSwap i j₁ j₂) (mono S : FourierMLPoly F (n * k)) = mono S) ∧
    (¬ (blkIdx i j₁ ∈ S ↔ blkIdx i j₂ ∈ S) →
      restrictListML (blkAssign F i β)
        ((mono S : FourierMLPoly F (n * k)) + permuteML (blkSwap i j₁ j₂) (mono S)) = 0) := by
  rw [permuteML_mono']
  constructor
  · intro hinact; congr 1; ext u; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    have hsw : ∀ v, blkSwap i j₁ j₂ v ∈ S ↔ v ∈ S := fun v => by
      dsimp only [blkSwap]
      by_cases h1 : v = blkIdx i j₁
      · subst h1; rw [Equiv.swap_apply_left]; exact hinact.symm
      · by_cases h2' : v = blkIdx i j₂
        · subst h2'; rw [Equiv.swap_apply_right]; exact hinact
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2']
    constructor
    · rintro ⟨v, hv, rfl⟩; exact (hsw v).mpr hv
    · intro hu; exact ⟨blkSwap i j₁ j₂ u, (hsw u).mpr hu, by simp [blkSwap]⟩
  · intro hact
    rw [map_add, restrictBlk_mono_eq h2 i β S,
      restrictBlk_mono_eq h2 i β (S.map (blkSwap i j₁ j₂).toEmbedding), blkSwap_sdiff_blkSet]
    let σk := Equiv.swap j₁ j₂
    let f1 := Finset.univ.filter (fun j => blkIdx i j ∈ S)
    let f2 := Finset.univ.filter (fun j => blkIdx i j ∈ S.map (blkSwap i j₁ j₂).toEmbedding)
    have hf2 : f2 = f1.map σk.toEmbedding := by
      ext j; simp only [f2, f1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      have hsw : ∀ x : Fin k, blkIdx i (σk x) = blkSwap i j₁ j₂ (blkIdx i x) := fun x => by
        dsimp only [σk, blkSwap]
        by_cases h1 : x = j₁
        · subst h1; simp
        · by_cases h2' : x = j₂
          · subst h2'; simp
          · have ha : blkIdx i x ≠ blkIdx i j₁ := fun h => h1 (congrArg Prod.snd (finProdFinEquiv.injective h))
            have hb : blkIdx i x ≠ blkIdx i j₂ := fun h => h2' (congrArg Prod.snd (finProdFinEquiv.injective h))
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2', Equiv.swap_apply_of_ne_of_ne ha hb]
      constructor
      · rintro ⟨v, hv, hv_eq⟩; refine ⟨σk j, ?_, by simp [σk]⟩
        have hv' : v = blkIdx i (σk j) := (blkSwap i j₁ j₂).injective (by rw [hv_eq, hsw]; simp [blkSwap])
        rwa [← hv']
      · rintro ⟨j', hj', rfl⟩; exact ⟨blkIdx i j', hj', by rw [hsw]⟩
    have hside : ∀ a b : Fin k, a ∈ f1 → b ∉ f1 → σk = Equiv.swap a b → β a ≠ β b →
        (∏ j ∈ f1.map σk.toEmbedding, pmVal F (β j)) = -(∏ j ∈ f1, pmVal F (β j)) :=
      fun a b ha hb hσ hne_ab => by
        simp only [Finset.prod_map, Equiv.coe_toEmbedding]
        rw [← Finset.mul_prod_erase f1 (fun j => pmVal F (β (σk j))) ha,
          ← Finset.mul_prod_erase f1 (fun j => pmVal F (β j)) ha]
        have hsa : pmVal F (β (σk a)) = -pmVal F (β a) := by
          rw [hσ, Equiv.swap_apply_left]; cases h1' : β a <;> cases h2' : β b <;> simp_all [pmVal]
        have hsr : ∏ j ∈ f1.erase a, pmVal F (β (σk j)) = ∏ j ∈ f1.erase a, pmVal F (β j) :=
          Finset.prod_congr rfl fun j hj => by
            have hn1 := Finset.ne_of_mem_erase hj
            have hn2 : j ≠ b := fun h => hb (h ▸ Finset.mem_of_mem_erase hj)
            rw [hσ, Equiv.swap_apply_of_ne_of_ne hn1 hn2]
        rw [hsa, hsr, neg_mul]
    have hprod_neg : (∏ j ∈ f2, pmVal F (β j)) = -(∏ j ∈ f1, pmVal F (β j)) := by
      rw [hf2]
      have hXOR : (j₁ ∈ f1 ∧ j₂ ∉ f1) ∨ (j₂ ∈ f1 ∧ j₁ ∉ f1) := by
        dsimp only [f1]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rcases hXOR with ⟨h1, h2'⟩ | ⟨h2', h1⟩
      · exact hside j₁ j₂ h1 h2' rfl hβ
      · exact hside j₂ j₁ h2' h1 (Equiv.swap_comm j₁ j₂) hβ.symm
    rw [hprod_neg, ← add_smul, add_neg_cancel, zero_smul]

private noncomputable def restrictBlkAlg {F : Type} [Field F] {n k : Nat}
    (i : Fin n) (β : Fin k → Bool) : FourierMLPoly F (n * k) →ₐ[F] FourierMLPoly F (n * k) where
  toFun := restrictListML (blkAssign F i β)
  map_one' := restrictListML_one _
  map_mul' := restrictListML_mul fun x hx => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact pmVal_sq F (β j)
  map_zero' := (restrictListML _).map_zero
  map_add' := (restrictListML _).map_add
  commutes' := fun c => by rw [algebraMap_eq_C, restrictListML_C]

private noncomputable def eqFatSet {F : Type} [Field F] {n k : Nat} (d : Nat)
    (p : FourierMLPoly F (n * k)) : Finset (Finset (Fin (n * k))) :=
  p.supp.filter fun S => d < (touchSet (n := n) (k := k) S).card

private noncomputable def sqFatPairs {F : Type} [Field F] {n k : Nat} (d : Nat)
    (q : FourierMLPoly F (n * k)) : Finset (Finset (Fin (n * k)) × Finset (Fin (n * k))) :=
  (q.supp ×ˢ q.supp).filter fun pr => d < (touchSet (n := n) (k := k) (symmDiff pr.1 pr.2)).card

private noncomputable def fatCount {F : Type} [Field F] [LinearOrder F] {n k : Nat}
    {eqs ineqs : List (FourierMLPoly F (n * k))} (d : Nat)
    (π : FourierSoSProof F eqs ineqs) : Nat :=
  (π.eqTerms.map fun t => (eqFatSet (n := n) (k := k) d t.2).card).sum +
  (π.sqTerms.map fun t => (sqFatPairs (n := n) (k := k) d t.poly).card).sum

private theorem list_map_sum_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x _ ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h x) ih

private theorem list_map_sum_add_le {α : Type} (xs : List α) (f g h' : α → Nat)
    (hle : ∀ x, f x + g x ≤ h' x) : (xs.map f).sum + (xs.map g).sum ≤ (xs.map h').sum := by
  induction xs with
  | nil => simp
  | cons x _ ih => simp only [List.map_cons, List.sum_cons]; have := hle x; omega

private theorem list_flatMap_pair_sum {α β : Type} (xs : List α) (f₁ f₂ : α → β) (w : β → Nat) :
    ((xs.flatMap fun x => [f₁ x, f₂ x]).map w).sum = (xs.map fun x => w (f₁ x) + w (f₂ x)).sum := by
  induction xs with
  | nil => simp
  | cons x _ ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append]
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, ih]

private theorem fatCount_le_qSize {F : Type} [Field F] [LinearOrder F] {n k : Nat}
    {eqs ineqs : List (FourierMLPoly F (n * k))} (d : Nat)
    (π : FourierSoSProof F eqs ineqs) :
    fatCount (n := n) (k := k) d π ≤ π.qSize := by
  dsimp only [fatCount, FourierSoSProof.qSize]
  exact Nat.add_le_add
    (list_map_sum_le _ _ _ fun t => Finset.card_le_card (Finset.filter_subset _ _))
    (list_map_sum_le _ _ _ fun t =>
      (Finset.card_le_card (Finset.filter_subset _ _)).trans
        (Nat.le_of_eq (by simp [msize, Finset.card_product])))

private def activeTriplesCount {n k : Nat} (T : Finset (Fin (n * k))) : Nat :=
  (Finset.univ.filter fun ijk : Fin n × Fin k × Fin k =>
    ¬ (blkIdx ijk.1 ijk.2.1 ∈ T ↔ blkIdx ijk.1 ijk.2.2 ∈ T)).card

private theorem activeTriplesCount_ge_of_fat {n k d : Nat} {T : Finset (Fin (n * k))}
    (hfat : d < (touchSet (n := n) (k := k) T).card) :
    d + 1 ≤ activeTriplesCount T := by
  have hk0 : 0 < k := by
    cases k with
    | zero =>
        have he : touchSet (n := n) (k := 0) T = ∅ := by
          ext i; simp only [touchSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          rintro ⟨j, _⟩; exact Fin.elim0 j
        rw [he, Finset.card_empty] at hfat; omega
    | succ _ => exact Nat.zero_lt_succ _
  refine le_trans hfat ?_
  have hper : ∀ i ∈ touchSet (n := n) (k := k) T, ∃ j₁ j₂ : Fin k,
      ¬ (blkIdx i j₁ ∈ T ↔ blkIdx i j₂ ∈ T) := fun i hi => by
    obtain ⟨⟨j₁, h1'⟩, ⟨j₂, h2'⟩⟩ := mem_touchSet_iff.mp hi
    exact ⟨j₁, j₂, fun hiff => h2' (hiff.mp h1')⟩
  let pick : Fin n → Fin n × Fin k × Fin k := fun i =>
    if hi : i ∈ touchSet (n := n) (k := k) T then
      (i, (hper i hi).choose, (hper i hi).choose_spec.choose)
    else (i, ⟨0, hk0⟩, ⟨0, hk0⟩)
  have hp : ∀ i (hi : i ∈ touchSet (n := n) (k := k) T), (pick i).1 = i ∧
      ¬ (blkIdx (pick i).1 (pick i).2.1 ∈ T ↔ blkIdx (pick i).1 (pick i).2.2 ∈ T) := fun i hi => by
    dsimp only [pick]; split
    · rename_i h'; exact ⟨rfl, (hper i h').choose_spec.choose_spec⟩
    · rename_i h'; exact absurd hi h'
  apply Finset.card_le_card_of_injOn pick
  · intro i hi; rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hp i hi).2⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [← (hp i₁ hi₁).1, ← (hp i₂ hi₂).1, heq]

private theorem symmDiff_sdiff_eq {α : Type} [DecidableEq α] (A B C : Finset α) :
    symmDiff (A \ C) (B \ C) = (symmDiff A B) \ C := by
  ext x; simp only [mem_symmDiff, Finset.mem_sdiff]; tauto

private noncomputable def activeFatCount {F : Type} [Field F] [LinearOrder F] {n k : Nat}
    {eqs ineqs : List (FourierMLPoly F (n * k))} (d : Nat)
    (π : FourierSoSProof F eqs ineqs) (ijk : Fin n × Fin k × Fin k) : Nat :=
  (π.eqTerms.map fun t => ((eqFatSet (n := n) (k := k) d t.2).filter fun S =>
    ¬ (blkIdx ijk.1 ijk.2.1 ∈ S ↔ blkIdx ijk.1 ijk.2.2 ∈ S)).card).sum +
  (π.sqTerms.map fun t => ((sqFatPairs (n := n) (k := k) d t.poly).filter fun pr =>
    ¬ (blkIdx ijk.1 ijk.2.1 ∈ symmDiff pr.1 pr.2 ↔
       blkIdx ijk.1 ijk.2.2 ∈ symmDiff pr.1 pr.2)).card).sum

private theorem list_sum_fintype_sum {α β : Type} [Fintype β] (xs : List α) (f : α → β → Nat) :
    (xs.map fun x => ∑ y : β, f x y).sum = ∑ y : β, (xs.map fun x => f x y).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private theorem exists_good_swap_triple {F : Type} [Field F] [LinearOrder F] {n k d : Nat}
    {eqs ineqs : List (FourierMLPoly F (n * k))} (π : FourierSoSProof F eqs ineqs)
    (hk : 1 ≤ k) (hfat : 0 < fatCount (n := n) (k := k) d π) :
    ∃ (i : Fin n) (j₁ j₂ : Fin k), j₁ ≠ j₂ ∧
      (d + 1) * fatCount (n := n) (k := k) d π ≤ (n * k ^ 2) * activeFatCount d π (i, j₁, j₂) := by
  have hn : 0 < n := by
    by_contra hn0; have hn' : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn'; have hz : fatCount (n := 0) (k := k) d π = 0 := by
      have he : ∀ t : Nat × FourierMLPoly F (0 * k), (eqFatSet (n := 0) (k := k) d t.2).card = 0 := fun t =>
        Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun S hS => by
          have := (Finset.mem_filter.mp hS).2; simp [touchSet] at this)
      have hs : ∀ t : FourierSoSSqTerm F (0 * k), (sqFatPairs (n := 0) (k := k) d t.poly).card = 0 := fun t =>
        Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun pr hpr => by
          have := (Finset.mem_filter.mp hpr).2; simp [touchSet] at this)
      dsimp only [fatCount]; simp [he, hs]
    omega
  have : Nonempty (Fin n × Fin k × Fin k) := ⟨(⟨0, hn⟩, ⟨0, hk⟩, ⟨0, hk⟩)⟩
  have hsum_eq : (d + 1) * fatCount (n := n) (k := k) d π ≤
      ∑ ijk : Fin n × Fin k × Fin k, activeFatCount d π ijk := by
    dsimp only [fatCount, activeFatCount]
    simp_rw [Finset.sum_add_distrib, ← list_sum_fintype_sum]
    rw [Nat.mul_add]
    refine Nat.add_le_add ?_ ?_
    · have hterm : ∀ t : Nat × FourierMLPoly F (n * k), (d + 1) * (eqFatSet (n := n) (k := k) d t.2).card ≤
          ∑ ijk : Fin n × Fin k × Fin k, ((eqFatSet (n := n) (k := k) d t.2).filter fun S =>
            ¬ (blkIdx ijk.1 ijk.2.1 ∈ S ↔ blkIdx ijk.1 ijk.2.2 ∈ S)).card := fun t => by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        calc (d + 1) * (eqFatSet (n := n) (k := k) d t.2).card
            = ∑ _S ∈ eqFatSet (n := n) (k := k) d t.2, (d + 1) := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ S ∈ eqFatSet (n := n) (k := k) d t.2, activeTriplesCount S :=
                Finset.sum_le_sum fun S hS => activeTriplesCount_ge_of_fat (Finset.mem_filter.mp hS).2
          _ = ∑ S ∈ eqFatSet (n := n) (k := k) d t.2, ∑ ijk : Fin n × Fin k × Fin k,
                if ¬ (blkIdx ijk.1 ijk.2.1 ∈ S ↔ blkIdx ijk.1 ijk.2.2 ∈ S) then 1 else 0 :=
                Finset.sum_congr rfl fun S _ => by simp only [activeTriplesCount, Finset.card_filter]
      clear hfat; induction π.eqTerms with
      | nil => simp
      | cons t _ ih =>
          simp only [List.map_cons, List.sum_cons, Nat.mul_add]
          exact Nat.add_le_add (hterm t) ih
    · have hterm : ∀ t : FourierSoSSqTerm F (n * k), (d + 1) * (sqFatPairs (n := n) (k := k) d t.poly).card ≤
          ∑ ijk : Fin n × Fin k × Fin k, ((sqFatPairs (n := n) (k := k) d t.poly).filter fun pr =>
            ¬ (blkIdx ijk.1 ijk.2.1 ∈ symmDiff pr.1 pr.2 ↔
              blkIdx ijk.1 ijk.2.2 ∈ symmDiff pr.1 pr.2)).card := fun t => by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        calc (d + 1) * (sqFatPairs (n := n) (k := k) d t.poly).card
            = ∑ _pr ∈ sqFatPairs (n := n) (k := k) d t.poly, (d + 1) := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ pr ∈ sqFatPairs (n := n) (k := k) d t.poly,
                activeTriplesCount (symmDiff pr.1 pr.2) :=
                Finset.sum_le_sum fun pr hpr => activeTriplesCount_ge_of_fat (Finset.mem_filter.mp hpr).2
          _ = ∑ pr ∈ sqFatPairs (n := n) (k := k) d t.poly, ∑ ijk : Fin n × Fin k × Fin k,
                if ¬ (blkIdx ijk.1 ijk.2.1 ∈ symmDiff pr.1 pr.2 ↔
                  blkIdx ijk.1 ijk.2.2 ∈ symmDiff pr.1 pr.2) then 1 else 0 :=
                Finset.sum_congr rfl fun pr _ => by simp only [activeTriplesCount, Finset.card_filter]
      clear hfat; induction π.sqTerms with
      | nil => simp
      | cons t _ ih =>
          simp only [List.map_cons, List.sum_cons, Nat.mul_add]
          exact Nat.add_le_add (hterm t) ih
  have hex : ∃ ijk : Fin n × Fin k × Fin k,
      (d + 1) * fatCount (n := n) (k := k) d π ≤ (n * k ^ 2) * activeFatCount d π ijk := by
    by_contra hno; push Not at hno
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty :
        (Finset.univ : Finset (Fin n × Fin k × Fin k)).Nonempty)
      fun ijk _ => hno ijk
    have hcard : (Finset.univ : Finset (Fin n × Fin k × Fin k)).card = n * k ^ 2 := by
      simp [Fintype.card_prod, Fintype.card_fin, sq]
    rw [Finset.sum_const, smul_eq_mul, hcard, ← Finset.mul_sum] at hlt
    have : (n * k ^ 2) * ((d + 1) * fatCount (n := n) (k := k) d π) ≤
        (n * k ^ 2) * ∑ ijk : Fin n × Fin k × Fin k, activeFatCount d π ijk :=
      Nat.mul_le_mul_left _ hsum_eq
    omega
  have hz : ∀ (i : Fin n) (j₁ : Fin k), activeFatCount d π (i, j₁, j₁) = 0 := fun i j₁ => by
    have hz1 : ∀ xs : List (Nat × FourierMLPoly F (n * k)),
        (xs.map fun t => ((eqFatSet (n := n) (k := k) d t.2).filter fun S =>
          ¬ (blkIdx i j₁ ∈ S ↔ blkIdx i j₁ ∈ S)).card).sum = 0 := fun xs => by
      induction xs <;> simp [*]
    have hz2 : ∀ xs : List (FourierSoSSqTerm F (n * k)),
        (xs.map fun t => ((sqFatPairs (n := n) (k := k) d t.poly).filter fun pr =>
          ¬ (blkIdx i j₁ ∈ symmDiff pr.1 pr.2 ↔ blkIdx i j₁ ∈ symmDiff pr.1 pr.2)).card).sum = 0 :=
      fun xs => by induction xs <;> simp [*]
    dsimp only [activeFatCount]; rw [hz1, hz2]
  obtain ⟨⟨i, j₁, j₂⟩, hgood⟩ := hex
  have hne : j₁ ≠ j₂ := by
    intro heq; subst heq; rw [hz i j₁, mul_zero] at hgood
    have hpos : 0 < (d + 1) * fatCount (n := n) (k := k) d π := Nat.mul_pos (Nat.succ_pos d) hfat
    omega
  exact ⟨i, j₁, j₂, hne, hgood⟩

private theorem supp_sum_image_of_eq {F : Type} [Field F] {m : Nat} {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → F) (g : ι → Finset (Fin m)) :
    (∑ x ∈ s, f x • (mono (g x) : FourierMLPoly F m)).supp ⊆ s.image g := by
  intro U hU
  rw [mem_supp_iff, sum_coeff] at hU
  have hex : ∃ x ∈ s, (f x • (mono (g x) : FourierMLPoly F m)).coeff U ≠ 0 := by
    by_contra hno; push Not at hno
    exact hU (Finset.sum_eq_zero hno)
  obtain ⟨x, hx, hcx⟩ := hex
  rw [smul_coeff, mono_coeff] at hcx
  split_ifs at hcx with hgU
  · exact Finset.mem_image.mpr ⟨x, hx, hgU.symm⟩
  · simp at hcx

private theorem supp_symm_halves {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n k : Nat}
    (i : Fin n) {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) {β : Fin k → Bool} (hβ : β j₁ ≠ β j₂)
    (q : FourierMLPoly F (n * k)) :
    let σ := blkSwap i j₁ j₂
    let R := restrictBlkAlg (F := F) i β
    let A := q.supp.filter fun S => blkIdx i j₁ ∈ S ↔ blkIdx i j₂ ∈ S
    let B := q.supp.filter fun S => ¬ (blkIdx i j₁ ∈ S ↔ blkIdx i j₂ ∈ S)
    (R ((2⁻¹ : F) • (q + permuteML σ q))).supp ⊆ A.image (· \ blkSet i) ∧
    (R ((2⁻¹ : F) • (q - permuteML σ q))).supp ⊆ B.image (· \ blkSet i) := by
  intro σ R A B
  have hR_eq : ∀ x, R x = restrictListML (blkAssign F i β) x := fun _ => rfl
  have h2_smul : ∀ x : FourierMLPoly F (n * k), x + x = (2 : F) • x := fun x => by
    conv_lhs => rw [← one_smul F x]
    rw [← add_smul, one_add_one_eq_two]
  have hq_split : q = ∑ S ∈ A, q.coeff S • mono S + ∑ S ∈ B, q.coeff S • mono S := by
    conv_lhs => rw [as_sum_supp q]
    exact (Finset.sum_filter_add_sum_filter_not q.supp _ _).symm
  constructor
  · have hz : R ((2⁻¹ : F) • (∑ S ∈ B, q.coeff S • mono S +
        permuteML σ (∑ S ∈ B, q.coeff S • mono S))) = 0 := by
      simp only [map_smul, map_add, map_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_eq_zero fun S hS => ?_, smul_zero]
      have h0 := (restrict_symm_pair h2 i hne hβ S).2 (Finset.mem_filter.mp hS).2
      rw [← smul_add, ← map_add, hR_eq, h0, smul_zero]
    have hsum : R ((2⁻¹ : F) • (q + permuteML σ q)) =
        ∑ S ∈ A, (2⁻¹ * q.coeff S *
          ((2 : F) * ∏ j ∈ Finset.univ.filter (fun j => blkIdx i j ∈ S), pmVal F (β j))) •
          mono (S \ blkSet i) := by
      conv_lhs => rw [hq_split, map_add]
      have hre : (∑ S ∈ A, q.coeff S • (mono S : FourierMLPoly F (n * k)) +
            ∑ S ∈ B, q.coeff S • mono S) +
          (permuteML σ (∑ S ∈ A, q.coeff S • mono S) + permuteML σ (∑ S ∈ B, q.coeff S • mono S)) =
          (∑ S ∈ A, q.coeff S • mono S + permuteML σ (∑ S ∈ A, q.coeff S • mono S)) +
          (∑ S ∈ B, q.coeff S • mono S + permuteML σ (∑ S ∈ B, q.coeff S • mono S)) := by abel
      rw [hre, smul_add, map_add, hz, add_zero]
      simp only [map_smul, map_add, map_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [← smul_add, ← map_add, hR_eq, (restrict_symm_pair h2 i hne hβ S).1 (Finset.mem_filter.mp hS).2,
        h2_smul, map_smul, restrictBlk_mono_eq h2 i β S, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    rw [hsum]; exact supp_sum_image_of_eq A _ _
  · have hz : R ((2⁻¹ : F) • (∑ S ∈ A, q.coeff S • mono S -
        permuteML σ (∑ S ∈ A, q.coeff S • mono S))) = 0 := by
      simp only [map_smul, map_sub, map_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_zero fun S hS => ?_, smul_zero]
      rw [← smul_sub, ← map_sub,
        (restrict_symm_pair h2 i hne hβ S).1 (Finset.mem_filter.mp hS).2,
        sub_self, map_zero, smul_zero]
    have hsum : R ((2⁻¹ : F) • (q - permuteML σ q)) =
        ∑ S ∈ B, (2⁻¹ * q.coeff S *
          (∏ j ∈ Finset.univ.filter (fun j => blkIdx i j ∈ S), pmVal F (β j) -
            ∏ j ∈ Finset.univ.filter (fun j => blkIdx i j ∈ S.map σ.toEmbedding), pmVal F (β j))) •
          mono (S \ blkSet i) := by
      conv_lhs => rw [hq_split, map_add]
      have hre : (∑ S ∈ A, q.coeff S • (mono S : FourierMLPoly F (n * k)) + ∑ S ∈ B, q.coeff S • mono S) -
          (permuteML σ (∑ S ∈ A, q.coeff S • mono S) + permuteML σ (∑ S ∈ B, q.coeff S • mono S)) =
          (∑ S ∈ B, q.coeff S • mono S - permuteML σ (∑ S ∈ B, q.coeff S • mono S)) +
          (∑ S ∈ A, q.coeff S • mono S - permuteML σ (∑ S ∈ A, q.coeff S • mono S)) := by abel
      rw [hre, smul_add, map_add, hz, add_zero]
      simp only [map_smul, map_sub, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← smul_sub, smul_smul, permuteML_mono', hR_eq, hR_eq,
        restrictBlk_mono_eq h2 i β S, restrictBlk_mono_eq h2 i β (S.map σ.toEmbedding),
        blkSwap_sdiff_blkSet, ← sub_smul, smul_smul]
    rw [hsum]; exact supp_sum_image_of_eq B _ _

private theorem symmetrize_branch_sqFat_le {F : Type} [Field F] {n k d : Nat}
    (i : Fin n) (T_branch : Finset (Finset (Fin (n * k)))) {q q' : FourierMLPoly F (n * k)}
    (hsupp : q'.supp ⊆ T_branch.image (· \ blkSet i)) (hT : T_branch ⊆ q.supp) :
    (sqFatPairs (n := n) (k := k) d q').card ≤
      ((sqFatPairs (n := n) (k := k) d q).filter fun pr =>
        pr.1 ∈ T_branch ∧ pr.2 ∈ T_branch).card := by
  refine (Finset.card_le_card (s := sqFatPairs (n := n) (k := k) d q')
    (t := ((sqFatPairs (n := n) (k := k) d q).filter fun pr =>
      pr.1 ∈ T_branch ∧ pr.2 ∈ T_branch).image fun pr =>
        (pr.1 \ blkSet i, pr.2 \ blkSet i)) fun pr hpr => ?_).trans Finset.card_image_le
  obtain ⟨hp12, hfat_pr⟩ := Finset.mem_filter.mp hpr
  obtain ⟨h1, h2'⟩ := Finset.mem_product.mp hp12
  obtain ⟨S₁, hS₁, hEq₁⟩ := Finset.mem_image.mp (hsupp h1)
  obtain ⟨S₂, hS₂, hEq₂⟩ := Finset.mem_image.mp (hsupp h2')
  refine Finset.mem_image.mpr ⟨(S₁, S₂), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hT hS₁, hT hS₂⟩, ?_⟩, ⟨hS₁, hS₂⟩⟩, Prod.ext hEq₁ hEq₂⟩
  rw [← hEq₁, ← hEq₂, symmDiff_sdiff_eq] at hfat_pr
  exact lt_of_lt_of_le hfat_pr (Finset.card_le_card (touchSet_sdiff_subset _ i))

private theorem symm_sq_step_id {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n k : Nat}
    (R : FourierMLPoly F (n * k) →ₐ[F] FourierMLPoly F (n * k))
    (σ : Equiv.Perm (Fin (n * k))) (c : F) (p iq : FourierMLPoly F (n * k))
    (hiq_inv : permuteML σ iq = iq) :
    c • ((R ((2⁻¹ : F) • (p + permuteML σ p))) ^ 2 * R iq) +
    c • ((R ((2⁻¹ : F) • (p - permuteML σ p))) ^ 2 * R iq) =
      R ((2⁻¹ : F) • (c • (p ^ 2 * iq) + permuteML σ (c • (p ^ 2 * iq)))) := by
  have hi2 : (algebraMap F (FourierMLPoly F (n * k)) (2⁻¹ : F)) * 2 = 1 := by
    rw [← map_ofNat (algebraMap F (FourierMLPoly F (n * k))) 2, ← map_mul,
      inv_mul_cancel₀ h2, map_one]
  have hhalf_sq : ∀ a b' : FourierMLPoly F (n * k),
      (2⁻¹ : F) • (a ^ 2 + b' ^ 2) =
        ((2⁻¹ : F) • (a + b')) ^ 2 + ((2⁻¹ : F) • (a - b')) ^ 2 := fun a b' => by
    simp only [Algebra.smul_def, sq]
    calc algebraMap F _ (2⁻¹ : F) * (a * a + b' * b')
        = (algebraMap F _ (2⁻¹ : F) * 2) * algebraMap F _ (2⁻¹ : F) * (a * a + b' * b') := by
            rw [hi2, one_mul]
      _ = _ := by ring
  have hpm : permuteML σ (c • (p ^ 2 * iq)) = c • (permuteML σ p ^ 2 * iq) := by
    rw [map_smul, map_mul, map_pow, hiq_inv]
  have hh := congrArg R (hhalf_sq p (permuteML σ p))
  rw [map_add, map_pow, map_pow] at hh
  rw [← smul_add, ← add_mul, ← hh, hpm, map_smul, smul_mul_assoc, smul_comm c (2⁻¹ : F),
    ← map_mul, add_mul, ← map_smul, ← map_smul, ← smul_add]

private theorem symmDiff_xor_iff_pos {a₁ b₁ a₂ b₂ : Prop} (h1 : a₁ ↔ b₁) (h2 : a₂ ↔ b₂) :
    ((a₁ ∧ ¬ a₂) ∨ (a₂ ∧ ¬ a₁)) ↔ ((b₁ ∧ ¬ b₂) ∨ (b₂ ∧ ¬ b₁)) :=
  ⟨fun h => h.elim (fun ⟨x, y⟩ => Or.inl ⟨h1.mp x, fun hb => y (h2.mpr hb)⟩)
      (fun ⟨x, y⟩ => Or.inr ⟨h2.mp x, fun hb => y (h1.mpr hb)⟩),
   fun h => h.elim (fun ⟨x, y⟩ => Or.inl ⟨h1.mpr x, fun ha => y (h2.mp ha)⟩)
      (fun ⟨x, y⟩ => Or.inr ⟨h2.mpr x, fun ha => y (h1.mp ha)⟩)⟩

private theorem symmDiff_xor_iff_neg {a₁ b₁ a₂ b₂ : Prop} (h1 : ¬ (a₁ ↔ b₁)) (h2 : ¬ (a₂ ↔ b₂)) :
    ((a₁ ∧ ¬ a₂) ∨ (a₂ ∧ ¬ a₁)) ↔ ((b₁ ∧ ¬ b₂) ∨ (b₂ ∧ ¬ b₁)) := by
  have hx1 : (a₁ ∧ ¬ b₁) ∨ (¬ a₁ ∧ b₁) := by by_cases ha : a₁ <;> by_cases hb : b₁ <;> tauto
  have hx2 : (a₂ ∧ ¬ b₂) ∨ (¬ a₂ ∧ b₂) := by by_cases ha : a₂ <;> by_cases hb : b₂ <;> tauto
  rcases hx1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hx2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ <;>
    exact ⟨fun _ => by tauto, fun _ => by tauto⟩

private theorem supp_branch_sqFat_and_msize_le {F : Type} [Field F] {n k d : Nat}
    (i : Fin n) (j₁ j₂ : Fin k) (q qP qM : FourierMLPoly F (n * k))
    (hsp : qP.supp ⊆ (q.supp.filter fun S => blkIdx i j₁ ∈ S ↔ blkIdx i j₂ ∈ S).image (· \ blkSet i))
    (hsn : qM.supp ⊆ (q.supp.filter fun S => ¬ (blkIdx i j₁ ∈ S ↔ blkIdx i j₂ ∈ S)).image (· \ blkSet i)) :
    qP.msize ^ 2 + qM.msize ^ 2 ≤ q.msize ^ 2 ∧
    (sqFatPairs (n := n) (k := k) d qP).card + (sqFatPairs (n := n) (k := k) d qM).card ≤
    (sqFatPairs (n := n) (k := k) d q).card -
      ((sqFatPairs (n := n) (k := k) d q).filter fun pr =>
        ¬ (blkIdx i j₁ ∈ symmDiff pr.1 pr.2 ↔ blkIdx i j₂ ∈ symmDiff pr.1 pr.2)).card := by
  let A := q.supp.filter fun S => blkIdx i j₁ ∈ S ↔ blkIdx i j₂ ∈ S
  let B := q.supp.filter fun S => ¬ (blkIdx i j₁ ∈ S ↔ blkIdx i j₂ ∈ S)
  have hAB : A.card + B.card = q.msize :=
    Finset.card_filter_add_card_filter_not (s := q.supp) fun S => blkIdx i j₁ ∈ S ↔ blkIdx i j₂ ∈ S
  have hm1 : qP.msize ≤ A.card := (Finset.card_le_card hsp).trans Finset.card_image_le
  have hm2 : qM.msize ≤ B.card := (Finset.card_le_card hsn).trans Finset.card_image_le
  refine ⟨by nlinarith, ?_⟩
  let F_q := sqFatPairs (n := n) (k := k) d q
  let FA := F_q.filter fun pr => pr.1 ∈ A ∧ pr.2 ∈ A
  let FB := F_q.filter fun pr => pr.1 ∈ B ∧ pr.2 ∈ B
  have hf1 := symmetrize_branch_sqFat_le (d := d) i A hsp (Finset.filter_subset _ _)
  have hf2 := symmetrize_branch_sqFat_le (d := d) i B hsn (Finset.filter_subset _ _)
  have hdisj : Disjoint FA FB := Finset.disjoint_left.mpr fun _ h1 h2' =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp h2').2.1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2.1).2
  have hunion : FA ∪ FB ⊆ F_q.filter fun pr =>
      blkIdx i j₁ ∈ symmDiff pr.1 pr.2 ↔ blkIdx i j₂ ∈ symmDiff pr.1 pr.2 := fun pr hpr => by
    rw [Finset.mem_filter]; rcases Finset.mem_union.mp hpr with hA | hB
    · obtain ⟨hFq, h1, h2'⟩ := Finset.mem_filter.mp hA
      refine ⟨hFq, ?_⟩; rw [mem_symmDiff, mem_symmDiff]
      exact symmDiff_xor_iff_pos (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2').2
    · obtain ⟨hFq, h1, h2'⟩ := Finset.mem_filter.mp hB
      refine ⟨hFq, ?_⟩; rw [mem_symmDiff, mem_symmDiff]
      exact symmDiff_xor_iff_neg (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2').2
  have hle_inact : FA.card + FB.card ≤ (F_q.filter fun pr =>
      blkIdx i j₁ ∈ symmDiff pr.1 pr.2 ↔ blkIdx i j₂ ∈ symmDiff pr.1 pr.2).card := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hunion
  have hpart := Finset.card_filter_add_card_filter_not (s := F_q)
    (fun pr => ¬ (blkIdx i j₁ ∈ symmDiff pr.1 pr.2 ↔ blkIdx i j₂ ∈ symmDiff pr.1 pr.2))
  have hcomp_eq : (F_q.filter fun pr =>
      ¬ ¬ (blkIdx i j₁ ∈ symmDiff pr.1 pr.2 ↔ blkIdx i j₂ ∈ symmDiff pr.1 pr.2)) =
      F_q.filter fun pr => blkIdx i j₁ ∈ symmDiff pr.1 pr.2 ↔ blkIdx i j₂ ∈ symmDiff pr.1 pr.2 := by
    ext pr; simp
  rw [hcomp_eq] at hpart
  dsimp only [F_q, FA, FB] at hf1 hf2 hle_inact hpart
  omega

private theorem supp_branch_eqFat_and_msize_le {F : Type} [Field F] {n k d : Nat}
    (i : Fin n) (j₁ j₂ : Fin k) (p pP : FourierMLPoly F (n * k))
    (hsp : pP.supp ⊆ (p.supp.filter fun S => blkIdx i j₁ ∈ S ↔ blkIdx i j₂ ∈ S).image (· \ blkSet i)) :
    pP.msize ≤ p.msize ∧
    (eqFatSet (n := n) (k := k) d pP).card ≤
      (eqFatSet (n := n) (k := k) d p).card -
        ((eqFatSet (n := n) (k := k) d p).filter fun S =>
          ¬ (blkIdx i j₁ ∈ S ↔ blkIdx i j₂ ∈ S)).card := by
  have hm1 : pP.msize ≤ p.msize :=
    (Finset.card_le_card hsp).trans (Finset.card_image_le.trans
      (Finset.card_le_card (Finset.filter_subset _ _)))
  refine ⟨hm1, ?_⟩
  have hsub : eqFatSet (n := n) (k := k) d pP ⊆
      ((eqFatSet (n := n) (k := k) d p).filter fun S =>
        blkIdx i j₁ ∈ S ↔ blkIdx i j₂ ∈ S).image (· \ blkSet i) := fun U hU => by
    obtain ⟨hmU, hfatU⟩ := Finset.mem_filter.mp hU
    obtain ⟨S, hSA, rfl⟩ := Finset.mem_image.mp (hsp hmU)
    obtain ⟨hmS, hinS⟩ := Finset.mem_filter.mp hSA
    exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨hmS, lt_of_lt_of_le hfatU (Finset.card_le_card (touchSet_sdiff_subset S i))⟩, hinS⟩, rfl⟩
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hpart := Finset.card_filter_add_card_filter_not (s := eqFatSet (n := n) (k := k) d p)
    (fun S => ¬ (blkIdx i j₁ ∈ S ↔ blkIdx i j₂ ∈ S))
  have hcomp_eq : ((eqFatSet (n := n) (k := k) d p).filter fun S =>
      ¬ ¬ (blkIdx i j₁ ∈ S ↔ blkIdx i j₂ ∈ S)) =
      (eqFatSet (n := n) (k := k) d p).filter fun S => blkIdx i j₁ ∈ S ↔ blkIdx i j₂ ∈ S := by
    ext S; simp
  rw [hcomp_eq] at hpart; omega

private theorem symmetrize_step_fatDrop {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n k d : Nat} (g : SymmGadget k) (hg : IsCompliantGadget g)
    (eqs ineqs : List (FourierMLPoly F n))
    (π : FourierSoSProof F (eqs.map (liftPolyML (two_ne_zero (α := F)) g))
      (ineqs.map (liftPolyML (two_ne_zero (α := F)) g)))
    (hfat : 0 < fatCount (n := n) (k := k) d π) :
    ∃ (i : Fin n) (j₁ j₂ : Fin k), j₁ ≠ j₂ ∧
      (d + 1) * fatCount (n := n) (k := k) d π ≤ (n * k ^ 2) * activeFatCount d π (i, j₁, j₂) ∧
      ∀ b : Bool, ∃ (β : Fin k → Bool)
        (π' : FourierSoSProof F
          ((eqs.map (restrictVarML i (pmVal F b))).map (liftPolyML (two_ne_zero (α := F)) g))
          ((ineqs.map (restrictVarML i (pmVal F b))).map (liftPolyML (two_ne_zero (α := F)) g))),
        g.eval β = b ∧ π'.qSize ≤ π.qSize ∧
        fatCount (n := n) (k := k) d π' ≤
          fatCount (n := n) (k := k) d π - activeFatCount d π (i, j₁, j₂) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  obtain ⟨i, j₁, j₂, hne, hgood⟩ := exists_good_swap_triple π (le_trans (by decide : 1 ≤ 2) hg.1) hfat
  refine ⟨i, j₁, j₂, hne, hgood, fun b => ?_⟩
  obtain ⟨β, hβ, hgev⟩ := hg.swap_witness b hne
  let σ := blkSwap i j₁ j₂
  let R := restrictBlkAlg (F := F) i β
  let eqTerms' : List (Nat × FourierMLPoly F (n * k)) :=
    π.eqTerms.map fun t => (t.1, R ((2⁻¹ : F) • (t.2 + permuteML σ t.2)))
  let sqTerms' : List (FourierSoSSqTerm F (n * k)) :=
    π.sqTerms.flatMap fun t =>
      [⟨t.coeff, t.coeff_nonneg, t.ineqIdx, R ((2⁻¹ : F) • (t.poly + permuteML σ t.poly))⟩,
       ⟨t.coeff, t.coeff_nonneg, t.ineqIdx, R ((2⁻¹ : F) • (t.poly - permuteML σ t.poly))⟩]
  have hinv_xs : ∀ (xs : List (FourierMLPoly F n)) (u : Nat),
      permuteML σ ((xs.map (liftPolyML h2 g)).getD u 0) = (xs.map (liftPolyML h2 g)).getD u 0 :=
    fun xs u => by
      by_cases hu : u < xs.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu,
          Option.map_some, Option.getD_some]
        exact permuteML_blkSwap_liftPolyML h2 g i j₁ j₂ _
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hu),
          Option.getD_none, map_zero]
  have hineqs_inv : ∀ idx : Option Nat,
      permuteML σ (ineqAt (ineqs.map (liftPolyML h2 g)) idx) =
        ineqAt (ineqs.map (liftPolyML h2 g)) idx := fun idx => by
    cases idx with | none => simp [ineqAt] | some v => exact hinv_xs ineqs v
  have hres_xs : ∀ (xs : List (FourierMLPoly F n)) (u : Nat),
      R ((xs.map (liftPolyML h2 g)).getD u 0) =
        ((xs.map (restrictVarML i (pmVal F b))).map (liftPolyML h2 g)).getD u 0 := fun xs u => by
    by_cases hu : u < xs.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu,
        Option.map_some, Option.getD_some]
      dsimp only [R, restrictBlkAlg, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [restrictListML_blkAssign_liftPolyML h2 g i β, hgev]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none (Nat.le_of_not_lt hu), Option.map_none, Option.getD_none, map_zero]
  have hineqs_R : ∀ idx : Option Nat,
      R (ineqAt (ineqs.map (liftPolyML h2 g)) idx) =
        ineqAt ((ineqs.map (restrictVarML i (pmVal F b))).map (liftPolyML h2 g)) idx := fun idx => by
    cases idx with | none => simp [ineqAt] | some v => exact hres_xs ineqs v
  have hsum_id : (eqTerms'.map fun t => t.2 *
        ((eqs.map (restrictVarML i (pmVal F b))).map (liftPolyML h2 g)).getD t.1 0).sum +
      (sqTerms'.map fun t => t.coeff • (t.poly ^ 2 *
        (match t.ineqIdx with
        | none => 1
        | some v => ((ineqs.map (restrictVarML i (pmVal F b))).map (liftPolyML h2 g)).getD v 0))).sum = -1 := by
    have hS1 : (π.eqTerms.map fun t => t.2 * (eqs.map (liftPolyML h2 g)).getD t.1 0).sum +
        (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 *
          match t.ineqIdx with | none => 1 | some v => (ineqs.map (liftPolyML h2 g)).getD v 0)).sum = -1 :=
      π.sum_eq_neg_one
    have hS2 := congrArg (permuteML σ) hS1
    rw [map_add, map_neg, map_one] at hS2
    have heq_part : (eqTerms'.map fun t => t.2 *
          ((eqs.map (restrictVarML i (pmVal F b))).map (liftPolyML h2 g)).getD t.1 0).sum =
        R ((2⁻¹ : F) • ((π.eqTerms.map fun t => t.2 * (eqs.map (liftPolyML h2 g)).getD t.1 0).sum +
          permuteML σ (π.eqTerms.map fun t => t.2 * (eqs.map (liftPolyML h2 g)).getD t.1 0).sum)) := by
      dsimp only [eqTerms']; clear hS1 hS2
      induction π.eqTerms with
      | nil => simp
      | cons t rest ih =>
          rw [List.map_cons, List.map_cons, List.sum_cons]
          have hterm : R ((2⁻¹ : F) • (t.2 + permuteML σ t.2)) *
              ((eqs.map (restrictVarML i (pmVal F b))).map (liftPolyML h2 g)).getD t.1 0 =
              R ((2⁻¹ : F) • (t.2 * (eqs.map (liftPolyML h2 g)).getD t.1 0 +
                permuteML σ (t.2 * (eqs.map (liftPolyML h2 g)).getD t.1 0))) := by
            rw [← hres_xs eqs t.1, map_smul, smul_mul_assoc, ← map_mul, add_mul,
              map_mul (permuteML σ), hinv_xs eqs t.1, ← map_smul]
          rw [hterm, ih, List.map_cons, List.sum_cons, map_add (permuteML σ), ← map_add, ← smul_add]
          congr 2; ring
    have hsq_part : (sqTerms'.map fun t => t.coeff • (t.poly ^ 2 *
          (match t.ineqIdx with
          | none => 1
          | some v => ((ineqs.map (restrictVarML i (pmVal F b))).map (liftPolyML h2 g)).getD v 0))).sum =
        R ((2⁻¹ : F) • ((π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 *
            match t.ineqIdx with | none => 1 | some v => (ineqs.map (liftPolyML h2 g)).getD v 0)).sum +
          permuteML σ (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 *
            match t.ineqIdx with | none => 1 | some v => (ineqs.map (liftPolyML h2 g)).getD v 0)).sum)) := by
      dsimp only [sqTerms']; clear hS1 hS2 heq_part
      induction π.sqTerms with
      | nil => simp
      | cons t rest ih =>
          rw [List.flatMap_cons, List.map_append, List.sum_append]
          simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
          have hhi : (match t.ineqIdx with
              | none => (1 : FourierMLPoly F (n * k))
              | some v => ((ineqs.map (restrictVarML i (pmVal F b))).map (liftPolyML h2 g)).getD v 0) =
              R (ineqAt (ineqs.map (liftPolyML h2 g)) t.ineqIdx) := by
            rw [hineqs_R t.ineqIdx]; cases t.ineqIdx <;> rfl
          have hhi0 : (match t.ineqIdx with
              | none => (1 : FourierMLPoly F (n * k))
              | some v => (ineqs.map (liftPolyML h2 g)).getD v 0) =
              ineqAt (ineqs.map (liftPolyML h2 g)) t.ineqIdx := by cases t.ineqIdx <;> rfl
          rw [hhi, hhi0, ih, symm_sq_step_id h2 R σ t.coeff t.poly _ (hineqs_inv t.ineqIdx)]
          rw [← map_add, ← smul_add]; congr 2; rw [map_add]; ring
    rw [heq_part, hsq_part, ← map_add, ← smul_add]
    have htot : (π.eqTerms.map fun t => t.2 * (eqs.map (liftPolyML h2 g)).getD t.1 0).sum +
        permuteML σ (π.eqTerms.map fun t => t.2 * (eqs.map (liftPolyML h2 g)).getD t.1 0).sum +
        ((π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 *
          match t.ineqIdx with | none => 1 | some v => (ineqs.map (liftPolyML h2 g)).getD v 0)).sum +
        permuteML σ (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 *
          match t.ineqIdx with | none => 1 | some v => (ineqs.map (liftPolyML h2 g)).getD v 0)).sum) = -2 := by
      linear_combination hS1 + hS2
    have hm1 : (2⁻¹ : F) • (-2 : FourierMLPoly F (n * k)) = -1 := by
      rw [show (-2 : FourierMLPoly F (n * k)) = (-2 : F) • (1 : FourierMLPoly F (n * k)) from by
          rw [Algebra.smul_def, mul_one, map_neg, map_ofNat], smul_smul,
        show (2⁻¹ : F) * (-2 : F) = -1 from by field_simp, neg_one_smul]
    rw [htot, hm1, map_neg, map_one]
  let π' : FourierSoSProof F
      ((eqs.map (restrictVarML i (pmVal F b))).map (liftPolyML h2 g))
      ((ineqs.map (restrictVarML i (pmVal F b))).map (liftPolyML h2 g)) :=
    { eqTerms := eqTerms'
      eqValid := fun t ht => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        have hv := π.eqValid u hu; simp only [List.length_map] at hv ⊢; exact hv
      sqTerms := sqTerms'
      sqValid := fun t ht v hv => by
        obtain ⟨u, hu, hmem⟩ := List.mem_flatMap.mp ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;>
          exact (by have hv' := π.sqValid u hu v hv; simp only [List.length_map] at hv' ⊢; exact hv')
      sum_eq_neg_one := hsum_id }
  have hms_sq : ∀ q : FourierMLPoly F (n * k),
      (R ((2⁻¹ : F) • (q + permuteML σ q))).msize ^ 2 +
      (R ((2⁻¹ : F) • (q - permuteML σ q))).msize ^ 2 ≤ q.msize ^ 2 ∧
      (sqFatPairs (n := n) (k := k) d (R ((2⁻¹ : F) • (q + permuteML σ q)))).card +
      (sqFatPairs (n := n) (k := k) d (R ((2⁻¹ : F) • (q - permuteML σ q)))).card ≤
      (sqFatPairs (n := n) (k := k) d q).card -
        ((sqFatPairs (n := n) (k := k) d q).filter fun pr =>
          ¬ (blkIdx i j₁ ∈ symmDiff pr.1 pr.2 ↔ blkIdx i j₂ ∈ symmDiff pr.1 pr.2)).card := fun q =>
    supp_branch_sqFat_and_msize_le i j₁ j₂ q _ _
      (supp_symm_halves h2 i hne hβ q).1 (supp_symm_halves h2 i hne hβ q).2
  have hms_eq : ∀ p : FourierMLPoly F (n * k),
      (R ((2⁻¹ : F) • (p + permuteML σ p))).msize ≤ p.msize ∧
      (eqFatSet (n := n) (k := k) d (R ((2⁻¹ : F) • (p + permuteML σ p)))).card ≤
        (eqFatSet (n := n) (k := k) d p).card -
          ((eqFatSet (n := n) (k := k) d p).filter fun S =>
            ¬ (blkIdx i j₁ ∈ S ↔ blkIdx i j₂ ∈ S)).card := fun p =>
    supp_branch_eqFat_and_msize_le i j₁ j₂ p _ (supp_symm_halves h2 i hne hβ p).1
  refine ⟨β, π', hgev, ?_, ?_⟩
  · dsimp only [FourierSoSProof.qSize, π', eqTerms', sqTerms']; rw [List.map_map, list_flatMap_pair_sum]
    exact Nat.add_le_add (list_map_sum_le _ _ _ fun t => (hms_eq t.2).1)
      (list_map_sum_le _ _ _ fun t => by simpa only [sq] using (hms_sq t.poly).1)
  · dsimp only [fatCount, activeFatCount, π', eqTerms', sqTerms']
    rw [List.map_map, list_flatMap_pair_sum]; dsimp only [Function.comp_def]
    have heq_le := list_map_sum_add_le π.eqTerms
      (fun t => (eqFatSet (n := n) (k := k) d (R ((2⁻¹ : F) • (t.2 + permuteML σ t.2)))).card)
      (fun t => ((eqFatSet (n := n) (k := k) d t.2).filter fun S =>
        ¬ (blkIdx i j₁ ∈ S ↔ blkIdx i j₂ ∈ S)).card)
      (fun t => (eqFatSet (n := n) (k := k) d t.2).card) fun t => by
        have h1 := (hms_eq t.2).2
        have hsub := Finset.card_le_card (Finset.filter_subset
          (fun S => ¬ (blkIdx i j₁ ∈ S ↔ blkIdx i j₂ ∈ S)) (eqFatSet (n := n) (k := k) d t.2))
        omega
    have hsq_le := list_map_sum_add_le π.sqTerms
      (fun t => (sqFatPairs (n := n) (k := k) d (R ((2⁻¹ : F) • (t.poly + permuteML σ t.poly)))).card +
        (sqFatPairs (n := n) (k := k) d (R ((2⁻¹ : F) • (t.poly - permuteML σ t.poly)))).card)
      (fun t => ((sqFatPairs (n := n) (k := k) d t.poly).filter fun pr =>
        ¬ (blkIdx i j₁ ∈ symmDiff pr.1 pr.2 ↔ blkIdx i j₂ ∈ symmDiff pr.1 pr.2)).card)
      (fun t => (sqFatPairs (n := n) (k := k) d t.poly).card) fun t => by
        have h1 := (hms_sq t.poly).2
        have hsub := Finset.card_le_card (Finset.filter_subset
          (fun pr => ¬ (blkIdx i j₁ ∈ symmDiff pr.1 pr.2 ↔ blkIdx i j₂ ∈ symmDiff pr.1 pr.2))
          (sqFatPairs (n := n) (k := k) d t.poly))
        omega
    omega

private theorem card_filter_insert_pos {α : Type} [DecidableEq α] (s : Finset α) (a : α) (ha : a ∉ s)
    (p : α → Prop) [DecidablePred p] (hp : p a) : ((insert a s).filter p).card = (s.filter p).card + 1 := by
  simp [Finset.filter_insert, hp, Finset.mem_filter, ha]

private theorem card_filter_insert_neg {α : Type} [DecidableEq α] (s : Finset α) (a : α) (p : α → Prop)
    [DecidablePred p] (hp : ¬ p a) : ((insert a s).filter p).card = (s.filter p).card := by
  simp [Finset.filter_insert, hp]

private theorem card_xor_mod_two {k : Nat} (β γ : Fin k → Bool) (s : Finset (Fin k)) :
    (s.filter fun j => β j ≠ γ j).card % 2 =
      ((s.filter fun j => β j = true).card + (s.filter fun j => γ j = true).card) % 2 := by
  induction s using Finset.induction_on with | empty => simp | @insert j rest hj ih =>
    by_cases h1 : β j = true <;> by_cases h2 : γ j = true
    · rw [card_filter_insert_neg rest j _ (by simp [h1, h2]),
        card_filter_insert_pos rest j hj _ h1, card_filter_insert_pos rest j hj _ h2]; omega
    · have hne : β j ≠ γ j := fun h => h2 (h ▸ h1)
      rw [card_filter_insert_pos rest j hj _ hne,
        card_filter_insert_pos rest j hj _ h1, card_filter_insert_neg rest j _ h2]; omega
    · have hne : β j ≠ γ j := fun h => h1 (h.symm ▸ h2)
      rw [card_filter_insert_pos rest j hj _ hne,
        card_filter_insert_neg rest j _ h1, card_filter_insert_pos rest j hj _ h2]; omega
    · rw [card_filter_insert_neg rest j _ (by simp [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2]),
        card_filter_insert_neg rest j _ h1, card_filter_insert_neg rest j _ h2, ih]

private theorem subst_collapse_of_zero_fat {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n k d : Nat} (g : SymmGadget k) (hg : IsCompliantGadget g)
    (eqs ineqs : List (FourierMLPoly F n))
    (π : FourierSoSProof F (eqs.map (liftPolyML (two_ne_zero (α := F)) g))
      (ineqs.map (liftPolyML (two_ne_zero (α := F)) g)))
    (hz : fatCount (n := n) (k := k) d π = 0) :
    ∃ π' : FourierSoSProof F eqs ineqs, π'.redDeg ≤ 2 * d := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  obtain ⟨β, γ, hpar, hgev, hgev'⟩ := hg.exists_same_parity_pair
  let substVar : Fin n → Fin k → FourierMLPoly F n := fun i j =>
    if β j = γ j then C (pmVal F (β j)) else if β j = true then var i else -var i
  have hsq_v : ∀ u : Fin (n * k),
      (let p := finProdFinEquiv.symm u; substVar p.1 p.2) ^ 2 = 1 := fun u => by
    dsimp only [substVar]
    cases β (finProdFinEquiv.symm u).2 <;> cases γ (finProdFinEquiv.symm u).2 <;>
      simp [← algebraMap_eq_C, pmVal, var_sq]
  let S_hom := algLiftAlg h2 (fun u => let p := finProdFinEquiv.symm u; substVar p.1 p.2) hsq_v
  have hdiv : ∀ (i : Fin n) (j : Fin k), (finProdFinEquiv.symm (blkIdx i j)).1 = i :=
    fun i j => congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j))
  have hmod : ∀ (i : Fin n) (j : Fin k), (finProdFinEquiv.symm (blkIdx i j)).2 = j :=
    fun i j => congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j))
  have hlift_id : ∀ p : FourierMLPoly F n, S_hom (liftPolyML h2 g p) = p := fun p => by
    apply fourierML_eq_of_eval_eq h2; intro x hx
    let z : Fin (n * k) → F := fun u =>
      pmVal F (if x (finProdFinEquiv.symm u).1 = 1 then β (finProdFinEquiv.symm u).2
        else γ (finProdFinEquiv.symm u).2)
    have hS_eval : eval x (S_hom (liftPolyML h2 g p)) = eval z (liftPolyML h2 g p) := by
      dsimp only [S_hom, algLiftAlg]; change eval x (algLiftLin _ _) = _
      rw [eval_algLiftLin _ hx]; congr 1; ext u; dsimp only [z, substVar]
      rcases sq_eq_one_iff.mp (hx (finProdFinEquiv.symm u).1) with hx1 | hx1
      · simp only [hx1, ↓reduceIte]
        by_cases heq : β (finProdFinEquiv.symm u).2 = γ (finProdFinEquiv.symm u).2
        · simp only [heq, ↓reduceIte, eval_C]
        · simp only [heq, ↓reduceIte]
          cases hb : β (finProdFinEquiv.symm u).2
          · simp only [Bool.false_eq_true, ↓reduceIte, eval_neg, eval_var, pmVal, hx1]
          · simp only [↓reduceIte, eval_var, pmVal, hx1]
      · have hne1 : x (finProdFinEquiv.symm u).1 ≠ 1 := by
          rw [hx1]; intro h; apply h2; linear_combination -h
        simp only [hne1, ↓reduceIte]
        by_cases heq : β (finProdFinEquiv.symm u).2 = γ (finProdFinEquiv.symm u).2
        · simp only [heq, ↓reduceIte, eval_C]
        · simp only [heq, ↓reduceIte]
          cases hb : β (finProdFinEquiv.symm u).2 <;> cases hg' : γ (finProdFinEquiv.symm u).2
          · exact absurd (hb.trans hg'.symm) heq
          · simp only [Bool.false_eq_true, ↓reduceIte, eval_neg, eval_var, hx1, pmVal, neg_neg]
          · simp only [Bool.false_eq_true, ↓reduceIte, eval_var, hx1, pmVal]
          · exact absurd (hb.trans hg'.symm) heq
    rw [hS_eval, eval_liftPolyML_eq h2 g (fun u => pmVal_sq F _) p]; congr 1; ext i
    rcases sq_eq_one_iff.mp (hx i) with hx1 | hx1
    · have hvec : (fun j => z (blkIdx i j)) = fun j => pmVal F (β j) := by
        ext j; simp only [z, hdiv, hmod, hx1, ↓reduceIte]
      rw [hvec, eval_gadgetML h2 g β, hgev, pmVal, hx1]; simp
    · have hne1 : x i ≠ 1 := by
        rw [hx1]; intro h; apply h2
        calc (2 : F) = 1 - (-1) := by ring
          _ = 0 := sub_eq_zero.mpr h.symm
      have hvec : (fun j => z (blkIdx i j)) = fun j => pmVal F (γ j) := by
        ext j; simp only [z, hdiv, hmod, hne1, ↓reduceIte]
      rw [hvec, eval_gadgetML h2 g γ, hgev', pmVal, hx1]; simp
  let touchOdd : Finset (Fin (n * k)) → Finset (Fin n) := fun T =>
    Finset.univ.filter fun i : Fin n =>
      Odd ((Finset.univ.filter fun j : Fin k => blkIdx i j ∈ T ∧ β j ≠ γ j).card)
  have hmono_S : ∀ T : Finset (Fin (n * k)), ∃ s : F, s ^ 2 = 1 ∧
      S_hom (mono T) = s • mono (touchOdd T) := fun T => by
    induction T using Finset.induction_on with
    | empty =>
        refine ⟨1, one_pow 2, ?_⟩
        have h0 : touchOdd ∅ = ∅ := by ext i; simp [touchOdd]
        rw [show (mono ∅ : FourierMLPoly F (n * k)) = 1 from rfl, map_one, h0, one_smul]; rfl
    | @insert u rest hu ih =>
        obtain ⟨s, hs, ihs⟩ := ih
        have hmul : (mono (insert u rest) : FourierMLPoly F (n * k)) = var u * mono rest := by
          rw [show (var u : FourierMLPoly F (n * k)) = mono {u} from rfl, mono_mul_mono]
          congr 1; ext x; by_cases hx : x = u <;> simp [mem_symmDiff, hu, hx]
        rw [hmul, map_mul, ihs, algLiftAlg_var h2 _ hsq_v u]
        let i₀ := (finProdFinEquiv.symm u).1; let j₀ := (finProdFinEquiv.symm u).2
        by_cases hbj : β j₀ = γ j₀
        · refine ⟨pmVal F (β j₀) * s, by rw [mul_pow, pmVal_sq, hs, one_mul], ?_⟩
          have hsub : substVar i₀ j₀ = C (pmVal F (β j₀)) := by simp [substVar, hbj]
          have hto : touchOdd (insert u rest) = touchOdd rest := by
            ext i; simp only [touchOdd, Finset.mem_filter, Finset.mem_univ, true_and]
            refine iff_of_eq (congrArg Odd (congrArg Finset.card (Finset.ext fun j => ?_)))
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hj : blkIdx i j = u
            · have hj0 : j = j₀ := congrArg Prod.snd
                (finProdFinEquiv.injective (hj.trans (finProdFinEquiv.apply_symm_apply u).symm))
              simp only [hj0, hbj, ne_eq, not_true_eq_false, and_false]
            · simp only [Finset.mem_insert, hj, false_or]
          rw [hsub, C_mul_eq_smul, smul_smul, hto]
        · let r : F := if β j₀ = true then 1 else -1
          have hr2 : r ^ 2 = 1 := by dsimp only [r]; split_ifs <;> simp
          have hsub : substVar i₀ j₀ = r • var i₀ := by dsimp only [substVar, r]; split_ifs <;> simp_all
          refine ⟨r * s, by rw [mul_pow, hr2, hs, one_mul], ?_⟩
          rw [hsub, smul_mul_assoc, mul_smul_comm, smul_smul,
            show (var i₀ : FourierMLPoly F n) * mono (touchOdd rest) =
              mono (symmDiff {i₀} (touchOdd rest)) from mono_mul_mono {i₀} _]
          congr 2; ext i
          simp only [mem_symmDiff, Finset.mem_singleton, touchOdd, Finset.mem_filter, Finset.mem_univ, true_and]
          have hfu : blkIdx i₀ j₀ = u := finProdFinEquiv.apply_symm_apply u
          by_cases hii : i = i₀
          · subst hii
            have hset : Finset.univ.filter (fun j => blkIdx i₀ j ∈ insert u rest ∧ β j ≠ γ j) =
                insert j₀ (Finset.univ.filter (fun j => blkIdx i₀ j ∈ rest ∧ β j ≠ γ j)) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨h1 | h1, hne⟩
                · left; exact congrArg Prod.snd (finProdFinEquiv.injective (h1.trans hfu.symm))
                · exact Or.inr ⟨h1, hne⟩
              · rintro (rfl | ⟨h1, hne⟩)
                · exact ⟨Or.inl hfu, hbj⟩
                · exact ⟨Or.inr h1, hne⟩
            have hnin : j₀ ∉ Finset.univ.filter (fun j => blkIdx i₀ j ∈ rest ∧ β j ≠ γ j) := by
              simp [hfu, hu]
            rw [hset, Finset.card_insert_of_notMem hnin, Nat.odd_add_one]; tauto
          · have heq : Finset.univ.filter (fun j => blkIdx i j ∈ insert u rest ∧ β j ≠ γ j) =
                Finset.univ.filter (fun j => blkIdx i j ∈ rest ∧ β j ≠ γ j) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨h1 | h1, hne⟩
                · exact absurd (congrArg Prod.fst (finProdFinEquiv.injective (h1.trans hfu.symm))) hii
                · exact ⟨h1, hne⟩
              · rintro ⟨h1, hne⟩; exact ⟨Or.inr h1, hne⟩
            rw [heq]; simp [hii]
  have hS_supp : ∀ p : FourierMLPoly F (n * k), (S_hom p).supp ⊆ p.supp.image touchOdd := fun p => by
    have hlin : S_hom p = ∑ T ∈ p.supp, (p.coeff T * (hmono_S T).choose) • mono (touchOdd T) := by
      conv_lhs => rw [as_sum_supp p, map_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [map_smul]; conv_lhs => rw [(hmono_S T).choose_spec.2]; rw [smul_smul]
    rw [hlin]; exact supp_sum_image_of_eq p.supp _ _
  have htouch_sub : ∀ T : Finset (Fin (n * k)), touchOdd T ⊆ touchSet (n := n) (k := k) T := fun T i hi => by
    rw [mem_touchSet_iff]; simp only [touchOdd, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨?_, ?_⟩
    · by_contra hno; push Not at hno
      have hemp : Finset.univ.filter (fun j => blkIdx i j ∈ T ∧ β j ≠ γ j) = ∅ := by ext j; simp [hno j]
      rw [hemp, Finset.card_empty] at hi; exact Nat.not_odd_zero hi
    · by_contra hall; push Not at hall
      have hfull : Finset.univ.filter (fun j => blkIdx i j ∈ T ∧ β j ≠ γ j) =
          Finset.univ.filter (fun j => β j ≠ γ j) := by ext j; simp [hall j]
      have hcard := card_xor_mod_two β γ Finset.univ
      have hpar' : (Finset.univ.filter fun j => β j = true).card % 2 =
          (Finset.univ.filter fun j => γ j = true).card % 2 := by
        dsimp only [parityBool] at hpar
        have hbmod := Nat.mod_two_eq_zero_or_one (Finset.univ.filter fun j => β j = true).card
        have hgmod := Nat.mod_two_eq_zero_or_one (Finset.univ.filter fun j => γ j = true).card
        rcases hbmod with hbm | hbm <;> rcases hgmod with hgm | hgm <;> simp_all
      rw [← hfull] at hcard
      have hev : (Finset.univ.filter (fun j => blkIdx i j ∈ T ∧ β j ≠ γ j)).card % 2 = 0 := by
        rw [hcard, Nat.add_mod, hpar']; omega
      obtain ⟨m, hm⟩ := hi; omega
  have htouch_sd : ∀ S₁ S₂ : Finset (Fin (n * k)),
      symmDiff (touchOdd S₁) (touchOdd S₂) = touchOdd (symmDiff S₁ S₂) := fun S₁ S₂ => by
    obtain ⟨s₁, hs₁, h1⟩ := hmono_S S₁; obtain ⟨s₂, hs₂, h2''⟩ := hmono_S S₂
    obtain ⟨s₃, hs₃, h3⟩ := hmono_S (symmDiff S₁ S₂)
    have hmul : S_hom (mono S₁ * mono S₂) = S_hom (mono S₁) * S_hom (mono S₂) := map_mul S_hom _ _
    rw [mono_mul_mono, h1, h2'', h3, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      mono_mul_mono] at hmul
    have hs12 : s₁ * s₂ ≠ 0 := fun h => by
      have := congrArg (· ^ 2) h; rw [mul_pow, hs₁, hs₂, one_mul, zero_pow (by decide)] at this
      exact one_ne_zero this
    have hs3' : s₃ ≠ 0 := fun h => by rw [h, zero_pow (by decide)] at hs₃; exact one_ne_zero hs₃.symm
    have hsup1 : (s₃ • mono (touchOdd (symmDiff S₁ S₂)) : FourierMLPoly F n).supp =
        {touchOdd (symmDiff S₁ S₂)} := by
      ext U; rw [mem_supp_iff, smul_coeff, mono_coeff]; split_ifs with hU <;> simp [hU, hs3']
    have hsup2 : ((s₁ * s₂) • mono (symmDiff (touchOdd S₁) (touchOdd S₂)) : FourierMLPoly F n).supp =
        {symmDiff (touchOdd S₁) (touchOdd S₂)} := by
      ext U; rw [mem_supp_iff, smul_coeff, mono_coeff]; split_ifs with hU <;> simp [hU, hs12]
    have heq := congrArg FourierMLPoly.supp hmul; rw [hsup1, hsup2] at heq
    exact Finset.singleton_injective heq.symm
  have hget_lift : ∀ (xs : List (FourierMLPoly F n)) (v : Nat),
      S_hom ((xs.map (liftPolyML h2 g)).getD v 0) = xs.getD v 0 := fun xs v => by
    induction xs generalizing v with
    | nil => simp [List.getD]
    | cons _ _ ih => cases v with
      | zero => simp [List.getD, hlift_id]
      | succ w => simpa [List.getD] using ih w
  let π₀ : FourierSoSProof F eqs ineqs :=
    { eqTerms := π.eqTerms.map fun t => (t.1, S_hom t.2)
      eqValid := fun t ht => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        have hv := π.eqValid u hu; simp only [List.length_map] at hv; exact hv
      sqTerms := π.sqTerms.map fun t => ⟨t.coeff, t.coeff_nonneg, t.ineqIdx, S_hom t.poly⟩
      sqValid := fun t ht v hv => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        have hv' := π.sqValid u hu v hv; simp only [List.length_map] at hv'; exact hv'
      sum_eq_neg_one := by
        have h0 := congrArg S_hom π.sum_eq_neg_one
        rw [map_neg, map_one, map_add] at h0
        have heq_m : ∀ ts : List (Nat × FourierMLPoly F (n * k)),
            (List.map (fun t => t.2 * eqs.getD t.1 0) (ts.map fun t => (t.1, S_hom t.2))).sum =
            S_hom (ts.map fun t => t.2 * (eqs.map (liftPolyML h2 g)).getD t.1 0).sum := fun ts => by
          induction ts with | nil => simp | cons _ _ ih =>
            rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
              map_add, map_mul, hget_lift, ih]
        have hsq_m : ∀ (fn : FourierSoSSqTerm F n → FourierMLPoly F n)
            (gn : FourierSoSSqTerm F (n * k) → FourierMLPoly F (n * k))
            (ts : List (FourierSoSSqTerm F (n * k))),
            (∀ t, fn ⟨t.coeff, t.coeff_nonneg, t.ineqIdx, S_hom t.poly⟩ = S_hom (gn t)) →
            ((ts.map fun t => ⟨t.coeff, t.coeff_nonneg, t.ineqIdx, S_hom t.poly⟩).map fn).sum =
              S_hom (ts.map gn).sum := fun fn gn ts hfg => by
          induction ts with | nil => simp | cons t _ ih =>
            rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
              map_add, hfg t, ih]
        rw [← h0]; congr 1
        · exact heq_m π.eqTerms
        · refine hsq_m _ _ π.sqTerms fun t => ?_
          dsimp only; cases t.ineqIdx with
          | none => rw [map_smul, map_mul, map_pow, map_one]
          | some _ => rw [map_smul, map_mul, map_pow, hget_lift] }
  have hz_eq : ∀ t ∈ π.eqTerms, eqFatSet (n := n) (k := k) d t.2 = ∅ := fun t ht => by
    have hm : (eqFatSet (n := n) (k := k) d t.2).card ≤ fatCount (n := n) (k := k) d π := by
      change _ ≤ (π.eqTerms.map _).sum + (π.sqTerms.map _).sum
      exact le_trans (List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun u : Nat × FourierMLPoly F (n * k) => (eqFatSet (n := n) (k := k) d u.2).card) ht))
        (Nat.le_add_right _ _)
    rw [hz, Nat.le_zero, Finset.card_eq_zero] at hm; exact hm
  have hz_sq : ∀ t ∈ π.sqTerms, sqFatPairs (n := n) (k := k) d t.poly = ∅ := fun t ht => by
    have hm : (sqFatPairs (n := n) (k := k) d t.poly).card ≤ fatCount (n := n) (k := k) d π := by
      change _ ≤ (π.eqTerms.map _).sum + (π.sqTerms.map _).sum
      exact le_trans (List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun u : FourierSoSSqTerm F (n * k) => (sqFatPairs (n := n) (k := k) d u.poly).card) ht))
        (Nat.le_add_left _ _)
    rw [hz, Nat.le_zero, Finset.card_eq_zero] at hm; exact hm
  have hq : π₀.qDeg ≤ d := by
    rw [π₀.qDeg_le_iff]; refine ⟨fun t ht => ?_, fun t ht U₁ hU₁ U₂ hU₂ => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; apply Finset.sup_le; intro U hU
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp (hS_supp u.2 hU)
      have hnf : S ∉ eqFatSet (n := n) (k := k) d u.2 := by rw [hz_eq u hu]; exact Finset.notMem_empty S
      have hcard : (touchSet (n := n) (k := k) S).card ≤ d := by
        by_contra hlt; push Not at hlt; exact hnf (Finset.mem_filter.mpr ⟨hS, hlt⟩)
      exact le_trans (Finset.card_le_card (htouch_sub S)) hcard
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp (hS_supp u.poly hU₁)
      obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp (hS_supp u.poly hU₂); rw [htouch_sd]
      have hnf : (S₁, S₂) ∉ sqFatPairs (n := n) (k := k) d u.poly := by
        rw [hz_sq u hu]; exact Finset.notMem_empty _
      have hcard : (touchSet (n := n) (k := k) (symmDiff S₁ S₂)).card ≤ d := by
        by_contra hlt; push Not at hlt; exact hnf (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS₁, hS₂⟩, hlt⟩)
      exact le_trans (Finset.card_le_card (htouch_sub _)) hcard
  obtain ⟨π', hred, _⟩ := sos_qDeg_le_implies_redDeg_le_two_mul π₀ hq; exact ⟨π', hred⟩

private theorem sokolov_adaptive_collapse {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n k d L : Nat} (g : SymmGadget k) (hg : IsCompliantGadget g)
    (P : Nat → List (FourierMLPoly F n) → List (FourierMLPoly F n) → Prop)
    (hP_step : ∀ t eqs' ineqs' i, P t eqs' ineqs' →
      ∃ b : Bool, P (t + 1) (eqs'.map (restrictVarML i (pmVal F b)))
        (ineqs'.map (restrictVarML i (pmVal F b)))) :
    ∀ (t₀ : Nat) (eqs ineqs : List (FourierMLPoly F n))
      (π : FourierSoSProof F (eqs.map (liftPolyML (two_ne_zero (α := F)) g))
        (ineqs.map (liftPolyML (two_ne_zero (α := F)) g))),
      P t₀ eqs ineqs →
      (n * k ^ 2 - (d + 1)) ^ L * fatCount (n := n) (k := k) d π < (n * k ^ 2) ^ L →
      ∃ (t : Nat) (eqs' ineqs' : List (FourierMLPoly F n)) (π' : FourierSoSProof F eqs' ineqs'),
        t ≤ t₀ + L ∧ P t eqs' ineqs' ∧ π'.redDeg ≤ 2 * d := by
  induction L with
  | zero =>
      intro t₀ eqs ineqs π hP hfc
      simp only [pow_zero, one_mul, Nat.lt_one_iff] at hfc
      obtain ⟨π', hred⟩ := subst_collapse_of_zero_fat g hg eqs ineqs π hfc
      exact ⟨t₀, eqs, ineqs, π', Nat.le_add_right _ 0, hP, hred⟩
  | succ L' ih =>
      intro t₀ eqs ineqs π hP hfc
      by_cases hfz : fatCount (n := n) (k := k) d π = 0
      · obtain ⟨π', hred⟩ := subst_collapse_of_zero_fat g hg eqs ineqs π hfz
        exact ⟨t₀, eqs, ineqs, π', Nat.le_add_right _ _, hP, hred⟩
      · have hpos : 0 < fatCount (n := n) (k := k) d π := Nat.pos_of_ne_zero hfz
        obtain ⟨i, j₁, j₂, _, hgood, hstep⟩ := symmetrize_step_fatDrop g hg eqs ineqs π hpos
        obtain ⟨b, hPb⟩ := hP_step t₀ eqs ineqs i hP
        obtain ⟨_, pi1, _, _, hfat1⟩ := hstep b
        have hact : activeFatCount d π (i, j₁, j₂) ≤ fatCount d π := by
          dsimp only [activeFatCount, fatCount]
          exact Nat.add_le_add
            (list_map_sum_le _ _ _ fun t => Finset.card_le_card (Finset.filter_subset _ _))
            (list_map_sum_le _ _ _ fun t => Finset.card_le_card (Finset.filter_subset _ _))
        have hd_le : d + 1 ≤ n * k ^ 2 := by
          have : 0 < (n * k ^ 2) * activeFatCount d π (i, j₁, j₂) :=
            lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos d) hpos) hgood
          have : 0 < n * k ^ 2 := Nat.pos_of_mul_pos_right this
          exact Nat.le_of_mul_le_mul_right (le_trans hgood (Nat.mul_le_mul_left _ hact)) hpos
        have hstep_drop : (n * k ^ 2) * fatCount d pi1 ≤ (n * k ^ 2 - (d + 1)) * fatCount d π := by
          zify [hd_le, hact] at hfat1 hgood ⊢; nlinarith
        have hsmall1 : (n * k ^ 2 - (d + 1)) ^ L' * fatCount d pi1 < (n * k ^ 2) ^ L' := by
          have hnM : 0 < n * k ^ 2 := Nat.lt_of_lt_of_le (Nat.succ_pos d) hd_le
          have hmul : (n * k ^ 2) * ((n * k ^ 2 - (d + 1)) ^ L' * fatCount d pi1) <
              (n * k ^ 2) * (n * k ^ 2) ^ L' := by
            calc (n * k ^ 2) * ((n * k ^ 2 - (d + 1)) ^ L' * fatCount d pi1)
                = (n * k ^ 2 - (d + 1)) ^ L' * ((n * k ^ 2) * fatCount d pi1) := by ring
              _ ≤ (n * k ^ 2 - (d + 1)) ^ L' * ((n * k ^ 2 - (d + 1)) * fatCount d π) :=
                  Nat.mul_le_mul_left _ hstep_drop
              _ = (n * k ^ 2 - (d + 1)) ^ (L' + 1) * fatCount d π := by rw [pow_succ]; ring
              _ < (n * k ^ 2) ^ (L' + 1) := hfc
              _ = (n * k ^ 2) * (n * k ^ 2) ^ L' := by rw [pow_succ]; ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        obtain ⟨t, eqs', ineqs', π', ht_le, hPt, hred⟩ := ih (t₀ + 1)
          (eqs.map (restrictVarML i (pmVal F b)))
          (ineqs.map (restrictVarML i (pmVal F b))) pi1 hPb hsmall1
        exact ⟨t, eqs', ineqs', π', by omega, hPt, hred⟩

private theorem restrictListML_append_singleton {F : Type} [Field F] {m : Nat}
    (ρ : List (Fin m × F)) (x : Fin m × F) (p : FourierMLPoly F m) :
    restrictListML (ρ ++ [x]) p = restrictVarML x.1 x.2 (restrictListML ρ p) := by
  induction ρ generalizing p with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- **Sokolov Theorem 4.1 (`sokolov_thm_4_1`):**
Over any ordered field `F`, if `(eqs, ineqs)` lifted by a compliant symmetric gadget `g : SymmGadget k`
admits a `{±1}` `SOS` proof `π` satisfying `(n * k^2 - (d + 1))^L * π.qSize < (n * k^2)^L`,
then there exists a partial `{±1}` assignment `ρ` of length `≤ L` such that `(eqs \ ρ, ineqs \ ρ)`
admits a `{±1}` `SOS` proof of reduced degree `≤ 2 * d`. -/
theorem sokolov_thm_4_1 {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n k : Nat} (g : SymmGadget k) (hg : IsCompliantGadget g)
    (eqs ineqs : List (FourierMLPoly F n)) (d L : Nat)
    (π : FourierSoSProof F (eqs.map (liftPolyML (two_ne_zero (α := F)) g))
      (ineqs.map (liftPolyML (two_ne_zero (α := F)) g))) :
    ((n * k ^ 2 - (d + 1)) ^ L * π.qSize < (n * k ^ 2) ^ L) →
    ∃ (ρ : List (Fin n × Bool)), ρ.length ≤ L ∧
      ∃ π' : FourierSoSProof F
        (eqs.map (restrictListML (ρ.map fun p => (p.1, pmVal F p.2))))
        (ineqs.map (restrictListML (ρ.map fun p => (p.1, pmVal F p.2)))),
        π'.redDeg ≤ 2 * d := by
  intro hsmall
  let P : Nat → List (FourierMLPoly F n) → List (FourierMLPoly F n) → Prop :=
    fun t eqs' ineqs' => ∃ ρ : List (Fin n × Bool), ρ.length = t ∧
      eqs' = eqs.map (restrictListML (ρ.map fun p => (p.1, pmVal F p.2))) ∧
      ineqs' = ineqs.map (restrictListML (ρ.map fun p => (p.1, pmVal F p.2)))
  have hP0 : P 0 eqs ineqs := ⟨[], rfl, by simp [restrictListML], by simp [restrictListML]⟩
  have hP_step : ∀ t eqs' ineqs' i, P t eqs' ineqs' →
      ∃ b : Bool, P (t + 1) (eqs'.map (restrictVarML i (pmVal F b)))
        (ineqs'.map (restrictVarML i (pmVal F b))) := fun _ _ _ i ⟨ρ, hlen, heq, hin⟩ => by
    refine ⟨true, ρ ++ [(i, true)], by simp [hlen], ?_, ?_⟩
    · rw [heq, List.map_map]
      refine List.map_congr_left fun p _ => ?_
      dsimp only [Function.comp_def]
      rw [List.map_append, List.map_cons, List.map_nil, restrictListML_append_singleton]
    · rw [hin, List.map_map]
      refine List.map_congr_left fun p _ => ?_
      dsimp only [Function.comp_def]
      rw [List.map_append, List.map_cons, List.map_nil, restrictListML_append_singleton]
  have hfc0 : (n * k ^ 2 - (d + 1)) ^ L * fatCount (n := n) (k := k) d π < (n * k ^ 2) ^ L :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (fatCount_le_qSize d π)) hsmall
  obtain ⟨t, eqs', ineqs', π', ht, ⟨ρ, hlen, heq, hin⟩, hred⟩ :=
    sokolov_adaptive_collapse g hg P hP_step 0 eqs ineqs π hP0 hfc0
  subst heq; subst hin
  exact ⟨ρ, by omega, π', hred⟩

private theorem sos_proof_two_le_size {F : Type} [Field F] [LinearOrder F] {n : Nat}
    {eqs ineqs : List (FourierMLPoly F n)} (π : FourierSoSProof F eqs ineqs) : 2 ≤ π.size := by
  have hnz : (∃ t ∈ π.eqTerms, t.2 ≠ 0) ∨ (∃ t ∈ π.sqTerms, t.poly ≠ 0) := by
    by_contra hno; push Not at hno
    have he1 : ∀ ts : List (Nat × FourierMLPoly F n), (∀ t ∈ ts, t.2 = 0) →
        (ts.map fun t => t.2 * eqs.getD t.1 0).sum = 0 := fun ts hz => by
      induction ts with | nil => simp | cons t _ ih =>
        simp only [List.map_cons, List.sum_cons, hz t List.mem_cons_self, zero_mul,
          ih fun u hu => hz u (List.mem_cons_of_mem _ hu), add_zero]
    have hs1 : ∀ (f : FourierSoSSqTerm F n → FourierMLPoly F n), (∀ t, t.poly = 0 → f t = 0) →
        ∀ ts : List (FourierSoSSqTerm F n), (∀ t ∈ ts, t.poly = 0) → (ts.map f).sum = 0 := by
      intro f hf ts htz; induction ts with | nil => simp | cons t _ ih =>
        rw [List.map_cons, List.sum_cons, hf t (htz t List.mem_cons_self), zero_add]
        exact ih fun u hu => htz u (List.mem_cons_of_mem _ hu)
    have h0 := π.sum_eq_neg_one
    rw [he1 π.eqTerms hno.1, hs1 _ (fun t ht => by
      rw [ht, zero_pow (by decide), zero_mul, smul_zero]) π.sqTerms hno.2, add_zero] at h0
    have h0' := congrArg (eval (fun _ => (1 : F))) h0
    simp only [eval_zero, eval_neg, eval_one] at h0'
    exact zero_ne_one (neg_eq_zero.mp h0'.symm).symm
  dsimp only [FourierSoSProof.size]
  rcases hnz with ⟨t, ht, hne⟩ | ⟨t, ht, hne⟩
  · have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun t : Nat × FourierMLPoly F n => t.2.msize) ht)
    have := msize_pos_of_ne_zero hne; omega
  · have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun t : FourierSoSSqTerm F n => t.poly.msize) ht)
    have := msize_pos_of_ne_zero hne; omega

/-- **Sokolov Theorem 4.2 (`sokolov_thm_4_2`):**
If `(eqs, ineqs)` has bounded constraint degree `≤ d₀` and requires `SOS_{±1}` degree `≥ d₁ ≥ d₀`,
and `g : SymmGadget k` is compliant, then every `{±1}` `SOS` refutation `π` of `(eqs ∘ g, ineqs ∘ g)`
has size `π.size ≥ Real.exp ((d₁ - d₀)^2 / (300 * k^2 * n))`. -/
theorem sokolov_thm_4_2 {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n k d₀ d₁ : Nat} (hn : 1 ≤ n) (_hd : d₀ ≤ d₁)
    (g : SymmGadget k) (hg : IsCompliantGadget g)
    (eqs ineqs : List (FourierMLPoly F n))
    (heq_deg : ∀ f ∈ eqs, f.deg ≤ d₀) (hineq_deg : ∀ h ∈ ineqs, h.deg ≤ d₀)
    (hlb : ∀ π₀ : FourierSoSProof F eqs ineqs, d₁ ≤ π₀.deg)
    (π : FourierSoSProof F (eqs.map (liftPolyML (two_ne_zero (α := F)) g))
      (ineqs.map (liftPolyML (two_ne_zero (α := F)) g))) :
    Real.exp (((d₁ - d₀ : Nat) : ℝ) ^ 2 / (300 * (k : ℝ) ^ 2 * (n : ℝ))) ≤ (π.size : ℝ) := by
  have hk2 : 2 ≤ k := hg.1
  set Δ := d₁ - d₀
  by_cases hsmallΔ : Δ < 6
  · have hnum : ((Δ : ℝ) ^ 2) / (300 * (k : ℝ) ^ 2 * (n : ℝ)) ≤ 1 / 2 := by
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hden : (1200 : ℝ) ≤ 300 * (k : ℝ) ^ 2 * (n : ℝ) := by nlinarith
      have hdR : (Δ : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.mp hsmallΔ
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [Real.exp_neg] at h1; have hp := Real.exp_pos (1 / 2 : ℝ)
      have hm := mul_le_mul_of_nonneg_left h1 hp.le; rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
    have h2sz : (2 : ℝ) ≤ (π.size : ℝ) := by exact_mod_cast sos_proof_two_le_size π
    exact le_trans (Real.exp_le_exp.mpr hnum) (le_trans hexp_half h2sz)
  · have h6 : 6 ≤ Δ := Nat.le_of_not_lt hsmallΔ
    let L := Δ / 6; let d := Δ / 6
    have hL1 : 1 ≤ L := Nat.div_pos h6 (by decide)
    have hq_ineq : 85 * (d + 1) * L ≥ Δ ^ 2 := by
      have hdL : d = L := rfl
      have hdiv := Nat.div_add_mod Δ 6
      have hmod := Nat.mod_lt Δ (by decide : 0 < 6)
      have hΔle : Δ ≤ 6 * L + 5 := by change Δ ≤ 6 * (Δ / 6) + 5; omega
      rw [hdL]; nlinarith
    have hcontra : ∀ π₀ : FourierSoSProof F eqs ineqs, Δ ≤ π₀.redDeg := fun π₀ => by
      have h1 := hlb π₀; have h2' := π₀.deg_le_redDeg_add heq_deg hineq_deg; omega
    by_contra hlt; push Not at hlt
    have hM_pos : (0 : ℝ) < (n * k ^ 2 : Nat) := by positivity
    by_cases hdn : n ≤ d
    · have hfz : fatCount (n := n) (k := k) d π = 0 := by
        have hnofat : ∀ T : Finset (Fin (n * k)), ¬ (d < (touchSet (n := n) (k := k) T).card) := fun T hlt => by
          have : (touchSet (n := n) (k := k) T).card ≤ n := by
            simpa using Finset.card_le_univ (touchSet (n := n) (k := k) T)
          omega
        have hz_eq : ∀ ts : List (Nat × FourierMLPoly F (n * k)),
            (ts.map fun t => (eqFatSet (n := n) (k := k) d t.2).card).sum = 0 := fun ts => by
          induction ts with | nil => simp | cons t _ ih =>
            simp only [List.map_cons, List.sum_cons, ih, add_zero, Finset.card_eq_zero]
            exact Finset.eq_empty_iff_forall_notMem.mpr fun S hS => hnofat S (Finset.mem_filter.mp hS).2
        have hz_sq : ∀ ts : List (FourierSoSSqTerm F (n * k)),
            (ts.map fun t => (sqFatPairs (n := n) (k := k) d t.poly).card).sum = 0 := fun ts => by
          induction ts with | nil => simp | cons t _ ih =>
            simp only [List.map_cons, List.sum_cons, ih, add_zero, Finset.card_eq_zero]
            exact Finset.eq_empty_iff_forall_notMem.mpr fun pr hpr => hnofat _ (Finset.mem_filter.mp hpr).2
        dsimp only [fatCount]; rw [hz_eq, hz_sq]
      obtain ⟨π', hred⟩ := subst_collapse_of_zero_fat g hg eqs ineqs π hfz
      have hlb' := hcontra π'; omega
    · have hdn' : d + 1 ≤ n := by omega
      have hd_M : d + 1 ≤ n * k ^ 2 := le_trans hdn' (Nat.le_mul_of_pos_right n (by positivity))
      have hq_bd : (π.qSize : ℝ) < Real.exp (((L * (d + 1) : Nat) : ℝ) / (n * k ^ 2 : Nat)) := by
        have hqs : (π.qSize : ℝ) ≤ (π.size : ℝ) ^ 2 := by exact_mod_cast π.qSize_le_size_sq
        have hsq_exp : (π.size : ℝ) ^ 2 < Real.exp (2 * (((Δ : ℝ) ^ 2) / (300 * (k : ℝ) ^ 2 * (n : ℝ)))) := by
          rw [show 2 * (((Δ : ℝ) ^ 2) / (300 * (k : ℝ) ^ 2 * (n : ℝ))) =
              ((2 : Nat) : ℝ) * (((Δ : ℝ) ^ 2) / (300 * (k : ℝ) ^ 2 * (n : ℝ))) by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by decide)
        have hrat : 2 * (((Δ : ℝ) ^ 2) / (300 * (k : ℝ) ^ 2 * (n : ℝ))) ≤
            ((L * (d + 1) : Nat) : ℝ) / (n * k ^ 2 : Nat) := by
          have hq85 : (Δ : ℝ) ^ 2 ≤ 85 * ((L * (d + 1) : Nat) : ℝ) := by
            exact_mod_cast (by nlinarith : Δ ^ 2 ≤ 85 * (L * (d + 1)))
          rw [show (300 * (k : ℝ) ^ 2 * (n : ℝ)) = 300 * ((n * k ^ 2 : Nat) : ℝ) by push_cast; ring,
            mul_div_assoc', div_le_div_iff₀ (by positivity) hM_pos]; nlinarith
        exact lt_of_le_of_lt hqs (lt_of_lt_of_le hsq_exp (Real.exp_le_exp.mpr hrat))
      have h1_sub : (((n * k ^ 2 - (d + 1) : Nat) : ℝ) / (n * k ^ 2 : Nat)) ^ L ≤
          Real.exp (-(((L * (d + 1) : Nat) : ℝ) / (n * k ^ 2 : Nat))) := by
        have hx : ((n * k ^ 2 - (d + 1) : Nat) : ℝ) / (n * k ^ 2 : Nat) =
            1 - ((d + 1 : Nat) : ℝ) / (n * k ^ 2 : Nat) := by rw [Nat.cast_sub hd_M]; field_simp
        have hle_exp : 1 - ((d + 1 : Nat) : ℝ) / (n * k ^ 2 : Nat) ≤
            Real.exp (-(((d + 1 : Nat) : ℝ) / (n * k ^ 2 : Nat))) := by
          linarith [Real.add_one_le_exp (-(((d + 1 : Nat) : ℝ) / (n * k ^ 2 : Nat)))]
        have hnn : 0 ≤ ((n * k ^ 2 - (d + 1) : Nat) : ℝ) / (n * k ^ 2 : Nat) := by positivity
        calc (((n * k ^ 2 - (d + 1) : Nat) : ℝ) / (n * k ^ 2 : Nat)) ^ L
            ≤ (Real.exp (-(((d + 1 : Nat) : ℝ) / (n * k ^ 2 : Nat)))) ^ L :=
              pow_le_pow_left₀ hnn (le_trans (le_of_eq hx) hle_exp) L
          _ = Real.exp (-(((L * (d + 1) : Nat) : ℝ) / (n * k ^ 2 : Nat))) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hreal_mul : ((n * k ^ 2 - (d + 1) : Nat) : ℝ) ^ L * (π.qSize : ℝ) < ((n * k ^ 2 : Nat) : ℝ) ^ L := by
        have hdiv_lt : (π.qSize : ℝ) * (((n * k ^ 2 - (d + 1) : Nat) : ℝ) / (n * k ^ 2 : Nat)) ^ L < 1 := by
          calc (π.qSize : ℝ) * (((n * k ^ 2 - (d + 1) : Nat) : ℝ) / (n * k ^ 2 : Nat)) ^ L
              ≤ (π.qSize : ℝ) * Real.exp (-(((L * (d + 1) : Nat) : ℝ) / (n * k ^ 2 : Nat))) :=
                mul_le_mul_of_nonneg_left h1_sub (Nat.cast_nonneg _)
            _ < Real.exp (((L * (d + 1) : Nat) : ℝ) / (n * k ^ 2 : Nat)) *
                  Real.exp (-(((L * (d + 1) : Nat) : ℝ) / (n * k ^ 2 : Nat))) :=
                mul_lt_mul_of_pos_right hq_bd (Real.exp_pos _)
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [div_pow] at hdiv_lt; have hp_pos : (0 : ℝ) < ((n * k ^ 2 : Nat) : ℝ) ^ L := pow_pos hM_pos L
        rwa [mul_div_assoc', div_lt_one hp_pos, mul_comm] at hdiv_lt
      have hnat_mul : (n * k ^ 2 - (d + 1)) ^ L * π.qSize < (n * k ^ 2) ^ L := by exact_mod_cast hreal_mul
      have hfc0 : (n * k ^ 2 - (d + 1)) ^ L * fatCount (n := n) (k := k) d π < (n * k ^ 2) ^ L :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (fatCount_le_qSize d π)) hnat_mul
      let P : Nat → List (FourierMLPoly F n) → List (FourierMLPoly F n) → Prop :=
        fun t eqs' ineqs' => ∀ π₀ : FourierSoSProof F eqs' ineqs', Δ - 3 * t ≤ π₀.redDeg
      have hP_step : ∀ t eqs' ineqs' i, P t eqs' ineqs' →
          ∃ b : Bool, P (t + 1) (eqs'.map (restrictVarML i (pmVal F b)))
            (ineqs'.map (restrictVarML i (pmVal F b))) := fun t eqs' ineqs' i hPt => by
        obtain ⟨b, hb⟩ := sos_redDeg_drop_le_three i eqs' ineqs' (Δ - 3 * t) hPt
        refine ⟨b, fun π₀ => ?_⟩
        have hb' : Δ - 3 * t - 3 ≤ π₀.redDeg := by cases b <;> exact hb π₀
        omega
      obtain ⟨t, eqs', ineqs', π', ht_le, hPt, hred⟩ := sokolov_adaptive_collapse g hg P hP_step
        0 eqs ineqs π (fun π₀ => by rw [Nat.mul_zero, Nat.sub_zero]; exact hcontra π₀) hfc0
      have hlb' := hPt π'; omega

/-- **Sokolov Corollary 4.3 (`sokolov_cor_4_3`):**
Under the same hypotheses as `sokolov_thm_4_2`, every `{±1}` `PCR` refutation `π : FourierPCRMLProof`
of `eqs ∘ g` has size `2 * π.size ≥ Real.exp ((d₁ - d₀)^2 / (600 * k^2 * n))`. -/
theorem sokolov_cor_4_3 {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n k d₀ d₁ : Nat} (hn : 1 ≤ n) (hd : d₀ ≤ d₁)
    (g : SymmGadget k) (hg : IsCompliantGadget g)
    (eqs : List (FourierMLPoly F n)) (heq_deg : ∀ f ∈ eqs, f.deg ≤ d₀)
    (hlb : ∀ π₀ : FourierSoSProof F eqs [], d₁ ≤ π₀.deg)
    (π : FourierPCRMLProof F (eqs.map (liftPolyML (two_ne_zero (α := F)) g))) :
    Real.exp (((d₁ - d₀ : Nat) : ℝ) ^ 2 / (600 * (k : ℝ) ^ 2 * (n : ℝ))) ≤ 2 * (π.size : ℝ) := by
  obtain ⟨π', _, _, hsz⟩ := berkholz_fourier_pcr_to_sos π
  have h42 := sokolov_thm_4_2 hn hd g hg eqs [] heq_deg (fun _ h => nomatch h) hlb π'
  have h1 : 1 ≤ π.size := by dsimp only [FourierPCRMLProof.size]; exact Nat.le_add_left _ _
  have hsz4 : (π'.size : ℝ) ≤ 4 * (π.size : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : π'.size ≤ 4 * π.size ^ 2)
  have hsq : Real.exp (((d₁ - d₀ : Nat) : ℝ) ^ 2 / (600 * (k : ℝ) ^ 2 * (n : ℝ))) ^ 2 ≤
      (2 * (π.size : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul, show (2 : Nat) * (((d₁ - d₀ : Nat) : ℝ) ^ 2 / (600 * (k : ℝ) ^ 2 * (n : ℝ))) =
        ((d₁ - d₀ : Nat) : ℝ) ^ 2 / (300 * (k : ℝ) ^ 2 * (n : ℝ)) by push_cast; ring]
    rw [show (2 * (π.size : ℝ)) ^ 2 = 4 * (π.size : ℝ) ^ 2 by ring]; linarith
  nlinarith [Real.exp_pos (((d₁ - d₀ : Nat) : ℝ) ^ 2 / (600 * (k : ℝ) ^ 2 * (n : ℝ)))]

end GadgetSymmetryLifting

/-! ## Section 5: Tseitin ∘ `MAJ_3` Exponential Separation & `𝔽₂` Characteristic Contrast -/

section TseitinMaj3Separation

private theorem polyDeg_list_prod_X_le {R : Type} [CommRing R] {m : Nat} (es : List (Fin m)) :
    polyDeg ((es.map MvPolynomial.X).prod : MvPolynomial (Fin m) R) ≤ es.length := by
  induction es with
  | nil => simp [polyDeg]
  | cons e rest ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons]
      have hm := polyDeg_mul_le' (MvPolynomial.X e : MvPolynomial (Fin m) R) (rest.map MvPolynomial.X).prod
      have hx := PNP.AlgebraicProofCore.polyDeg_X_le (R := R) e; omega

private theorem polyDeg_fourierVertexPoly_le {F : Type} [Field F] (G : TseitinGraph)
    (χ : Fin G.numV → Bool) (v : Fin G.numV) : polyDeg (fourierVertexPoly F G χ v) ≤ (incEdges G v).length := by
  dsimp only [fourierVertexPoly]
  exact le_trans (polyDeg_sub_le' _ _) (max_le (polyDeg_list_prod_X_le _) (by rw [polyDeg_C_eq_zero']; omega))

private theorem mvToFourierML_fourierEdgePoly {F : Type} [Field F] (G : TseitinGraph) (e : Fin G.numE) :
    mvToFourierML F G.numE (fourierEdgePoly F G e) = 0 := by
  dsimp only [fourierEdgePoly]; rw [map_sub, map_pow, mvToFourierML_X, var_sq, map_one, sub_self]

/-- Every axiom of `(tseitinFourierSys F (explicitTseitinGraph n) χ).map (mvToFourierML F _)` has
degree `≤ 22` (`O(1)` constraint width). -/
theorem tseitinFourierSys_deg_le {F : Type} [Field F] (n : Nat) (hn : 64 ≤ n)
    (χ : Fin (explicitTseitinGraph n).numV → Bool) (hodd : totalCharge (explicitTseitinGraph n) χ = true) :
    ∀ f ∈ (tseitinFourierSys F (explicitTseitinGraph n) χ).map (mvToFourierML F _), f.deg ≤ 22 := by
  intro f hf; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  have hΔ := (explicit_mgt_tseitin_dagRes_exp_lb n hn χ hodd).1
  dsimp only [tseitinFourierSys] at hg; rcases List.mem_append.mp hg with he | hv
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp he; rw [mvToFourierML_fourierEdgePoly, deg_zero]; omega
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv
    exact le_trans (deg_mvToFourierML_le _) (le_trans (polyDeg_fourierVertexPoly_le _ _ v) (hΔ v))

/-- Linear `SOS_{±1}` degree lower bound (`≥ n / 200 - 21`) on the explicit expander Fourier
Tseitin system over any ordered field `F`. -/
theorem tseitinFourierSys_fourierSoS_deg_lb {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (n : Nat) (hn : 4200 ≤ n)
    (χ : Fin (explicitTseitinGraph n).numV → Bool) (hodd : totalCharge (explicitTseitinGraph n) χ = true)
    (π₀ : FourierSoSProof F ((tseitinFourierSys F (explicitTseitinGraph n) χ).map
      (mvToFourierML F (explicitTseitinGraph n).numE)) []) : n / 200 - 21 ≤ π₀.deg := by
  have hΔ := (explicit_mgt_tseitin_dagRes_exp_lb n (by omega) χ hodd).1
  let ts := tseitinFourierSys F (explicitTseitinGraph n) χ
  have heqB : ∀ j (_hj : j < ts.length), mvToFourierML F _ ts[j] ≠ 0 →
      ∀ t ∈ π₀.eqTerms, t.1 = j → t.2.deg + polyDeg ts[j] ≤ π₀.deg + 22 := by
    intro j hj hnz t ht _; have hπd := ((π₀.deg_le_iff π₀.deg).mp le_rfl).1 t ht
    have hmem := List.getElem_mem hj; dsimp only [ts, tseitinFourierSys] at hmem
    have hdeg22 : polyDeg ts[j] ≤ 22 := by
      rcases List.mem_append.mp hmem with he | hv
      · obtain ⟨e, _, heq⟩ := List.mem_map.mp he; exfalso
        exact hnz (by dsimp only [ts, tseitinFourierSys]; rw [← heq]; exact mvToFourierML_fourierEdgePoly _ e)
      · obtain ⟨v, _, heq⟩ := List.mem_map.mp hv; dsimp only [ts, tseitinFourierSys]; rw [← heq]
        exact le_trans (polyDeg_fourierVertexPoly_le _ _ v) (hΔ v)
    omega
  obtain ⟨π', hπ'd⟩ := fourierSoS_to_fourierPsatz ts π₀ (π₀.deg + 22) (Nat.le_add_right _ _) heqB
  have hgrig := (grigoriev_explicit_tseitin_sos_degree_lb (F := F) n hn χ hodd).1 π'; omega

/-- Exponential `SOS_{±1}` size lower bound (`exp(n / 10^10)`) for the explicit expander Tseitin
system lifted by compliant gadget `maj3` over any ordered field `F`. -/
theorem tseitin_maj3_sos_exp_lb {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (n : Nat) (hn : 20000 ≤ n) (χ : Fin (explicitTseitinGraph n).numV → Bool)
    (hodd : totalCharge (explicitTseitinGraph n) χ = true) (π : FourierSoSProof F
      (((tseitinFourierSys F (explicitTseitinGraph n) χ).map (mvToFourierML F _)).map
        (liftPolyML (two_ne_zero (α := F)) maj3)) []) :
    Real.exp ((n : ℝ) / (10 ^ 10 : ℝ)) ≤ (π.size : ℝ) := by
  let G := explicitTseitinGraph n
  have hE_pos : 1 ≤ G.numE := numE_pos_of_connected
    (explicit_grigorievHyp n (by omega) 0 (by omega)).conn (by change 2 ≤ n; omega)
  have hE_le : G.numE ≤ 22 * n := (explicit_mgt_tseitin_dagRes_exp_lb n (by omega) χ hodd).2.1
  have h42 := sokolov_thm_4_2 hE_pos (by omega : 22 ≤ n / 200 - 21) maj3 maj3_isCompliant
    ((tseitinFourierSys F G χ).map (mvToFourierML F G.numE)) [] (tseitinFourierSys_deg_le n (by omega) χ hodd)
    (fun _ h => nomatch h) (fun π₀ => tseitinFourierSys_fourierSoS_deg_lb n (by omega) χ hodd π₀) π
  have hlin : (n : ℝ) / (10 ^ 10 : ℝ) ≤
      (((n / 200 - 21 - 22 : Nat) : ℝ) ^ 2 / (300 * (3 : ℝ) ^ 2 * (G.numE : ℝ))) := by
    have hgapR : (n : ℝ) ≤ 400 * ((n / 200 - 21 - 22 : Nat) : ℝ) := by exact_mod_cast (by omega : n ≤ _)
    have hER : (G.numE : ℝ) ≤ 22 * (n : ℝ) := by exact_mod_cast hE_le
    have hEposR : (0 : ℝ) < (G.numE : ℝ) := by exact_mod_cast hE_pos
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 : (n : ℝ) * (300 * 3 ^ 2 * (G.numE : ℝ)) ≤ 59400 * (n : ℝ) ^ 2 := by nlinarith
    have h2 : (n : ℝ) ^ 2 ≤ 160000 * ((n / 200 - 21 - 22 : Nat) : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact le_trans (Real.exp_le_exp.mpr hlin) h42

/-- Exponential `PCR^F_{±1}` size lower bound (`exp(n / (2 * 10^10)) / 2`) for `Tseitin ∘ maj3`
over any ordered field `F`. -/
theorem tseitin_maj3_fourier_pcr_exp_lb {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (n : Nat) (hn : 20000 ≤ n) (χ : Fin (explicitTseitinGraph n).numV → Bool)
    (hodd : totalCharge (explicitTseitinGraph n) χ = true) (π : FourierPCRMLProof F
      (((tseitinFourierSys F (explicitTseitinGraph n) χ).map (mvToFourierML F _)).map
        (liftPolyML (two_ne_zero (α := F)) maj3))) :
    Real.exp ((n : ℝ) / (2 * 10 ^ 10 : ℝ)) ≤ 2 * (π.size : ℝ) := by
  obtain ⟨π', _, _, hsz⟩ := berkholz_fourier_pcr_to_sos π
  have hsos := tseitin_maj3_sos_exp_lb n hn χ hodd π'
  have h1 : 1 ≤ π.size := by dsimp only [FourierPCRMLProof.size]; exact Nat.le_add_left _ _
  have hsz4 : (π'.size : ℝ) ≤ 4 * (π.size : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : π'.size ≤ 4 * π.size ^ 2)
  have hsq : Real.exp ((n : ℝ) / (2 * 10 ^ 10 : ℝ)) ^ 2 ≤ (2 * (π.size : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul, show (2 : Nat) * ((n : ℝ) / (2 * 10 ^ 10 : ℝ)) =
        (n : ℝ) / (10 ^ 10 : ℝ) by push_cast; ring]
    rw [show (2 * (π.size : ℝ)) ^ 2 = 4 * (π.size : ℝ) ^ 2 by ring]; linarith
  nlinarith [Real.exp_pos ((n : ℝ) / (2 * 10 ^ 10 : ℝ))]

/-- **Characteristic Separation Showcase (`tseitin_maj3_sos_pcr_f2_contrast`):**
On explicit expander Tseitin (`n ≥ 20000`), `NS_{𝔽₂}` refutes `tseitinCNF G χ` in degree `≤ 22`
(hence `SOS_{±1}` / `PCR` simulation of `NS_{𝔽₂}` fails cleanly), while over any ordered field `F`,
`Tseitin ∘ maj3` requires `exp(Ω(n))` size in both `SOS_{±1}` and `PCR^F_{±1}`. -/
theorem tseitin_maj3_sos_pcr_f2_contrast (n : Nat) (hn : 20000 ≤ n)
    (χ : Fin (explicitTseitinGraph n).numV → Bool) (hodd : totalCharge (explicitTseitinGraph n) χ = true) :
    (∃ π : PNP.AlgebraicProofCore.AlgNSRefutation (ZMod 2)
      ((tseitinCNF (explicitTseitinGraph n) χ).map (PNP.AlgebraicProofCore.clausePoly (ZMod 2))), π.deg ≤ 22) ∧
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
      (∀ π : FourierSoSProof F (((tseitinFourierSys F (explicitTseitinGraph n) χ).map
          (mvToFourierML F _)).map (liftPolyML (two_ne_zero (α := F)) maj3)) [],
        Real.exp ((n : ℝ) / (10 ^ 10 : ℝ)) ≤ (π.size : ℝ)) ∧
      (∀ π : FourierPCRMLProof F (((tseitinFourierSys F (explicitTseitinGraph n) χ).map
          (mvToFourierML F _)).map (liftPolyML (two_ne_zero (α := F)) maj3)),
        Real.exp ((n : ℝ) / (2 * 10 ^ 10 : ℝ)) ≤ 2 * (π.size : ℝ))) :=
  ⟨(ns_f2_not_simulated_by_sos_or_charNe2_pc n (by omega) χ hodd).1,
   fun _ _ _ _ => ⟨fun π => tseitin_maj3_sos_exp_lb n hn χ hodd π,
      fun π => tseitin_maj3_fourier_pcr_exp_lb n hn χ hodd π⟩⟩

end TseitinMaj3Separation

end PNP.SokolovGadgetSymmetrySoSLB

