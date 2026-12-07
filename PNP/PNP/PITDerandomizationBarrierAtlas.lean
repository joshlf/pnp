/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KabanetsImpagliazzoPITLowerBound

/-!
# `PIT` Derandomization Barrier Atlas: Schwartz–Zippel, Algebraic `NW-HSG`, and Kabanets–Impagliazzo

This top-level atlas synthesizes the complete `PIT` derandomization and hardness-versus-randomness
barrier across our four-module formalization:

1. **Black-Box `HSG` ↔ Algebraic Circuit Lower Bounds (`Section 1`):**
   - Proves the linear-algebraic converse of Algebraic Nisan–Wigderson (*Heintz–Schnorr 1980* /
     *Kabanets–Impagliazzo Section 5*): any finite hitting set `H ⊆ F^n` of cardinality `< 2^m`
     (`m ≤ n`) admits a nonzero multilinear vanishing polynomial `p` of total degree `≤ m` supported
     on the first `m` variables (`hittingSet_implies_multilinear_lb`), so every `ExplicitHSG F` of
     cardinality `< 2^m` yields an explicit multilinear polynomial outside size-`sizeBound n`,
     degree-`degBound n` circuits (`explicitHSG_implies_circuit_lb`).
   - Pairs this converse with the forward constructive Hensel–Newton Algebraic Nisan–Wigderson
     `ExplicitHSG` generator (`polyNW_hard_poly_implies_explicitHSG`, `hard_poly_implies_algNW_hsg`,
     `algNW_abstract_factoring_hsg`) in `blackbox_hsg_equivalence_summary`.

2. **Schwartz–Zippel, `PIT ∈ coRP`, and Non-Uniform `HSG` Synthesis (`Section 2`):**
   - Packages multivariate Schwartz–Zippel (`schwartz_zippel_zero_count_le`), `2^(-k)` error
     amplification (`pit_coRP_error_bound`, `pit_coRP_amplified_error_bound`), polynomial-size
     non-uniform hitting sets for unit-constant integer circuits (`unitConstCircuits_has_poly_hsg`),
     `inBitBoundedVP_iff_inUnitConstVP`, and the computable binary decider `circuitPITLang`.

3. **Grand `PIT` Derandomization Barrier Atlas (`Section 3`):**
   - Unifies randomized & non-uniform `PIT`, Algebraic `NW` `HSG` ↔ Circuit Lower Bounds, Valiant
     Permanent `VNP` membership & `PIT`-verifiable self-reducibility, `PIT ∈ P ∧ Perm ∈ VP`
     uniform collapses (`coNP = NP`, `Σ₂^p ⊆ NP`, `Σ₂^E ⊆ NEXP`), unconditional
     `tvQBF ∈ InBM_NEXP` & Impagliazzo–Kabanets–Wigderson `NEXP ⊆ P/poly` collapse, and the full
     **Kabanets–Impagliazzo Dichotomy** (`InBM_P circuitPITLang → NEXP ⊄ P/poly ∨ Perm ∉ VP`) in
     `pit_derandomization_barrier_atlas`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PITDerandomizationBarrierAtlas

open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.AlgebraicNisanWigdersonHSG
open PNP.ValiantPermanentSelfReduce
open PNP.ValiantPermanentAssembly
open PNP.KabanetsImpagliazzoShamirNEXP
open PNP.KabanetsImpagliazzoPITLowerBound
open PNP.ClockedAlternationCore
open PNP.WilliamsBinaryInstantiation
open PNP.ConstructiveKarpLipton
open PNP.UniformEPrMANearMaxBounds
open PNP.NearMaxCircuitAndLinearBounds
open PNP.OptimalProofSystems

private abbrev Word := List Bool

/-! ## Section 1: Black-Box `HSG` → Algebraic Circuit Lower Bounds -/

section BlackBoxHSGLowerBound

/-- Linear evaluation map sending multilinear coefficient vectors over `Finset (Fin m)` to their
point evaluations on `H : Finset (Fin n → F)` (embedded via the first `m` coordinates). -/
noncomputable def multilinearEvalMap (F : Type) [Field F] {n m : Nat} (hm : m ≤ n)
    (H : Finset (Fin n → F)) :
    (Finset (Fin m) → F) →ₗ[F] (H → F) where
  toFun c pt := ∑ S : Finset (Fin m), c S * ∏ i ∈ S, pt.1 (Fin.castLE hm i)
  map_add' c₁ c₂ := by
    ext pt
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext pt
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

/-- Characteristic exponent vector `∑_{i ∈ S} e_i` for a multilinear subset `S : Finset (Fin m)`. -/
noncomputable def multilinearExps {n m : Nat} (hm : m ≤ n) (S : Finset (Fin m)) : Fin n →₀ Nat :=
  ∑ i ∈ S, Finsupp.single (Fin.castLE hm i) 1

private theorem multilinearExps_apply {n m : Nat} (hm : m ≤ n) (S : Finset (Fin m)) (j : Fin m) :
    multilinearExps hm S (Fin.castLE hm j) = if j ∈ S then 1 else 0 := by
  classical
  unfold multilinearExps
  rw [Finsupp.finsetSum_apply]
  have hcast : ∀ i ∈ S, (Finsupp.single (Fin.castLE hm i) 1) (Fin.castLE hm j) =
      if i = j then (1 : Nat) else 0 := by
    intro i _
    rw [Finsupp.single_apply]
    have hinj : Fin.castLE hm i = Fin.castLE hm j ↔ i = j := by
      simp [Fin.ext_iff]
    simp only [hinj]
  rw [Finset.sum_congr rfl hcast]
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_coe]
  · simp only [hj, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_coe]

private theorem multilinearExps_injective {n m : Nat} (hm : m ≤ n) :
    Function.Injective (multilinearExps (n := n) hm) := by
  intro S₁ S₂ heq
  ext j
  have h := congrArg (fun f : Fin n →₀ Nat => f (Fin.castLE hm j)) heq
  rw [multilinearExps_apply, multilinearExps_apply] at h
  by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂ <;> simp [h1, h2] at h ⊢

private theorem multilinearExps_deg_le {n m : Nat} (hm : m ≤ n) (S : Finset (Fin m)) :
    (multilinearExps hm S).sum (fun _ e => e) ≤ m := by
  unfold multilinearExps
  have hsum_single : ∀ i : Fin m, (Finsupp.single (Fin.castLE hm i) (1 : Nat)).sum (fun _ e => e) = 1 :=
    fun i => Finsupp.sum_single_index rfl
  have hle : (∑ i ∈ S, Finsupp.single (Fin.castLE hm i) 1).sum (fun _ e => e) ≤
      ∑ i ∈ S, (Finsupp.single (Fin.castLE hm i) 1).sum (fun _ e => e) := by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a S ha ih =>
        rw [Finset.sum_cons]
        have hadd := Finsupp.sum_add_index (f := Finsupp.single (Fin.castLE hm a) 1)
          (g := ∑ i ∈ S, Finsupp.single (Fin.castLE hm i) 1)
          (h := fun _ e => e) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
        rw [hadd, Finset.sum_cons]
        omega
  calc (∑ i ∈ S, Finsupp.single (Fin.castLE hm i) 1).sum (fun _ e => e)
      ≤ ∑ i ∈ S, (Finsupp.single (Fin.castLE hm i) 1).sum (fun _ e => e) := hle
    _ = S.card := by simp [hsum_single]
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ S
    _ = m := by simp

private theorem eval_monomial_multilinearExps {R : Type} [CommRing R] {n m : Nat} (hm : m ≤ n)
    (pt : Fin n → R) (S : Finset (Fin m)) (r : R) :
    MvPolynomial.eval pt (MvPolynomial.monomial (multilinearExps hm S) r) =
      r * ∏ i ∈ S, pt (Fin.castLE hm i) := by
  rw [MvPolynomial.eval_monomial]
  congr 1
  unfold multilinearExps
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a S ha ih =>
      rw [Finset.sum_cons,
        Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add _ _ _)]
      change ((Finsupp.single (Fin.castLE hm a) 1).prod fun n e => pt n ^ e) *
          ((∑ i ∈ S, Finsupp.single (Fin.castLE hm i) 1).prod fun n e => pt n ^ e) = _
      have hsingle : ((Finsupp.single (Fin.castLE hm a) 1).prod fun n e => pt n ^ e) =
          pt (Fin.castLE hm a) := by simp
      rw [hsingle, ih, Finset.prod_cons ha]

private theorem multilinearPoly_coeff {R : Type} [CommRing R] {n m : Nat} (hm : m ≤ n)
    (c : Finset (Fin m) → R) (S₀ : Finset (Fin m)) :
    (∑ S : Finset (Fin m), MvPolynomial.monomial (multilinearExps hm S) (c S)).coeff
        (multilinearExps hm S₀) = c S₀ := by
  classical
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin m))),
      (MvPolynomial.monomial (multilinearExps hm S) (c S)).coeff (multilinearExps hm S₀) =
        if S = S₀ then c S else 0 := by
    intro S _
    rw [MvPolynomial.coeff_monomial]
    by_cases hS : S = S₀
    · subst hS; simp
    · have hne : multilinearExps hm S ≠ multilinearExps hm S₀ :=
        fun heq => hS (multilinearExps_injective hm heq)
      simp [hne, hS]
  rw [Finset.sum_congr rfl hterm]
  simp

private theorem multilinearPoly_ne_zero {R : Type} [CommRing R] {n m : Nat} (hm : m ≤ n)
    {c : Finset (Fin m) → R} (hc_nz : c ≠ 0) :
    (∑ S : Finset (Fin m), MvPolynomial.monomial (multilinearExps hm S) (c S)) ≠ 0 := by
  have hne0 : ∃ S₀ : Finset (Fin m), c S₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hc_nz (funext hnone)
  obtain ⟨S₀, hS₀⟩ := hne0
  intro hp0
  have hc0 : (∑ S : Finset (Fin m), MvPolynomial.monomial (multilinearExps hm S) (c S)).coeff
      (multilinearExps hm S₀) = 0 := by
    rw [hp0]; simp
  rw [multilinearPoly_coeff hm c S₀] at hc0
  exact hS₀ hc0

private theorem exists_multilinear_vanishing_coeffs {F : Type} [Field F] [DecidableEq F]
    {n m : Nat} (hm : m ≤ n) (H : Finset (Fin n → F)) (hcard : H.card < 2 ^ m) :
    ∃ c : Finset (Fin m) → F,
      c ≠ 0 ∧ ∀ pt ∈ H, ∑ S : Finset (Fin m), c S * ∏ i ∈ S, pt (Fin.castLE hm i) = 0 := by
  let T := multilinearEvalMap F hm H
  have hker_ne_bot : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_finset, Fintype.card_fin, Fintype.card_coe] at hle
    omega
  obtain ⟨c, hc_mem, hc_nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  refine ⟨c, hc_nz, fun pt hpt => ?_⟩
  have := congrFun (LinearMap.mem_ker.mp hc_mem) ⟨pt, hpt⟩
  simpa [T, multilinearEvalMap] using this

/-- **Linear-Algebraic Hitting-Set Lower Bound (`hittingSet_implies_multilinear_lb`):**
Over any field `F`, any finite hitting set `H ⊆ F^n` of cardinality `|H| < 2^m` (`m ≤ n`) admits
a nonzero multilinear polynomial `p : MvPolynomial (Fin n) F` of total degree `≤ m` that vanishes on
every point of `H` and therefore cannot be computed by any circuit in the class hit by `H`. -/
theorem hittingSet_implies_multilinear_lb {F : Type} [Field F] [DecidableEq F]
    {n m : Nat} (hm : m ≤ n) (H : Finset (Fin n → F)) (hcard : H.card < 2 ^ m)
    (P : AlgCircuit F n → Prop) (hhit : IsHittingSetFor F H P) :
    ∃ p : MvPolynomial (Fin n) F,
      p ≠ 0 ∧
      p.totalDegree ≤ m ∧
      (∀ pt ∈ H, MvPolynomial.eval pt p = 0) ∧
      ∀ C : AlgCircuit F n, P C → C.toMvPoly ≠ p := by
  classical
  obtain ⟨c, hc_nz, hc_eval⟩ := exists_multilinear_vanishing_coeffs hm H hcard
  let p : MvPolynomial (Fin n) F :=
    ∑ S : Finset (Fin m), MvPolynomial.monomial (multilinearExps hm S) (c S)
  have hp_ne : p ≠ 0 := multilinearPoly_ne_zero hm hc_nz
  have hp_van : ∀ pt ∈ H, MvPolynomial.eval pt p = 0 := by
    intro pt hpt
    dsimp only [p]
    rw [map_sum]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin m))),
        MvPolynomial.eval pt (MvPolynomial.monomial (multilinearExps hm S) (c S)) =
          c S * ∏ i ∈ S, pt (Fin.castLE hm i) :=
      fun S _ => eval_monomial_multilinearExps hm pt S (c S)
    rw [Finset.sum_congr rfl hterm]
    exact hc_eval pt hpt
  refine ⟨p, hp_ne, MvPolynomial.totalDegree_finsetSum_le fun S _ => le_trans
      (MvPolynomial.totalDegree_monomial_le _ _)
      (by simpa only [Function.id_def] using multilinearExps_deg_le hm S), hp_van, ?_⟩
  intro C hPC hCeq
  have hnz : ¬ C.IsZeroPoly := fun hz =>
    hp_ne (hCeq ▸ C.isZeroPoly_iff_toMvPoly_eq_zero.mp hz)
  obtain ⟨pt, hpt_mem, hpt_nz⟩ := hhit C hPC hnz
  have hev : C.eval pt = MvPolynomial.eval pt p := by rw [← eval_toMvPoly_eq_eval, hCeq]
  rw [hev, hp_van pt hpt_mem] at hpt_nz
  exact hpt_nz rfl

/-- **Explicit Hitting-Set Generator Implies Algebraic Circuit Lower Bound (`explicitHSG_implies_circuit_lb`):**
Any `ExplicitHSG F` with `G.card n < 2^m` (`m ≤ G.numVars n`) immediately produces a nonzero
multilinear polynomial `p` of degree `≤ m` vanishing on all generator points `G.pts n j` and
defeating every algebraic circuit of `size ≤ G.sizeBound n` and `formalDegree ≤ G.degBound n`. -/
theorem explicitHSG_implies_circuit_lb {F : Type} [Field F] [DecidableEq F]
    (G : ExplicitHSG F) {n m : Nat} (hm : m ≤ G.numVars n) (hcard : G.card n < 2 ^ m) :
    ∃ p : MvPolynomial (Fin (G.numVars n)) F,
      p ≠ 0 ∧
      p.totalDegree ≤ m ∧
      (∀ j : Fin (G.card n), MvPolynomial.eval (G.pts n j) p = 0) ∧
      ∀ C : AlgCircuit F (G.numVars n),
        C.size ≤ G.sizeBound n → C.formalDegree ≤ G.degBound n → C.toMvPoly ≠ p := by
  classical
  let H : Finset (Fin (G.numVars n) → F) := (Finset.univ : Finset (Fin (G.card n))).image (G.pts n)
  have hH_card : H.card < 2 ^ m := by
    have hle : H.card ≤ (Finset.univ : Finset (Fin (G.card n))).card := Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    exact Nat.lt_of_le_of_lt hle hcard
  have hH_hit : IsHittingSetFor F H (fun C => C.size ≤ G.sizeBound n ∧ C.formalDegree ≤ G.degBound n) := by
    intro C ⟨hsz, hdg⟩ hnz
    obtain ⟨j, hj⟩ := G.hits n C hsz hdg hnz
    exact ⟨G.pts n j, Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩
  obtain ⟨p, hp0, hdeg, hvan, hlb⟩ :=
    hittingSet_implies_multilinear_lb hm H hH_card _ hH_hit
  refine ⟨p, hp0, hdeg, fun j => hvan (G.pts n j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
    fun C hsz hdg => hlb C ⟨hsz, hdg⟩⟩

/-- **Integer `ExplicitHSG` Implies Integer Algebraic Circuit Lower Bound (`explicitHSG_int_implies_circuit_lb`):**
Any `ExplicitHSG ℤ` with `G.card n < 2^m` (`m ≤ G.numVars n`) yields a nonzero integer multilinear
polynomial `p : MvPolynomial (Fin (G.numVars n)) ℤ` of total degree `≤ m` (obtained by clearing
rational denominators from the `ℚ`-kernel) vanishing on all points `G.pts n j` and defeating every
`AlgCircuit ℤ (G.numVars n)` of `size ≤ G.sizeBound n` and `formalDegree ≤ G.degBound n`. -/
theorem explicitHSG_int_implies_circuit_lb
    (G : ExplicitHSG ℤ) {n m : Nat} (hm : m ≤ G.numVars n) (hcard : G.card n < 2 ^ m) :
    ∃ p : MvPolynomial (Fin (G.numVars n)) ℤ,
      p ≠ 0 ∧
      p.totalDegree ≤ m ∧
      (∀ j : Fin (G.card n), MvPolynomial.eval (G.pts n j) p = 0) ∧
      ∀ C : AlgCircuit ℤ (G.numVars n),
        C.size ≤ G.sizeBound n → C.formalDegree ≤ G.degBound n → C.toMvPoly ≠ p := by
  classical
  let qPts : Fin (G.card n) → (Fin (G.numVars n) → ℚ) := fun j i => (G.pts n j i : ℚ)
  let H_rat : Finset (Fin (G.numVars n) → ℚ) := (Finset.univ : Finset (Fin (G.card n))).image qPts
  have hH_card : H_rat.card < 2 ^ m := by
    have hle : H_rat.card ≤ (Finset.univ : Finset (Fin (G.card n))).card := Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    exact Nat.lt_of_le_of_lt hle hcard
  obtain ⟨c, hc_nz, hc_eval⟩ := exists_multilinear_vanishing_coeffs hm H_rat hH_card
  let D : Nat := ∏ S : Finset (Fin m), (c S).den
  have hD_pos : 0 < D := Finset.prod_pos fun S _ => (c S).den_pos
  have hD_rat : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
  let z : Finset (Fin m) → ℤ := fun S => ((D : ℚ) * c S).num
  have hz_cast : ∀ S : Finset (Fin m), (z S : ℚ) = (D : ℚ) * c S := by
    intro S
    have hsplit : D = (c S).den *
        ∏ T ∈ (Finset.univ : Finset (Finset (Fin m))).erase S, (c T).den := by
      dsimp only [D]
      exact (Finset.mul_prod_erase (Finset.univ : Finset (Finset (Fin m)))
        (fun T => (c T).den) (Finset.mem_univ S)).symm
    have hmul : (D : ℚ) * c S =
        (((∏ T ∈ (Finset.univ : Finset (Finset (Fin m))).erase S,
            (c T).den : Nat) : ℤ) * (c S).num : ℤ) := by
      have hnum : c S * ((c S).den : ℚ) = ((c S).num : ℚ) := by
        simp [mul_comm, Rat.mul_den_eq_num]
      rw [hsplit, Nat.cast_mul, mul_assoc, mul_left_comm ((c S).den : ℚ),
        mul_comm ((c S).den : ℚ) (c S), hnum]
      push_cast
      ring
    have hnum_int : ((D : ℚ) * c S).num =
        ((∏ T ∈ (Finset.univ : Finset (Finset (Fin m))).erase S,
            (c T).den : Nat) : ℤ) * (c S).num := by
      rw [hmul, Rat.num_intCast]
    dsimp only [z]
    rw [hnum_int, hmul]
  have hz_nz : z ≠ 0 := by
    intro hz0
    apply hc_nz
    funext S
    have h0 : (D : ℚ) * c S = 0 := by
      rw [← hz_cast S, congrFun hz0 S, Pi.zero_apply, Int.cast_zero]
    exact (mul_eq_zero.mp h0).resolve_left hD_rat
  let p : MvPolynomial (Fin (G.numVars n)) ℤ :=
    ∑ S : Finset (Fin m), MvPolynomial.monomial (multilinearExps hm S) (z S)
  have hp_ne : p ≠ 0 := multilinearPoly_ne_zero hm hz_nz
  have hp_van : ∀ j : Fin (G.card n), MvPolynomial.eval (G.pts n j) p = 0 := by
    intro j
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero]
    dsimp only [p]
    rw [map_sum, Int.cast_sum]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin m))),
        ((MvPolynomial.eval (G.pts n j) (MvPolynomial.monomial (multilinearExps hm S) (z S)) : ℤ) : ℚ) =
          (D : ℚ) * (c S * ∏ i ∈ S, (G.pts n j (Fin.castLE hm i) : ℚ)) := by
      intro S _
      rw [eval_monomial_multilinearExps hm (G.pts n j) S (z S)]
      push_cast
      rw [hz_cast S, mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hj_mem : qPts j ∈ H_rat := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hzero := hc_eval (qPts j) hj_mem
    dsimp only [qPts] at hzero
    rw [hzero, mul_zero]
  refine ⟨p, hp_ne, MvPolynomial.totalDegree_finsetSum_le fun S _ => le_trans
      (MvPolynomial.totalDegree_monomial_le _ _)
      (by simpa only [Function.id_def] using multilinearExps_deg_le hm S), hp_van, ?_⟩
  intro C hsz hdg hCeq
  have hnz : ¬ C.IsZeroPoly := fun hz =>
    hp_ne (hCeq ▸ C.isZeroPoly_iff_toMvPoly_eq_zero.mp hz)
  obtain ⟨j, hj⟩ := G.hits n C hsz hdg hnz
  have hev : C.eval (G.pts n j) = MvPolynomial.eval (G.pts n j) p := by
    rw [← eval_toMvPoly_eq_eval, hCeq]
  rw [hev, hp_van j] at hj
  exact hj rfl

/-- **Black-Box Hardness ↔ Explicit `HSG` Duality (`blackbox_hsg_equivalence_summary`):**
Unifies the two directions of Kabanets–Impagliazzo Section 5:
1. **Forward (`HardPoly → ExplicitHSG`):** `polyNW_hard_poly_implies_explicitHSG` builds an explicit
   `ExplicitHSG F` from any family of polynomials `p n` avoiding circuits of size
   `algNWReconSizeBound ...`, and `algNW_abstract_factoring_hsg` lifts this to any integral domain
   with an `AlgebraicFactoringBound`.
2. **Converse (`ExplicitHSG → HardMultilinearPoly`):** Any `ExplicitHSG F` with `G.card n < 2^m`
   (`m ≤ G.numVars n`) enforces a degree-`≤ m` multilinear polynomial outside `(G.sizeBound n, G.degBound n)`. -/
theorem blackbox_hsg_equivalence_summary :
    (∀ {F : Type} [Field F] [CharZero F] [DecidableEq F]
      {m d ℓ a s_C D_C : Nat} {S : Fin m → Finset (Fin d)} (hS : HardnessVsRandomnessNW.IsNWDesign m d ℓ a S)
      (p : MvPolynomial (Fin ℓ) F),
      (∀ C_p : AlgCircuit F ℓ, C_p.toMvPoly = p → C_p.formalDegree ≤ p.totalDegree →
        algNWReconSizeBound m ℓ a p.totalDegree s_C D_C < C_p.size) →
      ∀ {T : Finset F}, D_C * p.totalDegree < T.card →
        (algNWHittingSet hS p T).card ≤ T.card ^ d ∧
        IsHittingSetFor F (algNWHittingSet hS p T) (fun C => C.size ≤ s_C ∧ C.formalDegree ≤ D_C)) ∧
    (∀ {F : Type} [Field F] [DecidableEq F] (G : ExplicitHSG F) {n m : Nat},
      m ≤ G.numVars n → G.card n < 2 ^ m →
      ∃ p : MvPolynomial (Fin (G.numVars n)) F,
        p ≠ 0 ∧ p.totalDegree ≤ m ∧
        (∀ j : Fin (G.card n), MvPolynomial.eval (G.pts n j) p = 0) ∧
        ∀ C : AlgCircuit F (G.numVars n),
          C.size ≤ G.sizeBound n → C.formalDegree ≤ G.degBound n → C.toMvPoly ≠ p) :=
  ⟨by intro F _ _ _ m d ℓ a s_C D_C S hS p hhard T hT
      exact hard_poly_implies_algNW_hsg hS p hhard hT,
   by intro F _ _ G n m hm hcard
      exact explicitHSG_implies_circuit_lb G hm hcard⟩

end BlackBoxHSGLowerBound

/-! ## Section 2: Randomized `PIT ∈ coRP` and Non-Uniform Hitting Sets -/

section RandomizedAndNonUniformPIT

/-- **Randomized `PIT ∈ coRP` & Non-Uniform `HSG` Synthesis (`pit_randomized_and_nonuniform_synthesis`):**
1. Exact multivariate Schwartz–Zippel zero-locus cardinality bound `|gridZeros P S| ≤ d * |S|^(n - 1)`;
2. One-sided `coRP` soundness with `2^(-k)` error amplification under `k`-fold sampling;
3. Adleman polynomial-size non-uniform hitting set for all unit-constant `AlgCircuit ℤ n` of size
   `≤ s` and formal degree `≤ d` (`unitConstCircuits_has_poly_hsg`);
4. Equivalence `InBitBoundedVP P ↔ InUnitConstVP P` over `ℤ` and computable decider `circuitPITLang`. -/
theorem pit_randomized_and_nonuniform_synthesis :
    (∀ {R : Type} [CommRing R] [IsDomain R] [DecidableEq R] (n : Nat)
      (P : MvPolynomial (Fin n) R) (S : Finset R),
      P ≠ 0 → 0 < S.card → (gridZeros P S).card ≤ P.totalDegree * S.card ^ (n - 1)) ∧
    (∀ {R : Type} [CommRing R] [IsDomain R] [DecidableEq R] (k : Nat) {n : Nat}
      (C : AlgCircuit R n), ¬ C.IsZeroPoly →
      ∀ (S : Finset R), 2 * C.formalDegree ≤ S.card →
        2 ^ k * (gridTupleZeros k C S).card ≤ (S.card ^ n) ^ k) ∧
    (∀ n s d : Nat,
      let K := (s + 1) * (3 + n + 2 * s ^ 2) + 2 * (s + 1)
      ∃ H : Finset (Fin n → ℤ), H ⊆ gridPoints n (intGrid (2 * d)) ∧ H.card ≤ K ∧
        IsHittingSetFor ℤ H (fun C =>
          C.WellFormed = true ∧ HasUnitConstGates C ∧ C.numGates ≤ s ∧ C.formalDegree ≤ d)) ∧
    (∀ P : PolyFamily ℤ, InBitBoundedVP P ↔ InUnitConstVP P) ∧
    (∀ {n : Nat} (C : AlgCircuit ℤ n), circuitPITLang (encodeAlgCircuitInt C) = true ↔ C.IsZeroPoly) :=
  ⟨by intro R _ _ _ n P S hP hS
      exact schwartz_zippel_zero_count_le P hP S,
   by intro R _ _ _ k n C hnz S hS
      exact pit_coRP_amplified_error_bound C hnz (Nat.le_refl _) S hS,
   unitConstCircuits_has_poly_hsg,
   inBitBoundedVP_iff_inUnitConstVP,
   by intro n C
      exact circuitPITLang_encode_iff C⟩

end RandomizedAndNonUniformPIT

/-! ## Section 3: Grand `PIT` Derandomization Barrier Atlas -/

section GrandAtlas

/-- **Grand `PIT` Derandomization Barrier Atlas (`pit_derandomization_barrier_atlas`):**
Unifies all seven core theorems across Modules 1–4 into one verified statement:
1. Randomized `PIT ∈ coRP` (`2^(-k)` amplified error) + polynomial-size non-uniform `HSG` over `ℤ`;
2. Algebraic Nisan–Wigderson constructive `HardPoly → ExplicitHSG` (characteristic zero, Hensel–Newton);
3. Black-box converse `ExplicitHSG → Multilinear Circuit Lower Bound`;
4. Valiant's `permanentFamily ℤ ∈ InVNP ℤ` + Laplace self-reducibility + `PIT` certificate
   verification and modular `#SAT` extraction;
5. Uniform collapse under `PIT ∈ P ∧ Perm ∈ VP` (`unSatWord, coSatWord ∈ InBM_NP`, `coNP = NP`,
   `Σ₂^p ⊆ NP`, `Π₂^p ⊆ NP`, `Σ₂^E ⊆ NEXP`, polynomial `CookReckhowSystem`);
6. Unconditional `tvQBF ∈ InBM_NEXP` + Impagliazzo–Kabanets–Wigderson `NEXP ⊆ P/poly` collapse
   (`tvQBF ∈ InBM_prMA`, `diagonalHardLang ∈ InBM_Sigma2Exp ∩ InBM_ExpPrMA`, `NP ≠ coNP`);
7. **Kabanets–Impagliazzo Dichotomy:** `InBM_P circuitPITLang` implies either
   `∃ L, InBM_NEXP L ∧ ¬ InPPoly L` or `¬ InBitBoundedVP (permanentFamily ℤ)`
   (and `¬ InUnitConstVP (permanentFamily ℤ)`). -/
theorem pit_derandomization_barrier_atlas :
    -- (1) Multivariate Schwartz–Zippel + coRP amplification + Adleman non-uniform HSG
    ((∀ {R : Type} [CommRing R] [IsDomain R] [DecidableEq R] (k : Nat) {n : Nat}
        (C : AlgCircuit R n), ¬ C.IsZeroPoly →
        ∀ (S : Finset R), 2 * C.formalDegree ≤ S.card →
          2 ^ k * (gridTupleZeros k C S).card ≤ (S.card ^ n) ^ k) ∧
      (∀ n s d : Nat,
        let K := (s + 1) * (3 + n + 2 * s ^ 2) + 2 * (s + 1)
        ∃ H : Finset (Fin n → ℤ), H ⊆ gridPoints n (intGrid (2 * d)) ∧ H.card ≤ K ∧
          IsHittingSetFor ℤ H (fun C =>
            C.WellFormed = true ∧ HasUnitConstGates C ∧ C.numGates ≤ s ∧ C.formalDegree ≤ d))) ∧
    -- (2) Forward & (3) Converse Algebraic Nisan–Wigderson HSG <-> Circuit Lower Bounds
    ((∀ {F : Type} [Field F] [CharZero F] [DecidableEq F]
        {m d ℓ a s_C D_C : Nat} {S : Fin m → Finset (Fin d)}
        (hS : HardnessVsRandomnessNW.IsNWDesign m d ℓ a S) (p : MvPolynomial (Fin ℓ) F),
        (∀ C_p : AlgCircuit F ℓ, C_p.toMvPoly = p → C_p.formalDegree ≤ p.totalDegree →
          algNWReconSizeBound m ℓ a p.totalDegree s_C D_C < C_p.size) →
        ∀ {T : Finset F}, D_C * p.totalDegree < T.card →
          (algNWHittingSet hS p T).card ≤ T.card ^ d ∧
          IsHittingSetFor F (algNWHittingSet hS p T) (fun C => C.size ≤ s_C ∧ C.formalDegree ≤ D_C)) ∧
      (∀ {F : Type} [Field F] [DecidableEq F] (G : ExplicitHSG F) {n m : Nat},
        m ≤ G.numVars n → G.card n < 2 ^ m →
        ∃ p : MvPolynomial (Fin (G.numVars n)) F,
          p ≠ 0 ∧ p.totalDegree ≤ m ∧
          (∀ j : Fin (G.card n), MvPolynomial.eval (G.pts n j) p = 0) ∧
          ∀ C : AlgCircuit F (G.numVars n),
            C.size ≤ G.sizeBound n → C.formalDegree ≤ G.degBound n → C.toMvPoly ≠ p)) ∧
    -- (4) Valiant Permanent VNP + PIT verification + mod-2^B #SAT extraction
    (InVNP ℤ (permanentFamily ℤ) ∧
      (∀ (pit : WhiteBoxPIT ℤ) {n : Nat} (Φ : ValiantPermanentSelfReduce.ThreeCNF n)
        (C : (k : Nat) → AlgCircuit ℤ (k * k)),
        (pit.decideZero (permBaseDiff (C 1)) = true ∧
          ∀ k : Nat, 1 ≤ k → k < valiantDim n Φ.length →
            pit.decideZero (permStepDiff k (C k) (C (k + 1))) = true) →
        let N := valiantDim n Φ.length
        let M : Nat := 2 ^ (N * N + 2 * N + 1)
        let varMod : Fin (N * N) → Nat := fun idx =>
          ((flatMat (valiantMatrix Φ) idx % (M : ℤ) + (M : ℤ)) % (M : ℤ)).toNat
        evalCircuitModNat M (C N) varMod = 4 ^ (3 * Φ.length) * ValiantPermanentSelfReduce.satCount3 Φ)) ∧
    -- (5) PIT ∈ P ∧ Perm ∈ VP -> NP collapses coNP, Σ₂^p, Π₂^p and NEXP collapses Σ₂^E
    (InBM_P circuitPITLang → InBitBoundedVP (permanentFamily ℤ) →
      InBM_NP unSatWord ∧ InBM_NP coSatWord ∧
      (∀ L : Word → Bool, InBM_Sigma2 L → InBM_NP L) ∧
      (∀ L : Word → Bool, InBM_Pi2 L → InBM_NP L) ∧
      (∀ L : Word → Bool, InBM_Sigma2Exp L → InBM_NEXP L)) ∧
    -- (6) Unconditional tvQBF ∈ NEXP & IKW collapse (NEXP ⊆ P/poly -> tvQBF ∈ prMA ∧ NP ≠ coNP)
    (InBM_NEXP SanthanamMA1LowerBound.tvQBF ∧
      (NEXPSubsetPPoly →
        InBM_prMA SanthanamMA1LowerBound.tvQBF (fun q => !SanthanamMA1LowerBound.tvQBF q) ∧
        InBM_Sigma2Exp diagonalHardLang ∧
        InBM_ExpPrMA diagonalHardLang ∧
        ¬ InBM_NP unSatWord)) ∧
    -- (7) Kabanets–Impagliazzo Dichotomy: PIT ∈ P -> NEXP ⊄ P/poly ∨ Perm ∉ VP
    (InBM_P circuitPITLang →
      ((∃ L : Word → Bool, InBM_NEXP L ∧ ¬ InPPoly L) ∨ ¬ InBitBoundedVP (permanentFamily ℤ)) ∧
      ((∃ L : Word → Bool, InBM_NEXP L ∧ ¬ InPPoly L) ∨ ¬ InUnitConstVP (permanentFamily ℤ))) := by
  refine ⟨⟨pit_randomized_and_nonuniform_synthesis.2.1, unitConstCircuits_has_poly_hsg⟩,
    blackbox_hsg_equivalence_summary,
    ⟨permanent_in_vnp ℤ, fun pit _ Φ C hpit => valiant_circuit_mod2Pow_exact pit Φ C hpit⟩,
    fun hpit hperm => ?_,
    ⟨tvQBF_inBM_NEXP, fun hn => ?_⟩,
    kabanets_impagliazzo_pit_in_p_dichotomy⟩
  · have hc := pit_and_bitBoundedPerm_collapses_all hpit hperm
    exact ⟨hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩
  · have hikw := ikw_nexp_subset_ppoly_collapse hn
    have hsep := nexp_subset_ppoly_implies_coNP_ne_NP hn
    exact ⟨hikw.2.1, hikw.2.2.1, hikw.2.2.2.1, hsep.1⟩

end GrandAtlas

end PNP.PITDerandomizationBarrierAtlas
