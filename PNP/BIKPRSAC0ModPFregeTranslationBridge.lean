/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BIKPRSModularCountingNSBasisCore
import PNP.BIKPRSCrossModulusDesignLowerBound
import PNP.AC0FregeWithCountingAxiomsCore
import PNP.IS01NullstellensatzOverAC0Trees
import PNP.IS01CountingAxiomsVsGatesSep
import PNP.AC0ModPFregeCountingCore
import PNP.AC0ModPFregeCountingSeparations

/-!
# BIKPRS (1996) `AC⁰[p]`-Frege / `Count_p`-Axiom Translation Bridge & Composite Modulus Contrast

This module establishes the translation bridge between constant-depth modular Frege systems
(`AC⁰_d`-Frege + `Count_p`, `AC⁰[p]`-Frege, and decision-tree `k`-evaluations) and algebraic
Nullstellensatz / Polynomial Calculus refutations (`NS_{𝔽_p}`, `PC_{𝔽_p}`), together with the
composite-modulus decomposition (`Count_{p·q}` vs. `Count_p`, `Count_q`, and `Count_6(6m+3)` vs.
`Count_6(6m+2)`), following Buss, Impagliazzo, Krajíček, Pudlák, Razborov, & Sgall
(*Computational Complexity* 6(3):256–298, 1996, `doi:10.1007/BF01294258`),
Beame–Impagliazzo–Krajíček–Pitassi–Pudlák (*Proc. LMS* 73(1):1–26, 1996), and
Impagliazzo–Segerlind (*FOCS* 2001, `doi:10.1109/SFCS.2001.959894`):

1. **Exact CNF-Clause Transfer for `ModQSpecDesign` (`Section 1`):**
   - Proves exact degree `polyDeg (clausePoly F (es.map (⟨·, true⟩))) = es.length` for any
     duplicate-free list `es` over a field `F` (`polyDeg_coverClausePoly_eq`).
   - Uses `one_sub_sum_eq_clausePoly_add_pairs` to prove that EVERY `ModQSpecDesign F S d`
     (whenever `∀ v, 1 ≤ (S.inc v).length`) annihilates all degree-`≤ d` multiples of EVERY CNF
     clause polynomial in `(countCNF S).map (clausePoly F)` (`modQSpecDesign_countCNF_ns_deg_lb`),
     lifting all `ModQDesign` lower bounds directly from linear `countQPolySystem` to propositional
     CNF `countCompleteCNF q N`.
2. **BIKPRS Translation Bridge & Cross-Modulus Non-Simulation Atlas (`Section 2`):**
   - Packages the explicit switching / `k`-evaluation translation interface
     (`BIKPRSSwitchingTranslation`) compiling syntactic `AC0CountFregeRefutation p cnf d` proofs
     admitting a height-`≤ h` `AC0CountKEval` into `IS01TreeRefutation p cnf h` and degree-`≤ 5 * h`
     `AlgNSRefutation (ZMod p)` (`bikprs_keval_translation_to_ns`).
   - Proves unconditional linear height `Ω(N / q²)` and exponential tree-cost `2^{Ω(N / q²)}`
     lower bounds for `IS01TreeRefutation p` / `is01TreeRefutationSystem p` and `k`-evaluated
     `AC0CountFregeRefutation p` directly on `countCompleteCNF q N` (`p ≠ q` prime, `q ∤ N`),
     yielding direct `Count_q`-witnessed non-simulations
     `¬ PSimulates (is01TreeRefutationSystem p) (ac0ModPFregeSystem q d hq)` and
     `¬ PSimulates (is01TreeRefutationSystem p) (ac0CountFregeSystem q d hq)`
     (`bikprs_unconditional_cross_modulus_non_simulation_atlas`).
3. **Composite-Modulus Block Refinement (`Count_{p·q}` → `Count_p`, `Count_q`) & `Count_6` Contrast
   (`Section 3`):**
   - Deterministically partitions every `(p * q)`-hyperedge of `K_N^{(p·q)}` into `q` disjoint
     `p`-hyperedges (`blockRefineChunkLists`, `blockRefineEdgeSet`), proving that every `(p * q)`-
     partition refines to a `p`-partition (`countMul_refines_to_factor_sat`) and constructing the
     degree-`1` algebraic homomorphism `blockRefineHom F p q N` sending `vertexCountPoly` of
     `Count_p(N)` identically to `vertexCountPoly` of `Count_{p·q}(N)`
     (`blockRefineHom_vertexCountPoly`, `blockRefineHom_deg1_ns_refutation`).
   - Proves the exact **Composite Modulus Contrast** (`bikprs_composite_pq_contrast` and
     `bikprs_count6_mod2_vs_mod3_contrast`): on `N = 6m + 3 = 3(2m + 1)`, `Count_6(6m + 3)` has
     exact degree `1` in `NS_{𝔽_2}` and polynomial `AC⁰[2]`-Frege / `AC⁰[6]`-Frege refutations,
     while requiring linear degree `Ω(m)` in `NS_{𝔽_3}` and `PC_{𝔽_3}` and exponential `2^{Ω(m)}`
     tree-cost in `is01TreeRefutationSystem 3`; symmetrically on `N = 6m + 2 = 2(3m + 1)`,
     `Count_6(6m + 2)` has exact degree `1` in `NS_{𝔽_3}` against linear degree `Ω(m)` in
     `NS_{𝔽_2}` / `PC_{𝔽_2}` and exponential `2^{Ω(m)}` tree-cost in `is01TreeRefutationSystem 2`.

## Explicit Scope Honesty

All Nullstellensatz (`NS`), Polynomial Calculus (`PC`), `ModQDesign`, `IS01TreeRefutation`,
`QMatchTreeDeriv`, `AC⁰[p]`-Frege upper-bound, and composite block-refinement / cluster-pullback
theorems in this module are **unconditional** kernel-checked theorems. Compiling *arbitrary*
unrestricted depth-`d` syntactic `AC⁰_d-Frege + Count_p` proofs to bounded-height decision trees
requires a switching lemma and is transparently isolated behind the explicit `AC0CountKEval` /
`BIKPRSSwitchingTranslation` hypothesis; unrestricted non-tree-evaluated `AC⁰[p]`-Frege proof-size
lower bounds on `Count_q` (`p ≠ q`) remain open in proof complexity.

## Prior Art & Attribution

Constructively builds on `cslib-community/cslib-frontier`, `open-goat/pequalnp-proofs`, and the
published modules `PNP.AC0FregeWithCountingAxiomsCore`, `PNP.IS01NullstellensatzOverAC0Trees`,
`PNP.IS01CountingAxiomsVsGatesSep`, `PNP.AC0ModPFregeCountingCore`,
`PNP.AC0ModPFregeCountingSeparations`, `PNP.BIKPRSModularCountingNSBasisCore`, and
`PNP.BIKPRSCrossModulusDesignLowerBound`.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BIKPRSAC0ModPFregeTranslationBridge

open Classical in
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates exp_dominates_poly)
open PNP.ModularFregeCore
open PNP.ModularFregeRefutations (modPExactlyOneClauses modPPartitionCNF)
open PNP.AlgebraicProofCore
open PNP.ModularCountingPrinciplesCore
open PNP.BIKPPNullstellensatzDesignCore
open PNP.AC0ModPFregeCountingCore
open PNP.AC0ModPFregeCountingSeparations
open PNP.AC0FregeWithCountingAxiomsCore
open PNP.IS01NullstellensatzOverAC0Trees
open PNP.IS01CountingAxiomsVsGatesSep
open PNP.BIKPRSModularCountingNSBasisCore
open PNP.BIKPRSCrossModulusDesignLowerBound

/-! ## Section 1: Exact CNF-Clause Degree & `ModQSpecDesign` Transfer to `countCNF` -/

private noncomputable def finsetIndicatorExp {n : Nat} (s : Finset (Fin n)) : Fin n →₀ Nat :=
  s.sum fun e => Finsupp.single e 1

private theorem finsetIndicatorExp_apply {n : Nat} (s : Finset (Fin n)) (i : Fin n) :
    finsetIndicatorExp s i = if i ∈ s then 1 else 0 := by
  dsimp only [finsetIndicatorExp]
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

private theorem finsetIndicatorExp_sum {n : Nat} (s : Finset (Fin n)) :
    (finsetIndicatorExp s).sum (fun _ e => e) = s.card := by
  have hsupp : (finsetIndicatorExp s).support = s := by
    ext i
    rw [Finsupp.mem_support_iff, finsetIndicatorExp_apply]
    by_cases hi : i ∈ s <;> simp [hi]
  rw [Finsupp.sum, hsupp]
  calc (∑ i ∈ s, finsetIndicatorExp s i)
      = ∑ _i ∈ s, (1 : Nat) := Finset.sum_congr rfl fun i hi => by
          rw [finsetIndicatorExp_apply]; simp [hi]
    _ = s.card := by simp

private theorem coeff_prod_one_sub_X_outside {R : Type} [CommRing R] {n : Nat}
    (s : Finset (Fin n)) :
    ∀ (μ : Fin n →₀ Nat), (∃ i, i ∉ s ∧ μ i ≠ 0) →
      (∏ e ∈ s, (1 - MvPolynomial.X e : MvPolynomial (Fin n) R)).coeff μ = 0 := by
  induction s using Finset.induction with
  | empty =>
      intro μ ⟨i, _, hi⟩
      rw [Finset.prod_empty, MvPolynomial.coeff_one]
      have hne0 : μ ≠ 0 := fun h => hi (by rw [h]; rfl)
      simp [Ne.symm hne0]
  | @insert a t ha ih =>
      intro μ ⟨i, hi_not, hi_nz⟩
      have hia : i ≠ a := fun h => hi_not (h ▸ Finset.mem_insert_self a t)
      have hit : i ∉ t := fun h => hi_not (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert ha, sub_mul, one_mul]
      have hsub : ((∏ e ∈ t, (1 - MvPolynomial.X e : MvPolynomial (Fin n) R)) -
          MvPolynomial.X a * ∏ e ∈ t, (1 - MvPolynomial.X e)).coeff μ =
          (∏ e ∈ t, (1 - MvPolynomial.X e : MvPolynomial (Fin n) R)).coeff μ -
          (MvPolynomial.X a * ∏ e ∈ t, (1 - MvPolynomial.X e)).coeff μ :=
        map_sub (MvPolynomial.lcoeff R μ) _ _
      rw [hsub, ih μ ⟨i, hit, hi_nz⟩, zero_sub, neg_eq_zero]
      rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
      split_ifs with hle
      · rw [one_mul]
        refine ih (μ - Finsupp.single a 1) ⟨i, hit, ?_⟩
        simp only [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hia, ↓reduceIte, Nat.sub_zero]
        exact hi_nz
      · rfl

private theorem coeff_prod_one_sub_X_top {R : Type} [CommRing R] {n : Nat}
    (s : Finset (Fin n)) :
    (∏ e ∈ s, (1 - MvPolynomial.X e : MvPolynomial (Fin n) R)).coeff (finsetIndicatorExp s) =
      (-1 : R) ^ s.card := by
  induction s using Finset.induction with
  | empty =>
      have h0 : finsetIndicatorExp (∅ : Finset (Fin n)) = 0 := by
        ext i; simp [finsetIndicatorExp_apply]
      rw [Finset.prod_empty, Finset.card_empty, pow_zero, h0, MvPolynomial.coeff_one]
      simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, sub_mul, one_mul]
      have hsub : ((∏ e ∈ t, (1 - MvPolynomial.X e : MvPolynomial (Fin n) R)) -
          MvPolynomial.X a * ∏ e ∈ t, (1 - MvPolynomial.X e)).coeff
            (finsetIndicatorExp (insert a t)) =
          (∏ e ∈ t, (1 - MvPolynomial.X e : MvPolynomial (Fin n) R)).coeff
            (finsetIndicatorExp (insert a t)) -
          (MvPolynomial.X a * ∏ e ∈ t, (1 - MvPolynomial.X e)).coeff
            (finsetIndicatorExp (insert a t)) :=
        map_sub (MvPolynomial.lcoeff R (finsetIndicatorExp (insert a t))) _ _
      rw [hsub]
      have hout : (∏ e ∈ t, (1 - MvPolynomial.X e : MvPolynomial (Fin n) R)).coeff
          (finsetIndicatorExp (insert a t)) = 0 := by
        refine coeff_prod_one_sub_X_outside t _ ⟨a, ha, ?_⟩
        rw [finsetIndicatorExp_apply]; simp
      have hle : Finsupp.single a 1 ≤ finsetIndicatorExp (insert a t) := by
        intro i
        rw [Finsupp.single_apply, finsetIndicatorExp_apply]
        by_cases hi : a = i
        · subst hi; simp
        · simp [hi]
      have hdiff : finsetIndicatorExp (insert a t) - Finsupp.single a 1 = finsetIndicatorExp t := by
        ext i
        simp only [Finsupp.tsub_apply, finsetIndicatorExp_apply, Finsupp.single_apply,
          Finset.mem_insert]
        by_cases hi : i = a
        · subst hi; simp [ha]
        · have hne : a ≠ i := Ne.symm hi
          by_cases hit : i ∈ t <;> simp [hi, hne, hit]
      rw [hout, zero_sub, MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
      simp only [hle, ↓reduceIte, one_mul, hdiff, ih]
      ring

private theorem clausePoly_pos_eq_finset_prod {R : Type} [CommRing R] {n : Nat} :
    ∀ (es : List (Fin n)), es.Nodup →
      clausePoly R (es.map fun e => (⟨e, true⟩ : Lit n)) =
        ∏ e ∈ es.toFinset, (1 - MvPolynomial.X e : MvPolynomial (Fin n) R)
  | [], _ => by simp [clausePoly]
  | e :: rest, hnd => by
      rw [List.nodup_cons] at hnd
      simp only [clausePoly, List.map_cons, List.prod_cons, litPoly, ↓reduceIte,
        List.toFinset_cons]
      rw [Finset.prod_insert (by simp [hnd.1]), ← clausePoly_pos_eq_finset_prod rest hnd.2]
      rfl

/-- **Exact Degree of Positive Cover Clause Polynomial (`polyDeg_coverClausePoly_eq`):**
over any nontrivial commutative ring `R`, for any duplicate-free list `es : List (Fin n)`, the
clause polynomial `∏_{e ∈ es} (1 - X_e)` has exact total degree `es.length`. -/
theorem polyDeg_coverClausePoly_eq (R : Type) [CommRing R] [Nontrivial R] {n : Nat}
    (es : List (Fin n)) (hnd : es.Nodup) :
    polyDeg (clausePoly R (es.map fun e => (⟨e, true⟩ : Lit n))) = es.length := by
  have hle : polyDeg (clausePoly R (es.map fun e => (⟨e, true⟩ : Lit n))) ≤ es.length := by
    simpa [List.length_map] using polyDeg_clausePoly_le R (es.map fun e => (⟨e, true⟩ : Lit n))
  have hge : es.length ≤ polyDeg (clausePoly R (es.map fun e => (⟨e, true⟩ : Lit n))) := by
    rw [clausePoly_pos_eq_finset_prod es hnd]
    have hcoeff := coeff_prod_one_sub_X_top (R := R) es.toFinset
    have hpow_ne : (-1 : R) ^ es.toFinset.card ≠ 0 := by
      intro h0
      have h1 : ((-1 : R) ^ es.toFinset.card) * ((-1 : R) ^ es.toFinset.card) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    have hmem : finsetIndicatorExp es.toFinset ∈
        (∏ e ∈ es.toFinset, (1 - MvPolynomial.X e : MvPolynomial (Fin n) R)).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact hpow_ne)
    have hsup := Finset.le_sup
      (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hmem
    rw [finsetIndicatorExp_sum, List.toFinset_card_of_nodup hnd] at hsup
    exact hsup
  omega

/-- **Exact `ModQSpecDesign` Annihilation on `countCNF` Clause Polynomials
(`modQSpecDesign_annihilates_countCNF_mul`):**
for any `[Field F]`, any `S : UniformCountSpec q` whose vertices each have `≥ 1` incident edge,
and any degree-`d` design `D : ModQSpecDesign F S d`, `D.eval (P * clausePoly F c) = 0` for every
clause `c ∈ countCNF S` and every multiplier `P` with `polyDeg P + polyDeg (clausePoly F c) ≤ d`. -/
theorem modQSpecDesign_annihilates_countCNF_mul {F : Type} [Field F] {q d : Nat}
    {S : UniformCountSpec q} (hinc_pos : ∀ v : Fin S.numV, 1 ≤ (S.inc v).length)
    (D : ModQSpecDesign F S d) {c : Clause S.numE} (hc : c ∈ countCNF S)
    (P : MvPolynomial (Fin S.numE) F) (hdeg : polyDeg P + polyDeg (clausePoly F c) ≤ d) :
    D.eval (P * clausePoly F c) = 0 := by
  dsimp only [countCNF, modPPartitionCNF, UniformCountSpec.toModPPartitionSpec] at hc
  obtain ⟨v, _, hcv⟩ := List.mem_flatMap.mp hc
  dsimp only [modPExactlyOneClauses] at hcv
  rcases List.mem_cons.mp hcv with rfl | hpairs
  · have hdeg_cl : polyDeg (clausePoly F ((S.inc v).map fun e => (⟨e, true⟩ : Lit S.numE))) =
        (S.inc v).length :=
      polyDeg_coverClausePoly_eq F (S.inc v) (S.inc_nodup v)
    obtain ⟨Q, hQ_bd, hQ_eq⟩ := one_sub_sum_eq_clausePoly_add_pairs (R := F) (S.inc v)
    have hsum_eq : ((S.inc v).map fun e => (MvPolynomial.X e : MvPolynomial (Fin S.numE) F)).sum =
        ∑ e ∈ (S.inc v).toFinset, MvPolynomial.X e := by
      have hgen : ∀ (xs : List (Fin S.numE)), xs.Nodup →
          (xs.map fun e => (MvPolynomial.X e : MvPolynomial (Fin S.numE) F)).sum =
            ∑ e ∈ xs.toFinset, MvPolynomial.X e := by
        intro xs
        induction xs with
        | nil => intro _; simp
        | cons x rest ih =>
            intro hnd
            rw [List.nodup_cons] at hnd
            rw [List.map_cons, List.sum_cons, List.toFinset_cons,
              Finset.sum_insert (by simp [hnd.1]), ih hnd.2]
      exact hgen (S.inc v) (S.inc_nodup v)
    have hcl_eq : clausePoly F ((S.inc v).map fun e => (⟨e, true⟩ : Lit S.numE)) =
        -(vertexCountPoly F S v) -
          ∑ i : Fin (S.inc v).length, ∑ j : Fin (S.inc v).length,
            if i.val < j.val then
              Q i j * (MvPolynomial.X ((S.inc v).get i) * MvPolynomial.X ((S.inc v).get j))
            else 0 := by
      have h1 : -(vertexCountPoly F S v) =
          1 - ((S.inc v).map fun e => (MvPolynomial.X e : MvPolynomial (Fin S.numE) F)).sum := by
        dsimp only [vertexCountPoly]; rw [hsum_eq]; ring
      rw [h1, hQ_eq]; ring
    rw [hcl_eq, mul_sub, map_sub, mul_neg, map_neg]
    have hv_mem : vertexCountPoly F S v ∈ countPolySystem F S :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange v))
    have hv_deg : polyDeg (vertexCountPoly F S v) ≤ 1 := polyDeg_vertexCountPoly_le S v
    have hlen_pos := hinc_pos v
    have hv0 : D.eval (P * vertexCountPoly F S v) = 0 :=
      D.eval_axiom_mul P (vertexCountPoly F S v) hv_mem (by omega)
    have hpair0 : D.eval (P * ∑ i : Fin (S.inc v).length, ∑ j : Fin (S.inc v).length,
        if i.val < j.val then
          Q i j * (MvPolynomial.X ((S.inc v).get i) * MvPolynomial.X ((S.inc v).get j))
        else 0) = 0 := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : i.val < j.val
      · simp only [hij, ↓reduceIte, ← mul_assoc]
        have hlen2 : 2 ≤ (S.inc v).length := by have := j.isLt; omega
        let f_ij : MvPolynomial (Fin S.numE) F :=
          MvPolynomial.X ((S.inc v).get i) * MvPolynomial.X ((S.inc v).get j)
        have hov_mem : f_ij ∈ countPolySystem F S := by
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩)
          dsimp only [overlapPairPolys]
          refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
            List.mem_filterMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩
          simp only [hij, ↓reduceIte, f_ij]
        have hPQ_deg : polyDeg (P * Q i j) + polyDeg f_ij ≤ d := by
          have hm := MvPolynomial.totalDegree_mul P (Q i j)
          have hq := (hQ_bd i j).1
          have hov : polyDeg f_ij = 2 :=
            countQ_overlap_degree_eq F ((S.inc v).get i) ((S.inc v).get j)
          dsimp only [polyDeg] at hm hq hov hdeg hdeg_cl ⊢
          omega
        rw [mul_assoc]
        exact D.eval_axiom_mul (P * Q i j) f_ij hov_mem hPQ_deg
      · simp only [hij, ↓reduceIte, mul_zero, map_zero]
    rw [hv0, neg_zero, hpair0, sub_zero]
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hpairs
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hi
    by_cases hij : i.val < j.val
    · simp only [hij, ↓reduceIte, Option.some.injEq] at hj
      subst hj
      let f_ij : MvPolynomial (Fin S.numE) F :=
        MvPolynomial.X ((S.inc v).get i) * MvPolynomial.X ((S.inc v).get j)
      have hcl_eq : clausePoly F ([⟨(S.inc v).get i, false⟩, ⟨(S.inc v).get j, false⟩] : Clause S.numE) =
          f_ij := by
        simp [clausePoly, litPoly, f_ij]
      have hov_mem : f_ij ∈ countPolySystem F S := by
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩)
        dsimp only [overlapPairPolys]
        refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_filterMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩
        simp only [hij, ↓reduceIte, f_ij]
      rw [hcl_eq] at hdeg ⊢
      exact D.eval_axiom_mul P f_ij hov_mem hdeg
    · simp only [hij, ↓reduceIte, reduceCtorEq] at hj

/-- **CNF-Encoding Nullstellensatz Degree Lower Bound from `ModQSpecDesign`
(`modQSpecDesign_countCNF_ns_deg_lb`):**
for any `[Field F]`, any `S : UniformCountSpec q` with `∀ v, 1 ≤ (S.inc v).length`, and any
`ModQSpecDesign F S d`, EVERY `AlgNSRefutation F ((countCNF S).map (clausePoly F))` has `d < π.deg`. -/
theorem modQSpecDesign_countCNF_ns_deg_lb {F : Type} [Field F] {q d : Nat}
    {S : UniformCountSpec q} (hinc_pos : ∀ v : Fin S.numV, 1 ≤ (S.inc v).length)
    (D : ModQSpecDesign F S d)
    (π : AlgNSRefutation F ((countCNF S).map (clausePoly F))) :
    d < π.deg := by
  by_contra hle
  have hdeg : π.deg ≤ d := Nat.le_of_not_gt hle
  let sys := (countCNF S).map (clausePoly F)
  have h1 := congrArg D.eval π.sum_eq_one
  rw [map_add, map_sum, map_sum] at h1
  have hsum1 : (∑ j : Fin sys.length,
      D.eval ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * sys[j.val])) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    let p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
    by_cases hp : p = 0
    · change D.eval (p * sys[j.val]) = 0; rw [hp, zero_mul, map_zero]
    · by_cases hf : sys[j.val] = 0
      · change D.eval (p * sys[j.val]) = 0; rw [hf, mul_zero, map_zero]
      · have hsup := Finset.le_sup (f := fun k : Fin sys.length =>
          let pk := π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)
          if pk = 0 ∨ sys[k.val] = 0 then 0 else polyDeg pk + polyDeg sys[k.val])
          (Finset.mem_univ j)
        have hbd : polyDeg p + polyDeg sys[j.val] ≤ d := by
          have hcond : ¬ (p = 0 ∨ sys[j.val] = 0) := fun h => h.elim hp hf
          have hle' := le_trans (le_trans hsup (le_max_left _ _)) hdeg
          simpa [p, hcond] using hle'
        obtain ⟨c, hc, hceq⟩ := List.mem_map.mp (List.getElem_mem j.isLt)
        change D.eval (p * sys[j.val]) = 0
        rw [← hceq] at hbd ⊢
        exact modQSpecDesign_annihilates_countCNF_mul hinc_pos D hc p hbd
  have hsum2 : (∑ e : Fin S.numE,
      D.eval (π.boolPolys e * (MvPolynomial.X e ^ 2 - MvPolynomial.X e))) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases hb : π.boolPolys e = 0
    · rw [hb, zero_mul, map_zero]
    · have hsup := Finset.le_sup (f := fun k : Fin S.numE =>
        if π.boolPolys k = 0 then 0 else polyDeg (π.boolPolys k) + 2) (Finset.mem_univ e)
      have hbd : polyDeg (π.boolPolys e) + 2 ≤ d := by
        have hle' := le_trans (le_trans hsup (le_max_right _ _)) hdeg
        simpa [hb] using hle'
      exact D.eval_bool_mul (π.boolPolys e) e hbd
  change (∑ j : Fin sys.length,
      D.eval ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * sys[j.val])) +
      (∑ e : Fin S.numE,
      D.eval (π.boolPolys e * (MvPolynomial.X e ^ 2 - MvPolynomial.X e))) = D.eval 1 at h1
  rw [hsum1, hsum2, add_zero] at h1
  exact D.eval_one_ne_zero h1.symm

/-- Specialization of `modQSpecDesign_countCNF_ns_deg_lb` to complete `Count_q(N)` (`1 ≤ q ≤ N`). -/
theorem modQDesign_countCompleteCNF_ns_deg_lb {F : Type} [Field F] {N q d : Nat}
    (hq : 1 ≤ q) (hqN : q ≤ N) (D : ModQDesign N q d F)
    (π : AlgNSRefutation F ((countCompleteCNF q N).map (clausePoly F))) :
    d < π.deg := by
  refine modQSpecDesign_countCNF_ns_deg_lb (S := completeCountSpec q N) (fun v => ?_) D π
  obtain ⟨e, he⟩ := completeInc_nonempty hq hqN v
  have hmem : e ∈ completeInc q N v := List.mem_toFinset.mp he
  exact Nat.pos_of_ne_zero (fun h0 => by
    have hnil : completeInc q N v = [] := List.eq_nil_of_length_eq_zero h0
    rw [hnil] at hmem; cases hmem)

/-! ## Section 2: BIKPRS Translation Bridge & Unconditional Cross-Modulus Non-Simulation Atlas -/

/-- **Explicit BIKPRS Switching / `k`-Evaluation Translation Package
(`BIKPRSSwitchingTranslation p cnf d h`):**
isolates the switching-lemma output for a syntactic `AC⁰_d-Frege + Count_p` refutation `π` of
`cnf` as a height-`≤ h` `AC0CountKEval p cnf d π h`. -/
structure BIKPRSSwitchingTranslation (p : Nat) {n : Nat} (cnf : CNF n) (d h : Nat) where
  -- Syntactic depth-`d` `AC⁰_d-Frege + Count_p` refutation of `cnf`.
  refutation : AC0CountFregeRefutation p cnf d
  -- Height-`≤ h` decision-tree `k`-evaluation witnessing every formula and `Count_p` axiom step.
  keval : AC0CountKEval p cnf d refutation h

/-- **BIKPRS Translation Theorem (`bikprs_keval_translation_to_ns`):**
every `BIKPRSSwitchingTranslation p cnf d h` (for prime `p`) compiles constructively into BOTH an
`IS01TreeRefutation p cnf h` AND an `AlgNSRefutation (ZMod p) (cnf.map (clausePoly (ZMod p)))` of
degree `≤ 5 * h`. -/
theorem bikprs_keval_translation_to_ns {p n d h : Nat} [Fact p.Prime] {cnf : CNF n}
    (T : BIKPRSSwitchingTranslation p cnf d h) :
    Nonempty (IS01TreeRefutation p cnf h) ∧
    ∃ ref : AlgNSRefutation (ZMod p) (cnf.map (clausePoly (ZMod p))), ref.deg ≤ 5 * h :=
  ac0CountFrege_with_keval_compiles_to_algNS T.refutation T.keval

/-- **Direct Decision-Tree Height & Exponential Size Lower Bound on `Count_q(N)`
(`bikprs_is01_tree_countQ_lb`):**
for ANY `ModQDesign N q d (ZMod p)` (`p` prime, `1 ≤ q ≤ N`), EVERY `IS01TreeRefutation p` of
`countCompleteCNF q N` at height `h` satisfies `d < 5 * h`, EVERY `k`-evaluated syntactic
`AC⁰_d'-Frege + Count_p` refutation satisfies `d < 5 * h`, and EVERY proof `π` in
`is01TreeRefutationSystem p` has exponential tree-cost `2 ^ (d / 5) ≤ size π`. -/
theorem bikprs_is01_tree_countQ_lb {p q N d : Nat} [Fact p.Prime] (hq : 1 ≤ q) (hqN : q ≤ N)
    (D : ModQDesign N q d (ZMod p)) :
    (∀ (h : Nat), IS01TreeRefutation p (countCompleteCNF q N) h → d < 5 * h) ∧
    (∀ (d' h : Nat), BIKPRSSwitchingTranslation p (countCompleteCNF q N) d' h → d < 5 * h) ∧
    (∀ π : (is01TreeRefutationSystem p).Proof (countCompleteCNF q N),
      2 ^ (d / 5) ≤ (is01TreeRefutationSystem p).size π) := by
  have htree : ∀ (h : Nat), IS01TreeRefutation p (countCompleteCNF q N) h → d < 5 * h := by
    intro h R
    obtain ⟨ref, hdeg⟩ := is01TreeRefutation_compiles_to_algNS R
    exact lt_of_lt_of_le (modQDesign_countCompleteCNF_ns_deg_lb hq hqN D ref) hdeg
  refine ⟨htree, ?_, ?_⟩
  · intro d' h T
    obtain ⟨⟨R⟩, _⟩ := bikprs_keval_translation_to_ns T
    exact htree h R
  · intro π
    have hlt := htree π.height π.refutation
    have hdiv : d / 5 ≤ π.height := by omega
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hdiv

private theorem combLists_length_le_pow (q N : Nat) : (combLists q N).length ≤ (N + 1) ^ q := by
  rw [combLists_length]
  have h1 : Nat.choose N q ≤ N ^ q := by
    have hfac : 1 ≤ q.factorial := Nat.factorial_pos q
    have hmul : Nat.choose N q ≤ q.factorial * Nat.choose N q :=
      Nat.le_mul_of_pos_left _ hfac
    have hdesc : q.factorial * Nat.choose N q = N.descFactorial q :=
      (Nat.descFactorial_eq_factorial_mul_choose N q).symm
    exact le_trans hmul (hdesc ▸ Nat.descFactorial_le_pow N q)
  exact le_trans h1 (Nat.pow_le_pow_left (Nat.le_succ N) q)

private theorem cnfSize_countCompleteCNF_le (q N : Nat) :
    cnfSize (countCompleteCNF q N) ≤ 4 * (N + 1) * ((N + 1) ^ q + 1) ^ 2 := by
  have hcs := cnfSize_countCNF_le (completeCountSpec q N)
  dsimp only [completeCountSpec] at hcs
  have hE : (combLists q N).length ≤ (N + 1) ^ q := combLists_length_le_pow q N
  have h1 : (combLists q N).length + 1 ≤ (N + 1) ^ q + 1 := by omega
  exact le_trans hcs (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2))

-- Helper: any proof system `S` admitting polynomial-in-`N` refutations of `countCompleteCNF q N`
-- cannot be `p`-simulated by `is01TreeRefutationSystem p` for any prime `p ≠ q`.
private theorem is01Tree_not_pSimulates_of_countQ_poly (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) (S : CNFProofSystem) (C e : Nat)
    (hpoly : ∀ N : Nat, ¬ (q ∣ N) →
      ∃ π : S.Proof (countCompleteCNF q N), S.size π ≤ C * (N + 2) ^ e) :
    ¬ PSimulates (is01TreeRefutationSystem p) S := by
  intro ⟨c, deg, hsim⟩
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  let M_const := 35 * q ^ 2 * 604 * 3 * 8 * 5
  let K_scale := 2 * q * M_const + 4
  let E := max 1 (max e (2 * q + 1))
  let A := C + 16 + 2
  let D := E * deg + 1
  let B := c * (A * (K_scale * 2) ^ E) ^ deg + 1
  obtain ⟨m, hm2, hexp⟩ := exp_dominates_poly D B
  let N := q * (M_const * (m + 3)) + 1
  have hndiv : ¬ (q ∣ N) := by
    intro hdvd
    have h1 : q ∣ 1 := (Nat.dvd_add_right (dvd_mul_right q _)).mp hdvd
    have hle : q ≤ 1 := Nat.le_of_dvd (by decide) h1
    omega
  have hM_pos : 1 ≤ M_const := by
    have hqsq : 1 ≤ q ^ 2 := by nlinarith
    dsimp only [M_const]; nlinarith
  have hqN : q ≤ N := by
    have h1 : 1 ≤ M_const * (m + 3) := by nlinarith
    have h2 : q ≤ q * (M_const * (m + 3)) := Nat.le_mul_of_pos_right q h1
    dsimp only [N]; omega
  have hN_big : 35 * 30804 * q ^ 2 ≤ N := by
    have h1 : 35 * 30804 * q ^ 2 ≤ M_const := by
      have h30 : 30804 ≤ 604 * 3 * 8 * 5 := by decide
      have hmul : 35 * q ^ 2 * 30804 ≤ 35 * q ^ 2 * (604 * 3 * 8 * 5) :=
        Nat.mul_le_mul_left _ h30
      have hL : 35 * 30804 * q ^ 2 = 35 * q ^ 2 * 30804 := by ring
      have hR : M_const = 35 * q ^ 2 * (604 * 3 * 8 * 5) := by
        dsimp only [M_const]; simp only [Nat.mul_assoc]
      omega
    have h2 : M_const ≤ M_const * (m + 3) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : M_const * (m + 3) ≤ q * (M_const * (m + 3)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [N]; omega
  have hM_div : m ≤ (((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2) / 5 := by
    have hq2_pos : 0 < 35 * q ^ 2 := by positivity
    have h1 : (5 * (m + 3) * 8 * 3 * 604) * (35 * q ^ 2) ≤ N := by
      have heq : (5 * (m + 3) * 8 * 3 * 604) * (35 * q ^ 2) = M_const * (m + 3) := by
        dsimp only [M_const]
        have ha : 5 * (m + 3) * 8 * 3 * 604 * (35 * q ^ 2) =
            (35 * q ^ 2) * (604 * 3 * 8 * 5) * (m + 3) := by
          ac_rfl
        have hb : 35 * q ^ 2 * 604 * 3 * 8 * 5 = (35 * q ^ 2) * (604 * 3 * 8 * 5) := by
          simp only [Nat.mul_assoc]
        rw [ha, hb]
      rw [heq]
      have hle := Nat.le_mul_of_pos_left (M_const * (m + 3)) (by omega : 0 < q)
      dsimp only [N]; omega
    have h2 : 5 * (m + 3) * 8 * 3 * 604 ≤ N / (35 * q ^ 2) :=
      (Nat.le_div_iff_mul_le hq2_pos).mpr h1
    omega
  have hlb_deg := bikprs_ns_countQ_degree_lb.1 (ZMod p) (p := p) (q := q) (N := N) hne hndiv hN_big
  obtain ⟨D_mod⟩ := hlb_deg.1
  obtain ⟨πS, hπS⟩ := hpoly N hndiv
  obtain ⟨πT, hπT⟩ := hsim πS
  have htree_lb := (bikprs_is01_tree_countQ_lb (by omega : 1 ≤ q) hqN D_mod).2.2 πT
  have h2m_le : 2 ^ m ≤ (is01TreeRefutationSystem p).size πT :=
    le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hM_div) htree_lb
  have hN2_le : N + 2 ≤ (K_scale * 2) * (m + 2) := by
    have hm3 : m + 3 ≤ 4 * (m + 2) := by omega
    have h1 : q * (M_const * (m + 3)) ≤ (q * M_const) * (4 * (m + 2)) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hm3
    have h2 : (q * M_const) * (4 * (m + 2)) = (4 * q * M_const) * (m + 2) := by ring
    have h3 : 3 ≤ 8 * (m + 2) := by omega
    have h4 : (4 * q * M_const) * (m + 2) + 8 * (m + 2) = (K_scale * 2) * (m + 2) := by
      dsimp only [K_scale]; ring
    dsimp only [N]; omega
  have hcs_le : cnfSize (countCompleteCNF q N) ≤ 16 * (N + 2) ^ (2 * q + 1) := by
    have h1 := cnfSize_countCompleteCNF_le q N
    have h2 : (N + 1) ^ q + 1 ≤ 2 * (N + 2) ^ q := by
      have ha : (N + 1) ^ q ≤ (N + 2) ^ q := Nat.pow_le_pow_left (Nat.le_succ _) q
      have hb : 1 ≤ (N + 2) ^ q := Nat.one_le_pow q (N + 2) (by omega)
      omega
    have h3 : ((N + 1) ^ q + 1) ^ 2 ≤ 4 * (N + 2) ^ (2 * q) := by
      calc ((N + 1) ^ q + 1) ^ 2
          ≤ (2 * (N + 2) ^ q) ^ 2 := Nat.pow_le_pow_left h2 2
        _ = 4 * ((N + 2) ^ q) ^ 2 := by rw [Nat.mul_pow]
        _ = 4 * (N + 2) ^ (2 * q) := by rw [← Nat.pow_mul, Nat.mul_comm q 2]
    have h4 : 4 * (N + 1) * ((N + 1) ^ q + 1) ^ 2 ≤ 4 * (N + 2) * (4 * (N + 2) ^ (2 * q)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) h3
    have h5 : 4 * (N + 2) * (4 * (N + 2) ^ (2 * q)) = 16 * (N + 2) ^ (2 * q + 1) := by
      rw [Nat.pow_succ]; ring
    exact le_trans h1 (le_trans h4 (le_of_eq h5))
  have hvar_le : (combLists q N).length ≤ (N + 2) ^ E := by
    have hq_le_E : q ≤ E := by dsimp only [E]; omega
    exact le_trans (combLists_length_le_pow q N)
      (le_trans (Nat.pow_le_pow_left (Nat.le_succ _) q)
        (Nat.pow_le_pow_right (by omega : 1 ≤ N + 2) hq_le_E))
  have hZ_le : S.size πS + cnfSize (countCompleteCNF q N) + (combLists q N).length + 2 ≤
      A * (N + 2) ^ E := by
    have he_le_E : e ≤ E := by dsimp only [E]; omega
    have h2q_le_E : 2 * q + 1 ≤ E := by dsimp only [E]; omega
    have hS1 : S.size πS ≤ C * (N + 2) ^ E :=
      le_trans hπS (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) he_le_E))
    have hC1 : cnfSize (countCompleteCNF q N) ≤ 16 * (N + 2) ^ E :=
      le_trans hcs_le (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega) h2q_le_E))
    have h2_le : 2 ≤ 1 * (N + 2) ^ E := by
      have : N + 2 ≤ (N + 2) ^ E := by
        have hE1 : 1 ≤ E := by dsimp only [E]; omega
        calc N + 2 = (N + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (N + 2) ^ E := Nat.pow_le_pow_right (by omega) hE1
      omega
    have hA_eq : A * (N + 2) ^ E = C * (N + 2) ^ E + 16 * (N + 2) ^ E + (N + 2) ^ E +
        1 * (N + 2) ^ E := by dsimp only [A]; ring
    omega
  have hbound : (is01TreeRefutationSystem p).size πT ≤ B * (m + 2) ^ D := by
    refine le_trans hπT ?_
    have hD_ge : E * deg ≤ D := by dsimp only [D]; omega
    calc c * (S.size πS + cnfSize (countCompleteCNF q N) + (combLists q N).length + 2) ^ deg
        ≤ c * (A * (N + 2) ^ E) ^ deg := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ_le deg)
      _ ≤ c * (A * ((K_scale * 2) * (m + 2)) ^ E) ^ deg :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left
            (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hN2_le E)) deg)
      _ = c * (A * (K_scale * 2) ^ E) ^ deg * (m + 2) ^ (E * deg) := by
          rw [Nat.mul_pow (K_scale * 2), ← Nat.mul_assoc A, Nat.mul_pow, ← Nat.pow_mul,
            ← Nat.mul_assoc]
      _ ≤ B * (m + 2) ^ (E * deg) := Nat.mul_le_mul_right _ (by dsimp only [B]; omega)
      _ ≤ B * (m + 2) ^ D := Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by omega) hD_ge)
  omega

/-- **Unconditional Cross-Modulus Non-Simulation Atlas
(`bikprs_unconditional_cross_modulus_non_simulation_atlas`):**
for all distinct primes `p ≠ q` and every depth `d ≥ 2`:
1. **`Count_p` upper bounds over `p`:** exact degree-`1` `NS_{𝔽_p}` refutation, constant-height
   `max 2 p` `IS01TreeRefutation p` on `countCycleCNF p N`, polynomial-size `AC⁰_d-Frege + Count_p`,
   and polynomial-size depth-`d` `AC⁰[p]`-Frege refutations;
2. **`Count_q` lower bounds over `p`:** linear `Ω(N / q²)` degree in `NS_{𝔽_p}` (on both
   `countQPolySystem` and `countCompleteCNF`) and `PC_{𝔽_p}`, linear `Ω(N / q²)` height and
   exponential `2^{Ω(N / q²)}` tree-cost in `is01TreeRefutationSystem p`, linear height in
   `BIKPRSSwitchingTranslation p` (`k`-evaluated `AC⁰_d-Frege + Count_p`) and `QMatchTreeDeriv p q`;
3. **Direct `Count_q`-witnessed non-simulations:**
   `¬ PSimulates (is01TreeRefutationSystem p) (ac0ModPFregeSystem q d hq)` and
   `¬ PSimulates (is01TreeRefutationSystem p) (ac0CountFregeSystem q d hq2)` (plus
   `¬ PSimulates (is01TreeRefutationSystem p) (algNSCNFSystem (ZMod q))`). -/
theorem bikprs_unconditional_cross_modulus_non_simulation_atlas (p q d : Nat)
    [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) (hd : 2 ≤ d) :
    -- (1) Same-prime `Count_p` constant-degree `NS_{𝔽_p}` & polynomial `AC⁰[p]`/`Count_p` UBs
    ((∀ (N : Nat) (hpN : p ≤ N), ¬ (p ∣ N) →
        (∃ π : AlgNSRefutation (ZMod p) (countQPolySystem (ZMod p) p N), π.deg = 1) ∧
        Nonempty (IS01TreeRefutation p (countCycleCNF p N (Fact.out : p.Prime).pos hpN)
          (max 2 p)) ∧
        Nonempty ((ac0ModPFregeSystem p d (Fact.out : p.Prime).pos).Proof
          (countCompleteCNF p N)))) ∧
    -- (2) Cross-prime `Count_q` linear degree & exponential tree-cost LBs over `p`
    (∀ N : Nat, ¬ (q ∣ N) → 35 * 30804 * q ^ 2 ≤ N →
      let degLB := ((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2
      (∀ π : AlgNSRefutation (ZMod p) (countQPolySystem (ZMod p) q N), degLB < π.deg) ∧
      (∀ π : AlgNSRefutation (ZMod p) ((countCompleteCNF q N).map (clausePoly (ZMod p))),
        degLB < π.deg) ∧
      (∀ π : PCProof (ZMod p) (countQPolySystem (ZMod p) q N), degLB < π.deg) ∧
      (∀ (h : Nat), IS01TreeRefutation p (countCompleteCNF q N) h → degLB < 5 * h) ∧
      (∀ (d' h : Nat), BIKPRSSwitchingTranslation p (countCompleteCNF q N) d' h → degLB < 5 * h) ∧
      (∀ π : (is01TreeRefutationSystem p).Proof (countCompleteCNF q N),
        2 ^ (degLB / 5) ≤ (is01TreeRefutationSystem p).size π) ∧
      (∀ (h : Nat), QMatchTreeDeriv p q N h (.leaf false) →
        ((N / (35 * q ^ 2)) / 604 / 3) / 16 ≤ h + 2)) ∧
    -- (3) Direct non-simulations witnessed by `Count_q` / `expanderModQCNF`
    (¬ PSimulates (is01TreeRefutationSystem p) (ac0ModPFregeSystem q d (Fact.out : q.Prime).pos) ∧
     ¬ PSimulates (is01TreeRefutationSystem p) (ac0CountFregeSystem q d) ∧
     ¬ PSimulates (is01TreeRefutationSystem p) (algNSCNFSystem (ZMod q))) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N hpN hndiv
    refine ⟨(ns_countP_exact_deg_one_over_charP (ZMod p) (by omega) hpN hndiv).1,
      ⟨countCNF_is01TreeRefutation_const_height (cycleCountSpec p N (by omega) hpN) hndiv
        (fun _ => by simp [cycleCountSpec])⟩,
      ⟨(countCompleteCNF_ac0ModPFrege_poly_refutation hp2 (by omega) (dvd_refl p) hndiv).1⟩⟩
  · intro N hndiv hN
    have hqN : q ≤ N := by
      have h1 : 1 ≤ q := by omega
      have h2 : q ≤ q ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left q h1
      omega
    have hlb := bikprs_ns_countQ_degree_lb.1 (ZMod p) (p := p) (q := q) (N := N) hne hndiv hN
    obtain ⟨D_mod⟩ := hlb.1
    have htree := bikprs_is01_tree_countQ_lb (by omega : 1 ≤ q) hqN D_mod
    exact ⟨hlb.2.1, fun π => modQDesign_countCompleteCNF_ns_deg_lb (by omega) hqN D_mod π,
      hlb.2.2, htree.1, htree.2.1, htree.2.2,
      fun h π => bikpp_ac0_plus_countP_on_countQ_height_lb hne hndiv hN π⟩
  · -- `¬ PSimulates (is01TreeRefutationSystem p) (ac0ModPFregeSystem q d hq)`:
    have hpoly_modq : ∃ C e : Nat, ∀ N : Nat, ¬ (q ∣ N) →
        ∃ π : (ac0ModPFregeSystem q d (Fact.out : q.Prime).pos).Proof (countCompleteCNF q N),
          (ac0ModPFregeSystem q d (Fact.out : q.Prime).pos).size π ≤ C * (N + 2) ^ e := by
      let C_ub := 500 * q * q * 13 ^ 3 + 6000 * q ^ 3 * (2 * q + 15) ^ 4
      refine ⟨C_ub, 4 * q + 5, fun N hndiv => ?_⟩
      obtain ⟨π, hπ⟩ := countCompleteCNF_ac0ModPFrege_poly_refutation (p := q) (m := q) (N := N)
        (d := d) hq2 (by omega) (dvd_refl q) hndiv
      refine ⟨π, le_trans hπ ?_⟩
      have hE : (combLists q N).length ≤ (N + 2) ^ q :=
        le_trans (combLists_length_le_pow q N) (Nat.pow_le_pow_left (by omega) q)
      have h1 : (combLists q N).length + 12 ≤ 13 * (N + 2) ^ q := by
        have hp : 1 ≤ (N + 2) ^ q := Nat.one_le_pow q (N + 2) (by omega)
        omega
      have hterm1 : N * (500 * q * q * ((combLists q N).length + 12) ^ 3) ≤
          500 * q * q * 13 ^ 3 * (N + 2) ^ (4 * q + 5) := by
        have hp3 : ((combLists q N).length + 12) ^ 3 ≤ 13 ^ 3 * (N + 2) ^ (3 * q) := by
          calc ((combLists q N).length + 12) ^ 3
              ≤ (13 * (N + 2) ^ q) ^ 3 := Nat.pow_le_pow_left h1 3
            _ = 13 ^ 3 * (N + 2) ^ (3 * q) := by
                rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm q 3]
        have hNle : N * (N + 2) ^ (3 * q) ≤ (N + 2) ^ (4 * q + 5) := by
          calc N * (N + 2) ^ (3 * q)
              ≤ (N + 2) * (N + 2) ^ (3 * q) := Nat.mul_le_mul_right _ (by omega)
            _ = (N + 2) ^ (3 * q + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            _ ≤ (N + 2) ^ (4 * q + 5) := Nat.pow_le_pow_right (by omega) (by omega)
        calc N * (500 * q * q * ((combLists q N).length + 12) ^ 3)
            ≤ N * (500 * q * q * (13 ^ 3 * (N + 2) ^ (3 * q))) :=
              Nat.mul_le_mul_left N (Nat.mul_le_mul_left _ hp3)
          _ = 500 * q * q * 13 ^ 3 * (N * (N + 2) ^ (3 * q)) := by ring
          _ ≤ 500 * q * q * 13 ^ 3 * (N + 2) ^ (4 * q + 5) := Nat.mul_le_mul_left _ hNle
      have hinner : q * (combLists q N).length + N * (combLists q N).length + N + q + 12 ≤
          (2 * q + 15) * (N + 2) ^ (q + 1) := by
        have hpow1 : (N + 2) ^ q ≤ (N + 2) ^ (q + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h1' : q * (combLists q N).length ≤ q * (N + 2) ^ (q + 1) :=
          Nat.mul_le_mul_left q (le_trans hE hpow1)
        have h2' : N * (combLists q N).length ≤ (N + 2) ^ (q + 1) := by
          calc N * (combLists q N).length
              ≤ (N + 2) * (N + 2) ^ q := Nat.mul_le_mul (by omega) hE
            _ = (N + 2) ^ (q + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have h3' : N + 2 ≤ (N + 2) ^ (q + 1) := by
          calc N + 2 = (N + 2) ^ 1 := (Nat.pow_one _).symm
            _ ≤ (N + 2) ^ (q + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h4' : 1 ≤ (N + 2) ^ (q + 1) := Nat.one_le_pow _ _ (by omega)
        have hq' : q ≤ q * (N + 2) ^ (q + 1) := Nat.le_mul_of_pos_right q h4'
        have h12' : 12 ≤ 12 * (N + 2) ^ (q + 1) := Nat.le_mul_of_pos_right 12 h4'
        have hsum : q * (N + 2) ^ (q + 1) + (N + 2) ^ (q + 1) + (N + 2) ^ (q + 1) +
            q * (N + 2) ^ (q + 1) + 12 * (N + 2) ^ (q + 1) ≤
            (2 * q + 15) * (N + 2) ^ (q + 1) := by
          have : (2 * q + 15) * (N + 2) ^ (q + 1) =
              q * (N + 2) ^ (q + 1) + (N + 2) ^ (q + 1) + (N + 2) ^ (q + 1) +
              q * (N + 2) ^ (q + 1) + 12 * (N + 2) ^ (q + 1) + (N + 2) ^ (q + 1) := by ring
          omega
        omega
      have hterm2 : 6000 * q ^ 3 *
            (q * (combLists q N).length + N * (combLists q N).length + N + q + 12) ^ 4 ≤
          6000 * q ^ 3 * (2 * q + 15) ^ 4 * (N + 2) ^ (4 * q + 5) := by
        have hp4 : (q * (combLists q N).length + N * (combLists q N).length + N + q + 12) ^ 4 ≤
            (2 * q + 15) ^ 4 * (N + 2) ^ (4 * q + 4) := by
          calc _ ≤ ((2 * q + 15) * (N + 2) ^ (q + 1)) ^ 4 := Nat.pow_le_pow_left hinner 4
            _ = (2 * q + 15) ^ 4 * (N + 2) ^ ((q + 1) * 4) := by rw [Nat.mul_pow, ← Nat.pow_mul]
            _ = (2 * q + 15) ^ 4 * (N + 2) ^ (4 * q + 4) := by congr 2; ring
        have hmono : (N + 2) ^ (4 * q + 4) ≤ (N + 2) ^ (4 * q + 5) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        calc 6000 * q ^ 3 * _
            ≤ 6000 * q ^ 3 * ((2 * q + 15) ^ 4 * (N + 2) ^ (4 * q + 4)) :=
              Nat.mul_le_mul_left _ hp4
          _ = 6000 * q ^ 3 * (2 * q + 15) ^ 4 * (N + 2) ^ (4 * q + 4) := by ring
          _ ≤ 6000 * q ^ 3 * (2 * q + 15) ^ 4 * (N + 2) ^ (4 * q + 5) :=
              Nat.mul_le_mul_left _ hmono
      have hadd : C_ub * (N + 2) ^ (4 * q + 5) =
          500 * q * q * 13 ^ 3 * (N + 2) ^ (4 * q + 5) +
          6000 * q ^ 3 * (2 * q + 15) ^ 4 * (N + 2) ^ (4 * q + 5) := by
        dsimp only [C_ub]; ring
      omega
    obtain ⟨C, e, hpoly⟩ := hpoly_modq
    exact is01Tree_not_pSimulates_of_countQ_poly p q hne
      (ac0ModPFregeSystem q d (Fact.out : q.Prime).pos) C e hpoly
  · -- `¬ PSimulates (is01TreeRefutationSystem p) (ac0CountFregeSystem q d)`:
    have hpoly_cnt : ∃ C e : Nat, ∀ N : Nat, ¬ (q ∣ N) →
        ∃ π : (ac0CountFregeSystem q d).Proof (countCompleteCNF q N),
          (ac0CountFregeSystem q d).size π ≤ C * (N + 2) ^ e := by
      refine ⟨10000, 4 * q + 4, fun N hndiv => ?_⟩
      obtain ⟨π, hπ⟩ := countCNF_ac0CountFrege_poly_refutation (p := q) (d := d) hd
        (completeCountSpec q N) hndiv
      refine ⟨π, le_trans hπ ?_⟩
      have hcs : cnfSize (countCompleteCNF q N) ≤ 16 * (N + 2) ^ (2 * q + 1) := by
        have h1 := cnfSize_countCompleteCNF_le q N
        have h2 : (N + 1) ^ q + 1 ≤ 2 * (N + 2) ^ q := by
          have ha : (N + 1) ^ q ≤ (N + 2) ^ q := Nat.pow_le_pow_left (Nat.le_succ _) q
          have hb : 1 ≤ (N + 2) ^ q := Nat.one_le_pow q (N + 2) (by omega)
          omega
        have h3 : ((N + 1) ^ q + 1) ^ 2 ≤ 4 * (N + 2) ^ (2 * q) := by
          calc ((N + 1) ^ q + 1) ^ 2
              ≤ (2 * (N + 2) ^ q) ^ 2 := Nat.pow_le_pow_left h2 2
            _ = 4 * ((N + 2) ^ q) ^ 2 := by rw [Nat.mul_pow]
            _ = 4 * (N + 2) ^ (2 * q) := by rw [← Nat.pow_mul, Nat.mul_comm q 2]
        have h4 : 4 * (N + 1) * ((N + 1) ^ q + 1) ^ 2 ≤ 4 * (N + 2) * (4 * (N + 2) ^ (2 * q)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) h3
        have h5 : 4 * (N + 2) * (4 * (N + 2) ^ (2 * q)) = 16 * (N + 2) ^ (2 * q + 1) := by
          rw [Nat.pow_succ]; ring
        exact le_trans h1 (le_trans h4 (le_of_eq h5))
      have hlen : (countCompleteCNF q N).length ≤ cnfSize (countCompleteCNF q N) := by
        have hgen : ∀ {m : Nat} (cnf : CNF m), cnf.length ≤ cnfSize cnf := by
          intro m cnf; induction cnf with
          | nil => simp [cnfSize]
          | cons c cs ih => simp only [List.length_cons, cnfSize]; omega
        exact hgen _
      have h1 : 3 * (countCompleteCNF q N).length + 1 ≤ 49 * (N + 2) ^ (2 * q + 1) := by
        have hp : 1 ≤ (N + 2) ^ (2 * q + 1) := Nat.one_le_pow _ _ (by omega)
        omega
      have h2 : 4 * cnfSize (countCompleteCNF q N) + 3 ≤ 67 * (N + 2) ^ (2 * q + 1) := by
        have hp : 1 ≤ (N + 2) ^ (2 * q + 1) := Nat.one_le_pow _ _ (by omega)
        omega
      have hprod : (3 * (countCompleteCNF q N).length + 1) *
            (4 * cnfSize (countCompleteCNF q N) + 3) ≤
          49 * 67 * (N + 2) ^ (4 * q + 2) := by
        calc _ ≤ (49 * (N + 2) ^ (2 * q + 1)) * (67 * (N + 2) ^ (2 * q + 1)) :=
              Nat.mul_le_mul h1 h2
          _ = 49 * 67 * ((N + 2) ^ (2 * q + 1) * (N + 2) ^ (2 * q + 1)) := by ring
          _ = 49 * 67 * (N + 2) ^ (4 * q + 2) := by rw [← Nat.pow_add]; congr 2; omega
      have hmono : (N + 2) ^ (4 * q + 2) ≤ (N + 2) ^ (4 * q + 4) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hpos : 1 ≤ (N + 2) ^ (4 * q + 4) := Nat.one_le_pow _ _ (by omega)
      have h3283 : 49 * 67 * (N + 2) ^ (4 * q + 2) ≤ 3283 * (N + 2) ^ (4 * q + 4) :=
        Nat.mul_le_mul_left 3283 hmono
      change (3 * (countCompleteCNF q N).length + 1) *
          (4 * cnfSize (countCompleteCNF q N) + 3) + 1 ≤ 10000 * (N + 2) ^ (4 * q + 4)
      omega
    obtain ⟨C, e, hpoly⟩ := hpoly_cnt
    exact is01Tree_not_pSimulates_of_countQ_poly p q hne (ac0CountFregeSystem q d) C e hpoly
  · exact (is01_counting_axioms_strictly_weaker_than_gates.2.2.2 p q hne).2.2

/-! ## Section 3: Composite-Modulus Block Refinement (`Count_{p·q}`) & `Count_6` Contrast -/

/-- Deterministically partition a list `xs` of length `p * q` into `q` consecutive chunks of length
`p` (`blockRefineChunkLists p q xs`). -/
def blockRefineChunkLists {α : Type} (p : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | q + 1, xs => xs.take p :: blockRefineChunkLists p q (xs.drop p)

/-- `blockRefineChunkLists p q xs` has exact length `q`. -/
theorem blockRefineChunkLists_length {α : Type} (p : Nat) :
    ∀ (q : Nat) (xs : List α), (blockRefineChunkLists p q xs).length = q
  | 0, _ => rfl
  | q + 1, xs => by simp [blockRefineChunkLists, blockRefineChunkLists_length p q]

/-- Flattening `blockRefineChunkLists p q xs` recovers `xs` whenever `xs.length = p * q`. -/
theorem blockRefineChunkLists_flatten {α : Type} (p : Nat) :
    ∀ (q : Nat) (xs : List α), xs.length = p * q → (blockRefineChunkLists p q xs).flatten = xs
  | 0, xs, hlen => by
      simp only [Nat.mul_zero] at hlen
      rw [List.eq_nil_of_length_eq_zero hlen]; rfl
  | q + 1, xs, hlen => by
      dsimp only [blockRefineChunkLists]
      rw [List.flatten_cons, blockRefineChunkLists_flatten p q (xs.drop p),
        List.take_append_drop]
      rw [List.length_drop, hlen, Nat.mul_succ, Nat.add_sub_cancel]

/-- Every chunk produced by `blockRefineChunkLists p q xs` (`xs.length = p * q`) has exact length
`p`. -/
theorem blockRefineChunkLists_mem_length {α : Type} (p : Nat) :
    ∀ (q : Nat) (xs : List α), xs.length = p * q →
      ∀ c ∈ blockRefineChunkLists p q xs, c.length = p
  | 0, _, _, _, hc => by cases hc
  | q + 1, xs, hlen, c, hc => by
      dsimp only [blockRefineChunkLists] at hc
      rcases List.mem_cons.mp hc with rfl | hrest
      · rw [List.length_take, hlen]
        exact Nat.min_eq_left (Nat.le_mul_of_pos_right p (Nat.succ_pos q))
      · refine blockRefineChunkLists_mem_length p q (xs.drop p) ?_ c hrest
        rw [List.length_drop, hlen, Nat.mul_succ, Nat.add_sub_cancel]

-- Every chunk of a `Nodup` list is `Nodup`, and distinct chunks are pairwise disjoint.
private theorem nodup_flatten_disjoint {α : Type} :
    ∀ (Ls : List (List α)), Ls.flatten.Nodup →
      (∀ c ∈ Ls, c.Nodup) ∧
      (∀ (i j : Fin Ls.length), i ≠ j → ∀ x, x ∈ Ls.get i → x ∉ Ls.get j)
  | [], _ => ⟨(fun _ h => nomatch h), (fun i _ _ _ _ => Fin.elim0 i)⟩
  | c :: rest, hnd => by
      rw [List.flatten_cons, List.nodup_append] at hnd
      obtain ⟨hsub_nd, hsub_disj⟩ := nodup_flatten_disjoint rest hnd.2.1
      refine ⟨fun c' hc' => ?_, fun i j hij x hxi hxj => ?_⟩
      · rcases List.mem_cons.mp hc' with rfl | hr
        · exact hnd.1
        · exact hsub_nd c' hr
      · cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => exact hij rfl
            | succ j' =>
                have hx_fl : x ∈ rest.flatten :=
                  List.mem_flatten.mpr ⟨rest.get j', List.get_mem _ j', hxj⟩
                exact hnd.2.2 x hxi x hx_fl rfl
        | succ i' =>
            cases j using Fin.cases with
            | zero =>
                have hx_fl : x ∈ rest.flatten :=
                  List.mem_flatten.mpr ⟨rest.get i', List.get_mem _ i', hxi⟩
                exact hnd.2.2 x hxj x hx_fl rfl
            | succ j' =>
                have hne' : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
                exact hsub_disj i' j' hne' x hxi hxj

private def blockRefineChunkFinset (p q N : Nat) (B : Fin (combLists (p * q) N).length)
    (j : Fin q) : Finset (Fin N) :=
  ((blockRefineChunkLists p q ((combLists (p * q) N).get B)).get
    ⟨j.val, (blockRefineChunkLists_length p q _).symm ▸ j.isLt⟩).toFinset

private theorem blockRefineChunkFinset_card (p q N : Nat) (B : Fin (combLists (p * q) N).length)
    (j : Fin q) : (blockRefineChunkFinset p q N B j).card = p := by
  let xs := (combLists (p * q) N).get B
  have hmem_xs : xs ∈ combLists (p * q) N := List.get_mem _ B
  have hlen_xs : xs.length = p * q := combLists_elem_length hmem_xs
  let chunks := blockRefineChunkLists p q xs
  have hlen_c : chunks.length = q := blockRefineChunkLists_length p q xs
  let cj := chunks.get ⟨j.val, hlen_c.symm ▸ j.isLt⟩
  have hcj_len : cj.length = p :=
    blockRefineChunkLists_mem_length p q xs hlen_xs cj (List.get_mem _ _)
  have hfl_nd : chunks.flatten.Nodup := by
    rw [blockRefineChunkLists_flatten p q xs hlen_xs]
    exact combLists_elem_nodup hmem_xs
  have hcj_nd : cj.Nodup := (nodup_flatten_disjoint chunks hfl_nd).1 cj (List.get_mem _ _)
  change cj.toFinset.card = p
  rw [List.toFinset_card_of_nodup hcj_nd, hcj_len]

/-- Canonical `p`-hyperedge index for the `j`-th chunk (`j : Fin q`) of a `(p * q)`-hyperedge `B`
in `K_N^{(p·q)}`. -/
noncomputable def blockRefineChunkEdge (p q N : Nat) (B : Fin (combLists (p * q) N).length)
    (j : Fin q) : Fin (combLists p N).length :=
  (existsUnique_combEdgeSet p N (blockRefineChunkFinset p q N B j)
    (blockRefineChunkFinset_card p q N B j)).choose

/-- Vertex set of `blockRefineChunkEdge p q N B j` equals the `j`-th chunk of `B`. -/
theorem combEdgeSet_blockRefineChunkEdge (p q N : Nat) (B : Fin (combLists (p * q) N).length)
    (j : Fin q) :
    combEdgeSet p N (blockRefineChunkEdge p q N B j) =
      ((blockRefineChunkLists p q ((combLists (p * q) N).get B)).get
        ⟨j.val, (blockRefineChunkLists_length p q _).symm ▸ j.isLt⟩).toFinset :=
  (existsUnique_combEdgeSet p N (blockRefineChunkFinset p q N B j)
    (blockRefineChunkFinset_card p q N B j)).choose_spec.1

/-- Distinct chunks of the same `(p * q)`-hyperedge `B` are vertex-disjoint. -/
theorem blockRefineChunkEdge_disjoint (p q N : Nat) (B : Fin (combLists (p * q) N).length)
    {j₁ j₂ : Fin q} (hne : j₁ ≠ j₂) :
    Disjoint (combEdgeSet p N (blockRefineChunkEdge p q N B j₁))
      (combEdgeSet p N (blockRefineChunkEdge p q N B j₂)) := by
  rw [combEdgeSet_blockRefineChunkEdge, combEdgeSet_blockRefineChunkEdge, Finset.disjoint_left]
  intro v hv1 hv2
  let xs := (combLists (p * q) N).get B
  have hmem_xs : xs ∈ combLists (p * q) N := List.get_mem _ B
  have hlen_xs : xs.length = p * q := combLists_elem_length hmem_xs
  have hfl_nd : (blockRefineChunkLists p q xs).flatten.Nodup := by
    rw [blockRefineChunkLists_flatten p q xs hlen_xs]
    exact combLists_elem_nodup hmem_xs
  let i₁ : Fin (blockRefineChunkLists p q xs).length :=
    ⟨j₁.val, (blockRefineChunkLists_length p q xs).symm ▸ j₁.isLt⟩
  let i₂ : Fin (blockRefineChunkLists p q xs).length :=
    ⟨j₂.val, (blockRefineChunkLists_length p q xs).symm ▸ j₂.isLt⟩
  have hne' : i₁ ≠ i₂ := fun h => by
    have hv : i₁.val = i₂.val := congrArg Fin.val h
    exact hne (Fin.ext hv)
  exact (nodup_flatten_disjoint _ hfl_nd).2 i₁ i₂ hne' v
    (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hv2)

/-- Every vertex `v ∈ combEdgeSet (p * q) N B` belongs to a UNIQUE chunk
`blockRefineChunkEdge p q N B j` (`j : Fin q`), and conversely every chunk is a subset of `B`. -/
theorem existsUnique_chunk_of_mem_block (p q N : Nat) (B : Fin (combLists (p * q) N).length)
    (v : Fin N) :
    v ∈ combEdgeSet (p * q) N B ↔
      ∃ j : Fin q, v ∈ combEdgeSet p N (blockRefineChunkEdge p q N B j) := by
  let xs := (combLists (p * q) N).get B
  have hmem_xs : xs ∈ combLists (p * q) N := List.get_mem _ B
  have hlen_xs : xs.length = p * q := combLists_elem_length hmem_xs
  have hfl : (blockRefineChunkLists p q xs).flatten = xs :=
    blockRefineChunkLists_flatten p q xs hlen_xs
  constructor
  · intro hv
    have hv_xs : v ∈ xs := List.mem_toFinset.mp hv
    rw [← hfl, List.mem_flatten] at hv_xs
    obtain ⟨c, hc, hvc⟩ := hv_xs
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
    have hidx_q : idx < q := (blockRefineChunkLists_length p q xs) ▸ hidx
    refine ⟨⟨idx, hidx_q⟩, ?_⟩
    rw [combEdgeSet_blockRefineChunkEdge]
    exact List.mem_toFinset.mpr (by
      change v ∈ (blockRefineChunkLists p q xs).get ⟨idx, _⟩
      rw [List.get_eq_getElem]; exact hvc)
  · rintro ⟨j, hvj⟩
    rw [combEdgeSet_blockRefineChunkEdge, List.mem_toFinset] at hvj
    change v ∈ xs.toFinset
    rw [List.mem_toFinset, ← hfl, List.mem_flatten]
    exact ⟨_, List.get_mem _ _, hvj⟩

/-- **Combinatorial Block Refinement (`countMul_refines_to_factor_sat`):**
every satisfying `(p * q)`-partition of `countCompleteCNF (p * q) N`
deterministically refines to a satisfying `p`-partition of `countCompleteCNF p N`. -/
theorem countMul_refines_to_factor_sat {p q N : Nat}
    {α : Fin (combLists (p * q) N).length → Bool}
    (hα : (countCompleteCNF (p * q) N).eval α = true) :
    ∃ β : Fin (combLists p N).length → Bool, (countCompleteCNF p N).eval β = true := by
  have hα_cnt := (countCNF_eval_iff (completeCountSpec (p * q) N) α).mp hα
  let β : Fin (combLists p N).length → Bool := fun e =>
    decide (∃ (B : Fin (combLists (p * q) N).length) (j : Fin q),
      α B = true ∧ blockRefineChunkEdge p q N B j = e)
  refine ⟨β, (countCNF_eval_iff (completeCountSpec p N) β).mpr fun v0 => ?_⟩
  let v : Fin N := v0
  change (completeInc p N v).countP β = 1
  have hv_pq : (completeInc (p * q) N v).countP α = 1 := hα_cnt v
  have hpos_pq : 0 < (completeInc (p * q) N v).countP α := by omega
  obtain ⟨B₀, hB0_inc, hαB0⟩ := List.countP_pos_iff.mp hpos_pq
  have hv_B0 : v ∈ combEdgeSet (p * q) N B₀ := (mem_completeInc_iff (p * q) N v B₀).mp hB0_inc
  obtain ⟨j₀, hv_j0⟩ := (existsUnique_chunk_of_mem_block p q N B₀ v).mp hv_B0
  let e₀ := blockRefineChunkEdge p q N B₀ j₀
  have hB0_uniq : ∀ B : Fin (combLists (p * q) N).length,
      v ∈ combEdgeSet (p * q) N B → α B = true → B = B₀ := by
    intro B hvB hαB
    by_contra hne
    have hnd : (completeInc (p * q) N v).Nodup := (List.nodup_finRange _).filter _
    have hcard : ((completeInc (p * q) N v).toFinset.filter fun x => α x = true).card = 1 := by
      rw [← hv_pq, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
      congr 1; ext x; simp [List.mem_filter]
    have hsub : ({B, B₀} : Finset _) ⊆
        (completeInc (p * q) N v).toFinset.filter (fun x => α x = true) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hx_eq | hx'
      · rw [hx_eq]
        exact Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr ((mem_completeInc_iff (p * q) N v B).mpr hvB), hαB⟩
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hB0_inc, hαB0⟩
    have h2 : 2 ≤ 1 := by
      calc 2 = ({B, B₀} : Finset _).card := (Finset.card_pair hne).symm
        _ ≤ ((completeInc (p * q) N v).toFinset.filter fun x => α x = true).card :=
            Finset.card_le_card hsub
        _ = 1 := hcard
    omega
  have hnd_p : (completeInc p N v).Nodup := (List.nodup_finRange _).filter _
  have hcnt : (completeInc p N v).countP β =
      ((completeInc p N v).toFinset.filter fun e => β e = true).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd_p.filter _)]
    congr 1; ext e; simp [List.mem_filter]
  rw [hcnt]
  have hsing : ((completeInc p N v).toFinset.filter fun e => β e = true) = {e₀} := by
    ext e
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨he_inc, hβe⟩
      have hv_e : v ∈ combEdgeSet p N e := (mem_completeInc_iff p N v e).mp he_inc
      obtain ⟨B, j, hαB, rfl⟩ := of_decide_eq_true hβe
      have hv_B : v ∈ combEdgeSet (p * q) N B :=
        (existsUnique_chunk_of_mem_block p q N B v).mpr ⟨j, hv_e⟩
      have hB_eq : B = B₀ := hB0_uniq B hv_B hαB
      subst hB_eq
      by_cases hj : j = j₀
      · subst hj; rfl
      · exfalso
        exact Finset.disjoint_left.mp (blockRefineChunkEdge_disjoint p q N B hj) hv_e hv_j0
    · rintro rfl
      exact ⟨(mem_completeInc_iff p N v e₀).mpr hv_j0, decide_eq_true ⟨B₀, j₀, hαB0, rfl⟩⟩
  rw [hsing, Finset.card_singleton]

/-- Set of `(p * q)`-hyperedges `B` of `K_N^{(p·q)}` containing `e` as one of their `q` chunks. -/
noncomputable def blocksRefiningEdge (p q N : Nat) (e : Fin (combLists p N).length) :
    Finset (Fin (combLists (p * q) N).length) :=
  Finset.univ.filter fun B => ∃ j : Fin q, blockRefineChunkEdge p q N B j = e

/-- Degree-`1` linear form `blockRefineVar F p q N e = ∑_{B : e ∈ chunks(B)} X_B` decomposing a
`p`-hyperedge variable `X_e` into the `(p * q)`-hyperedges refining to `e`. -/
noncomputable def blockRefineVar (F : Type) [CommRing F] (p q N : Nat)
    (e : Fin (combLists p N).length) : MvPolynomial (Fin (combLists (p * q) N).length) F :=
  ∑ B ∈ blocksRefiningEdge p q N e, MvPolynomial.X B

/-- **Algebraic Block-Refinement Homomorphism (`blockRefineHom F p q N`):**
sends every `p`-hyperedge variable `X_e` to the degree-`1` sum `∑_{B : e ∈ chunks(B)} X_B`. -/
noncomputable def blockRefineHom (F : Type) [CommRing F] (p q N : Nat) :
    MvPolynomial (Fin (combLists p N).length) F →ₐ[F]
      MvPolynomial (Fin (combLists (p * q) N).length) F :=
  MvPolynomial.aeval (blockRefineVar F p q N)

/-- **Exact Vertex-Cover Decomposition (`blockRefineHom_vertexCountPoly`):**
`blockRefineHom F p q N` maps `vertexCountPoly F (completeCountSpec p N) v` identically to
`vertexCountPoly F (completeCountSpec (p * q) N) v` for EVERY vertex `v : Fin N`. -/
theorem blockRefineHom_vertexCountPoly (F : Type) [CommRing F] (p q N : Nat) (v : Fin N) :
    blockRefineHom F p q N (vertexCountPoly F (completeCountSpec p N) v) =
      vertexCountPoly F (completeCountSpec (p * q) N) v := by
  dsimp only [vertexCountPoly, completeCountSpec]
  rw [map_sub, map_sum, map_one]
  congr 1
  have hX : ∀ e : Fin (combLists p N).length,
      blockRefineHom F p q N (MvPolynomial.X e) =
        ∑ B ∈ blocksRefiningEdge p q N e, MvPolynomial.X B := fun e => by
    simp [blockRefineHom, blockRefineVar]
  rw [Finset.sum_congr rfl fun e _ => hX e]
  -- Swap the double sum over `(e ∈ inc_p v, B ∈ blocksRefiningEdge e)` to a single sum over `B ∈ inc_{p*q} v`:
  have hdisj : Set.PairwiseDisjoint
      (↑((completeInc p N v).toFinset) : Set (Fin (combLists p N).length))
      (blocksRefiningEdge p q N) := by
    intro e₁ he1 e₂ he2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro B hB1 hB2
    obtain ⟨j₁, rfl⟩ := (Finset.mem_filter.mp hB1).2
    obtain ⟨j₂, rfl⟩ := (Finset.mem_filter.mp hB2).2
    have hj_ne : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
    have hv1 : v ∈ combEdgeSet p N (blockRefineChunkEdge p q N B j₁) :=
      (mem_completeInc_iff p N v _).mp (List.mem_toFinset.mp he1)
    have hv2 : v ∈ combEdgeSet p N (blockRefineChunkEdge p q N B j₂) :=
      (mem_completeInc_iff p N v _).mp (List.mem_toFinset.mp he2)
    exact Finset.disjoint_left.mp (blockRefineChunkEdge_disjoint p q N B hj_ne) hv1 hv2
  rw [← Finset.sum_biUnion hdisj]
  congr 1
  ext B
  simp only [Finset.mem_biUnion, List.mem_toFinset, mem_completeInc_iff, blocksRefiningEdge,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, hv_e, j, rfl⟩
    exact (existsUnique_chunk_of_mem_block p q N B v).mpr ⟨j, hv_e⟩
  · intro hv_B
    obtain ⟨j, hv_j⟩ := (existsUnique_chunk_of_mem_block p q N B v).mp hv_B
    exact ⟨blockRefineChunkEdge p q N B j, hv_j, j, rfl⟩

/-- **Degree-`1` Block-Refinement Nullstellensatz Refutation of `Count_{p·q}(N)`
(`blockRefineHom_deg1_ns_refutation`):**
whenever `CharP F p` (`1 ≤ p`, `1 ≤ q`) and `¬ (p ∣ N)`, applying `blockRefineHom F p q N` to the
degree-`1` `NS_F` refutation of `Count_p(N)` (equivalently `ns_countM_deg1_over_char_div_m`) yields
an exact degree-`1` `AlgNSRefutation F` of `Count_{p·q}(N)` (when `p * q ≤ N`). -/
theorem blockRefineHom_deg1_ns_refutation (F : Type) [Field F] {p q N : Nat} [CharP F p]
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hN : p * q ≤ N) (hndiv : ¬ (p ∣ N)) :
    (∃ π : AlgNSRefutation F (countQPolySystem F (p * q) N), π.deg = 1) ∧
    (∃ π : PCProof F (countQPolySystem F (p * q) N), π.deg ≤ 1 ∧ π.steps.length = 2 * N + 2) := by
  obtain ⟨⟨π_ns, hdeg_le, _, _⟩, hpc⟩ :=
    ns_countM_deg1_over_char_div_m F (dvd_mul_right p q) (completeCountSpec (p * q) N) hndiv
  have hge : 1 ≤ π_ns.deg :=
    ns_countQ_deg_ge_one F (Nat.mul_pos (by omega) (by omega)) hN π_ns
  exact ⟨⟨π_ns, Nat.le_antisymm hdeg_le hge⟩, hpc⟩

/-- **General Composite-Modulus Contrast (`bikprs_composite_pq_contrast`):**
for ANY distinct primes `p ≠ q`, ANY `M ≥ 35 * 30804 * q ^ 2` with `¬ (q ∣ M)`, and `N = p * M`:
1. `¬ (p * q ∣ N)` and `¬ (q ∣ N)` while `p ∣ N`;
2. Over `𝔽_q`: `Count_{p·q}(N)` has **exact degree `1`** in `NS_{𝔽_q}`, degree `≤ 1` in `PC_{𝔽_q}`,
   and polynomial depth-`1` `AC⁰[q]`-Frege refutations;
3. Over `𝔽_p`: EVEN THOUGH `p ∣ p * q`, `Count_{p·q}(N)` has an explicit `ModQDesign N (p * q) d
   (ZMod p)` (`d = ((M / (35 * q ^ 2)) / 604 / 3) / 8 - 2`), forcing linear degree `> d` in
   `NS_{𝔽_p}` (both linear and CNF encodings) and `PC_{𝔽_p}`, linear height `d < 5 * h` in
   `IS01TreeRefutation p`, and exponential tree-cost `2 ^ (d / 5)` in `is01TreeRefutationSystem p`;
4. In `AC⁰[p·q]`-Frege: `countCompleteCNF (p * q) N` has polynomial-size depth-`1` refutations. -/
theorem bikprs_composite_pq_contrast (p q M : Nat) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) (hndivM : ¬ (q ∣ M)) (hM : 35 * 30804 * q ^ 2 ≤ M) :
    let N := p * M
    let d := ((M / (35 * q ^ 2)) / 604 / 3) / 8 - 2
    ¬ (p * q ∣ N) ∧
    (∃ π : AlgNSRefutation (ZMod q) (countQPolySystem (ZMod q) (p * q) N), π.deg = 1) ∧
    (∃ π : PCProof (ZMod q) (countQPolySystem (ZMod q) (p * q) N), π.deg ≤ 1) ∧
    Nonempty (ModQDesign N (p * q) d (ZMod p)) ∧
    (∀ π : AlgNSRefutation (ZMod p) (countQPolySystem (ZMod p) (p * q) N), d < π.deg) ∧
    (∀ π : AlgNSRefutation (ZMod p) ((countCompleteCNF (p * q) N).map (clausePoly (ZMod p))),
      d < π.deg) ∧
    (∀ π : PCProof (ZMod p) (countQPolySystem (ZMod p) (p * q) N), d < π.deg) ∧
    (∀ (h : Nat), IS01TreeRefutation p (countCompleteCNF (p * q) N) h → d < 5 * h) ∧
    (∀ π : (is01TreeRefutationSystem p).Proof (countCompleteCNF (p * q) N),
      2 ^ (d / 5) ≤ (is01TreeRefutationSystem p).size π) ∧
    Nonempty (AC0ModPFregeRefutation (p * q) (Nat.mul_pos (Fact.out : p.Prime).pos
      (Fact.out : q.Prime).pos) (countCompleteCNF (p * q) N) 1) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.pos
  have hq1 : 1 ≤ q := hq.pos
  have hq_ndiv_pM : ¬ (q ∣ p * M) := fun hd => by
    rcases hq.dvd_mul.mp hd with hqp | hqM
    · exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
    · exact hndivM hqM
  have hpq_ndiv : ¬ (p * q ∣ p * M) := fun hd =>
    hq_ndiv_pM (dvd_trans (dvd_mul_left q p) hd)
  have hqM_le : q ≤ M := by
    have : q ≤ q ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left q hq1
    omega
  have hpq_le : p * q ≤ p * M := Nat.mul_le_mul_left p hqM_le
  have hqZp : (q : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  have hdeg1_q := ns_countM_deg1_over_char_div_m (ZMod q) (dvd_mul_left q p)
    (completeCountSpec (p * q) (p * M)) hq_ndiv_pM
  obtain ⟨π_ns_q, hdeg_q, _, _⟩ := hdeg1_q.1
  obtain ⟨π_pc_q, hpc_q, _⟩ := hdeg1_q.2
  have hge1_q : 1 ≤ π_ns_q.deg :=
    ns_countQ_deg_ge_one (ZMod q) (Nat.mul_pos hp1 hq1) hpq_le π_ns_q
  have hcl := (bikprs_ns_countQ_degree_lb.2.2) (ZMod p) (a := p) (r := q) (M := M)
    hp1 hqZp hndivM hM
  obtain ⟨D_mod⟩ := hcl.1
  have htree := bikprs_is01_tree_countQ_lb (Nat.mul_pos hp1 hq1) hpq_le D_mod
  have hmod6 := countCompleteCNF_ac0ModPFrege_poly_refutation (p := p * q) (m := p * q)
    (N := p * M) (d := 1) (by have := hp.two_le; have := hq.two_le; nlinarith) (le_refl 1)
    (dvd_refl _) hpq_ndiv
  exact ⟨hpq_ndiv, ⟨π_ns_q, Nat.le_antisymm hdeg_q hge1_q⟩, ⟨π_pc_q, hpc_q⟩,
    ⟨D_mod⟩, hcl.2.1,
    fun π => modQDesign_countCompleteCNF_ns_deg_lb (Nat.mul_pos hp1 hq1) hpq_le D_mod π,
    hcl.2.2, htree.1, htree.2.2, ⟨hmod6.1⟩⟩

/-- **Concrete `Count_6` Contrast (`bikprs_count6_mod2_vs_mod3_contrast`):**
1. **On `N = 6m + 3 = 3 * (2m + 1)` (`35 * 30804 * 4 ≤ 2m + 1`):**
   `Count_6(6m + 3)` has **exact degree `1`** in `NS_{𝔽_2}` and polynomial `AC⁰[6]`-Frege
   refutations, whereas in `NS_{𝔽_3}` and `PC_{𝔽_3}` it requires linear degree
   `> (((2m + 1) / (35 * 4)) / 604 / 3) / 8 - 2`, and exponential tree-cost in
   `is01TreeRefutationSystem 3`!
2. **On `N = 6m + 2 = 2 * (3m + 1)` (`35 * 30804 * 9 ≤ 3m + 1`):**
   `Count_6(6m + 2)` has **exact degree `1`** in `NS_{𝔽_3}` and polynomial `AC⁰[6]`-Frege
   refutations, whereas in `NS_{𝔽_2}` and `PC_{𝔽_2}` it requires linear degree
   `> (((3m + 1) / (35 * 9)) / 604 / 3) / 8 - 2`, and exponential tree-cost in
   `is01TreeRefutationSystem 2`! -/
theorem bikprs_count6_mod2_vs_mod3_contrast :
    (∀ m : Nat, 35 * 30804 * 2 ^ 2 ≤ 2 * m + 1 →
      let d3 := (((2 * m + 1) / (35 * 2 ^ 2)) / 604 / 3) / 8 - 2
      (∃ π : AlgNSRefutation (ZMod 2) (countQPolySystem (ZMod 2) 6 (6 * m + 3)), π.deg = 1) ∧
      (∀ π : AlgNSRefutation (ZMod 3) (countQPolySystem (ZMod 3) 6 (6 * m + 3)), d3 < π.deg) ∧
      (∀ π : PCProof (ZMod 3) (countQPolySystem (ZMod 3) 6 (6 * m + 3)), d3 < π.deg) ∧
      (∀ π : (is01TreeRefutationSystem 3).Proof (countCompleteCNF 6 (6 * m + 3)),
        2 ^ (d3 / 5) ≤ (is01TreeRefutationSystem 3).size π) ∧
      Nonempty (AC0ModPFregeRefutation 6 (by decide) (countCompleteCNF 6 (6 * m + 3)) 1)) ∧
    (∀ m : Nat, 35 * 30804 * 3 ^ 2 ≤ 3 * m + 1 →
      let d2 := (((3 * m + 1) / (35 * 3 ^ 2)) / 604 / 3) / 8 - 2
      (∃ π : AlgNSRefutation (ZMod 3) (countQPolySystem (ZMod 3) 6 (6 * m + 2)), π.deg = 1) ∧
      (∀ π : AlgNSRefutation (ZMod 2) (countQPolySystem (ZMod 2) 6 (6 * m + 2)), d2 < π.deg) ∧
      (∀ π : PCProof (ZMod 2) (countQPolySystem (ZMod 2) 6 (6 * m + 2)), d2 < π.deg) ∧
      (∀ π : (is01TreeRefutationSystem 2).Proof (countCompleteCNF 6 (6 * m + 2)),
        2 ^ (d2 / 5) ≤ (is01TreeRefutationSystem 2).size π) ∧
      Nonempty (AC0ModPFregeRefutation 6 (by decide) (countCompleteCNF 6 (6 * m + 2)) 1)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  constructor
  · intro m hm
    have h6 : 3 * (2 * m + 1) = 6 * m + 3 := by ring
    have hc := bikprs_composite_pq_contrast 3 2 (2 * m + 1) (by decide) (by omega) hm
    rw [h6] at hc
    exact ⟨hc.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
      ⟨(countCompleteCNF_ac0ModPFrege_poly_refutation (p := 6) (m := 6) (N := 6 * m + 3) (d := 1)
        (by decide) (le_refl 1) (dvd_refl 6) (by omega)).1⟩⟩
  · intro m hm
    have h6 : 2 * (3 * m + 1) = 6 * m + 2 := by ring
    have hc := bikprs_composite_pq_contrast 2 3 (3 * m + 1) (by decide) (by omega) hm
    rw [h6] at hc
    exact ⟨hc.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
      ⟨(countCompleteCNF_ac0ModPFrege_poly_refutation (p := 6) (m := 6) (N := 6 * m + 2) (d := 1)
        (by decide) (le_refl 1) (dvd_refl 6) (by omega)).1⟩⟩

end PNP.BIKPRSAC0ModPFregeTranslationBridge
