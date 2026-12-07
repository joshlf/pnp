/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ModularCountingPrinciplesCore
import PNP.AlekhnovichRazborovExpanderPC
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# BIKPP Modular `q`-Designs, Arbitrary-Prime Fourier Idempotents, & BGIP Gadget Core

This module provides the core algebraic, combinatorial, and spectral infrastructure for the
Beame–Impagliazzo–Krajíček–Pitassi–Pudlák (*STOC* 1994 / *Proc. London Math. Soc.* 73(1):1–26,
1996) modular `q`-design lower bounds and the Buss–Grigoriev–Impagliazzo–Pitassi (*JCSS*
62(2):267–289, 2001) linear-degree Polynomial Calculus lower bounds on `Count_q^N`:

1. **BIKPP Modular `q`-Designs & Exact Char-`0` Threshold (`Section 1`):**
   - `BIKPPDesign R S d` and design soundness `ns_degree_gt_of_bikpp_design`;
   - `IsPartialQMatching`, `MatchingDesign F q N d`, and `bikppDesign_of_matchingDesign`;
   - `card_disjoint_extensions`, `symBIKPPWeight`, `charZeroSymmetricMatchingDesign`, and the tight
     characteristic-`0` linear threshold `bikpp_charZero_count_q_linear_deg_lb` (`N / q < π.deg`).
2. **General-Field Left Kernel, Fourier Idempotents, & Weight-`W` `cosetROp` (`Section 2`):**
   - `fieldLeftKernelVec` & `expanderModQDual` / `expanderModQRHS` over `ZMod q` for every prime `q`;
   - `exists_qth_root_of_unity_field`, `rootPow`, and orthogonal idempotents `modQIdemp` over
     `AlgebraicClosure F` whenever `(q : F) ≠ 0`;
   - Weight-`W` group-algebra engines `pc_deg_lb_of_groupAlg_R_wt` and `bikppDesign_of_groupAlg_R_wt`.
3. **Deterministic `q`-Block Partitioning & BGIP Gadget Universe (`Section 3`):**
   - `qBlockChunks`, `partitionIntoQBlocks`, `bgipRowChargeCount`, `BGIPPt`, and `card_bgipPt_spec`.

## Prior Art & Attribution

- Paul Beame, Russell Impagliazzo, Jan Krajíček, Toniann Pitassi, and Pavel Pudlák (1996),
  *"Lower bounds on Hilbert's Nullstellensatz and propositional proofs"*,
  Proc. London Math. Soc. 73(1):1–26 (*STOC* 1994).
- Sam Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001),
  *"Linear gaps between degrees for the polynomial calculus modulo distinct primes"*,
  J. Comput. Syst. Sci. 62(2):267–289.
- Constructively complements `cslib-community/cslib-frontier`
  (`Logics/Propositional/Algebraic/Nullstellensatz/{Proof,Combination,Tseitin}.lean` and
  `Logics/Propositional/Algebraic/PolynomialCalculus/`), `open-goat/pequalnp-proofs`
  (`ProofComplexity/Helpers/*`), and the published modules `PNP.ExpanderCosetROperatorCore`,
  `PNP.AlekhnovichRazborovExpanderPC`, `PNP.ExpanderCNFProofComplexityAtlas`, and
  `PNP.ModularCountingPrinciplesCore`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BIKPPNullstellensatzDesignCore

open Classical in
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (cnfSize cnfSize_le PSimulates)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix)
open PNP.AC02FregeWRPBarrier (rowSupport)
open PNP.ABSRWGenerator
open PNP.BoundaryExpanderKCNFCore
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations (pcr_p_simulates_pc pcr_p_simulates_algNS)
open PNP.PCRMultilinearizationCore (cnfMaxLen)
open PNP.ExpanderCosetROperatorCore
open PNP.AlekhnovichRazborovExpanderPC
open PNP.ModularCountingPrinciplesCore

/-! ## Section 1: BIKPP Modular `q`-Designs (`BIKPPDesign`, `MatchingDesign`) & Char-`0` Threshold -/

/-- Algebraic **BIKPP degree-`d` `q`-design** for `countPolySystem R S` over a commutative ring `R`:
an `R`-linear functional `L : MvPolynomial (Fin S.numE) R →ₗ[R] R` sending `1 ↦ 1` and annihilating
every axiom multiple `P * f` (`deg P + deg f ≤ d`) and Boolean multiple `P * (X_e² - X_e)`
(`deg P + 2 ≤ d`). -/
structure BIKPPDesign (R : Type) [CommRing R] {q : Nat} (S : UniformCountSpec q) (d : Nat) where
  -- `R`-linear functional on polynomials over `Fin S.numE`.
  eval : MvPolynomial (Fin S.numE) R →ₗ[R] R
  -- Normalization `L(1) = 1`.
  eval_one : eval 1 = 1
  -- Annihilates all degree-`≤ d` multiples of counting axioms `f ∈ countPolySystem R S`.
  eval_axiom_mul : ∀ (P f : MvPolynomial (Fin S.numE) R),
    f ∈ countPolySystem R S → polyDeg P + polyDeg f ≤ d → eval (P * f) = 0
  -- Annihilates all degree-`≤ d` multiples of Boolean axioms `X_e² - X_e`.
  eval_bool_mul : ∀ (P : MvPolynomial (Fin S.numE) R) (e : Fin S.numE),
    polyDeg P + 2 ≤ d → eval (P * (MvPolynomial.X e ^ 2 - MvPolynomial.X e)) = 0

/-- **BIKPP Design Soundness (`ns_degree_gt_of_bikpp_design`):**
the existence of a degree-`d` `BIKPPDesign R S d` over any nontrivial commutative ring `R` forces
EVERY Nullstellensatz refutation `π : AlgNSRefutation R (countPolySystem R S)` to have `d < π.deg`. -/
theorem ns_degree_gt_of_bikpp_design {R : Type} [CommRing R] [Nontrivial R]
    {q d : Nat} {S : UniformCountSpec q} (D : BIKPPDesign R S d)
    (π : AlgNSRefutation R (countPolySystem R S)) :
    d < π.deg := by
  by_contra hle
  have hdeg : π.deg ≤ d := Nat.le_of_not_gt hle
  let sys := countPolySystem R S
  have hdeg_ax : ∀ j : Fin sys.length,
      let p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
      let f := sys[j.val]
      p = 0 ∨ f = 0 ∨ polyDeg p + polyDeg f ≤ d := by
    intro j
    have hj_le :
        (let p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
         if p = 0 ∨ sys[j.val] = 0 then 0
         else polyDeg p + polyDeg sys[j.val]) ≤ d := by
      have h1 : (Finset.univ : Finset (Fin sys.length)).sup (fun k =>
          let p := π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)
          if p = 0 ∨ sys[k.val] = 0 then 0
          else polyDeg p + polyDeg sys[k.val]) ≤ π.deg := le_max_left _ _
      exact le_trans (Finset.le_sup (f := fun k : Fin sys.length =>
          let p := π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)
          if p = 0 ∨ sys[k.val] = 0 then 0
          else polyDeg p + polyDeg sys[k.val]) (Finset.mem_univ j)) (le_trans h1 hdeg)
    dsimp only at hj_le ⊢
    by_cases hp : π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt) = 0
    · exact Or.inl hp
    · by_cases hf : sys[j.val] = 0
      · exact Or.inr (Or.inl hf)
      · have hne : ¬ (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt) = 0 ∨
            sys[j.val] = 0) := by tauto
        simp only [hne, ↓reduceIte] at hj_le
        exact Or.inr (Or.inr hj_le)
  have hdeg_bool : ∀ i : Fin S.numE,
      π.boolPolys i = 0 ∨ polyDeg (π.boolPolys i) + 2 ≤ d := by
    intro i
    have hi_le : (if π.boolPolys i = 0 then 0 else polyDeg (π.boolPolys i) + 2) ≤ d := by
      have h1 : (Finset.univ : Finset (Fin S.numE)).sup (fun k =>
          if π.boolPolys k = 0 then 0 else polyDeg (π.boolPolys k) + 2) ≤ π.deg := le_max_right _ _
      exact le_trans (Finset.le_sup (f := fun k : Fin S.numE =>
          if π.boolPolys k = 0 then 0 else polyDeg (π.boolPolys k) + 2) (Finset.mem_univ i))
        (le_trans h1 hdeg)
    by_cases h0 : π.boolPolys i = 0
    · exact Or.inl h0
    · simp only [h0, ↓reduceIte] at hi_le; exact Or.inr hi_le
  have h1 := congrArg D.eval π.sum_eq_one
  rw [D.eval_one, map_add, map_sum, map_sum] at h1
  have hsum1 : (∑ j : Fin sys.length,
      D.eval ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * sys[j.val])) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases hdeg_ax j with hp0 | hf0 | hbd
    · rw [hp0, zero_mul, map_zero]
    · rw [hf0, mul_zero, map_zero]
    · exact D.eval_axiom_mul _ _ (List.getElem_mem j.isLt) hbd
  have hsum2 : (∑ i : Fin S.numE,
      D.eval (π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases hdeg_bool i with h0 | hbd
    · rw [h0, zero_mul, map_zero]
    · exact D.eval_bool_mul _ i hbd
  change (∑ j : Fin sys.length,
      D.eval ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * sys[j.val])) +
      (∑ i : Fin S.numE, D.eval (π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i))) = 1 at h1
  rw [hsum1, hsum2, zero_add] at h1
  exact zero_ne_one h1

/-- A set `M` of hyperedges of `K_N^{(q)}` is a **partial `q`-matching** if distinct hyperedges in
`M` are vertex-disjoint. -/
def IsPartialQMatching (q N : Nat) (M : Finset (Fin (combLists q N).length)) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint (combEdgeSet q N e₁) (combEdgeSet q N e₂)

/-- Combinatorial **BIKPP partial-matching `q`-design** (`MatchingDesign F q N d`): assigns scalar
weights `weight M ∈ F` to partial `q`-matchings of `K_N^{(q)}` satisfying normalization `weight ∅ = 1`,
vanishing on non-matchings, and exact BIKPP extension telescoping at every uncovered vertex `v` for
all matchings of size `< d`. -/
structure MatchingDesign (F : Type) [Field F] (q N d : Nat) where
  -- Weight of each hyperedge subset `M`.
  weight : Finset (Fin (combLists q N).length) → F
  -- Normalization `weight ∅ = 1`.
  weight_empty : weight ∅ = 1
  -- Non-matchings carry zero weight.
  weight_nonmatching : ∀ M, ¬ IsPartialQMatching q N M → weight M = 0
  -- Exact BIKPP telescoping equation at every uncovered vertex `v` for `|M| < d`.
  weight_extend : ∀ M, IsPartialQMatching q N M → M.card < d → ∀ v : Fin N,
    (∀ e ∈ M, v ∉ combEdgeSet q N e) →
    (∑ e ∈ Finset.univ.filter (fun e => v ∈ combEdgeSet q N e ∧
      ∀ e' ∈ M, Disjoint (combEdgeSet q N e) (combEdgeSet q N e')), weight (insert e M)) = weight M

private theorem support_card_le_sum {n : Nat} (μ : Fin n →₀ Nat) :
    μ.support.card ≤ μ.sum (fun _ e => e) := by
  calc μ.support.card = ∑ _i ∈ μ.support, (1 : Nat) := by simp
    _ ≤ ∑ i ∈ μ.support, μ i :=
        Finset.sum_le_sum fun i hi => Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    _ = μ.sum (fun _ e => e) := rfl

private theorem support_add_single_eq {n : Nat} (μ : Fin n →₀ Nat) (e : Fin n) {k : Nat} (hk : 0 < k) :
    (μ + Finsupp.single e k).support = insert e μ.support := by
  ext i
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
  by_cases hie : e = i
  · subst hie; simp only [↓reduceIte, true_or, iff_true]; omega
  · have hne : i ≠ e := Ne.symm hie
    simp [hie, hne]

private noncomputable def matchingDesignEvalMap {F : Type} [Field F] {q N d : Nat}
    (D : MatchingDesign F q N d) :
    MvPolynomial (Fin (combLists q N).length) F →ₗ[F] F where
  toFun := fun P => ∑ μ ∈ P.support, P.coeff μ * D.weight μ.support
  map_add' := fun P Q => by
    let U := P.support ∪ Q.support
    have hsum : ∀ (R : MvPolynomial (Fin (combLists q N).length) F),
        R.support ⊆ U →
        (∑ μ ∈ R.support, R.coeff μ * D.weight μ.support) =
          ∑ μ ∈ U, R.coeff μ * D.weight μ.support := fun R hR => by
      refine Finset.sum_subset hR fun μ _ hnot => ?_
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    rw [hsum (P + Q) MvPolynomial.support_add, hsum P Finset.subset_union_left,
      hsum Q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hc : (P + Q).coeff μ = P.coeff μ + Q.coeff μ := map_add (MvPolynomial.lcoeff F μ) P Q
    rw [hc, add_mul]
  map_smul' := fun c P => by
    dsimp only [RingHom.id_apply]
    have hsum : (∑ μ ∈ (c • P).support, (c • P).coeff μ * D.weight μ.support) =
        ∑ μ ∈ P.support, (c • P).coeff μ * D.weight μ.support := by
      refine Finset.sum_subset MvPolynomial.support_smul fun μ _ hnot => ?_
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    rw [hsum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private theorem matchingDesignEvalMap_monomial {F : Type} [Field F] {q N d : Nat}
    (D : MatchingDesign F q N d) (μ : Fin (combLists q N).length →₀ Nat) (c : F) :
    matchingDesignEvalMap D (MvPolynomial.monomial μ c) = c * D.weight μ.support := by
  dsimp only [matchingDesignEvalMap, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.support_monomial]
    simp only [hc, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_monomial]

private theorem matchingDesignEvalMap_axiom_mul {F : Type} [Field F] {q N d : Nat}
    (hq : 1 ≤ q) (hqN : q ≤ N) (D : MatchingDesign F q N d)
    (P f : MvPolynomial (Fin (combLists q N).length) F)
    (hf : f ∈ countPolySystem F (completeCountSpec q N))
    (hdeg : polyDeg P + polyDeg f ≤ d) :
    matchingDesignEvalMap D (P * f) = 0 := by
  have hP_as : P * f = ∑ μ ∈ P.support, P.coeff μ • (MvPolynomial.monomial μ 1 * f) := by
    conv_lhs => rw [MvPolynomial.as_sum P, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, MvPolynomial.C_mul_monomial, mul_one]
  rw [hP_as, map_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  rw [map_smul, smul_eq_mul]
  suffices hcore : matchingDesignEvalMap D (MvPolynomial.monomial μ 1 * f) = 0 by
    rw [hcore, mul_zero]
  have hμ_deg : μ.sum (fun _ e => e) ≤ polyDeg P :=
    Finset.le_sup (f := fun s : Fin (combLists q N).length →₀ Nat => s.sum fun _ e => e) hμ
  dsimp only [countPolySystem] at hf
  rcases List.mem_append.mp hf with hv_mem | hov_mem
  · obtain ⟨v0, _, rfl⟩ := List.mem_map.mp hv_mem
    let v : Fin N := v0
    have hinc_ne : (completeInc q N v).toFinset ≠ ∅ := by
      intro hempty
      have hrem_card : ((Finset.univ : Finset (Fin N)).erase v).card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      have hsub_le : q - 1 ≤ ((Finset.univ : Finset (Fin N)).erase v).card := by omega
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hsub_le
      have hv_nT : v ∉ T := fun hvT => (Finset.mem_erase.mp (hT_sub hvT)).1 rfl
      have hcard_ins : (insert v T).card = q := by
        rw [Finset.card_insert_of_notMem hv_nT, hT_card]; omega
      obtain ⟨e₀, he₀_eq, _⟩ := existsUnique_combEdgeSet q N (insert v T) hcard_ins
      have hv_e₀ : v ∈ combEdgeSet q N e₀ := he₀_eq ▸ Finset.mem_insert_self v T
      have hmem : e₀ ∈ (completeInc q N v).toFinset :=
        List.mem_toFinset.mpr ((mem_completeInc_iff q N v e₀).mpr hv_e₀)
      rw [hempty] at hmem
      exact Finset.notMem_empty e₀ hmem
    have hvf_eq : (vertexCountPoly F (completeCountSpec q N) v0 :
        MvPolynomial (Fin (combLists q N).length) F) =
        (∑ e ∈ (completeInc q N v).toFinset, MvPolynomial.X e) - 1 := rfl
    have hdeg_f : polyDeg (vertexCountPoly F (completeCountSpec q N) v0) = 1 := by
      obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hinc_ne
      have hle1 := polyDeg_vertexCountPoly_le (R := F) (completeCountSpec q N) v0
      have hge1 : 1 ≤ polyDeg (vertexCountPoly F (completeCountSpec q N) v0) := by
        let g : MvPolynomial (Fin (combLists q N).length) F :=
          (∑ e ∈ (completeInc q N v).toFinset, MvPolynomial.X e) - 1
        have hcoeff : g.coeff (Finsupp.single e₀ 1) = 1 := by
          dsimp only [g]
          have hsub_c : ((∑ e ∈ (completeInc q N v).toFinset,
                (MvPolynomial.X e : MvPolynomial (Fin (combLists q N).length) F)) - 1).coeff
              (Finsupp.single e₀ 1) =
              (∑ e ∈ (completeInc q N v).toFinset,
                (MvPolynomial.X e : MvPolynomial (Fin (combLists q N).length) F)).coeff
                (Finsupp.single e₀ 1) -
              (1 : MvPolynomial (Fin (combLists q N).length) F).coeff (Finsupp.single e₀ 1) :=
            map_sub (MvPolynomial.lcoeff F (Finsupp.single e₀ 1)) _ _
          rw [hsub_c, MvPolynomial.coeff_sum]
          have h1 : (∑ e ∈ (completeInc q N v).toFinset,
              (MvPolynomial.X e : MvPolynomial (Fin (combLists q N).length) F).coeff
                (Finsupp.single e₀ 1)) = 1 := by
            rw [Finset.sum_eq_single e₀]
            · simp [MvPolynomial.coeff_X]
            · intro e _ hne
              rw [MvPolynomial.coeff_X]
              have hne_s : Finsupp.single e 1 ≠ Finsupp.single e₀ 1 := fun h =>
                hne ((Finsupp.single_left_inj (by decide : (1 : Nat) ≠ 0)).mp h)
              simp [hne_s]
            · intro hnot; exact absurd he₀ hnot
          have h0 : (1 : MvPolynomial (Fin (combLists q N).length) F).coeff (Finsupp.single e₀ 1) = 0 := by
            rw [MvPolynomial.coeff_one]
            have hne0 : (Finsupp.single e₀ 1 : Fin (combLists q N).length →₀ Nat) ≠ 0 := by
              intro h; have := congrArg (fun fn => fn e₀) h; simp at this
            simp [Ne.symm hne0]
          rw [h1, h0, sub_zero]
        have hmem_s : Finsupp.single e₀ 1 ∈ g.support :=
          MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
        have hsup : (Finsupp.single e₀ 1).sum (fun _ e => e) ≤ g.totalDegree :=
          Finset.le_sup (f := fun s : Fin (combLists q N).length →₀ Nat => s.sum fun _ e => e) hmem_s
        have hsum1 : (Finsupp.single e₀ 1).sum (fun _ e => e) = 1 := by simp
        rw [hsum1] at hsup
        exact hsup
      omega
    let oneP : MvPolynomial (Fin (combLists q N).length) F := 1
    let sumX : MvPolynomial (Fin (combLists q N).length) F :=
      ∑ e ∈ (completeInc q N v).toFinset, MvPolynomial.X e
    have hprod_eq : MvPolynomial.monomial μ 1 * (sumX - oneP) =
        (∑ e ∈ (completeInc q N v).toFinset, MvPolynomial.monomial (μ + Finsupp.single e 1) 1) +
          MvPolynomial.monomial μ (-1) := by
      dsimp only [sumX, oneP]
      rw [mul_sub, mul_one, Finset.mul_sum, sub_eq_add_neg]
      congr 1
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      · rw [← map_neg (MvPolynomial.monomial μ)]
    change matchingDesignEvalMap D (MvPolynomial.monomial μ 1 * (sumX - oneP)) = 0
    rw [hprod_eq, map_add, map_sum, matchingDesignEvalMap_monomial, neg_one_mul]
    have hsum_terms :
        (∑ e ∈ (completeInc q N v).toFinset,
          matchingDesignEvalMap D (MvPolynomial.monomial (μ + Finsupp.single e 1) 1)) =
        ∑ e ∈ (completeInc q N v).toFinset, D.weight (insert e μ.support) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [matchingDesignEvalMap_monomial, one_mul, support_add_single_eq μ e Nat.one_pos]
    rw [hsum_terms]
    by_cases hmatch : IsPartialQMatching q N μ.support
    · by_cases hcov : ∃ e₀ ∈ μ.support, v ∈ combEdgeSet q N e₀
      · obtain ⟨e₀, he₀_mem, hv_e₀⟩ := hcov
        have he₀_inc : e₀ ∈ (completeInc q N v).toFinset :=
          List.mem_toFinset.mpr ((mem_completeInc_iff q N v e₀).mpr hv_e₀)
        rw [Finset.sum_eq_single e₀]
        · rw [Finset.insert_eq_of_mem he₀_mem]; ring
        · intro e he hne
          apply D.weight_nonmatching
          intro hm
          have hdisj := hm e (Finset.mem_insert_self _ _) e₀ (Finset.mem_insert_of_mem he₀_mem) hne
          have hv_e : v ∈ combEdgeSet q N e := (mem_completeInc_iff q N v e).mp (List.mem_toFinset.mp he)
          exact Finset.disjoint_left.mp hdisj hv_e hv_e₀
        · intro hnot; exact absurd he₀_inc hnot
      · push Not at hcov
        have hcard_lt : μ.support.card < d := by
          have hle := support_card_le_sum μ
          have hd1 : polyDeg P + 1 ≤ d := by rw [← hdeg_f]; exact hdeg
          omega
        have hfilt_eq :
            (∑ e ∈ (completeInc q N v).toFinset, D.weight (insert e μ.support)) =
            ∑ e ∈ Finset.univ.filter (fun e => v ∈ combEdgeSet q N e ∧
              ∀ e' ∈ μ.support, Disjoint (combEdgeSet q N e) (combEdgeSet q N e')),
              D.weight (insert e μ.support) := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro e he
            exact List.mem_toFinset.mpr ((mem_completeInc_iff q N v e).mpr (Finset.mem_filter.mp he).2.1)
          · intro e he hnot
            have hv_e : v ∈ combEdgeSet q N e := (mem_completeInc_iff q N v e).mp (List.mem_toFinset.mp he)
            have hnot_disj : ¬ ∀ e' ∈ μ.support, Disjoint (combEdgeSet q N e) (combEdgeSet q N e') := by
              intro hall
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hv_e, hall⟩)
            push Not at hnot_disj
            obtain ⟨e', he', hnd⟩ := hnot_disj
            have hne : e ≠ e' := fun h => hcov e' he' (h ▸ hv_e)
            exact D.weight_nonmatching _ fun hm =>
              hnd (hm e (Finset.mem_insert_self _ _) e' (Finset.mem_insert_of_mem he') hne)
        rw [hfilt_eq, D.weight_extend μ.support hmatch hcard_lt v hcov]
        ring
    · have hsum0 : (∑ e ∈ (completeInc q N v).toFinset, D.weight (insert e μ.support)) = 0 := by
        refine Finset.sum_eq_zero fun e _ => D.weight_nonmatching _ fun hm => hmatch ?_
        intro e₁ he₁ e₂ he₂ hne
        exact hm e₁ (Finset.mem_insert_of_mem he₁) e₂ (Finset.mem_insert_of_mem he₂) hne
      rw [hsum0, D.weight_nonmatching μ.support hmatch, neg_zero, add_zero]
  · obtain ⟨v0, _, hfv⟩ := List.mem_flatMap.mp hov_mem
    let v : Fin N := v0
    dsimp only [overlapPairPolys, completeCountSpec] at hfv
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hfv
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hi
    by_cases hij : i.val < j.val
    · simp only [hij, ↓reduceIte, Option.some.injEq] at hj
      subst hj
      let e₁ := (completeInc q N v).get i
      let e₂ := (completeInc q N v).get j
      have hne : e₁ ≠ e₂ := by
        intro heq
        have hnd : (completeInc q N v).Nodup := (List.nodup_finRange _).filter _
        have := (List.Nodup.get_inj_iff hnd).mp heq
        omega
      have hv1 : v ∈ combEdgeSet q N e₁ := (mem_completeInc_iff q N v e₁).mp (List.get_mem _ i)
      have hv2 : v ∈ combEdgeSet q N e₂ := (mem_completeInc_iff q N v e₂).mp (List.get_mem _ j)
      have hprod : MvPolynomial.monomial μ (1 : F) * (MvPolynomial.X e₁ * MvPolynomial.X e₂) =
          MvPolynomial.monomial (μ + Finsupp.single e₁ 1 + Finsupp.single e₂ 1) 1 := by
        rw [← mul_assoc, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
          MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hprod, matchingDesignEvalMap_monomial, one_mul, support_add_single_eq _ e₂ Nat.one_pos,
        support_add_single_eq _ e₁ Nat.one_pos]
      exact D.weight_nonmatching _ fun hm =>
        Finset.disjoint_left.mp
          (hm e₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            e₂ (Finset.mem_insert_self _ _) hne) hv1 hv2
    · simp [hij] at hj

private theorem matchingDesignEvalMap_bool_mul {F : Type} [Field F] {q N d : Nat}
    (D : MatchingDesign F q N d)
    (P : MvPolynomial (Fin (combLists q N).length) F) (e : Fin (combLists q N).length) :
    matchingDesignEvalMap D (P * (MvPolynomial.X e ^ 2 - MvPolynomial.X e)) = 0 := by
  have hP_as : P * (MvPolynomial.X e ^ 2 - MvPolynomial.X e) =
      ∑ μ ∈ P.support, (MvPolynomial.monomial (μ + Finsupp.single e 2) (P.coeff μ) +
        MvPolynomial.monomial (μ + Finsupp.single e 1) (-P.coeff μ)) := by
    conv_lhs => rw [MvPolynomial.as_sum P, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [mul_sub, sub_eq_add_neg, sq, MvPolynomial.X, ← mul_assoc, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, mul_one, add_assoc, ← Finsupp.single_add,
      ← map_neg (MvPolynomial.monomial (μ + Finsupp.single e 1))]
  rw [hP_as, map_sum]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [map_add, matchingDesignEvalMap_monomial, matchingDesignEvalMap_monomial,
    support_add_single_eq μ e (by decide : 0 < 2), support_add_single_eq μ e Nat.one_pos]
  ring

/-- Every combinatorial `MatchingDesign F q N d` canonically induces an algebraic
`BIKPPDesign F (completeCountSpec q N) d` by evaluating each monomial `μ` at `D.weight μ.support`. -/
noncomputable def bikppDesign_of_matchingDesign {F : Type} [Field F] {q N d : Nat}
    (hq : 1 ≤ q) (hqN : q ≤ N) (D : MatchingDesign F q N d) :
    BIKPPDesign F (completeCountSpec q N) d where
  eval := matchingDesignEvalMap D
  eval_one := by
    have h1 : (1 : MvPolynomial (Fin (combLists q N).length) F) = MvPolynomial.monomial 0 1 := by
      simp
    change matchingDesignEvalMap D 1 = 1
    rw [h1, matchingDesignEvalMap_monomial, one_mul, Finsupp.support_zero]
    exact D.weight_empty
  eval_axiom_mul := fun P f hf hdeg => matchingDesignEvalMap_axiom_mul hq hqN D P f hf hdeg
  eval_bool_mul := fun P e _ => matchingDesignEvalMap_bool_mul D P e

/-! ### Exact Combinatorial Symmetric `q`-Design over Characteristic `0` -/

/-- Exact extension count: for any partial `q`-matching `M` of `K_N^{(q)}` (`1 ≤ q`) and any
uncovered vertex `v`, the number of `q`-hyperedges containing `v` and disjoint from `M` equals
`Nat.choose (N - q * M.card - 1) (q - 1)`. -/
theorem card_disjoint_extensions {q N : Nat} (hq : 1 ≤ q)
    (M : Finset (Fin (combLists q N).length)) (hM : IsPartialQMatching q N M)
    (v : Fin N) (hv : ∀ e ∈ M, v ∉ combEdgeSet q N e) :
    (Finset.univ.filter fun e : Fin (combLists q N).length =>
      v ∈ combEdgeSet q N e ∧ ∀ e' ∈ M, Disjoint (combEdgeSet q N e) (combEdgeSet q N e')).card =
    Nat.choose (N - q * M.card - 1) (q - 1) := by
  let covered : Finset (Fin N) := M.biUnion (combEdgeSet q N)
  have hcov_card : covered.card = q * M.card := by
    rw [Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne => hM e₁ he₁ e₂ he₂ hne)]
    simp [combEdgeSet_card, Nat.mul_comm]
  have hv_ncov : v ∉ covered := by
    intro hm
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hm
    exact hv e he hve
  let rem : Finset (Fin N) := (Finset.univ \ covered).erase v
  have hrem_card : rem.card = N - q * M.card - 1 := by
    have hv_in : v ∈ Finset.univ \ covered := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_ncov⟩
    rw [Finset.card_erase_of_mem hv_in, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, hcov_card]
  -- Bijection between disjoint extension edges `e` and `(q - 1)`-subsets `T ⊆ rem` via `e ↦ combEdgeSet q N e \ {v}`:
  let lhsSet := Finset.univ.filter fun e : Fin (combLists q N).length =>
    v ∈ combEdgeSet q N e ∧ ∀ e' ∈ M, Disjoint (combEdgeSet q N e) (combEdgeSet q N e')
  let rhsSet := Finset.powersetCard (q - 1) rem
  have hcard_eq : lhsSet.card = rhsSet.card := by
    refine Finset.card_bij (fun e _ => (combEdgeSet q N e).erase v) ?_ ?_ ?_
    · intro e he
      have ⟨hve, hdisj⟩ := (Finset.mem_filter.mp he).2
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro w hw
        obtain ⟨hw_ne, hw_e⟩ := Finset.mem_erase.mp hw
        refine Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwc => ?_⟩⟩
        obtain ⟨e', he', hwe'⟩ := Finset.mem_biUnion.mp hwc
        exact Finset.disjoint_left.mp (hdisj e' he') hw_e hwe'
      · rw [Finset.card_erase_of_mem hve, combEdgeSet_card]
    · intro e₁ he₁ e₂ he₂ heq
      have hv1 := (Finset.mem_filter.mp he₁).2.1
      have hv2 := (Finset.mem_filter.mp he₂).2.1
      have hset : combEdgeSet q N e₁ = combEdgeSet q N e₂ := by
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
      exact combEdgeSet_injective q N hset
    · intro T hT
      obtain ⟨hT_sub, hT_card⟩ := Finset.mem_powersetCard.mp hT
      have hv_nT : v ∉ T := fun h => (Finset.mem_erase.mp (hT_sub h)).1 rfl
      have hcard_ins : (insert v T).card = q := by
        rw [Finset.card_insert_of_notMem hv_nT, hT_card]; omega
      obtain ⟨e, he_eq, _⟩ := existsUnique_combEdgeSet q N (insert v T) hcard_ins
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_, ?_⟩, ?_⟩
      · rw [he_eq]; exact Finset.mem_insert_self v T
      · intro e' he'
        rw [he_eq, Finset.disjoint_left]
        intro w hw hwe'
        rcases Finset.mem_insert.mp hw with rfl | hwT
        · exact hv e' he' hwe'
        · have hw_rem := hT_sub hwT
          have hw_ncov := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hw_rem).2).2
          exact hw_ncov (Finset.mem_biUnion.mpr ⟨e', he', hwe'⟩)
      · rw [he_eq, Finset.erase_insert hv_nT]
  rw [hcard_eq, Finset.card_powersetCard, hrem_card]

/-- Recursive symmetric BIKPP weights `c_0 = 1`, `c_{k+1} = c_k / C(N - q·k - 1, q - 1)` over a field `F`. -/
noncomputable def symBIKPPWeight (F : Type) [Field F] (q N : Nat) : Nat → F
  | 0 => 1
  | k + 1 => symBIKPPWeight F q N k * ((Nat.choose (N - q * k - 1) (q - 1) : F))⁻¹

/-- Explicit symmetric `MatchingDesign F q N (N / q)` over any characteristic-`0` field `F` (`1 ≤ q`). -/
noncomputable def charZeroSymmetricMatchingDesign (F : Type) [Field F] [CharZero F]
    {q N : Nat} (hq : 1 ≤ q) :
    MatchingDesign F q N (N / q) where
  weight := fun M => if IsPartialQMatching q N M then symBIKPPWeight F q N M.card else 0
  weight_empty := by
    have hem : IsPartialQMatching q N ∅ := fun _ h => absurd h (Finset.notMem_empty _)
    simp [hem, symBIKPPWeight]
  weight_nonmatching := fun M hnm => by simp [hnm]
  weight_extend := fun M hM hlt v hv => by
    let S := Finset.univ.filter fun e : Fin (combLists q N).length =>
      v ∈ combEdgeSet q N e ∧ ∀ e' ∈ M, Disjoint (combEdgeSet q N e) (combEdgeSet q N e')
    have hterm : ∀ e ∈ S,
        (if IsPartialQMatching q N (insert e M) then symBIKPPWeight F q N (insert e M).card else 0) =
          symBIKPPWeight F q N (M.card + 1) := by
      intro e he
      have ⟨hve, hdisj⟩ := (Finset.mem_filter.mp he).2
      have he_nM : e ∉ M := fun h => hv e h hve
      have hM' : IsPartialQMatching q N (insert e M) := by
        intro e₁ he₁ e₂ he₂ hne
        rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2
        · exact absurd rfl hne
        · exact hdisj e₂ h2
        · exact (hdisj e₁ h1).symm
        · exact hM e₁ h1 e₂ h2 hne
      simp only [hM', ↓reduceIte, Finset.card_insert_of_notMem he_nM]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      card_disjoint_extensions hq M hM v hv, symBIKPPWeight]
    simp only [hM, ↓reduceIte]
    have hle : q - 1 ≤ N - q * M.card - 1 := by
      have h1 : q * (M.card + 1) ≤ N := by
        have hdiv : M.card + 1 ≤ N / q := hlt
        calc q * (M.card + 1) ≤ q * (N / q) := Nat.mul_le_mul_left q hdiv
          _ ≤ N := Nat.mul_div_le N q
      have h2 : q * (M.card + 1) = q * M.card + q := by ring
      omega
    have hpos : 0 < Nat.choose (N - q * M.card - 1) (q - 1) := Nat.choose_pos hle
    have hnz : (Nat.choose (N - q * M.card - 1) (q - 1) : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    rw [← mul_assoc, mul_comm (Nat.choose (N - q * M.card - 1) (q - 1) : F),
      mul_assoc, mul_inv_cancel₀ hnz, mul_one]

/-- **Tight Characteristic-`0` BIKPP Linear Degree Lower Bound (`bikpp_charZero_count_q_linear_deg_lb`):**
over any `[Field F] [CharZero F]` and any `1 ≤ q ≤ N`, EVERY Nullstellensatz refutation of
`countCompletePolySystem F q N` requires degree **`> N / q`**. -/
theorem bikpp_charZero_count_q_linear_deg_lb (F : Type) [Field F] [CharZero F]
    {q N : Nat} (hq : 1 ≤ q) (hqN : q ≤ N)
    (π : AlgNSRefutation F (countCompletePolySystem F q N)) :
    N / q < π.deg := by
  exact ns_degree_gt_of_bikpp_design
    (bikppDesign_of_matchingDesign hq hqN (charZeroSymmetricMatchingDesign F hq)) π

/-! ## Section 2: General-Field Left Kernel, Arbitrary-Prime Fourier Idempotents, & Weight-`W` `cosetROp` -/

/-- Computable Gaussian-elimination left-kernel extractor over any `[Field R]`:
given `n < m` and `M : Fin m → Fin n → R`, produces a nonzero vector `u : Fin m → R`
annihilating all `n` columns of `M`. -/
noncomputable def fieldLeftKernelVec {R : Type} [Field R] :
    ∀ {m n : Nat}, n < m → (Fin m → Fin n → R) → (Fin m → R)
  | m, 0, hlt, _ =>
      let i0 : Fin m := ⟨0, hlt⟩
      fun i => if i = i0 then 1 else 0
  | m + 1, n + 1, hlt, M =>
      match (List.finRange (m + 1)).find? (fun i => decide (M i 0 ≠ 0)) with
      | none =>
          fieldLeftKernelVec (Nat.lt_of_succ_lt hlt) (fun i j => M i j.succ)
      | some p =>
          let invP : R := (M p 0)⁻¹
          let M' : Fin m → Fin n → R := fun i' j' =>
            M (skipFinIdx p i') j'.succ - (M (skipFinIdx p i') 0 * invP) * M p j'.succ
          let u' : Fin m → R := fieldLeftKernelVec (Nat.lt_of_succ_lt_succ hlt) M'
          let up : R := - (((List.finRange m).map fun i' => u' i' * M (skipFinIdx p i') 0).sum) * invP
          fun i =>
            if h : i = p then up
            else u' (unskipFinIdx p i h)

/-- Correctness of `fieldLeftKernelVec`: whenever `n < m` over `[Field R]`, `fieldLeftKernelVec hlt M`
is nonzero and satisfies `∑ i, u i * M i j = 0` for every column `j : Fin n`. -/
theorem fieldLeftKernelVec_spec {R : Type} [Field R] :
    ∀ {m n : Nat} (hlt : n < m) (M : Fin m → Fin n → R),
      let u := fieldLeftKernelVec hlt M
      (∃ i₀ : Fin m, u i₀ ≠ 0) ∧
      (∀ j : Fin n, ((List.finRange m).map fun i => u i * M i j).sum = 0)
  | m, 0, hlt, _ => by
      refine ⟨⟨⟨0, hlt⟩, ?_⟩, fun j => Fin.elim0 j⟩
      dsimp only [fieldLeftKernelVec]; simp [one_ne_zero]
  | m + 1, n + 1, hlt, M => by
      dsimp only [fieldLeftKernelVec]
      cases hf : (List.finRange (m + 1)).find? (fun i => decide (M i 0 ≠ 0)) with
      | none =>
          dsimp only
          obtain ⟨hne, hker⟩ := fieldLeftKernelVec_spec (Nat.lt_of_succ_lt hlt)
            (fun i j => M i j.succ)
          refine ⟨hne, fun j => Fin.cases ?_ (fun j' => hker j') j⟩
          have hall0 : ∀ i : Fin (m + 1), M i 0 = 0 := fun i => by
            by_contra hnz
            have h1 := List.find?_eq_none.mp hf i (List.mem_finRange i)
            simp [hnz] at h1
          have hmap0 : ((List.finRange (m + 1)).map fun i =>
              fieldLeftKernelVec (Nat.lt_of_succ_lt hlt) (fun i j => M i j.succ) i * M i 0) =
              (List.finRange (m + 1)).map (fun _ => (0 : R)) :=
            List.map_congr_left fun i _ => by rw [hall0 i, mul_zero]
          rw [hmap0, List.sum_eq_zero]
          intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
      | some p =>
          dsimp only
          have hp_nz : M p 0 ≠ 0 :=
            of_decide_eq_true (List.find?_some (p := fun i : Fin (m + 1) => decide (M i 0 ≠ 0)) hf)
          let invP : R := (M p 0)⁻¹
          have hinv : invP * M p 0 = 1 := inv_mul_cancel₀ hp_nz
          let M' : Fin m → Fin n → R := fun i' j' =>
            M (skipFinIdx p i') j'.succ - (M (skipFinIdx p i') 0 * invP) * M p j'.succ
          obtain ⟨⟨i₀', hi₀'⟩, hker'⟩ := fieldLeftKernelVec_spec (Nat.lt_of_succ_lt_succ hlt) M'
          let u' := fieldLeftKernelVec (Nat.lt_of_succ_lt_succ hlt) M'
          let up : R := - (((List.finRange m).map fun i' => u' i' * M (skipFinIdx p i') 0).sum) * invP
          let u : Fin (m + 1) → R := fun i => if h : i = p then up else u' (unskipFinIdx p i h)
          refine ⟨⟨skipFinIdx p i₀', ?_⟩, fun j => ?_⟩
          · have hne := skipFinIdx_ne p i₀'
            simp only [hne, ↓reduceDIte, unskipFinIdx_skipFinIdx]
            exact hi₀'
          · rw [sum_finRange_split_pivot p]
            simp only [↓reduceDIte, skipFinIdx_ne, unskipFinIdx_skipFinIdx]
            change up * M p j + ((List.finRange m).map fun i' => u' i' * M (skipFinIdx p i') j).sum = 0
            refine Fin.cases ?_ (fun j' => ?_) j
            · dsimp only [up]
              rw [mul_assoc, hinv, mul_one, neg_add_cancel]
            · have hk := hker' j'
              dsimp only [M', u'] at hk
              have hsplit : ((List.finRange m).map fun i' =>
                  u' i' * (M (skipFinIdx p i') j'.succ - (M (skipFinIdx p i') 0 * invP) * M p j'.succ)).sum =
                  ((List.finRange m).map fun i' => u' i' * M (skipFinIdx p i') j'.succ).sum -
                  (((List.finRange m).map fun i' => u' i' * M (skipFinIdx p i') 0).sum * invP) * M p j'.succ := by
                have hlin : ∀ (xs : List (Fin m)),
                    (xs.map fun i' =>
                      u' i' * (M (skipFinIdx p i') j'.succ - (M (skipFinIdx p i') 0 * invP) * M p j'.succ)).sum =
                    (xs.map fun i' => u' i' * M (skipFinIdx p i') j'.succ).sum -
                    ((xs.map fun i' => u' i' * M (skipFinIdx p i') 0).sum * invP) * M p j'.succ := by
                  intro xs; induction xs with
                  | nil => simp
                  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring
                exact hlin (List.finRange m)
              rw [hsplit] at hk
              dsimp only [up]
              linear_combination hk

/-- Left-kernel dual vector `u : Fin (2 * n) → ZMod q` of `explicitExpanderMat n` for prime `q`. -/
noncomputable def expanderModQDual (q n : Nat) [Fact q.Prime] : Fin (2 * n) → ZMod q :=
  if hn : 0 < n then
    fieldLeftKernelVec (by omega : n < 2 * n) (fun i j => if explicitExpanderMat n i j then (1 : ZMod q) else 0)
  else fun i => False.elim (by have := i.isLt; omega)

/-- Right-hand side `b : Fin (2 * n) → ZMod q` calibrated so `zmodInner (expanderModQDual q n) b = r`. -/
noncomputable def expanderModQRHS (q n : Nat) [Fact q.Prime] (r : ZMod q) : Fin (2 * n) → ZMod q :=
  if hn : 0 < n then
    let u := expanderModQDual q n
    have hex : ∃ i₀ : Fin (2 * n), u i₀ ≠ 0 := by
      dsimp only [u, expanderModQDual]; simp only [hn, ↓reduceDIte]
      exact (fieldLeftKernelVec_spec (by omega : n < 2 * n)
        (fun i j => if explicitExpanderMat n i j then (1 : ZMod q) else 0)).1
    let i₀ := hex.choose
    fun i => if i = i₀ then r * (u i₀)⁻¹ else 0
  else fun i => False.elim (by have := i.isLt; omega)

/-- Dual certificate specification for `(expanderModQDual q n, expanderModQRHS q n r)`:
`Mᵀ · u = 0` and `zmodInner u b = r` in `ZMod q` for every `1 ≤ n`. -/
theorem expanderModQDual_spec (q n : Nat) [Fact q.Prime] (hn : 1 ≤ n) (r : ZMod q) :
    zmodMatT (explicitExpanderMat n) (expanderModQDual q n) = 0 ∧
    zmodInner (expanderModQDual q n) (expanderModQRHS q n r) = r := by
  have hn0 : 0 < n := hn
  have hspec := fieldLeftKernelVec_spec (by omega : n < 2 * n)
    (fun i j => if explicitExpanderMat n i j then (1 : ZMod q) else 0)
  have hu_eq : expanderModQDual q n =
      fieldLeftKernelVec (by omega : n < 2 * n)
        (fun i j => if explicitExpanderMat n i j then (1 : ZMod q) else 0) := by
    dsimp only [expanderModQDual]; simp only [hn0, ↓reduceDIte]
  constructor
  · funext j
    dsimp only [zmodMatT, Pi.zero_apply]
    have hk := hspec.2 j
    rw [← hu_eq] at hk
    have hsum_eq : (∑ i : Fin (2 * n), if explicitExpanderMat n i j then expanderModQDual q n i else 0) =
        ((List.finRange (2 * n)).map fun i =>
          expanderModQDual q n i * if explicitExpanderMat n i j then (1 : ZMod q) else 0).sum := by
      have h1 : ∀ (xs : List (Fin (2 * n))) (f : Fin (2 * n) → ZMod q),
          xs.Nodup → (xs.map f).sum = ∑ i ∈ xs.toFinset, f i := by
        intro xs f hnd; induction xs with
        | nil => simp
        | cons a as ih =>
            rw [List.nodup_cons] at hnd
            rw [List.map_cons, List.sum_cons, List.toFinset_cons,
              Finset.sum_insert (by simp [hnd.1]), ih hnd.2]
      rw [h1 _ _ (List.nodup_finRange _)]
      have huniv : (List.finRange (2 * n)).toFinset = Finset.univ := by ext i; simp [List.mem_finRange]
      rw [huniv]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases explicitExpanderMat n i j <;> simp
    rw [hsum_eq, hk]
  · dsimp only [zmodInner, expanderModQRHS]
    simp only [hn0, ↓reduceDIte]
    set hex : ∃ i₀ : Fin (2 * n), expanderModQDual q n i₀ ≠ 0 := by
      rw [hu_eq]; exact hspec.1
    let i₀ := hex.choose
    have hi₀_nz : expanderModQDual q n i₀ ≠ 0 := hex.choose_spec
    have hsum : ((List.finRange (2 * n)).map fun i =>
        expanderModQDual q n i * (if i = i₀ then r * (expanderModQDual q n i₀)⁻¹ else 0)).sum =
        expanderModQDual q n i₀ * (r * (expanderModQDual q n i₀)⁻¹) := by
      have h1 : ∀ (xs : List (Fin (2 * n))), xs.Nodup → i₀ ∈ xs →
          (xs.map fun i => expanderModQDual q n i *
            (if i = i₀ then r * (expanderModQDual q n i₀)⁻¹ else 0)).sum =
          expanderModQDual q n i₀ * (r * (expanderModQDual q n i₀)⁻¹) := by
        intro xs hnd hm
        induction xs with
        | nil => cases hm
        | cons a as ih =>
            rw [List.nodup_cons] at hnd
            rw [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hm with rfl | htl
            · simp only [↓reduceIte]
              have hz : (as.map fun i => expanderModQDual q n i *
                  (if i = i₀ then r * (expanderModQDual q n i₀)⁻¹ else 0)).sum = 0 := by
                rw [List.sum_eq_zero]
                intro y hy; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
                have hne : k ≠ i₀ := fun h => hnd.1 (h ▸ hk)
                simp [hne]
              rw [hz, add_zero]
            · have hne : a ≠ i₀ := fun h => hnd.1 (h ▸ htl)
              simp only [hne, ↓reduceIte, mul_zero, zero_add]
              exact ih hnd.2 htl
      exact h1 (List.finRange (2 * n)) (List.nodup_finRange _) (List.mem_finRange i₀)
    rw [hsum, mul_comm r, ← mul_assoc, mul_inv_cancel₀ hi₀_nz, one_mul]

/-- Primitive `q`-th root of unity in `AlgebraicClosure F` for any field `F` and prime `q` with
`(q : F) ≠ 0`. -/
theorem exists_qth_root_of_unity_field {F : Type} [Field F] {q : Nat}
    (hq : q.Prime) (hqF : (q : F) ≠ 0) :
    ∃ ω : AlgebraicClosure F, ω ^ q = 1 ∧ ω ≠ 1 := by
  let K := AlgebraicClosure F
  have hqK : (q : K) ≠ 0 := by
    intro h0
    have hmap : (algebraMap F K) (q : F) = 0 := by simpa using h0
    exact hqF ((RingHom.injective (algebraMap F K)) (by simpa using hmap))
  let g : Polynomial K := ∑ i ∈ Finset.range q, Polynomial.X ^ i
  have hq2 : 2 ≤ q := hq.two_le
  have hdeg_ne : g.degree ≠ 0 := by
    have hcoeff : g.coeff (q - 1) = 1 := by
      dsimp only [g]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (q - 1)]
      · simp
      · intro b _ hne_b; simp [Polynomial.coeff_X_pow, Ne.symm hne_b]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hge : q - 1 ≤ g.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
    intro h0
    have hnat : g.natDegree = 0 := by rw [Polynomial.natDegree, h0]; rfl
    omega
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root g hdeg_ne
  have hsum0 : ∑ i ∈ Finset.range q, ω ^ i = 0 := by
    have hev : Polynomial.eval ω g = 0 := hω
    dsimp only [g] at hev
    simpa [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X] using hev
  refine ⟨ω, ?_, ?_⟩
  · have hgeom : (∑ i ∈ Finset.range q, ω ^ i) * (ω - 1) = ω ^ q - 1 := geom_sum_mul ω q
    rw [hsum0, zero_mul] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  · intro h1
    subst h1
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum0
    exact hqK hsum0

/-- Character `ZMod q → K` defined by `t ↦ ω ^ t.val` for a `q`-th root of unity `ω`. -/
def rootPow {K : Type} [CommRing K] {q : Nat} (ω : K) (t : ZMod q) : K :=
  ω ^ t.val

/-- `rootPow ω 0 = 1`. -/
theorem rootPow_zero {K : Type} [CommRing K] {q : Nat} [NeZero q] (ω : K) :
    rootPow ω (0 : ZMod q) = 1 := by
  simp [rootPow]

/-- Multiplicativity `rootPow ω (x + y) = rootPow ω x * rootPow ω y` whenever `ω ^ q = 1`. -/
theorem rootPow_add {K : Type} [CommRing K] {q : Nat} [NeZero q] {ω : K} (hω : ω ^ q = 1)
    (x y : ZMod q) :
    rootPow ω (x + y) = rootPow ω x * rootPow ω y := by
  dsimp only [rootPow]
  rw [← pow_add, ZMod.val_add]
  have hdm := Nat.div_add_mod (x.val + y.val) q
  conv_rhs => rw [← hdm, pow_add, pow_mul, hω, one_pow, one_mul]

/-- Character orthogonality: for a primitive `q`-th root of unity `ω` (`q` prime, `ω^q = 1`, `ω ≠ 1`),
`∑ s : ZMod q, rootPow ω (s * d) = if d = 0 then (q : K) else 0`. -/
theorem sum_rootPow_mul {K : Type} [Field K] {q : Nat} [Fact q.Prime] {ω : K}
    (hω : ω ^ q = 1) (hω1 : ω ≠ 1) (d : ZMod q) :
    (∑ s : ZMod q, rootPow ω (s * d)) = if d = 0 then (q : K) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [rootPow_zero, ZMod.card q]
  · simp only [hd, ↓reduceIte]
    have hshift : rootPow ω d * (∑ s : ZMod q, rootPow ω (s * d)) =
        ∑ s : ZMod q, rootPow ω (s * d) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod q)) _ _ fun s => ?_
      change rootPow ω d * rootPow ω (s * d) = rootPow ω ((1 + s) * d)
      rw [← rootPow_add hω, add_mul, one_mul]
    have hne1 : rootPow ω d ≠ 1 := by
      intro heq
      -- Since `q` is prime and `d ≠ 0`, `d` has an inverse `d⁻¹` in `ZMod q`:
      have hpow : ∀ k : Nat, rootPow ω ((k : ZMod q) * d) = 1 := by
        intro k
        induction k with
        | zero => simp [rootPow_zero]
        | succ k ih =>
            rw [Nat.cast_succ, add_mul, one_mul, rootPow_add hω, ih, heq, one_mul]
      have hinv := hpow (d⁻¹).val
      rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hd] at hinv
      dsimp only [rootPow] at hinv
      have h1v : (1 : ZMod q).val = 1 := ZMod.val_one q
      rw [h1v, pow_one] at hinv
      exact hω1 hinv
    have hmul0 : (rootPow ω d - 1) * (∑ s : ZMod q, rootPow ω (s * d)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)

/-- Distinct powers of a primitive `q`-th root of unity are distinct (`q` prime). -/
theorem rootPow_ne_of_ne {K : Type} [Field K] {q : Nat} [Fact q.Prime] {ω : K}
    (hω : ω ^ q = 1) (hω1 : ω ≠ 1) {a b : ZMod q} (hne : a ≠ b) :
    rootPow ω a ≠ rootPow ω b := by
  intro heq
  have hdiff : a - b ≠ 0 := sub_ne_zero.mpr hne
  have h1 : rootPow ω (a - b) = 1 := by
    have hba : rootPow ω (a - b) * rootPow ω b = rootPow ω b := by
      rw [← rootPow_add hω, sub_add_cancel, heq]
    have hbnz : rootPow ω b ≠ 0 := by
      intro hb0
      have hq0 : rootPow ω (b * 0) = 1 := by simp [rootPow_zero]
      have hb_pow : (rootPow ω b) ^ q = 1 := by
        dsimp only [rootPow]; rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]
      rw [hb0, zero_pow (Fact.out : q.Prime).ne_zero] at hb_pow
      exact zero_ne_one hb_pow
    exact mul_right_cancel₀ hbnz (by rw [hba, one_mul])
  have hpow : ∀ k : Nat, rootPow ω ((k : ZMod q) * (a - b)) = 1 := by
    intro k
    induction k with
    | zero => simp [rootPow_zero]
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, rootPow_add hω, ih, h1, one_mul]
  have hinv := hpow ((a - b)⁻¹).val
  rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hdiff] at hinv
  dsimp only [rootPow] at hinv
  rw [ZMod.val_one q, pow_one] at hinv
  exact hω1 hinv

/-- Fourier idempotent `P(j, t) = q⁻¹ • ∑_{s : ZMod q} ω^{-s·t} • Z^{s • e_j}` in `ZModGroupAlg K q n`. -/
noncomputable def modQIdemp {K : Type} [Field K] {q n : Nat} [NeZero q]
    (ω : K) (j : Fin n) (t : ZMod q) : ZModGroupAlg K q n :=
  (q : K)⁻¹ • ∑ s : ZMod q, rootPow ω (-(s * t)) • ZModGroupAlg.basis (zmodUnitVec j s)

/-- `modQIdemp ω j t` has support weight at most `1`. -/
theorem modQIdemp_wt_le_one {K : Type} [Field K] {q n : Nat} [NeZero q]
    (ω : K) (j : Fin n) (t : ZMod q) :
    ZModGroupAlg.algSupportWtLe 1 (modQIdemp ω j t) := by
  dsimp only [modQIdemp]
  refine ZModGroupAlg.algSupportWtLe_smul _ ?_
  have hsum : ∀ S : Finset (ZMod q),
      ZModGroupAlg.algSupportWtLe 1
        (∑ s ∈ S, rootPow ω (-(s * t)) •
          (ZModGroupAlg.basis (zmodUnitVec j s) : ZModGroupAlg K q n)) := by
    intro S
    induction S using Finset.induction with
    | empty => rw [Finset.sum_empty]; exact ZModGroupAlg.algSupportWtLe_zero 1
    | @insert s S' hs ih =>
        rw [Finset.sum_insert hs]
        exact ZModGroupAlg.algSupportWtLe_add
          (ZModGroupAlg.algSupportWtLe_smul _
            (ZModGroupAlg.algSupportWtLe_basis (zmodWt_unitVec_le j s))) ih
  exact hsum Finset.univ

/-- Basis eigen-equation: `Z^{u • e_j} * modQIdemp ω j t = ω^{u·t} • modQIdemp ω j t`. -/
theorem basis_unitVec_mul_modQIdemp {K : Type} [Field K] {q n : Nat} [NeZero q]
    {ω : K} (hω : ω ^ q = 1) (j : Fin n) (u t : ZMod q) :
    ZModGroupAlg.basis (zmodUnitVec j u) * modQIdemp ω j t =
      rootPow ω (u * t) • modQIdemp ω j t := by
  dsimp only [modQIdemp]
  rw [ZModGroupAlg.mul_smul_comm_alg, smul_comm]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft u) _ _ fun s => ?_
  change ZModGroupAlg.basis (zmodUnitVec j u) *
      (rootPow ω (-(s * t)) • ZModGroupAlg.basis (zmodUnitVec j s)) =
    rootPow ω (u * t) •
      (rootPow ω (-((u + s) * t)) • ZModGroupAlg.basis (zmodUnitVec j (u + s)))
  rw [ZModGroupAlg.mul_smul_comm_alg, ZModGroupAlg.basis_mul_basis, smul_smul, ← rootPow_add hω]
  have hvec : zmodUnitVec j u + zmodUnitVec j s = zmodUnitVec j (u + s) := by
    funext k; dsimp only [zmodUnitVec, Pi.add_apply]; split_ifs <;> simp
  rw [hvec]
  congr 2
  ring

/-- Partition of unity: `∑_{t : ZMod q} modQIdemp ω j t = 1` whenever `(q : K) ≠ 0`. -/
theorem modQIdemp_sum_eq_one {K : Type} [Field K] {q n : Nat} [Fact q.Prime]
    {ω : K} (hω : ω ^ q = 1) (hω1 : ω ≠ 1) (hqK : (q : K) ≠ 0) (j : Fin n) :
    (∑ t : ZMod q, modQIdemp ω j t) = 1 := by
  dsimp only [modQIdemp]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ s : ZMod q,
      (∑ t : ZMod q, rootPow ω (-(s * t)) •
        (ZModGroupAlg.basis (zmodUnitVec j s) : ZModGroupAlg K q n)) =
      (if s = 0 then (q : K) else 0) • ZModGroupAlg.basis (zmodUnitVec j s) := by
    intro s
    rw [← Finset.sum_smul]
    congr 1
    have heq : (∑ t : ZMod q, rootPow ω (-(s * t))) = ∑ t : ZMod q, rootPow ω (t * (-s)) :=
      Finset.sum_congr rfl fun t _ => by congr 1; ring
    rw [heq, sum_rootPow_mul hω hω1 (-s)]
    by_cases hs : s = 0 <;> simp [hs]
  simp_rw [hinner]
  have hsingle : (∑ s : ZMod q, (if s = 0 then (q : K) else 0) •
      (ZModGroupAlg.basis (zmodUnitVec j s) : ZModGroupAlg K q n)) =
      (q : K) • ZModGroupAlg.basis (zmodUnitVec j 0) := by
    rw [Finset.sum_eq_single (0 : ZMod q)]
    · simp
    · intro s _ hs; simp [hs]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsingle, smul_smul, inv_mul_cancel₀ hqK, one_smul]
  have hz : zmodUnitVec j (0 : ZMod q) = 0 := by funext k; dsimp [zmodUnitVec]; split_ifs <;> rfl
  rw [hz, ZModGroupAlg.basis_zero]

/-- Orthogonality & idempotence: `modQIdemp ω j t₁ * modQIdemp ω j t₂ = if t₁ = t₂ then P(j, t₁) else 0`. -/
theorem modQIdemp_mul {K : Type} [Field K] {q n : Nat} [Fact q.Prime]
    {ω : K} (hω : ω ^ q = 1) (hω1 : ω ≠ 1) (hqK : (q : K) ≠ 0) (j : Fin n) (t₁ t₂ : ZMod q) :
    modQIdemp ω j t₁ * modQIdemp ω j t₂ = if t₁ = t₂ then modQIdemp ω j t₁ else 0 := by
  conv_lhs => arg 1; dsimp only [modQIdemp]
  rw [ZModGroupAlg.smul_mul_assoc_alg, Finset.sum_mul]
  have hterm : ∀ s : ZMod q,
      (rootPow ω (-(s * t₁)) • ZModGroupAlg.basis (zmodUnitVec j s)) * modQIdemp ω j t₂ =
        rootPow ω (s * (t₂ - t₁)) • modQIdemp ω j t₂ := by
    intro s
    rw [ZModGroupAlg.smul_mul_assoc_alg, basis_unitVec_mul_modQIdemp hω j s t₂, smul_smul,
      ← rootPow_add hω]
    congr 2; ring
  simp_rw [hterm, ← Finset.sum_smul, sum_rootPow_mul hω hω1 (t₂ - t₁), smul_smul]
  by_cases heq : t₁ = t₂
  · subst heq; simp [inv_mul_cancel₀ hqK]
  · have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    simp [heq, hne]

/-- Product of `1 - P(j, a)` over `a ∈ S` equals `∑_{t ∉ S} P(j, t)`. -/
theorem prod_one_sub_modQIdemp {K : Type} [Field K] {q n : Nat} [Fact q.Prime]
    {ω : K} (hω : ω ^ q = 1) (hω1 : ω ≠ 1) (hqK : (q : K) ≠ 0) (j : Fin n) (S : Finset (ZMod q)) :
    (∏ a ∈ S, (1 - modQIdemp ω j a)) = ∑ t ∈ Finset.univ \ S, modQIdemp ω j t := by
  induction S using Finset.induction with
  | empty =>
      rw [Finset.prod_empty, Finset.sdiff_empty, modQIdemp_sum_eq_one hω hω1 hqK j]
  | @insert a S' ha ih =>
      rw [Finset.prod_insert ha, ih, sub_mul, one_mul, Finset.mul_sum]
      have hmul : (∑ t ∈ Finset.univ \ S', modQIdemp ω j a * modQIdemp ω j t) = modQIdemp ω j a := by
        rw [Finset.sum_eq_single a]
        · rw [modQIdemp_mul hω hω1 hqK]; simp only [↓reduceIte]
        · intro t _ hta; rw [modQIdemp_mul hω hω1 hqK]; simp only [Ne.symm hta, ↓reduceIte]
        · intro hnot; exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩) hnot
      rw [hmul]
      have hsplit : Finset.univ \ S' = insert a (Finset.univ \ insert a S') := by
        ext t; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hta : t = a <;> simp [hta, ha]
      have ha_n : a ∉ Finset.univ \ insert a S' := by simp
      rw [hsplit, Finset.sum_insert ha_n]
      abel

/-- **Bounded-Weight `cosetROp` Multiplication Closure (`cosetROp_mul_wt_zero`):**
if `algSupportWtLe D g`, `algSupportWtLe W a`, `D + W < K`, `3 * K ≤ r`, and `cosetROp g = 0`,
then `cosetROp (a * g) = 0`. -/
theorem cosetROp_mul_wt_zero {K_alg : Type} [CommRing K_alg] {q m n r K D W : Nat} [NeZero q]
    (M : F2Matrix m n) (hexp : IsBoundaryExpander M r 2)
    (b : Fin m → ZMod q) {ζPow : ZMod q → K_alg}
    (hζ_add : ∀ x y : ZMod q, ζPow (x + y) = ζPow x * ζPow y)
    (hK1 : 1 ≤ K) (h3K : 3 * K ≤ r) (hDW : D + W < K)
    {a g : ZModGroupAlg K_alg q n}
    (ha : ZModGroupAlg.algSupportWtLe W a) (hg : ZModGroupAlg.algSupportWtLe D g)
    (hRg : cosetROp M b ζPow K g = 0) :
    cosetROp M b ζPow K (a * g) = 0 := by
  -- First prove for any single basis element `Z^u` with `zmodWt u ≤ W` by strong induction on `W`:
  have hbasis : ∀ (W' : Nat) (u : Fin n → ZMod q) (D' : Nat) (g' : ZModGroupAlg K_alg q n),
      zmodWt u ≤ W' → D' + W' < K →
      ZModGroupAlg.algSupportWtLe D' g' → cosetROp M b ζPow K g' = 0 →
      cosetROp M b ζPow K (ZModGroupAlg.basis u * g') = 0 := by
    intro W'
    induction W' with
    | zero =>
        intro u D' g' hu _ _ hRg'
        have hu0 : u = 0 := zmodWt_eq_zero_iff.mp (Nat.le_zero.mp hu)
        rw [hu0, ZModGroupAlg.basis_zero, one_mul, hRg']
    | succ W' ih =>
        intro u D' g' hu hDW' hg' hRg'
        by_cases h0 : zmodWt u = 0
        · have hu0 : u = 0 := zmodWt_eq_zero_iff.mp h0
          rw [hu0, ZModGroupAlg.basis_zero, one_mul, hRg']
        · have hne : (Finset.univ.filter fun j : Fin n => u j ≠ 0).Nonempty :=
            Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
          obtain ⟨j₀, hj₀⟩ := hne
          have huj₀ : u j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2
          let u' : Fin n → ZMod q := fun j => if j = j₀ then 0 else u j
          have hu_split : u = zmodUnitVec j₀ (u j₀) + u' := by
            funext j; dsimp only [zmodUnitVec, u', Pi.add_apply]
            by_cases h : j = j₀ <;> simp [h]
          have hu'_wt : zmodWt u' ≤ W' := by
            have hfilt : (Finset.univ.filter fun j : Fin n => u' j ≠ 0) =
                (Finset.univ.filter fun j : Fin n => u j ≠ 0).erase j₀ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, u']
              by_cases h : j = j₀ <;> simp [h]
            have hcard : zmodWt u' = zmodWt u - 1 := by
              dsimp only [zmodWt]; rw [hfilt, Finset.card_erase_of_mem hj₀]
            omega
          rw [hu_split, ← ZModGroupAlg.basis_mul_basis, mul_assoc]
          have hg1_wt : ZModGroupAlg.algSupportWtLe (D' + 1) (ZModGroupAlg.basis (zmodUnitVec j₀ (u j₀)) * g') := by
            rw [Nat.add_comm]
            exact ZModGroupAlg.algSupportWtLe_mul
              (ZModGroupAlg.algSupportWtLe_basis (zmodWt_unitVec_le j₀ (u j₀))) hg'
          have hg1_R0 : cosetROp M b ζPow K (ZModGroupAlg.basis (zmodUnitVec j₀ (u j₀)) * g') = 0 := by
            rw [← cosetROp_mul_gen M hexp b hζ_add hK1 h3K (by omega : D' + 1 < K) j₀ (u j₀) hg',
              hRg', mul_zero, cosetROp_zero]
          have hcomm : ZModGroupAlg.basis (zmodUnitVec j₀ (u j₀)) * (ZModGroupAlg.basis u' * g') =
              ZModGroupAlg.basis u' * (ZModGroupAlg.basis (zmodUnitVec j₀ (u j₀)) * g') := by ring
          rw [hcomm]
          exact ih u' (D' + 1) _ hu'_wt (by omega) hg1_wt hg1_R0
  -- Expand `a = ∑ u, a.coeff u • basis u`:
  conv_lhs => rw [ZModGroupAlg.as_sum_basis a, Finset.sum_mul]
  have hlin_sum : ∀ (S : Finset (Fin n → ZMod q)) (f : (Fin n → ZMod q) → ZModGroupAlg K_alg q n),
      cosetROp M b ζPow K (∑ u ∈ S, f u) = ∑ u ∈ S, cosetROp M b ζPow K (f u) := by
    intro S f; induction S using Finset.induction with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, cosetROp_zero]
    | @insert x T hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, cosetROp_add, ih]
  rw [hlin_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hau : a.coeff u = 0
  · simp [hau, cosetROp_zero]
  · rw [ZModGroupAlg.smul_mul_assoc_alg, cosetROp_smul,
      hbasis W u D g (ha u hau) hDW hg hRg, smul_zero]

/-- Support-weight bound for `eval₂Hom` when each generator has `algSupportWtLe W`. -/
theorem algSupportWtLe_eval₂_wt {K_alg F : Type} [CommRing K_alg] [CommRing F]
    {q n N W : Nat} [NeZero q] (embF : F →+* K_alg)
    (gen : Fin N → ZModGroupAlg K_alg q n) (hgen : ∀ i : Fin N, ZModGroupAlg.algSupportWtLe W (gen i))
    (p : MvPolynomial (Fin N) F) {D : Nat} (hp : polyDeg p ≤ D) :
    ZModGroupAlg.algSupportWtLe (W * D)
      (MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar K_alg q n).comp embF) gen p) := by
  let Φ := MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar K_alg q n).comp embF) gen
  have hsum : Φ p = ∑ μ ∈ p.support, Φ (MvPolynomial.monomial μ (p.coeff μ)) := by
    conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  rw [hsum]
  have hfin_sum : ∀ (s : Finset (Fin N →₀ Nat)),
      (∀ μ ∈ s, μ.sum (fun _ e => e) ≤ D) →
      ZModGroupAlg.algSupportWtLe (W * D) (∑ μ ∈ s, Φ (MvPolynomial.monomial μ (p.coeff μ))) := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; rw [Finset.sum_empty]; exact ZModGroupAlg.algSupportWtLe_zero _
    | @insert μ t hμ ih =>
        intro hbd
        rw [Finset.sum_insert hμ]
        refine ZModGroupAlg.algSupportWtLe_add ?_ (ih fun ν hν => hbd ν (Finset.mem_insert_of_mem hν))
        have hμD : μ.sum (fun _ e => e) ≤ D := hbd μ (Finset.mem_insert_self μ t)
        dsimp only [Φ]
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
          ZModGroupAlg.ofScalar_mul_eq_smul, Finsupp.prod, map_prod]
        refine ZModGroupAlg.algSupportWtLe_smul (embF (p.coeff μ))
          (ZModGroupAlg.algSupportWtLe_mono (Nat.mul_le_mul_left W hμD) ?_)
        change ZModGroupAlg.algSupportWtLe (W * ∑ i ∈ μ.support, μ i)
          (∏ i ∈ μ.support, MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar K_alg q n).comp embF) gen
            (MvPolynomial.X i ^ μ i))
        have hprod : ∀ (u : Finset (Fin N)),
            ZModGroupAlg.algSupportWtLe (W * ∑ i ∈ u, μ i) (∏ i ∈ u, (gen i) ^ μ i) := by
          intro u
          induction u using Finset.induction with
          | empty => rw [Finset.sum_empty, Nat.mul_zero, Finset.prod_empty]; exact ZModGroupAlg.algSupportWtLe_one 0
          | @insert i u' hi ihu =>
              rw [Finset.sum_insert hi, Finset.prod_insert hi, Nat.mul_add]
              have hi_wt : ZModGroupAlg.algSupportWtLe (W * μ i) (gen i ^ μ i) := by
                rw [Nat.mul_comm]; exact ZModGroupAlg.algSupportWtLe_pow (hgen i) (μ i)
              exact ZModGroupAlg.algSupportWtLe_mul hi_wt ihu
        simpa only [map_pow, MvPolynomial.eval₂Hom_X'] using hprod μ.support
  exact hfin_sum p.support fun μ hμ =>
    Nat.le_trans (Finset.le_sup (f := fun s : Fin N →₀ Nat => s.sum fun _ e => e) hμ) hp

/-- **Bounded-Weight Group-Algebra `PC` Degree Lower-Bound Engine (`pc_deg_lb_of_groupAlg_R_wt`):**
generalizes `pc_deg_lb_of_groupAlg_R` to generators `gen v` of support weight `≤ W` (`W ≥ 1`):
whenever `W * D_Z + W < K`, `3 * K ≤ r`, each `gen v` is idempotent with `algSupportWtLe W`,
and `cosetROp` annihilates every axiom evaluation, EVERY `π : PCProof F axioms` has `D_Z < π.deg`. -/
theorem pc_deg_lb_of_groupAlg_R_wt {F K_alg : Type} [CommRing F] [CommRing K_alg] [Nontrivial K_alg]
    {q m n N r K W D_Z : Nat} [NeZero q]
    (M : F2Matrix m n) (hexp : IsBoundaryExpander M r 2)
    (b : Fin m → ZMod q) {ζPow : ZMod q → K_alg}
    (hζ0 : ζPow 0 = 1) (hζ_add : ∀ x y : ZMod q, ζPow (x + y) = ζPow x * ζPow y)
    (hK1 : 1 ≤ K) (h3K : 3 * K ≤ r) (hDW : W * D_Z + W < K)
    (embF : F →+* K_alg)
    (gen : Fin N → ZModGroupAlg K_alg q n)
    (hgen_wt : ∀ v : Fin N, ZModGroupAlg.algSupportWtLe W (gen v))
    (hgen_idemp : ∀ v : Fin N, gen v ^ 2 = gen v)
    {axioms : List (MvPolynomial (Fin N) F)}
    (hax_zero : ∀ ax ∈ axioms,
      cosetROp M b ζPow K
        (MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar K_alg q n).comp embF) gen ax) = 0)
    (π : PCProof F axioms) :
    D_Z < π.deg := by
  by_contra hle_not
  have hdeg_le : π.deg ≤ D_Z := Nat.le_of_not_gt hle_not
  let Φ := MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar K_alg q n).comp embF) gen
  have hall_lines_deg : ∀ p ∈ pcLines axioms π.steps, polyDeg p ≤ D_Z := by
    intro p hp
    have hm : polyDeg p ∈ (pcLines axioms π.steps).map polyDeg := List.mem_map.mpr ⟨p, hp, rfl⟩
    have hle_fold : ∀ (xs : List Nat) (a : Nat), polyDeg p ∈ xs → polyDeg p ≤ xs.foldl max a := by
      intro xs; induction xs with
      | nil => intro _ h; cases h
      | cons x rest ih =>
          intro a hx
          rcases List.mem_cons.mp hx with rfl | htl
          · have hge : ∀ (ys : List Nat) (b : Nat), b ≤ ys.foldl max b := by
              intro ys; induction ys with
              | nil => intro b; exact le_refl b
              | cons y ys' ihy => intro b; exact le_trans (le_max_left b y) (ihy (max b y))
            exact le_trans (le_max_right a (polyDeg p)) (hge rest _)
          · exact ih (max a x) htl
    exact Nat.le_trans (hle_fold _ 0 hm) hdeg_le
  have hall_zero : ∀ (ss : List (PCStep F N)) (acc : List (MvPolynomial (Fin N) F)),
      (∀ p ∈ acc, polyDeg p ≤ D_Z ∧ cosetROp M b ζPow K (Φ p) = 0) →
      (∀ p ∈ pcLinesAux axioms acc ss, polyDeg p ≤ D_Z) →
      ∀ p ∈ pcLinesAux axioms acc ss, cosetROp M b ζPow K (Φ p) = 0 := by
    intro ss; induction ss with
    | nil => intro acc hacc _ p hp; exact (hacc p hp).2
    | cons s rest ih =>
        intro acc hacc hall_d p hp
        let p_new := pcEvalStep axioms acc s
        have hp_mem : p_new ∈ pcLinesAux axioms acc (s :: rest) := by
          have hpref : ∀ (rs : List (PCStep F N)) (a' : List (MvPolynomial (Fin N) F)) (q : MvPolynomial (Fin N) F),
              q ∈ a' → q ∈ pcLinesAux axioms a' rs := by
            intro rs; induction rs with
            | nil => intro _ _ h; exact h
            | cons _ _ ihr => intro a' q hq; exact ihr _ q (List.mem_append_left _ hq)
          exact hpref rest (acc ++ [p_new]) p_new (by simp)
        have hp_deg : polyDeg p_new ≤ D_Z := hall_d p_new hp_mem
        have hp_R0 : cosetROp M b ζPow K (Φ p_new) = 0 := by
          cases s with
          | axiomStep j =>
              dsimp only [p_new, pcEvalStep]
              by_cases hj : j < axioms.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                exact hax_zero axioms[j] (List.getElem_mem hj)
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                  Option.getD_none, map_zero]
                exact cosetROp_zero M b ζPow K
          | boolStep v =>
              dsimp only [p_new, pcEvalStep]
              have hΦ0 : Φ (MvPolynomial.X v ^ 2 - MvPolynomial.X v) = 0 := by
                dsimp only [Φ]; rw [map_sub, map_pow, MvPolynomial.eval₂Hom_X', hgen_idemp v, sub_self]
              rw [hΦ0]; exact cosetROp_zero M b ζPow K
          | lincomb a₁ i₁ a₂ i₂ =>
              dsimp only [p_new, pcEvalStep]
              have hsmul : ∀ (a : F) (idx : Nat), cosetROp M b ζPow K (Φ (a • acc.getD idx 0)) = 0 := by
                intro a idx
                rw [MvPolynomial.smul_eq_C_mul, map_mul, show Φ (MvPolynomial.C a) =
                  ZModGroupAlg.ofScalar K_alg q n (embF a) by simp [Φ],
                  ZModGroupAlg.ofScalar_mul_eq_smul, cosetROp_smul]
                by_cases hlt : idx < acc.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
                    (hacc acc[idx] (List.getElem_mem hlt)).2, smul_zero]
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
                    Option.getD_none, map_zero, cosetROp_zero, smul_zero]
              rw [map_add, cosetROp_add, hsmul a₁ i₁, hsmul a₂ i₂, add_zero]
          | mulVar idx v =>
              dsimp only [p_new, pcEvalStep]
              by_cases hlt : idx < acc.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
                obtain ⟨hd_idx, hR_idx⟩ := hacc acc[idx] (List.getElem_mem hlt)
                have hwt_idx : ZModGroupAlg.algSupportWtLe (W * D_Z) (Φ acc[idx]) :=
                  algSupportWtLe_eval₂_wt embF gen hgen_wt acc[idx] hd_idx
                dsimp only [Φ] at hwt_idx hR_idx ⊢
                rw [map_mul, MvPolynomial.eval₂Hom_X']
                exact cosetROp_mul_wt_zero M hexp b hζ_add hK1 h3K hDW (hgen_wt v) hwt_idx hR_idx
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
                  Option.getD_none, mul_zero, map_zero]
                exact cosetROp_zero M b ζPow K
        refine ih (acc ++ [p_new]) (fun q hq => ?_) hall_d p hp
        rcases List.mem_append.mp hq with hq0 | hq1
        · exact hacc q hq0
        · rw [List.mem_singleton.mp hq1]; exact ⟨hp_deg, hp_R0⟩
  have h1_mem : (1 : MvPolynomial (Fin N) F) ∈ pcLines axioms π.steps :=
    List.mem_of_getLast? π.last_one
  have hR1_zero : cosetROp M b ζPow K (Φ 1) = 0 :=
    hall_zero π.steps [] (fun _ h => nomatch h) hall_lines_deg 1 h1_mem
  rw [map_one Φ, cosetROp_one M hexp b hζ0 hK1 (by omega)] at hR1_zero
  have h1_ne_0 : (1 : ZModGroupAlg K_alg q n) ≠ 0 := fun heq => by
    have hc := congrArg (fun x => x.coeff 0) heq; simp at hc
  exact h1_ne_0 hR1_zero

/-- **Constructing a `BIKPPDesign F S D_Z` Directly from `cosetROp` (`bikppDesign_of_groupAlg_R_wt`):**
retracting `AlgebraicClosure F` linearly onto `F` (`tr 1 = 1` via `LinearMap.exists_leftInverse_of_injective`)
turns any weight-`W` group-algebra `cosetROp` model of `countPolySystem F S` into an explicit
`BIKPPDesign F S D_Z` over `F` itself! -/
noncomputable def bikppDesign_of_groupAlg_R_wt {F : Type} [Field F]
    {q m n r K W D_Z : Nat} [NeZero q] (S : UniformCountSpec q)
    (M : F2Matrix m n) (hexp : IsBoundaryExpander M r 2)
    (b : Fin m → ZMod q) {ζPow : ZMod q → AlgebraicClosure F}
    (hζ0 : ζPow 0 = 1) (hζ_add : ∀ x y : ZMod q, ζPow (x + y) = ζPow x * ζPow y)
    (hK1 : 1 ≤ K) (h3K : 3 * K ≤ r) (hDW : W * D_Z + W < K)
    (gen : Fin S.numE → ZModGroupAlg (AlgebraicClosure F) q n)
    (hgen_wt : ∀ v : Fin S.numE, ZModGroupAlg.algSupportWtLe W (gen v))
    (hgen_idemp : ∀ v : Fin S.numE, gen v ^ 2 = gen v)
    (hax_zero : ∀ ax ∈ countPolySystem F S,
      cosetROp M b ζPow K
        (MvPolynomial.eval₂Hom
          ((ZModGroupAlg.ofScalar (AlgebraicClosure F) q n).comp (algebraMap F (AlgebraicClosure F)))
          gen ax) = 0)
    (hax_wt : ∀ ax ∈ countPolySystem F S,
      ZModGroupAlg.algSupportWtLe (W * polyDeg ax)
        (MvPolynomial.eval₂Hom
          ((ZModGroupAlg.ofScalar (AlgebraicClosure F) q n).comp (algebraMap F (AlgebraicClosure F)))
          gen ax)) :
    BIKPPDesign F S D_Z := by
  let K_alg := AlgebraicClosure F
  have hinj : LinearMap.ker (Algebra.linearMap F K_alg) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap F K_alg))
  let tr : K_alg →ₗ[F] F := (LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F K_alg) hinj).choose
  have htr_id : tr.comp (Algebra.linearMap F K_alg) = LinearMap.id :=
    (LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F K_alg) hinj).choose_spec
  have htr1 : tr 1 = 1 := by
    have := LinearMap.congr_fun htr_id 1
    simpa [Algebra.linearMap_apply] using this
  let Φ := MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar K_alg q n).comp (algebraMap F K_alg)) gen
  refine
    { eval :=
        { toFun := fun P => tr ((cosetROp M b ζPow K (Φ P)).coeff 0)
          map_add' := fun P Q => by
            rw [map_add, cosetROp_add, ZModGroupAlg.coeff_add, map_add]
          map_smul' := fun c P => by
            dsimp only [RingHom.id_apply]
            rw [MvPolynomial.smul_eq_C_mul, map_mul, show Φ (MvPolynomial.C c) =
              ZModGroupAlg.ofScalar K_alg q n (algebraMap F K_alg c) by simp [Φ],
              ZModGroupAlg.ofScalar_mul_eq_smul, cosetROp_smul, ZModGroupAlg.coeff_smul,
              ← Algebra.smul_def, map_smul] }
      eval_one := by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_one Φ, cosetROp_one M hexp b hζ0 hK1 (by omega), ZModGroupAlg.coeff_one]
        simp only [↓reduceIte, htr1]
      eval_axiom_mul := fun P f hf hdeg => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_mul]
        have hP_wt : ZModGroupAlg.algSupportWtLe (W * polyDeg P) (Φ P) :=
          algSupportWtLe_eval₂_wt (algebraMap F K_alg) gen hgen_wt P (le_refl _)
        have hf_wt : ZModGroupAlg.algSupportWtLe (W * polyDeg f) (Φ f) := hax_wt f hf
        have hsum_lt : W * polyDeg f + W * polyDeg P < K := by
          have : W * polyDeg f + W * polyDeg P = W * (polyDeg P + polyDeg f) := by ring
          have hle : W * (polyDeg P + polyDeg f) ≤ W * D_Z := Nat.mul_le_mul_left W hdeg
          omega
        rw [cosetROp_mul_wt_zero M hexp b hζ_add hK1 h3K hsum_lt hP_wt hf_wt (hax_zero f hf),
          ZModGroupAlg.coeff_zero, map_zero]
      eval_bool_mul := fun P e _ => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have h0 : Φ (MvPolynomial.X e ^ 2 - MvPolynomial.X e) = 0 := by
          dsimp only [Φ]; rw [map_sub, map_pow, MvPolynomial.eval₂Hom_X', hgen_idemp e, sub_self]
        rw [map_mul, h0, mul_zero, cosetROp_zero, ZModGroupAlg.coeff_zero, map_zero] }

/-! ## Section 3: Explicit BGIP (2001) Expander-to-`Count_q^N` Gadget & Linear `Ω(N / q²)` Lower Bounds -/

/-- Deterministically partition a finite set `S : Finset α` (`[LinearOrder α]`) of cardinality
divisible by `q` (`1 ≤ q`) into pairwise disjoint `q`-element subsets via sorted chunking. -/
def qBlockChunks {α : Type} [DecidableEq α] (q : Nat) : List α → List (Finset α)
  | [] => []
  | xs =>
      if _h : q ≤ xs.length ∧ 0 < q then
        (xs.take q).toFinset :: qBlockChunks q (xs.drop q)
      else []
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop]; omega

private theorem qBlockChunks_spec {α : Type} [DecidableEq α] {q : Nat} (hq : 0 < q) :
    ∀ (xs : List α), xs.Nodup → q ∣ xs.length →
      (∀ B ∈ qBlockChunks q xs, B.card = q) ∧
      (∀ B ∈ qBlockChunks q xs, ∀ x ∈ B, x ∈ xs) ∧
      (∀ x ∈ xs, ∃! B, B ∈ qBlockChunks q xs ∧ x ∈ B) := by
  intro xs
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ L ih =>
      intro hnd hdvd
      cases xs with
      | nil =>
          refine ⟨(fun _ h => by simp [qBlockChunks] at h),
            (fun _ h => by simp [qBlockChunks] at h), (fun _ h => by cases h)⟩
      | cons a rest =>
          have hpos : 0 < (a :: rest).length := Nat.succ_pos _
          obtain ⟨k, hk⟩ := hdvd
          rw [← hn] at hk
          have hk_pos : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with rfl | hkp
            · simp at hk
            · exact hkp
          have hq_le : q ≤ (a :: rest).length := by
            rw [hk]; exact Nat.le_mul_of_pos_right q hk_pos
          have hunf : qBlockChunks q (a :: rest) =
              ((a :: rest).take q).toFinset :: qBlockChunks q ((a :: rest).drop q) := by
            conv_lhs => unfold qBlockChunks
            simp only [hq_le, hq, and_self, ↓reduceDIte]
          rw [hunf]
          let hd := (a :: rest).take q
          let tl := (a :: rest).drop q
          have hsplit : hd ++ tl = a :: rest := List.take_append_drop q (a :: rest)
          have hnd_both : hd.Nodup ∧ tl.Nodup ∧ (∀ x ∈ hd, x ∉ tl) := by
            have h1 := hnd; rw [← hsplit, List.nodup_append] at h1
            exact ⟨h1.1, h1.2.1, fun x hxh hxt => h1.2.2 x hxh x hxt rfl⟩
          have htl_len : tl.length < L := by
            dsimp only [tl]; rw [List.length_drop]; omega
          have htl_dvd : q ∣ tl.length := by
            dsimp only [tl]; rw [List.length_drop, hk]
            refine ⟨k - 1, ?_⟩
            have : q * (k - 1) = q * k - q := by rw [Nat.mul_sub, Nat.mul_one]
            omega
          obtain ⟨hcard_tl, hsub_tl, huniq_tl⟩ := ih tl.length htl_len tl rfl hnd_both.2.1 htl_dvd
          refine ⟨?_, ?_, ?_⟩
          · intro B hB
            rcases List.mem_cons.mp hB with rfl | hBt
            · rw [List.toFinset_card_of_nodup hnd_both.1, List.length_take, Nat.min_eq_left hq_le]
            · exact hcard_tl B hBt
          · intro B hB x hx
            rcases List.mem_cons.mp hB with rfl | hBt
            · rw [← hsplit]; exact List.mem_append_left _ (List.mem_toFinset.mp hx)
            · rw [← hsplit]; exact List.mem_append_right _ (hsub_tl B hBt x hx)
          · intro x hx
            rw [← hsplit] at hx
            rcases List.mem_append.mp hx with hxh | hxt
            · refine ⟨hd.toFinset, ⟨List.mem_cons_self, List.mem_toFinset.mpr hxh⟩, ?_⟩
              rintro B ⟨hBm, hxB⟩
              rcases List.mem_cons.mp hBm with rfl | hBt
              · rfl
              · exact False.elim (hnd_both.2.2 x hxh (hsub_tl B hBt x hxB))
            · obtain ⟨B₀, ⟨hB₀m, hxB₀⟩, hB₀u⟩ := huniq_tl x hxt
              refine ⟨B₀, ⟨List.mem_cons_of_mem _ hB₀m, hxB₀⟩, ?_⟩
              rintro B ⟨hBm, hxB⟩
              rcases List.mem_cons.mp hBm with rfl | hBt
              · exact False.elim (hnd_both.2.2 x (List.mem_toFinset.mp hxB) hxt)
              · exact hB₀u B ⟨hBt, hxB⟩

/-- Deterministic `q`-partition `partitionIntoQBlocks q S` of any `S : Finset (Fin N)` with
`q ∣ S.card` (`1 ≤ q`): every block has cardinality `q`, lies inside `S`, and every `x ∈ S`
belongs to a unique block. -/
def partitionIntoQBlocks {N : Nat} (q : Nat) (S : Finset (Fin N)) : Finset (Finset (Fin N)) :=
  (qBlockChunks q (S.sort (· ≤ ·))).toFinset

/-- Exact specification of `partitionIntoQBlocks q S`. -/
theorem partitionIntoQBlocks_spec {N q : Nat} (hq : 0 < q) (S : Finset (Fin N)) (hdvd : q ∣ S.card) :
    (∀ B ∈ partitionIntoQBlocks q S, B.card = q) ∧
    (∀ B ∈ partitionIntoQBlocks q S, B ⊆ S) ∧
    (∀ x ∈ S, ∃! B, B ∈ partitionIntoQBlocks q S ∧ x ∈ B) := by
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hlen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  obtain ⟨hcard, hsub, huniq⟩ := qBlockChunks_spec hq (S.sort (· ≤ ·)) hnd (hlen ▸ hdvd)
  refine ⟨fun B hB => hcard B (List.mem_toFinset.mp hB),
    fun B hB x hx => (Finset.mem_sort _).mp (hsub B (List.mem_toFinset.mp hB) x hx),
    fun x hx => ?_⟩
  obtain ⟨B₀, ⟨hB₀m, hxB₀⟩, hB₀u⟩ := huniq x ((Finset.mem_sort _).mpr hx)
  exact ⟨B₀, ⟨List.mem_toFinset.mpr hB₀m, hxB₀⟩,
    fun B ⟨hBm, hxB⟩ => hB₀u B ⟨List.mem_toFinset.mp hBm, hxB⟩⟩

/-- Disjointness of distinct blocks in `partitionIntoQBlocks q S`. -/
theorem partitionIntoQBlocks_disjoint {N q : Nat} (hq : 0 < q) (S : Finset (Fin N))
    (hdvd : q ∣ S.card) {B₁ B₂ : Finset (Fin N)}
    (h1 : B₁ ∈ partitionIntoQBlocks q S) (h2 : B₂ ∈ partitionIntoQBlocks q S) (hne : B₁ ≠ B₂) :
    Disjoint B₁ B₂ := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have hspec := partitionIntoQBlocks_spec hq S hdvd
  have hxS : x ∈ S := hspec.2.1 B₁ h1 hx1
  obtain ⟨B₀, _, hB₀u⟩ := hspec.2.2 x hxS
  exact hne ((hB₀u B₁ ⟨h1, hx1⟩).trans (hB₀u B₂ ⟨h2, hx2⟩).symm)

/-- Charge-point count `c_i ∈ {0, ..., q - 1}` for row `i` in the BGIP `Count_q^N` gadget:
chosen so `c_i ≡ u_i * (rowWeight + b_i) (mod q)`. -/
noncomputable def bgipRowChargeCount (q n : Nat) [Fact q.Prime] (r : ZMod q) (i : Fin (2 * n)) : Nat :=
  let M := explicitExpanderMat n
  let u := expanderModQDual q n
  let b := expanderModQRHS q n r
  ((u i) * (((rowSupport M i).length : ZMod q) + b i)).val

/-- Disjoint point universe `BGIPPt q n r` of the BGIP (2001) expander-to-`Count_q^N` gadget:
row ports `A_{i, j, k}`, row charge points `C_i`, and column ports `B_{i, j, k}`. -/
inductive BGIPPt (q n : Nat) [Fact q.Prime] (r : ZMod q) where
  -- Row port point `(i, j, k, a)` inside row cloud `R_i`.
  | rowPort (i : Fin (2 * n)) (j : Fin n) (hM : explicitExpanderMat n i j = true)
      (k : Fin (expanderModQDual q n i).val) (a : Fin (q - 1))
  -- Charge point `(i, c)` inside row cloud `R_i`.
  | rowCharge (i : Fin (2 * n)) (c : Fin (bgipRowChargeCount q n r i))
  -- Column port point `(i, j, k, b)` inside column cloud `V_j`.
  | colPort (i : Fin (2 * n)) (j : Fin n) (hM : explicitExpanderMat n i j = true)
      (k : Fin (expanderModQDual q n i).val) (b : Fin (q - 1))

-- Classical `DecidableEq` instance on `BGIPPt q n r`.
noncomputable instance instDecidableEqBGIPPt (q n : Nat) [Fact q.Prime] (r : ZMod q) :
    DecidableEq (BGIPPt q n r) := Classical.decEq _

-- `Fintype` instance on `BGIPPt q n r` via explicit finite sigma-type equivalence.
noncomputable instance instFintypeBGIPPt (q n : Nat) [Fact q.Prime] (r : ZMod q) :
    Fintype (BGIPPt q n r) := by
  let S1 := Σ (i : Fin (2 * n)) (j : Fin n) (_ : PLift (explicitExpanderMat n i j = true)),
    Fin (expanderModQDual q n i).val × Fin (q - 1)
  let S2 := Σ (i : Fin (2 * n)), Fin (bgipRowChargeCount q n r i)
  let e : BGIPPt q n r ≃ (S1 ⊕ S2) ⊕ S1 :=
    { toFun := fun
        | .rowPort i j hM k a => Sum.inl (Sum.inl ⟨i, j, ⟨hM⟩, (k, a)⟩)
        | .rowCharge i c => Sum.inl (Sum.inr ⟨i, c⟩)
        | .colPort i j hM k b => Sum.inr ⟨i, j, ⟨hM⟩, (k, b)⟩
      invFun := fun
        | Sum.inl (Sum.inl ⟨i, j, ⟨hM⟩, (k, a)⟩) => .rowPort i j hM k a
        | Sum.inl (Sum.inr ⟨i, c⟩) => .rowCharge i c
        | Sum.inr ⟨i, j, ⟨hM⟩, (k, b)⟩ => .colPort i j hM k b
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with (⟨_, _, ⟨_⟩, ⟨_, _⟩⟩ | ⟨_, _⟩) | ⟨_, _, ⟨_⟩, ⟨_, _⟩⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Exact cardinality bound and modular residue of `BGIPPt q n r`:
for `8 ≤ n`, `Fintype.card (BGIPPt q n r) ≤ 34 * q ^ 2 * n` and
`(Fintype.card (BGIPPt q n r) : ZMod q) = r`. -/
theorem card_bgipPt_spec (q n : Nat) [Fact q.Prime] (hn : 8 ≤ n) (r : ZMod q) :
    Fintype.card (BGIPPt q n r) ≤ 34 * q ^ 2 * n ∧
    (Fintype.card (BGIPPt q n r) : ZMod q) = r := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  let M := explicitExpanderMat n
  let u := expanderModQDual q n
  let b := expanderModQRHS q n r
  -- Compute exact cardinality by splitting `rowPort`, `rowCharge`, `colPort`:
  let S1 := Σ (i : Fin (2 * n)) (j : Fin n) (_ : PLift (M i j = true)),
    Fin (u i).val × Fin (q - 1)
  let S2 := Σ (i : Fin (2 * n)), Fin (bgipRowChargeCount q n r i)
  let e : BGIPPt q n r ≃ (S1 ⊕ S2) ⊕ S1 :=
    { toFun := fun
        | .rowPort i j hM k a => Sum.inl (Sum.inl ⟨i, j, ⟨hM⟩, (k, a)⟩)
        | .rowCharge i c => Sum.inl (Sum.inr ⟨i, c⟩)
        | .colPort i j hM k b => Sum.inr ⟨i, j, ⟨hM⟩, (k, b)⟩
      invFun := fun
        | Sum.inl (Sum.inl ⟨i, j, ⟨hM⟩, (k, a)⟩) => .rowPort i j hM k a
        | Sum.inl (Sum.inr ⟨i, c⟩) => .rowCharge i c
        | Sum.inr ⟨i, j, ⟨hM⟩, (k, b)⟩ => .colPort i j hM k b
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with (⟨_, _, ⟨_⟩, ⟨_, _⟩⟩ | ⟨_, _⟩) | ⟨_, _, ⟨_⟩, ⟨_, _⟩⟩ <;> rfl }
  have hcard_eq : Fintype.card (BGIPPt q n r) =
      2 * (∑ i : Fin (2 * n), (rowSupport M i).length * ((u i).val * (q - 1))) +
      ∑ i : Fin (2 * n), bgipRowChargeCount q n r i := by
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum]
    have hS1 : Fintype.card S1 = ∑ i : Fin (2 * n), (rowSupport M i).length * ((u i).val * (q - 1)) := by
      dsimp only [S1]
      rw [Fintype.card_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.card_sigma]
      have hinner : ∀ j : Fin n,
          Fintype.card (Σ (_ : PLift (M i j = true)), Fin (u i).val × Fin (q - 1)) =
            if M i j = true then (u i).val * (q - 1) else 0 := by
        intro j
        rw [Fintype.card_sigma]
        by_cases hM : M i j = true
        · have : Unique (PLift (M i j = true)) := ⟨⟨⟨hM⟩⟩, fun ⟨_⟩ => rfl⟩
          simp [hM]
        · have : IsEmpty (PLift (M i j = true)) := ⟨fun ⟨h⟩ => hM h⟩
          simp [hM]
      simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      congr 1
      have hnd : (rowSupport M i).Nodup := (List.nodup_finRange n).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext j; simp [rowSupport, List.mem_filter, List.mem_finRange]
    have hS2 : Fintype.card S2 = ∑ i : Fin (2 * n), bgipRowChargeCount q n r i := by
      dsimp only [S2]; rw [Fintype.card_sigma]; simp
    rw [hS1, hS2]; ring
  rw [hcard_eq]
  refine ⟨?_, ?_⟩
  · -- Upper bound `≤ 34 * q ^ 2 * n`:
    have hrow8 := explicitExpanderMat_rowWeight_le_8 n hn
    have h1 : (∑ i : Fin (2 * n), (rowSupport M i).length * ((u i).val * (q - 1))) ≤
        2 * n * (8 * (q * q)) := by
      calc _ ≤ ∑ _i : Fin (2 * n), 8 * (q * q) := Finset.sum_le_sum fun i _ => by
              have hu_lt : (u i).val ≤ q := Nat.le_of_lt (ZMod.val_lt (u i))
              exact Nat.mul_le_mul (hrow8 i) (Nat.mul_le_mul hu_lt (Nat.sub_le q 1))
        _ = 2 * n * (8 * (q * q)) := by simp
    have h2 : (∑ i : Fin (2 * n), bgipRowChargeCount q n r i) ≤ 2 * n * q := by
      calc _ ≤ ∑ _i : Fin (2 * n), q := Finset.sum_le_sum fun i _ =>
              Nat.le_of_lt (ZMod.val_lt _)
        _ = 2 * n * q := by simp
    have hq_sq : q ≤ q ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left q (by omega)
    have h1' : 2 * (2 * n * (8 * (q * q))) = 32 * q ^ 2 * n := by ring
    have h2' : 2 * n * q ≤ 2 * q ^ 2 * n := by
      calc 2 * n * q = 2 * q * n := by ring
        _ ≤ 2 * q ^ 2 * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hq_sq)
    calc 2 * (∑ i : Fin (2 * n), (rowSupport M i).length * ((u i).val * (q - 1))) +
          ∑ i : Fin (2 * n), bgipRowChargeCount q n r i
        ≤ 2 * (2 * n * (8 * (q * q))) + 2 * n * q := Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
      _ = 32 * q ^ 2 * n + 2 * n * q := by rw [h1']
      _ ≤ 32 * q ^ 2 * n + 2 * q ^ 2 * n := Nat.add_le_add_left h2' _
      _ = 34 * q ^ 2 * n := by ring
  · -- Exact residue `(card : ZMod q) = r`:
    obtain ⟨hker, hrhs⟩ := expanderModQDual_spec q n (by omega) r
    have hcol0 : (∑ i : Fin (2 * n), ((rowSupport M i).length : ZMod q) * u i) = 0 := by
      have hrew : (∑ i : Fin (2 * n), ((rowSupport M i).length : ZMod q) * u i) =
          ∑ j : Fin n, zmodMatT M u j := by
        have hlen_sum : ∀ i : Fin (2 * n),
            ((rowSupport M i).length : ZMod q) * u i = ∑ j : Fin n, if M i j then u i else 0 := by
          intro i
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hnd : (rowSupport M i).Nodup := (List.nodup_finRange n).filter _
          have hset : (rowSupport M i).toFinset = Finset.univ.filter (fun j : Fin n => M i j = true) := by
            ext j; simp [rowSupport, List.mem_filter, List.mem_finRange]
          rw [← List.toFinset_card_of_nodup hnd, hset]
        simp_rw [hlen_sum]
        rw [Finset.sum_comm]
        rfl
      rw [hrew]
      refine Finset.sum_eq_zero fun j _ => ?_
      exact congrFun hker j
    have hq1 : ((q - 1 : Nat) : ZMod q) = -1 := by
      have hsub : (q - 1 : Nat) + 1 = q := by omega
      have hcast : (((q - 1 : Nat) : ZMod q) + 1) = (q : ZMod q) := by
        calc ((q - 1 : Nat) : ZMod q) + 1 = ((q - 1 + 1 : Nat) : ZMod q) := by push_cast; rfl
          _ = (q : ZMod q) := by rw [hsub]
      rw [ZMod.natCast_self] at hcast
      linear_combination hcast
    push_cast
    have hpart1 : (∑ i : Fin (2 * n),
        ((rowSupport M i).length : ZMod q) * (((u i).val : ZMod q) * ((q - 1 : Nat) : ZMod q))) = 0 := by
      have hrew : (∑ i : Fin (2 * n),
          ((rowSupport M i).length : ZMod q) * (((u i).val : ZMod q) * ((q - 1 : Nat) : ZMod q))) =
          - (∑ i : Fin (2 * n), ((rowSupport M i).length : ZMod q) * u i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ZMod.natCast_zmod_val, hq1]; ring
      rw [hrew, hcol0, neg_zero]
    have hpart2 : (∑ i : Fin (2 * n), (bgipRowChargeCount q n r i : ZMod q)) = r := by
      have hterm : ∀ i : Fin (2 * n),
          (bgipRowChargeCount q n r i : ZMod q) =
            ((rowSupport M i).length : ZMod q) * u i + u i * b i := by
        intro i
        dsimp only [bgipRowChargeCount]
        rw [ZMod.natCast_zmod_val]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, hcol0, zero_add]
      have hinner_eq : (∑ i : Fin (2 * n), u i * b i) = zmodInner u b := by
        dsimp only [zmodInner]
        have h1 : ∀ (xs : List (Fin (2 * n))) (f : Fin (2 * n) → ZMod q),
            xs.Nodup → (xs.map f).sum = ∑ i ∈ xs.toFinset, f i := by
          intro xs f hnd; induction xs with
          | nil => simp
          | cons a as ih =>
              rw [List.nodup_cons] at hnd
              rw [List.map_cons, List.sum_cons, List.toFinset_cons,
                Finset.sum_insert (by simp [hnd.1]), ih hnd.2]
        rw [h1 _ _ (List.nodup_finRange _)]
        congr 1; ext i; simp [List.mem_finRange]
      rw [hinner_eq, hrhs]
    rw [hpart1, mul_zero, zero_add, hpart2]


end PNP.BIKPPNullstellensatzDesignCore
