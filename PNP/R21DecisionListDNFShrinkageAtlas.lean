/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.R21DecisionListUsefulIndicesCore
import PNP.R21DecisionListShrinkageTheorem
import PNP.R21AC0Depth2FormulaShrinkageCore
import PNP.R21AC0FormulaShrinkageTheorem
import PNP.KS04ChebyshevAndDecisionListPTFCore
import PNP.Hastad98RestrictionShrink2Core
import PNP.Rossman19CriticalityCore
import PNP.Rossman19SizeDNFSwitchingAndAvgSensCore
import PNP.SBISmallRestrictionSwitchingLemma
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Universal Decision-List, DNF, and `AC⁰` Formula Shrinkage Atlas (Rossman 2021)

This synthesis atlas imports **zero** Mathlib modules directly; it unifies the four-module
formalization of Benjamin Rossman, *Shrinkage of Decision Lists and DNF Formulas*, **ITCS 2021**,
LIPIcs Vol. 185, pp. 70:1–70:14 (`https://doi.org/10.4230/LIPIcs.ITCS.2021.70`) with the
repository's Klivans–Servedio PTF bridge, Håstad quadratic `AC⁰` shrinkage, Rossman (2019)
unbounded-width DNF criticality, Segerlind–Buss–Impagliazzo small-restriction switching, and the
four complexity barriers:

1. **Unified `[R21-E1]`–`[R21-E8]` Errata Atlas & Four-Pillar Panorama (`Section 1`):**
   - `r21_errata_and_repair_atlas` packages all eight audited errata repairs and explicit finite /
     asymptotic refutation witnesses: `rossmanGamma` (`[0, 1]` extension and `muDist = 0` positive
     support `[R21-E1]`), `U(ρ^{(ℓ)}) ≠ U(ρ) ∩ [ℓ]` (`[R21-E2]`), the last-clause `ODL` counterexample
     `3/4 > 1/4` (`[R21-E3]`), the repaired `Corollary 18` `min (2p) 1` `L_2` shrinkage with
     `p = 3/4` and `F_2(x₀ ∧ x₁)` counterexamples (`[R21-E4]`), the signed `Lemma 17` binomial formula
     `k · p · ((1 + p)/2)^{k - 1}` and `1/4 ≠ 3/4` counterexample (`[R21-E5]`), parametric and
     unconditional `Corollary 19` (`[R21-E6]`), exact DNF constant-`1` vs `dnfSizeAC0` shrinkage
     (`7/4 > √3`, `[R21-E7]`), and non-alternating depth-2 witness `3 < 4` (`[R21-E8]`).
   - `rossman21_universal_shrinkage_panorama` packages `Proposition 12`, `Theorem 2` (+ parity
     tightness), `Theorem 3` & `Corollary 14` (`DL`, `wODL`, `ODL`, `DNF`, `CNF`), Section 3.4
     `log₂(1 + p)` optimality, `Corollary 16`, `Lemma 17` (`F_d`, `F`, `F_gen`), `Corollary 18`, and
     `Corollary 19`.
2. **Cross-Paper Complexity Bridges (`Section 2`):**
   - `decisionList_isPTF_of_width` & `rossman21_decisionList_shrinkage_ks04_ptf_bridge`: converts any
     Rossman `DecisionList n Bool` (width `w`, or unconditionally `n`) to
     `PNP.KS04ChebyshevAndDecisionListPTFCore.IsPTF`, uniting universal DL shrinkage with Klivans–
     Servedio PTF degree (`termDecisionList_to_ptf`).
   - `rossman21_hastad98_ac0_quadratic_bridge`: couples Håstad (1998) quadratic De Morgan shrinkage
     (`minLeafSize`) with Rossman's `Lemma 17` (`F_gen ≤ F ≤ L = L*`) and `Corollary 19`.
   - `rossman21_rossman19_dnf_criticality_avgsens_bridge`: contrasts Rossman (2021) DNF shrinkage
     with Rossman (2019) size-`m` DNF criticality (`16 e log₂(e m)`) and Theorem 31 average
     sensitivity (`PARITY_k ∧ AND_t` sharpness).
   - `rossman21_sbi_small_restriction_bridge`: bridges deterministic regular `Res(k)` small-
     restriction switching (`SBISmallRestrictionSwitchingLemma`) with probabilistic `R_p` shrinkage.
3. **Peano-Free Complexity-Barrier Bridges (`Section 3`):**
   - Relativization & algebrization (`AlgebrizationBarrier`), Razborov–Rudich natural proofs
     (`NaturalProofsBarrier`), Pich bounded-arithmetic witnessing (`PichVTC0AndVNC1Unprovability`),
     and choice-free constructive separations (`GrandBarrierSynthesis`), united without Peano
     consistency in `rossman21_unconditional_atlas`.
4. **Isolated Peano Capstone & Concrete `decide` Witness (`Section 4`):**
   - `rossman21_peano_grand_barrier_capstone` is the *sole* theorem across all five Rossman (2021)
     modules carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, paired with
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and `decide` witnesses.
-/

set_option autoImplicit false

namespace PNP.R21DecisionListDNFShrinkageAtlas

open PNP.Hastad98FormulaShrinkCore
open PNP.R21DecisionListUsefulIndicesCore
open PNP.R21DecisionListShrinkageTheorem
open PNP.R21AC0Depth2FormulaShrinkageCore
open PNP.R21AC0FormulaShrinkageTheorem
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Unified `[R21-E1]`–`[R21-E8]` Errata Atlas & Analytical Panorama -/

/-- **Complete `[R21-E1]`–`[R21-E8]` Rossman (2021) Errata & Repair Atlas:**
packages every audited counterexample witness and repaired theorem across all eight paper errata:
1. `[R21-E1]`: `γ(0) = 0`, `γ(1) = 1`, `γ(√5 - 2) = 1/2`, `log₂(1 + p) ≤ γ(p)`, `μ`-distribution
   normalization (`∑ μ_ℓ = 1`), `μ_ℓ = 0 → P[ℓ ∈ U] = 0`, and shadowed-clause witness;
2. `[R21-E2]`: explicit `3`-clause counterexample refuting `U(ρ^{(ℓ)}) = U(ρ) ∩ [ℓ]`;
3. `[R21-E3]`: non-last Eq. (2)/(5) bounds + last-clause `ODL` counterexample (`3/4 > 1/4`);
4. `[R21-E4]`: repaired `Corollary 18` (`γ(min (2p) 1)` on `L_2`) + `p = 3/4` & `F_2(x₀ ∧ x₁)`
   refutations (`3/2 < √3`);
5. `[R21-E5]`: exact `k p ((1 + p)/2)^{k - 1}` clause expectation, `1/4 ≠ 3/4` refutation, and
   `27/32 < 1` supremum;
6. `[R21-E6]`: parametric De Morgan -> `AC⁰` `Corollary 19` + unconditional `0`-black-box bound
   and `F_gen` extension;
7. `[R21-E7]`: repaired `dnfSizeAC0` / `cnfSizeAC0` & `+ P[f ↾ ρ ≡ 1]` Theorem 3 + literal
   constant-`1` counterexamples (`7/4 > √3`);
8. `[R21-E8]`: alternating `F_2 = min(dnfSize, cnfSize)` identity + non-alternating `3 < 4` witness. -/
theorem r21_errata_and_repair_atlas :
    -- [R21-E1]: exponent bounds, μ support vanishing, shadowed witness
    (rossmanGamma 0 = 0 ∧ rossmanGamma 1 = 1 ∧ rossmanGamma (Real.sqrt 5 - 2) = 1 / 2 ∧
      (∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → Real.logb 2 (1 + p) ≤ rossmanGamma p) ∧
      (∀ (p : ℝ), muDist (n := 2)
        { entries := [⟨fun i => if i = 0 then some true else none, (0 : Nat)⟩,
                      ⟨fun i => if i = 0 then some true else some true, 1⟩,
                      ⟨Clause.top, 2⟩]
          tautology := fun x => ⟨⟨Clause.top, 2⟩, by simp, Clause.eval_top x⟩ }
        p ⟨1, by decide⟩ = 0)) ∧
    -- [R21-E2]: U(ρ^{(ℓ)}) ≠ U(ρ) ∩ [ℓ] counterexample
    (let C₀ : Clause 2 := fun i => if i = 0 then some true else some true
     let C₁ : Clause 2 := fun i => if i = 0 then some false else none
     let L : DecisionList 2 Nat :=
       { entries := [⟨C₀, 0⟩, ⟨C₁, 1⟩, ⟨Clause.top, 2⟩]
         tautology := fun x => ⟨⟨Clause.top, 2⟩, by simp, Clause.eval_top x⟩ }
     let σ := augmentRestr (emptyRestr : Restriction 2) (L.entries[(⟨1, by decide⟩ : Fin L.size)]).clause
     usefulIndices L σ ≠
       usefulIndices L (emptyRestr : Restriction 2) ∩
         Finset.univ.filter (fun j => j ≤ (⟨1, by decide⟩ : Fin L.size))) ∧
    -- [R21-E3]: ODL last-clause counterexample (3/4 > 1/4)
    (let C₀ : Clause 1 := fun _ => some true
     let C₁ : Clause 1 := fun _ => some false
     let L : DecisionList 1 Bool :=
       { entries := [⟨C₀, false⟩, ⟨C₁, true⟩]
         tautology := fun x => by
           cases hx : x 0
           · exact ⟨⟨C₁, true⟩, by simp,
               (Clause.eval_eq_true_iff _ _).mpr fun i b hb => by
                 rw [Option.some.injEq] at hb; rw [← hb, Subsingleton.elim i 0, hx]⟩
           · exact ⟨⟨C₀, false⟩, by simp,
               (Clause.eval_eq_true_iff _ _).mpr fun i b hb => by
                 rw [Option.some.injEq] at hb; rw [← hb, Subsingleton.elim i 0, hx]⟩ }
     L.IsOrthogonal ∧ muDist L (1 / 2) ⟨1, by decide⟩ = 3 / 4) ∧
    -- [R21-E4]: repaired Corollary 18 & p = 3/4, p = 1/4 refutations
    ((∀ {n : Nat} (f : (Fin n → Bool) → Bool) {p : ℝ}, 0 ≤ p → p ≤ 1 →
        restrExpect p (fun ρ => (ac0LeafSizeDepth 2 (restrictEval f ρ) + 1 : ℝ)) ≤
          (ac0LeafSizeDepth 2 f + 1 : ℝ) ^ rossmanGamma (min (2 * p) 1)) ∧
      ((1 - 2 * (3 / 4 : ℝ)) / 2 < 0 ∧
        restrExpect (2 * (1 / 4 : ℝ))
          (fun ρ =>
            (ac0Gate1SizeDepth 2 (restrictEval (fun x : Fin 2 → Bool => x 0 && x 1) ρ) + 1 : ℝ)) <
          (ac0Gate1SizeDepth 2 (fun x : Fin 2 → Bool => x 0 && x 1) + 1 : ℝ) ^
            rossmanGamma (2 * (1 / 4 : ℝ)))) ∧
    -- [R21-E5]: exact Lemma 17 clause expectation & sign counterexample
    ((∀ {n : Nat} (C : Clause n), 1 ≤ C.width → ∀ p : ℝ,
        restrExpect p (fun ρ => (clauseAliveLits C ρ : ℝ)) =
          (C.width : ℝ) * p * ((1 + p) / 2) ^ (C.width - 1)) ∧
      (∀ {k : Nat}, 1 ≤ k →
        (k : ℝ) * (1 / 2 : ℝ) * ((1 + 1 / 2 : ℝ) / 2) ^ (k - 1) ≤ 27 / 32) ∧
      (1 / 4 : ℝ) ≠ 3 / 4) ∧
    -- [R21-E6]: unconditional Corollary 19 (F & F_gen)
    ((∀ {n : Nat} (f : (Fin n → Bool) → Bool) {p : ℝ}, 0 < p → p ≤ 1 / 2 →
        restrExpect p (fun ρ => (ac0Gate1Size (restrictEval f ρ) : ℝ)) ≤
          4 * (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / (2 * p)) + 2) ^ 2 *
            (ac0Gate1Size f : ℝ) + 2) ∧
      (∀ {n : Nat} (f : (Fin n → Bool) → Bool) {p : ℝ}, 0 < p → p ≤ 1 →
        restrExpect p (fun ρ => (ac0Gate1SizeGeneral (restrictEval f ρ) : ℝ)) ≤
          4 * (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / (2 * p)) + 2) ^ 2 *
            (ac0Gate1SizeGeneral f : ℝ) + 2)) ∧
    -- [R21-E7]: dnfSizeAC0 shrinkage & literal constant-1 counterexamples
    ((∀ {n : Nat} (f : (Fin n → Bool) → Bool) {p : ℝ}, 0 ≤ p → p ≤ 1 →
        restrExpect p (fun ρ => (dnfSizeAC0 (fun y => f (fillRestr ρ y)) + 1 : ℝ)) ≤
          (dnfSizeAC0 f + 1 : ℝ) ^ rossmanGamma p) ∧
      ((dnfSize (fun _ : Fin 1 → Bool => true) + 1 : ℝ) ^ rossmanGamma (1 / 2) <
        restrExpect (1 / 2)
          (fun ρ => (dnfSize (fun y => (fun _ : Fin 1 → Bool => true) (fillRestr ρ y)) + 1 : ℝ)) ∧
       (dnfSize (fun x : Fin 1 → Bool => x 0) + 1 : ℝ) ^ rossmanGamma (1 / 2) <
        restrExpect (1 / 2)
          (fun ρ => (dnfSize (fun y => (fun x : Fin 1 → Bool => x 0) (fillRestr ρ y)) + 1 : ℝ)))) ∧
    -- [R21-E8]: alternating F_2 = min(dnfSize, cnfSize) & non-alternating 3 < 4 witness
    ((∀ {n : Nat} (f : (Fin n → Bool) → Bool),
        ac0Gate1SizeDepth 2 f = min (dnfSize f) (cnfSize f)) ∧
      (let φ : R21AC0Formula 6 := .gate true
        [.gate false [.lit 0 true, .lit 1 true],
         .gate false [.lit 2 true, .lit 3 true],
         .gate true [.lit 4 true, .lit 5 true]]
       φ.depth = 2 ∧ φ.gate1Count = 3 ∧
         φ.gate1Count < min (dnfSize φ.eval) (cnfSize φ.eval))) := by
  have he1 := r21_e1_shadowed_clause_mu_zero
  have he2 := r21_e2_equality_counterexample
  have he3 := r21_e3_last_clause_counterexample
  have he4 := r21_e4_corollary18_counterexamples
  have he5 := r21_e5_binomial_counterexample
  have he7 := r21_e7_literal_dnf_plus_one_counterexamples
  have he8 := r21_nonalternating_f2_counterexample
  refine ⟨⟨rossmanGamma_zero, rossmanGamma_one, rossmanGamma_sqrt_five_sub_two,
      fun {_} hp0 hp1 => logb_two_one_add_le_rossmanGamma hp0 hp1, fun p => he1 p⟩,
    he2.2.2.2.1, ⟨he3.1, he3.2.2⟩,
    ⟨fun {_} f {_} hp0 hp1 => rossman21_corollary18_repaired f hp0 hp1,
      ⟨he4.1.1, he4.2.2.2.2⟩⟩,
    ⟨fun C hk p => clauseAliveLits_expect C hk p,
      fun hk => (r21_e5_half_clause_bound hk).1, he5.2.2⟩,
    ⟨fun {_} f {_} hp0 hph => rossman21_corollary19_unconditional f hp0 hph,
      fun {_} f {_} hp0 hp1 => (rossman21_lemma17_and_cor19_general f).2 hp0 hp1⟩,
    ⟨fun {_} f {_} hp0 hp1 => rossman21_theorem3_dnfAC0 f hp0 hp1, he7⟩,
    ⟨fun f => (ac0Gate1SizeDepth_two_eq_min f).2, ⟨he8.1, he8.2.1, he8.2.2.2.2⟩⟩⟩

/-- **Rossman (2021) Four-Pillar Analytical Panorama:**
packages `Proposition 12`, `Theorem 2` (decision trees & parity tightness), `Theorem 3` &
`Corollary 14` (`DL`, `wODL`, `ODL`, `DNF`, `CNF`), Section 3.4 optimality, `Corollary 16` (`F_2`),
`Lemma 17` (`F_d`, `F`, `F_gen`), `Corollary 18` (`L_2`), and `Corollary 19` (`F`, `F_gen`). -/
theorem rossman21_universal_shrinkage_panorama :
    -- Pillar 1: Proposition 12 size hierarchies & L = L*
    ((∀ {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out),
        1 ≤ dlSize f ∧ dlSize f ≤ wodlSize f ∧ wodlSize f ≤ odlSize f ∧ odlSize f ≤ dtSize f) ∧
      (∀ {n : Nat} (f : (Fin n → Bool) → Bool),
        1 ≤ dlSize f ∧ dlSize f ≤ min (dnfSize f + 1) (cnfSize f + 1) ∧
          dnfSize f + cnfSize f ≤ dtSize f) ∧
      (∀ {n : Nat} (f : (Fin n → Bool) → Bool),
        ac0LeafSize f = minLeafSize f ∧ ac0Gate1SizeGeneral f ≤ ac0Gate1Size f ∧
          ac0Gate1SizeGeneral f ≤ minLeafSize f)) ∧
    -- Pillar 2: Theorem 2 (DT) & Theorem 3 / Cor 14 / Sec 3.4 (DL, wODL, ODL, DNF, CNF)
    ((∀ {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out) {p : ℝ}, 0 ≤ p → p ≤ 1 →
        restrExpect p (fun ρ => (dtSize (fun x => f (fillRestr ρ x)) : ℝ)) ≤
          (dtSize f : ℝ) ^ Real.logb 2 (1 + p) ∧
        restrExpect p (fun ρ => (dlSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
          (dlSize f : ℝ) ^ rossmanGamma p ∧
        restrExpect p (fun ρ => (wodlSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
          (wodlSize f : ℝ) ^ rossmanGamma p ∧
        restrExpect p (fun ρ => (odlSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
          (odlSize f : ℝ) ^ rossmanGamma p) ∧
      (∀ (k : Nat) {p : ℝ}, 0 ≤ p →
        restrExpect p (fun ρ : Restriction k => (dlSize (fun y => id (fillRestr ρ y)) : ℝ)) =
          (1 + p) ^ k ∧
        (∀ c : ℝ,
          (∀ (m : Nat) (Out : Type) (f : (Fin m → Bool) → Out),
            restrExpect p (fun ρ : Restriction m => (dlSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
              (dlSize f : ℝ) ^ c) →
          Real.logb 2 (1 + p) ≤ c))) ∧
    -- Pillar 3: AC⁰ Gate-to-Leaf Bridge (Cor 16, Lemma 17, Cor 18, Cor 19)
    ((∀ {n d : Nat}, 2 ≤ d → ∀ (f : (Fin n → Bool) → Bool),
        restrExpect (1 / 2) (fun ρ => (ac0LeafSizeDepth d (restrictEval f ρ) : ℝ)) ≤
          (ac0Gate1SizeDepth d f : ℝ) ∧
        restrExpect (1 / 2) (fun ρ => (ac0LeafSize (restrictEval f ρ) : ℝ)) ≤
          (ac0Gate1Size f : ℝ) ∧
        restrExpect (1 / 2) (fun ρ => (ac0LeafSize (restrictEval f ρ) : ℝ)) ≤
          (ac0Gate1SizeGeneral f : ℝ)) ∧
      (∀ {n : Nat} (f : (Fin n → Bool) → Bool) {p : ℝ}, 0 ≤ p → p ≤ 1 →
        restrExpect p (fun ρ => (ac0Gate1SizeDepth 2 (restrictEval f ρ) + 1 : ℝ)) ≤
          (ac0Gate1SizeDepth 2 f + 1 : ℝ) ^ rossmanGamma p ∧
        restrExpect p (fun ρ => (ac0LeafSizeDepth 2 (restrictEval f ρ) + 1 : ℝ)) ≤
          (ac0LeafSizeDepth 2 f + 1 : ℝ) ^ rossmanGamma (min (2 * p) 1)) ∧
      (∀ {n : Nat} (f : (Fin n → Bool) → Bool) {p : ℝ}, 0 < p → p ≤ 1 →
        restrExpect p (fun ρ => (ac0Gate1SizeGeneral (restrictEval f ρ) : ℝ)) ≤
          4 * (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / (2 * p)) + 2) ^ 2 *
            (ac0Gate1SizeGeneral f : ℝ) + 2)) :=
  ⟨⟨fun f => rossman21_prop12_size_hierarchy_gen f,
    fun f => let h := rossman21_prop12_size_hierarchy f; ⟨h.1, h.2.1, h.2.2.2⟩,
    fun f => ⟨ac0LeafSize_eq_minLeafSize f, ac0Gate1SizeGeneral_hierarchies f⟩⟩,
   ⟨fun {_} {_} f {_} hp0 hp1 => ⟨rossman21_theorem2_dt_shrinkage f hp0 hp1,
      rossman21_theorem3_dl f hp0 hp1, rossman21_corollary14_wodl f hp0 hp1,
      rossman21_corollary14_odl f hp0 hp1⟩,
    fun k {_} hp0 => let h := rossman21_section34_distinct_leaf_lower_bound k hp0; ⟨h.2.1, h.2.2.2⟩⟩,
   ⟨fun hd2 f => ⟨(rossman21_lemma17 hd2 f).1, (rossman21_lemma17 hd2 f).2,
      (rossman21_lemma17_and_cor19_general f).1⟩,
    fun {_} f {_} hp0 hp1 =>
      ⟨rossman21_corollary16_f2 f hp0 hp1, rossman21_corollary18_repaired f hp0 hp1⟩,
    fun {_} f {_} hp0 hp1 => (rossman21_lemma17_and_cor19_general f).2 hp0 hp1⟩⟩

/-! ## Section 2: Cross-Paper Complexity Bridges (`KS04`, `Håstad98`, `Rossman19`, `SBI`) -/

private theorem clause_eval_eq_ks04_term_eval {n : Nat} (C : Clause n) (x : Fin n → Bool) :
    C.eval x = PNP.KS04ChebyshevAndDecisionListPTFCore.Term.eval C x := by
  apply Bool.eq_iff_iff.mpr
  rw [Clause.eval_eq_true_iff]
  simp only [PNP.KS04ChebyshevAndDecisionListPTFCore.Term.eval, decide_eq_true_eq]

private theorem ks04_dlEval_eq_of_first {n : Nat} :
    ∀ (es : List (DLClause n Bool)) (b₀ : Bool) (x : Fin n → Bool) (i : Fin es.length),
      (es[i]).clause.eval x = true →
      (∀ j : Fin es.length, j < i → (es[j]).clause.eval x = false) →
      PNP.KS04ChebyshevAndDecisionListPTFCore.DecisionList.eval
        (es.map fun e =>
          ⟨PNP.KS04ChebyshevAndDecisionListPTFCore.Term.eval e.clause, e.out⟩) b₀ x =
        (es[i]).out
  | [], _, _, i, _, _ => i.elim0
  | e :: es, b₀, x, ⟨0, _⟩, hsat, _ => by
      simp only [List.map_cons, PNP.KS04ChebyshevAndDecisionListPTFCore.DecisionList.eval]
      rw [← clause_eval_eq_ks04_term_eval]
      have h0 : e.clause.eval x = true := hsat
      simp [h0]
  | e :: es, b₀, x, ⟨k + 1, hk⟩, hsat, hprev => by
      simp only [List.map_cons, PNP.KS04ChebyshevAndDecisionListPTFCore.DecisionList.eval]
      rw [← clause_eval_eq_ks04_term_eval]
      have h0 : e.clause.eval x = false :=
        hprev ⟨0, Nat.zero_lt_succ _⟩ (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ k))
      simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have ih := ks04_dlEval_eq_of_first es b₀ x ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hsat
        (fun j hj => hprev ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          (Fin.mk_lt_mk.mpr (Nat.succ_lt_succ hj)))
      exact ih

/-- **Decision-List-to-PTF Bridge (`Rossman '21` → `Klivans–Servedio '04`):**
Every Boolean decision list `L : DecisionList n Bool` of clause width `L.width` is computed by
a polynomial threshold function (`IsPTF L.eval L.width`), and hence `IsPTF L.eval n`. -/
theorem decisionList_isPTF_of_width {n : Nat} (L : DecisionList n Bool) :
    PNP.KS04ChebyshevAndDecisionListPTFCore.IsPTF L.eval L.width ∧
      PNP.KS04ChebyshevAndDecisionListPTFCore.IsPTF L.eval n := by
  let rules : List (PNP.KS04ChebyshevAndDecisionListPTFCore.Term n × Bool) :=
    L.entries.map fun e => (e.clause, e.out)
  have hrules : ∀ r ∈ rules,
      PNP.KS04ChebyshevAndDecisionListPTFCore.Term.width r.1 ≤ L.width := by
    intro r hr
    rw [List.mem_map] at hr
    obtain ⟨e, he, rfl⟩ := hr
    exact L.clause_width_le he
  have hptf_raw := PNP.KS04ChebyshevAndDecisionListPTFCore.termDecisionList_to_ptf rules false hrules
  have hev : ∀ x : Fin n → Bool,
      PNP.KS04ChebyshevAndDecisionListPTFCore.DecisionList.eval
        (rules.map fun r => ⟨r.1.eval, r.2⟩) false x = L.eval x := by
    intro x
    have hspec := L.firstSatIdx_spec x
    have hmap : (rules.map fun r =>
        (⟨r.1.eval, r.2⟩ : PNP.KS04ChebyshevAndDecisionListPTFCore.DLRule n)) =
        L.entries.map (fun e =>
          (⟨PNP.KS04ChebyshevAndDecisionListPTFCore.Term.eval e.clause, e.out⟩ :
            PNP.KS04ChebyshevAndDecisionListPTFCore.DLRule n)) := by
      simp [rules, List.map_map, Function.comp_def]
    rw [hmap, ks04_dlEval_eq_of_first L.entries false x (L.firstSatIdx x) hspec.1 hspec.2.2]
    exact hspec.2.1
  have hptf_w : PNP.KS04ChebyshevAndDecisionListPTFCore.IsPTF L.eval L.width :=
    hptf_raw.congr hev
  have hptf_n : PNP.KS04ChebyshevAndDecisionListPTFCore.IsPTF L.eval n := by
    have hrules_n : ∀ r ∈ rules,
        PNP.KS04ChebyshevAndDecisionListPTFCore.Term.width r.1 ≤ n := fun r _ =>
      PNP.KS04ChebyshevAndDecisionListPTFCore.Term.width_le r.1
    exact (PNP.KS04ChebyshevAndDecisionListPTFCore.termDecisionList_to_ptf rules false hrules_n).congr
      hev
  exact ⟨hptf_w, hptf_n⟩

/-- **Rossman (2021) Decision-List Shrinkage + Klivans–Servedio (2004) PTF Bridge:**
combines Rossman's universal decision-list shrinkage `𝔼[DL(f ↾ R_p)] ≤ DL(f)^{γ(p)}` with
exact PTF representability (`IsPTF L.eval L.width` and `IsPTF f n`) across arbitrary Boolean
functions and restricted functions `f ↾ ρ`. -/
theorem rossman21_decisionList_shrinkage_ks04_ptf_bridge {n : Nat}
    (f : (Fin n → Bool) → Bool) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    restrExpect p (fun ρ => (dlSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
        (dlSize f : ℝ) ^ rossmanGamma p ∧
      PNP.KS04ChebyshevAndDecisionListPTFCore.IsPTF f n ∧
      (∀ ρ : Restriction n,
        PNP.KS04ChebyshevAndDecisionListPTFCore.IsPTF (fun y => f (fillRestr ρ y)) n) ∧
      (∀ L : DecisionList n Bool,
        PNP.KS04ChebyshevAndDecisionListPTFCore.IsPTF L.eval L.width) := by
  have hptf_fn : ∀ g : (Fin n → Bool) → Bool,
      PNP.KS04ChebyshevAndDecisionListPTFCore.IsPTF g n := fun g => by
    obtain ⟨L, hL, _⟩ := exists_minimal_dl g
    exact (decisionList_isPTF_of_width L).2.congr hL
  exact ⟨rossman21_theorem3_dl f hp0 hp1, hptf_fn f,
    fun ρ => hptf_fn (fun y => f (fillRestr ρ y)),
    fun L => (decisionList_isPTF_of_width L).1⟩

/-- **Rossman (2021) + Håstad (1998) Quadratic `AC⁰` Formula Shrinkage Bridge:**
links Håstad's quadratic De Morgan shrinkage (`minLeafSize`, `0` black boxes) directly to
Rossman's `AC⁰` gate-to-leaf bridge (`Lemma 17`, `Corollary 19` for `F` and `F_gen`, and `L = L*`). -/
theorem rossman21_hastad98_ac0_quadratic_bridge {n : Nat} (f : (Fin n → Bool) → Bool)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (ac0LeafSize f = minLeafSize f ∧ ac0Gate1SizeGeneral f ≤ ac0Gate1Size f ∧
      ac0Gate1Size f ≤ ac0LeafSize f) ∧
    restrExpect p (fun ρ => (minLeafSize (restrictEval f ρ) : ℝ)) ≤
      (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2 * (minLeafSize f : ℝ) + 2 ∧
    (restrExpect (1 / 2) (fun ρ => (ac0LeafSize (restrictEval f ρ) : ℝ)) ≤
        (ac0Gate1Size f : ℝ) ∧
      restrExpect (1 / 2) (fun ρ => (ac0LeafSize (restrictEval f ρ) : ℝ)) ≤
        (ac0Gate1SizeGeneral f : ℝ)) ∧
    restrExpect p (fun ρ => (ac0Gate1SizeGeneral (restrictEval f ρ) : ℝ)) ≤
      4 * (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / (2 * p)) + 2) ^ 2 *
        (ac0Gate1SizeGeneral f : ℝ) + 2 ∧
    (p ≤ 1 / 2 →
      restrExpect p (fun ρ => (ac0Gate1Size (restrictEval f ρ) : ℝ)) ≤
        4 * (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / (2 * p)) + 2) ^ 2 *
          (ac0Gate1Size f : ℝ) + 2) :=
  ⟨⟨ac0LeafSize_eq_minLeafSize f, (ac0Gate1SizeGeneral_hierarchies f).1,
      (ac0_size_hierarchies (d := 2) le_rfl f).2.1⟩,
    PNP.Hastad98RestrictionShrink2Core.hastad98_quadratic_shrinkage_minLeafSize f hp0 hp1,
    ⟨(rossman21_lemma17 (d := 2) le_rfl f).2, (rossman21_lemma17_and_cor19_general f).1⟩,
    (rossman21_lemma17_and_cor19_general f).2 hp0 hp1,
    fun hph => rossman21_corollary19_unconditional f hp0 hph⟩

/-- **Rossman (2021) + Rossman (2019) DNF Shrinkage, Criticality, and Entropy Bridge:**
contrasts `R_p` size shrinkage (`DNF(f)`, `CNF(f)`, `F_2(f)`) against Rossman (2019) unbounded-width
DNF criticality (`16 e log₂(e m)`) and Appendix A Theorem 31 average-sensitivity bounds (`PARITY_k ∧
AND_t` sharpness witness). -/
theorem rossman21_rossman19_dnf_criticality_avgsens_bridge :
    (∀ {n : Nat} (f : (Fin n → Bool) → Bool) {p : ℝ}, 0 ≤ p → p ≤ 1 →
      restrExpect p (fun ρ => (dnfSizeAC0 (fun y => f (fillRestr ρ y)) + 1 : ℝ)) ≤
        (dnfSizeAC0 f + 1 : ℝ) ^ rossmanGamma p ∧
      restrExpect p (fun ρ => (cnfSizeAC0 (fun y => f (fillRestr ρ y)) + 1 : ℝ)) ≤
        (cnfSizeAC0 f + 1 : ℝ) ^ rossmanGamma p ∧
      restrExpect p (fun ρ => (ac0Gate1SizeDepth 2 (restrictEval f ρ) + 1 : ℝ)) ≤
        (ac0Gate1SizeDepth 2 f + 1 : ℝ) ^ rossmanGamma p) ∧
    (∀ {n : Nat} (F : PNP.Boppana97DNFInfluenceBoundCore.DNF n), 1 ≤ F.length →
      PNP.Rossman19CriticalityCore.IsCritical (PNP.Boppana97DNFInfluenceBoundCore.DNF.eval F)
        (16 * Real.exp 1 * Real.logb 2 (Real.exp 1 * (F.length : ℝ)))) ∧
    (∀ {n : Nat} (F : PNP.Boppana97DNFInfluenceBoundCore.DNF n),
      PNP.Boppana97AverageSensitivityCore.avgSens
          (PNP.Boppana97DNFInfluenceBoundCore.DNF.eval F) ≤
        2 * Real.logb 2 ((F.length : ℝ) + 1)) ∧
    (∀ {k : Nat} (hk : 1 ≤ k) (t : Nat),
      PNP.Boppana97AverageSensitivityCore.avgSens
          (PNP.Rossman19SizeDNFSwitchingAndAvgSensCore.parityAndFun k t) =
        ((k + t : Nat) : ℝ) * (2 : ℝ)⁻¹ ^ t ∧
      PNP.Boppana97AverageSensitivityCore.avgSens
          (PNP.Rossman19SizeDNFSwitchingAndAvgSensCore.parityAndFun k t) =
        2 * PNP.Boppana97DNFInfluenceBoundCore.acceptProb
            (PNP.Rossman19SizeDNFSwitchingAndAvgSensCore.parityAndFun k t) *
          Real.logb 2
            (((PNP.Rossman19SizeDNFSwitchingAndAvgSensCore.parityAndDNF k t hk).length : ℝ) /
              PNP.Boppana97DNFInfluenceBoundCore.acceptProb
                (PNP.Rossman19SizeDNFSwitchingAndAvgSensCore.parityAndFun k t))) :=
  ⟨fun {_} f {_} hp0 hp1 => ⟨rossman21_theorem3_dnfAC0 f hp0 hp1, rossman21_theorem3_cnfAC0 f hp0 hp1,
      rossman21_corollary16_f2 f hp0 hp1⟩,
   fun F hm => PNP.Rossman19SizeDNFSwitchingAndAvgSensCore.rossman19_cor18_size_dnf_criticality F hm,
   fun F => (PNP.Rossman19SizeDNFSwitchingAndAvgSensCore.rossman19_theorem31_dnf_avgSens F).1,
   fun hk t =>
     let h := PNP.Rossman19SizeDNFSwitchingAndAvgSensCore.rossman19_theorem31_sharpness_witness hk t
     ⟨h.2.2.2.1, h.2.2.2.2⟩⟩

/-- **Rossman (2021) + Segerlind–Buss–Impagliazzo (2004) Small-Restriction Switching Bridge:**
pairs deterministic regular-space `Res(k)` switching (`sbi_exists_good_restriction` and
`sbi_resK_to_narrow_dagRes`) with probabilistic `R_p` shrinkage (`DL`, `L_2`, `F_gen`). -/
theorem rossman21_sbi_small_restriction_bridge :
    (∀ {n : Nat} (f : (Fin n → Bool) → Bool) {p : ℝ}, 0 < p → p ≤ 1 →
      restrExpect p (fun ρ => (dlSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
        (dlSize f : ℝ) ^ rossmanGamma p ∧
      restrExpect p (fun ρ => (ac0LeafSizeDepth 2 (restrictEval f ρ) + 1 : ℝ)) ≤
        (ac0LeafSizeDepth 2 f + 1 : ℝ) ^ rossmanGamma (min (2 * p) 1) ∧
      restrExpect p (fun ρ => (ac0Gate1SizeGeneral (restrictEval f ρ) : ℝ)) ≤
        4 * (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / (2 * p)) + 2) ^ 2 *
          (ac0Gate1SizeGeneral f : ℝ) + 2) ∧
    (∀ {n k num den c : Nat} {ι : Type} [Fintype ι]
        {R : ι → PNP.ResKSwitchingCore.PartialRes n},
      PNP.SBISmallRestrictionCore.SBIRegular R k num den →
      num ^ c * 2 ≤ den ^ c →
      ∀ (Fs : List (PNP.ResKCoreAndHierarchy.ResKDNF n)),
        (∀ F ∈ Fs, PNP.ResKCoreAndHierarchy.isKDNF k F = true) →
        ∀ (Bad : ι → Prop) (s : Nat),
          Fs.length * Fintype.card ι + 2 ^ s * PNP.SBISmallRestrictionCore.cnt Bad <
            2 ^ s * Fintype.card ι →
          ∃ i, ¬ Bad i ∧ ∀ F ∈ Fs,
            PNP.SBISmallRestrictionCore.RepresentableBy F (R i)
              (PNP.SBISmallRestrictionSwitchingLemma.sbiHeight c k s)) ∧
    (∀ {n k num den c : Nat} {ι : Type} [Fintype ι]
        {R : ι → PNP.ResKSwitchingCore.PartialRes n},
      PNP.SBISmallRestrictionCore.SBIRegular R k num den →
      num ^ c * 2 ≤ den ^ c →
      ∀ {cnf : PNP.PigeonholeTreeResolution.CNF n}
        (π : PNP.ResKCoreAndHierarchy.ResKProof k cnf)
        (Bad : ι → Prop) (s : Nat),
        π.lineCount * Fintype.card ι + 2 ^ s * PNP.SBISmallRestrictionCore.cnt Bad <
          2 ^ s * Fintype.card ι →
        ∃ i, ¬ Bad i ∧
          ∃ δ : PNP.DAGResolutionWidthSize.DAGResProof
              (PNP.ResKSwitchingCore.applyResCNF (R i) cnf),
            δ.width ≤ max (PNP.DAGResolutionWidthSize.cnfWidth
              (PNP.ResKSwitchingCore.applyResCNF (R i) cnf))
              (3 * PNP.SBISmallRestrictionSwitchingLemma.sbiHeight c k s)) :=
  ⟨fun {_} f {_} hp0 hp1 => ⟨rossman21_theorem3_dl f hp0.le hp1,
      rossman21_corollary18_repaired f hp0.le hp1,
      (rossman21_lemma17_and_cor19_general f).2 hp0 hp1⟩,
   fun hreg hc Fs hFs Bad s hcount =>
     PNP.SBISmallRestrictionSwitchingLemma.sbi_exists_good_restriction
       hreg hc Fs hFs Bad s hcount,
   by
     intro _ _ _ _ _ _ _ _ hreg hc _ π Bad s hcount
     exact PNP.SBISmallRestrictionSwitchingLemma.sbi_resK_to_narrow_dagRes
       hreg hc π Bad s hcount⟩

/-! ## Section 3: Four Peano-Free Complexity-Barrier Bridges & Unconditional Atlas -/

/-- **Peano-Free Barrier Bridge 1 — Relativization & Algebrization (`AlgebrizationBarrier`):**
pairs Rossman (2021) decision-list & `AC⁰` shrinkage with Aaronson–Wigderson bidirectional
algebrization (`algebrization_prevents_p_eq_np_and_p_neq_np`). -/
theorem rossman21_relativization_algebrization_bridge :
    (∀ {n : Nat} (f : (Fin n → Bool) → Bool) {p : ℝ}, 0 ≤ p → p ≤ 1 →
      restrExpect p (fun ρ => (dlSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
        (dlSize f : ℝ) ^ rossmanGamma p ∧
      restrExpect p (fun ρ => (ac0LeafSizeDepth 2 (restrictEval f ρ) + 1 : ℝ)) ≤
        (ac0LeafSizeDepth 2 f + 1 : ℝ) ^ rossmanGamma (min (2 * p) 1)) ∧
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
          PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
      PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.SelfReduciblePSPACE.bstarQBF)
        (PNP.SelfReduciblePSPACE.qbfOracleSatBool PNP.SelfReduciblePSPACE.bstarQBF)) ∧
    ((PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool
              (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)))) :=
  ⟨fun {_} f {_} hp0 hp1 => ⟨rossman21_theorem3_dl f hp0 hp1, rossman21_corollary18_repaired f hp0 hp1⟩,
   PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.1,
   PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.1⟩

/-- **Peano-Free Barrier Bridge 2 — Razborov–Rudich Natural Proofs (`NaturalProofsBarrier`):**
pairs Rossman (2021) unconditional `Corollary 19` (`F_gen` & `F`) with the Razborov–Rudich
natural-proofs barrier (`razborov_rudich_natural_proofs_barrier`). -/
theorem rossman21_natural_proofs_bridge :
    (∀ {n : Nat} (f : (Fin n → Bool) → Bool) {p : ℝ}, 0 < p → p ≤ 1 →
      restrExpect p (fun ρ => (ac0Gate1SizeGeneral (restrictEval f ρ) : ℝ)) ≤
        4 * (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / (2 * p)) + 2) ^ 2 *
          (ac0Gate1SizeGeneral f : ℝ) + 2) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) :=
  ⟨fun {_} f {_} hp0 hp1 => (rossman21_lemma17_and_cor19_general f).2 hp0 hp1,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P⟩

/-- **Peano-Free Barrier Bridge 3 — Pich Bounded-Arithmetic Witnessing (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`):**
pairs Rossman (2021) `Lemma 17` and `Corollary 16` (`F_2`) with Pich's unconditional witnessing
contrast (`v0_vtc0_vnc1_unconditional_witnessing_contrast`). -/
theorem rossman21_pich_bounded_arithmetic_bridge :
    (∀ {n d : Nat}, 2 ≤ d → ∀ (f : (Fin n → Bool) → Bool),
      restrExpect (1 / 2) (fun ρ => (ac0LeafSizeDepth d (restrictEval f ρ) : ℝ)) ≤
        (ac0Gate1SizeDepth d f : ℝ) ∧
      restrExpect (1 / 2) (fun ρ => (ac0LeafSize (restrictEval f ρ) : ℝ)) ≤
        (ac0Gate1SizeGeneral f : ℝ)) ∧
    ((∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.V1Proof L Γ Δ)) ∧
     Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
       [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
     Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
       [.s0 (.neg PNP.SecondOrderBoundedArith.phpSigmaB0Form)]) ∧
     IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
       [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) :=
  ⟨fun hd2 f => ⟨(rossman21_lemma17 hd2 f).1, (rossman21_lemma17_and_cor19_general f).1⟩,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1⟩

/-- **Peano-Free Barrier Bridge 4 — Choice-Free Constructive Separations (`GrandBarrierSynthesis`):**
pairs Rossman (2021) Section 3.4 read-once optimality (`log₂(1 + p) ≤ γ(p)`) and `[R21-E5]`
sharpness (`27/32 < 1`) with `unconditional_constructive_separations_choice_free`. -/
theorem rossman21_choice_free_constructive_bridge :
    (∀ (k : Nat) {p : ℝ}, 0 ≤ p →
      restrExpect p (fun ρ : Restriction k => (dlSize (fun y => id (fillRestr ρ y)) : ℝ)) =
        (1 + p) ^ k ∧
      (1 + p) ^ k = (dlSize (id : (Fin k → Bool) → (Fin k → Bool)) : ℝ) ^ Real.logb 2 (1 + p)) ∧
    (∀ {k : Nat}, 1 ≤ k →
      (k : ℝ) * (1 / 2 : ℝ) * ((1 + 1 / 2 : ℝ) / 2) ^ (k - 1) ≤ 27 / 32) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨fun k {_} hp0 => let h := rossman21_section34_distinct_leaf_lower_bound k hp0; ⟨h.2.1, h.2.2.1⟩,
   fun hk => (r21_e5_half_clause_bound hk).1,
   unconditional_constructive_separations_choice_free.1⟩

/-- **Peano-Free Unconditional Rossman (2021) Shrinkage Atlas (`rossman21_unconditional_atlas`):**
unites without any Peano consistency hypothesis:
1. Complete `[R21-E1]`–`[R21-E8]` errata & repair ledger + four-pillar analytical panorama;
2. Live cross-paper bridges (`KS04` PTF, `Håstad98` `L*`, `Rossman19` criticality, `SBI` switching);
3. All four Peano-free complexity-barrier bridges. -/
theorem rossman21_unconditional_atlas :
    (∀ {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out) {p : ℝ}, 0 ≤ p → p ≤ 1 →
      restrExpect p (fun ρ => (dlSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
        (dlSize f : ℝ) ^ rossmanGamma p) ∧
    (∀ {n : Nat} (f : (Fin n → Bool) → Bool) {p : ℝ}, 0 ≤ p → p ≤ 1 →
      restrExpect p (fun ρ => (dnfSizeAC0 (fun y => f (fillRestr ρ y)) + 1 : ℝ)) ≤
        (dnfSizeAC0 f + 1 : ℝ) ^ rossmanGamma p ∧
      restrExpect p (fun ρ => (ac0LeafSizeDepth 2 (restrictEval f ρ) + 1 : ℝ)) ≤
        (ac0LeafSizeDepth 2 f + 1 : ℝ) ^ rossmanGamma (min (2 * p) 1)) ∧
    (∀ {n : Nat} (f : (Fin n → Bool) → Bool) {p : ℝ}, 0 < p → p ≤ 1 →
      restrExpect p (fun ρ => (ac0Gate1SizeGeneral (restrictEval f ρ) : ℝ)) ≤
        4 * (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / (2 * p)) + 2) ^ 2 *
          (ac0Gate1SizeGeneral f : ℝ) + 2) ∧
    (∀ {n : Nat} (L : DecisionList n Bool),
      PNP.KS04ChebyshevAndDecisionListPTFCore.IsPTF L.eval L.width) ∧
    ((PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f)) :=
  ⟨fun {_} {_} f {_} hp0 hp1 => rossman21_theorem3_dl f hp0 hp1,
   fun {_} f {_} hp0 hp1 =>
     ⟨rossman21_theorem3_dnfAC0 f hp0 hp1, rossman21_corollary18_repaired f hp0 hp1⟩,
   fun {_} f {_} hp0 hp1 => (rossman21_lemma17_and_cor19_general f).2 hp0 hp1,
   fun L => (decisionList_isPTF_of_width L).1,
   ⟨rossman21_relativization_algebrization_bridge.2.2.1,
    rossman21_natural_proofs_bridge.2,
    rossman21_pich_bounded_arithmetic_bridge.2.2.2.2.2.2,
    rossman21_choice_free_constructive_bridge.2.2⟩⟩

/-! ## Section 4: Isolated Peano Grand-Barrier Capstone & Concrete `decide` Witness -/

/-- **Isolated Peano-Consistency Grand-Barrier Capstone (`rossman21_peano_grand_barrier_capstone`):**
the *sole* theorem across all five Rossman (2021) modules carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional decision-
list, DNF, and `AC⁰` shrinkage atlas with the repository's four-barrier synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem rossman21_peano_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n : Nat} {Out : Type} (f : (Fin n → Bool) → Out) {p : ℝ}, 0 ≤ p → p ≤ 1 →
      restrExpect p (fun ρ => (dlSize (fun y => f (fillRestr ρ y)) : ℝ)) ≤
        (dlSize f : ℝ) ^ rossmanGamma p) ∧
    (∀ {n : Nat} (f : (Fin n → Bool) → Bool) {p : ℝ}, 0 < p → p ≤ 1 →
      restrExpect p (fun ρ => (ac0Gate1SizeGeneral (restrictEval f ρ) : ℝ)) ≤
        4 * (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / (2 * p)) + 2) ^ 2 *
          (ac0Gate1SizeGeneral f : ℝ) + 2) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have h1 := rossman21_unconditional_atlas
  have h4 := four_barrier_and_escape_route_synthesis
  exact ⟨h1.1, h1.2.2.1, h1.2.2.2.2.2.1,
    ⟨h4.1.1.1, h4.1.1.2.1, h4.1.1.2.2.1, h4.1.1.2.2.2.1, h4.1.1.2.2.2.2.1⟩⟩

/-- Concrete `decide` kernel witnesses exercising `Clause.eval`, `R21AC0Formula` depth/alternation/
`gate1Count`, and finite evaluation identities across the Rossman (2021) formalization. -/
theorem rossman21_atlas_decide_witness :
    (R21AC0Formula.gate (n := 6) true
      [.gate false [.lit 0 true, .lit 1 true],
       .gate false [.lit 2 true, .lit 3 true],
       .gate true [.lit 4 true, .lit 5 true]]).depth = 2 ∧
    (R21AC0Formula.gate (n := 6) true
      [.gate false [.lit 0 true, .lit 1 true],
       .gate false [.lit 2 true, .lit 3 true],
       .gate true [.lit 4 true, .lit 5 true]]).isAlternating = false ∧
    (R21AC0Formula.gate (n := 6) true
      [.gate false [.lit 0 true, .lit 1 true],
       .gate false [.lit 2 true, .lit 3 true],
       .gate true [.lit 4 true, .lit 5 true]]).gate1Count = 3 ∧
    (Clause.eval (n := 2) (fun _ => some true) ![true, true] = true) ∧
    (Clause.eval (n := 2) (fun _ => some true) ![true, false] = false) :=
  ⟨by simp, by simp, by simp [R21AC0Formula.allLits, R21AC0Formula.isLit], by decide, by decide⟩

end PNP.R21DecisionListDNFShrinkageAtlas
