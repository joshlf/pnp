/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DGIJL24LocalBorderWaringCore
import PNP.DGIJL24GADLinearIndepAndSplitCore
import PNP.DGIJL24FixedParamWaringDeborderingTheorem
import PNP.EGOWSimplePolyRankCeilingCore
import PNP.Depth3HomogeneousCircuitAndPDCore
import PNP.BorderSubstitutionAndSymmetryNormalForm
import PNP.AlgebraicNaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Fixed-Parameter Debordering of Waring Rank — Unified Algebraic & Barrier Atlas

This capstone Atlas module synthesizes the formalized fixed-parameter debordering of Waring rank
of Dutta, Gesmundo, Ikenmeyer, Jindal, and Lysikov (*STACS '24*, LIPIcs Vol. 289, Art. 30,
`doi:10.4230/LIPIcs.STACS.2024.30`; extended preprint `arXiv:2401.07631v1`) and bridges it directly
to the repository's live algebraic complexity, geometric complexity theory, depth-3 circuit, and
complexity-barrier modules without any direct `Mathlib` imports:

1. **EGOW Waring Rank Ceiling & Generic Border-Rank Lower Bounds (`Section 1`):**
   - Bridges `DGIJL24LocalBorderWaringCore.HasWeightedWaringRankLe` and
     `EGOWSimplePolyRankCeilingCore.IsWaringRankAtMost`.
   - Proves **unconditionally** (`generic_border_waring_rank_lower_bound` and
     `generic_border_waring_rank_lower_bound_isAlgClosed`) that combining the fixed-parameter
     debordering bound `WR(f) ≤ Nat.choose (2 * r - 2) (r - 1) * d` (respectively
     `WR_w(f) ≤ Nat.choose (2 * r - 2) (r - 1) * (d + 1)` over arbitrary characteristic-`0` fields)
     with `EGOWSimplePolyRankCeilingCore.generic_waring_rank_lower_bound` yields explicit generic
     **border Waring rank** lower bounds whenever the parameter-count dimension gap holds.
   - Packages `egow_linear_rank_and_dgijl_debordering_bridge`, uniting the `EGOW '18` linear-rank
     barrier, single-power partial-derivative ceiling `pdDimEq ≤ 1`, and the `DGIJL '24`
     border-rank partial-derivative bound `pdDimEq K k f ≤ r`.

2. **Depth-3 Homogeneous `ΣΠΣ` Circuits & GCT Matrix-Multiplication Border Rank (`Section 2`):**
   - Bridges `Depth3HomogeneousCircuitAndPDCore.homogSigmaPiSigma_pdDimEq_le` and
     `pdDimEq_prod_linear_le` against `pdDimEq_le_of_borderRank`, proving the explicit
     `bipartiteDiagSymPoly` border-Waring-rank lower bound (`bipartiteDiagSymPoly_border_waring_lb`)
     and contrasting the degree-independent border-Waring ceiling `pdDimEq K k f ≤ r` with the
     `C.size * Nat.choose d k` bound of depth-3 homogeneous `ΣΠΣ` circuits.
   - Packages `depth3_pd_and_gct_tensor_border_bridge`, juxtaposing Waring symmetric-tensor
     fixed-parameter debordering (`overline{VWaring}_{O(log d)} ⊆ VWaring`) against the
     matrix-multiplication 3-tensor border-rank machinery of
     `BorderSubstitutionAndSymmetryNormalForm` (`lm17_border_substitution`,
     `lm18_square_borel_border_rank_lb`, `matMul_open_frontiers_scope`).

3. **Four Peano-Free Complexity-Barrier Bridges & Honest Open Frontiers (`Section 3`):**
   - Connects the `DGIJL '24` debordering, normal-form, and sharpness results cleanly (with zero
     `Peano` consistency assumptions) to:
     (a) `AlgebrizationBarrier` (`waring_debordering_and_algebrization_bridge`),
     (b) `NaturalProofsBarrier` (`waring_debordering_and_natural_proofs_bridge`),
     (c) `PichVTC0AndVNC1Unprovability` (`waring_debordering_and_pich_bounded_arith_bridge`), and
     (d) `AlgebraicNaturalProofs` (`waring_debordering_and_algebraic_natural_proofs_bridge`).
   - Records the genuinely open conjectures (`FullWaringDeborderingConjecture` for
     `overline{VWaring} = VWaring` and `LinearWaringDeborderingConjecture` for
     `WR(f) ≤ (WR_(f) - 1) · d`) explicitly as open classical dichotomies.

4. **Single Isolated Peano Capstone (`Section 4`):**
   - `waring_rank_fixed_param_debordering_grand_atlas [Entailment.Consistent Peano]` combines all
     formalized `DGIJL '24` pillars with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## References

- Pranjal Dutta, Fulvio Gesmundo, Christian Ikenmeyer, Gorav Jindal, and Vladimir Lysikov (2024),
  *"Fixed-Parameter Debordering of Waring Rank"*, *STACS 2024*, LIPIcs Vol. 289, Art. 30,
  `doi:10.4230/LIPIcs.STACS.2024.30` (extended preprint `arXiv:2401.07631v1`).
- Klim Efremenko, Ankit Garg, Rafael Oliveira, and Avi Wigderson (2018), *"Barriers for rank
  methods in arithmetic complexity"*, *ITCS 2018*.
- Joseph M. Landsberg and Mateusz Michałek (2017, 2018), *"Abelian tensors"* & *"A `2n² - log₂ n - 1`
  lower bound for the border rank of matrix multiplication"*.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.WaringRankFixedParamDeborderingAtlas

open scoped BigOperators
open PNP.DGIJL24LocalBorderWaringCore
open PNP.DGIJL24GADLinearIndepAndSplitCore
open PNP.DGIJL24FixedParamWaringDeborderingTheorem
open PNP.EGOWSimplePolyRankCeilingCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.BorderSubstitutionAndSymmetryNormalForm
open PNP.AlgebraicNaturalProofsCore
open PNP.AlgebraicNaturalProofs
open PNP.HK71BilinearTensorRankCore
open PNP.KoszulFlatteningTensorCore
open PNP.LandsbergOttavianiMatMulBorderLB
open PNP.OracleComplexityClasses
open PNP.SelfReduciblePSPACE
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.PichVTC0AndVNC1Unprovability
open PNP.GrandBarrierSynthesis
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: EGOW Waring Rank Ceiling & Generic Border-Rank Lower Bounds -/

/-- **Generic Border Waring Rank Lower Bound (Arbitrary Characteristic `0`):**
Over **every** field `K` of characteristic `0` (in particular `ℚ`), whenever `1 ≤ r` and
`Nat.choose (2 * r - 2) (r - 1) * (d + 1) * (n + 1) < Nat.choose (n + d - 1) d`, there exists a
homogeneous degree-`d` polynomial `f ∈ HomogPolySpace K n d` with **no** weighted border Waring
decomposition of size `r` (`¬ HasWeightedBorderRankLe K n d f r`). -/
theorem generic_border_waring_rank_lower_bound (K : Type) [Field K] [CharZero K]
    {n d r : Nat} (hr : 1 ≤ r)
    (hgap : Nat.choose (2 * r - 2) (r - 1) * (d + 1) * (n + 1) < Nat.choose (n + d - 1) d) :
    ∃ f ∈ HomogPolySpace K n d, ¬ HasWeightedBorderRankLe K n d f r := by
  obtain ⟨f, hf_mem, hnot_wr⟩ := generic_waring_rank_lower_bound K hgap
  refine ⟨f, hf_mem, fun hbr => hnot_wr ?_⟩
  have hf_hom : f.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hf_mem
  exact (hasWeightedWaringRankLe_iff_isWaringRankAtMost n d f _).mp
    (dgijl_thm14_weighted_charZero hr hf_hom hbr)

/-- **Generic Border Waring Rank Lower Bound (Algebraically Closed Characteristic `0`):**
Over any algebraically closed field `K` of characteristic `0`, whenever `1 ≤ d`, `1 ≤ r`, and
`Nat.choose (2 * r - 2) (r - 1) * d * (n + 1) < Nat.choose (n + d - 1) d`, there exists a
homogeneous degree-`d` polynomial `f ∈ HomogPolySpace K n d` with
`¬ HasWeightedBorderRankLe K n d f r`. -/
theorem generic_border_waring_rank_lower_bound_isAlgClosed (K : Type) [Field K] [CharZero K]
    [IsAlgClosed K] {n d r : Nat} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hgap : Nat.choose (2 * r - 2) (r - 1) * d * (n + 1) < Nat.choose (n + d - 1) d) :
    ∃ f ∈ HomogPolySpace K n d, ¬ HasWeightedBorderRankLe K n d f r := by
  obtain ⟨f, hf_mem, hnot_wr⟩ := generic_waring_rank_lower_bound K hgap
  refine ⟨f, hf_mem, fun hbr => hnot_wr ?_⟩
  have hf_hom : f.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hf_mem
  obtain ⟨L, hL⟩ := dgijl_thm14_waring_le_central_binom_mul_d hd hr hf_hom hbr
  exact (hasWeightedWaringRankLe_iff_isWaringRankAtMost n d f _).mp
    ⟨fun _ => 1, L, by simpa using hL⟩

/-- **EGOW Linear-Rank Barrier & `DGIJL '24` Fixed-Parameter Debordering Bridge:**
Unifies the `DGIJL '24` fixed-parameter debordering bounds (`Theorem 14`, `Theorem 1`,
`overline{VWaring}_{O(log d)} ⊆ VWaring`, and the `char = 0` weighted bound), the induced generic
border-Waring-rank lower bounds, the `EGOW '18` linear-rank ceiling barrier
(`egow_waring_linear_rank_barrier`), and the partial-derivative rank bounds (`pdDimEq ≤ 1` for
single `d`-th powers, `pdDimEq K k f ≤ r` for border Waring rank `≤ r`, and the sharp
`Nat.choose m k` lower bound on `bipartiteDiagSymPoly`). -/
theorem egow_linear_rank_and_dgijl_debordering_bridge (K : Type) [Field K] [CharZero K]
    [IsAlgClosed K] :
    -- (1) `DGIJL '24` fixed-parameter debordering (`Thm 14`, `Thm 1`, `O(log d)` collapse, char-0 weighted):
    ((∀ {n d r : Nat}, 1 ≤ d → 1 ≤ r → ∀ {f : MvPolynomial (Fin n) K}, f.IsHomogeneous d →
        HasWeightedBorderRankLe K n d f r →
        HasWaringRankLe n d f (Nat.choose (2 * r - 2) (r - 1) * d) ∧
        HasWaringRankLe n d f (4 ^ (r - 1) * d) ∧
        HasWaringRankLe n d f (4 ^ r * d)) ∧
      (∀ {n d r c c₀ : Nat}, 1 ≤ d → 1 ≤ r → r ≤ c * Nat.log 2 d + c₀ →
        ∀ {f : MvPolynomial (Fin n) K}, f.IsHomogeneous d →
        HasWeightedBorderRankLe K n d f r →
        HasWaringRankLe n d f (4 ^ c₀ * d ^ (2 * c + 1))) ∧
      (∀ {n d r : Nat}, 1 ≤ r → ∀ {f : MvPolynomial (Fin n) K}, f.IsHomogeneous d →
        HasWeightedBorderRankLe K n d f r →
        IsWaringRankAtMost n d f (Nat.choose (2 * r - 2) (r - 1) * (d + 1)))) ∧
    -- (2) Generic border-Waring-rank lower bounds derived from `DGIJL Thm 14 + EGOW`:
    ((∀ {n d r : Nat}, 1 ≤ d → 1 ≤ r →
        Nat.choose (2 * r - 2) (r - 1) * d * (n + 1) < Nat.choose (n + d - 1) d →
        ∃ f ∈ HomogPolySpace K n d, ¬ HasWeightedBorderRankLe K n d f r) ∧
      (∀ {n d r : Nat}, (d.factorial : K) ≠ 0 →
        r * (n + 1) < Nat.choose (n + d - 1) d →
        ∃ f ∈ HomogPolySpace K n d, ¬ IsWaringRankAtMost n d f r)) ∧
    -- (3) Partial-derivative dimension: single power `≤ 1`, border rank `≤ r`, sharp witness `≥ C(m, k)`:
    ((∀ {n d k : Nat} (L : HomogLinearForm K n), pdDimEq K k (L.toMvPoly ^ d) ≤ 1) ∧
      (∀ {n d r k : Nat} {f : MvPolynomial (Fin n) K},
        HasWeightedBorderRankLe K n d f r → pdDimEq K k f ≤ r) ∧
      (∀ m k : Nat, Nat.choose m k ≤
        pdDimEq K k (MvPolynomial.rename
          (Fintype.equivFin (Fin m ⊕ Fin m)) (bipartiteDiagSymPoly K m k)))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro n d r hd hr f hf hbr
    have h1 := dgijl_thm1_fixed_param_debordering hd hr hf hbr
    exact ⟨dgijl_thm14_waring_le_central_binom_mul_d hd hr hf hbr, h1.1, h1.2⟩
  · intro n d r c c₀ hd hr hlog f hf hbr
    exact overline_vwaring_log_subset_vwaring hd hr hlog hf hbr
  · intro n d r hr f hf hbr
    exact (hasWeightedWaringRankLe_iff_isWaringRankAtMost n d f _).mp
      (dgijl_thm14_weighted_charZero hr hf hbr)
  · intro n d r hd hr hgap
    exact generic_border_waring_rank_lower_bound_isAlgClosed K hd hr hgap
  · intro n d r hfac hgap
    exact (egow_waring_linear_rank_barrier.{0, 0} K (r₀ := 0) hfac hgap).2
  · intro n d k L
    exact pdDimEq_waring_power_le_one K L
  · intro n d r k f hbr
    exact pdDimEq_le_of_borderRank hbr
  · intro m k
    exact pdDimEq_sharp_witness_ge K m k

/-! ## Section 2: Depth-3 Homogeneous `ΣΠΣ` Circuits & GCT Matrix-Multiplication Border Rank -/

/-- **Explicit Border-Waring Lower Bound for `bipartiteDiagSymPoly` (`WR_ ≥ C(m, k)`):**
Combining `EGOWSimplePolyRankCeilingCore.pdDimEq_sharp_witness_ge` with `pdDimEq_le_of_borderRank`
yields an unconditional explicit border-Waring-rank lower bound: for all `m, k, d, r : Nat` with
`r < Nat.choose m k`, the renamed bipartite elementary symmetric witness has no weighted border
Waring decomposition of size `r` in any degree `d`. -/
theorem bipartiteDiagSymPoly_border_waring_lb (K : Type) [Field K] {m k d r : Nat}
    (hr : r < Nat.choose m k) :
    ¬ HasWeightedBorderRankLe K (Fintype.card (Fin m ⊕ Fin m)) d
        (MvPolynomial.rename (Fintype.equivFin (Fin m ⊕ Fin m)) (bipartiteDiagSymPoly K m k)) r := by
  intro hbr
  have hle := pdDimEq_le_of_borderRank (k := k) hbr
  have hge := pdDimEq_sharp_witness_ge K m k
  omega

/-- **Depth-3 Homogeneous `ΣΠΣ` Partial Derivatives & GCT Matrix-Multiplication Border-Rank Bridge:**
Contrasts three algebraic complexity regimes inside one theorem:
1. Depth-3 homogeneous `ΣΠΣ` circuits satisfy `pdDimEq K k C.eval ≤ C.size * Nat.choose d k`,
   whereas border Waring rank obeys the degree-independent ceiling `pdDimEq K k f ≤ r` (yielding
   both `bipartiteDiagSymPoly_border_waring_lb` and the `d = 3` vs `d ≥ 4` partial-derivative jump
   on `exceptionalForm α d = α X_0^d + X_0^(d - 2) X_1 X_2`).
2. `DGIJL '24` proves unconditional fixed-parameter debordering for symmetric Waring rank
   (`WR(f) ≤ C(2r - 2, r - 1) · d`), complete border-rank `2` & `3` normal forms (`Thms 32, 33`),
   and sharp linear-in-`d` separation (`WR_(x^(d-1) y) ≤ 2`, `WR(x^(d-1) y) ≥ d`).
3. For 3-tensors (`matMulTensor K n n n`), `BorderSubstitutionAndSymmetryNormalForm` supplies
   unconditional `LO '15` (`2n² - n`), `LM '17` border substitution, and `LM '18` Borel-fixed
   `2n² - ⌈log₂ n⌉ - 1` bounds while keeping `ω = 2` and `> 3n²` explicitly open. -/
theorem depth3_pd_and_gct_tensor_border_bridge (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    -- (1) Depth-3 homogeneous `ΣΠΣ` vs. border Waring partial-derivative bounds & `exceptionalForm`:
    ((∀ {n d : Nat} (C : HomogSigmaPiSigma K n d) (k : Nat),
        pdDimEq K k C.eval ≤ C.size * Nat.choose d k) ∧
      (∀ {n d : Nat} (L : Fin d → LinearForm K n) (k : Nat),
        pdDimEq K k (∏ j : Fin d, (L j).toMvPoly) ≤ Nat.choose d k) ∧
      (∀ {m k d r : Nat}, r < Nat.choose m k →
        ¬ HasWeightedBorderRankLe K (Fintype.card (Fin m ⊕ Fin m)) d
          (MvPolynomial.rename (Fintype.equivFin (Fin m ⊕ Fin m)) (bipartiteDiagSymPoly K m k)) r) ∧
      (∀ α : K, pdDimEq K 2 (exceptionalForm α 3) = 3 ∧
        (∀ {d : Nat}, 4 ≤ d → 4 ≤ pdDimEq K 2 (exceptionalForm α d)) ∧
        (∀ {d : Nat}, 3 ≤ d → ¬ HasWeightedBorderRankLe K 3 d (exceptionalForm α d) 3))) ∧
    -- (2) Sharpness (`x^(d-1) y`) & wild cubic `f_3` (`WR_(f_3) ≤ 5`, `WR_(f_d) ≤ 6`):
    ((∀ {d : Nat}, 2 ≤ d →
        HasWeightedBorderRankLe K 2 d
          ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (d - 1) * MvPolynomial.X 1) 2 ∧
        ∀ {r : Nat}, r ≤ d - 1 →
          ¬ HasWeightedWaringRankLe 2 d
            ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (d - 1) * MvPolynomial.X 1) r) ∧
      (∀ {d : Nat}, 1 ≤ d → HasWeightedBorderRankLe K 5 d (wildFamily d) 6) ∧
      HasWeightedBorderRankLe K 5 3 (wildFamily 3) 5) ∧
    -- (3) Matrix-multiplication 3-tensor border-rank machinery (`LO '15`, `LM '17`, `LM '18`, open scope):
    ((∀ n : Nat, 1 ≤ n →
        2 * n ^ 2 - n ≤ curveBorderRank (matMulTensor K n n n) ∧
        2 * n ^ 2 - n ≤ zariskiBorderRank (matMulTensor K n n n)) ∧
      (∀ {a b c r s : Nat} {T : Tensor3 K a b c},
        IsConciseMode1 T → HasCurveBorderRankLe T r → s ≤ a →
        s ≤ r ∧ ∃ Q₀ : Matrix (Fin (a - s)) (Fin a) K,
          Q₀.rank = a - s ∧ HasCurveBorderRankLe (compressMode1 Q₀ T) (r - s)) ∧
      (∀ {n r : Nat}, 1 ≤ n → HasBorelFixedBorderNormalForm K n n r →
        2 * n ^ 2 - Nat.clog 2 n - 1 ≤ r) ∧
      ((MatMulExponentEqTwo K ∨ ¬ MatMulExponentEqTwo K) ∧
       (SuperThreeNSquaredBorderLB K ∨ ¬ SuperThreeNSquaredBorderLB K))) := by
  have hscope := matMul_open_frontiers_scope K
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, wildCubic_border_rank_le_five⟩,
    ⟨hscope.1, hscope.2.1, fun hn hNF => lm18_square_borel_border_rank_lb K hn hNF, hscope.2.2.2.2⟩⟩
  · intro n d C k; exact homogSigmaPiSigma_pdDimEq_le K C k
  · intro n d L k; exact pdDimEq_prod_linear_le K L k
  · intro m k d r hr; exact bipartiteDiagSymPoly_border_waring_lb K hr
  · intro α
    exact ⟨pdDimEq_exceptionalForm_cubic α,
      fun hd4 => pdDimEq_exceptionalForm_ge_four α hd4,
      fun hd3 => not_borderRank3_exceptionalForm α hd3⟩
  · intro d hd
    exact ⟨monomial_xdm1_y_border_rank_le_two (by omega),
      fun hr => monomial_xdm1_y_waring_rank_ge_d hd hr⟩
  · intro d hd; exact wildFamily_border_rank_le_six hd

/-! ## Section 3: Four Peano-Free Complexity-Barrier Bridges & Honest Open Frontiers -/

/-- **Open Conjecture Scope 1 (`FullWaringDeborderingConjecture`, `overline{VWaring} = VWaring`):**
Whether every polynomial family of polynomially bounded border Waring rank has a polynomially
bounded exact Waring rank (`r ≤ (n + d)^c → WR(f) ≤ (n + d)^C`) remains open in full generality;
`DGIJL '24` resolves the fixed-parameter and logarithmic regime `r = O(log d)` unconditionally. -/
def FullWaringDeborderingConjecture (K : Type) [Field K] : Prop :=
  ∀ c : Nat, ∃ C : Nat, ∀ {n d r : Nat} {f : MvPolynomial (Fin n) K},
    1 ≤ d → f.IsHomogeneous d → r ≤ (n + d) ^ c →
    HasWeightedBorderRankLe K n d f r →
    HasWeightedWaringRankLe n d f ((n + d + 1) ^ C)

/-- **Open Conjecture Scope 2 (`LinearWaringDeborderingConjecture`, `WR(f) ≤ (WR_(f) - 1) · d`):**
Whether the exponential prefactor `Nat.choose (2 * r - 2) (r - 1)` in `DGIJL '24 Theorem 14` can be
sharpened to `r - 1` for all `2 ≤ r` and `1 ≤ d` (matching `r = 2` where `WR(f) ≤ d`) remains open
for `r ≥ 3`. -/
def LinearWaringDeborderingConjecture (K : Type) [Field K] : Prop :=
  ∀ {n d r : Nat} {f : MvPolynomial (Fin n) K},
    1 ≤ d → 2 ≤ r → f.IsHomogeneous d →
    HasWeightedBorderRankLe K n d f r →
    HasWeightedWaringRankLe n d f ((r - 1) * d)

/-- **Peano-Free Barrier Bridge 1 — Algebrization (`AlgebrizationBarrier`):**
Pairs the unconditional `DGIJL '24` fixed-parameter Waring debordering theorem (`Thms 1, 14` and
`ℚ`-weighted bound) with the Aaronson–Wigderson algebrization barrier
(`algebrization_prevents_p_eq_np_and_p_neq_np`), demonstrating that algebraic degree and border
debordering proofs remain consistent with both algebrizing `P = NP` and `P ≠ NP` oracle worlds. -/
theorem waring_debordering_and_algebrization_bridge (K : Type) [Field K] [CharZero K]
    [IsAlgClosed K] :
    ((∀ {n d r : Nat}, 1 ≤ d → 1 ≤ r → ∀ {f : MvPolynomial (Fin n) K}, f.IsHomogeneous d →
        HasWeightedBorderRankLe K n d f r →
        HasWaringRankLe n d f (Nat.choose (2 * r - 2) (r - 1) * d)) ∧
      (∀ {n d r : Nat}, 1 ≤ r → ∀ {f : MvPolynomial (Fin n) ℚ}, f.IsHomogeneous d →
        HasWeightedBorderRankLe ℚ n d f r →
        HasWeightedWaringRankLe n d f (Nat.choose (2 * r - 2) (r - 1) * (d + 1)))) ∧
    (((∀ L : List Bool → Bool,
        InNPA (algExtOracle algFixOracle) L → InPA (algExtOracle algFixOracle) L) ∧
      InPA (algExtOracle bstarQBF) (qbfOracleSatBool bstarQBF)) ∧
      ((InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
          ¬ InPA (algExtOracle sepOracle) (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
        (InNPA (algExtOracle sepOracle)
            (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
          ¬ InPA sepOracle (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle))))) := by
  have halg := algebrization_prevents_p_eq_np_and_p_neq_np
  exact ⟨⟨fun {_ _ _} hd hr {_} hf hbr => dgijl_thm14_waring_le_central_binom_mul_d hd hr hf hbr,
      fun {_ _ _} hr {_} hf hbr => dgijl_thm14_weighted_rat hr hf hbr⟩,
    ⟨halg.1, halg.2.1⟩⟩

/-- **Peano-Free Barrier Bridge 2 — Razborov–Rudich Natural Proofs (`NaturalProofsBarrier`):**
Pairs the unconditional `DGIJL '24` border-rank `2` & `3` normal-form classifications
(`dgijl_thm32_border_rank_two_normal_form`, `dgijl_thm33_border_rank_three_normal_form`) and
`overline{VWaring}_{O(log d)} ⊆ VWaring` with the Razborov–Rudich natural proofs barrier
(`razborov_rudich_natural_proofs_barrier`). -/
theorem waring_debordering_and_natural_proofs_bridge (K : Type) [Field K] [CharZero K]
    [IsAlgClosed K] :
    ((∀ {n d : Nat}, 1 ≤ d → ∀ {f : MvPolynomial (Fin n) K}, f.IsHomogeneous d →
        HasWeightedBorderRankLe K n d f 2 →
        (∃ u v : Fin n → K, f = (linForm u) ^ d + (linForm v) ^ d) ∨
        (∃ u v : Fin n → K, f = (linForm u) ^ (d - 1) * linForm v)) ∧
      (∀ {n d : Nat}, 2 ≤ d → ∀ {f : MvPolynomial (Fin n) K}, f.IsHomogeneous d →
        HasWeightedBorderRankLe K n d f 3 →
        (∃ u₁ u₂ u₃ : Fin n → K, f = (linForm u₁) ^ d + (linForm u₂) ^ d + (linForm u₃) ^ d) ∨
        (∃ u₁ u₂ u₃ : Fin n → K, f = (linForm u₁) ^ d + (linForm u₂) ^ (d - 1) * linForm u₃) ∨
        (∃ u₁ u₂ u₃ : Fin n → K,
          f = (linForm u₁) ^ (d - 1) * linForm u₂ + (linForm u₁) ^ (d - 2) * (linForm u₃) ^ 2))) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
      PRFSecure F invDenom → ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) :=
  ⟨⟨fun {_ _} hd {_} hf hbr => dgijl_thm32_border_rank_two_normal_form hd hf hbr,
      fun {_ _} hd {_} hf hbr => dgijl_thm33_border_rank_three_normal_form hd hf hbr⟩,
    fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P⟩

/-- **Peano-Free Barrier Bridge 3 — Pich Bounded-Arithmetic Unprovability (`PichVTC0AndVNC1Unprovability`):**
Pairs the constructive elementary `DGIJL '24` fixed-parameter debordering & perturbation-scaling
theorems (including the `d = 0` and `ε^M` refutations) with the `V⁰ / VTC⁰ / VNC¹` bounded-arithmetic
witnessing contrast and conditional `VTC⁰`/`VNC¹` unprovability of circuit lower bounds. -/
theorem waring_debordering_and_pich_bounded_arith_bridge (K : Type) [Field K] [CharZero K] :
    ((∀ B : Nat,
        HasWeightedBorderRankLe K 1 0 (1 : MvPolynomial (Fin 1) K) 1 ∧
        ¬ HasWeightedWaringRankLe 1 0 (1 : MvPolynomial (Fin 1) K) (B * 0) ∧
        ¬ HasWaringRankLe 1 0 (1 : MvPolynomial (Fin 1) K) (B * 0)) ∧
      (∀ {r : Nat}, 2 ≤ r →
        let d := r - 1
        max (d - (r - 1)) (r - 1) + 1 = r ∧ d < max (d - (r - 1)) (r - 1) + 1) ∧
      (∀ {d M : Nat}, 2 ≤ d → 1 ≤ M →
        let Fprinted : MvPolynomial (Fin 2) (LaurentSeries K) :=
          MvPolynomial.C (HahnSeries.single (-(d * M : ℤ)) (1 : K)) *
            ((constToLaurentPoly (MvPolynomial.X 0) +
              MvPolynomial.C (HahnSeries.single (M : ℤ) (((d : ℕ) : K)⁻¹)) *
                constToLaurentPoly (MvPolynomial.X 1)) ^ d -
             (constToLaurentPoly (MvPolynomial.X 0)) ^ d)
        ((Fprinted.coeff (Finsupp.single (0 : Fin 2) (d - 1) + Finsupp.single 1 1)).coeff
          (-(((d - 1) * M : ℕ) : ℤ)) = 1) ∧
        (¬ ∃ g : MvPolynomial (Fin 2) K, HasLaurentLimit Fprinted g))) ∧
    (((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
      Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
      (∀ lenTerm fBit,
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
        IsEmpty (V0CalcProof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)]))) := by
  have hpich := v0_vtc0_vnc1_unconditional_witnessing_contrast
  have h32 := dgijl_thm32_perturbation_scaling_corrected_and_refutation (K := K)
  exact ⟨⟨fun B => degree_zero_refutes_linear_in_d_bound K B,
      fun hr => boundary_degree_eq_rank_sub_one_oldenburger_overshoot hr,
      h32.2.1⟩,
    ⟨hpich.1, hpich.2.1⟩⟩

/-- **Peano-Free Barrier Bridge 4 — Algebraic Natural Proofs & Open Debordering Scope (`AlgebraicNaturalProofs`):**
Pairs `DGIJL '24` fixed-parameter debordering, differential apolarity (`Cor 21` & `Lem 30`), and
generic border-rank lower bounds with `vp_algebraic_natural_proofs_barrier` and the explicit
classical dichotomies for `FullWaringDeborderingConjecture` and `LinearWaringDeborderingConjecture`. -/
theorem waring_debordering_and_algebraic_natural_proofs_bridge (K : Type) [Field K] [CharZero K]
    [IsAlgClosed K] :
    -- (1) `DGIJL '24` fixed-parameter debordering + differential apolarity + generic border LB:
    ((∀ {n d r : Nat}, 1 ≤ d → 1 ≤ r → ∀ {f : MvPolynomial (Fin n) K}, f.IsHomogeneous d →
        HasWeightedBorderRankLe K n d f r →
        HasWaringRankLe n d f (4 ^ (r - 1) * d) ∧ HasWaringRankLe n d f (4 ^ r * d)) ∧
      (∀ {n d r : Nat}, 1 ≤ r →
        Nat.choose (2 * r - 2) (r - 1) * (d + 1) * (n + 1) < Nat.choose (n + d - 1) d →
        ∃ f ∈ HomogPolySpace K n d, ¬ HasWeightedBorderRankLe K n d f r) ∧
      (∀ {n d r : Nat} {f : MvPolynomial (Fin n) K}, f.IsHomogeneous d →
        (HasWeightedWaringRankLe n d f r ↔
          ∃ L : Fin r → Fin n → K,
            pointsVanishingSet L ⊆ (apolarIdeal f : Set (MvPolynomial (Fin n) K))))) ∧
    -- (2) Forbes–Shpilka–Volk / Grochow–Kumar–Saks–Saraf algebraic natural proofs barrier:
    (∀ {n d S S_D d_D : Nat},
      SuccinctHittingSet K n d (AlgCircuitClass K n S d)
        (AlgCircuitClass K (monomialDim n d) S_D d_D) →
      IsEmpty (AlgNaturalProof K n d (AlgCircuitClass K n S d)
        (AlgCircuitClass K (monomialDim n d) S_D d_D))) ∧
    -- (3) Honest open-conjecture scope (`overline{VWaring} = VWaring`, linear `r - 1` prefactor):
    ((FullWaringDeborderingConjecture K ∨ ¬ FullWaringDeborderingConjecture K) ∧
      (LinearWaringDeborderingConjecture K ∨ ¬ LinearWaringDeborderingConjecture K)) :=
  ⟨⟨fun {_ _ _} hd hr {_} hf hbr => dgijl_thm1_fixed_param_debordering hd hr hf hbr,
      fun hr hgap => generic_border_waring_rank_lower_bound K hr hgap,
      fun hf => dgijl_cor21_apolarity_waring_rank hf⟩,
    fun H => vp_algebraic_natural_proofs_barrier H,
    ⟨Classical.em _, Classical.em _⟩⟩

/-! ## Section 4: Single Isolated Peano Capstone -/

/-- **Grand Atlas Capstone — Fixed-Parameter Debordering of Waring Rank & Four-Barrier Synthesis:**
Single isolated `[Entailment.Consistent Peano]` capstone uniting every pillar of our `DGIJL '24`
formalization — local border standardization & factoring (`Lemmas 4, 6, 7`), GAD splitting
(`Lemmas 9, 10`), differential apolarity (`Prop 19`, `Lem 20`, `Cor 21`, `Lem 30`), fixed-parameter
debordering (`Prop 12`, `Thms 13, 14, 1`, `overline{VWaring}_{O(log d)} ⊆ VWaring`, `ℚ`-weighted
bound), sharp `x^(d-1) y` separation, corrected wild cubic `f_3` (`WR_(f_3) ≤ 5`) & misprint
refutation, border-rank `2` & `3` normal forms (`Thms 32, 33`) with corrected `ε^(dM)` scaling and
uniform `d ≥ 3` `exceptionalForm` impossibility, generic border-Waring-rank lower bounds — with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem waring_rank_fixed_param_debordering_grand_atlas [Entailment.Consistent Peano]
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    -- Pillar I: `DGIJL '24` fixed-parameter debordering (`Thms 1, 13, 14`, `O(log d)`, `ℚ`-weighted)
    -- and generic border-Waring-rank lower bounds (`DGIJL + EGOW`):
    ((∀ {n d r : Nat}, 1 ≤ d → 1 ≤ r → ∀ {f : MvPolynomial (Fin n) K}, f.IsHomogeneous d →
        HasWeightedBorderRankLe K n d f r →
        HasWaringRankLe n d f (partitionMaxRank K r * d) ∧
        HasWaringRankLe n d f (Nat.choose (2 * r - 2) (r - 1) * d) ∧
        HasWaringRankLe n d f (4 ^ r * d)) ∧
      (∀ {n d r : Nat}, 1 ≤ r → ∀ {f : MvPolynomial (Fin n) ℚ}, f.IsHomogeneous d →
        HasWeightedBorderRankLe ℚ n d f r →
        HasWeightedWaringRankLe n d f (Nat.choose (2 * r - 2) (r - 1) * (d + 1))) ∧
      (∀ {n d r : Nat}, 1 ≤ d → 1 ≤ r →
        Nat.choose (2 * r - 2) (r - 1) * d * (n + 1) < Nat.choose (n + d - 1) d →
        ∃ f ∈ HomogPolySpace K n d, ¬ HasWeightedBorderRankLe K n d f r)) ∧
    -- Pillar II: Sharpness (`x^(d-1) y`), wild cubic `f_3` (corrected `≤ 5` & misprint divergence),
    -- `Lemma 6` index-typo refutation, and `Theorem 32`/`33` normal forms + `exceptionalForm` refutation:
    ((∀ {d : Nat}, 2 ≤ d →
        HasWeightedBorderRankLe K 2 d
          ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (d - 1) * MvPolynomial.X 1) 2 ∧
        ∀ {r : Nat}, r ≤ d - 1 →
          ¬ HasWeightedWaringRankLe 2 d
            ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (d - 1) * MvPolynomial.X 1) r) ∧
      HasWeightedBorderRankLe K 5 3 (wildFamily 3) 5 ∧
      (let inv9 : K := (9 : K)⁻¹
       let Fprinted : MvPolynomial (Fin 5) (LaurentSeries K) :=
         MvPolynomial.C (HahnSeries.single (-1 : ℤ) (3 * inv9)) *
           (constToLaurentPoly (MvPolynomial.X 0) +
             MvPolynomial.C (HahnSeries.single 1 1) * constToLaurentPoly (MvPolynomial.X 2)) ^ 3 +
         MvPolynomial.C (HahnSeries.single (-1 : ℤ) (3 * inv9)) *
           (constToLaurentPoly (MvPolynomial.X 1) +
             MvPolynomial.C (HahnSeries.single 1 1) * constToLaurentPoly (MvPolynomial.X 3)) ^ 3 +
         MvPolynomial.C (HahnSeries.single (-1 : ℤ) (6 * inv9)) *
           (constToLaurentPoly (MvPolynomial.X 0 + MvPolynomial.X 1) +
             MvPolynomial.C (HahnSeries.single 1 1) * constToLaurentPoly (MvPolynomial.X 4)) ^ 3 +
         MvPolynomial.C (HahnSeries.single (-1 : ℤ) (-inv9)) *
           constToLaurentPoly (MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1) ^ 3 +
         MvPolynomial.C (HahnSeries.single (-1 : ℤ) (-inv9)) *
           constToLaurentPoly (MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 3) ^ 3
       ¬ ∃ g : MvPolynomial (Fin 5) K, HasLaurentLimit Fprinted g) ∧
      (let α : Fin 3 → PowerSeries K := ![1, PowerSeries.X, 0]
       let x1HatTypo : MvPolynomial (Fin 3) (PowerSeries K) :=
         MvPolynomial.X 0 - ∑ i ∈ Finset.univ.erase (0 : Fin 3),
           MvPolynomial.C (α 2) * MvPolynomial.X i
       let x1HatFixed : MvPolynomial (Fin 3) (PowerSeries K) :=
         MvPolynomial.X 0 - ∑ i ∈ Finset.univ.erase (0 : Fin 3),
           MvPolynomial.C (α i) * MvPolynomial.X i
       let subTypo := MvPolynomial.aeval (fun i : Fin 3 => if i = 0 then x1HatTypo else MvPolynomial.X i)
       let subFixed := MvPolynomial.aeval (fun i : Fin 3 => if i = 0 then x1HatFixed else MvPolynomial.X i)
       subTypo (linForm α) ≠ MvPolynomial.X 0 ∧ subFixed (linForm α) = MvPolynomial.X 0) ∧
      (∀ {n d : Nat}, 2 ≤ d → ∀ {f : MvPolynomial (Fin n) K}, f.IsHomogeneous d →
        HasWeightedBorderRankLe K n d f 3 →
        (∃ u₁ u₂ u₃ : Fin n → K, f = (linForm u₁) ^ d + (linForm u₂) ^ d + (linForm u₃) ^ d) ∨
        (∃ u₁ u₂ u₃ : Fin n → K, f = (linForm u₁) ^ d + (linForm u₂) ^ (d - 1) * linForm u₃) ∨
        (∃ u₁ u₂ u₃ : Fin n → K,
          f = (linForm u₁) ^ (d - 1) * linForm u₂ + (linForm u₁) ^ (d - 2) * (linForm u₃) ^ 2)) ∧
      (∀ (α : K) {d : Nat}, 3 ≤ d → ¬ HasWeightedBorderRankLe K 3 d (exceptionalForm α d) 3)) ∧
    -- Pillar III: Live Four-Barrier & Escape-Route Synthesis (`GrandBarrierSynthesis`):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) := by
  have hgrand := four_barrier_and_escape_route_synthesis
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, wildCubic_border_rank_le_five, ?_, lemma6_index_typo_fails_n3, ?_, ?_⟩, ?_⟩
  · intro n d r hd hr f hf hbr
    exact ⟨dgijl_thm13_waring_le_M_mul_d hd hr hf hbr,
      dgijl_thm14_waring_le_central_binom_mul_d hd hr hf hbr,
      (dgijl_thm1_fixed_param_debordering hd hr hf hbr).2⟩
  · intro n d r hr f hf hbr
    exact dgijl_thm14_weighted_rat hr hf hbr
  · intro n d r hd hr hgap
    exact generic_border_waring_rank_lower_bound_isAlgClosed K hd hr hgap
  · intro d hd
    exact ⟨monomial_xdm1_y_border_rank_le_two (by omega),
      fun hr => monomial_xdm1_y_waring_rank_ge_d hd hr⟩
  · exact (wildCubic_printed_x3_typo_diverges (K := K)).2
  · intro n d hd f hf hbr
    exact dgijl_thm33_border_rank_three_normal_form hd hf hbr
  · intro α d hd3
    exact not_borderRank3_exceptionalForm α hd3
  · exact ⟨⟨hgrand.1.1.1, hgrand.1.1.2.1, hgrand.1.1.2.2.1, hgrand.1.1.2.2.2.1,
        hgrand.1.1.2.2.2.2.1, hgrand.1.1.2.2.2.2.2.2⟩,
      hgrand.2.1.1, hgrand.2.2.2.1⟩

end PNP.WaringRankFixedParamDeborderingAtlas
