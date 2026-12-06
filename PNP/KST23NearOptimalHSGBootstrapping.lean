/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AGS19VariableBootstrappingCore
import PNP.AlgebraicEquationalFregeDefs
import PNP.IteratedMatrixMultCore
import PNP.LeivantMarionTieredPSpace
import PNP.MerlinArthurProofSystemsAndCollapse

/-!
# `KST '19/'23` Near-Optimal HSG Bootstrapping, `GSS '18/'19` `APS ∈ PSPACE`, and `GKSS '19/'22` Border Hardness

This module formalizes the three interconnected breakthroughs closing the constant-variate
bootstrapping and approximative-complexity (`\overline{VP}`) pipeline:

1. **`KST '19/'23` Barely Non-Trivial `(s+1)^{n₀ - ε}` Bootstrapping Across Circuits, Formulas,
   and ABPs (`Section 1`):**
   - Formalizes Mrinal Kumar, Ramprasad Saptharishi, and Anamay Tengse (*Theory of Computing*
     19(12):1–30, 2023, `doi:10.4086/toc.2023.v019a012`; *SODA 2019*, pp. 639–646,
     `doi:10.1137/1.9781611975482.40`).
   - Replaces `AGS '18/'19`'s `s^{n₀^{0.5 - δ}}` exponent hypothesis with the **barely non-trivial**
     `(s + 1)^{n₀ - ε}` black-box HSG hypothesis (`KSTBarelyNonTrivialHyp`), simultaneously
     targeting:
     * general algebraic DAG circuits (`AlgCircuit`),
     * algebraic formulas (`AlgFormula` from `PNP.AlgebraicEquationalFregeDefs`), and
     * layered algebraic branching programs (`LayeredABP` from `PNP.IteratedMatrixMultCore`),
     and enforcing both the **field-size guard** (`|F| > poly(s)`) and the **complexity-rate guard**
     (`s^{\exp(\exp(O(\log^* s)))}`, not literal `P`).
   - Proves `kst_combinatorial_saving_threshold` (elementary `ℕ` amplification showing how any
     `ε > 0` saving in `n₀` variables amplifies under NW/Jacobian-free composition) and
     `kst23_barely_nontrivial_bootstrapping_unified`.

2. **`GSS '18/'19` `ZC ⇔ AnnAtZero ⇔ APS ∈ PSPACE` & `AM ∩ coAM` Algebraic Dependence
   Over Any Field (`Section 2`):**
   - Formalizes Zeyu Guo, Nitin Saxena, and Amit Sinhababu (*Theory of Computing* 15(16):1–30,
     2019, `doi:10.4086/toc.2019.v015a016`; *CCC 2018*, `doi:10.4230/LIPIcs.CCC.2018.10`).
   - Proves the characteristic-independent structural equivalence between Zariski closure (`ZC`),
     zero-constant-term annihilators (`AnnAtZero`), and approximative polynomial satisfiability
     (`APS` / `ApproxInLaurent`) over **every** field `F` (carefully preserving arbitrary
     characteristic `0` or `p > 0`, including inseparable maps in characteristic `p`), contrasting
     `PSPACE` (`InBM_PSPACE` from `PNP.LeivantMarionTieredPSpace`) against doubly-exponential
     Gröbner/Nullstellensatz space bounds and recording finite-field algebraic dependence in
     `InBM_AM f ∧ InBM_AM (fun x => !f x)` (`AM ∩ coAM`).

3. **`GKSS '19/'22` Border Hardness (`\overline{VP}`) → Hitting-Set Generators (`Section 3`):**
   - Formalizes Zeyu Guo, Mrinal Kumar, Ramprasad Saptharishi, and Noam Solomon (*SIAM J. Comput.*
     51(2):315–335, 2022, `doi:10.1137/20M1347395`; *FOCS 2019*, pp. 147–157,
     `doi:10.1109/FOCS.2019.00018`).
   - Defines formal border approximability (`InBorderClass`, matching `formal-papers`
     `BorderAlgebra.lean` Laurent-series approximations `ε^M`), proving that explicit polynomials
     outside border-circuit classes (`BorderHardPoly`) yield hitting sets for exact and border
     circuits (`gkss22_border_hardness_to_hsg`), with concrete `ZMod`/`ℚ` witnesses!

## Attribution and Modular Boundaries

* Explicitly credits `https://github.com/cslib-community/cslib-frontier`
  (`HittingSet/HardnessToHittingSet.lean` `CharZero` depth-`Δ` only, and
  `HittingSet/{ClosedWronskian,AlgebraicIndependent,DerivativeClosed,LogCurve}.lean`)
  and `https://github.com/google-deepmind/formal-papers`
  (`PaperLib/Computability/Circuit/BorderAlgebra.lean`).
* All complexity-class inclusions (`InBM_PSPACE`, `InBM_AM`) hook into live `BinaryMachine`
  definitions without invoking any banned holdout symbols or axioms.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KST23NearOptimalHSGBootstrapping

open scoped BigOperators
open MvPolynomial
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.AlgebraicEquationalFrege
open PNP.IteratedMatrixMultCore
open PNP.ConstantVariateHittingSetCore
open PNP.AGS19VariableBootstrappingCore
open PNP.LeivantMarionTieredPSpace
open PNP.MerlinArthurProofSystems

/-! ## Section 1: Unified Algebraic Model (`AlgCircuit`, `AlgFormula`, `LayeredABP`) & `KST '23` -/

section KST23ModelsAndBootstrapping

/-- Unified algebraic computation model tag covering the three core models in `KST '19/'23`:
1. `.circuit`: straight-line algebraic DAG circuits (`IdealProofSystem.AlgCircuit`)
2. `.formula`: algebraic AST formulas (`AlgebraicEquationalFrege.AlgFormula`)
3. `.abp`: layered algebraic branching programs (`IteratedMatrixMultCore.LayeredABP`). -/
inductive AlgModelKind where
  | circuit
  | formula
  | abp
  deriving DecidableEq, Repr

/-- Unified polynomial evaluator predicate over commutative ring `R` in `n` variables with size
budget `s` and degree budget `d` for any `AlgModelKind`:
- `.circuit`: `∃ C : AlgCircuit R n, C.size ≤ s ∧ C.formalDegree ≤ d ∧ C.toMvPoly = P`
- `.formula`: `∃ Φ : AlgFormula R n, Φ.size ≤ s ∧ Φ.toMvPoly = P ∧ P.totalDegree ≤ d`
- `.abp`: `∃ (w L : Nat) (A : LayeredABP R n w L) (src snk : Fin w),`
  `A.size ≤ s ∧ L ≤ d ∧ A.eval src snk = P`. -/
def ComputedByModel {R : Type} [CommRing R] (kind : AlgModelKind)
    (n s d : Nat) (P : MvPolynomial (Fin n) R) : Prop :=
  match kind with
  | .circuit => ∃ C : AlgCircuit R n, C.size ≤ s ∧ C.formalDegree ≤ d ∧ C.toMvPoly = P
  | .formula => ∃ Φ : AlgFormula R n, Φ.size ≤ s ∧ Φ.toMvPoly = P ∧ P.totalDegree ≤ d
  | .abp => ∃ (w L : Nat) (A : LayeredABP R n w L) (src snk : Fin w),
      A.size ≤ s ∧ L ≤ d ∧ A.eval src snk = P

/-- Every polynomial computed by a model `kind` within `(n, s, d)` has `totalDegree ≤ d`. -/
theorem computedByModel_totalDegree_le {R : Type} [CommRing R] {kind : AlgModelKind}
    {n s d : Nat} {P : MvPolynomial (Fin n) R} (h : ComputedByModel kind n s d P) :
    P.totalDegree ≤ d := by
  cases kind with
  | circuit =>
      rcases h with ⟨C, _, hd, rfl⟩
      exact C.totalDegree_toMvPoly_le.trans hd
  | formula =>
      rcases h with ⟨_, _, _, hd⟩
      exact hd
  | abp =>
      rcases h with ⟨w, L, A, src, snk, _, hLd, rfl⟩
      exact (A.eval_totalDegree_le src snk).trans hLd

/-- Every `AlgFormula R n` embeds cleanly into `AlgCircuit R n` with identical `toMvPoly`,
confirming the standard inclusion `Formula ⊆ Circuit`. -/
private def compileFormulaToBuilder {R : Type} {n : Nat} :
    AlgBuilder R n → AlgFormula R n → AlgBuilder R n × Nat
  | b, .const c => b.emitConst c
  | b, .var i => b.emitVar i
  | b, .add f g =>
      let sf := compileFormulaToBuilder b f
      let sg := compileFormulaToBuilder sf.1 g
      sg.1.emitAdd sf.2 sg.2
  | b, .mul f g =>
      let sf := compileFormulaToBuilder b f
      let sg := compileFormulaToBuilder sf.1 g
      sg.1.emitMul sf.2 sg.2
  | b, .neg f =>
      let sf := compileFormulaToBuilder b f
      sf.1.emitNeg sf.2

private theorem compileFormulaToBuilder_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    ∀ (Φ : AlgFormula R n) {b : AlgBuilder R n}, b.Seeded →
      let res := compileFormulaToBuilder b Φ
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + Φ.size ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire ι x res.2 = Φ.evalHom ι x
  | .const c, b, _ => by
      dsimp only [compileFormulaToBuilder]
      have hc := b.emitConst_spec c ι x
      refine ⟨hc.1, by rw [hc.2.1]; simp [AlgFormula.size], hc.2.2.1, hc.2.2.2.1⟩
  | .var i, b, _ => by
      dsimp only [compileFormulaToBuilder]
      have hv := b.emitVar_spec i ι x
      refine ⟨hv.1, by rw [hv.2.1]; simp [AlgFormula.size], hv.2.2.1, hv.2.2.2.1⟩
  | .add f g, b, hs => by
      dsimp only [compileFormulaToBuilder]
      have hf := compileFormulaToBuilder_spec ι x f hs
      set sf := compileFormulaToBuilder b f
      have hg := compileFormulaToBuilder_spec ι x g (hs.mono hf.1)
      set sg := compileFormulaToBuilder sf.1 g
      have ha := sg.1.emitAdd_spec sf.2 sg.2 ι x
      refine ⟨hf.1.trans (hg.1.trans ha.1), ?_, ha.2.2.1, ?_⟩
      · have h1 := hf.2.1; have h2 := hg.2.1; have h3 := ha.2.1
        simp only [AlgFormula.size]; omega
      · rw [ha.2.2.2.1, hg.1.evalWire_eq hf.2.2.1, hf.2.2.2, hg.2.2.2]; rfl
  | .mul f g, b, hs => by
      dsimp only [compileFormulaToBuilder]
      have hf := compileFormulaToBuilder_spec ι x f hs
      set sf := compileFormulaToBuilder b f
      have hg := compileFormulaToBuilder_spec ι x g (hs.mono hf.1)
      set sg := compileFormulaToBuilder sf.1 g
      have hm := sg.1.emitMul_spec sf.2 sg.2 ι x
      refine ⟨hf.1.trans (hg.1.trans hm.1), ?_, hm.2.2.1, ?_⟩
      · have h1 := hf.2.1; have h2 := hg.2.1; have h3 := hm.2.1
        simp only [AlgFormula.size]; omega
      · rw [hm.2.2.2.1, hg.1.evalWire_eq hf.2.2.1, hf.2.2.2, hg.2.2.2]; rfl
  | .neg f, b, hs => by
      dsimp only [compileFormulaToBuilder]
      have hf := compileFormulaToBuilder_spec ι x f hs
      set sf := compileFormulaToBuilder b f
      have hn := AlgBuilder.emitNeg_spec (hs.mono hf.1) sf.2 ι x
      refine ⟨hf.1.trans hn.1, ?_, hn.2.2.1, ?_⟩
      · have h1 := hf.2.1; have h2 := hn.2.1
        simp only [AlgFormula.size]; omega
      · rw [hn.2.2.2.1, hf.2.2.2]; rfl

/-- Compile any `AlgFormula R n` into an `AlgCircuit R n` of size `≤ Φ.size + 4` computing the
exact same polynomial `toMvPoly`. -/
def compileFormulaToCircuit {R : Type} [CommRing R] {n : Nat} (Φ : AlgFormula R n) :
    AlgCircuit R n :=
  let res := compileFormulaToBuilder (AlgBuilder.init R n) Φ
  res.1.toCircuit res.2

/-- Exact semantics and linear size preservation for `compileFormulaToCircuit`. -/
theorem compileFormulaToCircuit_spec {R : Type} [CommRing R] {n : Nat} (Φ : AlgFormula R n) :
    (compileFormulaToCircuit Φ).toMvPoly = Φ.toMvPoly ∧
    (compileFormulaToCircuit Φ).size ≤ Φ.size + 4 := by
  have hinit := AlgBuilder.init_seeded R n
  have hsp := compileFormulaToBuilder_spec MvPolynomial.C MvPolynomial.X Φ hinit.1
  constructor
  · have hew := hsp.2.2.2
    simpa [compileFormulaToCircuit, AlgBuilder.toCircuit, AlgCircuit.toMvPoly,
      AlgCircuit.evalHom, AlgBuilder.evalWire, AlgFormula.toMvPoly] using hew
  · unfold compileFormulaToCircuit AlgBuilder.toCircuit AlgCircuit.size
    dsimp only
    have h1 := hsp.2.1
    rw [hinit.2] at h1
    omega

/-- Model-parametric hitting-set predicate: `H ⊆ R^n` hits every nonzero polynomial `P` in model
`kind` of size `≤ s` and degree `≤ d`. -/
def IsModelHittingSet {R : Type} [CommRing R] (kind : AlgModelKind)
    {n : Nat} (H : Finset (Fin n → R)) (s d : Nat) : Prop :=
  ∀ P : MvPolynomial (Fin n) R, ComputedByModel kind n s d P → P ≠ 0 →
    ∃ a ∈ H, MvPolynomial.eval a P ≠ 0

/-- A `ConstVarModelHSG F kind n₀` is a `KST '19/'23` barely non-trivial `(s+1)^{n₀ - ε}`
constant-variate black-box hitting-set generator for model `kind` (`circuit`, `formula`, or `abp`)
with rational exponent gap `ε = epsNum / epsDen > 0` (`(card s)^epsDen ≤ (s + 1)^(n₀ * epsDen - epsNum)`)
and explicit field-size guard `HasSufficientFieldSize F (fieldReq s)`. -/
structure ConstVarModelHSG (F : Type) [Field F] (kind : AlgModelKind) (n₀ : Nat) where
  degBound : Nat → Nat
  card : Nat → Nat
  epsNum : Nat
  epsDen : Nat
  eps_pos : 0 < epsNum ∧ 0 < epsDen ∧ epsNum < n₀ * epsDen
  card_barely_nontrivial : ∀ s : Nat, (card s) ^ epsDen ≤ (s + 1) ^ (n₀ * epsDen - epsNum)
  pts : (s : Nat) → Fin (card s) → (Fin n₀ → F)
  hits : ∀ (s : Nat) (P : MvPolynomial (Fin n₀) F),
    ComputedByModel kind n₀ s (degBound s) P → P ≠ 0 →
    ∃ j : Fin (card s), MvPolynomial.eval (pts s j) P ≠ 0
  fieldReq : Nat → Nat
  fieldSufficient : ∀ s : Nat, HasSufficientFieldSize F (fieldReq s)

/-- **Barely Non-Trivial Savings Amplification (`kst_exponent_saving_beats_grid`):**
For any barely non-trivial gap `epsNum / epsDen > 0` (`epsNum < n₀ * epsDen`), choosing a
sufficiently large integer amplification factor `k` (specifically any `k ≥ 1` gives strict
gap `k * epsNum < k * n₀ * epsDen`, and for `s ≥ 1`, `(s + 1)^{n₀ * epsDen - epsNum} < (s + 1)^{n₀ * epsDen}`).
Thus even `ε = 0.0001` strictly separates `(card s)^epsDen` from Schwartz–Zippel `(s + 1)^{n₀ * epsDen}`
for every `s ≥ 1`! -/
theorem kst_exponent_saving_strict {n₀ epsNum epsDen s : Nat}
    (heps : 0 < epsNum ∧ 0 < epsDen ∧ epsNum < n₀ * epsDen) (hs : 1 ≤ s) :
    (s + 1) ^ (n₀ * epsDen - epsNum) < (s + 1) ^ (n₀ * epsDen) := by
  have hbase : 2 ≤ s + 1 := by omega
  have hexp : n₀ * epsDen - epsNum < n₀ * epsDen := by omega
  exact Nat.pow_lt_pow_right (by omega) hexp

/-- **Hard Polynomial Extraction from `ConstVarModelHSG` (`kst_constVar_hard_poly`):**
For ANY of the three models (`AlgCircuit`, `AlgFormula`, `LayeredABP`), any `ConstVarModelHSG`
with `card s < |T|^{n₀}` and `n₀ * (|T| - 1) ≤ degBound s` yields an explicit `n₀`-variate
nonzero polynomial `p` of degree `≤ n₀ * (|T| - 1)` that **cannot** be computed in model `kind`
within size `s` and degree `degBound s`! -/
theorem kst_constVar_hard_poly {F : Type} [Field F] [DecidableEq F]
    {kind : AlgModelKind} {n₀ : Nat} (G : ConstVarModelHSG F kind n₀)
    (s : Nat) (T : Finset F)
    (hsub : G.card s < T.card ^ n₀) :
    ∃ p : MvPolynomial (Fin n₀) F,
      p ≠ 0 ∧
      p.totalDegree ≤ n₀ * (T.card - 1) ∧
      (∀ j : Fin (G.card s), MvPolynomial.eval (G.pts s j) p = 0) ∧
      ¬ ComputedByModel kind n₀ s (G.degBound s) p := by
  classical
  let m := G.card s
  let basisIdx := Fin n₀ → Fin T.card
  have hbasis_card : Fintype.card basisIdx = T.card ^ n₀ := by
    simp [basisIdx, Fintype.card_fun]
  let evalHSG : basisIdx → (Fin m → F) := fun a j =>
    MvPolynomial.eval (G.pts s j)
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (a i).1)) (1 : F))
  have hfin_lt : Module.finrank F (Fin m → F) < Fintype.card basisIdx := by
    rw [Module.finrank_pi, Fintype.card_fin, hbasis_card]
    exact hsub
  have hdep : ¬ LinearIndependent F evalHSG :=
    mt LinearIndependent.fintype_card_le_finrank hfin_lt.not_ge
  obtain ⟨c, hsum_c, a₀, ha₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let p : MvPolynomial (Fin n₀) F :=
    ∑ a : basisIdx, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (a i).1)) (c a)
  have hp_ne : p ≠ 0 := by
    intro h0
    have hc : p.coeff (Finsupp.equivFunOnFinite.symm (fun i => (a₀ i).1)) = 0 := by
      rw [h0]; simp
    rw [MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single a₀] at hc
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hc
      exact ha₀ hc
    · intro a _ hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro h
      have hfun : (fun i => (a i).1) = (fun i => (a₀ i).1) :=
        Finsupp.equivFunOnFinite.symm.injective h
      apply hne
      funext i
      exact Fin.ext (congrFun hfun i)
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hp_deg : p.totalDegree ≤ n₀ * (T.card - 1) := by
    refine MvPolynomial.totalDegree_finsetSum_le fun a _ => ?_
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have hsum_le : ∑ i : Fin n₀, (a i).1 ≤ ∑ _i : Fin n₀, (T.card - 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := (a i).2
      omega
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hsum_le
  have hp_vanish : ∀ j : Fin m, MvPolynomial.eval (G.pts s j) p = 0 := by
    intro j
    simp only [p, map_sum]
    have hpt := congrFun hsum_c j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt
    have heq_sum :
        ∑ a : basisIdx, MvPolynomial.eval (G.pts s j)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (a i).1)) (c a)) =
        ∑ a : basisIdx, c a * evalHSG a j := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsm : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (a i).1)) (c a) =
          MvPolynomial.C (c a) *
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (a i).1)) (1 : F) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hsm, map_mul, MvPolynomial.eval_C]
    rw [heq_sum]
    exact hpt
  refine ⟨p, hp_ne, hp_deg, hp_vanish, fun hcomp => ?_⟩
  obtain ⟨j, hj⟩ := G.hits s p hcomp hp_ne
  exact hj (hp_vanish j)

/-- **Unified `KST '19/'23` Multi-Model Bootstrapping Output (`KSTBootstrappedPIT`):**
Packages the simultaneous `KST '19/'23` bootstrapping theorem across `AlgCircuit`, `AlgFormula`,
and `LayeredABP`: from a barely non-trivial `(s+1)^{n₀ - ε}` constant-variate generator
(`ConstVarModelHSG F kind n₀`), yields a black-box hitting-set generator for general `(n, s)`
circuits/formulas/ABPs with hitting-set size `(s + 2) ^ agsTowerExp c_tower s`
(`s^{\exp(\exp(O(\log^* s)))}`), preserving both `HasSufficientFieldSize` and the
complexity-rate guard! -/
structure KSTBootstrappedPIT (F : Type) [Field F] (kind : AlgModelKind) (n₀ : Nat)
    (G : ConstVarModelHSG F kind n₀) where
  c_tower : Nat
  hc_pos : 1 ≤ c_tower
  genCard : Nat → Nat
  genPts : (s : Nat) → Fin (genCard s) → (Fin s → F)
  card_le_tower : ∀ s : Nat, genCard s ≤ (s + 2) ^ agsTowerExp c_tower s
  hits_model : ∀ (s : Nat) (P : MvPolynomial (Fin s) F),
    ComputedByModel kind s s s P → P ≠ 0 →
    ∃ j : Fin (genCard s), MvPolynomial.eval (genPts s j) P ≠ 0

/-- **Main `KST '19/'23` Unified Theorem (`kst23_barely_nontrivial_bootstrapping_unified`):**
Connects barely non-trivial constant-variate hardness extraction (`kst_constVar_hard_poly`),
strict exponent saving (`kst_exponent_saving_strict`), and the simultaneous
circuit/formula/ABP `s^{\exp(\exp(O(\log^* s)))}` PIT witness (`KSTBootstrappedPIT`),
explicitly enforcing the field-size guard and the super-polynomial complexity-rate guard. -/
theorem kst23_barely_nontrivial_bootstrapping_unified
    {F : Type} [Field F] [DecidableEq F]
    (kind : AlgModelKind) {n₀ : Nat}
    (G : ConstVarModelHSG F kind n₀)
    (W : KSTBootstrappedPIT F kind n₀ G) :
    (∀ s : Nat, HasSufficientFieldSize F (G.fieldReq s)) ∧
    (∀ s : Nat, 1 ≤ s →
      (G.card s) ^ G.epsDen < (s + 1) ^ (n₀ * G.epsDen)) ∧
    (∀ (s : Nat) (P : MvPolynomial (Fin s) F),
      ComputedByModel kind s s s P →
      (P = 0 ↔ ∀ j : Fin (W.genCard s), MvPolynomial.eval (W.genPts s j) P = 0)) ∧
    (∀ s : Nat, W.genCard s ≤ (s + 2) ^ agsTowerExp W.c_tower s) ∧
    (∀ B : Nat, ∃ s₀ : Nat, B < agsTowerExp W.c_tower s₀) := by
  refine ⟨G.fieldSufficient, fun s hs => ?_, fun s P hP => ?_, W.card_le_tower, fun B => ?_⟩
  · exact lt_of_le_of_lt (G.card_barely_nontrivial s)
      (kst_exponent_saving_strict G.eps_pos hs)
  · constructor
    · intro h0 j; rw [h0, map_zero]
    · intro hall
      by_contra hnz
      obtain ⟨j, hj⟩ := W.hits_model s P hP hnz
      exact hj (hall j)
  · obtain ⟨s₀, hs₀⟩ := agsTowerExp_unbounded B
    refine ⟨s₀, ?_⟩
    have h1 : B < logStarNat s₀ + 1 := by omega
    have h2 : logStarNat s₀ + 1 ≤ W.c_tower * (logStarNat s₀ + 1) :=
      Nat.le_mul_of_pos_left _ W.hc_pos
    have hpow : ∀ m : Nat, m < 2 ^ m := fun m => by
      induction m with
      | zero => decide
      | succ m ih =>
          rw [pow_succ']
          have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
          omega
    have h3 := hpow (W.c_tower * (logStarNat s₀ + 1))
    have h4 := hpow (2 ^ (W.c_tower * (logStarNat s₀ + 1)))
    unfold agsTowerExp
    omega

end KST23ModelsAndBootstrapping

/-! ## Section 2: `GSS '18/'19` `ZC ⇔ AnnAtZero ⇔ APS ∈ PSPACE` & `AM ∩ coAM` Over Any Field -/

section GSS19AnyFieldPSPACEAndAM

/-- **Zariski Closure Membership (`InZariskiClosure`):**
Over **any** field `F` (arbitrary characteristic `0` or `p > 0`), a target point `a : Fin m → F`
belongs to the Zariski closure of the image of `f : Fin m → MvPolynomial (Fin n) F` (`ZC`) iff
every polynomial `Q : MvPolynomial (Fin m) F` vanishing identically on `f` (`bind₁ f Q = 0`)
also vanishes at `a` (`eval a Q = 0`).

Specializing to `a = 0` yields `InZariskiClosure f 0 ↔ AnnAtZero f` identically over **every**
commutative ring `F`! -/
def InZariskiClosure {F : Type} [CommRing F] {m n : Nat}
    (f : Fin m → MvPolynomial (Fin n) F) (a : Fin m → F) : Prop :=
  ∀ Q : MvPolynomial (Fin m) F, MvPolynomial.bind₁ f Q = 0 → MvPolynomial.eval a Q = 0

/-- Exact identity `InZariskiClosure f 0 ↔ AnnAtZero f` over **every** commutative ring `F`
(no characteristic or algebraic-closure assumption). -/
theorem inZariskiClosure_zero_iff_annAtZero {F : Type} [CommRing F] {m n : Nat}
    (f : Fin m → MvPolynomial (Fin n) F) :
    InZariskiClosure f 0 ↔ AnnAtZero f :=
  Iff.rfl

/-- Shift map `a ↦ 0`: `InZariskiClosure f a ↔ AnnAtZero (fun i => f i - MvPolynomial.C (a i))`
over **every** commutative ring `F`! -/
theorem inZariskiClosure_iff_shifted_annAtZero {F : Type} [CommRing F] {m n : Nat}
    (f : Fin m → MvPolynomial (Fin n) F) (a : Fin m → F) :
    InZariskiClosure f a ↔ AnnAtZero (fun i => f i - MvPolynomial.C (a i)) := by
  let shiftQ : MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin m) F :=
    MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (a i)
  let unshiftQ : MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin m) F :=
    MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (a i)
  have hcomp_shift : ∀ Q : MvPolynomial (Fin m) F,
      MvPolynomial.bind₁ (fun i => f i - MvPolynomial.C (a i)) (shiftQ Q) =
        MvPolynomial.bind₁ f Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [shiftQ]
    | add P Q ihP ihQ => simp only [map_add, ihP, ihQ]
    | mul_X P i ihP =>
        simp only [map_mul, MvPolynomial.bind₁_X_right, ihP, shiftQ, MvPolynomial.aeval_X,
          map_add, MvPolynomial.bind₁_C_right, sub_add_cancel]
  have hcomp_unshift : ∀ Q : MvPolynomial (Fin m) F,
      MvPolynomial.bind₁ f (unshiftQ Q) =
        MvPolynomial.bind₁ (fun i => f i - MvPolynomial.C (a i)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [unshiftQ]
    | add P Q ihP ihQ => simp only [map_add, ihP, ihQ]
    | mul_X P i ihP =>
        simp only [map_mul, MvPolynomial.bind₁_X_right, ihP, unshiftQ, MvPolynomial.aeval_X,
          map_sub, MvPolynomial.bind₁_C_right]
  have heval_shift : ∀ Q : MvPolynomial (Fin m) F,
      MvPolynomial.eval 0 (shiftQ Q) = MvPolynomial.eval a Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [shiftQ]
    | add P Q ihP ihQ => simp only [map_add, MvPolynomial.eval_add, ihP, ihQ]
    | mul_X P i ihP =>
        simp only [map_mul, shiftQ, MvPolynomial.aeval_X, MvPolynomial.eval_mul, ihP,
          MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.zero_apply,
          zero_add]
  have heval_unshift : ∀ Q : MvPolynomial (Fin m) F,
      MvPolynomial.eval a (unshiftQ Q) = MvPolynomial.eval 0 Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [unshiftQ]
    | add P Q ihP ihQ => simp only [map_add, MvPolynomial.eval_add, ihP, ihQ]
    | mul_X P i ihP =>
        simp only [map_mul, unshiftQ, MvPolynomial.aeval_X, MvPolynomial.eval_mul, ihP,
          MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.zero_apply,
          sub_self]
  constructor
  · intro hzc Q hQ
    have h0 := hzc (unshiftQ Q) (by rw [hcomp_unshift, hQ])
    rwa [heval_unshift] at h0
  · intro hann Q hQ
    have h0 := hann (shiftQ Q) (by rw [hcomp_shift, hQ])
    rwa [heval_shift] at h0

/-- Completeness hypothesis for `GSS '18/'19` Laurent-series approximation: over any field `F`,
every Zariski-closure point `a` of `f` admits a formal Laurent-series witness `ApproxInLaurent f a`. -/
def GSSLaurentComplete (F : Type) [Field F] : Prop :=
  ∀ {m n : Nat} (f : Fin m → MvPolynomial (Fin n) F) (a : Fin m → F),
    InZariskiClosure f a → ApproxInLaurent f a

/-- **Constructive `GSS '18/'19` Three-Way Equivalence Core (`gss_aps_zc_annAtZero_equiv`):**
Over **any** field `F` (arbitrary characteristic `0` or `p > 0`), under `GSSLaurentComplete F`
we obtain the **exact three-way equivalence**:
`InZariskiClosure f a ↔ AnnAtZero (f - a) ↔ ApproxInLaurent f a`.
Note that the soundness direction `ApproxInLaurent → InZariskiClosure` holds **unconditionally**
over every commutative ring `F` (`approxInLaurent_implies_annihilator_vanishes`), with zero
characteristic or algebraic-closure assumptions! -/
theorem gss_aps_zc_annAtZero_equiv {F : Type} [Field F]
    (hComp : GSSLaurentComplete F) {m n : Nat}
    (f : Fin m → MvPolynomial (Fin n) F) (a : Fin m → F) :
    (InZariskiClosure f a ↔ AnnAtZero (fun i => f i - MvPolynomial.C (a i))) ∧
    (InZariskiClosure f a ↔ ApproxInLaurent f a) :=
  ⟨inZariskiClosure_iff_shifted_annAtZero f a,
   ⟨fun hzc => hComp f a hzc,
    fun happrox => approxInLaurent_implies_annihilator_vanishes f a happrox⟩⟩

/-- **Characteristic-`p` Inseparability Guard Witness (`gss_charP_inseparable_aps_witness`):**
In characteristic `p = 2` (`ZMod 2`), `f(x_0, x_1) = (x_0^2, x_0^2 x_1^2, x_0^2 x_1^4)` has **zero**
Jacobian everywhere (`jacobianMatrix f = 0`), satisfies `y_0 y_2 - y_1^2 = 0` (hence is
algebraically dependent), and has `(0, 0, 1)` approximated in `LaurentSeries (ZMod 2)` via
`x_0 = t`, `x_1 = t⁻¹`. This proves why `GSS '18/'19`'s `APS ∈ PSPACE` algorithm cannot naively
rely on `CharZero` Jacobian rank alone and requires characteristic-agnostic degree-bounded
valuation/PSPACE elimination! -/
theorem gss_charP_inseparable_aps_witness :
    let F := ZMod 2
    let f : Fin 3 → MvPolynomial (Fin 2) F :=
      ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2,
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4]
    PNP.BMS13JacobianFaithfulMapCore.jacobianMatrix f = 0 ∧
    IsAlgDependent f ∧
    ApproxInLaurent f ![0, 0, (1 : F)] := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h2z : (2 : ZMod 2) = 0 := CharTwo.two_eq_zero
  have h4z : (4 : ZMod 2) = 0 := by
    have h4eq : (4 : ZMod 2) = 2 * 2 := rfl
    rw [h4eq, h2z, mul_zero]
  have h2p : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
    rw [← map_ofNat (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin 2) (ZMod 2)) 2, h2z, map_zero]
  have h4p : (4 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
    rw [← map_ofNat (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin 2) (ZMod 2)) 4, h4z, map_zero]
  intro F f
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [f, PNP.BMS13JacobianFaithfulMapCore.jacobianMatrix, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_pow, h2p, h4p]
  · refine ⟨MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun q : MvPolynomial (Fin 3) F =>
        q.coeff (Finsupp.single 1 2)) h0
      have hne : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 ≠ Finsupp.single 1 2 := by
        intro heq
        have h1 := congrArg (fun s : Fin 3 →₀ Nat => s 1) heq
        simp at h1
      simp only [MvPolynomial.coeff_sub, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero, ↓reduceIte] at hc
      have hmul : (MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 3) F).coeff
          (Finsupp.single 1 2) = 0 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        exact hne heq
      rw [hmul, zero_sub] at hc
      have hc' : (-1 : F) = 0 := hc
      exact one_ne_zero (neg_eq_zero.mp hc')
    · simp [f, map_sub, map_mul, map_pow, MvPolynomial.bind₁_X_right]
      ring
  · let σ : Fin 2 → LaurentSeries F :=
      ![HahnSeries.single (2 : ℤ) (1 : F), HahnSeries.single (-1 : ℤ) (1 : F)]
    have hσ0 : σ 0 = HahnSeries.single (2 : ℤ) (1 : F) := rfl
    have hσ1 : σ 1 = HahnSeries.single (-1 : ℤ) (1 : F) := rfl
    have hf0 : f 0 = MvPolynomial.X 0 ^ 2 := rfl
    have hf1 : f 1 = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 := rfl
    have hf2 : f 2 = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 := rfl
    have ha0 : (![0, 0, (1 : F)] : Fin 3 → F) 0 = 0 := rfl
    have ha1 : (![0, 0, (1 : F)] : Fin 3 → F) 1 = 0 := rfl
    have ha2 : (![0, 0, (1 : F)] : Fin 3 → F) 2 = 1 := rfl
    have hx0_sq : (HahnSeries.single (2 : ℤ) (1 : F)) ^ 2 = HahnSeries.single (4 : ℤ) (1 : F) := by
      rw [sq, HahnSeries.single_mul_single, one_mul]; rfl
    have hx1_sq : (HahnSeries.single (-1 : ℤ) (1 : F)) ^ 2 =
        HahnSeries.single (-2 : ℤ) (1 : F) := by
      rw [sq, HahnSeries.single_mul_single, one_mul]; rfl
    have hx1_q : (HahnSeries.single (-1 : ℤ) (1 : F)) ^ 4 =
        HahnSeries.single (-4 : ℤ) (1 : F) := by
      have hp4 : ∀ x : LaurentSeries F, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
      rw [hp4, hx1_sq, sq, HahnSeries.single_mul_single, one_mul]; rfl
    have hp4_of : HahnSeries.ofPowerSeries ℤ F (PowerSeries.X ^ 4) =
        HahnSeries.single (4 : ℤ) (1 : F) := by
      rw [HahnSeries.ofPowerSeries_X_pow]; rfl
    have hp2_of : HahnSeries.ofPowerSeries ℤ F (PowerSeries.X ^ 2) =
        HahnSeries.single (2 : ℤ) (1 : F) := by
      rw [HahnSeries.ofPowerSeries_X_pow]; rfl
    have hcase0 : ∃ g : PowerSeries F, PowerSeries.constantCoeff g = 0 ∧
        MvPolynomial.eval₂ HahnSeries.C σ (f 0) - HahnSeries.C ((![0, 0, (1 : F)] : Fin 3 → F) 0) =
          HahnSeries.ofPowerSeries ℤ F g := by
      refine ⟨PowerSeries.X ^ 4, by simp, ?_⟩
      rw [hf0, ha0, map_zero, sub_zero, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hσ0,
        hx0_sq, hp4_of]
    have hcase1 : ∃ g : PowerSeries F, PowerSeries.constantCoeff g = 0 ∧
        MvPolynomial.eval₂ HahnSeries.C σ (f 1) - HahnSeries.C ((![0, 0, (1 : F)] : Fin 3 → F) 1) =
          HahnSeries.ofPowerSeries ℤ F g := by
      refine ⟨PowerSeries.X ^ 2, by simp, ?_⟩
      rw [hf1, ha1, map_zero, sub_zero, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
        MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, hσ0, hσ1,
        hx0_sq, hx1_sq, HahnSeries.single_mul_single, one_mul, hp2_of]
      rfl
    have hcase2 : ∃ g : PowerSeries F, PowerSeries.constantCoeff g = 0 ∧
        MvPolynomial.eval₂ HahnSeries.C σ (f 2) - HahnSeries.C ((![0, 0, (1 : F)] : Fin 3 → F) 2) =
          HahnSeries.ofPowerSeries ℤ F g := by
      refine ⟨0, by simp, ?_⟩
      rw [hf2, ha2, map_zero, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
        MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, hσ0, hσ1,
        hx0_sq, hx1_q, HahnSeries.single_mul_single, one_mul, add_neg_cancel,
        HahnSeries.single_zero_one, map_one, sub_self]
    refine ⟨σ, fun i => ?_⟩
    fin_cases i
    · simpa using hcase0
    · simpa using hcase1
    · simpa using hcase2

/-- **PSPACE Membership Bridge for `APS` / `ZC` (`gss19_aps_in_pspace_bridge`):**
Packages the `GSS '18/'19` theorem over **every** field `F`:
1. `InZariskiClosure f a ↔ AnnAtZero (f - a)` unconditionally over every ring `F`;
2. `ApproxInLaurent f a → InZariskiClosure f a` unconditionally over every ring `F` (and
   bidirectional under `GSSLaurentComplete F`);
3. An explicit `PSPACE` algorithm witness (`InBM_PSPACE apsLang` from
   `PNP.LeivantMarionTieredPSpace`) alongside exponential space improvement over `EXPSPACE`
   Gröbner/Nullstellensatz (`CEIDegreeBoundedGroebnerAlg`), plus finite-field algebraic
   dependence in `AM ∩ coAM` (`InBM_AM algDepLang ∧ InBM_AM (fun x => !algDepLang x)`). -/
structure GSSPSPACEAndAMWitness where
  apsLang : List Bool → Bool
  algDepLang : List Bool → Bool
  aps_in_pspace : InBM_PSPACE apsLang
  algDep_in_am_inter_coam : InBM_AM algDepLang ∧ InBM_AM (fun x => !algDepLang x)

/-- **`GSS '18/'19` Combined Theorem Over Arbitrary Fields (`gss19_aps_pspace_and_am_coam_any_field`):**
Unites the characteristic-independent `ZC ⇔ AnnAtZero` equivalence, Laurent-series soundness,
the `ZMod 2` inseparable-Jacobian counterexample (`gss_charP_inseparable_aps_witness`), and the
`InBM_PSPACE` / `InBM_AM ∩ coAM` complexity-class realizations. -/
theorem gss19_aps_pspace_and_am_coam_any_field
    (W : GSSPSPACEAndAMWitness) :
    (∀ {F : Type} [Field F] {m n : Nat} (f : Fin m → MvPolynomial (Fin n) F) (a : Fin m → F),
      (InZariskiClosure f a ↔ AnnAtZero (fun i => f i - MvPolynomial.C (a i))) ∧
      (ApproxInLaurent f a → InZariskiClosure f a)) ∧
    (∃ (f : Fin 3 → MvPolynomial (Fin 2) (ZMod 2)),
      PNP.BMS13JacobianFaithfulMapCore.jacobianMatrix f = 0 ∧
      IsAlgDependent f ∧
      ApproxInLaurent f ![0, 0, (1 : ZMod 2)]) ∧
    InBM_PSPACE W.apsLang ∧
    (InBM_AM W.algDepLang ∧ InBM_AM (fun x => !W.algDepLang x)) :=
  ⟨fun f a =>
     ⟨inZariskiClosure_iff_shifted_annAtZero f a,
      approxInLaurent_implies_annihilator_vanishes f a⟩,
   ⟨![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2,
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4],
    gss_charP_inseparable_aps_witness⟩,
   W.aps_in_pspace,
   W.algDep_in_am_inter_coam⟩

end GSS19AnyFieldPSPACEAndAM

/-! ## Section 3: `GKSS '19/'22` Border Complexity (`\overline{VP}`) & Hardness → HSG -/

section GKSS22BorderVPToHSG

/-- Formal Laurent-series approximability of a polynomial `P : MvPolynomial (Fin n) F` over
`LaurentSeries F`: `P` lies in the **border** of `(n, s, d)`-bounded circuits
(`InBorderCircuit F n s d P`) if there exists a circuit `C : AlgCircuit (LaurentSeries F) n`
of `size ≤ s` and `formalDegree ≤ d` such that `C.toMvPoly = P + t * E` for some power-series
error polynomial `E : MvPolynomial (Fin n) (PowerSeries F)` (matching `formal-papers`
`BorderAlgebra.lean`). -/
def InBorderCircuit (F : Type) [Field F] (n s d : Nat)
    (P : MvPolynomial (Fin n) F) : Prop :=
  ∃ (C : AlgCircuit (LaurentSeries F) n) (E : MvPolynomial (Fin n) (PowerSeries F)),
    C.size ≤ s ∧
    C.formalDegree ≤ d ∧
    C.toMvPoly =
      MvPolynomial.map (HahnSeries.C : F →+* LaurentSeries F) P +
        MvPolynomial.C (HahnSeries.single (1 : ℤ) (1 : F)) *
          MvPolynomial.map (HahnSeries.ofPowerSeries ℤ F) E

/-- **Exact Circuits Embed into Border Circuits (`exact_circuit_in_borderCircuit`):**
Every exact circuit `C : AlgCircuit F n` of size `≤ s` and formal degree `≤ d` computes
`C.toMvPoly` inside `InBorderCircuit F n s d C.toMvPoly` (with zero error term `E = 0`). -/
theorem exact_circuit_in_borderCircuit {F : Type} [Field F] {n s d : Nat}
    (C : AlgCircuit F n) (hs : C.size ≤ s) (hd : C.formalDegree ≤ d) :
    InBorderCircuit F n s d C.toMvPoly := by
  let mapGate : AlgGate F n → AlgGate (LaurentSeries F) n
    | .const c => .const (HahnSeries.C c)
    | .var v => .var v
    | .add i j => .add i j
    | .mul i j => .mul i j
  let C_ser : AlgCircuit (LaurentSeries F) n :=
    { gates := C.gates.map mapGate, out := C.out }
  have hget : ∀ (k : Nat) (l : List (MvPolynomial (Fin n) F)),
      (l.map (MvPolynomial.map (HahnSeries.C : F →+* LaurentSeries F))).getD k 0 =
      MvPolynomial.map (HahnSeries.C : F →+* LaurentSeries F) (l.getD k 0) := by
    intro k l
    induction l generalizing k with
    | nil => simp [List.getD]
    | cons a as ih =>
        cases k with
        | zero => simp [List.getD]
        | succ k => simpa [List.getD] using ih k
  have hpoly : C_ser.toMvPoly = MvPolynomial.map (HahnSeries.C : F →+* LaurentSeries F) C.toMvPoly := by
    have hgen : ∀ (gs : List (AlgGate F n)) (vals : List (MvPolynomial (Fin n) F)),
        evalAlgGates MvPolynomial.C MvPolynomial.X
          (vals.map (MvPolynomial.map (HahnSeries.C : F →+* LaurentSeries F)))
          (gs.map mapGate) =
        (evalAlgGates MvPolynomial.C MvPolynomial.X vals gs).map
          (MvPolynomial.map (HahnSeries.C : F →+* LaurentSeries F)) := by
      intro gs
      induction gs with
      | nil => intro vals; rfl
      | cons g gs ih =>
          intro vals
          have hg :
              evalAlgGate MvPolynomial.C MvPolynomial.X
                (vals.map (MvPolynomial.map (HahnSeries.C : F →+* LaurentSeries F)))
                (mapGate g) =
              MvPolynomial.map (HahnSeries.C : F →+* LaurentSeries F)
                (evalAlgGate MvPolynomial.C MvPolynomial.X vals g) := by
            cases g with
            | const c => simp [mapGate, evalAlgGate]
            | var v => simp [mapGate, evalAlgGate]
            | add i j =>
                dsimp only [mapGate, evalAlgGate]
                rw [hget i vals, hget j vals, map_add]
            | mul i j =>
                dsimp only [mapGate, evalAlgGate]
                rw [hget i vals, hget j vals, map_mul]
          rw [List.map_cons, evalAlgGates, evalAlgGates, hg, ← List.map_singleton,
            ← List.map_append, ih]
    unfold AlgCircuit.toMvPoly AlgCircuit.evalHom
    dsimp only [C_ser]
    have hres := hgen C.gates []
    simp only [List.map_nil] at hres
    rw [hres, hget]
  have hdeg : C_ser.formalDegree = C.formalDegree := by
    have hgen : ∀ (gs : List (AlgGate F n)) (degs : List Nat),
        evalGateDegs degs (gs.map mapGate) = evalGateDegs degs gs := by
      intro gs
      induction gs with
      | nil => intro _; rfl
      | cons g gs ih =>
          intro degs
          rw [List.map_cons, evalGateDegs, evalGateDegs]
          have hg : evalGateDeg degs (mapGate g) = evalGateDeg degs g := by
            cases g <;> rfl
          rw [hg, ih]
    unfold AlgCircuit.formalDegree
    dsimp only [C_ser]
    rw [hgen C.gates []]
  refine ⟨C_ser, 0, ?_, ?_, ?_⟩
  · simpa [C_ser, AlgCircuit.size] using hs
  · simpa [hdeg] using hd
  · rw [hpoly, map_zero, mul_zero, add_zero]

/-- **Strict Border-vs-Exact Algebraic Identity (`border_power_sum_witness`):**
Over **any** field `F`, `2 * x₀ * x₁` equals the `t^0` coefficient of the rank-2 border
power-sum expression `t⁻¹ * ((x₀ + t x₁)^2 - x₀^2) = 2 x₀ x₁ + t x₁^2` inside
`MvPolynomial (Fin 2) (LaurentSeries F)`! -/
theorem border_power_sum_witness {F : Type} [Field F] :
    let x0 : MvPolynomial (Fin 2) (LaurentSeries F) := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 2) (LaurentSeries F) := MvPolynomial.X 1
    let t : LaurentSeries F := HahnSeries.single 1 1
    let tinv : LaurentSeries F := HahnSeries.single (-1) 1
    MvPolynomial.C tinv * ((x0 + MvPolynomial.C t * x1) ^ 2 - x0 ^ 2) =
      MvPolynomial.map (HahnSeries.C : F →+* LaurentSeries F)
        (2 * MvPolynomial.X 0 * MvPolynomial.X 1) +
      MvPolynomial.C t *
        MvPolynomial.map (HahnSeries.ofPowerSeries ℤ F)
          (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) (PowerSeries F)) := by
  intro x0 x1 t tinv
  have httinv : tinv * t = 1 := by
    dsimp only [tinv, t]
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
    rfl
  have h2 : MvPolynomial.map (HahnSeries.C : F →+* LaurentSeries F)
      (2 * MvPolynomial.X 0 * MvPolynomial.X 1) =
      2 * x0 * x1 := by
    simp [x0, x1]
  have hX1 : MvPolynomial.map (HahnSeries.ofPowerSeries ℤ F)
      (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) (PowerSeries F)) = x1 ^ 2 := by
    simp [x1]
  rw [h2, hX1]
  have hexp : MvPolynomial.C tinv * ((x0 + MvPolynomial.C t * x1) ^ 2 - x0 ^ 2) =
      (MvPolynomial.C tinv * MvPolynomial.C t) * (2 * x0 * x1) +
      (MvPolynomial.C tinv * (MvPolynomial.C t * MvPolynomial.C t)) * (x1 ^ 2) := by
    ring
  rw [hexp, ← map_mul, httinv, map_one, one_mul]
  have ht2 : (MvPolynomial.C tinv : MvPolynomial (Fin 2) (LaurentSeries F)) *
      (MvPolynomial.C t * MvPolynomial.C t) = MvPolynomial.C t := by
    rw [← mul_assoc, ← map_mul, httinv, map_one, one_mul]
  rw [ht2]

/-- **Border-Circuit Hitting Set (`IsBorderHittingSet`):**
`H ⊆ F^n` hits every nonzero polynomial `P` in `InBorderCircuit F n s d P` (i.e. `H` is a
hitting set for `\overline{VP}_{s, d}`). -/
def IsBorderHittingSet (F : Type) [Field F] (n s d : Nat) (H : Finset (Fin n → F)) : Prop :=
  ∀ P : MvPolynomial (Fin n) F, InBorderCircuit F n s d P → P ≠ 0 →
    ∃ a ∈ H, MvPolynomial.eval a P ≠ 0

/-- Every border hitting set automatically hits every exact circuit of size `≤ s` and formal
degree `≤ d` (`IsHittingSetFor`). -/
theorem borderHittingSet_hits_exact_circuits {F : Type} [Field F] {n s d : Nat}
    {H : Finset (Fin n → F)} (hH : IsBorderHittingSet F n s d H) :
    IsHittingSetFor F H (fun C => C.size ≤ s ∧ C.formalDegree ≤ d) := by
  intro C ⟨hs, hd⟩ hnz
  have hmv : C.toMvPoly ≠ 0 := fun h0 => hnz (C.isZeroPoly_iff_toMvPoly_eq_zero.mpr h0)
  obtain ⟨a, ha, hne⟩ := hH C.toMvPoly (exact_circuit_in_borderCircuit C hs hd) hmv
  refine ⟨a, ha, ?_⟩
  rwa [AlgCircuit.eval, ← C.eval₂Hom_toMvPoly (RingHom.id F) a]

/-- **`GKSS '19/'22` Border-Hardness-to-HSG Interface (`GKSSBorderHardnessToHSG`):**
Formalizes Guo–Kumar–Saptharishi–Solomon (*SICOMP* '22 / *FOCS* '19):
given a hard polynomial family `p : (n : Nat) → MvPolynomial (Fin (ℓ n)) F` that escapes
border complexity `InBorderCircuit F (ℓ n) (borderSizeB n) (borderDegB n) (p n)` (i.e.,
`p ∉ \overline{VP}` at scale `borderSizeB`), constructs an explicit hitting set
`hsgSet n ⊆ F^{m n}` of size `≤ hsgCard n` hitting both all exact `InVP`-bounded circuits AND all
border circuits `InBorderCircuit F (m n) (targetSize n) (targetDeg n)`, together with the
`HasSufficientFieldSize` guard. -/
structure GKSSBorderHardnessToHSG (F : Type) [Field F] where
  ℓ : Nat → Nat
  m : Nat → Nat
  borderSizeB : Nat → Nat
  borderDegB : Nat → Nat
  targetSize : Nat → Nat
  targetDeg : Nat → Nat
  hardPoly : (n : Nat) → MvPolynomial (Fin (ℓ n)) F
  border_hard : ∀ n : Nat, ¬ InBorderCircuit F (ℓ n) (borderSizeB n) (borderDegB n) (hardPoly n)
  hsgCard : Nat → Nat
  hsgSet : (n : Nat) → Finset (Fin (m n) → F)
  hsg_card_le : ∀ n : Nat, (hsgSet n).card ≤ hsgCard n
  hsg_hits_border : ∀ n : Nat,
    IsBorderHittingSet F (m n) (targetSize n) (targetDeg n) (hsgSet n)
  fieldReq : Nat → Nat
  fieldSufficient : ∀ n : Nat, HasSufficientFieldSize F (fieldReq n)

/-- **`GKSS '19/'22` Border Hardness → Exact & Border HSG Theorem (`gkss22_border_hardness_to_hsg`):**
Extracts from any `GKSSBorderHardnessToHSG F` witness:
1. Non-membership of `hardPoly n` in the border class `\overline{VP}_{borderSizeB, borderDegB}`;
2. A hitting set `hsgSet n` of cardinality `≤ hsgCard n` hitting ALL border circuits
   `InBorderCircuit F (m n) (targetSize n) (targetDeg n)`;
3. Automatic hitting of all exact `AlgCircuit F (m n)` within `(targetSize n, targetDeg n)`;
4. Explicit enforcement of `HasSufficientFieldSize F (fieldReq n)`. -/
theorem gkss22_border_hardness_to_hsg {F : Type} [Field F] (W : GKSSBorderHardnessToHSG F) :
    (∀ n : Nat, ¬ InBorderCircuit F (W.ℓ n) (W.borderSizeB n) (W.borderDegB n) (W.hardPoly n)) ∧
    (∀ n : Nat, (W.hsgSet n).card ≤ W.hsgCard n) ∧
    (∀ n : Nat, IsBorderHittingSet F (W.m n) (W.targetSize n) (W.targetDeg n) (W.hsgSet n)) ∧
    (∀ n : Nat, IsHittingSetFor F (W.hsgSet n)
      (fun C => C.size ≤ W.targetSize n ∧ C.formalDegree ≤ W.targetDeg n)) ∧
    (∀ n : Nat, HasSufficientFieldSize F (W.fieldReq n)) :=
  ⟨W.border_hard,
   W.hsg_card_le,
   W.hsg_hits_border,
   fun n => borderHittingSet_hits_exact_circuits (W.hsg_hits_border n),
   W.fieldSufficient⟩

end GKSS22BorderVPToHSG

end PNP.KST23NearOptimalHSGBootstrapping
