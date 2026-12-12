/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Raz92SubmodularMeasureCore
import PNP.Raz92SubmodularBarrierTheorem
import PNP.GR20NechiporukLowerBoundsAndModelsCore
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.CJZ18TensorDegenerationAndDeborderingCore
import PNP.RZ21SemigroupPreorderDualityCore
import PNP.RZ21FarkasAmortizedDualityTheorem
import PNP.RZ21OrbitCatalyticSwapBPTheorem
import PNP.KMPS25CollapsingCatalyticClassesTheorem
import PNP.CatalyticNondetLossyAndAmortizedAtlas
import PNP.HeytingFPBinaryBridge
import PNP.StronglyExpMonotoneSpanAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Submodular & Formal Complexity Measures Atlas (`TR21-035 Rev 1` Synthesis)

Consolidated synthesis atlas integrating all formal results of Robert Robere and Jeroen Zuiddam,
*"Amortized Circuit Complexity, Formal Complexity Measures, and Catalytic Algorithms"*,
ECCC Report TR21-035, Revision 1 (October 18, 2021, `https://eccc.weizmann.ac.il/report/2021/035/`),
FOCS 2021 (`https://doi.org/10.1109/focs52979.2021.00079`), into the repository's formal-measure,
catalytic-space, tensor-rank, binary-machine, and barrier hierarchy:

1. **Five Repaired TR21-035 Errata & Tight Counterexamples (`[RZ21-E1..E5]`):**
   - `[RZ21-E1]`: Concrete `n = 2` `Parity₂` counterexample (`orbFiberCount` vs `|f⁻¹(b)|`);
   - `[RZ21-E2]`: Necessity of non-empty auxiliary wires (`auxWires = 0` forces `f ≡ true` on
     `CatSwapBP n 1`) paired with the explicit `6`-copy `CatSwapBP` construction;
   - `[RZ21-E3]`: Exact positive XOR identity `((!x && y) || (x && !y)) = xor x y` and explicit
     `Klein 4-group` block cardinality `4`;
   - `[RZ21-E4]`: Sharp `n = 1` symmetric `BPMeasure 1` witness showing `μ.val (fnZero 1) = 2` while
     `dAvg (fnZero 1) = 0`, proving the `+ 2` additive constant in `Lemma 5.2` and `Theorem 5.5`
     cannot be omitted;
   - `[RZ21-E5]`: Repaired Appendix A `16`-entry witness kernel-checked across all `290` `M_{BP}`
     axioms (`BP̃` non-additivity).
2. **Semigroup Preorder Duality, Amortized Ranks, & Linear Ceilings (§§1–4):**
   - Synthesizes `F̃ = F`, `BP̃`, `CC̃`, `mCC̃`, `weak_lp_duality_rat`, `strong_lp_duality_rat`,
     `Theorem 4.1`, `Theorem 4.3`, `Corollary 4.9`, `Corollary 1.2` (`CC̃ ≤ 4n - 2`),
     Examples 3.11–3.12 (`m + 2` threshold & `2/3`), `ConicalJuntaAndNonnegRankCore`, `CJZ18`,
     `Raz92` (`Khrapchenko` `n²` & `Shannon` `2^n / (4n)`), and `StronglyExpMonotoneSpanAtlas`.
   - Honest boundary: Conjecture 1.3 (`mCC̃ = mCC`) remains open.
3. **Hypercube Orbit, Catalytic Swap-Gate BPs (`Theorem 1.4 / 5.13`), & Machine Bridges (§5):**
   - Synthesizes `Lemma 5.2`, `Lemma 5.4`, `Theorem 5.5`, `Theorem 5.7`, `Lemma 5.8`, `Lemma 5.12`,
     `Theorem 5.13 / 1.4` (`24mn` / `12|H|n`), compilation `CatSwapBP.toDetBP_eval` into
     `GR20.DetBP` / `SeqCompCircuit`, `KMPS25` (`Potechin '17` & `CatBP`), `TreeEval`, and
     `HeytingFPBinaryBridge` (`CorePolyTimeFn ↔ BMPolyTimeFn`).
4. **Peano-Free Four-Barrier Synthesis + Isolated `[FFL.Entailment.Consistent Peano]` Capstone:**
   - Separates the choice-free/Peano-free synthesis (`Algebrization`, `NaturalProofs`,
     `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis`) from the final isolated
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` capstone.
-/

set_option autoImplicit false
attribute [local instance 10000] Fintype.decidablePiFintype

namespace PNP.RZ21SubmodularFormalMeasuresAtlas

open scoped BigOperators
open PNP.Raz92SubmodularMeasureCore (BoolFn fnZero fnOne fnVar fnLit fnNot fnOr fnAnd fnXor
  FormalComplexityMeasure SubmodularMeasure minDeMorganLeafSize parityFn)
open PNP.RZ21SemigroupPreorderDualityCore
open PNP.RZ21FarkasAmortizedDualityTheorem
open PNP.RZ21OrbitCatalyticSwapBPTheorem

/-! ## Section 1: Verified `[RZ21-E1..E5]` Witnesses & Tight Counterexamples -/

/-- **`[RZ21-E1]` Verified `orbFiberCount` Witness:**
Bundles `rz21_e1_parity2_counterexample` (`|f⁻¹(true)| = 2` vs `|f₁⁻¹(true)| = 2`, while
`orbFiberCount f true = 1` and `orbFiberCount f₁ true = 1`) together with `orbFiberCount_split`. -/
theorem rz21_e1_orbFiberCount_witness :
    (let f : BoolFn 2 := fnXor (fnVar (⟨0, by decide⟩ : Fin 2)) (fnVar (⟨1, by decide⟩ : Fin 2))
     let f₁ := restrictBit f (⟨0, by decide⟩ : Fin 2) true
     (Finset.univ.filter fun x : Fin 2 → Bool => f x = true).card = 2 ∧
     (Finset.univ.filter fun x : Fin 2 → Bool => f₁ x = true).card = 2 ∧
     (orbSet f).card = 2 ∧ (orbSet f₁).card = 2 ∧
     orbFiberCount f true = 1 ∧ orbFiberCount f₁ true = 1) ∧
    (∀ b : Bool,
      orbFiberCount (fnXor (fnVar (⟨0, by decide⟩ : Fin 2)) (fnVar (⟨1, by decide⟩ : Fin 2))) b = 1) ∧
    (∀ {n : Nat} (f : BoolFn n) (i : Fin n) (b : Bool),
      let f₀ := restrictBit f i false
      let f₁ := restrictBit f i true
      (orbSet f₀ = orbSet f₁ ∧
        orbFiberCount f b = (orbSet f).card / (orbSet f₁).card * orbFiberCount f₁ b) ∨
      (orbSet f₀ ≠ orbSet f₁ ∧
        orbFiberCount f b =
          (orbSet f).card / (2 * (orbSet f₀).card) * orbFiberCount f₀ b +
          (orbSet f).card / (2 * (orbSet f₁).card) * orbFiberCount f₁ b)) :=
  ⟨rz21_e1_parity2_counterexample, by decide, fun f i b => orbFiberCount_split f i b⟩

/-- **`[RZ21-E2]` Zero Auxiliary-Wire Degeneracy:**
For `m = 1`, setting `auxWires = 0` leaves only `1` total wire `0 : Fin 1`, forcing every
`CatSwapBP n 1` with `auxWires = 0` computing `f` to output `f x = true` on every input `x`.
Consequently no `CatSwapBP 1 1` with `auxWires = 0` can compute `x₀` (demonstrating why the
non-empty reject wire bank `auxWires ≥ 1` repaired in `[RZ21-E2]` is strictly essential). -/
theorem rz21_e2_auxWires_zero_forces_true {n : Nat} (P : CatSwapBP n 1) (h0 : P.auxWires = 0)
    {f : BoolFn n} (hc : P.Computes f) (x : Fin n → Bool) :
    f x = true := by
  have hlt : (P.perm1 x ⟨0, by omega⟩).1 < 1 := by
    have hb := (P.perm1 x ⟨0, by omega⟩).isLt
    omega
  have hrun := hc x (⟨0, Nat.zero_lt_one⟩ : Fin 1)
  dsimp only [CatSwapBP.run] at hrun
  simp only [hlt, ↓reduceIte, Prod.mk.injEq] at hrun
  exact hrun.1.symm

/-- **`[RZ21-E2]` Necessity Witness + Paired `6`-Copy Catalytic Compilation:**
Proves that `auxWires = 0` blocks even `fnVar 0` on `n = 1`, while `rz21_theorem_5_13`
and `CatSwapBP.toDetBP_eval` supply paired `CatSwapBP`s compiling into `GR20.DetBP`. -/
theorem rz21_e2_auxWire_necessity_and_paired_bp :
    (∀ P : CatSwapBP 1 1, P.auxWires = 0 →
      ¬ P.Computes (fnVar (⟨0, Nat.zero_lt_one⟩ : Fin 1))) ∧
    (∀ {n : Nat} (f : BoolFn n), ∃ (m : Nat) (P : CatSwapBP n m),
      1 ≤ m ∧ m ≤ 2 ^ ((∑ k ∈ Finset.range (anfDeg f + 1), n.choose k) - 1) ∧
      P.totalEdges ≤ 24 * m * n ∧ P.totalEdges ≤ 12 * (spanF2 (orbSet f)).card * n ∧
      P.Computes f) ∧
    (∀ {n m : Nat} (hn : 0 < n) (P : CatSwapBP n m) {f : BoolFn n},
      P.Computes f → ∀ (j : Fin m) (x : Fin n → Bool),
        (P.toDetBP hn j).eval x = f x ∧ (P.toDetBP hn j).toCompCircuit.eval x = f x) :=
  ⟨fun P h0 hc => by
    have ht := rz21_e2_auxWires_zero_forces_true P h0 hc (fun _ => false)
    simp [fnVar] at ht,
   fun f => rz21_theorem_5_13 f,
   fun hn P _ hf j x => P.toDetBP_eval hn hf j x⟩

/-- **`[RZ21-E3]` Exact XOR Identity & `Klein 4-Group` Orbit Witness:**
Kernel-checks by `decide` that `((!x && y) || (x && !y)) = xor x y` (and is strictly
distinct from `!xor x y`), witnesses `|kleinBlock x₀ x₁| = 4` on `n = 2`, and exposes
`ccMeasure_xor_orbit_le` and `submodular_xor_orbit_le`. -/
theorem rz21_e3_xor_and_kleinBlock_witness :
    ((∀ x y : Bool, ((!x && y) || (x && !y)) = xor x y) ∧
      ¬ (∀ x y : Bool, ((!x && y) || (x && !y)) = !xor x y)) ∧
    ((kleinBlock (fnVar (⟨0, by decide⟩ : Fin 2)) (fnVar (⟨1, by decide⟩ : Fin 2))).card = 4) ∧
    (∀ {n : Nat}, 1 ≤ n → ∀ (μ : CCMeasure n) {f : BoolFn n},
      f ≠ fnZero n → f ≠ fnOne n → ∀ H : Finset (BoolFn n),
      (∀ g ∈ H, fnXor g f ∈ H) → (∀ g ∈ H, fnNot g ∈ H) →
      (∀ g ∈ H, ∀ s : Fin n → Bool, shiftFn g s ∈ H) →
      ((H.card : ℝ) * μ.val f ≤ 4 * ∑ h ∈ H, μ.val h) ∧
      (∀ reps : Finset (BoolFn n), (∀ r ∈ reps, r ∈ H) →
        (∀ h ∈ H, ∃! r ∈ reps, h ∈ orbSet r) →
        (H.card : ℝ) * μ.val f ≤ 8 * ∑ r ∈ reps, ((orbSet r).card : ℝ) * (dAvg r + 2))) := by
  refine ⟨by decide, ?_, fun {_} hn μ {_} hf0 hf1 H hx hn0 hs =>
    ccMeasure_xor_orbit_le hn μ hf0 hf1 H hx hn0 hs⟩
  refine kleinBlock_card ?_ ?_ (fnVar (⟨1, by decide⟩ : Fin 2))
  · intro h; have := congrFun h (fun _ => true); simp [fnVar, fnZero] at this
  · intro h; have := congrFun h (fun _ => false); simp [fnVar, fnOne] at this

private theorem boolFn1_ext_bool {u v : BoolFn 1}
    (h0 : u (fun _ => false) = v (fun _ => false))
    (h1 : u (fun _ => true) = v (fun _ => true)) : u = v := by
  funext x
  cases hx : x 0
  · have hx0 : x = fun _ => false := by funext j; fin_cases j; exact hx
    simpa [hx0] using h0
  · have hx1 : x = fun _ => true := by funext j; fin_cases j; exact hx
    simpa [hx1] using h1

private theorem boolFn1_distinct :
    fnLit (0 : Fin 1) false ≠ fnZero 1 ∧ fnLit (0 : Fin 1) false ≠ fnOne 1 ∧
    fnVar (0 : Fin 1) ≠ fnZero 1 ∧ fnVar (0 : Fin 1) ≠ fnOne 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; have := congrFun h (fun _ => false); simp [fnLit, fnZero] at this
  · intro h; have := congrFun h (fun _ => true); simp [fnLit, fnOne] at this
  · intro h; have := congrFun h (fun _ => true); simp [fnVar, fnZero] at this
  · intro h; have := congrFun h (fun _ => false); simp [fnVar, fnOne] at this

private noncomputable def rz21E4Val (f : BoolFn 1) : ℝ :=
  if f = fnZero 1 ∨ f = fnOne 1 then 2 else 1

/-- Explicit symmetric `BPMeasure 1` witness for `[RZ21-E4]`: assigns weight `2` to constants
`{0, 1}` and weight `1` to literals `{x₀, ¬x₀}`, satisfying all `BPMeasure 1` axioms and
`IsSymmetricBPMeasure` with equality on both `fnOr x₀ ¬x₀ = 1` and branching on literals. -/
noncomputable def rz21E4SymWitness : BPMeasure 1 where
  val := rz21E4Val
  nonneg f := by dsimp [rz21E4Val]; split_ifs <;> norm_num
  or_le f g := by
    dsimp [rz21E4Val]
    by_cases h0 : fnOr f g = fnZero 1
    · have hf0 : f = fnZero 1 := funext fun x => by
        have hx := congrFun h0 x; simp [fnOr, fnZero] at hx ⊢; exact hx.1
      have hg0 : g = fnZero 1 := funext fun x => by
        have hx := congrFun h0 x; simp [fnOr, fnZero] at hx ⊢; exact hx.2
      simp [hf0, hg0]
    · split_ifs <;> norm_num
  branch_le f i := by
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    obtain ⟨hlf0, hlf1, hv0, hv1⟩ := boolFn1_distinct
    cases hf0 : f (fun _ => false) <;> cases hf1 : f (fun _ => true)
    · have hf : f = fnZero 1 := boolFn1_ext_bool hf0 hf1
      have ha0 : fnAnd f (fnLit 0 false) = fnZero 1 :=
        boolFn1_ext_bool (by simp [fnAnd, fnZero, hf0]) (by simp [fnAnd, fnZero, hf1])
      have ha1 : fnAnd f (fnLit 0 true) = fnZero 1 :=
        boolFn1_ext_bool (by simp [fnAnd, fnZero, hf0]) (by simp [fnAnd, fnZero, hf1])
      rw [ha0, ha1, hf]; simp [rz21E4Val]
    · have hf : f = fnLit 0 true :=
        boolFn1_ext_bool (by simp [fnLit, hf0]) (by simp [fnLit, hf1])
      have ha0 : fnAnd f (fnLit 0 false) = fnZero 1 :=
        boolFn1_ext_bool (by simp [fnAnd, fnZero, hf0]) (by simp [fnAnd, fnZero, fnLit])
      have ha1 : fnAnd f (fnLit 0 true) = fnLit 0 true :=
        boolFn1_ext_bool (by simp [fnAnd, fnLit, hf0]) (by simp [fnAnd, fnLit, hf1])
      rw [ha0, ha1, hf]; simp [rz21E4Val, hv0, hv1]
    · have hf : f = fnLit 0 false :=
        boolFn1_ext_bool (by simp [fnLit, hf0]) (by simp [fnLit, hf1])
      have ha0 : fnAnd f (fnLit 0 false) = fnLit 0 false :=
        boolFn1_ext_bool (by simp [fnAnd, fnLit, hf0]) (by simp [fnAnd, fnLit, hf1])
      have ha1 : fnAnd f (fnLit 0 true) = fnZero 1 :=
        boolFn1_ext_bool (by simp [fnAnd, fnZero, fnLit]) (by simp [fnAnd, fnZero, hf1])
      rw [ha0, ha1, hf]; simp [rz21E4Val, hlf0, hlf1]; norm_num
    · have hf : f = fnOne 1 := boolFn1_ext_bool hf0 hf1
      have ha0 : fnAnd f (fnLit 0 false) = fnLit 0 false :=
        boolFn1_ext_bool (by simp [fnAnd, fnLit, hf0]) (by simp [fnAnd, fnLit, hf1])
      have ha1 : fnAnd f (fnLit 0 true) = fnLit 0 true :=
        boolFn1_ext_bool (by simp [fnAnd, fnLit, hf0]) (by simp [fnAnd, fnLit, hf1])
      rw [ha0, ha1, hf]; simp [rz21E4Val, hlf0, hlf1, hv0, hv1]; norm_num
  var_pair_le i := by
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    obtain ⟨hlf0, hlf1, hv0, hv1⟩ := boolFn1_distinct
    simp [rz21E4Val, hlf0, hlf1, hv0, hv1]; norm_num

/-- **`[RZ21-E4]` Sharpness of the `+ 2` Constant in `Lemma 5.2` & `Theorem 5.5`:**
Proves that `rz21E4SymWitness` is a valid symmetric `BPMeasure 1` attaining `val (fnZero 1) = 2`
while `dAvg (fnZero 1) = 0` (`2 * dAvg (fnZero 1) = 0 < 2`), showing the `+ 2` additive
constant in `symmetric_bp_measure_le_dAvg` and `orbSet_bpMeasure_le` cannot be omitted. -/
theorem rz21_e4_plus_two_sharpness :
    IsSymmetricBPMeasure rz21E4SymWitness ∧
    dAvg (fnZero 1) = 0 ∧
    rz21E4SymWitness.val (fnZero 1) = 2 ∧
    2 * dAvg (fnZero 1) < rz21E4SymWitness.val (fnZero 1) ∧
    (∀ {n : Nat}, 1 ≤ n → ∀ (μ : BPMeasure n), IsSymmetricBPMeasure μ →
      ∀ f : BoolFn n, μ.val f ≤ 2 * (dAvg f + 2)) ∧
    (∀ {n : Nat}, 1 ≤ n → ∀ (μ : BPMeasure n) (f : BoolFn n),
      ∑ g ∈ orbSet f, μ.val g ≤ 2 * ((orbSet f).card : ℝ) * (dAvg f + 2)) := by
  have hsym : IsSymmetricBPMeasure rz21E4SymWitness := by
    intro f i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    dsimp [rz21E4SymWitness, rz21E4Val]
    by_cases h0 : f = fnZero 1
    · subst h0; rw [show negInput (fnZero 1) 0 = fnZero 1 from rfl]
    · by_cases h1 : f = fnOne 1
      · subst h1; rw [show negInput (fnOne 1) 0 = fnOne 1 from rfl]
      · simp only [h0, h1, or_self, ↓reduceIte]; split_ifs <;> norm_num
  have hd0 : dAvg (fnZero 1) = 0 := by
    rcases dAvg_split_on (n := 1) (S := ∅) (f := fnZero 1) (fun _ _ => by funext _; rfl) with
      ⟨_, _, hd⟩ | ⟨i, hi, _⟩
    · exact hd
    · exact absurd hi (Finset.notMem_empty i)
  have hv0 : rz21E4SymWitness.val (fnZero 1) = 2 := by simp [rz21E4SymWitness, rz21E4Val]
  refine ⟨hsym, hd0, hv0, by linarith,
    fun hn μ hμ f => symmetric_bp_measure_le_dAvg hn μ hμ f,
    fun hn μ f => orbSet_bpMeasure_le hn μ f⟩

/-- **`[RZ21-E5]` Repaired Appendix A `290`-Axiom & Non-Additivity Witness:**
Bundles kernel-verified `checkAll290BPMAxioms` across `μ`, `μ'`, and `μ''` together with
`appA_nonadditivity_repaired` (`μ(x₀∧x₁)=2`, `μ'(x₀∧¬x₁)=2`, `μ''(¬x₀)=2`, `BP̃ ≤ 4 < 6`). -/
theorem rz21_e5_appA_verification :
    (checkAll290BPMAxioms appAMuNat = true ∧
     checkAll290BPMAxioms appAMuPrimeNat = true ∧
     checkAll290BPMAxioms appAMuDoublePrimeNat = true) ∧
    (let f1 : BoolFn 2 := fnAnd (fnLit 0 true) (fnLit 1 true)
     let f2 : BoolFn 2 := fnAnd (fnLit 0 true) (fnLit 1 false)
     let f3 : BoolFn 2 := fnLit 0 false
     appAMuNat f1 = 2 ∧ appAMuPrimeNat f2 = 2 ∧ appAMuDoublePrimeNat f3 = 2 ∧
     (2 : ℝ) ≤ amortRank (bpPreorder 2) (single (some f1)) ∧
     (2 : ℝ) ≤ amortRank (bpPreorder 2) (single (some f2)) ∧
     (2 : ℝ) ≤ amortRank (bpPreorder 2) (single (some f3)) ∧
     amortRank (bpPreorder 2) (listToMulti bpFourEdgeWitness.sinks) ≤ 4 ∧
     amortRank (bpPreorder 2) (listToMulti bpFourEdgeWitness.sinks) <
       amortRank (bpPreorder 2) (single (some f1)) +
       amortRank (bpPreorder 2) (single (some f2)) +
       amortRank (bpPreorder 2) (single (some f3))) :=
  ⟨appA_all_290_axioms_verified, appA_nonadditivity_repaired⟩

/-! ## Section 2: Semigroup Preorder Duality, `Cor 1.2`, & Measure Landscape -/

/-- **TR21-035 Semigroup Duality & Submodular Landscape Synthesis (§§1–4):**
Unifies `RZ21SemigroupPreorderDualityCore` and `RZ21FarkasAmortizedDualityTheorem`
(`Theorem 4.1`, `Theorem 4.3`, `Corollary 4.9`, `Corollary 1.2` `CC̃ ≤ 4n - 2`,
Examples 3.11–3.12 with `m + 2` threshold & `2/3`) with `ConicalJuntaAndNonnegRankCore`
(`farkas_system_dichotomy`), `Raz92SubmodularBarrierTheorem` (`Khrapchenko` `n²` &
`Shannon` `2^n / (4n)`), `CJZ18TensorDegenerationAndDeborderingCore` (`Props 6 & 7`), and
`StronglyExpMonotoneSpanAtlas` (`pitassi_robere_atlas`). Conjecture 1.3 (`mCC̃ = mCC`)
is intentionally left open. -/
theorem tr21_035_semigroup_duality_and_linear_ceiling_synthesis :
    -- (1) General semigroup preorder rank hierarchy & Theorem 4.1 / 4.3 / Cor 4.9 duality:
    ((∀ {F : Type} [Fintype F] [DecidableEq F] (G : GoodGenSystem F) (s : Multi F),
        amortRank G s ≤ (catRank G s : ℝ) ∧ (catRank G s : ℝ) ≤ (rank G s : ℝ)) ∧
     (∀ {F : Type} [Fintype F] [DecidableEq F] (G : GoodGenSystem F) (s : Multi F),
        ∃ μstar : QAdditiveMonotone G,
          (evalQ μstar.val s : ℝ) = amortRank G s ∧
          ∀ μ : RAdditiveMonotone G, evalR μ.val s ≤ (evalQ μstar.val s : ℝ)) ∧
     (∀ {F : Type} [Fintype F] [DecidableEq F] (G : GoodGenSystem F) (u v : Multi F),
        ((∀ μ : RAdditiveMonotone G, evalR μ.val u ≤ evalR μ.val v) ↔
          (∀ μ : QAdditiveMonotone G, evalQ μ.val u ≤ evalQ μ.val v)) ∧
        ((∀ μ : QAdditiveMonotone G, evalQ μ.val u ≤ evalQ μ.val v) ↔
          (∃ (k : Nat) (t : Multi F), 1 ≤ k ∧
            GenPreorder G.gens (addMulti (smulMulti k u) t) (addMulti (smulMulti k v) t))))) ∧
    -- (2) Concrete dualities (`F̃ = F`, `BP̃`, `CC̃`, `mCC̃`) & Corollary 1.2 (`CC̃ ≤ 4n - 2`):
    ((∀ {n : Nat} (f : BoolFn n),
        amortRank (formulaPreorder n) (single (some f)) = (minDeMorganLeafSize f : ℝ)) ∧
     (∀ {n : Nat}, 1 ≤ n → ∀ (f : BoolFn n), ∃ μstar : CCMeasure n,
        μstar.val f = amortRank (ccPreorder n) (single (some f)) ∧
        ∀ μ : CCMeasure n, μ.val f ≤ μstar.val f) ∧
     (∀ {n : Nat} (f : BoolFn n),
        (1 ≤ n → amortRank (ccPreorder n) (single (some f)) ≤ 4 * (n : ℝ) - 2) ∧
        (n = 0 → amortRank (ccPreorder n) (single (some f)) = 0))) ∧
    -- (3) Examples 3.11–3.12 (`m + 2` threshold & `2/3`):
    ((rank ex311System (single 1) = 2 ∧ catRank ex311System (single 1) = 1 ∧
        amortRank ex311System (single 1) = 1 ∧
        ∀ m : Nat, 2 ≤ m → rank ex311System (smulMulti m (single 1)) = m + 2) ∧
     (rank ex312System (single 1) = 2 ∧ catRank ex312System (single 1) = 2 ∧
        amortRank ex312System (single 1) = (2 : ℝ) / 3)) ∧
    -- (4) Anchors (`Raz92`, `Farkas`, `CJZ18`, `PitassiRobereAtlas`):
    ((∀ n : Nat, (Raz92SubmodularBarrierTheorem.khrapchenkoMeasure n).val (parityFn n) = (n : ℝ) ^ 2 ∧
        (n : ℝ) ^ 2 ≤ (minDeMorganLeafSize (parityFn n) : ℝ)) ∧
     (∀ {n : Nat}, 10 ≤ n → ∃ f : BoolFn n,
        (∀ C : Raz92SubmodularMeasureCore.BoolDAG n,
          C.WellFormed → C.eval = f → 2 ^ n / (4 * n) < C.size) ∧
        (∀ μ : SubmodularMeasure n, μ.val f ≤ 4 * (n : ℝ) - 2)) ∧
     (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
        (N : Nat) (W S : List (Fin N → F)),
        (∃ ψ : Fin N → F, (∀ w ∈ W, ConicalJuntaAndNonnegRankCore.vecDot w ψ ≤ 0) ∧
          (∀ s ∈ S, ConicalJuntaAndNonnegRankCore.vecDot s ψ < 0)) ∨
        (∃ s₀ ∈ S, ConicalJuntaAndNonnegRankCore.InCone F (W ++ S) (-s₀))) ∧
     (∀ (F : Type) [CommRing F] {k d : Nat}, 1 ≤ k → ∀ {κ : Fin k → Type}
        [∀ j, Fintype (κ j)] (s : AFTExplicitOrderThreeTensorRank.TensorD F k κ),
        CJZ18TensorDegenerationAndDeborderingCore.borderRankDegD s d =
          CJZ18TensorDegenerationAndDeborderingCore.borderRankDegErrD s d (k * d - d)) ∧
     StronglyExpMonotoneSpanAtlas.PitassiRobereAtlas) := by
  refine ⟨⟨fun G s => ⟨amortRank_le_catRank G s, by exact_mod_cast catRank_le_rank G s⟩,
      fun G s => amortRank_eq_max_qAdditiveMonotone G s,
      fun G u v => ⟨(duality_zero_ineq_iff G u v).1, (duality_zero_ineq_iff G u v).2.1⟩⟩,
    ⟨fun f => (formula_amort_duality f).choose_spec.2.1,
      fun hn f => cc_amort_duality hn f,
      fun f => cc_amort_linear_ceiling f⟩,
    ⟨ex311_separations_and_m_plus_2_threshold, ex312_separations⟩,
    ⟨Raz92SubmodularBarrierTheorem.khrapchenko_parity_eq_sq,
      fun hn => Raz92SubmodularBarrierTheorem.shannon_exponential_dag_contrast hn,
      fun _ _ _ _ N W S => ConicalJuntaAndNonnegRankCore.farkas_system_dichotomy N W S,
      fun _ _ {k _} hk {_} _ s => CJZ18TensorDegenerationAndDeborderingCore.cjz18_prop_7 hk s,
      StronglyExpMonotoneSpanAtlas.pitassi_robere_atlas⟩⟩

/-! ## Section 3: Orbit Catalytic Swap-Gate BPs (`Theorem 1.4 / 5.13`) & Machine Bridges -/

/-- **Catalytic Swap-Gate Branching Programs & Computational Model Bridges (§5):**
Synthesizes `TR21-035` Section 5 (`Lemma 5.4`, `Theorem 5.5`, `Theorem 5.7`, `Lemma 5.8`,
`Lemma 5.12`, `Theorem 5.13 / 1.4`, `CatSwapBP.toDetBP_eval` into `GR20.DetBP`) together with
`GR20NechiporukLowerBoundsAndModelsCore` (`parity_formula_vs_comparator_separation`,
`parity_restriction_wire_resistance`), `KMPS25CollapsingCatalyticClassesTheorem` (`Potechin '17`
& `CatBP`), `CatalyticNondetLossyAndAmortizedAtlas.treeEval_raz92_and_potechin17_barrier_bridge`,
and `HeytingFPBinaryBridge` (`CorePolyTimeFn ↔ BMPolyTimeFn`). -/
theorem tr21_035_catalytic_swap_bp_and_model_bridge_synthesis :
    -- (1) Orbit partition (`Lem 5.4`), ANF span (`Lem 5.8`), & `CatSwapBP` (`Lem 5.12`, `Thm 1.4 / 5.13`):
    ((∀ {n : Nat} (f : BoolFn n),
        (∀ g ∈ spanF2 (orbSet f), anfDeg g ≤ anfDeg f) ∧
        (spanF2 (orbSet f)).card ≤ 2 ^ (∑ k ∈ Finset.range (anfDeg f + 1), n.choose k)) ∧
     (∀ {n : Nat} (f : BoolFn n),
        ∃ (P : SwapProg n (orbSet f).card) (lbl : Fin (orbSet f).card ≃ orbSet f),
          2 ^ n * P.edges = 2 * (orbSet f).card * minDepthSum f ∧
          P.edges ≤ 2 * (orbSet f).card * n ∧
          ∀ x : Fin n → Bool, P.evalState x (fun w => (lbl w).1 (fun _ => false)) = fun w => (lbl w).1 x) ∧
     (∀ {n : Nat} (f : BoolFn n), ∃ (m : Nat) (P : CatSwapBP n m),
        1 ≤ m ∧ m ≤ 2 ^ ((∑ k ∈ Finset.range (anfDeg f + 1), n.choose k) - 1) ∧
        P.totalEdges ≤ 24 * m * n ∧ P.totalEdges ≤ 12 * (spanF2 (orbSet f)).card * n ∧
        P.Computes f)) ∧
    -- (2) `CatSwapBP.toDetBP` & `GR20` comparator-vs-formula separation:
    ((∀ {n m : Nat} (hn : 0 < n) (P : CatSwapBP n m) {f : BoolFn n},
        P.Computes f → ∀ (j : Fin m) (x : Fin n → Bool),
          (P.toDetBP hn j).eval x = f x ∧ (P.toDetBP hn j).toCompCircuit.eval x = f x) ∧
     (∀ {n : Nat}, 1 ≤ n →
        (∃ C : ComparatorCircuitValueRobustnessCore.CompCircuit,
          C.WellFormed ∧ C.varCount = n ∧ C.numWires = 2 * n ∧ C.gateCount ≤ 4 * (n - 1) ∧
          ∀ x : Fin n → Bool,
            C.eval (GR20ComparatorCircuitLowerBoundsCore.finToWord x) = parityFn n x) ∧
        n ^ 2 ≤ Hastad98FormulaShrinkCore.minLeafSize (parityFn n))) ∧
    -- (3) `KMPS25` (`Potechin '17` amortized cap vs `CatBP`) & `HeytingFPBinaryBridge`:
    ((∀ {n : Nat} (hn : 1 ≤ n)
        (fs : Fin (2 ^ (2 ^ n - 1)) → ((Fin n → Bool) → Bool)) (T : Nat),
        2 * n < T →
        ¬ (T * 2 ^ (2 ^ n - 1) ≤
          (KMPS25CollapsingCatalyticClassesTheorem.potechinUniversalBP hn (2 ^ (2 ^ n - 1)) fs).totalNodes)) ∧
     (∀ f : List Bool → List Bool,
        HeytingFPBinaryBridge.CorePolyTimeFn f ↔ HeytingFPBinaryBridge.BMPolyTimeFn f) ∧
     (∀ (R : HeytingRefutationLattice.SearchProblem)
        (S : HeytingFPBinaryBridge.BMVerifiableSearchProblem) (d : Nat),
        HeytingFPBinaryBridge.BMPolyReduces R S.toSearchProblem →
        HeytingFPBinaryBridge.BMPolyReduces R (HeytingFPBinaryBridge.bmSearchNegDeg d S.toSearchProblem) →
        HeytingFPBinaryBridge.InBMFP R)) :=
  ⟨⟨fun f => spanOrb_anfDeg_and_card f, fun f => orbSwapBP_exists f, fun f => rz21_theorem_5_13 f⟩,
   ⟨fun hn P _ hf j x => P.toDetBP_eval hn hf j x,
    fun hn => GR20NechiporukLowerBoundsAndModelsCore.parity_formula_vs_comparator_separation hn⟩,
   ⟨fun hn fs T hT => (KMPS25CollapsingCatalyticClassesTheorem.potechin17_amortized_bottleneck_cap
        hn fs T hT).2,
    HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis.1,
    HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis.2.2.2.1⟩⟩

/-! ## Section 4: Peano-Free Barrier Synthesis & Isolated Peano Consistency Capstone -/

/-- **Peano-Free Four-Barrier & TR21-035 Synthesis:**
Unifies the choice-free/Peano-free barrier stack (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
`PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis`, and `CatalyticNondetLossyAndAmortizedAtlas`)
with `TR21-035`'s linear `4n - 2` ceiling and `24mn` / `12|H|n` catalytic swap-gate theorem
and all five verified errata `[RZ21-E1..E5]`, without assuming `Consistent Peano`. -/
theorem tr21_035_peano_free_barrier_synthesis :
    ((∀ {n : Nat} (f : BoolFn n),
        (1 ≤ n → amortRank (ccPreorder n) (single (some f)) ≤ 4 * (n : ℝ) - 2) ∧
        (n = 0 → amortRank (ccPreorder n) (single (some f)) = 0)) ∧
     (∀ {n : Nat} (f : BoolFn n), ∃ (m : Nat) (P : CatSwapBP n m),
        1 ≤ m ∧ m ≤ 2 ^ ((∑ k ∈ Finset.range (anfDeg f + 1), n.choose k) - 1) ∧
        P.totalEdges ≤ 24 * m * n ∧ P.totalEdges ≤ 12 * (spanF2 (orbSet f)).card * n ∧
        P.Computes f)) ∧
    ((∀ L Γ Δ, Nonempty (SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
        Nonempty (SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (SecondOrderBoundedArith.VTC0Proof L Γ Δ) →
        Nonempty (SecondOrderBoundedArith.VNC1Proof L Γ Δ)) ∧
     IsEmpty (SecondOrderBoundedArith.V0CalcProof [] []
       [.bExStr 1 (.len 0) ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
    ((¬ ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang) ∧
     ((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
     (∀ {S invDenom : Nat → Nat} (F : NaturalProofsBarrier.PRFEnsemble S),
        NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : NaturalProofsBarrier.TruthTableProperty,
          ¬ (NaturalProofsBarrier.ConstructiveProperty P ∧
            NaturalProofsBarrier.LargeDensity P invDenom ∧
            NaturalProofsBarrier.UsefulAgainstBitSize P S))) ∧
    ((∀ L : List Bool → Bool,
        OracleComplexityClasses.InNPA CircuitClosureOracle.bstar L →
        OracleComplexityClasses.InPA CircuitClosureOracle.bstar L) ∧
     (OracleComplexityClasses.InNPA AlgebrizationBarrier.sepOracle
        (CircuitClosureOracle.satBool AlgebrizationBarrier.sepOracle) ∧
      ¬ OracleComplexityClasses.InPA
          (AlgebrizationBarrier.algExtOracle AlgebrizationBarrier.sepOracle)
          (CircuitClosureOracle.satBool AlgebrizationBarrier.sepOracle))) :=
  ⟨⟨fun f => cc_amort_linear_ceiling f, fun f => rz21_theorem_5_13 f⟩,
   ⟨PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.1,
    PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.1,
    PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
   ⟨GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
    NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier⟩,
   ⟨AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.1,
    AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.2⟩⟩

section PeanoCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Isolated `[Entailment.Consistent Peano]` Grand Synthesis Capstone:**
Quarantines arithmetic consistency (`FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano`)
to this final capstone uniting `TR21-035` (`tr21_035_semigroup_duality_and_linear_ceiling_synthesis`,
`tr21_035_catalytic_swap_bp_and_model_bridge_synthesis`, `[RZ21-E1..E5]`) with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`,
`AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`, and
`CatalyticNondetLossyAndAmortizedAtlas.catalytic_nondet_lossy_and_amortized_grand_atlas`. -/
theorem tr21_035_peano_grand_atlas_capstone [Entailment.Consistent Peano] :
    ((checkAll290BPMAxioms appAMuNat = true ∧
      checkAll290BPMAxioms appAMuPrimeNat = true ∧
      checkAll290BPMAxioms appAMuDoublePrimeNat = true) ∧
     (∀ {n : Nat} (f : BoolFn n),
        (1 ≤ n → amortRank (ccPreorder n) (single (some f)) ≤ 4 * (n : ℝ) - 2) ∧
        (n = 0 → amortRank (ccPreorder n) (single (some f)) = 0)) ∧
     (∀ {n : Nat} (f : BoolFn n), ∃ (m : Nat) (P : CatSwapBP n m),
        1 ≤ m ∧ m ≤ 2 ^ ((∑ k ∈ Finset.range (anfDeg f + 1), n.choose k) - 1) ∧
        P.totalEdges ≤ 24 * m * n ∧ P.totalEdges ≤ 12 * (spanF2 (orbSet f)).card * n ∧
        P.Computes f)) ∧
    ((∀ L : BKLS16CatalyticNondetAndHierarchyCore.Lang,
        (KMPS25CollapsingCatalyticClassesTheorem.InL L →
          KMPS25CollapsingCatalyticClassesTheorem.InCL L) ∧
        (KMPS25CollapsingCatalyticClassesTheorem.InCL L ↔
          KMPS25CollapsingCatalyticClassesTheorem.InCUL L) ∧
        (KMPS25CollapsingCatalyticClassesTheorem.InCUL L ↔
          BKLS16CatalyticNondetAndHierarchyCore.InCNL L) ∧
        (BKLS16CatalyticNondetAndHierarchyCore.InCNL L ↔
          KMPS25CollapsingCatalyticClassesTheorem.InCPrL L) ∧
        (BKLS16CatalyticNondetAndHierarchyCore.InCNL L ↔
          BKLS16CatalyticNondetAndHierarchyCore.InCNL (fun x => ¬ L x)) ∧
        (KMPS25CollapsingCatalyticClassesTheorem.InCPrL L →
          BKLS16CatalyticNondetAndHierarchyCore.InZPP L)) ∧
     (∀ {n : Nat} (hn : 10 ≤ n)
        (fs : Fin (2 ^ (2 ^ n - 1)) → ((Fin n → Bool) → Bool)),
          (KMPS25CollapsingCatalyticClassesTheorem.potechinUniversalBP
            (n := n) (by omega) (2 ^ (2 ^ n - 1)) fs).totalNodes * (4 * n) <
            2 ^ n * 2 ^ (2 ^ n - 1)) ∧
     (Peano ⊬ NaturalProofsBarrier.switchedGuardASTSentence) ∧
     (Peano ⊬ OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨⟨rz21_e5_appA_verification.1,
    fun f => cc_amort_linear_ceiling f,
    fun f => rz21_theorem_5_13 f⟩,
   ⟨CatalyticNondetLossyAndAmortizedAtlas.catalytic_nondet_lossy_and_amortized_grand_atlas.1,
    fun hn fs =>
      CatalyticNondetLossyAndAmortizedAtlas.catalytic_nondet_lossy_and_amortized_grand_atlas.2.1
        hn fs,
    CatalyticNondetLossyAndAmortizedAtlas.catalytic_nondet_lossy_and_amortized_grand_atlas.2.2.1.2,
    GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩⟩

end PeanoCapstone

end PNP.RZ21SubmodularFormalMeasuresAtlas
