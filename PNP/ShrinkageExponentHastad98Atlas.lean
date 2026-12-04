/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import PNP.Hastad98FormulaShrinkCore
import PNP.Hastad98RestrictionShrink2Core
import PNP.Hastad98AndreevCubicFormulaLBTheorem
import PNP.BasisFormulaBalancing
import PNP.AC0ParityLowerBound
import PNP.BinaryCrossingLowerBound
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Håstad (1998) Quadratic De Morgan Shrinkage (`Γ = 2`) & Near-Cubic Formula Barrier

This atlas connects the unconditional formalization of Johan Håstad,
*The Shrinkage Exponent of de Morgan Formulas is 2*, SIAM Journal on Computing 27(1):48–64 (1998),
`doi:10.1137/s0097539794261556` (preliminary FOCS '93, pp. 114–123,
`doi:10.1109/sfcs.1993.366876`), across `Hastad98FormulaShrinkCore`,
`Hastad98RestrictionShrink2Core`, and `Hastad98AndreevCubicFormulaLBTheorem`, to four live
complexity-theory modules in this repository:

1. **`PNP.BasisFormulaBalancing` (`Section 1`):**
   Embeds `DMFormula n` into `BasisForm deMorganSig` (`maxArity = 2`) with linear AST blowup
   (`≤ 3 · L(φ) + 1` after constant simplification), transferring De Morgan leaf size directly to
   `dyadicToBForm` logarithmic depth `≤ 18 · log₂(3 · L(φ) + 1)` and polynomial balanced size.
2. **`PNP.AC0ParityLowerBound` (`Section 2`):**
   Establishes the exact identity `parityWord (List.ofFn x) = parityFn n x` and contrasts
   `PARITY`'s exponential `AC⁰` lower bound (`parity_ac0_exponential_lower_bound`,
   `parity_not_in_AC0`) against its exact `Θ(n²)` De Morgan formula size (`(2^k)²` for `n = 2^k`),
   its linear `n`-leaf `B_2` formula size, and its membership in uniform `P` (`parityWord_inP`).
3. **`PNP.BinaryCrossingLowerBound` (`Section 3`):**
   Synthesizes the non-uniform explicit De Morgan formula frontier (`Ω(n^{3 - o(1)})` for
   `andreevFn`) alongside the uniform one-tape `SAT` crossing-sequence barrier
   (`satWord_three_halves_lower_bound`, `not_nlogn_time_satWord`).
4. **`PNP.GrandBarrierSynthesis` (`Section 4`):**
   Integrates Håstad's `Γ = 2` shrinkage exponent, the `Ω(n^{3 - o(1)})` Andreev formula lower
   bound, and the `O(n)` general Boolean DAG circuit upper bound for `andreevFn` into the
   repository's unconditional lower-bound and barrier landscape.

## Honest Scope, Precision, and Related Prior Art

- **Polylogarithmic factor vs. Tal (2014):** Our shrinkage bound proves
  `𝔼_{R_p}[L*(φ|_ρ)] ≤ 10⁹ · p² · (log(1/p) + 2)² · L(φ) + 2` (matching Håstad 1998's `Γ = 2`
  shrinkage exponent up to a `polylog(1/p)` factor and yielding `n³ / (C · (log n + 2)⁷)` for
  Andreev's function). Tightening the polylogarithmic factor to Tal (2014)'s sharp
  `O(p² · L(φ) + p · √(L(φ)))` (giving `Ω(n³ / (log² n · log log n))` for Andreev) is a natural
  refinement left outside this module's scope.
- **Related Lean 4 prior art (`cslib-frontier@c46ba39b`):** Related formula-lower-bound
  formalizations in `cslib-frontier` (`commit c46ba39b`) include `Khrapchenko` (`n²` lower bound
  for `PARITY`), `Formula/Subbotovskaya.lean` (`Γ = 3/2` Subbotovskaya shrinkage),
  `Formula/Andreev.lean` (`Ω(n^{5/2})` Andreev lower bound via Subbotovskaya),
  `Formula/PseudorandomShrinkage.lean` (pseudorandom restriction shrinkage), and
  `MCSP/FormulaLowerBound.lean` (Hirahara–Santhanam 2017 MCSP formula lower bounds). By contrast,
  this 4-module development formalizes Håstad (1998)'s full unconditional De Morgan shrinkage
  exponent `Γ = 2` under `R_p` (with matching `PARITY_{2^k}` strict optimality) and the resulting
  near-cubic `Ω(n^{3 - o(1)})` explicit De Morgan formula lower bound for Andreev's function.
- **Open frontier beyond `n³`:** Proving an `Ω(n^{3 + ε})` De Morgan formula size lower bound
  for any explicit function in `NP` (or even `P`) remains a central open problem in circuit
  complexity; by the `O(n)` circuit upper bound `andreev_linear_boolCircuit`, the gap between
  De Morgan formulas and general Boolean circuits on `andreevFn` is already at least near-cubic.
-/

namespace PNP.ShrinkageExponentHastad98Atlas

open PNP.Hastad98FormulaShrinkCore
open PNP.Hastad98RestrictionShrink2Core
open PNP.Hastad98AndreevCubicFormulaLBTheorem
open PNP.GeneralFregeRobustness
open PNP.BasisFormulaBalancing
open PNP.AC0ParityLowerBound
open PNP.BinaryCrossingLowerBound
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Bridge to `PNP.BasisFormulaBalancing` (Log-Depth Formula Balancing) -/

private def dmArgAt {k : Nat} (args : Fin k → Bool) (i : Nat) : Bool :=
  if h : i < k then args ⟨i, h⟩ else false

/-- Connective signature for the De Morgan basis `{false, true, ¬, ∧, ∨}` with maximum arity `2`. -/
def deMorganSig : ConnectiveSig where
  numConns := 5
  arity := fun c =>
    match c.val with
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 2
    | _ => 2
  sem := fun c args =>
    match c.val with
    | 0 => false
    | 1 => true
    | 2 => !(dmArgAt args 0)
    | 3 => dmArgAt args 0 && dmArgAt args 1
    | _ => dmArgAt args 0 || dmArgAt args 1

/-- The De Morgan connective signature has maximum arity `2`. -/
theorem deMorganSig_maxArity : deMorganSig.maxArity = 2 := by
  decide

/-- Embed a De Morgan formula `DMFormula n` into `BasisForm deMorganSig`. -/
def dmFormulaToBasisForm {n : Nat} : DMFormula n → BasisForm deMorganSig
  | .const false => BasisForm.app ⟨0, by decide⟩ Fin.elim0
  | .const true => BasisForm.app ⟨1, by decide⟩ Fin.elim0
  | .lit i true => BasisForm.var i.val
  | .lit i false => BasisForm.app ⟨2, by decide⟩ (fun _ => BasisForm.var i.val)
  | .and a b =>
      BasisForm.app ⟨3, by decide⟩
        (fun j => if j.val = 0 then dmFormulaToBasisForm a else dmFormulaToBasisForm b)
  | .or a b =>
      BasisForm.app ⟨4, by decide⟩
        (fun j => if j.val = 0 then dmFormulaToBasisForm a else dmFormulaToBasisForm b)

/-- Semantic preservation: `dmFormulaToBasisForm φ` evaluates identically to `φ` on every
total assignment `ρ : Nat → Bool`. -/
theorem eval_dmFormulaToBasisForm {n : Nat} :
    ∀ (φ : DMFormula n) (ρ : Nat → Bool),
      (dmFormulaToBasisForm φ).eval ρ = φ.eval (fun i : Fin n => ρ i.val)
  | .const false, ρ => by
      simp [dmFormulaToBasisForm, BasisForm.eval_app, deMorganSig, DMFormula.eval]
  | .const true, ρ => by
      simp [dmFormulaToBasisForm, BasisForm.eval_app, deMorganSig, DMFormula.eval]
  | .lit i true, ρ => by
      simp [dmFormulaToBasisForm, BasisForm.eval_var, DMFormula.eval]
  | .lit i false, ρ => by
      rw [dmFormulaToBasisForm, BasisForm.eval_app]; rfl
  | .and a b, ρ => by
      have iha := eval_dmFormulaToBasisForm a ρ
      have ihb := eval_dmFormulaToBasisForm b ρ
      rw [dmFormulaToBasisForm, BasisForm.eval_app]
      change ((dmFormulaToBasisForm a).eval ρ && (dmFormulaToBasisForm b).eval ρ) =
        (a.eval (fun i => ρ i.val) && b.eval (fun i => ρ i.val))
      rw [iha, ihb]
  | .or a b, ρ => by
      have iha := eval_dmFormulaToBasisForm a ρ
      have ihb := eval_dmFormulaToBasisForm b ρ
      rw [dmFormulaToBasisForm, BasisForm.eval_app]
      change ((dmFormulaToBasisForm a).eval ρ || (dmFormulaToBasisForm b).eval ρ) =
        (a.eval (fun i => ρ i.val) || b.eval (fun i => ρ i.val))
      rw [iha, ihb]

private theorem formSize_dmFormulaToBasisForm_constFree {n : Nat} :
    ∀ (φ : DMFormula n), φ.ConstFree →
      (dmFormulaToBasisForm φ).formSize + 1 ≤ 3 * φ.leafSize
  | .const _, hcf => False.elim hcf
  | .lit _ true, _ => by
      simp [dmFormulaToBasisForm, BasisForm.formSize_var, DMFormula.leafSize]
  | .lit _ false, _ => by
      rw [dmFormulaToBasisForm, BasisForm.formSize_app]
      change 1 + (1 + 0) + 1 ≤ 3 * 1; omega
  | .and a b, hcf => by
      have ha := formSize_dmFormulaToBasisForm_constFree a hcf.1
      have hb := formSize_dmFormulaToBasisForm_constFree b hcf.2
      have hsz : (dmFormulaToBasisForm (.and a b)).formSize =
          1 + (dmFormulaToBasisForm a).formSize + (dmFormulaToBasisForm b).formSize := by
        rw [dmFormulaToBasisForm, BasisForm.formSize_app]
        change 1 + ((dmFormulaToBasisForm a).formSize + ((dmFormulaToBasisForm b).formSize + 0)) = _
        omega
      rw [hsz]; simp only [DMFormula.leafSize]; omega
  | .or a b, hcf => by
      have ha := formSize_dmFormulaToBasisForm_constFree a hcf.1
      have hb := formSize_dmFormulaToBasisForm_constFree b hcf.2
      have hsz : (dmFormulaToBasisForm (.or a b)).formSize =
          1 + (dmFormulaToBasisForm a).formSize + (dmFormulaToBasisForm b).formSize := by
        rw [dmFormulaToBasisForm, BasisForm.formSize_app]
        change 1 + ((dmFormulaToBasisForm a).formSize + ((dmFormulaToBasisForm b).formSize + 0)) = _
        omega
      rw [hsz]; simp only [DMFormula.leafSize]; omega

/-- After constant simplification, `dmFormulaToBasisForm φ.simplifyConst` has AST size at most
`3 · φ.leafSize + 1`. -/
theorem formSize_dmFormulaToBasisForm_simplify_le {n : Nat} (φ : DMFormula n) :
    (dmFormulaToBasisForm φ.simplifyConst).formSize ≤ 3 * φ.leafSize + 1 := by
  have hle := DMFormula.leafSize_simplifyConst_le φ
  rcases DMFormula.simplifyConst_const_or_constFree φ with ⟨b, hb⟩ | hcf
  · rw [hb]
    cases b
    · have h0 : (dmFormulaToBasisForm (.const false : DMFormula n)).formSize = 1 := rfl
      omega
    · have h1 : (dmFormulaToBasisForm (.const true : DMFormula n)).formSize = 1 := rfl
      omega
  · have hcf_sz := formSize_dmFormulaToBasisForm_constFree φ.simplifyConst hcf
    omega

/-- **Bridge 1 (`PNP.BasisFormulaBalancing`):**
Every De Morgan formula `φ : DMFormula n` compiles via `dyadicToBForm` to an equivalent standard
binary formula `ψ : BForm` of logarithmic depth `≤ 18 · log₂(3 · L(φ) + 1)` and polynomial size
`≤ 360 · (3 · L(φ) + 1)¹²`, directly linking De Morgan leaf-size shrinkage to balanced depth. -/
theorem dmFormula_dyadic_balance_bridge {n : Nat} (φ : DMFormula n) :
    let ψ := dyadicToBForm (dmFormulaToBasisForm φ.simplifyConst)
    (∀ ρ : Nat → Bool, ψ.bEval ρ = φ.eval (fun i : Fin n => ρ i.val)) ∧
    ψ.bDepth ≤ 18 * Nat.log2 (3 * φ.leafSize + 1) ∧
    ψ.bSize ≤ 360 * (3 * φ.leafSize + 1) ^ 12 := by
  intro ψ
  have hb := dyadicToBForm_bounds (dmFormulaToBasisForm φ.simplifyConst)
  rw [deMorganSig_maxArity] at hb
  have hsz := formSize_dmFormulaToBasisForm_simplify_le φ
  have hlog_mono : ∀ {a b : Nat}, a ≤ b → Nat.log2 a ≤ Nat.log2 b := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha; simp [Nat.log2]
    · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le ha) hab)
  refine ⟨fun ρ => ?_, ?_, ?_⟩
  · dsimp only [ψ]
    rw [bEval_dyadicToBForm, eval_dmFormulaToBasisForm, DMFormula.eval_simplifyConst]
  · calc ψ.bDepth ≤ (12 + 3 * 2) * Nat.log2 (dmFormulaToBasisForm φ.simplifyConst).formSize := hb.1
      _ ≤ 18 * Nat.log2 (3 * φ.leafSize + 1) := Nat.mul_le_mul_left 18 (hlog_mono hsz)
  · calc ψ.bSize ≤ 40 * 3 ^ 2 * (dmFormulaToBasisForm φ.simplifyConst).formSize ^ (8 + 2 * 2) := hb.2
      _ ≤ 360 * (3 * φ.leafSize + 1) ^ 12 := Nat.mul_le_mul_left 360 (Nat.pow_le_pow_left hsz 12)

/-! ## Section 2: Bridge to `PNP.AC0ParityLowerBound` (`PARITY` Across Circuit Models) -/

/-- Exact equivalence between `PNP.AC0ParityLowerBound.parityWord` on length-`n` words and
`Hastad98FormulaShrinkCore.parityFn n`. -/
theorem parityWord_ofFn {n : Nat} (x : Fin n → Bool) :
    parityWord (List.ofFn x) = parityFn n x := by
  unfold parityWord parityFn
  rw [List.ofFn_eq_map, List.foldl_map]

/-- **Bridge 2 (`PNP.AC0ParityLowerBound`):**
Unified four-model complexity profile of `PARITY`:
1. Exact semantic agreement `parityWord (List.ofFn x) = parityFn n x`;
2. Uniform polynomial time (`InP parityWord`) and exponential `AC⁰` lower bound (`¬ AC⁰`);
3. Exact De Morgan (`U_2`) formula leaf size `(2^k)²` with quadratic shrinkage tightness `p² · L*`;
4. Exact linear `B_2` (with `XOR`) formula leaf size `2^k`. -/
theorem parity_ac0_vs_demorgan_formula_contrast :
    (∀ {n : Nat} (x : Fin n → Bool), parityWord (List.ofFn x) = parityFn n x) ∧
    SATCertificate.InP parityWord ∧
    (∀ (d ℓ : Nat), 1 ≤ ℓ →
      ∃ n : Nat, ∀ C : AC0Circuit, C.WellFormed → C.varCount = n → C.depth ≤ d →
        4 * C.gates.length < 3 ^ ℓ →
          ¬ (∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, C.eval x = parityWord x)) ∧
    (∀ k : Nat, minLeafSize (parityFn (2 ^ k)) = (2 ^ k) ^ 2 ∧
      (parityB2Formula (2 ^ k)).leafSize = 2 ^ k) :=
  ⟨fun x => parityWord_ofFn x,
   parityWord_inP,
   fun d ℓ hℓ => parity_ac0_exponential_lower_bound d ℓ hℓ,
   fun k => ⟨parityPow2_minLeafSize_eq k, leafSize_parityB2Formula (2 ^ k)⟩⟩

/-! ## Section 3: Bridge to `PNP.BinaryCrossingLowerBound` (Explicit Lower-Bound Frontier) -/

/-- **Bridge 3 (`PNP.BinaryCrossingLowerBound`):**
Conjoins Håstad's non-uniform near-cubic `Ω(n^{3 - o(1)})` De Morgan formula lower bound for
`andreevFn` with the uniform one-tape `SAT` crossing-sequence lower bound (`Ω(n^{3/2})` /
`∉ DTIME(n log n)`). -/
theorem hastad98_andreev_vs_binary_crossing_frontier :
    (∀ {k : Nat}, 8 ≤ k →
      let m : Nat := 2 ^ k / k
      let n : Nat := 2 ^ k + k * m
      (n : ℝ) ^ 3 / ((4096 * 10 ^ 9 : ℝ) * (Real.log (n : ℝ) + 2) ^ 7) ≤
        (minLeafSize (andreevFn k m) : ℝ)) ∧
    (∀ (k m : Nat), ∃ C : BoolCircuit (2 ^ k + k * m),
      C.WellFormed ∧ (∀ z, C.eval z = andreevFn k m z) ∧ C.size ≤ 7 * (2 ^ k + k * m) + 5) ∧
    (¬∃ (p : BinaryMachine.Program) (c : Nat),
      ∀ x : BinaryCrossingLowerBound.Word,
        BinaryMachine.evaluate p x (c * (x.length + 1) * Nat.log2 (x.length + 2)) =
          some (SATCertificate.satWord x)) :=
  ⟨fun hk => hastad98_andreev_near_cubic_formula_lb hk,
   fun k m => andreev_linear_boolCircuit k m,
   not_nlogn_time_satWord⟩

/-! ## Section 4: Bridge to `PNP.GrandBarrierSynthesis` (Grand Lower-Bound Synthesis) -/

/-- **Bridge 4 (`PNP.GrandBarrierSynthesis`):**
Situates Håstad (1998)'s unconditional shrinkage exponent `Γ = 2` and near-cubic
`Ω(n^{3 - o(1)})` explicit De Morgan formula lower bound alongside the repository's unconditional
non-uniform (`diagonalHardLang ∉ P/poly`, `Σ₃^p` / `Σ₂^p` Kannan circuit lower bounds) and
balanced-formula foundations. -/
theorem hastad98_grand_lower_bound_synthesis :
    -- (1) Håstad (1998) exact shrinkage exponent `Γ = 2`:
    ((∀ {n : Nat} (φ : DMFormula n) {p : ℝ}, 0 < p → p ≤ 1 →
        restrExpect p (fun ρ => (minLeafSize (restrictEval φ.eval ρ) : ℝ)) ≤
          (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2 * (φ.leafSize : ℝ) + 2) ∧
     (∀ (k : Nat) {p : ℝ}, 0 ≤ p → p ≤ 1 →
        p ^ 2 * (minLeafSize (parityFn (2 ^ k)) : ℝ) ≤
          restrExpect p (fun ρ => (minLeafSize (restrictEval (parityFn (2 ^ k)) ρ) : ℝ)))) ∧
    -- (2) Near-cubic `Ω(n^{3 - o(1)})` Andreev De Morgan formula lower bound vs. `O(n)` DAG circuit:
    ((∀ {ε C : ℝ}, 0 < ε → 0 < C →
        ∃ k : Nat, 8 ≤ k ∧
          let m : Nat := 2 ^ k / k
          let n : Nat := 2 ^ k + k * m
          C * (n : ℝ) ^ ((3 : ℝ) - ε) < (minLeafSize (andreevFn k m) : ℝ)) ∧
     (∀ (k m : Nat), ∃ C : BoolCircuit (2 ^ k + k * m),
        C.WellFormed ∧ (∀ z, C.eval z = andreevFn k m z) ∧ C.size ≤ 7 * (2 ^ k + k * m) + 5)) ∧
    -- (3) Unconditional constructive non-uniform circuit separations from `GrandBarrierSynthesis`:
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     (∀ c k : Nat,
        PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
        ∀ n ≥ 2 ^ (c + k + 5),
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) :=
  ⟨⟨hastad98_shrinkage_exponent_eq_two.1, hastad98_shrinkage_exponent_eq_two.2.1⟩,
   ⟨fun hε hC => hastad98_andreev_beats_any_subcubic_exponent hε hC,
    fun k m => andreev_linear_boolCircuit k m⟩,
   ⟨unconditional_constructive_separations_choice_free.2.1,
    unconditional_constructive_separations_choice_free.2.2.1⟩⟩

end PNP.ShrinkageExponentHastad98Atlas
