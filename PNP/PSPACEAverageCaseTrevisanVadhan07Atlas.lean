/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.TV07MultilinearArithmetizationAndDSRCore
import PNP.TV07RandomSelfCorrectionAndBootstrapCore
import PNP.TV07WorstToAverageAndSharpnessTheorem
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.Nisan91AC0DesignCore
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Trevisan–Vadhan (2007) Uniform Worst-to-Average-Case Reduction for `PSPACE` & Five Bridges

This capstone atlas unites the three preceding Trevisan–Vadhan (2007) formalization modules
(`PNP.TV07MultilinearArithmetizationAndDSRCore`, `PNP.TV07RandomSelfCorrectionAndBootstrapCore`,
`PNP.TV07WorstToAverageAndSharpnessTheorem`, formalizing Luca Trevisan and Salil Vadhan,
*"Pseudorandomness and Average-Case Complexity Via Uniform Reductions"*, *Computational Complexity*
16(4):331–364, 2007, `doi:10.1007/s00037-007-0233-x`; conference version *17th IEEE CCC '02*,
pp. 129–138, `doi:10.1109/ccc.2002.1004348`) and connects them through five live public
cross-module bridges:

1. **Self-Reducible `TQBF` Bridge (`PNP.SelfReduciblePSPACE`):**
   Compiles every `PNP.FiniteSearch.Formula qs.length` with quantifier prefix `qs : List Bool`
   into a Trevisan–Vadhan `QBF qs.length`, proves exact semantic equivalence with
   `PNP.SelfReduciblePSPACE.evalQBF`, builds the arithmetized `BoundedQBFCandidate`
   `tv07ArithQBFCandidate` passing every 3-call Bellman local test (`qbfLocalTest`), and links
   `TV07` random-line self-correction with `no_uniform_qbf_collapsing_solver`.
2. **Alternation and `APTIME = PSPACE` Bridge (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Connects `CKSAPTimeEqPSPACETheorem.qbfATM` and its `PSPACE` path-replay evaluator `dfsEval`
   directly to `tv07TopPoly` / `evalTV07Layer`, uniting `aptime_pspace_simulations` with the
   Trevisan–Vadhan worst-case-to-average-case `BPP` collapse for `qbfATM`.
3. **Combinatorial Designs and Nisan–Wigderson PRG Bridge (`PNP.Nisan91AC0DesignCore`):**
   Instantiates the Nisan–Wigderson generator `tv07NWGenerator D f` over any `(ℓ, a)`-design
   `D : NisanDesign m t ℓ a` (and specifically the algebraic polynomial-graph design `polyDesign`),
   proves Yao next-bit predictor extraction with outside-bit fixing (`tv07_nw_distinguisher_to_predictor`)
   and bounded `≤ a` coordinate dependence (`tv07_nw_other_bit_depends_on_inter`), and unites this
   with `tv07_uniform_derandomization_dichotomy` (`PSPACE ≠ BPP ⇒` average-case hard `L_TV`).
4. **Regular Languages (`P ⊆ BPP`) vs `PSPACE` Average-Case Hardness Bridge (`PNP.FiniteAutomata`):**
   Compiles fixed-length slices of every compiled DFA language (`PNP.FiniteAutomata.compile words` /
   `decideWord words`) into explicit `QBFBody n` formulas whose multilinear arithmetizations
   `arithBody (ZMod p)` have degree `≤ n` and match `decideWord words` on `{0, 1}^n`, contrasting
   worst-case deterministic regular languages with `PSPACE`-complete `L_TV`.
5. **Grand Barrier Synthesis Bridge (`PNP.GrandBarrierSynthesis`):**
   Unites the complete Trevisan–Vadhan (2007) arithmetization, self-correction, bootstrapping,
   win-win dichotomy, and sharpness witnesses with the choice-free constructive core
   (`unconditional_constructive_separations_choice_free`, strictly non-legacy conjuncts), the
   seven-way `¬ InP satWord` equivalence (`seven_way_not_inP_satWord_equivalence`), the
   Razborov–Rudich natural-proofs barrier (`razborov_rudich_natural_proofs_barrier`), and the
   Williams algorithmic lower-bound frontier (`williams_faster_sat_implies_circuit_lower_bound`).
-/

set_option autoImplicit false

namespace PNP.PSPACEAverageCaseTrevisanVadhan07Atlas

open scoped BigOperators
open PNP.TV07MultilinearArithmetizationAndDSRCore
open PNP.TV07RandomSelfCorrectionAndBootstrapCore
open PNP.TV07WorstToAverageAndSharpnessTheorem
open PNP.FiniteSearch
open PNP.SelfReduciblePSPACE
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.Nisan91AC0DesignCore

/-! ## Section 1: Bridge 1 — Self-Reducible `TQBF` (`PNP.SelfReduciblePSPACE`) -/

/-- Translates a propositional `PNP.FiniteSearch.Formula n` into a `TV07` `QBFBody n`. -/
def formulaToQBFBody {n : ℕ} : Formula n → QBFBody n
  | .var i => .var i
  | .falsum => .const false
  | .conj f g => .conj (formulaToQBFBody f) (formulaToQBFBody g)
  | .neg f => .neg (formulaToQBFBody f)

/-- `formulaToQBFBody f` has identical Boolean semantics to `Formula.eval f` on every assignment. -/
theorem evalBody_formulaToQBFBody {n : ℕ} (f : Formula n) (a : Fin n → Bool) :
    evalBody (formulaToQBFBody f) a = f.eval a := by
  induction f with
  | var i => rfl
  | falsum => rfl
  | conj f g ihf ihg => simp [formulaToQBFBody, evalBody, Formula.eval, ihf, ihg]
  | neg f ih => simp [formulaToQBFBody, evalBody, Formula.eval, ih]

/-- Translates a `PNP.SelfReduciblePSPACE` prenex `QBF` instance `(qs : List Bool, f : Formula qs.length)`
(`true` = `∃`, `false` = `∀`) into a Trevisan–Vadhan `QBF qs.length`. -/
def selfRedToTV07 (qs : List Bool) (f : Formula qs.length) : QBF qs.length where
  quant i := if qs[i.val]'i.isLt then .exist else .univ
  body := formulaToQBFBody f

/-- Helper lemma: `evalQBFPartial` on `selfRedToTV07 (q :: qs) f` with variable `0` fixed to `b`
matches `evalQBFPartial` on `selfRedToTV07 qs (f.restrict b)` at every elimination depth `r ≤ qs.length`. -/
private theorem evalQBFPartial_selfRed_cons (q : Bool) (qs : List Bool)
    (f : Formula (q :: qs).length) (b : Bool) :
    ∀ (r : ℕ) (hr : r ≤ qs.length) (a : Fin (q :: qs).length → Bool),
      evalQBFPartial (selfRedToTV07 (q :: qs) f) r (by simp; omega) (Function.update a 0 b) =
        evalQBFPartial (selfRedToTV07 qs (f.restrict b)) r hr (fun i => a i.succ)
  | 0, _, a => by
    simp only [evalQBFPartial, selfRedToTV07, evalBody_formulaToQBFBody, Formula.eval_restrict]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [extend]
    · simp [extend]
  | r + 1, hr, a => by
    dsimp only [evalQBFPartial]
    have hidx_eq : (⟨(q :: qs).length - (r + 1), by simp⟩ : Fin (q :: qs).length) =
        (⟨qs.length - (r + 1), by omega⟩ : Fin qs.length).succ := by
      apply Fin.ext
      simp only [List.length_cons, Fin.val_succ]
      omega
    have hne : (⟨qs.length - (r + 1), by omega⟩ : Fin qs.length).succ ≠ (0 : Fin (q :: qs).length) :=
      Fin.succ_ne_zero _
    have hq_eq : (selfRedToTV07 (q :: qs) f).quant ⟨(q :: qs).length - (r + 1), by simp⟩ =
        (selfRedToTV07 qs (f.restrict b)).quant ⟨qs.length - (r + 1), by omega⟩ := by
      rw [hidx_eq]
      simp [selfRedToTV07]
    have hcomm : ∀ c : Bool,
        Function.update (Function.update a 0 b)
          ⟨(q :: qs).length - (r + 1), by simp⟩ c =
        Function.update (Function.update a
          (⟨qs.length - (r + 1), by omega⟩ : Fin qs.length).succ c) 0 b := by
      intro c
      rw [hidx_eq, Function.update_comm hne]
    have hsucc_upd : ∀ c : Bool,
        (fun i : Fin qs.length =>
          Function.update a (⟨qs.length - (r + 1), by omega⟩ : Fin qs.length).succ c i.succ) =
        Function.update (fun i : Fin qs.length => a i.succ) ⟨qs.length - (r + 1), by omega⟩ c := by
      intro c
      funext i
      by_cases hi : i = ⟨qs.length - (r + 1), by omega⟩
      · rw [hi]; simp
      · have hsi : i.succ ≠ (⟨qs.length - (r + 1), by omega⟩ : Fin qs.length).succ :=
          fun h => hi (Fin.succ_inj.mp h)
        rw [Function.update_of_ne hsi, Function.update_of_ne hi]
    rw [hq_eq, hcomm false, hcomm true]
    rw [evalQBFPartial_selfRed_cons q qs f b r (by omega),
      evalQBFPartial_selfRed_cons q qs f b r (by omega)]
    rw [hsucc_upd false, hsucc_upd true]

/-- **Exact Semantic Equivalence (`evalQBF_selfRedToTV07`):**
Trevisan–Vadhan `evalQBF (selfRedToTV07 qs f)` agrees identically with
`PNP.SelfReduciblePSPACE.evalQBF qs f` on every prenex `QBF` instance. -/
theorem evalQBF_selfRedToTV07 :
    ∀ (qs : List Bool) (f : Formula qs.length),
      TV07MultilinearArithmetizationAndDSRCore.evalQBF (selfRedToTV07 qs f) =
        PNP.SelfReduciblePSPACE.evalQBF qs f
  | [], f => by
    change evalBody (formulaToQBFBody f) (fun _ => false) = f.eval Fin.elim0
    rw [evalBody_formulaToQBFBody]
    congr 1
    funext i
    exact Fin.elim0 i
  | q :: qs, f => by
    unfold TV07MultilinearArithmetizationAndDSRCore.evalQBF
    have hlen : (q :: qs).length = qs.length + 1 := rfl
    change evalQBFPartial (selfRedToTV07 (q :: qs) f) (qs.length + 1) (le_refl _)
        (fun _ => false) = _
    dsimp only [evalQBFPartial]
    have hzero : (⟨(q :: qs).length - (qs.length + 1), by simp⟩ : Fin (q :: qs).length) = 0 := by
      apply Fin.ext; simp
    rw [hzero]
    rw [evalQBFPartial_selfRed_cons q qs f false qs.length (le_refl _),
      evalQBFPartial_selfRed_cons q qs f true qs.length (le_refl _)]
    have h0 : evalQBFPartial (selfRedToTV07 qs (f.restrict false)) qs.length (le_refl _)
        (fun _ => false) =
        TV07MultilinearArithmetizationAndDSRCore.evalQBF (selfRedToTV07 qs (f.restrict false)) := rfl
    have h1 : evalQBFPartial (selfRedToTV07 qs (f.restrict true)) qs.length (le_refl _)
        (fun _ => false) =
        TV07MultilinearArithmetizationAndDSRCore.evalQBF (selfRedToTV07 qs (f.restrict true)) := rfl
    rw [h0, h1, evalQBF_selfRedToTV07 qs (f.restrict false),
      evalQBF_selfRedToTV07 qs (f.restrict true)]
    cases q <;> simp [selfRedToTV07, PNP.SelfReduciblePSPACE.evalQBF]

/-- Total `BoundedQBFCandidate` obtained by executing the Trevisan–Vadhan linearized arithmetization
`evalTV07Layer` over `ZMod p` (`Fact (Nat.Prime p)`) through all `(tv07Ops φ).length` layers at `0^n`. -/
def tv07ArithQBFCandidate (p : ℕ) [Fact (Nat.Prime p)] : BoundedQBFCandidate :=
  fun qs f =>
    let φ := selfRedToTV07 qs f
    some (decide (evalTV07Layer (F := ZMod p) φ (tv07Ops φ).length (0 : Fin qs.length → ZMod p) ≠ 0))

/-- `tv07ArithQBFCandidate p` evaluates identically to `some (SelfReduciblePSPACE.evalQBF qs f)`
for every prime `p`. -/
theorem tv07ArithQBFCandidate_eq (p : ℕ) [Fact (Nat.Prime p)]
    (qs : List Bool) (f : Formula qs.length) :
    tv07ArithQBFCandidate p qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f) := by
  unfold tv07ArithQBFCandidate
  dsimp only
  congr 1
  rw [evalTV07Layer_eq (ZMod p) (selfRedToTV07 qs f) _ (le_refl _)]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← evalQBF_selfRedToTV07 qs f]
  exact (tv07_top_ne_zero_iff_evalQBF (ZMod p) (selfRedToTV07 qs f)).1

/-- `tv07ArithQBFCandidate p` passes every 3-call Bellman local game test `qbfLocalTest`. -/
theorem tv07ArithQBFCandidate_passes_local_tests (p : ℕ) [Fact (Nat.Prime p)]
    (qs : List Bool) (f : Formula qs.length) :
    qbfLocalTest (tv07ArithQBFCandidate p) qs f = true :=
  (passesQBFLocalTests_iff_correct (tv07ArithQBFCandidate p)).mpr
    (tv07ArithQBFCandidate_eq p) qs f

/-- **Bridge 1 (`tv07_self_reducible_pspace_bridge`):**
Unites Trevisan–Vadhan linearized arithmetization & random-line self-correction with
`PNP.SelfReduciblePSPACE`:
1. `tv07ArithQBFCandidate p` passes every 3-call Bellman local test `qbfLocalTest` and agrees with
   `qbfWord (encodeQBF qs f)`;
2. Any `1 / (4 * (d + 1))`-average-case solver for `L_TV` on `selfRedToTV07 qs f` decides
   `qbfWord (encodeQBF qs f)` with worst-case `BPP` probability `≥ 3/4` (and amplified `≤ 2^{-(q+1)}`);
3. Combined with `no_uniform_qbf_collapsing_solver`. -/
theorem tv07_self_reducible_pspace_bridge (p : ℕ) [Fact (Nat.Prime p)] :
    (∀ qs f, qbfLocalTest (tv07ArithQBFCandidate p) qs f = true) ∧
    (∀ qs f, tv07ArithQBFCandidate p qs f = some (qbfWord (encodeQBF qs f))) ∧
    (∀ (qs : List Bool) (f : Formula qs.length) (d : ℕ),
      tv07DegreeBound (selfRedToTV07 qs f) ≤ d → d + 1 < p →
      ∀ S : TV07LayerAvgSolver (p := p) (selfRedToTV07 qs f) d,
        3 * p ^ qs.length ≤
          (Finset.univ.filter fun y : Fin qs.length → ZMod p =>
            tv07DecideQBF S.eval (selfRedToTV07 qs f) d y = qbfWord (encodeQBF qs f)).card * 4) ∧
    ¬ ∃ e : Nat, ∀ A : SATCertificate.Word → Bool, QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : SATCertificate.Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ OracleQBF.Sat A x) := by
  refine ⟨tv07ArithQBFCandidate_passes_local_tests p, ?_, ?_, no_uniform_qbf_collapsing_solver⟩
  · intro qs f
    rw [tv07ArithQBFCandidate_eq p qs f, qbfWord_encode_eq_evalQBF]
  · intro qs f d hd hdp S
    rw [qbfWord_encode_eq_evalQBF, ← evalQBF_selfRedToTV07 qs f]
    exact (tv07_pspace_avg_to_worst_case_bpp (selfRedToTV07 qs f) hd hdp S).2.2.1

/-! ## Section 2: Bridge 2 — `APTIME = PSPACE` (`PNP.CKSAPTimeEqPSPACETheorem`) -/

/-- **Bridge 2 (`tv07_cks_aptime_pspace_bridge`):**
Connects Trevisan–Vadhan arithmetization and worst-case-to-average-case `BPP` recovery directly to
`CKSAPTimeEqPSPACETheorem`:
1. The alternating `qbfATM` and its `PSPACE` path-replay evaluator `dfsEval` agree identically with
   `tv07TopPoly (ZMod p) (selfRedToTV07 qs f) (0^n) ≠ 0` for every prime `p`;
2. Any `1 / (4 * (d + 1))`-average-case solver for `L_TV` decides `qbfATM` in worst-case `BPP`
   with `≥ 3/4` accuracy;
3. Paired with the `APTIME = PSPACE` simulation suite (`aptime_pspace_simulations`). -/
theorem tv07_cks_aptime_pspace_bridge (p : ℕ) [Fact (Nat.Prime p)] :
    (∀ (qs : List Bool) (f : Formula qs.length),
      let φ := selfRedToTV07 qs f
      (qbfATM.eval qs.length ⟨qs, f⟩ = true ↔
        MvPolynomial.eval (0 : Fin qs.length → ZMod p) (tv07TopPoly (ZMod p) φ) ≠ 0) ∧
      dfsEval qbfATM ⟨qs, f⟩ qs.length [] =
        decide (evalTV07Layer (F := ZMod p) φ (tv07Ops φ).length (0 : Fin qs.length → ZMod p) ≠ 0)) ∧
    (∀ (qs : List Bool) (f : Formula qs.length) (d : ℕ),
      tv07DegreeBound (selfRedToTV07 qs f) ≤ d → d + 1 < p →
      ∀ S : TV07LayerAvgSolver (p := p) (selfRedToTV07 qs f) d,
        3 * p ^ qs.length ≤
          (Finset.univ.filter fun y : Fin qs.length → ZMod p =>
            tv07DecideQBF S.eval (selfRedToTV07 qs f) d y = qbfATM.eval qs.length ⟨qs, f⟩).card * 4) ∧
    (∀ L, CKSAPTimeEqPSPACETheorem.PSPACE L → CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, CKSAPTimeEqPSPACETheorem.APTIME L →
      CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) := by
  refine ⟨?_, ?_, aptime_pspace_simulations.2.1, aptime_pspace_simulations.2.2⟩
  · intro qs f
    dsimp only
    have hq : qbfATM.eval qs.length ⟨qs, f⟩ =
        TV07MultilinearArithmetizationAndDSRCore.evalQBF (selfRedToTV07 qs f) := by
      rw [qbfATM_eval, evalQBF_selfRedToTV07]
    refine ⟨?_, ?_⟩
    · rw [hq]
      exact (tv07_top_ne_zero_iff_evalQBF (ZMod p) (selfRedToTV07 qs f)).1.symm
    · rw [(qbf_in_dspace qs f).1, ← evalQBF_selfRedToTV07 qs f]
      rw [evalTV07Layer_eq (ZMod p) (selfRedToTV07 qs f) _ (le_refl _)]
      exact (Bool.eq_iff_iff.mpr (by
        rw [decide_eq_true_eq]
        exact (tv07_top_ne_zero_iff_evalQBF (ZMod p) (selfRedToTV07 qs f)).1)).symm
  · intro qs f d hd hdp S
    rw [qbfATM_eval, ← evalQBF_selfRedToTV07 qs f]
    exact (tv07_pspace_avg_to_worst_case_bpp (selfRedToTV07 qs f) hd hdp S).2.2.1

/-! ## Section 3: Bridge 3 — Combinatorial `(ℓ, a)`-Designs & NW PRG (`PNP.Nisan91AC0DesignCore`) -/

/-- General Nisan–Wigderson pseudorandom generator instantiated with any `(ℓ, a)`-design
`D : NisanDesign m t ℓ a` and any Boolean hard function `f : (Fin ℓ → Bool) → Bool`:
maps a `t`-bit seed `z` to the `m`-bit string `i ↦ f (z|_{D.sets i})`. -/
def tv07NWGenerator {m t ℓ a : ℕ} (D : NisanDesign m t ℓ a)
    (f : (Fin ℓ → Bool) → Bool) (z : Fin t → Bool) : Fin m → Bool :=
  fun i => f (restrictBit (ℓ := ℓ) (D.sets i) z)

/-- Explicit NW next-bit predictor obtained by fixing the outside seed bits `z_out` off `D.sets i`,
evaluating the design generator on `mergeSeed (D.sets i) z_out x`, and applying `nextBitPred`. -/
def tv07NWPredictor {m t ℓ a : ℕ} (D : NisanDesign m t ℓ a)
    (f : (Fin ℓ → Bool) → Bool) (E : (Fin m → Bool) → Bool)
    (flip : Bool) (i : Fin m) (r₀ : Fin m → Bool) (z_out : Fin t → Bool)
    (x : Fin ℓ → Bool) : Bool :=
  nextBitPred E flip i r₀ (tv07NWGenerator D f (mergeSeed (D.sets i) z_out x))

/-- **Bounded Overlap Dependence (`tv07_nw_other_bit_depends_on_inter`):**
For any `j ≠ i`, the `j`-th output bit `tv07NWGenerator D f (mergeSeed (D.sets i) z_out x) j`
depends ONLY on coordinates of `x` corresponding to elements in `D.sets i ∩ D.sets j` (at most `a`
bits by `D.inter_le`): whenever `x₁` and `x₂` agree on `D.sets i ∩ D.sets j`, the `j`-th output
bit is identical! -/
theorem tv07_nw_other_bit_depends_on_inter {m t ℓ a : ℕ} (D : NisanDesign m t ℓ a)
    (f : (Fin ℓ → Bool) → Bool) (z_out : Fin t → Bool) {i j : Fin m}
    (x₁ x₂ : Fin ℓ → Bool)
    (hagree : ∀ p ∈ D.sets i ∩ D.sets j,
      mergeSeed (D.sets i) z_out x₁ p = mergeSeed (D.sets i) z_out x₂ p) :
    tv07NWGenerator D f (mergeSeed (D.sets i) z_out x₁) j =
      tv07NWGenerator D f (mergeSeed (D.sets i) z_out x₂) j := by
  unfold tv07NWGenerator
  congr 1
  funext k
  unfold restrictBit
  let es := finsetElems (D.sets j)
  cases hget : es[k.val]? with
  | none => rfl
  | some p =>
    dsimp only
    have hp_j : p ∈ D.sets j := by
      have hmem : p ∈ es := List.mem_of_getElem? hget
      exact mem_finsetElems.mp hmem
    by_cases hp_i : p ∈ D.sets i
    · exact hagree p (Finset.mem_inter.mpr ⟨hp_i, hp_j⟩)
    · rw [mergeSeed_of_not_mem z_out x₁ hp_i, mergeSeed_of_not_mem z_out x₂ hp_i]

/-- **Nisan–Wigderson Distinguisher-to-Predictor Reduction (`tv07_nw_distinguisher_to_predictor`):**
For ANY `(ℓ, a)`-design `D : NisanDesign m t ℓ a` (`1 ≤ m`), ANY Boolean function `f : (Fin ℓ → Bool) → Bool`,
and ANY distinguisher `E : (Fin m → Bool) → Bool`, there exist `i : Fin m`, `flip : Bool`,
`r₀ : Fin m → Bool`, and `z_out : Fin t → Bool` such that `tv07NWPredictor D f E flip i r₀ z_out`
agrees with `f` on `Fin ℓ → Bool` with advantage at least `distAdv (tv07NWGenerator D f) E / m`! -/
theorem tv07_nw_distinguisher_to_predictor {m t ℓ a : ℕ} (hm : 1 ≤ m)
    (D : NisanDesign m t ℓ a) (f : (Fin ℓ → Bool) → Bool) (E : (Fin m → Bool) → Bool) :
    ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool) (z_out : Fin t → Bool),
      distAdv (tv07NWGenerator D f) E / (m : ℚ) ≤
        unifProb (fun x : Fin ℓ → Bool =>
          tv07NWPredictor D f E flip i r₀ z_out x == f x) - (1 : ℚ) / 2 := by
  obtain ⟨i, flip, r₀, hy⟩ := yao_hybrid_next_bit_predictor hm (tv07NWGenerator D f) E
  let Q : (Fin t → Bool) → Bool := fun z =>
    nextBitPred E flip i r₀ (tv07NWGenerator D f z) == tv07NWGenerator D f z i
  obtain ⟨z_out, hz⟩ := exists_fixed_outside_ge_prob (D.card_eq i) Q
  refine ⟨i, flip, r₀, z_out, ?_⟩
  have hgen_eq : genProb (tv07NWGenerator D f) (fun y => nextBitPred E flip i r₀ y == y i) =
      unifProb Q := rfl
  have hpred_eq :
      (fun x : Fin ℓ → Bool => Q (mergeSeed (D.sets i) z_out x)) =
      (fun x : Fin ℓ → Bool => tv07NWPredictor D f E flip i r₀ z_out x == f x) := by
    funext x
    simp only [Q, tv07NWPredictor]
    congr 2
    unfold tv07NWGenerator
    rw [restrictBit_mergeSeed (D.card_eq i) z_out x]
  rw [hgen_eq] at hy
  rw [hpred_eq] at hz
  linarith

/-- **Bridge 3 (`tv07_nisan_design_nw_prg_bridge`):**
Unites Trevisan–Vadhan's uniform derandomization dichotomy (`PSPACE ≠ BPP → L_TV` average-case hard)
with `PNP.Nisan91AC0DesignCore.polyDesign` and the Nisan–Wigderson PRG reconstruction theorem
(`tv07_nw_distinguisher_to_predictor`). -/
theorem tv07_nisan_design_nw_prg_bridge
    (ℋ : HeuristicClass)
    (prime : ∀ {n : ℕ}, QBF n → ℕ) [∀ {n} (φ : QBF n), Fact (Nat.Prime (prime φ))]
    (deg : ∀ {n : ℕ}, QBF n → ℕ)
    (hdeg : ∀ {n : ℕ} (φ : QBF n), tv07DegreeBound φ ≤ deg φ)
    (hdp : ∀ {n : ℕ} (φ : QBF n), deg φ + 1 < prime φ) :
    (TQBFWorstCaseBPPVia ℋ prime deg ∨ LTVAvgHard ℋ prime deg) ∧
    (∀ (q ℓ a : ℕ) (hq : Nat.Prime q) (hℓ : ℓ ≤ q)
      (f : (Fin ℓ → Bool) → Bool) (E : (Fin (q ^ (a + 1)) → Bool) → Bool),
      let D := polyDesign q ℓ a hq hℓ
      (∀ i j : Fin (q ^ (a + 1)), i ≠ j → (D.sets i ∩ D.sets j).card ≤ a) ∧
      ∃ (i : Fin (q ^ (a + 1))) (flip : Bool) (r₀ : Fin (q ^ (a + 1)) → Bool)
        (z_out : Fin (q * q) → Bool),
        distAdv (tv07NWGenerator D f) E / ((q ^ (a + 1) : ℕ) : ℚ) ≤
          unifProb (fun x : Fin ℓ → Bool =>
            tv07NWPredictor D f E flip i r₀ z_out x == f x) - (1 : ℚ) / 2) := by
  refine ⟨(tv07_uniform_derandomization_dichotomy ℋ prime deg hdeg hdp).1, ?_⟩
  intro q ℓ a hq hℓ f E
  dsimp only
  have hm : 1 ≤ q ^ (a + 1) := Nat.one_le_pow (a + 1) q hq.pos
  exact ⟨(polyDesign q ℓ a hq hℓ).inter_le,
    tv07_nw_distinguisher_to_predictor hm (polyDesign q ℓ a hq hℓ) f E⟩

/-! ## Section 4: Bridge 4 — Regular Languages (`P ⊆ BPP`) vs `PSPACE` (`PNP.FiniteAutomata`) -/

/-- Exact propositional cube indicator `QBFBody n` matching a single target bit-vector
`w : List Bool` of length `n` (`w.length = n`): evaluates to `true` on `a : Fin n → Bool` iff
`List.ofFn a = w`. -/
def exactWordBody {n : ℕ} (w : List Bool) : QBFBody n :=
  if hw : w.length = n then
    (List.finRange n).foldr
      (fun i acc =>
        let litForm : QBFBody n := if w[i.val]'(by omega) then .var i else .neg (.var i)
        .conj litForm acc)
      (.const true)
  else
    .const false

/-- Helper: evaluating a foldr conjunction of literals matches `List.all`. -/
private theorem evalBody_foldr_conj {n : ℕ} (l : List (Fin n)) (litForm : Fin n → QBFBody n)
    (a : Fin n → Bool) :
    evalBody (l.foldr (fun i acc => .conj (litForm i) acc) (.const true)) a =
      l.all (fun i => evalBody (litForm i) a) := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldr_cons, evalBody, List.all_cons, ih]

/-- `exactWordBody w` evaluates to `true` on `a : Fin n → Bool` iff `List.ofFn a = w`. -/
theorem evalBody_exactWordBody {n : ℕ} (w : List Bool) (a : Fin n → Bool) :
    evalBody (exactWordBody (n := n) w) a = decide (List.ofFn a = w) := by
  unfold exactWordBody
  by_cases hw : w.length = n
  · simp only [hw, ↓reduceDIte]
    rw [evalBody_foldr_conj]
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      apply List.ext_getElem
      · simp [hw]
      · intro k hk1 hk2
        simp only [List.getElem_ofFn]
        have hk : k < n := by simp at hk1; exact hk1
        have hi := h ⟨k, hk⟩ (List.mem_finRange ⟨k, hk⟩)
        cases hb : w[k]'(by omega) with
        | true => simpa [evalBody, hb] using hi
        | false => simpa [evalBody, hb] using hi
    · intro heq i _
      have hi_eq : a i = w[i.val]'(by omega) := by
        have hget := congrArg (fun l : List Bool => l[i.val]?) heq
        rw [List.getElem?_ofFn, List.getElem?_eq_getElem (by omega)] at hget
        simp only [i.isLt, ↓reduceDIte] at hget
        exact Option.some.inj hget
      cases hb : w[i.val]'(by omega) with
      | true => simp [evalBody, hb, hi_eq]
      | false => simp [evalBody, hb, hi_eq]
  · simp only [hw, ↓reduceDIte]
    change false = decide (List.ofFn a = w)
    apply (Bool.eq_false_iff.mpr ?_).symm
    rw [ne_eq, decide_eq_true_eq]
    intro heq
    apply hw
    rw [← heq, List.length_ofFn]

/-- Compiles the fixed-length-`n` slice of any regular finite word list `words : List (List Bool)`
into a single propositional `QBFBody n`. -/
def wordListToQBFBody (n : ℕ) : List (List Bool) → QBFBody n
  | [] => .const false
  | w :: ws => .disj (exactWordBody (n := n) w) (wordListToQBFBody n ws)

/-- `wordListToQBFBody n words` matches `PNP.FiniteAutomata.decideWord words (List.ofFn a)`
identically on every `a : Fin n → Bool`. -/
theorem evalBody_wordListToQBFBody (n : ℕ) (words : List (List Bool)) (a : Fin n → Bool) :
    evalBody (wordListToQBFBody n words) a =
      PNP.FiniteAutomata.decideWord words (List.ofFn a) := by
  apply Bool.eq_iff_iff.mpr
  rw [PNP.FiniteAutomata.decideWord_iff]
  induction words with
  | nil => simp [wordListToQBFBody, evalBody]
  | cons w ws ih =>
    simp only [wordListToQBFBody, evalBody, Bool.or_eq_true, evalBody_exactWordBody,
      decide_eq_true_eq, List.mem_cons, ih]

/-- **Bridge 4 (`tv07_finite_automata_bridge`):**
Every regular finite-list language compiled by `PNP.FiniteAutomata.compile words` /
`decideWord words` has:
1. Exact worst-case deterministic DFA recognition (`Language.IsRegular`, `decideWord_iff`);
2. On every fixed input length `n`, an explicit multilinear polynomial `arithBody (ZMod p) (wordListToQBFBody n words)`
   of total degree `≤ n` matching `decideWord words (List.ofFn a)` identically on `{0, 1}^n`
   (zero error even without randomization, contrasted with `PSPACE`-complete `L_TV`'s worst-case
   `TQBF` vs average-case hardness dichotomy). -/
theorem tv07_finite_automata_bridge (p : ℕ) [Fact (Nat.Prime p)]
    (words : List (List Bool)) (n : ℕ) :
    Language.IsRegular ({ input | input ∈ words } : Language Bool) ∧
    (∀ input : List Bool, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
    ((arithBody (ZMod p) (wordListToQBFBody n words)).totalDegree ≤ n ∧
      ∀ a : Fin n → Bool,
        MvPolynomial.eval (boolVecToField (ZMod p) a)
          (arithBody (ZMod p) (wordListToQBFBody n words)) =
          boolToRing (ZMod p) (PNP.FiniteAutomata.decideWord words (List.ofFn a))) := by
  refine ⟨PNP.FiniteAutomata.list_language_regular words,
    PNP.FiniteAutomata.decideWord_iff words,
    totalDegree_arithBody_le (ZMod p) (wordListToQBFBody n words), fun a => ?_⟩
  rw [eval_arithBody_bool, evalBody_wordListToQBFBody]

/-! ## Section 5: Bridge 5 — Grand Barrier Synthesis (`PNP.GrandBarrierSynthesis`) -/

/-- **Bridge 5 (`tv07_grand_barrier_synthesis_bridge`):**
Unites the Trevisan–Vadhan (2007) `PSPACE` worst-to-average-case reduction, uniform derandomization
win-win, and sharpness witnesses with the choice-free constructive core and barrier theorems of
`PNP.GrandBarrierSynthesis` (strictly non-legacy conjuncts, zero Peano consistency hypotheses):
1. Choice-free constructive SAT equivalence & Shannon non-uniform lower bound
   (`unconditional_constructive_separations_choice_free`);
2. Seven-way `¬ InP satWord` equivalence (`seven_way_not_inP_satWord_equivalence`);
3. Razborov–Rudich natural-proofs barrier (`razborov_rudich_natural_proofs_barrier`);
4. Williams algorithmic lower-bound frontier (`williams_faster_sat_implies_circuit_lower_bound`). -/
theorem tv07_grand_barrier_synthesis_bridge :
    -- (1) Choice-free constructive core (`GrandBarrierSynthesis`):
    ((∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (2) Seven-way `¬ InP satWord` characterization (`GrandBarrierSynthesis`):
    ((¬ SATCertificate.InP SATCertificate.satWord) ↔
      (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    -- (3) Razborov–Rudich natural-proofs barrier & Williams frontier (`GrandBarrierSynthesis`):
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) ∧
    -- (4) Trevisan–Vadhan (2007) field-size sharpness & `ZMod 7` `decide` witnesses:
    ((let P : Polynomial (ZMod 3) := Polynomial.X ^ 3 - Polynomial.X;
        P ≠ 0 ∧ P.natDegree = 3 ∧ ∀ t : ZMod 3, P.eval t = 0) ∧
      (TV07MultilinearArithmetizationAndDSRCore.evalQBF qbfWitnessTrue = true ∧
        evalTV07Layer (F := ZMod 7) qbfWitnessTrue 5 (0 : Fin 2 → ZMod 7) = 1) ∧
      (TV07MultilinearArithmetizationAndDSRCore.evalQBF qbfWitnessFalse = false ∧
        evalTV07Layer (F := ZMod 7) qbfWitnessFalse 5 (0 : Fin 2 → ZMod 7) = 0)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  exact ⟨⟨hcf.1, hcf.2.1⟩,
    h7.1,
    ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
      PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound⟩,
    ⟨tv07_field_size_sharpness_zmod3,
      ⟨tv07_qbf2_true_witness_decide.1, tv07_qbf2_true_witness_decide.2.2⟩,
      ⟨tv07_qbf2_false_witness_decide.1, tv07_qbf2_false_witness_decide.2.2⟩⟩⟩

/-! ## Section 6: Unified Capstone Atlas (`pspace_average_case_trevisan_vadhan_07_atlas`) -/

/-- **Unified Capstone Atlas (`pspace_average_case_trevisan_vadhan_07_atlas`):**
Single self-contained entry point bundling the entire formalization of Luca Trevisan and Salil
Vadhan (2007, *Comput. Complexity* 16(4):331–364, `doi:10.1007/s00037-007-0233-x`; *CCC '02*,
`doi:10.1109/ccc.2002.1004348`) and all five live repository bridges:
1. **Linearized `TQBF` Arithmetization & Exact `2`-Query `DSR`**
   (`tv07_arith_pspace_complete_and_dsr`, `tv07_exists_suitable_prime`);
2. **Random-Line Self-Correction (`≥ 3/4`), Exponential Amplification (`≤ 2^{-(q+1)}`), & `DSR`
   Bootstrapping** (`tv07_random_line_self_correct_three_quarters`,
   `tv07_lineCorrectAmp_exp_accuracy`, `tv07_dsr_bootstrap_checker`);
3. **Worst-Case-to-Average-Case `BPP` Collapse & Uniform Derandomization Win-Win Dichotomy**
   (`tv07_pspace_avg_to_worst_case_bpp`, `tv07_uniform_derandomization_dichotomy`);
4. **Sharpness & Executable `decide` Witnesses** (`ZMod 3` degree-`3` vanishing, `ZMod 7`
   self-correction recovery on `6/7` and `45/49` lines, `2`-variable true/false `QBF`
   arithmetization, and `48/49` end-to-end `QBF` recovery);
5. **All Five Live Public Bridges** (`SelfReduciblePSPACE`, `CKSAPTimeEqPSPACETheorem`,
   `Nisan91AC0DesignCore`, `FiniteAutomata`, and `GrandBarrierSynthesis`, zero Peano hypotheses). -/
theorem pspace_average_case_trevisan_vadhan_07_atlas :
    -- (1) Linearized `TQBF` Arithmetization, `2`-Query `DSR`, & Bertrand Prime Fields:
    ((∀ {p : ℕ} [Fact (Nat.Prime p)] {n : ℕ} (φ : QBF n),
        (tv07Ops φ).length ≤ n * (n + 1) ∧
        (∀ k : ℕ, (tv07LayerPoly (ZMod p) φ k).totalDegree ≤ tv07DegreeBound φ) ∧
        (∀ k : ℕ, n ≤ k → (tv07LayerPoly (ZMod p) φ k).totalDegree ≤ 2 * n) ∧
        (MvPolynomial.eval (0 : Fin n → ZMod p) (tv07TopPoly (ZMod p) φ) ≠ 0 ↔
          TV07MultilinearArithmetizationAndDSRCore.evalQBF φ = true)) ∧
      (∀ d : ℕ, ∃ p : ℕ, Nat.Prime p ∧ 8 * (d + 1) < p ∧ p ≤ 16 * (d + 1) + 2)) ∧
    -- (2) Random-Line Self-Correction (`≥ 3/4`) & Worst-Case-to-Average-Case `TQBF ∈ BPP`:
    (∀ {n p d : ℕ} [Fact (Nat.Prime p)] (φ : QBF n),
      tv07DegreeBound φ ≤ d → d + 1 < p →
      ∀ S : TV07LayerAvgSolver (p := p) φ d,
        (3 * p ^ n ≤
          (Finset.univ.filter fun y : Fin n → ZMod p =>
            tv07DecideQBF S.eval φ d y =
              TV07MultilinearArithmetizationAndDSRCore.evalQBF φ).card * 4) ∧
        (∀ q : ℕ,
          (Finset.univ.filter fun ys : Fin (2 * (3 * q) + 1) → (Fin n → ZMod p) =>
            tv07DecideQBFAmp S.eval φ d q ys ≠
              TV07MultilinearArithmetizationAndDSRCore.evalQBF φ).card * 2 ^ (q + 1) ≤
            (p ^ n) ^ (2 * (3 * q) + 1))) ∧
    -- (3) Sharpness & Concrete `decide` Witnesses:
    ((∀ t : ZMod 3, fermatVanishZMod3 t = 0) ∧
      (countZMod7Vec1 (fun y =>
        decide (lineCorrectDeg2ZMod7 corruptedOracle1ZMod7 0 y = testPoly1ZMod7 0)) = 6) ∧
      (countZMod7Vec2 (fun y =>
        decide (lineCorrectDeg2ZMod7 corruptedOracle2ZMod7 0 y = testPoly2ZMod7 0)) = 45) ∧
      (TV07MultilinearArithmetizationAndDSRCore.evalQBF qbfWitnessTrue = true ∧
        TV07MultilinearArithmetizationAndDSRCore.evalQBF qbfWitnessFalse = false)) ∧
    -- (4) Five Live Public `PNP` Bridges (`SelfReduciblePSPACE`, `CKS`, `Nisan91`, `DFA`, `Barriers`):
    ((∀ (p : ℕ) [Fact (Nat.Prime p)] (qs : List Bool) (f : Formula qs.length),
        qbfLocalTest (tv07ArithQBFCandidate p) qs f = true) ∧
      (∀ L, CKSAPTimeEqPSPACETheorem.PSPACE L → CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ (q ℓ a : ℕ) (hq : Nat.Prime q) (hℓ : ℓ ≤ q)
        (f : (Fin ℓ → Bool) → Bool) (E : (Fin (q ^ (a + 1)) → Bool) → Bool),
        let D := polyDesign q ℓ a hq hℓ
        ∃ (i : Fin (q ^ (a + 1))) (flip : Bool) (r₀ : Fin (q ^ (a + 1)) → Bool)
          (z_out : Fin (q * q) → Bool),
          distAdv (tv07NWGenerator D f) E / ((q ^ (a + 1) : ℕ) : ℚ) ≤
            unifProb (fun x : Fin ℓ → Bool =>
              tv07NWPredictor D f E flip i r₀ z_out x == f x) - (1 : ℚ) / 2) ∧
      (∀ (words : List (List Bool)),
        Language.IsRegular ({ input | input ∈ words } : Language Bool)) ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
          PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)))) := by
  refine ⟨⟨fun {p} _ {n} φ => ?_, tv07_exists_suitable_prime⟩,
    fun {n p d} _ φ hd hdp S => ?_,
    ⟨tv07_zmod3_degree3_vanishes_everywhere_decide,
      tv07_zmod7_self_correct_count_decide.2.2.1,
      tv07_zmod7_bivar_self_correct_witness_decide.2.2.2.1,
      ⟨tv07_qbf2_true_witness_decide.1, tv07_qbf2_false_witness_decide.1⟩⟩,
    ⟨fun p _ qs f => tv07ArithQBFCandidate_passes_local_tests p qs f,
      aptime_pspace_simulations.2.1,
      fun q ℓ a hq hℓ f E =>
        tv07_nw_distinguisher_to_predictor (Nat.one_le_pow (a + 1) q hq.pos)
          (polyDesign q ℓ a hq hℓ) f E,
      PNP.FiniteAutomata.list_language_regular,
      ⟨tv07_grand_barrier_synthesis_bridge.1.2, tv07_grand_barrier_synthesis_bridge.2.2.1.1⟩⟩⟩
  · have h := tv07_arith_pspace_complete_and_dsr (p := p) φ
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · have h := tv07_pspace_avg_to_worst_case_bpp (p := p) φ hd hdp S
    exact ⟨h.2.2.1, h.2.2.2⟩

end PNP.PSPACEAverageCaseTrevisanVadhan07Atlas
