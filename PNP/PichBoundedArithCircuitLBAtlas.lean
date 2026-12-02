/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PichTNC1FormulaApproxBarrier
import PNP.CircuitLowerBoundUnprovabilityAtlas
import PNP.VNC1AndQuantifiedPropAtlas
import PNP.MullerPichBoundedArithPhaseTransition

/-!
# Atlas: Circuit Lower Bounds in Bounded Arithmetic (Pich 2015)

This atlas collects the results of the three-module development of Ján Pich, *Circuit lower bounds
in bounded arithmetics*, Annals of Pure and Applied Logic 166(1):29–45, 2015
(`doi:10.1016/j.apal.2014.08.004`), and places them next to the surrounding unprovability
landscape already formalized in this library.

1. **Proved outright (`pich_nw_engine_atlas`).** Hybrid argument, Yao's next-bit predictor
   identity, two-sided Nisan–Wigderson reconstruction with explicit formula-size accounting, and
   the polynomial design.
2. **Proved outright (`pich_parity_nw_atlas`).** Parity is exactly balanced against every formula
   of size below its input length. Consequently the parity NW generator fools small formulas with
   advantage exactly `0`, including an explicit `p ^ 2 → p ^ 3` stretching instance for every size
   bound.
3. **`V⁰` (`pich_v0_atlas`).** Unprovability of witnessed lower bounds needs no hypothesis.
   Unprovability of the plain `∀ C ∃ x ∀ w` lower bound needs only the parity translation interface
   and no hardness assumption.
4. **`TNC¹`/`VNC¹` (`pich_tnc1_atlas`).** Given the NW translation interface, a proof of the circuit
   lower bound yields a formula approximation of `f`; contrapositively, average-case formula
   hardness of `f` rules out such proofs.
5. **Context (`pich_bounded_arith_circuit_lb_grand_atlas`).** Items 1–4 are bundled with the
   `V⁰`/`VTC⁰`/`VNC¹` witnessing contrast (`v0_vtc0_vnc1_unconditional_witnessing_contrast`), the
   Razborov/Pudlák circuit-lower-bound unprovability atlas
   (`circuit_lower_bound_unprovability_grand_atlas`), the `VNC¹` and quantified propositional
   atlas (`vnc1_and_quantified_prop_grand_atlas`), and the Müller–Pich phase-transition synthesis
   (`muller_pich_grand_synthesis`).

Scope notes. The translations from KPT students to NW distinguishers appear as named hypotheses
(`ParityNWStudentTranslation`, `NWStudentTranslation`). They are the parts of Pich's argument that
depend on his encoding of truth-table lower bounds. `TNC¹` enters only through its `NC¹`-witnessing
property, instantiated with the formalized `VNC¹` KPT calculus. The parity results concern De Morgan
formulas of size below the input length; they are not Håstad-style average-case `AC⁰` bounds. The
existence of functions in `SIZE(n ^ k)` that are hard on average for subexponential formulas remains
an open hypothesis, exactly as in Pich's theorem.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PichBoundedArithCircuitLBAtlas

open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.Depth3TC0AndPRFFrontier hiding Word
open PNP.ConstructiveKarpLipton hiding Word
open PNP.NaturalProofsBarrier hiding Word
open PNP.AC0ParityLowerBound hiding Word
open PNP.PichVTC0AndVNC1Unprovability
open PNP.PichBoundedArithCircuitLBCore
open PNP.PichV0UnconditionalUnprovability
open PNP.PichTNC1FormulaApproxBarrier

/-- **The Nisan–Wigderson engine.** Bundles the hybrid argument (`exists_hybrid_gap`), Yao's
next-bit predictor identity (`yaoPred_mass`), one- and two-sided NW reconstruction
(`nw_reconstruction`, `nw_reconstruction_abs`), and the hardness-to-pseudorandomness contrapositive
(`nw_fools_of_formulaHard`). -/
theorem pich_nw_engine_atlas :
    (type_of% @exists_hybrid_gap) ∧
    (type_of% @yaoPred_mass) ∧
    (type_of% @nw_reconstruction) ∧
    (type_of% @nw_reconstruction_abs) ∧
    (type_of% @nw_fools_of_formulaHard) :=
  ⟨@exists_hybrid_gap, @yaoPred_mass, @nw_reconstruction, @nw_reconstruction_abs,
    @nw_fools_of_formulaHard⟩

/-- **Explicit designs and parity.** Bundles the root bound behind the polynomial design
(`card_roots_polyOf_sub_lt`), the perfect balance of parity against small formulas
(`agreeMass_parity_small`, `parity_formulaHard`), perfect fooling by the parity NW generator
(`parity_nw_adv_eq_zero`), and the explicit stretching instance for every size bound
(`exists_stretching_parity_nw`). -/
theorem pich_parity_nw_atlas :
    (type_of% @card_roots_polyOf_sub_lt) ∧
    (type_of% @agreeMass_parity_small) ∧
    (type_of% @parity_formulaHard) ∧
    (type_of% @parity_nw_adv_eq_zero) ∧
    (type_of% @exists_stretching_parity_nw) :=
  ⟨@card_roots_polyOf_sub_lt, @agreeMass_parity_small, @parity_formulaHard,
    @parity_nw_adv_eq_zero, @exists_stretching_parity_nw⟩

/-- **`V⁰`.** Bundles `V⁰` KPT extraction (`v0_proof_gives_v0AC0Witness`), unconditional
unprovability of witnessed lower bounds (`v0_cannot_prove_witnessed_lb_len0`), and unprovability of
the plain lower bound under the parity translation interface alone
(`v0_cannot_prove_circuitLB_of_parity_translation`). -/
theorem pich_v0_atlas :
    (type_of% @v0_proof_gives_v0AC0Witness) ∧
    (type_of% @v0_cannot_prove_witnessed_lb_len0) ∧
    (type_of% @v0_cannot_prove_circuitLB_of_parity_translation) :=
  ⟨@v0_proof_gives_v0AC0Witness, @v0_cannot_prove_witnessed_lb_len0,
    @v0_cannot_prove_circuitLB_of_parity_translation⟩

/-- **`TNC¹`/`VNC¹`.** Bundles `VNC¹` KPT extraction (`vnc1_proof_gives_tnc1Witness`), the
subexponential formula-approximation consequence of breaking `NW_f`
(`formula_approx_of_nw_break_pow`), the barrier for any theory with `NC¹` witnessing
(`no_nc1_witnessing_of_hard`), and its `VNC¹` instances (`vnc1_proof_gives_formula_approx`,
`vnc1_cannot_prove_circuitLB_of_formulaHard`). -/
theorem pich_tnc1_atlas :
    (type_of% @vnc1_proof_gives_tnc1Witness) ∧
    (type_of% @formula_approx_of_nw_break_pow) ∧
    (type_of% @no_nc1_witnessing_of_hard) ∧
    (type_of% @vnc1_proof_gives_formula_approx) ∧
    (type_of% @vnc1_cannot_prove_circuitLB_of_formulaHard) :=
  ⟨@vnc1_proof_gives_tnc1Witness, @formula_approx_of_nw_break_pow, @no_nc1_witnessing_of_hard,
    @vnc1_proof_gives_formula_approx, @vnc1_cannot_prove_circuitLB_of_formulaHard⟩

/-- **Parity discharges the hardness hypothesis below the input length.** When the translation
interface produces distinguishers with `reconSize a S < m` against the parity NW generator, the
`VNC¹` barrier needs no hardness assumption: `parity_formulaHard` supplies it. For distinguishers
coming from `NC¹` students on exponentially long truth tables, `S` exceeds `m`. Parity then no
longer applies, and Pich's theorem needs an assumed hard function in `SIZE(n ^ k)`. -/
theorem vnc1_cannot_prove_circuitLB_of_parity_translation
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {n m a : Nat}
    {cVar xVar wVar : Nat} (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm sTerm : NumTerm}
    (hc_n : nTerm.hasStrVar cVar = false) (hc_s : sTerm.hasStrVar cVar = false)
    (hx_n : nTerm.hasStrVar xVar = false) (hx_s : sTerm.hasStrVar xVar = false)
    (hw_n : nTerm.hasStrVar wVar = false) (hw_s : sTerm.hasStrVar wVar = false)
    (g : Word → Bool) (fBit : SigmaB0Form)
    (hfc : fBit.hasStrVar cVar = false) (hfw : fBit.hasStrVar wVar = false)
    (ρ : Nat → Nat → Nat) (s : Nat → Nat)
    (hPoly : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0)
    (hn_eval : ∀ n, nTerm.eval (ρ n) (fun _ => []) = n)
    (hs_eval : ∀ n, sTerm.eval (ρ n) (fun _ => []) = s n)
    (hs_pos : ∀ n, 1 ≤ s n)
    (hf_eval : ∀ n (x : Word), satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = g x)
    (σ : NWDesign Λ n m a) (hn : 0 < n) (S : Nat) (hS : reconSize a S < m) (ε : ℝ) (hε : 0 < ε)
    (hT : NWStudentTranslation (TNC1Witness g s) parityFn σ S ε) :
    IsEmpty (SecondOrderKPTProof .vnc1
      [(cVar, circuitEncLenTerm nTerm sTerm)]
      [circuitWellFormedForm cVar nTerm sTerm (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
      [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit]) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact vnc1_cannot_prove_circuitLB_of_formulaHard hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s
    g fBit hfc hfw ρ s hPoly hn_eval hs_eval hs_pos hf_eval parityFn σ hn S ε hT
    (parity_formulaHard (reconSize a S) hS (ε / n) (div_pos hε hn'))

/-- **Grand atlas.** Bundles the four Pich atlases above, the parity instance of the `VNC¹`
barrier, and the surrounding formalized landscape: the `V⁰`/`VTC⁰`/`VNC¹` witnessing contrast,
the circuit-lower-bound unprovability atlas, the `VNC¹`/quantified propositional atlas, and the
Müller–Pich phase-transition synthesis. -/
theorem pich_bounded_arith_circuit_lb_grand_atlas :
    (type_of% pich_nw_engine_atlas) ∧
    (type_of% pich_parity_nw_atlas) ∧
    (type_of% pich_v0_atlas) ∧
    (type_of% pich_tnc1_atlas) ∧
    (type_of% @vnc1_cannot_prove_circuitLB_of_parity_translation) ∧
    (type_of% v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% PNP.CircuitLowerBoundUnprovabilityAtlas.circuit_lower_bound_unprovability_grand_atlas) ∧
    (type_of% PNP.CookMoriokaVNC1.vnc1_and_quantified_prop_grand_atlas) ∧
    (type_of% PNP.MullerPichBoundedArithPhaseTransition.muller_pich_grand_synthesis) :=
  ⟨pich_nw_engine_atlas, pich_parity_nw_atlas, pich_v0_atlas, pich_tnc1_atlas,
    @vnc1_cannot_prove_circuitLB_of_parity_translation,
    v0_vtc0_vnc1_unconditional_witnessing_contrast,
    PNP.CircuitLowerBoundUnprovabilityAtlas.circuit_lower_bound_unprovability_grand_atlas,
    PNP.CookMoriokaVNC1.vnc1_and_quantified_prop_grand_atlas,
    PNP.MullerPichBoundedArithPhaseTransition.muller_pich_grand_synthesis⟩

end PNP.PichBoundedArithCircuitLBAtlas
