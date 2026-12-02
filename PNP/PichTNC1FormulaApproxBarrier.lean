/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PichV0UnconditionalUnprovability

/-!
# The `TNC¹` Formula-Approximation Barrier (Pich 2015)

Ján Pich (*APAL* 166(1):29–45, 2015) shows that `TNC¹`, the true universal theory of `NC¹`
functions, cannot prove `SAT ∉ SIZE(n ^ (4k))` unless every function in `SIZE(n ^ k)` can be
approximated by subexponential-size formulas with non-negligible advantage. The argument has two
halves. First, `NC¹` KPT witnessing turns a proof into a constant-round `NC¹` student. Second, a
student that defeats the Nisan–Wigderson truth-table generator `NW_f` built from `f` yields, via
the hybrid argument and Yao's next-bit predictor, a small formula approximating `f`. This module
proves the second half outright. The first half comes from the formalized `VNC¹` KPT extraction,
connected through an explicit translation interface.

1. **Generator bits are as easy as `f` (Section 1).** If `f` has a formula of size `c`, then every
   output bit of `NW_{f, σ}` is a formula of size `≤ c` in the seed (`nwBitFormula_eval`,
   `nwBitFormula_size`). So when `f ∈ SIZE(n ^ k)`, the strings the generator produces are truth
   tables of small circuits, and a correct lower-bound student must handle them.
2. **Breaking the generator gives formula approximations (Section 2).** A formula distinguisher of
   size `s` with advantage `ε` yields a formula of size `reconSize a s` approximating `f` with
   advantage `ε / n` (`formula_approx_of_nw_break`). If `s + 1 ≤ 2 ^ t`, the approximating formula
   has size `≤ 2 ^ (a + t + 3)` (`formula_approx_of_nw_break_pow`). With `t` and `a`
   subpolynomial in the input length of `f`, this is the subexponential-size approximation in
   Pich's theorem. `formula_approx_of_polyDesign_break` specializes to the explicit polynomial
   design.
3. **The barrier (Section 3).** The interface `NWStudentTranslation` says that a witness yields a
   formula distinguisher of size `≤ S` with advantage `≥ ε` against `NW_{f, σ}`. Given it:
   - an `NC¹`-student witness gives `FormulaApproxAdvantage f (reconSize a S) (ε / n)`
     (`tnc1Witness_gives_formula_approx`);
   - any proof system whose proofs yield `NC¹` witnesses, as Pich shows for `TNC¹`, has no proof
     when `f` is `FormulaHard` (`no_nc1_witnessing_of_hard`);
   - for the formalized `VNC¹` KPT calculus, a proof gives the formula approximation
     (`vnc1_proof_gives_formula_approx`). Contrapositively, average-case formula hardness of `f`
     rules out every `VNC¹` proof of the circuit lower bound
     (`vnc1_cannot_prove_circuitLB_of_formulaHard`).

Scope: the reconstruction (hybrid argument, Yao predictor, design-based junta compression, formula
size accounting) is fully proved. Two parts are not. The translation from Pich's `NC¹` student to
an NW distinguisher, which depends on his encoding of `SAT` and truth-table lower bounds, is the
named hypothesis `NWStudentTranslation`. `TNC¹` appears only through its `NC¹`-witnessing property;
the proof system instantiated here is the formalized `VNC¹` calculus.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PichTNC1FormulaApproxBarrier

open Finset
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

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {n m a : Nat}

/-! ## Section 1: Generator bits are as easy as `f` -/

/-- The formula for output bit `j` of `NW_{f, σ}` in the seed variables. It substitutes into a formula
`Ff` for `f` the seed variable at each point of block `j`, numbering seed points via `e : Λ ≃ Fin
l`. -/
def nwBitFormula {l : Nat} (Ff : BFormula m) (σ : NWDesign Λ n m a) (e : Λ ≃ Fin l) (j : Fin n) :
    BFormula l :=
  Ff.subst (fun k => BFormula.var (e (σ.sets j k)))

/-- `nwBitFormula` computes output bit `j` of the NW generator on the seed `y ∘ e`. -/
theorem nwBitFormula_eval {l : Nat} (f : (Fin m → Bool) → Bool) (Ff : BFormula m)
    (hFf : ∀ x, Ff.eval x = f x) (σ : NWDesign Λ n m a) (e : Λ ≃ Fin l) (j : Fin n)
    (y : Fin l → Bool) : (nwBitFormula Ff σ e j).eval y = nwGen f σ (fun t => y (e t)) j := by
  unfold nwBitFormula nwGen
  rw [BFormula.eval_subst, hFf]
  rfl

/-- Each output bit of the NW generator has a formula no larger than the formula for `f`, because
substituting variables for variables does not increase size. -/
theorem nwBitFormula_size {l : Nat} (Ff : BFormula m) (σ : NWDesign Λ n m a) (e : Λ ≃ Fin l)
    (j : Fin n) : (nwBitFormula Ff σ e j).size ≤ Ff.size := by
  have := BFormula.size_subst_le Ff (fun k => BFormula.var (e (σ.sets j k))) 1 le_rfl
    (fun _ => by simp [BFormula.size])
  unfold nwBitFormula; omega

/-! ## Section 2: Breaking the generator gives formula approximations -/

/-- If the distinguisher has size `s < 2 ^ t`, the reconstruction size is at most `2 ^ (a + t + 3)`. -/
theorem reconSize_le_pow (a s t : Nat) (hs : s + 1 ≤ 2 ^ t) : reconSize a s ≤ 2 ^ (a + t + 3) := by
  unfold reconSize
  have h1 : 7 * 2 ^ a * (s + 1) ≤ 7 * 2 ^ a * 2 ^ t := Nat.mul_le_mul_left _ hs
  have h2 : 2 ^ (a + t + 3) = 8 * (2 ^ a * 2 ^ t) := by rw [pow_add, pow_add]; ring
  have h3 : 1 ≤ 2 ^ a * 2 ^ t := Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [h2]; nlinarith

/-- **Breaking `NW_f` yields a formula approximation of `f`.** A formula distinguisher `D` with
absolute advantage `≥ ε` gives `FormulaApproxAdvantage f (reconSize a (size D)) (ε / n)`. -/
theorem formula_approx_of_nw_break (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a) (hn : 0 < n)
    (D : BFormula n) (ε : ℝ) (hε : ε ≤ |adv D.eval (nwGen f σ)|) :
    FormulaApproxAdvantage f (reconSize a D.size) (ε / n) :=
  nw_breaks_give_approx f σ D hn ε hε

/-- Formula approximation is monotone in the size bound. -/
theorem formulaApprox_mono {f : (Fin m → Bool) → Bool} {S S' : Nat} {ε : ℝ} (h : S ≤ S')
    (hA : FormulaApproxAdvantage f S ε) : FormulaApproxAdvantage f S' ε := by
  obtain ⟨F, hF, hagree⟩ := hA
  exact ⟨F, hF.trans h, hagree⟩

/-- **Subexponential form.** A distinguisher of size below `2 ^ t` with advantage `≥ ε` yields a
formula of size `≤ 2 ^ (a + t + 3)` approximating `f` with advantage `ε / n`. -/
theorem formula_approx_of_nw_break_pow (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a)
    (hn : 0 < n) (t : Nat) (D : BFormula n) (hD : D.size + 1 ≤ 2 ^ t) (ε : ℝ)
    (hε : ε ≤ |adv D.eval (nwGen f σ)|) :
    FormulaApproxAdvantage f (2 ^ (a + t + 3)) (ε / n) :=
  formulaApprox_mono (reconSize_le_pow a D.size t hD) (formula_approx_of_nw_break f σ hn D ε hε)

/-- Specialization of `formula_approx_of_nw_break` to the polynomial design over `R`, where there are
`|R| ^ d` outputs and blocks meet in at most `d - 1` points. -/
theorem formula_approx_of_polyDesign_break (R : Type) [CommRing R] [IsDomain R] [Fintype R]
    [DecidableEq R] (d : Nat) (f : (Fin (Fintype.card R) → Bool) → Bool)
    (D : BFormula (Fintype.card (Fin d → R))) (ε : ℝ)
    (hε : ε ≤ |adv D.eval (nwGen f (polyDesign R d))|) :
    FormulaApproxAdvantage f (reconSize (d - 1) D.size) (ε / (Fintype.card R ^ d : Nat)) := by
  have h := formula_approx_of_nw_break f (polyDesign R d) Fintype.card_pos D ε hε
  have hc : ((Fintype.card (Fin d → R) : ℕ) : ℝ) = ((Fintype.card R ^ d : ℕ) : ℝ) := by
    rw [card_polyDesign_outputs]
  rwa [hc] at h

/-- **Hardness implies pseudorandomness, subexponential form.** Suppose `f` is `FormulaHard` at size
`2 ^ (a + t + 3)` and advantage `ε / n`. Then every formula of size below `2 ^ t` has advantage
below `ε` against `NW_{f, σ}`. -/
theorem nw_fools_of_hard_pow (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a) (hn : 0 < n)
    (t : Nat) (ε : ℝ) (hHard : FormulaHard f (2 ^ (a + t + 3)) (ε / n)) (D : BFormula n)
    (hD : D.size + 1 ≤ 2 ^ t) : |adv D.eval (nwGen f σ)| < ε := by
  by_contra hcon
  simp only [not_lt] at hcon
  exact hHard (formula_approx_of_nw_break_pow f σ hn t D hD ε hcon)

/-! ## Section 3: The witnessing interface and the `TNC¹`/`VNC¹` barrier -/

/-- The translation interface: the witness `Wit` yields a formula distinguisher of size at most `S`
with absolute advantage at least `ε` against `NW_{f, σ}`. This names the step of Pich's argument
that converts a KPT student for his encoded lower-bound statement into an NW distinguisher. -/
def NWStudentTranslation (Wit : Prop) (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a)
    (S : Nat) (ε : ℝ) : Prop :=
  Wit → ∃ D : BFormula n, D.size ≤ S ∧ ε ≤ |adv D.eval (nwGen f σ)|

/-- Any witness that the translation interface converts into an NW distinguisher yields a formula
approximation of `f`. -/
theorem formula_approx_of_witness {Wit : Prop} (f : (Fin m → Bool) → Bool)
    (σ : NWDesign Λ n m a) (hn : 0 < n) (S : Nat) (ε : ℝ)
    (hT : NWStudentTranslation Wit f σ S ε) (hW : Wit) :
    FormulaApproxAdvantage f (reconSize a S) (ε / n) := by
  obtain ⟨D, hD, hadv⟩ := hT hW
  exact formulaApprox_mono (reconSize_mono a hD) (formula_approx_of_nw_break f σ hn D ε hadv)

/-- **Pich's formula-approximation consequence.** If the circuit lower bound for `g` has an `NC¹` KPT
witness and the translation interface holds, then `f` is approximated by formulas of size
`reconSize a S` with advantage `ε / n`. -/
theorem tnc1Witness_gives_formula_approx (g : Word → Bool) (s : Nat → Nat)
    (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a) (hn : 0 < n) (S : Nat) (ε : ℝ)
    (hT : NWStudentTranslation (TNC1Witness g s) f σ S ε) (hW : TNC1Witness g s) :
    FormulaApproxAdvantage f (reconSize a S) (ε / n) :=
  formula_approx_of_witness f σ hn S ε hT hW

/-- **Barrier for any theory with `NC¹` witnessing.** Let `P` be a type of proofs, each of which
yields an `NC¹` KPT witness (the property Pich establishes for `TNC¹`). If the translation
interface holds and `f` is `FormulaHard` at size `reconSize a S` and advantage `ε / n`, then `P`
is empty. -/
theorem no_nc1_witnessing_of_hard {P : Type} (g : Word → Bool) (s : Nat → Nat)
    (hWit : P → TNC1Witness g s) (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a)
    (hn : 0 < n) (S : Nat) (ε : ℝ) (hT : NWStudentTranslation (TNC1Witness g s) f σ S ε)
    (hHard : FormulaHard f (reconSize a S) (ε / n)) : IsEmpty P :=
  ⟨fun π => hHard (tnc1Witness_gives_formula_approx g s f σ hn S ε hT (hWit π))⟩

/-- Under the translation interface, average-case formula hardness of `f` makes `g`
`NC1RefutationResistant` at size `s`. -/
theorem nc1RefutationResistant_of_hard (g : Word → Bool) (s : Nat → Nat)
    (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a) (hn : 0 < n) (S : Nat) (ε : ℝ)
    (hT : NWStudentTranslation (TNC1Witness g s) f σ S ε)
    (hHard : FormulaHard f (reconSize a S) (ε / n)) : NC1RefutationResistant g s := by
  by_contra hres
  exact hHard (tnc1Witness_gives_formula_approx g s f σ hn S ε hT ((tnc1Witness_iff g s).2 hres))

/-- **`VNC¹` instance of Pich's consequence.** A `VNC¹` KPT proof of the `∀ C ∃ x ∀ w` circuit lower
bound for `g`, together with the translation interface, yields a formula approximation of `f`. -/
theorem vnc1_proof_gives_formula_approx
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
    (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a) (hn : 0 < n) (S : Nat) (ε : ℝ)
    (hT : NWStudentTranslation (TNC1Witness g s) f σ S ε)
    (π : SecondOrderKPTProof .vnc1
      [(cVar, circuitEncLenTerm nTerm sTerm)]
      [circuitWellFormedForm cVar nTerm sTerm (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
      [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit]) :
    FormulaApproxAdvantage f (reconSize a S) (ε / n) :=
  tnc1Witness_gives_formula_approx g s f σ hn S ε hT
    (vnc1_proof_gives_tnc1Witness hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s g fBit hfc hfw ρ s
      hPoly hn_eval hs_eval hs_pos hf_eval π)

/-- **`VNC¹` cannot prove the circuit lower bound for `g` if `f` is average-case hard for formulas,**
given the translation interface. This is the contrapositive of `vnc1_proof_gives_formula_approx`,
routed through `vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant`. -/
theorem vnc1_cannot_prove_circuitLB_of_formulaHard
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
    (f : (Fin m → Bool) → Bool) (σ : NWDesign Λ n m a) (hn : 0 < n) (S : Nat) (ε : ℝ)
    (hT : NWStudentTranslation (TNC1Witness g s) f σ S ε)
    (hHard : FormulaHard f (reconSize a S) (ε / n)) :
    IsEmpty (SecondOrderKPTProof .vnc1
      [(cVar, circuitEncLenTerm nTerm sTerm)]
      [circuitWellFormedForm cVar nTerm sTerm (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
      [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit]) :=
  vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s
    g fBit hfc hfw ρ s hPoly hn_eval hs_eval hs_pos hf_eval
    (nc1RefutationResistant_of_hard g s f σ hn S ε hT hHard)

end PNP.PichTNC1FormulaApproxBarrier
