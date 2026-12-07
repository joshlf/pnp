/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ExtendedPolynomialCalculusCore
import PNP.PKFregeToFregeCompiler

/-!
# `ExtPC_{𝔽₂}`-to-`EF` Canonical Monomial & Closed-Schema Bridge

This module provides the characteristic-`2` canonical multilinear polynomial and Extended Frege
proof-emission bridge used by `PNP.ExtendedPolynomialCalculusEquiv`:

1. **Zero-Extension Closed Schemas (`Z2Schemas`, `z2Schemas_exists`):** truth-table closed-schema
   generators and bounded instantiation combinators (`Z2StepOut`, `z2StepSch`, `z2StepMP1`–`3`).
2. **Canonical `ZMod 2` Normal Form (`z2_canonTerms`, `z2_symDiffSorted`, `z2_mulVarSorted`):**
   uniqueness modulo degree-lexicographic XOR normal form.
3. **Balanced XOR Parity Trees & Polynomial-Rule Emitters:** `z2_polyToFrege`, `z2_emitSymDiffIff`,
   `z2_emitNormMonIff`, `z2_emitMulVarIff`, and `EFBuilder` extension-step combinators.

## References and Provenance

- Algebraic and Polynomial Calculus design patterns build on `cslib-community/cslib-frontier`
  (`CslibFrontier/Logics/Propositional/Algebraic/PolynomialCalculus/*`, `Nullstellensatz/*`)
  and `open-goat/pequalnp-proofs` (`Defs/ProofComplexity.lean`, `ProofComplexity/Helpers/L109.lean`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.ExtendedPolynomialCalculus

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.BussFregePHP
open PNP.OptimalProofSystems
open PNP.IdealProofSystem
open PNP.ExtendedResAndPR
/-! ## Section 4: Polynomial Simulation `ExtPC_{ZMod 2} ≤_p EF` (`ExtPC_{𝔽₂} ≡_p EF`) -/

/-! ### Part A: Zero-Extension Closed Schemas (`ClosedFregeSchema`) & Size Bounds -/

private def z2_ttHyp {n : Nat} (a : Assignment n) (i : Nat) (hi : i < n) : FregeFormula n :=
  if a ⟨i, hi⟩ then FregeFormula.var ⟨i, hi⟩ else (FregeFormula.var ⟨i, hi⟩).neg

private def z2_ttHyps (n : Nat) : (k : Nat) → k ≤ n → Assignment n → List (FregeFormula n)
  | 0, _, _ => []
  | k + 1, hk, a => z2_ttHyp a k hk :: z2_ttHyps n k (by omega) a

private theorem z2_mem_ttHyps {n : Nat} (a : Assignment n) :
    ∀ (k : Nat) (hk : k ≤ n) (v : Fin n), v.val < k → z2_ttHyp a v.val v.isLt ∈ z2_ttHyps n k hk a
  | 0, _, _, hv => absurd hv (Nat.not_lt_zero _)
  | k + 1, hk, v, hv => by
      dsimp only [z2_ttHyps]
      by_cases heq : v.val = k
      · subst heq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (z2_mem_ttHyps a k (by omega) v (by omega))

private theorem z2_ttHyps_setBit (n k : Nat) (hk : k ≤ n) (a : Assignment n) (b : Bool) :
    ∀ (m : Nat) (hm : m ≤ k),
      z2_ttHyps n m (Nat.le_trans hm hk) (fun v => if v.val = k then b else a v) =
        z2_ttHyps n m (Nat.le_trans hm hk) a
  | 0, _ => rfl
  | m + 1, hm => by
      dsimp only [z2_ttHyps, z2_ttHyp]
      have hne : m ≠ k := by omega
      simp only [hne, ↓reduceIte, z2_ttHyps_setBit n k hk a b m (by omega)]

private def z2_ef0EvalAssign {n : Nat} (a : Assignment n) : (φ : FregeFormula n) →
    { d : EFDeriv (z2_ttHyps n n (le_refl n) a) (if φ.eval a then φ else φ.neg) //
      d.extCount = 0 }
  | .var v =>
      let hmem := z2_mem_ttHyps a n (le_refl n) v v.isLt
      have hsub : z2_ttHyp a v.val v.isLt =
          if (FregeFormula.var v).eval a then FregeFormula.var v else (FregeFormula.var v).neg := rfl
      ⟨efDeriv_hyp _ _ (hsub ▸ hmem), rfl⟩
  | .falsum => ⟨efDeriv_id _ .falsum, rfl⟩
  | .imp α β =>
      let ihα := z2_ef0EvalAssign a α
      let ihβ := z2_ef0EvalAssign a β
      match hα : α.eval a, hβ : β.eval a with
      | false, _ =>
          have ihα' := hα ▸ ihα
          let d := efDeriv_syllogism ihα'.1 (efDeriv_exFalso _ β)
          have h0 : d.extCount = 0 := by
            change (0 + ihα'.1.extCount) + 0 = 0; rw [ihα'.2]
          have hg : (if (FregeFormula.imp α β).eval a then α.imp β else (α.imp β).neg) =
              α.imp β := by
            simp only [FregeFormula.eval, hα, Bool.not_false, Bool.true_or, ↓reduceIte]
          hg.symm ▸ ⟨d, h0⟩
      | true, true =>
          have ihβ' := hβ ▸ ihβ
          let d := efDeriv_mp ihβ'.1 (efDeriv_axK _ β α)
          have h0 : d.extCount = 0 := by change ihβ'.1.extCount + 0 = 0; rw [ihβ'.2]
          have hg : (if (FregeFormula.imp α β).eval a then α.imp β else (α.imp β).neg) =
              α.imp β := by
            simp only [FregeFormula.eval, hα, hβ, Bool.or_true, ↓reduceIte]
          hg.symm ▸ ⟨d, h0⟩
      | true, false =>
          have ihα' := hα ▸ ihα
          have ihβ' := hβ ▸ ihβ
          let hyps' := (α.imp β) :: z2_ttHyps n n (le_refl n) a
          let himp := efDeriv_hyp hyps' (α.imp β) List.mem_cons_self
          let hαw := efDeriv_weaken (hyps₁ := z2_ttHyps n n (le_refl n) a) (hyps₂ := hyps')
            (fun _ h => List.mem_cons_of_mem _ h) ihα'.1
          let hβw := efDeriv_weaken (hyps₁ := z2_ttHyps n n (le_refl n) a) (hyps₂ := hyps')
            (fun _ h => List.mem_cons_of_mem _ h) ihβ'.1
          let d := ef_deduction (efDeriv_mp (efDeriv_mp hαw himp) hβw)
          have h0 : d.extCount = 0 := by
            change ihα'.1.extCount + 0 + ihβ'.1.extCount = 0; rw [ihα'.2, ihβ'.2]
          have hg : (if (FregeFormula.imp α β).eval a then α.imp β else (α.imp β).neg) =
              (α.imp β).neg := by
            simp only [FregeFormula.eval, hα, hβ, Bool.not_true, Bool.or_false,
              Bool.false_eq_true, ↓reduceIte]
          hg.symm ▸ ⟨d, h0⟩

private def z2_ef0CaseSplit {n : Nat} (hyps : List (FregeFormula n)) (p q : FregeFormula n) :
    { d : EFDeriv hyps (.imp (.imp p q) (.imp (.imp p.neg q) q)) // d.extCount = 0 } :=
  let hyps3 : List (FregeFormula n) := [p, q.neg, p.neg.imp q, p.imp q]
  let hp := efDeriv_hyp hyps3 p List.mem_cons_self
  let hnq := efDeriv_hyp hyps3 q.neg (List.mem_cons_of_mem _ List.mem_cons_self)
  let hpq := efDeriv_hyp hyps3 (p.imp q)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let hnp : EFDeriv [q.neg, p.neg.imp q, p.imp q] p.neg :=
    ef_deduction (efDeriv_mp (efDeriv_mp hp hpq) hnq)
  let hnpq := efDeriv_hyp [q.neg, p.neg.imp q, p.imp q] (p.neg.imp q)
    (List.mem_cons_of_mem _ List.mem_cons_self)
  let hnq2 := efDeriv_hyp [q.neg, p.neg.imp q, p.imp q] q.neg List.mem_cons_self
  let hdn : EFDeriv [p.neg.imp q, p.imp q] q.neg.neg :=
    ef_deduction (efDeriv_mp (efDeriv_mp hnp hnpq) hnq2)
  let hax := efDeriv_axDN [p.neg.imp q, p.imp q] q
  let d := efDeriv_weaken (fun _ h => False.elim (List.not_mem_nil h))
    (ef_deduction (ef_deduction (efDeriv_mp hdn hax)))
  ⟨d, rfl⟩

private def z2_ef0ElimVars {n : Nat} (φ : FregeFormula n) :
    ∀ (k : Nat) (hk : k ≤ n),
      (∀ a : Assignment n, { d : EFDeriv (z2_ttHyps n k hk a) φ // d.extCount = 0 }) →
      { d : EFDeriv [] φ // d.extCount = 0 }
  | 0, _, h => h (fun _ => false)
  | k + 1, hk, h =>
      z2_ef0ElimVars φ k (by omega) fun a =>
        let aT : Assignment n := fun v => if v.val = k then true else a v
        let aF : Assignment n := fun v => if v.val = k then false else a v
        have hT0 : z2_ttHyps n (k + 1) hk aT =
            FregeFormula.var ⟨k, hk⟩ :: z2_ttHyps n k (by omega) a := by
          dsimp only [z2_ttHyps, z2_ttHyp]
          simp only [aT, ↓reduceIte, z2_ttHyps_setBit n k (by omega) a true k (le_refl _)]
        have hF0 : z2_ttHyps n (k + 1) hk aF =
            (FregeFormula.var ⟨k, hk⟩).neg :: z2_ttHyps n k (by omega) a := by
          dsimp only [z2_ttHyps, z2_ttHyp]
          simp only [aF, ↓reduceIte, Bool.false_eq_true,
            z2_ttHyps_setBit n k (by omega) a false k (le_refl _)]
        let rT := hT0 ▸ h aT
        let rF := hF0 ▸ h aF
        let dT := ef_deduction rT.1
        let dF := ef_deduction rF.1
        let cs := z2_ef0CaseSplit (z2_ttHyps n k (by omega) a) (FregeFormula.var ⟨k, hk⟩) φ
        ⟨efDeriv_mp dF (efDeriv_mp dT cs.1), by
          change rF.1.extCount + (rT.1.extCount + cs.1.extCount) = 0
          rw [rF.2, rT.2, cs.2]⟩

private theorem z2_foldl_max_le {N : Nat} (fs : List (FregeFormula N)) (init : Nat) :
    (∀ ψ ∈ fs, ψ.formSize ≤ fs.foldl (fun acc ψ => max acc ψ.formSize) init) ∧
    init ≤ fs.foldl (fun acc ψ => max acc ψ.formSize) init := by
  induction fs generalizing init with
  | nil => exact ⟨(fun _ h => by cases h), le_rfl⟩
  | cons x xs ih =>
      have h1 := ih (max init x.formSize)
      refine ⟨fun ψ hψ => ?_, le_trans (le_max_left _ _) h1.2⟩
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact le_trans (le_max_right _ _) h1.2
      · exact h1.1 ψ hrest

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_consAssign`. -/
def z2_consAssign {k : Nat} (b : Bool) (a : Assignment k) : Assignment (k + 1) :=
  fun i => match i with
    | ⟨0, _⟩ => b
    | ⟨j + 1, hj⟩ => a ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private theorem z2_consAssign_eta {k : Nat} (a : Assignment (k + 1)) :
    z2_consAssign (a ⟨0, Nat.zero_lt_succ k⟩)
      (fun i => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = a := by
  funext ⟨i, hi⟩
  cases i <;> rfl

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_allAssign`. -/
def z2_allAssign : (k : Nat) → (Assignment k → Bool) → Bool
  | 0, f => f (fun i => Fin.elim0 i)
  | k + 1, f =>
      z2_allAssign k (fun a => f (z2_consAssign false a)) &&
      z2_allAssign k (fun a => f (z2_consAssign true a))

private theorem z2_allAssign_true : ∀ (k : Nat) (f : Assignment k → Bool),
    z2_allAssign k f = true → ∀ a : Assignment k, f a = true
  | 0, f, h, a => by
      have ha : a = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      exact ha ▸ h
  | k + 1, f, h, a => by
      dsimp only [z2_allAssign] at h
      rw [Bool.and_eq_true] at h
      cases h0 : a ⟨0, Nat.zero_lt_succ k⟩
      · have hs := z2_allAssign_true k _ h.1 (fun i => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        have he : z2_consAssign false (fun i => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = a := by
          rw [← h0]; exact z2_consAssign_eta a
        rwa [he] at hs
      · have hs := z2_allAssign_true k _ h.2 (fun i => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        have he : z2_consAssign true (fun i => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = a := by
          rw [← h0]; exact z2_consAssign_eta a
        rwa [he] at hs

private theorem z2_mkTautSchema_exists {k : Nat} (φ : FregeFormula k)
    (htaut : ∀ a : Assignment k, φ.eval a = true) :
    ∃ (s : ClosedFregeSchema k φ) (L M : Nat),
      s.steps.length ≤ L ∧
      ∀ ψ ∈ efRun ([] : List (FregeFormula (k + 0))) [] s.steps, ψ.formSize ≤ M := by
  let r := z2_ef0ElimVars φ k (le_refl k) fun a =>
    let e := z2_ef0EvalAssign a φ
    have hif : (if φ.eval a then φ else φ.neg) = φ := by simp [htaut a]
    ⟨hif ▸ e.1, by
      have h0 : ∀ {ψ : FregeFormula k} (h : ψ = φ)
          (x : { d : EFDeriv (z2_ttHyps k k (le_refl k) a) ψ // d.extCount = 0 }),
          (h ▸ x.1).extCount = 0 := by
        intro ψ h x; cases h; exact x.2
      exact h0 hif e⟩
  let s := ClosedFregeSchema.ofEFDeriv r.1 r.2
  let M := (efRun ([] : List (FregeFormula (k + 0))) [] s.steps).foldl
    (fun acc ψ => max acc ψ.formSize) 1
  exact ⟨s, s.steps.length, M, le_rfl, fun ψ hψ => (z2_foldl_max_le _ 1).1 ψ hψ⟩

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_substClosedStep`. -/
def z2_substClosedStep {k N m : Nat} (base : Nat) (σ : Fin k → FregeFormula (N + m)) :
    EFStep k 0 → EFStep N m
  | .hyp _ => .axK .falsum .falsum
  | .extFwd _ => .axK .falsum .falsum
  | .extBwd _ => .axK .falsum .falsum
  | .axK α β => .axK (substFormula σ α) (substFormula σ β)
  | .axS α β γ => .axS (substFormula σ α) (substFormula σ β) (substFormula σ γ)
  | .axDN α => .axDN (substFormula σ α)
  | .mp i j => .mp (base + i) (base + j)

private theorem z2_substFormula_formSize_le {k M : Nat} (σ : Fin k → FregeFormula M)
    (B : Nat) (hσ : ∀ i, (σ i).formSize ≤ B) (φ : FregeFormula k) :
    (substFormula σ φ).formSize ≤ φ.formSize * (1 + B) := by
  induction φ with
  | var i =>
      simp only [substFormula, FregeFormula.formSize, Nat.one_mul]
      exact le_trans (hσ i) (Nat.le_add_left B 1)
  | falsum =>
      simp only [substFormula, FregeFormula.formSize, Nat.one_mul]
      exact Nat.le_add_right 1 B
  | imp α β ih1 ih2 =>
      simp only [substFormula, FregeFormula.formSize, Nat.add_mul, Nat.one_mul]
      have h1 : 1 ≤ 1 + B := Nat.le_add_right 1 B
      omega

private theorem z2_efRun_mem_mono {N m : Nat} (extDefs : List (FregeFormula (N + m)))
    (steps : List (EFStep N m)) (acc : List (FregeFormula (N + m)))
    {x : FregeFormula (N + m)} (hx : x ∈ acc) : x ∈ efRun extDefs acc steps := by
  induction steps generalizing acc with
  | nil => exact hx
  | cons _ _ ih => exact ih _ (List.mem_append_left _ hx)

private theorem z2_substClosedSteps_spec {k N m : Nat} (hyps : List (FregeFormula N))
    (extDefs : List (FregeFormula (N + m))) (base : Nat) (σ : Fin k → FregeFormula (N + m)) :
    ∀ (steps : List (EFStep k 0)) (acc : List (FregeFormula k)) (prev : List (FregeFormula (N + m))),
      prev.length = base + acc.length →
      (∀ t < acc.length, prev.getD (base + t) .falsum = substFormula σ (acc.getD t .falsum)) →
      efStepsValid ([] : List (FregeFormula k)) ([] : List (FregeFormula (k + 0))) acc steps = true →
      efStepsValid hyps extDefs prev (steps.map (z2_substClosedStep base σ)) = true ∧
      (efRun extDefs prev (steps.map (z2_substClosedStep base σ))).length = prev.length + steps.length ∧
      (∀ t < (efRun ([] : List (FregeFormula (k + 0))) acc steps).length,
        (efRun extDefs prev (steps.map (z2_substClosedStep base σ))).getD (base + t) .falsum =
          substFormula σ ((efRun ([] : List (FregeFormula (k + 0))) acc steps).getD t .falsum)) ∧
      (∀ ψ ∈ efRun extDefs prev (steps.map (z2_substClosedStep base σ)),
        ψ ∈ prev ∨ ∃ χ ∈ efRun ([] : List (FregeFormula (k + 0))) acc steps, ψ = substFormula σ χ)
  | [], acc, prev, _, hagree, _ => ⟨rfl, rfl, hagree, fun _ h => Or.inl h⟩
  | s :: rest, acc, prev, hlen, hagree, hval => by
      dsimp only [efStepsValid] at hval; rw [Bool.and_eq_true] at hval
      have hsBoth : EFStep.isValid hyps extDefs prev (z2_substClosedStep base σ s) = true ∧
          EFStep.formula extDefs prev (z2_substClosedStep base σ s) =
            substFormula σ (EFStep.formula ([] : List (FregeFormula (k + 0))) acc s) := by
        cases s with
        | hyp _ =>
            exact False.elim (List.not_mem_nil (of_decide_eq_true
              (by dsimp only [EFStep.isValid] at hval; exact hval.1)))
        | extFwd _ =>
            dsimp only [EFStep.isValid] at hval; rw [Bool.and_eq_true] at hval
            exact False.elim (Nat.not_lt_zero _ (of_decide_eq_true hval.1.1))
        | extBwd _ =>
            dsimp only [EFStep.isValid] at hval; rw [Bool.and_eq_true] at hval
            exact False.elim (Nat.not_lt_zero _ (of_decide_eq_true hval.1.1))
        | axK _ _ => exact ⟨rfl, rfl⟩
        | axS _ _ _ => exact ⟨rfl, rfl⟩
        | axDN _ => exact ⟨rfl, rfl⟩
        | mp i j =>
            have hv := hval.1; dsimp only [EFStep.isValid] at hv
            rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv
            rcases hv with ⟨⟨hi, hj⟩, heq⟩
            cases hdj : acc.getD j .falsum with
            | var _ => rw [hdj] at heq; cases heq
            | falsum => rw [hdj] at heq; cases heq
            | imp α β =>
                rw [hdj, decide_eq_true_eq] at heq
                dsimp only [z2_substClosedStep, EFStep.isValid, EFStep.formula]
                rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
                refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
                · rw [hagree i hi, hagree j hj, hdj, heq]; simp only [substFormula, decide_eq_true_eq]
                · rw [hagree j hj, hdj]; rfl
      let s0 := EFStep.formula ([] : List (FregeFormula (k + 0))) acc s
      let s1 := EFStep.formula extDefs prev (z2_substClosedStep base σ s)
      have hlen' : (prev ++ [s1]).length = base + (acc ++ [s0]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      have hagree' : ∀ t < (acc ++ [s0]).length,
          (prev ++ [s1]).getD (base + t) .falsum = substFormula σ ((acc ++ [s0]).getD t .falsum) := fun t ht => by
        simp only [List.length_append, List.length_singleton] at ht
        by_cases htl : t < acc.length
        · have hltp : base + t < prev.length := by omega
          simp only [List.getD, List.getElem?_append_left hltp, List.getElem?_append_left htl]; exact hagree t htl
        · have hteq : t = acc.length := by omega
          subst hteq
          let pre1 := prev ++ [s1]
          let acc1 := acc ++ [s0]
          have h1 : pre1[base + acc.length]? = some s1 := by
            dsimp only [pre1]
            rw [← hlen, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          have h2 : acc1[acc.length]? = some s0 := by
            dsimp only [acc1]
            rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          change pre1[base + acc.length]?.getD FregeFormula.falsum =
            substFormula σ (acc1[acc.length]?.getD FregeFormula.falsum)
          rw [h1, h2, Option.getD_some, Option.getD_some]; exact hsBoth.2
      have hrec := z2_substClosedSteps_spec hyps extDefs base σ rest (acc ++ [s0]) (prev ++ [s1]) hlen' hagree' hval.2
      simp only [efStepsValid, List.map_cons, efRun]
      refine ⟨(Bool.and_eq_true _ _).mpr ⟨hsBoth.1, hrec.1⟩, ?_, hrec.2.2.1, fun ψ hψ => ?_⟩
      · change (efRun extDefs (prev ++ [s1]) (rest.map (z2_substClosedStep base σ))).length = _
        rw [hrec.2.1, List.length_append, List.length_singleton, List.length_cons]; omega
      · change ψ ∈ efRun extDefs (prev ++ [s1]) (rest.map (z2_substClosedStep base σ)) at hψ
        rcases hrec.2.2.2 ψ hψ with hmem | ⟨χ, hχ, rfl⟩
        · rcases List.mem_append.mp hmem with hprev | hs1
          · exact Or.inl hprev
          · rw [List.mem_singleton.mp hs1]; dsimp only [s1]; rw [hsBoth.2]
            exact Or.inr ⟨s0, z2_efRun_mem_mono _ _ _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), rfl⟩
        · exact Or.inr ⟨χ, hχ, rfl⟩

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_efMaxForm`. -/
def z2_efMaxForm {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs) (B : Nat) : Prop :=
  ∀ φ ∈ b.lines, φ.formSize ≤ B

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_efEmitSch`. -/
def z2_efEmitSch {k N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} {φ : FregeFormula k}
    (b : EFBuilder hyps extDefs) (sch : ClosedFregeSchema k φ)
    (σ : Fin k → FregeFormula (N + m)) : EFBuilder hyps extDefs × Nat :=
  let ss := sch.steps.map (z2_substClosedStep b.lines.length σ)
  have hspec := z2_substClosedSteps_spec hyps extDefs b.lines.length σ sch.steps [] b.lines
    (by simp) (fun _ h => False.elim (Nat.not_lt_zero _ h)) sch.valid
  (b.appendSteps ss hspec.1, b.lines.length + sch.steps.length - 1)

private theorem z2_efEmitSch_raw {k N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} {φ : FregeFormula k}
    (b : EFBuilder hyps extDefs) (sch : ClosedFregeSchema k φ)
    (σ : Fin k → FregeFormula (N + m)) :
    let res := z2_efEmitSch b sch σ
    res.1.lines.length = b.lines.length + sch.steps.length ∧
    res.1.HasLine res.2 (substFormula σ φ) ∧
    (∀ i ψ, b.HasLine i ψ → res.1.HasLine i ψ) ∧
    (∀ ψ ∈ res.1.lines, ψ ∈ b.lines ∨
      ∃ χ ∈ efRun ([] : List (FregeFormula (k + 0))) [] sch.steps, ψ = substFormula σ χ) := by
  have hspec := z2_substClosedSteps_spec hyps extDefs b.lines.length σ sch.steps [] b.lines
    (by simp) (fun _ h => False.elim (Nat.not_lt_zero _ h)) sch.valid
  have hrunLen : (efRun ([] : List (FregeFormula (k + 0))) [] sch.steps).length = sch.steps.length := by
    simpa only [List.length_nil, Nat.zero_add] using
      efRun_length ([] : List (FregeFormula (k + 0))) [] sch.steps
  have hpos : 0 < sch.steps.length := List.length_pos_iff.mpr sch.nonempty
  have hlineLast := hspec.2.2.1 (sch.steps.length - 1) (by omega)
  rw [sch.last] at hlineLast
  have hidx : b.lines.length + (sch.steps.length - 1) = b.lines.length + sch.steps.length - 1 := by omega
  rw [hidx] at hlineLast
  refine ⟨?_, ?_, ?_, fun ψ hψ => ?_⟩
  · dsimp only [z2_efEmitSch, EFBuilder.appendSteps]
    rw [hspec.2.1]
  · refine ⟨?_, ?_⟩
    · dsimp only [z2_efEmitSch, EFBuilder.appendSteps]
      rw [hspec.2.1]; omega
    · dsimp only [z2_efEmitSch, EFBuilder.appendSteps]; exact hlineLast
  · intro i ψ hi
    dsimp only [z2_efEmitSch]
    exact b.hasLine_appendSteps_old _ hspec.1 hi
  · dsimp only [z2_efEmitSch, EFBuilder.appendSteps] at hψ
    exact hspec.2.2.2 ψ hψ

private theorem z2_efEmitSch_spec {k N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} {φ : FregeFormula k}
    (b : EFBuilder hyps extDefs) (sch : ClosedFregeSchema k φ)
    (σ : Fin k → FregeFormula (N + m))
    {L M B Bσ Bline : Nat} (hL : sch.steps.length ≤ L)
    (hM : ∀ χ ∈ efRun ([] : List (FregeFormula (k + 0))) [] sch.steps, χ.formSize ≤ M)
    (hσ : ∀ i, (σ i).formSize ≤ Bσ) (hb : z2_efMaxForm b B)
    (hB : B ≤ Bline) (hMσ : M * (1 + Bσ) ≤ Bline) :
    let res := z2_efEmitSch b sch σ
    res.1.lines.length ≤ b.lines.length + L ∧
    res.1.HasLine res.2 (substFormula σ φ) ∧
    (∀ i ψ, b.HasLine i ψ → res.1.HasLine i ψ) ∧
    z2_efMaxForm res.1 Bline := by
  have hr := z2_efEmitSch_raw b sch σ
  refine ⟨by omega, hr.2.1, hr.2.2.1, fun ψ hψ => ?_⟩
  rcases hr.2.2.2 ψ hψ with hp | ⟨χ, hχ, rfl⟩
  · exact le_trans (hb ψ hp) hB
  · exact le_trans (z2_substFormula_formSize_le σ Bσ hσ χ)
      (le_trans (Nat.mul_le_mul_right _ (hM χ hχ)) hMσ)

private theorem z2_pushMP_valid {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs)
    {α β : FregeFormula (N + m)} (i j : Nat)
    (hi : b.HasLine i α) (hj : b.HasLine j (α.imp β)) :
    (EFStep.mp i j : EFStep N m).isValid hyps extDefs b.lines = true := by
  dsimp only [EFStep.isValid]
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  refine ⟨⟨hi.1, hj.1⟩, ?_⟩
  rw [hj.2]; change decide (b.lines.getD i .falsum = α) = true
  rw [hi.2, decide_eq_true_eq]

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_pushMP`. -/
def z2_pushMP {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs)
    {α β : FregeFormula (N + m)} (i j : Nat)
    (hi : b.HasLine i α) (hj : b.HasLine j (α.imp β)) : EFBuilder hyps extDefs × Nat :=
  (b.push (.mp i j) (z2_pushMP_valid b i j hi hj), b.lines.length)

private theorem z2_pushMP_raw {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs)
    {α β : FregeFormula (N + m)} (i j : Nat)
    (hi : b.HasLine i α) (hj : b.HasLine j (α.imp β)) :
    let res := z2_pushMP b i j hi hj
    res.1.lines.length = b.lines.length + 1 ∧
    res.1.HasLine res.2 β ∧
    (∀ u ψ, b.HasLine u ψ → res.1.HasLine u ψ) ∧
    (∀ {B : Nat}, z2_efMaxForm b B → z2_efMaxForm res.1 B) := by
  have hform : EFStep.formula extDefs b.lines (.mp i j) = β := by
    dsimp only [EFStep.formula]; rw [hj.2]
  dsimp only [z2_pushMP]
  refine ⟨b.push_lines_length _ _, ?_,
    fun _ _ hu => b.hasLine_push_old _ _ hu, fun {B} hb ψ hψ => ?_⟩
  · have hs := b.hasLine_push_self (.mp i j) (z2_pushMP_valid b i j hi hj)
    rwa [hform] at hs
  · have heq : (b.push (.mp i j) (z2_pushMP_valid b i j hi hj)).lines = b.lines ++ [β] :=
      congrArg (b.lines ++ [·]) hform
    rw [heq] at hψ
    rcases List.mem_append.mp hψ with h1 | h2
    · exact hb ψ h1
    · rw [List.mem_singleton.mp h2]
      have hj_mem : (α.imp β) ∈ b.lines := by
        have hget : b.lines[j]? = some (b.lines[j]'hj.1) := List.getElem?_eq_getElem hj.1
        have hgetd : b.lines.getD j FregeFormula.falsum = b.lines[j]'hj.1 := by
          simp [List.getD, hget]
        rw [← hj.2, hgetd]
        exact List.getElem_mem hj.1
      have himp : (α.imp β).formSize ≤ B := hb _ hj_mem
      simp only [FregeFormula.formSize] at himp; omega

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_efEmitMP1`. -/
def z2_efEmitMP1 {k N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} {α β : FregeFormula k}
    (b : EFBuilder hyps extDefs) (sch : ClosedFregeSchema k (α.imp β))
    (σ : Fin k → FregeFormula (N + m)) (i : Nat) (hi : b.HasLine i (substFormula σ α)) :
    EFBuilder hyps extDefs × Nat :=
  let r0 := z2_efEmitSch b sch σ
  let hr := z2_efEmitSch_raw b sch σ
  z2_pushMP r0.1 i r0.2 (hr.2.2.1 i _ hi) hr.2.1

private theorem z2_efEmitMP1_raw {k N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} {α β : FregeFormula k}
    (b : EFBuilder hyps extDefs) (sch : ClosedFregeSchema k (α.imp β))
    (σ : Fin k → FregeFormula (N + m)) (i : Nat) (hi : b.HasLine i (substFormula σ α)) :
    let res := z2_efEmitMP1 b sch σ i hi
    res.1.lines.length = b.lines.length + (sch.steps.length + 1) ∧
    res.1.HasLine res.2 (substFormula σ β) ∧
    (∀ u ψ, b.HasLine u ψ → res.1.HasLine u ψ) ∧
    (∀ {L M B Bσ Bline : Nat}, sch.steps.length ≤ L →
      (∀ χ ∈ efRun ([] : List (FregeFormula (k + 0))) [] sch.steps, χ.formSize ≤ M) →
      (∀ v, (σ v).formSize ≤ Bσ) → z2_efMaxForm b B → B ≤ Bline → M * (1 + Bσ) ≤ Bline →
      res.1.lines.length ≤ b.lines.length + (L + 1) ∧ z2_efMaxForm res.1 Bline) := by
  have h0 := z2_efEmitSch_raw b sch σ
  have h1 := z2_pushMP_raw (z2_efEmitSch b sch σ).1 i (z2_efEmitSch b sch σ).2
    (h0.2.2.1 i _ hi) h0.2.1
  refine ⟨by dsimp only [z2_efEmitMP1]; rw [h1.1, h0.1]; omega,
    h1.2.1, fun _ _ hu => h1.2.2.1 _ _ (h0.2.2.1 _ _ hu), ?_⟩
  intro L M B Bσ Bline hL hM hσ hb hB hMσ
  have hs := z2_efEmitSch_spec b sch σ hL hM hσ hb hB hMσ
  exact ⟨by dsimp only [z2_efEmitMP1]; rw [h1.1, h0.1]; omega, h1.2.2.2 hs.2.2.2⟩

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_efEmitMP2`. -/
def z2_efEmitMP2 {k N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} {α β γ : FregeFormula k}
    (b : EFBuilder hyps extDefs) (sch : ClosedFregeSchema k (α.imp (β.imp γ)))
    (σ : Fin k → FregeFormula (N + m)) (i₁ i₂ : Nat)
    (hi₁ : b.HasLine i₁ (substFormula σ α)) (hi₂ : b.HasLine i₂ (substFormula σ β)) :
    EFBuilder hyps extDefs × Nat :=
  let r1 := z2_efEmitMP1 b sch σ i₁ hi₁
  let h1 := z2_efEmitMP1_raw b sch σ i₁ hi₁
  z2_pushMP r1.1 i₂ r1.2 (h1.2.2.1 i₂ _ hi₂) h1.2.1

private theorem z2_efEmitMP2_raw {k N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} {α β γ : FregeFormula k}
    (b : EFBuilder hyps extDefs) (sch : ClosedFregeSchema k (α.imp (β.imp γ)))
    (σ : Fin k → FregeFormula (N + m)) (i₁ i₂ : Nat)
    (hi₁ : b.HasLine i₁ (substFormula σ α)) (hi₂ : b.HasLine i₂ (substFormula σ β)) :
    let res := z2_efEmitMP2 b sch σ i₁ i₂ hi₁ hi₂
    res.1.lines.length = b.lines.length + (sch.steps.length + 2) ∧
    res.1.HasLine res.2 (substFormula σ γ) ∧
    (∀ u ψ, b.HasLine u ψ → res.1.HasLine u ψ) ∧
    (∀ {L M B Bσ Bline : Nat}, sch.steps.length ≤ L →
      (∀ χ ∈ efRun ([] : List (FregeFormula (k + 0))) [] sch.steps, χ.formSize ≤ M) →
      (∀ v, (σ v).formSize ≤ Bσ) → z2_efMaxForm b B → B ≤ Bline → M * (1 + Bσ) ≤ Bline →
      res.1.lines.length ≤ b.lines.length + (L + 2) ∧ z2_efMaxForm res.1 Bline) := by
  have h1 := z2_efEmitMP1_raw b sch σ i₁ hi₁
  have h2 := z2_pushMP_raw (z2_efEmitMP1 b sch σ i₁ hi₁).1 i₂
    (z2_efEmitMP1 b sch σ i₁ hi₁).2 (h1.2.2.1 i₂ _ hi₂) h1.2.1
  refine ⟨by dsimp only [z2_efEmitMP2]; rw [h2.1, h1.1]; omega,
    h2.2.1, fun _ _ hu => h2.2.2.1 _ _ (h1.2.2.1 _ _ hu), ?_⟩
  intro L M B Bσ Bline hL hM hσ hb hB hMσ
  have hm1 := h1.2.2.2 hL hM hσ hb hB hMσ
  exact ⟨by dsimp only [z2_efEmitMP2]; rw [h2.1, h1.1]; omega, h2.2.2.2 hm1.2⟩

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_efEmitMP3`. -/
def z2_efEmitMP3 {k N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} {α β γ δ : FregeFormula k}
    (b : EFBuilder hyps extDefs) (sch : ClosedFregeSchema k (α.imp (β.imp (γ.imp δ))))
    (σ : Fin k → FregeFormula (N + m)) (i₁ i₂ i₃ : Nat)
    (hi₁ : b.HasLine i₁ (substFormula σ α)) (hi₂ : b.HasLine i₂ (substFormula σ β))
    (hi₃ : b.HasLine i₃ (substFormula σ γ)) : EFBuilder hyps extDefs × Nat :=
  let r2 := z2_efEmitMP2 b sch σ i₁ i₂ hi₁ hi₂
  let h2 := z2_efEmitMP2_raw b sch σ i₁ i₂ hi₁ hi₂
  z2_pushMP r2.1 i₃ r2.2 (h2.2.2.1 i₃ _ hi₃) h2.2.1

private theorem z2_efEmitMP3_raw {k N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} {α β γ δ : FregeFormula k}
    (b : EFBuilder hyps extDefs) (sch : ClosedFregeSchema k (α.imp (β.imp (γ.imp δ))))
    (σ : Fin k → FregeFormula (N + m)) (i₁ i₂ i₃ : Nat)
    (hi₁ : b.HasLine i₁ (substFormula σ α)) (hi₂ : b.HasLine i₂ (substFormula σ β))
    (hi₃ : b.HasLine i₃ (substFormula σ γ)) :
    let res := z2_efEmitMP3 b sch σ i₁ i₂ i₃ hi₁ hi₂ hi₃
    res.1.lines.length = b.lines.length + (sch.steps.length + 3) ∧
    res.1.HasLine res.2 (substFormula σ δ) ∧
    (∀ u ψ, b.HasLine u ψ → res.1.HasLine u ψ) ∧
    (∀ {L M B Bσ Bline : Nat}, sch.steps.length ≤ L →
      (∀ χ ∈ efRun ([] : List (FregeFormula (k + 0))) [] sch.steps, χ.formSize ≤ M) →
      (∀ v, (σ v).formSize ≤ Bσ) → z2_efMaxForm b B → B ≤ Bline → M * (1 + Bσ) ≤ Bline →
      res.1.lines.length ≤ b.lines.length + (L + 3) ∧ z2_efMaxForm res.1 Bline) := by
  have h2 := z2_efEmitMP2_raw b sch σ i₁ i₂ hi₁ hi₂
  have h3 := z2_pushMP_raw (z2_efEmitMP2 b sch σ i₁ i₂ hi₁ hi₂).1 i₃
    (z2_efEmitMP2 b sch σ i₁ i₂ hi₁ hi₂).2 (h2.2.2.1 i₃ _ hi₃) h2.2.1
  refine ⟨by dsimp only [z2_efEmitMP3]; rw [h3.1, h2.1]; omega,
    h3.2.1, fun _ _ hu => h3.2.2.1 _ _ (h2.2.2.1 _ _ hu), ?_⟩
  intro L M B Bσ Bline hL hM hσ hb hB hMσ
  have hm2 := h2.2.2.2 hL hM hσ hb hB hMσ
  exact ⟨by dsimp only [z2_efEmitMP3]; rw [h3.1, h2.1]; omega, h3.2.2.2 hm2.2⟩

/-! ### Part B: Multilinear `ZMod 2` Canonical Normal Form (`z2_canonTerms`) & Uniqueness -/

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_insertVar`. -/
def z2_insertVar {m : Nat} (v : Fin m) : List (Fin m) → List (Fin m)
  | [] => [v]
  | u :: us =>
      if v.val < u.val then v :: u :: us
      else if v.val = u.val then u :: us
      else u :: z2_insertVar v us

private theorem z2_mem_insertVar {m : Nat} (v x : Fin m) (xs : List (Fin m)) :
    x ∈ z2_insertVar v xs ↔ x = v ∨ x ∈ xs := by
  induction xs with
  | nil => simp [z2_insertVar]
  | cons u us ih =>
      dsimp only [z2_insertVar]
      split_ifs with h1 h2
      · simp [List.mem_cons]
      · have huv : u = v := Fin.ext h2.symm
        subst huv; simp [List.mem_cons]
      · simp [List.mem_cons, ih]; tauto

private theorem z2_insertVar_pairwise {m : Nat} (v : Fin m) (xs : List (Fin m))
    (hxs : xs.Pairwise (fun a b => a.val < b.val)) :
    (z2_insertVar v xs).Pairwise (fun a b => a.val < b.val) := by
  induction xs with
  | nil => exact List.pairwise_singleton _ _
  | cons u us ih =>
      dsimp only [z2_insertVar]
      split_ifs with h1 h2
      · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hxs⟩
        rcases List.mem_cons.mp hy with rfl | hyu
        · exact h1
        · exact Nat.lt_trans h1 ((List.pairwise_cons.mp hxs).1 y hyu)
      · exact hxs
      · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih (List.pairwise_cons.mp hxs).2⟩
        rw [z2_mem_insertVar] at hy
        rcases hy with rfl | hyu
        · omega
        · exact (List.pairwise_cons.mp hxs).1 y hyu

private theorem z2_insertVar_length_le {m : Nat} (v : Fin m) (xs : List (Fin m)) :
    (z2_insertVar v xs).length ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [z2_insertVar]
  | cons u us ih => dsimp only [z2_insertVar]; split_ifs <;> (simp; try omega)

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_normMon`. -/
def z2_normMon {m : Nat} : List (Fin m) → List (Fin m) := List.foldr z2_insertVar []

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_normMon_pairwise`. -/
theorem z2_normMon_pairwise {m : Nat} (xs : List (Fin m)) :
    (z2_normMon xs).Pairwise (fun a b => a.val < b.val) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons _ _ ih => exact z2_insertVar_pairwise _ _ ih

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_mem_normMon`. -/
theorem z2_mem_normMon {m : Nat} (v : Fin m) (xs : List (Fin m)) :
    v ∈ z2_normMon xs ↔ v ∈ xs := by
  induction xs with
  | nil => simp [z2_normMon]
  | cons x xs ih => dsimp only [z2_normMon] at ih ⊢; rw [List.foldr_cons, z2_mem_insertVar, ih, List.mem_cons]

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_normMon_length_le`. -/
theorem z2_normMon_length_le {m : Nat} (xs : List (Fin m)) :
    (z2_normMon xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [z2_normMon]
  | cons _ _ ih =>
      dsimp only [z2_normMon] at ih ⊢
      exact Nat.le_trans (z2_insertVar_length_le _ _) (Nat.add_le_add_right ih 1)

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_lexLt`. -/
def z2_lexLt {m : Nat} : List (Fin m) → List (Fin m) → Bool
  | [], [] => false | [], _ :: _ => true | _ :: _, [] => false
  | a :: as, b :: bs => if a.val != b.val then decide (a.val < b.val) else z2_lexLt as bs

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_degLexLt`. -/
def z2_degLexLt {m : Nat} (a b : List (Fin m)) : Bool :=
  if a.length != b.length then decide (a.length < b.length) else z2_lexLt a b

private theorem z2_lexLt_irrefl {m : Nat} (a : List (Fin m)) : z2_lexLt a a = false := by
  induction a with | nil => rfl | cons x xs ih => simp [z2_lexLt, ih]

private theorem z2_lexLt_trans {m : Nat} {a b c : List (Fin m)}
    (hab : z2_lexLt a b = true) (hbc : z2_lexLt b c = true) : z2_lexLt a c = true := by
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> simp_all [z2_lexLt]
  | cons x xs ih =>
      cases b with
      | nil => simp [z2_lexLt] at hab
      | cons y ys =>
          cases c with
          | nil => simp [z2_lexLt] at hbc
          | cons z zs =>
              dsimp only [z2_lexLt] at hab hbc ⊢
              by_cases hxy : x.val = y.val <;> by_cases hyz : y.val = z.val
              · simp [hxy, hyz] at hab hbc ⊢; exact ih hab hbc
              · have hne_xz : (x.val != z.val) = true := bne_iff_ne.mpr (by omega)
                simp [hxy, bne_iff_ne.mpr hyz, hne_xz] at hbc ⊢; exact hbc
              · have hne_xz : (x.val != z.val) = true := bne_iff_ne.mpr (by omega)
                simp [bne_iff_ne.mpr hxy, hyz, hne_xz] at hab ⊢; exact hab
              · simp [bne_iff_ne.mpr hxy, bne_iff_ne.mpr hyz] at hab hbc
                by_cases hxz : x.val = z.val
                · omega
                · simp [bne_iff_ne.mpr hxz]; omega

private theorem z2_lexLt_total {m : Nat} (a b : List (Fin m)) (hne : a ≠ b) :
    z2_lexLt a b = true ∨ z2_lexLt b a = true := by
  induction a generalizing b with
  | nil => cases b <;> [exact absurd rfl hne; exact Or.inl rfl]
  | cons x xs ih =>
      cases b with
      | nil => exact Or.inr rfl
      | cons y ys =>
          dsimp only [z2_lexLt]
          by_cases hxy : x.val = y.val
          · have hxy' : x = y := Fin.ext hxy
            subst hxy'; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            exact ih ys (fun h => hne (congrArg _ h))
          · simp [bne_iff_ne.mpr hxy, bne_iff_ne.mpr (Ne.symm hxy)]; omega

private theorem z2_degLexLt_irrefl {m : Nat} (a : List (Fin m)) : z2_degLexLt a a = false := by
  simp [z2_degLexLt, z2_lexLt_irrefl]

private theorem z2_degLexLt_trans {m : Nat} {a b c : List (Fin m)}
    (hab : z2_degLexLt a b = true) (hbc : z2_degLexLt b c = true) : z2_degLexLt a c = true := by
  dsimp only [z2_degLexLt] at hab hbc ⊢
  by_cases h1 : a.length = b.length <;> by_cases h2 : b.length = c.length
  · have h3 : a.length = c.length := h1.trans h2
    simp [h1, h2, h3] at hab hbc ⊢; exact z2_lexLt_trans hab hbc
  · simp [h1, bne_iff_ne.mpr h2, bne_iff_ne.mpr (by omega : a.length ≠ c.length)] at hbc ⊢; exact hbc
  · simp [bne_iff_ne.mpr h1, h2, bne_iff_ne.mpr (by omega : a.length ≠ c.length)] at hab ⊢; exact hab
  · simp [bne_iff_ne.mpr h1, bne_iff_ne.mpr h2] at hab hbc
    by_cases h3 : a.length = c.length
    · omega
    · simp [bne_iff_ne.mpr h3]; omega

private theorem z2_degLexLt_total {m : Nat} (a b : List (Fin m)) (hne : a ≠ b) :
    z2_degLexLt a b = true ∨ z2_degLexLt b a = true := by
  dsimp only [z2_degLexLt]
  by_cases hlen : a.length = b.length
  · simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; exact z2_lexLt_total a b hne
  · simp [bne_iff_ne.mpr hlen, bne_iff_ne.mpr (Ne.symm hlen)]; omega

private theorem z2_degLexLt_asym {m : Nat} {a b : List (Fin m)}
    (hab : z2_degLexLt a b = true) (hba : z2_degLexLt b a = true) : False := by
  have h := z2_degLexLt_trans hab hba; rw [z2_degLexLt_irrefl] at h; cases h

private theorem z2_degLexLt_length_le {m : Nat} {a b : List (Fin m)}
    (h : z2_degLexLt a b = true) : a.length ≤ b.length := by
  dsimp only [z2_degLexLt] at h; split_ifs at h with hne
  · exact le_of_lt (of_decide_eq_true h)
  · simp at hne; exact le_of_eq hne

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_insertMonXor`. -/
def z2_insertMonXor {m : Nat} (a : List (Fin m)) :
    List (List (Fin m)) → List (List (Fin m))
  | [] => [a]
  | b :: bs => if a = b then bs else if z2_degLexLt a b then a :: b :: bs else b :: z2_insertMonXor a bs

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_evalTerms`. -/
def z2_evalTerms {m : Nat} (ms : List (List (Fin m))) (x : Fin m → Bool) : Bool :=
  ms.foldr (fun mon acc => xor (mon.all x) acc) false

private theorem z2_evalTerms_insertMonXor {m : Nat} (a : List (Fin m)) (bs : List (List (Fin m)))
    (x : Fin m → Bool) :
    z2_evalTerms (z2_insertMonXor a bs) x = xor (a.all x) (z2_evalTerms bs x) := by
  induction bs with
  | nil => simp [z2_insertMonXor, z2_evalTerms]
  | cons b bs ih =>
      dsimp only [z2_insertMonXor, z2_evalTerms] at ih ⊢
      split_ifs with h1 h2
      · subst h1; simp only [List.foldr_cons]
        cases a.all x <;> simp
      · rfl
      · simp only [List.foldr_cons, ih]
        cases a.all x <;> cases b.all x <;> simp

private theorem z2_mem_insertMonXor {m : Nat} (a x : List (Fin m)) (bs : List (List (Fin m)))
    (hbs : bs.Pairwise (fun u v => z2_degLexLt u v = true)) :
    (x ∈ z2_insertMonXor a bs) ↔ ((x = a) ↔ (x ∉ bs)) := by
  induction bs with
  | nil => simp [z2_insertMonXor]
  | cons b bs ih =>
      have hbs_tail := (List.pairwise_cons.mp hbs).2
      have hhead := (List.pairwise_cons.mp hbs).1
      dsimp only [z2_insertMonXor]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, List.mem_cons]
        by_cases hxa : x = a
        · subst hxa
          have hna : x ∉ bs := fun hx => by
            have hc := hhead x hx; rw [z2_degLexLt_irrefl] at hc; cases hc
          simp [hna]
        · simp [hxa]
      · simp only [hab, ↓reduceIte]
        by_cases hlt : z2_degLexLt a b = true
        · simp only [hlt, ↓reduceIte, List.mem_cons]
          by_cases hxa : x = a
          · subst hxa
            have hna_bs : x ∉ bs := fun hmem => by
              have hc := z2_degLexLt_trans hlt (hhead x hmem)
              rw [z2_degLexLt_irrefl] at hc; cases hc
            simp [hab, hna_bs]
          · by_cases hxb : x = b <;> simp [hxa, hxb, Ne.symm hab]
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
          have ih' := ih hbs_tail
          by_cases hxb : x = b
          · subst hxb; simp only [true_or, not_true_eq_false, iff_false, true_iff]
            exact fun h => hab h.symm
          · simp only [hxb, false_or, ih']

private theorem z2_insertMonXor_pairwise {m : Nat} (a : List (Fin m)) (bs : List (List (Fin m)))
    (hbs : bs.Pairwise (fun u v => z2_degLexLt u v = true)) :
    (z2_insertMonXor a bs).Pairwise (fun u v => z2_degLexLt u v = true) := by
  induction bs with
  | nil => exact List.pairwise_singleton _ _
  | cons b bs ih =>
      have hpc := List.pairwise_cons.mp hbs
      dsimp only [z2_insertMonXor]
      split_ifs with h1 h2
      · exact hpc.2
      · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hbs⟩
        rcases List.mem_cons.mp hy with rfl | hyb
        · exact h2
        · exact z2_degLexLt_trans h2 (hpc.1 y hyb)
      · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih hpc.2⟩
        have hy_mem := (z2_mem_insertMonXor a y bs hpc.2).mp hy
        by_cases hya : y = a
        · subst hya; exact (z2_degLexLt_total y b h1).resolve_left h2
        · exact hpc.1 y (by by_contra hnb; exact hya (hy_mem.mpr hnb))

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_canonTerms`. -/
def z2_canonTerms {m : Nat} (p : SparsePoly (ZMod 2) m) : List (List (Fin m)) :=
  p.foldr (fun t acc => if t.1 = 0 then acc else z2_insertMonXor (z2_normMon t.2) acc) []

private theorem z2_canonTerms_cons {m : Nat} (t : ZMod 2 × List (Fin m)) (ts : SparsePoly (ZMod 2) m) :
    z2_canonTerms (t :: ts) =
      if t.1 = 0 then z2_canonTerms ts else z2_insertMonXor (z2_normMon t.2) (z2_canonTerms ts) :=
  rfl

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_canonTerms_sorted`. -/
theorem z2_canonTerms_sorted {m : Nat} (p : SparsePoly (ZMod 2) m) :
    (z2_canonTerms p).Pairwise (fun u v => z2_degLexLt u v = true) ∧
    (∀ mon ∈ z2_canonTerms p, mon.Pairwise (fun a b => a.val < b.val)) ∧
    (z2_canonTerms p).length ≤ p.length ∧
    (∀ mon ∈ z2_canonTerms p, mon.length ≤ SparsePoly.symbolSize p) := by
  induction p with
  | nil => simp [z2_canonTerms]
  | cons t ts ih =>
      rw [z2_canonTerms_cons]
      have hss : SparsePoly.symbolSize (t :: ts) = t.2.length + 1 + SparsePoly.symbolSize ts := by
        dsimp only [SparsePoly.symbolSize]; simp [List.map_cons, List.sum_cons]
      split_ifs with hz
      · refine ⟨ih.1, ih.2.1, by simp; omega, fun mon hm => le_trans (ih.2.2.2 mon hm) (by omega)⟩
      · refine ⟨z2_insertMonXor_pairwise _ _ ih.1, fun mon hm => ?_, ?_, fun mon hm => ?_⟩
        · rw [z2_mem_insertMonXor _ _ _ ih.1] at hm
          by_cases heq : mon = z2_normMon t.2
          · subst heq; exact z2_normMon_pairwise t.2
          · exact ih.2.1 mon (by by_contra hn; exact heq (hm.mpr hn))
        · have hle : (z2_insertMonXor (z2_normMon t.2) (z2_canonTerms ts)).length ≤
              (z2_canonTerms ts).length + 1 := by
            clear ih; induction (z2_canonTerms ts) with
            | nil => simp [z2_insertMonXor]
            | cons _ _ ih' => dsimp only [z2_insertMonXor]; split_ifs <;> (simp; try omega)
          simp only [List.length_cons]; omega
        · rw [z2_mem_insertMonXor _ _ _ ih.1] at hm
          by_cases heq : mon = z2_normMon t.2
          · subst heq; exact le_trans (z2_normMon_length_le t.2) (by omega)
          · exact le_trans (ih.2.2.2 mon (by by_contra hn; exact heq (hm.mpr hn))) (by omega)

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_evalTerms_canonTerms`. -/
theorem z2_evalTerms_canonTerms {m : Nat} (p : SparsePoly (ZMod 2) m) (x : Fin m → Bool) :
    MvPolynomial.eval (fun v => if x v then (1 : ZMod 2) else 0)
        (PNP.PolynomialCalculusPHP.sparsePolyToMvPoly p) =
      if z2_evalTerms (z2_canonTerms p) x then 1 else 0 := by
  induction p with
  | nil =>
      simp [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom,
        z2_canonTerms, z2_evalTerms]
  | cons t ts ih =>
      dsimp only [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom] at ih ⊢
      simp only [List.map_cons, List.sum_cons, map_add, map_mul, RingHom.id_apply,
        MvPolynomial.eval_C, ih]
      rw [z2_canonTerms_cons]
      have hprod : (t.2.map fun v => if x v then (1 : ZMod 2) else 0).prod =
          if t.2.all x then 1 else 0 := by
        induction t.2 with
        | nil => simp
        | cons u us ihu =>
            simp only [List.map_cons, List.prod_cons, List.all_cons, ihu]
            by_cases hxu : x u = true <;> by_cases hus : us.all x = true <;>
              simp [hxu, hus]
      have heval_prod : MvPolynomial.eval (fun v => if x v then (1 : ZMod 2) else 0)
          (t.2.map MvPolynomial.X).prod = if t.2.all x then 1 else 0 := by
        rw [map_list_prod, List.map_map]
        simpa only [Function.comp_def, MvPolynomial.eval_X] using hprod
      have hall : (z2_normMon t.2).all x = t.2.all x := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, z2_mem_normMon]
      rw [heval_prod]
      have hlt2 : t.1.val < 2 := ZMod.val_lt t.1
      rcases (by omega : t.1.val = 0 ∨ t.1.val = 1) with h0 | h1
      · have ht0 : t.1 = 0 := ZMod.val_injective 2 h0
        simp only [ht0, ↓reduceIte, zero_mul, zero_add]
      · have ht1 : t.1 = 1 := ZMod.val_injective 2 h1
        simp only [ht1, show ((1 : ZMod 2) = 0) ↔ False by decide, ↓reduceIte,
          one_mul, z2_evalTerms_insertMonXor, hall]
        cases t.2.all x <;> cases z2_evalTerms (z2_canonTerms ts) x <;> decide

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_symDiffSorted`. -/
def z2_symDiffSorted {m : Nat} :
    List (List (Fin m)) → List (List (Fin m)) → List (List (Fin m))
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
      if x = y then z2_symDiffSorted xs ys
      else if z2_degLexLt x y then x :: z2_symDiffSorted xs (y :: ys)
      else y :: z2_symDiffSorted (x :: xs) ys

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_evalTerms_symDiffSorted`. -/
theorem z2_evalTerms_symDiffSorted {m : Nat} (xs ys : List (List (Fin m)))
    (a : Fin m → Bool) :
    z2_evalTerms (z2_symDiffSorted xs ys) a = xor (z2_evalTerms xs a) (z2_evalTerms ys a) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [z2_symDiffSorted, z2_evalTerms]
  | cons x xs ihx =>
      induction ys with
      | nil => simp [z2_symDiffSorted, z2_evalTerms]
      | cons y ys ihy =>
          unfold z2_symDiffSorted
          dsimp only [z2_evalTerms] at ihx ihy ⊢
          split_ifs with hxy hlt
          · subst hxy
            have hrec := ihx ys
            simp only [List.foldr_cons]
            cases h1 : x.all a <;> cases h2 : xs.foldr (fun mon acc => xor (mon.all a) acc) false <;>
              cases h3 : ys.foldr (fun mon acc => xor (mon.all a) acc) false <;>
              simp [hrec, h1, h2, h3]
          · simp only [List.foldr_cons]; rw [ihx (y :: ys)]
            simp only [List.foldr_cons]
            cases x.all a <;> cases y.all a <;>
              cases xs.foldr (fun mon acc => xor (mon.all a) acc) false <;>
              cases ys.foldr (fun mon acc => xor (mon.all a) acc) false <;> rfl
          · simp only [List.foldr_cons]; rw [ihy]
            simp only [List.foldr_cons]
            cases x.all a <;> cases y.all a <;>
              cases xs.foldr (fun mon acc => xor (mon.all a) acc) false <;>
              cases ys.foldr (fun mon acc => xor (mon.all a) acc) false <;> rfl

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_symDiffSorted_sorted`. -/
theorem z2_symDiffSorted_sorted {m : Nat} (xs ys : List (List (Fin m)))
    (hxs : xs.Pairwise (fun u v => z2_degLexLt u v = true))
    (hys : ys.Pairwise (fun u v => z2_degLexLt u v = true)) :
    (z2_symDiffSorted xs ys).Pairwise (fun u v => z2_degLexLt u v = true) ∧
    (∀ z ∈ z2_symDiffSorted xs ys, z ∈ xs ∨ z ∈ ys) ∧
    (z2_symDiffSorted xs ys).length ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [z2_symDiffSorted]
      | cons y ys =>
          simp only [z2_symDiffSorted, List.length_cons, List.length_nil]
          exact ⟨hys, fun _ h => Or.inr h, by omega⟩
  | cons x xs ihx =>
      induction ys with
      | nil =>
          simp only [z2_symDiffSorted, List.length_cons, List.length_nil, Nat.add_zero]
          exact ⟨hxs, fun _ h => Or.inl h, le_rfl⟩
      | cons y ys ihy =>
          have hpx := List.pairwise_cons.mp hxs
          have hpy := List.pairwise_cons.mp hys
          unfold z2_symDiffSorted
          split_ifs with hxy hlt
          · have hr := ihx ys hpx.2 hpy.2
            exact ⟨hr.1, fun z hz => (hr.2.1 z hz).elim (Or.inl ∘ List.mem_cons_of_mem _)
              (Or.inr ∘ List.mem_cons_of_mem _), by have := hr.2.2; simp only [List.length_cons]; omega⟩
          · have hr := ihx (y :: ys) hpx.2 hys
            refine ⟨List.pairwise_cons.mpr ⟨fun z hz => ?_, hr.1⟩, fun z hz => ?_,
              by have := hr.2.2; simp only [List.length_cons] at this ⊢; omega⟩
            · rcases hr.2.1 z hz with hx | hy
              · exact hpx.1 z hx
              · rcases List.mem_cons.mp hy with rfl | hy'
                · exact hlt
                · exact z2_degLexLt_trans hlt (hpy.1 z hy')
            · rcases List.mem_cons.mp hz with rfl | hzt
              · exact Or.inl List.mem_cons_self
              · exact (hr.2.1 z hzt).elim (Or.inl ∘ List.mem_cons_of_mem _) Or.inr
          · have hyx : z2_degLexLt y x = true := (z2_degLexLt_total x y hxy).resolve_left hlt
            have hr := ihy hpy.2
            refine ⟨List.pairwise_cons.mpr ⟨fun z hz => ?_, hr.1⟩, fun z hz => ?_,
              by have := hr.2.2; simp only [List.length_cons] at this ⊢; omega⟩
            · rcases hr.2.1 z hz with hx | hy
              · rcases List.mem_cons.mp hx with rfl | hx'
                · exact hyx
                · exact z2_degLexLt_trans hyx (hpx.1 z hx')
              · exact hpy.1 z hy
            · rcases List.mem_cons.mp hz with rfl | hzt
              · exact Or.inr List.mem_cons_self
              · exact (hr.2.1 z hzt).elim Or.inl (Or.inr ∘ List.mem_cons_of_mem _)

private theorem z2_pairwise_lt_eq_of_same_mem {m : Nat} :
    ∀ (s₁ s₂ : List (Fin m)),
      s₁.Pairwise (fun a b => a.val < b.val) →
      s₂.Pairwise (fun a b => a.val < b.val) →
      (∀ v, v ∈ s₁ ↔ v ∈ s₂) → s₁ = s₂
  | [], [], _, _, _ => rfl
  | [], v :: _, _, _, h => False.elim ((h v).mpr List.mem_cons_self |> List.not_mem_nil)
  | v :: _, [], _, _, h => False.elim ((h v).mp List.mem_cons_self |> List.not_mem_nil)
  | a :: as, b :: bs, ha, hb, h => by
      have ha' := List.pairwise_cons.mp ha; have hb' := List.pairwise_cons.mp hb
      have hab : a = b := by
        rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with rfl | h1
        · rfl
        · rcases List.mem_cons.mp ((h b).mpr List.mem_cons_self) with rfl | h2
          · rfl
          · exfalso; have := ha'.1 b h2; have := hb'.1 a h1; omega
      subst hab; congr 1
      refine z2_pairwise_lt_eq_of_same_mem as bs ha'.2 hb'.2 fun v => ?_
      constructor
      · intro hv
        have hne : v ≠ a := fun h0 => by subst h0; exact Nat.lt_irrefl _ (ha'.1 v hv)
        exact (List.mem_cons.mp ((h v).mp (List.mem_cons_of_mem _ hv))).resolve_left hne
      · intro hv
        have hne : v ≠ a := fun h0 => by subst h0; exact Nat.lt_irrefl _ (hb'.1 v hv)
        exact (List.mem_cons.mp ((h v).mpr (List.mem_cons_of_mem _ hv))).resolve_left hne

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_eq_nil_of_evalTerms_false`. -/
theorem z2_eq_nil_of_evalTerms_false {m : Nat} (ms : List (List (Fin m)))
    (hms : ms.Pairwise (fun u v => z2_degLexLt u v = true))
    (hmono : ∀ s ∈ ms, s.Pairwise (fun a b => a.val < b.val))
    (heval : ∀ x : Fin m → Bool, z2_evalTerms ms x = false) : ms = [] := by
  cases ms with
  | nil => rfl
  | cons m₀ rest =>
      exfalso
      let x₀ : Fin m → Bool := fun v => decide (v ∈ m₀)
      have hm₀_true : m₀.all x₀ = true := by simp [x₀, List.all_eq_true]
      have hrest_false : ∀ r ∈ rest, r.all x₀ = false := by
        intro r hr
        by_contra hnt
        have hr_true : r.all x₀ = true := Bool.eq_true_of_not_eq_false hnt
        have hsub : ∀ v ∈ r, v ∈ m₀ := fun v hv => by
          have := of_decide_eq_true (List.all_eq_true.mp hr_true v hv); exact this
        have hnd_r : r.Nodup :=
          (hmono r (List.mem_cons_of_mem _ hr)).imp (fun {x y : Fin m} (h : x.val < y.val) => Fin.ne_of_lt h)
        have hlen_le : r.length ≤ m₀.length := List.Nodup.length_le_of_subset hnd_r hsub
        have hlen_ge : m₀.length ≤ r.length := z2_degLexLt_length_le ((List.pairwise_cons.mp hms).1 r hr)
        have hsub2 : ∀ v ∈ m₀, v ∈ r := fun v hv => by
          by_contra hnv
          have hsub' : ∀ w ∈ r, w ∈ m₀.erase v := fun w hw =>
            (List.mem_erase_of_ne (fun hwe => by subst hwe; exact hnv hw)).mpr (hsub w hw)
          have hle' := List.Nodup.length_le_of_subset hnd_r hsub'
          have hpos : 0 < m₀.length := List.length_pos_of_mem hv
          rw [List.length_erase_of_mem hv] at hle'; omega
        have heq := z2_pairwise_lt_eq_of_same_mem m₀ r (hmono m₀ List.mem_cons_self)
          (hmono r (List.mem_cons_of_mem _ hr)) (fun v => ⟨hsub2 v, hsub v⟩)
        have hlt := (List.pairwise_cons.mp hms).1 r hr
        rw [← heq, z2_degLexLt_irrefl] at hlt; cases hlt
      have hfold : rest.foldr (fun mon acc => xor (mon.all x₀) acc) false = false := by
        clear hms hmono heval hm₀_true
        induction rest with
        | nil => rfl
        | cons r rs ih =>
            rw [List.foldr_cons, hrest_false r List.mem_cons_self, Bool.false_xor]
            exact ih (fun u hu => hrest_false u (List.mem_cons_of_mem _ hu))
      have hbot := heval x₀
      dsimp only [z2_evalTerms] at hbot
      rw [List.foldr_cons, hm₀_true, hfold] at hbot; cases hbot

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_eq_of_evalTerms_eq`. -/
theorem z2_eq_of_evalTerms_eq {m : Nat} (ms₁ ms₂ : List (List (Fin m)))
    (h1 : ms₁.Pairwise (fun u v => z2_degLexLt u v = true))
    (h2 : ms₂.Pairwise (fun u v => z2_degLexLt u v = true))
    (hm1 : ∀ s ∈ ms₁, s.Pairwise (fun a b => a.val < b.val))
    (hm2 : ∀ s ∈ ms₂, s.Pairwise (fun a b => a.val < b.val))
    (heq : ∀ x : Fin m → Bool, z2_evalTerms ms₁ x = z2_evalTerms ms₂ x) : ms₁ = ms₂ := by
  have hs := z2_symDiffSorted_sorted ms₁ ms₂ h1 h2
  have hnil := z2_eq_nil_of_evalTerms_false (z2_symDiffSorted ms₁ ms₂) hs.1
    (fun s hsm => (hs.2.1 s hsm).elim (hm1 s) (hm2 s))
    (fun x => by rw [z2_evalTerms_symDiffSorted, heq x, Bool.xor_self])
  clear h1 h2 hm1 hm2 heq hs
  induction ms₁ generalizing ms₂ with
  | nil => simpa [z2_symDiffSorted] using hnil.symm
  | cons a as ih =>
      cases ms₂ with
      | nil => simp [z2_symDiffSorted] at hnil
      | cons b bs =>
          by_cases hab : a = b
          · simp only [z2_symDiffSorted, hab, ↓reduceIte] at hnil
            subst hab; exact congrArg (a :: ·) (ih bs hnil)
          · by_cases hlt : z2_degLexLt a b = true
            · simp only [z2_symDiffSorted, hab, hlt, ↓reduceIte] at hnil; cases hnil
            · simp only [z2_symDiffSorted, hab, hlt, Bool.false_eq_true, ↓reduceIte] at hnil; cases hnil

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_mulVarSorted`. -/
def z2_mulVarSorted {m : Nat} (w : Fin m) :
    List (List (Fin m)) → List (List (Fin m))
  | [] => []
  | a :: as => z2_symDiffSorted [z2_insertVar w a] (z2_mulVarSorted w as)

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_mulVarSorted_spec`. -/
theorem z2_mulVarSorted_spec {m : Nat} (w : Fin m) (ms : List (List (Fin m)))
    (hms : ∀ s ∈ ms, s.Pairwise (fun a b => a.val < b.val)) :
    (z2_mulVarSorted w ms).Pairwise (fun u v => z2_degLexLt u v = true) ∧
    (∀ s ∈ z2_mulVarSorted w ms, s.Pairwise (fun a b => a.val < b.val)) ∧
    (z2_mulVarSorted w ms).length ≤ ms.length ∧
    ∀ x : Fin m → Bool, z2_evalTerms (z2_mulVarSorted w ms) x = (x w && z2_evalTerms ms x) := by
  induction ms with
  | nil => simp [z2_mulVarSorted, z2_evalTerms]
  | cons a as ih =>
      have iha := ih (fun s hs => hms s (List.mem_cons_of_mem _ hs))
      have ha : (z2_insertVar w a).Pairwise (fun u v => u.val < v.val) :=
        z2_insertVar_pairwise w a (hms a List.mem_cons_self)
      have hs := z2_symDiffSorted_sorted [z2_insertVar w a] (z2_mulVarSorted w as)
        (List.pairwise_singleton _ _) iha.1
      refine ⟨hs.1, fun s hsm => ?_, ?_, fun x => ?_⟩
      · rcases hs.2.1 s hsm with h1 | h2
        · rw [List.mem_singleton.mp h1]; exact ha
        · exact iha.2.1 s h2
      · simp only [z2_mulVarSorted, List.length_cons]
        have hlen1 : ([z2_insertVar w a]).length = 1 := rfl
        have := hs.2.2; omega
      · dsimp only [z2_mulVarSorted]
        rw [z2_evalTerms_symDiffSorted, iha.2.2.2 x]
        have he1 : z2_evalTerms [z2_insertVar w a] x = (x w && a.all x) := by
          have hall : (z2_insertVar w a).all x = (x w && a.all x) := by
            apply Bool.eq_iff_iff.mpr
            simp [List.all_eq_true, z2_mem_insertVar]
          simp [z2_evalTerms, hall]
        dsimp only [z2_evalTerms] at he1 ⊢
        rw [he1, List.foldr_cons]
        cases x w <;> cases a.all x <;> cases as.foldr _ false <;> rfl

/-! ### Part C: Balanced Parity Trees (`z2_xtreeAlt`), Schemas, and `ExtPC_{ZMod 2} ≡_p EF` -/

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_xor`. -/
def z2_xor {N : Nat} (A B : FregeFormula N) : FregeFormula N :=
  (A.imp B).imp ((B.imp A).imp .falsum)

private theorem z2_xor_eval {N : Nat} (A B : FregeFormula N) (a : Assignment N) :
    (z2_xor A B).eval a = xor (A.eval a) (B.eval a) := by
  dsimp only [z2_xor, FregeFormula.eval]
  cases A.eval a <;> cases B.eval a <;> rfl

private theorem z2_xor_formSize {N : Nat} (A B : FregeFormula N) :
    (z2_xor A B).formSize = 2 * A.formSize + 2 * B.formSize + 5 := by
  dsimp only [z2_xor, FregeFormula.formSize]; omega

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_evensOdds`. -/
def z2_evensOdds {α : Type} : List α → List α × List α
  | [] => ([], [])
  | x :: xs => let p := z2_evensOdds xs; (x :: p.2, p.1)

private theorem z2_evensOdds_length {α : Type} (xs : List α) :
    let p := z2_evensOdds xs
    p.1.length + p.2.length = xs.length ∧ p.2.length ≤ p.1.length ∧ p.1.length ≤ p.2.length + 1 := by
  induction xs with
  | nil => simp [z2_evensOdds]
  | cons x xs ih =>
      dsimp only [z2_evensOdds] at ih ⊢; simp only [List.length_cons]; omega

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_xtreeAlt`. -/
def z2_xtreeAlt {N : Nat} (fs : List (FregeFormula N)) : FregeFormula N :=
  match fs with
  | [] => .falsum
  | [a] => a
  | x :: y :: ys =>
      let p := z2_evensOdds (y :: ys)
      z2_xor (z2_xtreeAlt (x :: p.2)) (z2_xtreeAlt p.1)
termination_by fs.length
decreasing_by
  all_goals
    have h := z2_evensOdds_length (y :: ys)
    simp only [List.length_cons] at h ⊢
    omega

private theorem z2_evensOdds_mem {α : Type} (xs : List α) :
    (∀ f ∈ (z2_evensOdds xs).1, f ∈ xs) ∧ (∀ f ∈ (z2_evensOdds xs).2, f ∈ xs) := by
  induction xs with
  | nil => simp [z2_evensOdds]
  | cons x xs ih =>
      dsimp only [z2_evensOdds]
      refine ⟨fun f hf => ?_, fun f hf => ?_⟩
      · rcases List.mem_cons.mp hf with rfl | h2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.2 f h2)
      · exact List.mem_cons_of_mem _ (ih.1 f hf)

private theorem z2_xtreeAlt_formSize_le {N : Nat} :
    ∀ (k : Nat) (fs : List (FregeFormula N)) (B : Nat),
      fs.length ≤ k → (∀ f ∈ fs, f.formSize ≤ B) →
      (z2_xtreeAlt fs).formSize ≤ (B + 5) * (fs.length ^ 3 + 1)
  | _, [], _, _, _ => by simp [z2_xtreeAlt, FregeFormula.formSize]
  | _, [a], B, _, hf => by
      have ha := hf a List.mem_cons_self
      simp only [z2_xtreeAlt, List.length_singleton, Nat.one_pow]; nlinarith
  | 0, _ :: _ :: _, _, hk, _ => by simp at hk
  | k + 1, x :: y :: ys, B, hk, hf => by
      let p := z2_evensOdds (y :: ys); have hp := z2_evensOdds_length (y :: ys)
      change p.1.length + p.2.length = (y :: ys).length ∧ p.2.length ≤ p.1.length ∧ p.1.length ≤ p.2.length + 1 at hp
      have hmem := z2_evensOdds_mem (y :: ys)
      have hL_len : (x :: p.2).length ≤ k := by simp only [List.length_cons] at hk hp ⊢; omega
      have hR_len : p.1.length ≤ k := by simp only [List.length_cons] at hk hp; omega
      have ihL := z2_xtreeAlt_formSize_le k (x :: p.2) B hL_len fun f hf' =>
        (List.mem_cons.mp hf').elim (fun h => h ▸ hf x List.mem_cons_self)
          fun h => hf f (List.mem_cons_of_mem _ (hmem.2 f h))
      have ihR := z2_xtreeAlt_formSize_le k p.1 B hR_len fun f hp1 => hf f (List.mem_cons_of_mem _ (hmem.1 f hp1))
      rw [show z2_xtreeAlt (x :: y :: ys) = z2_xor (z2_xtreeAlt (x :: p.2)) (z2_xtreeAlt p.1) by rw [z2_xtreeAlt],
        z2_xor_formSize]
      set m1 := (x :: p.2).length; set m2 := p.1.length
      have hm1_eq : m1 = p.2.length + 1 := rfl
      have hm12 : m1 + m2 = (x :: y :: ys).length := by simp only [List.length_cons] at hp ⊢; omega
      have hpos_m2 : 1 ≤ m2 := by simp only [List.length_cons] at hp; omega
      have hcub : 2 * m1 ^ 3 + 2 * m2 ^ 3 + 5 ≤ (m1 + m2) ^ 3 + 1 := by
        have h1 : 1 ≤ m2 ^ 3 := Nat.one_le_pow 3 m2 hpos_m2
        rcases le_iff_eq_or_lt.mp (by omega : m2 ≤ m1) with h_eq | h_lt
        · rw [← h_eq]; have : (m2 + m2) ^ 3 = 8 * m2 ^ 3 := by ring
          omega
        · rw [show m1 = m2 + 1 by omega]; have h2 : 1 ≤ m2 ^ 2 := Nat.one_le_pow 2 m2 hpos_m2
          have e1 : (m2 + 1 + m2) ^ 3 = 8 * m2 ^ 3 + 12 * m2 ^ 2 + 6 * m2 + 1 := by ring
          have e2 : (m2 + 1) ^ 3 = m2 ^ 3 + 3 * m2 ^ 2 + 3 * m2 + 1 := by ring
          omega
      rw [← hm12]
      calc 2 * (z2_xtreeAlt (x :: p.2)).formSize + 2 * (z2_xtreeAlt p.1).formSize + 5
          ≤ 2 * ((B + 5) * (m1 ^ 3 + 1)) + 2 * ((B + 5) * (m2 ^ 3 + 1)) + 5 := by omega
        _ = (B + 5) * (2 * m1 ^ 3 + 2 * m2 ^ 3 + 4) + 5 := by ring
        _ ≤ (B + 5) * (2 * m1 ^ 3 + 2 * m2 ^ 3 + 5) := by
            have heq : (B + 5) * (2 * m1 ^ 3 + 2 * m2 ^ 3 + 5) = (B + 5) * (2 * m1 ^ 3 + 2 * m2 ^ 3 + 4) + (B + 5) :=
              by ring
            omega
        _ ≤ (B + 5) * ((m1 + m2) ^ 3 + 1) := Nat.mul_le_mul_left _ hcub

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_pcrVarToFrege`. -/
def z2_pcrVarToFrege {N : Nat} (w : Fin (2 * N)) : FregeFormula N :=
  if PNP.AlgebraicProofCore.pcrPol w then FregeFormula.var (PNP.AlgebraicProofCore.pcrUnvar w)
  else (FregeFormula.var (PNP.AlgebraicProofCore.pcrUnvar w)).neg

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_monToFrege`. -/
def z2_monToFrege {N : Nat} : List (Fin (2 * N)) → FregeFormula N
  | [] => fregeTop
  | [w] => z2_pcrVarToFrege w
  | w :: u :: us => fregeAnd (z2_pcrVarToFrege w) (z2_monToFrege (u :: us))

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_pcrVarToFrege_formSize`. -/
theorem z2_pcrVarToFrege_formSize {N : Nat} (w : Fin (2 * N)) :
    (z2_pcrVarToFrege w).formSize ≤ 3 := by
  dsimp only [z2_pcrVarToFrege]
  split_ifs <;> simp [FregeFormula.neg, FregeFormula.formSize]

private theorem z2_monToFrege_formSize {N : Nat} (m : List (Fin (2 * N))) :
    (z2_monToFrege m).formSize ≤ 8 * (m.length + 1) := by
  induction m with
  | nil => simp [z2_monToFrege, fregeTop, FregeFormula.formSize]
  | cons w ws ih =>
      cases ws with
      | nil =>
          dsimp only [z2_monToFrege]
          exact le_trans (z2_pcrVarToFrege_formSize w) (by simp)
      | cons u us =>
          change (fregeAnd (z2_pcrVarToFrege w) (z2_monToFrege (u :: us))).formSize ≤ _
          have hw := z2_pcrVarToFrege_formSize w
          dsimp only [fregeAnd, FregeFormula.neg, FregeFormula.formSize] at ih ⊢
          simp only [List.length_cons] at ih ⊢
          omega

/-- Internal `ExtPC`-to-`EF` bridge helper `Z2Bd`. -/
abbrev Z2Bd {k : Nat} {φ : FregeFormula k}
    (s : ClosedFregeSchema k φ) (L M : Nat) : Prop :=
  s.steps.length ≤ L ∧ ∀ χ ∈ efRun ([] : List (FregeFormula (k + 0))) [] s.steps, χ.formSize ≤ M

/-- Internal `ExtPC`-to-`EF` bridge helper `fv`. -/
abbrev fv {k : Nat} (i : Fin k) : FregeFormula k := FregeFormula.var i

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_ts`. -/
theorem z2_ts (k : Nat) (φ : FregeFormula k) (h : z2_allAssign k φ.eval = true) :
    ∃ (s : ClosedFregeSchema k φ) (l m : Nat), Z2Bd s l m :=
  z2_mkTautSchema_exists φ (z2_allAssign_true k φ.eval h)

/-- Internal `ExtPC`-to-`EF` bridge helper `Z2Schemas`. -/
structure Z2Schemas where
  L : Nat
  M : Nat
  top : ClosedFregeSchema 0 fregeTop
  botOfNotTop : ClosedFregeSchema 0 (fregeTop.neg.imp .falsum)
  idImp : ClosedFregeSchema 1 ((fv 0).imp (fv 0))
  impTrans : ClosedFregeSchema 3 (((fv 0).imp (fv 1)).imp (((fv 1).imp (fv 2)).imp ((fv 0).imp (fv 2))))
  iffRefl : ClosedFregeSchema 1 (fregeIff (fv 0) (fv 0))
  iffSymm : ClosedFregeSchema 2 ((fregeIff (fv 0) (fv 1)).imp (fregeIff (fv 1) (fv 0)))
  iffTrans : ClosedFregeSchema 3
    ((fregeIff (fv 0) (fv 1)).imp ((fregeIff (fv 1) (fv 2)).imp (fregeIff (fv 0) (fv 2))))
  consNil : ClosedFregeSchema 1 (fregeIff (fv 0) (z2_xor (fv 0) .falsum))
  consStep : ClosedFregeSchema 4 ((fregeIff (fv 0) (z2_xor (fv 1) (fv 2))).imp
    (fregeIff (z2_xor (fv 0) (fv 3)) (z2_xor (fv 1) (z2_xor (fv 3) (fv 2)))))
  symNilL : ClosedFregeSchema 1 (fregeIff (z2_xor .falsum (fv 0)) (fv 0))
  symNilR : ClosedFregeSchema 1 (fregeIff (z2_xor (fv 0) .falsum) (fv 0))
  xorCancel2 : ClosedFregeSchema 5 ((fregeIff (fv 0) (z2_xor (fv 2) (fv 3))).imp
    ((fregeIff (fv 1) (z2_xor (fv 2) (fv 4))).imp (fregeIff (z2_xor (fv 0) (fv 1)) (z2_xor (fv 3) (fv 4)))))
  xorAssocL : ClosedFregeSchema 4 ((fregeIff (fv 0) (z2_xor (fv 2) (fv 3))).imp
    (fregeIff (z2_xor (fv 0) (fv 1)) (z2_xor (fv 2) (z2_xor (fv 3) (fv 1)))))
  xorPullR : ClosedFregeSchema 4 ((fregeIff (fv 1) (z2_xor (fv 2) (fv 3))).imp
    (fregeIff (z2_xor (fv 0) (fv 1)) (z2_xor (fv 2) (z2_xor (fv 0) (fv 3)))))
  xorCongrR : ClosedFregeSchema 3
    ((fregeIff (fv 1) (fv 2)).imp (fregeIff (z2_xor (fv 0) (fv 1)) (z2_xor (fv 0) (fv 2))))
  xorCongrLR : ClosedFregeSchema 4 ((fregeIff (fv 0) (fv 2)).imp
    ((fregeIff (fv 1) (fv 3)).imp (fregeIff (z2_xor (fv 0) (fv 1)) (z2_xor (fv 2) (fv 3)))))
  xorComm : ClosedFregeSchema 2 (fregeIff (z2_xor (fv 0) (fv 1)) (z2_xor (fv 1) (fv 0)))
  andBot : ClosedFregeSchema 1 (fregeIff (fregeAnd (fv 0) .falsum) .falsum)
  andTop : ClosedFregeSchema 1 (fregeIff (fregeAnd (fv 0) fregeTop) (fv 0))
  andSelf : ClosedFregeSchema 1 (fregeIff (fregeAnd (fv 0) (fv 0)) (fv 0))
  andComm : ClosedFregeSchema 2 (fregeIff (fregeAnd (fv 0) (fv 1)) (fregeAnd (fv 1) (fv 0)))
  andAbsorbL : ClosedFregeSchema 2 (fregeIff (fregeAnd (fv 0) (fregeAnd (fv 0) (fv 1))) (fregeAnd (fv 0) (fv 1)))
  andPullR : ClosedFregeSchema 4 ((fregeIff (fregeAnd (fv 0) (fv 2)) (fv 3)).imp
    (fregeIff (fregeAnd (fv 0) (fregeAnd (fv 1) (fv 2))) (fregeAnd (fv 1) (fv 3))))
  andCongrR : ClosedFregeSchema 3
    ((fregeIff (fv 1) (fv 2)).imp (fregeIff (fregeAnd (fv 0) (fv 1)) (fregeAnd (fv 0) (fv 2))))
  andXor : ClosedFregeSchema 4 ((fregeIff (fv 1) (z2_xor (fv 2) (fv 3))).imp
    (fregeIff (fregeAnd (fv 0) (fv 1)) (z2_xor (fregeAnd (fv 0) (fv 2)) (fregeAnd (fv 0) (fv 3)))))
  negOfIff : ClosedFregeSchema 2 ((fv 0).neg.imp ((fregeIff (fv 0) (fv 1)).imp (fv 1).neg))
  negXorNeg : ClosedFregeSchema 3
    ((fv 0).neg.imp ((fv 1).neg.imp ((fregeIff (z2_xor (fv 0) (fv 1)) (fv 2)).imp (fv 2).neg)))
  negAndL : ClosedFregeSchema 2 ((fv 1).neg.imp (fregeAnd (fv 0) (fv 1)).neg)
  impAndL : ClosedFregeSchema 3 (((fv 0).imp (fregeAnd (fv 1) (fv 2))).imp ((fv 0).imp (fv 1)))
  impAndR : ClosedFregeSchema 3 (((fv 0).imp (fregeAnd (fv 1) (fv 2))).imp ((fv 0).imp (fv 2)))
  impNegNeg : ClosedFregeSchema 2 (((fv 0).imp (fv 1)).imp ((fv 0).imp (fv 1).neg.neg))
  twinAx : ClosedFregeSchema 1 (z2_xor (z2_xor fregeTop (fv 0).neg) (fv 0)).neg
  extSame : ClosedFregeSchema 2
    (((fv 0).imp (fregeAnd (fv 1) (fv 1))).imp (((fregeAnd (fv 1) (fv 1)).imp (fv 0)).imp (z2_xor (fv 1) (fv 0)).neg))
  extDiffL : ClosedFregeSchema 3 (((fv 0).imp (fregeAnd (fv 1) (fv 2))).imp
    (((fregeAnd (fv 1) (fv 2)).imp (fv 0)).imp (z2_xor (fv 0) (fregeAnd (fv 1) (fv 2))).neg))
  extDiffR : ClosedFregeSchema 3 (((fv 0).imp (fregeAnd (fv 1) (fv 2))).imp
    (((fregeAnd (fv 1) (fv 2)).imp (fv 0)).imp (z2_xor (fv 0) (fregeAnd (fv 2) (fv 1))).neg))
  top_bd : Z2Bd top L M
  botOfNotTop_bd : Z2Bd botOfNotTop L M
  iffRefl_bd : Z2Bd iffRefl L M
  iffSymm_bd : Z2Bd iffSymm L M
  iffTrans_bd : Z2Bd iffTrans L M
  consNil_bd : Z2Bd consNil L M
  consStep_bd : Z2Bd consStep L M
  symNilL_bd : Z2Bd symNilL L M
  symNilR_bd : Z2Bd symNilR L M
  xorCancel2_bd : Z2Bd xorCancel2 L M
  xorAssocL_bd : Z2Bd xorAssocL L M
  xorPullR_bd : Z2Bd xorPullR L M
  xorCongrR_bd : Z2Bd xorCongrR L M
  xorCongrLR_bd : Z2Bd xorCongrLR L M
  andBot_bd : Z2Bd andBot L M
  andTop_bd : Z2Bd andTop L M
  andSelf_bd : Z2Bd andSelf L M
  andComm_bd : Z2Bd andComm L M
  andAbsorbL_bd : Z2Bd andAbsorbL L M
  andPullR_bd : Z2Bd andPullR L M
  andXor_bd : Z2Bd andXor L M
  negOfIff_bd : Z2Bd negOfIff L M
  negXorNeg_bd : Z2Bd negXorNeg L M
  negAndL_bd : Z2Bd negAndL L M
  impAndL_bd : Z2Bd impAndL L M
  impAndR_bd : Z2Bd impAndR L M
  impNegNeg_bd : Z2Bd impNegNeg L M
  twinAx_bd : Z2Bd twinAx L M
  extSame_bd : Z2Bd extSame L M
  extDiffL_bd : Z2Bd extDiffL L M
  extDiffR_bd : Z2Bd extDiffR L M
  idImp_bd : Z2Bd idImp L M
  impTrans_bd : Z2Bd impTrans L M
  xorComm_bd : Z2Bd xorComm L M
  andCongrR_bd : Z2Bd andCongrR L M
  L_pos : 1 ≤ L
  M_pos : 1 ≤ M

/-- Internal `ExtPC`-to-`EF` bridge helper `z2Schemas_exists`. -/
theorem z2Schemas_exists : ∃ _ : Z2Schemas, True := by
  obtain ⟨sTop, l1, m1, h1⟩ := z2_ts 0 fregeTop rfl
  obtain ⟨sBot, l2, m2, h2⟩ := z2_ts 0 (fregeTop.neg.imp .falsum) rfl
  obtain ⟨sRefl, l3, m3, h3⟩ := z2_ts 1 (fregeIff (fv 0) (fv 0)) rfl
  obtain ⟨sSymm, l4, m4, h4⟩ := z2_ts 2 ((fregeIff (fv 0) (fv 1)).imp (fregeIff (fv 1) (fv 0))) rfl
  obtain ⟨sTrans, l5, m5, h5⟩ := z2_ts 3
    ((fregeIff (fv 0) (fv 1)).imp ((fregeIff (fv 1) (fv 2)).imp (fregeIff (fv 0) (fv 2)))) rfl
  obtain ⟨sConsNil, l6, m6, h6⟩ := z2_ts 1 (fregeIff (fv 0) (z2_xor (fv 0) .falsum)) rfl
  obtain ⟨sConsStep, l7, m7, h7⟩ := z2_ts 4 ((fregeIff (fv 0) (z2_xor (fv 1) (fv 2))).imp
    (fregeIff (z2_xor (fv 0) (fv 3)) (z2_xor (fv 1) (z2_xor (fv 3) (fv 2))))) rfl
  obtain ⟨sSymNilL, l8, m8, h8⟩ := z2_ts 1 (fregeIff (z2_xor .falsum (fv 0)) (fv 0)) rfl
  obtain ⟨sSymNilR, l9, m9, h9⟩ := z2_ts 1 (fregeIff (z2_xor (fv 0) .falsum) (fv 0)) rfl
  obtain ⟨sXorCancel2, l10, m10, h10⟩ := z2_ts 5 ((fregeIff (fv 0) (z2_xor (fv 2) (fv 3))).imp
    ((fregeIff (fv 1) (z2_xor (fv 2) (fv 4))).imp (fregeIff (z2_xor (fv 0) (fv 1)) (z2_xor (fv 3) (fv 4))))) rfl
  obtain ⟨sXorAssocL, l11, m11, h11⟩ := z2_ts 4 ((fregeIff (fv 0) (z2_xor (fv 2) (fv 3))).imp
    (fregeIff (z2_xor (fv 0) (fv 1)) (z2_xor (fv 2) (z2_xor (fv 3) (fv 1))))) rfl
  obtain ⟨sXorPullR, l12, m12, h12⟩ := z2_ts 4 ((fregeIff (fv 1) (z2_xor (fv 2) (fv 3))).imp
    (fregeIff (z2_xor (fv 0) (fv 1)) (z2_xor (fv 2) (z2_xor (fv 0) (fv 3))))) rfl
  obtain ⟨sXorCongrR, l13, m13, h13⟩ := z2_ts 3
    ((fregeIff (fv 1) (fv 2)).imp (fregeIff (z2_xor (fv 0) (fv 1)) (z2_xor (fv 0) (fv 2)))) rfl
  obtain ⟨sXorCongrLR, l14, m14, h14⟩ := z2_ts 4 ((fregeIff (fv 0) (fv 2)).imp
    ((fregeIff (fv 1) (fv 3)).imp (fregeIff (z2_xor (fv 0) (fv 1)) (z2_xor (fv 2) (fv 3))))) rfl
  obtain ⟨sAndBot, l15, m15, h15⟩ := z2_ts 1 (fregeIff (fregeAnd (fv 0) .falsum) .falsum) rfl
  obtain ⟨sAndTop, l16, m16, h16⟩ := z2_ts 1 (fregeIff (fregeAnd (fv 0) fregeTop) (fv 0)) rfl
  obtain ⟨sAndSelf, l17, m17, h17⟩ := z2_ts 1 (fregeIff (fregeAnd (fv 0) (fv 0)) (fv 0)) rfl
  obtain ⟨sAndComm, l18, m18, h18⟩ := z2_ts 2 (fregeIff (fregeAnd (fv 0) (fv 1)) (fregeAnd (fv 1) (fv 0))) rfl
  obtain ⟨sAndAbsorbL, l19, m19, h19⟩ :=
    z2_ts 2 (fregeIff (fregeAnd (fv 0) (fregeAnd (fv 0) (fv 1))) (fregeAnd (fv 0) (fv 1))) rfl
  obtain ⟨sAndPullR, l20, m20, h20⟩ := z2_ts 4 ((fregeIff (fregeAnd (fv 0) (fv 2)) (fv 3)).imp
    (fregeIff (fregeAnd (fv 0) (fregeAnd (fv 1) (fv 2))) (fregeAnd (fv 1) (fv 3)))) rfl
  obtain ⟨sAndXor, l21, m21, h21⟩ := z2_ts 4 ((fregeIff (fv 1) (z2_xor (fv 2) (fv 3))).imp
    (fregeIff (fregeAnd (fv 0) (fv 1)) (z2_xor (fregeAnd (fv 0) (fv 2)) (fregeAnd (fv 0) (fv 3))))) rfl
  obtain ⟨sNegOfIff, l22, m22, h22⟩ := z2_ts 2 ((fv 0).neg.imp ((fregeIff (fv 0) (fv 1)).imp (fv 1).neg)) rfl
  obtain ⟨sNegXorNeg, l23, m23, h23⟩ := z2_ts 3
    ((fv 0).neg.imp ((fv 1).neg.imp ((fregeIff (z2_xor (fv 0) (fv 1)) (fv 2)).imp (fv 2).neg))) rfl
  obtain ⟨sNegAndL, l24, m24, h24⟩ := z2_ts 2 ((fv 1).neg.imp (fregeAnd (fv 0) (fv 1)).neg) rfl
  obtain ⟨sImpAndL, l25, m25, h25⟩ := z2_ts 3 (((fv 0).imp (fregeAnd (fv 1) (fv 2))).imp ((fv 0).imp (fv 1))) rfl
  obtain ⟨sImpAndR, l26, m26, h26⟩ := z2_ts 3 (((fv 0).imp (fregeAnd (fv 1) (fv 2))).imp ((fv 0).imp (fv 2))) rfl
  obtain ⟨sImpNegNeg, l27, m27, h27⟩ := z2_ts 2 (((fv 0).imp (fv 1)).imp ((fv 0).imp (fv 1).neg.neg)) rfl
  obtain ⟨sTwin, l28, m28, h28⟩ := z2_ts 1 (z2_xor (z2_xor fregeTop (fv 0).neg) (fv 0)).neg rfl
  obtain ⟨sExtSame, l29, m29, h29⟩ := z2_ts 2 (((fv 0).imp (fregeAnd (fv 1) (fv 1))).imp
    (((fregeAnd (fv 1) (fv 1)).imp (fv 0)).imp (z2_xor (fv 1) (fv 0)).neg)) rfl
  obtain ⟨sExtDiffL, l30, m30, h30⟩ := z2_ts 3 (((fv 0).imp (fregeAnd (fv 1) (fv 2))).imp
    (((fregeAnd (fv 1) (fv 2)).imp (fv 0)).imp (z2_xor (fv 0) (fregeAnd (fv 1) (fv 2))).neg)) rfl
  obtain ⟨sExtDiffR, l31, m31, h31⟩ := z2_ts 3 (((fv 0).imp (fregeAnd (fv 1) (fv 2))).imp
    (((fregeAnd (fv 1) (fv 2)).imp (fv 0)).imp (z2_xor (fv 0) (fregeAnd (fv 2) (fv 1))).neg)) rfl
  obtain ⟨sIdImp, l32, m32, h32⟩ := z2_ts 1 ((fv 0).imp (fv 0)) rfl
  obtain ⟨sImpTrans, l33, m33, h33⟩ := z2_ts 3
    (((fv 0).imp (fv 1)).imp (((fv 1).imp (fv 2)).imp ((fv 0).imp (fv 2)))) rfl
  obtain ⟨sXorComm, l34, m34, h34⟩ := z2_ts 2 (fregeIff (z2_xor (fv 0) (fv 1)) (z2_xor (fv 1) (fv 0))) rfl
  obtain ⟨sAndCongrR, l35, m35, h35⟩ := z2_ts 3
    ((fregeIff (fv 1) (fv 2)).imp (fregeIff (fregeAnd (fv 0) (fv 1)) (fregeAnd (fv 0) (fv 2)))) rfl
  let L := l1 + l2 + l3 + l4 + l5 + l6 + l7 + l8 + l9 + l10 + l11 + l12 + l13 + l14 + l15 + l16 + l17 + l18 +
    l19 + l20 + l21 + l22 + l23 + l24 + l25 + l26 + l27 + l28 + l29 + l30 + l31 + l32 + l33 + l34 + l35 + 1
  let M := m1 + m2 + m3 + m4 + m5 + m6 + m7 + m8 + m9 + m10 + m11 + m12 + m13 + m14 + m15 + m16 + m17 + m18 +
    m19 + m20 + m21 + m22 + m23 + m24 + m25 + m26 + m27 + m28 + m29 + m30 + m31 + m32 + m33 + m34 + m35 + 1
  let mkB : ∀ {k : Nat} {φ : FregeFormula k} {s : ClosedFregeSchema k φ} {l m : Nat},
      Z2Bd s l m → l ≤ L → m ≤ M → Z2Bd s L M :=
    fun h hl hm => ⟨le_trans h.1 hl, fun χ hc => le_trans (h.2 χ hc) hm⟩
  exact ⟨{
    L := L, M := M, top := sTop, botOfNotTop := sBot, idImp := sIdImp, impTrans := sImpTrans
    iffRefl := sRefl, iffSymm := sSymm, iffTrans := sTrans, consNil := sConsNil, consStep := sConsStep
    symNilL := sSymNilL, symNilR := sSymNilR, xorCancel2 := sXorCancel2, xorAssocL := sXorAssocL
    xorPullR := sXorPullR, xorCongrR := sXorCongrR, xorCongrLR := sXorCongrLR, andBot := sAndBot
    andTop := sAndTop, andSelf := sAndSelf, andComm := sAndComm, andAbsorbL := sAndAbsorbL, andPullR := sAndPullR
    andCongrR := sAndCongrR, andXor := sAndXor, negOfIff := sNegOfIff, negXorNeg := sNegXorNeg
    negAndL := sNegAndL, impAndL := sImpAndL, impAndR := sImpAndR, impNegNeg := sImpNegNeg, twinAx := sTwin
    extSame := sExtSame, extDiffL := sExtDiffL, extDiffR := sExtDiffR, xorComm := sXorComm
    top_bd := mkB h1 (by omega) (by omega), botOfNotTop_bd := mkB h2 (by omega) (by omega)
    iffRefl_bd := mkB h3 (by omega) (by omega), iffSymm_bd := mkB h4 (by omega) (by omega)
    iffTrans_bd := mkB h5 (by omega) (by omega), consNil_bd := mkB h6 (by omega) (by omega)
    consStep_bd := mkB h7 (by omega) (by omega), symNilL_bd := mkB h8 (by omega) (by omega)
    symNilR_bd := mkB h9 (by omega) (by omega), xorCancel2_bd := mkB h10 (by omega) (by omega)
    xorAssocL_bd := mkB h11 (by omega) (by omega), xorPullR_bd := mkB h12 (by omega) (by omega)
    xorCongrR_bd := mkB h13 (by omega) (by omega), xorCongrLR_bd := mkB h14 (by omega) (by omega)
    andBot_bd := mkB h15 (by omega) (by omega), andTop_bd := mkB h16 (by omega) (by omega)
    andSelf_bd := mkB h17 (by omega) (by omega), andComm_bd := mkB h18 (by omega) (by omega)
    andAbsorbL_bd := mkB h19 (by omega) (by omega), andPullR_bd := mkB h20 (by omega) (by omega)
    andXor_bd := mkB h21 (by omega) (by omega), negOfIff_bd := mkB h22 (by omega) (by omega)
    negXorNeg_bd := mkB h23 (by omega) (by omega), negAndL_bd := mkB h24 (by omega) (by omega)
    impAndL_bd := mkB h25 (by omega) (by omega), impAndR_bd := mkB h26 (by omega) (by omega)
    impNegNeg_bd := mkB h27 (by omega) (by omega), twinAx_bd := mkB h28 (by omega) (by omega)
    extSame_bd := mkB h29 (by omega) (by omega), extDiffL_bd := mkB h30 (by omega) (by omega)
    extDiffR_bd := mkB h31 (by omega) (by omega), idImp_bd := mkB h32 (by omega) (by omega)
    impTrans_bd := mkB h33 (by omega) (by omega), xorComm_bd := mkB h34 (by omega) (by omega)
    andCongrR_bd := mkB h35 (by omega) (by omega), L_pos := by omega, M_pos := by omega }, trivial⟩




/-- Internal `ExtPC`-to-`EF` bridge helper `Z2StepOut`. -/
structure Z2StepOut {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs)
    (bound B : Nat) (goal : FregeFormula (N + m)) where
  out : EFBuilder hyps extDefs
  lt : b.lines.length < out.lines.length
  up : out.lines.length ≤ b.lines.length + bound
  maxF : z2_efMaxForm out B
  mono : ∀ i χ, b.HasLine i χ → out.HasLine i χ
  last : out.HasLine (out.lines.length - 1) goal

private def z2StepWeaken {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} {b : EFBuilder hyps extDefs}
    {k1 k2 B : Nat} {g : FregeFormula (N + m)}
    (s : Z2StepOut b k1 B g) (hk : k1 ≤ k2) : Z2StepOut b k2 B g where
  out := s.out
  lt := s.lt
  up := by have := s.up; omega
  maxF := s.maxF
  mono := s.mono
  last := s.last

/-- Internal `ExtPC`-to-`EF` bridge helper `z2StepCast`. -/
def z2StepCast {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} {b : EFBuilder hyps extDefs}
    {k1 k2 B : Nat} {g1 g2 : FregeFormula (N + m)}
    (s : Z2StepOut b k1 B g1) (hk : k1 ≤ k2) (hg : g1 = g2) : Z2StepOut b k2 B g2 where
  out := s.out
  lt := s.lt
  up := by have := s.up; omega
  maxF := s.maxF
  mono := s.mono
  last := hg ▸ s.last

private def z2StepSeq {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} {b : EFBuilder hyps extDefs}
    {k1 k2 B : Nat} {g1 g2 : FregeFormula (N + m)}
    (s1 : Z2StepOut b k1 B g1)
    (s2 : (b1 : EFBuilder hyps extDefs) → z2_efMaxForm b1 B →
      (∀ i χ, b.HasLine i χ → b1.HasLine i χ) →
      (i1 : Nat) → b1.HasLine i1 g1 → Z2StepOut b1 k2 B g2) :
    Z2StepOut b (k1 + k2) B g2 :=
  let r2 := s2 s1.out s1.maxF s1.mono (s1.out.lines.length - 1) s1.last
  { out := r2.out
    lt := Nat.lt_trans s1.lt r2.lt
    up := by have := s1.up; have := r2.up; omega
    maxF := r2.maxF
    mono := fun i χ hi => r2.mono i χ (s1.mono i χ hi)
    last := r2.last }

/-- Internal `ExtPC`-to-`EF` bridge helper `z2StepPushRaw`. -/
def z2StepPushRaw {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs)
    {B : Nat} (hb : z2_efMaxForm b B) (s : EFStep N m)
    (hs : s.isValid hyps extDefs b.lines = true)
    {goal : FregeFormula (N + m)} (hf : s.formula extDefs b.lines = goal)
    (hfs : goal.formSize ≤ B) : Z2StepOut b 1 B goal where
  out := b.push s hs
  lt := by rw [b.push_lines_length]; exact Nat.lt_succ_self _
  up := by rw [b.push_lines_length]
  maxF := fun φ hφ => by
    have heq : (b.push s hs).lines = b.lines ++ [goal] := by
      dsimp only [EFBuilder.push]; rw [hf]
    rw [heq] at hφ
    rcases List.mem_append.mp hφ with h1 | h2
    · exact hb φ h1
    · rw [List.mem_singleton.mp h2]; exact hfs
  mono := fun _ _ hi => b.hasLine_push_old s hs hi
  last := by
    have hl := b.hasLine_push_last s hs
    rwa [hf] at hl

/-- Internal `ExtPC`-to-`EF` bridge helper `z2StepSch`. -/
def z2StepSch {k N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} {φ : FregeFormula k}
    (b : EFBuilder hyps extDefs) (sch : ClosedFregeSchema k φ)
    (σ : Fin k → FregeFormula (N + m)) {L M B Bσ Bline : Nat}
    (hL : sch.steps.length ≤ L)
    (hM : ∀ χ ∈ efRun ([] : List (FregeFormula (k + 0))) [] sch.steps, χ.formSize ≤ M)
    (hσ : ∀ i, (σ i).formSize ≤ Bσ) (hb : z2_efMaxForm b B)
    (hB : B ≤ Bline) (hMσ : M * (1 + Bσ) ≤ Bline) :
    Z2StepOut b L Bline (substFormula σ φ) :=
  have hr := z2_efEmitSch_raw b sch σ
  have hs := z2_efEmitSch_spec b sch σ hL hM hσ hb hB hMσ
  have hpos : 0 < sch.steps.length := List.length_pos_iff.mpr sch.nonempty
  { out := (z2_efEmitSch b sch σ).1
    lt := by have hlen := hr.1; omega
    up := hs.1
    maxF := hs.2.2.2
    mono := hs.2.2.1
    last := by
      have hidx : (z2_efEmitSch b sch σ).1.lines.length - 1 = (z2_efEmitSch b sch σ).2 := by
        have hlen := hr.1
        dsimp only [z2_efEmitSch] at hlen ⊢
        rw [hlen]
      rw [hidx]; exact hs.2.1 }

/-- Internal `ExtPC`-to-`EF` bridge helper `z2StepMP1`. -/
def z2StepMP1 {k N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} {α β : FregeFormula k}
    (b : EFBuilder hyps extDefs) (sch : ClosedFregeSchema k (α.imp β))
    (σ : Fin k → FregeFormula (N + m)) (i : Nat) (hi : b.HasLine i (substFormula σ α))
    {L M B Bσ Bline : Nat} (hL : sch.steps.length ≤ L)
    (hM : ∀ χ ∈ efRun ([] : List (FregeFormula (k + 0))) [] sch.steps, χ.formSize ≤ M)
    (hσ : ∀ v, (σ v).formSize ≤ Bσ) (hb : z2_efMaxForm b B)
    (hB : B ≤ Bline) (hMσ : M * (1 + Bσ) ≤ Bline) :
    Z2StepOut b (L + 1) Bline (substFormula σ β) :=
  have hr := z2_efEmitMP1_raw b sch σ i hi
  have hs := hr.2.2.2 hL hM hσ hb hB hMσ
  { out := (z2_efEmitMP1 b sch σ i hi).1
    lt := by have hlen := hr.1; omega
    up := hs.1
    maxF := hs.2
    mono := hr.2.2.1
    last := by
      have hidx : (z2_efEmitMP1 b sch σ i hi).1.lines.length - 1 =
          (z2_efEmitMP1 b sch σ i hi).2 := by
        have hlen := hr.1
        have h0 := (z2_efEmitSch_raw b sch σ).1
        dsimp only [z2_efEmitMP1, z2_pushMP] at hlen ⊢
        rw [hlen, h0]; omega
      rw [hidx]; exact hr.2.1 }

/-- Internal `ExtPC`-to-`EF` bridge helper `z2StepMP2`. -/
def z2StepMP2 {k N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} {α β γ : FregeFormula k}
    (b : EFBuilder hyps extDefs) (sch : ClosedFregeSchema k (α.imp (β.imp γ)))
    (σ : Fin k → FregeFormula (N + m)) (i₁ i₂ : Nat)
    (hi₁ : b.HasLine i₁ (substFormula σ α)) (hi₂ : b.HasLine i₂ (substFormula σ β))
    {L M B Bσ Bline : Nat} (hL : sch.steps.length ≤ L)
    (hM : ∀ χ ∈ efRun ([] : List (FregeFormula (k + 0))) [] sch.steps, χ.formSize ≤ M)
    (hσ : ∀ v, (σ v).formSize ≤ Bσ) (hb : z2_efMaxForm b B)
    (hB : B ≤ Bline) (hMσ : M * (1 + Bσ) ≤ Bline) :
    Z2StepOut b (L + 2) Bline (substFormula σ γ) :=
  have hr := z2_efEmitMP2_raw b sch σ i₁ i₂ hi₁ hi₂
  have hs := hr.2.2.2 hL hM hσ hb hB hMσ
  { out := (z2_efEmitMP2 b sch σ i₁ i₂ hi₁ hi₂).1
    lt := by have hlen := hr.1; omega
    up := hs.1
    maxF := hs.2
    mono := hr.2.2.1
    last := by
      have hidx : (z2_efEmitMP2 b sch σ i₁ i₂ hi₁ hi₂).1.lines.length - 1 =
          (z2_efEmitMP2 b sch σ i₁ i₂ hi₁ hi₂).2 := by
        have hlen := hr.1
        have h0 := (z2_efEmitMP1_raw b sch σ i₁ hi₁).1
        dsimp only [z2_efEmitMP2, z2_pushMP] at hlen ⊢
        rw [hlen, h0]; omega
      rw [hidx]; exact hr.2.1 }

/-- Internal `ExtPC`-to-`EF` bridge helper `z2StepMP3`. -/
def z2StepMP3 {k N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} {α β γ δ : FregeFormula k}
    (b : EFBuilder hyps extDefs) (sch : ClosedFregeSchema k (α.imp (β.imp (γ.imp δ))))
    (σ : Fin k → FregeFormula (N + m)) (i₁ i₂ i₃ : Nat)
    (hi₁ : b.HasLine i₁ (substFormula σ α)) (hi₂ : b.HasLine i₂ (substFormula σ β))
    (hi₃ : b.HasLine i₃ (substFormula σ γ))
    {L M B Bσ Bline : Nat} (hL : sch.steps.length ≤ L)
    (hM : ∀ χ ∈ efRun ([] : List (FregeFormula (k + 0))) [] sch.steps, χ.formSize ≤ M)
    (hσ : ∀ v, (σ v).formSize ≤ Bσ) (hb : z2_efMaxForm b B)
    (hB : B ≤ Bline) (hMσ : M * (1 + Bσ) ≤ Bline) :
    Z2StepOut b (L + 3) Bline (substFormula σ δ) :=
  have hr := z2_efEmitMP3_raw b sch σ i₁ i₂ i₃ hi₁ hi₂ hi₃
  have hs := hr.2.2.2 hL hM hσ hb hB hMσ
  { out := (z2_efEmitMP3 b sch σ i₁ i₂ i₃ hi₁ hi₂ hi₃).1
    lt := by have hlen := hr.1; omega
    up := hs.1
    maxF := hs.2
    mono := hr.2.2.1
    last := by
      have hidx : (z2_efEmitMP3 b sch σ i₁ i₂ i₃ hi₁ hi₂ hi₃).1.lines.length - 1 =
          (z2_efEmitMP3 b sch σ i₁ i₂ i₃ hi₁ hi₂ hi₃).2 := by
        have hlen := hr.1
        have h0 := (z2_efEmitMP2_raw b sch σ i₁ i₂ hi₁ hi₂).1
        dsimp only [z2_efEmitMP3, z2_pushMP] at hlen ⊢
        rw [hlen, h0]; omega
      rw [hidx]; exact hr.2.1 }

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_sigma1`. -/
def z2_sigma1 {M : Nat} (a : FregeFormula M) : Fin 1 → FregeFormula M
  | ⟨0, _⟩ => a

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_sigma2`. -/
def z2_sigma2 {M : Nat} (a b : FregeFormula M) : Fin 2 → FregeFormula M
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_sigma3`. -/
def z2_sigma3 {M : Nat} (a b c : FregeFormula M) : Fin 3 → FregeFormula M
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_sigma4`. -/
def z2_sigma4 {M : Nat} (a b c d : FregeFormula M) : Fin 4 → FregeFormula M
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_sigma5`. -/
def z2_sigma5 {M : Nat} (a b c d e : FregeFormula M) : Fin 5 → FregeFormula M
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => e

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_sigma1_bd`. -/
theorem z2_sigma1_bd {M : Nat} {a : FregeFormula M} {B : Nat} (ha : a.formSize ≤ B) :
    ∀ i, (z2_sigma1 a i).formSize ≤ B
  | ⟨0, _⟩ => ha

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_sigma2_bd`. -/
theorem z2_sigma2_bd {M : Nat} {a b : FregeFormula M} {B : Nat}
    (ha : a.formSize ≤ B) (hb : b.formSize ≤ B) : ∀ i, (z2_sigma2 a b i).formSize ≤ B
  | ⟨0, _⟩ => ha
  | ⟨1, _⟩ => hb

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_sigma3_bd`. -/
theorem z2_sigma3_bd {M : Nat} {a b c : FregeFormula M} {B : Nat}
    (ha : a.formSize ≤ B) (hb : b.formSize ≤ B) (hc : c.formSize ≤ B) :
    ∀ i, (z2_sigma3 a b c i).formSize ≤ B
  | ⟨0, _⟩ => ha
  | ⟨1, _⟩ => hb
  | ⟨2, _⟩ => hc

private theorem z2_sigma4_bd {M : Nat} {a b c d : FregeFormula M} {B : Nat}
    (ha : a.formSize ≤ B) (hb : b.formSize ≤ B) (hc : c.formSize ≤ B) (hd : d.formSize ≤ B) :
    ∀ i, (z2_sigma4 a b c d i).formSize ≤ B
  | ⟨0, _⟩ => ha
  | ⟨1, _⟩ => hb
  | ⟨2, _⟩ => hc
  | ⟨3, _⟩ => hd

private theorem z2_sigma5_bd {M : Nat} {a b c d e : FregeFormula M} {B : Nat}
    (ha : a.formSize ≤ B) (hb : b.formSize ≤ B) (hc : c.formSize ≤ B)
    (hd : d.formSize ≤ B) (he : e.formSize ≤ B) :
    ∀ i, (z2_sigma5 a b c d e i).formSize ≤ B
  | ⟨0, _⟩ => ha
  | ⟨1, _⟩ => hb
  | ⟨2, _⟩ => hc
  | ⟨3, _⟩ => hd
  | ⟨4, _⟩ => he

private theorem z2_formSize_pos {N : Nat} (φ : FregeFormula N) : 1 ≤ φ.formSize := by
  cases φ <;> simp [FregeFormula.formSize]; try omega

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_fregeAnd_formSize`. -/
theorem z2_fregeAnd_formSize {N : Nat} (A B : FregeFormula N) :
    (fregeAnd A B).formSize = A.formSize + B.formSize + 5 := by
  simp [fregeAnd, FregeFormula.neg, FregeFormula.formSize]; omega

private theorem z2_fregeIff_formSize {N : Nat} (A B : FregeFormula N) :
    (fregeIff A B).formSize = 2 * A.formSize + 2 * B.formSize + 7 := by
  simp [fregeIff, fregeAnd, FregeFormula.neg, FregeFormula.formSize]; omega

private theorem z2_xtreeAlt_cap_le {N : Nat} (Bσ K : Nat) (fs : List (FregeFormula N))
    (hK : fs.length ≤ K) (hmem : ∀ f ∈ fs, f.formSize ≤ Bσ) :
    (z2_xtreeAlt fs).formSize ≤ (Bσ + 5) * (K ^ 3 + 1) :=
  le_trans (z2_xtreeAlt_formSize_le K fs Bσ hK hmem)
    (Nat.mul_le_mul_left _ (by have h := Nat.pow_le_pow_left hK 3; omega))

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_emitXTreeAltCombine`. -/
def z2_emitXTreeAltCombine (S : Z2Schemas) {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (Bσ K Bline : Nat)
    (b1 : EFBuilder hyps extDefs) (hb1 : z2_efMaxForm b1 Bline) (x v2 v3 xr1 : FregeFormula (N + m))
    (hx : x.formSize ≤ Bσ) (hv2 : v2.formSize ≤ (Bσ + 5) * (K ^ 3 + 1))
    (hv3 : v3.formSize ≤ (Bσ + 5) * (K ^ 3 + 1)) (hxr1 : xr1.formSize ≤ (Bσ + 5) * (K ^ 3 + 1))
    (iRec : Nat) (hiRec : b1.HasLine iRec (fregeIff (z2_xor x v3) xr1)) (hKpos : 1 ≤ K ^ 3 + 1)
    (hMσ : S.M * (1 + (10 * ((Bσ + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline) :
    Z2StepOut b1 (8 * (S.L + 3)) Bline (fregeIff (z2_xor x (z2_xor v2 v3)) (z2_xor xr1 v2)) :=
  let Bt := (Bσ + 5) * (K ^ 3 + 1); have hBt_pos : Bσ ≤ Bt := by dsimp only [Bt]; nlinarith
  have hx_c : x.formSize ≤ 10 * Bt + 20 := by omega
  have hv2_c : v2.formSize ≤ 10 * Bt + 20 := by omega
  have hv3_c : v3.formSize ≤ 10 * Bt + 20 := by omega
  have hxr1_c : xr1.formSize ≤ 10 * Bt + 20 := by omega
  have hv1_c : (z2_xor v2 v3).formSize ≤ 10 * Bt + 20 := by rw [z2_xor_formSize]; omega
  have hxv3_c : (z2_xor x v3).formSize ≤ 10 * Bt + 20 := by rw [z2_xor_formSize]; omega
  have hx123_c : (z2_xor x (z2_xor v2 v3)).formSize ≤ 10 * Bt + 20 := by rw [z2_xor_formSize, z2_xor_formSize]; omega
  have hv2xv3_c : (z2_xor v2 (z2_xor x v3)).formSize ≤ 10 * Bt + 20 := by rw [z2_xor_formSize, z2_xor_formSize]; omega
  have hv2xr_c : (z2_xor v2 xr1).formSize ≤ 10 * Bt + 20 := by rw [z2_xor_formSize]; omega
  have hxrv2_c : (z2_xor xr1 v2).formSize ≤ 10 * Bt + 20 := by rw [z2_xor_formSize]; omega
  let s1 := z2StepSch b1 S.iffRefl (z2_sigma1 (z2_xor v2 v3)) S.iffRefl_bd.1 S.iffRefl_bd.2
    (z2_sigma1_bd hv1_c) hb1 le_rfl hMσ
  let s2 := z2StepMP1 s1.out S.xorPullR (z2_sigma4 x (z2_xor v2 v3) v2 v3) (s1.out.lines.length - 1) s1.last
    S.xorPullR_bd.1 S.xorPullR_bd.2 (z2_sigma4_bd hx_c hv1_c hv2_c hv3_c) s1.maxF le_rfl hMσ
  let s3 := z2StepMP1 s2.out S.xorCongrR (z2_sigma3 v2 (z2_xor x v3) xr1) iRec (s2.mono iRec _ (s1.mono iRec _ hiRec))
    S.xorCongrR_bd.1 S.xorCongrR_bd.2 (z2_sigma3_bd hv2_c hxv3_c hxr1_c) s2.maxF le_rfl hMσ
  let s4 := z2StepMP2 s3.out S.iffTrans (z2_sigma3 (z2_xor x (z2_xor v2 v3)) (z2_xor v2 (z2_xor x v3)) (z2_xor v2 xr1))
    (s2.out.lines.length - 1) (s3.out.lines.length - 1) (s3.mono (s2.out.lines.length - 1) _ s2.last) s3.last
    S.iffTrans_bd.1 S.iffTrans_bd.2 (z2_sigma3_bd hx123_c hv2xv3_c hv2xr_c) s3.maxF le_rfl hMσ
  let s5 := z2StepSch s4.out S.xorComm (z2_sigma2 v2 xr1) S.xorComm_bd.1 S.xorComm_bd.2
    (z2_sigma2_bd hv2_c hxr1_c) s4.maxF le_rfl hMσ
  let s6 := z2StepMP2 s5.out S.iffTrans (z2_sigma3 (z2_xor x (z2_xor v2 v3)) (z2_xor v2 xr1) (z2_xor xr1 v2))
    (s4.out.lines.length - 1) (s5.out.lines.length - 1) (s5.mono (s4.out.lines.length - 1) _ s4.last) s5.last
    S.iffTrans_bd.1 S.iffTrans_bd.2 (z2_sigma3_bd hx123_c hv2xr_c hxrv2_c) s5.maxF le_rfl hMσ
  { out := s6.out, lt := Nat.lt_trans s1.lt (Nat.lt_trans s2.lt (Nat.lt_trans s3.lt
      (Nat.lt_trans s4.lt (Nat.lt_trans s5.lt s6.lt)))),
    up := by have h1 := s1.up; have h2 := s2.up; have h3 := s3.up
             have h4 := s4.up; have h5 := s5.up; have h6 := s6.up; omega,
    maxF := s6.maxF,
    mono := fun i χ hi => s6.mono i χ (s5.mono i χ (s4.mono i χ (s3.mono i χ (s2.mono i χ (s1.mono i χ hi))))),
    last := s6.last }

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_emitXTreeAltConsAux`. -/
def z2_emitXTreeAltConsAux (S : Z2Schemas) {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (Bσ K Bline : Nat) :
    ∀ (fuel : Nat) (fs : List (FregeFormula (N + m))) (x : FregeFormula (N + m))
      (b : EFBuilder hyps extDefs),
      fs.length ≤ fuel → z2_efMaxForm b Bline → x.formSize ≤ Bσ →
      (∀ f ∈ fs, f.formSize ≤ Bσ) → fs.length + 1 ≤ K →
      S.M * (1 + (10 * ((Bσ + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline →
      Z2StepOut b ((fs.length + 1) * (8 * (S.L + 3))) Bline
        (fregeIff (z2_xor x (z2_xtreeAlt fs)) (z2_xtreeAlt (x :: fs)))
  | 0, _ :: _, _, _, hfuel, _, _, _, _, _ => absurd hfuel (by simp)
  | _, [], x, b, _, hb, hx, _, _, hMσ =>
      have hBt : Bσ ≤ (Bσ + 5) * (K ^ 3 + 1) := by nlinarith [Nat.le_add_left 1 (K ^ 3)]
      z2StepCast
        (z2StepSch b S.symNilR (z2_sigma1 x) S.symNilR_bd.1 S.symNilR_bd.2
          (z2_sigma1_bd (by omega)) hb le_rfl hMσ)
        (by simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; have := S.L_pos; omega)
        (by simp only [substFormula, fregeIff, fregeAnd, FregeFormula.neg, z2_sigma1, z2_xor]
            rw [z2_xtreeAlt, z2_xtreeAlt])
  | _ + 1, [y], x, b, _, hb, hx, hfs, _, hMσ =>
      have hy0 : y.formSize ≤ Bσ := hfs y List.mem_cons_self
      have hBt : Bσ ≤ (Bσ + 5) * (K ^ 3 + 1) := by nlinarith [Nat.le_add_left 1 (K ^ 3)]
      have hcap : (z2_xor x y).formSize ≤ 10 * ((Bσ + 5) * (K ^ 3 + 1)) + 20 := by
        rw [z2_xor_formSize]; omega
      z2StepCast
        (z2StepSch b S.iffRefl (z2_sigma1 (z2_xor x y)) S.iffRefl_bd.1 S.iffRefl_bd.2
          (z2_sigma1_bd hcap) hb le_rfl hMσ)
        (by simp only [List.length_cons, List.length_nil, Nat.reduceAdd]; have := S.L_pos; omega)
        (by have hxy : z2_xtreeAlt [x, y] = z2_xor x y := by rw [z2_xtreeAlt]; simp [z2_evensOdds, z2_xtreeAlt]
            have hy1 : z2_xtreeAlt [y] = y := by rw [z2_xtreeAlt]
            simp only [substFormula, fregeIff, fregeAnd, FregeFormula.neg, z2_sigma1, z2_xor, hy1, hxy])
  | fuel + 1, y :: z :: zs, x, b, hfuel, hb, hx, hfs, hK, hMσ =>
      let r := z2_evensOdds (z :: zs); let v2 := z2_xtreeAlt (y :: r.2); let v3 := z2_xtreeAlt r.1
      have hlen_r := z2_evensOdds_length (z :: zs); have hmem_r := z2_evensOdds_mem (z :: zs)
      have hlen1 : r.1.length ≤ fuel ∧ r.1.length ≤ K ∧ (y :: r.2).length ≤ K ∧
          (x :: r.1).length ≤ K ∧ r.1.length + 1 ≤ K := by
        dsimp only [r] at hlen_r ⊢; simp only [List.length_cons] at hfuel hK hlen_r ⊢; omega
      have hr1_mem : ∀ f ∈ r.1, f.formSize ≤ Bσ := fun f hf => hfs f (List.mem_cons_of_mem _ (hmem_r.1 f hf))
      have hyr2_mem : ∀ f ∈ y :: r.2, f.formSize ≤ Bσ := fun f hf =>
        (List.mem_cons.mp hf).elim (fun h => h ▸ hfs y List.mem_cons_self)
          fun h => hfs f (List.mem_cons_of_mem _ (hmem_r.2 f h))
      have hxr_mem : ∀ f ∈ x :: r.1, f.formSize ≤ Bσ := fun f hf =>
        (List.mem_cons.mp hf).elim (fun h => h ▸ hx) (hr1_mem f)
      let sRec := z2_emitXTreeAltConsAux S Bσ K Bline fuel r.1 x b hlen1.1 hb hx hr1_mem hlen1.2.2.2.2 hMσ
      let sComb := z2_emitXTreeAltCombine S Bσ K Bline sRec.out sRec.maxF x v2 v3 (z2_xtreeAlt (x :: r.1)) hx
        (z2_xtreeAlt_cap_le Bσ K _ hlen1.2.2.1 hyr2_mem) (z2_xtreeAlt_cap_le Bσ K _ hlen1.2.1 hr1_mem)
        (z2_xtreeAlt_cap_le Bσ K _ hlen1.2.2.2.1 hxr_mem) (sRec.out.lines.length - 1) sRec.last
        (Nat.le_add_left 1 (K ^ 3)) hMσ
      { out := sComb.out, lt := Nat.lt_trans sRec.lt sComb.lt,
        up := by
          have := sRec.up; have := sComb.up
          have hls : (r.1.length + 1) * (8 * (S.L + 3)) + 8 * (S.L + 3) ≤
              ((y :: z :: zs).length + 1) * (8 * (S.L + 3)) := by
            have : r.1.length + 1 ≤ (y :: z :: zs).length := by
              dsimp only [r] at hlen_r ⊢; simp only [List.length_cons] at hlen_r ⊢; omega
            nlinarith [S.L_pos]
          omega,
        maxF := sComb.maxF, mono := fun i χ hi => sComb.mono i χ (sRec.mono i χ hi),
        last := by
          have hL : z2_xor x (z2_xor v2 v3) = z2_xor x (z2_xtreeAlt (y :: z :: zs)) := by
            dsimp only [v2, v3, r]; rw [z2_xtreeAlt]
          have hR : z2_xor (z2_xtreeAlt (x :: r.1)) v2 = z2_xtreeAlt (x :: y :: z :: zs) := by
            dsimp only [v2, r]; rw [z2_xtreeAlt]; simp only [z2_evensOdds]
          have heq : fregeIff (z2_xor x (z2_xor v2 v3)) (z2_xor (z2_xtreeAlt (x :: r.1)) v2) =
              fregeIff (z2_xor x (z2_xtreeAlt (y :: z :: zs))) (z2_xtreeAlt (x :: y :: z :: zs)) := by
            rw [hL, hR]
          exact heq ▸ sComb.last }

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_emitXTreeAltCons`. -/
def z2_emitXTreeAltCons (S : Z2Schemas) {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (Bσ K Bline : Nat)
    (fs : List (FregeFormula (N + m))) (x : FregeFormula (N + m))
    (b : EFBuilder hyps extDefs) (hb : z2_efMaxForm b Bline)
    (hx : x.formSize ≤ Bσ) (hfs : ∀ f ∈ fs, f.formSize ≤ Bσ)
    (hK : fs.length + 1 ≤ K)
    (hMσ : S.M * (1 + (10 * ((Bσ + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline) :
    Z2StepOut b ((fs.length + 1) * (8 * (S.L + 3))) Bline
      (fregeIff (z2_xor x (z2_xtreeAlt fs)) (z2_xtreeAlt (x :: fs))) :=
  z2_emitXTreeAltConsAux S Bσ K Bline fs.length fs x b le_rfl hb hx hfs hK hMσ

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_symDiffSorted_mem_len`. -/
theorem z2_symDiffSorted_mem_len {m : Nat} (xs ys : List (List (Fin m))) :
    (∀ z ∈ z2_symDiffSorted xs ys, z ∈ xs ∨ z ∈ ys) ∧
    (z2_symDiffSorted xs ys).length ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [z2_symDiffSorted]
      | cons y ys =>
          simp only [z2_symDiffSorted, List.length_cons, List.length_nil]
          exact ⟨fun _ h => Or.inr h, by omega⟩
  | cons x xs ihx =>
      induction ys with
      | nil =>
          simp only [z2_symDiffSorted, List.length_cons, List.length_nil, Nat.add_zero]
          exact ⟨fun _ h => Or.inl h, le_rfl⟩
      | cons y ys ihy =>
          unfold z2_symDiffSorted
          split_ifs with hxy hlt
          · refine ⟨fun z hz => ?_, by
              have hlen := (ihx ys).2
              simp only [List.length_cons]
              omega⟩
            rcases (ihx ys).1 z hz with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr (List.mem_cons_of_mem _ h2)
          · refine ⟨fun z hz => ?_, by
              have hlen := (ihx (y :: ys)).2
              simp only [List.length_cons] at hlen ⊢
              omega⟩
            rcases List.mem_cons.mp hz with rfl | hrest
            · exact Or.inl List.mem_cons_self
            · rcases (ihx (y :: ys)).1 z hrest with h1 | h2
              · exact Or.inl (List.mem_cons_of_mem _ h1)
              · exact Or.inr h2
          · refine ⟨fun z hz => ?_, by
              have hlen := ihy.2
              simp only [List.length_cons] at hlen ⊢
              omega⟩
            rcases List.mem_cons.mp hz with rfl | hrest
            · exact Or.inr List.mem_cons_self
            · rcases ihy.1 z hrest with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (List.mem_cons_of_mem _ h2)

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_polyToFrege`. -/
def z2_polyToFrege {N : Nat} (ms : List (List (Fin (2 * N)))) : FregeFormula N :=
  z2_xtreeAlt (ms.map z2_monToFrege)

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_polyToFrege_nil`. -/
theorem z2_polyToFrege_nil {N : Nat} :
    z2_polyToFrege ([] : List (List (Fin (2 * N)))) = .falsum := by
  dsimp only [z2_polyToFrege, List.map_nil]; unfold z2_xtreeAlt; rfl

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_polyToFrege_singleton`. -/
theorem z2_polyToFrege_singleton {N : Nat} (m : List (Fin (2 * N))) :
    z2_polyToFrege [m] = z2_monToFrege m := by
  dsimp only [z2_polyToFrege, List.map_cons, List.map_nil]; unfold z2_xtreeAlt; rfl

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_monSize_of_len`. -/
theorem z2_monSize_of_len {N : Nat} (D : Nat) (t : List (Fin (2 * N))) (ht : t.length ≤ D) :
    (z2_monToFrege t).formSize ≤ 8 * (D + 1) :=
  le_trans (z2_monToFrege_formSize t) (Nat.mul_le_mul_left 8 (Nat.succ_le_succ ht))

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_polySize_le`. -/
theorem z2_polySize_le {N : Nat} (D K : Nat) (ts : List (List (Fin (2 * N))))
    (hts : ∀ t ∈ ts, t.length ≤ D) (hK : ts.length ≤ K) :
    (z2_polyToFrege ts).formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1) :=
  z2_xtreeAlt_cap_le (8 * (D + 1)) K (ts.map z2_monToFrege)
    (by rw [List.length_map]; exact hK) fun _ hf => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
      exact z2_monSize_of_len D t (hts t ht)

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_bt_ge`. -/
theorem z2_bt_ge {D K : Nat} (hK : 1 ≤ K) :
    8 * (D + 1) ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1) ∧
    26 ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1) := by
  have h1 : 1 ≤ K ^ 3 := Nat.one_le_pow 3 K hK
  have h2 : 8 ≤ 8 * (D + 1) := by omega
  constructor <;> nlinarith

private theorem z2_xor_cap {N : Nat} {Bt : Nat} {A B : FregeFormula N}
    (hA : A.formSize ≤ Bt) (hB : B.formSize ≤ Bt) :
    (z2_xor A B).formSize ≤ 10 * Bt + 20 := by
  rw [z2_xor_formSize]; omega

private theorem z2_xor2_cap {N : Nat} {Bt : Nat} {A B C : FregeFormula N}
    (hA : A.formSize ≤ Bt) (hB : B.formSize ≤ Bt) (hC : C.formSize ≤ Bt) :
    (z2_xor A (z2_xor B C)).formSize ≤ 10 * Bt + 20 := by
  rw [z2_xor_formSize, z2_xor_formSize]; omega

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_emitPolyCons`. -/
def z2_emitPolyCons (S : Z2Schemas) {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (D K Bline : Nat)
    (a : List (Fin (2 * (N + m)))) (as : List (List (Fin (2 * (N + m)))))
    (b : EFBuilder hyps extDefs) (hb : z2_efMaxForm b Bline)
    (ha : a.length ≤ D) (has : ∀ t ∈ as, t.length ≤ D) (hK : as.length + 1 ≤ K)
    (hMσ : S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline) :
    Z2StepOut b ((as.length + 1) * (8 * (S.L + 3))) Bline
      (fregeIff (z2_xor (z2_monToFrege a) (z2_polyToFrege as)) (z2_polyToFrege (a :: as))) :=
  z2StepCast
    (z2_emitXTreeAltCons S (8 * (D + 1)) K Bline (as.map z2_monToFrege) (z2_monToFrege a) b
      hb (z2_monSize_of_len D a ha)
      (fun _ hf => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
        exact z2_monSize_of_len D t (has t ht))
      (by rw [List.length_map]; exact hK) hMσ)
    (by rw [List.length_map]) rfl

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_emitSymDiffEq`. -/
def z2_emitSymDiffEq (S : Z2Schemas) {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (D K Bline : Nat)
    (b0 : EFBuilder hyps extDefs) (hb0 : z2_efMaxForm b0 Bline) (M0 X X' Y Y' recF : FregeFormula (N + m))
    (hM0 : M0.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1)) (hX : X.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1))
    (hX' : X'.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1)) (hY : Y.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1))
    (hY' : Y'.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1)) (hrecF : recF.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1))
    (i1 : Nat) (hi1 : b0.HasLine i1 (fregeIff (z2_xor M0 X) X'))
    (i2 : Nat) (hi2 : b0.HasLine i2 (fregeIff (z2_xor M0 Y) Y'))
    (i3 : Nat) (hi3 : b0.HasLine i3 (fregeIff (z2_xor X Y) recF))
    (hMσ : S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline) :
    Z2StepOut b0 (6 * (S.L + 3)) Bline (fregeIff (z2_xor X' Y') recF) :=
  let s1 := z2StepMP1 b0 S.iffSymm (z2_sigma2 (z2_xor M0 X) X') i1 hi1
    S.iffSymm_bd.1 S.iffSymm_bd.2 (z2_sigma2_bd (z2_xor_cap hM0 hX) (by omega)) hb0 le_rfl hMσ
  let s2 := z2StepMP1 s1.out S.iffSymm (z2_sigma2 (z2_xor M0 Y) Y') i2 (s1.mono i2 _ hi2)
    S.iffSymm_bd.1 S.iffSymm_bd.2 (z2_sigma2_bd (z2_xor_cap hM0 hY) (by omega)) s1.maxF le_rfl hMσ
  let s3 := z2StepMP2 s2.out S.xorCancel2 (z2_sigma5 X' Y' M0 X Y) (s1.out.lines.length - 1) (s2.out.lines.length - 1)
    (s2.mono (s1.out.lines.length - 1) _ s1.last) s2.last S.xorCancel2_bd.1 S.xorCancel2_bd.2
    (z2_sigma5_bd (by omega) (by omega) (by omega) (by omega) (by omega)) s2.maxF le_rfl hMσ
  let s4 := z2StepMP2 s3.out S.iffTrans (z2_sigma3 (z2_xor X' Y') (z2_xor X Y) recF)
    (s3.out.lines.length - 1) i3 s3.last (s3.mono i3 _ (s2.mono i3 _ (s1.mono i3 _ hi3)))
    S.iffTrans_bd.1 S.iffTrans_bd.2 (z2_sigma3_bd (z2_xor_cap hX' hY') (z2_xor_cap hX hY) (by omega)) s3.maxF le_rfl hMσ
  { out := s4.out, lt := Nat.lt_trans s1.lt (Nat.lt_trans s2.lt (Nat.lt_trans s3.lt s4.lt)),
    up := by have h1 := s1.up; have h2 := s2.up; have h3 := s3.up; have h4 := s4.up; omega,
    maxF := s4.maxF, mono := fun i χ hi => s4.mono i χ (s3.mono i χ (s2.mono i χ (s1.mono i χ hi))), last := s4.last }

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_emitSymDiffLeft`. -/
def z2_emitSymDiffLeft (S : Z2Schemas) {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (D K Bline : Nat)
    (b0 : EFBuilder hyps extDefs) (hb0 : z2_efMaxForm b0 Bline) (ma XA X' YB recF resF : FregeFormula (N + m))
    (hma : ma.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1)) (hXA : XA.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1))
    (hX' : X'.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1)) (hYB : YB.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1))
    (hrecF : recF.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1))
    (hresF : resF.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1))
    (i1 : Nat) (hi1 : b0.HasLine i1 (fregeIff (z2_xor ma XA) X'))
    (i2 : Nat) (hi2 : b0.HasLine i2 (fregeIff (z2_xor XA YB) recF))
    (i3 : Nat) (hi3 : b0.HasLine i3 (fregeIff (z2_xor ma recF) resF))
    (hMσ : S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline) :
    Z2StepOut b0 (6 * (S.L + 3)) Bline (fregeIff (z2_xor X' YB) resF) :=
  let s1 := z2StepMP1 b0 S.iffSymm (z2_sigma2 (z2_xor ma XA) X') i1 hi1
    S.iffSymm_bd.1 S.iffSymm_bd.2 (z2_sigma2_bd (z2_xor_cap hma hXA) (by omega)) hb0 le_rfl hMσ
  let s2 := z2StepMP1 s1.out S.xorAssocL (z2_sigma4 X' YB ma XA) (s1.out.lines.length - 1) s1.last
    S.xorAssocL_bd.1 S.xorAssocL_bd.2 (z2_sigma4_bd (by omega) (by omega) (by omega) (by omega)) s1.maxF le_rfl hMσ
  let s3 := z2StepMP1 s2.out S.xorCongrR (z2_sigma3 ma (z2_xor XA YB) recF) i2 (s2.mono i2 _ (s1.mono i2 _ hi2))
    S.xorCongrR_bd.1 S.xorCongrR_bd.2 (z2_sigma3_bd (by omega) (z2_xor_cap hXA hYB) (by omega)) s2.maxF le_rfl hMσ
  let s4 := z2StepMP2 s3.out S.iffTrans (z2_sigma3 (z2_xor X' YB) (z2_xor ma (z2_xor XA YB)) (z2_xor ma recF))
    (s2.out.lines.length - 1) (s3.out.lines.length - 1) (s3.mono (s2.out.lines.length - 1) _ s2.last) s3.last
    S.iffTrans_bd.1 S.iffTrans_bd.2 (z2_sigma3_bd (z2_xor_cap hX' hYB) (z2_xor2_cap hma hXA hYB)
      (z2_xor_cap hma hrecF)) s3.maxF le_rfl hMσ
  let s5 := z2StepMP2 s4.out S.iffTrans (z2_sigma3 (z2_xor X' YB) (z2_xor ma recF) resF)
    (s4.out.lines.length - 1) i3 s4.last (s4.mono i3 _ (s3.mono i3 _ (s2.mono i3 _ (s1.mono i3 _ hi3))))
    S.iffTrans_bd.1 S.iffTrans_bd.2 (z2_sigma3_bd (z2_xor_cap hX' hYB) (z2_xor_cap hma hrecF) (by omega))
    s4.maxF le_rfl hMσ
  { out := s5.out, lt := Nat.lt_trans s1.lt (Nat.lt_trans s2.lt (Nat.lt_trans s3.lt (Nat.lt_trans s4.lt s5.lt))),
    up := by
      have h1 := s1.up; have h2 := s2.up; have h3 := s3.up; have h4 := s4.up; have h5 := s5.up; have := S.L_pos; omega,
    maxF := s5.maxF, mono := fun i χ hi => s5.mono i χ (s4.mono i χ (s3.mono i χ (s2.mono i χ (s1.mono i χ hi)))),
    last := s5.last }

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_emitSymDiffRight`. -/
def z2_emitSymDiffRight (S : Z2Schemas) {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (D K Bline : Nat)
    (b0 : EFBuilder hyps extDefs) (hb0 : z2_efMaxForm b0 Bline) (mb XA XB Y' recF resF : FregeFormula (N + m))
    (hmb : mb.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1)) (hXA : XA.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1))
    (hXB : XB.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1)) (hY' : Y'.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1))
    (hrecF : recF.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1))
    (hresF : resF.formSize ≤ (8 * (D + 1) + 5) * (K ^ 3 + 1))
    (i1 : Nat) (hi1 : b0.HasLine i1 (fregeIff (z2_xor mb XB) Y'))
    (i2 : Nat) (hi2 : b0.HasLine i2 (fregeIff (z2_xor XA XB) recF))
    (i3 : Nat) (hi3 : b0.HasLine i3 (fregeIff (z2_xor mb recF) resF))
    (hMσ : S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline) :
    Z2StepOut b0 (6 * (S.L + 3)) Bline (fregeIff (z2_xor XA Y') resF) :=
  let s1 := z2StepMP1 b0 S.iffSymm (z2_sigma2 (z2_xor mb XB) Y') i1 hi1
    S.iffSymm_bd.1 S.iffSymm_bd.2 (z2_sigma2_bd (z2_xor_cap hmb hXB) (by omega)) hb0 le_rfl hMσ
  let s2 := z2StepMP1 s1.out S.xorPullR (z2_sigma4 XA Y' mb XB) (s1.out.lines.length - 1) s1.last
    S.xorPullR_bd.1 S.xorPullR_bd.2 (z2_sigma4_bd (by omega) (by omega) (by omega) (by omega)) s1.maxF le_rfl hMσ
  let s3 := z2StepMP1 s2.out S.xorCongrR (z2_sigma3 mb (z2_xor XA XB) recF) i2 (s2.mono i2 _ (s1.mono i2 _ hi2))
    S.xorCongrR_bd.1 S.xorCongrR_bd.2 (z2_sigma3_bd (by omega) (z2_xor_cap hXA hXB) (by omega)) s2.maxF le_rfl hMσ
  let s4 := z2StepMP2 s3.out S.iffTrans (z2_sigma3 (z2_xor XA Y') (z2_xor mb (z2_xor XA XB)) (z2_xor mb recF))
    (s2.out.lines.length - 1) (s3.out.lines.length - 1) (s3.mono (s2.out.lines.length - 1) _ s2.last) s3.last
    S.iffTrans_bd.1 S.iffTrans_bd.2 (z2_sigma3_bd (z2_xor_cap hXA hY') (z2_xor2_cap hmb hXA hXB)
      (z2_xor_cap hmb hrecF)) s3.maxF le_rfl hMσ
  let s5 := z2StepMP2 s4.out S.iffTrans (z2_sigma3 (z2_xor XA Y') (z2_xor mb recF) resF)
    (s4.out.lines.length - 1) i3 s4.last (s4.mono i3 _ (s3.mono i3 _ (s2.mono i3 _ (s1.mono i3 _ hi3))))
    S.iffTrans_bd.1 S.iffTrans_bd.2 (z2_sigma3_bd (z2_xor_cap hXA hY') (z2_xor_cap hmb hrecF) (by omega))
    s4.maxF le_rfl hMσ
  { out := s5.out, lt := Nat.lt_trans s1.lt (Nat.lt_trans s2.lt (Nat.lt_trans s3.lt (Nat.lt_trans s4.lt s5.lt))),
    up := by
      have h1 := s1.up; have h2 := s2.up; have h3 := s3.up; have h4 := s4.up; have h5 := s5.up; have := S.L_pos; omega,
    maxF := s5.maxF, mono := fun i χ hi => s5.mono i χ (s4.mono i χ (s3.mono i χ (s2.mono i χ (s1.mono i χ hi)))),
    last := s5.last }

private theorem z2_symDiff_arith2 {L1 L2 K SL l0 l1 l2 l3 l4 : Nat}
    (h1 : l1 ≤ l0 + L1 * (8 * SL)) (h2 : l2 ≤ l1 + L2 * (8 * SL))
    (h3 : l3 ≤ l2 + (L1 + L2 - 1) * ((24 * K + 8) * SL)) (h4 : l4 ≤ l3 + 6 * SL)
    (hK1 : L1 ≤ K) (hK2 : L2 ≤ K) (hpos : 1 ≤ L1 + L2) :
    l4 ≤ l0 + (L1 + L2 + 1) * ((24 * K + 8) * SL) := by
  have m1 : l1 ≤ l0 + K * (8 * SL) :=
    le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hK1) _)
  have m2 : l2 ≤ l1 + K * (8 * SL) :=
    le_trans h2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hK2) _)
  have mstep : 2 * (K * (8 * SL)) + 6 * SL ≤ 2 * ((24 * K + 8) * SL) := by
    have : (16 * K + 6) * SL ≤ (48 * K + 16) * SL := Nat.mul_le_mul_right _ (by omega)
    calc 2 * (K * (8 * SL)) + 6 * SL = (16 * K + 6) * SL := by ring
      _ ≤ (48 * K + 16) * SL := this
      _ = 2 * ((24 * K + 8) * SL) := by ring
  calc l4 ≤ l0 + ((L1 + L2 - 1) * ((24 * K + 8) * SL) + (2 * (K * (8 * SL)) + 6 * SL)) := by
        omega
    _ ≤ l0 + ((L1 + L2 - 1) * ((24 * K + 8) * SL) + 2 * ((24 * K + 8) * SL)) :=
        Nat.add_le_add_left (Nat.add_le_add_left mstep _) _
    _ = l0 + (L1 + L2 - 1 + 2) * ((24 * K + 8) * SL) := by ring
    _ = l0 + (L1 + L2 + 1) * ((24 * K + 8) * SL) := by
        rw [show L1 + L2 - 1 + 2 = L1 + L2 + 1 by omega]

private theorem z2_symDiff_arith3 {L1 L2 L3 K SL l0 l1 l2 l3 l4 l5 : Nat}
    (h1 : l1 ≤ l0 + L1 * (8 * SL)) (h2 : l2 ≤ l1 + L2 * (8 * SL))
    (h3 : l3 ≤ l2 + (L1 + L2) * ((24 * K + 8) * SL)) (h4 : l4 ≤ l3 + L3 * (8 * SL))
    (h5 : l5 ≤ l4 + 6 * SL) (hK1 : L1 ≤ K) (hK2 : L2 ≤ K) (hK3 : L3 ≤ K) :
    l5 ≤ l0 + (L1 + L2 + 1) * ((24 * K + 8) * SL) := by
  have m1 : l1 ≤ l0 + K * (8 * SL) :=
    le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hK1) _)
  have m2 : l2 ≤ l1 + K * (8 * SL) :=
    le_trans h2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hK2) _)
  have m4 : l4 ≤ l3 + K * (8 * SL) :=
    le_trans h4 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hK3) _)
  have mstep : 3 * (K * (8 * SL)) + 6 * SL ≤ (24 * K + 8) * SL := by
    have : (24 * K + 6) * SL ≤ (24 * K + 8) * SL := Nat.mul_le_mul_right _ (by omega)
    calc 3 * (K * (8 * SL)) + 6 * SL = (24 * K + 6) * SL := by ring
      _ ≤ (24 * K + 8) * SL := this
  calc l5 ≤ l0 + ((L1 + L2) * ((24 * K + 8) * SL) + (3 * (K * (8 * SL)) + 6 * SL)) := by
        omega
    _ ≤ l0 + ((L1 + L2) * ((24 * K + 8) * SL) + (24 * K + 8) * SL) :=
        Nat.add_le_add_left (Nat.add_le_add_left mstep _) _
    _ = l0 + (L1 + L2 + 1) * ((24 * K + 8) * SL) := by ring

private theorem z2_symDiffSorted_cons_eq {M : Nat} {a b0 : List (Fin M)}
    (hab : a = b0) (as bs : List (List (Fin M))) :
    z2_symDiffSorted (a :: as) (b0 :: bs) = z2_symDiffSorted as bs := by
  conv_lhs => unfold z2_symDiffSorted
  simp [hab]

private theorem z2_symDiffSorted_cons_lt {M : Nat} {a b0 : List (Fin M)}
    (hab : a ≠ b0) (hlt : z2_degLexLt a b0 = true) (as bs : List (List (Fin M))) :
    z2_symDiffSorted (a :: as) (b0 :: bs) = a :: z2_symDiffSorted as (b0 :: bs) := by
  conv_lhs => unfold z2_symDiffSorted
  simp [hab, hlt]

private theorem z2_symDiffSorted_cons_gt {M : Nat} {a b0 : List (Fin M)}
    (hab : a ≠ b0) (hlt : ¬ (z2_degLexLt a b0 = true)) (as bs : List (List (Fin M))) :
    z2_symDiffSorted (a :: as) (b0 :: bs) = b0 :: z2_symDiffSorted (a :: as) bs := by
  have hltf : z2_degLexLt a b0 = false := Bool.eq_false_iff.mpr hlt
  conv_lhs => unfold z2_symDiffSorted
  simp [hab, hltf]

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_emitSymDiffIffAux`. -/
def z2_emitSymDiffIffAux (S : Z2Schemas) {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (D K Bline : Nat) :
    ∀ (fuel : Nat) (xs ys : List (List (Fin (2 * (N + m))))) (b : EFBuilder hyps extDefs),
      xs.length + ys.length ≤ fuel → z2_efMaxForm b Bline → (∀ t ∈ xs, t.length ≤ D) →
      (∀ t ∈ ys, t.length ≤ D) → xs.length + ys.length + 1 ≤ K →
      S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline →
      Z2StepOut b ((xs.length + ys.length + 1) * ((24 * K + 8) * (S.L + 3))) Bline
        (fregeIff (z2_xor (z2_polyToFrege xs) (z2_polyToFrege ys)) (z2_polyToFrege (z2_symDiffSorted xs ys)))
  | 0, _ :: _, _, _, hfuel, _, _, _, _, _ => absurd hfuel (by simp)
  | 0, _, _ :: _, _, hfuel, _, _, _, _, _ => absurd hfuel (by simp)
  | _, [], ys, b, _, hb, _, hys, hK, hMσ =>
      have hBt := (z2_bt_ge (D := D) (by omega : 1 ≤ K)).1
      have hY : (z2_polyToFrege ys).formSize ≤ 10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20 := by
        cases hye : ys with
        | nil => simp [z2_polyToFrege_nil, FregeFormula.formSize]
        | cons u us =>
            have := z2_polySize_le D K (u :: us) (hye ▸ hys) (by rw [← hye]; omega)
            omega
      z2StepCast (z2StepSch b S.symNilL (z2_sigma1 (z2_polyToFrege ys)) S.symNilL_bd.1 S.symNilL_bd.2
          (z2_sigma1_bd hY) hb le_rfl hMσ)
        (le_trans (le_trans (by have := S.L_pos; omega : S.L ≤ 8 * (S.L + 3))
            (Nat.mul_le_mul_right _ (by omega : 8 ≤ 24 * K + 8)))
          (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ ([] : List (List (Fin (2 * (N + m))))).length + ys.length + 1)))
        (by simp only [z2_polyToFrege_nil, z2_symDiffSorted, substFormula, fregeIff, fregeAnd,
              FregeFormula.neg, z2_sigma1, z2_xor])
  | _ + 1, a :: as, [], b, _, hb, hxs, _, hK, hMσ =>
      have hBt := (z2_bt_ge (D := D) (by omega : 1 ≤ K)).1
      have hX := le_trans (z2_polySize_le D K (a :: as) hxs (by omega)) (by omega :
        (8 * (D + 1) + 5) * (K ^ 3 + 1) ≤ 10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)
      z2StepCast (z2StepSch b S.symNilR (z2_sigma1 (z2_polyToFrege (a :: as))) S.symNilR_bd.1 S.symNilR_bd.2
          (z2_sigma1_bd hX) hb le_rfl hMσ)
        (le_trans (le_trans (by have := S.L_pos; omega : S.L ≤ 8 * (S.L + 3))
            (Nat.mul_le_mul_right _ (by omega : 8 ≤ 24 * K + 8)))
          (Nat.le_mul_of_pos_left _
            (by omega : 1 ≤ (a :: as).length + ([] : List (List (Fin (2 * (N + m))))).length + 1)))
        (by have hsym : z2_symDiffSorted (a :: as) [] = a :: as := by unfold z2_symDiffSorted; rfl
            simp only [z2_polyToFrege_nil, hsym, substFormula, fregeIff, fregeAnd, FregeFormula.neg, z2_sigma1, z2_xor])
  | fuel + 1, a :: as, b0 :: bs, b, hfuel, hb, hxs, hys, hK, hMσ =>
      have hK1 : 1 ≤ K := by simp only [List.length_cons] at hK; omega
      have hBt := (z2_bt_ge (D := D) hK1).1
      have has_m : ∀ t ∈ as, t.length ≤ D := fun t ht => hxs t (List.mem_cons_of_mem _ ht)
      have hbs_m : ∀ t ∈ bs, t.length ≤ D := fun t ht => hys t (List.mem_cons_of_mem _ ht)
      have ha_l : a.length ≤ D := hxs a List.mem_cons_self
      have hb0_l : b0.length ≤ D := hys b0 List.mem_cons_self
      have hma := le_trans (z2_monSize_of_len D a ha_l) hBt
      have hmb := le_trans (z2_monSize_of_len D b0 hb0_l) hBt
      have hXA := z2_polySize_le D K as has_m (by simp only [List.length_cons] at hK; omega)
      have hX' := z2_polySize_le D K (a :: as) hxs (by omega)
      have hXB := z2_polySize_le D K bs hbs_m (by simp only [List.length_cons] at hK; omega)
      have hY' := z2_polySize_le D K (b0 :: bs) hys (by omega)
      let sA := z2_emitPolyCons S D K Bline a as b hb ha_l has_m (by simp only [List.length_cons] at hK; omega) hMσ
      let iA := sA.out.lines.length - 1
      let sB := z2_emitPolyCons S D K Bline b0 bs sA.out sA.maxF hb0_l hbs_m
        (by simp only [List.length_cons] at hK; omega) hMσ
      let iB := sB.out.lines.length - 1
      if hab : a = b0 then
        let sRec := z2_emitSymDiffIffAux S D K Bline fuel as bs sB.out
          (by simp only [List.length_cons] at hfuel; omega) sB.maxF has_m hbs_m
          (by simp only [List.length_cons] at hK; omega) hMσ
        let iRec := sRec.out.lines.length - 1; have hsym := z2_symDiffSorted_mem_len as bs
        have hrecF := z2_polySize_le D K _ (fun t ht => (hsym.1 t ht).elim (has_m t) (hbs_m t))
          (by simp only [List.length_cons] at hK; have := hsym.2; omega)
        have hiB_eq : (fregeIff (z2_xor (z2_monToFrege b0) (z2_polyToFrege bs)) (z2_polyToFrege (b0 :: bs))) =
            (fregeIff (z2_xor (z2_monToFrege a) (z2_polyToFrege bs)) (z2_polyToFrege (b0 :: bs))) := by rw [hab]
        let sComb := z2_emitSymDiffEq S D K Bline sRec.out sRec.maxF (z2_monToFrege a) (z2_polyToFrege as)
          (z2_polyToFrege (a :: as)) (z2_polyToFrege bs) (z2_polyToFrege (b0 :: bs))
          (z2_polyToFrege (z2_symDiffSorted as bs)) hma hXA hX' hXB hY' hrecF
          iA (sRec.mono iA _ (sB.mono iA _ sA.last)) iB (hiB_eq ▸ sRec.mono iB _ sB.last) iRec sRec.last hMσ
        { out := sComb.out, lt := Nat.lt_trans sA.lt (Nat.lt_trans sB.lt (Nat.lt_trans sRec.lt sComb.lt)),
          up := by
            have h3' : sRec.out.lines.length ≤ sB.out.lines.length +
                (as.length + 1 + (bs.length + 1) - 1) * ((24 * K + 8) * (S.L + 3)) := by
              rw [show as.length + 1 + (bs.length + 1) - 1 = as.length + bs.length + 1 by omega]; exact sRec.up
            have har := z2_symDiff_arith2 sA.up sB.up h3' sComb.up
              (by simp only [List.length_cons] at hK; omega) (by simp only [List.length_cons] at hK; omega) (by omega)
            simpa only [List.length_cons] using har,
          maxF := sComb.maxF, mono := fun i χ hi => sComb.mono i χ (sRec.mono i χ (sB.mono i χ (sA.mono i χ hi))),
          last := by rw [z2_symDiffSorted_cons_eq hab as bs]; exact sComb.last }
      else if hlt : z2_degLexLt a b0 = true then
        let sRec := z2_emitSymDiffIffAux S D K Bline fuel as (b0 :: bs) sB.out
          (by simp only [List.length_cons] at hfuel ⊢; omega) sB.maxF has_m hys
          (by simp only [List.length_cons] at hK ⊢; omega) hMσ
        let iRec := sRec.out.lines.length - 1; have hsym := z2_symDiffSorted_mem_len as (b0 :: bs)
        have hrec_m : ∀ t ∈ z2_symDiffSorted as (b0 :: bs), t.length ≤ D :=
          fun t ht => (hsym.1 t ht).elim (has_m t) (hys t)
        have hrec_l : (z2_symDiffSorted as (b0 :: bs)).length + 1 ≤ K := by
          have hsl := hsym.2; simp only [List.length_cons] at hK hsl; omega
        let sCons := z2_emitPolyCons S D K Bline a (z2_symDiffSorted as (b0 :: bs))
          sRec.out sRec.maxF ha_l hrec_m hrec_l hMσ
        let iCons := sCons.out.lines.length - 1
        have hrecF := z2_polySize_le D K _ hrec_m (by omega)
        have hresF := z2_polySize_le D K (a :: z2_symDiffSorted as (b0 :: bs))
          (fun t ht => (List.mem_cons.mp ht).elim (fun h => h ▸ ha_l) (hrec_m t)) hrec_l
        let sComb := z2_emitSymDiffLeft S D K Bline sCons.out sCons.maxF (z2_monToFrege a) (z2_polyToFrege as)
          (z2_polyToFrege (a :: as)) (z2_polyToFrege (b0 :: bs)) (z2_polyToFrege (z2_symDiffSorted as (b0 :: bs)))
          (z2_polyToFrege (a :: z2_symDiffSorted as (b0 :: bs))) hma hXA hX' hY' hrecF hresF
          iA (sCons.mono iA _ (sRec.mono iA _ (sB.mono iA _ sA.last))) iRec (sCons.mono iRec _ sRec.last)
          iCons sCons.last hMσ
        { out := sComb.out,
          lt := Nat.lt_trans sA.lt (Nat.lt_trans sB.lt (Nat.lt_trans sRec.lt (Nat.lt_trans sCons.lt sComb.lt))),
          up := by
            have h3' : sRec.out.lines.length ≤ sB.out.lines.length +
                (as.length + 1 + (b0 :: bs).length) * ((24 * K + 8) * (S.L + 3)) :=
              le_trans sRec.up (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
            have har := z2_symDiff_arith3 sA.up (by simpa only [List.length_cons] using sB.up) h3' sCons.up sComb.up
              (by simp only [List.length_cons] at hK; omega) (by simp only [List.length_cons] at hK ⊢; omega) hrec_l
            simpa only [List.length_cons] using har,
          maxF := sComb.maxF,
          mono := fun i χ hi => sComb.mono i χ (sCons.mono i χ (sRec.mono i χ (sB.mono i χ (sA.mono i χ hi)))),
          last := by rw [z2_symDiffSorted_cons_lt hab hlt as bs]; exact sComb.last }
      else
        let sRec := z2_emitSymDiffIffAux S D K Bline fuel (a :: as) bs sB.out
          (by simp only [List.length_cons] at hfuel ⊢; omega) sB.maxF hxs hbs_m
          (by simp only [List.length_cons] at hK ⊢; omega) hMσ
        let iRec := sRec.out.lines.length - 1; have hsym := z2_symDiffSorted_mem_len (a :: as) bs
        have hrec_m : ∀ t ∈ z2_symDiffSorted (a :: as) bs, t.length ≤ D :=
          fun t ht => (hsym.1 t ht).elim (hxs t) (hbs_m t)
        have hrec_l : (z2_symDiffSorted (a :: as) bs).length + 1 ≤ K := by
          have hsl := hsym.2; simp only [List.length_cons] at hK hsl; omega
        let sCons := z2_emitPolyCons S D K Bline b0 (z2_symDiffSorted (a :: as) bs)
          sRec.out sRec.maxF hb0_l hrec_m hrec_l hMσ
        let iCons := sCons.out.lines.length - 1
        have hrecF := z2_polySize_le D K _ hrec_m (by omega)
        have hresF := z2_polySize_le D K (b0 :: z2_symDiffSorted (a :: as) bs)
          (fun t ht => (List.mem_cons.mp ht).elim (fun h => h ▸ hb0_l) (hrec_m t)) hrec_l
        let sComb := z2_emitSymDiffRight S D K Bline sCons.out sCons.maxF (z2_monToFrege b0)
          (z2_polyToFrege (a :: as)) (z2_polyToFrege bs) (z2_polyToFrege (b0 :: bs))
          (z2_polyToFrege (z2_symDiffSorted (a :: as) bs)) (z2_polyToFrege (b0 :: z2_symDiffSorted (a :: as) bs))
          hmb hX' hXB hY' hrecF hresF iB (sCons.mono iB _ (sRec.mono iB _ sB.last))
          iRec (sCons.mono iRec _ sRec.last) iCons sCons.last hMσ
        { out := sComb.out,
          lt := Nat.lt_trans sA.lt (Nat.lt_trans sB.lt (Nat.lt_trans sRec.lt (Nat.lt_trans sCons.lt sComb.lt))),
          up := by
            have h3' : sRec.out.lines.length ≤ sB.out.lines.length +
                ((a :: as).length + (bs.length + 1)) * ((24 * K + 8) * (S.L + 3)) :=
              le_trans sRec.up (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
            have har := z2_symDiff_arith3 (by simpa only [List.length_cons] using sA.up) sB.up h3' sCons.up sComb.up
              (by simp only [List.length_cons] at hK ⊢; omega) (by simp only [List.length_cons] at hK; omega) hrec_l
            simpa only [List.length_cons] using har,
          maxF := sComb.maxF,
          mono := fun i χ hi => sComb.mono i χ (sCons.mono i χ (sRec.mono i χ (sB.mono i χ (sA.mono i χ hi)))),
          last := by rw [z2_symDiffSorted_cons_gt hab hlt as bs]; exact sComb.last }

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_emitSymDiffIff`. -/
def z2_emitSymDiffIff (S : Z2Schemas) {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (D K Bline : Nat)
    (xs ys : List (List (Fin (2 * (N + m)))))
    (b : EFBuilder hyps extDefs) (hb : z2_efMaxForm b Bline)
    (hxs : ∀ t ∈ xs, t.length ≤ D) (hys : ∀ t ∈ ys, t.length ≤ D)
    (hK : xs.length + ys.length + 1 ≤ K)
    (hMσ : S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline) :
    Z2StepOut b ((xs.length + ys.length + 1) * ((24 * K + 8) * (S.L + 3))) Bline
      (fregeIff (z2_xor (z2_polyToFrege xs) (z2_polyToFrege ys))
        (z2_polyToFrege (z2_symDiffSorted xs ys))) :=
  z2_emitSymDiffIffAux S D K Bline (xs.length + ys.length) xs ys b le_rfl hb hxs hys hK hMσ

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_pairwise_lt_len`. -/
theorem z2_pairwise_lt_len {M : Nat} {s : List (Fin M)}
    (hs : s.Pairwise (fun u v => u.val < v.val)) : s.length ≤ M := by
  have hnd : s.Nodup := hs.imp fun huv heq => Nat.ne_of_lt huv (congrArg Fin.val heq)
  have hcard : s.toFinset.card = s.length := List.toFinset_card_of_nodup hnd
  have huniv : s.toFinset.card ≤ (Finset.univ : Finset (Fin M)).card :=
    Finset.card_le_univ s.toFinset
  simpa only [hcard, Finset.card_univ, Fintype.card_fin] using huniv

private theorem z2_insertVar_ne_nil {M : Nat} (w : Fin M) (ms : List (Fin M)) :
    z2_insertVar w ms ≠ [] := by
  cases ms with
  | nil => simp [z2_insertVar]
  | cons u us => dsimp only [z2_insertVar]; split_ifs <;> simp

private theorem z2_normMon_ne_nil {M : Nat} (w : Fin M) (ws : List (Fin M)) :
    z2_normMon (w :: ws) ≠ [] :=
  z2_insertVar_ne_nil w (z2_normMon ws)

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_emitInsertVarMonIff`. -/
def z2_emitInsertVarMonIff (S : Z2Schemas) {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (D K Bline : Nat) (w : Fin (2 * (N + m))) :
    ∀ (mon : List (Fin (2 * (N + m)))) (b : EFBuilder hyps extDefs),
      z2_efMaxForm b Bline → mon.length + 1 ≤ D → 1 ≤ K →
      S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline →
      Z2StepOut b ((mon.length + 1) * (S.L + 3)) Bline
        (fregeIff (fregeAnd (z2_pcrVarToFrege w) (z2_monToFrege mon)) (z2_monToFrege (z2_insertVar w mon)))
  | [], b, hb, _, hK, hMσ =>
      have hBt := (z2_bt_ge (D := D) hK).1
      z2StepCast
        (z2StepSch b S.andTop (z2_sigma1 (z2_pcrVarToFrege w)) S.andTop_bd.1 S.andTop_bd.2
          (z2_sigma1_bd (by have := z2_pcrVarToFrege_formSize w; omega)) hb le_rfl hMσ)
        (by dsimp only [List.length_nil]; omega) rfl
  | [u], b, hb, _, hK, hMσ =>
      have hBt := (z2_bt_ge (D := D) hK).1
      have hw : (z2_pcrVarToFrege w).formSize ≤ 10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20 := by
        have := z2_pcrVarToFrege_formSize w; omega
      have hu : (z2_pcrVarToFrege u).formSize ≤ 10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20 := by
        have := z2_pcrVarToFrege_formSize u; omega
      if hlt : w.val < u.val then
        z2StepCast (z2StepSch b S.iffRefl (z2_sigma1 (fregeAnd (z2_pcrVarToFrege w) (z2_pcrVarToFrege u)))
            S.iffRefl_bd.1 S.iffRefl_bd.2
            (z2_sigma1_bd (by
              have hww := z2_pcrVarToFrege_formSize w; have huu := z2_pcrVarToFrege_formSize u
              rw [z2_fregeAnd_formSize]; omega)) hb le_rfl hMσ)
          (by dsimp only [List.length_cons, List.length_nil]; omega)
          (by dsimp only [z2_insertVar]; simp only [hlt, ↓reduceIte]; rfl)
      else if heq : w.val = u.val then
        z2StepCast (z2StepSch b S.andSelf (z2_sigma1 (z2_pcrVarToFrege w)) S.andSelf_bd.1 S.andSelf_bd.2
            (z2_sigma1_bd hw) hb le_rfl hMσ)
          (by dsimp only [List.length_cons, List.length_nil]; omega)
          (by dsimp only [z2_insertVar]; simp only [hlt, ↓reduceIte]; simp only [heq, ↓reduceIte]
              rw [Fin.ext heq]; rfl)
      else
        z2StepCast (z2StepSch b S.andComm (z2_sigma2 (z2_pcrVarToFrege w) (z2_pcrVarToFrege u))
            S.andComm_bd.1 S.andComm_bd.2 (z2_sigma2_bd hw hu) hb le_rfl hMσ)
          (by dsimp only [List.length_cons, List.length_nil]; omega)
          (by dsimp only [z2_insertVar]; simp only [hlt, heq, ↓reduceIte]; rfl)
  | u :: u2 :: us, b, hb, hD, hK, hMσ =>
      have hBt := (z2_bt_ge (D := D) hK).1
      have hw : (z2_pcrVarToFrege w).formSize ≤ 10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20 := by
        have := z2_pcrVarToFrege_formSize w; omega
      have hu : (z2_pcrVarToFrege u).formSize ≤ 10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20 := by
        have := z2_pcrVarToFrege_formSize u; omega
      have htail := le_trans (le_trans (z2_monSize_of_len D (u2 :: us)
        (by simp only [List.length_cons] at hD ⊢; omega)) hBt)
        (by omega : (8 * (D + 1) + 5) * (K ^ 3 + 1) ≤ 10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)
      if hlt : w.val < u.val then
        have hcap : (fregeAnd (z2_pcrVarToFrege w) (z2_monToFrege (u :: u2 :: us))).formSize ≤
            10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20 := by
          have hww := z2_pcrVarToFrege_formSize w
          have hmm := z2_monSize_of_len D (u :: u2 :: us) (by omega)
          rw [z2_fregeAnd_formSize]; omega
        z2StepCast (z2StepSch b S.iffRefl (z2_sigma1 (fregeAnd (z2_pcrVarToFrege w) (z2_monToFrege (u :: u2 :: us))))
            S.iffRefl_bd.1 S.iffRefl_bd.2 (z2_sigma1_bd hcap) hb le_rfl hMσ)
          (by simp only [List.length_cons]; nlinarith [S.L_pos])
          (by dsimp only [z2_insertVar]; simp only [hlt, ↓reduceIte]; rfl)
      else if heq : w.val = u.val then
        z2StepCast (z2StepSch b S.andAbsorbL (z2_sigma2 (z2_pcrVarToFrege u) (z2_monToFrege (u2 :: us)))
            S.andAbsorbL_bd.1 S.andAbsorbL_bd.2 (z2_sigma2_bd hu htail) hb le_rfl hMσ)
          (by simp only [List.length_cons]; nlinarith [S.L_pos])
          (by dsimp only [z2_insertVar]; simp only [hlt, ↓reduceIte]; simp only [heq, ↓reduceIte]
              rw [Fin.ext heq]
              change fregeIff (fregeAnd (z2_pcrVarToFrege u)
                  (fregeAnd (z2_pcrVarToFrege u) (z2_monToFrege (u2 :: us))))
                (fregeAnd (z2_pcrVarToFrege u) (z2_monToFrege (u2 :: us))) = _; rfl)
      else
        let sRec := z2_emitInsertVarMonIff S D K Bline w (u2 :: us) b hb
          (by simp only [List.length_cons] at hD ⊢; omega) hK hMσ
        have hins_len : (z2_insertVar w (u2 :: us)).length ≤ D := by
          have := z2_insertVar_length_le w (u2 :: us); have : (u2 :: us).length + 1 ≤ D := Nat.le_of_lt hD; omega
        have hins_cap := le_trans (le_trans (z2_monSize_of_len D _ hins_len) hBt) (by
          omega : (8 * (D + 1) + 5) * (K ^ 3 + 1) ≤ 10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)
        let sPull := z2StepMP1 sRec.out S.andPullR
          (z2_sigma4 (z2_pcrVarToFrege w) (z2_pcrVarToFrege u) (z2_monToFrege (u2 :: us))
            (z2_monToFrege (z2_insertVar w (u2 :: us))))
          (sRec.out.lines.length - 1) sRec.last S.andPullR_bd.1 S.andPullR_bd.2
          (z2_sigma4_bd hw hu htail hins_cap) sRec.maxF le_rfl hMσ
        have hmon_cons : z2_monToFrege (u :: z2_insertVar w (u2 :: us)) =
            fregeAnd (z2_pcrVarToFrege u) (z2_monToFrege (z2_insertVar w (u2 :: us))) := by
          cases hiz : z2_insertVar w (u2 :: us) with
          | nil => exact absurd hiz (z2_insertVar_ne_nil w (u2 :: us))
          | cons _ _ => rfl
        have hins_eq : z2_insertVar w (u :: u2 :: us) = u :: z2_insertVar w (u2 :: us) := by
          dsimp only [z2_insertVar]; simp only [hlt, heq, ↓reduceIte]
        { out := sPull.out, lt := Nat.lt_trans sRec.lt sPull.lt,
          up := by
            have := sRec.up; have := sPull.up
            have hmul : ((u2 :: us).length + 1) * (S.L + 3) + (S.L + 3) =
                ((u :: u2 :: us).length + 1) * (S.L + 3) := by simp only [List.length_cons]; ring
            omega,
          maxF := sPull.maxF, mono := fun i χ hi => sPull.mono i χ (sRec.mono i χ hi),
          last := by
            have hs : sPull.out.HasLine (sPull.out.lines.length - 1)
                (fregeIff (fregeAnd (z2_pcrVarToFrege w)
                    (fregeAnd (z2_pcrVarToFrege u) (z2_monToFrege (u2 :: us))))
                  (fregeAnd (z2_pcrVarToFrege u) (z2_monToFrege (z2_insertVar w (u2 :: us))))) := sPull.last
            have hleft : fregeAnd (z2_pcrVarToFrege w) (z2_monToFrege (u :: u2 :: us)) =
                fregeAnd (z2_pcrVarToFrege w) (fregeAnd (z2_pcrVarToFrege u) (z2_monToFrege (u2 :: us))) := rfl
            rw [← hleft, ← hmon_cons, ← hins_eq] at hs; exact hs }

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_emitNormMonIff`. -/
def z2_emitNormMonIff (S : Z2Schemas) {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (D K Bline : Nat) :
    ∀ (ws : List (Fin (2 * (N + m)))) (b : EFBuilder hyps extDefs),
      z2_efMaxForm b Bline → ws.length ≤ D → 1 ≤ K →
      S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline →
      Z2StepOut b ((ws.length + 1) * ((D + 3) * (S.L + 3))) Bline
        (fregeIff (z2_monToFrege ws) (z2_monToFrege (z2_normMon ws)))
  | [], b, hb, _, _, hMσ =>
      z2StepCast (z2StepSch b S.iffRefl (z2_sigma1 fregeTop) S.iffRefl_bd.1 S.iffRefl_bd.2
          (z2_sigma1_bd (by simp [fregeTop, FregeFormula.neg, FregeFormula.formSize])) hb le_rfl hMσ)
        (by have : S.L ≤ (D + 3) * (S.L + 3) := by nlinarith [S.L_pos]
            simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; exact this) rfl
  | [w], b, hb, _, hK, hMσ =>
      have hBt := (z2_bt_ge (D := D) hK).1
      z2StepCast (z2StepSch b S.iffRefl (z2_sigma1 (z2_pcrVarToFrege w)) S.iffRefl_bd.1 S.iffRefl_bd.2
          (z2_sigma1_bd (by have := z2_pcrVarToFrege_formSize w; omega)) hb le_rfl hMσ)
        (le_trans (by nlinarith [S.L_pos] : S.L ≤ (D + 3) * (S.L + 3))
          (Nat.le_mul_of_pos_left _ (by simp : 1 ≤ [w].length + 1)))
        (by simp only [z2_normMon, List.foldr_cons, List.foldr_nil, z2_insertVar, z2_monToFrege,
              substFormula, fregeIff, fregeAnd, FregeFormula.neg, z2_sigma1])
  | w :: u :: us, b, hb, hD, hK, hMσ =>
      have hBt := (z2_bt_ge (D := D) hK).1
      let sRec := z2_emitNormMonIff S D K Bline (u :: us) b hb (by simp only [List.length_cons] at hD ⊢; omega) hK hMσ
      have hnw := z2_normMon_length_le (u :: us); have hnw2 := z2_normMon_length_le (w :: u :: us)
      have hw_cap : (z2_pcrVarToFrege w).formSize ≤ 10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20 := by
        have := z2_pcrVarToFrege_formSize w; omega
      have htail_cap := le_trans (le_trans (z2_monSize_of_len D (u :: us)
        (by simp only [List.length_cons] at hD ⊢; omega)) hBt)
        (by omega : (8 * (D + 1) + 5) * (K ^ 3 + 1) ≤ 10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)
      have hn_cap := le_trans (le_trans (z2_monSize_of_len D _
        (by simp only [List.length_cons] at hD hnw ⊢; omega)) hBt)
        (by omega : (8 * (D + 1) + 5) * (K ^ 3 + 1) ≤ 10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)
      let sCong := z2StepMP1 sRec.out S.andCongrR
        (z2_sigma3 (z2_pcrVarToFrege w) (z2_monToFrege (u :: us)) (z2_monToFrege (z2_normMon (u :: us))))
        (sRec.out.lines.length - 1) sRec.last S.andCongrR_bd.1 S.andCongrR_bd.2
        (z2_sigma3_bd hw_cap htail_cap hn_cap) sRec.maxF le_rfl hMσ
      let sIns := z2_emitInsertVarMonIff S D K Bline w (z2_normMon (u :: us)) sCong.out sCong.maxF
        (by simp only [List.length_cons] at hD hnw ⊢; omega) hK hMσ
      have hlhs_cap := le_trans (le_trans (z2_monSize_of_len D _ hD) hBt) (by
        omega : (8 * (D + 1) + 5) * (K ^ 3 + 1) ≤ 10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)
      have hmid_cap : (fregeAnd (z2_pcrVarToFrege w) (z2_monToFrege (z2_normMon (u :: us)))).formSize ≤
          10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20 := by
        rw [z2_fregeAnd_formSize]; have := z2_pcrVarToFrege_formSize w
        have := z2_monSize_of_len D (z2_normMon (u :: us)) (by simp only [List.length_cons] at hD hnw ⊢; omega); omega
      have hrhs_cap := le_trans (le_trans (z2_monSize_of_len D _ (le_trans hnw2 hD)) hBt) (by
        omega : (8 * (D + 1) + 5) * (K ^ 3 + 1) ≤ 10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)
      let sTr := z2StepMP2 sIns.out S.iffTrans
        (z2_sigma3 (z2_monToFrege (w :: u :: us))
          (fregeAnd (z2_pcrVarToFrege w) (z2_monToFrege (z2_normMon (u :: us))))
          (z2_monToFrege (z2_normMon (w :: u :: us))))
        (sCong.out.lines.length - 1) (sIns.out.lines.length - 1)
        (sIns.mono (sCong.out.lines.length - 1) _ sCong.last) sIns.last
        S.iffTrans_bd.1 S.iffTrans_bd.2 (z2_sigma3_bd hlhs_cap hmid_cap hrhs_cap) sIns.maxF le_rfl hMσ
      { out := sTr.out, lt := Nat.lt_trans sRec.lt (Nat.lt_trans sCong.lt (Nat.lt_trans sIns.lt sTr.lt)),
        up := by
          have h1 := sRec.up; have h2 := sCong.up; have h3 := sIns.up; have h4 := sTr.up; have hL := S.L_pos
          have hm := Nat.mul_le_mul_right (S.L + 3) (by simp only [List.length_cons] at hD hnw ⊢; omega :
            (z2_normMon (u :: us)).length + 1 ≤ D)
          have hsum : ((u :: us).length + 1) * ((D + 3) * (S.L + 3)) + (D + 3) * (S.L + 3) =
              ((w :: u :: us).length + 1) * ((D + 3) * (S.L + 3)) := by simp only [List.length_cons]; ring
          have hab_eq : D * (S.L + 3) + 3 * (S.L + 3) = (D + 3) * (S.L + 3) := by ring
          omega,
        maxF := sTr.maxF,
        mono := fun i χ hi => sTr.mono i χ (sIns.mono i χ (sCong.mono i χ (sRec.mono i χ hi))), last := sTr.last }

/-- Internal `ExtPC`-to-`EF` bridge helper `Z2MulPre`. -/
structure Z2MulPre {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (S : Z2Schemas) (D K Bline : Nat)
    (w : Fin (2 * (N + m))) (a : List (Fin (2 * (N + m))))
    (as : List (List (Fin (2 * (N + m))))) (b : EFBuilder hyps extDefs) where
  out : EFBuilder hyps extDefs
  lt : b.lines.length < out.lines.length
  up : out.lines.length ≤ b.lines.length + (as.length + 1) * (8 * (S.L + 3)) +
    (S.L + 3) + (S.L + 3) + (a.length + 1) * (S.L + 3)
  maxF : z2_efMaxForm out Bline
  mono : ∀ i χ, b.HasLine i χ → out.HasLine i χ
  iDist : Nat
  lastDist : out.HasLine iDist (fregeIff (fregeAnd (z2_pcrVarToFrege w) (z2_polyToFrege (a :: as)))
    (z2_xor (fregeAnd (z2_pcrVarToFrege w) (z2_monToFrege a))
      (fregeAnd (z2_pcrVarToFrege w) (z2_polyToFrege as))))
  lastIns : out.HasLine (out.lines.length - 1)
    (fregeIff (fregeAnd (z2_pcrVarToFrege w) (z2_monToFrege a)) (z2_monToFrege (z2_insertVar w a)))

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_emitMulVarPre`. -/
def z2_emitMulVarPre (S : Z2Schemas) {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (D K Bline : Nat) (w : Fin (2 * (N + m)))
    (a : List (Fin (2 * (N + m)))) (as : List (List (Fin (2 * (N + m)))))
    (b : EFBuilder hyps extDefs) (hb : z2_efMaxForm b Bline)
    (ha_len : a.length + 1 ≤ D) (has_len : ∀ s ∈ as, s.length ≤ D) (hK : (a :: as).length + 1 ≤ K)
    (hMσ : S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline) :
    Z2MulPre S D K Bline w a as b :=
  have hK1 : 1 ≤ K := by simp only [List.length_cons] at hK; omega
  have hBt := (z2_bt_ge (D := D) hK1).1; let Bt := (8 * (D + 1) + 5) * (K ^ 3 + 1)
  have hw_cap : (z2_pcrVarToFrege w).formSize ≤ 10 * Bt + 20 := by have := z2_pcrVarToFrege_formSize w; omega
  have ha_mon : (z2_monToFrege a).formSize ≤ Bt := le_trans (z2_monSize_of_len D a (by omega)) hBt
  have hAs_poly := z2_polySize_le D K as has_len (by simp only [List.length_cons] at hK; omega)
  have hAAs_poly := z2_polySize_le D K (a :: as)
    (fun s hs => (List.mem_cons.mp hs).elim (fun h => by subst h; omega) (has_len s)) (by omega)
  let sCons := z2_emitPolyCons S D K Bline a as b hb (by omega) has_len
    (by simp only [List.length_cons] at hK; omega) hMσ
  let sUncons := z2StepMP1 sCons.out S.iffSymm
    (z2_sigma2 (z2_xor (z2_monToFrege a) (z2_polyToFrege as)) (z2_polyToFrege (a :: as)))
    (sCons.out.lines.length - 1) sCons.last S.iffSymm_bd.1 S.iffSymm_bd.2
    (z2_sigma2_bd (z2_xor_cap ha_mon hAs_poly) (by omega)) sCons.maxF le_rfl hMσ
  let sDist := z2StepMP1 sUncons.out S.andXor
    (z2_sigma4 (z2_pcrVarToFrege w) (z2_polyToFrege (a :: as)) (z2_monToFrege a) (z2_polyToFrege as))
    (sUncons.out.lines.length - 1) sUncons.last S.andXor_bd.1 S.andXor_bd.2
    (z2_sigma4_bd hw_cap (by omega) (by omega) (by omega)) sUncons.maxF le_rfl hMσ
  let sIns := z2_emitInsertVarMonIff S D K Bline w a sDist.out sDist.maxF ha_len hK1 hMσ
  { out := sIns.out, lt := Nat.lt_trans sCons.lt (Nat.lt_trans sUncons.lt (Nat.lt_trans sDist.lt sIns.lt)),
    up := by
      have h1 := sCons.up; have h2 := sUncons.up; have h3 := sDist.up; have h4 := sIns.up
      have hL := S.L_pos; omega,
    maxF := sIns.maxF, mono := fun i χ hi => sIns.mono i χ (sDist.mono i χ (sUncons.mono i χ (sCons.mono i χ hi))),
    iDist := sDist.out.lines.length - 1,
    lastDist := sIns.mono (sDist.out.lines.length - 1) _ sDist.last, lastIns := sIns.last }

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_emitMulVarPost`. -/
def z2_emitMulVarPost (S : Z2Schemas) {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (D K Bline : Nat) (w : Fin (2 * (N + m)))
    (hD2N : 2 * (N + m) + 1 ≤ D) (a : List (Fin (2 * (N + m))))
    (as : List (List (Fin (2 * (N + m)))))
    (b b1 b2 : EFBuilder hyps extDefs) (hlt1 : b.lines.length < b1.lines.length)
    (hlt2 : b1.lines.length < b2.lines.length)
    (hup1 : b1.lines.length ≤ b.lines.length + (as.length + 1) * (8 * (S.L + 3)) +
      (S.L + 3) + (S.L + 3) + (a.length + 1) * (S.L + 3))
    (hup2 : b2.lines.length ≤ b1.lines.length + (as.length + 1) * ((24 * K * K + 16 * K + D + 16) * (S.L + 3)))
    (hb2 : z2_efMaxForm b2 Bline) (hm1 : ∀ i χ, b.HasLine i χ → b1.HasLine i χ)
    (hm2 : ∀ i χ, b1.HasLine i χ → b2.HasLine i χ) (ha_pw : a.Pairwise (fun u v => u.val < v.val))
    (has_pw : ∀ s ∈ as, s.Pairwise (fun u v => u.val < v.val))
    (ha_len : a.length + 1 ≤ D) (hK : (a :: as).length + 1 ≤ K) (iDist : Nat)
    (hDist : b1.HasLine iDist (fregeIff (fregeAnd (z2_pcrVarToFrege w) (z2_polyToFrege (a :: as)))
      (z2_xor (fregeAnd (z2_pcrVarToFrege w) (z2_monToFrege a))
        (fregeAnd (z2_pcrVarToFrege w) (z2_polyToFrege as)))))
    (hIns : b1.HasLine (b1.lines.length - 1)
      (fregeIff (fregeAnd (z2_pcrVarToFrege w) (z2_monToFrege a)) (z2_monToFrege (z2_insertVar w a))))
    (hRec : b2.HasLine (b2.lines.length - 1)
      (fregeIff (fregeAnd (z2_pcrVarToFrege w) (z2_polyToFrege as)) (z2_polyToFrege (z2_mulVarSorted w as))))
    (hMσ : S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline) :
    Z2StepOut b (((a :: as).length + 1) * ((24 * K * K + 16 * K + D + 16) * (S.L + 3))) Bline
      (fregeIff (fregeAnd (z2_pcrVarToFrege w) (z2_polyToFrege (a :: as)))
        (z2_polyToFrege (z2_mulVarSorted w (a :: as)))) :=
  have hK1 : 1 ≤ K := by simp only [List.length_cons] at hK; omega
  have hBt := (z2_bt_ge (D := D) hK1).1; let Bt := (8 * (D + 1) + 5) * (K ^ 3 + 1); let a' := z2_insertVar w a
  have ha'_len : a'.length ≤ D := by
    have := z2_pairwise_lt_len (z2_insertVar_pairwise w a ha_pw); dsimp only [a']; omega
  have hspec_as := z2_mulVarSorted_spec w as has_pw
  have hmul_len : ∀ s ∈ z2_mulVarSorted w as, s.length ≤ D :=
    fun s hs => by have := z2_pairwise_lt_len (hspec_as.2.1 s hs); omega
  have has_len : ∀ s ∈ as, s.length ≤ D := fun s hs => by have := z2_pairwise_lt_len (has_pw s hs); omega
  have hw_sz := z2_pcrVarToFrege_formSize w
  have ha_mon := le_trans (z2_monSize_of_len D a (by omega)) hBt
  have hAs_poly := z2_polySize_le D K as has_len (by simp only [List.length_cons] at hK; omega)
  have hAAs_poly := z2_polySize_le D K (a :: as)
    (fun s hs => (List.mem_cons.mp hs).elim (fun h => by subst h; omega) (has_len s)) (by omega)
  have ha'_mon := le_trans (z2_monSize_of_len D a' ha'_len) hBt
  have hmul_poly := z2_polySize_le D K _ hmul_len (by have := hspec_as.2.2.1; simp only [List.length_cons] at hK; omega)
  have hsym_res := z2_polySize_le D K _ (fun s hs => (z2_symDiffSorted_mem_len _ _).1 s hs |>.elim
      (fun h1 => List.mem_singleton.mp h1 ▸ ha'_len) (hmul_len s))
    (by have hl := (z2_symDiffSorted_mem_len [a'] (z2_mulVarSorted w as)).2
        have hm := hspec_as.2.2.1
        simp only [List.length_cons, List.length_nil] at hK hl ⊢; omega)
  let sXor := z2StepMP2 b2 S.xorCongrLR
    (z2_sigma4 (fregeAnd (z2_pcrVarToFrege w) (z2_monToFrege a))
      (fregeAnd (z2_pcrVarToFrege w) (z2_polyToFrege as)) (z2_monToFrege a')
      (z2_polyToFrege (z2_mulVarSorted w as)))
    (b1.lines.length - 1) (b2.lines.length - 1) (hm2 (b1.lines.length - 1) _ hIns) hRec
    S.xorCongrLR_bd.1 S.xorCongrLR_bd.2
    (z2_sigma4_bd (by rw [z2_fregeAnd_formSize]; omega) (by rw [z2_fregeAnd_formSize]; omega) (by omega) (by omega))
    hb2 le_rfl hMσ
  let iXor := sXor.out.lines.length - 1
  let sSym := z2_emitSymDiffIff S D K Bline [a'] (z2_mulVarSorted w as) sXor.out sXor.maxF
    (fun s hs => List.mem_singleton.mp hs ▸ ha'_len) hmul_len
    (by have := hspec_as.2.2.1; simp only [List.length_cons, List.length_nil] at hK ⊢; omega) hMσ
  let iSym := sSym.out.lines.length - 1
  have hWa_cap : (z2_xor (fregeAnd (z2_pcrVarToFrege w) (z2_monToFrege a))
      (fregeAnd (z2_pcrVarToFrege w) (z2_polyToFrege as))).formSize ≤ 10 * Bt + 20 := by
    rw [z2_xor_formSize, z2_fregeAnd_formSize, z2_fregeAnd_formSize]; omega
  let sTr1 := z2StepMP2 sSym.out S.iffTrans
    (z2_sigma3 (fregeAnd (z2_pcrVarToFrege w) (z2_polyToFrege (a :: as)))
      (z2_xor (fregeAnd (z2_pcrVarToFrege w) (z2_monToFrege a))
        (fregeAnd (z2_pcrVarToFrege w) (z2_polyToFrege as)))
      (z2_xor (z2_monToFrege a') (z2_polyToFrege (z2_mulVarSorted w as))))
    iDist iXor (sSym.mono iDist _ (sXor.mono iDist _ (hm2 iDist _ hDist))) (sSym.mono iXor _ sXor.last)
    S.iffTrans_bd.1 S.iffTrans_bd.2
    (z2_sigma3_bd (by rw [z2_fregeAnd_formSize]; omega) hWa_cap (z2_xor_cap ha'_mon hmul_poly))
    sSym.maxF le_rfl hMσ
  have heq_line :
      sTr1.out.HasLine iSym (fregeIff (z2_xor (z2_polyToFrege [a']) (z2_polyToFrege (z2_mulVarSorted w as)))
        (z2_polyToFrege (z2_symDiffSorted [a'] (z2_mulVarSorted w as)))) =
      sTr1.out.HasLine iSym (fregeIff (z2_xor (z2_monToFrege a') (z2_polyToFrege (z2_mulVarSorted w as)))
        (z2_polyToFrege (z2_symDiffSorted [a'] (z2_mulVarSorted w as)))) :=
    congrArg (fun f => sTr1.out.HasLine iSym (fregeIff (z2_xor f (z2_polyToFrege (z2_mulVarSorted w as)))
      (z2_polyToFrege (z2_symDiffSorted [a'] (z2_mulVarSorted w as))))) (z2_polyToFrege_singleton a')
  let sTr2 := z2StepMP2 sTr1.out S.iffTrans
    (z2_sigma3 (fregeAnd (z2_pcrVarToFrege w) (z2_polyToFrege (a :: as)))
      (z2_xor (z2_monToFrege a') (z2_polyToFrege (z2_mulVarSorted w as)))
      (z2_polyToFrege (z2_symDiffSorted [a'] (z2_mulVarSorted w as))))
    (sTr1.out.lines.length - 1) iSym sTr1.last (heq_line.mp (sTr1.mono iSym _ sSym.last))
    S.iffTrans_bd.1 S.iffTrans_bd.2
    (z2_sigma3_bd (by rw [z2_fregeAnd_formSize]; omega) (z2_xor_cap ha'_mon hmul_poly) (by omega))
    sTr1.maxF le_rfl hMσ
  { out := sTr2.out,
    lt := Nat.lt_trans hlt1 (Nat.lt_trans hlt2 (Nat.lt_trans sXor.lt (Nat.lt_trans sSym.lt
      (Nat.lt_trans sTr1.lt sTr2.lt)))),
    up := by
      have h1 := sXor.up; have h2 := sSym.up; have h3 := sTr1.up; have h4 := sTr2.up
      have hm1_b := Nat.mul_le_mul_right (8 * (S.L + 3)) (by simp only [List.length_cons] at hK; omega :
        as.length + 1 ≤ K)
      have hm4_b := Nat.mul_le_mul_right (S.L + 3) ha_len
      have hm7_b := Nat.mul_le_mul_right ((24 * K + 8) * (S.L + 3)) (by
        have := hspec_as.2.2.1; simp only [List.length_cons, List.length_nil] at hK ⊢; omega :
        [a'].length + (z2_mulVarSorted w as).length + 1 ≤ K)
      have hstep_le : K * (8 * (S.L + 3)) + (S.L + 3) + (S.L + 3) + D * (S.L + 3) + (S.L + 3) +
          K * ((24 * K + 8) * (S.L + 3)) + (S.L + 3) + (S.L + 3) ≤
          (24 * K * K + 16 * K + D + 16) * (S.L + 3) := by
        have hst : K * (8 * (S.L + 3)) + (S.L + 3) + (S.L + 3) + D * (S.L + 3) + (S.L + 3) +
            K * ((24 * K + 8) * (S.L + 3)) + (S.L + 3) + (S.L + 3) =
            (24 * K * K + 16 * K + D + 5) * (S.L + 3) := by ring
        rw [hst]; exact Nat.mul_le_mul_right _ (by omega)
      have htot : (as.length + 1) * ((24 * K * K + 16 * K + D + 16) * (S.L + 3)) +
          (24 * K * K + 16 * K + D + 16) * (S.L + 3) =
          ((a :: as).length + 1) * ((24 * K * K + 16 * K + D + 16) * (S.L + 3)) := by
        simp only [List.length_cons]; ring
      omega,
    maxF := sTr2.maxF,
    mono := fun i χ hi => sTr2.mono i χ (sTr1.mono i χ (sSym.mono i χ (sXor.mono i χ (hm2 i _ (hm1 i _ hi))))),
    last := by
      rw [show z2_mulVarSorted w (a :: as) = z2_symDiffSorted [a'] (z2_mulVarSorted w as) from rfl]
      exact sTr2.last }

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_emitMulVarIff`. -/
def z2_emitMulVarIff (S : Z2Schemas) {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (D K Bline : Nat) (w : Fin (2 * (N + m)))
    (hD2N : 2 * (N + m) + 1 ≤ D) :
    ∀ (ms : List (List (Fin (2 * (N + m))))) (b : EFBuilder hyps extDefs),
      z2_efMaxForm b Bline → (∀ s ∈ ms, s.Pairwise (fun u v => u.val < v.val)) → ms.length + 1 ≤ K →
      S.M * (1 + (10 * ((8 * (D + 1) + 5) * (K ^ 3 + 1)) + 20)) ≤ Bline →
      Z2StepOut b ((ms.length + 1) * ((24 * K * K + 16 * K + D + 16) * (S.L + 3))) Bline
        (fregeIff (fregeAnd (z2_pcrVarToFrege w) (z2_polyToFrege ms)) (z2_polyToFrege (z2_mulVarSorted w ms)))
  | [], b, hb, _, hK, hMσ =>
      have hBt := (z2_bt_ge (D := D) hK).1
      z2StepCast (z2StepSch b S.andBot (z2_sigma1 (z2_pcrVarToFrege w)) S.andBot_bd.1 S.andBot_bd.2
          (z2_sigma1_bd (by have := z2_pcrVarToFrege_formSize w; omega)) hb le_rfl hMσ)
        (by have h1 : S.L ≤ 8 * (S.L + 3) := by omega
            have h2 := Nat.mul_le_mul_right (S.L + 3) (by omega : 8 ≤ 24 * K * K + 16 * K + D + 16)
            simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega)
        (by simp only [z2_polyToFrege_nil, z2_mulVarSorted, substFormula, fregeIff, fregeAnd,
              FregeFormula.neg, z2_sigma1])
  | a :: as, b, hb, hms, hK, hMσ =>
      have ha_pw := hms a List.mem_cons_self
      have has_pw : ∀ s ∈ as, s.Pairwise (fun u v => u.val < v.val) := fun s hs => hms s (List.mem_cons_of_mem _ hs)
      have ha_len : a.length + 1 ≤ D := by have := z2_pairwise_lt_len ha_pw; omega
      have has_len : ∀ s ∈ as, s.length ≤ D := fun s hs => by have := z2_pairwise_lt_len (has_pw s hs); omega
      match z2_emitMulVarPre S D K Bline w a as b hb ha_len has_len hK hMσ with
      | ⟨b1, hlt1, hup1, hmax1, hmono1, iDist, hDist, hIns⟩ =>
        match z2_emitMulVarIff (N := N) (m := m) (hyps := hyps) (extDefs := extDefs)
            S D K Bline w hD2N as b1 hmax1 has_pw (by simp only [List.length_cons] at hK; omega) hMσ with
        | ⟨b2, hlt2, hup2, hmax2, hmono2, hRec⟩ =>
          z2_emitMulVarPost S D K Bline w hD2N a as b b1 b2 hlt1 hlt2 hup1 hup2 hmax2 hmono1 hmono2
            ha_pw has_pw ha_len hK iDist hDist hIns hRec hMσ


/-- Internal `ExtPC`-to-`EF` bridge helper `z2_polyToFrege_pair`. -/
theorem z2_polyToFrege_pair {N : Nat} (m1 m2 : List (Fin (2 * N))) :
    z2_polyToFrege [m1, m2] = z2_xor (z2_monToFrege m1) (z2_monToFrege m2) := by
  unfold z2_polyToFrege z2_xtreeAlt z2_evensOdds; dsimp; unfold z2_xtreeAlt; rfl

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_polyToFrege_triple`. -/
theorem z2_polyToFrege_triple {N : Nat} (m1 m2 m3 : List (Fin (2 * N))) :
    z2_polyToFrege [m1, m2, m3] =
      z2_xor (z2_xor (z2_monToFrege m1) (z2_monToFrege m3)) (z2_monToFrege m2) := by
  unfold z2_polyToFrege z2_xtreeAlt z2_evensOdds; dsimp
  unfold z2_xtreeAlt z2_evensOdds; dsimp; unfold z2_xtreeAlt; rfl

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_pcrVar_inj`. -/
theorem z2_pcrVar_inj {N : Nat} {v1 v2 : Fin N} {s1 s2 : Bool}
    (h : PNP.AlgebraicProofCore.pcrVar v1 s1 = PNP.AlgebraicProofCore.pcrVar v2 s2) :
    v1 = v2 ∧ s1 = s2 := by
  have hv := congrArg Fin.val h
  dsimp only [PNP.AlgebraicProofCore.pcrVar] at hv
  cases s1 <;> cases s2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hv
  · exact ⟨Fin.ext (by omega), rfl⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega), rfl⟩

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_pcrVar_lt_ext`. -/
theorem z2_pcrVar_lt_ext {N : Nat} {v z : Fin N} (s : Bool) (h : v.val < z.val) :
    (PNP.AlgebraicProofCore.pcrVar v s).val < (PNP.AlgebraicProofCore.pcrVar z true).val := by
  dsimp only [PNP.AlgebraicProofCore.pcrVar]; cases s <;> simp <;> omega

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_pcrVarToFrege_pcrVar`. -/
theorem z2_pcrVarToFrege_pcrVar {N : Nat} (v : Fin N) (s : Bool) :
    z2_pcrVarToFrege (PNP.AlgebraicProofCore.pcrVar v s) = litToFrege ⟨v, s⟩ := by
  dsimp only [z2_pcrVarToFrege, litToFrege]
  rw [PNP.AlgebraicProofCore.pcrPol_pcrVar, PNP.AlgebraicProofCore.pcrUnvar_pcrVar]

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_canon_of_evalEq`. -/
theorem z2_canon_of_evalEq {N : Nat} (p : SparsePoly (ZMod 2) N)
    (tgt : List (List (Fin N))) (hsort : tgt.Pairwise (fun u v => z2_degLexLt u v = true))
    (hm : ∀ s ∈ tgt, s.Pairwise (fun a b => a.val < b.val))
    (heq : ∀ x : Fin N → Bool,
      MvPolynomial.eval (fun v => if x v then (1 : ZMod 2) else 0)
        (PNP.PolynomialCalculusPHP.sparsePolyToMvPoly p) =
      if z2_evalTerms tgt x then 1 else 0) :
    z2_canonTerms p = tgt := by
  have hcs := z2_canonTerms_sorted p
  apply z2_eq_of_evalTerms_eq _ _ hcs.1 hsort hcs.2.1 hm
  intro x
  have hc := (z2_evalTerms_canonTerms p x).symm.trans (heq x)
  cases h1 : z2_evalTerms (z2_canonTerms p) x <;> cases h2 : z2_evalTerms tgt x <;>
    simp_all only [↓reduceIte, Bool.false_eq_true]
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_erDefToFrege`. -/
def z2_erDefToFrege {N : Nat} (d : ERExtDef N) : FregeFormula N :=
  fregeAnd (litToFrege d.lit1) (litToFrege d.lit2)

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_erDefToFrege_formSize`. -/
theorem z2_erDefToFrege_formSize {N : Nat} (d : ERExtDef N) :
    (z2_erDefToFrege d).formSize ≤ 11 := by
  dsimp only [z2_erDefToFrege, fregeAnd, FregeFormula.neg, litToFrege]
  cases d.lit1.sign <;> cases d.lit2.sign <;> simp [FregeFormula.formSize]

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_erDefsValid_toFrege`. -/
theorem z2_erDefsValid_toFrege (n k : Nat) :
    ∀ (idx : Nat) (defs : List (ERExtDef (n + k))),
      erExtDefsValid n k idx defs = true → extDefsValid n k idx (defs.map z2_erDefToFrege) = true
  | _, [], _ => rfl
  | idx, d :: rest, hv => by
      simp only [erExtDefsValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hlit : ∀ l : Lit (n + k), l.var.val < n + idx →
          formulaUsesVarsLt (n + idx) (litToFrege l) = true := fun l hl => by
        cases hls : l.sign <;> simp [litToFrege, hls, FregeFormula.neg, formulaUsesVarsLt, hl]
      simp only [List.map_cons, extDefsValid, Bool.and_eq_true, z2_erDefToFrege, fregeAnd,
        FregeFormula.neg, formulaUsesVarsLt, Bool.and_true]
      exact ⟨⟨hlit d.lit1 hv.1.1, hlit d.lit2 hv.1.2⟩,
        z2_erDefsValid_toFrege n k (idx + 1) rest hv.2⟩

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_erExtDefs_lt`. -/
theorem z2_erExtDefs_lt (n k : Nat) :
    ∀ (idx : Nat) (defs : List (ERExtDef (n + k))),
      erExtDefsValid n k idx defs = true →
      ∀ j < defs.length, ∀ h : j < defs.length,
        (defs[j]'h).lit1.var.val < n + idx + j ∧ (defs[j]'h).lit2.var.val < n + idx + j
  | _, [], _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | idx, d :: rest, hv, 0, _, _ => by
      simp only [erExtDefsValid, Bool.and_eq_true, decide_eq_true_eq] at hv; simpa using hv.1
  | idx, _ :: rest, hv, j + 1, hj, h => by
      simp only [erExtDefsValid, Bool.and_eq_true] at hv
      have ih := z2_erExtDefs_lt n k (idx + 1) rest hv.2 j (by simpa using hj) (by simpa using hj)
      dsimp only [List.getElem_cons_succ]; exact ⟨by omega, by omega⟩

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_clauseToFrege_lift`. -/
theorem z2_clauseToFrege_lift {n m : Nat} :
    ∀ c : Clause n, liftFormula m (clauseToFrege c) =
      clauseToFrege (PNP.ExtendedResAndPR.liftClause m c)
  | [] => rfl
  | l :: ls => by
      have hl : liftFormula m (litToFrege l) =
          litToFrege (PNP.ExtendedResAndPR.liftLit m l) := by
        cases hls : l.sign <;>
          simp [litToFrege, PNP.ExtendedResAndPR.liftLit, hls, FregeFormula.neg, liftFormula]
      simp only [clauseToFrege, PNP.ExtendedResAndPR.liftClause, List.map_cons, liftFormula,
        FregeFormula.neg, hl, z2_clauseToFrege_lift ls]

/-- Internal `ExtPC`-to-`EF` bridge helper `z2StepMP`. -/
def z2StepMP {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : z2_efMaxForm b B) (i j : Nat) {φ ψ : FregeFormula (N + m)}
    (hi : b.HasLine i φ) (hj : b.HasLine j (φ.imp ψ)) (hfs : ψ.formSize ≤ B) :
    Z2StepOut b 1 B ψ :=
  z2StepPushRaw b hb (.mp i j)
    (by simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hi.1, hj.1, hj.2, hi.2,
      beq_self_eq_true, and_self])
    (by simp only [EFStep.formula, hj.2]) hfs

/-- Internal `ExtPC`-to-`EF` bridge helper `z2StepHyp`. -/
def z2StepHyp {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : z2_efMaxForm b B) (φ : FregeFormula N) (hφ : φ ∈ hyps)
    (hfs : (liftFormula m φ).formSize ≤ B) : Z2StepOut b 1 B (liftFormula m φ) :=
  z2StepPushRaw b hb (.hyp φ) (decide_eq_true hφ) rfl hfs

/-- Internal `ExtPC`-to-`EF` bridge helper `z2StepExt`. -/
def z2StepExt {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : z2_efMaxForm b B) (hext : extDefs.length = m) (i : Nat) (hi : i < m)
    (fwd : Bool) (hfs : (if fwd then (FregeFormula.var ⟨N + i, by omega⟩).imp
      (extDefs.getD i .falsum) else (extDefs.getD i .falsum).imp
      (FregeFormula.var ⟨N + i, by omega⟩)).formSize ≤ B) :
    Z2StepOut b 1 B (if fwd then (FregeFormula.var ⟨N + i, by omega⟩).imp (extDefs.getD i .falsum)
      else (extDefs.getD i .falsum).imp (FregeFormula.var ⟨N + i, by omega⟩)) :=
  if hf : fwd = true then
    z2StepPushRaw b hb (.extFwd i)
      (by simp only [EFStep.isValid, hext, Bool.and_self, decide_eq_true_eq]; exact hi)
      (by simp only [EFStep.formula, hi, ↓reduceDIte, hf, ↓reduceIte])
      (by simpa only [hf, ↓reduceIte] using hfs)
  else
    have hff : fwd = false := Bool.eq_false_iff.mpr hf
    z2StepPushRaw b hb (.extBwd i)
      (by simp only [EFStep.isValid, hext, Bool.and_self, decide_eq_true_eq]; exact hi)
      (by simp only [EFStep.formula, hi, ↓reduceDIte, hff, Bool.false_eq_true, ↓reduceIte])
      (by simpa only [hff, Bool.false_eq_true, ↓reduceIte] using hfs)

/-- Internal `ExtPC`-to-`EF` bridge helper `z2StepAxK`. -/
def z2StepAxK {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : z2_efMaxForm b B) (φ ψ : FregeFormula (N + m))
    (hfs : (φ.imp (ψ.imp φ)).formSize ≤ B) : Z2StepOut b 1 B (φ.imp (ψ.imp φ)) :=
  z2StepPushRaw b hb (.axK φ ψ) rfl rfl hfs

/-- Internal `ExtPC`-to-`EF` bridge helper `z2StepAxS`. -/
def z2StepAxS {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : z2_efMaxForm b B) (φ ψ χ : FregeFormula (N + m))
    (hfs : ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).formSize ≤ B) :
    Z2StepOut b 1 B ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))) :=
  z2StepPushRaw b hb (.axS φ ψ χ) rfl rfl hfs

/-- Internal `ExtPC`-to-`EF` bridge helper `z2_erFlip`. -/
def z2_erFlip {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : z2_efMaxForm b B) (P Q R : FregeFormula (N + m))
    (iPQ : Nat) (hPQ : b.HasLine iPQ (P.imp (Q.imp R))) (iQ : Nat) (hQ : b.HasLine iQ Q)
    (hP : 3 * P.formSize + 2 * Q.formSize + 2 * R.formSize + 10 ≤ B) : Z2StepOut b 5 B (P.imp R) :=
  have hfs1 : (Q.imp (P.imp Q)).formSize ≤ B := by simp only [FregeFormula.formSize]; omega
  have hfs2 : (P.imp Q).formSize ≤ B := by simp only [FregeFormula.formSize]; omega
  have hfs3 : ((P.imp (Q.imp R)).imp ((P.imp Q).imp (P.imp R))).formSize ≤ B := by
    simp only [FregeFormula.formSize]; omega
  have hfs4 : ((P.imp Q).imp (P.imp R)).formSize ≤ B := by simp only [FregeFormula.formSize]; omega
  have hfs5 : (P.imp R).formSize ≤ B := by simp only [FregeFormula.formSize]; omega
  let s1 := z2StepAxK b hb Q P hfs1
  let s2 := z2StepMP s1.out s1.maxF iQ (s1.out.lines.length - 1) (s1.mono iQ _ hQ) s1.last hfs2
  let s3 := z2StepAxS s2.out s2.maxF P Q R hfs3
  let s4 := z2StepMP s3.out s3.maxF iPQ (s3.out.lines.length - 1)
    (s3.mono iPQ _ (s2.mono iPQ _ (s1.mono iPQ _ hPQ))) s3.last hfs4
  let s5 := z2StepMP s4.out s4.maxF (s2.out.lines.length - 1) (s4.out.lines.length - 1)
    (s4.mono _ _ (s3.mono _ _ s2.last)) s4.last hfs5
  { out := s5.out, lt := Nat.lt_trans s1.lt (Nat.lt_trans s2.lt (Nat.lt_trans s3.lt
      (Nat.lt_trans s4.lt s5.lt))),
    up := by have := s1.up; have := s2.up; have := s3.up; have := s4.up; have := s5.up; omega,
    maxF := s5.maxF,
    mono := fun i χ hi => s5.mono i χ (s4.mono i χ (s3.mono i χ (s2.mono i χ (s1.mono i χ hi)))),
    last := s5.last }


end PNP.ExtendedPolynomialCalculus
