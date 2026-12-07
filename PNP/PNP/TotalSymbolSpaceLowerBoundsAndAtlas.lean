/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BlackboardFregeSpaceCore
import PNP.EstebanToranStrahlerTreeSpace
import PNP.ConstantFormulaSpaceFregeAndAC0
import PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
import PNP.GalesiKolodziejczykThapenPCRSpace
import PNP.GalesiPudlakThapenCPSpace
import PNP.BlackboardSpaceSimulations
import PNP.AC0FregeTseitinSeparations
import PNP.AC0FregePHPLowerBound

/-!
# Total Symbol Space Lower Bounds, Conjunction-Packing Tradeoffs, and Proof-Space Atlas

This module closes the propositional proof-space complexity development with total symbol space
lower bounds, conjunction-packing formula-space vs. symbol-space tradeoffs, and a unified master
synthesis across all propositional proof systems in `PNP`:

1. **Minimal Unsatisfiability & Mandatory Clause Downloads (`Section 1`):**
   - `ClauseEssential`, `MinimallyUnsat`, clause-encoding injectivity (`clauseToBalBForm_inj`,
     `clauseToPForm_inj`), clause-size lower bounds (`length_le_bSize_clauseToBalBForm`,
     `length_le_ac02Size_clauseToAC02`), and `minimallyUnsat_must_download_all_clauses`, proving
     that every blackboard refutation of a minimally unsatisfiable CNF in Frege, Extended Frege,
     or `AC⁰`-Frege must download every clause via `.hyp`, forcing
     `c.length ≤ totalSymbolSpace` for every clause `c` and `(dedupLits cnf).length ≤ stepTime`.
2. **Minimal Unsatisfiability of PHP & Linear/Quadratic Symbol-Space Bounds (`Section 2`):**
   - `phpCNF_nodup` and `phpCNF_minimally_unsat` establishing that deleting any totality or
     injectivity clause from `phpCNF n` yields a satisfiable formula, together with
     `linear_totalSpace_of_high_clause_width_or_sensitivity` yielding linear `n ≤ totalSymbolSpace`
     and `(phpCNF n).length ≤ stepTime` lower bounds across Frege, EF, and `AC⁰`-Frege alongside
     the quadratic `(w - k) ^ 2 / 8` Resolution total-space lower bound on `expanderTseitin3CNF`.
3. **Conjunction-Packing Formula-Space vs. Total-Symbol-Space Tradeoff (`Section 3`):**
   - `frege_conjunction_packing_quadratic_total_space` contrasting the `≤ 5` constant formula-space
     collapse (`Frege`, `EF`, and `AC⁰_d → AC⁰_{d+1}` depth-bump with quadratic `5 * S^2 + 5 * S + 5`
     symbol-space overhead) against linear `Ω(n)` PHP symbol-space barriers, quadratic `Ω(n^2)`
     simultaneous totality conjunctions, and quadratic `Ω(m^2)` Resolution symbol-space barriers on
     narrow Tseitin expanders.
4. **Propositional Proof-Space Complexity Grand Atlas (`Section 4`):**
   - `propositional_proof_space_grand_atlas` synthesizing all seven space separations, simulations,
     Strahler characterizations, `AC⁰` vs. `AC⁰[2]` exponential gaps, constant-formula-space
     completeness theorems, and total-symbol-space lower bounds.

## Prior-Art Attribution

Propositional Resolution clause space and tree-like Resolution space bounds were formalized
independently in `cslib-community/cslib-frontier` (`TreeLikeSpace.lean` and related modules). Our
development extends blackboard proof-space mechanization to minimal-unsatisfiability clause-download
lower bounds, constant-formula-space vs. total-symbol-space tradeoffs across Frege, Extended Frege,
`AC⁰`-Frege, Cutting Planes, Polynomial Calculus Resolution, and Resolution.

## References

- Michael Alekhnovich, Eli Ben-Sasson, Alexander Razborov, and Avi Wigderson (2002), *Space
  complexity in propositional calculus*, SIAM J. Comput. 31(4), 1184–1211.
- Eli Ben-Sasson and Jakob Nordström (2008), *Short proofs may be spacious: an optimal separation of
  space and length in resolution*, FOCS 2008, 709–718.
- Juan Luis Esteban and Jacobo Torán (2001), *Space bounds for resolution*,
  Inform. and Comput. 171(1), 84–97.
- Nicola Galesi, Leszek Kołodziejczyk, and Neil Thapen (2019), *Polynomial calculus space and
  resolution width*, FOCS 2019.
- Nicola Galesi, Pavel Pudlák, and Neil Thapen (2020), *Space and length in cutting planes*,
  CCC 2015 (LIPIcs 33:433–447) / Theory of Computing 13(1):1–25, 2017.
-/

namespace PNP.TotalSymbolSpaceLowerBoundsAndAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.ExtendedAndSubstitutionFrege
open PNP.AC02FregeWRPBarrier
open PNP.ParisWilkieAC0FregeIndependence hiding instDecEqAC02FormulaCF
open PNP.BlackboardProofSpaceCore
open PNP.BlackboardFregeSpaceCore
open PNP.EstebanToranStrahlerTreeSpace
open PNP.ConstantFormulaSpaceFregeAndAC0
open PNP.BlackboardSpaceSimulations
open PNP.GalesiPudlakThapenCPSpace
open PNP.GalesiKolodziejczykThapenPCRSpace
open PNP.ABSRWGenerator
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC0FregeTseitinCore
open PNP.AC0FregeTseitinSeparations
open PNP.AC0FregePHPLowerBound

/-! ## Section 1: Minimal Unsatisfiability and Mandatory Clause Downloads -/

private def orLeaves : BForm → List BForm
  | .or φ ψ => orLeaves φ ++ orLeaves ψ
  | φ => [φ]

private theorem orLeaves_length_le_bSize : ∀ φ : BForm, (orLeaves φ).length ≤ φ.bSize
  | .var _ => by simp [orLeaves, BForm.bSize]
  | .bot => by simp [orLeaves, BForm.bSize]
  | .top => by simp [orLeaves, BForm.bSize]
  | .neg φ => by
      have hpos : 1 ≤ (BForm.neg φ).bSize := BForm.bSize_pos _
      simpa [orLeaves] using hpos
  | .and φ ψ => by
      have hpos : 1 ≤ (BForm.and φ ψ).bSize := BForm.bSize_pos _
      simpa [orLeaves] using hpos
  | .or φ ψ => by
      have h1 := orLeaves_length_le_bSize φ
      have h2 := orLeaves_length_le_bSize ψ
      simp only [orLeaves, List.length_append, BForm.bSize]
      omega
  | .imp φ ψ => by
      have hpos : 1 ≤ (BForm.imp φ ψ).bSize := BForm.bSize_pos _
      simpa [orLeaves] using hpos

private theorem orLeaves_balOr_aux :
    ∀ (k : Nat) (xs : List BForm),
      xs.length ≤ k →
      xs ≠ [] →
      (∀ φ ∈ xs, match φ with | .or _ _ => False | _ => True) →
      orLeaves (balOr xs) = xs
  | 0, xs, hk, hne, _ => by
      have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
      omega
  | k + 1, xs, hk, hne, hleaf => by
      match xs with
      | [] => exact absurd rfl hne
      | [φ] =>
          have h := hleaf φ (List.mem_cons_self)
          rw [balOr]
          cases φ with
          | or _ _ => exact False.elim h
          | _ => rfl
      | φ :: ψ :: rest =>
          let half := (φ :: ψ :: rest).length / 2
          have hlen_le : (φ :: ψ :: rest).length ≤ k + 1 := hk
          have hlen_ge : 2 ≤ (φ :: ψ :: rest).length := by simp
          have hhalf_pos : 0 < half := by
            dsimp only [half]
            omega
          have hhalf_lt : half < (φ :: ψ :: rest).length := by
            dsimp only [half]
            omega
          have htake_len : ((φ :: ψ :: rest).take half).length ≤ k := by
            rw [List.length_take_of_le (Nat.le_of_lt hhalf_lt)]
            dsimp only [half]
            omega
          have hdrop_len : ((φ :: ψ :: rest).drop half).length ≤ k := by
            rw [List.length_drop]
            dsimp only [half]
            omega
          have htake_ne : (φ :: ψ :: rest).take half ≠ [] := by
            intro heq
            have h0 := congrArg List.length heq
            rw [List.length_take_of_le (Nat.le_of_lt hhalf_lt), List.length_nil] at h0
            omega
          have hdrop_ne : (φ :: ψ :: rest).drop half ≠ [] := by
            intro heq
            have h0 := congrArg List.length heq
            rw [List.length_drop, List.length_nil] at h0
            omega
          have htake_leaf :
              ∀ x ∈ (φ :: ψ :: rest).take half, match x with | .or _ _ => False | _ => True :=
            fun x hx => hleaf x (List.mem_of_mem_take hx)
          have hdrop_leaf :
              ∀ x ∈ (φ :: ψ :: rest).drop half, match x with | .or _ _ => False | _ => True :=
            fun x hx => hleaf x (List.mem_of_mem_drop hx)
          have ih1 := orLeaves_balOr_aux k ((φ :: ψ :: rest).take half)
            htake_len htake_ne htake_leaf
          have ih2 := orLeaves_balOr_aux k ((φ :: ψ :: rest).drop half)
            hdrop_len hdrop_ne hdrop_leaf
          rw [balOr]
          dsimp only [orLeaves]
          rw [ih1, ih2, List.take_append_drop]

private theorem litToBForm_inj {n : Nat} {l₁ l₂ : Lit n}
    (h : litToBForm l₁ = litToBForm l₂) : l₁ = l₂ := by
  cases l₁ with
  | mk v₁ s₁ =>
      cases l₂ with
      | mk v₂ s₂ =>
          cases s₁ <;> cases s₂ <;> simp only [litToBForm] at h
          · have hv := BForm.neg.inj h
            have hv' := BForm.var.inj hv
            exact congrArg (fun k => ({ var := k, sign := false } : Lit n)) (Fin.ext hv')
          · cases h
          · cases h
          · have hv' := BForm.var.inj h
            exact congrArg (fun k => ({ var := k, sign := true } : Lit n)) (Fin.ext hv')

private theorem litToPForm_inj {n : Nat} {l₁ l₂ : Lit n}
    (h : litToPForm l₁ = litToPForm l₂) : l₁ = l₂ := by
  cases l₁ with
  | mk v₁ s₁ =>
      cases l₂ with
      | mk v₂ s₂ =>
          cases s₁ <;> cases s₂ <;> simp only [litToPForm, PForm.neg] at h
          · have hpair := PForm.imp.inj h
            have hv' := PForm.var.inj hpair.1
            exact congrArg (fun k => ({ var := k, sign := false } : Lit n)) (Fin.ext hv')
          · cases h
          · cases h
          · have hv' := PForm.var.inj h
            exact congrArg (fun k => ({ var := k, sign := true } : Lit n)) (Fin.ext hv')

/-- Injectivity of the balanced `BForm` clause encoding `clauseToBalBForm`. -/
theorem clauseToBalBForm_inj {n : Nat} {c₁ c₂ : Clause n}
    (h : clauseToBalBForm c₁ = clauseToBalBForm c₂) : c₁ = c₂ := by
  have hleaves : ∀ (c : Clause n) (φ : BForm),
      φ ∈ c.map litToBForm → match φ with | .or _ _ => False | _ => True := by
    intro c φ hφ
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hφ
    dsimp only [litToBForm]
    cases l.sign <;> trivial
  cases c₁ with
  | nil =>
      cases c₂ with
      | nil => rfl
      | cons l₂ ls₂ =>
          have hl := congrArg orLeaves h
          have h1 : orLeaves (clauseToBalBForm ([] : Clause n)) = [.bot] := by
            simp [clauseToBalBForm, balOr, orLeaves]
          have hne : ((l₂ :: ls₂).map litToBForm) ≠ [] := by simp
          have h2 :
              orLeaves (clauseToBalBForm (l₂ :: ls₂)) = (l₂ :: ls₂).map litToBForm :=
            orLeaves_balOr_aux ((l₂ :: ls₂).map litToBForm).length _
              (Nat.le_refl _) hne (hleaves (l₂ :: ls₂))
          rw [h1, h2, List.map_cons] at hl
          have hhead : BForm.bot = litToBForm l₂ := (List.cons.inj hl).1
          cases hsign : l₂.sign <;> simp [litToBForm, hsign] at hhead
  | cons l₁ ls₁ =>
      cases c₂ with
      | nil =>
          have hl := congrArg orLeaves h
          have h1 :
              orLeaves (clauseToBalBForm (l₁ :: ls₁)) = (l₁ :: ls₁).map litToBForm :=
            orLeaves_balOr_aux ((l₁ :: ls₁).map litToBForm).length _
              (Nat.le_refl _) (by simp) (hleaves (l₁ :: ls₁))
          have h2 : orLeaves (clauseToBalBForm ([] : Clause n)) = [.bot] := by
            simp [clauseToBalBForm, balOr, orLeaves]
          rw [h1, h2, List.map_cons] at hl
          have hhead : litToBForm l₁ = BForm.bot := (List.cons.inj hl).1
          cases hsign : l₁.sign <;> simp [litToBForm, hsign] at hhead
      | cons l₂ ls₂ =>
          have hl := congrArg orLeaves h
          have h1 := orLeaves_balOr_aux ((l₁ :: ls₁).map litToBForm).length _
            (Nat.le_refl _) (by simp) (hleaves (l₁ :: ls₁))
          have h2 := orLeaves_balOr_aux ((l₂ :: ls₂).map litToBForm).length _
            (Nat.le_refl _) (by simp) (hleaves (l₂ :: ls₂))
          dsimp only [clauseToBalBForm] at hl
          rw [h1, h2] at hl
          exact List.map_injective_iff.mpr (fun _ _ hx => litToBForm_inj hx) hl

/-- Every clause `c` satisfies `c.length ≤ (clauseToBalBForm c).bSize`. -/
theorem length_le_bSize_clauseToBalBForm {n : Nat} (c : Clause n) :
    c.length ≤ (clauseToBalBForm c).bSize := by
  cases c with
  | nil => simp [clauseToBalBForm, balOr, BForm.bSize]
  | cons l ls =>
      have hleaves : ∀ φ ∈ (l :: ls).map litToBForm,
          match φ with | .or _ _ => False | _ => True := by
        intro φ hφ
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hφ
        dsimp only [litToBForm]
        cases x.sign <;> trivial
      have hrec := orLeaves_balOr_aux ((l :: ls).map litToBForm).length _
        (Nat.le_refl _) (by simp) hleaves
      have hlen : (l :: ls).length = (orLeaves (clauseToBalBForm (l :: ls))).length := by
        dsimp only [clauseToBalBForm]
        rw [hrec, List.length_map]
      rw [hlen]
      exact orLeaves_length_le_bSize _

/-- Injectivity of the implicational `PForm` clause encoding `clauseToPForm`. -/
theorem clauseToPForm_inj {n : Nat} {c₁ c₂ : Clause n}
    (h : clauseToPForm c₁ = clauseToPForm c₂) : c₁ = c₂ := by
  induction c₁ generalizing c₂ with
  | nil =>
      cases c₂ with
      | nil => rfl
      | cons l₂ ls₂ => cases h
  | cons l₁ ls₁ ih =>
      cases c₂ with
      | nil => cases h
      | cons l₂ ls₂ =>
          dsimp only [clauseToPForm, PForm.or, PForm.neg] at h
          obtain ⟨hneg, htail⟩ := PForm.imp.inj h
          obtain ⟨hlit, _⟩ := PForm.imp.inj hneg
          exact congrArg₂ List.cons (litToPForm_inj hlit) (ih htail)

private theorem length_le_ac02SumSize {n : Nat} :
    ∀ fs : List (AC02Formula n), fs.length ≤ AC02Formula.size.sumSize fs
  | [] => Nat.zero_le _
  | f :: fs => by
      have ih := length_le_ac02SumSize fs
      have hpos : 1 ≤ f.size := by
        cases f <;> simp [AC02Formula.size]
      simp only [List.length_cons, AC02Formula.size.sumSize]
      omega

/-- Every clause `c` satisfies `c.length ≤ (clauseToAC02 c).size`. -/
theorem length_le_ac02Size_clauseToAC02 {n : Nat} (c : Clause n) :
    c.length ≤ (clauseToAC02 c).size := by
  dsimp only [clauseToAC02, AC02Formula.size]
  have h := length_le_ac02SumSize (c.map litToAC02)
  rw [List.length_map] at h
  omega

/-- A clause `c ∈ cnf` is essential (non-redundant) if deleting every copy of `c` from `cnf`
leaves a satisfiable CNF. -/
def ClauseEssential {n : Nat} (cnf : CNF n) (c : Clause n) : Prop :=
  c ∈ cnf ∧ ∃ a : Assignment n, CNF.eval (cnf.filter (fun c' => decide (c' ≠ c))) a = true

/-- A CNF formula is minimally unsatisfiable if it is unsatisfiable and every clause in it is
essential (deleting any single clause leaves a satisfiable formula). -/
def MinimallyUnsat {n : Nat} (cnf : CNF n) : Prop :=
  cnf.Unsatisfiable ∧
    ∀ c ∈ cnf, ∃ a : Assignment n, CNF.eval (cnf.filter (fun c' => decide (c' ≠ c))) a = true

/-- Every clause of a minimally unsatisfiable CNF is essential. -/
theorem MinimallyUnsat.essential {n : Nat} {cnf : CNF n} (hmu : MinimallyUnsat cnf)
    {c : Clause n} (hc : c ∈ cnf) : ClauseEssential cnf c :=
  ⟨hc, hmu.2 c hc⟩

private theorem fregeBBValid_filter {hyps : List BForm} {φ₀ : BForm} :
    ∀ (cfg : List BForm) (steps : List FregeBBStep),
      fregeBBValid hyps cfg steps = true →
      (∀ s ∈ steps, s ≠ .hyp φ₀) →
      fregeBBValid (hyps.filter (fun h => decide (h ≠ φ₀))) cfg steps = true
  | _, [], _, _ => rfl
  | cfg, s :: ss, hv, hne => by
      simp only [fregeBBValid, Bool.and_eq_true] at hv ⊢
      have hs0 : s ≠ .hyp φ₀ := hne s (List.mem_cons_self)
      have hs : s.isValid (hyps.filter (fun h => decide (h ≠ φ₀))) cfg = true := by
        cases s with
        | hyp φ =>
            have hφ0 : φ ≠ φ₀ := fun heq => hs0 (congrArg FregeBBStep.hyp heq)
            have hmem : φ ∈ hyps := decide_eq_true_eq.mp hv.1
            exact decide_eq_true (List.mem_filter.mpr ⟨hmem, decide_eq_true hφ0⟩)
        | ax _ => exact hv.1
        | mp _ _ _ => exact hv.1
        | erase _ => exact hv.1
      exact ⟨hs, fregeBBValid_filter (s.next cfg) ss hv.2 (fun s' hs' =>
        hne s' (List.mem_cons_of_mem s hs'))⟩

private theorem head_mem_fregeBBTrace (cfg : List BForm) :
    ∀ steps : List FregeBBStep, cfg ∈ fregeBBTrace cfg steps
  | [] => by simp [fregeBBTrace]
  | _ :: _ => by simp [fregeBBTrace]

private theorem mem_trace_of_hyp_frege {φ : BForm} :
    ∀ (cfg : List BForm) (steps : List FregeBBStep),
      FregeBBStep.hyp φ ∈ steps →
      ∃ cfg' ∈ fregeBBTrace cfg steps, φ ∈ cfg'
  | cfg, [], h => by cases h
  | cfg, s :: ss, h => by
      rcases List.mem_cons.mp h with rfl | hss
      · refine ⟨cfg ++ [φ], ?_, List.mem_append_right cfg (List.mem_cons_self)⟩
        exact List.mem_cons_of_mem cfg (head_mem_fregeBBTrace (cfg ++ [φ]) ss)
      · obtain ⟨cfg', hcfg', hφ⟩ := mem_trace_of_hyp_frege (s.next cfg) ss hss
        exact ⟨cfg', List.mem_cons_of_mem cfg hcfg', hφ⟩

private theorem efBBValid_filter {hyps : List PForm} {φ₀ : PForm} :
    ∀ (st : List PForm × Nat) (steps : List EFBBStep),
      efBBValid hyps st steps = true →
      (∀ s ∈ steps, s ≠ .hyp φ₀) →
      efBBValid (hyps.filter (fun h => decide (h ≠ φ₀))) st steps = true
  | _, [], _, _ => rfl
  | st, s :: ss, hv, hne => by
      simp only [efBBValid, Bool.and_eq_true] at hv ⊢
      have hs0 : s ≠ .hyp φ₀ := hne s (List.mem_cons_self)
      have hs : s.isValid (hyps.filter (fun h => decide (h ≠ φ₀))) st = true := by
        cases s with
        | hyp φ =>
            have hφ0 : φ ≠ φ₀ := fun heq => hs0 (congrArg EFBBStep.hyp heq)
            have hmem : φ ∈ hyps := decide_eq_true_eq.mp hv.1
            exact decide_eq_true (List.mem_filter.mpr ⟨hmem, decide_eq_true hφ0⟩)
        | ext _ => exact hv.1
        | axK _ _ => exact hv.1
        | axS _ _ _ => exact hv.1
        | axDN _ => exact hv.1
        | axAndI _ _ => exact hv.1
        | axAndEL _ _ => exact hv.1
        | axAndER _ _ => exact hv.1
        | mp _ _ _ => exact hv.1
        | erase _ => exact hv.1
      exact ⟨hs, efBBValid_filter (s.nextState st) ss hv.2 (fun s' hs' =>
        hne s' (List.mem_cons_of_mem s hs'))⟩

private theorem head_mem_efBBTrace (st : List PForm × Nat) :
    ∀ steps : List EFBBStep, st.1 ∈ efBBTrace st steps
  | [] => by simp [efBBTrace]
  | _ :: _ => by simp [efBBTrace]

private theorem mem_trace_of_hyp_ef {φ : PForm} :
    ∀ (st : List PForm × Nat) (steps : List EFBBStep),
      EFBBStep.hyp φ ∈ steps →
      ∃ cfg' ∈ efBBTrace st steps, φ ∈ cfg'
  | st, [], h => by cases h
  | st, s :: ss, h => by
      rcases List.mem_cons.mp h with rfl | hss
      · refine ⟨st.1 ++ [φ], ?_, List.mem_append_right st.1 (List.mem_cons_self)⟩
        exact List.mem_cons_of_mem st.1 (head_mem_efBBTrace (st.1 ++ [φ], st.2) ss)
      · obtain ⟨cfg', hcfg', hφ⟩ := mem_trace_of_hyp_ef (s.nextState st) ss hss
        exact ⟨cfg', List.mem_cons_of_mem st.1 hcfg', hφ⟩

private theorem ac0BBValid_filter {n d : Nat} {cnf : CNF n} {c₀ : Clause n} :
    ∀ (cfg : List (AC02Formula n)) (steps : List (AC0BBStep n)),
      ac0BBValid d cnf cfg steps = true →
      (∀ s ∈ steps, s ≠ .hyp c₀) →
      ac0BBValid d (cnf.filter (fun c' => decide (c' ≠ c₀))) cfg steps = true
  | _, [], _, _ => rfl
  | cfg, s :: ss, hv, hne => by
      simp only [ac0BBValid, Bool.and_eq_true] at hv ⊢
      have hs0 : s ≠ .hyp c₀ := hne s (List.mem_cons_self)
      have hs : s.isValid d (cnf.filter (fun c' => decide (c' ≠ c₀))) cfg = true := by
        cases s with
        | hyp c =>
            have hc0 : c ≠ c₀ := fun heq => hs0 (congrArg AC0BBStep.hyp heq)
            simp only [AC0BBStep.isValid, Bool.and_eq_true] at hv ⊢
            rcases hv.1 with ⟨⟨hmem, hno⟩, hdep⟩
            exact ⟨⟨decide_eq_true (List.mem_filter.mpr
              ⟨decide_eq_true_eq.mp hmem, decide_eq_true hc0⟩), hno⟩, hdep⟩
        | _ => exact hv.1
      exact ⟨hs, ac0BBValid_filter (s.next cfg) ss hv.2 (fun s' hs' =>
        hne s' (List.mem_cons_of_mem s hs'))⟩

private theorem head_mem_ac0BBTrace {n : Nat} (cfg : List (AC02Formula n)) :
    ∀ steps : List (AC0BBStep n), cfg ∈ ac0BBTrace cfg steps
  | [] => by simp [ac0BBTrace]
  | _ :: _ => by simp [ac0BBTrace]

private theorem mem_trace_of_hyp_ac0 {n : Nat} {c : Clause n} :
    ∀ (cfg : List (AC02Formula n)) (steps : List (AC0BBStep n)),
      AC0BBStep.hyp c ∈ steps →
      ∃ cfg' ∈ ac0BBTrace cfg steps, clauseToAC02 c ∈ cfg'
  | cfg, [], h => by cases h
  | cfg, s :: ss, h => by
      rcases List.mem_cons.mp h with rfl | hss
      · refine ⟨cfg ++ [clauseToAC02 c], ?_, List.mem_append_right cfg (List.mem_cons_self)⟩
        exact List.mem_cons_of_mem cfg (head_mem_ac0BBTrace (cfg ++ [clauseToAC02 c]) ss)
      · obtain ⟨cfg', hcfg', hφ⟩ := mem_trace_of_hyp_ac0 (s.next cfg) ss hss
        exact ⟨cfg', List.mem_cons_of_mem cfg hcfg', hφ⟩

/-- Any Frege blackboard refutation of a CNF must download every essential clause `c` via `.hyp`,
forcing `(clauseToBalBForm c).bSize ≤ π.totalSymbolSpace` and `c.length ≤ π.totalSymbolSpace`. -/
theorem essential_clause_downloaded_frege {n : Nat} {cnf : CNF n} {c : Clause n}
    (hess : ClauseEssential cnf c)
    (π : FregeBlackboardDeriv (cnf.map clauseToBalBForm) .bot) :
    FregeBBStep.hyp (clauseToBalBForm c) ∈ π.steps ∧
      (clauseToBalBForm c).bSize ≤ π.totalSymbolSpace ∧
      c.length ≤ π.totalSymbolSpace := by
  have hstep : FregeBBStep.hyp (clauseToBalBForm c) ∈ π.steps := by
    by_contra hmiss
    let hyps' := (cnf.map clauseToBalBForm).filter (fun h => decide (h ≠ clauseToBalBForm c))
    have hval' : fregeBBValid hyps' [] π.steps = true :=
      fregeBBValid_filter [] π.steps π.valid (fun s hs heq => hmiss (heq ▸ hs))
    let π' : FregeBlackboardDeriv hyps' .bot := ⟨π.steps, hval', π.derives_goal⟩
    obtain ⟨a, ha⟩ := hess.2
    let ρ : Nat → Bool := fun i => if hi : i < n then a ⟨i, hi⟩ else false
    have hρ : ∀ h ∈ hyps', h.bEval ρ = true := by
      intro h hh
      obtain ⟨hmem, hne⟩ := List.mem_filter.mp hh
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hmem
      have hc_ne : c' ≠ c := fun heq => (of_decide_eq_true hne) (congrArg clauseToBalBForm heq)
      have hc'_filt : c' ∈ cnf.filter (fun x => decide (x ≠ c)) :=
        List.mem_filter.mpr ⟨hc', decide_eq_true hc_ne⟩
      have hceval : c'.eval a = true := List.all_eq_true.mp ha c' hc'_filt
      rw [bEval_clauseToBalBForm, hceval]
    have hbot := fregeBlackboard_sound π' ρ hρ
    simp [BForm.bEval] at hbot
  obtain ⟨cfg', hcfg', hφ⟩ := mem_trace_of_hyp_frege [] π.steps hstep
  have h1 : (clauseToBalBForm c).bSize ≤ bbTotalSymSpace BForm.bSize cfg' :=
    symSize_le_bbTotalSymSpace BForm.bSize hφ
  have h2 : bbTotalSymSpace BForm.bSize cfg' ≤ π.totalSymbolSpace :=
    mem_le_bbTraceMax (bbTotalSymSpace BForm.bSize) hcfg'
  have hsz : (clauseToBalBForm c).bSize ≤ π.totalSymbolSpace := Nat.le_trans h1 h2
  exact ⟨hstep, hsz, Nat.le_trans (length_le_bSize_clauseToBalBForm c) hsz⟩

/-- Any Extended Frege blackboard refutation of a CNF must download every essential clause `c` via
`.hyp`, forcing `(clauseToPForm c).formSize ≤ π.totalSymbolSpace` and
`c.length ≤ π.totalSymbolSpace`. -/
theorem essential_clause_downloaded_ef {n : Nat} {cnf : CNF n} {c : Clause n}
    (hess : ClauseEssential cnf c)
    (π : EFBlackboardDeriv (cnf.map clauseToPForm) .bot) :
    EFBBStep.hyp (clauseToPForm c) ∈ π.steps ∧
      (clauseToPForm c).formSize ≤ π.totalSymbolSpace ∧
      c.length ≤ π.totalSymbolSpace := by
  have hstep : EFBBStep.hyp (clauseToPForm c) ∈ π.steps := by
    by_contra hmiss
    let hyps' := (cnf.map clauseToPForm).filter (fun h => decide (h ≠ clauseToPForm c))
    have hval' : efBBValid hyps' ([], π.base) π.steps = true :=
      efBBValid_filter ([], π.base) π.steps π.valid (fun s hs heq => hmiss (heq ▸ hs))
    have hbase' : ∀ h ∈ hyps', h.maxVarSucc ≤ π.base := fun h hh =>
      π.hyps_lt h (List.mem_filter.mp hh).1
    let π' : EFBlackboardDeriv hyps' .bot :=
      ⟨π.base, hbase', π.goal_lt, π.steps, hval', π.derives_goal⟩
    obtain ⟨a, ha⟩ := hess.2
    let ρ : Nat → Bool := fun i => if hi : i < n then a ⟨i, hi⟩ else false
    have hρ : ∀ h ∈ hyps', h.eval ρ = true := by
      intro h hh
      obtain ⟨hmem, hne⟩ := List.mem_filter.mp hh
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hmem
      have hc_ne : c' ≠ c := fun heq => (of_decide_eq_true hne) (congrArg clauseToPForm heq)
      have hc'_filt : c' ∈ cnf.filter (fun x => decide (x ≠ c)) :=
        List.mem_filter.mpr ⟨hc', decide_eq_true hc_ne⟩
      have hceval : c'.eval a = true := List.all_eq_true.mp ha c' hc'_filt
      rw [eval_clauseToPForm, hceval]
    have hbot := efBlackboard_sound π' ρ hρ
    simp [PForm.eval] at hbot
  obtain ⟨cfg', hcfg', hφ⟩ := mem_trace_of_hyp_ef ([], π.base) π.steps hstep
  have h1 : (clauseToPForm c).formSize ≤ bbTotalSymSpace PForm.formSize cfg' :=
    symSize_le_bbTotalSymSpace PForm.formSize hφ
  have h2 : bbTotalSymSpace PForm.formSize cfg' ≤ π.totalSymbolSpace :=
    mem_le_bbTraceMax (bbTotalSymSpace PForm.formSize) hcfg'
  have hsz : (clauseToPForm c).formSize ≤ π.totalSymbolSpace := Nat.le_trans h1 h2
  exact ⟨hstep, hsz, Nat.le_trans (length_le_formSize_clauseToPForm c) hsz⟩

/-- Any depth-`d` `AC⁰`-Frege blackboard refutation of a CNF must download every essential clause
`c` via `.hyp`, forcing `(clauseToAC02 c).size ≤ π.totalSymbolSpace` and
`c.length ≤ π.totalSymbolSpace`. -/
theorem essential_clause_downloaded_ac0 {n d : Nat} {cnf : CNF n} {c : Clause n}
    (hess : ClauseEssential cnf c) (π : AC0FregeBlackboardDeriv d cnf) :
    AC0BBStep.hyp c ∈ π.steps ∧
      (clauseToAC02 c).size ≤ π.totalSymbolSpace ∧
      c.length ≤ π.totalSymbolSpace := by
  have hstep : AC0BBStep.hyp c ∈ π.steps := by
    by_contra hmiss
    let cnf' : CNF n := cnf.filter (fun c' => decide (c' ≠ c))
    have hval' : ac0BBValid d cnf' [] π.steps = true :=
      ac0BBValid_filter [] π.steps π.valid (fun s hs heq => hmiss (heq ▸ hs))
    let π' : AC0FregeBlackboardDeriv d cnf' := ⟨π.steps, hval', π.derives_bot⟩
    have hunsat' : cnf'.Unsatisfiable := ac0FregeBlackboard_sound π'
    obtain ⟨a, ha⟩ := hess.2
    have hfalse := hunsat' a
    rw [ha] at hfalse
    cases hfalse
  obtain ⟨cfg', hcfg', hφ⟩ := mem_trace_of_hyp_ac0 [] π.steps hstep
  have h1 : (clauseToAC02 c).size ≤ bbTotalSymSpace AC02Formula.size cfg' :=
    symSize_le_bbTotalSymSpace AC02Formula.size hφ
  have h2 : bbTotalSymSpace AC02Formula.size cfg' ≤ π.totalSymbolSpace :=
    mem_le_bbTraceMax (bbTotalSymSpace AC02Formula.size) hcfg'
  have hsz : (clauseToAC02 c).size ≤ π.totalSymbolSpace := Nat.le_trans h1 h2
  exact ⟨hstep, hsz, Nat.le_trans (length_le_ac02Size_clauseToAC02 c) hsz⟩

private theorem nodup_subset_len_le {α : Type} [DecidableEq α] :
    ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, m, hnd, hsub => by
      have hnd_pair := List.nodup_cons.mp hnd
      have hx_m : x ∈ m := hsub x (List.mem_cons_self)
      have hsub_xs : ∀ y ∈ xs, y ∈ m.erase x := by
        intro y hy
        have hne : y ≠ x := fun heq => hnd_pair.1 (heq ▸ hy)
        exact List.mem_erase_of_ne hne |>.mpr (hsub y (List.mem_cons_of_mem x hy))
      have hrec := nodup_subset_len_le hnd_pair.2 hsub_xs
      have hlen : m.length = (m.erase x).length + 1 := by
        have hlt := List.length_erase_of_mem hx_m
        have hpos : 0 < m.length := List.length_pos_of_mem hx_m
        omega
      rw [List.length_cons, hlen]
      exact Nat.succ_le_succ hrec

/-- **Mandatory Clause-Download Theorem:**
For every minimally unsatisfiable CNF `cnf`, every Frege, Extended Frege, and `AC⁰`-Frege
blackboard refutation of `cnf` must download every clause `c ∈ cnf` via `.hyp`, forcing
`(dedupLits cnf).length ≤ π.stepTime` and bounding `π.totalSymbolSpace` below by the symbol size
(hence width) of every clause `c ∈ cnf`. -/
theorem minimallyUnsat_must_download_all_clauses {n : Nat} {cnf : CNF n}
    (hmu : MinimallyUnsat cnf) :
    (∀ π : FregeBlackboardDeriv (cnf.map clauseToBalBForm) .bot,
      (∀ c ∈ cnf,
        FregeBBStep.hyp (clauseToBalBForm c) ∈ π.steps ∧
          (clauseToBalBForm c).bSize ≤ π.totalSymbolSpace ∧
          c.length ≤ π.totalSymbolSpace) ∧
      (dedupLits cnf).length ≤ π.stepTime) ∧
    (∀ π : EFBlackboardDeriv (cnf.map clauseToPForm) .bot,
      (∀ c ∈ cnf,
        EFBBStep.hyp (clauseToPForm c) ∈ π.steps ∧
          (clauseToPForm c).formSize ≤ π.totalSymbolSpace ∧
          c.length ≤ π.totalSymbolSpace) ∧
      (dedupLits cnf).length ≤ π.stepTime) ∧
    (∀ (d : Nat) (π : AC0FregeBlackboardDeriv d cnf),
      (∀ c ∈ cnf,
        AC0BBStep.hyp c ∈ π.steps ∧
          (clauseToAC02 c).size ≤ π.totalSymbolSpace ∧
          c.length ≤ π.totalSymbolSpace) ∧
      (dedupLits cnf).length ≤ π.stepTime) := by
  refine ⟨fun π => ?_, fun π => ?_, fun d π => ?_⟩
  · have hclauses : ∀ c ∈ cnf,
        FregeBBStep.hyp (clauseToBalBForm c) ∈ π.steps ∧
          (clauseToBalBForm c).bSize ≤ π.totalSymbolSpace ∧
          c.length ≤ π.totalSymbolSpace :=
      fun c hc => essential_clause_downloaded_frege (hmu.essential hc) π
    let f : Clause n → FregeBBStep := fun c => FregeBBStep.hyp (clauseToBalBForm c)
    have hf_inj : Function.Injective f := fun c₁ c₂ h =>
      clauseToBalBForm_inj (FregeBBStep.hyp.inj h)
    have hnd : ((dedupLits cnf).map f).Nodup :=
      (nodup_dedupLits cnf).map hf_inj
    have hsub : ∀ s ∈ (dedupLits cnf).map f, s ∈ π.steps := by
      intro s hs
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      exact (hclauses c (mem_dedupLits.mp hc)).1
    have htime : (dedupLits cnf).length ≤ π.stepTime := by
      simpa [List.length_map, FregeBlackboardDeriv.stepTime] using
        nodup_subset_len_le hnd hsub
    exact ⟨hclauses, htime⟩
  · have hclauses : ∀ c ∈ cnf,
        EFBBStep.hyp (clauseToPForm c) ∈ π.steps ∧
          (clauseToPForm c).formSize ≤ π.totalSymbolSpace ∧
          c.length ≤ π.totalSymbolSpace :=
      fun c hc => essential_clause_downloaded_ef (hmu.essential hc) π
    let f : Clause n → EFBBStep := fun c => EFBBStep.hyp (clauseToPForm c)
    have hf_inj : Function.Injective f := fun c₁ c₂ h =>
      clauseToPForm_inj (EFBBStep.hyp.inj h)
    have hnd : ((dedupLits cnf).map f).Nodup :=
      (nodup_dedupLits cnf).map hf_inj
    have hsub : ∀ s ∈ (dedupLits cnf).map f, s ∈ π.steps := by
      intro s hs
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      exact (hclauses c (mem_dedupLits.mp hc)).1
    have htime : (dedupLits cnf).length ≤ π.stepTime := by
      simpa [List.length_map, EFBlackboardDeriv.stepTime] using
        nodup_subset_len_le hnd hsub
    exact ⟨hclauses, htime⟩
  · have hclauses : ∀ c ∈ cnf,
        AC0BBStep.hyp c ∈ π.steps ∧
          (clauseToAC02 c).size ≤ π.totalSymbolSpace ∧
          c.length ≤ π.totalSymbolSpace :=
      fun c hc => essential_clause_downloaded_ac0 (hmu.essential hc) π
    let f : Clause n → AC0BBStep n := fun c => AC0BBStep.hyp c
    have hf_inj : Function.Injective f := fun _ _ h => AC0BBStep.hyp.inj h
    have hnd : ((dedupLits cnf).map f).Nodup :=
      (nodup_dedupLits cnf).map hf_inj
    have hsub : ∀ s ∈ (dedupLits cnf).map f, s ∈ π.steps := by
      intro s hs
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      exact (hclauses c (mem_dedupLits.mp hc)).1
    have htime : (dedupLits cnf).length ≤ π.stepTime := by
      simpa [List.length_map, AC0FregeBlackboardDeriv.stepTime] using
        nodup_subset_len_le hnd hsub
    exact ⟨hclauses, htime⟩

/-! ## Section 2: Minimal Unsatisfiability of PHP and Linear/Quadratic Symbol-Space Lower Bounds -/

private theorem phpVar_div_mod {n : Nat} (hn : 0 < n) (i : Fin (n + 1)) (j : Fin n) :
    (phpVar n i j).val / n = i.val ∧ (phpVar n i j).val % n = j.val := by
  dsimp only [phpVar]
  have hmul : i.val * n + j.val = j.val + n * i.val := by rw [Nat.mul_comm, Nat.add_comm]
  constructor
  · rw [hmul, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  · rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

private theorem nodup_flatMap_disjoint {α β : Type} :
    ∀ (l : List α) (f : α → List β),
      l.Nodup →
      (∀ x ∈ l, (f x).Nodup) →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ f x → z ∉ f y) →
      (l.flatMap f).Nodup
  | [], _, _, _, _ => by simp
  | x :: xs, f, hnd, hfx, hdisj => by
      have hnd_pair := List.nodup_cons.mp hnd
      have hx_fx : (f x).Nodup := hfx x (List.mem_cons_self)
      have hxs_nd : (xs.flatMap f).Nodup :=
        nodup_flatMap_disjoint xs f hnd_pair.2
          (fun y hy => hfx y (List.mem_cons_of_mem x hy))
          (fun y hy z hz => hdisj y (List.mem_cons_of_mem x hy) z (List.mem_cons_of_mem x hz))
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hx_fx, hxs_nd, ?_⟩
      intro b hbx c hcy heq
      subst heq
      obtain ⟨y, hy, hby'⟩ := List.mem_flatMap.mp hcy
      have hne : x ≠ y := fun hxy => hnd_pair.1 (hxy ▸ hy)
      exact hdisj x (List.mem_cons_self) y (List.mem_cons_of_mem x hy) hne b hbx hby'

private theorem phpTotalityClause_mem_eval {n : Nat} (i : Fin (n + 1))
    (j : Fin n) (a : Assignment ((n + 1) * n)) (ha : a (phpVar n i j) = true) :
    (phpTotalityClause n i).eval a = true := by
  dsimp only [phpTotalityClause, Clause.eval]
  refine List.any_eq_true.mpr ⟨⟨phpVar n i j, true⟩, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  · simp [Lit.eval, ha]

private theorem phpInjectivityClause_eval_iff {n : Nat}
    (i₁ i₂ : Fin (n + 1)) (j : Fin n) (a : Assignment ((n + 1) * n)) :
    (phpInjectivityClause n i₁ i₂ j).eval a = true ↔
      (a (phpVar n i₁ j) = false ∨ a (phpVar n i₂ j) = false) := by
  simp [phpInjectivityClause, Clause.eval, Lit.eval]

private theorem phpTotalityClause_inj {n : Nat} (hn : 0 < n) {i₁ i₂ : Fin (n + 1)}
    (h : phpTotalityClause n i₁ = phpTotalityClause n i₂) : i₁ = i₂ := by
  let j0 : Fin n := ⟨0, hn⟩
  have hmem : (⟨phpVar n i₁ j0, true⟩ : Lit ((n + 1) * n)) ∈ phpTotalityClause n i₂ := by
    rw [← h]
    exact List.mem_map.mpr ⟨j0, List.mem_finRange j0, rfl⟩
  obtain ⟨j', _, hj'⟩ := List.mem_map.mp hmem
  have hv : phpVar n i₁ j0 = phpVar n i₂ j' := (congrArg Lit.var hj').symm
  exact (phpVar_inj hv).1

private theorem phpInjectivityClause_inj {n : Nat} {i₁ i₂ i₁' i₂' : Fin (n + 1)}
    {j j' : Fin n}
    (h : phpInjectivityClause n i₁ i₂ j = phpInjectivityClause n i₁' i₂' j') :
    i₁ = i₁' ∧ i₂ = i₂' ∧ j = j' := by
  simp only [phpInjectivityClause, List.cons.injEq, and_true] at h
  have h1 : phpVar n i₁ j = phpVar n i₁' j' := congrArg Lit.var h.1
  have h2 : phpVar n i₂ j = phpVar n i₂' j' := congrArg Lit.var h.2
  have p1 := phpVar_inj h1
  have p2 := phpVar_inj h2
  exact ⟨p1.1, p2.1, p1.2⟩

/-- Every clause in `phpCNF n` is unique (`(phpCNF n).Nodup`). -/
theorem phpCNF_nodup (n : Nat) : (phpCNF n).Nodup := by
  cases n with
  | zero =>
      have h0 : phpCNF 0 = [[]] := by decide
      rw [h0]
      decide
  | succ k =>
      let n := k + 1
      have hn : 0 < n := Nat.succ_pos k
      dsimp only [phpCNF]
      have htot_nd : ((List.finRange (n + 1)).map (phpTotalityClause n)).Nodup :=
        (List.nodup_finRange (n + 1)).map (fun _ _ h => phpTotalityClause_inj hn h)
      have hinj_pair : ∀ i₁ ∈ List.finRange (n + 1),
          (((List.finRange (n + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).flatMap
            (fun i₂ => (List.finRange n).map (fun j => phpInjectivityClause n i₁ i₂ j))).Nodup := by
        intro i₁ _
        refine nodup_flatMap_disjoint _ _ ((List.nodup_finRange (n + 1)).filter _) ?_ ?_
        · intro i₂ _
          exact (List.nodup_finRange n).map (fun _ _ h => (phpInjectivityClause_inj h).2.2)
        · intro i₂ _ i₂' _ hne z hz1 hz2
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz1
          obtain ⟨j', _, hzq⟩ := List.mem_map.mp hz2
          exact hne (phpInjectivityClause_inj hzq).2.1.symm
      have hinj_nd :
          ((List.finRange (n + 1)).flatMap (fun i₁ =>
            ((List.finRange (n + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).flatMap
              (fun i₂ => (List.finRange n).map (fun j => phpInjectivityClause n i₁ i₂ j)))).Nodup := by
        refine nodup_flatMap_disjoint _ _ (List.nodup_finRange (n + 1)) hinj_pair ?_
        intro i₁ _ i₁' _ hne z hz1 hz2
        obtain ⟨i₂, _, hz1'⟩ := List.mem_flatMap.mp hz1
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz1'
        obtain ⟨i₂', _, hz2'⟩ := List.mem_flatMap.mp hz2
        obtain ⟨j', _, hzq⟩ := List.mem_map.mp hz2'
        exact hne (phpInjectivityClause_inj hzq).1.symm
      rw [List.nodup_append]
      refine ⟨htot_nd, hinj_nd, ?_⟩
      intro c hc1 c' hc2 heq
      subst heq
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc1
      obtain ⟨i₁, _, hc2'⟩ := List.mem_flatMap.mp hc2
      obtain ⟨i₂, _, hc2''⟩ := List.mem_flatMap.mp hc2'
      obtain ⟨j, _, hceq⟩ := List.mem_map.mp hc2''
      have hmem : (⟨phpVar n i ⟨0, hn⟩, true⟩ : Lit ((n + 1) * n)) ∈ phpTotalityClause n i :=
        List.mem_map.mpr ⟨⟨0, hn⟩, List.mem_finRange _, rfl⟩
      rw [← hceq] at hmem
      simp [phpInjectivityClause] at hmem

/-- For every `n`, `(phpCNF n).length ≥ n + 1` (since `phpCNF n` contains the `n + 1` totality
clauses). -/
theorem phpCNF_length_ge (n : Nat) : n + 1 ≤ (phpCNF n).length := by
  dsimp only [phpCNF]
  rw [List.length_append, List.length_map, List.length_finRange]
  exact Nat.le_add_right _ _

/-- Deduplicated clause count of `phpCNF n` equals `(phpCNF n).length`, which is at least `n + 1`. -/
theorem dedupLits_phpCNF_length (n : Nat) : (dedupLits (phpCNF n)).length = (phpCNF n).length := by
  have hnd := phpCNF_nodup n
  have hs1 : (dedupLits (phpCNF n)).length ≤ (phpCNF n).length :=
    nodup_subset_len_le (nodup_dedupLits (phpCNF n)) (fun c hc => mem_dedupLits.mp hc)
  have hs2 : (phpCNF n).length ≤ (dedupLits (phpCNF n)).length :=
    nodup_subset_len_le hnd (fun c hc => mem_dedupLits.mpr hc)
  exact Nat.le_antisymm hs1 hs2

private def assignTot (n : Nat) (i₀ : Fin (n + 1)) : Assignment ((n + 1) * n) :=
  fun v =>
    let i := v.val / n
    let j := v.val % n
    if i < i₀.val then decide (i = j)
    else if i₀.val < i then decide (i - 1 = j)
    else false

private def skipHole (j₀ r : Nat) : Nat := if r < j₀ then r else r + 1

private theorem skipHole_ne (j₀ r : Nat) : skipHole j₀ r ≠ j₀ := by
  dsimp only [skipHole]
  split <;> omega

private theorem skipHole_strictMono {j₀ r₁ r₂ : Nat} (h : r₁ < r₂) :
    skipHole j₀ r₁ < skipHole j₀ r₂ := by
  dsimp only [skipHole]
  split <;> split <;> omega

private def rankExcl (i₁ i₂ i : Nat) : Nat :=
  i - (if i₁ < i then 1 else 0) - (if i₂ < i then 1 else 0)

private theorem rankExcl_strictMono {i₁ i₂ a b : Nat}
    (hi₁₂ : i₁ < i₂) (hab : a < b)
    (ha₁ : a ≠ i₁) (ha₂ : a ≠ i₂) (hb₁ : b ≠ i₁) (hb₂ : b ≠ i₂) :
    rankExcl i₁ i₂ a < rankExcl i₁ i₂ b := by
  dsimp only [rankExcl]
  split <;> split <;> split <;> split <;> omega

private def assignInj (n : Nat) (i₁ i₂ : Fin (n + 1)) (j₀ : Fin n) : Assignment ((n + 1) * n) :=
  fun v =>
    let i := v.val / n
    let j := v.val % n
    let hole :=
      if i = i₁.val ∨ i = i₂.val then j₀.val
      else skipHole j₀.val (rankExcl i₁.val i₂.val i)
    decide (hole = j)

/-- **Minimal Unsatisfiability of PHP:**
For every `n : Nat`, `phpCNF n` is minimally unsatisfiable: `phpCNF n` is unsatisfiable, and
deleting any single totality or injectivity clause leaves a satisfiable CNF. -/
theorem phpCNF_minimally_unsat (n : Nat) : MinimallyUnsat (phpCNF n) := by
  refine ⟨phpCNF_unsat n, fun c hc => ?_⟩
  cases n with
  | zero =>
      refine ⟨Fin.elim0, ?_⟩
      have h0 : phpCNF 0 = [[]] := by decide
      rw [h0] at hc ⊢
      have hc_eq : c = [] := by simpa using hc
      subst hc_eq
      simp [CNF.eval]
  | succ k =>
      have hn : 0 < k + 1 := Nat.succ_pos k
      dsimp only [phpCNF] at hc
      rcases List.mem_append.mp hc with htot | hinj
      · obtain ⟨i₀, _, rfl⟩ := List.mem_map.mp htot
        refine ⟨assignTot (k + 1) i₀, List.all_eq_true.mpr fun c' hc' => ?_⟩
        obtain ⟨hc'_mem, hc'_ne⟩ := List.mem_filter.mp hc'
        have hne : c' ≠ phpTotalityClause (k + 1) i₀ := of_decide_eq_true hc'_ne
        dsimp only [phpCNF] at hc'_mem
        rcases List.mem_append.mp hc'_mem with htot' | hinj'
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot'
          have hi_ne : i ≠ i₀ := fun heq => hne (congrArg (phpTotalityClause (k + 1)) heq)
          have hval_ne : i.val ≠ i₀.val := fun heq => hi_ne (Fin.ext heq)
          by_cases hlt : i.val < i₀.val
          · let j : Fin (k + 1) := ⟨i.val, by omega⟩
            refine phpTotalityClause_mem_eval i j (assignTot (k + 1) i₀) ?_
            have hdm := phpVar_div_mod hn i j
            dsimp only [assignTot]
            rw [hdm.1, hdm.2]
            simp [hlt, j]
          · have hgt : i₀.val < i.val := by omega
            let j : Fin (k + 1) := ⟨i.val - 1, by omega⟩
            refine phpTotalityClause_mem_eval i j (assignTot (k + 1) i₀) ?_
            have hdm := phpVar_div_mod hn i j
            have hnotlt : ¬ i.val < i₀.val := hlt
            dsimp only [assignTot]
            rw [hdm.1, hdm.2]
            simp [hnotlt, hgt, j]
        · obtain ⟨a, _, ha'⟩ := List.mem_flatMap.mp hinj'
          obtain ⟨b, hb, hb'⟩ := List.mem_flatMap.mp ha'
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb'
          have hab : a.val < b.val := of_decide_eq_true (List.mem_filter.mp hb).2
          rw [phpInjectivityClause_eval_iff]
          have hdm1 := phpVar_div_mod hn a j
          have hdm2 := phpVar_div_mod hn b j
          by_cases h1 : assignTot (k + 1) i₀ (phpVar (k + 1) a j) = false
          · exact Or.inl h1
          · refine Or.inr ?_
            have h1t : assignTot (k + 1) i₀ (phpVar (k + 1) a j) = true :=
              Bool.eq_true_of_not_eq_false h1
            apply Bool.eq_false_iff.mpr
            intro h2t
            dsimp only [assignTot] at h1t h2t
            rw [hdm1.1, hdm1.2] at h1t
            rw [hdm2.1, hdm2.2] at h2t
            split at h1t <;> split at h2t <;> simp at h1t h2t <;> omega
      · obtain ⟨i₁, _, hi₁'⟩ := List.mem_flatMap.mp hinj
        obtain ⟨i₂, hi₂, hi₂'⟩ := List.mem_flatMap.mp hi₁'
        obtain ⟨j₀, _, rfl⟩ := List.mem_map.mp hi₂'
        have hi₁₂ : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp hi₂).2
        refine ⟨assignInj (k + 1) i₁ i₂ j₀, List.all_eq_true.mpr fun c' hc' => ?_⟩
        obtain ⟨hc'_mem, hc'_ne⟩ := List.mem_filter.mp hc'
        have hne : c' ≠ phpInjectivityClause (k + 1) i₁ i₂ j₀ := of_decide_eq_true hc'_ne
        dsimp only [phpCNF] at hc'_mem
        rcases List.mem_append.mp hc'_mem with htot' | hinj'
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot'
          by_cases h12 : i.val = i₁.val ∨ i.val = i₂.val
          · refine phpTotalityClause_mem_eval i j₀ (assignInj (k + 1) i₁ i₂ j₀) ?_
            have hdm := phpVar_div_mod hn i j₀
            dsimp only [assignInj]
            rw [hdm.1, hdm.2]
            simp [h12]
          · let r := rankExcl i₁.val i₂.val i.val
            let hole := skipHole j₀.val r
            have hr_lt : r < (k + 1) - 1 := by
              have hi_le : i.val ≤ k + 1 := Nat.le_of_lt_succ i.isLt
              dsimp only [r, rankExcl]
              split <;> split <;> omega
            have hhole_lt : hole < k + 1 := by
              have hj0 : j₀.val < k + 1 := j₀.isLt
              dsimp only [hole, skipHole]
              split <;> omega
            let j : Fin (k + 1) := ⟨hole, hhole_lt⟩
            refine phpTotalityClause_mem_eval i j (assignInj (k + 1) i₁ i₂ j₀) ?_
            have hdm := phpVar_div_mod hn i j
            dsimp only [assignInj]
            rw [hdm.1, hdm.2]
            simp [h12, r, hole, j]
        · obtain ⟨a, _, ha'⟩ := List.mem_flatMap.mp hinj'
          obtain ⟨b, hb, hb'⟩ := List.mem_flatMap.mp ha'
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb'
          have hab : a.val < b.val := of_decide_eq_true (List.mem_filter.mp hb).2
          rw [phpInjectivityClause_eval_iff]
          by_cases h1 : assignInj (k + 1) i₁ i₂ j₀ (phpVar (k + 1) a j) = false
          · exact Or.inl h1
          · refine Or.inr ?_
            have h1t : assignInj (k + 1) i₁ i₂ j₀ (phpVar (k + 1) a j) = true :=
              Bool.eq_true_of_not_eq_false h1
            apply Bool.eq_false_iff.mpr
            intro h2t
            have hdm1 := phpVar_div_mod hn a j
            have hdm2 := phpVar_div_mod hn b j
            dsimp only [assignInj] at h1t h2t
            rw [hdm1.1, hdm1.2] at h1t
            rw [hdm2.1, hdm2.2] at h2t
            have he1 :
                (if a.val = i₁.val ∨ a.val = i₂.val then j₀.val
                 else skipHole j₀.val (rankExcl i₁.val i₂.val a.val)) = j.val :=
              of_decide_eq_true h1t
            have he2 :
                (if b.val = i₁.val ∨ b.val = i₂.val then j₀.val
                 else skipHole j₀.val (rankExcl i₁.val i₂.val b.val)) = j.val :=
              of_decide_eq_true h2t
            have hmatch : a.val = i₁.val ∧ b.val = i₂.val ∧ j.val = j₀.val := by
              split at he1
              · split at he2
                · omega
                · exact absurd (he2.trans he1.symm) (skipHole_ne j₀.val _)
              · split at he2
                · exact absurd (he1.trans he2.symm) (skipHole_ne j₀.val _)
                · rename_i ha_out hb_out
                  have ha1 : a.val ≠ i₁.val := fun h => ha_out (Or.inl h)
                  have ha2 : a.val ≠ i₂.val := fun h => ha_out (Or.inr h)
                  have hb1 : b.val ≠ i₁.val := fun h => hb_out (Or.inl h)
                  have hb2 : b.val ≠ i₂.val := fun h => hb_out (Or.inr h)
                  have hlt := skipHole_strictMono (j₀ := j₀.val)
                    (rankExcl_strictMono hi₁₂ hab ha1 ha2 hb1 hb2)
                  exact absurd (he1.trans he2.symm) (Nat.ne_of_lt hlt)
            have ha' : a = i₁ := Fin.ext hmatch.1
            have hb' : b = i₂ := Fin.ext hmatch.2.1
            have hj' : j = j₀ := Fin.ext hmatch.2.2
            subst ha' hb' hj'
            exact hne rfl

/-- **Linear and Quadratic Total Symbol Space Lower Bounds from Clause Width & Sensitivity:**
1. Any minimally unsatisfiable CNF containing a clause of width `≥ W` forces `W ≤ totalSymbolSpace`
   and `(dedupLits cnf).length ≤ stepTime` in Frege, Extended Frege, and `AC⁰`-Frege blackboard
   refutations.
2. On `phpCNF n`, every Frege, EF, and `AC⁰`-Frege blackboard refutation requires linear
   `n ≤ totalSymbolSpace` and `(phpCNF n).length ≤ stepTime` (with `n + 1 ≤ stepTime`), whereas
   Cutting Planes requires only `cpLineSpace ≤ 4` and `O(n^3)` steps.
3. Under Resolution high-width / boundary-sensitivity conditions (`expanderTseitin3CNF` and
   general `res_total_space_quadratic_in_width`), Resolution total literal space scales quadratically
   (`(w - k) ^ 2 / 8 ≤ resTotalSpace`), while Cutting Planes holds line space `≤ 5`. -/
theorem linear_totalSpace_of_high_clause_width_or_sensitivity :
    (∀ {n : Nat} {cnf : CNF n} (W : Nat),
      MinimallyUnsat cnf →
      (∃ c ∈ cnf, W ≤ c.length) →
      (∀ π : FregeBlackboardDeriv (cnf.map clauseToBalBForm) .bot,
        W ≤ π.totalSymbolSpace ∧ (dedupLits cnf).length ≤ π.stepTime) ∧
      (∀ π : EFBlackboardDeriv (cnf.map clauseToPForm) .bot,
        W ≤ π.totalSymbolSpace ∧ (dedupLits cnf).length ≤ π.stepTime) ∧
      (∀ (d : Nat) (π : AC0FregeBlackboardDeriv d cnf),
        W ≤ π.totalSymbolSpace ∧ (dedupLits cnf).length ≤ π.stepTime)) ∧
    (∀ n : Nat,
      (∀ π : FregeBlackboardDeriv ((phpCNF n).map clauseToBalBForm) .bot,
        n ≤ π.totalSymbolSpace ∧ (phpCNF n).length ≤ π.stepTime ∧ n + 1 ≤ π.stepTime) ∧
      (∀ π : EFBlackboardDeriv ((phpCNF n).map clauseToPForm) .bot,
        n ≤ π.totalSymbolSpace ∧ (phpCNF n).length ≤ π.stepTime ∧ n + 1 ≤ π.stepTime) ∧
      (∀ (d : Nat) (π : AC0FregeBlackboardDeriv d (phpCNF n)),
        n ≤ π.totalSymbolSpace ∧ (phpCNF n).length ≤ π.stepTime ∧ n + 1 ≤ π.stepTime) ∧
      (∃ π_cp : CPSpaceProof (phpCNF n),
        cpLineSpace π_cp ≤ 4 ∧ π_cp.steps.length ≤ 12 * (n + 1) ^ 3 + 20)) ∧
    (∀ {n : Nat} {cnf : CNF n} (k w : Nat),
      cnfWidth cnf ≤ k → k ≤ w → (∀ π_dag : DAGResProof cnf, w ≤ π_dag.width) →
      ∀ π_res : ResSpaceProof cnf,
        (w - k) ^ 2 / 8 ≤ resTotalSpace π_res ∧ w - k ≤ resClauseSpace π_res) ∧
    (∀ (m : Nat) (hm : 1208 ≤ m),
      let A := explicitExpanderMat m
      let hwt := explicitExpanderMat_exactRowWeight m (by omega)
      ∃ b : Fin (2 * m) → Bool,
        (expanderTseitin3CNF A hwt b).Unsatisfiable ∧
        (∀ π_res : ResSpaceProof (expanderTseitin3CNF A hwt b),
          m / 4832 - 3 ≤ resClauseSpace π_res ∧
          (m / 4832 - 3) ^ 2 / 8 ≤ resTotalSpace π_res) ∧
        (∃ π_cp : CPSpaceProof (expanderTseitin3CNF A hwt b), cpLineSpace π_cp ≤ 5)) := by
  refine ⟨?_, fun n => ?_, ?_, ?_⟩
  · intro n cnf W hmu ⟨c, hc, hW⟩
    have hdown := minimallyUnsat_must_download_all_clauses hmu
    refine ⟨fun π => ?_, fun π => ?_, fun d π => ?_⟩
    · have h := hdown.1 π
      exact ⟨Nat.le_trans hW (h.1 c hc).2.2, h.2⟩
    · have h := hdown.2.1 π
      exact ⟨Nat.le_trans hW (h.1 c hc).2.2, h.2⟩
    · have h := hdown.2.2 d π
      exact ⟨Nat.le_trans hW (h.1 c hc).2.2, h.2⟩
  · have hmu := phpCNF_minimally_unsat n
    have hdown := minimallyUnsat_must_download_all_clauses hmu
    have htot_mem : phpTotalityClause n ⟨0, Nat.succ_pos n⟩ ∈ phpCNF n :=
      phpTotalityClause_mem_phpCNF n ⟨0, Nat.succ_pos n⟩
    have htot_len : (phpTotalityClause n ⟨0, Nat.succ_pos n⟩).length = n := by
      simp [phpTotalityClause, List.length_map, List.length_finRange]
    have hdedup := dedupLits_phpCNF_length n
    have hge := phpCNF_length_ge n
    refine ⟨fun π => ?_, fun π => ?_, fun d π => ?_, ?_⟩
    · have h := hdown.1 π
      have hsym : n ≤ π.totalSymbolSpace :=
        Nat.le_trans (Nat.le_of_eq htot_len.symm) (h.1 _ htot_mem).2.2
      have htime : (phpCNF n).length ≤ π.stepTime := by
        simpa [hdedup] using h.2
      exact ⟨hsym, htime, Nat.le_trans hge htime⟩
    · have h := hdown.2.1 π
      have hsym : n ≤ π.totalSymbolSpace :=
        Nat.le_trans (Nat.le_of_eq htot_len.symm) (h.1 _ htot_mem).2.2
      have htime : (phpCNF n).length ≤ π.stepTime := by
        simpa [hdedup] using h.2
      exact ⟨hsym, htime, Nat.le_trans hge htime⟩
    · have h := hdown.2.2 d π
      have hsym : n ≤ π.totalSymbolSpace :=
        Nat.le_trans (Nat.le_of_eq htot_len.symm) (h.1 _ htot_mem).2.2
      have htime : (phpCNF n).length ≤ π.stepTime := by
        simpa [hdedup] using h.2
      exact ⟨hsym, htime, Nat.le_trans hge htime⟩
    · exact blackboard_proof_space_grand_atlas.2.2.2.2.2.2.2.2.1 n |>.1
  · intro n cnf k w hk hkw hw π_res
    exact blackboard_proof_space_grand_atlas.2.2.2.2.2.2.2.1 k w hk hkw hw π_res
  · intro m hm
    dsimp only
    obtain ⟨b, _hw, hcp, _hf2, _hpcr, hres⟩ :=
      blackboard_proof_space_grand_atlas.2.2.2.2.2.2.2.2.2 m hm
    obtain ⟨π_cp, hπ_cp⟩ := hcp
    exact ⟨b, cpSpace_sound π_cp, hres, ⟨π_cp, hπ_cp⟩⟩

/-! ## Section 3: Conjunction-Packing Formula-Space vs. Total-Symbol-Space Tradeoff -/

private def balAndList : List BForm → BForm
  | [] => .top
  | [φ] => φ
  | φ :: ψ :: rest => .and φ (balAndList (ψ :: rest))

private theorem sum_map_le_bSize_balAndList :
    ∀ fs : List BForm, (fs.map BForm.bSize).sum ≤ (balAndList fs).bSize
  | [] => by simp [balAndList, BForm.bSize]
  | [φ] => by simp [balAndList]
  | φ :: ψ :: rest => by
      have ih := sum_map_le_bSize_balAndList (ψ :: rest)
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      dsimp only [balAndList, BForm.bSize]
      omega

private theorem phpTotalityConj_quadratic_bSize (n : Nat) :
    n * (n + 1) ≤
      (balAndList ((List.finRange (n + 1)).map
        (fun i => clauseToBalBForm (phpTotalityClause n i)))).bSize := by
  have hsum := sum_map_le_bSize_balAndList
    ((List.finRange (n + 1)).map (fun i => clauseToBalBForm (phpTotalityClause n i)))
  have hbound : n * (n + 1) ≤
      (((List.finRange (n + 1)).map
        (fun i => clauseToBalBForm (phpTotalityClause n i))).map BForm.bSize).sum := by
    have aux : ∀ l : List (Fin (n + 1)),
        l.length * n ≤
          ((l.map (fun i => clauseToBalBForm (phpTotalityClause n i))).map BForm.bSize).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
          have hx := length_le_bSize_clauseToBalBForm (phpTotalityClause n x)
          have hxn : n ≤ (clauseToBalBForm (phpTotalityClause n x)).bSize := by
            simpa [phpTotalityClause, List.length_map, List.length_finRange] using hx
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          nlinarith
    have hfin := aux (List.finRange (n + 1))
    rw [List.length_finRange] at hfin
    exact Nat.le_trans (by rw [Nat.mul_comm]) hfin
  exact Nat.le_trans hbound hsum

/-- **Conjunction-Packing Formula-Space vs. Total-Symbol-Space Tradeoff:**
Packing active blackboard formulas into a single iterated conjunction collapses blackboard formula
count to at most `5` slots (`formulaSpace ≤ 5`, `slotFormulaSpace ≤ 5`), yet total symbol space and
step time reveal the exact separation between formula-count space and symbol/literal space:
1. **Frege:** Every `DAGFregeDeriv` compresses to `≤ 5` formula slots with linear-in-`dagSize`
   total symbol space and quadratic step time, and every `FregeBlackboardDeriv` compresses to `≤ 5`
   slots in quadratic step time; on `phpCNF n`, even `≤ 5`-slot Frege refutations require
   `n ≤ totalSymbolSpace` and `(phpCNF n).length ≤ stepTime`, while simultaneously packing all
   `n + 1` totality clauses incurs quadratic symbol size `n * (n + 1)`.
2. **Extended Frege:** Every `EFBlackboardDeriv` compresses to `≤ 5` formula slots with
   `≤ 70 * rawTotalSymbolSpace + 85` total symbol space, while on `phpCNF n` every `≤ 5`-slot EF
   refutation still incurs `n ≤ totalSymbolSpace` and `(phpCNF n).length ≤ stepTime`.
3. **`AC⁰` Depth-Bump:** Every depth-`d` `AC⁰`-Frege blackboard proof compresses to depth `d + 1` in
   `≤ 5` formula slots with quadratic total symbol space `≤ 5 * S ^ 2 + 5 * S + 5`, while `phpCNF n`
   still forces `n ≤ totalSymbolSpace`, `(phpCNF n).length ≤ stepTime`, and superpolynomial Hilbert
   symbol size.
4. **Narrow Expander Tseitin Separation:** On `expanderTseitin3CNF` (`1208 ≤ m`), Extended Frege
   refutes in `≤ 5` formula slots (and Cutting Planes in `≤ 5` lines), whereas Resolution requires
   quadratic `(m / 4832 - 3) ^ 2 / 8 ≤ resTotalSpace`. -/
theorem frege_conjunction_packing_quadratic_total_space :
    (∀ {hyps : List BForm} {goal : BForm} (π : DAGFregeDeriv hyps goal),
      ∃ b : FregeBlackboardDeriv hyps goal,
        b.formulaSpace ≤ 5 ∧ b.slotFormulaSpace ≤ 5 ∧
        b.stepTime ≤ 6 * π.dagLines ^ 2 + 15 * π.dagLines + 4 ∧
        b.totalSymbolSpace ≤ 40 * π.dagSize + 35) ∧
    (∀ n : Nat,
      (∀ π : FregeBlackboardDeriv ((phpCNF n).map clauseToBalBForm) .bot,
        ∃ b : FregeBlackboardDeriv ((phpCNF n).map clauseToBalBForm) .bot,
          b.formulaSpace ≤ 5 ∧ b.slotFormulaSpace ≤ 5 ∧
          b.stepTime ≤ 6 * (π.stepTime + 3) ^ 2 + 15 * (π.stepTime + 3) + 4 ∧
          n ≤ b.totalSymbolSpace ∧ (phpCNF n).length ≤ b.stepTime) ∧
      n * (n + 1) ≤
        (balAndList ((List.finRange (n + 1)).map
          (fun i => clauseToBalBForm (phpTotalityClause n i)))).bSize) ∧
    (∀ n : Nat,
      ∀ π : EFBlackboardDeriv ((phpCNF n).map clauseToPForm) .bot,
        ∃ b : EFBlackboardDeriv ((phpCNF n).map clauseToPForm) .bot,
          b.formulaSpace ≤ 5 ∧ b.slotFormulaSpace ≤ 5 ∧
          b.totalSymbolSpace ≤ 70 * π.rawTotalSymbolSpace + 85 ∧
          n ≤ b.totalSymbolSpace ∧ (phpCNF n).length ≤ b.stepTime) ∧
    (∀ (n d : Nat),
      (∀ π : AC0FregeBlackboardDeriv d (phpCNF n),
        ∃ b : AC0FregeBlackboardDeriv (d + 1) (phpCNF n),
          b.formulaSpace ≤ 5 ∧ b.slotFormulaSpace ≤ 5 ∧
          b.stepTime ≤ π.stepTime * (4 * π.rawTotalSymbolSpace + 9) + 3 ∧
          b.totalSymbolSpace ≤ 5 * π.rawTotalSymbolSpace ^ 2 + 5 * π.rawTotalSymbolSpace + 5 ∧
          n ≤ b.totalSymbolSpace ∧ (phpCNF n).length ≤ b.stepTime)) ∧
    (∀ (m : Nat) (hm : 1208 ≤ m),
      let A := explicitExpanderMat m
      let hwt := explicitExpanderMat_exactRowWeight m (by omega)
      ∃ b : Fin (2 * m) → Bool,
        (∃ π_ef : EFBlackboardDeriv ((expanderTseitin3CNF A hwt b).map clauseToPForm) .bot,
          π_ef.formulaSpace ≤ 5 ∧ π_ef.slotFormulaSpace ≤ 5) ∧
        (∃ π_cp : CPSpaceProof (expanderTseitin3CNF A hwt b), cpLineSpace π_cp ≤ 5) ∧
        (∀ π_res : ResSpaceProof (expanderTseitin3CNF A hwt b),
          (m / 4832 - 3) ^ 2 / 8 ≤ resTotalSpace π_res)) := by
  have hlin := linear_totalSpace_of_high_clause_width_or_sensitivity
  refine ⟨?_, fun n => ?_, fun n π => ?_, fun n d π => ?_, fun m hm => ?_⟩
  · intro hyps goal π
    obtain ⟨b, h1, h2, h3, h4⟩ := frege_constant_formula_space_simulation π
    exact ⟨b, h1, h2, h3, h4⟩
  · refine ⟨fun π => ?_, phpTotalityConj_quadratic_bSize n⟩
    obtain ⟨b, hb1, hb2, hb3⟩ := frege_constant_formula_space_completeness.1 π
    have hphp := (hlin.2.1 n).1 b
    exact ⟨b, hb1, hb2, hb3, hphp.1, hphp.2.1⟩
  · obtain ⟨b, hb1, hb2, _hb3, hb4⟩ := ef_constant_formula_space_completeness.1 π
    have hphp := (hlin.2.1 n).2.1 b
    exact ⟨b, hb1, hb2, hb4, hphp.1, hphp.2.1⟩
  · obtain ⟨b, hb1, hb2, hb3, hb4⟩ := ac0Frege_depth_bump_constant_formula_space π
    have hphp := (hlin.2.1 n).2.2.1 (d + 1) b
    exact ⟨b, hb1, hb2, hb3, hb4, hphp.1, hphp.2.1⟩
  · dsimp only
    obtain ⟨b, hunsat, hres, hcp⟩ := hlin.2.2.2 m hm
    let cnf := expanderTseitin3CNF (explicitExpanderMat m)
      (explicitExpanderMat_exactRowWeight m (by omega)) b
    have hsem : ∀ ρ : Nat → Bool,
        (∀ h ∈ cnf.map clauseToPForm, h.eval ρ = true) → PForm.bot.eval ρ = true := by
      intro ρ hρ
      let a : Assignment (m + 5 * (2 * m)) := fun v => ρ v.val
      have hfalse := hunsat a
      have ha_true : cnf.eval a = true := by
        refine List.all_eq_true.mpr fun c hc => ?_
        have hce := hρ (clauseToPForm c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
        have hagree : ∀ c₀ : Clause (m + 5 * (2 * m)), (clauseToPForm c₀).eval ρ = c₀.eval a := by
          intro c₀
          induction c₀ with
          | nil => rfl
          | cons l ls ih =>
              have hl : (litToPForm l).eval ρ = l.eval a := by
                dsimp only [litToPForm, Lit.eval, PForm.neg, a]
                cases l.sign <;> simp [PForm.eval]
              dsimp only [clauseToPForm, Clause.eval]
              rw [PForm.eval_or, List.any_cons, hl, ih]
              rfl
        rw [hagree c] at hce
        exact hce
      rw [ha_true] at hfalse
      cases hfalse
    exact ⟨b, ef_constant_formula_space_completeness.2.2 _ .bot hsem, hcp,
      fun π_res => (hres π_res).2⟩

/-! ## Section 4: Propositional Proof-Space Complexity Grand Atlas -/

/-- **Propositional Proof-Space Complexity Grand Atlas:**
Master synthesis across the entire propositional proof-space hierarchy:
1. **Resolution / Cutting Planes / PCR Linear Simulations & Worst-Case Upper Bounds:**
   `Res → CP (+3)`, `Res → PCR_F (+6)`, and worst-case bounds `Res ≤ n + 2`, `PCR_F ≤ n + 8`,
   `CP ≤ 5` on all unsatisfiable CNFs.
2. **Clique-Coloring `CP` Tradeoff, `PCR`-vs-Width Transfer, `Res` Total-Space Lower Bound, `PHP`,
   and Expander Tseitin Separations:** Constant-line `CP` requires exponential steps `2 ^ t - 2`
   on Clique-Coloring, `CP` solves `phpCNF` in `≤ 4` lines while `PCR_F` needs `> n / 4`, and
   width-`3` `expanderTseitin3CNF` separates `CP (≤ 5)` / `PCR(𝔽₂)` poly-size from `PCR_F`
   `Ω(√m)` monomial space, `Res` `Ω(m)` clause space, and `Res` quadratic `Ω(m^2)` total space.
3. **Esteban–Torán Tree-Like Strahler Equivalence:** Exact equality between `TreeBBDeriv`
   formula space and `strahlerRank`, `Nat.log2 size + 2` upper bounds for `TreeFregeProof` and
   `TreeResProof`, and tight `k + 1` witness on `completeBinaryTree` and `completeFregeProof`.
4. **`AC⁰` vs. `AC⁰[2]` Tseitin Separation & `AC⁰` PHP Superpolynomial Lower Bound:** Depth-`d`
   `AC⁰`-Frege requires exponential size on `benSassonTseitin n` (which `AC⁰[2]` depth-`6` refutes
   polynomially) and superpolynomial size on `phpCNF n`.
5. **Constant Formula-Space `≤ 5` Collapse (`Frege`, `EF`, `AC⁰` Depth-Bump):** Unbounded-depth
   `Frege` and `EF` collapse formula count to `≤ 5` on all derivations, and depth-`d` `AC⁰`-Frege
   collapses to depth `d + 1` in `≤ 5` formulas with quadratic `5 * S^2 + 5 * S + 5` symbol space.
6. **Minimal Unsatisfiability, Linear `PHP` Symbol-Space Barrier, & Conjunction-Packing Tradeoff:**
   Every `MinimallyUnsat` CNF (including `phpCNF n`) forces all clauses to be downloaded, yielding
   linear `n ≤ totalSymbolSpace` and `(phpCNF n).length ≤ stepTime` even for `≤ 5`-formula Frege,
   EF, and `AC⁰`-Frege proofs alongside quadratic conjunction-packing and Resolution total-space
   tradeoffs. -/
theorem propositional_proof_space_grand_atlas :
    (∀ {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf),
      ∃ π_cp : CPSpaceProof cnf, cpLineSpace π_cp ≤ resClauseSpace π + 3) ∧
    (∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf),
      ∃ π_pcr : PCRSpaceProof F cnf, pcrMonomialSpace π_pcr ≤ resClauseSpace π + 6) ∧
    (∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable →
      ∃ π_res : ResSpaceProof cnf, resClauseSpace π_res ≤ n + 2) ∧
    (∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable →
      ∃ π_pcr : PCRSpaceProof F cnf, pcrMonomialSpace π_pcr ≤ n + 8) ∧
    (∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable →
      ∃ π_cp : CPSpaceProof cnf, cpLineSpace π_cp ≤ 5) ∧
    (∀ (t n : Nat), 2 ≤ t → 2048 * t ^ 8 ≤ n →
      ∃ π : CPSpaceProof (PNP.MonotoneKWAndRazborovBarrier.cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        cpLineSpace π ≤ 5 ∧ 2 ^ t ≤ π.steps.length + 2 ∧
        (∀ π' : CPSpaceProof
            (PNP.MonotoneKWAndRazborovBarrier.cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
          2 ^ t - 2 ≤ π'.steps.length)) ∧
    (∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n} (k s : Nat),
      cnfWidth cnf ≤ k →
      (∀ π_pcr : PCRSpaceProof F cnf, pcrMonomialSpace π_pcr ≤ s →
        ∃ π_res : DAGResProof cnf, π_res.width ≤ 2 * s * (s + 1) + k)) ∧
    (∀ {n : Nat} {cnf : CNF n} (k w : Nat),
      cnfWidth cnf ≤ k → k ≤ w → (∀ π_dag : DAGResProof cnf, w ≤ π_dag.width) →
      ∀ π_res : ResSpaceProof cnf, (w - k) ^ 2 / 8 ≤ resTotalSpace π_res ∧
        w - k ≤ resClauseSpace π_res) ∧
    (∀ n : Nat,
      (∃ π_cp : CPSpaceProof (phpCNF n),
        cpLineSpace π_cp ≤ 4 ∧ π_cp.steps.length ≤ 12 * (n + 1) ^ 3 + 20) ∧
      (∀ (F : Type) [Field F] (π_pcr : PCRSpaceProof F (phpCNF n)),
        n / 4 < pcrMonomialSpace π_pcr)) ∧
    (∀ (m : Nat) (hm : 1208 ≤ m),
      let A := explicitExpanderMat m
      let hwt := explicitExpanderMat_exactRowWeight m (by omega)
      ∃ b : Fin (2 * m) → Bool,
        cnfWidth (expanderTseitin3CNF A hwt b) ≤ 3 ∧
        (∃ π_cp : CPSpaceProof (expanderTseitin3CNF A hwt b), cpLineSpace π_cp ≤ 5) ∧
        (∃ π_f2 : PCRSpaceProof (ZMod 2) (expanderTseitin3CNF A hwt b),
          π_f2.steps.length ≤ 7512 * m + 1 ∧ pcrSpaceMaxDegree π_f2 ≤ 3) ∧
        (∀ (F : Type) [Field F] (π_pcr : PCRSpaceProof F (expanderTseitin3CNF A hwt b)),
          m / 4832 < 2 * pcrMonomialSpace π_pcr * (pcrMonomialSpace π_pcr + 1) + 4) ∧
        (∀ π_res : ResSpaceProof (expanderTseitin3CNF A hwt b),
          m / 4832 - 3 ≤ resClauseSpace π_res ∧
          (m / 4832 - 3) ^ 2 / 8 ≤ resTotalSpace π_res)) ∧
    (∀ {α : Type} (isLeaf : α → Bool) (isNode : α → α → α → Bool),
      (∀ t : BinDerivTree α, t.isValid isLeaf isNode = true →
        ∃ π : TreeBBDeriv isLeaf isNode t.root,
          π.formulaSpace = strahlerRank t ∧ π.stepTime = t.nodeCount) ∧
      (∀ (goal : α) (π : TreeBBDeriv isLeaf isNode goal),
        ∃ t : BinDerivTree α, t.isValid isLeaf isNode = true ∧ t.root = goal ∧
          strahlerRank t ≤ π.formulaSpace)) ∧
    (∀ {φ : BForm} (π : TreeFregeProof φ),
      ∃ b : FregeBlackboardDeriv [] φ,
        b.formulaSpace ≤ b.slotFormulaSpace ∧
        b.slotFormulaSpace ≤ strahlerRank (treeFregeToBinTree π) + 1 ∧
        b.slotFormulaSpace ≤ Nat.log2 π.treeSize + 2 ∧
        b.stepTime ≤ 2 * π.treeSize) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : TreeResProof cnf),
      ∃ b : ResSpaceProof cnf,
        resClauseSpace b ≤ strahlerRank (treeResToBinTree π.tree) + 1 ∧
        resClauseSpace b ≤ Nat.log2 π.tree.leaves + 2 ∧
        resClauseSpace b ≤ Nat.log2 π.tree.size + 2 ∧
        b.steps.length ≤ 2 * π.tree.size) ∧
    (∀ k : Nat,
      (∀ π : TreeBBDeriv (completeIsLeaf k) completeIsNode (k, 0),
        k + 1 ≤ π.formulaSpace ∧ Nat.log2 (2 ^ k) + 1 ≤ π.formulaSpace) ∧
      (∃ π₀ : TreeBBDeriv (completeIsLeaf k) completeIsNode (k, 0),
        π₀.formulaSpace = k + 1 ∧ π₀.formulaSpace = Nat.log2 (2 ^ k) + 1 ∧
        (completeTreeAt k 0).leaves = 2 ^ k) ∧
      strahlerRank (treeFregeToBinTree (completeFregeProof k)) = k + 1 ∧
      (treeFregeToBinTree (completeFregeProof k)).leaves = 2 ^ (k + 1) - 1 ∧
      Nat.log2 (treeFregeToBinTree (completeFregeProof k)).leaves + 1 = k + 1) ∧
    ((∀ (d n : Nat), (200 * (5 ^ (d + 4)) ^ 2) ^ (5 ^ (d + 5)) ≤ n →
        ∀ (π : AC0FregeDerivation (benSassonTseitin n) d ⟨[], []⟩),
          4 ≤ natRoot (5 ^ (d + 5)) n ∧ 2 ^ (natRoot (5 ^ (d + 5)) n) ≤ π.symbolSize) ∧
      (∀ (n : Nat), 1 ≤ n →
        ∃ π : AC02BoundedProof (benSassonTseitin n) 6,
          π.proof.stepCount ≤ 2 ^ 14 * (n + 2) ^ 4 ∧
          π.proof.symbolSize ≤ 2 ^ 25 * (n + 2) ^ 6) ∧
      (∀ (d k C : Nat), ∃ n : Nat, 2 ≤ n ∧
        ∀ (π : AC0FregeRefutation (phpCNF n) d), C * (n + 2) ^ k < π.symbolSize)) ∧
    ((∀ {hyps : List BForm} {goal : BForm} (π : FregeBlackboardDeriv hyps goal),
        ∃ b : FregeBlackboardDeriv hyps goal,
          b.formulaSpace ≤ 5 ∧ b.slotFormulaSpace ≤ 5 ∧
          b.stepTime ≤ 6 * (π.stepTime + 3) ^ 2 + 15 * (π.stepTime + 3) + 4) ∧
      (∀ {hyps : List PForm} {goal : PForm} (π : EFBlackboardDeriv hyps goal),
        ∃ b : EFBlackboardDeriv hyps goal,
          b.formulaSpace ≤ 5 ∧ b.slotFormulaSpace ≤ 5 ∧
          b.stepTime ≤ 3 * π.stepTime ^ 3 + 6 * π.stepTime ^ 2 + 11 * π.stepTime + 7 ∧
          b.totalSymbolSpace ≤ 70 * π.rawTotalSymbolSpace + 85) ∧
      (∀ {n d : Nat} {cnf : CNF n} (π : AC0FregeBlackboardDeriv d cnf),
        ∃ b : AC0FregeBlackboardDeriv (d + 1) cnf,
          b.formulaSpace ≤ 5 ∧ b.slotFormulaSpace ≤ 5 ∧
          b.stepTime ≤ π.stepTime * (4 * π.rawTotalSymbolSpace + 9) + 3 ∧
          b.totalSymbolSpace ≤ 5 * π.rawTotalSymbolSpace ^ 2 + 5 * π.rawTotalSymbolSpace + 5)) ∧
    ((∀ {n : Nat} {cnf : CNF n} (W : Nat),
        MinimallyUnsat cnf → (∃ c ∈ cnf, W ≤ c.length) →
        (∀ π : FregeBlackboardDeriv (cnf.map clauseToBalBForm) .bot,
          W ≤ π.totalSymbolSpace ∧ (dedupLits cnf).length ≤ π.stepTime) ∧
        (∀ π : EFBlackboardDeriv (cnf.map clauseToPForm) .bot,
          W ≤ π.totalSymbolSpace ∧ (dedupLits cnf).length ≤ π.stepTime) ∧
        (∀ (d : Nat) (π : AC0FregeBlackboardDeriv d cnf),
          W ≤ π.totalSymbolSpace ∧ (dedupLits cnf).length ≤ π.stepTime)) ∧
      (∀ n : Nat,
        MinimallyUnsat (phpCNF n) ∧
        (∀ π : FregeBlackboardDeriv ((phpCNF n).map clauseToBalBForm) .bot,
          n ≤ π.totalSymbolSpace ∧ (phpCNF n).length ≤ π.stepTime ∧ n + 1 ≤ π.stepTime) ∧
        (∀ π : EFBlackboardDeriv ((phpCNF n).map clauseToPForm) .bot,
          n ≤ π.totalSymbolSpace ∧ (phpCNF n).length ≤ π.stepTime ∧ n + 1 ≤ π.stepTime) ∧
        (∀ (d : Nat) (π : AC0FregeBlackboardDeriv d (phpCNF n)),
          n ≤ π.totalSymbolSpace ∧ (phpCNF n).length ≤ π.stepTime ∧ n + 1 ≤ π.stepTime))) := by
  have hatlas := blackboard_proof_space_grand_atlas
  have hlin := linear_totalSpace_of_high_clause_width_or_sensitivity
  refine ⟨hatlas.1, hatlas.2.1, hatlas.2.2.1, hatlas.2.2.2.1, hatlas.2.2.2.2.1,
    hatlas.2.2.2.2.2.1, hatlas.2.2.2.2.2.2.1, hatlas.2.2.2.2.2.2.2.1,
    hatlas.2.2.2.2.2.2.2.2.1, hatlas.2.2.2.2.2.2.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α isLeaf isNode
    exact treeLike_formula_space_eq_strahler isLeaf isNode
  · intro φ π
    obtain ⟨b, hb⟩ := treeFrege_space_le_log_size π
    exact ⟨b, hb⟩
  · intro n cnf π
    obtain ⟨b, hb⟩ := treeRes_space_le_log_size π
    exact ⟨b, hb⟩
  · intro k
    have h1 := completeBinaryTree_requires_log_treeSpace k
    have h2 := completeFregeProof_strahler_and_leaves k
    exact ⟨h1.1, h1.2, h2.1, h2.2.1, h2.2.2⟩
  · refine ⟨ac02_vs_ac0_tseitin_separation.1, ac02_vs_ac0_tseitin_separation.2.2.1,
      fun d k C => ac0_frege_php_superpoly_lower_bound d k C⟩
  · refine ⟨frege_constant_formula_space_completeness.1, ef_constant_formula_space_completeness.1,
      fun π => ?_⟩
    obtain ⟨b, hb⟩ := ac0Frege_depth_bump_constant_formula_space π
    exact ⟨b, hb⟩
  · refine ⟨hlin.1, fun n => ?_⟩
    have hphp := hlin.2.1 n
    exact ⟨phpCNF_minimally_unsat n, hphp.1, hphp.2.1, hphp.2.2.1⟩

end PNP.TotalSymbolSpaceLowerBoundsAndAtlas
