/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFFregeStrategyCore
import PNP.QBFStrategyLowerBounds
import PNP.TC0FregeParitySim
import PNP.TC0FregeSimulations

/-!
# QBF Frege Simulations & Genuine `AC⁰-Frege + ∀-red ⊊_p TC⁰-Frege + ∀-red` Separation

Building on `PNP.QBFFregeStrategyCore`, `PNP.QBFStrategyLowerBounds`, `PNP.TC0FregeParitySim`, and
`PNP.TC0FregeSimulations`, this module establishes the core line-based QBF Frege simulations
(complemented by `TC⁰-Frege + ∀-red ≤_p Frege + ∀-red` in `PNP.QBFFregeGenuineTransfer`) and
proves the unconditional genuine QBF exponential separation
`AC⁰-Frege + ∀-red ⊊_p TC⁰-Frege + ∀-red` on the Beyersdorff–Chew–Janota `QParity_n` family
(Beyersdorff–Bonacina–Chew–Janjic, *ITCS 2016* / *JACM 2019*, `ECCC TR16-005` & `TR16-048`):

1. **QBF Frege Hierarchy `p`-Simulations:**
   - `qures_p_simulates_in_qAC0Frege` & `qres_p_simulates_in_qAC0Frege`: depth-`1` polynomial
     simulation of both `Q-Res` and `QU-Res` in `AC⁰-Frege + ∀-red` (`QAC0FregeProof 1 Φ`),
     peeling deeper universal literals via decreasing-level `∀-red` + weakening.
   - `qAC0Frege_p_simulates_in_qTC0Frege`: zero-overhead embedding of `AC⁰-Frege + ∀-red` into
     `TC⁰-Frege + ∀-red`.
   - `qFrege_p_simulates_in_qEF`: zero-overhead embedding of `Frege + ∀-red` into `EF + ∀-red`.
     (The middle Buss `NC¹` counting link `TC⁰-Frege + ∀-red ≤_p Frege + ∀-red` and the complete
     assembled hierarchy theorem are proved in `PNP.QBFFregeGenuineTransfer`.)

2. **Propositional Easiness of `QParity_n` (`qparity_propositional_restriction_poly_res`):**
   - Proves that fixing only `z = false` or `z = true` leaves `qparityMatrix n` satisfiable
     (`qparity_fixed_z_satisfiable`), while fixing any counterexample input `(x, z = parity x)`
     has an explicit `O(n)`-step (`≤ 4 * n + 4`) `DAGResProof` (`qparity_fixed_xz_poly_res`), and
     the full universal expansion `z = false ∧ z = true` has an explicit `≤ 18 * n + 4`
     `DAGResProof` (re-exporting `forallExpRes_qparity_poly_refutation`). Thus `QParity_n`
     carries zero propositional hardness: its hardness is 100% genuine QBF quantifier alternation.

3. **Theorem 2 — Unconditional Genuine Exponential Separation `AC⁰-Frege + ∀-red ⊊_p TC⁰-Frege + ∀-red`:**
   - `qac0Frege_qparity_exp_lower_bound` & `qac0Frege_qparity_superpoly_lower_bound`: combining
     `qAC0Frege_extracts_ac0_strategy`, `qparity_unique_winning_strategy`, and
     `AC0ParityLowerBound`, proves every depth-`d` `AC⁰-Frege + ∀-red` refutation of `qparityPCNF n`
     requires exponential size (`3 ^ ℓ ≤ 4 * (n + 4 * π.symbolSize + 2)` for
     `16 * ((2 * ℓ) ^ (d + 3) + 1) ^ 2 ≤ n + 1`).
   - `qtc0Frege_qparity_poly_refutation`: constructs an explicit constant-depth (`d = 4`),
     polynomial-size `QTC0FregeProof 4 (qparityPCNF n)` refutation using `parityPKT`, inductive
     `pkt_xor_cons` chain reasoning, and two `∀-red` steps on `z`.
   - `qtc0Frege_exponentially_separates_from_qac0Frege` & `qac0Frege_cannot_p_simulate_qtc0Frege`:
     packages the complete unconditional strict `p`-separation.

## Related Mechanizations

Zero prior formalization of QBF Frege proof calculi, `C-Frege + ∀-red` strategy extraction, or
`QParity_n` Frege separations exists in Lean, Coq/Rocq, or Isabelle/HOL: `cslib-frontier`
(`Logics/Propositional/QBF/{Arithmetization,Assignment,Blocks}.lean`,
`Computability/Complexity/Classes/Space/TQBF/*`) models QBF syntax and `IP = PSPACE` (`TQBF`),
and Axel Bergström & Tjark Weber's Isabelle AFP entry `QBF_Solver_Verification` (March 2024)
verifies QBF solvers and QDIMACS parsing, with zero QBF proof-complexity overlap.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.QBFFregeParitySeparation

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.DAGResolutionWidthSize
open PNP.AC0ParityLowerBound hiding Word Literal Term DNF Clause CNF
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.TC0Frege
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore

/-! ## Section 1: Hierarchy `p`-Simulations (`Q-Res` / `QU-Res` `≤_p` `AC⁰-Frege + ∀-red`) -/

/-- Validated incremental trace builder for `AC⁰-Frege + ∀-red` (`QPKTStep Φ` with depth `≤ d`,
uniform sequent size `≤ B`, and `pktSeqHasNoTh = true`). -/
private structure QAC0Trace (d B : Nat) (Φ : PCNF) where
  steps : List (QPKTStep Φ)
  valid : qpktStepsValid Φ [] steps = true
  depth_le : ∀ s ∈ steps, s.sequent.depth ≤ d
  no_th : ∀ s ∈ steps, pktSeqHasNoTh s.sequent = true
  size_le : ∀ s ∈ steps, s.sequent.size ≤ B

private def QAC0Trace.empty (d B : Nat) (Φ : PCNF) : QAC0Trace d B Φ where
  steps := []
  valid := rfl
  depth_le := fun _ h => by cases h
  no_th := fun _ h => by cases h
  size_le := fun _ h => by cases h

private def QAC0Trace.lines {d B : Nat} {Φ : PCNF} (t : QAC0Trace d B Φ) :
    List (PKTSequent (pcnfVarBound Φ)) :=
  qpktRun [] t.steps

private theorem QAC0Trace.lines_eq_map {d B : Nat} {Φ : PCNF} (t : QAC0Trace d B Φ) :
    t.lines = t.steps.map QPKTStep.sequent :=
  qpktRun_nil_eq_map t.steps

private theorem QAC0Trace.lines_length {d B : Nat} {Φ : PCNF} (t : QAC0Trace d B Φ) :
    t.lines.length = t.steps.length := by
  rw [t.lines_eq_map, List.length_map]

private def QAC0Trace.push {d B : Nat} {Φ : PCNF} (t : QAC0Trace d B Φ) (s : QPKTStep Φ)
    (hv : s.isValid Φ t.lines = true) (hd : s.sequent.depth ≤ d)
    (hnt : pktSeqHasNoTh s.sequent = true) (hsz : s.sequent.size ≤ B) : QAC0Trace d B Φ where
  steps := t.steps ++ [s]
  valid := by
    rw [qpktStepsValid_append, t.valid]
    simp only [qpktStepsValid, Bool.true_and, Bool.and_true]
    exact hv
  depth_le := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact t.depth_le x h1
    · rw [List.mem_singleton.mp h2]; exact hd
  no_th := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact t.no_th x h1
    · rw [List.mem_singleton.mp h2]; exact hnt
  size_le := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact t.size_le x h1
    · rw [List.mem_singleton.mp h2]; exact hsz

private theorem QAC0Trace.push_lines {d B : Nat} {Φ : PCNF} (t : QAC0Trace d B Φ) (s : QPKTStep Φ)
    (hv : s.isValid Φ t.lines = true) (hd : s.sequent.depth ≤ d)
    (hnt : pktSeqHasNoTh s.sequent = true) (hsz : s.sequent.size ≤ B) :
    (t.push s hv hd hnt hsz).lines = t.lines ++ [s.sequent] := by
  simp only [QAC0Trace.push, QAC0Trace.lines, qpktRun_append, qpktRun]

private theorem QAC0Trace.push_len {d B : Nat} {Φ : PCNF} (t : QAC0Trace d B Φ) (s : QPKTStep Φ)
    (hv : s.isValid Φ t.lines = true) (hd : s.sequent.depth ≤ d)
    (hnt : pktSeqHasNoTh s.sequent = true) (hsz : s.sequent.size ≤ B) :
    (t.push s hv hd hnt hsz).steps.length = t.steps.length + 1 := by
  simp only [QAC0Trace.push, List.length_append, List.length_singleton]

private theorem QAC0Trace.push_getElem?_old {d B : Nat} {Φ : PCNF} (t : QAC0Trace d B Φ)
    (s : QPKTStep Φ) (hv : s.isValid Φ t.lines = true) (hd : s.sequent.depth ≤ d)
    (hnt : pktSeqHasNoTh s.sequent = true) (hsz : s.sequent.size ≤ B) {k : Nat}
    (hk : k < t.steps.length) :
    (t.push s hv hd hnt hsz).lines[k]? = t.lines[k]? := by
  rw [t.push_lines s hv hd hnt hsz, List.getElem?_append_left (t.lines_length.symm ▸ hk)]

private theorem QAC0Trace.push_getElem?_new {d B : Nat} {Φ : PCNF} (t : QAC0Trace d B Φ)
    (s : QPKTStep Φ) (hv : s.isValid Φ t.lines = true) (hd : s.sequent.depth ≤ d)
    (hnt : pktSeqHasNoTh s.sequent = true) (hsz : s.sequent.size ≤ B) :
    (t.push s hv hd hnt hsz).lines[t.steps.length]? = some s.sequent := by
  rw [t.push_lines s hv hd hnt hsz, ← t.lines_length,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

private theorem steps_len_le_of_prefix_agree {d B : Nat} {Φ : PCNF} {t₁ t₂ : QAC0Trace d B Φ}
    (hag : ∀ k < t₁.steps.length, t₂.lines[k]? = t₁.lines[k]?) :
    t₁.steps.length ≤ t₂.steps.length := by
  cases htl : t₁.steps.length with
  | zero => exact Nat.zero_le _
  | succ m =>
      have hm_lt : m < t₁.lines.length := by rw [t₁.lines_length, htl]; omega
      have hget := hag m (by omega)
      rw [List.getElem?_eq_getElem hm_lt] at hget
      have hm2 : m < t₂.lines.length := (List.getElem?_eq_some_iff.mp hget).1
      rw [t₂.lines_length] at hm2
      omega

private theorem foldl_pktSeq_size_le_mul {n : Nat} (xs : List (PKTSequent n)) (B init : Nat)
    (hB : ∀ S ∈ xs, S.size ≤ B) :
    xs.foldl (fun acc S => acc + S.size) init ≤ init + xs.length * B := by
  induction xs generalizing init with
  | nil => simp only [List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
  | cons S ss ih =>
      simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
      have hS := hB S List.mem_cons_self
      have htail := ih (init + S.size) (fun T hT => hB T (List.mem_cons_of_mem _ hT))
      omega

private theorem depth_litToPKT {n : Nat} (l : PigeonholeTreeResolution.Lit n) :
    (litToPKT l).depth = 0 := by
  rcases l with ⟨v, s⟩; cases s <;> rfl

private theorem size_litToPKT_le {n : Nat} (l : PigeonholeTreeResolution.Lit n) :
    (litToPKT l).size ≤ 2 := by
  rcases l with ⟨v, s⟩; cases s <;> simp only [litToPKT, PKTFormula.size, ↓reduceIte,
    Bool.false_eq_true] <;> omega

private theorem hasNoTh_litToPKT {n : Nat} (l : PigeonholeTreeResolution.Lit n) :
    (litToPKT l).hasNoThreshold = true := by
  rcases l with ⟨v, s⟩; cases s <;> rfl

private theorem maxDepth_map_litToPKT {n : Nat} : ∀ (c : PigeonholeTreeResolution.Clause n),
    PKTFormula.depth.maxDepth (c.map litToPKT) = 0
  | [] => rfl
  | l :: ls => by
      simp only [List.map_cons, PKTFormula.depth.maxDepth, depth_litToPKT, maxDepth_map_litToPKT ls]
      rfl

private theorem sumSize_map_litToPKT_le {n : Nat} : ∀ (c : PigeonholeTreeResolution.Clause n),
    PKTFormula.size.sumSize (c.map litToPKT) ≤ 2 * c.length
  | [] => Nat.le_refl 0
  | l :: ls => by
      simp only [List.map_cons, PKTFormula.size.sumSize, List.length_cons]
      have h1 := size_litToPKT_le l
      have h2 := sumSize_map_litToPKT_le ls
      omega

private theorem all_hasNoTh_map_litToPKT {n : Nat} : ∀ (c : PigeonholeTreeResolution.Clause n),
    (c.map litToPKT).all PKTFormula.hasNoThreshold = true
  | [] => rfl
  | l :: ls => by
      simp only [List.map_cons, List.all_cons, hasNoTh_litToPKT, all_hasNoTh_map_litToPKT ls,
        Bool.and_self]

/-- Sequent encoding of a `QClause` in `QAC0FregeProof`: `⇒ c.map litToPKT`. -/
def qClauseToPKTSeq (Φ : PCNF) (c : QClause) : PKTSequent (pcnfVarBound Φ) :=
  ⟨[], (qClauseToClause (pcnfVarBound Φ) c).map litToPKT⟩

private theorem mem_qClauseToClause_iff {N : Nat} : ∀ (c : QClause)
    (_hc : ∀ l ∈ c, l.var < N) (l : PigeonholeTreeResolution.Lit N),
    l ∈ qClauseToClause N c ↔ ({ var := l.var.val, sign := l.sign } : QLit) ∈ c
  | [], _, _ => by simp only [qClauseToClause, List.not_mem_nil]
  | a :: as, hc, l => by
      have ha : a.var < N := hc a List.mem_cons_self
      have ih := mem_qClauseToClause_iff as (fun l' hl' => hc l' (List.mem_cons_of_mem _ hl')) l
      simp only [qClauseToClause, ha, ↓reduceDIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | hr)
        · exact Or.inl rfl
        · exact Or.inr hr
      · rintro (heq | hr)
        · left
          rcases a with ⟨av, asg⟩
          rcases l with ⟨⟨lv, hlv⟩, lsg⟩
          cases heq
          rfl
        · exact Or.inr hr

private theorem qClauseToClause_lit_mem {N : Nat} {c : QClause} (hc : ∀ l ∈ c, l.var < N)
    {l : QLit} (hl : l ∈ c) :
    (⟨⟨l.var, hc l hl⟩, l.sign⟩ : PigeonholeTreeResolution.Lit N) ∈ qClauseToClause N c :=
  (mem_qClauseToClause_iff c hc _).mpr hl

private theorem pktOccursIn_litToPKT {n : Nat} (v : Fin n) (l : PigeonholeTreeResolution.Lit n) :
    pktOccursIn v (litToPKT l) = decide (v = l.var) := by
  rcases l with ⟨w, s⟩; cases s <;> rfl

private theorem pktSeqOccursIn_qClauseToPKTSeq {Φ : PCNF} {c : QClause}
    (hc : ∀ l ∈ c, l.var < pcnfVarBound Φ) (v : Fin (pcnfVarBound Φ)) :
    pktSeqOccursIn v (qClauseToPKTSeq Φ c) = true ↔ ∃ l ∈ c, l.var = v.val := by
  simp only [qClauseToPKTSeq, pktSeqOccursIn, List.any_nil, Bool.false_or, List.any_map,
    List.any_eq_true, Function.comp_def, pktOccursIn_litToPKT, decide_eq_true_eq]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨⟨l.var.val, l.sign⟩, (mem_qClauseToClause_iff c hc l).mp hl, rfl⟩
  · rintro ⟨l, hl, hlv⟩
    refine ⟨⟨⟨l.var, hc l hl⟩, l.sign⟩, qClauseToClause_lit_mem hc hl, Fin.ext hlv.symm⟩

private theorem pktAllNoTh_eq_all {n : Nat} : ∀ (fs : List (PKTFormula n)),
    PKTFormula.hasNoThreshold.allNoTh fs = fs.all PKTFormula.hasNoThreshold
  | [] => rfl
  | f :: fs => by
      simp only [PKTFormula.hasNoThreshold.allNoTh, List.all_cons, pktAllNoTh_eq_all fs]

private theorem pktSubstVar_litToPKT {n : Nat} (u : Fin n) (b : Bool)
    (l : PigeonholeTreeResolution.Lit n) :
    pktSubstVar u b (litToPKT l) =
      if l.var = u then (if l.sign then .const b else .neg (.const b)) else litToPKT l := by
  rcases l with ⟨w, s⟩
  cases s with
  | false =>
      simp only [litToPKT, Bool.false_eq_true, ↓reduceIte, pktSubstVar]
      cases heq : decide (w = u) with
      | true => have h := of_decide_eq_true heq; simp only [h, ↓reduceIte]
      | false =>
          have h : w ≠ u := fun h' => by rw [decide_eq_true h'] at heq; cases heq
          simp only [h, ↓reduceIte]
  | true =>
      simp only [litToPKT, ↓reduceIte, pktSubstVar]

private theorem qbfRes_clause_invariants {allow : Bool} {Φ : PCNF} :
    ∀ (steps : List QBFResStep) (prev : List QClause),
      (∀ d ∈ prev, isNonTaut d = true ∧ ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix) →
      qbfStepsValid allow Φ prev steps = true →
      ∀ d ∈ prev ++ steps.map QBFResStep.clause,
        isNonTaut d = true ∧ ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix
  | [], prev, hprev, _ => by simpa only [List.map_nil, List.append_nil] using hprev
  | s :: ss, prev, hprev, hv => by
      simp only [qbfStepsValid, Bool.and_eq_true] at hv
      have hs_inv : isNonTaut s.clause = true ∧ ∀ l ∈ s.clause, l.var ∈ prefixVars Φ.qprefix := by
        cases s with
        | axiomClause c =>
            dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
            obtain ⟨hmem, hnt⟩ := Bool.and_eq_true_iff.mp hv.1
            exact ⟨hnt, Φ.wf_matrix c (of_decide_eq_true hmem)⟩
        | univRed u idx c =>
            dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
            rcases hget : prev[idx]? with _ | c₀ <;> rw [hget] at hv
            · cases hv.1
            · simp only [Bool.and_eq_true, List.all_eq_true] at hv
              have hc₀ := hprev c₀ (List.mem_of_getElem? hget)
              exact ⟨hv.1.2, fun l hl => hc₀.2 l (of_decide_eq_true (hv.1.1.2 l hl).1)⟩
        | resolve pivot iL iR c =>
            dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
            rcases hL : prev[iL]? with _ | cL <;> rw [hL] at hv
            · cases hv.1
            · rcases hR : prev[iR]? with _ | cR <;> rw [hR] at hv
              · cases hv.1
              · simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hv
                have hL' := hprev cL (List.mem_of_getElem? hL)
                have hR' := hprev cR (List.mem_of_getElem? hR)
                refine ⟨hv.1.2, fun l hl => ?_⟩
                rcases hv.1.1.2 l hl with h1 | h2
                · exact hL'.2 l (of_decide_eq_true h1.1)
                · exact hR'.2 l (of_decide_eq_true h2.1)
      have hprev' : ∀ d ∈ prev ++ [s.clause],
          isNonTaut d = true ∧ ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix := by
        intro d hd
        rcases List.mem_append.mp hd with h1 | h2
        · exact hprev d h1
        · rw [List.mem_singleton.mp h2]; exact hs_inv
      have hih := qbfRes_clause_invariants ss (prev ++ [s.clause]) hprev' hv.2
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hih

/-- Unpack an axiom clause `c ∈ Φ.matrix` into `qClauseToPKTSeq Φ c` inside `QAC0Trace 1 B Φ`. -/
private theorem pushAxiomQClause {Φ : PCNF} {B : Nat} (t : QAC0Trace 1 B Φ) (c : QClause)
    (hc : c ∈ Φ.matrix) (hB : 4 * c.length + 6 ≤ B) :
    ∃ (t' : QAC0Trace 1 B Φ) (idx : Nat),
      t'.steps.length = t.steps.length + 2 * c.length + 4 ∧
      (∀ k < t.steps.length, t'.lines[k]? = t.lines[k]?) ∧
      idx < t'.steps.length ∧
      t'.lines[idx]? = some (qClauseToPKTSeq Φ c) := by
  let c' := qClauseToClause (pcnfVarBound Φ) c
  let fs := c'.map litToPKT
  have hc_lt : ∀ l ∈ c, l.var < pcnfVarBound Φ := fun l hl => lt_pcnfVarBound_of_mem_matrix hc hl
  have hc'_len : c'.length = c.length := length_qClauseToClause c hc_lt
  have hfs_len : fs.length = c.length := by simp only [fs, List.length_map, hc'_len]
  have hfs_d : PKTFormula.depth.maxDepth fs = 0 := maxDepth_map_litToPKT c'
  have hfs_sz : PKTFormula.size.sumSize fs ≤ 2 * c.length := by
    dsimp only [fs]; have := sumSize_map_litToPKT_le c'; omega
  have hfs_nt : fs.all PKTFormula.hasNoThreshold = true := all_hasNoTh_map_litToPKT c'
  let sHyp : QPKTStep Φ := .prop (.hyp c')
  have hHyp_val : sHyp.isValid Φ t.lines = true := decide_eq_true (mem_pcnfToCNF_of_mem hc)
  have hHyp_d : sHyp.sequent.depth ≤ 1 := by
    simp only [sHyp, QPKTStep.sequent, PKTStep.sequent, clauseToPKT, PKTSequent.depth,
      PKTFormula.depth.maxDepth, PKTFormula.depth, maxDepth_map_litToPKT]; omega
  have hHyp_nt : pktSeqHasNoTh sHyp.sequent = true := by
    simp only [sHyp, QPKTStep.sequent, PKTStep.sequent, clauseToPKT, pktSeqHasNoTh,
      List.all_nil, List.all_cons, PKTFormula.hasNoThreshold, pktAllNoTh_eq_all,
      all_hasNoTh_map_litToPKT, Bool.and_self]
  have hHyp_sz : sHyp.sequent.size ≤ B := by
    simp only [sHyp, QPKTStep.sequent, PKTStep.sequent, clauseToPKT, PKTSequent.size,
      PKTFormula.size.sumSize, PKTFormula.size]
    change 0 + (1 + PKTFormula.size.sumSize fs + 0) + 1 ≤ B; omega
  let t1 := t.push sHyp hHyp_val hHyp_d hHyp_nt hHyp_sz
  let rec pushBranches : (gs : List (PKTFormula (pcnfVarBound Φ))) →
      (∀ g ∈ gs, g ∈ fs) → (tCur : QAC0Trace 1 B Φ) →
      { r : QAC0Trace 1 B Φ × List Nat //
        r.1.steps.length = tCur.steps.length + 2 * gs.length ∧
        r.2.length = gs.length ∧
        (∀ k < tCur.steps.length, r.1.lines[k]? = tCur.lines[k]?) ∧
        (∀ p ∈ List.zip r.2 gs, r.1.lines[p.1]? = some ⟨[p.2], fs⟩) }
    | [], _, tCur =>
        ⟨(tCur, []), by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero], rfl,
          fun _ _ => rfl, fun _ hp => by cases hp⟩
    | g :: gs, hsub, tCur =>
        have hg_in : g ∈ fs := hsub g List.mem_cons_self
        have hg_d : g.depth = 0 := by
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp hg_in; exact depth_litToPKT l
        have hg_sz : g.size ≤ 2 := by
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp hg_in; exact size_litToPKT_le l
        have hg_nt : g.hasNoThreshold = true := by
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp hg_in; exact hasNoTh_litToPKT l
        let sAx : QPKTStep Φ := .prop (.ax g)
        have hsAx_val : sAx.isValid Φ tCur.lines = true := rfl
        let tA := tCur.push sAx hsAx_val
          (by simp only [sAx, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
            PKTFormula.depth.maxDepth, hg_d]; omega)
          (by simp only [sAx, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_cons,
            List.all_nil, hg_nt, Bool.and_self])
          (by simp only [sAx, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
            PKTFormula.size.sumSize]; omega)
        let sWk : QPKTStep Φ := .prop (.struct tCur.steps.length [g] fs)
        have hWk_val : sWk.isValid Φ tA.lines = true := by
          dsimp only [sWk, QPKTStep.isValid, PKTStep.isValid, tA]
          rw [tCur.push_getElem?_new]
          simp only [sAx, QPKTStep.sequent, PKTStep.sequent, Bool.and_eq_true,
            listSubsetBool_eq_true_iff]
          exact ⟨fun x hx => hx, fun x hx => List.mem_singleton.mp hx ▸ hg_in⟩
        let tB := tA.push sWk hWk_val
          (by simp only [sWk, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
            PKTFormula.depth.maxDepth, hg_d, hfs_d]; omega)
          (by simp only [sWk, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_cons,
            List.all_nil, hg_nt, hfs_nt, Bool.and_self])
          (by simp only [sWk, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
            PKTFormula.size.sumSize]; omega)
        let recRes := pushBranches gs (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) tB
        have hBlen : tB.steps.length = tCur.steps.length + 2 := by
          dsimp only [tB, tA]; rw [QAC0Trace.push_len, QAC0Trace.push_len]
        ⟨(recRes.1.1, (tCur.steps.length + 1) :: recRes.1.2),
          by dsimp only; rw [recRes.2.1, hBlen]; simp only [List.length_cons]; omega,
          by simp only [List.length_cons, recRes.2.2.1],
          fun k hk => by
            have hkA : k < tA.steps.length := by dsimp only [tA]; rw [tCur.push_len]; omega
            have hkB : k < tB.steps.length := by rw [hBlen]; omega
            dsimp only
            rw [recRes.2.2.2.1 k hkB]
            dsimp only [tB]; rw [tA.push_getElem?_old _ _ _ _ _ hkA]
            dsimp only [tA]; rw [tCur.push_getElem?_old _ _ _ _ _ hk],
          fun p hp => by
            dsimp only at hp ⊢
            simp only [List.zip_cons_cons, List.mem_cons] at hp
            rcases hp with rfl | hrest
            · have hkB : tCur.steps.length + 1 < tB.steps.length := by rw [hBlen]; omega
              rw [recRes.2.2.2.1 _ hkB]
              have hAlen : tA.steps.length = tCur.steps.length + 1 := tCur.push_len _ _ _ _ _
              dsimp only [tB]; rw [← hAlen, tA.push_getElem?_new]; rfl
            · exact recRes.2.2.2.2 p hrest⟩
  let br := pushBranches fs (fun _ h => h) t1
  let t2 := br.1.1
  let idxs := br.1.2
  have ht1_len : t1.steps.length = t.steps.length + 1 := t.push_len _ _ _ _ _
  have ht2_len : t2.steps.length = t.steps.length + 1 + 2 * c.length := by
    dsimp only [t2]; rw [br.2.1, ht1_len, hfs_len]
  let sOrL : QPKTStep Φ := .prop (.orL idxs fs [] fs)
  have hOrL_val : sOrL.isValid Φ t2.lines = true := by
    simp only [sOrL, QPKTStep.isValid, PKTStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    exact ⟨br.2.2.1, fun p hp => br.2.2.2.2 p hp⟩
  let t3 := t2.push sOrL hOrL_val
    (by simp only [sOrL, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
      PKTFormula.depth.maxDepth, PKTFormula.depth, hfs_d]; omega)
    (by simp only [sOrL, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_cons,
      List.all_nil, PKTFormula.hasNoThreshold, pktAllNoTh_eq_all, hfs_nt, Bool.and_self])
    (by simp only [sOrL, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
      PKTFormula.size.sumSize, PKTFormula.size]; omega)
  let sWkHyp : QPKTStep Φ := .prop (.struct t.steps.length [] (.orList fs :: fs))
  have hWkHyp_val : sWkHyp.isValid Φ t3.lines = true := by
    have ht_lt2 : t.steps.length < t2.steps.length := by omega
    have hgetHyp : t3.lines[t.steps.length]? = some ⟨[], [.orList fs]⟩ := by
      dsimp only [t3]; rw [t2.push_getElem?_old _ _ _ _ _ ht_lt2]
      dsimp only [t2]; rw [br.2.2.2.1 t.steps.length (by rw [ht1_len]; omega)]
      dsimp only [t1]; rw [t.push_getElem?_new]; rfl
    dsimp only [sWkHyp, QPKTStep.isValid, PKTStep.isValid]
    rw [hgetHyp]
    simp only [Bool.and_eq_true, listSubsetBool_eq_true_iff]
    exact ⟨(fun _ h => by cases h), fun x hx => List.mem_singleton.mp hx ▸ List.mem_cons_self⟩
  let t3b := t3.push sWkHyp hWkHyp_val
    (by simp only [sWkHyp, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
      PKTFormula.depth.maxDepth, PKTFormula.depth, hfs_d]; omega)
    (by simp only [sWkHyp, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_nil,
      List.all_cons, PKTFormula.hasNoThreshold, pktAllNoTh_eq_all, hfs_nt, Bool.and_self])
    (by simp only [sWkHyp, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
      PKTFormula.size.sumSize, PKTFormula.size]; omega)
  let sCut : QPKTStep Φ := .prop (.cut t3.steps.length t2.steps.length (.orList fs) [] fs)
  have hCut_val : sCut.isValid Φ t3b.lines = true := by
    have ht2_lt3 : t2.steps.length < t3.steps.length := by dsimp only [t3]; rw [t2.push_len]; omega
    have hgetHyp : t3b.lines[t3.steps.length]? = some ⟨[], .orList fs :: fs⟩ := by
      dsimp only [t3b]; rw [t3.push_getElem?_new]; rfl
    have hgetOrL : t3b.lines[t2.steps.length]? = some ⟨[.orList fs], fs⟩ := by
      dsimp only [t3b]; rw [t3.push_getElem?_old _ _ _ _ _ ht2_lt3]
      dsimp only [t3]; rw [t2.push_getElem?_new]; rfl
    simp only [sCut, QPKTStep.isValid, PKTStep.isValid, hgetHyp, hgetOrL, decide_true, Bool.and_self]
  let t4 := t3b.push sCut hCut_val
    (by simp only [sCut, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
      PKTFormula.depth.maxDepth, hfs_d]; omega)
    (by simp only [sCut, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_nil,
      hfs_nt, Bool.and_self])
    (by simp only [sCut, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
      PKTFormula.size.sumSize]; omega)
  refine ⟨t4, t3b.steps.length, ?_, ?_, ?_, ?_⟩
  · dsimp only [t4, t3b, t3]; rw [QAC0Trace.push_len, QAC0Trace.push_len, QAC0Trace.push_len, ht2_len]
    omega
  · intro k hk
    have hk1 : k < t1.steps.length := by rw [ht1_len]; omega
    have hk2 : k < t2.steps.length := by rw [ht2_len]; omega
    have hk3 : k < t3.steps.length := by dsimp only [t3]; rw [t2.push_len]; omega
    have hk3b : k < t3b.steps.length := by dsimp only [t3b]; rw [t3.push_len]; omega
    dsimp only [t4]; rw [t3b.push_getElem?_old _ _ _ _ _ hk3b]
    dsimp only [t3b]; rw [t3.push_getElem?_old _ _ _ _ _ hk3]
    dsimp only [t3]; rw [t2.push_getElem?_old _ _ _ _ _ hk2]
    dsimp only [t2]; rw [br.2.2.2.1 k hk1]
    dsimp only [t1]; rw [t.push_getElem?_old _ _ _ _ _ hk]
  · dsimp only [t4]; rw [t3b.push_len]; omega
  · dsimp only [t4]; rw [t3b.push_getElem?_new]; rfl

/-- Simulate one `QBFResStep.resolve` step in `7` steps of `QAC0Trace 1 B Φ`. -/
private theorem pushResolveQClause {Φ : PCNF} {B : Nat} (t : QAC0Trace 1 B Φ)
    (pivot : Nat) (hpiv : pivot < pcnfVarBound Φ)
    (cL cR c : QClause) (idxL idxR : Nat)
    (hcL_lt : ∀ l ∈ cL, l.var < pcnfVarBound Φ)
    (hcR_lt : ∀ l ∈ cR, l.var < pcnfVarBound Φ)
    (hc_lt : ∀ l ∈ c, l.var < pcnfVarBound Φ)
    (hgetL : t.lines[idxL]? = some (qClauseToPKTSeq Φ cL))
    (hgetR : t.lines[idxR]? = some (qClauseToPKTSeq Φ cR))
    (hsL : ∀ l ∈ cL, l = ⟨pivot, true⟩ ∨ l ∈ c)
    (hsR : ∀ l ∈ cR, l = ⟨pivot, false⟩ ∨ l ∈ c)
    (hB : 4 * c.length + 6 ≤ B) :
    ∃ (t' : QAC0Trace 1 B Φ) (idx : Nat),
      t'.steps.length = t.steps.length + 7 ∧
      (∀ k < t.steps.length, t'.lines[k]? = t.lines[k]?) ∧
      idx < t'.steps.length ∧
      t'.lines[idx]? = some (qClauseToPKTSeq Φ c) := by
  let pFin : Fin (pcnfVarBound Φ) := ⟨pivot, hpiv⟩
  let Δc := (qClauseToClause (pcnfVarBound Φ) c).map litToPKT
  have hΔc_d : PKTFormula.depth.maxDepth Δc = 0 := maxDepth_map_litToPKT _
  have hΔc_nt : Δc.all PKTFormula.hasNoThreshold = true := all_hasNoTh_map_litToPKT _
  have hΔc_sz : PKTFormula.size.sumSize Δc ≤ 2 * c.length := by
    have := sumSize_map_litToPKT_le (qClauseToClause (pcnfVarBound Φ) c)
    rw [length_qClauseToClause c hc_lt] at this; exact this
  have hsubL : ∀ f ∈ (qClauseToClause (pcnfVarBound Φ) cL).map litToPKT, f ∈ PKTFormula.var pFin :: Δc := by
    intro f hf
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
    have hl' := (mem_qClauseToClause_iff cL hcL_lt l).mp hl
    rcases hsL _ hl' with heq | hmc
    · refine List.mem_cons.mpr (Or.inl ?_)
      rcases l with ⟨⟨lv, hlv⟩, lsg⟩
      have h1 : lv = pivot := congrArg QLit.var heq
      have h2 : lsg = true := congrArg QLit.sign heq
      subst h1; subst h2; rfl
    · exact List.mem_cons.mpr (Or.inr
        (List.mem_map_of_mem ((mem_qClauseToClause_iff c hc_lt l).mpr hmc)))
  have hsubR : ∀ f ∈ (qClauseToClause (pcnfVarBound Φ) cR).map litToPKT,
      f ∈ PKTFormula.neg (.var pFin) :: Δc := by
    intro f hf
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
    have hl' := (mem_qClauseToClause_iff cR hcR_lt l).mp hl
    rcases hsR _ hl' with heq | hmc
    · refine List.mem_cons.mpr (Or.inl ?_)
      rcases l with ⟨⟨lv, hlv⟩, lsg⟩
      have h1 : lv = pivot := congrArg QLit.var heq
      have h2 : lsg = false := congrArg QLit.sign heq
      subst h1; subst h2; rfl
    · exact List.mem_cons.mpr (Or.inr
        (List.mem_map_of_mem ((mem_qClauseToClause_iff c hc_lt l).mpr hmc)))
  have hidxR_lt : idxR < t.steps.length := by
    have := (List.getElem?_eq_some_iff.mp hgetR).1
    rw [t.lines_length] at this; exact this
  -- Step 1: struct on idxL -> ⟨[], .var pFin :: Δc⟩
  let s1 : QPKTStep Φ := .prop (.struct idxL [] (.var pFin :: Δc))
  have hs1_val : s1.isValid Φ t.lines = true := by
    dsimp only [s1, QPKTStep.isValid, PKTStep.isValid]
    rw [hgetL]; simp only [qClauseToPKTSeq, Bool.and_eq_true, listSubsetBool_eq_true_iff]
    exact ⟨(fun _ h => by cases h), hsubL⟩
  let t1 := t.push s1 hs1_val
    (by simp only [s1, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
      PKTFormula.depth.maxDepth, PKTFormula.depth, hΔc_d]; omega)
    (by simp only [s1, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_nil,
      List.all_cons, PKTFormula.hasNoThreshold, hΔc_nt, Bool.and_self])
    (by simp only [s1, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
      PKTFormula.size.sumSize, PKTFormula.size]; omega)
  have hl1 : t1.steps.length = t.steps.length + 1 := t.push_len _ _ _ _ _
  let s2' : QPKTStep Φ := .prop (.struct idxR [.var pFin] (.neg (.var pFin) :: Δc))
  have hs2'_val : s2'.isValid Φ t1.lines = true := by
    dsimp only [s2', QPKTStep.isValid, PKTStep.isValid, t1]
    rw [t.push_getElem?_old _ _ _ _ _ hidxR_lt, hgetR]
    simp only [qClauseToPKTSeq, Bool.and_eq_true, listSubsetBool_eq_true_iff]
    exact ⟨(fun _ h => by cases h), hsubR⟩
  let u2 := t1.push s2' hs2'_val
    (by simp only [s2', QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
      PKTFormula.depth.maxDepth, PKTFormula.depth, hΔc_d]; omega)
    (by simp only [s2', QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_nil,
      List.all_cons, PKTFormula.hasNoThreshold, hΔc_nt, Bool.and_self])
    (by simp only [s2', QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
      PKTFormula.size.sumSize, PKTFormula.size]; omega)
  let s3 : QPKTStep Φ := .prop (.ax (.var pFin))
  have hs3_val : s3.isValid Φ u2.lines = true := rfl
  let u3 := u2.push s3 hs3_val
    (by simp only [s3, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
      PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
    (by simp only [s3, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_cons,
      List.all_nil, PKTFormula.hasNoThreshold, Bool.and_self])
    (by simp only [s3, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
      PKTFormula.size.sumSize, PKTFormula.size]; omega)
  let s4' : QPKTStep Φ := .prop (.struct u2.steps.length [.var pFin] (.var pFin :: Δc))
  have hs4'_val : s4'.isValid Φ u3.lines = true := by
    dsimp only [s4', QPKTStep.isValid, PKTStep.isValid, u3]
    rw [u2.push_getElem?_new]
    simp only [s3, QPKTStep.sequent, PKTStep.sequent, Bool.and_eq_true, listSubsetBool_eq_true_iff]
    exact ⟨fun x hx => hx, fun x hx => List.mem_singleton.mp hx ▸ List.mem_cons_self⟩
  let u4 := u3.push s4' hs4'_val
    (by simp only [s4', QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
      PKTFormula.depth.maxDepth, PKTFormula.depth, hΔc_d]; omega)
    (by simp only [s4', QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_cons,
      List.all_nil, PKTFormula.hasNoThreshold, hΔc_nt, Bool.and_self])
    (by simp only [s4', QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
      PKTFormula.size.sumSize, PKTFormula.size]; omega)
  let s5' : QPKTStep Φ := .prop (.negL u3.steps.length (.var pFin) [.var pFin] Δc)
  have hs5'_val : s5'.isValid Φ u4.lines = true := by
    dsimp only [s5', QPKTStep.isValid, PKTStep.isValid, u4]
    rw [u3.push_getElem?_new]
    simp only [s4', QPKTStep.sequent, PKTStep.sequent, decide_true]
  let u5 := u4.push s5' hs5'_val
    (by simp only [s5', QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
      PKTFormula.depth.maxDepth, PKTFormula.depth, hΔc_d]; omega)
    (by simp only [s5', QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_cons,
      List.all_nil, PKTFormula.hasNoThreshold, hΔc_nt, Bool.and_self])
    (by simp only [s5', QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
      PKTFormula.size.sumSize, PKTFormula.size]; omega)
  have hu2 : u2.steps.length = t.steps.length + 2 := by dsimp only [u2]; rw [t1.push_len, hl1]
  have hu3 : u3.steps.length = t.steps.length + 3 := by dsimp only [u3]; rw [u2.push_len, hu2]
  have hu4 : u4.steps.length = t.steps.length + 4 := by dsimp only [u4]; rw [u3.push_len, hu3]
  have hu5 : u5.steps.length = t.steps.length + 5 := by dsimp only [u5]; rw [u4.push_len, hu4]
  let s6 : QPKTStep Φ := .prop (.cut t1.steps.length u4.steps.length (.neg (.var pFin)) [.var pFin] Δc)
  have hs6_val : s6.isValid Φ u5.lines = true := by
    have hget2 : u5.lines[t1.steps.length]? = some ⟨[.var pFin], .neg (.var pFin) :: Δc⟩ := by
      dsimp only [u5]; rw [u4.push_getElem?_old _ _ _ _ _ (by omega)]
      dsimp only [u4]; rw [u3.push_getElem?_old _ _ _ _ _ (by omega)]
      dsimp only [u3]; rw [u2.push_getElem?_old _ _ _ _ _ (by omega)]
      dsimp only [u2]; rw [t1.push_getElem?_new]; rfl
    have hget5 : u5.lines[u4.steps.length]? = some ⟨.neg (.var pFin) :: [.var pFin], Δc⟩ := by
      dsimp only [u5]; rw [u4.push_getElem?_new]; rfl
    simp only [s6, QPKTStep.isValid, PKTStep.isValid, hget2, hget5, decide_true, Bool.and_self]
  let u6 := u5.push s6 hs6_val
    (by simp only [s6, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
      PKTFormula.depth.maxDepth, PKTFormula.depth, hΔc_d]; omega)
    (by simp only [s6, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_cons,
      List.all_nil, PKTFormula.hasNoThreshold, hΔc_nt, Bool.and_self])
    (by simp only [s6, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
      PKTFormula.size.sumSize, PKTFormula.size]; omega)
  have hu6 : u6.steps.length = t.steps.length + 6 := by dsimp only [u6]; rw [u5.push_len, hu5]
  let s7 : QPKTStep Φ := .prop (.cut t.steps.length u5.steps.length (.var pFin) [] Δc)
  have hs7_val : s7.isValid Φ u6.lines = true := by
    have hget1 : u6.lines[t.steps.length]? = some ⟨[], .var pFin :: Δc⟩ := by
      dsimp only [u6]; rw [u5.push_getElem?_old _ _ _ _ _ (by omega)]
      dsimp only [u5]; rw [u4.push_getElem?_old _ _ _ _ _ (by omega)]
      dsimp only [u4]; rw [u3.push_getElem?_old _ _ _ _ _ (by omega)]
      dsimp only [u3]; rw [u2.push_getElem?_old _ _ _ _ _ (by omega)]
      dsimp only [u2]; rw [t1.push_getElem?_old _ _ _ _ _ (by omega)]
      dsimp only [t1]; rw [t.push_getElem?_new]; rfl
    have hget6 : u6.lines[u5.steps.length]? = some ⟨[.var pFin], Δc⟩ := by
      dsimp only [u6]; rw [u5.push_getElem?_new]; rfl
    simp only [s7, QPKTStep.isValid, PKTStep.isValid, hget1, hget6, decide_true, Bool.and_self]
  let u7 := u6.push s7 hs7_val
    (by simp only [s7, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
      PKTFormula.depth.maxDepth, hΔc_d]; omega)
    (by simp only [s7, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_nil,
      hΔc_nt, Bool.and_self])
    (by simp only [s7, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
      PKTFormula.size.sumSize]; omega)
  refine ⟨u7, u6.steps.length, ?_, ?_, ?_, ?_⟩
  · dsimp only [u7]; rw [u6.push_len, hu6]
  · intro k hk
    dsimp only [u7]; rw [u6.push_getElem?_old _ _ _ _ _ (by omega)]
    dsimp only [u6]; rw [u5.push_getElem?_old _ _ _ _ _ (by omega)]
    dsimp only [u5]; rw [u4.push_getElem?_old _ _ _ _ _ (by omega)]
    dsimp only [u4]; rw [u3.push_getElem?_old _ _ _ _ _ (by omega)]
    dsimp only [u3]; rw [u2.push_getElem?_old _ _ _ _ _ (by omega)]
    dsimp only [u2]; rw [t1.push_getElem?_old _ _ _ _ _ (by omega)]
    dsimp only [t1]; rw [t.push_getElem?_old _ _ _ _ _ hk]
  · dsimp only [u7]; rw [u6.push_len]; omega
  · dsimp only [u7]; rw [u6.push_getElem?_new]; rfl

/-- Peel one universal variable `u` (at level strictly above all remaining literals in `cur`)
from `qClauseToPKTSeq Φ cur` in at most `6` steps of `QAC0Trace 1 B Φ`, returning
`qClauseToPKTSeq Φ (cur.filter (fun l => decide (l.var ≠ u)))`. -/
private theorem pushPeelOneUniv {Φ : PCNF} {B : Nat} (t : QAC0Trace 1 B Φ)
    (u : Nat) (hu_lt : u < pcnfVarBound Φ) (hu_univ : quantOf Φ.qprefix u = some .univ)
    (cur : QClause) (idxCur : Nat)
    (hcur_nt : isNonTaut cur = true)
    (hcur_lt : ∀ l ∈ cur, l.var < pcnfVarBound Φ)
    (hcur_lev : ∀ l ∈ cur, levelOf Φ.qprefix l.var ≤ levelOf Φ.qprefix u)
    (hget : t.lines[idxCur]? = some (qClauseToPKTSeq Φ cur))
    (hB : 4 * cur.length + 6 ≤ B) :
    ∃ (t' : QAC0Trace 1 B Φ) (idx : Nat),
      t'.steps.length ≤ t.steps.length + 6 ∧
      (∀ k < t.steps.length, t'.lines[k]? = t.lines[k]?) ∧
      idx < t'.steps.length ∧
      t'.lines[idx]? = some (qClauseToPKTSeq Φ (cur.filter (fun l => decide (l.var ≠ u)))) := by
  let uFin : Fin (pcnfVarBound Φ) := ⟨u, hu_lt⟩
  let cur' := cur.filter (fun l => decide (l.var ≠ u))
  have hcur'_len : cur'.length ≤ cur.length := List.length_filter_le _ cur
  have hcur'_lt : ∀ l ∈ cur', l.var < pcnfVarBound Φ := fun l hl =>
    hcur_lt l (List.mem_of_mem_filter hl)
  let Δ' := (qClauseToClause (pcnfVarBound Φ) cur').map litToPKT
  have hΔ'_d : PKTFormula.depth.maxDepth Δ' = 0 := maxDepth_map_litToPKT _
  have hΔ'_nt : Δ'.all PKTFormula.hasNoThreshold = true := all_hasNoTh_map_litToPKT _
  have hΔ'_sz : PKTFormula.size.sumSize Δ' ≤ 2 * cur.length := by
    dsimp only [Δ']
    have := sumSize_map_litToPKT_le (qClauseToClause (pcnfVarBound Φ) cur')
    rw [length_qClauseToClause cur' hcur'_lt] at this; omega
  let hasPos : Bool := decide (({ var := u, sign := true } : QLit) ∈ cur)
  let bBad : Bool := !hasPos
  let falseForm : PKTFormula (pcnfVarBound Φ) :=
    if hasPos then .const false else .neg (.const true)
  let S₀ := qClauseToPKTSeq Φ cur
  let Ssub := pktSeqSubstVar uFin bBad S₀
  -- Step 1: univRed uFin bBad on idxCur
  let s1 : QPKTStep Φ := .univRed uFin bBad idxCur Ssub
  have hs1_val : s1.isValid Φ t.lines = true := by
    dsimp only [s1, QPKTStep.isValid, Ssub, S₀]
    rw [hget]
    simp only [uFin, hu_univ, beq_self_eq_true, Bool.true_and, decide_true, Bool.and_true,
      List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    intro v _
    cases hv : pktSeqOccursIn v (qClauseToPKTSeq Φ cur) with
    | false => exact Or.inl rfl
    | true =>
        right
        obtain ⟨l, hl, hlv⟩ := (pktSeqOccursIn_qClauseToPKTSeq hcur_lt v).mp hv
        rw [← hlv]; exact hcur_lev l hl
  have hS₀_d : S₀.depth = 0 := by
    simp only [S₀, qClauseToPKTSeq, PKTSequent.depth, PKTFormula.depth.maxDepth,
      maxDepth_map_litToPKT]; rfl
  have hS₀_nt : pktSeqHasNoTh S₀ = true := by
    simp only [S₀, qClauseToPKTSeq, pktSeqHasNoTh, List.all_nil, all_hasNoTh_map_litToPKT,
      Bool.and_self]
  have hS₀_sz : S₀.size ≤ 2 * cur.length + 1 := by
    simp only [S₀, qClauseToPKTSeq, PKTSequent.size, PKTFormula.size.sumSize]
    have := sumSize_map_litToPKT_le (qClauseToClause (pcnfVarBound Φ) cur)
    rw [length_qClauseToClause cur hcur_lt] at this; omega
  let t1 := t.push s1 hs1_val
    (by dsimp only [s1, QPKTStep.sequent, Ssub]; rw [depth_pktSeqSubstVar, hS₀_d]; omega)
    (by dsimp only [s1, QPKTStep.sequent, Ssub]; rw [hasNoTh_pktSeqSubstVar, hS₀_nt])
    (by dsimp only [s1, QPKTStep.sequent, Ssub]; rw [size_pktSeqSubstVar]; omega)
  -- Every formula in Ssub.rhs is either `falseForm` or in `Δ'`.
  have hSsub_rhs : ∀ f ∈ Ssub.rhs, f ∈ falseForm :: Δ' := by
    intro f hf
    simp only [Ssub, pktSeqSubstVar, S₀, qClauseToPKTSeq, List.map_map] at hf
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
    have hl_cur : ({ var := l.var.val, sign := l.sign } : QLit) ∈ cur :=
      (mem_qClauseToClause_iff cur hcur_lt l).mp hl
    dsimp only [Function.comp_def]
    rw [pktSubstVar_litToPKT]
    by_cases hlu : l.var = uFin
    · simp only [hlu, ↓reduceIte]
      refine List.mem_cons.mpr (Or.inl ?_)
      have hval : l.var.val = u := congrArg Fin.val hlu
      cases hpos : hasPos with
      | true =>
          have hmemPos : ({ var := u, sign := true } : QLit) ∈ cur := of_decide_eq_true hpos
          have hsignT : l.sign = true := by
            cases hsg : l.sign with
            | true => rfl
            | false =>
                exfalso
                have hlF : ({ var := u, sign := false } : QLit) ∈ cur := by
                  rw [← hval, ← hsg]; exact hl_cur
                exact nonTaut_no_complementary hcur_nt hmemPos hlF
          simp only [hsignT, bBad, hpos, falseForm, ↓reduceIte, Bool.not_true]
      | false =>
          have hnotPos : ({ var := u, sign := true } : QLit) ∉ cur := fun hm => by
            dsimp only [hasPos] at hpos
            rw [decide_eq_true hm] at hpos; cases hpos
          have hsignF : l.sign = false := by
            cases hsg : l.sign with
            | false => rfl
            | true =>
                exfalso
                apply hnotPos
                rw [← hval, ← hsg]; exact hl_cur
          simp only [hsignF, bBad, hpos, falseForm, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    · simp only [hlu, ↓reduceIte]
      refine List.mem_cons.mpr (Or.inr ?_)
      have hne : l.var.val ≠ u := fun heq => hlu (Fin.ext heq)
      have hmem' : ({ var := l.var.val, sign := l.sign } : QLit) ∈ cur' :=
        List.mem_filter.mpr ⟨hl_cur, decide_eq_true hne⟩
      exact List.mem_map_of_mem ((mem_qClauseToClause_iff cur' hcur'_lt l).mpr hmem')
  -- Step 2: struct on s1 -> ⟨[], falseForm :: Δ'⟩
  let s2 : QPKTStep Φ := .prop (.struct t.steps.length [] (falseForm :: Δ'))
  have hs2_val : s2.isValid Φ t1.lines = true := by
    dsimp only [s2, QPKTStep.isValid, PKTStep.isValid, t1]
    rw [t.push_getElem?_new]
    simp only [s1, QPKTStep.sequent, Bool.and_eq_true, listSubsetBool_eq_true_iff]
    exact ⟨(fun _ h => by cases h), hSsub_rhs⟩
  have hff_d : falseForm.depth = 0 := by dsimp only [falseForm]; cases hasPos <;> rfl
  have hff_nt : falseForm.hasNoThreshold = true := by dsimp only [falseForm]; cases hasPos <;> rfl
  have hff_sz : falseForm.size ≤ 2 := by
    dsimp only [falseForm]; cases hasPos <;> simp only [PKTFormula.size, ↓reduceIte,
      Bool.false_eq_true] <;> omega
  let t2 := t1.push s2 hs2_val
    (by simp only [s2, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
      PKTFormula.depth.maxDepth, hff_d, hΔ'_d]; omega)
    (by simp only [s2, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_nil,
      List.all_cons, hff_nt, hΔ'_nt, Bool.and_self])
    (by simp only [s2, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
      PKTFormula.size.sumSize]; omega)
  have ht1_len : t1.steps.length = t.steps.length + 1 := t.push_len _ _ _ _ _
  have ht2_len : t2.steps.length = t.steps.length + 2 := by dsimp only [t2]; rw [t1.push_len, ht1_len]
  -- Derive ⟨[falseForm], Δ'⟩ in 1-3 steps and cut with s2 -> ⟨[], Δ'⟩.
  cases hpos : hasPos with
  | true =>
      have hff_eq : falseForm = .const false := by simp only [falseForm, hpos, ↓reduceIte]
      let s3 : QPKTStep Φ := .prop .constFalseL
      have hs3_val : s3.isValid Φ t2.lines = true := rfl
      let t3 := t2.push s3 hs3_val
        (by simp only [s3, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
          PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
        (by simp only [s3, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_cons,
          List.all_nil, PKTFormula.hasNoThreshold, Bool.and_self])
        (by simp only [s3, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
          PKTFormula.size.sumSize, PKTFormula.size]; omega)
      let s4 : QPKTStep Φ := .prop (.struct t2.steps.length [.const false] Δ')
      have hs4_val : s4.isValid Φ t3.lines = true := by
        dsimp only [s4, QPKTStep.isValid, PKTStep.isValid, t3]
        rw [t2.push_getElem?_new]
        simp only [s3, QPKTStep.sequent, PKTStep.sequent, Bool.and_eq_true,
          listSubsetBool_eq_true_iff]
        exact ⟨fun x hx => hx, (fun _ h => by cases h)⟩
      let t4 := t3.push s4 hs4_val
        (by simp only [s4, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
          PKTFormula.depth.maxDepth, PKTFormula.depth, hΔ'_d]; omega)
        (by simp only [s4, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_cons,
          List.all_nil, PKTFormula.hasNoThreshold, hΔ'_nt, Bool.and_self])
        (by simp only [s4, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
          PKTFormula.size.sumSize, PKTFormula.size]; omega)
      have ht3_len : t3.steps.length = t.steps.length + 3 := by dsimp only [t3]; rw [t2.push_len, ht2_len]
      have ht4_len : t4.steps.length = t.steps.length + 4 := by dsimp only [t4]; rw [t3.push_len, ht3_len]
      let s5 : QPKTStep Φ := .prop (.cut t1.steps.length t3.steps.length (.const false) [] Δ')
      have hs5_val : s5.isValid Φ t4.lines = true := by
        have hg2 : t4.lines[t1.steps.length]? = some ⟨[], .const false :: Δ'⟩ := by
          dsimp only [t4]; rw [t3.push_getElem?_old _ _ _ _ _ (by omega)]
          dsimp only [t3]; rw [t2.push_getElem?_old _ _ _ _ _ (by omega)]
          dsimp only [t2]; rw [t1.push_getElem?_new, ← hff_eq]; rfl
        have hg4 : t4.lines[t3.steps.length]? = some ⟨[.const false], Δ'⟩ := by
          dsimp only [t4]; rw [t3.push_getElem?_new]; rfl
        simp only [s5, QPKTStep.isValid, PKTStep.isValid, hg2, hg4, decide_true, Bool.and_self]
      let t5 := t4.push s5 hs5_val
        (by simp only [s5, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
          PKTFormula.depth.maxDepth, hΔ'_d]; omega)
        (by simp only [s5, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_nil,
          hΔ'_nt, Bool.and_self])
        (by simp only [s5, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
          PKTFormula.size.sumSize]; omega)
      refine ⟨t5, t4.steps.length, by dsimp only [t5]; rw [t4.push_len, ht4_len]; omega, ?_, ?_, ?_⟩
      · intro k hk
        dsimp only [t5]; rw [t4.push_getElem?_old _ _ _ _ _ (by omega)]
        dsimp only [t4]; rw [t3.push_getElem?_old _ _ _ _ _ (by omega)]
        dsimp only [t3]; rw [t2.push_getElem?_old _ _ _ _ _ (by omega)]
        dsimp only [t2]; rw [t1.push_getElem?_old _ _ _ _ _ (by omega)]
        dsimp only [t1]; rw [t.push_getElem?_old _ _ _ _ _ hk]
      · dsimp only [t5]; rw [t4.push_len]; omega
      · dsimp only [t5]; rw [t4.push_getElem?_new]; rfl
  | false =>
      have hff_eq : falseForm = .neg (.const true) := by
        simp only [falseForm, hpos, Bool.false_eq_true, ↓reduceIte]
      let s3 : QPKTStep Φ := .prop .constTrueR
      have hs3_val : s3.isValid Φ t2.lines = true := rfl
      let t3 := t2.push s3 hs3_val
        (by simp only [s3, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
          PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
        (by simp only [s3, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_cons,
          List.all_nil, PKTFormula.hasNoThreshold, Bool.and_self])
        (by simp only [s3, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
          PKTFormula.size.sumSize, PKTFormula.size]; omega)
      let s4 : QPKTStep Φ := .prop (.struct t2.steps.length [] (.const true :: Δ'))
      have hs4_val : s4.isValid Φ t3.lines = true := by
        dsimp only [s4, QPKTStep.isValid, PKTStep.isValid, t3]
        rw [t2.push_getElem?_new]
        simp only [s3, QPKTStep.sequent, PKTStep.sequent, Bool.and_eq_true,
          listSubsetBool_eq_true_iff]
        exact ⟨(fun _ h => by cases h), fun x hx => List.mem_singleton.mp hx ▸ List.mem_cons_self⟩
      let t4 := t3.push s4 hs4_val
        (by simp only [s4, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
          PKTFormula.depth.maxDepth, PKTFormula.depth, hΔ'_d]; omega)
        (by simp only [s4, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_cons,
          List.all_nil, PKTFormula.hasNoThreshold, hΔ'_nt, Bool.and_self])
        (by simp only [s4, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
          PKTFormula.size.sumSize, PKTFormula.size]; omega)
      let s5 : QPKTStep Φ := .prop (.negL t3.steps.length (.const true) [] Δ')
      have hs5_val : s5.isValid Φ t4.lines = true := by
        dsimp only [s5, QPKTStep.isValid, PKTStep.isValid, t4]
        rw [t3.push_getElem?_new]
        simp only [s4, QPKTStep.sequent, PKTStep.sequent, decide_true]
      let t5 := t4.push s5 hs5_val
        (by simp only [s5, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
          PKTFormula.depth.maxDepth, PKTFormula.depth, hΔ'_d]; omega)
        (by simp only [s5, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_cons,
          List.all_nil, PKTFormula.hasNoThreshold, hΔ'_nt, Bool.and_self])
        (by simp only [s5, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
          PKTFormula.size.sumSize, PKTFormula.size]; omega)
      have ht3_len : t3.steps.length = t.steps.length + 3 := by dsimp only [t3]; rw [t2.push_len, ht2_len]
      have ht4_len : t4.steps.length = t.steps.length + 4 := by dsimp only [t4]; rw [t3.push_len, ht3_len]
      have ht5_len : t5.steps.length = t.steps.length + 5 := by dsimp only [t5]; rw [t4.push_len, ht4_len]
      let s6 : QPKTStep Φ :=
        .prop (.cut t1.steps.length t4.steps.length (.neg (.const true)) [] Δ')
      have hs6_val : s6.isValid Φ t5.lines = true := by
        have hg2 : t5.lines[t1.steps.length]? = some ⟨[], .neg (.const true) :: Δ'⟩ := by
          dsimp only [t5]; rw [t4.push_getElem?_old _ _ _ _ _ (by omega)]
          dsimp only [t4]; rw [t3.push_getElem?_old _ _ _ _ _ (by omega)]
          dsimp only [t3]; rw [t2.push_getElem?_old _ _ _ _ _ (by omega)]
          dsimp only [t2]; rw [t1.push_getElem?_new, ← hff_eq]; rfl
        have hg5 : t5.lines[t4.steps.length]? = some ⟨[.neg (.const true)], Δ'⟩ := by
          dsimp only [t5]; rw [t4.push_getElem?_new]; rfl
        simp only [s6, QPKTStep.isValid, PKTStep.isValid, hg2, hg5, decide_true, Bool.and_self]
      let t6 := t5.push s6 hs6_val
        (by simp only [s6, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
          PKTFormula.depth.maxDepth, hΔ'_d]; omega)
        (by simp only [s6, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_nil,
          hΔ'_nt, Bool.and_self])
        (by simp only [s6, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
          PKTFormula.size.sumSize]; omega)
      refine ⟨t6, t5.steps.length, by dsimp only [t6]; rw [t5.push_len, ht5_len], ?_, ?_, ?_⟩
      · intro k hk
        dsimp only [t6]; rw [t5.push_getElem?_old _ _ _ _ _ (by omega)]
        dsimp only [t5]; rw [t4.push_getElem?_old _ _ _ _ _ (by omega)]
        dsimp only [t4]; rw [t3.push_getElem?_old _ _ _ _ _ (by omega)]
        dsimp only [t3]; rw [t2.push_getElem?_old _ _ _ _ _ (by omega)]
        dsimp only [t2]; rw [t1.push_getElem?_old _ _ _ _ _ (by omega)]
        dsimp only [t1]; rw [t.push_getElem?_old _ _ _ _ _ hk]
      · dsimp only [t6]; rw [t5.push_len]; omega
      · dsimp only [t6]; rw [t5.push_getElem?_new]; rfl

/-- Iteratively peel universal variables in `Φ.qprefix` strictly to the right of `u` (scanning
the prefix suffix from innermost to outermost by recursing on the tail first). -/
private theorem pushPeelSuffixUnivs {Φ : PCNF} {B : Nat}
    (t : QAC0Trace 1 B Φ) (P₁ P₂ : Prefix) (hsplit : Φ.qprefix = P₁ ++ P₂)
    (cur : QClause) (idxCur : Nat)
    (hcur_nt : isNonTaut cur = true)
    (hcur_in : ∀ l ∈ cur, l.var ∈ prefixVars Φ.qprefix)
    (hcur_exist_left : ∀ l ∈ cur, quantOf Φ.qprefix l.var = some .exist → l.var ∈ prefixVars P₁)
    (hget : t.lines[idxCur]? = some (qClauseToPKTSeq Φ cur))
    (hB : 4 * cur.length + 6 ≤ B) :
    ∃ (t' : QAC0Trace 1 B Φ) (idx : Nat) (cur' : QClause),
      t'.steps.length ≤ t.steps.length + 6 * P₂.length ∧
      (∀ k < t.steps.length, t'.lines[k]? = t.lines[k]?) ∧
      idx < t'.steps.length ∧
      t'.lines[idx]? = some (qClauseToPKTSeq Φ cur') ∧
      cur'.length ≤ cur.length ∧
      (∀ l ∈ cur', l ∈ cur ∧ l.var ∈ prefixVars P₁) := by
  induction P₂ generalizing P₁ with
  | nil =>
      have hP1 : Φ.qprefix = P₁ := by simpa only [List.append_nil] using hsplit
      have hidx_lt : idxCur < t.steps.length := by
        have := (List.getElem?_eq_some_iff.mp hget).1
        rw [t.lines_length] at this; exact this
      exact ⟨t, idxCur, cur, by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.le_refl],
        fun _ _ => rfl, hidx_lt, hget, Nat.le_refl _,
        fun l hl => ⟨hl, hP1 ▸ hcur_in l hl⟩⟩
  | cons hd rest ih =>
      rcases hd with ⟨q, w⟩
      have hsplit' : Φ.qprefix = (P₁ ++ [(q, w)]) ++ rest := by
        rw [hsplit, List.append_assoc, List.singleton_append]
      have hnd_all := Φ.wf_prefix
      rw [hsplit] at hnd_all
      simp only [List.map_append, List.map_cons] at hnd_all
      have hw_not_P1 : w ∉ prefixVars P₁ := fun hm =>
        (List.nodup_append.mp hnd_all).2.2 w hm w List.mem_cons_self rfl
      have hw_in_Φ : w ∈ prefixVars Φ.qprefix := by
        rw [hsplit, prefixVars, List.map_append]; exact List.mem_append_right _ List.mem_cons_self
      have hcur_ex' : ∀ l ∈ cur, quantOf Φ.qprefix l.var = some .exist →
          l.var ∈ prefixVars (P₁ ++ [(q, w)]) := by
        intro l hl hqe
        rw [prefixVars, List.map_append]
        exact List.mem_append_left _ (hcur_exist_left l hl hqe)
      obtain ⟨t1, idx1, cur1, hlen1, hag1, hlt1, hget1, hcur1_len, hcur1_prop⟩ :=
        ih (P₁ ++ [(q, w)]) hsplit' hcur_ex'
      have hcur1_sub : ∀ l ∈ cur1, l ∈ cur := fun l hl => (hcur1_prop l hl).1
      have hcur1_in : ∀ l ∈ cur1, l.var ∈ prefixVars (P₁ ++ [(q, w)]) := fun l hl =>
        (hcur1_prop l hl).2
      have hcur1_nt : isNonTaut cur1 = true := by
        simp only [isNonTaut, isTautology, Bool.not_eq_true', List.any_eq_false] at hcur_nt ⊢
        intro l hl hcm
        have hbad := hcur_nt l (hcur1_sub l hl)
        rw [decide_eq_true (hcur1_sub _ (of_decide_eq_true hcm))] at hbad
        exact hbad rfl
      have hcur1_lt : ∀ l ∈ cur1, l.var < pcnfVarBound Φ := fun l hl =>
        lt_pcnfVarBound_of_mem_prefixVars (hcur_in l (hcur1_sub l hl))
      have hqw : quantOf Φ.qprefix w = some q := by
        rw [hsplit, quantOf_append_right hw_not_P1]; simp only [quantOf, ↓reduceIte]
      have hlev_w : levelOf Φ.qprefix w = P₁.length := by
        rw [hsplit, levelOf_append_right hw_not_P1]; simp only [levelOf, ↓reduceIte, Nat.add_zero]
      cases q with
      | exist =>
          have hcur1_P1 : ∀ l ∈ cur1, l.var ∈ prefixVars P₁ := by
            intro l hl
            have hmem := hcur1_in l hl
            simp only [prefixVars, List.map_append, List.map_singleton, List.mem_append,
              List.mem_singleton] at hmem
            rcases hmem with h1 | h2
            · exact h1
            · exact hcur_exist_left l (hcur1_sub l hl) (h2 ▸ hqw)
          exact ⟨t1, idx1, cur1, by simp only [List.length_cons]; omega, hag1, hlt1, hget1,
            hcur1_len, fun l hl => ⟨hcur1_sub l hl, hcur1_P1 l hl⟩⟩
      | univ =>
          have hcur1_lev : ∀ l ∈ cur1, levelOf Φ.qprefix l.var ≤ levelOf Φ.qprefix w := by
            intro l hl
            have hmem := hcur1_in l hl
            simp only [prefixVars, List.map_append, List.map_singleton, List.mem_append,
              List.mem_singleton] at hmem
            rcases hmem with h1 | h2
            · rw [hlev_w, hsplit, levelOf_append_left h1]
              have hlt : levelOf P₁ l.var < P₁.length := by
                clear * - h1
                induction P₁ with
                | nil => cases h1
                | cons a as iha =>
                    simp only [levelOf, List.length_cons]
                    by_cases he : l.var = a.2
                    · simp only [he, ↓reduceIte]; omega
                    · simp only [he, ↓reduceIte]
                      have := iha ((List.mem_cons.mp h1).resolve_left he); omega
              omega
            · rw [h2]
          obtain ⟨t2, idx2, hlen2, hag2, hlt2, hget2⟩ :=
            pushPeelOneUniv t1 w (lt_pcnfVarBound_of_mem_prefixVars hw_in_Φ) hqw
              cur1 idx1 hcur1_nt hcur1_lt hcur1_lev hget1 (by omega)
          let cur2 := cur1.filter (fun l => decide (l.var ≠ w))
          refine ⟨t2, idx2, cur2, by simp only [List.length_cons]; omega, ?_, hlt2, hget2,
            Nat.le_trans (List.length_filter_le _ cur1) hcur1_len, fun l hl => ?_⟩
          · intro k hk
            have hk1 : k < t1.steps.length :=
              Nat.lt_of_lt_of_le hk (steps_len_le_of_prefix_agree hag1)
            rw [hag2 k hk1, hag1 k hk]
          · obtain ⟨hl1, hne⟩ := List.mem_filter.mp hl
            have hne' : l.var ≠ w := of_decide_eq_true hne
            have hmem := hcur1_in l hl1
            simp only [prefixVars, List.map_append, List.map_singleton, List.mem_append,
              List.mem_singleton] at hmem
            exact ⟨hcur1_sub l hl1, hmem.resolve_right hne'⟩

private theorem split_prefix_at_univ : ∀ (P : Prefix) (u : Nat),
    quantOf P u = some .univ →
    ∃ P₁ P₂ : Prefix, P = P₁ ++ (.univ, u) :: P₂ ∧ u ∉ prefixVars P₁ ∧ P₁.length = levelOf P u
  | [], _, h => by cases h
  | (q, w) :: rest, u, h => by
      dsimp only [quantOf] at h
      by_cases huw : u = w
      · subst huw
        simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨[], rest, rfl, List.not_mem_nil, by simp [levelOf]⟩
      · simp only [huw, ↓reduceIte] at h
        obtain ⟨P₁, P₂, hsplit, hnin, hlen⟩ := split_prefix_at_univ rest u h
        refine ⟨(q, w) :: P₁, P₂, by rw [hsplit]; rfl, ?_, ?_⟩
        · simp only [prefixVars, List.map_cons, List.mem_cons, not_or]
          exact ⟨huw, hnin⟩
        · simp only [List.length_cons, levelOf, huw, ↓reduceIte, hlen]; omega

/-- Simulate one `QBFResStep.univRed u idx c` step inside `QAC0Trace 1 B Φ`. -/
private theorem pushUnivRedQClause {Φ : PCNF} {B : Nat} (t : QAC0Trace 1 B Φ)
    (u : Nat) (hu_univ : quantOf Φ.qprefix u = some .univ)
    (c₀ c : QClause) (idx₀ : Nat)
    (hc₀_nt : isNonTaut c₀ = true)
    (hc₀_in : ∀ l ∈ c₀, l.var ∈ prefixVars Φ.qprefix)
    (hc_in : ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix)
    (hlev : ∀ l ∈ c₀, quantOf Φ.qprefix l.var = some .exist →
      levelOf Φ.qprefix l.var < levelOf Φ.qprefix u)
    (hc₀_sub : ∀ l ∈ c₀, l.var = u ∨ l ∈ c)
    (hget₀ : t.lines[idx₀]? = some (qClauseToPKTSeq Φ c₀))
    (hB : 4 * max c₀.length c.length + 6 ≤ B) :
    ∃ (t' : QAC0Trace 1 B Φ) (idx : Nat),
      t'.steps.length ≤ t.steps.length + 6 * Φ.qprefix.length + 1 ∧
      (∀ k < t.steps.length, t'.lines[k]? = t.lines[k]?) ∧
      idx < t'.steps.length ∧
      t'.lines[idx]? = some (qClauseToPKTSeq Φ c) := by
  let uLev := levelOf Φ.qprefix u
  have hsplit_ex := split_prefix_at_univ Φ.qprefix u hu_univ
  let P₁ := Φ.qprefix.take uLev
  let P₂ := Φ.qprefix.drop uLev
  have hsplit : Φ.qprefix = P₁ ++ P₂ := (List.take_append_drop uLev Φ.qprefix).symm
  have hP1_len : P₁.length = uLev := by
    obtain ⟨A, B', hAB, _, hAlen⟩ := hsplit_ex
    have : uLev < Φ.qprefix.length := by rw [hAB, List.length_append, List.length_cons]; omega
    simp only [P₁, List.length_take]; omega
  have hP2_len : P₂.length ≤ Φ.qprefix.length := by simp only [P₂, List.length_drop]; omega
  have hex_left : ∀ l ∈ c₀, quantOf Φ.qprefix l.var = some .exist → l.var ∈ prefixVars P₁ := by
    intro l hl hqe
    have hlt : levelOf Φ.qprefix l.var < uLev := hlev l hl hqe
    by_cases hm : l.var ∈ prefixVars P₁
    · exact hm
    · exfalso
      rw [hsplit, levelOf_append_right hm, hP1_len] at hlt
      omega
  obtain ⟨t1, idx1, cur1, hlen1, hag1, _, hget1, _, hcur1_prop⟩ :=
    pushPeelSuffixUnivs t P₁ P₂ hsplit c₀ idx₀ hc₀_nt hc₀_in hex_left hget₀ (by omega)
  have hc_lt : ∀ l ∈ c, l.var < pcnfVarBound Φ := fun l hl =>
    lt_pcnfVarBound_of_mem_prefixVars (hc_in l hl)
  have hcur1_lt : ∀ l ∈ cur1, l.var < pcnfVarBound Φ := fun l hl =>
    lt_pcnfVarBound_of_mem_prefixVars (hc₀_in l (hcur1_prop l hl).1)
  have hu_not_P1 : u ∉ prefixVars P₁ := by
    obtain ⟨A, B', hAB, hnin, hAlen⟩ := hsplit_ex
    have hP1_eq : P₁ = A := by
      dsimp only [P₁]; rw [hAB, List.take_append_of_le_length (by omega),
        show uLev = A.length from hAlen.symm, List.take_length]
    rwa [hP1_eq]
  have hsub_c : ∀ f ∈ (qClauseToPKTSeq Φ cur1).rhs, f ∈ (qClauseToPKTSeq Φ c).rhs := by
    intro f hf
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
    have hl1 := (mem_qClauseToClause_iff cur1 hcur1_lt l).mp hl
    obtain ⟨hl0, hl_P1⟩ := hcur1_prop _ hl1
    have hne_u : l.var.val ≠ u := fun heq => hu_not_P1 (heq ▸ hl_P1)
    have hlc : ({ var := l.var.val, sign := l.sign } : QLit) ∈ c :=
      (hc₀_sub _ hl0).resolve_left hne_u
    exact List.mem_map_of_mem ((mem_qClauseToClause_iff c hc_lt l).mpr hlc)
  let Δc := (qClauseToClause (pcnfVarBound Φ) c).map litToPKT
  let sWk : QPKTStep Φ := .prop (.struct idx1 [] Δc)
  have hsWk_val : sWk.isValid Φ t1.lines = true := by
    dsimp only [sWk, QPKTStep.isValid, PKTStep.isValid]
    rw [hget1]
    simp only [qClauseToPKTSeq, Bool.and_eq_true, listSubsetBool_eq_true_iff]
    exact ⟨(fun _ h => by cases h), hsub_c⟩
  let t2 := t1.push sWk hsWk_val
    (by
      simp only [sWk, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
        PKTFormula.depth.maxDepth]
      dsimp only [Δc]; rw [maxDepth_map_litToPKT]; omega)
    (by
      simp only [sWk, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_nil]
      dsimp only [Δc]; simp only [all_hasNoTh_map_litToPKT, Bool.and_self])
    (by
      simp only [sWk, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size, PKTFormula.size.sumSize]
      dsimp only [Δc]
      have := sumSize_map_litToPKT_le (qClauseToClause (pcnfVarBound Φ) c)
      rw [length_qClauseToClause c hc_lt] at this; omega)
  refine ⟨t2, t1.steps.length, ?_, ?_, ?_, ?_⟩
  · dsimp only [t2]; rw [t1.push_len]; omega
  · intro k hk
    have hle : t.steps.length ≤ t1.steps.length := steps_len_le_of_prefix_agree hag1
    dsimp only [t2]; rw [t1.push_getElem?_old _ _ _ _ _ (by omega), hag1 k hk]
  · dsimp only [t2]; rw [t1.push_len]; omega
  · dsimp only [t2]; rw [t1.push_getElem?_new]; rfl

/-- Maximum clause length occurring across a list of `QBFResStep`s. -/
def qbfResMaxClauseLen (steps : List QBFResStep) : Nat :=
  steps.foldl (fun acc s => max acc s.clause.length) 0

private theorem le_qbfResMaxClauseLen : ∀ (steps : List QBFResStep) (acc : Nat),
    acc ≤ steps.foldl (fun a s => max a s.clause.length) acc ∧
    ∀ s ∈ steps, s.clause.length ≤ steps.foldl (fun a s => max a s.clause.length) acc
  | [], acc => ⟨Nat.le_refl acc, (fun _ h => by cases h)⟩
  | s :: ss, acc => by
      obtain ⟨h1, h2⟩ := le_qbfResMaxClauseLen ss (max acc s.clause.length)
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact Nat.le_trans (Nat.le_max_right _ _) h1
      · exact h2 t ht'

/-- Core recursive compiler translating any validated `Q-Res` or `QU-Res` step sequence into a
depth-`1` `QAC0Trace` with explicit linear step count and uniform sequent width. -/
private theorem compileQBFResSteps {allow : Bool} {Φ : PCNF} {B : Nat} :
    ∀ (steps : List QBFResStep) (prevCl : List QClause) (t : QAC0Trace 1 B Φ)
      (lineMap : List Nat),
      lineMap.length = prevCl.length →
      (∀ d ∈ prevCl, isNonTaut d = true ∧ (∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix) ∧
        4 * d.length + 6 ≤ B) →
      (∀ k < prevCl.length,
        lineMap.getD k 0 < t.steps.length ∧
        t.lines[lineMap.getD k 0]? = some (qClauseToPKTSeq Φ (prevCl.getD k []))) →
      qbfStepsValid allow Φ prevCl steps = true →
      (∀ s ∈ steps, 4 * s.clause.length + 6 ≤ B) →
      ∃ (t' : QAC0Trace 1 B Φ) (lineMap' : List Nat),
        t'.steps.length ≤ t.steps.length +
          steps.length * (6 * Φ.qprefix.length + 2 * B + 8) ∧
        lineMap'.length = prevCl.length + steps.length ∧
        ∀ k < (prevCl ++ steps.map QBFResStep.clause).length,
          lineMap'.getD k 0 < t'.steps.length ∧
          t'.lines[lineMap'.getD k 0]? =
            some (qClauseToPKTSeq Φ ((prevCl ++ steps.map QBFResStep.clause).getD k []))
  | [], prevCl, t, lineMap, hlenM, _, hagree, _, _ =>
      ⟨t, lineMap, by simp only [List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl],
        by simp only [List.length_nil, Nat.add_zero, hlenM],
        by simpa only [List.map_nil, List.append_nil] using hagree⟩
  | s :: ss, prevCl, t, lineMap, hlenM, hprevInv, hagree, hval, hBsteps => by
      simp only [qbfStepsValid, Bool.and_eq_true] at hval
      have hsB : 4 * s.clause.length + 6 ≤ B := hBsteps s List.mem_cons_self
      have hStepRes :
          ∃ (t1 : QAC0Trace 1 B Φ) (idxS : Nat),
            t1.steps.length ≤ t.steps.length + (6 * Φ.qprefix.length + 2 * B + 8) ∧
            (∀ k < t.steps.length, t1.lines[k]? = t.lines[k]?) ∧
            idxS < t1.steps.length ∧
            t1.lines[idxS]? = some (qClauseToPKTSeq Φ s.clause) ∧
            isNonTaut s.clause = true ∧
            ∀ l ∈ s.clause, l.var ∈ prefixVars Φ.qprefix := by
        cases s with
        | axiomClause c =>
            dsimp only [QBFResStep.isValid, QBFResStep.clause] at hval hsB ⊢
            obtain ⟨hmem, hnt⟩ := Bool.and_eq_true_iff.mp hval.1
            have hc := of_decide_eq_true hmem
            obtain ⟨t1, idxS, hlen1, hag1, hlt1, hget1⟩ := pushAxiomQClause t c hc hsB
            exact ⟨t1, idxS, by omega, hag1, hlt1, hget1, hnt, Φ.wf_matrix c hc⟩
        | resolve pivot iL iR c =>
            dsimp only [QBFResStep.isValid, QBFResStep.clause] at hval hsB ⊢
            cases hL : prevCl[iL]? with
            | none => rw [hL] at hval; cases hval.1
            | some cL =>
                cases hR : prevCl[iR]? with
                | none => rw [hL, hR] at hval; cases hval.1
                | some cR =>
                    rw [hL, hR] at hval
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hval
                    obtain ⟨⟨⟨⟨⟨⟨_, hmL⟩, _⟩, hsL⟩, hsR⟩, hcsub⟩, hnt⟩ := hval.1
                    have hiL : iL < prevCl.length := (List.getElem?_eq_some_iff.mp hL).1
                    have hiR : iR < prevCl.length := (List.getElem?_eq_some_iff.mp hR).1
                    have hcL_eq : prevCl.getD iL [] = cL := by
                      rw [List.getD_eq_getElem?_getD, hL]; rfl
                    have hcR_eq : prevCl.getD iR [] = cR := by
                      rw [List.getD_eq_getElem?_getD, hR]; rfl
                    have hinvL := hprevInv cL (List.mem_of_getElem? hL)
                    have hinvR := hprevInv cR (List.mem_of_getElem? hR)
                    have hpiv_in : pivot ∈ prefixVars Φ.qprefix := hinvL.2.1 ⟨pivot, true⟩ hmL
                    have hc_in : ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix := fun l hl => by
                      rcases hcsub l hl with h1 | h2
                      · exact hinvL.2.1 l h1.1
                      · exact hinvR.2.1 l h2.1
                    have hgetL := (hagree iL hiL).2; rw [hcL_eq] at hgetL
                    have hgetR := (hagree iR hiR).2; rw [hcR_eq] at hgetR
                    obtain ⟨t1, idxS, hlen1, hag1, hlt1, hget1⟩ := pushResolveQClause t pivot
                      (lt_pcnfVarBound_of_mem_prefixVars hpiv_in) cL cR c
                      (lineMap.getD iL 0) (lineMap.getD iR 0)
                      (fun l hl => lt_pcnfVarBound_of_mem_prefixVars (hinvL.2.1 l hl))
                      (fun l hl => lt_pcnfVarBound_of_mem_prefixVars (hinvR.2.1 l hl))
                      (fun l hl => lt_pcnfVarBound_of_mem_prefixVars (hc_in l hl))
                      hgetL hgetR hsL hsR hsB
                    exact ⟨t1, idxS, by omega, hag1, hlt1, hget1, hnt, hc_in⟩
        | univRed u idx c =>
            dsimp only [QBFResStep.isValid, QBFResStep.clause] at hval hsB ⊢
            cases h0 : prevCl[idx]? with
            | none => rw [h0] at hval; cases hval.1
            | some c₀ =>
                rw [h0] at hval
                simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
                  Bool.not_eq_true', decide_eq_true_eq] at hval
                obtain ⟨⟨⟨⟨hu_univ, hlev_raw⟩, hc₀_sub⟩, hcsub⟩, hnt⟩ := hval.1
                have hi0 : idx < prevCl.length := (List.getElem?_eq_some_iff.mp h0).1
                have hc₀_eq : prevCl.getD idx [] = c₀ := by
                  rw [List.getD_eq_getElem?_getD, h0]; rfl
                have hinv0 := hprevInv c₀ (List.mem_of_getElem? h0)
                have hc_in : ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix := fun l hl =>
                  hinv0.2.1 l (hcsub l hl).1
                have hlev : ∀ l ∈ c₀, quantOf Φ.qprefix l.var = some .exist →
                    levelOf Φ.qprefix l.var < levelOf Φ.qprefix u := by
                  intro l hl hqe
                  rcases hlev_raw l hl with hnot | hlt
                  · rw [hqe] at hnot; cases hnot
                  · exact hlt
                have hget0 := (hagree idx hi0).2; rw [hc₀_eq] at hget0
                obtain ⟨t1, idxS, hlen1, hag1, hlt1, hget1⟩ :=
                  pushUnivRedQClause t u hu_univ c₀ c (lineMap.getD idx 0)
                    hinv0.1 hinv0.2.1 hc_in hlev hc₀_sub hget0 (by have := hinv0.2.2; omega)
                exact ⟨t1, idxS, by omega, hag1, hlt1, hget1, hnt, hc_in⟩
      obtain ⟨t1, idxS, hlen1, hag1, hlt1, hget1, hs_nt, hs_in⟩ := hStepRes
      have ht_le_t1 : t.steps.length ≤ t1.steps.length := steps_len_le_of_prefix_agree hag1
      have hprevInv' : ∀ d ∈ prevCl ++ [s.clause],
          isNonTaut d = true ∧ (∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix) ∧ 4 * d.length + 6 ≤ B := by
        intro d hd
        rcases List.mem_append.mp hd with h1 | h2
        · exact hprevInv d h1
        · rw [List.mem_singleton.mp h2]; exact ⟨hs_nt, hs_in, hsB⟩
      have hagree' : ∀ k < (prevCl ++ [s.clause]).length,
          (lineMap ++ [idxS]).getD k 0 < t1.steps.length ∧
          t1.lines[(lineMap ++ [idxS]).getD k 0]? =
            some (qClauseToPKTSeq Φ ((prevCl ++ [s.clause]).getD k [])) := by
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < prevCl.length
        · have hm1 : (lineMap ++ [idxS]).getD k 0 = lineMap.getD k 0 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlenM.symm ▸ hlt)]
          have hc1 : (prevCl ++ [s.clause]).getD k [] = prevCl.getD k [] := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          rw [hm1, hc1]
          have ha := hagree k hlt
          exact ⟨Nat.lt_of_lt_of_le ha.1 ht_le_t1, by rw [hag1 _ ha.1, ha.2]⟩
        · have hkeq : k = prevCl.length := by omega
          subst hkeq
          have hm2 : (lineMap ++ [idxS]).getD prevCl.length 0 = idxS := by
            simp only [List.getD_eq_getElem?_getD, ← hlenM,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
          have hc2 : (prevCl ++ [s.clause]).getD prevCl.length [] = s.clause := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hm2, hc2]
          exact ⟨hlt1, hget1⟩
      obtain ⟨tFin, lmFin, hlen2, hlm2, hag2⟩ :=
        compileQBFResSteps ss (prevCl ++ [s.clause]) t1 (lineMap ++ [idxS])
          (by simp only [List.length_append, List.length_singleton, hlenM])
          hprevInv' hagree' hval.2 (fun s' hs' => hBsteps s' (List.mem_cons_of_mem _ hs'))
      refine ⟨tFin, lmFin, ?_, ?_, ?_⟩
      · have hmul : (ss.length + 1) * (6 * Φ.qprefix.length + 2 * B + 8) =
            ss.length * (6 * Φ.qprefix.length + 2 * B + 8) +
              (6 * Φ.qprefix.length + 2 * B + 8) := Nat.succ_mul _ _
        simp only [List.length_cons]; omega
      · simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at hlm2 ⊢; omega
      · simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hag2

/-- **Depth-`1` Polynomial `p`-Simulation `QU-Res ≤_p AC⁰-Frege + ∀-red`:**
Every `QUResProof Φ` of `S` steps and maximum clause length `W` compiles constructively to a
depth-`1` `QAC0FregeProof 1 Φ` of symbol size at most
`S * (6 * Φ.qprefix.length + 8 * W + 21) * (4 * W + 6) + 2`. -/
theorem qures_p_simulates_in_qAC0Frege {Φ : PCNF} (π : QUResProof Φ) :
    ∃ π' : QAC0FregeProof 1 Φ,
      π'.symbolSize ≤
        π.size * (6 * Φ.qprefix.length + 8 * qbfResMaxClauseLen π.steps + 21) *
          (4 * qbfResMaxClauseLen π.steps + 6) + 2 := by
  let W := qbfResMaxClauseLen π.steps
  let B := 4 * W + 6
  have hBsteps : ∀ s ∈ π.steps, 4 * s.clause.length + 6 ≤ B := by
    intro s hs
    have hle := (le_qbfResMaxClauseLen π.steps 0).2 s hs
    dsimp only [B, W, qbfResMaxClauseLen]; omega
  obtain ⟨tFin, lineMap, hlenFin, _, hagFin⟩ :=
    compileQBFResSteps π.steps [] (QAC0Trace.empty 1 B Φ) [] rfl
      (fun _ h => by cases h) (fun _ h => False.elim (Nat.not_lt_zero _ h)) π.valid hBsteps
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_idx : π.steps.length - 1 < ([] ++ π.steps.map QBFResStep.clause).length := by
    simp only [List.nil_append, List.length_map]; omega
  obtain ⟨hlast_lt, hlast_eq⟩ := hagFin (π.steps.length - 1) hlast_idx
  have hlast_cl : ([] ++ π.steps.map QBFResStep.clause).getD (π.steps.length - 1) [] = [] := by
    simp only [List.nil_append, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show π.steps.length - 1 < (π.steps.map QBFResStep.clause).length by
        simp only [List.length_map]; omega),
      List.getElem_map, Option.getD_some]
    rw [← List.getLast_eq_getElem π.nonempty]
    exact π.last_nil
  rw [hlast_cl] at hlast_eq
  let sEnd : QPKTStep Φ := .prop (.struct (lineMap.getD (π.steps.length - 1) 0) [] [])
  have hsEnd_val : sEnd.isValid Φ tFin.lines = true := by
    dsimp only [sEnd, QPKTStep.isValid, PKTStep.isValid]
    rw [hlast_eq]
    simp only [qClauseToPKTSeq, qClauseToClause, List.map_nil, listSubsetBool, List.all_nil,
      Bool.and_self]
  let tEnd := tFin.push sEnd hsEnd_val
    (by simp only [sEnd, QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
      PKTFormula.depth.maxDepth]; omega)
    (by simp only [sEnd, QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_nil,
      Bool.and_self])
    (by simp only [sEnd, QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
      PKTFormula.size.sumSize]; dsimp only [B]; omega)
  let π' : QAC0FregeProof 1 Φ :=
    { steps := tEnd.steps
      valid := tEnd.valid
      nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      last_empty := by
        simp only [tEnd, QAC0Trace.push, List.getLast_append_singleton]; rfl
      depth_le := tEnd.depth_le
      no_th := tEnd.no_th }
  refine ⟨π', ?_⟩
  have hsz_fold := foldl_pktSeq_size_le_mul (π'.steps.map QPKTStep.sequent) B 0 (fun S hS => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hS
    exact tEnd.size_le s hs)
  have hlen_end : tEnd.steps.length ≤ π.size * (6 * Φ.qprefix.length + 8 * W + 21) := by
    have h1 : tFin.steps.length ≤ π.size * (6 * Φ.qprefix.length + 2 * B + 8) := by
      change tFin.steps.length ≤ π.steps.length * (6 * Φ.qprefix.length + 2 * B + 8)
      simpa only [QAC0Trace.empty, List.length_nil, Nat.zero_add] using hlenFin
    have hB_exp : 6 * Φ.qprefix.length + 2 * B + 8 = 6 * Φ.qprefix.length + 8 * W + 20 := by
      dsimp only [B]; omega
    have h1' : tFin.steps.length ≤ π.size * (6 * Φ.qprefix.length + 8 * W + 20) := by
      rwa [hB_exp] at h1
    have hS1 : 1 ≤ π.size := π.one_le_size
    have hmul_step : π.size * (6 * Φ.qprefix.length + 8 * W + 20) + 1 ≤
        π.size * (6 * Φ.qprefix.length + 8 * W + 21) := by
      have hsum : π.size * (6 * Φ.qprefix.length + 8 * W + 21) =
          π.size * (6 * Φ.qprefix.length + 8 * W + 20) + π.size := by
        rw [show 6 * Φ.qprefix.length + 8 * W + 21 = (6 * Φ.qprefix.length + 8 * W + 20) + 1 by omega,
          Nat.mul_add, Nat.mul_one]
      omega
    have htEnd_len : tEnd.steps.length = tFin.steps.length + 1 := tFin.push_len _ _ _ _ _
    omega
  dsimp only [QAC0FregeProof.symbolSize, π'] at hsz_fold ⊢
  rw [List.length_map] at hsz_fold
  have hmul := Nat.mul_le_mul_right B hlen_end
  dsimp only [B, W] at hsz_fold hmul ⊢
  omega

/-- **Depth-`1` Polynomial `p`-Simulation `Q-Res ≤_p AC⁰-Frege + ∀-red`:**
Every `QResProof Φ` compiles to a depth-`1` `QAC0FregeProof 1 Φ` with identical polynomial bound
via `QResProof.toQURes` and `qures_p_simulates_in_qAC0Frege`. -/
theorem qres_p_simulates_in_qAC0Frege {Φ : PCNF} (π : QResProof Φ) :
    ∃ π' : QAC0FregeProof 1 Φ,
      π'.symbolSize ≤
        π.size * (6 * Φ.qprefix.length + 8 * qbfResMaxClauseLen π.steps + 21) *
          (4 * qbfResMaxClauseLen π.steps + 6) + 2 :=
  qures_p_simulates_in_qAC0Frege π.toQURes

/-- **Zero-Overhead Embedding `AC⁰-Frege + ∀-red ≤_p TC⁰-Frege + ∀-red`:**
Every depth-`d` `QAC0FregeProof d Φ` embeds directly into `QTC0FregeProof d Φ` with identical
symbol size. -/
theorem qAC0Frege_p_simulates_in_qTC0Frege {d : Nat} {Φ : PCNF} (π : QAC0FregeProof d Φ) :
    ∃ π' : QTC0FregeProof d Φ, π'.symbolSize = π.symbolSize :=
  ⟨π.toQTC0Frege, rfl⟩

/-- **Zero-Overhead Embedding `Frege + ∀-red ≤_p EF + ∀-red`:**
Every `QFregeProof Φ` embeds directly into `QEFProof Φ` with zero extension definitions and
identical symbol size. -/
theorem qFrege_p_simulates_in_qEF {Φ : PCNF} (π : QFregeProof Φ) :
    ∃ π' : QEFProof Φ, π'.proofSize = π.proofSize :=
  ⟨π.toQEF, π.toQEF_proofSize⟩

/-! ## Section 3: Propositional Easiness of `QParity_n` (Zero Propositional Hardness) -/

private theorem parityWord_false_tail (b : Bool) :
    ∀ k : Nat, parityWord (b :: List.replicate k false) = b
  | 0 => by simp only [List.replicate_zero, parityWord_cons, parityWord_nil, Bool.xor_false]
  | k + 1 => by
      rw [List.replicate_succ, parityWord_cons, parityWord_cons, Bool.false_xor]
      have ih := parityWord_false_tail b k
      rw [parityWord_cons] at ih
      exact ih

/-- **Single-Branch Satisfiability of `QParity_n` (`[propext, Quot.sound]`):**
Under *either* fixed universal assignment `z = false` or `z = true`, the propositional matrix
`qparityMatrix n` (`1 ≤ n`) remains satisfiable, confirming that `QParity_n`'s falsity arises
strictly from the `∀ z` quantifier alternation rather than a single propositional branch. -/
theorem qparity_fixed_z_satisfiable {n : Nat} (hn : 1 ≤ n) (b : Bool) :
    ∃ a : QAssign, a n = b ∧ evalMatrix (qparityMatrix n) a = true := by
  let a : QAssign := fun v =>
    if v = 0 then !b
    else if v < n then false
    else if v = n then b
    else !b
  refine ⟨a, ?_, ?_⟩
  · have hne0 : n ≠ 0 := by omega
    have hlt : ¬(n < n) := Nat.lt_irrefl n
    simp only [a, hne0, hlt, ↓reduceIte]
  · have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
    have hmap : ∀ m < n, (List.range (m + 1)).map a = (!b) :: List.replicate m false := by
      intro m hm
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.length_map, List.length_range] at hi1
      simp only [List.getElem_map, List.getElem_range]
      cases i with
      | zero => simp only [a, ↓reduceIte, List.getElem_cons_zero]
      | succ i' =>
          have hne0 : i' + 1 ≠ 0 := Nat.succ_ne_zero i'
          have hlt : i' + 1 < n := by omega
          simp only [a, hne0, hlt, ↓reduceIte, List.getElem_cons_succ, List.getElem_replicate]
    have hneq_ev : ∀ v1 v2 : Nat, evalMatrix (neqGateClauses v1 v2) a = true ↔ a v2 = !a v1 := by
      intro v1 v2
      simp only [evalMatrix, neqGateClauses, QClause.eval, QLit.eval,
        List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
      cases a v1 <;> cases a v2 <;> decide
    have heq_ev : ∀ v1 v2 : Nat, evalMatrix (eqGateClauses v1 v2) a = true ↔ a v2 = a v1 := by
      intro v1 v2
      simp only [evalMatrix, eqGateClauses, QClause.eval, QLit.eval,
        List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
      cases a v1 <;> cases a v2 <;> decide
    have hxor_ev : ∀ v1 v2 v3 : Nat,
        evalMatrix (xorGateClauses v1 v2 v3) a = true ↔ a v3 = xor (a v1) (a v2) := by
      intro v1 v2 v3
      simp only [evalMatrix, xorGateClauses, QClause.eval, QLit.eval,
        List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
      cases a v1 <;> cases a v2 <;> cases a v3 <;> decide
    have ha_t : ∀ m < n, a (n + 1 + m) = !b := by
      intro m _
      have h1 : n + 1 + m ≠ 0 := by omega
      have h2 : ¬(n + 1 + m < n) := by omega
      have h3 : n + 1 + m ≠ n := by omega
      simp only [a, h1, h2, h3, ↓reduceIte]
    have ha_x : ∀ k, 1 ≤ k → k < n → a k = false := by
      intro k hk1 hkn
      have h1 : k ≠ 0 := by omega
      simp only [a, h1, hkn, ↓reduceIte]
    have ha_z : a n = b := by
      have h1 : n ≠ 0 := by omega
      have h2 : ¬(n < n) := Nat.lt_irrefl n
      simp only [a, h1, h2, ↓reduceIte]
    simp only [qparityMatrix, hn0, Bool.false_eq_true, ↓reduceIte, evalMatrix_append,
      Bool.and_eq_true, xorChainClauses, evalMatrix_flatMap_eq_true, List.mem_range,
      heq_ev, hxor_ev, hneq_ev]
    refine ⟨⟨?_, fun k hk => ?_⟩, ?_⟩
    · rw [show a (n + 1) = !b from by simpa only [Nat.add_zero] using ha_t 0 hn]
      simp only [a, ↓reduceIte]
    · rw [show n + 1 + k + 1 = n + 1 + (k + 1) by omega,
        ha_t (k + 1) (by omega), ha_t k (by omega), ha_x (k + 1) (by omega) (by omega),
        Bool.xor_false]
    · rw [ha_t (n - 1) (by omega), ha_z]

/-- Propositional CNF obtained by fixing the outer input `x_0..x_{n-1}` to `x` and universal `z`
to `parityWord x` in `qparityPCNF n` via unit clauses. -/
def qparityFixedInputCNF (n : Nat) (x : OracleCircuit.Word) :
    PigeonholeTreeResolution.CNF (pcnfVarBound (qparityPCNF n)) :=
  pcnfToCNF (qparityPCNF n) ++
    ((List.range n).filterMap fun i =>
      if h : i < pcnfVarBound (qparityPCNF n) then
        some [⟨⟨i, h⟩, OracleCircuit.lookup x i⟩]
      else none) ++
    (if h : n < pcnfVarBound (qparityPCNF n) then
      [[⟨⟨n, h⟩, parityWord x⟩]]
    else [])

private theorem qparity_var_lt_bound (n v : Nat) (hv : v ≤ 2 * n) :
    v < pcnfVarBound (qparityPCNF n) := by
  apply lt_pcnfVarBound_of_mem_prefixVars
  change v ∈ (qparityPrefix n).map Prod.snd
  simp only [qparityPrefix, List.map_append, List.map_cons, List.map_map]
  rw [show (embedExistentialPrefix n).map Prod.snd = List.range n from
    prefixVars_embedExistentialPrefix n]
  by_cases hlt : v < n
  · exact List.mem_append_left _ (List.mem_range.mpr hlt)
  · apply List.mem_append_right
    by_cases heq : v = n
    · subst heq; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨v - (n + 1), List.mem_range.mpr (by omega), ?_⟩)
      dsimp only [Function.comp_def]; omega

private def qpFinX (n i : Nat) (hi : i < n) : Fin (pcnfVarBound (qparityPCNF n)) :=
  ⟨i, qparity_var_lt_bound n i (by omega)⟩

private def qpFinZ (n : Nat) : Fin (pcnfVarBound (qparityPCNF n)) :=
  ⟨n, qparity_var_lt_bound n n (by omega)⟩

private def qpFinT (n i : Nat) (hi : i < n) : Fin (pcnfVarBound (qparityPCNF n)) :=
  ⟨n + 1 + i, qparity_var_lt_bound n (n + 1 + i) (by omega)⟩

private theorem qparity_eqClause_mem {n : Nat} (hn : 1 ≤ n) (sX sT : Bool)
    (hc : [⟨0, sX⟩, ⟨n + 1, sT⟩] ∈ eqGateClauses 0 (n + 1)) :
    [⟨qpFinX n 0 hn, sX⟩, ⟨qpFinT n 0 hn, sT⟩] ∈ pcnfToCNF (qparityPCNF n) := by
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  have hm : [⟨0, sX⟩, ⟨n + 1, sT⟩] ∈ (qparityPCNF n).matrix := by
    change _ ∈ qparityMatrix n
    simp only [qparityMatrix, hn0, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_left _ (by
      simp only [xorChainClauses, hn0, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_append_left _ hc)
  have hmem := mem_pcnfToCNF_of_mem hm
  have h1 : 0 < pcnfVarBound (qparityPCNF n) := (qpFinX n 0 hn).isLt
  have h2 : n + 1 < pcnfVarBound (qparityPCNF n) := qparity_var_lt_bound n (n + 1) (by omega)
  simpa only [qClauseToClause, h1, h2, ↓reduceDIte, qpFinX, qpFinT, Nat.add_zero] using hmem

private theorem qparity_xorClause_mem {n k : Nat} (hk : k + 1 < n) (sA sX sB : Bool)
    (hc : [⟨n + 1 + k, sA⟩, ⟨k + 1, sX⟩, ⟨n + 1 + k + 1, sB⟩] ∈
      xorGateClauses (n + 1 + k) (k + 1) (n + 1 + k + 1)) :
    [⟨qpFinT n k (by omega), sA⟩, ⟨qpFinX n (k + 1) hk, sX⟩, ⟨qpFinT n (k + 1) hk, sB⟩] ∈
      pcnfToCNF (qparityPCNF n) := by
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  have hm : [⟨n + 1 + k, sA⟩, ⟨k + 1, sX⟩, ⟨n + 1 + k + 1, sB⟩] ∈ (qparityPCNF n).matrix := by
    change _ ∈ qparityMatrix n
    simp only [qparityMatrix, hn0, Bool.false_eq_true, ↓reduceIte]
    apply List.mem_append_left
    simp only [xorChainClauses, hn0, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), hc⟩)
  have hmem := mem_pcnfToCNF_of_mem hm
  have h1 : n + 1 + k < pcnfVarBound (qparityPCNF n) := (qpFinT n k (by omega)).isLt
  have h2 : k + 1 < pcnfVarBound (qparityPCNF n) := (qpFinX n (k + 1) hk).isLt
  have h3 : n + 1 + k + 1 < pcnfVarBound (qparityPCNF n) :=
    qparity_var_lt_bound n (n + 1 + k + 1) (by omega)
  have hadd : (⟨n + 1 + k + 1, h3⟩ : Fin (pcnfVarBound (qparityPCNF n))) = qpFinT n (k + 1) hk :=
    Fin.ext (by dsimp only [qpFinT]; omega)
  simpa only [qClauseToClause, h1, h2, h3, ↓reduceDIte, qpFinT, qpFinX, hadd] using hmem

private theorem qparity_neqClause_mem {n : Nat} (hn : 1 ≤ n) (sZ sT : Bool)
    (hc : [⟨n, sZ⟩, ⟨n + 1 + (n - 1), sT⟩] ∈ neqGateClauses n (n + 1 + (n - 1))) :
    [⟨qpFinZ n, sZ⟩, ⟨qpFinT n (n - 1) (by omega), sT⟩] ∈ pcnfToCNF (qparityPCNF n) := by
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  have hm : [⟨n, sZ⟩, ⟨n + 1 + (n - 1), sT⟩] ∈ (qparityPCNF n).matrix := by
    change _ ∈ qparityMatrix n
    simp only [qparityMatrix, hn0, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_right _ hc
  have hmem := mem_pcnfToCNF_of_mem hm
  have h1 : n < pcnfVarBound (qparityPCNF n) := (qpFinZ n).isLt
  have h2 : n + 1 + (n - 1) < pcnfVarBound (qparityPCNF n) := (qpFinT n (n - 1) (by omega)).isLt
  simpa only [qClauseToClause, h1, h2, ↓reduceDIte, qpFinZ, qpFinT] using hmem

private theorem dagStepsValid_append_local {m : Nat} {F : PigeonholeTreeResolution.CNF m}
    {prev : List (PigeonholeTreeResolution.Clause m)} {s₁ s₂ : List (DAGResStep m)}
    (h1 : dagStepsValid F prev s₁ = true)
    (h2 : dagStepsValid F (prev ++ s₁.map DAGResStep.clause) s₂ = true) :
    dagStepsValid F prev (s₁ ++ s₂) = true := by
  induction s₁ generalizing prev with
  | nil => simpa using h2
  | cons s ss ih =>
      simp only [dagStepsValid, Bool.and_eq_true, List.cons_append] at h1 ⊢
      refine ⟨h1.1, ih h1.2 ?_⟩
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using h2

private theorem dagRes_unit_elim2 {m : Nat} {F : PigeonholeTreeResolution.CNF m}
    {prev : List (PigeonholeTreeResolution.Clause m)}
    {v : Fin m} {b : Bool} {l2 : PigeonholeTreeResolution.Lit m} {iU iC : Nat}
    (hU : prev[iU]? = some [⟨v, b⟩]) (hC : prev[iC]? = some [⟨v, !b⟩, l2]) :
    (DAGResStep.resolve v (if b then iU else iC) (if b then iC else iU) [l2]).isValid F prev = true := by
  cases b with
  | true =>
      simp only [↓reduceIte, DAGResStep.isValid, hU, hC, Bool.not_true, Bool.and_eq_true,
        decide_eq_true_eq, List.all_cons, List.all_nil, Bool.or_eq_true, Bool.and_true]
      exact ⟨⟨⟨List.mem_cons_self, List.mem_cons_self⟩, Or.inl trivial⟩,
        Or.inl trivial, Or.inr List.mem_cons_self⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, DAGResStep.isValid, hU, hC, Bool.not_false,
        Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.or_eq_true,
        Bool.and_true]
      exact ⟨⟨⟨List.mem_cons_self, List.mem_cons_self⟩,
        Or.inl trivial, Or.inr List.mem_cons_self⟩, Or.inl trivial⟩

private theorem dagRes_unit_elim3 {m : Nat} {F : PigeonholeTreeResolution.CNF m}
    {prev : List (PigeonholeTreeResolution.Clause m)}
    {v : Fin m} {b : Bool} {l2 l3 : PigeonholeTreeResolution.Lit m} {iU iC : Nat}
    (hU : prev[iU]? = some [⟨v, b⟩]) (hC : prev[iC]? = some [⟨v, !b⟩, l2, l3]) :
    (DAGResStep.resolve v (if b then iU else iC) (if b then iC else iU) [l2, l3]).isValid F prev = true := by
  cases b with
  | true =>
      simp only [↓reduceIte, DAGResStep.isValid, hU, hC, Bool.not_true, Bool.and_eq_true,
        decide_eq_true_eq, List.all_cons, List.all_nil, Bool.or_eq_true, Bool.and_true]
      exact ⟨⟨⟨List.mem_cons_self, List.mem_cons_self⟩, Or.inl trivial⟩,
        Or.inl trivial, Or.inr List.mem_cons_self, Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, DAGResStep.isValid, hU, hC, Bool.not_false,
        Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.or_eq_true,
        Bool.and_true]
      exact ⟨⟨⟨List.mem_cons_self, List.mem_cons_self⟩,
        Or.inl trivial, Or.inr List.mem_cons_self, Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
        Or.inl trivial⟩

private theorem dagRes_unit_contra {m : Nat} {F : PigeonholeTreeResolution.CNF m}
    {prev : List (PigeonholeTreeResolution.Clause m)}
    {v : Fin m} {b : Bool} {i1 i2 : Nat}
    (h1 : prev[i1]? = some [⟨v, b⟩]) (h2 : prev[i2]? = some [⟨v, !b⟩]) :
    (DAGResStep.resolve v (if b then i1 else i2) (if b then i2 else i1) []).isValid F prev = true := by
  cases b with
  | true =>
      simp only [↓reduceIte, DAGResStep.isValid, h1, h2, Bool.not_true, Bool.and_eq_true,
        decide_eq_true_eq, List.all_cons, List.all_nil, Bool.or_eq_true, Bool.and_true]
      exact ⟨⟨⟨List.mem_cons_self, List.mem_cons_self⟩, Or.inl trivial⟩, Or.inl trivial⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, DAGResStep.isValid, h1, h2, Bool.not_false,
        Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.or_eq_true,
        Bool.and_true]
      exact ⟨⟨⟨List.mem_cons_self, List.mem_cons_self⟩, Or.inl trivial⟩, Or.inl trivial⟩

/-- **Linear `O(n)` Propositional Resolution Refutation of `QParity_n` on Every Counterexample
Input `(x, z = parityWord x)` (`[propext, Quot.sound]`):**
Unit propagation along `xorChainClauses` contradicts `neqGateClauses` in at most `4 * n + 4`
`DAGResProof` steps. -/
theorem qparity_fixed_xz_poly_res {n : Nat} (hn : 1 ≤ n) (x : OracleCircuit.Word)
    (hx : x ∈ wordsOfLen n) :
    ∃ π : DAGResProof (qparityFixedInputCNF n x), π.size ≤ 4 * n + 4 := by
  let F := qparityFixedInputCNF n x
  have hmem_mat : ∀ c ∈ pcnfToCNF (qparityPCNF n), c ∈ F := fun c hc =>
    List.mem_append_left _ (List.mem_append_left _ hc)
  have hmem_x : ∀ (i : Nat) (hi : i < n), [⟨qpFinX n i hi, OracleCircuit.lookup x i⟩] ∈ F := by
    intro i hi
    apply List.mem_append_left; apply List.mem_append_right
    refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
    simp only [qpFinX, qparity_var_lt_bound n i (by omega), ↓reduceDIte]
  have hmem_z : [⟨qpFinZ n, parityWord x⟩] ∈ F := by
    apply List.mem_append_right
    simp only [qpFinZ, qparity_var_lt_bound n n (by omega), ↓reduceDIte, List.mem_singleton]
  have hchain : ∀ m (hm : m < n),
      ∃ steps : List (DAGResStep (pcnfVarBound (qparityPCNF n))),
        dagStepsValid F [] steps = true ∧
        steps.length = 4 * m + 3 ∧
        getElem? (steps.map DAGResStep.clause) (steps.length - 1) =
          some [⟨qpFinT n m hm, parityWord ((List.range (m + 1)).map (wordToQAssign x))⟩] := by
    intro m
    induction m with
    | zero =>
        intro _
        let b0 := OracleCircuit.lookup x 0
        have hb0_eq : parityWord ((List.range 1).map (wordToQAssign x)) = b0 := by
          simp only [List.range_one, List.map_singleton, parityWord_cons, parityWord_nil,
            Bool.xor_false, wordToQAssign, b0]
        have hax_eq : [⟨qpFinX n 0 hn, !b0⟩, ⟨qpFinT n 0 hn, b0⟩] ∈ F := by
          apply hmem_mat; apply qparity_eqClause_mem hn
          cases b0 <;> simp [eqGateClauses]
        let st : List (DAGResStep (pcnfVarBound (qparityPCNF n))) :=
          [ .axiomClause [⟨qpFinX n 0 hn, b0⟩],
            .axiomClause [⟨qpFinX n 0 hn, !b0⟩, ⟨qpFinT n 0 hn, b0⟩],
            .resolve (qpFinX n 0 hn) (if b0 then 0 else 1) (if b0 then 1 else 0)
              [⟨qpFinT n 0 hn, b0⟩] ]
        refine ⟨st, ?_, rfl, by rw [hb0_eq]; rfl⟩
        dsimp only [st, dagStepsValid, DAGResStep.clause]
        simp only [List.nil_append, List.cons_append, Bool.and_eq_true]
        exact ⟨decide_eq_true (hmem_x 0 hn), decide_eq_true hax_eq,
          dagRes_unit_elim2 (v := qpFinX n 0 hn) (b := b0) rfl rfl, trivial⟩
    | succ k ih =>
        intro hk
        obtain ⟨prevS, hprevV, hprevL, hprevLast⟩ := ih (by omega)
        let prevCls := prevS.map DAGResStep.clause
        let L := prevCls.length
        have hL_eq : L = 4 * k + 3 := by simp only [L, prevCls, List.length_map, hprevL]
        let pK := parityWord ((List.range (k + 1)).map (wordToQAssign x))
        let bK := OracleCircuit.lookup x (k + 1)
        have hnext_par : parityWord ((List.range (k + 2)).map (wordToQAssign x)) = xor pK bK := by
          rw [List.range_succ, List.map_append, List.map_singleton, parityWord_append,
            parityWord_cons, parityWord_nil, Bool.xor_false]
          rfl
        have hax_xor : [⟨qpFinT n k (by omega), !pK⟩, ⟨qpFinX n (k + 1) hk, !bK⟩,
            ⟨qpFinT n (k + 1) hk, xor pK bK⟩] ∈ F := by
          apply hmem_mat; apply qparity_xorClause_mem hk
          cases pK <;> cases bK <;> simp [xorGateClauses]
        let ext : List (DAGResStep (pcnfVarBound (qparityPCNF n))) :=
          [ .axiomClause [⟨qpFinX n (k + 1) hk, bK⟩],
            .axiomClause [⟨qpFinT n k (by omega), !pK⟩, ⟨qpFinX n (k + 1) hk, !bK⟩,
              ⟨qpFinT n (k + 1) hk, xor pK bK⟩],
            .resolve (qpFinT n k (by omega)) (if pK then L - 1 else L + 1)
              (if pK then L + 1 else L - 1)
              [⟨qpFinX n (k + 1) hk, !bK⟩, ⟨qpFinT n (k + 1) hk, xor pK bK⟩],
            .resolve (qpFinX n (k + 1) hk) (if bK then L else L + 2)
              (if bK then L + 2 else L)
              [⟨qpFinT n (k + 1) hk, xor pK bK⟩] ]
        have hprev_lt : L - 1 < prevCls.length := by omega
        have hgetPrev : ∀ tl, getElem? (prevCls ++ tl) (L - 1) =
            some [⟨qpFinT n k (by omega), pK⟩] :=
          fun tl => by
            rw [List.getElem?_append_left hprev_lt]
            have : L - 1 = prevS.length - 1 := by omega
            rw [this]; exact hprevLast
        have hoff : ∀ tl (j : Nat), getElem? (prevCls ++ tl) (L + j) = tl[j]? := fun tl j => by
          rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        have hextV : dagStepsValid F prevCls ext = true := by
          dsimp only [ext, dagStepsValid, DAGResStep.clause]
          simp only [List.append_assoc, List.singleton_append, Bool.and_eq_true]
          refine ⟨decide_eq_true (hmem_x (k + 1) hk), decide_eq_true hax_xor, ?_, ?_, trivial⟩
          · exact dagRes_unit_elim3 (v := qpFinT n k (by omega)) (b := pK)
              (hgetPrev _) (hoff _ 1)
          · exact dagRes_unit_elim2 (v := qpFinX n (k + 1) hk) (b := bK)
              (by rw [← Nat.add_zero L, hoff _ 0]; rfl)
              (by rw [hoff _ 2]; rfl)
        refine ⟨prevS ++ ext, dagStepsValid_append_local hprevV hextV,
          by simp only [List.length_append, hprevL, ext, List.length_cons, List.length_nil]; omega,
          ?_⟩
        rw [List.map_append, List.length_append, List.getElem?_append_right (by
          simp only [List.length_map, ext, List.length_cons, List.length_nil]; omega)]
        have hsub : prevS.length + ext.length - 1 - (prevS.map DAGResStep.clause).length = 3 := by
          simp only [List.length_map, ext, List.length_cons, List.length_nil]; omega
        rw [hsub, hnext_par]; rfl
  obtain ⟨chainS, hchainV, hchainL, hchainLast⟩ := hchain (n - 1) (by omega)
  let chainCls := chainS.map DAGResStep.clause
  let M := chainCls.length
  have hM_eq : M = 4 * (n - 1) + 3 := by simp only [M, chainCls, List.length_map, hchainL]
  let pFull := parityWord x
  have hpar_eq : parityWord ((List.range (n - 1 + 1)).map (wordToQAssign x)) = pFull := by
    rw [show n - 1 + 1 = n by omega, map_wordToQAssign_full hx]
  rw [hpar_eq] at hchainLast
  have hax_neq : [⟨qpFinZ n, !pFull⟩, ⟨qpFinT n (n - 1) (by omega), !pFull⟩] ∈ F := by
    apply hmem_mat; apply qparity_neqClause_mem hn
    cases pFull <;> simp [neqGateClauses]
  let endS : List (DAGResStep (pcnfVarBound (qparityPCNF n))) :=
    [ .axiomClause [⟨qpFinZ n, pFull⟩],
      .axiomClause [⟨qpFinZ n, !pFull⟩, ⟨qpFinT n (n - 1) (by omega), !pFull⟩],
      .resolve (qpFinZ n) (if pFull then M else M + 1) (if pFull then M + 1 else M)
        [⟨qpFinT n (n - 1) (by omega), !pFull⟩],
      .resolve (qpFinT n (n - 1) (by omega)) (if pFull then M - 1 else M + 2)
        (if pFull then M + 2 else M - 1) [] ]
  have hM_lt : M - 1 < chainCls.length := by omega
  have hgetLast : ∀ tl, getElem? (chainCls ++ tl) (M - 1) =
      some [⟨qpFinT n (n - 1) (by omega), pFull⟩] := fun tl => by
    rw [List.getElem?_append_left hM_lt]
    have : M - 1 = chainS.length - 1 := by omega
    rw [this]; exact hchainLast
  have hoff : ∀ tl (j : Nat), getElem? (chainCls ++ tl) (M + j) = tl[j]? := fun tl j => by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hendV : dagStepsValid F chainCls endS = true := by
    dsimp only [endS, dagStepsValid, DAGResStep.clause]
    simp only [List.append_assoc, List.singleton_append, Bool.and_eq_true]
    refine ⟨decide_eq_true hmem_z, decide_eq_true hax_neq, ?_, ?_, trivial⟩
    · exact dagRes_unit_elim2 (v := qpFinZ n) (b := pFull)
        (by rw [← Nat.add_zero M, hoff _ 0]; rfl)
        (by rw [hoff _ 1]; rfl)
    · exact dagRes_unit_contra (v := qpFinT n (n - 1) (by omega)) (b := pFull)
        (hgetLast _) (hoff _ 2)
  refine ⟨⟨chainS ++ endS, dagStepsValid_append_local hchainV hendV,
    List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩, ?_⟩
  · simp only [endS, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; rfl
  · simp only [DAGResProof.size, List.length_append, hchainL, endS, List.length_cons,
      List.length_nil]; omega

/-- **Zero Propositional Hardness of `QParity_n`:**
Certifies simultaneously that:
1. Fixing only `z = false` or `z = true` leaves `qparityMatrix n` satisfiable;
2. Fixing any input `x ∈ {0,1}^n` together with the winning response `z = parityWord x` yields
   an explicit `≤ 4 * n + 4`-step propositional `DAGResProof`;
3. The full universal expansion `qparityMatrix[z := false] ∧ qparityMatrix[z := true]` has an
   explicit `≤ 18 * n + 4`-step propositional `DAGResProof` (`ForallExpResProof`).
Hence `QParity_n` carries zero propositional hardness; its exponential hardness against
`AC⁰-Frege + ∀-red` is 100% genuine QBF quantifier-alternation hardness. -/
theorem qparity_propositional_restriction_poly_res {n : Nat} (hn : 1 ≤ n) :
    (∀ b : Bool, ∃ a : QAssign, a n = b ∧ evalMatrix (qparityMatrix n) a = true) ∧
    (∀ x ∈ wordsOfLen n, ∃ π : DAGResProof (qparityFixedInputCNF n x), π.size ≤ 4 * n + 4) ∧
    (∃ π : ForallExpResProof (qparityPCNF n), π.size ≤ 18 * n + 4) :=
  ⟨qparity_fixed_z_satisfiable hn, qparity_fixed_xz_poly_res hn,
    forallExpRes_qparity_poly_refutation hn⟩

/-! ## Section 4: Exponential `AC⁰-Frege + ∀-red` Lower Bound on `QParity_n` -/

/-- **Unconditional Exponential `AC⁰-Frege + ∀-red` Lower Bound on `QParity_n`:**
Combining Theorem 1A (`qAC0Frege_extracts_ac0_strategy`) with `qparity_unique_winning_strategy`
and Razborov–Smolensky (`AC0ParityLowerBound.parity_ac0_lower_bound`), every depth-`d`
`AC⁰-Frege + ∀-red` refutation `π` of `qparityPCNF n` satisfies
`3 ^ ℓ ≤ 4 * (n + 4 * π.symbolSize + 2)` whenever `16 * ((2 * ℓ) ^ (d + 3) + 1) ^ 2 ≤ n + 1`. -/
theorem qac0Frege_qparity_exp_lower_bound {d n ℓ : Nat} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hdeg : 16 * ((2 * ℓ) ^ (d + 3) + 1) ^ 2 ≤ n + 1)
    (π : QAC0FregeProof d (qparityPCNF n)) :
    3 ^ ℓ ≤ 4 * (n + 4 * π.symbolSize + 2) := by
  obtain ⟨hfals, hwf, hvc, hdepth, hsz, heval⟩ :=
    qAC0Frege_extracts_ac0_strategy (Φ := qparityPCNF n) (n := n) (zVar := n)
      (rest := (List.range n).map fun i => (.exist, n + 1 + i)) rfl π
  let C := extractQAC0CircuitForFirstUniv n n π
  have hcomp : ∀ x ∈ wordsOfLen n, C.eval x = parityWord x := by
    intro x hx
    rw [heval x (wordToQAssign x) (fun _ _ => rfl)]
    exact qparity_unique_winning_strategy hn (extractQPKTStrategy π.toQTC0Frege) hfals x hx
  have hdegC : 16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1 := by
    have hp : (2 * ℓ) ^ C.depth ≤ (2 * ℓ) ^ (d + 3) :=
      Nat.pow_le_pow_right (by omega) hdepth
    have h1 : (2 * ℓ) ^ C.depth + 1 ≤ (2 * ℓ) ^ (d + 3) + 1 := by omega
    have h2 : ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ ((2 * ℓ) ^ (d + 3) + 1) ^ 2 := by
      simp only [Nat.pow_two]; exact Nat.mul_le_mul h1 h1
    omega
  have hlb := parity_ac0_lower_bound n ℓ hℓ C hwf hvc hcomp hdegC
  dsimp only [C] at hlb
  omega

/-- **Super-Polynomial `AC⁰-Frege + ∀-red` Lower Bound on `QParity_n`:**
For every fixed depth `d` and polynomial bound `A * (n + 2) ^ k`, no family of depth-`d`
`AC⁰-Frege + ∀-red` refutations of `qparityPCNF n` stays within `A * (n + 2) ^ k`. -/
theorem qac0Frege_qparity_superpoly_lower_bound (d A k : Nat)
    (π : (n : Nat) → 1 ≤ n → QAC0FregeProof d (qparityPCNF n)) :
    ¬ (∀ n (hn : 1 ≤ n), (π n hn).symbolSize ≤ A * (n + 2) ^ k) := by
  intro hpoly
  let C (n : Nat) : AC0Circuit :=
    match n with
    | 0 => { varCount := 0, gates := [.const false], output := 0 }
    | m + 1 => extractQAC0CircuitForFirstUniv (m + 1) (m + 1) (π (m + 1) (Nat.succ_pos m))
  have hwf : ∀ n, (C n).WellFormed := by
    intro n; cases n with
    | zero =>
        refine ⟨Nat.zero_lt_one, fun i => ?_⟩
        rcases i with ⟨iv, hi⟩
        have hiv : iv = 0 := by change iv < 1 at hi; omega
        subst hiv; rfl
    | succ m =>
        exact (qAC0Frege_extracts_ac0_strategy (Φ := qparityPCNF (m + 1)) (n := m + 1)
          (zVar := m + 1) (rest := (List.range (m + 1)).map fun i => (.exist, m + 1 + 1 + i))
          rfl (π (m + 1) (Nat.succ_pos m))).2.1
  have hvc : ∀ n, (C n).varCount = n := by
    intro n; cases n with
    | zero => rfl
    | succ m =>
        exact (qAC0Frege_extracts_ac0_strategy (Φ := qparityPCNF (m + 1)) (n := m + 1)
          (zVar := m + 1) (rest := (List.range (m + 1)).map fun i => (.exist, m + 1 + 1 + i))
          rfl (π (m + 1) (Nat.succ_pos m))).2.2.1
  have hdepth : ∀ n, (C n).depth ≤ d + 3 := by
    intro n; cases n with
    | zero => exact Nat.zero_le _
    | succ m =>
        exact (qAC0Frege_extracts_ac0_strategy (Φ := qparityPCNF (m + 1)) (n := m + 1)
          (zVar := m + 1) (rest := (List.range (m + 1)).map fun i => (.exist, m + 1 + 1 + i))
          rfl (π (m + 1) (Nat.succ_pos m))).2.2.2.1
  have hsize : ∀ n, (C n).gates.length ≤ (4 * A + 2) * (n + 2) ^ (k + 1) := by
    intro n; cases n with
    | zero =>
        change 1 ≤ (4 * A + 2) * 2 ^ (k + 1)
        exact Nat.le_trans Nat.one_le_two_pow (Nat.le_mul_of_pos_left _ (by omega))
    | succ m =>
        let N := m + 1
        obtain ⟨_, _, _, _, hsz, _⟩ :=
          qAC0Frege_extracts_ac0_strategy (Φ := qparityPCNF N) (n := N) (zVar := N)
            (rest := (List.range N).map fun i => (.exist, N + 1 + i)) rfl (π N (Nat.succ_pos m))
        have hp := hpoly N (Nat.succ_pos m)
        have h4A : 4 * (π N (Nat.succ_pos m)).symbolSize ≤ 4 * A * (N + 2) ^ k := by
          have := Nat.mul_le_mul_left 4 hp; rwa [← Nat.mul_assoc] at this
        have hpow_ge1 : 1 ≤ (N + 2) ^ k := Nat.pow_pos (by omega)
        have h1 : N + 2 ≤ 2 * (N + 2) ^ (k + 1) := by
          have hle : N + 2 ≤ (N + 2) * (N + 2) ^ k := Nat.le_mul_of_pos_right _ hpow_ge1
          have hpow : (N + 2) * (N + 2) ^ k = (N + 2) ^ (k + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm]
          omega
        have h2 : 4 * A * (N + 2) ^ k ≤ 4 * A * (N + 2) ^ (k + 1) := by
          rw [Nat.pow_succ]
          exact Nat.mul_le_mul_left (4 * A) (Nat.le_mul_of_pos_right _ (by omega))
        have hcomb : 2 * (N + 2) ^ (k + 1) + 4 * A * (N + 2) ^ (k + 1) =
            (4 * A + 2) * (N + 2) ^ (k + 1) := by
          rw [Nat.add_comm, ← Nat.add_mul]
        change (extractQAC0CircuitForFirstUniv N N (π N (Nat.succ_pos m))).gates.length ≤
          (4 * A + 2) * (N + 2) ^ (k + 1)
        exact Nat.le_trans hsz (by omega)
  apply parity_not_in_AC0 (d + 3) (4 * A + 2) (k + 1) C hwf hvc hdepth hsize
  intro n x hx
  cases n with
  | zero =>
      obtain rfl : x = [] := (mem_wordsOfLen_iff 0 x).mp hx |> List.eq_nil_of_length_eq_zero
      rfl
  | succ m =>
      let N := m + 1
      obtain ⟨hfals, _, _, _, _, heval⟩ :=
        qAC0Frege_extracts_ac0_strategy (Φ := qparityPCNF N) (n := N) (zVar := N)
          (rest := (List.range N).map fun i => (.exist, N + 1 + i)) rfl (π N (Nat.succ_pos m))
      change (extractQAC0CircuitForFirstUniv N N (π N (Nat.succ_pos m))).eval x = parityWord x
      rw [heval x (wordToQAssign x) (fun _ _ => rfl)]
      exact qparity_unique_winning_strategy (Nat.succ_pos m) _ hfals x hx

/-! ## Section 5: Polynomial Depth-`4` `TC⁰-Frege + ∀-red` Refutation of `QParity_n` & Theorem 2 -/

private theorem lift_pktStepsValid {Φ : PCNF} :
    ∀ (steps : List (PKTStep (pcnfVarBound Φ))) (prev : List (PKTSequent (pcnfVarBound Φ))),
      pktStepsValid (pcnfToCNF Φ) prev steps = true →
      qpktStepsValid Φ prev (steps.map QPKTStep.prop) = true
  | [], _, _ => rfl
  | s :: ss, prev, hv => by
      simp only [pktStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, qpktStepsValid, QPKTStep.isValid, QPKTStep.sequent,
        Bool.and_eq_true]
      exact ⟨hv.1, lift_pktStepsValid ss (prev ++ [s.sequent]) hv.2⟩

private theorem lift_pktRun {Φ : PCNF} :
    ∀ (steps : List (PKTStep (pcnfVarBound Φ))) (prev : List (PKTSequent (pcnfVarBound Φ))),
      qpktRun prev (steps.map QPKTStep.prop) = pktRun prev steps
  | [], _ => rfl
  | s :: ss, prev => by
      simp only [List.map_cons, qpktRun, pktRun, QPKTStep.sequent, lift_pktRun ss]

/-- Running list of input variable formulas `[.var x_m, …, .var x_0]` matching `pkt_xor_cons`. -/
private def qpXLits (n : Nat) : (m : Nat) → m < n → List (PKTFormula (pcnfVarBound (qparityPCNF n)))
  | 0, h0 => [.var (qpFinX n 0 h0)]
  | k + 1, hk => .var (qpFinX n (k + 1) hk) :: qpXLits n k (by omega)

private theorem qpXLits_bounds (n : Nat) : ∀ (m : Nat) (hm : m < n),
    (qpXLits n m hm).length = m + 1 ∧
    PKTFormula.depth.maxDepth (qpXLits n m hm) = 0 ∧
    PKTFormula.size.sumSize (qpXLits n m hm) = m + 1 ∧
    ∀ v : Fin (pcnfVarBound (qparityPCNF n)),
      pktOccursIn.anyOccurs v (qpXLits n m hm) = true → v.val < n
  | 0, h0 => ⟨rfl, rfl, rfl, fun v hv => by
      simp only [qpXLits, pktOccursIn.anyOccurs, pktOccursIn, Bool.or_false,
        decide_eq_true_eq] at hv
      rw [hv]; exact h0⟩
  | k + 1, hk => by
      obtain ⟨hl, hd, hs, ho⟩ := qpXLits_bounds n k (by omega)
      refine ⟨by simp only [qpXLits, List.length_cons, hl],
        by simp only [qpXLits, PKTFormula.depth.maxDepth, PKTFormula.depth, hd]; rfl,
        by simp only [qpXLits, PKTFormula.size.sumSize, PKTFormula.size, hs]; omega,
        fun v hv => ?_⟩
      simp only [qpXLits, pktOccursIn.anyOccurs, pktOccursIn, Bool.or_eq_true,
        decide_eq_true_eq] at hv
      rcases hv with rfl | hrest
      · exact hk
      · exact ho v hrest

private theorem pktOccursIn_parityPKT {n : Nat} (v : Fin n) (fs : List (PKTFormula n)) :
    pktOccursIn v (parityPKT fs) = true → pktOccursIn.anyOccurs v fs = true := by
  intro h
  have hodd : ∀ (js : List Nat),
      pktOccursIn.anyOccurs v (js.map fun j => exFormula j fs) = true →
      pktOccursIn.anyOccurs v fs = true := by
    intro js; induction js with
    | nil => intro h0; cases h0
    | cons j rest ih =>
        intro h1
        simp only [List.map_cons, pktOccursIn.anyOccurs, Bool.or_eq_true] at h1
        rcases h1 with hj | hrest
        · simp only [exFormula, pktOccursIn, pktOccursIn.anyOccurs, Bool.or_false,
            Bool.or_eq_true] at hj
          exact hj.elim id id
        · exact ih hrest
  exact hodd (oddIndices fs.length) h

/-- Unpack a 2-literal CNF clause `[l₁, l₂] ∈ cnf` into `⟨[], [litToPKT l₁, litToPKT l₂]⟩`
in `PKTDerives` in `10` steps. -/
private theorem pkt_unpack_clause2 {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    {avail : List (PKTSequent n)} {d w : Nat}
    {l₁ l₂ : PigeonholeTreeResolution.Lit n}
    (hc : [l₁, l₂] ∈ cnf) (hd : 1 ≤ d) (hw : 16 ≤ w) :
    PKTDerives cnf avail d w ⟨[], [litToPKT l₁, litToPKT l₂]⟩ 10 := by
  let f₁ := litToPKT l₁
  let f₂ := litToPKT l₂
  have hd1 : f₁.depth = 0 := depth_litToPKT l₁
  have hd2 : f₂.depth = 0 := depth_litToPKT l₂
  have hs1 : f₁.size ≤ 2 := size_litToPKT_le l₁
  have hs2 : f₂.size ≤ 2 := size_litToPKT_le l₂
  have hhyp : PKTDerives cnf avail d w ⟨[], [.orList [f₁, f₂]]⟩ 1 :=
    PKTDerives.hyp hc hd (by
      simp only [clauseToPKT, List.map_cons, List.map_nil, PKTFormula.size,
        PKTFormula.size.sumSize]; change 1 + (f₁.size + (f₂.size + 0)) + 1 ≤ w; omega)
  have hax1 : PKTDerives cnf avail d w ⟨[f₁], [f₁, f₂]⟩ 2 :=
    PKTDerives.ax f₁ List.mem_cons_self List.mem_cons_self
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, hd1, hd2]; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize]; omega)
  have hax2 : PKTDerives cnf avail d w ⟨[f₂], [f₁, f₂]⟩ 2 :=
    PKTDerives.ax f₂ List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, hd1, hd2]; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize]; omega)
  have horL : PKTDerives cnf avail d w ⟨[.orList [f₁, f₂]], [f₁, f₂]⟩ 5 :=
    PKTDerives.orL [f₁, f₂] (PKTDerivesL.cons hax1 (PKTDerivesL.cons hax2 PKTDerivesL.nil))
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth, hd1, hd2]; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
  exact (PKTDerives.mp0 hhyp horL
    (by simp only [PKTFormula.depth, PKTFormula.depth.maxDepth, hd1, hd2]; omega)
    (by simp only [PKTFormula.depth.maxDepth, hd1, hd2]; omega)
    (by simp only [PKTFormula.size, PKTFormula.size.sumSize]; omega)).steps_le (by omega)

/-- Unpack a 3-literal CNF clause `[l₁, l₂, l₃] ∈ cnf` into
`⟨[], [litToPKT l₁, litToPKT l₂, litToPKT l₃]⟩` in `PKTDerives` in `12` steps. -/
private theorem pkt_unpack_clause3 {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    {avail : List (PKTSequent n)} {d w : Nat}
    {l₁ l₂ l₃ : PigeonholeTreeResolution.Lit n}
    (hc : [l₁, l₂, l₃] ∈ cnf) (hd : 1 ≤ d) (hw : 20 ≤ w) :
    PKTDerives cnf avail d w ⟨[], [litToPKT l₁, litToPKT l₂, litToPKT l₃]⟩ 12 := by
  let f₁ := litToPKT l₁
  let f₂ := litToPKT l₂
  let f₃ := litToPKT l₃
  have hd1 : f₁.depth = 0 := depth_litToPKT l₁
  have hd2 : f₂.depth = 0 := depth_litToPKT l₂
  have hd3 : f₃.depth = 0 := depth_litToPKT l₃
  have hs1 : f₁.size ≤ 2 := size_litToPKT_le l₁
  have hs2 : f₂.size ≤ 2 := size_litToPKT_le l₂
  have hs3 : f₃.size ≤ 2 := size_litToPKT_le l₃
  have hhyp : PKTDerives cnf avail d w ⟨[], [.orList [f₁, f₂, f₃]]⟩ 1 :=
    PKTDerives.hyp hc hd (by
      simp only [clauseToPKT, List.map_cons, List.map_nil, PKTFormula.size,
        PKTFormula.size.sumSize]; change 1 + (f₁.size + (f₂.size + (f₃.size + 0))) + 1 ≤ w; omega)
  have hax1 : PKTDerives cnf avail d w ⟨[f₁], [f₁, f₂, f₃]⟩ 2 :=
    PKTDerives.ax f₁ List.mem_cons_self List.mem_cons_self
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, hd1, hd2, hd3]; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize]; omega)
  have hax2 : PKTDerives cnf avail d w ⟨[f₂], [f₁, f₂, f₃]⟩ 2 :=
    PKTDerives.ax f₂ List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, hd1, hd2, hd3]; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize]; omega)
  have hax3 : PKTDerives cnf avail d w ⟨[f₃], [f₁, f₂, f₃]⟩ 2 :=
    PKTDerives.ax f₃ List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, hd1, hd2, hd3]; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize]; omega)
  have horL : PKTDerives cnf avail d w ⟨[.orList [f₁, f₂, f₃]], [f₁, f₂, f₃]⟩ 7 :=
    PKTDerives.orL [f₁, f₂, f₃]
      (PKTDerivesL.cons hax1 (PKTDerivesL.cons hax2 (PKTDerivesL.cons hax3 PKTDerivesL.nil)))
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth,
        hd1, hd2, hd3]; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
  exact (PKTDerives.mp0 hhyp horL
    (by simp only [PKTFormula.depth, PKTFormula.depth.maxDepth, hd1, hd2, hd3]; omega)
    (by simp only [PKTFormula.depth.maxDepth, hd1, hd2, hd3]; omega)
    (by simp only [PKTFormula.size, PKTFormula.size.sumSize]; omega)).steps_le (by omega)

/-- Uniform width bound `128 * (n + 4) ^ 2` for the depth-`4` `TC⁰-Frege + ∀-red` refutation of
`qparityPCNF n`. -/
private def qpTC0Width (n : Nat) : Nat :=
  128 * ((n + 4) * (n + 4))

private theorem qpTC0_parity_bounds {n m : Nat} (hm : m < n) :
    (parityPKT (qpXLits n m hm)).depth ≤ 3 ∧
    (parityPKT (qpXLits n m hm)).size ≤ 16 * ((n + 4) * (n + 4)) := by
  obtain ⟨hl, hd, hs, _⟩ := qpXLits_bounds n m hm
  refine ⟨Nat.le_trans (depth_parityPKT_le _) (by omega), ?_⟩
  have h1 := size_parityPKT_le (qpXLits n m hm)
  rw [hl, hs] at h1
  have hprod : (m + 1 + 1) * (4 + 2 * (m + 1)) ≤ 3 * ((n + 4) * (n + 4)) := by
    have ha : m + 1 + 1 ≤ n + 4 := by omega
    have hb : 4 + 2 * (m + 1) ≤ 3 * (n + 4) := by omega
    have hp := Nat.mul_le_mul ha hb
    calc (m + 1 + 1) * (4 + 2 * (m + 1))
        ≤ (n + 4) * (3 * (n + 4)) := hp
      _ = 3 * ((n + 4) * (n + 4)) := by rw [Nat.mul_left_comm]
  have h16 : 16 ≤ (n + 4) * (n + 4) := show 4 * 4 ≤ (n + 4) * (n + 4) from
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Inductive depth-`4` `PKT` derivation of `t_m ⇒ P_m` and `P_m ⇒ t_m` for every `m < n` in
`qparityPCNF n`. -/
private theorem qparity_pkt_chain {n : Nat} (hn : 1 ≤ n) :
    ∀ m (hm : m < n),
      PKTDerivesL (pcnfToCNF (qparityPCNF n)) [] 4 (qpTC0Width n)
        [⟨[.var (qpFinT n m hm)], [parityPKT (qpXLits n m hm)]⟩,
         ⟨[parityPKT (qpXLits n m hm)], [.var (qpFinT n m hm)]⟩]
        ((m + 1) * (800 * (n + 4) ^ 4 + 22000)) := by
  let cnf := pcnfToCNF (qparityPCNF n)
  let W := qpTC0Width n
  have hW_ge : 16 ≤ (n + 4) * (n + 4) := show 4 * 4 ≤ (n + 4) * (n + 4) from
    Nat.mul_le_mul (by omega) (by omega)
  have hW_def : W = 128 * ((n + 4) * (n + 4)) := rfl
  intro m
  induction m with
  | zero =>
      intro h0
      let X0 : PKTFormula (pcnfVarBound (qparityPCNF n)) := .var (qpFinX n 0 h0)
      let T0 : PKTFormula (pcnfVarBound (qparityPCNF n)) := .var (qpFinT n 0 h0)
      let P0 := parityPKT (qpXLits n 0 h0)
      obtain ⟨hdP0, hsP0⟩ : P0.depth ≤ 3 ∧ P0.size ≤ 16 * ((n + 4) * (n + 4)) :=
        qpTC0_parity_bounds h0
      have hsgT : PKTDerives cnf [] 4 W ⟨[X0], [P0]⟩ 10000 :=
        pkt_xor_singleton (cnf := cnf) (avail := []) (d := 4) (w := W) X0 true
          (by simp only [X0, PKTFormula.depth]; omega)
          (by
            simp only [X0, PKTFormula.size, W, qpTC0Width]
            have h1 : 5 * 5 ≤ (n + 4) * (n + 4) := Nat.mul_le_mul (by omega) (by omega)
            exact Nat.mul_le_mul_left 128 h1)
      have hsgF : PKTDerives cnf [] 4 W ⟨[.neg X0], [.neg P0]⟩ 10000 :=
        pkt_xor_singleton (cnf := cnf) (avail := []) (d := 4) (w := W) X0 false
          (by simp only [X0, PKTFormula.depth]; omega)
          (by
            simp only [X0, PKTFormula.size, W, qpTC0Width]
            have h1 : 5 * 5 ≤ (n + 4) * (n + 4) := Nat.mul_le_mul (by omega) (by omega)
            exact Nat.mul_le_mul_left 128 h1)
      -- From `[¬X0, T0]` derive `X0 ⇒ T0`, from `[X0, ¬T0]` derive `T0 ⇒ X0`.
      have hc1 := pkt_unpack_clause2 (cnf := cnf) (avail := []) (d := 4) (w := W)
        (qparity_eqClause_mem hn false true (by simp [eqGateClauses])) (by omega) (by omega)
      have hc2 := pkt_unpack_clause2 (cnf := cnf) (avail := []) (d := 4) (w := W)
        (qparity_eqClause_mem hn true false (by simp [eqGateClauses])) (by omega) (by omega)
      have hX0_T0 : PKTDerives cnf [] 4 W ⟨[X0], [T0]⟩ 16 :=
        PKTDerives.negR_inv X0 hc1
          (by simp only [X0, T0, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [X0, T0, PKTSequent.size, PKTFormula.size.sumSize,
            PKTFormula.size]; omega)
      have hT0_X0 : PKTDerives cnf [] 4 W ⟨[T0], [X0]⟩ 17 := by
        have hsw : PKTDerives cnf [] 4 W ⟨[], [.neg T0, X0]⟩ 11 :=
          PKTDerives.struct hc2 (fun _ h => h)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
            (by simp only [X0, T0, PKTSequent.depth, PKTFormula.depth.maxDepth,
              PKTFormula.depth]; omega)
            (by simp only [X0, T0, PKTSequent.size, PKTFormula.size.sumSize,
              PKTFormula.size]; omega)
        exact PKTDerives.negR_inv T0 hsw
          (by simp only [X0, T0, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [X0, T0, PKTSequent.size, PKTFormula.size.sumSize,
            PKTFormula.size]; omega)
      have hT0_P0 : PKTDerives cnf [] 4 W ⟨[T0], [P0]⟩ 10020 :=
        PKTDerives.chain1 hT0_X0 hsgT
          (by simp only [X0, T0, PKTFormula.depth]; omega)
          (by simp only [X0, T0, PKTFormula.size]; omega)
      have hP0_X0 : PKTDerives cnf [] 4 W ⟨[P0], [X0]⟩ 10020 := by
        have h1 : PKTDerives cnf [] 4 W ⟨[P0, .neg X0], []⟩ 10006 :=
          PKTDerives.negR_inv P0 hsgF
            (by simp only [X0, PKTSequent.depth, PKTFormula.depth.maxDepth,
              PKTFormula.depth]; omega)
            (by simp only [X0, PKTSequent.size, PKTFormula.size.sumSize,
              PKTFormula.size]; omega)
        have h1' : PKTDerives cnf [] 4 W ⟨[.neg X0, P0], []⟩ 10007 :=
          h1.swapL
            (by simp only [X0, PKTSequent.depth, PKTFormula.depth.maxDepth,
              PKTFormula.depth]; omega)
            (by simp only [X0, PKTSequent.size, PKTFormula.size.sumSize,
              PKTFormula.size]; omega)
        exact (PKTDerives.negL_inv X0 h1'
          (by simp only [X0, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [X0, PKTSequent.size, PKTFormula.size.sumSize,
            PKTFormula.size]; omega)).steps_le (by omega)
      have hP0_T0 : PKTDerives cnf [] 4 W ⟨[P0], [T0]⟩ 10040 :=
        (PKTDerives.chain1 hP0_X0 hX0_T0
          (by simp only [X0, T0, PKTFormula.depth]; omega)
          (by simp only [X0, T0, PKTFormula.size]; omega)).steps_le (by omega)
      exact (PKTDerivesL.cons hT0_P0 (PKTDerivesL.cons hP0_T0 PKTDerivesL.nil)).steps_le
        (by omega)
  | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      let A : PKTFormula (pcnfVarBound (qparityPCNF n)) := .var (qpFinT n k (by omega))
      let X : PKTFormula (pcnfVarBound (qparityPCNF n)) := .var (qpFinX n (k + 1) hk)
      let B : PKTFormula (pcnfVarBound (qparityPCNF n)) := .var (qpFinT n (k + 1) hk)
      let fs := qpXLits n k (by omega)
      let P := parityPKT fs
      let Q := parityPKT (qpXLits n (k + 1) hk)
      have hQ_eq : Q = parityPKT (X :: fs) := rfl
      obtain ⟨hdP, hsP⟩ : P.depth ≤ 3 ∧ P.size ≤ 16 * ((n + 4) * (n + 4)) :=
        qpTC0_parity_bounds (n := n) (m := k) (by omega)
      obtain ⟨hdQ, hsQ⟩ : Q.depth ≤ 3 ∧ Q.size ≤ 16 * ((n + 4) * (n + 4)) :=
        qpTC0_parity_bounds (n := n) (m := k + 1) hk
      obtain ⟨hfs_len, hfs_d, hfs_sz, _⟩ :
          fs.length = k + 1 ∧ PKTFormula.depth.maxDepth fs = 0 ∧
          PKTFormula.size.sumSize fs = k + 1 ∧
          ∀ v : Fin (pcnfVarBound (qparityPCNF n)),
            pktOccursIn.anyOccurs v fs = true → v.val < n :=
        qpXLits_bounds n k (by omega)
      let avail : List (PKTSequent (pcnfVarBound (qparityPCNF n))) :=
        [⟨[A], [P]⟩, ⟨[P], [A]⟩]
      have hA_P : PKTDerives cnf avail 4 W ⟨[A], [P]⟩ 0 :=
        PKTDerives.avail_mem List.mem_cons_self
      have hP_A : PKTDerives cnf avail 4 W ⟨[P], [A]⟩ 0 :=
        PKTDerives.avail_mem (List.mem_cons_of_mem _ List.mem_cons_self)
      -- Width & depth check for `pkt_xor_cons` on `X :: fs`.
      have hcons_d : PKTFormula.depth.maxDepth (X :: fs) + 3 ≤ 4 := by
        simp only [PKTFormula.depth.maxDepth, X, PKTFormula.depth, hfs_d]; omega
      have hcons_w : 24 * (fs.length + 3) * (PKTFormula.size.sumSize (X :: fs) + 4) ≤ W := by
        simp only [PKTFormula.size.sumSize, X, PKTFormula.size, hfs_len, hfs_sz, W, qpTC0Width]
        have h1 : k + 1 + 3 ≤ n + 4 := by omega
        have h2 : 1 + (k + 1) + 4 ≤ 2 * (n + 4) := by omega
        have hp := Nat.mul_le_mul h1 h2
        have hmul := Nat.mul_le_mul_left 24 hp
        have heq1 : 24 * ((n + 4) * (2 * (n + 4))) = 48 * ((n + 4) * (n + 4)) := by
          calc 24 * ((n + 4) * (2 * (n + 4)))
              = 24 * (2 * ((n + 4) * (n + 4))) := by rw [Nat.mul_left_comm (n + 4) 2 (n + 4)]
            _ = 48 * ((n + 4) * (n + 4)) := by rw [← Nat.mul_assoc]
        rw [← Nat.mul_assoc, heq1] at hmul
        exact Nat.le_trans hmul (Nat.mul_le_mul_right _ (by decide : 48 ≤ 128))
      let M := 120 * (fs.length + 3) ^ 4
      have hM_le : M ≤ 120 * (n + 4) ^ 4 :=
        Nat.mul_le_mul_left 120 (Nat.pow_le_pow_left (by omega) 4)
      -- The 4 `pkt_xor_cons` rules on `X :: fs`.
      have hxc_TT : PKTDerives cnf avail 4 W ⟨[X, P], [.neg Q]⟩ M :=
        pkt_xor_cons X fs true true hcons_d hcons_w
      have hxc_TF : PKTDerives cnf avail 4 W ⟨[X, .neg P], [Q]⟩ M :=
        pkt_xor_cons X fs true false hcons_d hcons_w
      have hxc_FT : PKTDerives cnf avail 4 W ⟨[.neg X, P], [Q]⟩ M :=
        pkt_xor_cons X fs false true hcons_d hcons_w
      have hxc_FF : PKTDerives cnf avail 4 W ⟨[.neg X, .neg P], [.neg Q]⟩ M :=
        pkt_xor_cons X fs false false hcons_d hcons_w
      -- Unpack the 4 `xorGateClauses` for `(A, X, B)`.
      have hx00 := pkt_unpack_clause3 (cnf := cnf) (avail := avail) (d := 4) (w := W)
        (qparity_xorClause_mem hk true true false (by simp [xorGateClauses])) (by omega) (by omega)
      have hx01 := pkt_unpack_clause3 (cnf := cnf) (avail := avail) (d := 4) (w := W)
        (qparity_xorClause_mem hk true false true (by simp [xorGateClauses])) (by omega) (by omega)
      have hx10 := pkt_unpack_clause3 (cnf := cnf) (avail := avail) (d := 4) (w := W)
        (qparity_xorClause_mem hk false true true (by simp [xorGateClauses])) (by omega) (by omega)
      have hx11 := pkt_unpack_clause3 (cnf := cnf) (avail := avail) (d := 4) (w := W)
        (qparity_xorClause_mem hk false false false (by simp [xorGateClauses])) (by omega) (by omega)
      -- Convert the 4 clauses to clean implication sequents:
      -- c00: `B ⇒ A, X`
      have hB_AX : PKTDerives cnf avail 4 W ⟨[B], [A, X]⟩ 20 := by
        have hsw : PKTDerives cnf avail 4 W ⟨[], [.neg B, A, X]⟩ 13 :=
          PKTDerives.struct hx00 (fun _ h => h)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx1
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp hx1 with rfl | hx2
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                · rw [List.mem_singleton.mp hx2]; exact List.mem_cons_self)
            (by simp only [A, X, B, PKTSequent.depth, PKTFormula.depth.maxDepth,
              PKTFormula.depth]; omega)
            (by simp only [A, X, B, PKTSequent.size, PKTFormula.size.sumSize,
              PKTFormula.size]; omega)
        exact (PKTDerives.negR_inv B hsw
          (by simp only [A, X, B, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [A, X, B, PKTSequent.size, PKTFormula.size.sumSize,
            PKTFormula.size]; omega)).steps_le (by omega)
      -- c01: `X ⇒ A, B`
      have hX_AB : PKTDerives cnf avail 4 W ⟨[X], [A, B]⟩ 20 := by
        have hsw : PKTDerives cnf avail 4 W ⟨[], [.neg X, A, B]⟩ 13 :=
          PKTDerives.struct hx01 (fun _ h => h)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx1
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp hx1 with rfl | hx2
                · exact List.mem_cons_self
                · rw [List.mem_singleton.mp hx2]
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            (by simp only [A, X, B, PKTSequent.depth, PKTFormula.depth.maxDepth,
              PKTFormula.depth]; omega)
            (by simp only [A, X, B, PKTSequent.size, PKTFormula.size.sumSize,
              PKTFormula.size]; omega)
        exact (PKTDerives.negR_inv X hsw
          (by simp only [A, X, B, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [A, X, B, PKTSequent.size, PKTFormula.size.sumSize,
            PKTFormula.size]; omega)).steps_le (by omega)
      -- c10: `A ⇒ X, B`
      have hA_XB : PKTDerives cnf avail 4 W ⟨[A], [X, B]⟩ 20 :=
        (PKTDerives.negR_inv A hx10
          (by simp only [A, X, B, litToPKT, Bool.false_eq_true, ↓reduceIte, PKTSequent.depth,
            PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
          (by simp only [A, X, B, litToPKT, Bool.false_eq_true, ↓reduceIte, PKTSequent.size,
            PKTFormula.size.sumSize, PKTFormula.size]; omega)).steps_le (by omega)
      -- c11: `A, X, B ⇒`
      have hAXB_bot : PKTDerives cnf avail 4 W ⟨[A, X, B], []⟩ 35 := by
        have h1 := PKTDerives.negR_inv A hx11
          (by simp only [A, X, B, litToPKT, Bool.false_eq_true, ↓reduceIte, PKTSequent.depth,
            PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
          (by simp only [A, X, B, litToPKT, Bool.false_eq_true, ↓reduceIte, PKTSequent.size,
            PKTFormula.size.sumSize, PKTFormula.size]; omega)
        have h2 := PKTDerives.negR_inv X h1
          (by simp only [A, X, B, litToPKT, Bool.false_eq_true, ↓reduceIte, PKTSequent.depth,
            PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
          (by simp only [A, X, B, litToPKT, Bool.false_eq_true, ↓reduceIte, PKTSequent.size,
            PKTFormula.size.sumSize, PKTFormula.size]; omega)
        have h3 := PKTDerives.negR_inv B h2
          (by simp only [A, X, B, litToPKT, Bool.false_eq_true, ↓reduceIte, PKTSequent.depth,
            PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
          (by simp only [A, X, B, litToPKT, Bool.false_eq_true, ↓reduceIte, PKTSequent.size,
            PKTFormula.size.sumSize, PKTFormula.size]; omega)
        exact (PKTDerives.struct h3
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx1
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp hx1 with rfl | hx2
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rw [List.mem_singleton.mp hx2]; exact List.mem_cons_self)
          (fun _ h => h)
          (by simp only [A, X, B, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [A, X, B, PKTSequent.size, PKTFormula.size.sumSize,
            PKTFormula.size]; omega)).steps_le (by omega)
      -- 1) Derive `B ⇒ Q`:
      --   From `hxc_FT` (`¬X, P ⇒ Q`) derive `P ⇒ X, Q`, cut with `A ⇒ P` -> `A ⇒ X, Q`.
      have hA_XQ : PKTDerives cnf avail 4 W ⟨[A], [X, Q]⟩ (M + 10) := by
        have hP_XQ := PKTDerives.negL_inv X hxc_FT
          (by simp only [X, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [X, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
        exact (PKTDerives.cutGen P hA_P hP_XQ
          (fun x hx => hx) (fun _ h => by cases h)
          (fun _ h => by cases h) (fun x hx => hx)
          (by omega)
          (by simp only [A, X, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [A, X, PKTSequent.size, PKTFormula.size.sumSize,
            PKTFormula.size]; omega)).steps_le (by omega)
      --   From `hxc_TF` (`X, ¬P ⇒ Q`) derive `X ⇒ P, Q`, cut with `P ⇒ A` -> `X ⇒ A, Q`.
      have hX_AQ : PKTDerives cnf avail 4 W ⟨[X], [A, Q]⟩ (M + 12) := by
        have hsw := hxc_TF.swapL
          (by simp only [X, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [X, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
        have hX_PQ := PKTDerives.negL_inv P hsw
          (by simp only [X, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [X, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
        exact (PKTDerives.cutGen P hX_PQ hP_A
          (fun x hx => hx) (fun x hx => List.mem_cons_of_mem _ hx)
          (fun _ h => by cases h) (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (by omega)
          (by simp only [A, X, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [A, X, PKTSequent.size, PKTFormula.size.sumSize,
            PKTFormula.size]; omega)).steps_le (by omega)
      --   Cut `A ⇒ X, Q` with `A, X, B ⇒` on `X` -> `A, B ⇒ Q`.
      have hAB_Q : PKTDerives cnf avail 4 W ⟨[A, B], [Q]⟩ (M + 50) := by
        have hXAB : PKTDerives cnf avail 4 W ⟨[X, A, B], []⟩ 36 :=
          hAXB_bot.swapL
            (by simp only [A, X, B, PKTSequent.depth, PKTFormula.depth.maxDepth,
              PKTFormula.depth]; omega)
            (by simp only [A, X, B, PKTSequent.size, PKTFormula.size.sumSize,
              PKTFormula.size]; omega)
        exact (PKTDerives.cutGen X hA_XQ hXAB
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (fun x hx => hx)
          (fun x hx => hx) (fun _ h => by cases h)
          (by simp only [X, PKTFormula.depth]; omega)
          (by simp only [A, B, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [A, X, B, PKTSequent.size, PKTFormula.size.sumSize,
            PKTFormula.size]; omega)).steps_le (by omega)
      --   Cut `B ⇒ A, X` with `A, B ⇒ Q` on `A` -> `B ⇒ X, Q`, then cut with `X ⇒ A, Q` -> `B ⇒ A, Q`,
      --   then cut with `A, B ⇒ Q` -> `B ⇒ Q`!
      have hB_Q : PKTDerives cnf avail 4 W ⟨[B], [Q]⟩ (3 * M + 150) := by
        have hB_XQ : PKTDerives cnf avail 4 W ⟨[B], [X, Q]⟩ (M + 75) :=
          (PKTDerives.cutGen A hB_AX hAB_Q
            (fun x hx => hx) (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
            (fun x hx => hx) (fun x hx => List.mem_cons_of_mem _ hx)
            (by simp only [A, PKTFormula.depth]; omega)
            (by simp only [X, B, PKTSequent.depth, PKTFormula.depth.maxDepth,
              PKTFormula.depth]; omega)
            (by simp only [A, X, B, PKTSequent.size, PKTFormula.size.sumSize,
              PKTFormula.size]; omega)).steps_le (by omega)
        have hB_AQ : PKTDerives cnf avail 4 W ⟨[B], [A, Q]⟩ (2 * M + 95) :=
          (PKTDerives.cutGen X hB_XQ hX_AQ
            (fun x hx => hx) (fun x hx => List.mem_cons_of_mem _ hx)
            (fun _ h => by cases h) (fun x hx => hx)
            (by simp only [X, PKTFormula.depth]; omega)
            (by simp only [A, B, PKTSequent.depth, PKTFormula.depth.maxDepth,
              PKTFormula.depth]; omega)
            (by simp only [A, X, B, PKTSequent.size, PKTFormula.size.sumSize,
              PKTFormula.size]; omega)).steps_le (by omega)
        exact (PKTDerives.cutGen A hB_AQ hAB_Q
          (fun x hx => hx) (fun x hx => hx)
          (fun x hx => hx) (fun x hx => hx)
          (by simp only [A, PKTFormula.depth]; omega)
          (by simp only [B, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [A, B, PKTSequent.size, PKTFormula.size.sumSize,
            PKTFormula.size]; omega)).steps_le (by omega)
      -- 2) Derive `Q ⇒ B`:
      --   From `hxc_TT` (`X, P ⇒ ¬Q`) derive `Q, X, P ⇒`, cut with `A ⇒ P` -> `Q, A, X ⇒`.
      have hQAX_bot : PKTDerives cnf avail 4 W ⟨[Q, A, X], []⟩ (M + 15) := by
        have h1 := PKTDerives.negR_inv Q hxc_TT
          (by simp only [X, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [X, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
        have h2 : PKTDerives cnf avail 4 W ⟨[P, Q, X], []⟩ (M + 7) :=
          PKTDerives.struct h1
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx1
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp hx1 with rfl | hx2
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                · rw [List.mem_singleton.mp hx2]; exact List.mem_cons_self)
            (fun _ h => h)
            (by simp only [X, PKTSequent.depth, PKTFormula.depth.maxDepth,
              PKTFormula.depth]; omega)
            (by simp only [X, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
        exact (PKTDerives.cutGen P hA_P h2
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          (fun _ h => by cases h)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx1
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx1]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (fun _ h => by cases h)
          (by omega)
          (by simp only [A, X, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [A, X, PKTSequent.size, PKTFormula.size.sumSize,
            PKTFormula.size]; omega)).steps_le (by omega)
      --   From `hxc_FF` (`¬X, ¬P ⇒ ¬Q`) derive `Q ⇒ X, P`, cut with `P ⇒ A` -> `Q ⇒ A, X`.
      have hQ_AX : PKTDerives cnf avail 4 W ⟨[Q], [A, X]⟩ (M + 25) := by
        have h1 := PKTDerives.negR_inv Q hxc_FF
          (by simp only [X, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [X, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
        have h1' := h1.swapL
          (by simp only [X, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [X, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
        have h2 := PKTDerives.negL_inv X h1'
          (by simp only [X, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [X, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
        have h2' := h2.swapL
          (by simp only [X, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [X, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
        have h3 := PKTDerives.negL_inv P h2'
          (by simp only [X, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [X, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
        exact (PKTDerives.cutGen P h3 hP_A
          (fun x hx => hx) (fun x hx => List.mem_cons_of_mem _ hx)
          (fun _ h => by cases h) (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (by omega)
          (by simp only [A, X, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [A, X, PKTSequent.size, PKTFormula.size.sumSize,
            PKTFormula.size]; omega)).steps_le (by omega)
      --   Cut `A ⇒ X, B` with `Q, A, X ⇒` -> `Q, A ⇒ B`; cut `Q ⇒ A, X` with `Q, A ⇒ B` -> `Q ⇒ X, B`;
      --   cut `Q ⇒ X, B` with `X ⇒ A, B` -> `Q ⇒ A, B`; cut with `Q, A ⇒ B` -> `Q ⇒ B`!
      have hQ_B : PKTDerives cnf avail 4 W ⟨[Q], [B]⟩ (3 * M + 150) := by
        have hXQA : PKTDerives cnf avail 4 W ⟨[X, Q, A], []⟩ (M + 16) :=
          PKTDerives.struct hQAX_bot
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx1
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp hx1 with rfl | hx2
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                · rw [List.mem_singleton.mp hx2]; exact List.mem_cons_self)
            (fun _ h => h)
            (by simp only [A, X, PKTSequent.depth, PKTFormula.depth.maxDepth,
              PKTFormula.depth]; omega)
            (by simp only [A, X, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
        have hAQ_B : PKTDerives cnf avail 4 W ⟨[A, Q], [B]⟩ (M + 40) :=
          (PKTDerives.cutGen X hA_XB hXQA
            (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
            (fun x hx => hx)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx1
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rw [List.mem_singleton.mp hx1]; exact List.mem_cons_self)
            (fun _ h => by cases h)
            (by simp only [X, PKTFormula.depth]; omega)
            (by simp only [A, B, PKTSequent.depth, PKTFormula.depth.maxDepth,
              PKTFormula.depth]; omega)
            (by simp only [A, X, B, PKTSequent.size, PKTFormula.size.sumSize,
              PKTFormula.size]; omega)).steps_le (by omega)
        have hQ_XB : PKTDerives cnf avail 4 W ⟨[Q], [X, B]⟩ (2 * M + 70) :=
          (PKTDerives.cutGen A hQ_AX hAQ_B
            (fun x hx => hx) (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
            (fun x hx => hx) (fun x hx => List.mem_cons_of_mem _ hx)
            (by simp only [A, PKTFormula.depth]; omega)
            (by simp only [X, B, PKTSequent.depth, PKTFormula.depth.maxDepth,
              PKTFormula.depth]; omega)
            (by simp only [A, X, B, PKTSequent.size, PKTFormula.size.sumSize,
              PKTFormula.size]; omega)).steps_le (by omega)
        have hQ_AB : PKTDerives cnf avail 4 W ⟨[Q], [A, B]⟩ (2 * M + 95) :=
          (PKTDerives.cutGen X hQ_XB hX_AB
            (fun x hx => hx) (fun x hx => List.mem_cons_of_mem _ hx)
            (fun _ h => by cases h) (fun x hx => hx)
            (by simp only [X, PKTFormula.depth]; omega)
            (by simp only [A, B, PKTSequent.depth, PKTFormula.depth.maxDepth,
              PKTFormula.depth]; omega)
            (by simp only [A, X, B, PKTSequent.size, PKTFormula.size.sumSize,
              PKTFormula.size]; omega)).steps_le (by omega)
        exact (PKTDerives.cutGen A hQ_AB hAQ_B
          (fun x hx => hx) (fun x hx => hx)
          (fun x hx => hx) (fun x hx => hx)
          (by simp only [A, PKTFormula.depth]; omega)
          (by simp only [B, PKTSequent.depth, PKTFormula.depth.maxDepth,
            PKTFormula.depth]; omega)
          (by simp only [A, B, PKTSequent.size, PKTFormula.size.sumSize,
            PKTFormula.size]; omega)).steps_le (by omega)
      have hlayer : PKTDerivesL cnf avail 4 W [⟨[B], [Q]⟩, ⟨[Q], [B]⟩] (6 * M + 300) :=
        (PKTDerivesL.cons hB_Q (PKTDerivesL.cons hQ_B PKTDerivesL.nil)).steps_le (by omega)
      have hcomb := PKTDerivesL.chain ih' (by simpa only [List.append_nil] using hlayer)
      have hmul_step : (k + 1 + 1) * (800 * (n + 4) ^ 4 + 22000) =
          (k + 1) * (800 * (n + 4) ^ 4 + 22000) + (800 * (n + 4) ^ 4 + 22000) :=
        Nat.succ_mul _ _
      exact hcomb.steps_le (by omega)

private theorem pktSubstVar_of_not_occurs {n : Nat} (u : Fin n) (b : Bool) :
    ∀ φ : PKTFormula n, pktOccursIn u φ = false → pktSubstVar u b φ = φ
  | .const _, _ => rfl
  | .var v, h => by
      simp only [pktOccursIn, decide_eq_false_iff_not] at h
      have hne : v ≠ u := fun heq => h heq.symm
      simp only [pktSubstVar, hne, ↓reduceIte]
  | .neg φ, h => congrArg PKTFormula.neg (pktSubstVar_of_not_occurs u b φ h)
  | .andList fs, h => by
      simp only [pktSubstVar, pktSubstVar_mapSubst_eq_map]
      exact congrArg PKTFormula.andList (mapSubst_eq u b fs h)
  | .orList fs, h => by
      simp only [pktSubstVar, pktSubstVar_mapSubst_eq_map]
      exact congrArg PKTFormula.orList (mapSubst_eq u b fs h)
  | .th k fs, h => by
      simp only [pktSubstVar, pktSubstVar_mapSubst_eq_map]
      exact congrArg (PKTFormula.th k) (mapSubst_eq u b fs h)
where
  mapSubst_eq {n : Nat} (u : Fin n) (b : Bool) :
      ∀ fs : List (PKTFormula n), pktOccursIn.anyOccurs u fs = false →
        fs.map (pktSubstVar u b) = fs
    | [], _ => rfl
    | f :: fs, h => by
        simp only [pktOccursIn.anyOccurs, Bool.or_eq_false_iff] at h
        simp only [List.map_cons, pktSubstVar_of_not_occurs u b f h.1, mapSubst_eq u b fs h.2]

/-- **Polynomial Constant-Depth `TC⁰-Frege + ∀-red` Refutation of `QParity_n`
(`[propext, Quot.sound]`):**
For every `1 ≤ n`, `qparityPCNF n` has an explicit depth-`4` `QTC0FregeProof 4 (qparityPCNF n)`
of symbol size at most `10 ^ 8 * (n + 4) ^ 7`, built from the `parityPKT` inductive XOR chain and
two `∀-red` steps on `z`. -/
theorem qtc0Frege_qparity_poly_refutation {n : Nat} (hn : 1 ≤ n) :
    ∃ π : QTC0FregeProof 4 (qparityPCNF n), π.symbolSize ≤ 10 ^ 8 * (n + 4) ^ 7 := by
  let Φ := qparityPCNF n
  let cnf := pcnfToCNF Φ
  let W := qpTC0Width n
  have hlast_lt : n - 1 < n := by omega
  let Tlast : PKTFormula (pcnfVarBound Φ) := .var (qpFinT n (n - 1) hlast_lt)
  let Z : PKTFormula (pcnfVarBound Φ) := .var (qpFinZ n)
  let P : PKTFormula (pcnfVarBound Φ) := parityPKT (qpXLits n (n - 1) hlast_lt)
  obtain ⟨hdP, hsP⟩ : P.depth ≤ 3 ∧ P.size ≤ 16 * ((n + 4) * (n + 4)) :=
    qpTC0_parity_bounds hlast_lt
  have hW_ge : 16 ≤ (n + 4) * (n + 4) := show 4 * 4 ≤ (n + 4) * (n + 4) from
    Nat.mul_le_mul (by omega) (by omega)
  have hW_def : W = 128 * ((n + 4) * (n + 4)) := rfl
  -- Derive S₁ = `⟨[], [P, Z]⟩` and S₂ = `⟨[P, Z], []⟩` propositionally in `PKTDerivesL`.
  let S₁ : PKTSequent (pcnfVarBound Φ) := ⟨[], [P, Z]⟩
  let S₂ : PKTSequent (pcnfVarBound Φ) := ⟨[P, Z], []⟩
  have hbase := qparity_pkt_chain hn (n - 1) hlast_lt
  let avail : List (PKTSequent (pcnfVarBound Φ)) := [⟨[Tlast], [P]⟩, ⟨[P], [Tlast]⟩]
  have hT_P : PKTDerives cnf avail 4 W ⟨[Tlast], [P]⟩ 0 :=
    PKTDerives.avail_mem List.mem_cons_self
  have hP_T : PKTDerives cnf avail 4 W ⟨[P], [Tlast]⟩ 0 :=
    PKTDerives.avail_mem (List.mem_cons_of_mem _ List.mem_cons_self)
  have hneq1 := pkt_unpack_clause2 (cnf := cnf) (avail := avail) (d := 4) (w := W)
    (qparity_neqClause_mem hn true true (by simp [neqGateClauses])) (by omega) (by omega)
  have hneq2 := pkt_unpack_clause2 (cnf := cnf) (avail := avail) (d := 4) (w := W)
    (qparity_neqClause_mem hn false false (by simp [neqGateClauses])) (by omega) (by omega)
  -- `⇒ Z, Tlast` cut with `Tlast ⇒ P` -> `⇒ P, Z`.
  have hS₁ : PKTDerives cnf avail 4 W S₁ 20 := by
    have hsw : PKTDerives cnf avail 4 W ⟨[], [Tlast, Z]⟩ 11 :=
      PKTDerives.struct hneq1 (fun _ h => h)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
        (by simp only [Tlast, Z, PKTSequent.depth, PKTFormula.depth.maxDepth,
          PKTFormula.depth]; omega)
        (by simp only [Tlast, Z, PKTSequent.size, PKTFormula.size.sumSize,
          PKTFormula.size]; omega)
    exact (PKTDerives.cutGen Tlast hsw hT_P
      (fun _ h => by cases h)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ h => by cases h)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (by simp only [Tlast, PKTFormula.depth]; omega)
      (by simp only [S₁, Z, PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
      (by simp only [S₁, Tlast, Z, PKTSequent.size, PKTFormula.size.sumSize,
        PKTFormula.size]; omega)).steps_le (by omega)
  -- `⇒ ¬Z, ¬Tlast` -> `Tlast, Z ⇒` cut with `P ⇒ Tlast` -> `P, Z ⇒`.
  have hS₂ : PKTDerives cnf avail 4 W S₂ 30 := by
    have h1 := PKTDerives.negR_inv Z hneq2
      (by simp only [Tlast, Z, litToPKT, Bool.false_eq_true, ↓reduceIte, PKTSequent.depth,
        PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
      (by simp only [Tlast, Z, litToPKT, Bool.false_eq_true, ↓reduceIte, PKTSequent.size,
        PKTFormula.size.sumSize, PKTFormula.size]; omega)
    have h2 := PKTDerives.negR_inv Tlast h1
      (by simp only [Tlast, Z, litToPKT, Bool.false_eq_true, ↓reduceIte, PKTSequent.depth,
        PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
      (by simp only [Tlast, Z, litToPKT, Bool.false_eq_true, ↓reduceIte, PKTSequent.size,
        PKTFormula.size.sumSize, PKTFormula.size]; omega)
    exact (PKTDerives.cutGen Tlast hP_T h2
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (fun _ h => by cases h)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ h => by cases h)
      (by simp only [Tlast, PKTFormula.depth]; omega)
      (by simp only [S₂, Z, PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
      (by simp only [S₂, Tlast, Z, PKTSequent.size, PKTFormula.size.sumSize,
        PKTFormula.size]; omega)).steps_le (by omega)
  have hboth := PKTDerivesL.chain hbase
    (by simpa only [List.append_nil] using PKTDerivesL.cons hS₁ (PKTDerivesL.cons hS₂ PKTDerivesL.nil))
  obtain ⟨ext, hv_ext, hlen_ext, hds_ext, hmem_ext⟩ := hboth [] rfl (fun _ h => by cases h)
  simp only [List.nil_append] at hv_ext hmem_ext
  have hS₁_mem : S₁ ∈ ext.map PKTStep.sequent := hmem_ext S₁ List.mem_cons_self
  have hS₂_mem : S₂ ∈ ext.map PKTStep.sequent :=
    hmem_ext S₂ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨i₁, hi₁⟩ := List.getElem?_of_mem hS₁_mem
  obtain ⟨i₂, hi₂⟩ := List.getElem?_of_mem hS₂_mem
  let qExt : List (QPKTStep Φ) := ext.map QPKTStep.prop
  have hqExt_val : qpktStepsValid Φ [] qExt = true := lift_pktStepsValid ext [] hv_ext
  have hqExt_run : qpktRun [] qExt = ext.map PKTStep.sequent := by
    rw [lift_pktRun, pktRun_nil_eq_map]
  have hP_vars : ∀ v : Fin (pcnfVarBound Φ), pktOccursIn v P = true → v.val < n := fun v hv =>
    (qpXLits_bounds n (n - 1) hlast_lt).2.2.2 v (pktOccursIn_parityPKT v _ hv)
  have hP_subst : ∀ b : Bool, pktSubstVar (qpFinZ n) b P = P := fun b =>
    pktSubstVar_of_not_occurs (qpFinZ n) b P (by
      cases ho : pktOccursIn (qpFinZ n) P with
      | false => rfl
      | true => exfalso; have hlt := hP_vars (qpFinZ n) ho; dsimp only [qpFinZ] at hlt; omega)
  have hZ_quant : quantOf Φ.qprefix n = some .univ := by
    have hnin : n ∉ prefixVars (embedExistentialPrefix n) := by
      rw [prefixVars_embedExistentialPrefix]; intro hm; exact Nat.lt_irrefl n (List.mem_range.mp hm)
    change quantOf (qparityPrefix n) n = some .univ
    dsimp only [qparityPrefix]
    rw [quantOf_append_right hnin]
    simp only [quantOf, ↓reduceIte]
  have hZ_lev : levelOf Φ.qprefix n = n := by
    have hnin : n ∉ prefixVars (embedExistentialPrefix n) := by
      rw [prefixVars_embedExistentialPrefix]; intro hm; exact Nat.lt_irrefl n (List.mem_range.mp hm)
    change levelOf (qparityPrefix n) n = n
    dsimp only [qparityPrefix]
    rw [levelOf_append_right hnin]
    simp only [embedExistentialPrefix, List.length_map, List.length_range, levelOf, ↓reduceIte,
      Nat.add_zero]
  have hX_lev : ∀ v < n, levelOf Φ.qprefix v < n := by
    intro v hv
    have hin : v ∈ prefixVars (embedExistentialPrefix n) := by
      rw [prefixVars_embedExistentialPrefix]; exact List.mem_range.mpr hv
    change levelOf (qparityPrefix n) v < n
    dsimp only [qparityPrefix]
    rw [levelOf_append_left hin]
    have hlt_emb : ∀ k (w : Nat), w < k → levelOf (embedExistentialPrefix k) w < k := by
      intro k; induction k with
      | zero => intro _ h; exact False.elim (Nat.not_lt_zero _ h)
      | succ j ihj =>
          intro w hw
          have hexp : embedExistentialPrefix (j + 1) =
              embedExistentialPrefix j ++ [(.exist, j)] := by
            simp only [embedExistentialPrefix, List.range_succ, List.map_append, List.map_singleton]
          rw [hexp]
          by_cases hwj : w < j
          · have hm : w ∈ prefixVars (embedExistentialPrefix j) := by
              rw [prefixVars_embedExistentialPrefix]; exact List.mem_range.mpr hwj
            rw [levelOf_append_left hm]; have := ihj w hwj; omega
          · have hweq : w = j := by omega
            subst hweq
            have hnin' : w ∉ prefixVars (embedExistentialPrefix w) := by
              rw [prefixVars_embedExistentialPrefix]; intro hm
              exact Nat.lt_irrefl w (List.mem_range.mp hm)
            rw [levelOf_append_right hnin']
            simp only [embedExistentialPrefix, List.length_map, List.length_range, levelOf,
              ↓reduceIte, Nat.add_zero]; omega
    exact hlt_emb n v hv
  have hS1_lev : ∀ v : Fin (pcnfVarBound Φ), pktSeqOccursIn v S₁ = true →
      levelOf Φ.qprefix v.val ≤ levelOf Φ.qprefix n := by
    intro v hv
    simp only [S₁, pktSeqOccursIn, List.any_nil, Bool.false_or, List.any_cons, Bool.or_false,
      Bool.or_eq_true, Z, pktOccursIn, decide_eq_true_eq] at hv
    rcases hv with hP | rfl
    · have := hX_lev v.val (hP_vars v hP); omega
    · exact Nat.le_refl _
  have hS2_lev : ∀ v : Fin (pcnfVarBound Φ), pktSeqOccursIn v S₂ = true →
      levelOf Φ.qprefix v.val ≤ levelOf Φ.qprefix n := by
    intro v hv
    simp only [S₂, pktSeqOccursIn, List.any_nil, Bool.or_false, List.any_cons,
      Bool.or_eq_true, Z, pktOccursIn, decide_eq_true_eq] at hv
    rcases hv with hP | rfl
    · have := hX_lev v.val (hP_vars v hP); omega
    · exact Nat.le_refl _
  -- Append 11 explicit `QPKTStep` steps performing `∀-red(z:=0)`, `∀-red(z:=1)`, and final `cut`.
  let M := qExt.length
  have hM_eq : M = (ext.map PKTStep.sequent).length := by simp only [M, qExt, List.length_map]
  have hi1_lt : i₁ < (ext.map PKTStep.sequent).length := (List.getElem?_eq_some_iff.mp hi₁).1
  have hi2_lt : i₂ < (ext.map PKTStep.sequent).length := (List.getElem?_eq_some_iff.mp hi₂).1
  let tailSteps : List (QPKTStep Φ) :=
    [ .univRed (qpFinZ n) false i₁ ⟨[], [P, .const false]⟩,        -- M + 0
      .prop .constFalseL,                                          -- M + 1
      .prop (.struct (M + 1) [.const false] [P]),                  -- M + 2
      .prop (.struct M [] [.const false, P]),                      -- M + 3
      .prop (.cut (M + 3) (M + 2) (.const false) [] [P]),          -- M + 4: ⇒ P
      .univRed (qpFinZ n) true i₂ ⟨[P, .const true], []⟩,          -- M + 5
      .prop .constTrueR,                                           -- M + 6
      .prop (.struct (M + 6) [P] [.const true]),                   -- M + 7
      .prop (.struct (M + 5) [.const true, P] []),                 -- M + 8
      .prop (.cut (M + 7) (M + 8) (.const true) [P] []),           -- M + 9: P ⇒
      .prop (.cut (M + 4) (M + 9) P [] []) ]                       -- M + 10: ⇒
  have htail_val : qpktStepsValid Φ (ext.map PKTStep.sequent) tailSteps = true := by
    let baseTr := ext.map PKTStep.sequent
    have hoff : ∀ (tl : List (PKTSequent (pcnfVarBound Φ))) (j : Nat),
        getElem? (baseTr ++ tl) (M + j) = tl[j]? := fun tl j => by
      rw [hM_eq, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have hget1 : baseTr[i₁]? = some S₁ := hi₁
    have hget2 : ∀ tl, getElem? (baseTr ++ tl) i₂ = some S₂ := fun tl => by
      rw [List.getElem?_append_left hi2_lt]; exact hi₂
    have hsub1 : pktSeqSubstVar (qpFinZ n) false S₁ = ⟨[], [P, .const false]⟩ := by
      simp only [S₁, pktSeqSubstVar, List.map_nil, List.map_cons, hP_subst false, Z, pktSubstVar,
        ↓reduceIte]
    have hsub2 : pktSeqSubstVar (qpFinZ n) true S₂ = ⟨[P, .const true], []⟩ := by
      simp only [S₂, pktSeqSubstVar, List.map_nil, List.map_cons, hP_subst true, Z, pktSubstVar,
        ↓reduceIte]
    have huv1 : (QPKTStep.univRed (qpFinZ n) false i₁ ⟨[], [P, .const false]⟩).isValid Φ baseTr = true := by
      dsimp only [QPKTStep.isValid]
      rw [hget1]; dsimp only; rw [hsub1]
      simp only [qpFinZ, hZ_quant, beq_self_eq_true, Bool.true_and, decide_true,
        Bool.and_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      intro v _
      cases hv : pktSeqOccursIn v S₁ with
      | false => exact Or.inl rfl
      | true => exact Or.inr (decide_eq_true (hS1_lev v hv))
    have huv2 : ∀ tl, (QPKTStep.univRed (qpFinZ n) true i₂ ⟨[P, .const true], []⟩).isValid Φ
        (baseTr ++ tl) = true := fun tl => by
      dsimp only [QPKTStep.isValid]
      rw [hget2 tl]; dsimp only; rw [hsub2]
      simp only [qpFinZ, hZ_quant, beq_self_eq_true, Bool.true_and, decide_true,
        Bool.and_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      intro v _
      cases hv : pktSeqOccursIn v S₂ with
      | false => exact Or.inl rfl
      | true => exact Or.inr (decide_eq_true (hS2_lev v hv))
    dsimp only [tailSteps, qpktStepsValid, QPKTStep.sequent, PKTStep.sequent]
    simp only [List.append_assoc, List.singleton_append, Bool.and_eq_true]
    refine ⟨huv1, rfl, ?_, ?_, ?_, huv2 _, rfl, ?_, ?_, ?_, ?_, trivial⟩
    · dsimp only [QPKTStep.isValid, PKTStep.isValid]
      rw [hoff _ 1]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Bool.and_eq_true, listSubsetBool_eq_true_iff]
      exact ⟨fun x hx => hx, (fun _ h => by cases h)⟩
    · dsimp only [QPKTStep.isValid, PKTStep.isValid]
      rw [show M = M + 0 from (Nat.add_zero M).symm, hoff _ 0]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero, Bool.and_eq_true,
        listSubsetBool_eq_true_iff]
      exact ⟨(fun _ h => by cases h), fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self⟩
    · dsimp only [QPKTStep.isValid, PKTStep.isValid]
      rw [hoff _ 3, hoff _ 2]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, decide_true, Bool.and_self]
    · dsimp only [QPKTStep.isValid, PKTStep.isValid]
      rw [hoff _ 6]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Bool.and_eq_true, listSubsetBool_eq_true_iff]
      exact ⟨(fun _ h => by cases h), fun x hx => hx⟩
    · dsimp only [QPKTStep.isValid, PKTStep.isValid]
      rw [hoff _ 5]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Bool.and_eq_true, listSubsetBool_eq_true_iff]
      exact ⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self,
        (fun _ h => by cases h)⟩
    · dsimp only [QPKTStep.isValid, PKTStep.isValid]
      rw [hoff _ 7, hoff _ 8]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, decide_true, Bool.and_self]
    · dsimp only [QPKTStep.isValid, PKTStep.isValid]
      rw [hoff _ 4, hoff _ 9]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, decide_true, Bool.and_self]
  have htail_ds : ∀ s ∈ tailSteps, s.sequent.depth ≤ 4 ∧ s.sequent.size ≤ W := by
    intro s hs
    simp only [tailSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp only [QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth,
          PKTFormula.depth.maxDepth, PKTFormula.depth]; omega,
        by simp only [QPKTStep.sequent, PKTStep.sequent, PKTSequent.size,
          PKTFormula.size.sumSize, PKTFormula.size]; omega⟩
  let π : QTC0FregeProof 4 Φ :=
    { steps := qExt ++ tailSteps
      valid := by
        rw [qpktStepsValid_append, hqExt_val, Bool.true_and, hqExt_run]
        exact htail_val
      nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      last_empty := by
        simp only [tailSteps, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; rfl
      depth_le := fun s hs => by
        rcases List.mem_append.mp hs with h1 | h2
        · obtain ⟨ps, hps, rfl⟩ := List.mem_map.mp h1; exact (hds_ext ps hps).1
        · exact (htail_ds s h2).1 }
  refine ⟨π, ?_⟩
  have hsz_fold := foldl_pktSeq_size_le_mul (π.steps.map QPKTStep.sequent) W 0 (fun S hS => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hS
    rcases List.mem_append.mp hs with h1 | h2
    · obtain ⟨ps, hps, rfl⟩ := List.mem_map.mp h1; exact (hds_ext ps hps).2
    · exact (htail_ds s h2).2)
  dsimp only [QTC0FregeProof.symbolSize, π] at hsz_fold ⊢
  rw [List.length_map] at hsz_fold
  have hlen_tot : (qExt ++ tailSteps).length ≤ 25000 * (n + 4) ^ 5 := by
    have h4 : 256 ≤ (n + 4) ^ 4 := Nat.pow_le_pow_left (show 4 ≤ n + 4 by omega) 4
    have h1 : n - 1 + 1 ≤ n + 4 := by omega
    have h2 : 800 * (n + 4) ^ 4 + 22000 ≤ 22800 * (n + 4) ^ 4 := by omega
    have hm1 := Nat.mul_le_mul h1 h2
    have hpow5 : (n + 4) * (22800 * (n + 4) ^ 4) = 22800 * (n + 4) ^ 5 := by
      calc (n + 4) * (22800 * (n + 4) ^ 4)
          = 22800 * ((n + 4) ^ 4 * (n + 4)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 22800 * (n + 4) ^ 5 := by rw [← Nat.pow_succ]
    rw [hpow5] at hm1
    have h5 : 1024 ≤ (n + 4) ^ 5 := Nat.pow_le_pow_left (show 4 ≤ n + 4 by omega) 5
    simp only [List.length_append, qExt, List.length_map, tailSteps, List.length_cons,
      List.length_nil]
    omega
  have hmul := Nat.mul_le_mul_right W hlen_tot
  have hW_pow : 25000 * (n + 4) ^ 5 * W = 3200000 * (n + 4) ^ 7 := by
    dsimp only [W, qpTC0Width]
    have hsq : (n + 4) * (n + 4) = (n + 4) ^ 2 := (Nat.pow_two _).symm
    rw [hsq]
    calc 25000 * (n + 4) ^ 5 * (128 * (n + 4) ^ 2)
        = (25000 * 128) * ((n + 4) ^ 5 * (n + 4) ^ 2) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 3200000 * (n + 4) ^ 7 := by rw [← Nat.pow_add]
  have h7 : 1 ≤ (n + 4) ^ 7 := Nat.pow_pos (by omega)
  rw [hW_pow] at hmul
  rw [Nat.zero_add] at hsz_fold
  exact Nat.le_trans (Nat.add_le_add_right hsz_fold 1)
    (Nat.le_trans (Nat.add_le_add_right hmul 1) (by omega))

/-- **Theorem 2 — Unconditional Genuine Exponential Separation
`AC⁰-Frege + ∀-red ⊊_p TC⁰-Frege + ∀-red` on `QParity_n`:**
Simultaneously proves:
1. Every depth-`d` `AC⁰-Frege + ∀-red` proof embeds into `TC⁰-Frege + ∀-red` with identical size;
2. `qparityPCNF n` has an explicit depth-`4` `TC⁰-Frege + ∀-red` refutation of polynomial size
   `≤ 10 ^ 8 * (n + 4) ^ 7`;
3. For every fixed depth `d`, every `AC⁰-Frege + ∀-red` refutation of `qparityPCNF n` requires
   exponential size (`3 ^ ℓ ≤ 4 * (n + 4 * π.symbolSize + 2)` when
   `16 * ((2 * ℓ) ^ (d + 3) + 1) ^ 2 ≤ n + 1`);
4. `qparityPCNF n` carries zero propositional hardness (`qparity_propositional_restriction_poly_res`). -/
theorem qtc0Frege_exponentially_separates_from_qac0Frege :
    (∀ d Φ (π : QAC0FregeProof d Φ), ∃ π' : QTC0FregeProof d Φ, π'.symbolSize = π.symbolSize) ∧
    (∀ n, 1 ≤ n → ∃ π : QTC0FregeProof 4 (qparityPCNF n), π.symbolSize ≤ 10 ^ 8 * (n + 4) ^ 7) ∧
    (∀ d n ℓ, 1 ≤ n → 1 ≤ ℓ → 16 * ((2 * ℓ) ^ (d + 3) + 1) ^ 2 ≤ n + 1 →
      ∀ π : QAC0FregeProof d (qparityPCNF n), 3 ^ ℓ ≤ 4 * (n + 4 * π.symbolSize + 2)) ∧
    (∀ n, 1 ≤ n →
      (∀ b : Bool, ∃ a : QAssign, a n = b ∧ evalMatrix (qparityMatrix n) a = true) ∧
      (∀ x ∈ wordsOfLen n, ∃ π : DAGResProof (qparityFixedInputCNF n x), π.size ≤ 4 * n + 4) ∧
      (∃ π : ForallExpResProof (qparityPCNF n), π.size ≤ 18 * n + 4)) :=
  ⟨fun _ _ π => qAC0Frege_p_simulates_in_qTC0Frege π,
   fun _ hn => qtc0Frege_qparity_poly_refutation hn,
   fun _ _ _ hn hℓ hdeg π => qac0Frege_qparity_exp_lower_bound hn hℓ hdeg π,
   fun _ hn => qparity_propositional_restriction_poly_res hn⟩

/-- **Non-Simulation `AC⁰-Frege + ∀-red ≰_p TC⁰-Frege + ∀-red`:**
For no fixed depth `d₀` and polynomial bound `C * (S + n + 2) ^ K` can depth-`d₀`
`AC⁰-Frege + ∀-red` simulate depth-`4` `TC⁰-Frege + ∀-red` across all `qparityPCNF n`. -/
theorem qac0Frege_cannot_p_simulate_qtc0Frege (d₀ C K : Nat) :
    ¬ (∀ n, 1 ≤ n → ∀ π : QTC0FregeProof 4 (qparityPCNF n),
        ∃ π' : QAC0FregeProof d₀ (qparityPCNF n),
          π'.symbolSize ≤ C * (π.symbolSize + n + 2) ^ K) := by
  intro hsim
  have hpoly : ∀ n (hn : 1 ≤ n),
      ∃ π' : QAC0FregeProof d₀ (qparityPCNF n),
        π'.symbolSize ≤ C * (10 ^ 8 + 2) ^ K * (n + 4) ^ (7 * K) := by
    intro n hn
    obtain ⟨π, hπ⟩ := qtc0Frege_qparity_poly_refutation hn
    obtain ⟨π', hπ'⟩ := hsim n hn π
    refine ⟨π', Nat.le_trans hπ' ?_⟩
    have h7 : n + 2 ≤ (n + 4) ^ 7 := by
      have h1 : 1 ≤ (n + 4) ^ 6 := Nat.pow_pos (by omega)
      have h2 : n + 4 ≤ (n + 4) * (n + 4) ^ 6 := Nat.le_mul_of_pos_right _ h1
      rw [show (n + 4) * (n + 4) ^ 6 = (n + 4) ^ 7 by rw [Nat.mul_comm, ← Nat.pow_succ]] at h2
      omega
    have hbase : π.symbolSize + n + 2 ≤ (10 ^ 8 + 2) * (n + 4) ^ 7 := by
      rw [Nat.add_mul]; omega
    have hpow := Nat.pow_le_pow_left hbase K
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hm := Nat.mul_le_mul_left C hpow
    rwa [← Nat.mul_assoc] at hm
  let A := C * (10 ^ 8 + 2) ^ K
  let D := d₀ + 3
  have hdom : ∀ M P : Nat, ∃ ℓ : Nat, 1 ≤ ℓ ∧ M * (ℓ + 2) ^ P < 3 ^ ℓ := by
    intro M P
    obtain ⟨m, hm1, hm⟩ := exp_dominates_poly P M
    refine ⟨m, Nat.le_trans (by decide : 1 ≤ 2) hm1,
      Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_left (by decide : 2 ≤ 3) m)⟩
  let deg := 14 * D * K + 2 * D + 1
  let coef := 16 * (A + 1) * (128 * 2 ^ (2 * D)) ^ (7 * K + 1) + 64
  obtain ⟨ℓ, hℓ1, hℓbig⟩ := hdom coef deg
  let n := 16 * ((2 * ℓ) ^ D + 1) ^ 2
  have hn1 : 1 ≤ n := by
    have hpos : 1 ≤ ((2 * ℓ) ^ D + 1) ^ 2 := Nat.pow_pos (by omega)
    dsimp only [n]; omega
  obtain ⟨π', hπ'⟩ := hpoly n hn1
  have hlb := qac0Frege_qparity_exp_lower_bound (d := d₀) (n := n) (ℓ := ℓ) hn1 hℓ1
    (by dsimp only [n, D]; omega) π'
  have hn4 : n + 4 ≤ 128 * 2 ^ (2 * D) * (ℓ + 2) ^ (2 * D) := by
    have h2l : (2 * ℓ) ^ D + 1 ≤ 2 * (2 * (ℓ + 2)) ^ D := by
      have hle : (2 * ℓ) ^ D ≤ (2 * (ℓ + 2)) ^ D := Nat.pow_le_pow_left (by omega) D
      have hpos : 1 ≤ (2 * (ℓ + 2)) ^ D := Nat.pow_pos (by omega)
      omega
    have hsq : ((2 * ℓ) ^ D + 1) ^ 2 ≤ 4 * (2 ^ (2 * D) * (ℓ + 2) ^ (2 * D)) := by
      calc ((2 * ℓ) ^ D + 1) ^ 2
          ≤ (2 * (2 * (ℓ + 2)) ^ D) ^ 2 := Nat.pow_le_pow_left h2l 2
        _ = 2 ^ 2 * ((2 * (ℓ + 2)) ^ D) ^ 2 := Nat.mul_pow _ _ _
        _ = 4 * (2 * (ℓ + 2)) ^ (2 * D) := by
              rw [show (2 : Nat) ^ 2 = 4 by decide, ← Nat.pow_mul, Nat.mul_comm D 2]
        _ = 4 * (2 ^ (2 * D) * (ℓ + 2) ^ (2 * D)) := by rw [Nat.mul_pow]
    have h16 := Nat.mul_le_mul_left 16 hsq
    have hpos : 1 ≤ 2 ^ (2 * D) * (ℓ + 2) ^ (2 * D) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
    have h64 : 16 * (4 * (2 ^ (2 * D) * (ℓ + 2) ^ (2 * D))) =
        64 * (2 ^ (2 * D) * (ℓ + 2) ^ (2 * D)) := by rw [← Nat.mul_assoc]
    rw [h64] at h16
    have heq : 128 * 2 ^ (2 * D) * (ℓ + 2) ^ (2 * D) =
        128 * (2 ^ (2 * D) * (ℓ + 2) ^ (2 * D)) := Nat.mul_assoc _ _ _
    dsimp only [n]; rw [heq]; omega
  have hpow7K : (n + 4) ^ (7 * K + 1) ≤ (128 * 2 ^ (2 * D)) ^ (7 * K + 1) * (ℓ + 2) ^ deg := by
    have h1 := Nat.pow_le_pow_left hn4 (7 * K + 1)
    rw [Nat.mul_pow, ← Nat.pow_mul] at h1
    have hexp : 2 * D * (7 * K + 1) ≤ deg := by
      dsimp only [deg]
      have h72 : 2 * D * (7 * K) = 14 * D * K := by
        calc 2 * D * (7 * K) = (2 * 7) * D * K := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 14 * D * K := rfl
      rw [Nat.mul_add, Nat.mul_one, h72]; omega
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp))
  have hπ'_le : 4 * (n + 4 * π'.symbolSize + 2) ≤ coef * (ℓ + 2) ^ deg := by
    have h1 : n + 2 ≤ (n + 4) ^ (7 * K + 1) := by
      have hpos : 1 ≤ (n + 4) ^ (7 * K) := Nat.pow_pos (by omega)
      have hle : n + 4 ≤ (n + 4) * (n + 4) ^ (7 * K) := Nat.le_mul_of_pos_right _ hpos
      rw [show (n + 4) * (n + 4) ^ (7 * K) = (n + 4) ^ (7 * K + 1) by
        rw [Nat.mul_comm, ← Nat.pow_succ]] at hle
      omega
    have h2 : (n + 4) ^ (7 * K) ≤ (n + 4) ^ (7 * K + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have h3 : π'.symbolSize ≤ A * (n + 4) ^ (7 * K + 1) :=
      Nat.le_trans hπ' (Nat.mul_le_mul_left A h2)
    have h3' : 16 * π'.symbolSize ≤ 16 * A * (n + 4) ^ (7 * K + 1) := by
      have hm := Nat.mul_le_mul_left 16 h3; rwa [← Nat.mul_assoc] at hm
    have h4 : 4 * (n + 4 * π'.symbolSize + 2) ≤ 16 * (A + 1) * (n + 4) ^ (7 * K + 1) := by
      have hm : 16 * (A + 1) * (n + 4) ^ (7 * K + 1) =
          16 * A * (n + 4) ^ (7 * K + 1) + 16 * (n + 4) ^ (7 * K + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      omega
    have h5 := Nat.mul_le_mul_left (16 * (A + 1)) hpow7K
    rw [← Nat.mul_assoc] at h5
    have h6 : 16 * (A + 1) * (128 * 2 ^ (2 * D)) ^ (7 * K + 1) * (ℓ + 2) ^ deg ≤
        coef * (ℓ + 2) ^ deg := Nat.mul_le_mul_right _ (by dsimp only [coef]; omega)
    exact Nat.le_trans h4 (Nat.le_trans h5 h6)
  exact Nat.not_lt_of_ge hlb (Nat.lt_of_le_of_lt hπ'_le hℓbig)

end PNP.QBFFregeParitySeparation


