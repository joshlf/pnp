/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Craig57BethDefinabilityAndSharpnessTheorem
import PNP.BoundedDepthFregeAndInterpolation
import PNP.OBDDFeasibleInterpolation
import PNP.FiniteAutomata
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Craig (1957) Interpolation, Beth Definability & Feasible-Interpolation Bridge Atlas

This atlas connects the classical proof-theoretic and model-theoretic formalization of Craig's
Interpolation Theorem (`PNP.Craig57PropSequentCore`, `PNP.Craig57SequentAndCutFreeCore`,
`PNP.Craig57MaeharaInterpolationCore`, `PNP.Craig57BethDefinabilityAndSharpnessTheorem`) with five
live complexity-theoretic and proof-complexity modules in `PNP/`:

1. **`PNP.BoundedDepthFregeAndInterpolation`:** Compiles `SplitCNF` instances directly into
   `PropFormula`, proving that every unsatisfiable `SplitCNF` admits a classical Craig–Lyndon
   propositional interpolant strictly over the shared `Z`-variables (monotone whenever
   `S.zPosOnlyInA`), and bridges this directly to Krajíček/Pudlák feasible interpolation for
   DAG-Resolution (`dagRes_feasible_interpolation`, `dagRes_monotone_feasible_interpolation`)
   and cryptographic/disjoint-NP obstructions for Frege
   (`prf_or_hard_disjoint_pair_blocks_feasible_interpolation`).
2. **`PNP.OBDDFeasibleInterpolation`:** Bridges classical Craig–Lyndon monotone interpolation
   with Krajíček's `OBDD(∧, ∃)` feasible and monotone interpolation theorems
   (`obddProj_feasible_interpolation`, `obddProj_monotone_feasible_interpolation`) and the
   unconditional exponential/superpolynomial `Clique–Coloring` lower bounds
   (`obddProj_clique_coloring_exp_lower_bound`, `obddProj_clique_coloring_superpoly_lower_bound`).
3. **`PNP.FiniteAutomata`:** Compiles fixed-length Boolean word lists into propositional formulas,
   proving that disjoint finite regular languages compiled by `FiniteAutomata.compile` are
   separated by a computably extracted Craig interpolant.
4. **`PNP.SelfReduciblePSPACE`:** Compiles `PNP.FiniteSearch.Formula n` faithfully into
   `PropFormula`, bridging propositional Craig interpolation and prenex `QBF` semantics
   (`evalQBF`, `qbfWord_encode_eq_evalQBF`, `passesQBFLocalTests_iff_correct`) with the
   non-uniformity obstruction `OracleQBFClosure.no_uniform_qbf_collapsing_solver`.
5. **`PNP.GrandBarrierSynthesis`:** Synthesizes the full Craig–Maehara–Lyndon–Beth–Robinson
   interpolation suite alongside the repository's unconditional constructive separations,
   `seven_way_not_inP_satWord_equivalence`, and `four_barrier_and_escape_route_synthesis`.

## Prior-Art & Scope Disclosures

- **Foundational Attribution:** This formalization develops the classical theorems of
  William Craig (*"Linear reasoning. A new form of the Herbrand–Gentzen theorem"*, J. Symbolic
  Logic **22**(3):250–268, 1957, `doi:10.2307/2963593`; *"Three uses of the Herbrand–Gentzen
  theorem in relating model theory and proof theory"*, JSL **22**(3):269–285, 1957),
  Evert Willem Beth (1953) on implicit vs. explicit definability, Abraham Robinson (1956) on
  joint consistency, Roger C. Lyndon (1959) on positive/negative polarity refinement,
  Shoji Maehara (1960) on constructive split-sequent interpolation, and Jan Krajíček (1997, 2008)
  and Pavel Pudlák (1997) on feasible and monotone interpolation in propositional proof complexity.
- **Repository Prior Art:** Feasible interpolation for DAG-Resolution and `OBDD(∧, ∃)`, monotone
  `Clique–Coloring` circuit lower bounds, compiled finite automata, self-reducible `QBF`, and the
  four-barrier synthesis were already formalized in `PNP.BoundedDepthFregeAndInterpolation`,
  `PNP.OBDDFeasibleInterpolation`, `PNP.FiniteAutomata`, `PNP.SelfReduciblePSPACE`, and
  `PNP.GrandBarrierSynthesis`; this module builds explicit semantic bridges to those results.
- **Honest Scope Notes:**
  - The cut-free first-order calculus `LK⁻` (`Craig57SequentAndCutFreeCore`) is formulated for a
    pure relational first-order language (countably many relation symbols of arbitrary arity,
    locally nameless bound/free variables, no function symbols or built-in equality); equality
    and fragment interpolation failures are analyzed separately via `EQFormula` in
    `Craig57BethDefinabilityAndSharpnessTheorem`.
  - Constructive Maehara split-sequent extraction (`maeharaExtract`, `maeharaInterp`) and
    propositional proof search / linear-size extraction (`propSearch`, `propMaeharaInterp`,
    `propCraigInterp`) are computable; first-order Schütte–Tait completeness/compactness
    (`fol_compactness_and_completeness`, `lkCutFree_complete`) and its model-theoretic corollaries
    (`craig57_fol_interpolation_theorem`, `craig57_beth_definability_theorem`,
    `craig57_robinson_joint_consistency`) use classical logic (`Classical.choice`).
-/

namespace PNP.CraigInterpolationBeth57Atlas

open PNP.Craig57PropSequentCore
open PNP.Craig57SequentAndCutFreeCore
open PNP.Craig57MaeharaInterpolationCore
open PNP.Craig57BethDefinabilityAndSharpnessTheorem

/-! ## Bridge 1: `BoundedDepthFregeAndInterpolation` (SplitCNF ↔ Craig–Lyndon & Feasible Interp) -/

/-- Compile a CNF literal `Lit N` into a propositional formula `PropFormula`. -/
def litToProp {N : Nat} (l : PNP.PigeonholeTreeResolution.Lit N) : PropFormula :=
  if l.sign then .var l.var.val else .neg (.var l.var.val)

/-- Compile a CNF clause (disjunction of literals) into a `PropFormula`. -/
def clauseToProp {N : Nat} : PNP.PigeonholeTreeResolution.Clause N → PropFormula
  | [] => .bot
  | l :: ls => .or (litToProp l) (clauseToProp ls)

/-- Compile a CNF formula (conjunction of clauses) into a `PropFormula`. -/
def cnfToProp {N : Nat} : PNP.PigeonholeTreeResolution.CNF N → PropFormula
  | [] => .top
  | c :: cs => .and (clauseToProp c) (cnfToProp cs)

/-- Extend a finite assignment `a : Assignment N` to `Nat → Bool` (defaulting to `false` out of
range). -/
def extendAssign {N : Nat} (a : PNP.FiniteSearch.Assignment N) : Nat → Bool := fun v =>
  if h : v < N then a ⟨v, h⟩ else false

/-- Semantic preservation of `litToProp`. -/
theorem propEval_litToProp {N : Nat} (a : PNP.FiniteSearch.Assignment N)
    (l : PNP.PigeonholeTreeResolution.Lit N) :
    propEval (extendAssign a) (litToProp l) = l.eval a := by
  dsimp only [litToProp, PNP.PigeonholeTreeResolution.Lit.eval]
  cases l.sign with
  | true => simp [propEval, extendAssign, l.var.isLt]
  | false => simp [propEval, extendAssign, l.var.isLt]

/-- Semantic preservation of `clauseToProp`. -/
theorem propEval_clauseToProp {N : Nat} (a : PNP.FiniteSearch.Assignment N)
    (c : PNP.PigeonholeTreeResolution.Clause N) :
    propEval (extendAssign a) (clauseToProp c) = c.eval a := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [clauseToProp, propEval, PNP.PigeonholeTreeResolution.Clause.eval_cons,
        propEval_litToProp, ih]

/-- Semantic preservation of `cnfToProp`. -/
theorem propEval_cnfToProp {N : Nat} (a : PNP.FiniteSearch.Assignment N)
    (cs : PNP.PigeonholeTreeResolution.CNF N) :
    propEval (extendAssign a) (cnfToProp cs) = cs.eval a := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [cnfToProp, propEval, PNP.PigeonholeTreeResolution.CNF.eval, List.all_cons,
        propEval_clauseToProp]
      exact congrArg (c.eval a && ·) ih

private theorem mem_vocab_litToProp {N : Nat} {l : PNP.PigeonholeTreeResolution.Lit N}
    {v : Nat} (hv : v ∈ (litToProp l).vocab) : v = l.var.val := by
  dsimp only [litToProp] at hv
  cases hs : l.sign <;> rw [hs] at hv <;> simpa [PropFormula.vocab] using hv

private theorem mem_vocab_clauseToProp {N : Nat}
    {c : PNP.PigeonholeTreeResolution.Clause N} {v : Nat}
    (hv : v ∈ (clauseToProp c).vocab) : ∃ l ∈ c, v = l.var.val := by
  induction c with
  | nil => simp [clauseToProp, PropFormula.vocab] at hv
  | cons l ls ih =>
      rcases List.mem_append.mp hv with h1 | h2
      · exact ⟨l, List.mem_cons_self, mem_vocab_litToProp h1⟩
      · rcases ih h2 with ⟨l', hl', heq⟩
        exact ⟨l', List.mem_cons_of_mem _ hl', heq⟩

private theorem mem_vocab_cnfToProp {N : Nat}
    {cs : PNP.PigeonholeTreeResolution.CNF N} {v : Nat}
    (hv : v ∈ (cnfToProp cs).vocab) : ∃ c ∈ cs, ∃ l ∈ c, v = l.var.val := by
  induction cs with
  | nil => simp [cnfToProp, PropFormula.top, PropFormula.vocab] at hv
  | cons c cs ih =>
      rcases List.mem_append.mp hv with h1 | h2
      · exact ⟨c, List.mem_cons_self, mem_vocab_clauseToProp h1⟩
      · rcases ih h2 with ⟨c', hc', l, hl, heq⟩
        exact ⟨c', List.mem_cons_of_mem _ hc', l, hl, heq⟩

private theorem mem_negVocab_litToProp {N : Nat}
    {l : PNP.PigeonholeTreeResolution.Lit N} {v : Nat}
    (hv : v ∈ (litToProp l).negVocab) : v = l.var.val ∧ l.sign = false := by
  dsimp only [litToProp] at hv
  cases hs : l.sign with
  | true =>
      rw [hs] at hv
      simp [PropFormula.negVocab, PropFormula.signedVocab] at hv
  | false =>
      rw [hs] at hv
      simp only [Bool.false_eq_true, ↓reduceIte, PropFormula.negVocab,
        PropFormula.signedVocab, Bool.not_false, List.mem_singleton] at hv
      exact ⟨hv, rfl⟩

private theorem mem_negVocab_clauseToProp {N : Nat}
    {c : PNP.PigeonholeTreeResolution.Clause N} {v : Nat}
    (hv : v ∈ (clauseToProp c).negVocab) : ∃ l ∈ c, v = l.var.val ∧ l.sign = false := by
  induction c with
  | nil => simp [clauseToProp, PropFormula.negVocab, PropFormula.signedVocab] at hv
  | cons l ls ih =>
      simp only [clauseToProp, PropFormula.negVocab, PropFormula.signedVocab,
        List.mem_append] at hv
      rcases hv with h1 | h2
      · exact ⟨l, List.mem_cons_self, mem_negVocab_litToProp h1⟩
      · rcases ih h2 with ⟨l', hl', heq, hs⟩
        exact ⟨l', List.mem_cons_of_mem _ hl', heq, hs⟩

private theorem mem_negVocab_cnfToProp {N : Nat}
    {cs : PNP.PigeonholeTreeResolution.CNF N} {v : Nat}
    (hv : v ∈ (cnfToProp cs).negVocab) :
    ∃ c ∈ cs, ∃ l ∈ c, v = l.var.val ∧ l.sign = false := by
  induction cs with
  | nil => simp [cnfToProp, PropFormula.top, PropFormula.negVocab, PropFormula.signedVocab] at hv
  | cons c cs ih =>
      simp only [cnfToProp, PropFormula.negVocab, PropFormula.signedVocab,
        List.mem_append] at hv
      rcases hv with h1 | h2
      · exact ⟨c, List.mem_cons_self, mem_negVocab_clauseToProp h1⟩
      · rcases ih h2 with ⟨c', hc', l, hl, heq, hs⟩
        exact ⟨c', List.mem_cons_of_mem _ hc', l, hl, heq, hs⟩

private theorem splitCNF_shared_vocab_in_Z {nA nB nZ : Nat}
    (S : PNP.BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ) {v : Nat}
    (hA : v ∈ (cnfToProp S.clausesA).vocab)
    (hB : v ∈ (PropFormula.neg (cnfToProp S.clausesB)).vocab) :
    nA + nB ≤ v ∧ v < nA + nB + nZ := by
  rcases mem_vocab_cnfToProp hA with ⟨cA, hcA, lA, hlA, rfl⟩
  rcases mem_vocab_cnfToProp hB with ⟨cB, hcB, lB, hlB, heq⟩
  have hny := List.all_eq_true.mp (S.onlyXZ cA hcA) lA hlA
  have hnx := List.all_eq_true.mp (S.onlyYZ cB hcB) lB hlB
  simp only [PNP.BoundedDepthFregeAndInterpolation.isVarY,
    PNP.BoundedDepthFregeAndInterpolation.isVarX, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at hny hnx
  refine ⟨?_, lA.var.isLt⟩
  omega

/-- **Bridge 1A (`splitCNF_craig_lyndon_bridge`):**
Every unsatisfiable `SplitCNF nA nB nZ` admits a computably extracted classical Craig–Lyndon
`PropFormula` interpolant `I` strictly over the shared `Z`-variable block `[nA + nB, nA + nB + nZ)`
separating `{z | ∃ x, S.evalA x z = true}` (`true`) from `{z | ∃ y, S.evalB y z = true}` (`false`).
Moreover, when `S.zPosOnlyInA`, `I` is syntactically positive (`I.negVocab = []`) and semantically
monotone on `Assignment nZ`. -/
theorem splitCNF_craig_lyndon_bridge {nA nB nZ : Nat}
    (S : PNP.BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ)
    (hunsat : S.toCNF.Unsatisfiable) :
    let φA := cnfToProp S.clausesA
    let φB := PropFormula.neg (cnfToProp S.clausesB)
    ∃ I : PropFormula,
      propCraigInterp φA φB = some I ∧
      (∀ v ∈ I.vocab, nA + nB ≤ v ∧ v < nA + nB + nZ) ∧
      (∀ z : PNP.FiniteSearch.Assignment nZ,
        (∃ x : PNP.FiniteSearch.Assignment nA, S.evalA x z = true) →
        propEval (fun v => if h : nA + nB ≤ v ∧ v < nA + nB + nZ then
          z ⟨v - (nA + nB), by omega⟩ else false) I = true) ∧
      (∀ z : PNP.FiniteSearch.Assignment nZ,
        (∃ y : PNP.FiniteSearch.Assignment nB, S.evalB y z = true) →
        propEval (fun v => if h : nA + nB ≤ v ∧ v < nA + nB + nZ then
          z ⟨v - (nA + nB), by omega⟩ else false) I = false) ∧
      (S.zPosOnlyInA →
        I.negVocab = [] ∧
        ∀ z₁ z₂ : PNP.FiniteSearch.Assignment nZ,
          (∀ k, z₁ k = true → z₂ k = true) →
          propEval (fun v => if h : nA + nB ≤ v ∧ v < nA + nB + nZ then
            z₁ ⟨v - (nA + nB), by omega⟩ else false) I = true →
          propEval (fun v => if h : nA + nB ≤ v ∧ v < nA + nB + nZ then
            z₂ ⟨v - (nA + nB), by omega⟩ else false) I = true) := by
  intro φA φB
  have himp : ∀ ρ : Nat → Bool, propEval ρ φA = true → propEval ρ φB = true := by
    intro ρ hA
    let a : PNP.FiniteSearch.Assignment (nA + nB + nZ) := fun i => ρ i.val
    have hcongrA : propEval (extendAssign a) φA = propEval ρ φA :=
      propEval_congr fun v hv => by
        rcases mem_vocab_cnfToProp hv with ⟨_, _, l, _, rfl⟩
        simp [extendAssign, a, l.var.isLt]
    have hcongrB : propEval (extendAssign a) (cnfToProp S.clausesB) =
        propEval ρ (cnfToProp S.clausesB) :=
      propEval_congr fun v hv => by
        rcases mem_vocab_cnfToProp hv with ⟨_, _, l, _, rfl⟩
        simp [extendAssign, a, l.var.isLt]
    have hevA : S.clausesA.eval a = true := by
      rw [← propEval_cnfToProp, hcongrA, hA]
    have htot := hunsat a
    simp only [PNP.BoundedDepthFregeAndInterpolation.SplitCNF.toCNF,
      PNP.PigeonholeTreeResolution.CNF.eval, List.all_append,
      Bool.and_eq_false_iff] at htot
    have hevB : S.clausesB.eval a = false := by
      rcases htot with hf | hf
      · change S.clausesA.eval a = false at hf; rw [hevA] at hf; cases hf
      · exact hf
    simp only [φB, propEval, Bool.not_eq_true']
    rw [← hcongrB, propEval_cnfToProp, hevB]
  rcases propCraigInterp_spec himp with ⟨I, hEq, hL, hR, _, hneg, hvoc⟩
  have hZ : ∀ v ∈ I.vocab, nA + nB ≤ v ∧ v < nA + nB + nZ := fun v hv =>
    splitCNF_shared_vocab_in_Z S (hvoc v hv).1 (hvoc v hv).2
  let ρZ : PNP.FiniteSearch.Assignment nZ → Nat → Bool := fun z v =>
    if h : nA + nB ≤ v ∧ v < nA + nB + nZ then z ⟨v - (nA + nB), by omega⟩ else false
  refine ⟨I, hEq, hZ, ?_, ?_, ?_⟩
  · rintro z ⟨x, hx⟩
    let a := PNP.BoundedDepthFregeAndInterpolation.splitAssign x (fun _ : Fin nB => false) z
    have hA : propEval (extendAssign a) φA = true := by
      rw [propEval_cnfToProp]; exact hx
    have hI := hL (extendAssign a) hA
    rw [← propEval_congr (ρ₁ := extendAssign a) (ρ₂ := ρZ z) (fun v hv => by
      have ⟨hge, hlt⟩ := hZ v hv
      simp only [extendAssign, hlt, ↓reduceDIte, a, ρZ, hge, and_self,
        PNP.BoundedDepthFregeAndInterpolation.splitAssign]
      have h1 : ¬(v < nA) := by omega
      have h2 : ¬(v < nA + nB) := by omega
      simp [h1, h2])]
    exact hI
  · rintro z ⟨y, hy⟩
    let a := PNP.BoundedDepthFregeAndInterpolation.splitAssign (fun _ : Fin nA => false) y z
    cases hIv : propEval (ρZ z) I with
    | false => rfl
    | true =>
        have hI : propEval (extendAssign a) I = true := by
          rw [propEval_congr (ρ₂ := ρZ z) (fun v hv => by
            have ⟨hge, hlt⟩ := hZ v hv
            simp only [extendAssign, hlt, ↓reduceDIte, a, ρZ, hge, and_self,
              PNP.BoundedDepthFregeAndInterpolation.splitAssign]
            have h1 : ¬(v < nA) := by omega
            have h2 : ¬(v < nA + nB) := by omega
            simp [h1, h2])]
          exact hIv
        have hB := hR (extendAssign a) hI
        simp only [φB, propEval, propEval_cnfToProp, Bool.not_eq_true'] at hB
        change S.evalB y z = false at hB
        rw [hy] at hB; cases hB
  · intro hposA
    have hnil : I.negVocab = [] := by
      cases hn : I.negVocab with
      | nil => rfl
      | cons v _ =>
          have hvA := (hneg v (by rw [hn]; exact List.mem_cons_self)).1
          have hvZ := hZ v ((I.mem_vocab_iff v).mpr (Or.inr (by rw [hn]; exact List.mem_cons_self)))
          rcases mem_negVocab_cnfToProp hvA with ⟨c, hc, l, hl, rfl, hs⟩
          have hisZ : PNP.BoundedDepthFregeAndInterpolation.isVarZ nA nB nZ l.var = true := by
            simp only [PNP.BoundedDepthFregeAndInterpolation.isVarZ, decide_eq_true_eq]
            exact hvZ.1
          have hT := hposA c hc l hl hisZ
          rw [hs] at hT; cases hT
    refine ⟨hnil, fun z₁ z₂ hle h1 => ?_⟩
    exact propEval_monotone_of_negVocab_nil (fun v hv => by
      split_ifs at hv ⊢ with h
      exact hle _ hv) hnil h1

/-- **Bridge 1B (`craig57_dagRes_feasible_interpolation_bridge`):**
Unifies classical Craig–Lyndon interpolation on `SplitCNF` (`splitCNF_craig_lyndon_bridge`) with
DAG-Resolution general and monotone feasible interpolation (`dagRes_feasible_interpolation`,
`dagRes_monotone_feasible_interpolation`, `dagRes_admits_feasible_interpolation`) and the
cryptographic/disjoint-NP barrier blocking feasible interpolation in Frege
(`prf_or_hard_disjoint_pair_blocks_feasible_interpolation`). -/
theorem craig57_dagRes_feasible_interpolation_bridge :
    (∀ {nA nB nZ : Nat} (S : PNP.BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ)
        (π : PNP.DAGResolutionWidthSize.DAGResProof S.toCNF),
      (∃ I : PropFormula,
        propCraigInterp (cnfToProp S.clausesA) (.neg (cnfToProp S.clausesB)) = some I ∧
        (∀ v ∈ I.vocab, nA + nB ≤ v ∧ v < nA + nB + nZ)) ∧
      (let C := PNP.BoundedDepthFregeAndInterpolation.extractDAGResInterpolant S π
       C.WellFormed ∧ C.size ≤ 3 * π.size + 1) ∧
      (S.zPosOnlyInA →
        let M := PNP.BoundedDepthFregeAndInterpolation.extractMonotoneDAGResInterpolant S π
        M.WellFormed ∧ M.size ≤ 2 * π.size + 1)) ∧
    PNP.BoundedDepthFregeAndInterpolation.AdmitsFeasibleInterpolation
      PNP.BoundedDepthFregeAndInterpolation.dagResSystem 3 1 ∧
    (∀ (S : PNP.BoundedDepthFregeAndInterpolation.CNFProofSystem)
        (C : PNP.BoundedDepthFregeAndInterpolation.CryptoCommitmentPair) (cRef kRef : Nat),
      (∀ n : Nat, ∃ π : S.Proof (C.toDisjointPair.splitCNF n).toCNF,
        S.size π ≤ cRef * (n + 1) ^ kRef) →
      ¬ PNP.BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation S) := by
  refine ⟨?_, PNP.BoundedDepthFregeAndInterpolation.dagRes_admits_feasible_interpolation,
    PNP.BoundedDepthFregeAndInterpolation.prf_or_hard_disjoint_pair_blocks_feasible_interpolation.1⟩
  intro nA nB nZ S π
  have hdag := PNP.BoundedDepthFregeAndInterpolation.dagRes_feasible_interpolation S π
  have hunsat : S.toCNF.Unsatisfiable := fun a => by
    let x : PNP.FiniteSearch.Assignment nA := fun i => a (PNP.BoundedDepthFregeAndInterpolation.splitVarX nA nB nZ i)
    let y : PNP.FiniteSearch.Assignment nB := fun j => a (PNP.BoundedDepthFregeAndInterpolation.splitVarY nA nB nZ j)
    let z : PNP.FiniteSearch.Assignment nZ := fun k => a (PNP.BoundedDepthFregeAndInterpolation.splitVarZ nA nB nZ k)
    have ha : PNP.BoundedDepthFregeAndInterpolation.splitAssign x y z = a := by
      funext v
      dsimp only [PNP.BoundedDepthFregeAndInterpolation.splitAssign, x, y, z,
        PNP.BoundedDepthFregeAndInterpolation.splitVarX,
        PNP.BoundedDepthFregeAndInterpolation.splitVarY,
        PNP.BoundedDepthFregeAndInterpolation.splitVarZ]
      split_ifs with h1 h2
      · rfl
      · congr 1; apply Fin.ext; dsimp only; omega
      · congr 1; apply Fin.ext; dsimp only; omega
    cases hv : S.toCNF.eval a with
    | false => rfl
    | true =>
        rw [← ha, S.eval_toCNF, Bool.and_eq_true] at hv
        have hF := hdag.2.2.1 z ⟨x, hv.1⟩
        have hT := hdag.2.2.2 z ⟨y, hv.2⟩
        rw [hF] at hT; cases hT
  rcases splitCNF_craig_lyndon_bridge S hunsat with ⟨I, hEq, hZ, _, _, _⟩
  refine ⟨⟨I, hEq, hZ⟩, ⟨hdag.1, hdag.2.1⟩, fun hposA => ?_⟩
  have hmon := PNP.BoundedDepthFregeAndInterpolation.dagRes_monotone_feasible_interpolation S hposA π
  exact ⟨hmon.1, hmon.2.1⟩

/-! ## Bridge 2: `OBDDFeasibleInterpolation` (Craig–Lyndon ↔ `OBDD(∧, ∃)` & `Clique–Coloring`) -/

/-- **Bridge 2 (`craig57_obdd_feasible_interpolation_bridge`):**
Connects classical Craig–Lyndon interpolation (`splitCNF_craig_lyndon_bridge`) directly with
Krajíček's `OBDD(∧, ∃)` feasible and monotone interpolation theorems
(`obddProj_feasible_interpolation`, `obddProj_monotone_feasible_interpolation`) and the
unconditional exponential and superpolynomial `Clique–Coloring` lower bounds
(`obddProj_clique_coloring_exp_lower_bound`, `obddProj_clique_coloring_superpoly_lower_bound`). -/
theorem craig57_obdd_feasible_interpolation_bridge :
    (∀ {nA nB nZ : Nat} {π : Equiv.Perm (Fin (nA + nB + nZ))}
        (_ : PNP.OBDDFeasibleInterpolation.XBeforeY nA nB nZ π)
        (S : PNP.BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ)
        (P : PNP.OBDDProofSystemCore.OBDDProjProof π S.toCNF),
      (∃ I : PropFormula,
        propCraigInterp (cnfToProp S.clausesA) (.neg (cnfToProp S.clausesB)) = some I ∧
        (∀ v ∈ I.vocab, nA + nB ≤ v ∧ v < nA + nB + nZ) ∧
        (S.zPosOnlyInA → I.negVocab = [])) ∧
      (let C := PNP.OBDDFeasibleInterpolation.extractOBDDInterpolant S P
       C.WellFormed ∧ C.size ≤ 10 * (P.totalSize + 1) ^ 4)) ∧
    (∀ {t n : Nat} (_ : 2 ≤ t) (_ : 256 * t ^ 8 ≤ n)
        {π : Equiv.Perm (Fin (PNP.MonotoneKWAndRazborovBarrier.ccTotalVars n (t ^ 2 + 1)))}
        (_ : PNP.OBDDFeasibleInterpolation.XBeforeY ((t ^ 2 + 1) * n)
          (n * ((t ^ 2 + 1) - 1)) (n * n) π)
        (P : PNP.OBDDProofSystemCore.OBDDProjProof π
          (PNP.MonotoneKWAndRazborovBarrier.cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF),
      2 ^ t ≤ 10 * (P.totalSize + 1) ^ 4) ∧
    (∀ A d : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ k : Nat, k ≤ n ∧
        ∀ (π : Equiv.Perm (Fin (PNP.MonotoneKWAndRazborovBarrier.ccTotalVars n k))),
          PNP.OBDDFeasibleInterpolation.XBeforeY (k * n) (n * (k - 1)) (n * n) π →
          ∀ P : PNP.OBDDProofSystemCore.OBDDProjProof π
            (PNP.MonotoneKWAndRazborovBarrier.cliqueColoringSplitCNF n k).toCNF,
            A * n ^ d < P.totalSize) := by
  refine ⟨?_, fun {_ _} ht hn {_} hXY P =>
      (PNP.OBDDFeasibleInterpolation.obddProj_clique_coloring_exp_lower_bound ht hn hXY P).1,
    PNP.OBDDFeasibleInterpolation.obddProj_clique_coloring_superpoly_lower_bound⟩
  intro nA nB nZ π hXY S P
  have hob := PNP.OBDDFeasibleInterpolation.obddProj_feasible_interpolation hXY S P
  rcases splitCNF_craig_lyndon_bridge S hob.2.2.1 with ⟨I, hEq, hZ, _, _, hpos⟩
  exact ⟨⟨I, hEq, hZ, fun hp => (hpos hp).1⟩, ⟨hob.1, hob.2.1⟩⟩

/-! ## Bridge 3: `FiniteAutomata` (Compiled Finite-Word DFA Separation ↔ Craig Interpolation) -/

/-- Encode a fixed-length Boolean word `w : List Bool` starting at variable offset `idx` as an
exact conjunction of propositional literals. -/
def wordToPropAux : Nat → List Bool → PropFormula
  | _, [] => .top
  | i, b :: bs => .and (if b then .var i else .neg (.var i)) (wordToPropAux (i + 1) bs)

/-- Encode a finite list of Boolean words as a disjunction of literal-conjunction formulas. -/
def wordListToProp : List (List Bool) → PropFormula
  | [] => .bot
  | w :: ws => .or (wordToPropAux 0 w) (wordListToProp ws)

/-- Assignment viewing a Boolean word `w` as a truth assignment `Nat → Bool` (`i ↦ w.getD i false`). -/
def wordToAssign (w : List Bool) : Nat → Bool := fun i => w.getD i false

private theorem propEval_wordToPropAux (ρ : Nat → Bool) (i : Nat) (w : List Bool) :
    propEval ρ (wordToPropAux i w) = true ↔ ∀ j (hj : j < w.length), ρ (i + j) = w[j] := by
  induction w generalizing i with
  | nil => simp [wordToPropAux, PropFormula.top, propEval]
  | cons b bs ih =>
      simp only [wordToPropAux, propEval, Bool.and_eq_true]
      rw [ih (i + 1)]
      constructor
      · rintro ⟨hb, hrest⟩ j hj
        cases j with
        | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            cases b <;> simpa [propEval] using hb
        | succ k =>
            have hk : k < bs.length := Nat.lt_of_succ_lt_succ hj
            have h := hrest k hk
            simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
      · intro hall
        refine ⟨?_, fun k hk => ?_⟩
        · have h0 := hall 0 (Nat.zero_lt_succ _)
          simp only [Nat.add_zero, List.getElem_cons_zero] at h0
          cases b <;> simp [propEval, h0]
        · have h := hall (k + 1) (Nat.succ_lt_succ hk)
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

private theorem propEval_wordToPropAux_eq (w u : List Bool) (hlen : w.length = u.length) :
    propEval (wordToAssign u) (wordToPropAux 0 w) = true ↔ u = w := by
  rw [propEval_wordToPropAux]
  constructor
  · intro hall
    apply List.ext_getElem hlen.symm
    intro j hj1 hj2
    have h := hall j hj2
    simp only [Nat.zero_add, wordToAssign, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj1, Option.getD_some] at h
    exact h
  · intro heq j hj
    subst heq
    simp only [Nat.zero_add, wordToAssign, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some]

private theorem vocab_wordToPropAux {i : Nat} {w : List Bool} {v : Nat}
    (hv : v ∈ (wordToPropAux i w).vocab) : i ≤ v ∧ v < i + w.length := by
  induction w generalizing i with
  | nil => simp [wordToPropAux, PropFormula.top, PropFormula.vocab] at hv
  | cons b bs ih =>
      simp only [wordToPropAux, PropFormula.vocab, List.mem_append] at hv
      rcases hv with h1 | h2
      · have heq : v = i := by cases b <;> simpa [PropFormula.vocab] using h1
        subst heq; simp only [List.length_cons]; omega
      · rcases ih h2 with ⟨hge, hlt⟩
        simp only [List.length_cons]; omega

/-- Semantic equivalence between `propEval (wordToAssign u) (wordListToProp words)` and
`FiniteAutomata.compile` acceptance on fixed-length `n`-bit words. -/
theorem propEval_wordListToProp_iff_compile_accepts {n : Nat} {words : List (List Bool)}
    (hlen : ∀ w ∈ words, w.length = n) {u : List Bool} (hu : u.length = n) :
    propEval (wordToAssign u) (wordListToProp words) = true ↔
      u ∈ (PNP.FiniteAutomata.compile words).accepts := by
  rw [PNP.FiniteAutomata.compile_accepts]
  induction words with
  | nil => simp [wordListToProp, propEval]
  | cons w ws ih =>
      simp only [wordListToProp, propEval, Bool.or_eq_true, List.mem_cons]
      have hw : w.length = u.length := (hlen w List.mem_cons_self).trans hu.symm
      rw [propEval_wordToPropAux_eq w u hw,
        ih (fun w' hw' => hlen w' (List.mem_cons_of_mem _ hw'))]

private theorem vocab_wordListToProp {n : Nat} {words : List (List Bool)}
    (hlen : ∀ w ∈ words, w.length = n) {v : Nat} (hv : v ∈ (wordListToProp words).vocab) :
    v < n := by
  induction words with
  | nil => simp [wordListToProp, PropFormula.vocab] at hv
  | cons w ws ih =>
      rcases List.mem_append.mp hv with h1 | h2
      · have hlt := (vocab_wordToPropAux h1).2
        rw [Nat.zero_add, hlen w List.mem_cons_self] at hlt
        exact hlt
      · exact ih (fun w' hw' => hlen w' (List.mem_cons_of_mem _ hw')) h2

/-- **Bridge 3 (`craig57_finite_automata_separation_bridge`):**
For any two disjoint finite sets of `n`-bit words `L₁, L₂` recognized by the compiled DFAs
`FiniteAutomata.compile L₁` and `FiniteAutomata.compile L₂`, `propCraigInterp` computably extracts
a propositional Craig interpolant `I` over variables `{0, …, n - 1}` separating
`(compile L₁).accepts` (`true`) from `(compile L₂).accepts` (`false`), while both languages remain
regular via `list_language_regular`. -/
theorem craig57_finite_automata_separation_bridge {n : Nat}
    {L₁ L₂ : List (List Bool)}
    (hL₁ : ∀ w ∈ L₁, w.length = n) (hL₂ : ∀ w ∈ L₂, w.length = n)
    (hdisj : ∀ u : List Bool,
      u ∈ (PNP.FiniteAutomata.compile L₁).accepts →
      u ∉ (PNP.FiniteAutomata.compile L₂).accepts) :
    Language.IsRegular ({u | u ∈ L₁} : Language Bool) ∧
    Language.IsRegular ({u | u ∈ L₂} : Language Bool) ∧
    ∃ I : PropFormula,
      propCraigInterp (wordListToProp L₁) (.neg (wordListToProp L₂)) = some I ∧
      (∀ v ∈ I.vocab, v < n) ∧
      (∀ u : List Bool, u.length = n →
        u ∈ (PNP.FiniteAutomata.compile L₁).accepts → propEval (wordToAssign u) I = true) ∧
      (∀ u : List Bool, u.length = n →
        u ∈ (PNP.FiniteAutomata.compile L₂).accepts → propEval (wordToAssign u) I = false) := by
  have himp : ∀ ρ : Nat → Bool,
      propEval ρ (wordListToProp L₁) = true →
      propEval ρ (.neg (wordListToProp L₂)) = true := by
    intro ρ h1
    let u : List Bool := (List.range n).map ρ
    have hu_len : u.length = n := by simp [u]
    have hcongr : ∀ v < n, wordToAssign u v = ρ v := fun v hv => by
      simp only [wordToAssign, u, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hv, Option.map_some, Option.getD_some]
    have h1u : propEval (wordToAssign u) (wordListToProp L₁) = true := by
      rw [propEval_congr (ρ₂ := ρ) (fun v hv => hcongr v (vocab_wordListToProp hL₁ hv))]
      exact h1
    have hacc1 : u ∈ (PNP.FiniteAutomata.compile L₁).accepts :=
      (propEval_wordListToProp_iff_compile_accepts hL₁ hu_len).mp h1u
    have hnacc2 : u ∉ (PNP.FiniteAutomata.compile L₂).accepts := hdisj u hacc1
    have h2u : propEval (wordToAssign u) (wordListToProp L₂) = false := by
      cases hv : propEval (wordToAssign u) (wordListToProp L₂) with
      | false => rfl
      | true => exact False.elim (hnacc2 ((propEval_wordListToProp_iff_compile_accepts hL₂ hu_len).mp hv))
    simp only [propEval, Bool.not_eq_true']
    rw [← propEval_congr (ρ₁ := wordToAssign u) (ρ₂ := ρ)
      (fun v hv => hcongr v (vocab_wordListToProp hL₂ hv))]
    exact h2u
  rcases propCraigInterp_spec himp with ⟨I, hEq, hL, hR, _, _, hvoc⟩
  refine ⟨PNP.FiniteAutomata.list_language_regular L₁,
    PNP.FiniteAutomata.list_language_regular L₂, I, hEq,
    fun v hv => vocab_wordListToProp hL₁ (hvoc v hv).1, ?_, ?_⟩
  · intro u hu hacc
    exact hL (wordToAssign u) ((propEval_wordListToProp_iff_compile_accepts hL₁ hu).mpr hacc)
  · intro u hu hacc
    cases hIv : propEval (wordToAssign u) I with
    | false => rfl
    | true =>
        have hn2 := hR (wordToAssign u) hIv
        simp only [propEval, Bool.not_eq_true'] at hn2
        have h2 := (propEval_wordListToProp_iff_compile_accepts hL₂ hu).mpr hacc
        rw [h2] at hn2; cases hn2

/-! ## Bridge 4: `SelfReduciblePSPACE` (`FiniteSearch.Formula` / QBF ↔ Craig Interpolation) -/

/-- Faithfully compile a `PNP.FiniteSearch.Formula n` into `PropFormula`. -/
def finiteFormulaToProp {n : Nat} : PNP.FiniteSearch.Formula n → PropFormula
  | .var i => .var i.val
  | .falsum => .bot
  | .conj f g => .and (finiteFormulaToProp f) (finiteFormulaToProp g)
  | .neg f => .neg (finiteFormulaToProp f)

/-- Exact semantic preservation of `finiteFormulaToProp`. -/
theorem propEval_finiteFormulaToProp {n : Nat} (ρ : Nat → Bool)
    (f : PNP.FiniteSearch.Formula n) :
    propEval ρ (finiteFormulaToProp f) = f.eval (fun i => ρ i.val) := by
  induction f with
  | var _ => rfl
  | falsum => rfl
  | conj _ _ ih1 ih2 => simp [finiteFormulaToProp, propEval, PNP.FiniteSearch.Formula.eval, ih1, ih2]
  | neg _ ih => simp [finiteFormulaToProp, propEval, PNP.FiniteSearch.Formula.eval, ih]

/-- All variables occurring in `finiteFormulaToProp f` lie strictly below `n`. -/
theorem vocab_finiteFormulaToProp {n : Nat} {f : PNP.FiniteSearch.Formula n} {v : Nat}
    (hv : v ∈ (finiteFormulaToProp f).vocab) : v < n := by
  induction f with
  | var i =>
      simp only [finiteFormulaToProp, PropFormula.vocab, List.mem_singleton] at hv
      subst hv; exact i.isLt
  | falsum => simp [finiteFormulaToProp, PropFormula.vocab] at hv
  | conj _ _ ih1 ih2 =>
      simp only [finiteFormulaToProp, PropFormula.vocab, List.mem_append] at hv
      rcases hv with h1 | h2
      · exact ih1 h1
      · exact ih2 h2
  | neg _ ih =>
      simp only [finiteFormulaToProp, PropFormula.vocab] at hv
      exact ih hv

/-- **Bridge 4 (`craig57_qbf_and_finite_search_bridge`):**
Bridges `PNP.FiniteSearch.Formula n` and `PNP.SelfReduciblePSPACE` with Craig interpolation:
1. Every valid entailment `f ⊨ g` between `FiniteSearch.Formula n` instances yields a computably
   extracted `PropFormula` Craig–Lyndon interpolant over their shared variable vocabulary (`< n`);
2. Prenex `QBF` truth evaluation (`evalQBF`) matches `qbfWord (encodeQBF qs f)` and the Bellman
   local-test characterization (`passesQBFLocalTests_iff_correct`);
3. Uniform `QBF`-collapsing oracle solvers are unconditionally impossible
   (`no_uniform_qbf_collapsing_solver`). -/
theorem craig57_qbf_and_finite_search_bridge :
    (∀ {n : Nat} (f g : PNP.FiniteSearch.Formula n),
      (∀ a : PNP.FiniteSearch.Assignment n, f.eval a = true → g.eval a = true) →
      ∃ I : PropFormula,
        propCraigInterp (finiteFormulaToProp f) (finiteFormulaToProp g) = some I ∧
        (∀ v ∈ I.vocab, v < n ∧
          v ∈ (finiteFormulaToProp f).vocab ∧ v ∈ (finiteFormulaToProp g).vocab) ∧
        (∀ a : PNP.FiniteSearch.Assignment n,
          f.eval a = true → propEval (extendAssign a) I = true) ∧
        (∀ a : PNP.FiniteSearch.Assignment n,
          propEval (extendAssign a) I = true → g.eval a = true)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs f) =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (¬ ∃ e : Nat, ∀ A : PNP.BinaryMachine.Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : PNP.BinaryMachine.Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  refine ⟨?_,
    PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF,
    PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩
  intro n f g himp
  have himpP : ∀ ρ : Nat → Bool,
      propEval ρ (finiteFormulaToProp f) = true → propEval ρ (finiteFormulaToProp g) = true := by
    intro ρ hf
    rw [propEval_finiteFormulaToProp] at hf ⊢
    exact himp (fun i => ρ i.val) hf
  rcases propCraigInterp_spec himpP with ⟨I, hEq, hL, hR, _, _, hvoc⟩
  refine ⟨I, hEq, fun v hv => ⟨vocab_finiteFormulaToProp (hvoc v hv).1, hvoc v hv⟩, ?_, ?_⟩
  · intro a hf
    apply hL (extendAssign a)
    rw [propEval_finiteFormulaToProp]
    have hEqA : (fun i : Fin n => extendAssign a i.val) = a := by
      funext i; simp [extendAssign, i.isLt]
    rw [hEqA]; exact hf
  · intro a hI
    have hg := hR (extendAssign a) hI
    rw [propEval_finiteFormulaToProp] at hg
    have hEqA : (fun i : Fin n => extendAssign a i.val) = a := by
      funext i; simp [extendAssign, i.isLt]
    rw [hEqA] at hg; exact hg

/-! ## Bridge 5: `GrandBarrierSynthesis` (Master Craig–Beth–Robinson & Complexity Barrier Atlas) -/

/-- **Bridge 5 (`craig57_grand_barrier_synthesis_bridge`):**
Unifies the four flagship theorems of Craig (1957) — (1) constructive Maehara–Craig–Lyndon
split-sequent interpolation, (2) first-order Craig & Lyndon monotone interpolation, (3) Beth's
Definability Theorem (`ImplicitlyDefines ↔ ExplicitlyDefines`), and (4) Robinson's Joint
Consistency Theorem — together with fragment sharpness and the repository's live barrier synthesis
(`unconditional_constructive_separations_choice_free`, `seven_way_not_inP_satWord_equivalence`,
`four_barrier_and_escape_route_synthesis`). -/
theorem craig57_grand_barrier_synthesis_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) First-order Craig–Lyndon interpolation:
    (∀ {φ ψ : FOLFormula}, φ.LC → ψ.LC →
      (∀ (M : FOLModel) (env : Nat → M.Domain), eval M env [] φ → eval M env [] ψ) →
      ∃ I : FOLFormula, I.LC ∧
        (∀ (M : FOLModel) (env : Nat → M.Domain), eval M env [] φ → eval M env [] I) ∧
        (∀ (M : FOLModel) (env : Nat → M.Domain), eval M env [] I → eval M env [] ψ) ∧
        (∀ r ∈ I.vocab, r ∈ φ.vocab ∧ r ∈ ψ.vocab) ∧
        (∀ r ∈ I.posVocab, r ∈ φ.posVocab ∧ r ∈ ψ.posVocab) ∧
        (∀ r ∈ I.negVocab, r ∈ φ.negVocab ∧ r ∈ ψ.negVocab)) ∧
    -- (2) Beth's Definability equivalence:
    (∀ {T : Set FOLFormula} {Sig : Set Nat} {P k : Nat},
      (∀ φ ∈ T, φ.IsSentence) → (∀ φ ∈ T, ∀ r ∈ φ.vocab, r ∈ Sig ∨ r = P) → P ∉ Sig →
      (ImplicitlyDefines T Sig P k ↔ ExplicitlyDefines T Sig P k)) ∧
    -- (3) Robinson's Joint Consistency theorem:
    (∀ {T₁ T₂ : Set FOLFormula} {Sig₁ Sig₂ : Set Nat},
      (∀ φ ∈ T₁, φ.IsSentence) → (∀ φ ∈ T₂, φ.IsSentence) →
      (∀ φ ∈ T₁, ∀ r ∈ φ.vocab, r ∈ Sig₁) → (∀ φ ∈ T₂, ∀ r ∈ φ.vocab, r ∈ Sig₂) →
      Consistent T₁ → Consistent T₂ → CompleteOn (T₁ ∩ T₂) (Sig₁ ∩ Sig₂) →
      Consistent (T₁ ∪ T₂)) ∧
    -- (4) Linear proof-size propositional interpolant bound:
    (∀ {Γ Δ : List PropFormula} (π : PropLKCutFree Γ Δ) (tΓ tΔ : List Bool),
      (propMaeharaInterp π tΓ tΔ).propSize ≤ 2 * π.size) ∧
    -- (5) Unconditional constructive complexity separations & seven-way SAT equivalence:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    -- (6) Relativization witness from four-barrier synthesis:
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) := by
  refine ⟨?_,
    fun hS hV hP => craig57_beth_definability_iff hS hV hP,
    fun hS₁ hS₂ hV₁ hV₂ hC₁ hC₂ hComp =>
      craig57_robinson_joint_consistency hS₁ hS₂ hV₁ hV₂ hC₁ hC₂ hComp,
    fun π tΓ tΔ => propMaeharaInterp_size_le π tΓ tΔ,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1⟩
  intro φ ψ hLCφ hLCψ hval
  rcases craig57_fol_interpolation_theorem hLCφ hLCψ hval with
    ⟨I, hLCI, _, _, h1, h2, hvoc, hpos, hneg, _⟩
  exact ⟨I, hLCI, h1, h2, hvoc, hpos, hneg⟩

end PNP.CraigInterpolationBeth57Atlas
