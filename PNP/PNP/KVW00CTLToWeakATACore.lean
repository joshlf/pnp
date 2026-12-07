/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KVW00AltTreeAutomataCore

/-!
# Linear-Size `CTL` to Weak Alternating Tree Automaton Translation (KVW 2000)

This module formalizes Computation Tree Logic (`CTL`) over finite serial Kripke structures and
constructs the linear-size translation `ctlToWATA : CTLFormula AP → WATA AP` of Orna Kupferman,
Moshe Y. Vardi, and Pierre Wolper, *An automata-theoretic approach to branching-time model
checking* (J. ACM 47(2):312–360, March 2000, `doi:10.1145/333979.333987`, Section 4.1):

1. **Concrete `CTL` syntax and branching-time Kripke semantics (`CTLFormula`, `evalCTL`):**
   full branching-time logic with constants (`tt`, `ff`), atomic propositions (`atom`), Boolean
   connectives (`neg`, `and`, `or`), next-step modalities (`ex`, `ax`), reachability/invariance
   (`ef`, `af`, `eg`, `ag`), until (`eu`, `au`), and release (`er`, `ar`), interpreted over
   infinite paths `KripkeStruct.IsPath` of finite serial Kripke structures.
2. **Size-nonincreasing Positive Normal Form (`CTLNNF`, `toNNF`):** polarity-threaded negation
   pushdown `toNNFPol` preserves exact CTL semantics (`evalCTLNNF_toNNF`) while strictly
   eliminating negation nodes without increasing syntactic size
   (`nnfSize_toNNF_le : (toNNF φ).nnfSize ≤ φ.formulaSize`).
3. **Constructive linear-size translation (`ctlNNFToWATA`, `ctlToWATA`):**
   - Builds the weak alternating tree automaton recursively over the subformula tree using
     `WATA.single`, `WATA.addTopUnary`, and `WATA.addTopBinary`.
   - Proves exact linear state count `(ctlNNFToWATA φ).numStates = φ.nnfSize` and
     `(ctlToWATA φ).numStates ≤ φ.formulaSize`.
   - Proves the strict singleton-stratum (very-weak / 1-weak) stratification invariant
     `ctlToWATA_veryWeak : (ctlToWATA φ).IsVeryWeak`, with `EF`/`AF`/`EU`/`AU` assigned rejecting
     least-fixpoint strata and `EG`/`AG`/`ER`/`AR` assigned accepting greatest-fixpoint strata.
4. **Exact semantic equivalence (`ctlToWATA_correct`):**
   `evalCTL K s φ ↔ (ctlToWATA φ).Accepts K s` for every finite serial Kripke structure `K`,
   state `s`, and `CTLFormula` `φ`.

## Prior Art Credit

The linear-size reduction of `CTL` model checking to weak (in fact very-weak / 1-weak)
alternating tree automata is due to Bernholtz, Vardi, and Wolper (1994) and
Kupferman, Vardi, and Wolper (J. ACM 47(2), 2000, Theorem 4.1).
-/

namespace PNP.KVW00CTLToWeakATACore

open PNP.KVW00AltTreeAutomataCore

/-! ## Section 1: Concrete `CTL` Syntax and Branching-Time Semantics -/

/-- Computation Tree Logic (`CTL`) formulas over atomic proposition type `AP`. -/
inductive CTLFormula (AP : Type) where
  -- Boolean truth `⊤`.
  | tt : CTLFormula AP
  -- Boolean falsehood `⊥`.
  | ff : CTLFormula AP
  -- Atomic proposition `p`.
  | atom : AP → CTLFormula AP
  -- Boolean negation `¬ φ`.
  | neg : CTLFormula AP → CTLFormula AP
  -- Conjunction `φ ∧ ψ`.
  | and : CTLFormula AP → CTLFormula AP → CTLFormula AP
  -- Disjunction `φ ∨ ψ`.
  | or : CTLFormula AP → CTLFormula AP → CTLFormula AP
  -- Existential next `EX φ`.
  | ex : CTLFormula AP → CTLFormula AP
  -- Universal next `AX φ`.
  | ax : CTLFormula AP → CTLFormula AP
  -- Existential eventually `EF φ`.
  | ef : CTLFormula AP → CTLFormula AP
  -- Universal eventually `AF φ`.
  | af : CTLFormula AP → CTLFormula AP
  -- Existential globally `EG φ`.
  | eg : CTLFormula AP → CTLFormula AP
  -- Universal globally `AG φ`.
  | ag : CTLFormula AP → CTLFormula AP
  -- Existential until `E(φ U ψ)`.
  | eu : CTLFormula AP → CTLFormula AP → CTLFormula AP
  -- Universal until `A(φ U ψ)`.
  | au : CTLFormula AP → CTLFormula AP → CTLFormula AP
  -- Existential release `E(φ R ψ)`.
  | er : CTLFormula AP → CTLFormula AP → CTLFormula AP
  -- Universal release `A(φ R ψ)`.
  | ar : CTLFormula AP → CTLFormula AP → CTLFormula AP
  deriving DecidableEq, Repr

namespace CTLFormula

variable {AP : Type}

/-- Syntactic node count (number of subformula occurrences) of a `CTLFormula`. -/
def formulaSize : CTLFormula AP → Nat
  | .tt => 1
  | .ff => 1
  | .atom _ => 1
  | .neg φ => 1 + φ.formulaSize
  | .and φ ψ => 1 + φ.formulaSize + ψ.formulaSize
  | .or φ ψ => 1 + φ.formulaSize + ψ.formulaSize
  | .ex φ => 1 + φ.formulaSize
  | .ax φ => 1 + φ.formulaSize
  | .ef φ => 1 + φ.formulaSize
  | .af φ => 1 + φ.formulaSize
  | .eg φ => 1 + φ.formulaSize
  | .ag φ => 1 + φ.formulaSize
  | .eu φ ψ => 1 + φ.formulaSize + ψ.formulaSize
  | .au φ ψ => 1 + φ.formulaSize + ψ.formulaSize
  | .er φ ψ => 1 + φ.formulaSize + ψ.formulaSize
  | .ar φ ψ => 1 + φ.formulaSize + ψ.formulaSize

/-- Every `CTLFormula` has strictly positive syntactic size. -/
theorem formulaSize_pos (φ : CTLFormula AP) : 0 < φ.formulaSize := by
  cases φ <;> simp [formulaSize] <;> omega

end CTLFormula

/-- Standard branching-time Kripke semantics of `CTL` over infinite paths `K.IsPath s π`. -/
def evalCTL {AP : Type} (K : KripkeStruct AP) : Fin K.numStates → CTLFormula AP → Prop
  | _, .tt => True
  | _, .ff => False
  | s, .atom p => K.label s p = true
  | s, .neg φ => ¬ evalCTL K s φ
  | s, .and φ ψ => evalCTL K s φ ∧ evalCTL K s ψ
  | s, .or φ ψ => evalCTL K s φ ∨ evalCTL K s ψ
  | s, .ex φ => ∃ s' ∈ K.succ s, evalCTL K s' φ
  | s, .ax φ => ∀ s' ∈ K.succ s, evalCTL K s' φ
  | s, .ef φ => ∃ π, K.IsPath s π ∧ ∃ i, evalCTL K (π i) φ
  | s, .af φ => ∀ π, K.IsPath s π → ∃ i, evalCTL K (π i) φ
  | s, .eg φ => ∃ π, K.IsPath s π ∧ ∀ i, evalCTL K (π i) φ
  | s, .ag φ => ∀ π, K.IsPath s π → ∀ i, evalCTL K (π i) φ
  | s, .eu φ ψ => ∃ π, K.IsPath s π ∧ ∃ i, evalCTL K (π i) ψ ∧ ∀ j < i, evalCTL K (π j) φ
  | s, .au φ ψ => ∀ π, K.IsPath s π → ∃ i, evalCTL K (π i) ψ ∧ ∀ j < i, evalCTL K (π j) φ
  | s, .er φ ψ => ∃ π, K.IsPath s π ∧ ∀ i, evalCTL K (π i) ψ ∨ ∃ j < i, evalCTL K (π j) φ
  | s, .ar φ ψ => ∀ π, K.IsPath s π → ∀ i, evalCTL K (π i) ψ ∨ ∃ j < i, evalCTL K (π j) φ

/-! ## Section 2: Positive Normal Form (`CTLNNF`) and Negation Pushdown -/

/-- Positive Normal Form (NNF) `CTL` formulas, where negation appears only on atomic propositions
(`natom`). -/
inductive CTLNNF (AP : Type) where
  -- Boolean truth `⊤`.
  | tt : CTLNNF AP
  -- Boolean falsehood `⊥`.
  | ff : CTLNNF AP
  -- Positive atomic proposition `p`.
  | atom : AP → CTLNNF AP
  -- Negated atomic proposition `¬ p`.
  | natom : AP → CTLNNF AP
  -- Conjunction `φ ∧ ψ`.
  | and : CTLNNF AP → CTLNNF AP → CTLNNF AP
  -- Disjunction `φ ∨ ψ`.
  | or : CTLNNF AP → CTLNNF AP → CTLNNF AP
  -- Existential next `EX φ`.
  | ex : CTLNNF AP → CTLNNF AP
  -- Universal next `AX φ`.
  | ax : CTLNNF AP → CTLNNF AP
  -- Existential eventually `EF φ`.
  | ef : CTLNNF AP → CTLNNF AP
  -- Universal eventually `AF φ`.
  | af : CTLNNF AP → CTLNNF AP
  -- Existential globally `EG φ`.
  | eg : CTLNNF AP → CTLNNF AP
  -- Universal globally `AG φ`.
  | ag : CTLNNF AP → CTLNNF AP
  -- Existential until `E(φ U ψ)`.
  | eu : CTLNNF AP → CTLNNF AP → CTLNNF AP
  -- Universal until `A(φ U ψ)`.
  | au : CTLNNF AP → CTLNNF AP → CTLNNF AP
  -- Existential release `E(φ R ψ)`.
  | er : CTLNNF AP → CTLNNF AP → CTLNNF AP
  -- Universal release `A(φ R ψ)`.
  | ar : CTLNNF AP → CTLNNF AP → CTLNNF AP
  deriving DecidableEq, Repr

namespace CTLNNF

variable {AP : Type}

/-- Syntactic node count of a `CTLNNF` formula. -/
def nnfSize : CTLNNF AP → Nat
  | .tt => 1
  | .ff => 1
  | .atom _ => 1
  | .natom _ => 1
  | .and φ ψ => 1 + φ.nnfSize + ψ.nnfSize
  | .or φ ψ => 1 + φ.nnfSize + ψ.nnfSize
  | .ex φ => 1 + φ.nnfSize
  | .ax φ => 1 + φ.nnfSize
  | .ef φ => 1 + φ.nnfSize
  | .af φ => 1 + φ.nnfSize
  | .eg φ => 1 + φ.nnfSize
  | .ag φ => 1 + φ.nnfSize
  | .eu φ ψ => 1 + φ.nnfSize + ψ.nnfSize
  | .au φ ψ => 1 + φ.nnfSize + ψ.nnfSize
  | .er φ ψ => 1 + φ.nnfSize + ψ.nnfSize
  | .ar φ ψ => 1 + φ.nnfSize + ψ.nnfSize

/-- Every `CTLNNF` formula has strictly positive size. -/
theorem nnfSize_pos (φ : CTLNNF AP) : 0 < φ.nnfSize := by
  cases φ <;> simp [nnfSize] <;> omega

end CTLNNF

/-- Branching-time Kripke semantics of `CTLNNF` over infinite paths. -/
def evalCTLNNF {AP : Type} (K : KripkeStruct AP) : Fin K.numStates → CTLNNF AP → Prop
  | _, .tt => True
  | _, .ff => False
  | s, .atom p => K.label s p = true
  | s, .natom p => K.label s p = false
  | s, .and φ ψ => evalCTLNNF K s φ ∧ evalCTLNNF K s ψ
  | s, .or φ ψ => evalCTLNNF K s φ ∨ evalCTLNNF K s ψ
  | s, .ex φ => ∃ s' ∈ K.succ s, evalCTLNNF K s' φ
  | s, .ax φ => ∀ s' ∈ K.succ s, evalCTLNNF K s' φ
  | s, .ef φ => ∃ π, K.IsPath s π ∧ ∃ i, evalCTLNNF K (π i) φ
  | s, .af φ => ∀ π, K.IsPath s π → ∃ i, evalCTLNNF K (π i) φ
  | s, .eg φ => ∃ π, K.IsPath s π ∧ ∀ i, evalCTLNNF K (π i) φ
  | s, .ag φ => ∀ π, K.IsPath s π → ∀ i, evalCTLNNF K (π i) φ
  | s, .eu φ ψ => ∃ π, K.IsPath s π ∧ ∃ i, evalCTLNNF K (π i) ψ ∧ ∀ j < i, evalCTLNNF K (π j) φ
  | s, .au φ ψ => ∀ π, K.IsPath s π → ∃ i, evalCTLNNF K (π i) ψ ∧ ∀ j < i, evalCTLNNF K (π j) φ
  | s, .er φ ψ => ∃ π, K.IsPath s π ∧ ∀ i, evalCTLNNF K (π i) ψ ∨ ∃ j < i, evalCTLNNF K (π j) φ
  | s, .ar φ ψ => ∀ π, K.IsPath s π → ∀ i, evalCTLNNF K (π i) ψ ∨ ∃ j < i, evalCTLNNF K (π j) φ

/-- Polarity-threaded translation from `CTLFormula` into Positive Normal Form (`pol = true`
preserves polarity; `pol = false` negates). -/
def toNNFPol {AP : Type} : Bool → CTLFormula AP → CTLNNF AP
  | true, .tt => .tt
  | false, .tt => .ff
  | true, .ff => .ff
  | false, .ff => .tt
  | true, .atom p => .atom p
  | false, .atom p => .natom p
  | pol, .neg φ => toNNFPol (!pol) φ
  | true, .and φ ψ => .and (toNNFPol true φ) (toNNFPol true ψ)
  | false, .and φ ψ => .or (toNNFPol false φ) (toNNFPol false ψ)
  | true, .or φ ψ => .or (toNNFPol true φ) (toNNFPol true ψ)
  | false, .or φ ψ => .and (toNNFPol false φ) (toNNFPol false ψ)
  | true, .ex φ => .ex (toNNFPol true φ)
  | false, .ex φ => .ax (toNNFPol false φ)
  | true, .ax φ => .ax (toNNFPol true φ)
  | false, .ax φ => .ex (toNNFPol false φ)
  | true, .ef φ => .ef (toNNFPol true φ)
  | false, .ef φ => .ag (toNNFPol false φ)
  | true, .af φ => .af (toNNFPol true φ)
  | false, .af φ => .eg (toNNFPol false φ)
  | true, .eg φ => .eg (toNNFPol true φ)
  | false, .eg φ => .af (toNNFPol false φ)
  | true, .ag φ => .ag (toNNFPol true φ)
  | false, .ag φ => .ef (toNNFPol false φ)
  | true, .eu φ ψ => .eu (toNNFPol true φ) (toNNFPol true ψ)
  | false, .eu φ ψ => .ar (toNNFPol false φ) (toNNFPol false ψ)
  | true, .au φ ψ => .au (toNNFPol true φ) (toNNFPol true ψ)
  | false, .au φ ψ => .er (toNNFPol false φ) (toNNFPol false ψ)
  | true, .er φ ψ => .er (toNNFPol true φ) (toNNFPol true ψ)
  | false, .er φ ψ => .au (toNNFPol false φ) (toNNFPol false ψ)
  | true, .ar φ ψ => .ar (toNNFPol true φ) (toNNFPol true ψ)
  | false, .ar φ ψ => .eu (toNNFPol false φ) (toNNFPol false ψ)

/-- Positive Normal Form of a `CTLFormula`. -/
def toNNF {AP : Type} (φ : CTLFormula AP) : CTLNNF AP :=
  toNNFPol true φ

/-- Negation pushdown never increases formula size. -/
theorem nnfSize_toNNFPol_le {AP : Type} (φ : CTLFormula AP) :
    ∀ pol : Bool, (toNNFPol pol φ).nnfSize ≤ φ.formulaSize := by
  induction φ with
  | tt => intro pol; cases pol <;> simp [toNNFPol, CTLNNF.nnfSize, CTLFormula.formulaSize]
  | ff => intro pol; cases pol <;> simp [toNNFPol, CTLNNF.nnfSize, CTLFormula.formulaSize]
  | atom p => intro pol; cases pol <;> simp [toNNFPol, CTLNNF.nnfSize, CTLFormula.formulaSize]
  | neg φ ih =>
    intro pol
    have h := ih (!pol)
    simp only [toNNFPol, CTLFormula.formulaSize]
    omega
  | and φ ψ ihφ ihψ =>
    intro pol
    have h1 := ihφ pol; have h2 := ihψ pol
    cases pol <;> simp only [toNNFPol, CTLNNF.nnfSize, CTLFormula.formulaSize] <;> omega
  | or φ ψ ihφ ihψ =>
    intro pol
    have h1 := ihφ pol; have h2 := ihψ pol
    cases pol <;> simp only [toNNFPol, CTLNNF.nnfSize, CTLFormula.formulaSize] <;> omega
  | ex φ ih =>
    intro pol; have h := ih pol
    cases pol <;> simp only [toNNFPol, CTLNNF.nnfSize, CTLFormula.formulaSize] <;> omega
  | ax φ ih =>
    intro pol; have h := ih pol
    cases pol <;> simp only [toNNFPol, CTLNNF.nnfSize, CTLFormula.formulaSize] <;> omega
  | ef φ ih =>
    intro pol; have h := ih pol
    cases pol <;> simp only [toNNFPol, CTLNNF.nnfSize, CTLFormula.formulaSize] <;> omega
  | af φ ih =>
    intro pol; have h := ih pol
    cases pol <;> simp only [toNNFPol, CTLNNF.nnfSize, CTLFormula.formulaSize] <;> omega
  | eg φ ih =>
    intro pol; have h := ih pol
    cases pol <;> simp only [toNNFPol, CTLNNF.nnfSize, CTLFormula.formulaSize] <;> omega
  | ag φ ih =>
    intro pol; have h := ih pol
    cases pol <;> simp only [toNNFPol, CTLNNF.nnfSize, CTLFormula.formulaSize] <;> omega
  | eu φ ψ ihφ ihψ =>
    intro pol; have h1 := ihφ pol; have h2 := ihψ pol
    cases pol <;> simp only [toNNFPol, CTLNNF.nnfSize, CTLFormula.formulaSize] <;> omega
  | au φ ψ ihφ ihψ =>
    intro pol; have h1 := ihφ pol; have h2 := ihψ pol
    cases pol <;> simp only [toNNFPol, CTLNNF.nnfSize, CTLFormula.formulaSize] <;> omega
  | er φ ψ ihφ ihψ =>
    intro pol; have h1 := ihφ pol; have h2 := ihψ pol
    cases pol <;> simp only [toNNFPol, CTLNNF.nnfSize, CTLFormula.formulaSize] <;> omega
  | ar φ ψ ihφ ihψ =>
    intro pol; have h1 := ihφ pol; have h2 := ihψ pol
    cases pol <;> simp only [toNNFPol, CTLNNF.nnfSize, CTLFormula.formulaSize] <;> omega

/-- Positive Normal Form has size at most the original formula's size. -/
theorem nnfSize_toNNF_le {AP : Type} (φ : CTLFormula AP) :
    (toNNF φ).nnfSize ≤ φ.formulaSize :=
  nnfSize_toNNFPol_le φ true

/-- Exact semantic preservation of polarity-threaded NNF conversion (`toNNFPol`). -/
theorem evalCTLNNF_toNNFPol {AP : Type} (K : KripkeStruct AP) (φ : CTLFormula AP) :
    ∀ (pol : Bool) (s : Fin K.numStates),
      evalCTLNNF K s (toNNFPol pol φ) ↔ (if pol then evalCTL K s φ else ¬ evalCTL K s φ) := by
  induction φ with
  | tt => intro pol s; cases pol <;> simp [toNNFPol, evalCTLNNF, evalCTL]
  | ff => intro pol s; cases pol <;> simp [toNNFPol, evalCTLNNF, evalCTL]
  | atom p =>
    intro pol s
    cases pol with
    | true => simp [toNNFPol, evalCTLNNF, evalCTL]
    | false =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, Bool.false_eq_true, ↓reduceIte]
      cases K.label s p <;> simp
  | neg φ ih =>
    intro pol s
    cases pol with
    | true => simpa [toNNFPol, evalCTL] using ih false s
    | false =>
      have h := ih true s
      simp only [toNNFPol, evalCTL, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h ⊢
      rw [h]
      exact Classical.not_not.symm
  | and φ ψ ihφ ihψ =>
    intro pol s
    cases pol with
    | true =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, ↓reduceIte, ihφ true s, ihψ true s]
    | false =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, Bool.false_eq_true, ↓reduceIte,
        ihφ false s, ihψ false s]
      exact not_and_or.symm
  | or φ ψ ihφ ihψ =>
    intro pol s
    cases pol with
    | true =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, ↓reduceIte, ihφ true s, ihψ true s]
    | false =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, Bool.false_eq_true, ↓reduceIte,
        ihφ false s, ihψ false s]
      exact not_or.symm
  | ex φ ih =>
    intro pol s
    cases pol with
    | true =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, ↓reduceIte]
      exact exists_congr fun s' => and_congr_right fun _ => by simpa using ih true s'
    | false =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hall ⟨s', hs', hφ⟩
        exact (ih false s').mp (hall s' hs') hφ
      · intro hnot s' hs'
        exact (ih false s').mpr fun hφ => hnot ⟨s', hs', hφ⟩
  | ax φ ih =>
    intro pol s
    cases pol with
    | true =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, ↓reduceIte]
      exact forall_congr' fun s' => imp_congr_right fun _ => by simpa using ih true s'
    | false =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨s', hs', hφ⟩ hall
        exact (ih false s').mp hφ (hall s' hs')
      · intro hnot
        by_contra hnone
        apply hnot
        intro s' hs'
        by_contra hneg
        exact hnone ⟨s', hs', (ih false s').mpr hneg⟩
  | ef φ ih =>
    intro pol s
    cases pol with
    | true =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, ↓reduceIte]
      exact exists_congr fun π => and_congr_right fun _ =>
        exists_congr fun i => by simpa using ih true (π i)
    | false =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hall ⟨π, hπ, i, hφ⟩
        exact (ih false (π i)).mp (hall π hπ i) hφ
      · intro hnot π hπ i
        exact (ih false (π i)).mpr fun hφ => hnot ⟨π, hπ, i, hφ⟩
  | af φ ih =>
    intro pol s
    cases pol with
    | true =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, ↓reduceIte]
      exact forall_congr' fun π => imp_congr_right fun _ =>
        exists_congr fun i => by simpa using ih true (π i)
    | false =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨π, hπ, hall⟩ haf
        obtain ⟨i, hi⟩ := haf π hπ
        exact (ih false (π i)).mp (hall i) hi
      · intro hnot
        by_contra hnone
        apply hnot
        intro π hπ
        by_contra hno_i
        apply hnone
        refine ⟨π, hπ, fun i => (ih false (π i)).mpr fun hi => hno_i ⟨i, hi⟩⟩
  | eg φ ih =>
    intro pol s
    cases pol with
    | true =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, ↓reduceIte]
      exact exists_congr fun π => and_congr_right fun _ =>
        forall_congr' fun i => by simpa using ih true (π i)
    | false =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro haf ⟨π, hπ, hall⟩
        obtain ⟨i, hi⟩ := haf π hπ
        exact (ih false (π i)).mp hi (hall i)
      · intro hnot π hπ
        by_contra hnone
        apply hnot
        refine ⟨π, hπ, fun i => ?_⟩
        by_contra hneg
        exact hnone ⟨i, (ih false (π i)).mpr hneg⟩
  | ag φ ih =>
    intro pol s
    cases pol with
    | true =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, ↓reduceIte]
      exact forall_congr' fun π => imp_congr_right fun _ =>
        forall_congr' fun i => by simpa using ih true (π i)
    | false =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨π, hπ, i, hi⟩ hag
        exact (ih false (π i)).mp hi (hag π hπ i)
      · intro hnot
        by_contra hnone
        apply hnot
        intro π hπ i
        by_contra hneg
        exact hnone ⟨π, hπ, i, (ih false (π i)).mpr hneg⟩
  | eu φ ψ ihφ ihψ =>
    intro pol s
    cases pol with
    | true =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, ↓reduceIte]
      refine exists_congr fun π => and_congr_right fun _ => exists_congr fun i =>
        and_congr (by simpa using ihψ true (π i))
          (forall_congr' fun j => imp_congr_right fun _ => by simpa using ihφ true (π j))
    | false =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro har ⟨π, hπ, i, hψ, hφ⟩
        rcases har π hπ i with hψf | ⟨j, hji, hφf⟩
        · exact (ihψ false (π i)).mp hψf hψ
        · exact (ihφ false (π j)).mp hφf (hφ j hji)
      · intro hnot π hπ i
        by_cases hψ : evalCTL K (π i) ψ
        · right
          by_contra hno_j
          apply hnot
          refine ⟨π, hπ, i, hψ, fun j hji => ?_⟩
          by_contra hφj
          exact hno_j ⟨j, hji, (ihφ false (π j)).mpr hφj⟩
        · left
          exact (ihψ false (π i)).mpr hψ
  | au φ ψ ihφ ihψ =>
    intro pol s
    cases pol with
    | true =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, ↓reduceIte]
      refine forall_congr' fun π => imp_congr_right fun _ => exists_congr fun i =>
        and_congr (by simpa using ihψ true (π i))
          (forall_congr' fun j => imp_congr_right fun _ => by simpa using ihφ true (π j))
    | false =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨π, hπ, hrel⟩ hau
        obtain ⟨i, hψ, hφ⟩ := hau π hπ
        rcases hrel i with hψf | ⟨j, hji, hφf⟩
        · exact (ihψ false (π i)).mp hψf hψ
        · exact (ihφ false (π j)).mp hφf (hφ j hji)
      · intro hnot
        by_contra hnone
        apply hnot
        intro π hπ
        by_contra hno_u
        apply hnone
        refine ⟨π, hπ, fun i => ?_⟩
        by_cases hψ : evalCTL K (π i) ψ
        · right
          by_contra hno_j
          apply hno_u
          refine ⟨i, hψ, fun j hji => ?_⟩
          by_contra hφj
          exact hno_j ⟨j, hji, (ihφ false (π j)).mpr hφj⟩
        · left
          exact (ihψ false (π i)).mpr hψ
  | er φ ψ ihφ ihψ =>
    intro pol s
    cases pol with
    | true =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, ↓reduceIte]
      refine exists_congr fun π => and_congr_right fun _ => forall_congr' fun i =>
        or_congr (by simpa using ihψ true (π i))
          (exists_congr fun j => and_congr_right fun _ => by simpa using ihφ true (π j))
    | false =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hau ⟨π, hπ, hrel⟩
        obtain ⟨i, hψf, hφf⟩ := hau π hπ
        rcases hrel i with hψ | ⟨j, hji, hφ⟩
        · exact (ihψ false (π i)).mp hψf hψ
        · exact (ihφ false (π j)).mp (hφf j hji) hφ
      · intro hnot π hπ
        by_contra hno_u
        apply hnot
        refine ⟨π, hπ, fun i => ?_⟩
        by_cases hψ : evalCTL K (π i) ψ
        · exact Or.inl hψ
        · right
          by_contra hno_j
          apply hno_u
          refine ⟨i, (ihψ false (π i)).mpr hψ, fun j hji => ?_⟩
          exact (ihφ false (π j)).mpr fun hφ => hno_j ⟨j, hji, hφ⟩
  | ar φ ψ ihφ ihψ =>
    intro pol s
    cases pol with
    | true =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, ↓reduceIte]
      refine forall_congr' fun π => imp_congr_right fun _ => forall_congr' fun i =>
        or_congr (by simpa using ihψ true (π i))
          (exists_congr fun j => and_congr_right fun _ => by simpa using ihφ true (π j))
    | false =>
      simp only [toNNFPol, evalCTLNNF, evalCTL, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨π, hπ, i, hψf, hφf⟩ har
        rcases har π hπ i with hψ | ⟨j, hji, hφ⟩
        · exact (ihψ false (π i)).mp hψf hψ
        · exact (ihφ false (π j)).mp (hφf j hji) hφ
      · intro hnot
        by_contra hnone
        apply hnot
        intro π hπ i
        by_cases hψ : evalCTL K (π i) ψ
        · exact Or.inl hψ
        · right
          by_contra hno_j
          apply hnone
          refine ⟨π, hπ, i, (ihψ false (π i)).mpr hψ, fun j hji => ?_⟩
          exact (ihφ false (π j)).mpr fun hφ => hno_j ⟨j, hji, hφ⟩

/-- Positive Normal Form preserves exact branching-time CTL semantics. -/
theorem evalCTLNNF_toNNF {AP : Type} (K : KripkeStruct AP) (s : Fin K.numStates)
    (φ : CTLFormula AP) :
    evalCTLNNF K s (toNNF φ) ↔ evalCTL K s φ := by
  simpa [toNNF] using evalCTLNNF_toNNFPol K φ true s

/-! ## Section 3: Linear-Size `CTL → WATA` Construction (KVW00 Section 4.1) -/

private theorem liftLeft1_val_lt {n : Nat} (q : Fin n) : (liftLeft1 q).val < n := q.isLt

private theorem liftBinLeft_val_lt {n m : Nat} (q : Fin n) :
    (liftBinLeft (m := m) q).val < n + m := Nat.lt_add_right m q.isLt

private theorem liftBinRight_val_lt {n m : Nat} (q : Fin m) :
    (liftBinRight (n := n) q).val < n + m := Nat.add_lt_add_left q.isLt n

/-- Constructive linear-size translation from a Positive Normal Form CTL formula `φ` into a
very-weak alternating tree automaton with exactly `φ.nnfSize` states:
- Boolean connectives and `EX`/`AX` add 1 non-recursive top state;
- `EF`, `AF`, `EU`, `AU` add 1 **rejecting** (least-fixpoint) self-looping top stratum;
- `EG`, `AG`, `ER`, `AR` add 1 **accepting** (greatest-fixpoint) self-looping top stratum. -/
def ctlNNFToWATA {AP : Type} : CTLNNF AP → WATA AP
  | .tt =>
    WATA.single false (fun _ => .tt) (fun _ => trivial)
  | .ff =>
    WATA.single false (fun _ => .ff) (fun _ => trivial)
  | .atom p =>
    WATA.single false (fun σ => if σ p then .tt else .ff)
      (fun σ => by cases σ p <;> trivial)
  | .natom p =>
    WATA.single false (fun σ => if σ p then .ff else .tt)
      (fun σ => by cases σ p <;> trivial)
  | .and φ ψ =>
    let A := ctlNNFToWATA φ
    let B := ctlNNFToWATA ψ
    A.addTopBinary B false
      (fun _ => .and (.var (.here (liftBinLeft A.init))) (.var (.here (liftBinRight B.init))))
      (fun _ => ⟨liftBinLeft_val_lt A.init, liftBinRight_val_lt B.init⟩)
  | .or φ ψ =>
    let A := ctlNNFToWATA φ
    let B := ctlNNFToWATA ψ
    A.addTopBinary B false
      (fun _ => .or (.var (.here (liftBinLeft A.init))) (.var (.here (liftBinRight B.init))))
      (fun _ => ⟨liftBinLeft_val_lt A.init, liftBinRight_val_lt B.init⟩)
  | .ex φ =>
    let A := ctlNNFToWATA φ
    A.addTopUnary false
      (fun _ => .var (.diamond (liftLeft1 A.init)))
      (fun _ => trivial)
  | .ax φ =>
    let A := ctlNNFToWATA φ
    A.addTopUnary false
      (fun _ => .var (.box (liftLeft1 A.init)))
      (fun _ => trivial)
  | .ef φ =>
    let A := ctlNNFToWATA φ
    A.addTopUnary false
      (fun _ => .or (.var (.here (liftLeft1 A.init))) (.var (.diamond (topState1 A.numStates))))
      (fun _ => ⟨liftLeft1_val_lt A.init, trivial⟩)
  | .af φ =>
    let A := ctlNNFToWATA φ
    A.addTopUnary false
      (fun _ => .or (.var (.here (liftLeft1 A.init))) (.var (.box (topState1 A.numStates))))
      (fun _ => ⟨liftLeft1_val_lt A.init, trivial⟩)
  | .eg φ =>
    let A := ctlNNFToWATA φ
    A.addTopUnary true
      (fun _ => .and (.var (.here (liftLeft1 A.init))) (.var (.diamond (topState1 A.numStates))))
      (fun _ => ⟨liftLeft1_val_lt A.init, trivial⟩)
  | .ag φ =>
    let A := ctlNNFToWATA φ
    A.addTopUnary true
      (fun _ => .and (.var (.here (liftLeft1 A.init))) (.var (.box (topState1 A.numStates))))
      (fun _ => ⟨liftLeft1_val_lt A.init, trivial⟩)
  | .eu φ ψ =>
    let A := ctlNNFToWATA φ
    let B := ctlNNFToWATA ψ
    A.addTopBinary B false
      (fun _ =>
        .or (.var (.here (liftBinRight B.init)))
          (.and (.var (.here (liftBinLeft A.init)))
            (.var (.diamond (topStateBin A.numStates B.numStates)))))
      (fun _ => ⟨liftBinRight_val_lt B.init, ⟨liftBinLeft_val_lt A.init, trivial⟩⟩)
  | .au φ ψ =>
    let A := ctlNNFToWATA φ
    let B := ctlNNFToWATA ψ
    A.addTopBinary B false
      (fun _ =>
        .or (.var (.here (liftBinRight B.init)))
          (.and (.var (.here (liftBinLeft A.init)))
            (.var (.box (topStateBin A.numStates B.numStates)))))
      (fun _ => ⟨liftBinRight_val_lt B.init, ⟨liftBinLeft_val_lt A.init, trivial⟩⟩)
  | .er φ ψ =>
    let A := ctlNNFToWATA φ
    let B := ctlNNFToWATA ψ
    A.addTopBinary B true
      (fun _ =>
        .and (.var (.here (liftBinRight B.init)))
          (.or (.var (.here (liftBinLeft A.init)))
            (.var (.diamond (topStateBin A.numStates B.numStates)))))
      (fun _ => ⟨liftBinRight_val_lt B.init, ⟨liftBinLeft_val_lt A.init, trivial⟩⟩)
  | .ar φ ψ =>
    let A := ctlNNFToWATA φ
    let B := ctlNNFToWATA ψ
    A.addTopBinary B true
      (fun _ =>
        .and (.var (.here (liftBinRight B.init)))
          (.or (.var (.here (liftBinLeft A.init)))
            (.var (.box (topStateBin A.numStates B.numStates)))))
      (fun _ => ⟨liftBinRight_val_lt B.init, ⟨liftBinLeft_val_lt A.init, trivial⟩⟩)

/-- Full constructive `CTL → WATA` compiler composing `toNNF` with `ctlNNFToWATA`. -/
def ctlToWATA {AP : Type} (φ : CTLFormula AP) : WATA AP :=
  ctlNNFToWATA (toNNF φ)

/-- Exact state count of `ctlNNFToWATA`: literally equal to the subformula count `φ.nnfSize`. -/
theorem ctlNNFToWATA_numStates {AP : Type} (φ : CTLNNF AP) :
    (ctlNNFToWATA φ).numStates = φ.nnfSize := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | atom _ => rfl
  | natom _ => rfl
  | and φ ψ ihφ ihψ =>
    simp only [ctlNNFToWATA, WATA.addTopBinary, CTLNNF.nnfSize, ihφ, ihψ]; omega
  | or φ ψ ihφ ihψ =>
    simp only [ctlNNFToWATA, WATA.addTopBinary, CTLNNF.nnfSize, ihφ, ihψ]; omega
  | ex φ ih =>
    simp only [ctlNNFToWATA, WATA.addTopUnary, CTLNNF.nnfSize, ih]; omega
  | ax φ ih =>
    simp only [ctlNNFToWATA, WATA.addTopUnary, CTLNNF.nnfSize, ih]; omega
  | ef φ ih =>
    simp only [ctlNNFToWATA, WATA.addTopUnary, CTLNNF.nnfSize, ih]; omega
  | af φ ih =>
    simp only [ctlNNFToWATA, WATA.addTopUnary, CTLNNF.nnfSize, ih]; omega
  | eg φ ih =>
    simp only [ctlNNFToWATA, WATA.addTopUnary, CTLNNF.nnfSize, ih]; omega
  | ag φ ih =>
    simp only [ctlNNFToWATA, WATA.addTopUnary, CTLNNF.nnfSize, ih]; omega
  | eu φ ψ ihφ ihψ =>
    simp only [ctlNNFToWATA, WATA.addTopBinary, CTLNNF.nnfSize, ihφ, ihψ]; omega
  | au φ ψ ihφ ihψ =>
    simp only [ctlNNFToWATA, WATA.addTopBinary, CTLNNF.nnfSize, ihφ, ihψ]; omega
  | er φ ψ ihφ ihψ =>
    simp only [ctlNNFToWATA, WATA.addTopBinary, CTLNNF.nnfSize, ihφ, ihψ]; omega
  | ar φ ψ ihφ ihψ =>
    simp only [ctlNNFToWATA, WATA.addTopBinary, CTLNNF.nnfSize, ihφ, ihψ]; omega

/-- **Linear-size bound for `ctlToWATA` (KVW00 Theorem 4.1):** the compiled WATA has at most
`φ.formulaSize` states. -/
theorem ctlToWATA_numStates_le {AP : Type} (φ : CTLFormula AP) :
    (ctlToWATA φ).numStates ≤ φ.formulaSize := by
  rw [ctlToWATA, ctlNNFToWATA_numStates]
  exact nnfSize_toNNF_le φ

/-- `ctlNNFToWATA φ` satisfies the strict singleton-stratum (very-weak) invariant. -/
theorem ctlNNFToWATA_veryWeak {AP : Type} (φ : CTLNNF AP) :
    (ctlNNFToWATA φ).IsVeryWeak := by
  induction φ with
  | tt => dsimp only [ctlNNFToWATA]; exact WATA.isVeryWeak_single
  | ff => dsimp only [ctlNNFToWATA]; exact WATA.isVeryWeak_single
  | atom _ => dsimp only [ctlNNFToWATA]; exact WATA.isVeryWeak_single
  | natom _ => dsimp only [ctlNNFToWATA]; exact WATA.isVeryWeak_single
  | and _ _ ih1 ih2 => dsimp only [ctlNNFToWATA]; exact WATA.isVeryWeak_addTopBinary ih1 ih2
  | or _ _ ih1 ih2 => dsimp only [ctlNNFToWATA]; exact WATA.isVeryWeak_addTopBinary ih1 ih2
  | ex _ ih => dsimp only [ctlNNFToWATA]; exact WATA.isVeryWeak_addTopUnary ih
  | ax _ ih => dsimp only [ctlNNFToWATA]; exact WATA.isVeryWeak_addTopUnary ih
  | ef _ ih => dsimp only [ctlNNFToWATA]; exact WATA.isVeryWeak_addTopUnary ih
  | af _ ih => dsimp only [ctlNNFToWATA]; exact WATA.isVeryWeak_addTopUnary ih
  | eg _ ih => dsimp only [ctlNNFToWATA]; exact WATA.isVeryWeak_addTopUnary ih
  | ag _ ih => dsimp only [ctlNNFToWATA]; exact WATA.isVeryWeak_addTopUnary ih
  | eu _ _ ih1 ih2 => dsimp only [ctlNNFToWATA]; exact WATA.isVeryWeak_addTopBinary ih1 ih2
  | au _ _ ih1 ih2 => dsimp only [ctlNNFToWATA]; exact WATA.isVeryWeak_addTopBinary ih1 ih2
  | er _ _ ih1 ih2 => dsimp only [ctlNNFToWATA]; exact WATA.isVeryWeak_addTopBinary ih1 ih2
  | ar _ _ ih1 ih2 => dsimp only [ctlNNFToWATA]; exact WATA.isVeryWeak_addTopBinary ih1 ih2

/-- `ctlToWATA φ` is very weak (every stratum is a singleton). -/
theorem ctlToWATA_veryWeak {AP : Type} (φ : CTLFormula AP) :
    (ctlToWATA φ).IsVeryWeak :=
  ctlNNFToWATA_veryWeak (toNNF φ)

/-- The initial stratum of `ctlNNFToWATA (.eu φ ψ)` is rejecting (least fixpoint). -/
theorem ctlNNFToWATA_eu_rejecting {AP : Type} (φ ψ : CTLNNF AP) :
    (ctlNNFToWATA (.eu φ ψ)).accepting (ctlNNFToWATA (.eu φ ψ)).init = false := by
  simp [ctlNNFToWATA, WATA.addTopBinary, topStateBin]

/-- The initial stratum of `ctlNNFToWATA (.af φ)` is rejecting (least fixpoint). -/
theorem ctlNNFToWATA_af_rejecting {AP : Type} (φ : CTLNNF AP) :
    (ctlNNFToWATA (.af φ)).accepting (ctlNNFToWATA (.af φ)).init = false := by
  simp [ctlNNFToWATA, WATA.addTopUnary, topState1]

/-- The initial stratum of `ctlNNFToWATA (.eg φ)` is accepting (greatest fixpoint). -/
theorem ctlNNFToWATA_eg_accepting {AP : Type} (φ : CTLNNF AP) :
    (ctlNNFToWATA (.eg φ)).accepting (ctlNNFToWATA (.eg φ)).init = true := by
  simp [ctlNNFToWATA, WATA.addTopUnary, topState1]

/-- The initial stratum of `ctlNNFToWATA (.ag φ)` is accepting (greatest fixpoint). -/
theorem ctlNNFToWATA_ag_accepting {AP : Type} (φ : CTLNNF AP) :
    (ctlNNFToWATA (.ag φ)).accepting (ctlNNFToWATA (.ag φ)).init = true := by
  simp [ctlNNFToWATA, WATA.addTopUnary, topState1]

/-- The initial stratum of `ctlNNFToWATA (.ar φ ψ)` is accepting (greatest fixpoint). -/
theorem ctlNNFToWATA_ar_accepting {AP : Type} (φ ψ : CTLNNF AP) :
    (ctlNNFToWATA (.ar φ ψ)).accepting (ctlNNFToWATA (.ar φ ψ)).init = true := by
  simp [ctlNNFToWATA, WATA.addTopBinary, topStateBin]

/-! ## Section 4: Exact Semantic Equivalence (`ctlToWATA_correct`) -/

/-- Helper: `liftLeft1 q ≠ topState1 n`. -/
private theorem liftLeft1_ne_top {n : Nat} (q : Fin n) : liftLeft1 q ≠ topState1 n := by
  intro h
  have hv : q.val = n := congrArg Fin.val h
  omega

/-- Helper: `liftBinLeft q ≠ topStateBin n m`. -/
private theorem liftBinLeft_ne_top {n m : Nat} (q : Fin n) :
    liftBinLeft (m := m) q ≠ topStateBin n m := by
  intro h
  have hv : q.val = n + m := congrArg Fin.val h
  omega

/-- Helper: `liftBinRight q ≠ topStateBin n m`. -/
private theorem liftBinRight_ne_top {n m : Nat} (q : Fin m) :
    liftBinRight (n := n) q ≠ topStateBin n m := by
  intro h
  have hv : n + q.val = n + m := congrArg Fin.val h
  omega

/-- **Exact semantic equivalence for `CTLNNF` (`ctlNNFToWATA_correct`):**
For every finite serial Kripke structure `K`, state `s`, and `CTLNNF` formula `φ`, `φ` holds at
`(K, s)` under infinite-path CTL semantics if and only if `ctlNNFToWATA φ` accepts `(K, s)`. -/
theorem ctlNNFToWATA_correct {AP : Type} (K : KripkeStruct AP) (φ : CTLNNF AP) :
    ∀ s : Fin K.numStates, evalCTLNNF K s φ ↔ (ctlNNFToWATA φ).Accepts K s := by
  induction φ with
  | tt =>
    intro s
    rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
    simp [evalCTLNNF, ctlNNFToWATA, WATA.single, StepSat, PosBool.Sat]
  | ff =>
    intro s
    rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
    simp [evalCTLNNF, ctlNNFToWATA, WATA.single, StepSat, PosBool.Sat]
  | atom p =>
    intro s
    rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
    cases h : K.label s p <;>
      simp [evalCTLNNF, ctlNNFToWATA, WATA.single, StepSat, PosBool.Sat, h]
  | natom p =>
    intro s
    rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
    cases h : K.label s p <;>
      simp [evalCTLNNF, ctlNNFToWATA, WATA.single, StepSat, PosBool.Sat, h]
  | and φ ψ ihφ ihψ =>
    intro s
    rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
    have hL : (ctlNNFToWATA (.and φ ψ)).AcceptsFrom K
        (liftBinLeft (m := (ctlNNFToWATA ψ).numStates) (ctlNNFToWATA φ).init) s ↔
        (ctlNNFToWATA φ).Accepts K s := by
      dsimp only [ctlNNFToWATA]
      exact WATA.addTopBinary_acceptsFrom_left (ctlNNFToWATA φ) (ctlNNFToWATA ψ) K
        (ctlNNFToWATA φ).init s
    have hR : (ctlNNFToWATA (.and φ ψ)).AcceptsFrom K
        (liftBinRight (n := (ctlNNFToWATA φ).numStates) (ctlNNFToWATA ψ).init) s ↔
        (ctlNNFToWATA ψ).Accepts K s := by
      dsimp only [ctlNNFToWATA]
      exact WATA.addTopBinary_acceptsFrom_right _ _ K _ _
    have hn1 : ¬ ((ctlNNFToWATA φ).numStates + (ctlNNFToWATA ψ).numStates <
        (ctlNNFToWATA φ).numStates) := by omega
    simp only [evalCTLNNF, ctlNNFToWATA, WATA.addTopBinary, topStateBin, hn1, Nat.lt_irrefl,
      ↓reduceDIte, StepSat, PosBool.Sat] at hL hR ⊢
    rw [hL, hR, ihφ s, ihψ s]
  | or φ ψ ihφ ihψ =>
    intro s
    rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
    have hL : (ctlNNFToWATA (.or φ ψ)).AcceptsFrom K
        (liftBinLeft (m := (ctlNNFToWATA ψ).numStates) (ctlNNFToWATA φ).init) s ↔
        (ctlNNFToWATA φ).Accepts K s := by
      dsimp only [ctlNNFToWATA]
      exact WATA.addTopBinary_acceptsFrom_left _ _ K _ _
    have hR : (ctlNNFToWATA (.or φ ψ)).AcceptsFrom K
        (liftBinRight (n := (ctlNNFToWATA φ).numStates) (ctlNNFToWATA ψ).init) s ↔
        (ctlNNFToWATA ψ).Accepts K s := by
      dsimp only [ctlNNFToWATA]
      exact WATA.addTopBinary_acceptsFrom_right _ _ K _ _
    have hn1 : ¬ ((ctlNNFToWATA φ).numStates + (ctlNNFToWATA ψ).numStates <
        (ctlNNFToWATA φ).numStates) := by omega
    simp only [evalCTLNNF, ctlNNFToWATA, WATA.addTopBinary, topStateBin, hn1, Nat.lt_irrefl,
      ↓reduceDIte, StepSat, PosBool.Sat] at hL hR ⊢
    rw [hL, hR, ihφ s, ihψ s]
  | ex φ ih =>
    intro s
    rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
    have hL : ∀ s', (ctlNNFToWATA (.ex φ)).AcceptsFrom K
        (liftLeft1 (ctlNNFToWATA φ).init) s' ↔ (ctlNNFToWATA φ).Accepts K s' :=
      fun s' => by dsimp only [ctlNNFToWATA]; exact WATA.addTopUnary_acceptsFrom_left _ K _ _
    simp only [evalCTLNNF, ctlNNFToWATA, WATA.addTopUnary, topState1, Nat.lt_irrefl,
      ↓reduceDIte, StepSat, PosBool.Sat] at hL ⊢
    exact exists_congr fun s' => and_congr_right fun _ => by rw [hL s', ih s']
  | ax φ ih =>
    intro s
    rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
    have hL : ∀ s', (ctlNNFToWATA (.ax φ)).AcceptsFrom K
        (liftLeft1 (ctlNNFToWATA φ).init) s' ↔ (ctlNNFToWATA φ).Accepts K s' :=
      fun s' => by dsimp only [ctlNNFToWATA]; exact WATA.addTopUnary_acceptsFrom_left _ K _ _
    simp only [evalCTLNNF, ctlNNFToWATA, WATA.addTopUnary, topState1, Nat.lt_irrefl,
      ↓reduceDIte, StepSat, PosBool.Sat] at hL ⊢
    exact forall_congr' fun s' => imp_congr_right fun _ => by rw [hL s', ih s']
  | ef φ ih =>
    let B := ctlNNFToWATA (.ef φ)
    have hL : ∀ u, B.AcceptsFrom K (liftLeft1 (ctlNNFToWATA φ).init) u ↔ evalCTLNNF K u φ := by
      intro u
      have h1 : B.AcceptsFrom K (liftLeft1 (ctlNNFToWATA φ).init) u ↔
          (ctlNNFToWATA φ).Accepts K u := by
        dsimp only [B, ctlNNFToWATA]
        exact WATA.addTopUnary_acceptsFrom_left _ K _ _
      exact h1.trans (ih u).symm
    have hunfold : ∀ u, B.Accepts K u ↔
        evalCTLNNF K u φ ∨ ∃ u' ∈ K.succ u, B.Accepts K u' := by
      intro u
      rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
      have hdelta : B.delta B.init (K.label u) =
          .or (.var (.here (liftLeft1 (ctlNNFToWATA φ).init)))
            (.var (.diamond (topState1 (ctlNNFToWATA φ).numStates))) := by
        simp [B, ctlNNFToWATA, WATA.addTopUnary, topState1]
      rw [hdelta]
      simp only [StepSat, PosBool.Sat, hL u]
      rfl
    intro s
    constructor
    · rintro ⟨π, hπ, i, hi⟩
      have hreach : ∀ k u π', K.IsPath u π' → evalCTLNNF K (π' k) φ → B.Accepts K u := by
        intro k
        induction k with
        | zero =>
          intro u π' hπ' h0
          rw [hπ'.1] at h0
          exact (hunfold u).mpr (Or.inl h0)
        | succ k ihk =>
          intro u π' hπ' hk
          have h1 : π' 1 ∈ K.succ u := hπ'.1 ▸ hπ'.2 0
          exact (hunfold u).mpr (Or.inr ⟨π' 1, h1, ihk (π' 1) _ (K.isPath_shift hπ') hk⟩)
      exact hreach i s π hπ hi
    · intro hacc
      refine WATA.singleton_lfp_induction B K B.init
        (fun q hq => ctlNNFToWATA_veryWeak _ hq)
        (by
          have h1 : ¬ ((ctlNNFToWATA φ).maxRank + 1 ≤ (ctlNNFToWATA φ).maxRank) := by omega
          simp [B, ctlNNFToWATA, WATA.addTopUnary, topState1, h1])
        (fun u => evalCTLNNF K u (.ef φ))
        (fun u hstep => ?_) s hacc
      have hne : (liftLeft1 (ctlNNFToWATA φ).init : Fin B.numStates) ≠ B.init := liftLeft1_ne_top _
      have hdelta : B.delta B.init (K.label u) =
          .or (.var (.here (liftLeft1 (ctlNNFToWATA φ).init))) (.var (.diamond B.init)) := by
        simp [B, ctlNNFToWATA, WATA.addTopUnary, topState1]
      have hstep' : evalCTLNNF K u φ ∨ ∃ u' ∈ K.succ u, evalCTLNNF K u' (.ef φ) := by
        rw [hdelta] at hstep
        simp only [StepSat, PosBool.Sat, hL u] at hstep
        split_ifs at hstep with heq
        · exact absurd heq hne
        · simpa using hstep
      rcases hstep' with hφ | ⟨u', hu', π', hπ', i, hi⟩
      · obtain ⟨π, hπ⟩ := K.exists_path_from u
        exact ⟨π, hπ, 0, hπ.1.symm ▸ hφ⟩
      · exact ⟨_, K.isPath_cons hu' hπ', i + 1, hi⟩
  | af φ ih =>
    let B := ctlNNFToWATA (.af φ)
    have hL : ∀ u, B.AcceptsFrom K (liftLeft1 (ctlNNFToWATA φ).init) u ↔ evalCTLNNF K u φ := by
      intro u
      have h1 : B.AcceptsFrom K (liftLeft1 (ctlNNFToWATA φ).init) u ↔
          (ctlNNFToWATA φ).Accepts K u := by
        dsimp only [B, ctlNNFToWATA]
        exact WATA.addTopUnary_acceptsFrom_left _ K _ _
      exact h1.trans (ih u).symm
    have hunfold : ∀ u, B.Accepts K u ↔
        evalCTLNNF K u φ ∨ ∀ u' ∈ K.succ u, B.Accepts K u' := by
      intro u
      rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
      have hdelta : B.delta B.init (K.label u) =
          .or (.var (.here (liftLeft1 (ctlNNFToWATA φ).init)))
            (.var (.box (topState1 (ctlNNFToWATA φ).numStates))) := by
        simp [B, ctlNNFToWATA, WATA.addTopUnary, topState1]
      rw [hdelta]
      simp only [StepSat, PosBool.Sat, hL u]
      rfl
    intro s
    constructor
    · intro haf
      by_contra hnotacc
      have hstep_bad : ∀ u, ¬ B.Accepts K u →
          ¬ evalCTLNNF K u φ ∧ ∃ u' ∈ K.succ u, ¬ B.Accepts K u' := by
        intro u hu
        refine ⟨fun hφ => hu ((hunfold u).mpr (Or.inl hφ)), ?_⟩
        by_contra hno
        apply hu
        refine (hunfold u).mpr (Or.inr fun u' hu' => ?_)
        by_contra hbad
        exact hno ⟨u', hu', hbad⟩
      classical
      let nextBad : {u : Fin K.numStates // ¬ B.Accepts K u} →
          {u : Fin K.numStates // ¬ B.Accepts K u} :=
        fun cur =>
          let hex := (hstep_bad cur.val cur.prop).2
          ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
      let seq : Nat → {u : Fin K.numStates // ¬ B.Accepts K u} :=
        Nat.rec ⟨s, hnotacc⟩ (fun _ cur => nextBad cur)
      let π : Nat → Fin K.numStates := fun i => (seq i).val
      have hπ : K.IsPath s π :=
        ⟨rfl, fun i => (Classical.choose_spec (hstep_bad (seq i).val (seq i).prop).2).1⟩
      obtain ⟨i, hi⟩ := haf π hπ
      exact (hstep_bad (seq i).val (seq i).prop).1 hi
    · intro hacc
      refine WATA.singleton_lfp_induction B K B.init
        (fun q hq => ctlNNFToWATA_veryWeak _ hq)
        (by
          have h1 : ¬ ((ctlNNFToWATA φ).maxRank + 1 ≤ (ctlNNFToWATA φ).maxRank) := by omega
          simp [B, ctlNNFToWATA, WATA.addTopUnary, topState1, h1])
        (fun u => evalCTLNNF K u (.af φ))
        (fun u hstep => ?_) s hacc
      have hne : (liftLeft1 (ctlNNFToWATA φ).init : Fin B.numStates) ≠ B.init := liftLeft1_ne_top _
      have hdelta : B.delta B.init (K.label u) =
          .or (.var (.here (liftLeft1 (ctlNNFToWATA φ).init))) (.var (.box B.init)) := by
        simp [B, ctlNNFToWATA, WATA.addTopUnary, topState1]
      have hstep' : evalCTLNNF K u φ ∨ ∀ u' ∈ K.succ u, evalCTLNNF K u' (.af φ) := by
        rw [hdelta] at hstep
        simp only [StepSat, PosBool.Sat, hL u] at hstep
        split_ifs at hstep with heq
        · exact absurd heq hne
        · simpa using hstep
      intro π hπ
      rcases hstep' with hφ | hall
      · exact ⟨0, hπ.1.symm ▸ hφ⟩
      · have h1 : π 1 ∈ K.succ u := hπ.1 ▸ hπ.2 0
        obtain ⟨i, hi⟩ := hall (π 1) h1 _ (K.isPath_shift hπ)
        exact ⟨i + 1, hi⟩
  | eg φ ih =>
    let B := ctlNNFToWATA (.eg φ)
    have hL : ∀ u, B.AcceptsFrom K (liftLeft1 (ctlNNFToWATA φ).init) u ↔ evalCTLNNF K u φ := by
      intro u
      have h1 : B.AcceptsFrom K (liftLeft1 (ctlNNFToWATA φ).init) u ↔
          (ctlNNFToWATA φ).Accepts K u := by
        dsimp only [B, ctlNNFToWATA]
        exact WATA.addTopUnary_acceptsFrom_left _ K _ _
      exact h1.trans (ih u).symm
    have hunfold : ∀ u, B.Accepts K u ↔
        evalCTLNNF K u φ ∧ ∃ u' ∈ K.succ u, B.Accepts K u' := by
      intro u
      rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
      have hdelta : B.delta B.init (K.label u) =
          .and (.var (.here (liftLeft1 (ctlNNFToWATA φ).init)))
            (.var (.diamond (topState1 (ctlNNFToWATA φ).numStates))) := by
        simp [B, ctlNNFToWATA, WATA.addTopUnary, topState1]
      rw [hdelta]
      simp only [StepSat, PosBool.Sat, hL u]
      rfl
    intro s
    constructor
    · intro heg
      refine WATA.singleton_gfp_coinduction B K B.init
        (fun q hq => ctlNNFToWATA_veryWeak _ hq)
        (by
          have h1 : ¬ ((ctlNNFToWATA φ).maxRank + 1 ≤ (ctlNNFToWATA φ).maxRank) := by omega
          simp [B, ctlNNFToWATA, WATA.addTopUnary, topState1, h1])
        (fun u => evalCTLNNF K u (.eg φ))
        (fun u ⟨π, hπ, hall⟩ => ?_) s heg
      have hne : (liftLeft1 (ctlNNFToWATA φ).init : Fin B.numStates) ≠ B.init := liftLeft1_ne_top _
      have hdelta : B.delta B.init (K.label u) =
          .and (.var (.here (liftLeft1 (ctlNNFToWATA φ).init))) (.var (.diamond B.init)) := by
        simp [B, ctlNNFToWATA, WATA.addTopUnary, topState1]
      rw [hdelta]
      simp only [StepSat, PosBool.Sat, hL u, ↓reduceIte]
      split_ifs with heq
      · exact absurd heq hne
      exact ⟨hπ.1 ▸ hall 0, π 1, hπ.1 ▸ hπ.2 0, _, K.isPath_shift hπ, fun i => hall (i + 1)⟩
    · intro hacc
      classical
      let nextGood : {u : Fin K.numStates // B.Accepts K u} →
          {u : Fin K.numStates // B.Accepts K u} :=
        fun cur =>
          let hex := ((hunfold cur.val).mp cur.prop).2
          ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
      let seq : Nat → {u : Fin K.numStates // B.Accepts K u} :=
        Nat.rec ⟨s, hacc⟩ (fun _ cur => nextGood cur)
      let π : Nat → Fin K.numStates := fun i => (seq i).val
      refine ⟨π, ⟨rfl, fun i =>
        (Classical.choose_spec ((hunfold (seq i).val).mp (seq i).prop).2).1⟩, fun i => ?_⟩
      exact ((hunfold (seq i).val).mp (seq i).prop).1
  | ag φ ih =>
    let B := ctlNNFToWATA (.ag φ)
    have hL : ∀ u, B.AcceptsFrom K (liftLeft1 (ctlNNFToWATA φ).init) u ↔ evalCTLNNF K u φ := by
      intro u
      have h1 : B.AcceptsFrom K (liftLeft1 (ctlNNFToWATA φ).init) u ↔
          (ctlNNFToWATA φ).Accepts K u := by
        dsimp only [B, ctlNNFToWATA]
        exact WATA.addTopUnary_acceptsFrom_left _ K _ _
      exact h1.trans (ih u).symm
    have hunfold : ∀ u, B.Accepts K u ↔
        evalCTLNNF K u φ ∧ ∀ u' ∈ K.succ u, B.Accepts K u' := by
      intro u
      rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
      have hdelta : B.delta B.init (K.label u) =
          .and (.var (.here (liftLeft1 (ctlNNFToWATA φ).init)))
            (.var (.box (topState1 (ctlNNFToWATA φ).numStates))) := by
        simp [B, ctlNNFToWATA, WATA.addTopUnary, topState1]
      rw [hdelta]
      simp only [StepSat, PosBool.Sat, hL u]
      rfl
    intro s
    constructor
    · intro hag
      refine WATA.singleton_gfp_coinduction B K B.init
        (fun q hq => ctlNNFToWATA_veryWeak _ hq)
        (by
          have h1 : ¬ ((ctlNNFToWATA φ).maxRank + 1 ≤ (ctlNNFToWATA φ).maxRank) := by omega
          simp [B, ctlNNFToWATA, WATA.addTopUnary, topState1, h1])
        (fun u => evalCTLNNF K u (.ag φ))
        (fun u hu => ?_) s hag
      have hne : (liftLeft1 (ctlNNFToWATA φ).init : Fin B.numStates) ≠ B.init := liftLeft1_ne_top _
      have hdelta : B.delta B.init (K.label u) =
          .and (.var (.here (liftLeft1 (ctlNNFToWATA φ).init))) (.var (.box B.init)) := by
        simp [B, ctlNNFToWATA, WATA.addTopUnary, topState1]
      rw [hdelta]
      simp only [StepSat, PosBool.Sat, hL u, ↓reduceIte]
      split_ifs with heq
      · exact absurd heq hne
      refine ⟨?_, fun u' hu' π' hπ' i => hu _ (K.isPath_cons hu' hπ') (i + 1)⟩
      obtain ⟨π, hπ⟩ := K.exists_path_from u
      exact hπ.1 ▸ hu π hπ 0
    · intro hacc π hπ i
      have hall : ∀ k, B.Accepts K (π k) := by
        intro k
        induction k with
        | zero => exact hπ.1.symm ▸ hacc
        | succ k ihk => exact ((hunfold (π k)).mp ihk).2 (π (k + 1)) (hπ.2 k)
      exact ((hunfold (π i)).mp (hall i)).1
  | eu φ ψ ihφ ihψ =>
    let Aφ := ctlNNFToWATA φ
    let Aψ := ctlNNFToWATA ψ
    let B := ctlNNFToWATA (.eu φ ψ)
    have hL : ∀ u, B.AcceptsFrom K (liftBinLeft (m := Aψ.numStates) Aφ.init) u ↔
        evalCTLNNF K u φ := by
      intro u
      have h1 : B.AcceptsFrom K (liftBinLeft (m := Aψ.numStates) Aφ.init) u ↔ Aφ.Accepts K u := by
        dsimp only [B, ctlNNFToWATA]
        exact WATA.addTopBinary_acceptsFrom_left _ _ K _ _
      exact h1.trans (ihφ u).symm
    have hR : ∀ u, B.AcceptsFrom K (liftBinRight (n := Aφ.numStates) Aψ.init) u ↔
        evalCTLNNF K u ψ := by
      intro u
      have h1 : B.AcceptsFrom K (liftBinRight (n := Aφ.numStates) Aψ.init) u ↔ Aψ.Accepts K u := by
        dsimp only [B, ctlNNFToWATA]
        exact WATA.addTopBinary_acceptsFrom_right _ _ K _ _
      exact h1.trans (ihψ u).symm
    have hunfold : ∀ u, B.Accepts K u ↔
        evalCTLNNF K u ψ ∨ (evalCTLNNF K u φ ∧ ∃ u' ∈ K.succ u, B.Accepts K u') := by
      intro u
      rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
      have hn1 : ¬ (Aφ.numStates + Aψ.numStates < Aφ.numStates) := by omega
      change StepSat K u (fun p => B.AcceptsFrom K p.1 p.2)
          (if h1 : Aφ.numStates + Aψ.numStates < Aφ.numStates then _
           else if h2 : Aφ.numStates + Aψ.numStates < Aφ.numStates + Aψ.numStates then _
           else .or (.var (.here (liftBinRight Aψ.init)))
             (.and (.var (.here (liftBinLeft Aφ.init)))
               (.var (.diamond (topStateBin Aφ.numStates Aψ.numStates))))) ↔ _
      simp only [hn1, Nat.lt_irrefl, ↓reduceDIte, StepSat, PosBool.Sat, hL u, hR u]
      rfl
    intro s
    constructor
    · rintro ⟨π, hπ, i, hψ, hφ⟩
      have hreach : ∀ k u π', K.IsPath u π' →
          evalCTLNNF K (π' k) ψ → (∀ j < k, evalCTLNNF K (π' j) φ) → B.Accepts K u := by
        intro k
        induction k with
        | zero =>
          intro u π' hπ' h0 _
          exact (hunfold u).mpr (Or.inl (hπ'.1 ▸ h0))
        | succ k ihk =>
          intro u π' hπ' hk hlt
          have h0 : evalCTLNNF K u φ := hπ'.1 ▸ hlt 0 (Nat.zero_lt_succ k)
          have h1 : π' 1 ∈ K.succ u := hπ'.1 ▸ hπ'.2 0
          refine (hunfold u).mpr (Or.inr ⟨h0, π' 1, h1,
            ihk (π' 1) _ (K.isPath_shift hπ') hk (fun j hj => hlt (j + 1) (by omega))⟩)
      exact hreach i s π hπ hψ hφ
    · intro hacc
      refine WATA.singleton_lfp_induction B K B.init
        (fun q hq => ctlNNFToWATA_veryWeak _ hq)
        (by
          have hn1 : ¬ (Aφ.numStates + Aψ.numStates < Aφ.numStates) := by omega
          have hr1 : ¬ (Aφ.maxRank + 1 + Aψ.maxRank + 1 ≤ Aφ.maxRank) := by omega
          have hr2 : ¬ (Aφ.maxRank + 1 + Aψ.maxRank + 1 ≤ Aφ.maxRank + 1 + Aψ.maxRank) := by omega
          simp [B, ctlNNFToWATA, WATA.addTopBinary, topStateBin, hn1, hr1, hr2, Aφ, Aψ])
        (fun u => evalCTLNNF K u (.eu φ ψ))
        (fun u hstep => ?_) s hacc
      have hn1 : ¬ (Aφ.numStates + Aψ.numStates < Aφ.numStates) := by omega
      have hneL : (liftBinLeft (m := Aψ.numStates) Aφ.init : Fin B.numStates) ≠ B.init :=
        liftBinLeft_ne_top _
      have hneR : (liftBinRight (n := Aφ.numStates) Aψ.init : Fin B.numStates) ≠ B.init :=
        liftBinRight_ne_top _
      have hstep' : evalCTLNNF K u ψ ∨
          (evalCTLNNF K u φ ∧ ∃ u' ∈ K.succ u, evalCTLNNF K u' (.eu φ ψ)) := by
        change StepSat K u (fun p => if p.1 = B.init then evalCTLNNF K p.2 (.eu φ ψ)
            else B.AcceptsFrom K p.1 p.2)
            (if h1 : Aφ.numStates + Aψ.numStates < Aφ.numStates then _
             else if h2 : Aφ.numStates + Aψ.numStates < Aφ.numStates + Aψ.numStates then _
             else .or (.var (.here (liftBinRight Aψ.init)))
               (.and (.var (.here (liftBinLeft Aφ.init))) (.var (.diamond B.init)))) at hstep
        simp only [hn1, Nat.lt_irrefl, ↓reduceDIte, StepSat, PosBool.Sat, hL u, hR u] at hstep
        split_ifs at hstep <;>
          first | exact absurd ‹_› hneR | exact absurd ‹_› hneL | simpa using hstep
      rcases hstep' with hψ | ⟨hφ, u', hu', π', hπ', i, hiψ, hiφ⟩
      · obtain ⟨π, hπ⟩ := K.exists_path_from u
        exact ⟨π, hπ, 0, hπ.1.symm ▸ hψ, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      · refine ⟨_, K.isPath_cons hu' hπ', i + 1, hiψ, fun j hj => ?_⟩
        cases j with
        | zero => exact hφ
        | succ m => exact hiφ m (by omega)
  | au φ ψ ihφ ihψ =>
    let Aφ := ctlNNFToWATA φ
    let Aψ := ctlNNFToWATA ψ
    let B := ctlNNFToWATA (.au φ ψ)
    have hL : ∀ u, B.AcceptsFrom K (liftBinLeft (m := Aψ.numStates) Aφ.init) u ↔
        evalCTLNNF K u φ := by
      intro u
      have h1 : B.AcceptsFrom K (liftBinLeft (m := Aψ.numStates) Aφ.init) u ↔ Aφ.Accepts K u := by
        dsimp only [B, ctlNNFToWATA]
        exact WATA.addTopBinary_acceptsFrom_left _ _ K _ _
      exact h1.trans (ihφ u).symm
    have hR : ∀ u, B.AcceptsFrom K (liftBinRight (n := Aφ.numStates) Aψ.init) u ↔
        evalCTLNNF K u ψ := by
      intro u
      have h1 : B.AcceptsFrom K (liftBinRight (n := Aφ.numStates) Aψ.init) u ↔ Aψ.Accepts K u := by
        dsimp only [B, ctlNNFToWATA]
        exact WATA.addTopBinary_acceptsFrom_right _ _ K _ _
      exact h1.trans (ihψ u).symm
    have hunfold : ∀ u, B.Accepts K u ↔
        evalCTLNNF K u ψ ∨ (evalCTLNNF K u φ ∧ ∀ u' ∈ K.succ u, B.Accepts K u') := by
      intro u
      rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
      have hn1 : ¬ (Aφ.numStates + Aψ.numStates < Aφ.numStates) := by omega
      change StepSat K u (fun p => B.AcceptsFrom K p.1 p.2)
          (if h1 : Aφ.numStates + Aψ.numStates < Aφ.numStates then _
           else if h2 : Aφ.numStates + Aψ.numStates < Aφ.numStates + Aψ.numStates then _
           else .or (.var (.here (liftBinRight Aψ.init)))
             (.and (.var (.here (liftBinLeft Aφ.init)))
               (.var (.box (topStateBin Aφ.numStates Aψ.numStates))))) ↔ _
      simp only [hn1, Nat.lt_irrefl, ↓reduceDIte, StepSat, PosBool.Sat, hL u, hR u]
      rfl
    intro s
    constructor
    · intro hau
      by_contra hnotacc
      have hbad : ∀ u, ¬ B.Accepts K u →
          ¬ evalCTLNNF K u ψ ∧ (evalCTLNNF K u φ → ∃ u' ∈ K.succ u, ¬ B.Accepts K u') := by
        intro u hu
        refine ⟨fun hψ => hu ((hunfold u).mpr (Or.inl hψ)), fun hφ => ?_⟩
        by_contra hno
        apply hu
        refine (hunfold u).mpr (Or.inr ⟨hφ, fun u' hu' => ?_⟩)
        by_contra hnb
        exact hno ⟨u', hu', hnb⟩
      classical
      let stepPath (u : Fin K.numStates) : Fin K.numStates :=
        if h : ¬ B.Accepts K u ∧ evalCTLNNF K u φ then
          Classical.choose ((hbad u h.1).2 h.2)
        else K.firstSucc u
      have hstep_mem : ∀ u, stepPath u ∈ K.succ u := by
        intro u
        unfold stepPath
        split_ifs with h
        · exact (Classical.choose_spec ((hbad u h.1).2 h.2)).1
        · exact K.firstSucc_mem u
      let π : Nat → Fin K.numStates := Nat.rec s (fun _ u => stepPath u)
      have hπ : K.IsPath s π := ⟨rfl, fun i => hstep_mem (π i)⟩
      obtain ⟨i, hψi, hφi⟩ := hau π hπ
      have hstill_bad : ∀ k ≤ i, ¬ B.Accepts K (π k) := by
        intro k
        induction k with
        | zero => intro _; exact hnotacc
        | succ k ihk =>
          intro hki
          have hbk : ¬ B.Accepts K (π k) := ihk (by omega)
          have hφk : evalCTLNNF K (π k) φ := hφi k (by omega)
          have hcond : ¬ B.Accepts K (π k) ∧ evalCTLNNF K (π k) φ := ⟨hbk, hφk⟩
          change ¬ B.Accepts K (stepPath (π k))
          simp only [stepPath, hcond]
          exact (Classical.choose_spec ((hbad (π k) hbk).2 hφk)).2
      exact (hbad (π i) (hstill_bad i (Nat.le_refl i))).1 hψi
    · intro hacc
      refine WATA.singleton_lfp_induction B K B.init
        (fun q hq => ctlNNFToWATA_veryWeak _ hq)
        (by
          have hn1 : ¬ (Aφ.numStates + Aψ.numStates < Aφ.numStates) := by omega
          have hr1 : ¬ (Aφ.maxRank + 1 + Aψ.maxRank + 1 ≤ Aφ.maxRank) := by omega
          have hr2 : ¬ (Aφ.maxRank + 1 + Aψ.maxRank + 1 ≤ Aφ.maxRank + 1 + Aψ.maxRank) := by omega
          simp [B, ctlNNFToWATA, WATA.addTopBinary, topStateBin, hn1, hr1, hr2, Aφ, Aψ])
        (fun u => evalCTLNNF K u (.au φ ψ))
        (fun u hstep => ?_) s hacc
      have hn1 : ¬ (Aφ.numStates + Aψ.numStates < Aφ.numStates) := by omega
      have hneL : (liftBinLeft (m := Aψ.numStates) Aφ.init : Fin B.numStates) ≠ B.init :=
        liftBinLeft_ne_top _
      have hneR : (liftBinRight (n := Aφ.numStates) Aψ.init : Fin B.numStates) ≠ B.init :=
        liftBinRight_ne_top _
      have hstep' : evalCTLNNF K u ψ ∨
          (evalCTLNNF K u φ ∧ ∀ u' ∈ K.succ u, evalCTLNNF K u' (.au φ ψ)) := by
        change StepSat K u (fun p => if p.1 = B.init then evalCTLNNF K p.2 (.au φ ψ)
            else B.AcceptsFrom K p.1 p.2)
            (if h1 : Aφ.numStates + Aψ.numStates < Aφ.numStates then _
             else if h2 : Aφ.numStates + Aψ.numStates < Aφ.numStates + Aψ.numStates then _
             else .or (.var (.here (liftBinRight Aψ.init)))
               (.and (.var (.here (liftBinLeft Aφ.init))) (.var (.box B.init)))) at hstep
        simp only [hn1, Nat.lt_irrefl, ↓reduceDIte, StepSat, PosBool.Sat, hL u, hR u] at hstep
        split_ifs at hstep <;>
          first | exact absurd ‹_› hneR | exact absurd ‹_› hneL | simpa using hstep
      intro π hπ
      rcases hstep' with hψ | ⟨hφ, hall⟩
      · exact ⟨0, hπ.1.symm ▸ hψ, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      · have h1 : π 1 ∈ K.succ u := hπ.1 ▸ hπ.2 0
        obtain ⟨i, hiψ, hiφ⟩ := hall (π 1) h1 _ (K.isPath_shift hπ)
        refine ⟨i + 1, hiψ, fun j hj => ?_⟩
        cases j with
        | zero => exact hπ.1.symm ▸ hφ
        | succ m => exact hiφ m (by omega)
  | er φ ψ ihφ ihψ =>
    let Aφ := ctlNNFToWATA φ
    let Aψ := ctlNNFToWATA ψ
    let B := ctlNNFToWATA (.er φ ψ)
    have hL : ∀ u, B.AcceptsFrom K (liftBinLeft (m := Aψ.numStates) Aφ.init) u ↔
        evalCTLNNF K u φ := by
      intro u
      have h1 : B.AcceptsFrom K (liftBinLeft (m := Aψ.numStates) Aφ.init) u ↔ Aφ.Accepts K u := by
        dsimp only [B, ctlNNFToWATA]
        exact WATA.addTopBinary_acceptsFrom_left _ _ K _ _
      exact h1.trans (ihφ u).symm
    have hR : ∀ u, B.AcceptsFrom K (liftBinRight (n := Aφ.numStates) Aψ.init) u ↔
        evalCTLNNF K u ψ := by
      intro u
      have h1 : B.AcceptsFrom K (liftBinRight (n := Aφ.numStates) Aψ.init) u ↔ Aψ.Accepts K u := by
        dsimp only [B, ctlNNFToWATA]
        exact WATA.addTopBinary_acceptsFrom_right _ _ K _ _
      exact h1.trans (ihψ u).symm
    have hunfold : ∀ u, B.Accepts K u ↔
        evalCTLNNF K u ψ ∧ (evalCTLNNF K u φ ∨ ∃ u' ∈ K.succ u, B.Accepts K u') := by
      intro u
      rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
      have hn1 : ¬ (Aφ.numStates + Aψ.numStates < Aφ.numStates) := by omega
      change StepSat K u (fun p => B.AcceptsFrom K p.1 p.2)
          (if h1 : Aφ.numStates + Aψ.numStates < Aφ.numStates then _
           else if h2 : Aφ.numStates + Aψ.numStates < Aφ.numStates + Aψ.numStates then _
           else .and (.var (.here (liftBinRight Aψ.init)))
             (.or (.var (.here (liftBinLeft Aφ.init)))
               (.var (.diamond (topStateBin Aφ.numStates Aψ.numStates))))) ↔ _
      simp only [hn1, Nat.lt_irrefl, ↓reduceDIte, StepSat, PosBool.Sat, hL u, hR u]
      rfl
    intro s
    constructor
    · intro her
      refine WATA.singleton_gfp_coinduction B K B.init
        (fun q hq => ctlNNFToWATA_veryWeak _ hq)
        (by
          have hn1 : ¬ (Aφ.numStates + Aψ.numStates < Aφ.numStates) := by omega
          have hr1 : ¬ (Aφ.maxRank + 1 + Aψ.maxRank + 1 ≤ Aφ.maxRank) := by omega
          have hr2 : ¬ (Aφ.maxRank + 1 + Aψ.maxRank + 1 ≤ Aφ.maxRank + 1 + Aψ.maxRank) := by omega
          simp [B, ctlNNFToWATA, WATA.addTopBinary, topStateBin, hn1, hr1, hr2, Aφ, Aψ])
        (fun u => evalCTLNNF K u (.er φ ψ))
        (fun u ⟨π, hπ, hrel⟩ => ?_) s her
      have hn1 : ¬ (Aφ.numStates + Aψ.numStates < Aφ.numStates) := by omega
      have hneL : (liftBinLeft (m := Aψ.numStates) Aφ.init : Fin B.numStates) ≠ B.init :=
        liftBinLeft_ne_top _
      have hneR : (liftBinRight (n := Aφ.numStates) Aψ.init : Fin B.numStates) ≠ B.init :=
        liftBinRight_ne_top _
      change StepSat K u (fun p => if p.1 = B.init then evalCTLNNF K p.2 (.er φ ψ)
          else B.AcceptsFrom K p.1 p.2)
          (if h1 : Aφ.numStates + Aψ.numStates < Aφ.numStates then _
           else if h2 : Aφ.numStates + Aψ.numStates < Aφ.numStates + Aψ.numStates then _
           else .and (.var (.here (liftBinRight Aψ.init)))
             (.or (.var (.here (liftBinLeft Aφ.init))) (.var (.diamond B.init))))
      simp only [hn1, Nat.lt_irrefl, ↓reduceDIte, StepSat, PosBool.Sat, hL u, hR u, ↓reduceIte]
      split_ifs <;> first | exact absurd ‹_› hneR | exact absurd ‹_› hneL | skip
      refine ⟨?_, ?_⟩
      · rcases hrel 0 with h0 | ⟨j, hj, _⟩
        · exact hπ.1 ▸ h0
        · exact absurd hj (Nat.not_lt_zero j)
      · by_cases hφu : evalCTLNNF K u φ
        · exact Or.inl hφu
        · right
          refine ⟨π 1, hπ.1 ▸ hπ.2 0, _, K.isPath_shift hπ, fun k => ?_⟩
          rcases hrel (k + 1) with hk | ⟨j, hjk, hjφ⟩
          · exact Or.inl hk
          · cases j with
            | zero => exact absurd (hπ.1 ▸ hjφ) hφu
            | succ m => exact Or.inr ⟨m, by omega, hjφ⟩
    · intro hacc
      classical
      let stepPath (u : Fin K.numStates) : Fin K.numStates :=
        if h : B.Accepts K u ∧ ¬ evalCTLNNF K u φ then
          have hex : ∃ u' ∈ K.succ u, B.Accepts K u' :=
            (((hunfold u).mp h.1).2).resolve_left h.2
          Classical.choose hex
        else K.firstSucc u
      have hstep_mem : ∀ u, stepPath u ∈ K.succ u := by
        intro u
        unfold stepPath
        split_ifs with h
        · exact (Classical.choose_spec ((((hunfold u).mp h.1).2).resolve_left h.2)).1
        · exact K.firstSucc_mem u
      let π : Nat → Fin K.numStates := Nat.rec s (fun _ u => stepPath u)
      refine ⟨π, ⟨rfl, fun i => hstep_mem (π i)⟩, fun i => ?_⟩
      have hinv : ∀ k, B.Accepts K (π k) ∨ ∃ j < k, evalCTLNNF K (π j) φ := by
        intro k
        induction k with
        | zero => exact Or.inl hacc
        | succ k ihk =>
          rcases ihk with hbk | ⟨j, hjk, hjφ⟩
          · by_cases hφk : evalCTLNNF K (π k) φ
            · exact Or.inr ⟨k, Nat.lt_succ_self k, hφk⟩
            · left
              have hcond : B.Accepts K (π k) ∧ ¬ evalCTLNNF K (π k) φ := ⟨hbk, hφk⟩
              change B.Accepts K (stepPath (π k))
              simp only [stepPath, hcond]
              exact (Classical.choose_spec ((((hunfold (π k)).mp hbk).2).resolve_left hφk)).2
          · exact Or.inr ⟨j, by omega, hjφ⟩
      rcases hinv i with hbi | ⟨j, hji, hjφ⟩
      · exact Or.inl ((hunfold (π i)).mp hbi).1
      · exact Or.inr ⟨j, hji, hjφ⟩
  | ar φ ψ ihφ ihψ =>
    let Aφ := ctlNNFToWATA φ
    let Aψ := ctlNNFToWATA ψ
    let B := ctlNNFToWATA (.ar φ ψ)
    have hL : ∀ u, B.AcceptsFrom K (liftBinLeft (m := Aψ.numStates) Aφ.init) u ↔
        evalCTLNNF K u φ := by
      intro u
      have h1 : B.AcceptsFrom K (liftBinLeft (m := Aψ.numStates) Aφ.init) u ↔ Aφ.Accepts K u := by
        dsimp only [B, ctlNNFToWATA]
        exact WATA.addTopBinary_acceptsFrom_left _ _ K _ _
      exact h1.trans (ihφ u).symm
    have hR : ∀ u, B.AcceptsFrom K (liftBinRight (n := Aφ.numStates) Aψ.init) u ↔
        evalCTLNNF K u ψ := by
      intro u
      have h1 : B.AcceptsFrom K (liftBinRight (n := Aφ.numStates) Aψ.init) u ↔ Aψ.Accepts K u := by
        dsimp only [B, ctlNNFToWATA]
        exact WATA.addTopBinary_acceptsFrom_right _ _ K _ _
      exact h1.trans (ihψ u).symm
    have hunfold : ∀ u, B.Accepts K u ↔
        evalCTLNNF K u ψ ∧ (evalCTLNNF K u φ ∨ ∀ u' ∈ K.succ u, B.Accepts K u') := by
      intro u
      rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
      have hn1 : ¬ (Aφ.numStates + Aψ.numStates < Aφ.numStates) := by omega
      change StepSat K u (fun p => B.AcceptsFrom K p.1 p.2)
          (if h1 : Aφ.numStates + Aψ.numStates < Aφ.numStates then _
           else if h2 : Aφ.numStates + Aψ.numStates < Aφ.numStates + Aψ.numStates then _
           else .and (.var (.here (liftBinRight Aψ.init)))
             (.or (.var (.here (liftBinLeft Aφ.init)))
               (.var (.box (topStateBin Aφ.numStates Aψ.numStates))))) ↔ _
      simp only [hn1, Nat.lt_irrefl, ↓reduceDIte, StepSat, PosBool.Sat, hL u, hR u]
      rfl
    intro s
    constructor
    · intro har
      refine WATA.singleton_gfp_coinduction B K B.init
        (fun q hq => ctlNNFToWATA_veryWeak _ hq)
        (by
          have hn1 : ¬ (Aφ.numStates + Aψ.numStates < Aφ.numStates) := by omega
          have hr1 : ¬ (Aφ.maxRank + 1 + Aψ.maxRank + 1 ≤ Aφ.maxRank) := by omega
          have hr2 : ¬ (Aφ.maxRank + 1 + Aψ.maxRank + 1 ≤ Aφ.maxRank + 1 + Aψ.maxRank) := by omega
          simp [B, ctlNNFToWATA, WATA.addTopBinary, topStateBin, hn1, hr1, hr2, Aφ, Aψ])
        (fun u => evalCTLNNF K u (.ar φ ψ))
        (fun u hu => ?_) s har
      have hn1 : ¬ (Aφ.numStates + Aψ.numStates < Aφ.numStates) := by omega
      have hneL : (liftBinLeft (m := Aψ.numStates) Aφ.init : Fin B.numStates) ≠ B.init :=
        liftBinLeft_ne_top _
      have hneR : (liftBinRight (n := Aφ.numStates) Aψ.init : Fin B.numStates) ≠ B.init :=
        liftBinRight_ne_top _
      change StepSat K u (fun p => if p.1 = B.init then evalCTLNNF K p.2 (.ar φ ψ)
          else B.AcceptsFrom K p.1 p.2)
          (if h1 : Aφ.numStates + Aψ.numStates < Aφ.numStates then _
           else if h2 : Aφ.numStates + Aψ.numStates < Aφ.numStates + Aψ.numStates then _
           else .and (.var (.here (liftBinRight Aψ.init)))
             (.or (.var (.here (liftBinLeft Aφ.init))) (.var (.box B.init))))
      simp only [hn1, Nat.lt_irrefl, ↓reduceDIte, StepSat, PosBool.Sat, hL u, hR u, ↓reduceIte]
      split_ifs <;> first | exact absurd ‹_› hneR | exact absurd ‹_› hneL | skip
      refine ⟨?_, ?_⟩
      · obtain ⟨π, hπ⟩ := K.exists_path_from u
        rcases hu π hπ 0 with h0 | ⟨j, hj, _⟩
        · exact hπ.1 ▸ h0
        · exact absurd hj (Nat.not_lt_zero j)
      · by_cases hφu : evalCTLNNF K u φ
        · exact Or.inl hφu
        · right
          intro u' hu' π' hπ' k
          rcases hu _ (K.isPath_cons hu' hπ') (k + 1) with hk | ⟨j, hjk, hjφ⟩
          · exact Or.inl hk
          · cases j with
            | zero => exact absurd hjφ hφu
            | succ m => exact Or.inr ⟨m, by omega, hjφ⟩
    · intro hacc π hπ i
      have hinv : ∀ k, B.Accepts K (π k) ∨ ∃ j < k, evalCTLNNF K (π j) φ := by
        intro k
        induction k with
        | zero => exact Or.inl (hπ.1.symm ▸ hacc)
        | succ k ihk =>
          rcases ihk with hbk | ⟨j, hjk, hjφ⟩
          · rcases ((hunfold (π k)).mp hbk).2 with hφk | hall
            · exact Or.inr ⟨k, Nat.lt_succ_self k, hφk⟩
            · exact Or.inl (hall (π (k + 1)) (hπ.2 k))
          · exact Or.inr ⟨j, by omega, hjφ⟩
      rcases hinv i with hbi | ⟨j, hji, hjφ⟩
      · exact Or.inl ((hunfold (π i)).mp hbi).1
      · exact Or.inr ⟨j, hji, hjφ⟩

/-- **Exact Semantic Equivalence of `CTL → WATA` Translation (KVW00 Theorem 4.1):**
For every finite serial Kripke structure `K`, state `s`, and `CTLFormula` `φ`, `K, s ⊨ φ` under
standard branching-time infinite-path semantics if and only if the linear-size weak alternating
tree automaton `ctlToWATA φ` accepts `(K, s)`. -/
theorem ctlToWATA_correct {AP : Type} (K : KripkeStruct AP) (s : Fin K.numStates)
    (φ : CTLFormula AP) :
    evalCTL K s φ ↔ (ctlToWATA φ).Accepts K s :=
  (evalCTLNNF_toNNF K s φ).symm.trans (ctlNNFToWATA_correct K (toNNF φ) s)

end PNP.KVW00CTLToWeakATACore
