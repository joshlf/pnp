/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Buchi62OmegaAutomataCore
import PNP.Buchi62RamseyComplementationCore
import PNP.Buchi62S1SDecidabilityTheorem
import PNP.HyperpropertySafetyLivenessCore

/-!
# Synchronous `HyperLTL` / `HyperCTL*`, Alternating-Automata Model Checking & Alternation Tower

This module formalizes synchronous hyper-temporal logics and their automata-theoretic model
checking and quantifier-alternation complexity tower following:

- Michael R. Clarkson, Bernd Finkbeiner, Masoud Koleini, Kristopher K. Micinski, Markus N. Rabe,
  and César Sánchez, *"Temporal Logics for Hyperproperties"*, *POST 2014*, LNCS, pp. 265–284
  (2014), `doi:10.1007/978-3-642-54792-8_15` (`HyperLTL` and `HyperCTL*` syntax, synchronous
  trace-assignment semantics, and expressiveness separations `LTL ⊊ HyperLTL ⊊ HyperCTL*`).
- Bernd Finkbeiner, Markus N. Rabe, and César Sánchez, *"Algorithms for Model Checking HyperLTL
  and HyperCTL\*"*, *CAV 2015*, LNCS, pp. 30–48 (2015), `doi:10.1007/978-3-319-21690-4_3`
  (linear-size alternating Büchi word automata for LTL matrices, self-composition and alternating
  quantifier-elimination Büchi automata synchronous model checking, and the non-elementary
  quantifier-alternation tower).

## Main Results

1. **Synchronous `HyperLTL` Syntax, Semantics & Security Expressiveness (Section 1, CFKMRS 2014):**
   - Quantifier-free LTL matrix `LTLMatrix AP k` (`tt`, `atom p i`, `neg`, `and`, `next`, `until`,
     and derived `ff`, `or`, `imp`, `iff`, `eventually`, `globally`, `eqAP`), prenex sentences
     `HyperLTLFormula AP k`, synchronous satisfaction `evalMatrix` / `evalHyperLTL`, and exact
     negation duality `evalHyperLTL_dual_iff`.
   - Exact `HyperLTL` encodings of `ObsDet`, `GNI`, and `Noninf` (`hyperLTL_expresses_obsDet`,
     `hyperLTL_expresses_gni`, `hyperLTL_expresses_noninf`), proving `LTL ⊊ HyperLTL`
     (`hyperLTL_strictly_more_expressive_than_ltl`).
2. **Synchronous `HyperCTL*` & `HyperLTL ⊊ HyperCTL*` Separation (Section 2, CFKMRS 2014):**
   - Finite left-total Kripke structures `FinKripke AP`, branching syntax `HyperCTLStar AP n`,
     exact embedding `embedHyperLTL` (`embedHyperLTL_correct`), and two explicit finite Kripke
     structures `kripkeBranchA` and `kripkeBranchB` with identical trace sets
     (`kripkeBranchA_traces_eq_B`) separated by a branching `HyperCTL*` sentence
     (`hyperCTLStar_strictly_more_expressive_than_hyperLTL`).
3. **Alternating Büchi Word Automata & Synchronous Model Checking (Section 3, FRS 2015):**
   - Weak alternating Büchi word automata (`ABW`) with exact run-DAG acceptance, linear-size
     translation `ltlToABW` from `LTLMatrix` via negation normal form `LTLNNF`
     (`ltlToABW_states_le : (ltlToABW ψ).states ≤ 2 * ψ.size`, `ltlToABW_accepts_iff`).
   - Exact `NBW` Kripke trace recognizer `kripkeToNBW` (`kripkeToNBW_lang`), `k`-fold
     self-composition `selfCompNBW` (`selfCompNBW_lang`, `selfCompNBW_states`), and block-aware
     alternating quantifier elimination `elimPrefixNBW` built on `PNP.Buchi62*` (`nbwInter`,
     `nbwProjFinAlpha`, `nbwComplement`), with soundness/completeness
     `frs15_sync_automata_model_check_iff` and executable decider `decideHyperLTLViaNBW`
     (`decideHyperLTLViaNBW_iff`).
4. **Quantifier-Alternation Complexity Tower (Section 4, FRS 2015):**
   - Alternation depth `altDepth`, iterated exponential tower `towerExp` (`towerExp_strict_hierarchy`),
     exact Ramsey-complementation state bound `nbwComplement_states_le`, `0`-alternation
     polynomial-in-`|K|` model checking (`frs15_zero_alt_poly_in_kripke`), and the general
     `d`-alternation complementation-count and iterated-exponential tower theorem
     `frs15_alternation_tower_bounds`, plus concrete `0`-alt (`ObsDet`), `1`-alt (`GNI`, `Noninf`),
     and `2`-alt witnesses.
-/

set_option autoImplicit false

namespace PNP.HyperLTLAlternationAutomataTheorem

open PNP.Buchi62OmegaAutomataCore
open PNP.Buchi62RamseyComplementationCore
open PNP.Buchi62S1SDecidabilityTheorem
open PNP.HyperpropertySafetyLivenessCore

/-! ## Section 1: Synchronous `HyperLTL` Syntax, Semantics, and Security Expressiveness -/

/-- Atomic-proposition valuation alphabet `AP → Bool` for infinite traces. -/
abbrev APVal (AP : Type) := AP → Bool

/-- Quantifier-free synchronous LTL matrix over atomic propositions `AP` and `k` trace variables
`Fin k` (Clarkson–Finkbeiner–Koleini–Micinski–Rabe–Sánchez, POST 2014). -/
inductive LTLMatrix (AP : Type) (k : ℕ) : Type where
  -- Constant truth `⊤`.
  | tt : LTLMatrix AP k
  -- Indexed atomic proposition `p_π` (`p : AP`, trace variable `i : Fin k`).
  | atom : AP → Fin k → LTLMatrix AP k
  -- Boolean negation `¬ψ`.
  | neg : LTLMatrix AP k → LTLMatrix AP k
  -- Boolean conjunction `ψ₁ ∧ ψ₂`.
  | and : LTLMatrix AP k → LTLMatrix AP k → LTLMatrix AP k
  -- Synchronous next operator `X ψ`.
  | next : LTLMatrix AP k → LTLMatrix AP k
  -- Synchronous strong until `ψ₁ U ψ₂`.
  | until : LTLMatrix AP k → LTLMatrix AP k → LTLMatrix AP k
  deriving DecidableEq, Repr

namespace LTLMatrix

variable {AP : Type} {k : ℕ}

/-- Constant falsehood `⊥ := ¬⊤`. -/
def ff : LTLMatrix AP k := .neg .tt

/-- Disjunction `ψ₁ ∨ ψ₂ := ¬(¬ψ₁ ∧ ¬ψ₂)`. -/
def or (ψ₁ ψ₂ : LTLMatrix AP k) : LTLMatrix AP k := .neg (.and (.neg ψ₁) (.neg ψ₂))

/-- Implication `ψ₁ → ψ₂ := ¬ψ₁ ∨ ψ₂`. -/
def imp (ψ₁ ψ₂ : LTLMatrix AP k) : LTLMatrix AP k := or (.neg ψ₁) ψ₂

/-- Biconditional `ψ₁ ↔ ψ₂`. -/
def iff (ψ₁ ψ₂ : LTLMatrix AP k) : LTLMatrix AP k := .and (imp ψ₁ ψ₂) (imp ψ₂ ψ₁)

/-- Eventually `F ψ := ⊤ U ψ`. -/
def eventually (ψ : LTLMatrix AP k) : LTLMatrix AP k := .until .tt ψ

/-- Globally `G ψ := ¬(F ¬ψ)`. -/
def globally (ψ : LTLMatrix AP k) : LTLMatrix AP k := .neg (eventually (.neg ψ))

/-- Pointwise agreement on atomic proposition `p` between trace variables `i` and `j`. -/
def eqAP (p : AP) (i j : Fin k) : LTLMatrix AP k := iff (.atom p i) (.atom p j)

/-- Syntactic size (AST node count) of an `LTLMatrix`. -/
def size : LTLMatrix AP k → ℕ
  | .tt => 1
  | .atom _ _ => 1
  | .neg ψ => 1 + ψ.size
  | .and ψ₁ ψ₂ => 1 + ψ₁.size + ψ₂.size
  | .next ψ => 1 + ψ.size
  | .until ψ₁ ψ₂ => 1 + ψ₁.size + ψ₂.size

/-- Every `LTLMatrix` has positive syntactic size (`1 ≤ ψ.size`). -/
theorem size_pos (ψ : LTLMatrix AP k) : 1 ≤ ψ.size := by
  cases ψ <;> simp [size] <;> omega

end LTLMatrix

/-- Synchronous evaluation of `LTLMatrix AP k` on a `k`-tuple of traces at time `t : ℕ`. -/
def evalMatrix {AP : Type} {k : ℕ} (πs : Fin k → Trace (APVal AP)) :
    ℕ → LTLMatrix AP k → Prop
  | _, .tt => True
  | t, .atom p i => πs i t p = true
  | t, .neg ψ => ¬ evalMatrix πs t ψ
  | t, .and ψ₁ ψ₂ => evalMatrix πs t ψ₁ ∧ evalMatrix πs t ψ₂
  | t, .next ψ => evalMatrix πs (t + 1) ψ
  | t, .until ψ₁ ψ₂ =>
    ∃ j ≥ t, evalMatrix πs j ψ₂ ∧ ∀ r, t ≤ r → r < j → evalMatrix πs r ψ₁

/-- Evaluation law for `LTLMatrix.ff`. -/
@[simp] theorem evalMatrix_ff {AP : Type} {k : ℕ} (πs : Fin k → Trace (APVal AP)) (t : ℕ) :
    evalMatrix πs t (.ff : LTLMatrix AP k) ↔ False := by
  simp [LTLMatrix.ff, evalMatrix]

/-- Evaluation law for `LTLMatrix.or`. -/
@[simp] theorem evalMatrix_or {AP : Type} {k : ℕ} (πs : Fin k → Trace (APVal AP)) (t : ℕ)
    (ψ₁ ψ₂ : LTLMatrix AP k) :
    evalMatrix πs t (.or ψ₁ ψ₂) ↔ evalMatrix πs t ψ₁ ∨ evalMatrix πs t ψ₂ := by
  simp only [LTLMatrix.or, evalMatrix]
  tauto

/-- Evaluation law for `LTLMatrix.iff`. -/
@[simp] theorem evalMatrix_iff {AP : Type} {k : ℕ} (πs : Fin k → Trace (APVal AP)) (t : ℕ)
    (ψ₁ ψ₂ : LTLMatrix AP k) :
    evalMatrix πs t (.iff ψ₁ ψ₂) ↔ (evalMatrix πs t ψ₁ ↔ evalMatrix πs t ψ₂) := by
  simp only [LTLMatrix.iff, LTLMatrix.imp, evalMatrix, evalMatrix_or]
  tauto

/-- Evaluation law for `LTLMatrix.eventually` (`F ψ`). -/
@[simp] theorem evalMatrix_eventually {AP : Type} {k : ℕ} (πs : Fin k → Trace (APVal AP)) (t : ℕ)
    (ψ : LTLMatrix AP k) :
    evalMatrix πs t (.eventually ψ) ↔ ∃ j ≥ t, evalMatrix πs j ψ := by
  simp [LTLMatrix.eventually, evalMatrix]

/-- Evaluation law for `LTLMatrix.globally` (`G ψ`). -/
@[simp] theorem evalMatrix_globally {AP : Type} {k : ℕ} (πs : Fin k → Trace (APVal AP)) (t : ℕ)
    (ψ : LTLMatrix AP k) :
    evalMatrix πs t (.globally ψ) ↔ ∀ j ≥ t, evalMatrix πs j ψ := by
  simp [LTLMatrix.globally, evalMatrix]

/-- Evaluation law for `LTLMatrix.eqAP`. -/
@[simp] theorem evalMatrix_eqAP {AP : Type} {k : ℕ} (πs : Fin k → Trace (APVal AP)) (t : ℕ)
    (p : AP) (i j : Fin k) :
    evalMatrix πs t (.eqAP p i j) ↔ πs i t p = πs j t p := by
  simp only [LTLMatrix.eqAP, evalMatrix_iff, evalMatrix]
  cases πs i t p <;> cases πs j t p <;> simp

/-- Prenex synchronous `HyperLTL` sentence with `k` quantified trace variables
(`quants i = true` represents `∃π_i`, `quants i = false` represents `∀π_i`). -/
structure HyperLTLFormula (AP : Type) (k : ℕ) : Type where
  -- Trace quantifier prefix (`true` = `∃`, `false` = `∀`).
  quants : Fin k → Bool
  -- Quantifier-free synchronous LTL matrix over `Fin k`.
  matrix : LTLMatrix AP k

/-- Recursive prefix evaluation `evalQuantPrefix T m qs P` on system `T : System (APVal AP)`. -/
def evalQuantPrefix {AP : Type} (T : System (APVal AP)) :
    (m : ℕ) → (Fin m → Bool) → ((Fin m → Trace (APVal AP)) → Prop) → Prop
  | 0, _, P => P Fin.elim0
  | m + 1, qs, P =>
    if qs 0 then
      ∃ t ∈ T, evalQuantPrefix T m (fun i => qs i.succ) (fun ρ => P (Fin.cons t ρ))
    else
      ∀ t ∈ T, evalQuantPrefix T m (fun i => qs i.succ) (fun ρ => P (Fin.cons t ρ))

/-- Synchronous `HyperLTL` satisfaction `T ⊨ φ` on system `T : System (APVal AP)`. -/
def evalHyperLTL {AP : Type} {k : ℕ} (T : System (APVal AP)) (φ : HyperLTLFormula AP k) : Prop :=
  evalQuantPrefix T k φ.quants (fun πs => evalMatrix πs 0 φ.matrix)

/-- The hyperproperty defined by a `HyperLTL` sentence `φ`. -/
def hyperLTLProp {AP : Type} {k : ℕ} (φ : HyperLTLFormula AP k) : HyperProp (APVal AP) :=
  { T | evalHyperLTL T φ }

/-- Dual (syntactic negation) of a `HyperLTLFormula`: flips all quantifiers and negates the matrix. -/
def HyperLTLFormula.dual {AP : Type} {k : ℕ} (φ : HyperLTLFormula AP k) : HyperLTLFormula AP k where
  quants := fun i => !φ.quants i
  matrix := .neg φ.matrix

/-- Exact quantifier-prefix duality theorem (`evalQuantPrefix` negation law). -/
theorem evalQuantPrefix_dual_iff {AP : Type} (T : System (APVal AP)) :
    ∀ (m : ℕ) (qs : Fin m → Bool) (P : (Fin m → Trace (APVal AP)) → Prop),
      evalQuantPrefix T m (fun i => !qs i) (fun ρ => ¬ P ρ) ↔ ¬ evalQuantPrefix T m qs P
  | 0, _, _ => Iff.rfl
  | m + 1, qs, P => by
    simp only [evalQuantPrefix]
    cases h0 : qs 0 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, not_forall]
      constructor
      · rintro ⟨t, ht, hrec⟩
        exact ⟨t, ht,
          (evalQuantPrefix_dual_iff T m (fun i => qs i.succ) (fun ρ => P (Fin.cons t ρ))).mp hrec⟩
      · rintro ⟨t, ht, hnot⟩
        exact ⟨t, ht,
          (evalQuantPrefix_dual_iff T m (fun i => qs i.succ) (fun ρ => P (Fin.cons t ρ))).mpr hnot⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      push Not
      constructor
      · intro hall t ht
        exact (evalQuantPrefix_dual_iff T m (fun i => qs i.succ) (fun ρ => P (Fin.cons t ρ))).mp
          (hall t ht)
      · intro hall t ht
        exact (evalQuantPrefix_dual_iff T m (fun i => qs i.succ) (fun ρ => P (Fin.cons t ρ))).mpr
          (hall t ht)

/-- Exact negation duality of `HyperLTL`: `T ⊨ φ.dual ↔ ¬ (T ⊨ φ)` on every system `T`. -/
theorem evalHyperLTL_dual_iff {AP : Type} {k : ℕ} (T : System (APVal AP))
    (φ : HyperLTLFormula AP k) :
    evalHyperLTL T φ.dual ↔ ¬ evalHyperLTL T φ :=
  evalQuantPrefix_dual_iff T k φ.quants (fun πs => evalMatrix πs 0 φ.matrix)

/-- Two-proposition security channel type (`low` and `high`) matching `LH = Bool × Bool`. -/
inductive SecAP where
  -- Low-security observable proposition.
  | low
  -- High-security secret proposition.
  | high
  deriving DecidableEq, Repr

/-- Translates a `LH = Bool × Bool` trace into a `Trace (APVal SecAP)`. -/
def lhToSecTrace (t : Trace LH) : Trace (APVal SecAP) :=
  fun n a => match a with | .low => (t n).1 | .high => (t n).2

/-- Translates a `System LH` into a `System (APVal SecAP)`. -/
def lhToSecSystem (T : System LH) : System (APVal SecAP) :=
  lhToSecTrace '' T

/-- `HyperLTL` sentence expressing **Observational Determinism**:
`∀π₀ ∀π₁. G (low(π₀) ↔ low(π₁))`. -/
def hyperLTL_ObsDet : HyperLTLFormula SecAP 2 where
  quants := fun _ => false
  matrix := .globally (.eqAP .low ⟨0, by decide⟩ ⟨1, by decide⟩)

/-- `HyperLTL` sentence expressing **Generalized Noninterference (`GNI`)**:
`∀π₀ ∀π₁ ∃π₂. G ((high(π₂) ↔ high(π₀)) ∧ (low(π₂) ↔ low(π₁)))`. -/
def hyperLTL_GNI : HyperLTLFormula SecAP 3 where
  quants := fun i => match i with | ⟨0, _⟩ => false | ⟨1, _⟩ => false | ⟨2, _⟩ => true
  matrix := .globally (.and
    (.eqAP .high ⟨2, by decide⟩ ⟨0, by decide⟩)
    (.eqAP .low ⟨2, by decide⟩ ⟨1, by decide⟩))

/-- `HyperLTL` sentence expressing **Noninference (`Noninf`)**:
`∀π₀ ∃π₁. G ((low(π₁) ↔ low(π₀)) ∧ ¬high(π₁))`. -/
def hyperLTL_Noninf : HyperLTLFormula SecAP 2 where
  quants := fun i => if i.val = 0 then false else true
  matrix := .globally (.and
    (.eqAP .low ⟨1, by decide⟩ ⟨0, by decide⟩)
    (.neg (.atom .high ⟨1, by decide⟩)))

/-- Exact expressibility of `ObsDet` in `HyperLTL` (`∀²` fragment). -/
theorem hyperLTL_expresses_obsDet (T : System LH) :
    evalHyperLTL (lhToSecSystem T) hyperLTL_ObsDet ↔ T ∈ ObsDet := by
  simp only [evalHyperLTL, hyperLTL_ObsDet, evalQuantPrefix, Bool.false_eq_true, ↓reduceIte,
    evalMatrix_globally, evalMatrix_eqAP, ge_iff_le, Nat.zero_le, forall_true_left,
    lhToSecSystem, Set.mem_image, ObsDet, Set.mem_ofPred_eq]
  constructor
  · intro h t₁ ht₁ t₂ ht₂ n
    exact h (lhToSecTrace t₁) ⟨t₁, ht₁, rfl⟩ (lhToSecTrace t₂) ⟨t₂, ht₂, rfl⟩ n
  · rintro h _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ n
    exact h t₁ ht₁ t₂ ht₂ n

/-- Exact expressibility of `GNI` in `HyperLTL` (`∀²∃` fragment). -/
theorem hyperLTL_expresses_gni (T : System LH) :
    evalHyperLTL (lhToSecSystem T) hyperLTL_GNI ↔ T ∈ GNI := by
  simp only [evalHyperLTL, hyperLTL_GNI, evalQuantPrefix, Bool.false_eq_true, ↓reduceIte,
    evalMatrix_globally, evalMatrix, evalMatrix_eqAP, ge_iff_le, Nat.zero_le, forall_true_left,
    lhToSecSystem, Set.mem_image, GNI, Set.mem_ofPred_eq]
  constructor
  · intro h t₁ ht₁ t₂ ht₂
    obtain ⟨_, ⟨t₃, ht₃, rfl⟩, hspec⟩ :=
      h (lhToSecTrace t₁) ⟨t₁, ht₁, rfl⟩ (lhToSecTrace t₂) ⟨t₂, ht₂, rfl⟩
    exact ⟨t₃, ht₃, hspec⟩
  · rintro h _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    obtain ⟨t₃, ht₃, hspec⟩ := h t₁ ht₁ t₂ ht₂
    exact ⟨lhToSecTrace t₃, ⟨t₃, ht₃, rfl⟩, hspec⟩

/-- Exact expressibility of `Noninf` in `HyperLTL` (`∀∃` fragment). -/
theorem hyperLTL_expresses_noninf (T : System LH) :
    evalHyperLTL (lhToSecSystem T) hyperLTL_Noninf ↔ T ∈ Noninf := by
  simp only [evalHyperLTL, hyperLTL_Noninf, evalQuantPrefix, evalMatrix_globally, evalMatrix,
    evalMatrix_eqAP, ge_iff_le, Nat.zero_le, forall_true_left, lhToSecSystem, Set.mem_image,
    Noninf, Set.mem_ofPred_eq]
  constructor
  · intro h t ht
    obtain ⟨_, ⟨t', ht', rfl⟩, hspec⟩ := h (lhToSecTrace t) ⟨t, ht, rfl⟩
    refine ⟨t', ht', fun n => ⟨(hspec n).1, ?_⟩⟩
    have h2 := (hspec n).2
    cases hval : (t' n).2
    · rfl
    · exact absurd hval h2
  · rintro h _ ⟨t, ht, rfl⟩
    obtain ⟨t', ht', hspec⟩ := h t ht
    refine ⟨lhToSecTrace t', ⟨t', ht', rfl⟩, fun n => ⟨(hspec n).1, ?_⟩⟩
    simp [lhToSecTrace, (hspec n).2]

/-- **Strict Expressiveness Separation `LTL ⊊ HyperLTL` (CFKMRS 2014):**
`hyperLTL_ObsDet` defines a hyperproperty that is NOT a lifted trace property. -/
theorem hyperLTL_strictly_more_expressive_than_ltl :
    ¬ IsTraceHyperProp (hyperLTLProp hyperLTL_ObsDet) := by
  rw [isTraceHyperProp_iff]
  intro hchar
  let t0 : Trace LH := fun _ => (false, false)
  let t1 : Trace LH := fun _ => (true, false)
  have h0 : ({lhToSecTrace t0} : System (APVal SecAP)) ∈ hyperLTLProp hyperLTL_ObsDet := by
    have heq : ({lhToSecTrace t0} : System (APVal SecAP)) = lhToSecSystem {t0} := by
      simp [lhToSecSystem]
    rw [heq]; change evalHyperLTL (lhToSecSystem {t0}) hyperLTL_ObsDet
    rw [hyperLTL_expresses_obsDet]
    intro a ha b hb n; rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
  have h1 : ({lhToSecTrace t1} : System (APVal SecAP)) ∈ hyperLTLProp hyperLTL_ObsDet := by
    have heq : ({lhToSecTrace t1} : System (APVal SecAP)) = lhToSecSystem {t1} := by
      simp [lhToSecSystem]
    rw [heq]; change evalHyperLTL (lhToSecSystem {t1}) hyperLTL_ObsDet
    rw [hyperLTL_expresses_obsDet]
    intro a ha b hb n; rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
  have h01_in : ({lhToSecTrace t0, lhToSecTrace t1} : System (APVal SecAP)) ∈
      hyperLTLProp hyperLTL_ObsDet := by
    rw [hchar]
    rintro s (rfl | rfl)
    · exact h0
    · exact h1
  have heq01 : ({lhToSecTrace t0, lhToSecTrace t1} : System (APVal SecAP)) =
      lhToSecSystem {t0, t1} := by
    ext s; simp [lhToSecSystem]
  rw [heq01] at h01_in
  have hdet := (hyperLTL_expresses_obsDet {t0, t1}).mp h01_in
  have h := hdet t0 (Or.inl rfl) t1 (Or.inr rfl) 0
  simp [t0, t1] at h

/-! ## Section 2: Finite Kripke Structures, Synchronous `HyperCTL*`, and `HyperLTL ⊊ HyperCTL*` -/

/-- A concrete finite left-total Kripke structure over `Fin numStates` and atomic propositions `AP`. -/
structure FinKripke (AP : Type) where
  -- Number of states.
  numStates : ℕ
  -- Distinguished initial state.
  init : Fin numStates
  -- Boolean transition relation `rel s s' = true` iff `s → s'`.
  rel : Fin numStates → Fin numStates → Bool
  -- Labeling function mapping each state to its atomic proposition valuation.
  label : Fin numStates → APVal AP
  -- Left-totality: every state has at least one outgoing transition.
  total : ∀ s : Fin numStates, ∃ s' : Fin numStates, rel s s' = true

/-- An infinite state path `π : ℕ → Fin K.numStates` in `K` starting at state `s`. -/
def IsKPathFrom {AP : Type} (K : FinKripke AP) (s : Fin K.numStates)
    (π : ℕ → Fin K.numStates) : Prop :=
  π 0 = s ∧ ∀ n : ℕ, K.rel (π n) (π (n + 1)) = true

/-- The observable label trace of a state path `π` in `K`. -/
def pathTrace {AP : Type} (K : FinKripke AP) (π : ℕ → Fin K.numStates) : Trace (APVal AP) :=
  fun n => K.label (π n)

/-- The trace set `K.traces` generated by all infinite paths from `K.init`. -/
def FinKripke.traces {AP : Type} (K : FinKripke AP) : System (APVal AP) :=
  { t | ∃ π : ℕ → Fin K.numStates, IsKPathFrom K K.init π ∧ pathTrace K π = t }

/-- Every state in a left-total `FinKripke` has at least one infinite path starting from it. -/
theorem FinKripke.exists_path_from {AP : Type} (K : FinKripke AP) (s : Fin K.numStates) :
    ∃ π : ℕ → Fin K.numStates, IsKPathFrom K s π := by
  choose next hnext using K.total
  let π : ℕ → Fin K.numStates := fun n => Nat.rec s (fun _ cur => next cur) n
  exact ⟨π, rfl, fun n => hnext (π n)⟩

/-- Therefore `K.traces` is always nonempty. -/
theorem FinKripke.traces_nonempty {AP : Type} (K : FinKripke AP) : K.traces.Nonempty := by
  obtain ⟨π, hπ⟩ := K.exists_path_from K.init
  exact ⟨pathTrace K π, π, hπ, rfl⟩

/-- **Synchronous `HyperCTL*` Syntax (CFKMRS 2014):**
Formulas indexed by the number `n` of currently bound path variables (`Fin n`).
Path quantifiers `.existsPath` and `.forallPath` may be nested arbitrarily inside temporal
operators `X` and `U`, branching from the current state of the most recently bound path (or
`K.init` when `n = 0`). -/
inductive HyperCTLStar (AP : Type) : ℕ → Type where
  -- Constant truth `⊤`.
  | tt {n : ℕ} : HyperCTLStar AP n
  -- Atomic proposition `p` evaluated on path variable `i : Fin n`.
  | atom {n : ℕ} : AP → Fin n → HyperCTLStar AP n
  -- Negation `¬φ`.
  | neg {n : ℕ} : HyperCTLStar AP n → HyperCTLStar AP n
  -- Conjunction `φ₁ ∧ φ₂`.
  | and {n : ℕ} : HyperCTLStar AP n → HyperCTLStar AP n → HyperCTLStar AP n
  -- Synchronous next `X φ`.
  | next {n : ℕ} : HyperCTLStar AP n → HyperCTLStar AP n
  -- Synchronous strong until `φ₁ U φ₂`.
  | until {n : ℕ} : HyperCTLStar AP n → HyperCTLStar AP n → HyperCTLStar AP n
  -- Existential path quantifier `∃π. φ`.
  | existsPath {n : ℕ} : HyperCTLStar AP (n + 1) → HyperCTLStar AP n
  -- Universal path quantifier `∀π. φ`.
  | forallPath {n : ℕ} : HyperCTLStar AP (n + 1) → HyperCTLStar AP n

/-- Shifts a path assignment forward by `k` steps synchronously. -/
def shiftPaths {AP : Type} {K : FinKripke AP} {n : ℕ} (k : ℕ)
    (πs : Fin n → ℕ → Fin K.numStates) : Fin n → ℕ → Fin K.numStates :=
  fun i t => πs i (t + k)

/-- Current branching anchor state for `HyperCTL*` path quantification. -/
def anchorState {AP : Type} (K : FinKripke AP) :
    {n : ℕ} → (Fin n → ℕ → Fin K.numStates) → Fin K.numStates
  | 0, _ => K.init
  | _ + 1, πs => πs ⟨0, Nat.zero_lt_succ _⟩ 0

/-- Synchronous `HyperCTL*` evaluation `evalHyperCTLStar K πs φ` (CFKMRS 2014, §3.1). -/
def evalHyperCTLStar {AP : Type} (K : FinKripke AP) :
    {n : ℕ} → (Fin n → ℕ → Fin K.numStates) → HyperCTLStar AP n → Prop
  | _, _, .tt => True
  | _, πs, .atom p i => K.label (πs i 0) p = true
  | _, πs, .neg φ => ¬ evalHyperCTLStar K πs φ
  | _, πs, .and φ₁ φ₂ => evalHyperCTLStar K πs φ₁ ∧ evalHyperCTLStar K πs φ₂
  | _, πs, .next φ => evalHyperCTLStar K (shiftPaths (K := K) 1 πs) φ
  | _, πs, .until φ₁ φ₂ =>
    ∃ j : ℕ, evalHyperCTLStar K (shiftPaths (K := K) j πs) φ₂ ∧
      ∀ r < j, evalHyperCTLStar K (shiftPaths (K := K) r πs) φ₁
  | _, πs, .existsPath φ =>
    ∃ π : ℕ → Fin K.numStates, IsKPathFrom K (anchorState K πs) π ∧
      evalHyperCTLStar K (Fin.cons π πs) φ
  | _, πs, .forallPath φ =>
    ∀ π : ℕ → Fin K.numStates, IsKPathFrom K (anchorState K πs) π →
      evalHyperCTLStar K (Fin.cons π πs) φ

/-- Sentence-level satisfaction of a closed `HyperCTLStar AP 0` formula on `K`. -/
def kripkeSatHyperCTLStar {AP : Type} (K : FinKripke AP) (φ : HyperCTLStar AP 0) : Prop :=
  evalHyperCTLStar K Fin.elim0 φ

/-- Every `HyperLTL` sentence depends only on the trace set `K.traces`. -/
theorem hyperLTL_trace_invariant {AP : Type} {k : ℕ} (K₁ K₂ : FinKripke AP)
    (htr : K₁.traces = K₂.traces) (φ : HyperLTLFormula AP k) :
    evalHyperLTL K₁.traces φ ↔ evalHyperLTL K₂.traces φ := by
  rw [htr]

/-- Embeds a quantifier-free `LTLMatrix AP k` into `HyperCTLStar AP k`, reversing variable order
so index `0` of `Fin k` in `HyperLTL` aligns with the outermost bound path. -/
def embedMatrix {AP : Type} {k : ℕ} : LTLMatrix AP k → HyperCTLStar AP k
  | .tt => .tt
  | .atom p i => .atom p i.rev
  | .neg ψ => .neg (embedMatrix ψ)
  | .and ψ₁ ψ₂ => .and (embedMatrix ψ₁) (embedMatrix ψ₂)
  | .next ψ => .next (embedMatrix ψ)
  | .until ψ₁ ψ₂ => .until (embedMatrix ψ₁) (embedMatrix ψ₂)

/-- Exact agreement between `evalHyperCTLStar` on `embedMatrix` and `evalMatrix`. -/
theorem evalHyperCTLStar_embedMatrix {AP : Type} (K : FinKripke AP) {k : ℕ}
    (πs : Fin k → ℕ → Fin K.numStates) :
    ∀ (t : ℕ) (ψ : LTLMatrix AP k),
      evalHyperCTLStar K (shiftPaths (K := K) t πs) (embedMatrix ψ) ↔
        evalMatrix (fun i => pathTrace K (πs i.rev)) t ψ
  | _, .tt => Iff.rfl
  | t, .atom p i => by simp [embedMatrix, evalHyperCTLStar, evalMatrix, shiftPaths, pathTrace]
  | t, .neg ψ => by
    simp [embedMatrix, evalHyperCTLStar, evalMatrix, evalHyperCTLStar_embedMatrix K πs t ψ]
  | t, .and ψ₁ ψ₂ => by
    simp [embedMatrix, evalHyperCTLStar, evalMatrix,
      evalHyperCTLStar_embedMatrix K πs t ψ₁, evalHyperCTLStar_embedMatrix K πs t ψ₂]
  | t, .next ψ => by
    have hsh : shiftPaths (K := K) 1 (shiftPaths (K := K) t πs) =
        shiftPaths (K := K) (t + 1) πs := by
      funext i s; simp only [shiftPaths]; congr 1; omega
    simp only [embedMatrix, evalHyperCTLStar, evalMatrix, hsh]
    exact evalHyperCTLStar_embedMatrix K πs (t + 1) ψ
  | t, .until ψ₁ ψ₂ => by
    have hsh : ∀ d, shiftPaths (K := K) d (shiftPaths (K := K) t πs) =
        shiftPaths (K := K) (t + d) πs := by
      intro d; funext i s; simp only [shiftPaths]; congr 1; omega
    simp only [embedMatrix, evalHyperCTLStar, evalMatrix, hsh]
    constructor
    · rintro ⟨d, hd, hprev⟩
      refine ⟨t + d, Nat.le_add_right t d,
        (evalHyperCTLStar_embedMatrix K πs (t + d) ψ₂).mp hd, fun r htr hrt => ?_⟩
      have h1 := hprev (r - t) (by omega)
      rw [Nat.add_sub_of_le htr] at h1
      exact (evalHyperCTLStar_embedMatrix K πs r ψ₁).mp h1
    · rintro ⟨j, htj, hj, hprev⟩
      refine ⟨j - t, ?_, fun r hr => ?_⟩
      · rw [Nat.add_sub_of_le htj]
        exact (evalHyperCTLStar_embedMatrix K πs j ψ₂).mpr hj
      · exact (evalHyperCTLStar_embedMatrix K πs (t + r) ψ₁).mpr (hprev (t + r) (by omega) (by omega))

/-- Wraps a `HyperCTLStar` formula with a prefix of `m` path quantifiers from `K.init`. -/
def wrapHyperCTLPrefix {AP : Type} :
    {n m : ℕ} → (Fin m → Bool) → HyperCTLStar AP (n + m) → HyperCTLStar AP n
  | _, 0, _, φ => φ
  | n, m + 1, qs, φ =>
    let inner : HyperCTLStar AP ((n + 1) + m) :=
      cast (by rw [Nat.add_right_comm, Nat.add_assoc]) φ
    let sub := wrapHyperCTLPrefix (n := n + 1) (m := m) (fun i => qs i.succ) inner
    if qs 0 then .existsPath sub else .forallPath sub

/-- **Syntactic Embedding `HyperLTL ⊆ HyperCTL*` (CFKMRS 2014):**
Translates any `HyperLTLFormula AP k` into a closed `HyperCTLStar AP 0` sentence. -/
def embedHyperLTL {AP : Type} {k : ℕ} (φ : HyperLTLFormula AP k) : HyperCTLStar AP 0 :=
  wrapHyperCTLPrefix (n := 0) (m := k) φ.quants (cast (by simp) (embedMatrix φ.matrix))

private theorem wrapHyperCTLPrefix_trace_dep {AP : Type} (K : FinKripke AP) :
    ∀ {n m : ℕ} (qs : Fin m → Bool) (πs : Fin n → ℕ → Fin K.numStates),
      (∀ i : Fin n, πs i 0 = K.init) →
      ∀ (φ : HyperCTLStar AP (n + m))
        (P : (Fin (n + m) → Trace (APVal AP)) → Prop),
        (∀ Q : Fin (n + m) → ℕ → Fin K.numStates,
          evalHyperCTLStar K Q φ ↔ P (fun idx => pathTrace K (Q idx))) →
        (evalHyperCTLStar K πs (wrapHyperCTLPrefix qs φ) ↔
          evalQuantPrefix K.traces m qs fun trs =>
            P (fun idx : Fin (n + m) =>
              if h : idx.val < m then trs ⟨m - 1 - idx.val, by omega⟩
              else pathTrace K (πs ⟨idx.val - m, by omega⟩))) := by
  intro n m
  induction m generalizing n with
  | zero =>
    intro qs πs _ φ P hP
    simp only [wrapHyperCTLPrefix, evalQuantPrefix]
    rw [hP πs]
    have heq : (fun idx : Fin (n + 0) => pathTrace K (πs idx)) =
        (fun idx : Fin (n + 0) =>
          if h : idx.val < 0 then Fin.elim0 ⟨0 - 1 - idx.val, by omega⟩
          else pathTrace K (πs ⟨idx.val - 0, by omega⟩)) := by
      funext idx; simp
    rw [heq]
  | succ m ih =>
    intro qs πs hanchor φ P hP
    have hanc : anchorState K πs = K.init := by
      cases n with
      | zero => rfl
      | succ n' => exact hanchor ⟨0, Nat.zero_lt_succ n'⟩
    let P' : (Fin ((n + 1) + m) → Trace (APVal AP)) → Prop :=
      fun T => P (fun idx => T ⟨idx.val, by omega⟩)
    have hcast_P : ∀ Q : Fin ((n + 1) + m) → ℕ → Fin K.numStates,
        evalHyperCTLStar K Q (cast (by rw [Nat.add_right_comm, Nat.add_assoc]) φ) ↔
          P' (fun idx => pathTrace K (Q idx)) := by
      intro Q
      have hdim : n + (m + 1) = (n + 1) + m := by omega
      have hbody : ∀ (k' : ℕ) (hk : n + (m + 1) = k') (Q' : Fin k' → ℕ → Fin K.numStates),
          evalHyperCTLStar K Q' (cast (by rw [hk]) φ) ↔
            P (fun idx => pathTrace K (Q' ⟨idx.val, by omega⟩)) := by
        rintro _ rfl Q'; exact hP Q'
      exact hbody ((n + 1) + m) hdim Q
    have hcomb : ∀ (t : Trace (APVal AP)) (π : ℕ → Fin K.numStates) (ht : pathTrace K π = t)
        (trs : Fin m → Trace (APVal AP)),
        (fun idx : Fin (n + (m + 1)) =>
          if h : idx.val < m then trs ⟨m - 1 - idx.val, by omega⟩
          else pathTrace K (Fin.cons (α := fun _ => ℕ → Fin K.numStates) π πs
            (⟨idx.val - m, by have hlt := idx.isLt; omega⟩ : Fin (n + 1)))) =
        (fun idx : Fin (n + (m + 1)) =>
          if h : idx.val < m + 1 then
            Fin.cons (α := fun _ => Trace (APVal AP)) t trs
              (⟨m + 1 - 1 - idx.val, by omega⟩ : Fin (m + 1))
          else pathTrace K (πs (⟨idx.val - (m + 1), by have hlt := idx.isLt; omega⟩ : Fin n))) := by
      intro t π ht trs
      funext idx
      by_cases hlt : idx.val < m
      · have hlt' : idx.val < m + 1 := by omega
        simp only [hlt, hlt', ↓reduceDIte]
        have hsub : (⟨m + 1 - 1 - idx.val, by omega⟩ : Fin (m + 1)) =
            Fin.succ ⟨m - 1 - idx.val, by omega⟩ := by apply Fin.ext; simp; omega
        rw [hsub, Fin.cons_succ]
      · by_cases heq : idx.val = m
        · have hlt' : idx.val < m + 1 := by omega
          simp only [hlt, hlt', ↓reduceDIte]
          have h0 : (⟨m + 1 - 1 - idx.val, by omega⟩ : Fin (m + 1)) = 0 := by
            apply Fin.ext; simp; omega
          have h0' : (⟨idx.val - m, by have := idx.isLt; omega⟩ : Fin (n + 1)) = 0 := by
            apply Fin.ext; simp; omega
          rw [h0, h0', Fin.cons_zero, Fin.cons_zero, ht]
        · have hge : ¬ idx.val < m + 1 := by omega
          simp only [hlt, hge, ↓reduceDIte]
          have hs : (⟨idx.val - m, by have := idx.isLt; omega⟩ : Fin (n + 1)) =
              Fin.succ ⟨idx.val - (m + 1), by have := idx.isLt; omega⟩ := by
            apply Fin.ext; simp; omega
          rw [hs, Fin.cons_succ]
    simp only [wrapHyperCTLPrefix, evalQuantPrefix]
    cases hq0 : qs 0 with
    | true =>
      simp only [↓reduceIte, evalHyperCTLStar, hanc]
      constructor
      · rintro ⟨π, hπ, hsub⟩
        have hanc' : ∀ i : Fin (n + 1), (Fin.cons (α := fun _ => ℕ → Fin K.numStates) π πs i) 0 = K.init :=
          fun i => Fin.cases hπ.1 (fun j => hanchor j) i
        have hih := (ih (fun i => qs i.succ) (Fin.cons π πs) hanc' _ P' hcast_P).mp hsub
        refine ⟨pathTrace K π, ⟨π, hπ, rfl⟩, ?_⟩
        simpa [P', hcomb (pathTrace K π) π rfl] using hih
      · rintro ⟨t, ⟨π, hπ, ht⟩, hsub⟩
        have hanc' : ∀ i : Fin (n + 1), (Fin.cons (α := fun _ => ℕ → Fin K.numStates) π πs i) 0 = K.init :=
          fun i => Fin.cases hπ.1 (fun j => hanchor j) i
        refine ⟨π, hπ, (ih (fun i => qs i.succ) (Fin.cons π πs) hanc' _ P' hcast_P).mpr ?_⟩
        simpa [P', hcomb t π ht] using hsub
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalHyperCTLStar, hanc]
      constructor
      · rintro hall t ⟨π, hπ, ht⟩
        have hanc' : ∀ i : Fin (n + 1), (Fin.cons (α := fun _ => ℕ → Fin K.numStates) π πs i) 0 = K.init :=
          fun i => Fin.cases hπ.1 (fun j => hanchor j) i
        have hih := (ih (fun i => qs i.succ) (Fin.cons π πs) hanc' _ P' hcast_P).mp (hall π hπ)
        simpa [P', hcomb t π ht] using hih
      · intro hall π hπ
        have hanc' : ∀ i : Fin (n + 1), (Fin.cons (α := fun _ => ℕ → Fin K.numStates) π πs i) 0 = K.init :=
          fun i => Fin.cases hπ.1 (fun j => hanchor j) i
        refine (ih (fun i => qs i.succ) (Fin.cons π πs) hanc' _ P' hcast_P).mpr ?_
        simpa [P', hcomb (pathTrace K π) π rfl] using hall (pathTrace K π) ⟨π, hπ, rfl⟩

/-- **Exact Semantic Preservation of `HyperLTL ⊆ HyperCTL*` (CFKMRS 2014):**
For every finite Kripke structure `K` and `HyperLTL` sentence `φ`,
`kripkeSatHyperCTLStar K (embedHyperLTL φ) ↔ evalHyperLTL K.traces φ`. -/
theorem embedHyperLTL_correct {AP : Type} (K : FinKripke AP) {k : ℕ} (φ : HyperLTLFormula AP k) :
    kripkeSatHyperCTLStar K (embedHyperLTL φ) ↔ evalHyperLTL K.traces φ := by
  unfold kripkeSatHyperCTLStar embedHyperLTL evalHyperLTL
  let P : (Fin (0 + k) → Trace (APVal AP)) → Prop :=
    fun T => evalMatrix (fun i : Fin k => T ⟨k - 1 - i.val, by omega⟩) 0 φ.matrix
  have hP : ∀ Q : Fin (0 + k) → ℕ → Fin K.numStates,
      evalHyperCTLStar K Q (cast (by simp) (embedMatrix φ.matrix)) ↔
        P (fun idx => pathTrace K (Q idx)) := by
    intro Q
    have hbody : ∀ (k' : ℕ) (hk : k = k') (Q' : Fin k' → ℕ → Fin K.numStates),
        evalHyperCTLStar K Q' (cast (by rw [hk]) (embedMatrix φ.matrix)) ↔
          evalMatrix (fun i : Fin k => pathTrace K (Q' ⟨k - 1 - i.val, by omega⟩)) 0 φ.matrix := by
      rintro _ rfl Q'
      have h0 : shiftPaths (K := K) 0 Q' = Q' := by funext i t; simp [shiftPaths]
      have h := evalHyperCTLStar_embedMatrix K Q' 0 φ.matrix
      rw [h0] at h
      have hrev : ∀ i : Fin k, i.rev = ⟨k - 1 - i.val, by omega⟩ := fun i => by
        apply Fin.ext; simp [Fin.rev]; omega
      simpa [hrev] using h
    exact hbody (0 + k) (Nat.zero_add k).symm Q
  have hw := wrapHyperCTLPrefix_trace_dep K φ.quants Fin.elim0 (fun i => i.elim0)
    (cast (by simp) (embedMatrix φ.matrix)) P hP
  rw [hw]
  have heq : ∀ trs : Fin k → Trace (APVal AP),
      P (fun idx : Fin (0 + k) =>
        if h : idx.val < k then trs ⟨k - 1 - idx.val, by omega⟩
        else pathTrace K (Fin.elim0 ⟨idx.val - k, by omega⟩)) ↔
      evalMatrix trs 0 φ.matrix := by
    intro trs
    have hfun : (fun i : Fin k =>
        if h : (k - 1 - i.val) < k then trs ⟨k - 1 - (k - 1 - i.val), by omega⟩
        else pathTrace K (Fin.elim0 ⟨(k - 1 - i.val) - k, by omega⟩)) = trs := by
      funext i
      have hlt : k - 1 - i.val < k := by omega
      simp only [hlt, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    dsimp only [P]
    rw [hfun]
  have hcongr : ∀ (m : ℕ) (qs : Fin m → Bool) (A B : (Fin m → Trace (APVal AP)) → Prop),
      (∀ trs, A trs ↔ B trs) → (evalQuantPrefix K.traces m qs A ↔ evalQuantPrefix K.traces m qs B) := by
    intro m
    induction m with
    | zero => intro _ _ _ hab; exact hab Fin.elim0
    | succ m ih =>
      intro qs A B hab
      simp only [evalQuantPrefix]
      split_ifs
      · exact exists_congr fun t => and_congr_right fun _ =>
          ih _ _ _ (fun trs => hab (Fin.cons t trs))
      · exact forall_congr' fun t => imp_congr_right fun _ =>
          ih _ _ _ (fun trs => hab (Fin.cons t trs))
  exact hcongr k φ.quants _ _ heq

/-- Branching Kripke witness `K_A` (`4` states over `Unit`): `0 (F) → 1 (F) → {2 (T loop), 3 (F loop)}`.
At step `1` on state `1`, BOTH `p = true` and `p = false` remain reachable in one step. -/
def kripkeBranchA : FinKripke Unit where
  numStates := 4
  init := ⟨0, by decide⟩
  rel := fun s s' =>
    match s.val, s'.val with
    | 0, 1 => true
    | 1, 2 => true
    | 1, 3 => true
    | 2, 2 => true
    | 3, 3 => true
    | _, _ => false
  label := fun s _ => decide (s.val = 2)
  total := fun s =>
    match s with
    | ⟨0, _⟩ => ⟨⟨1, by decide⟩, rfl⟩
    | ⟨1, _⟩ => ⟨⟨2, by decide⟩, rfl⟩
    | ⟨2, _⟩ => ⟨⟨2, by decide⟩, rfl⟩
    | ⟨3, _⟩ => ⟨⟨3, by decide⟩, rfl⟩

/-- Branching Kripke witness `K_B` (`5` states over `Unit`): `0 (F) → {1 (F) → 3 (T loop), 2 (F) → 4 (F loop)}`.
Has the EXACT same trace set as `kripkeBranchA`, yet commits at step `1` before the `p` bit is exposed. -/
def kripkeBranchB : FinKripke Unit where
  numStates := 5
  init := ⟨0, by decide⟩
  rel := fun s s' =>
    match s.val, s'.val with
    | 0, 1 => true
    | 0, 2 => true
    | 1, 3 => true
    | 2, 4 => true
    | 3, 3 => true
    | 4, 4 => true
    | _, _ => false
  label := fun s _ => decide (s.val = 3)
  total := fun s =>
    match s with
    | ⟨0, _⟩ => ⟨⟨1, by decide⟩, rfl⟩
    | ⟨1, _⟩ => ⟨⟨3, by decide⟩, rfl⟩
    | ⟨2, _⟩ => ⟨⟨4, by decide⟩, rfl⟩
    | ⟨3, _⟩ => ⟨⟨3, by decide⟩, rfl⟩
    | ⟨4, _⟩ => ⟨⟨4, by decide⟩, rfl⟩

/-- The two shared observable traces of `kripkeBranchA` and `kripkeBranchB`. -/
def branchTraceTrue : Trace (APVal Unit) := fun n _ => decide (2 ≤ n)

/-- The all-false observable trace of `kripkeBranchA` and `kripkeBranchB`. -/
def branchTraceFalse : Trace (APVal Unit) := fun _ _ => false

/-- Exact trace-set equality: `kripkeBranchA.traces = kripkeBranchB.traces`. -/
theorem kripkeBranchA_traces_eq_B : kripkeBranchA.traces = kripkeBranchB.traces := by
  have hA : kripkeBranchA.traces = {branchTraceTrue, branchTraceFalse} := by
    ext t
    simp only [FinKripke.traces, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨π, ⟨h0, hrel⟩, rfl⟩
      have h1 : π 1 = ⟨1, by decide⟩ := by
        have hr := hrel 0; rw [h0] at hr
        match h : π 1 with
        | ⟨1, _⟩ => rfl
        | ⟨0, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [kripkeBranchA, h] at hr
      have h2 : π 2 = ⟨2, by decide⟩ ∨ π 2 = ⟨3, by decide⟩ := by
        have hr := hrel 1; rw [h1] at hr
        match h : π 2 with
        | ⟨2, _⟩ => exact Or.inl rfl
        | ⟨3, _⟩ => exact Or.inr rfl
        | ⟨0, _⟩ | ⟨1, _⟩ => simp [kripkeBranchA, h] at hr
      rcases h2 with h2t | h2f
      · left
        have hge : ∀ n ≥ 2, π n = ⟨2, by decide⟩ := by
          intro n hn
          induction n with
          | zero => omega
          | succ n ih =>
            by_cases h2n : n = 1
            · subst h2n; exact h2t
            · have hr := hrel n; rw [ih (by omega)] at hr
              match h : π (n + 1) with
              | ⟨2, _⟩ => rfl
              | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ => simp [kripkeBranchA, h] at hr
        funext n u
        match n with
        | 0 => simp [pathTrace, h0, kripkeBranchA, branchTraceTrue]
        | 1 => simp [pathTrace, h1, kripkeBranchA, branchTraceTrue]
        | n + 2 => simp [pathTrace, hge (n + 2) (by omega), kripkeBranchA, branchTraceTrue]
      · right
        have hge : ∀ n ≥ 2, π n = ⟨3, by decide⟩ := by
          intro n hn
          induction n with
          | zero => omega
          | succ n ih =>
            by_cases h2n : n = 1
            · subst h2n; exact h2f
            · have hr := hrel n; rw [ih (by omega)] at hr
              match h : π (n + 1) with
              | ⟨3, _⟩ => rfl
              | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [kripkeBranchA, h] at hr
        funext n u
        match n with
        | 0 => simp [pathTrace, h0, kripkeBranchA, branchTraceFalse]
        | 1 => simp [pathTrace, h1, kripkeBranchA, branchTraceFalse]
        | n + 2 => simp [pathTrace, hge (n + 2) (by omega), kripkeBranchA, branchTraceFalse]
    · rintro (rfl | rfl)
      · refine ⟨fun n => match n with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ + 2 => ⟨2, by decide⟩,
          ⟨rfl, fun n => by match n with | 0 | 1 | _ + 2 => rfl⟩, ?_⟩
        funext n u; match n with | 0 | 1 | _ + 2 => rfl
      · refine ⟨fun n => match n with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ + 2 => ⟨3, by decide⟩,
          ⟨rfl, fun n => by match n with | 0 | 1 | _ + 2 => rfl⟩, ?_⟩
        funext n u; match n with | 0 | 1 | _ + 2 => rfl
  have hB : kripkeBranchB.traces = {branchTraceTrue, branchTraceFalse} := by
    ext t
    simp only [FinKripke.traces, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨π, ⟨h0, hrel⟩, rfl⟩
      have h1 : π 1 = ⟨1, by decide⟩ ∨ π 1 = ⟨2, by decide⟩ := by
        have hr := hrel 0; rw [h0] at hr
        match h : π 1 with
        | ⟨1, _⟩ => exact Or.inl rfl
        | ⟨2, _⟩ => exact Or.inr rfl
        | ⟨0, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => simp [kripkeBranchB, h] at hr
      rcases h1 with h1a | h1b
      · left
        have h2 : π 2 = ⟨3, by decide⟩ := by
          have hr := hrel 1; rw [h1a] at hr
          match h : π 2 with
          | ⟨3, _⟩ => rfl
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ => simp [kripkeBranchB, h] at hr
        have hge : ∀ n ≥ 2, π n = ⟨3, by decide⟩ := by
          intro n hn
          induction n with
          | zero => omega
          | succ n ih =>
            by_cases h2n : n = 1
            · subst h2n; exact h2
            · have hr := hrel n; rw [ih (by omega)] at hr
              match h : π (n + 1) with
              | ⟨3, _⟩ => rfl
              | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ => simp [kripkeBranchB, h] at hr
        funext n u
        match n with
        | 0 => simp [pathTrace, h0, kripkeBranchB, branchTraceTrue]
        | 1 => simp [pathTrace, h1a, kripkeBranchB, branchTraceTrue]
        | n + 2 => simp [pathTrace, hge (n + 2) (by omega), kripkeBranchB, branchTraceTrue]
      · right
        have h2 : π 2 = ⟨4, by decide⟩ := by
          have hr := hrel 1; rw [h1b] at hr
          match h : π 2 with
          | ⟨4, _⟩ => rfl
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [kripkeBranchB, h] at hr
        have hge : ∀ n ≥ 2, π n = ⟨4, by decide⟩ := by
          intro n hn
          induction n with
          | zero => omega
          | succ n ih =>
            by_cases h2n : n = 1
            · subst h2n; exact h2
            · have hr := hrel n; rw [ih (by omega)] at hr
              match h : π (n + 1) with
              | ⟨4, _⟩ => rfl
              | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [kripkeBranchB, h] at hr
        funext n u
        match n with
        | 0 => simp [pathTrace, h0, kripkeBranchB, branchTraceFalse]
        | 1 => simp [pathTrace, h1b, kripkeBranchB, branchTraceFalse]
        | n + 2 => simp [pathTrace, hge (n + 2) (by omega), kripkeBranchB, branchTraceFalse]
    · rintro (rfl | rfl)
      · refine ⟨fun n => match n with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ + 2 => ⟨3, by decide⟩,
          ⟨rfl, fun n => by match n with | 0 | 1 | _ + 2 => rfl⟩, ?_⟩
        funext n u; match n with | 0 | 1 | _ + 2 => rfl
      · refine ⟨fun n => match n with | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩ | _ + 2 => ⟨4, by decide⟩,
          ⟨rfl, fun n => by match n with | 0 | 1 | _ + 2 => rfl⟩, ?_⟩
        funext n u; match n with | 0 | 1 | _ + 2 => rfl
  rw [hA, hB]

/-- Separating branching `HyperCTL*` formula:
`∃π₀. X ((∃π₁. X p(π₁)) ∧ (∃π₂. X ¬p(π₂)))`. -/
def hyperCTLStar_branchWitness : HyperCTLStar Unit 0 :=
  .existsPath (.next (.and
    (.existsPath (.next (.atom () ⟨0, by decide⟩)))
    (.existsPath (.next (.neg (.atom () ⟨0, by decide⟩))))))

/-- **Strict Expressiveness Separation `HyperLTL ⊊ HyperCTL*` (CFKMRS 2014):**
`kripkeBranchA` and `kripkeBranchB` agree on EVERY `HyperLTL` sentence, yet
`hyperCTLStar_branchWitness` holds on `kripkeBranchA` and fails on `kripkeBranchB`. -/
theorem hyperCTLStar_strictly_more_expressive_than_hyperLTL :
    (∀ {k : ℕ} (φ : HyperLTLFormula Unit k),
      evalHyperLTL kripkeBranchA.traces φ ↔ evalHyperLTL kripkeBranchB.traces φ) ∧
    kripkeSatHyperCTLStar kripkeBranchA hyperCTLStar_branchWitness ∧
    ¬ kripkeSatHyperCTLStar kripkeBranchB hyperCTLStar_branchWitness := by
  refine ⟨fun φ => hyperLTL_trace_invariant kripkeBranchA kripkeBranchB kripkeBranchA_traces_eq_B φ,
    ?_, ?_⟩
  · simp only [kripkeSatHyperCTLStar, hyperCTLStar_branchWitness, evalHyperCTLStar, anchorState,
      shiftPaths]
    refine ⟨fun n => match n with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ + 2 => ⟨2, by decide⟩,
      ⟨rfl, fun n => by match n with | 0 | 1 | _ + 2 => rfl⟩, ?_, ?_⟩
    · refine ⟨fun n => match n with | 0 => ⟨1, by decide⟩ | _ + 1 => ⟨2, by decide⟩,
        ⟨rfl, fun n => by match n with | 0 | _ + 1 => rfl⟩, rfl⟩
    · refine ⟨fun n => match n with | 0 => ⟨1, by decide⟩ | _ + 1 => ⟨3, by decide⟩,
        ⟨rfl, fun n => by match n with | 0 | _ + 1 => rfl⟩, by decide⟩
  · simp only [kripkeSatHyperCTLStar, hyperCTLStar_branchWitness, evalHyperCTLStar, anchorState,
      shiftPaths]
    rintro ⟨π₀, ⟨h0, hrel0⟩, ⟨π₁, ⟨h1, hrel1⟩, hp1⟩, ⟨π₂, ⟨h2, hrel2⟩, hp2⟩⟩
    have h1' : π₁ 0 = π₀ 1 := by simpa using h1
    have h2' : π₂ 0 = π₀ 1 := by simpa using h2
    have hstep0 : π₀ 1 = ⟨1, by decide⟩ ∨ π₀ 1 = ⟨2, by decide⟩ := by
      have hr := hrel0 0; rw [h0] at hr
      match h : π₀ 1 with
      | ⟨1, _⟩ => exact Or.inl rfl
      | ⟨2, _⟩ => exact Or.inr rfl
      | ⟨0, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => simp [kripkeBranchB, h] at hr
    rcases hstep0 with h1s | h2s
    · have hr2 := hrel2 0; rw [h2', h1s] at hr2
      have hπ21 : π₂ 1 = ⟨3, by decide⟩ := by
        match h : π₂ 1 with
        | ⟨3, _⟩ => rfl
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ => simp [kripkeBranchB, h] at hr2
      have hp2' : ¬ kripkeBranchB.label (π₂ 1) () = true := by simpa using hp2
      exact hp2' (by simp [hπ21, kripkeBranchB])
    · have hr1 := hrel1 0; rw [h1', h2s] at hr1
      have hπ11 : π₁ 1 = ⟨4, by decide⟩ := by
        match h : π₁ 1 with
        | ⟨4, _⟩ => rfl
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [kripkeBranchB, h] at hr1
      have hp1' : kripkeBranchB.label (π₁ 1) () = true := by simpa using hp1
      simp [hπ11, kripkeBranchB] at hp1'

/-! ## Section 3: Weak Alternating Büchi Automata (`ABW`) & Synchronous `HyperLTL` Model Checking -/

/-! ### 3A. Positive Boolean Formulas and Linear-Size `LTLMatrix → ABW` Translation (FRS 2015) -/

/-- Positive Boolean formulas over a finite state type `Q`. -/
inductive PosBool (Q : Type) : Type where
  -- Constant `⊤`.
  | tt : PosBool Q
  -- Constant `⊥`.
  | ff : PosBool Q
  -- State variable `q`.
  | var : Q → PosBool Q
  -- Positive conjunction.
  | and : PosBool Q → PosBool Q → PosBool Q
  -- Positive disjunction.
  | or : PosBool Q → PosBool Q → PosBool Q
  deriving DecidableEq, Repr

/-- Evaluates a `PosBool Q` formula under a Boolean valuation `v : Q → Bool`. -/
def PosBool.eval {Q : Type} (v : Q → Bool) : PosBool Q → Bool
  | .tt => true
  | .ff => false
  | .var q => v q
  | .and e₁ e₂ => e₁.eval v && e₂.eval v
  | .or e₁ e₂ => e₁.eval v || e₂.eval v

/-- Monotonicity of `PosBool.eval` under pointwise Boolean implication. -/
theorem PosBool.eval_mono {Q : Type} {v₁ v₂ : Q → Bool}
    (hle : ∀ q, v₁ q = true → v₂ q = true) :
    ∀ e : PosBool Q, e.eval v₁ = true → e.eval v₂ = true
  | .tt, _ => rfl
  | .ff, h => by simp [PosBool.eval] at h
  | .var q, h => hle q h
  | .and e₁ e₂, h => by
    simp only [PosBool.eval, Bool.and_eq_true] at h ⊢
    exact ⟨PosBool.eval_mono hle e₁ h.1, PosBool.eval_mono hle e₂ h.2⟩
  | .or e₁ e₂, h => by
    simp only [PosBool.eval, Bool.or_eq_true] at h ⊢
    exact h.elim (fun h1 => Or.inl (PosBool.eval_mono hle e₁ h1))
      (fun h2 => Or.inr (PosBool.eval_mono hle e₂ h2))

/-- Alternating Büchi Word Automaton (`ABW`) over alphabet `α` with `states` states. -/
structure ABW (α : Type) where
  -- Number of states.
  states : ℕ
  -- Initial positive Boolean obligation over `Fin states`.
  init : PosBool (Fin states)
  -- Transition function `delta q a` returning a positive Boolean obligation on next states.
  delta : Fin states → α → PosBool (Fin states)
  -- Büchi accepting-state predicate (`true` = accepting, `false` = rejecting).
  accept : Fin states → Bool

/-- Run-DAG acceptance for an `ABW α` on an infinite word `w : OmegaWord α`:
a level-indexed set of active states `V : ℕ → Fin A.states → Bool` and edge relation
`E : ℕ → Fin A.states → Fin A.states → Bool` satisfying initial obligations, transition
satisfaction, closure of edges inside `V`, and Büchi acceptance on every infinite branch. -/
def ABW.Accepts {α : Type} (A : ABW α) (w : OmegaWord α) : Prop :=
  ∃ (V : ℕ → Fin A.states → Bool) (E : ℕ → Fin A.states → Fin A.states → Bool),
    A.init.eval (V 0) = true ∧
    (∀ t q, V t q = true →
      (A.delta q (w t)).eval (E t q) = true ∧
      ∀ q', E t q q' = true → V (t + 1) q' = true) ∧
    (∀ (t₀ : ℕ) (ρ : ℕ → Fin A.states),
      V t₀ (ρ 0) = true →
      (∀ i, E (t₀ + i) (ρ i) (ρ (i + 1)) = true) →
      InfOften (fun i => A.accept (ρ i) = true))

/-- Negation-normal-form LTL formula over `AP` and `k` trace variables (`until` and `release`
duals, negations pushed to atoms). -/
inductive LTLNNF (AP : Type) (k : ℕ) : Type where
  -- Constant `⊤`.
  | tt : LTLNNF AP k
  -- Constant `⊥`.
  | ff : LTLNNF AP k
  -- Positive atom `p_i`.
  | posAtom : AP → Fin k → LTLNNF AP k
  -- Negated atom `¬p_i`.
  | negAtom : AP → Fin k → LTLNNF AP k
  -- Conjunction `φ₁ ∧ φ₂`.
  | and : LTLNNF AP k → LTLNNF AP k → LTLNNF AP k
  -- Disjunction `φ₁ ∨ φ₂`.
  | or : LTLNNF AP k → LTLNNF AP k → LTLNNF AP k
  -- Synchronous next `X φ`.
  | next : LTLNNF AP k → LTLNNF AP k
  -- Strong until `φ₁ U φ₂`.
  | until : LTLNNF AP k → LTLNNF AP k → LTLNNF AP k
  -- Dual weak release `φ₁ R φ₂` (`¬(¬φ₁ U ¬φ₂)`).
  | release : LTLNNF AP k → LTLNNF AP k → LTLNNF AP k
  deriving DecidableEq, Repr

/-- Syntactic size of an `LTLNNF` formula. -/
def LTLNNF.size {AP : Type} {k : ℕ} : LTLNNF AP k → ℕ
  | .tt | .ff | .posAtom _ _ | .negAtom _ _ => 1
  | .next φ => 1 + φ.size
  | .and φ₁ φ₂ | .or φ₁ φ₂ | .until φ₁ φ₂ | .release φ₁ φ₂ => 1 + φ₁.size + φ₂.size

/-- Synchronous semantics of `LTLNNF AP k`. -/
def evalNNF {AP : Type} {k : ℕ} (πs : Fin k → Trace (APVal AP)) : ℕ → LTLNNF AP k → Prop
  | _, .tt => True
  | _, .ff => False
  | t, .posAtom p i => πs i t p = true
  | t, .negAtom p i => πs i t p = false
  | t, .and φ₁ φ₂ => evalNNF πs t φ₁ ∧ evalNNF πs t φ₂
  | t, .or φ₁ φ₂ => evalNNF πs t φ₁ ∨ evalNNF πs t φ₂
  | t, .next φ => evalNNF πs (t + 1) φ
  | t, .until φ₁ φ₂ => ∃ j ≥ t, evalNNF πs j φ₂ ∧ ∀ r, t ≤ r → r < j → evalNNF πs r φ₁
  | t, .release φ₁ φ₂ => ∀ j ≥ t, evalNNF πs j φ₂ ∨ ∃ r, t ≤ r ∧ r < j ∧ evalNNF πs r φ₁

/-- Converts an `LTLMatrix` (with polarity `pol = true` for positive, `false` for negated) to
`LTLNNF` without exponential blowup (`size ≤ 2 * ψ.size`). -/
def toNNF {AP : Type} {k : ℕ} : Bool → LTLMatrix AP k → LTLNNF AP k
  | true, .tt => .tt
  | false, .tt => .ff
  | true, .atom p i => .posAtom p i
  | false, .atom p i => .negAtom p i
  | pol, .neg ψ => toNNF (!pol) ψ
  | true, .and ψ₁ ψ₂ => .and (toNNF true ψ₁) (toNNF true ψ₂)
  | false, .and ψ₁ ψ₂ => .or (toNNF false ψ₁) (toNNF false ψ₂)
  | pol, .next ψ => .next (toNNF pol ψ)
  | true, .until ψ₁ ψ₂ => .until (toNNF true ψ₁) (toNNF true ψ₂)
  | false, .until ψ₁ ψ₂ => .release (toNNF false ψ₁) (toNNF false ψ₂)

/-- Linear size bound: `(toNNF pol ψ).size ≤ ψ.size` (in fact `toNNF` strictly never expands AST
size!). -/
theorem toNNF_size_le {AP : Type} {k : ℕ} :
    ∀ (pol : Bool) (ψ : LTLMatrix AP k), (toNNF pol ψ).size ≤ ψ.size
  | true, .tt | false, .tt | true, .atom _ _ | false, .atom _ _ => Nat.le_refl 1
  | pol, .neg ψ => by
    have h := toNNF_size_le (!pol) ψ; simp only [toNNF, LTLMatrix.size]; omega
  | true, .and ψ₁ ψ₂ => by
    have h1 := toNNF_size_le true ψ₁; have h2 := toNNF_size_le true ψ₂
    simp only [toNNF, LTLNNF.size, LTLMatrix.size]; omega
  | false, .and ψ₁ ψ₂ => by
    have h1 := toNNF_size_le false ψ₁; have h2 := toNNF_size_le false ψ₂
    simp only [toNNF, LTLNNF.size, LTLMatrix.size]; omega
  | pol, .next ψ => by
    have h1 := toNNF_size_le pol ψ; simp only [toNNF, LTLNNF.size, LTLMatrix.size]; omega
  | true, .until ψ₁ ψ₂ => by
    have h1 := toNNF_size_le true ψ₁; have h2 := toNNF_size_le true ψ₂
    simp only [toNNF, LTLNNF.size, LTLMatrix.size]; omega
  | false, .until ψ₁ ψ₂ => by
    have h1 := toNNF_size_le false ψ₁; have h2 := toNNF_size_le false ψ₂
    simp only [toNNF, LTLNNF.size, LTLMatrix.size]; omega

/-- Exact semantic preservation of `toNNF`. -/
theorem evalNNF_toNNF {AP : Type} {k : ℕ} (πs : Fin k → Trace (APVal AP)) :
    ∀ (pol : Bool) (t : ℕ) (ψ : LTLMatrix AP k),
      evalNNF πs t (toNNF pol ψ) ↔ (if pol then evalMatrix πs t ψ else ¬ evalMatrix πs t ψ)
  | true, _, .tt => by simp [toNNF, evalNNF, evalMatrix]
  | false, _, .tt => by simp [toNNF, evalNNF, evalMatrix]
  | true, t, .atom p i => by simp [toNNF, evalNNF, evalMatrix]
  | false, t, .atom p i => by
    simp only [toNNF, evalNNF, evalMatrix, Bool.false_eq_true, ↓reduceIte]
    cases πs i t p <;> simp
  | pol, t, .neg ψ => by
    simp only [toNNF, evalMatrix]
    rw [evalNNF_toNNF πs (!pol) t ψ]
    cases pol <;> simp
  | true, t, .and ψ₁ ψ₂ => by
    simp [toNNF, evalNNF, evalMatrix, evalNNF_toNNF πs true t ψ₁, evalNNF_toNNF πs true t ψ₂]
  | false, t, .and ψ₁ ψ₂ => by
    simp only [toNNF, evalNNF, evalMatrix, Bool.false_eq_true, ↓reduceIte,
      evalNNF_toNNF πs false t ψ₁, evalNNF_toNNF πs false t ψ₂]
    tauto
  | pol, t, .next ψ => by
    simp only [toNNF, evalNNF, evalMatrix]
    exact evalNNF_toNNF πs pol (t + 1) ψ
  | true, t, .until ψ₁ ψ₂ => by
    simp only [toNNF, evalNNF, evalMatrix, ↓reduceIte]
    exact exists_congr fun j => and_congr_right fun _ =>
      and_congr (by simpa using evalNNF_toNNF πs true j ψ₂)
        (forall_congr' fun r => imp_congr_right fun _ => imp_congr_right fun _ =>
          by simpa using evalNNF_toNNF πs true r ψ₁)
  | false, t, .until ψ₁ ψ₂ => by
    simp only [toNNF, evalNNF, evalMatrix, Bool.false_eq_true, ↓reduceIte]
    have h2 : ∀ j, evalNNF πs j (toNNF false ψ₂) ↔ ¬ evalMatrix πs j ψ₂ := fun j => by
      simpa using evalNNF_toNNF πs false j ψ₂
    have h1 : ∀ r, evalNNF πs r (toNNF false ψ₁) ↔ ¬ evalMatrix πs r ψ₁ := fun r => by
      simpa using evalNNF_toNNF πs false r ψ₁
    simp only [h1, h2]
    constructor
    · rintro hall ⟨j, hj, hψ₂, hprev⟩
      rcases hall j hj with hn2 | ⟨r, htr, hrj, hn1⟩
      · exact hn2 hψ₂
      · exact hn1 (hprev r htr hrj)
    · intro hnot j hj
      by_cases hψ₂ : evalMatrix πs j ψ₂
      · right
        by_contra hnone
        push Not at hnone
        exact hnot ⟨j, hj, hψ₂, fun r htr hrj => hnone r htr hrj⟩
      · exact Or.inl hψ₂

/-- Ordered list of all subformulas of an `LTLNNF` formula (root at index `0`, children strictly
after their parent). -/
def subformulas {AP : Type} {k : ℕ} : LTLNNF AP k → List (LTLNNF AP k)
  | .tt => [.tt]
  | .ff => [.ff]
  | .posAtom p i => [.posAtom p i]
  | .negAtom p i => [.negAtom p i]
  | .next φ => .next φ :: subformulas φ
  | .and φ₁ φ₂ => .and φ₁ φ₂ :: (subformulas φ₁ ++ subformulas φ₂)
  | .or φ₁ φ₂ => .or φ₁ φ₂ :: (subformulas φ₁ ++ subformulas φ₂)
  | .until φ₁ φ₂ => .until φ₁ φ₂ :: (subformulas φ₁ ++ subformulas φ₂)
  | .release φ₁ φ₂ => .release φ₁ φ₂ :: (subformulas φ₁ ++ subformulas φ₂)

/-- Exact length of `subformulas φ` equals `φ.size`. -/
theorem subformulas_length {AP : Type} {k : ℕ} :
    ∀ φ : LTLNNF AP k, (subformulas φ).length = φ.size
  | .tt | .ff | .posAtom _ _ | .negAtom _ _ => rfl
  | .next φ => by simp [subformulas, LTLNNF.size, subformulas_length φ]; omega
  | .and φ₁ φ₂ | .or φ₁ φ₂ | .until φ₁ φ₂ | .release φ₁ φ₂ => by
    simp [subformulas, LTLNNF.size, subformulas_length φ₁, subformulas_length φ₂]; omega

/-- The head of `subformulas φ` is `φ` itself. -/
theorem subformulas_head {AP : Type} {k : ℕ} (φ : LTLNNF AP k) :
    (subformulas φ)[0]'(by rw [subformulas_length]; cases φ <;> simp [LTLNNF.size]) = φ := by
  cases φ <;> rfl

/-- Helper: strict size monotonicity for `subformulas` elements. -/
private theorem mem_subformulas_size_le {AP : Type} {k : ℕ} :
    ∀ {φ ψ : LTLNNF AP k}, ψ ∈ subformulas φ → ψ.size ≤ φ.size
  | .tt, _, h | .ff, _, h | .posAtom _ _, _, h | .negAtom _ _, _, h => by
    simp [subformulas] at h; subst h; exact Nat.le_refl _
  | .next φ, ψ, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_refl _
    · have := mem_subformulas_size_le h'; simp [LTLNNF.size]; omega
  | .and φ₁ φ₂, ψ, h | .or φ₁ φ₂, ψ, h | .until φ₁ φ₂, ψ, h | .release φ₁ φ₂, ψ, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_refl _
    · rcases List.mem_append.mp h' with h1 | h2
      · have := mem_subformulas_size_le h1; simp [LTLNNF.size]; omega
      · have := mem_subformulas_size_le h2; simp [LTLNNF.size]; omega

/-- Auxiliary positive-Boolean transition formula for `nnfToABW` indexed by `(subformulas root)`. -/
def nnfDeltaAux {AP : Type} {k : ℕ} (subs : List (LTLNNF AP k))
    (idxOf : LTLNNF AP k → Fin subs.length) (a : Fin k → APVal AP) :
    LTLNNF AP k → PosBool (Fin subs.length)
  | .tt => .tt
  | .ff => .ff
  | .posAtom p i => if a i p then .tt else .ff
  | .negAtom p i => if a i p then .ff else .tt
  | .and φ₁ φ₂ => .and (nnfDeltaAux subs idxOf a φ₁) (nnfDeltaAux subs idxOf a φ₂)
  | .or φ₁ φ₂ => .or (nnfDeltaAux subs idxOf a φ₁) (nnfDeltaAux subs idxOf a φ₂)
  | .next φ₁ => .var (idxOf φ₁)
  | .until φ₁ φ₂ =>
    .or (nnfDeltaAux subs idxOf a φ₂)
      (.and (nnfDeltaAux subs idxOf a φ₁) (.var (idxOf (.until φ₁ φ₂))))
  | .release φ₁ φ₂ =>
    .and (nnfDeltaAux subs idxOf a φ₂)
      (.or (nnfDeltaAux subs idxOf a φ₁) (.var (idxOf (.release φ₁ φ₂))))

/-- Finds the first index of `ψ` in `subs` (defaulting to `0` when absent). -/
def findSubIdx {AP : Type} [DecidableEq AP] {k : ℕ} (subs : List (LTLNNF AP k))
    (hne : 0 < subs.length) (ψ : LTLNNF AP k) : Fin subs.length :=
  match subs.idxOf? ψ with
  | some i =>
    if hi : i < subs.length then ⟨i, hi⟩ else ⟨0, hne⟩
  | none => ⟨0, hne⟩

/-- When `ψ ∈ subs`, `subs[findSubIdx subs hne ψ] = ψ`. -/
private theorem getElem_findSubIdx {AP : Type} [DecidableEq AP] {k : ℕ}
    (subs : List (LTLNNF AP k)) (hne : 0 < subs.length) {ψ : LTLNNF AP k} (hmem : ψ ∈ subs) :
    subs[(findSubIdx subs hne ψ).val]'(findSubIdx subs hne ψ).isLt = ψ := by
  unfold findSubIdx
  cases h : subs.idxOf? ψ with
  | none => exact absurd (List.idxOf?_eq_none_iff.mp h hmem) id
  | some i =>
    have hi : i < subs.length := (List.idxOf?_eq_some_iff.mp h).1
    simp only [hi, ↓reduceDIte]
    exact (List.idxOf?_eq_some_iff.mp h).2.1

/-- Whether an `LTLNNF` state is Büchi-accepting in the weak `ABW` (all states EXCEPT `until`). -/
def nnfIsAccepting {AP : Type} {k : ℕ} : LTLNNF AP k → Bool
  | .until _ _ => false
  | _ => true

/-- **Linear-Size Weak Alternating Büchi Automaton (`nnfToABW`, Vardi 1995 / FRS 2015):**
Constructs an `ABW (Fin k → APVal AP)` with EXACTLY `φ.size` states recognizing `φ`. -/
@[reducible] def nnfToABW {AP : Type} [DecidableEq AP] {k : ℕ} (φ : LTLNNF AP k) :
    ABW (Fin k → APVal AP) :=
  let subs := subformulas φ
  have hne : 0 < subs.length := by rw [subformulas_length]; cases φ <;> simp [LTLNNF.size]
  { states := subs.length
    init := .var ⟨0, hne⟩
    delta := fun q a => nnfDeltaAux subs (findSubIdx subs hne) a subs[q]
    accept := fun q => nnfIsAccepting subs[q] }

/-- **Linear-Size `LTLMatrix → ABW` Translation (FRS 2015, §3):**
Translates any `LTLMatrix AP k` into an `ABW (Fin k → APVal AP)` of state size `≤ ψ.size`. -/
def ltlToABW {AP : Type} [DecidableEq AP] {k : ℕ} (ψ : LTLMatrix AP k) : ABW (Fin k → APVal AP) :=
  nnfToABW (toNNF true ψ)

/-- Exact state-size bound of `nnfToABW`: `(nnfToABW φ).states = φ.size`. -/
theorem nnfToABW_states {AP : Type} [DecidableEq AP] {k : ℕ} (φ : LTLNNF AP k) :
    (nnfToABW φ).states = φ.size :=
  subformulas_length φ

/-- Linear state-size bound of `ltlToABW`: `(ltlToABW ψ).states ≤ ψ.size`. -/
theorem ltlToABW_states_le {AP : Type} [DecidableEq AP] {k : ℕ} (ψ : LTLMatrix AP k) :
    (ltlToABW ψ).states ≤ ψ.size := by
  rw [ltlToABW, nnfToABW_states]
  exact toNNF_size_le true ψ

/-- Helper: `φ` itself is always a member of `subformulas φ`. -/
private theorem self_mem_subformulas {AP : Type} {k : ℕ} (φ : LTLNNF AP k) :
    φ ∈ subformulas φ := by
  cases φ <;> simp [subformulas]

/-- Helper: transitivity of subformula membership (`subformulas` is downward closed). -/
private theorem subformulas_subset_of_mem {AP : Type} {k : ℕ} :
    ∀ {root ψ : LTLNNF AP k}, ψ ∈ subformulas root → ∀ χ ∈ subformulas ψ, χ ∈ subformulas root
  | .tt, _, h, _, hχ | .ff, _, h, _, hχ | .posAtom _ _, _, h, _, hχ
  | .negAtom _ _, _, h, _, hχ => by
    simp [subformulas] at h; subst h; exact hχ
  | .next φ, ψ, h, χ, hχ => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact hχ
    · exact List.mem_cons_of_mem _ (subformulas_subset_of_mem h' χ hχ)
  | .and φ₁ φ₂, ψ, h, χ, hχ | .or φ₁ φ₂, ψ, h, χ, hχ
  | .until φ₁ φ₂, ψ, h, χ, hχ | .release φ₁ φ₂, ψ, h, χ, hχ => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact hχ
    · rcases List.mem_append.mp h' with h1 | h2
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (subformulas_subset_of_mem h1 χ hχ))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (subformulas_subset_of_mem h2 χ hχ))

/-- Helper: semantic soundness of `nnfToABW` — any valid run DAG `(V, E)` guarantees `evalNNF`. -/
private theorem nnfToABW_sound_aux {AP : Type} [DecidableEq AP] {k : ℕ}
    (root : LTLNNF AP k) (w : OmegaWord (Fin k → APVal AP))
    (V : ℕ → Fin (nnfToABW root).states → Bool)
    (E : ℕ → Fin (nnfToABW root).states → Fin (nnfToABW root).states → Bool)
    (hstep : ∀ t q, V t q = true →
      ((nnfToABW root).delta q (w t)).eval (E t q) = true ∧
      ∀ q', E t q q' = true → V (t + 1) q' = true)
    (hacc : ∀ (t₀ : ℕ) (ρ : ℕ → Fin (nnfToABW root).states),
      V t₀ (ρ 0) = true →
      (∀ i, E (t₀ + i) (ρ i) (ρ (i + 1)) = true) →
      InfOften (fun i => (nnfToABW root).accept (ρ i) = true)) :
    let subs := subformulas root
    let hne : 0 < subs.length := by
      rw [subformulas_length]; cases root <;> simp [LTLNNF.size]
    let idx := findSubIdx subs hne
    ∀ (ψ : LTLNNF AP k), ψ ∈ subs →
      ∀ (t : ℕ) (v : Fin subs.length → Bool),
        (∀ q', v q' = true → V (t + 1) q' = true) →
        (nnfDeltaAux subs idx (w t) ψ).eval v = true →
        evalNNF (fun i n => w n i) t ψ := by
  intro subs hne idx ψ
  induction ψ with
  | tt => intro _ _ _ _ _; trivial
  | ff => intro _ _ _ _ hv; simp [nnfDeltaAux, PosBool.eval] at hv
  | posAtom p i =>
    intro _ t _ _ hv
    simp only [nnfDeltaAux] at hv
    cases h : w t i p with
    | false => rw [h] at hv; simp [PosBool.eval] at hv
    | true => exact h
  | negAtom p i =>
    intro _ t _ _ hv
    simp only [nnfDeltaAux] at hv
    cases h : w t i p with
    | true => rw [h] at hv; simp [PosBool.eval] at hv
    | false => exact h
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro hmem t v hvV hv
    have hm1 : φ₁ ∈ subs := subformulas_subset_of_mem hmem φ₁
      (List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_subformulas φ₁)))
    have hm2 : φ₂ ∈ subs := subformulas_subset_of_mem hmem φ₂
      (List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_subformulas φ₂)))
    simp only [nnfDeltaAux, PosBool.eval, Bool.and_eq_true] at hv
    exact ⟨ih₁ hm1 t v hvV hv.1, ih₂ hm2 t v hvV hv.2⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro hmem t v hvV hv
    have hm1 : φ₁ ∈ subs := subformulas_subset_of_mem hmem φ₁
      (List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_subformulas φ₁)))
    have hm2 : φ₂ ∈ subs := subformulas_subset_of_mem hmem φ₂
      (List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_subformulas φ₂)))
    simp only [nnfDeltaAux, PosBool.eval, Bool.or_eq_true] at hv
    exact hv.elim (fun h1 => Or.inl (ih₁ hm1 t v hvV h1)) (fun h2 => Or.inr (ih₂ hm2 t v hvV h2))
  | next φ₁ ih₁ =>
    intro hmem t v hvV hv
    have hm1 : φ₁ ∈ subs := subformulas_subset_of_mem hmem φ₁
      (List.mem_cons_of_mem _ (self_mem_subformulas φ₁))
    simp only [nnfDeltaAux, PosBool.eval] at hv
    have hV1 : V (t + 1) (idx φ₁) = true := hvV (idx φ₁) hv
    obtain ⟨hd, hE⟩ := hstep (t + 1) (idx φ₁) hV1
    have hsub : subs[(idx φ₁).val]'(idx φ₁).isLt = φ₁ := getElem_findSubIdx subs hne hm1
    change (nnfDeltaAux subs idx (w (t + 1)) subs[(idx φ₁).val]).eval (E (t + 1) (idx φ₁)) = true at hd
    rw [hsub] at hd
    exact ih₁ hm1 (t + 1) (E (t + 1) (idx φ₁)) hE hd
  | «until» φ₁ φ₂ ih₁ ih₂ =>
    intro hmem t v hvV hv
    have hm1 : φ₁ ∈ subs := subformulas_subset_of_mem hmem φ₁
      (List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_subformulas φ₁)))
    have hm2 : φ₂ ∈ subs := subformulas_subset_of_mem hmem φ₂
      (List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_subformulas φ₂)))
    have hself_eq : subs[(idx (.until φ₁ φ₂)).val]'(idx (.until φ₁ φ₂)).isLt = .until φ₁ φ₂ :=
      getElem_findSubIdx subs hne hmem
    have hfrom_self : ∀ t₀, V t₀ (idx (.until φ₁ φ₂)) = true →
        evalNNF (fun i n => w n i) t₀ (.until φ₁ φ₂) := by
      intro t₀ hVt₀
      by_contra hnot
      have hloop : ∀ i : ℕ, V (t₀ + i) (idx (.until φ₁ φ₂)) = true ∧
          E (t₀ + i) (idx (.until φ₁ φ₂)) (idx (.until φ₁ φ₂)) = true ∧
          ¬ evalNNF (fun i' n => w n i') (t₀ + i) (.until φ₁ φ₂) := by
        intro i
        induction i with
        | zero =>
          obtain ⟨hd, hE⟩ := hstep t₀ (idx (.until φ₁ φ₂)) hVt₀
          change (nnfDeltaAux subs idx (w t₀) subs[(idx (.until φ₁ φ₂)).val]).eval
            (E t₀ (idx (.until φ₁ φ₂))) = true at hd
          rw [hself_eq] at hd
          simp only [nnfDeltaAux, PosBool.eval, Bool.or_eq_true, Bool.and_eq_true] at hd
          rcases hd with h2 | ⟨_, hself⟩
          · exact absurd ⟨t₀, Nat.le_refl _, ih₂ hm2 t₀ _ hE h2, fun _ h1 h2 => by omega⟩ hnot
          · exact ⟨hVt₀, hself, hnot⟩
        | succ i ihi =>
          obtain ⟨hVi, hEi, hnoti⟩ := ihi
          obtain ⟨hd_prev, hE_prev⟩ := hstep (t₀ + i) (idx (.until φ₁ φ₂)) hVi
          have hVsucc : V (t₀ + (i + 1)) (idx (.until φ₁ φ₂)) = true := by
            simpa [Nat.add_assoc] using hE_prev (idx (.until φ₁ φ₂)) hEi
          change (nnfDeltaAux subs idx (w (t₀ + i)) subs[(idx (.until φ₁ φ₂)).val]).eval
            (E (t₀ + i) (idx (.until φ₁ φ₂))) = true at hd_prev
          rw [hself_eq] at hd_prev
          simp only [nnfDeltaAux, PosBool.eval, Bool.or_eq_true, Bool.and_eq_true] at hd_prev
          have hφ₁i : evalNNF (fun i' n => w n i') (t₀ + i) φ₁ := by
            rcases hd_prev with h2 | ⟨h1, _⟩
            · exact absurd ⟨t₀ + i, Nat.le_refl _, ih₂ hm2 (t₀ + i) _ hE_prev h2,
                fun _ h1 h2 => by omega⟩ hnoti
            · exact ih₁ hm1 (t₀ + i) _ hE_prev h1
          have hnot_succ : ¬ evalNNF (fun i' n => w n i') (t₀ + (i + 1)) (.until φ₁ φ₂) := by
            rintro ⟨j, hj, hj2, hj1⟩
            apply hnoti
            refine ⟨j, by omega, hj2, fun r hr1 hr2 => ?_⟩
            by_cases hreq : r = t₀ + i
            · subst hreq; exact hφ₁i
            · exact hj1 r (by omega) hr2
          obtain ⟨hd, hE⟩ := hstep (t₀ + (i + 1)) (idx (.until φ₁ φ₂)) hVsucc
          change (nnfDeltaAux subs idx (w (t₀ + (i + 1))) subs[(idx (.until φ₁ φ₂)).val]).eval
            (E (t₀ + (i + 1)) (idx (.until φ₁ φ₂))) = true at hd
          rw [hself_eq] at hd
          simp only [nnfDeltaAux, PosBool.eval, Bool.or_eq_true, Bool.and_eq_true] at hd
          rcases hd with h2 | ⟨_, hself⟩
          · exact absurd ⟨t₀ + (i + 1), Nat.le_refl _, ih₂ hm2 (t₀ + (i + 1)) _ hE h2,
              fun _ h1 h2 => by omega⟩ hnot_succ
          · exact ⟨hVsucc, hself, hnot_succ⟩
      have hinf := hacc t₀ (fun _ => idx (.until φ₁ φ₂)) hVt₀ (fun i => (hloop i).2.1)
      obtain ⟨k', _, hk'⟩ := hinf 0
      change nnfIsAccepting subs[(idx (.until φ₁ φ₂)).val] = true at hk'
      rw [hself_eq] at hk'
      cases hk'
    simp only [nnfDeltaAux, PosBool.eval, Bool.or_eq_true, Bool.and_eq_true] at hv
    rcases hv with h2 | ⟨h1, hself⟩
    · exact ⟨t, Nat.le_refl _, ih₂ hm2 t v hvV h2, fun _ h1 h2 => by omega⟩
    · have hφ₁ : evalNNF (fun i n => w n i) t φ₁ := ih₁ hm1 t v hvV h1
      obtain ⟨j, hj, hj2, hj1⟩ := hfrom_self (t + 1) (hvV (idx (.until φ₁ φ₂)) hself)
      refine ⟨j, by omega, hj2, fun r hr1 hr2 => ?_⟩
      by_cases hreq : r = t
      · subst hreq; exact hφ₁
      · exact hj1 r (by omega) hr2
  | release φ₁ φ₂ ih₁ ih₂ =>
    intro hmem t v hvV hv
    have hm1 : φ₁ ∈ subs := subformulas_subset_of_mem hmem φ₁
      (List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_subformulas φ₁)))
    have hm2 : φ₂ ∈ subs := subformulas_subset_of_mem hmem φ₂
      (List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_subformulas φ₂)))
    have hself_eq : subs[(idx (.release φ₁ φ₂)).val]'(idx (.release φ₁ φ₂)).isLt =
        .release φ₁ φ₂ :=
      getElem_findSubIdx subs hne hmem
    have hrel_step : ∀ (d t' : ℕ) (v' : Fin subs.length → Bool),
        (∀ q', v' q' = true → V (t' + 1) q' = true) →
        (nnfDeltaAux subs idx (w t') (.release φ₁ φ₂)).eval v' = true →
        evalNNF (fun i n => w n i) (t' + d) φ₂ ∨
          ∃ r, t' ≤ r ∧ r < t' + d ∧ evalNNF (fun i n => w n i) r φ₁ := by
      intro d
      induction d with
      | zero =>
        intro t' v' hvV' hv'
        simp only [nnfDeltaAux, PosBool.eval, Bool.and_eq_true] at hv'
        exact Or.inl (by simpa using ih₂ hm2 t' v' hvV' hv'.1)
      | succ d ihd =>
        intro t' v' hvV' hv'
        simp only [nnfDeltaAux, PosBool.eval, Bool.and_eq_true, Bool.or_eq_true] at hv'
        rcases hv'.2 with h1 | hself
        · exact Or.inr ⟨t', Nat.le_refl _, by omega, ih₁ hm1 t' v' hvV' h1⟩
        · have hV1 : V (t' + 1) (idx (.release φ₁ φ₂)) = true :=
            hvV' (idx (.release φ₁ φ₂)) hself
          obtain ⟨hd, hE⟩ := hstep (t' + 1) (idx (.release φ₁ φ₂)) hV1
          change (nnfDeltaAux subs idx (w (t' + 1)) subs[(idx (.release φ₁ φ₂)).val]).eval
            (E (t' + 1) (idx (.release φ₁ φ₂))) = true at hd
          rw [hself_eq] at hd
          rcases ihd (t' + 1) (E (t' + 1) (idx (.release φ₁ φ₂))) hE hd with h2 | ⟨r, hr1, hr2, hφ₁⟩
          · exact Or.inl (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2)
          · exact Or.inr ⟨r, by omega, by omega, hφ₁⟩
    intro j hj
    have hjEq : t + (j - t) = j := Nat.add_sub_of_le hj
    simpa [hjEq] using hrel_step (j - t) t v hvV hv

/-- Canonical witness edge set `nnfWitnessEdge` for a true `LTLNNF` subformula at time `t`,
strictly descending in `size` except on an unsatisfied `until` (strictly descending wait time) or
an unreleased `release` (which is Büchi-accepting). -/
noncomputable def nnfWitnessEdge {AP : Type} [DecidableEq AP] {k : ℕ}
    (subs : List (LTLNNF AP k)) (idx : LTLNNF AP k → Fin subs.length)
    (w : OmegaWord (Fin k → APVal AP)) (t : ℕ) :
    LTLNNF AP k → Fin subs.length → Bool
  | .tt | .ff | .posAtom _ _ | .negAtom _ _ => fun _ => false
  | .and φ₁ φ₂ => fun q => nnfWitnessEdge subs idx w t φ₁ q || nnfWitnessEdge subs idx w t φ₂ q
  | .or φ₁ φ₂ =>
    open Classical in
    if evalNNF (fun i n => w n i) t φ₁ then nnfWitnessEdge subs idx w t φ₁
    else nnfWitnessEdge subs idx w t φ₂
  | .next φ₁ => fun q => decide (q = idx φ₁)
  | .until φ₁ φ₂ =>
    open Classical in
    if evalNNF (fun i n => w n i) t φ₂ then nnfWitnessEdge subs idx w t φ₂
    else fun q => nnfWitnessEdge subs idx w t φ₁ q || decide (q = idx (.until φ₁ φ₂))
  | .release φ₁ φ₂ =>
    open Classical in
    if evalNNF (fun i n => w n i) t φ₁ then
      fun q => nnfWitnessEdge subs idx w t φ₂ q || nnfWitnessEdge subs idx w t φ₁ q
    else
      fun q => nnfWitnessEdge subs idx w t φ₂ q || decide (q = idx (.release φ₁ φ₂))

/-- Helper: `nnfWitnessEdge` satisfies `nnfDeltaAux`, stays inside true states, and obeys the
1-weak structural-descent invariant. -/
private theorem nnfWitnessEdge_spec {AP : Type} [DecidableEq AP] {k : ℕ}
    (root : LTLNNF AP k) (w : OmegaWord (Fin k → APVal AP)) :
    let subs := subformulas root
    let hne : 0 < subs.length := by
      rw [subformulas_length]; cases root <;> simp [LTLNNF.size]
    let idx := findSubIdx subs hne
    ∀ (ψ : LTLNNF AP k), ψ ∈ subs → ∀ t, evalNNF (fun i n => w n i) t ψ →
      (nnfDeltaAux subs idx (w t) ψ).eval (nnfWitnessEdge subs idx w t ψ) = true ∧
      ∀ q', nnfWitnessEdge subs idx w t ψ q' = true →
        evalNNF (fun i n => w n i) (t + 1) subs[q'] ∧
        (subs[q'].size < ψ.size ∨
          (subs[q'] = ψ ∧
            match ψ with
            | .until _ φ₂ => ¬ evalNNF (fun i n => w n i) t φ₂
            | .release _ _ => True
            | _ => False)) := by
  intro subs hne idx ψ
  induction ψ with
  | tt => intro _ _ _; exact ⟨rfl, fun _ h => by cases h⟩
  | ff => intro _ _ h; cases h
  | posAtom p i =>
    intro _ t h
    have h' : w t i p = true := h
    exact ⟨by simp [nnfDeltaAux, PosBool.eval, h'], fun _ h'' => by cases h''⟩
  | negAtom p i =>
    intro _ t h
    have h' : w t i p = false := h
    exact ⟨by simp [nnfDeltaAux, PosBool.eval, h'], fun _ h'' => by cases h''⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro hmem t ⟨h1, h2⟩
    have hm1 : φ₁ ∈ subs := subformulas_subset_of_mem hmem φ₁
      (List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_subformulas φ₁)))
    have hm2 : φ₂ ∈ subs := subformulas_subset_of_mem hmem φ₂
      (List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_subformulas φ₂)))
    obtain ⟨he1, hq1⟩ := ih₁ hm1 t h1
    obtain ⟨he2, hq2⟩ := ih₂ hm2 t h2
    refine ⟨?_, fun q' hq' => ?_⟩
    · simp only [nnfDeltaAux, PosBool.eval, Bool.and_eq_true, nnfWitnessEdge]
      exact ⟨PosBool.eval_mono (fun q h => by simp [h]) _ he1,
        PosBool.eval_mono (fun q h => by simp [h]) _ he2⟩
    · rcases Bool.or_eq_true_iff.mp hq' with h' | h'
      · obtain ⟨hev, hsz⟩ := hq1 q' h'
        have hle : subs[q'].size ≤ φ₁.size := hsz.elim Nat.le_of_lt (fun ⟨h, _⟩ => by rw [h])
        exact ⟨hev, Or.inl (by simp only [LTLNNF.size]; omega)⟩
      · obtain ⟨hev, hsz⟩ := hq2 q' h'
        have hle : subs[q'].size ≤ φ₂.size := hsz.elim Nat.le_of_lt (fun ⟨h, _⟩ => by rw [h])
        exact ⟨hev, Or.inl (by simp only [LTLNNF.size]; omega)⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro hmem t hor
    have hm1 : φ₁ ∈ subs := subformulas_subset_of_mem hmem φ₁
      (List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_subformulas φ₁)))
    have hm2 : φ₂ ∈ subs := subformulas_subset_of_mem hmem φ₂
      (List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_subformulas φ₂)))
    by_cases h1 : evalNNF (fun i n => w n i) t φ₁
    · obtain ⟨he1, hq1⟩ := ih₁ hm1 t h1
      refine ⟨by simp [nnfDeltaAux, PosBool.eval, nnfWitnessEdge, h1, he1], fun q' hq' => ?_⟩
      simp only [nnfWitnessEdge, h1, ↓reduceIte] at hq'
      obtain ⟨hev, hsz⟩ := hq1 q' hq'
      have hle : subs[q'].size ≤ φ₁.size := hsz.elim Nat.le_of_lt (fun ⟨h, _⟩ => by rw [h])
      exact ⟨hev, Or.inl (by simp only [LTLNNF.size]; omega)⟩
    · have h2 : evalNNF (fun i n => w n i) t φ₂ := hor.resolve_left h1
      obtain ⟨he2, hq2⟩ := ih₂ hm2 t h2
      refine ⟨by simp [nnfDeltaAux, PosBool.eval, nnfWitnessEdge, h1, he2], fun q' hq' => ?_⟩
      simp only [nnfWitnessEdge, h1, ↓reduceIte] at hq'
      obtain ⟨hev, hsz⟩ := hq2 q' hq'
      have hle : subs[q'].size ≤ φ₂.size := hsz.elim Nat.le_of_lt (fun ⟨h, _⟩ => by rw [h])
      exact ⟨hev, Or.inl (by simp only [LTLNNF.size]; omega)⟩
  | next φ₁ _ =>
    intro hmem t h1
    have hm1 : φ₁ ∈ subs := subformulas_subset_of_mem hmem φ₁
      (List.mem_cons_of_mem _ (self_mem_subformulas φ₁))
    refine ⟨by simp [nnfDeltaAux, PosBool.eval, nnfWitnessEdge], fun q' hq' => ?_⟩
    have hqeq : q' = idx φ₁ := of_decide_eq_true hq'
    subst hqeq
    have hsub : subs[idx φ₁] = φ₁ := getElem_findSubIdx subs hne hm1
    exact ⟨by rw [hsub]; exact h1, Or.inl (by rw [hsub]; simp [LTLNNF.size])⟩
  | «until» φ₁ φ₂ ih₁ ih₂ =>
    intro hmem t ⟨j, hj, hj2, hj1⟩
    have hm1 : φ₁ ∈ subs := subformulas_subset_of_mem hmem φ₁
      (List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_subformulas φ₁)))
    have hm2 : φ₂ ∈ subs := subformulas_subset_of_mem hmem φ₂
      (List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_subformulas φ₂)))
    by_cases h2 : evalNNF (fun i n => w n i) t φ₂
    · obtain ⟨he2, hq2⟩ := ih₂ hm2 t h2
      refine ⟨by simp [nnfDeltaAux, PosBool.eval, nnfWitnessEdge, h2, he2], fun q' hq' => ?_⟩
      simp only [nnfWitnessEdge, h2, ↓reduceIte] at hq'
      obtain ⟨hev, hsz⟩ := hq2 q' hq'
      have hle : subs[q'].size ≤ φ₂.size := hsz.elim Nat.le_of_lt (fun ⟨h, _⟩ => by rw [h])
      exact ⟨hev, Or.inl (by simp only [LTLNNF.size]; omega)⟩
    · have hlt : t < j := by
        by_contra hle; have hteq : j = t := by { omega }; subst hteq; exact h2 hj2
      have h1 : evalNNF (fun i n => w n i) t φ₁ := hj1 t (Nat.le_refl _) hlt
      obtain ⟨he1, hq1⟩ := ih₁ hm1 t h1
      refine ⟨?_, fun q' hq' => ?_⟩
      · simp only [nnfDeltaAux, PosBool.eval, Bool.or_eq_true, Bool.and_eq_true, nnfWitnessEdge,
          h2, ↓reduceIte]
        right
        exact ⟨PosBool.eval_mono (fun q h => by simp [h]) _ he1, by simp⟩
      · simp only [nnfWitnessEdge, h2, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hq'
        rcases hq' with h' | rfl
        · obtain ⟨hev, hsz⟩ := hq1 q' h'
          have hle : subs[q'].size ≤ φ₁.size := hsz.elim Nat.le_of_lt (fun ⟨h, _⟩ => by rw [h])
          exact ⟨hev, Or.inl (by simp only [LTLNNF.size]; omega)⟩
        · have hsub : subs[idx (.until φ₁ φ₂)] = .until φ₁ φ₂ := getElem_findSubIdx subs hne hmem
          refine ⟨?_, Or.inr ⟨hsub, h2⟩⟩
          rw [hsub]
          exact ⟨j, by omega, hj2, fun r hr1 hr2 => hj1 r (by omega) hr2⟩
  | release φ₁ φ₂ ih₁ ih₂ =>
    intro hmem t hrel
    have hm1 : φ₁ ∈ subs := subformulas_subset_of_mem hmem φ₁
      (List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_subformulas φ₁)))
    have hm2 : φ₂ ∈ subs := subformulas_subset_of_mem hmem φ₂
      (List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_subformulas φ₂)))
    have h2 : evalNNF (fun i n => w n i) t φ₂ := by
      rcases hrel t (Nat.le_refl _) with h2' | ⟨r, hr1, hr2, _⟩
      · exact h2'
      · omega
    obtain ⟨he2, hq2⟩ := ih₂ hm2 t h2
    by_cases h1 : evalNNF (fun i n => w n i) t φ₁
    · obtain ⟨he1, hq1⟩ := ih₁ hm1 t h1
      refine ⟨?_, fun q' hq' => ?_⟩
      · simp only [nnfDeltaAux, PosBool.eval, Bool.and_eq_true, Bool.or_eq_true, nnfWitnessEdge,
          h1, ↓reduceIte]
        exact ⟨PosBool.eval_mono (fun q h => by simp [h]) _ he2,
          Or.inl (PosBool.eval_mono (fun q h => by simp [h]) _ he1)⟩
      · simp only [nnfWitnessEdge, h1, ↓reduceIte, Bool.or_eq_true] at hq'
        rcases hq' with h' | h'
        · obtain ⟨hev, hsz⟩ := hq2 q' h'
          have hle : subs[q'].size ≤ φ₂.size := hsz.elim Nat.le_of_lt (fun ⟨h, _⟩ => by rw [h])
          exact ⟨hev, Or.inl (by simp only [LTLNNF.size]; omega)⟩
        · obtain ⟨hev, hsz⟩ := hq1 q' h'
          have hle : subs[q'].size ≤ φ₁.size := hsz.elim Nat.le_of_lt (fun ⟨h, _⟩ => by rw [h])
          exact ⟨hev, Or.inl (by simp only [LTLNNF.size]; omega)⟩
    · refine ⟨?_, fun q' hq' => ?_⟩
      · simp only [nnfDeltaAux, PosBool.eval, Bool.and_eq_true, Bool.or_eq_true, nnfWitnessEdge,
          h1, ↓reduceIte]
        exact ⟨PosBool.eval_mono (fun q h => by simp [h]) _ he2, Or.inr (by simp)⟩
      · simp only [nnfWitnessEdge, h1, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hq'
        rcases hq' with h' | rfl
        · obtain ⟨hev, hsz⟩ := hq2 q' h'
          have hle : subs[q'].size ≤ φ₂.size := hsz.elim Nat.le_of_lt (fun ⟨h, _⟩ => by rw [h])
          exact ⟨hev, Or.inl (by simp only [LTLNNF.size]; omega)⟩
        · have hsub : subs[idx (.release φ₁ φ₂)] = .release φ₁ φ₂ := getElem_findSubIdx subs hne hmem
          refine ⟨?_, Or.inr ⟨hsub, trivial⟩⟩
          rw [hsub]
          intro j hj
          rcases hrel j (by omega) with hj2 | ⟨r, hr1, hr2, hrφ₁⟩
          · exact Or.inl hj2
          · by_cases hreq : r = t
            · subst hreq; exact absurd hrφ₁ h1
            · exact Or.inr ⟨r, by omega, hr2, hrφ₁⟩

/-- **Exact Semantic Equivalence of `nnfToABW` (Vardi 1995 / FRS 2015):**
`(nnfToABW φ).Accepts w ↔ evalNNF (fun i n => w n i) 0 φ`. -/
theorem nnfToABW_accepts_iff {AP : Type} [DecidableEq AP] {k : ℕ}
    (φ : LTLNNF AP k) (w : OmegaWord (Fin k → APVal AP)) :
    (nnfToABW φ).Accepts w ↔ evalNNF (fun i n => w n i) 0 φ := by
  let subs := subformulas φ
  have hne : 0 < subs.length := by rw [subformulas_length]; cases φ <;> simp [LTLNNF.size]
  let idx := findSubIdx subs hne
  constructor
  · rintro ⟨V, E, hinit, hstep, hacc⟩
    have hV0 : V 0 ⟨0, hne⟩ = true := hinit
    obtain ⟨hd, hE⟩ := hstep 0 ⟨0, hne⟩ hV0
    have h0 : subs[0]'hne = φ := subformulas_head φ
    change (nnfDeltaAux subs idx (w 0) subs[0]).eval (E 0 ⟨0, hne⟩) = true at hd
    rw [h0] at hd
    exact nnfToABW_sound_aux φ w V E hstep hacc φ (self_mem_subformulas φ) 0
      (E 0 ⟨0, hne⟩) hE hd
  · intro hev
    classical
    let V : ℕ → Fin (nnfToABW φ).states → Bool :=
      fun t q => decide (evalNNF (fun i n => w n i) t subs[q])
    let E : ℕ → Fin (nnfToABW φ).states → Fin (nnfToABW φ).states → Bool :=
      fun t q => nnfWitnessEdge subs idx w t subs[q]
    refine ⟨V, E, ?_, ?_, ?_⟩
    · change decide (evalNNF (fun i n => w n i) 0 subs[0]) = true
      rw [subformulas_head φ]; exact decide_eq_true hev
    · intro t q hVq
      have hqt : evalNNF (fun i n => w n i) t subs[q] := of_decide_eq_true hVq
      obtain ⟨hd, hq'⟩ := nnfWitnessEdge_spec φ w subs[q] (List.getElem_mem _) t hqt
      exact ⟨hd, fun q' hE' => decide_eq_true (hq' q' hE').1⟩
    · intro t₀ ρ hV0 hEpath
      have hinv : ∀ i, evalNNF (fun i' n => w n i') (t₀ + i) subs[ρ i] ∧
          (subs[ρ (i + 1)].size < subs[ρ i].size ∨
            (subs[ρ (i + 1)] = subs[ρ i] ∧
              match subs[ρ i] with
              | .until _ φ₂ => ¬ evalNNF (fun i' n => w n i') (t₀ + i) φ₂
              | .release _ _ => True
              | _ => False)) := by
        intro i
        have hVi : evalNNF (fun i' n => w n i') (t₀ + i) subs[ρ i] := by
          induction i with
          | zero => exact of_decide_eq_true hV0
          | succ i ihi =>
            obtain ⟨_, hq'⟩ := nnfWitnessEdge_spec φ w subs[ρ i] (List.getElem_mem _) (t₀ + i) ihi
            have hnext := (hq' (ρ (i + 1)) (hEpath i)).1
            simpa [Nat.add_assoc] using hnext
        obtain ⟨_, hq'⟩ := nnfWitnessEdge_spec φ w subs[ρ i] (List.getElem_mem _) (t₀ + i) hVi
        exact ⟨hVi, (hq' (ρ (i + 1)) (hEpath i)).2⟩
      have hmono : ∀ i, subs[ρ (i + 1)].size ≤ subs[ρ i].size := fun i => by
        rcases (hinv i).2 with hlt | ⟨heq, _⟩
        · exact Nat.le_of_lt hlt
        · rw [heq]
      -- Antitone `ℕ`-valued sequence must stabilize at some `N`.
      have hstab : ∃ N, ∀ i ≥ N, subs[ρ (i + 1)] = subs[ρ i] := by
        have hmin : ∃ N, ∀ j, subs[ρ N].size ≤ subs[ρ j].size := by
          have hex : ∃ s : ℕ, ∃ j, subs[ρ j].size = s := ⟨subs[ρ 0].size, 0, rfl⟩
          obtain ⟨N, hN⟩ := Nat.find_spec hex
          refine ⟨N, fun j => ?_⟩
          rw [hN]
          exact Nat.find_min' hex ⟨j, rfl⟩
        obtain ⟨N, hN⟩ := hmin
        refine ⟨N, fun i hi => ?_⟩
        have hle : subs[ρ i].size ≤ subs[ρ N].size := by
          obtain ⟨d, rfl⟩ : ∃ d, i = N + d := ⟨i - N, by omega⟩
          clear hi
          induction d with
          | zero => exact Nat.le_refl _
          | succ d ihd => exact Nat.le_trans (hmono (N + d)) ihd
        have hlt_false : ¬ subs[ρ (i + 1)].size < subs[ρ i].size := by
          have := hN (i + 1); omega
        exact ((hinv i).2.resolve_left hlt_false).1
      obtain ⟨N, hN⟩ := hstab
      have hconst : ∀ d, subs[ρ (N + d)] = subs[ρ N] := fun d => by
        induction d with
        | zero => rfl
        | succ d ihd =>
          have hstep' : subs[ρ (N + (d + 1))] = subs[ρ (N + d)] := by
            simpa [Nat.add_assoc] using hN (N + d) (by omega)
          exact hstep'.trans ihd
      -- At `N`, `subs[ρ N]` must be a `.release` (cannot be `.until` forever!).
      have hNstep := (hinv N).2
      have hNne : ¬ subs[ρ (N + 1)].size < subs[ρ N].size := by rw [hN N (Nat.le_refl _)]; omega
      have hmatch := (hNstep.resolve_left hNne).2
      cases hform : subs[ρ N] with
      | release φ₁ φ₂ =>
        intro M
        refine ⟨max N M, le_max_right N M, ?_⟩
        have heq : subs[ρ (max N M)] = .release φ₁ φ₂ := by
          simpa [Nat.add_sub_of_le (le_max_left N M), hform] using hconst (max N M - N)
        change nnfIsAccepting subs[ρ (max N M)] = true
        rw [heq]; rfl
      | «until» φ₁ φ₂ =>
        exfalso
        have hevN : evalNNF (fun i' n => w n i') (t₀ + N) (.until φ₁ φ₂) := by
          rw [← hform]; exact (hinv N).1
        obtain ⟨j, hj, hj2, _⟩ := hevN
        obtain ⟨d, rfl⟩ : ∃ d, j = t₀ + N + d := ⟨j - (t₀ + N), by omega⟩
        have hd_eq : subs[ρ (N + d)] = .until φ₁ φ₂ := by rw [hconst d, hform]
        have hd_ne : ¬ subs[ρ (N + d + 1)].size < subs[ρ (N + d)].size := by
          rw [hN (N + d) (by omega)]; omega
        have hd_not2 := ((hinv (N + d)).2.resolve_left hd_ne).2
        rw [hd_eq] at hd_not2
        exact hd_not2 (by simpa [Nat.add_assoc] using hj2)
      | tt | ff | posAtom _ _ | negAtom _ _ | and _ _ | or _ _ | next _ =>
        rw [hform] at hmatch; exact False.elim hmatch

/-- **Linear-Size `LTLMatrix → ABW` Equivalence Theorem (FRS 2015, §3):**
`(ltlToABW ψ).Accepts w ↔ evalMatrix (fun i n => w n i) 0 ψ`, with `(ltlToABW ψ).states ≤ ψ.size`. -/
theorem ltlToABW_accepts_iff {AP : Type} [DecidableEq AP] {k : ℕ}
    (ψ : LTLMatrix AP k) (w : OmegaWord (Fin k → APVal AP)) :
    (ltlToABW ψ).Accepts w ↔ evalMatrix (fun i n => w n i) 0 ψ := by
  unfold ltlToABW
  rw [nnfToABW_accepts_iff, evalNNF_toNNF]
  simp

/-! ### 3B. `FinAlpha` for Tuple Alphabets and Synchronous `NBW` Model Checking (FRS 2015) -/

/-- Exhaustive computable enumeration of all functions `Fin k → α` given `[FinAlpha α]`. -/
def allFinFun {α : Type} [FinAlpha α] : (k : ℕ) → List (Fin k → α)
  | 0 => [Fin.elim0]
  | k + 1 =>
    FinAlpha.elems.flatMap fun a => (allFinFun k).map fun f => Fin.cons a f

/-- Every function `v : Fin k → α` appears in `allFinFun k`. -/
theorem mem_allFinFun {α : Type} [FinAlpha α] :
    ∀ (k : ℕ) (v : Fin k → α), v ∈ allFinFun k
  | 0, v => by
    simp only [allFinFun, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | k + 1, v => by
    have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
    rw [hv]
    simp only [allFinFun, List.mem_flatMap, List.mem_map]
    exact ⟨v 0, FinAlpha.complete (v 0), Fin.tail v, mem_allFinFun k _, rfl⟩

/-- `FinAlpha` instance for finite function alphabets `Fin k → α`. -/
instance instFinAlphaFinFun {α : Type} [FinAlpha α] (k : ℕ) : FinAlpha (Fin k → α) where
  elems := allFinFun k
  complete := mem_allFinFun k

/-- `NBW` recognizing `K.traces` with exact state count `K.numStates`. -/
def kripkeToNBW {p : ℕ} (K : FinKripke (Fin p)) : NBW (APVal (Fin p)) where
  states := K.numStates
  start := fun s => decide (s = K.init)
  step := fun s a s' => decide (K.label s = a) && K.rel s s'
  accept := fun _ => true

/-- Exact language theorem for `kripkeToNBW`: `(kripkeToNBW K).lang = K.traces`. -/
theorem kripkeToNBW_lang {p : ℕ} (K : FinKripke (Fin p)) :
    (kripkeToNBW K).lang = K.traces := by
  ext w
  simp only [NBW.mem_lang, NBW.Accepts, NBW.AcceptsRun, NBW.IsRun, FinKripke.traces,
    IsKPathFrom, kripkeToNBW]
  constructor
  · rintro ⟨r, ⟨h0, hstep⟩, _⟩
    refine ⟨r, ⟨?_, fun n => ?_⟩, ?_⟩
    · exact of_decide_eq_true h0
    · exact (Bool.and_eq_true_iff.mp (hstep n)).2
    · funext n; exact of_decide_eq_true (Bool.and_eq_true_iff.mp (hstep n)).1
  · rintro ⟨π, ⟨h0, hrel⟩, htr⟩
    refine ⟨π, ⟨decide_eq_true h0, fun n => ?_⟩, fun N => ⟨N, Nat.le_refl _, trivial⟩⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨congrFun htr n, hrel n⟩

/-- `NBW` over `(m + 1)`-tuple words checking ONLY that the last track `Fin.last m` belongs to
`K.traces` (`states = K.numStates`). -/
def liftLastNBW {p : ℕ} (K : FinKripke (Fin p)) (m : ℕ) :
    NBW (Fin (m + 1) → APVal (Fin p)) where
  states := K.numStates
  start := fun s => decide (s = K.init)
  step := fun s a s' => decide (K.label s = a (Fin.last m)) && K.rel s s'
  accept := fun _ => true

/-- Exact language theorem for `liftLastNBW`. -/
theorem liftLastNBW_lang {p : ℕ} (K : FinKripke (Fin p)) (m : ℕ)
    (w : OmegaWord (Fin (m + 1) → APVal (Fin p))) :
    w ∈ (liftLastNBW K m).lang ↔ (fun t => w t (Fin.last m)) ∈ K.traces := by
  rw [← kripkeToNBW_lang]
  simp only [NBW.mem_lang, NBW.Accepts, NBW.AcceptsRun, NBW.IsRun, liftLastNBW, kripkeToNBW]

/-- `k`-fold synchronous self-composition `selfCompNBW K k` (`states = K.numStates ^ k`,
recognizing `{ w | ∀ i : Fin k, (fun t => w t i) ∈ K.traces }`). -/
def selfCompNBW {p : ℕ} (K : FinKripke (Fin p)) (k : ℕ) :
    NBW (Fin k → APVal (Fin p)) where
  states := K.numStates ^ k
  start := fun q => decide ((finTupleEquiv K.numStates k q) = fun _ => K.init)
  step := fun q a q' =>
    let s := finTupleEquiv K.numStates k q
    let s' := finTupleEquiv K.numStates k q'
    (List.finRange k).all fun i => decide (K.label (s i) = a i) && K.rel (s i) (s' i)
  accept := fun _ => true
where
  -- Canonical bijection `Fin (b ^ k) ≃ (Fin k → Fin b)` via base-`b` digit decomposition.
  finTupleEquiv : (b k : ℕ) → Fin (b ^ k) → (Fin k → Fin b)
    | _, 0, _ => Fin.elim0
    | b, k + 1, q =>
      have hb : 0 < b := by
        by_contra h; have hb0 : b = 0 := by omega
        subst hb0; have hq := q.isLt; simp [Nat.zero_pow (Nat.succ_pos k)] at hq
      have hdiv : q.val / b < b ^ k := by
        have hq : q.val < b ^ k * b := by rw [← Nat.pow_succ]; exact q.isLt
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      Fin.cons ⟨q.val % b, Nat.mod_lt _ hb⟩ (finTupleEquiv b k ⟨q.val / b, hdiv⟩)

/-- Inverse of `selfCompNBW.finTupleEquiv`: encodes a `k`-tuple of states into `Fin (b ^ k)`. -/
def selfCompEncode : (b k : ℕ) → (Fin k → Fin b) → Fin (b ^ k)
  | _, 0, _ => ⟨0, by simp⟩
  | b, k + 1, s =>
    let tail := selfCompEncode b k (Fin.tail s)
    ⟨tail.val * b + (s 0).val, by
      have ht := tail.isLt
      have h0 := (s 0).isLt
      rw [Nat.pow_succ]
      calc tail.val * b + (s 0).val < tail.val * b + b := Nat.add_lt_add_left h0 _
        _ = (tail.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ b ^ k * b := Nat.mul_le_mul_right b ht⟩

/-- Round-trip law: `finTupleEquiv b k (selfCompEncode b k s) = s`. -/
theorem selfComp_equiv_encode :
    ∀ (b k : ℕ) (s : Fin k → Fin b),
      selfCompNBW.finTupleEquiv b k (selfCompEncode b k s) = s
  | _, 0, s => by funext i; exact Fin.elim0 i
  | b, k + 1, s => by
    have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) (s 0).isLt
    have h0lt : (s 0).val < b := (s 0).isLt
    have hmod : ((selfCompEncode b k (Fin.tail s)).val * b + (s 0).val) % b = (s 0).val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0lt]
    have hdiv : ((selfCompEncode b k (Fin.tail s)).val * b + (s 0).val) / b =
        (selfCompEncode b k (Fin.tail s)).val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt h0lt, Nat.zero_add]
    simp only [selfCompNBW.finTupleEquiv, selfCompEncode]
    have hcons : (⟨((selfCompEncode b k (Fin.tail s)).val * b + (s 0).val) % b,
        Nat.mod_lt _ hb⟩ : Fin b) = s 0 := Fin.ext hmod
    have htail : (⟨((selfCompEncode b k (Fin.tail s)).val * b + (s 0).val) / b,
        by
          have hlt : (selfCompEncode b k (Fin.tail s)).val * b + (s 0).val < b ^ (k + 1) :=
            (selfCompEncode b (k + 1) s).isLt
          rw [Nat.pow_succ'] at hlt
          exact Nat.div_lt_of_lt_mul hlt⟩ : Fin (b ^ k)) =
        selfCompEncode b k (Fin.tail s) := Fin.ext hdiv
    rw [hcons, htail, selfComp_equiv_encode b k (Fin.tail s), Fin.cons_self_tail]

/-- Exact state count of `selfCompNBW K k`: `(selfCompNBW K k).states = K.numStates ^ k`. -/
theorem selfCompNBW_states {p : ℕ} (K : FinKripke (Fin p)) (k : ℕ) :
    (selfCompNBW K k).states = K.numStates ^ k := rfl

/-- **Exact Language of `k`-Fold Self-Composition (FRS 2015):**
`w ∈ (selfCompNBW K k).lang ↔ ∀ i : Fin k, (fun t => w t i) ∈ K.traces`. -/
theorem selfCompNBW_lang {p : ℕ} (K : FinKripke (Fin p)) (k : ℕ)
    (w : OmegaWord (Fin k → APVal (Fin p))) :
    w ∈ (selfCompNBW K k).lang ↔ ∀ i : Fin k, (fun t => w t i) ∈ K.traces := by
  constructor
  · rintro ⟨r, ⟨h0, hstep⟩, _⟩ i
    have h0eq : selfCompNBW.finTupleEquiv K.numStates k (r 0) = fun _ => K.init :=
      of_decide_eq_true h0
    refine ⟨fun t => selfCompNBW.finTupleEquiv K.numStates k (r t) i, ⟨?_, ?_⟩, ?_⟩
    · exact congrFun h0eq i
    · intro n
      have hn := List.all_eq_true.mp (hstep n) i (List.mem_finRange i)
      exact (Bool.and_eq_true_iff.mp hn).2
    · funext n
      have hn := List.all_eq_true.mp (hstep n) i (List.mem_finRange i)
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hn).1
  · intro hall
    choose π hπ_path hπ_tr using hall
    let r : ℕ → Fin (K.numStates ^ k) := fun t => selfCompEncode K.numStates k (fun i => π i t)
    refine ⟨r, ⟨?_, ?_⟩, fun N => ⟨N, Nat.le_refl _, rfl⟩⟩
    · simp only [selfCompNBW, r, selfComp_equiv_encode, decide_eq_true_eq]
      funext i; exact (hπ_path i).1
    · intro n
      simp only [selfCompNBW, r, selfComp_equiv_encode, List.all_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      intro i _
      exact ⟨congrFun (hπ_tr i) n, (hπ_path i).2 n⟩

/-- Drops the last track `Fin.last m` from an `(m + 1)`-tuple letter. -/
def dropLastTrack {α : Type} {m : ℕ} (v : Fin (m + 1) → α) : Fin m → α :=
  fun i => v i.castSucc

/-- Appends a single trace `t` as the last track `Fin.last m` of an `m`-tuple `ω`-word `w`. -/
def snocTrace {α : Type} {m : ℕ} (w : OmegaWord (Fin m → α)) (t : OmegaWord α) :
    OmegaWord (Fin (m + 1) → α) :=
  fun n => Fin.snoc (w n) (t n)

/-- Dropping the last track from `snocTrace w t` recovers `w`. -/
theorem dropLastTrack_snocTrace {α : Type} {m : ℕ} (w : OmegaWord (Fin m → α)) (t : OmegaWord α)
    (n : ℕ) : dropLastTrack (snocTrace w t n) = w n := by
  funext i; simp [dropLastTrack, snocTrace, Fin.snoc_castSucc]

/-- Single existential elimination of the innermost (last) trace variable via `nbwInter` +
`nbwProjFinAlpha`: recognizes `{ w | ∃ t ∈ K.traces, snocTrace w t ∈ A.lang }`. -/
def elimExistLastNBW {p m : ℕ} (K : FinKripke (Fin p))
    (A : NBW (Fin (m + 1) → APVal (Fin p))) : NBW (Fin m → APVal (Fin p)) :=
  nbwProjFinAlpha dropLastTrack (nbwInter (liftLastNBW K m) A)

/-- Exact language theorem for `elimExistLastNBW`. -/
theorem elimExistLastNBW_lang {p m : ℕ} (K : FinKripke (Fin p))
    (A : NBW (Fin (m + 1) → APVal (Fin p))) (w : OmegaWord (Fin m → APVal (Fin p))) :
    w ∈ (elimExistLastNBW K A).lang ↔ ∃ t ∈ K.traces, snocTrace w t ∈ A.lang := by
  unfold elimExistLastNBW
  rw [nbwProjFinAlpha_lang, nbwInter_lang]
  constructor
  · rintro ⟨w', ⟨hw'K, hw'A⟩, hw'proj⟩
    refine ⟨fun n => w' n (Fin.last m), (liftLastNBW_lang K m w').mp hw'K, ?_⟩
    have heq : snocTrace w (fun n => w' n (Fin.last m)) = w' := by
      funext n i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [snocTrace]
      · simp only [snocTrace, Fin.snoc_castSucc]
        exact (congrFun (congrFun hw'proj n) j).symm
    rw [heq]; exact hw'A
  · rintro ⟨t, htK, htA⟩
    refine ⟨snocTrace w t, ⟨?_, htA⟩, funext (dropLastTrack_snocTrace w t)⟩
    rw [liftLastNBW_lang]
    simpa [snocTrace] using htK

/-- **Block-Aware Alternating Quantifier Elimination (FRS 2015, Algorithm 1):**
Eliminates `m` trace quantifiers `qs : Fin m → Bool` from innermost (`m - 1`) to outermost (`0`),
tracking the current negation polarity `negated : Bool`:
- When `negated = false`, the current automaton `A` recognizes the **positive** inner formula;
- When `negated = true`, the current automaton `A` recognizes the **negated** inner formula.
`nbwComplement` is invoked **ONLY** when the next quantifier's polarity flips (`qs last ≠ !negated`),
so contiguous `∃*` or `∀*` blocks incur **ZERO** extra complementations! -/
def elimPrefixBlocksAux {p : ℕ} (K : FinKripke (Fin p)) :
    (m : ℕ) → (Fin m → Bool) → (negated : Bool) →
      NBW (Fin m → APVal (Fin p)) → NBW (Fin 0 → APVal (Fin p)) × Bool
  | 0, _, negated, A => (A, negated)
  | m + 1, qs, negated, A =>
    let qLast := qs (Fin.last m)
    let qsInit : Fin m → Bool := fun i => qs i.castSucc
    if qLast then
      -- Existential quantifier `∃`: needs positive automaton (`negated = false`).
      let Apos := if negated then nbwComplement A else A
      elimPrefixBlocksAux K m qsInit false (elimExistLastNBW K Apos)
    else
      -- Universal quantifier `∀`: `∀t. P ↔ ¬∃t. ¬P`, needs negated automaton (`negated = true`).
      let Aneg := if negated then A else nbwComplement A
      elimPrefixBlocksAux K m qsInit true (elimExistLastNBW K Aneg)

/-- Full FRS '15 block-aware quantifier-elimination automaton for a `HyperLTL` prefix `qs` and
matrix `NBW` `A_mat`: returns a `0`-track `NBW` whose nonemptiness is equivalent to `K ⊨ φ`. -/
def elimPrefixNBW {p m : ℕ} (K : FinKripke (Fin p)) (qs : Fin m → Bool)
    (A_mat : NBW (Fin m → APVal (Fin p))) : NBW (Fin 0 → APVal (Fin p)) :=
  let res := elimPrefixBlocksAux K m qs false A_mat
  if res.2 then nbwComplement res.1 else res.1

/-- Helper: peeling the innermost quantifier `Fin.last m` from `evalQuantPrefix`. -/
theorem evalQuantPrefix_snoc {AP : Type} (T : System (APVal AP)) :
    ∀ (m : ℕ) (qs : Fin (m + 1) → Bool) (P : (Fin (m + 1) → Trace (APVal AP)) → Prop),
      evalQuantPrefix T (m + 1) qs P ↔
        evalQuantPrefix T m (fun i => qs i.castSucc) fun ρ =>
          if qs (Fin.last m) then ∃ t ∈ T, P (Fin.snoc ρ t)
          else ∀ t ∈ T, P (Fin.snoc ρ t)
  | 0, qs, P => by
    simp only [evalQuantPrefix]
    have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [h0]
    have hsnoc : ∀ t : Trace (APVal AP),
        Fin.cons t Fin.elim0 = Fin.snoc (α := fun _ => Trace (APVal AP)) Fin.elim0 t := by
      intro t; funext i; fin_cases i; rfl
    split_ifs <;> simp only [hsnoc]
  | m + 1, qs, P => by
    have hlast : (fun i : Fin (m + 1) => qs i.succ) (Fin.last m) = qs (Fin.last (m + 1)) := rfl
    have hcons_snoc : ∀ (t₀ : Trace (APVal AP)) (ρ : Fin m → Trace (APVal AP))
        (t_last : Trace (APVal AP)),
        Fin.cons t₀ (Fin.snoc (α := fun _ => Trace (APVal AP)) ρ t_last) =
          Fin.snoc (α := fun _ => Trace (APVal AP)) (Fin.cons t₀ ρ) t_last := by
      intro t₀ ρ t_last; funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Fin.snoc]
      · refine Fin.lastCases ?_ (fun k => ?_) j
        · simp [Fin.snoc]
        · rw [Fin.cons_succ, Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc,
            Fin.cons_succ]
    change (if qs 0 then
        ∃ t₀ ∈ T, evalQuantPrefix T (m + 1) (fun i => qs i.succ) (fun ρ => P (Fin.cons t₀ ρ))
      else
        ∀ t₀ ∈ T, evalQuantPrefix T (m + 1) (fun i => qs i.succ) (fun ρ => P (Fin.cons t₀ ρ))) ↔
      (if qs 0 then
        ∃ t₀ ∈ T, evalQuantPrefix T m (fun i => qs i.succ.castSucc) fun ρ =>
          if qs (Fin.last (m + 1)) then ∃ t ∈ T, P (Fin.snoc (Fin.cons t₀ ρ) t)
          else ∀ t ∈ T, P (Fin.snoc (Fin.cons t₀ ρ) t)
      else
        ∀ t₀ ∈ T, evalQuantPrefix T m (fun i => qs i.succ.castSucc) fun ρ =>
          if qs (Fin.last (m + 1)) then ∃ t ∈ T, P (Fin.snoc (Fin.cons t₀ ρ) t)
          else ∀ t ∈ T, P (Fin.snoc (Fin.cons t₀ ρ) t))
    cases hq0 : qs 0 with
    | true =>
      simp only [↓reduceIte]
      refine exists_congr fun t₀ => and_congr_right fun _ => ?_
      rw [evalQuantPrefix_snoc T m (fun i => qs i.succ) (fun ρ => P (Fin.cons t₀ ρ))]
      simp only [hlast, hcons_snoc]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine forall_congr' fun t₀ => imp_congr_right fun _ => ?_
      rw [evalQuantPrefix_snoc T m (fun i => qs i.succ) (fun ρ => P (Fin.cons t₀ ρ))]
      simp only [hlast, hcons_snoc]
      rfl

/-- Helper: invariant of `elimPrefixBlocksAux` on the unique `0`-track `ω`-word `fun _ => Fin.elim0`. -/
private theorem elimPrefixBlocksAux_correct {p : ℕ} (K : FinKripke (Fin p)) :
    ∀ (m : ℕ) (qs : Fin m → Bool) (negated : Bool) (A : NBW (Fin m → APVal (Fin p)))
      (P : (Fin m → Trace (APVal (Fin p))) → Prop),
      (∀ w : OmegaWord (Fin m → APVal (Fin p)),
        w ∈ A.lang ↔ (if negated then ¬ P (fun i n => w n i) else P (fun i n => w n i))) →
      let res := elimPrefixBlocksAux K m qs negated A
      ((fun _ => Fin.elim0) ∈ res.1.lang ↔
        if res.2 then ¬ evalQuantPrefix K.traces m qs P else evalQuantPrefix K.traces m qs P)
  | 0, _, negated, A, P, hA => by
    have h0 := hA (fun _ => Fin.elim0)
    have hfe : (fun i : Fin 0 => fun _ : ℕ => Fin.elim0 i) =
        (Fin.elim0 : Fin 0 → Trace (APVal (Fin p))) := by
      funext i; exact i.elim0
    rw [hfe] at h0
    exact h0
  | m + 1, qs, negated, A, P, hA => by
    simp only [elimPrefixBlocksAux]
    cases hlast : qs (Fin.last m) with
    | true =>
      simp only [↓reduceIte]
      let P' : (Fin m → Trace (APVal (Fin p))) → Prop :=
        fun ρ => ∃ t ∈ K.traces, P (Fin.snoc ρ t)
      have hpos : ∀ w : OmegaWord (Fin (m + 1) → APVal (Fin p)),
          w ∈ (if negated then nbwComplement A else A).lang ↔ P (fun i n => w n i) := by
        intro w
        cases negated with
        | false => simpa using hA w
        | true =>
          simp only [↓reduceIte, nbwComplement_lang, Set.mem_compl_iff]
          rw [hA w]; simp
      have hnext : ∀ w : OmegaWord (Fin m → APVal (Fin p)),
          w ∈ (elimExistLastNBW K (if negated then nbwComplement A else A)).lang ↔
            P' (fun i n => w n i) := by
        intro w
        rw [elimExistLastNBW_lang]
        refine exists_congr fun t => and_congr_right fun _ => ?_
        rw [hpos (snocTrace w t)]
        have hsn : (fun i : Fin (m + 1) => fun n => snocTrace w t n i) =
            Fin.snoc (fun i n => w n i) t := by
          funext i n
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [snocTrace]
          · simp [snocTrace, Fin.snoc_castSucc]
        rw [hsn]
      have hrec := elimPrefixBlocksAux_correct K m (fun i => qs i.castSucc) false
        (elimExistLastNBW K (if negated then nbwComplement A else A)) P' (by simpa using hnext)
      have heq : evalQuantPrefix K.traces (m + 1) qs P ↔
          evalQuantPrefix K.traces m (fun i => qs i.castSucc) P' := by
        rw [evalQuantPrefix_snoc]
        simp only [hlast, ↓reduceIte, P']
      simpa [heq] using hrec
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let P' : (Fin m → Trace (APVal (Fin p))) → Prop :=
        fun ρ => ∀ t ∈ K.traces, P (Fin.snoc ρ t)
      have hneg : ∀ w : OmegaWord (Fin (m + 1) → APVal (Fin p)),
          w ∈ (if negated then A else nbwComplement A).lang ↔ ¬ P (fun i n => w n i) := by
        intro w
        cases negated with
        | true => simpa using hA w
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, nbwComplement_lang, Set.mem_compl_iff]
          rw [hA w]; simp
      have hnext : ∀ w : OmegaWord (Fin m → APVal (Fin p)),
          w ∈ (elimExistLastNBW K (if negated then A else nbwComplement A)).lang ↔
            ¬ P' (fun i n => w n i) := by
        intro w
        rw [elimExistLastNBW_lang]
        have hsn : ∀ t, (fun i : Fin (m + 1) => fun n => snocTrace w t n i) =
            Fin.snoc (fun i n => w n i) t := fun t => by
          funext i n
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [snocTrace]
          · simp [snocTrace, Fin.snoc_castSucc]
        simp only [hneg, hsn, P', not_forall]
        exact exists_congr fun t => by simp
      have hrec := elimPrefixBlocksAux_correct K m (fun i => qs i.castSucc) true
        (elimExistLastNBW K (if negated then A else nbwComplement A)) P' (by simpa using hnext)
      have heq : evalQuantPrefix K.traces (m + 1) qs P ↔
          evalQuantPrefix K.traces m (fun i => qs i.castSucc) P' := by
        rw [evalQuantPrefix_snoc]
        simp only [hlast, Bool.false_eq_true, ↓reduceIte, P']
      simpa [heq] using hrec

/-- **Synchronous `HyperLTL` Automata Model-Checking Theorem (Finkbeiner–Rabe–Sánchez, CAV 2015):**
For any finite left-total Kripke structure `K`, `HyperLTL` formula `φ : HyperLTLFormula (Fin p) k`,
and any `NBW` `A_mat` recognizing the matrix `{ w | evalMatrix (fun i n => w n i) 0 φ.matrix }`,
`K.traces ⊨ φ ↔ (elimPrefixNBW K φ.quants A_mat).lang.Nonempty`. -/
theorem frs15_sync_automata_model_check_iff {p k : ℕ} (K : FinKripke (Fin p))
    (φ : HyperLTLFormula (Fin p) k) (A_mat : NBW (Fin k → APVal (Fin p)))
    (hmat : ∀ w : OmegaWord (Fin k → APVal (Fin p)),
      w ∈ A_mat.lang ↔ evalMatrix (fun i n => w n i) 0 φ.matrix) :
    evalHyperLTL K.traces φ ↔ (elimPrefixNBW K φ.quants A_mat).lang.Nonempty := by
  have haux := elimPrefixBlocksAux_correct K k φ.quants false A_mat
    (fun πs => evalMatrix πs 0 φ.matrix) (by simpa using hmat)
  dsimp only at haux
  have huniq : ∀ w : OmegaWord (Fin 0 → APVal (Fin p)), w = fun _ => Fin.elim0 := by
    intro w; funext n i; exact Fin.elim0 i
  have hmem : (fun _ => Fin.elim0) ∈ (elimPrefixNBW K φ.quants A_mat).lang ↔
      evalHyperLTL K.traces φ := by
    unfold elimPrefixNBW evalHyperLTL
    dsimp only
    cases hpol : (elimPrefixBlocksAux K k φ.quants false A_mat).2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      simpa [hpol] using haux
    | true =>
      simp only [↓reduceIte, nbwComplement_lang, Set.mem_compl_iff]
      rw [haux]; simp [hpol]
  constructor
  · intro h; exact ⟨fun _ => Fin.elim0, hmem.mpr h⟩
  · rintro ⟨w, hw⟩; rw [huniq w] at hw; exact hmem.mp hw

/-- Executable synchronous `HyperLTL` model checker given a matrix `NBW`: tests nonemptiness of
`elimPrefixNBW K φ.quants A_mat` via `decideNBWEmpty`. -/
def decideHyperLTLViaNBW {p k : ℕ} (K : FinKripke (Fin p)) (qs : Fin k → Bool)
    (A_mat : NBW (Fin k → APVal (Fin p))) : Bool :=
  !(decideNBWEmpty (elimPrefixNBW K qs A_mat))

/-- Exact decision theorem for `decideHyperLTLViaNBW`. -/
theorem decideHyperLTLViaNBW_iff {p k : ℕ} (K : FinKripke (Fin p))
    (φ : HyperLTLFormula (Fin p) k) (A_mat : NBW (Fin k → APVal (Fin p)))
    (hmat : ∀ w : OmegaWord (Fin k → APVal (Fin p)),
      w ∈ A_mat.lang ↔ evalMatrix (fun i n => w n i) 0 φ.matrix) :
    decideHyperLTLViaNBW K φ.quants A_mat = true ↔ evalHyperLTL K.traces φ := by
  unfold decideHyperLTLViaNBW
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decideNBWEmpty_iff, ← ne_eq,
    ← Set.nonempty_iff_ne_empty, frs15_sync_automata_model_check_iff K φ A_mat hmat]

/-! ## Section 4: Quantifier-Alternation Complexity Tower (Finkbeiner–Rabe–Sánchez 2015) -/

/-- Exact quantifier-alternation depth of a Boolean quantifier prefix list (`true` = `∃`,
`false` = `∀`), counting the number of adjacent polarity switches (`∃ → ∀` or `∀ → ∃`). -/
def altDepth : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | b₁ :: b₂ :: rest => (if b₁ = b₂ then 0 else 1) + altDepth (b₂ :: rest)

/-- Alternation depth of a `Fin k → Bool` prefix. -/
def prefixAltDepth {k : ℕ} (qs : Fin k → Bool) : ℕ :=
  altDepth (List.ofFn qs)

/-- Iterated base-2 exponential tower `towerExp h n`:
`towerExp 0 n = n` and `towerExp (h + 1) n = 2 ^ towerExp h n`. -/
def towerExp : ℕ → ℕ → ℕ
  | 0, n => n
  | h + 1, n => 2 ^ towerExp h n

/-- Monotonicity of `towerExp h` in its base argument `n`. -/
theorem towerExp_mono (h : ℕ) {a b : ℕ} (hab : a ≤ b) : towerExp h a ≤ towerExp h b := by
  induction h with
  | zero => exact hab
  | succ h ih => exact Nat.pow_le_pow_right (by decide) ih

/-- Every tower level dominates its argument (`n ≤ towerExp h n`). -/
theorem le_towerExp (h n : ℕ) : n ≤ towerExp h n := by
  induction h with
  | zero => exact Nat.le_refl n
  | succ h ih =>
    exact Nat.le_trans ih (Nat.le_of_lt (Nat.lt_two_pow_self (n := towerExp h n)))

/-- **Strict Non-Elementary Tower Separation (`towerExp_strict_hierarchy`):**
For every height `h` and constant factor `C`, `towerExp (h + 1)` strictly dominates
`C * towerExp h` for sufficiently large `n`. -/
theorem towerExp_strict_hierarchy (h C : ℕ) :
    ∃ n : ℕ, C * towerExp h n < towerExp (h + 1) n := by
  refine ⟨C + 5, ?_⟩
  have hge : C + 5 ≤ towerExp h (C + 5) := le_towerExp h (C + 5)
  set M := towerExp h (C + 5)
  have hsq_lt : ∀ k ≥ 5, k * k < 2 ^ k := by
    intro k hk
    obtain ⟨d, rfl⟩ : ∃ d, k = 5 + d := ⟨k - 5, by omega⟩
    induction d with
    | zero => decide
    | succ d ihd =>
      have h5d : 5 ≤ 5 + d := by omega
      have hsq : (5 + d + 1) * (5 + d + 1) ≤ 2 * ((5 + d) * (5 + d)) := by nlinarith
      have h2 : 2 * ((5 + d) * (5 + d)) < 2 * 2 ^ (5 + d) :=
        Nat.mul_lt_mul_of_pos_left (ihd (by omega)) (by decide)
      rw [show 5 + (d + 1) = (5 + d) + 1 by omega, Nat.pow_succ']
      omega
  have hM5 : 5 ≤ M := by omega
  have hCM : C * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
  exact Nat.lt_of_le_of_lt hCM (hsq_lt M hM5)

/-- Exact state-count helper for `nbwListUnion`. -/
private theorem nbwListUnion_states {α : Type} (As : List (NBW α)) :
    (nbwListUnion As).states = (As.map NBW.states).sum := by
  induction As with
  | nil => rfl
  | cons A As ih => simp [nbwListUnion, nbwUnion, ih]

/-- **Quantitative State-Count Bound for Constructive Büchi Complementation (`nbwComplement`):**
`(nbwComplement A).states ≤ 2 ^ (4 * A.states ^ 2 + 2)` (single-exponential blowup in `A.states ^ 2`
matching Ramsey's theorem / Büchi's congruence monoid of size `2 ^ (2 * n ^ 2)`). -/
theorem nbwComplement_states_le {α : Type} [FinAlpha α] (A : NBW α) :
    (nbwComplement A).states ≤ 2 ^ (4 * A.states ^ 2 + 2) := by
  unfold nbwComplement
  rw [nbwListUnion_states, List.map_map]
  set R := (reachableProfiles A).length
  have hR_le : R ≤ 2 ^ (2 * A.states ^ 2) := by
    have hcard := length_le_card_of_nodup (reachableProfiles_nodup A)
    rw [buchiProfile_card] at hcard
    simpa [Nat.pow_two, Nat.mul_assoc] using hcard
  have hidem_le : (reachableIdempotents A).length ≤ R := List.length_filter_le _ _
  have hsum : ((reachableIdempotents A).map (NBW.states ∘ nbwForIdem A)).sum =
      (reachableIdempotents A).length * (R + R + 1) := by
    have hconst : ∀ l : List (BuchiProfile A.states),
        (l.map (NBW.states ∘ nbwForIdem A)).sum = l.length * (R + R + 1) := by
      intro l
      induction l with
      | nil => simp
      | cons _ rest ih =>
        simp only [List.map_cons, Function.comp_apply, nbwForIdem, nbwOfDFAs, List.sum_cons,
          List.length_cons, ih]
        ring
    exact hconst (reachableIdempotents A)
  rw [hsum]
  have h1 : (reachableIdempotents A).length * (R + R + 1) ≤ R * (2 * R + 1) := by
    have hrr : R + R + 1 = 2 * R + 1 := by omega
    rw [hrr]
    exact Nat.mul_le_mul_right _ hidem_le
  have h2 : R * (2 * R + 1) ≤ 3 * (2 ^ (2 * A.states ^ 2)) ^ 2 := by
    have hpos : 1 ≤ 2 ^ (2 * A.states ^ 2) := Nat.one_le_two_pow
    nlinarith
  have h3 : 3 * (2 ^ (2 * A.states ^ 2)) ^ 2 ≤ 2 ^ (4 * A.states ^ 2 + 2) := by
    have hsq : (2 ^ (2 * A.states ^ 2)) ^ 2 = 2 ^ (4 * A.states ^ 2) := by
      rw [← Nat.pow_mul]; congr 1; ring
    rw [hsq, Nat.pow_add]
    have h4 : 2 ^ 2 = 4 := rfl
    rw [h4]
    omega
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

/-- Exact complementation-call counter for `elimPrefixBlocksAux`, matching the exact branches of
`elimPrefixBlocksAux`. -/
def elimComplementCalls : (m : ℕ) → (Fin m → Bool) → (negated : Bool) → ℕ × Bool
  | 0, _, negated => (0, negated)
  | m + 1, qs, negated =>
    let qLast := qs (Fin.last m)
    let qsInit : Fin m → Bool := fun i => qs i.castSucc
    if qLast then
      let c := if negated then 1 else 0
      let r := elimComplementCalls m qsInit false
      (c + r.1, r.2)
    else
      let c := if negated then 0 else 1
      let r := elimComplementCalls m qsInit true
      (c + r.1, r.2)

/-- Total `nbwComplement` calls performed by `elimPrefixNBW` on quantifier prefix `qs`. -/
def totalComplementCalls {k : ℕ} (qs : Fin k → Bool) : ℕ :=
  let r := elimComplementCalls k qs false
  r.1 + if r.2 then 1 else 0

/-- Helper: `altDepth` when appending a single element `b` at the end of a list `l`. -/
private theorem altDepth_append_singleton (l : List Bool) (b : Bool) :
    altDepth (l ++ [b]) =
      altDepth l + match l.getLast? with | none => 0 | some last => if last = b then 0 else 1 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => simp [altDepth]
    | cons a₂ rest' =>
      simp only [List.cons_append, altDepth, List.getLast?_cons_cons] at ih ⊢
      rw [ih]
      omega

/-- Helper: `List.ofFn (fun i : Fin m => qs i.castSucc) ++ [qs (Fin.last m)] = List.ofFn qs`. -/
private theorem ofFn_snoc {α : Type} {m : ℕ} (f : Fin (m + 1) → α) :
    List.ofFn (fun i : Fin m => f i.castSucc) ++ [f (Fin.last m)] = List.ofFn f := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    by_cases hlt : i < m
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn, List.getElem_ofFn]
      rfl
    · have heq : i = m := by simp at hi₂; omega
      subst heq
      rw [List.getElem_append_right (by simp), List.getElem_ofFn]
      simp [Fin.last]

/-- **Exact Complementation-Count Theorem (`elimComplementCalls_eq_altDepth`):**
For every nonempty prefix `qs : Fin (m + 1) → Bool`, the number of `nbwComplement` calls inside
`elimPrefixBlocksAux` starting at `negated` equals:
`altDepth (List.ofFn qs) + (if qs (Fin.last m) = !negated then 0 else 1)`.
In particular, starting at `negated = false`:
- `∃*` (`altDepth = 0`, all `true`) uses **`0`** complementations!
- `∀*` (`altDepth = 0`, all `false`) uses `1` inner + `1` outer (or **`0`** on the negated matrix
  via `evalHyperLTL_dual_iff`!).
- Every quantifier alternation (`∃ ↔ ∀`) adds **exactly `+1`** complementation! -/
theorem elimComplementCalls_eq_altDepth :
    ∀ (m : ℕ) (qs : Fin (m + 1) → Bool) (negated : Bool),
      (elimComplementCalls (m + 1) qs negated).1 =
        prefixAltDepth qs + (if qs (Fin.last m) = !negated then 0 else 1) ∧
      (elimComplementCalls (m + 1) qs negated).2 = !(qs 0)
  | 0, qs, negated => by
    simp only [elimComplementCalls, prefixAltDepth, List.ofFn_succ, List.ofFn_zero, altDepth]
    have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [h0]
    cases qs 0 <;> cases negated <;> decide
  | m + 1, qs, negated => by
    let qsInit : Fin (m + 1) → Bool := fun i => qs i.castSucc
    have hof := ofFn_snoc qs
    have halt : prefixAltDepth qs =
        prefixAltDepth qsInit + (if qsInit (Fin.last m) = qs (Fin.last (m + 1)) then 0 else 1) := by
      unfold prefixAltDepth
      rw [← hof, altDepth_append_singleton]
      have hlast_ofFn : (List.ofFn qsInit).getLast? = some (qsInit (Fin.last m)) := by
        rw [List.getLast?_eq_getElem?]
        have hlen : (List.ofFn qsInit).length = m + 1 := List.length_ofFn
        rw [hlen, Nat.add_sub_cancel, List.getElem?_eq_getElem (by rw [hlen]; omega),
          List.getElem_ofFn]
        rfl
      rw [hlast_ofFn]
    have h0eq : qsInit 0 = qs 0 := rfl
    have hunf : elimComplementCalls (m + 2) qs negated =
        if qs (Fin.last (m + 1)) then
          ((if negated then 1 else 0) + (elimComplementCalls (m + 1) qsInit false).1,
            (elimComplementCalls (m + 1) qsInit false).2)
        else
          ((if negated then 0 else 1) + (elimComplementCalls (m + 1) qsInit true).1,
            (elimComplementCalls (m + 1) qsInit true).2) := rfl
    rw [hunf]
    cases hql : qs (Fin.last (m + 1)) with
    | true =>
      have hrec := elimComplementCalls_eq_altDepth m qsInit false
      simp only [↓reduceIte, hrec.1, hrec.2, h0eq, halt, hql]
      cases qsInit (Fin.last m) <;> cases negated <;> simp <;> omega
    | false =>
      have hrec := elimComplementCalls_eq_altDepth m qsInit true
      simp only [Bool.false_eq_true, ↓reduceIte, hrec.1, hrec.2, h0eq, halt, hql]
      cases qsInit (Fin.last m) <;> cases negated <;> simp <;> omega

/-- **Zero-Alternation (`∃*` and `∀*`) Polynomial-in-`|K|` Model-Checking Bound (FRS 2015):**
1. For any `∃*` formula (`∀ i, φ.quants i = true`), `elimPrefixNBW` executes **zero**
   `nbwComplement` calls (`totalComplementCalls = 0`) and its final automaton has state count
   **exactly** `(2 * K.numStates) ^ k * A_mat.states` (purely polynomial in `K.numStates` for fixed `k`!).
2. Equivalently, via `selfCompNBW`, `∃*` model checking reduces directly to `NBW` nonemptiness of
   `nbwInter (selfCompNBW K k) A_mat` of size `2 * K.numStates ^ k * A_mat.states`, and `∀*`
   model checking reduces by exact duality (`evalHyperLTL_dual_iff`) to `NBW` emptiness of
   `nbwInter (selfCompNBW K k) A_neg_mat` of size `2 * K.numStates ^ k * A_neg_mat.states`! -/
theorem frs15_zero_alt_poly_in_kripke {p k : ℕ} (K : FinKripke (Fin p))
    (φ : HyperLTLFormula (Fin p) k) :
    (∀ (A_mat : NBW (Fin k → APVal (Fin p))),
      (∀ i, φ.quants i = true) →
      (∀ w, w ∈ A_mat.lang ↔ evalMatrix (fun i n => w n i) 0 φ.matrix) →
      totalComplementCalls φ.quants = 0 ∧
      (elimPrefixNBW K φ.quants A_mat).states = (2 * K.numStates) ^ k * A_mat.states ∧
      (evalHyperLTL K.traces φ ↔ (nbwInter (selfCompNBW K k) A_mat).lang.Nonempty) ∧
      (nbwInter (selfCompNBW K k) A_mat).states = K.numStates ^ k * A_mat.states * 2) ∧
    (∀ (A_neg : NBW (Fin k → APVal (Fin p))),
      (∀ i, φ.quants i = false) →
      (∀ w, w ∈ A_neg.lang ↔ ¬ evalMatrix (fun i n => w n i) 0 φ.matrix) →
      (evalHyperLTL K.traces φ ↔ (nbwInter (selfCompNBW K k) A_neg).lang = ∅) ∧
      (nbwInter (selfCompNBW K k) A_neg).states = K.numStates ^ k * A_neg.states * 2) := by
  have hexists_self : ∀ (m : ℕ) (qs : Fin m → Bool) (P : (Fin m → Trace (APVal (Fin p))) → Prop),
      (∀ i, qs i = true) →
      (evalQuantPrefix K.traces m qs P ↔
        ∃ πs : Fin m → Trace (APVal (Fin p)), (∀ i, πs i ∈ K.traces) ∧ P πs) := by
    intro m
    induction m with
    | zero =>
      intro _ P _
      simp only [evalQuantPrefix]
      exact ⟨fun h => ⟨Fin.elim0, fun i => i.elim0, h⟩, fun ⟨_, _, h⟩ => by convert h⟩
    | succ m ih =>
      intro qs P hall
      simp only [evalQuantPrefix, hall 0, ↓reduceIte]
      constructor
      · rintro ⟨t, ht, hrec⟩
        obtain ⟨ρ, hρ, hP⟩ := (ih (fun i => qs i.succ) _ (fun i => hall i.succ)).mp hrec
        exact ⟨Fin.cons t ρ, fun i => Fin.cases ht hρ i, hP⟩
      · rintro ⟨πs, hπs, hP⟩
        refine ⟨πs 0, hπs 0, (ih (fun i => qs i.succ) _ (fun i => hall i.succ)).mpr
          ⟨Fin.tail πs, fun i => hπs i.succ, ?_⟩⟩
        simpa [Fin.cons_self_tail] using hP
  have hstates_ex : ∀ (m : ℕ) (qs : Fin m → Bool) (A : NBW (Fin m → APVal (Fin p))),
      (∀ i, qs i = true) →
      (elimPrefixBlocksAux K m qs false A).2 = false ∧
      (elimPrefixBlocksAux K m qs false A).1.states = (2 * K.numStates) ^ m * A.states := by
    intro m
    induction m with
    | zero =>
      intro _ A _
      simp [elimPrefixBlocksAux]
    | succ m ih =>
      intro qs A hall
      simp only [elimPrefixBlocksAux, hall (Fin.last m), ↓reduceIte, Bool.false_eq_true]
      obtain ⟨hpol, hst⟩ := ih (fun i => qs i.castSucc) (elimExistLastNBW K A)
        (fun i => hall i.castSucc)
      refine ⟨hpol, ?_⟩
      rw [hst]
      change (2 * K.numStates) ^ m * (K.numStates * A.states * 2) =
        (2 * K.numStates) ^ (m + 1) * A.states
      rw [Nat.pow_succ]
      ring
  constructor
  · intro A_mat hall hmat
    have hcalls : totalComplementCalls φ.quants = 0 := by
      cases k with
      | zero => rfl
      | succ k' =>
        unfold totalComplementCalls
        dsimp only
        obtain ⟨hc, hp⟩ := elimComplementCalls_eq_altDepth k' φ.quants false
        have hdepth : prefixAltDepth φ.quants = 0 := by
          have hall_list : ∀ l : List Bool, (∀ b ∈ l, b = true) → altDepth l = 0 := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons a rest ihr =>
              cases rest with
              | nil => intro _; rfl
              | cons b rest' =>
                intro h
                have ha : a = true := h a (List.mem_cons_self ..)
                have hb : b = true := h b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                have htail : altDepth (b :: rest') = 0 :=
                  ihr (fun x hx => h x (List.mem_cons_of_mem _ hx))
                simp only [altDepth, ha, hb, ↓reduceIte, Nat.zero_add]
                simpa [hb] using htail
          exact hall_list (List.ofFn φ.quants) (fun b hb => by
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb; exact hall i)
        simp [hc, hp, hdepth, hall]
    obtain ⟨hpol, hst⟩ := hstates_ex k φ.quants A_mat hall
    refine ⟨hcalls, by simp [elimPrefixNBW, hpol, hst], ?_, rfl⟩
    rw [evalHyperLTL, hexists_self k φ.quants _ hall]
    constructor
    · rintro ⟨πs, hπs, hP⟩
      refine ⟨fun n i => πs i n, ?_⟩
      rw [nbwInter_lang]
      exact ⟨(selfCompNBW_lang K k _).mpr hπs, (hmat _).mpr hP⟩
    · rintro ⟨w, hw⟩
      rw [nbwInter_lang] at hw
      exact ⟨fun i n => w n i, (selfCompNBW_lang K k w).mp hw.1, (hmat w).mp hw.2⟩
  · intro A_neg hall hneg
    refine ⟨?_, rfl⟩
    have hdual := evalHyperLTL_dual_iff K.traces φ
    have hnot : ¬ evalHyperLTL K.traces φ ↔
        (nbwInter (selfCompNBW K k) A_neg).lang.Nonempty := by
      rw [← hdual]
      unfold evalHyperLTL HyperLTLFormula.dual
      rw [hexists_self k (fun i => !φ.quants i) _ (fun i => by simp [hall i])]
      constructor
      · rintro ⟨πs, hπs, hP⟩
        refine ⟨fun n i => πs i n, ?_⟩
        rw [nbwInter_lang]
        exact ⟨(selfCompNBW_lang K k _).mpr hπs, (hneg _).mpr hP⟩
      · rintro ⟨w, hw⟩
        rw [nbwInter_lang] at hw
        exact ⟨fun i n => w n i, (selfCompNBW_lang K k w).mp hw.1, (hneg w).mp hw.2⟩
    rw [← Set.not_nonempty_iff_eq_empty, ← hnot, Classical.not_not]

/-- One-step state-growth operator combining existential elimination (`* 2 * |K|`) and optional
Ramsey complementation (`n ↦ 2 ^ (4 * n ^ 2 + 2)`). -/
def compStepBound (n : ℕ) : ℕ := 2 ^ (4 * n ^ 2 + 2)

/-- Monotonicity of `compStepBound`. -/
theorem compStepBound_mono {a b : ℕ} (hab : a ≤ b) : compStepBound a ≤ compStepBound b := by
  unfold compStepBound
  apply Nat.pow_le_pow_right (by decide)
  have hsq : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
  omega

/-- Every `compStepBound` step is bounded above by a `2`-step height-`2` exponential tower. -/
theorem compStepBound_le_tower (n : ℕ) : compStepBound n ≤ 2 ^ (4 * n ^ 2 + 2) := Nat.le_refl _

/-- Exact recursive state-size upper bound tracking `elimPrefixBlocksAux` across alternating blocks:
multiplies by `2 * sK` on each variable and applies `compStepBound` ONLY when a polarity flip occurs. -/
def elimStateBound (sK : ℕ) : (m : ℕ) → (Fin m → Bool) → (negated : Bool) → ℕ → ℕ
  | 0, _, _, s => s
  | m + 1, qs, negated, s =>
    let qLast := qs (Fin.last m)
    let qsInit : Fin m → Bool := fun i => qs i.castSucc
    if qLast then
      let s1 := if negated then compStepBound s else s
      elimStateBound sK m qsInit false (sK * s1 * 2)
    else
      let s1 := if negated then s else compStepBound s
      elimStateBound sK m qsInit true (sK * s1 * 2)

/-- Monotonicity of `elimStateBound` in the initial automaton state size `s`. -/
theorem elimStateBound_mono (sK : ℕ) :
    ∀ (m : ℕ) (qs : Fin m → Bool) (negated : Bool) {a b : ℕ},
      a ≤ b → elimStateBound sK m qs negated a ≤ elimStateBound sK m qs negated b
  | 0, _, _, _, _, hab => hab
  | m + 1, qs, negated, a, b, hab => by
    simp only [elimStateBound]
    split_ifs
    · apply elimStateBound_mono sK m _ _
      exact Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left sK (compStepBound_mono hab))
    · apply elimStateBound_mono sK m _ _
      exact Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left sK hab)
    · apply elimStateBound_mono sK m _ _
      exact Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left sK hab)
    · apply elimStateBound_mono sK m _ _
      exact Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left sK (compStepBound_mono hab))

/-- **Exact State-Size Soundness of `elimPrefixBlocksAux`:**
`(elimPrefixBlocksAux K m qs negated A).1.states ≤ elimStateBound K.numStates m qs negated A.states`. -/
theorem elimPrefixBlocksAux_states_le {p : ℕ} (K : FinKripke (Fin p)) :
    ∀ (m : ℕ) (qs : Fin m → Bool) (negated : Bool) (A : NBW (Fin m → APVal (Fin p))),
      (elimPrefixBlocksAux K m qs negated A).1.states ≤
        elimStateBound K.numStates m qs negated A.states
  | 0, _, _, _ => Nat.le_refl _
  | m + 1, qs, negated, A => by
    simp only [elimPrefixBlocksAux, elimStateBound]
    cases hql : qs (Fin.last m) with
    | true =>
      simp only [↓reduceIte]
      have h1 : (if negated then nbwComplement A else A).states ≤
          (if negated then compStepBound A.states else A.states) := by
        cases negated with
        | false => exact Nat.le_refl _
        | true => exact nbwComplement_states_le A
      have h2 : (elimExistLastNBW K (if negated then nbwComplement A else A)).states ≤
          K.numStates * (if negated then compStepBound A.states else A.states) * 2 := by
        change K.numStates * (if negated then nbwComplement A else A).states * 2 ≤ _
        exact Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left K.numStates h1)
      exact Nat.le_trans (elimPrefixBlocksAux_states_le K m _ false _)
        (elimStateBound_mono K.numStates m _ false h2)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : (if negated then A else nbwComplement A).states ≤
          (if negated then A.states else compStepBound A.states) := by
        cases negated with
        | true => exact Nat.le_refl _
        | false => exact nbwComplement_states_le A
      have h2 : (elimExistLastNBW K (if negated then A else nbwComplement A)).states ≤
          K.numStates * (if negated then A.states else compStepBound A.states) * 2 := by
        change K.numStates * (if negated then A else nbwComplement A).states * 2 ≤ _
        exact Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left K.numStates h1)
      exact Nat.le_trans (elimPrefixBlocksAux_states_le K m _ true _)
        (elimStateBound_mono K.numStates m _ true h2)

/-- **Finkbeiner–Rabe–Sánchez (CAV 2015) Quantifier-Alternation Tower Synthesis:**
Packages all quantitative alternation-tower facts for synchronous `HyperLTL` model checking:
1. Exact complementation-count law `totalComplementCalls qs ≤ prefixAltDepth qs + 2` (and `= 0`
   for `∃*`), with every polarity switch adding exactly `+1` exponential `nbwComplement` step.
2. Exact automaton state bound `(elimPrefixNBW K qs A_mat).states` bounded by `elimStateBound`
   (and one outer `compStepBound` iff outermost quantifier is `∀`).
3. Strict non-elementary tower hierarchy `towerExp_strict_hierarchy` across alternation depths. -/
theorem frs15_alternation_tower_bounds {p m : ℕ} (K : FinKripke (Fin p))
    (qs : Fin (m + 1) → Bool) (A_mat : NBW (Fin (m + 1) → APVal (Fin p))) :
    totalComplementCalls qs =
      prefixAltDepth qs +
        (if qs (Fin.last m) then 0 else 1) +
        (if qs 0 then 0 else 1) ∧
    (elimPrefixNBW K qs A_mat).states ≤
      (if qs 0 then elimStateBound K.numStates (m + 1) qs false A_mat.states
       else compStepBound (elimStateBound K.numStates (m + 1) qs false A_mat.states)) ∧
    (∀ h C : ℕ, ∃ n : ℕ, C * towerExp h n < towerExp (h + 1) n) := by
  obtain ⟨hc, hp⟩ := elimComplementCalls_eq_altDepth m qs false
  have hpol_eq : (elimPrefixBlocksAux K (m + 1) qs false A_mat).2 =
      (elimComplementCalls (m + 1) qs false).2 := by
    have hgen : ∀ (r : ℕ) (qs' : Fin r → Bool) (neg : Bool) (A : NBW (Fin r → APVal (Fin p))),
        (elimPrefixBlocksAux K r qs' neg A).2 = (elimComplementCalls r qs' neg).2 := by
      intro r
      induction r with
      | zero => intro _ _ _; rfl
      | succ r' ihr =>
        intro qs' neg A
        simp only [elimPrefixBlocksAux, elimComplementCalls]
        split_ifs <;> exact ihr _ _ _
    exact hgen (m + 1) qs false A_mat
  refine ⟨?_, ?_, towerExp_strict_hierarchy⟩
  · unfold totalComplementCalls
    dsimp only
    rw [hc, hp]
    cases qs (Fin.last m) <;> cases qs 0 <;> simp
  · unfold elimPrefixNBW
    dsimp only
    rw [hpol_eq, hp]
    have hst := elimPrefixBlocksAux_states_le K (m + 1) qs false A_mat
    cases h0 : qs 0 with
    | true => simpa using hst
    | false =>
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact Nat.le_trans (nbwComplement_states_le _) (compStepBound_mono hst)

/-- Concrete `2`-alternation `∀∃∀` `HyperLTL` prefix witness (`[false, true, false]`). -/
def alt2Prefix : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false

/-- **Concrete Alternation-Depth Witnesses (`0`-alt, `1`-alt, `2`-alt):**
- `hyperLTL_ObsDet` (`∀∀`) has `prefixAltDepth = 0`;
- `hyperLTL_GNI` (`∀∀∃`) and `hyperLTL_Noninf` (`∀∃`) have `prefixAltDepth = 1`;
- `alt2Prefix` (`∀∃∀`) has `prefixAltDepth = 2`. -/
theorem witness_hyperltl_alternation_depths :
    prefixAltDepth hyperLTL_ObsDet.quants = 0 ∧
    prefixAltDepth hyperLTL_GNI.quants = 1 ∧
    prefixAltDepth hyperLTL_Noninf.quants = 1 ∧
    prefixAltDepth alt2Prefix = 2 := by
  decide

end PNP.HyperLTLAlternationAutomataTheorem

