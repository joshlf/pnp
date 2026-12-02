/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AC0ModPFregeCountingCore
import PNP.AC0ModPFregeCountingSeparations
import PNP.CountMV0Independence
import PNP.ModularFregeHierarchy
import PNP.ModularFregeSeparations

/-!
# Constant-Depth `AC⁰`-Frege with Counting Axioms (`AC⁰_d-Frege + Count_p`) and `V⁰ + Count_p`

This module formalizes constant-depth Boolean Frege augmented with modular counting axiom schemas
(`AC⁰_d-Frege + Count_p`, following Beame–Impagliazzo–Krajíček–Pitassi–Pudlák *Proc. LMS* 1996 and
Impagliazzo–Segerlind *FOCS* 2001, pp. 200–209, `doi:10.1109/SFCS.2001.959894`) alongside its
two-sorted bounded-arithmetic counterpart `V⁰ + Count_p` (strictly `Σ^B_0`-comprehension plus the
`Count_p` axiom schema, without native `MOD_p` gates):

1. **Syntactic Proof System `AC⁰_d-Frege + Count_p` (`Section 1`):**
   - Defines `countAxiomSequent S σ` for any `p`-uniform hypergraph `S : UniformCountSpec p` with
     `¬ (p ∣ S.numV)` and arbitrary XOR-free `AC⁰` substitution `σ : Fin S.numE → AC02Formula n`.
   - Defines `AC0CountFregeStep p n`, `AC0CountFregeDerivation p cnf d target`,
     `AC0CountFregeRefutation p cnf d`, and the `CNFProofSystem` instance
     `ac0CountFregeSystem p d hp`, proving unconditional soundness (`ac0CountFrege_sound`,
     `ac0CountFrege_refutation_sound`).
2. **Upward `p`-Simulations `AC⁰_d-Frege ≤_p AC⁰_d-Frege + Count_p ≤_p AC⁰[p]-Frege` (`Section 2`):**
   - Embeds `ac0PKFregeSystem d` (and `ac0FregeSystem d`, `dagResSystem`) into
     `ac0CountFregeSystem p d hp` with zero depth or size overhead
     (`ac0CountFrege_p_simulates_ac0PKFrege`).
   - Compiles every `AC0CountFregeRefutation p cnf d` constructively into a polynomial-size
     depth-`(d + 2)` `AC⁰[p]`-Frege refutation (`ac0ModPFrege_p_simulates_ac0CountFrege`),
     substituting `ac02ToModP ∘ σ` into `countCNF_ac0ModPFrege_poly_refutation` and lifting
     hypotheses into the sequent antecedent.
3. **Unconditional Strict First Separation `AC⁰_d-Frege ⊊_p AC⁰_d-Frege + Count_p` (`Section 3`):**
   - Constructs explicit linear-size depth-`2` `AC⁰_2-Frege + Count_p` refutations of `countCNF S`
     (`countCNF_ac0CountFrege_linear_refutation`).
   - Combines with `countCompleteCNF_ac0Frege_superpoly_lower_bound` to prove
     `StrictPSimulates (ac0CountFregeSystem p d _) (ac0PKFregeSystem d)` (and `ac0FregeSystem d`,
     `dagResSystem`) for every `p ≥ 2` and `d ≥ 2` (`ac0CountFrege_strictly_p_dominates_ac0Frege`).
4. **Two-Sorted Bounded Arithmetic `V⁰ ⊊ V⁰ + Count_p ⊊ V⁰(p)` (`Section 4`):**
   - Defines `V0PlusCountProof p` (extending `V0Proof` with the `Count_p` axiom schema
     `countSigmaB0Form p` and arbitrary `Σ^B_0`-definable string substitutions thereof) and
     `V0PlusCountSigmaB1Proof p` (strictly `Σ^B_0`-comprehension without `MOD_p` gates).
   - Proves soundness (`v0PlusCountProof_sound`), constructive `Σ^B_1` witnessing in `AC⁰`
     (`extractV0PlusCountWitness`, `v0PlusCount_sigma11_witnessing_in_ac0`), strict separation
     `V⁰ ⊊ V⁰ + Count_p` via `countSigmaB0Form p`, and unconditional strict separation
     `V⁰ + Count_p ⊊ V⁰(p)` for EVERY prime `p` via `isModQPrefixForm p` (and `isParityPrefixForm`
     at `p = 2`) using Razborov–Smolensky (`modQ_not_in_ac0ModP`) and Håstad (`parity_not_in_AC0`).

## Attribution

Builds on `cslib-community/cslib-frontier` (`Logics/Propositional/Frege.lean`),
`open-goat/pequalnp-proofs` (`Defs/ProofComplexityLin.lean`), and the published modules
`PNP.AC0ModPFregeCountingCore`, `PNP.CountMV0Independence`, `PNP.ModularFregeHierarchy`,
`PNP.ModularFregeSeparations`, and `PNP.AC0ModPFregeCountingSeparations`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AC0FregeWithCountingAxiomsCore

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates)
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.AC0FregeTseitinCore
open PNP.AC0FregeTseitinSeparations (StrictPSimulates ac0PKFrege_p_simulates_ac0Frege)
open PNP.ParisWilkieAC0FregeIndependence
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.ModularFregeRefutations
open PNP.ModularFregeHierarchy
open PNP.ModularFregeSeparations
open PNP.ModularCountingPrinciplesCore
open PNP.AC0ModPFregeCountingCore
open PNP.CountMV0Independence

/-! ## Section 1: Syntactic Proof System `AC⁰_d-Frege + Count_p` and Soundness -/

/-- Substituted modular counting axiom sequent for a `p`-uniform hypergraph
`S : UniformCountSpec p` and formula substitution `σ : Fin S.numE → AC02Formula n`:
asserts that not all substituted clauses of `countCNF S` can hold simultaneously. -/
def countAxiomSequent {p n : Nat} (S : UniformCountSpec p)
    (σ : Fin S.numE → AC02Formula n) : AC0Sequent n :=
  ⟨(countCNF S).map (fun c => substAC02 σ (clauseToAC02 c)), []⟩

/-- Single proof step of constant-depth `AC⁰`-Frege augmented with arbitrary XOR-free `AC⁰`
substitution instances of the modular counting axiom `Count_p` (`countAx`). -/
inductive AC0CountFregeStep (p n : Nat) where
  | ax (φ : AC02Formula n)
  | hyp (c : Clause n)
  | constFalseL
  | constTrueR
  | struct (i : Nat) (Γ' Δ' : List (AC02Formula n))
  | cut (i j : Nat) (φ : AC02Formula n) (Γ Δ : List (AC02Formula n))
  | negL (i : Nat) (φ : AC02Formula n) (Γ Δ : List (AC02Formula n))
  | negR (i : Nat) (φ : AC02Formula n) (Γ Δ : List (AC02Formula n))
  | andL (i k : Nat) (fs Γ Δ : List (AC02Formula n))
  | andR (idxs : List Nat) (fs Γ Δ : List (AC02Formula n))
  | orL (idxs : List Nat) (fs Γ Δ : List (AC02Formula n))
  | orR (i k : Nat) (fs Γ Δ : List (AC02Formula n))
  | countAx (S : UniformCountSpec p) (hndiv : ¬ (p ∣ S.numV))
      (σ : Fin S.numE → AC02Formula n)

/-- Sequent derived by a single `AC0CountFregeStep p n`. -/
def AC0CountFregeStep.sequent {p n : Nat} : AC0CountFregeStep p n → AC0Sequent n
  | .ax φ => ⟨[φ], [φ]⟩
  | .hyp c => ⟨[], [clauseToAC02 c]⟩
  | .constFalseL => ⟨[.const false], []⟩
  | .constTrueR => ⟨[], [.const true]⟩
  | .struct _ Γ' Δ' => ⟨Γ', Δ'⟩
  | .cut _ _ _ Γ Δ => ⟨Γ, Δ⟩
  | .negL _ φ Γ Δ => ⟨.neg φ :: Γ, Δ⟩
  | .negR _ φ Γ Δ => ⟨Γ, .neg φ :: Δ⟩
  | .andL _ _ fs Γ Δ => ⟨.andList fs :: Γ, Δ⟩
  | .andR _ fs Γ Δ => ⟨Γ, .andList fs :: Δ⟩
  | .orL _ fs Γ Δ => ⟨.orList fs :: Γ, Δ⟩
  | .orR _ _ fs Γ Δ => ⟨Γ, .orList fs :: Δ⟩
  | .countAx S _ σ => countAxiomSequent S σ

/-- Embed an ordinary `AC0FregeStep n` into `AC0CountFregeStep p n`. -/
def ac0FregeStepToCount {p n : Nat} : AC0FregeStep n → AC0CountFregeStep p n
  | .ax φ => .ax φ
  | .hyp c => .hyp c
  | .constFalseL => .constFalseL
  | .constTrueR => .constTrueR
  | .struct i Γ' Δ' => .struct i Γ' Δ'
  | .cut i j φ Γ Δ => .cut i j φ Γ Δ
  | .negL i φ Γ Δ => .negL i φ Γ Δ
  | .negR i φ Γ Δ => .negR i φ Γ Δ
  | .andL i k fs Γ Δ => .andL i k fs Γ Δ
  | .andR idxs fs Γ Δ => .andR idxs fs Γ Δ
  | .orL idxs fs Γ Δ => .orL idxs fs Γ Δ
  | .orR i k fs Γ Δ => .orR i k fs Γ Δ

/-- `ac0FregeStepToCount` preserves the derived sequent. -/
theorem ac0FregeStepToCount_sequent {p n : Nat} (s : AC0FregeStep n) :
    (ac0FregeStepToCount (p := p) s).sequent = s.sequent := by
  cases s <;> rfl

/-- Local validity checker for `AC0CountFregeStep p n` relative to CNF `cnf` and prior sequent
trace `prev`. For `.countAx S hndiv σ`, requires every substituted formula `σ e` to be XOR-free
(`(σ e).hasNoXor = true`), while all standard Gentzen steps use `AC0FregeStep.isValid`. -/
def AC0CountFregeStep.isValid {p n : Nat} (cnf : CNF n)
    (prev : List (AC0Sequent n)) : AC0CountFregeStep p n → Bool
  | .ax φ => (AC0FregeStep.ax φ).isValid cnf prev
  | .hyp c => (AC0FregeStep.hyp c).isValid cnf prev
  | .constFalseL => (AC0FregeStep.constFalseL).isValid cnf prev
  | .constTrueR => (AC0FregeStep.constTrueR).isValid cnf prev
  | .struct i Γ' Δ' => (AC0FregeStep.struct i Γ' Δ').isValid cnf prev
  | .cut i j φ Γ Δ => (AC0FregeStep.cut i j φ Γ Δ).isValid cnf prev
  | .negL i φ Γ Δ => (AC0FregeStep.negL i φ Γ Δ).isValid cnf prev
  | .negR i φ Γ Δ => (AC0FregeStep.negR i φ Γ Δ).isValid cnf prev
  | .andL i k fs Γ Δ => (AC0FregeStep.andL i k fs Γ Δ).isValid cnf prev
  | .andR idxs fs Γ Δ => (AC0FregeStep.andR idxs fs Γ Δ).isValid cnf prev
  | .orL idxs fs Γ Δ => (AC0FregeStep.orL idxs fs Γ Δ).isValid cnf prev
  | .orR i k fs Γ Δ => (AC0FregeStep.orR i k fs Γ Δ).isValid cnf prev
  | .countAx S _ σ => (List.finRange S.numE).all (fun e => (σ e).hasNoXor)

/-- `ac0FregeStepToCount` preserves local validity identically. -/
theorem ac0FregeStepToCount_isValid {p n : Nat} (cnf : CNF n)
    (prev : List (AC0Sequent n)) (s : AC0FregeStep n) :
    (ac0FregeStepToCount (p := p) s).isValid cnf prev = s.isValid cnf prev := by
  cases s <;> rfl

/-- Execute a list of `AC0CountFregeStep p n` steps, accumulating derived sequents. -/
def ac0CountFregeRun {p n : Nat} (prev : List (AC0Sequent n)) :
    List (AC0CountFregeStep p n) → List (AC0Sequent n)
  | [] => prev
  | s :: rest => ac0CountFregeRun (prev ++ [s.sequent]) rest

/-- Sequential validity checker for a list of `AC0CountFregeStep p n` steps. -/
def ac0CountFregeStepsValid {p n : Nat} (cnf : CNF n) (prev : List (AC0Sequent n)) :
    List (AC0CountFregeStep p n) → Bool
  | [] => true
  | s :: rest =>
      s.isValid cnf prev && ac0CountFregeStepsValid cnf (prev ++ [s.sequent]) rest

/-- Length of `ac0CountFregeRun prev steps`. -/
theorem ac0CountFregeRun_length {p n : Nat} (prev : List (AC0Sequent n))
    (steps : List (AC0CountFregeStep p n)) :
    (ac0CountFregeRun prev steps).length = prev.length + steps.length := by
  induction steps generalizing prev with
  | nil => simp [ac0CountFregeRun]
  | cons s rest ih =>
      rw [ac0CountFregeRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- `ac0CountFregeRun` distributes over step-list append. -/
theorem ac0CountFregeRun_append {p n : Nat} (prev : List (AC0Sequent n))
    (s₁ s₂ : List (AC0CountFregeStep p n)) :
    ac0CountFregeRun prev (s₁ ++ s₂) = ac0CountFregeRun (ac0CountFregeRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s rest ih => exact ih (prev ++ [s.sequent])

/-- `ac0CountFregeRun` equals `prev ++ steps.map sequent`. -/
theorem ac0CountFregeRun_eq_append_map {p n : Nat} (prev : List (AC0Sequent n))
    (steps : List (AC0CountFregeStep p n)) :
    ac0CountFregeRun prev steps = prev ++ steps.map AC0CountFregeStep.sequent := by
  induction steps generalizing prev with
  | nil => simp [ac0CountFregeRun]
  | cons s rest ih =>
      rw [ac0CountFregeRun, ih, List.append_assoc]
      rfl

/-- Concrete constant-depth `AC⁰_d-Frege + Count_p` derivation of `target` from `cnf`,
restricting every formula in the derivation to XOR-free `AC⁰` formulas of alternation depth `≤ d`. -/
structure AC0CountFregeDerivation (p : Nat) {n : Nat} (cnf : CNF n) (d : Nat)
    (target : AC0Sequent n) where
  steps : List (AC0CountFregeStep p n)
  valid : ac0CountFregeStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_eq : (ac0CountFregeRun [] steps).getD (steps.length - 1) ⟨[], []⟩ = target
  depth_le : (ac0CountFregeRun [] steps).foldl (fun acc S => max acc S.depth) 0 ≤ d
  no_xor : (ac0CountFregeRun [] steps).all AC0Sequent.hasNoXor = true

/-- Total symbol size of an `AC0CountFregeDerivation`. -/
def AC0CountFregeDerivation.symbolSize {p n : Nat} {cnf : CNF n} {d : Nat}
    {target : AC0Sequent n} (π : AC0CountFregeDerivation p cnf d target) : Nat :=
  (ac0CountFregeRun [] π.steps).foldl (fun acc S => acc + S.size) 0 + 1

/-- Number of proof lines in an `AC0CountFregeDerivation`. -/
def AC0CountFregeDerivation.stepCount {p n : Nat} {cnf : CNF n} {d : Nat}
    {target : AC0Sequent n} (π : AC0CountFregeDerivation p cnf d target) : Nat :=
  π.steps.length

/-- Concrete constant-depth `AC⁰_d-Frege + Count_p` refutation of `cnf` deriving `⟨[], []⟩`. -/
abbrev AC0CountFregeRefutation (p : Nat) {n : Nat} (cnf : CNF n) (d : Nat) :=
  AC0CountFregeDerivation p cnf d ⟨[], []⟩

/-- Semantic validity of every `countAxiomSequent S σ` whenever `¬ (p ∣ S.numV)`. -/
theorem countAxiomSequent_valid {p n : Nat} (S : UniformCountSpec p)
    (hndiv : ¬ (p ∣ S.numV)) (σ : Fin S.numE → AC02Formula n) (a : Fin n → Bool) :
    (countAxiomSequent S σ).eval a = true := by
  rw [AC0Sequent.eval_eq_true_iff]
  intro hall
  let α : Fin S.numE → Bool := fun e => (σ e).eval a
  have hsat : (countCNF S).eval α = true := by
    rw [CNF.eval_eq_true_iff]
    intro c hc
    have hmem : substAC02 σ (clauseToAC02 c) ∈ (countAxiomSequent S σ).lhs :=
      List.mem_map.mpr ⟨c, hc, rfl⟩
    have hev := hall _ hmem
    rw [substAC02_eval σ a (clauseToAC02 c), clauseToAC02_eval] at hev
    exact hev
  have hunsat := countCNF_unsat S hndiv α
  rw [hunsat] at hsat
  cases hsat

private theorem ac0CountFregeStep_sound {p n : Nat} {cnf : CNF n} {prev : List (AC0Sequent n)}
    {s : AC0CountFregeStep p n} (hv : s.isValid cnf prev = true)
    (a : Fin n → Bool) (ha : cnf.eval a = true)
    (hprev : ∀ S ∈ prev, S.eval a = true) :
    s.sequent.eval a = true := by
  cases s with
  | countAx S hndiv σ => exact countAxiomSequent_valid S hndiv σ a
  | ax φ => exact AC0FregeStep.sound (s := .ax φ) hv ha hprev
  | hyp c => exact AC0FregeStep.sound (s := .hyp c) hv ha hprev
  | constFalseL => exact AC0FregeStep.sound (s := .constFalseL) hv ha hprev
  | constTrueR => exact AC0FregeStep.sound (s := .constTrueR) hv ha hprev
  | struct i Γ' Δ' => exact AC0FregeStep.sound (s := .struct i Γ' Δ') hv ha hprev
  | cut i j φ Γ Δ => exact AC0FregeStep.sound (s := .cut i j φ Γ Δ) hv ha hprev
  | negL i φ Γ Δ => exact AC0FregeStep.sound (s := .negL i φ Γ Δ) hv ha hprev
  | negR i φ Γ Δ => exact AC0FregeStep.sound (s := .negR i φ Γ Δ) hv ha hprev
  | andL i k fs Γ Δ => exact AC0FregeStep.sound (s := .andL i k fs Γ Δ) hv ha hprev
  | andR idxs fs Γ Δ => exact AC0FregeStep.sound (s := .andR idxs fs Γ Δ) hv ha hprev
  | orL idxs fs Γ Δ => exact AC0FregeStep.sound (s := .orL idxs fs Γ Δ) hv ha hprev
  | orR i k fs Γ Δ => exact AC0FregeStep.sound (s := .orR i k fs Γ Δ) hv ha hprev

private theorem ac0CountFregeStepsValid_sound {p n : Nat} {cnf : CNF n} :
    ∀ (steps : List (AC0CountFregeStep p n)) (prev : List (AC0Sequent n)),
      ac0CountFregeStepsValid cnf prev steps = true →
      ∀ a : Fin n → Bool, cnf.eval a = true →
      (∀ S ∈ prev, S.eval a = true) →
      ∀ S ∈ ac0CountFregeRun prev steps, S.eval a = true
  | [], _, _, _, _, hprev, S, hS => hprev S hS
  | s :: rest, prev, hv, a, ha, hprev, S, hS => by
      simp only [ac0CountFregeStepsValid, Bool.and_eq_true] at hv
      have hs : s.sequent.eval a = true := ac0CountFregeStep_sound hv.1 a ha hprev
      refine ac0CountFregeStepsValid_sound rest (prev ++ [s.sequent]) hv.2 a ha ?_ S hS
      intro T hT
      rcases List.mem_append.mp hT with h1 | h2
      · exact hprev T h1
      · rcases List.mem_singleton.mp h2 with rfl; exact hs

/-- **Soundness of `AC⁰_d-Frege + Count_p` (`ac0CountFrege_sound`):**
Every `AC0CountFregeDerivation p cnf d target` certifies `cnf.eval a = true → target.eval a = true`. -/
theorem ac0CountFrege_sound {p n : Nat} {cnf : CNF n} {d : Nat} {target : AC0Sequent n}
    (π : AC0CountFregeDerivation p cnf d target) :
    ∀ a : Fin n → Bool, cnf.eval a = true → target.eval a = true := by
  intro a ha
  have hall := ac0CountFregeStepsValid_sound π.steps [] π.valid a ha (fun _ h => by cases h)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (ac0CountFregeRun [] π.steps).length := by
    rw [ac0CountFregeRun_length, List.length_nil, Nat.zero_add]; omega
  have hmem : (ac0CountFregeRun [] π.steps).getD (π.steps.length - 1) ⟨[], []⟩ ∈
      ac0CountFregeRun [] π.steps := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  rw [π.last_eq] at hmem
  exact hall target hmem

/-- **Refutation Soundness of `AC⁰_d-Frege + Count_p`:** any refutation certifies `cnf.Unsatisfiable`. -/
theorem ac0CountFrege_refutation_sound {p n : Nat} {cnf : CNF n} {d : Nat}
    (π : AC0CountFregeRefutation p cnf d) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      have hbot := ac0CountFrege_sound π a ha
      cases hbot

/-- `CNFProofSystem` instance for `AC⁰_d-Frege + Count_p` (`ac0CountFregeSystem p d`). -/
def ac0CountFregeSystem (p d : Nat) : CNFProofSystem where
  Proof := fun cnf => AC0CountFregeRefutation p cnf d
  size := fun π => π.symbolSize
  sound := fun π => ac0CountFrege_refutation_sound π

/-! ## Section 2: Upward `p`-Simulations `AC⁰_d-Frege ≤_p AC⁰_d-Frege + Count_p ≤_p AC⁰[p]-Frege` -/

private theorem ac0CountFregeRun_map_toCount {p n : Nat} (prev : List (AC0Sequent n))
    (steps : List (AC0FregeStep n)) :
    ac0CountFregeRun prev (steps.map (ac0FregeStepToCount (p := p))) =
      ac0FregeRun prev steps := by
  induction steps generalizing prev with
  | nil => rfl
  | cons s rest ih =>
      simp only [List.map_cons, ac0CountFregeRun, ac0FregeRun, ac0FregeStepToCount_sequent]
      exact ih (prev ++ [s.sequent])

private theorem ac0CountFregeStepsValid_map_toCount {p n : Nat} (cnf : CNF n)
    (prev : List (AC0Sequent n)) (steps : List (AC0FregeStep n)) :
    ac0CountFregeStepsValid cnf prev (steps.map (ac0FregeStepToCount (p := p))) =
      ac0FregeStepsValid cnf prev steps := by
  induction steps generalizing prev with
  | nil => rfl
  | cons s rest ih =>
      simp only [List.map_cons, ac0CountFregeStepsValid, ac0FregeStepsValid,
        ac0FregeStepToCount_isValid, ac0FregeStepToCount_sequent]
      rw [ih]

/-- Direct size- and depth-preserving embedding of any `AC0FregeDerivation` into
`AC0CountFregeDerivation p`. -/
def ac0FregeToCountDerivation (p : Nat) {n : Nat} {cnf : CNF n} {d : Nat}
    {target : AC0Sequent n} (π : AC0FregeDerivation cnf d target) :
    AC0CountFregeDerivation p cnf d target where
  steps := π.steps.map (ac0FregeStepToCount (p := p))
  valid := by rw [ac0CountFregeStepsValid_map_toCount]; exact π.valid
  nonempty := by intro h; exact π.nonempty (List.map_eq_nil_iff.mp h)
  last_eq := by rw [ac0CountFregeRun_map_toCount, List.length_map]; exact π.last_eq
  depth_le := by rw [ac0CountFregeRun_map_toCount]; exact π.depth_le
  no_xor := by rw [ac0CountFregeRun_map_toCount]; exact π.no_xor

/-- `AC⁰_d-Frege + Count_p` `p`-simulates `AC⁰_d-Frege` (`ac0PKFregeSystem d`) with zero overhead. -/
theorem ac0CountFrege_p_simulates_ac0PKFrege (p d : Nat) :
    PSimulates (ac0CountFregeSystem p d) (ac0PKFregeSystem d) := by
  refine ⟨1, 1, fun {n cnf} π => ⟨ac0FregeToCountDerivation p π, ?_⟩⟩
  have hsz : (ac0FregeToCountDerivation p π).symbolSize = π.symbolSize := by
    dsimp only [AC0CountFregeDerivation.symbolSize, AC0FregeDerivation.symbolSize,
      ac0FregeToCountDerivation]
    rw [ac0CountFregeRun_map_toCount]
  show (ac0FregeToCountDerivation p π).symbolSize ≤ 1 * (π.symbolSize + cnfSize cnf + n + 2) ^ 1
  rw [hsz, Nat.pow_one, Nat.one_mul]; omega

/-- `AC⁰_d-Frege + Count_p` `p`-simulates formula-based `ac0FregeSystem d`. -/
theorem ac0CountFrege_p_simulates_ac0Frege (p d : Nat) :
    PSimulates (ac0CountFregeSystem p d) (ac0FregeSystem d) :=
  psimulates_trans (ac0CountFrege_p_simulates_ac0PKFrege p d) (ac0PKFrege_p_simulates_ac0Frege d)

/-- `AC⁰_d-Frege + Count_p` (`d ≥ 1`) `p`-simulates general DAG Resolution `dagResSystem`. -/
theorem ac0CountFrege_p_simulates_dagRes (p d : Nat) (hd : 1 ≤ d) :
    PSimulates (ac0CountFregeSystem p d) dagResSystem :=
  psimulates_trans (ac0CountFrege_p_simulates_ac0PKFrege p d) (ac0PKFrege_p_simulates_dagRes_ge hd)

/-! ### Formula Substitution and Antecedent Lifting for `AC⁰[p]`-Frege -/

/-- Substitute `AC0ModPFormula p n` formulas for propositional variables inside an
`AC0ModPFormula p m`. -/
def substAC0ModP {p m n : Nat} (σ : Fin m → AC0ModPFormula p n) :
    AC0ModPFormula p m → AC0ModPFormula p n
  | .var i => σ i
  | .const b => .const b
  | .neg f => .neg (substAC0ModP σ f)
  | .bigOr fs => .bigOr (substList σ fs)
  | .bigAnd fs => .bigAnd (substList σ fs)
  | .modPGate r fs => .modPGate r (substList σ fs)
where
  -- Elementwise substitution helper for formula lists.
  substList {p m n : Nat} (σ : Fin m → AC0ModPFormula p n) :
      List (AC0ModPFormula p m) → List (AC0ModPFormula p n)
    | [] => []
    | f :: rest => substAC0ModP σ f :: substList σ rest

private theorem substAC0ModP_substList_eq_map {p m n : Nat}
    (σ : Fin m → AC0ModPFormula p n) :
    ∀ fs : List (AC0ModPFormula p m),
      substAC0ModP.substList σ fs = fs.map (substAC0ModP σ)
  | [] => rfl
  | f :: rest => by
      change substAC0ModP σ f :: substAC0ModP.substList σ rest =
        substAC0ModP σ f :: rest.map (substAC0ModP σ)
      rw [substAC0ModP_substList_eq_map σ rest]

mutual
  /-- `ac02ToModP` commutes with formula substitution on XOR-free formulas. -/
  theorem ac02ToModP_substAC02 {p m n : Nat} (σ : Fin m → AC02Formula n)
      (hσ : ∀ v, (σ v).hasNoXor = true) :
      ∀ φ : AC02Formula m, φ.hasNoXor = true →
        ac02ToModP (p := p) (substAC02 σ φ) =
          substAC0ModP (fun v => ac02ToModP (p := p) (σ v)) (ac02ToModP (p := p) φ)
    | .var v, _ => by simp [substAC02, ac02ToModP, substAC0ModP]
    | .const _, _ => by simp [substAC02, ac02ToModP, substAC0ModP]
    | .neg ψ, h => by
        simp only [substAC02, ac02ToModP, substAC0ModP]
        rw [ac02ToModP_substAC02 σ hσ ψ h]
    | .orList fs, h => by
        simp only [substAC02, ac02ToModP, substAC0ModP]
        rw [substAC0ModP_substList_eq_map, ac02ToModP_substAC02_list σ hσ fs
          (by simpa [AC02Formula.hasNoXor] using h)]
    | .andList fs, h => by
        simp only [substAC02, ac02ToModP, substAC0ModP]
        rw [substAC0ModP_substList_eq_map, ac02ToModP_substAC02_list σ hσ fs
          (by simpa [AC02Formula.hasNoXor] using h)]
    | .xorList _, h => by cases h

  private theorem ac02ToModP_substAC02_list {p m n : Nat} (σ : Fin m → AC02Formula n)
      (hσ : ∀ v, (σ v).hasNoXor = true) :
      ∀ l : List (AC02Formula m), AC02Formula.hasNoXor.allNoXor l = true →
        (substAC02.substList σ l).map (ac02ToModP (p := p)) =
          (l.map (ac02ToModP (p := p))).map (substAC0ModP fun v => ac02ToModP (p := p) (σ v))
    | [], _ => rfl
    | g :: gs, hl => by
        dsimp only [AC02Formula.hasNoXor.allNoXor] at hl
        rw [Bool.and_eq_true] at hl
        simp only [substAC02.substList, List.map_cons]
        rw [ac02ToModP_substAC02 σ hσ g hl.1, ac02ToModP_substAC02_list σ hσ gs hl.2]
end

private theorem ac02ToModP_clauseToAC02 {p n : Nat} (c : Clause n) :
    ac02ToModP (p := p) (clauseToAC02 c) = clauseToAC0ModP c := by
  simp only [clauseToAC02, clauseToAC0ModP, ac02ToModP]
  congr 1
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.map_cons, ih]
      congr 1
      dsimp only [litToAC02, litToAC0ModP]
      cases l.sign <;> simp [ac02ToModP]

private theorem clauseToAC02_hasNoXor_core {n : Nat} (c : Clause n) :
    (clauseToAC02 c).hasNoXor = true := by
  dsimp only [clauseToAC02, AC02Formula.hasNoXor]
  induction c with
  | nil => rfl
  | cons l ls ih =>
      rw [List.map_cons]
      dsimp only [AC02Formula.hasNoXor.allNoXor]
      rw [Bool.and_eq_true]
      refine ⟨?_, ih⟩
      dsimp only [litToAC02]; cases l.sign <;> rfl

mutual
  /-- Depth bound under `substAC0ModP`: substituting depth-`≤ d₀` formulas increases depth by `≤ d₀`. -/
  theorem substAC0ModP_depth_le {p m n : Nat} (σ : Fin m → AC0ModPFormula p n) (d₀ : Nat)
      (hd₀ : ∀ v, (σ v).depth ≤ d₀) :
      ∀ φ : AC0ModPFormula p m, (substAC0ModP σ φ).depth ≤ φ.depth + d₀
    | .var v => by dsimp only [substAC0ModP, AC0ModPCircuit.depth]; have := hd₀ v; omega
    | .const _ => Nat.zero_le _
    | .neg ψ => by
        dsimp only [substAC0ModP, AC0ModPCircuit.depth]
        exact substAC0ModP_depth_le σ d₀ hd₀ ψ
    | .bigOr fs => by
        dsimp only [substAC0ModP, AC0ModPCircuit.depth]
        have := substAC0ModP_listMaxDepth_le σ d₀ hd₀ fs; omega
    | .bigAnd fs => by
        dsimp only [substAC0ModP, AC0ModPCircuit.depth]
        have := substAC0ModP_listMaxDepth_le σ d₀ hd₀ fs; omega
    | .modPGate _ fs => by
        dsimp only [substAC0ModP, AC0ModPCircuit.depth]
        have := substAC0ModP_listMaxDepth_le σ d₀ hd₀ fs; omega

  /-- List-maximum depth bound helper for `substAC0ModP`. -/
  theorem substAC0ModP_listMaxDepth_le {p m n : Nat} (σ : Fin m → AC0ModPFormula p n) (d₀ : Nat)
      (hd₀ : ∀ v, (σ v).depth ≤ d₀) :
      ∀ fs : List (AC0ModPFormula p m),
        AC0ModPCircuit.depth.listMaxDepth (substAC0ModP.substList σ fs) ≤
          AC0ModPCircuit.depth.listMaxDepth fs + d₀
    | [] => Nat.zero_le _
    | f :: rest => by
        dsimp only [substAC0ModP.substList, AC0ModPCircuit.depth.listMaxDepth]
        have h1 := substAC0ModP_depth_le σ d₀ hd₀ f
        have h2 := substAC0ModP_listMaxDepth_le σ d₀ hd₀ rest
        omega
end

private theorem ac0ModPCircuit_size_pos {p n : Nat} : ∀ φ : AC0ModPFormula p n, 1 ≤ φ.size
  | .var _ => Nat.le_refl 1
  | .const _ => Nat.le_refl 1
  | .neg _ => by dsimp only [AC0ModPCircuit.size]; omega
  | .bigOr _ => by dsimp only [AC0ModPCircuit.size]; omega
  | .bigAnd _ => by dsimp only [AC0ModPCircuit.size]; omega
  | .modPGate _ _ => by dsimp only [AC0ModPCircuit.size]; omega

mutual
  /-- Size bound under `substAC0ModP`: substituting size-`≤ s₀` formulas multiplies size by `≤ s₀ + 1`. -/
  theorem substAC0ModP_size_le {p m n : Nat} (σ : Fin m → AC0ModPFormula p n) (s₀ : Nat)
      (hs₀ : ∀ v, (σ v).size ≤ s₀) :
      ∀ φ : AC0ModPFormula p m, (substAC0ModP σ φ).size ≤ φ.size * (s₀ + 1)
    | .var v => by
        dsimp only [substAC0ModP, AC0ModPCircuit.size]
        have := hs₀ v; omega
    | .const _ => by dsimp only [substAC0ModP, AC0ModPCircuit.size]; omega
    | .neg ψ => by
        dsimp only [substAC0ModP, AC0ModPCircuit.size]
        have := substAC0ModP_size_le σ s₀ hs₀ ψ
        rw [Nat.add_mul, Nat.one_mul]; omega
    | .bigOr fs => by
        dsimp only [substAC0ModP, AC0ModPCircuit.size]
        have := substAC0ModP_listSumSize_le σ s₀ hs₀ fs
        rw [Nat.add_mul, Nat.one_mul]; omega
    | .bigAnd fs => by
        dsimp only [substAC0ModP, AC0ModPCircuit.size]
        have := substAC0ModP_listSumSize_le σ s₀ hs₀ fs
        rw [Nat.add_mul, Nat.one_mul]; omega
    | .modPGate _ fs => by
        dsimp only [substAC0ModP, AC0ModPCircuit.size]
        have := substAC0ModP_listSumSize_le σ s₀ hs₀ fs
        rw [Nat.add_mul, Nat.one_mul]; omega

  /-- List-sum size bound helper for `substAC0ModP`. -/
  theorem substAC0ModP_listSumSize_le {p m n : Nat} (σ : Fin m → AC0ModPFormula p n) (s₀ : Nat)
      (hs₀ : ∀ v, (σ v).size ≤ s₀) :
      ∀ fs : List (AC0ModPFormula p m),
        AC0ModPCircuit.size.listSumSize (substAC0ModP.substList σ fs) ≤
          AC0ModPCircuit.size.listSumSize fs * (s₀ + 1)
    | [] => Nat.zero_le _
    | f :: rest => by
        dsimp only [substAC0ModP.substList, AC0ModPCircuit.size.listSumSize]
        have h1 := substAC0ModP_size_le σ s₀ hs₀ f
        have h2 := substAC0ModP_listSumSize_le σ s₀ hs₀ rest
        rw [Nat.add_mul]; omega
end

private def substModPSeqLift {p m n : Nat} (σ : Fin m → AC0ModPFormula p n)
    (L : List (AC0ModPFormula p n)) (S : AC0ModPSequent p m) : AC0ModPSequent p n :=
  ⟨S.lhs.map (substAC0ModP σ) ++ L, S.rhs.map (substAC0ModP σ)⟩

private def compileModPStepPair {p m n : Nat} (hp : 0 < p) (σ : Fin m → AC0ModPFormula p n)
    (L : List (AC0ModPFormula p n)) (k : Nat) (s : AC0ModPFregeStep p m) :
    List (AC0ModPFregeStep p n) :=
  let sub := substAC0ModP σ
  let subL := List.map sub
  match s with
  | .hyp c =>
      [.ax (sub (clauseToAC0ModP c)), .struct (2 * k) L [sub (clauseToAC0ModP c)]]
  | .ax φ =>
      [.ax (sub φ), .struct (2 * k) ([sub φ] ++ L) [sub φ]]
  | .constFalseL =>
      [.constFalseL, .struct (2 * k) ([.const false] ++ L) []]
  | .constTrueR =>
      [.constTrueR, .struct (2 * k) L [.const true]]
  | .struct idx l r =>
      [.struct (2 * idx + 1) (subL l ++ L) (subL r),
       .struct (2 * k) (subL l ++ L) (subL r)]
  | .cut i j φ l r =>
      [.cut (2 * i + 1) (2 * j + 1) (sub φ) (subL l ++ L) (subL r),
       .struct (2 * k) (subL l ++ L) (subL r)]
  | .negL i φ l r =>
      [.negL (2 * i + 1) (sub φ) (subL l ++ L) (subL r),
       .struct (2 * k) (.neg (sub φ) :: (subL l ++ L)) (subL r)]
  | .negR i φ l r =>
      [.negR (2 * i + 1) (sub φ) (subL l ++ L) (subL r),
       .struct (2 * k) (subL l ++ L) (.neg (sub φ) :: subL r)]
  | .andL i idx fs l r =>
      [.andL (2 * i + 1) idx (subL fs) (subL l ++ L) (subL r),
       .struct (2 * k) (.bigAnd (subL fs) :: (subL l ++ L)) (subL r)]
  | .andR ks fs l r =>
      [.andR (ks.map fun j => 2 * j + 1) (subL fs) (subL l ++ L) (subL r),
       .struct (2 * k) (subL l ++ L) (.bigAnd (subL fs) :: subL r)]
  | .orL ks fs l r =>
      [.orL (ks.map fun j => 2 * j + 1) (subL fs) (subL l ++ L) (subL r),
       .struct (2 * k) (.bigOr (subL fs) :: (subL l ++ L)) (subL r)]
  | .orR i idx fs l r =>
      [.orR (2 * i + 1) idx (subL fs) (subL l ++ L) (subL r),
       .struct (2 * k) (subL l ++ L) (.bigOr (subL fs) :: subL r)]
  | .modPEmptyTrue =>
      [.modPEmptyTrue, .struct (2 * k) L [.modPGate ⟨0, hp⟩ []]]
  | .modPEmptyFalse r =>
      [.modPEmptyFalse r, .struct (2 * k) ([.modPGate r []] ++ L) []]
  | .modPStepTrueIn r f fs =>
      [.modPStepTrueIn r (sub f) (subL fs),
       .struct (2 * k) ([sub f, .modPGate (prevMod hp r) (subL fs)] ++ L)
         [.modPGate r (sub f :: subL fs)]]
  | .modPStepTrueOut r f fs =>
      [.modPStepTrueOut r (sub f) (subL fs),
       .struct (2 * k) ([sub f, .modPGate r (sub f :: subL fs)] ++ L)
         [.modPGate (prevMod hp r) (subL fs)]]
  | .modPStepFalseIn r f fs =>
      [.modPStepFalseIn r (sub f) (subL fs),
       .struct (2 * k) ([.modPGate r (subL fs)] ++ L)
         [sub f, .modPGate r (sub f :: subL fs)]]
  | .modPStepFalseOut r f fs =>
      [.modPStepFalseOut r (sub f) (subL fs),
       .struct (2 * k) ([.modPGate r (sub f :: subL fs)] ++ L)
         [sub f, .modPGate r (subL fs)]]
  | .modPUnique r₁ r₂ fs =>
      [.modPUnique r₁ r₂ (subL fs),
       .struct (2 * k) ([.modPGate r₁ (subL fs), .modPGate r₂ (subL fs)] ++ L) []]
  | .modPExhaust fs =>
      [.modPExhaust (subL fs),
       .struct (2 * k) L ((List.finRange p).map fun r => .modPGate r (subL fs))]

private def compileModPStepsAux {p m n : Nat} (hp : 0 < p) (σ : Fin m → AC0ModPFormula p n)
    (L : List (AC0ModPFormula p n)) : Nat → List (AC0ModPFregeStep p m) → List (AC0ModPFregeStep p n)
  | _, [] => []
  | k, s :: rest => compileModPStepPair hp σ L k s ++ compileModPStepsAux hp σ L (k + 1) rest

private theorem compileModPStepPair_len {p m n : Nat} (hp : 0 < p) (σ : Fin m → AC0ModPFormula p n)
    (L : List (AC0ModPFormula p n)) (k : Nat) (s : AC0ModPFregeStep p m) :
    (compileModPStepPair hp σ L k s).length = 2 := by
  cases s <;> rfl

private theorem compileModPStepsAux_len {p m n : Nat} (hp : 0 < p) (σ : Fin m → AC0ModPFormula p n)
    (L : List (AC0ModPFormula p n)) (k : Nat) (steps : List (AC0ModPFregeStep p m)) :
    (compileModPStepsAux hp σ L k steps).length = 2 * steps.length := by
  induction steps generalizing k with
  | nil => rfl
  | cons s rest ih =>
      simp only [compileModPStepsAux, List.length_append, compileModPStepPair_len, ih,
        List.length_cons]
      omega

private theorem map_getD_sub {p m n : Nat} (σ : Fin m → AC0ModPFormula p n)
    (fs : List (AC0ModPFormula p m)) (idx : Nat) (hidx : idx < fs.length)
    (d₀ : AC0ModPFormula p m) (d₁ : AC0ModPFormula p n) :
    (fs.map (substAC0ModP σ)).getD idx d₁ = substAC0ModP σ (fs.getD idx d₀) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [hidx]), List.getElem?_eq_getElem hidx,
    Option.getD_some, Option.getD_some, List.getElem_map]

private theorem zip_map_pair_check {p m n : Nat} (σ : Fin m → AC0ModPFormula p n)
    (L : List (AC0ModPFormula p n))
    (prev : List (AC0ModPSequent p m)) (prev' : List (AC0ModPSequent p n))
    (hmatch : ∀ i (S : AC0ModPSequent p m), ac0ModPGet prev i = some S →
      ac0ModPGet prev' (2 * i + 1) = some (substModPSeqLift σ L S))
    (l r : List (AC0ModPFormula p m)) :
    ∀ (ks : List Nat) (fs : List (AC0ModPFormula p m)),
      ((ks.zip fs).all fun pr => decide (ac0ModPGet prev pr.1 = some ⟨l, pr.2 :: r⟩)) = true →
      (((ks.map fun j => 2 * j + 1).zip (fs.map (substAC0ModP σ))).all fun pr =>
        decide (ac0ModPGet prev' pr.1 =
          some ⟨l.map (substAC0ModP σ) ++ L, pr.2 :: r.map (substAC0ModP σ)⟩)) = true
  | [], _, _ => rfl
  | _, [], _ => by simp
  | k :: ks, f :: fs, hall => by
      simp only [List.zip_cons_cons, List.all_cons, List.map_cons, Bool.and_eq_true] at hall ⊢
      refine ⟨?_, zip_map_pair_check σ L prev prev' hmatch l r ks fs hall.2⟩
      have hk := of_decide_eq_true hall.1
      have h' := hmatch k ⟨l, f :: r⟩ hk
      exact decide_eq_true h'

private theorem zip_map_pair_check_orL {p m n : Nat} (σ : Fin m → AC0ModPFormula p n)
    (L : List (AC0ModPFormula p n))
    (prev : List (AC0ModPSequent p m)) (prev' : List (AC0ModPSequent p n))
    (hmatch : ∀ i (S : AC0ModPSequent p m), ac0ModPGet prev i = some S →
      ac0ModPGet prev' (2 * i + 1) = some (substModPSeqLift σ L S))
    (l r : List (AC0ModPFormula p m)) :
    ∀ (ks : List Nat) (fs : List (AC0ModPFormula p m)),
      ((ks.zip fs).all fun pr => decide (ac0ModPGet prev pr.1 = some ⟨pr.2 :: l, r⟩)) = true →
      (((ks.map fun j => 2 * j + 1).zip (fs.map (substAC0ModP σ))).all fun pr =>
        decide (ac0ModPGet prev' pr.1 =
          some ⟨pr.2 :: (l.map (substAC0ModP σ) ++ L), r.map (substAC0ModP σ)⟩)) = true
  | [], _, _ => rfl
  | _, [], _ => by simp
  | k :: ks, f :: fs, hall => by
      simp only [List.zip_cons_cons, List.all_cons, List.map_cons, Bool.and_eq_true] at hall ⊢
      refine ⟨?_, zip_map_pair_check_orL σ L prev prev' hmatch l r ks fs hall.2⟩
      have hk := of_decide_eq_true hall.1
      have h' := hmatch k ⟨f :: l, r⟩ hk
      exact decide_eq_true h'

private theorem compileModPStepPair_spec {p m n : Nat} (hp : 0 < p)
    (cnf₁ : CNF m) (cnf₂ : CNF n) (σ : Fin m → AC0ModPFormula p n)
    (L : List (AC0ModPFormula p n))
    (hL : ∀ c ∈ cnf₁, substAC0ModP σ (clauseToAC0ModP c) ∈ L)
    (prev : List (AC0ModPSequent p m)) (prev' : List (AC0ModPSequent p n))
    (hlen : prev'.length = 2 * prev.length)
    (hmatch : ∀ i (S : AC0ModPSequent p m), ac0ModPGet prev i = some S →
      ac0ModPGet prev' (2 * i + 1) = some (substModPSeqLift σ L S))
    (s : AC0ModPFregeStep p m) (hv : s.isValid hp cnf₁ prev = true) :
    ac0ModPStepsValid hp cnf₂ prev' (compileModPStepPair hp σ L prev.length s) = true ∧
    (∀ i (S : AC0ModPSequent p m), ac0ModPGet (prev ++ [s.sequent hp]) i = some S →
      ac0ModPGet (ac0ModPRun hp prev' (compileModPStepPair hp σ L prev.length s)) (2 * i + 1) =
        some (substModPSeqLift σ L S)) := by
  have hget_last : ∀ (T : AC0ModPSequent p n),
      ac0ModPGet (prev' ++ [T]) (2 * prev.length) = some T := fun T => by
    dsimp only [ac0ModPGet]
    rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have hget_ext : ∀ (A B : AC0ModPSequent p n),
      B = substModPSeqLift σ L (s.sequent hp) →
      ∀ i (S : AC0ModPSequent p m), ac0ModPGet (prev ++ [s.sequent hp]) i = some S →
        ac0ModPGet ((prev' ++ [A]) ++ [B]) (2 * i + 1) = some (substModPSeqLift σ L S) := by
    intro A B hBeq i S hi
    dsimp only [ac0ModPGet] at hi ⊢
    by_cases hlt : i < prev.length
    · rw [List.getElem?_append_left hlt] at hi
      have hm := hmatch i S hi
      dsimp only [ac0ModPGet] at hm
      rw [List.getElem?_append_left (by simp [hlen]; omega),
        List.getElem?_append_left (by rw [hlen]; omega)]
      exact hm
    · by_cases heq : i = prev.length
      · subst heq
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        rw [List.getElem?_append_right (by simp [hlen]), List.length_append,
          List.length_singleton, hlen, Nat.sub_self]
        simp [hBeq]
      · rw [List.getElem?_append_right (by omega)] at hi
        have hge : 1 ≤ i - prev.length := by omega
        rw [List.getElem?_eq_none (by simp; omega)] at hi
        cases hi
  cases s with
  | hyp c =>
      have hc : c ∈ cnf₁ := of_decide_eq_true hv
      have hmemL : substAC0ModP σ (clauseToAC0ModP c) ∈ L := hL c hc
      refine ⟨?_, ?_⟩
      · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
          AC0ModPFregeStep.sequent, Bool.true_and, Bool.and_true]
        rw [hget_last]
        simp [hmemL]
      · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
          hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent])
  | ax φ =>
      refine ⟨?_, ?_⟩
      · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
          AC0ModPFregeStep.sequent, Bool.true_and, Bool.and_true]
        rw [hget_last]; simp
      · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
          hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent])
  | constFalseL =>
      refine ⟨?_, ?_⟩
      · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
          AC0ModPFregeStep.sequent, Bool.true_and, Bool.and_true]
        rw [hget_last]; simp
      · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
          hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP])
  | constTrueR =>
      refine ⟨?_, ?_⟩
      · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
          AC0ModPFregeStep.sequent, Bool.true_and, Bool.and_true]
        rw [hget_last]; simp
      · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
          hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP])
  | struct idx l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hv
      cases hget : ac0ModPGet prev idx with
      | none => rw [hget] at hv; cases hv
      | some S =>
          rw [hget, Bool.and_eq_true] at hv
          have hl := of_decide_eq_true hv.1
          have hr := of_decide_eq_true hv.2
          have hget' := hmatch idx S hget
          refine ⟨?_, ?_⟩
          · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
              AC0ModPFregeStep.sequent, Bool.and_true]
            rw [hget', hget_last]
            simp only [substModPSeqLift, Bool.and_eq_true]
            refine ⟨⟨decide_eq_true fun φ hφ => ?_, decide_eq_true fun ψ hψ => ?_⟩,
              decide_eq_true fun _ h => h, decide_eq_true fun _ h => h⟩
            · rcases List.mem_append.mp hφ with h1 | h2
              · obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp h1
                exact List.mem_append_left _ (List.mem_map.mpr ⟨χ, hl χ hχ, rfl⟩)
              · exact List.mem_append_right _ h2
            · obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ
              exact List.mem_map.mpr ⟨χ, hr χ hχ, rfl⟩
          · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
              hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent])
  | cut i j φ l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hv
      cases hi : ac0ModPGet prev i with
      | none => rw [hi] at hv; cases hv
      | some S1 =>
          cases hj : ac0ModPGet prev j with
          | none => rw [hi, hj] at hv; cases hv
          | some S2 =>
              rw [hi, hj] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
              have hi' := hmatch i S1 hi
              have hj' := hmatch j S2 hj
              refine ⟨?_, ?_⟩
              · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
                  AC0ModPFregeStep.sequent, Bool.and_true]
                rw [hi', hj', hget_last]
                simp [substModPSeqLift, hv.1.1.1, hv.1.1.2, hv.1.2, hv.2]
              · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
                  hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent])
  | negL i φ l r =>
      have hi : ac0ModPGet prev i = some ⟨l, φ :: r⟩ := of_decide_eq_true hv
      have hi' := hmatch i ⟨l, φ :: r⟩ hi
      refine ⟨?_, ?_⟩
      · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
          AC0ModPFregeStep.sequent, Bool.and_true]
        rw [hi', hget_last]; simp [substModPSeqLift]
      · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
          hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP])
  | negR i φ l r =>
      have hi : ac0ModPGet prev i = some ⟨φ :: l, r⟩ := of_decide_eq_true hv
      have hi' := hmatch i ⟨φ :: l, r⟩ hi
      refine ⟨?_, ?_⟩
      · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
          AC0ModPFregeStep.sequent, Bool.and_true]
        rw [hi', hget_last]; simp [substModPSeqLift]
      · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
          hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP])
  | andL i idx fs l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have hidx : idx < fs.length := of_decide_eq_true hv.1
      have hi : ac0ModPGet prev i = some ⟨fs.getD idx (.const true) :: l, r⟩ := of_decide_eq_true hv.2
      have hi' := hmatch i _ hi
      refine ⟨?_, ?_⟩
      · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
          AC0ModPFregeStep.sequent, Bool.and_true]
        rw [hi', hget_last, map_getD_sub σ fs idx hidx (.const true) (.const true)]
        simp [substModPSeqLift, hidx]
      · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
          hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP,
            substAC0ModP_substList_eq_map])
  | andR ks fs l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have hlen_ks : ks.length = fs.length := of_decide_eq_true hv.1
      have hzip := zip_map_pair_check σ L prev prev' hmatch l r ks fs hv.2
      refine ⟨?_, ?_⟩
      · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
          AC0ModPFregeStep.sequent, Bool.and_true]
        rw [hget_last]
        simp [hlen_ks, hzip]
      · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
          hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP,
            substAC0ModP_substList_eq_map])
  | orL ks fs l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have hlen_ks : ks.length = fs.length := of_decide_eq_true hv.1
      have hzip := zip_map_pair_check_orL σ L prev prev' hmatch l r ks fs hv.2
      refine ⟨?_, ?_⟩
      · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
          AC0ModPFregeStep.sequent, Bool.and_true]
        rw [hget_last]
        simp [hlen_ks, hzip]
      · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
          hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP,
            substAC0ModP_substList_eq_map])
  | orR i idx fs l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have hidx : idx < fs.length := of_decide_eq_true hv.1
      have hi : ac0ModPGet prev i = some ⟨l, fs.getD idx (.const false) :: r⟩ := of_decide_eq_true hv.2
      have hi' := hmatch i _ hi
      refine ⟨?_, ?_⟩
      · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
          AC0ModPFregeStep.sequent, Bool.and_true]
        rw [hi', hget_last, map_getD_sub σ fs idx hidx (.const false) (.const false)]
        simp [substModPSeqLift, hidx]
      · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
          hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP,
            substAC0ModP_substList_eq_map])
  | modPEmptyTrue =>
      refine ⟨?_, ?_⟩
      · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
          AC0ModPFregeStep.sequent, Bool.true_and, Bool.and_true]
        rw [hget_last]; simp
      · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
          hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP,
            substAC0ModP.substList])
  | modPEmptyFalse r =>
      have hr : r.val ≠ 0 := of_decide_eq_true hv
      refine ⟨?_, ?_⟩
      · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
          AC0ModPFregeStep.sequent, Bool.and_true]
        rw [hget_last]; simp [hr]
      · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
          hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP,
            substAC0ModP.substList])
  | modPStepTrueIn r f fs =>
      refine ⟨?_, ?_⟩
      · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
          AC0ModPFregeStep.sequent, Bool.true_and, Bool.and_true]
        rw [hget_last]; simp
      · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
          hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP,
            substAC0ModP_substList_eq_map])
  | modPStepTrueOut r f fs =>
      refine ⟨?_, ?_⟩
      · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
          AC0ModPFregeStep.sequent, Bool.true_and, Bool.and_true]
        rw [hget_last]; simp
      · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
          hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP,
            substAC0ModP_substList_eq_map])
  | modPStepFalseIn r f fs =>
      refine ⟨?_, ?_⟩
      · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
          AC0ModPFregeStep.sequent, Bool.true_and, Bool.and_true]
        rw [hget_last]; simp
      · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
          hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP,
            substAC0ModP_substList_eq_map])
  | modPStepFalseOut r f fs =>
      refine ⟨?_, ?_⟩
      · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
          AC0ModPFregeStep.sequent, Bool.true_and, Bool.and_true]
        rw [hget_last]; simp
      · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
          hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP,
            substAC0ModP_substList_eq_map])
  | modPUnique r₁ r₂ fs =>
      have hne : r₁ ≠ r₂ := of_decide_eq_true hv
      refine ⟨?_, ?_⟩
      · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
          AC0ModPFregeStep.sequent, Bool.and_true]
        rw [hget_last]; simp [hne]
      · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
          hget_ext _ _ (by simp [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP,
            substAC0ModP_substList_eq_map])
  | modPExhaust fs =>
      refine ⟨?_, ?_⟩
      · simp only [compileModPStepPair, ac0ModPStepsValid, AC0ModPFregeStep.isValid,
          AC0ModPFregeStep.sequent, Bool.true_and, Bool.and_true]
        rw [hget_last]; simp
      · simpa [compileModPStepPair, ac0ModPRun, AC0ModPFregeStep.sequent] using
          hget_ext _ _ (by
            simp only [substModPSeqLift, AC0ModPFregeStep.sequent, List.map_nil, List.nil_append,
              List.map_map]
            congr 1
            refine List.map_congr_left fun r _ => ?_
            simp [Function.comp_def, substAC0ModP, substAC0ModP_substList_eq_map])

private theorem ac0ModPStepsValid_append_loc {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (prev : List (AC0ModPSequent p n)) (s₁ s₂ : List (AC0ModPFregeStep p n)) :
    ac0ModPStepsValid hp cnf prev (s₁ ++ s₂) =
      (ac0ModPStepsValid hp cnf prev s₁ &&
        ac0ModPStepsValid hp cnf (ac0ModPRun hp prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [ac0ModPStepsValid, ac0ModPRun]
  | cons s rest ih =>
      simp only [List.cons_append, ac0ModPStepsValid, ac0ModPRun, ih, Bool.and_assoc]

private theorem compileModPStepsAux_valid_and_match {p m n : Nat} (hp : 0 < p)
    (cnf₁ : CNF m) (cnf₂ : CNF n) (σ : Fin m → AC0ModPFormula p n)
    (L : List (AC0ModPFormula p n))
    (hL : ∀ c ∈ cnf₁, substAC0ModP σ (clauseToAC0ModP c) ∈ L) :
    ∀ (steps : List (AC0ModPFregeStep p m))
      (prev : List (AC0ModPSequent p m)) (prev' : List (AC0ModPSequent p n)),
      prev'.length = 2 * prev.length →
      (∀ i (S : AC0ModPSequent p m), ac0ModPGet prev i = some S →
        ac0ModPGet prev' (2 * i + 1) = some (substModPSeqLift σ L S)) →
      ac0ModPStepsValid hp cnf₁ prev steps = true →
      ac0ModPStepsValid hp cnf₂ prev' (compileModPStepsAux hp σ L prev.length steps) = true ∧
      (∀ i (S : AC0ModPSequent p m), ac0ModPGet (ac0ModPRun hp prev steps) i = some S →
        ac0ModPGet (ac0ModPRun hp prev' (compileModPStepsAux hp σ L prev.length steps)) (2 * i + 1) =
          some (substModPSeqLift σ L S))
  | [], prev, prev', _, hmatch, _ => ⟨rfl, hmatch⟩
  | s :: rest, prev, prev', hlen, hmatch, hv => by
      simp only [ac0ModPStepsValid, Bool.and_eq_true] at hv
      have hpair := compileModPStepPair_spec hp cnf₁ cnf₂ σ L hL prev prev' hlen hmatch s hv.1
      let prev1 := prev ++ [s.sequent hp]
      let prev1' := ac0ModPRun hp prev' (compileModPStepPair hp σ L prev.length s)
      have hlen1 : prev1'.length = 2 * prev1.length := by
        dsimp only [prev1, prev1']
        rw [ac0ModPRun_length, compileModPStepPair_len, hlen, List.length_append,
          List.length_singleton]
        omega
      have ih := compileModPStepsAux_valid_and_match hp cnf₁ cnf₂ σ L hL rest prev1 prev1'
        hlen1 hpair.2 hv.2
      dsimp only [compileModPStepsAux]
      have hlen_p1 : prev1.length = prev.length + 1 := by simp [prev1]
      rw [← hlen_p1, ac0ModPStepsValid_append_loc, ac0ModPRun_append, Bool.and_eq_true]
      exact ⟨⟨hpair.1, ih.1⟩, ih.2⟩

private theorem listMaxDepth_map_subst_le {p m n : Nat} (σ : Fin m → AC0ModPFormula p n) (d₀ : Nat)
    (hd₀ : ∀ v, (σ v).depth ≤ d₀) :
    ∀ fs : List (AC0ModPFormula p m),
      AC0ModPCircuit.depth.listMaxDepth (fs.map (substAC0ModP σ)) ≤
        AC0ModPCircuit.depth.listMaxDepth fs + d₀
  | [] => Nat.zero_le _
  | f :: rest => by
      simp only [List.map_cons, AC0ModPCircuit.depth.listMaxDepth]
      have h1 := substAC0ModP_depth_le σ d₀ hd₀ f
      have h2 := listMaxDepth_map_subst_le σ d₀ hd₀ rest
      omega

private theorem listSumSize_map_subst_le {p m n : Nat} (σ : Fin m → AC0ModPFormula p n) (s₀ : Nat)
    (hs₀ : ∀ v, (σ v).size ≤ s₀) :
    ∀ fs : List (AC0ModPFormula p m),
      AC0ModPCircuit.size.listSumSize (fs.map (substAC0ModP σ)) ≤
        AC0ModPCircuit.size.listSumSize fs * (s₀ + 1)
  | [] => Nat.zero_le _
  | f :: rest => by
      simp only [List.map_cons, AC0ModPCircuit.size.listSumSize]
      have h1 := substAC0ModP_size_le σ s₀ hs₀ f
      have h2 := listSumSize_map_subst_le σ s₀ hs₀ rest
      rw [Nat.add_mul]; omega

private theorem compileModPStepPair_depth_size {p m n : Nat} (hp : 0 < p)
    (σ : Fin m → AC0ModPFormula p n) (L : List (AC0ModPFormula p n))
    (d₀ s₀ dL szL : Nat) (hd₀ : ∀ v, (σ v).depth ≤ d₀) (hs₀ : ∀ v, (σ v).size ≤ s₀)
    (hdL : AC0ModPCircuit.depth.listMaxDepth L ≤ dL)
    (hszL : AC0ModPCircuit.size.listSumSize L ≤ szL)
    (k : Nat) (s : AC0ModPFregeStep p m) (hsd : (s.sequent hp).depth ≤ 1) :
    (∀ st ∈ compileModPStepPair hp σ L k s, (st.sequent hp).depth ≤ max (d₀ + 1) dL) ∧
    (∀ st ∈ compileModPStepPair hp σ L k s,
      (st.sequent hp).size ≤ 2 * (s.sequent hp).size * (s₀ + 1) + szL + 2) := by
  have hsub_seq_d : ∀ S : AC0ModPSequent p m, S.depth ≤ 1 →
      (substModPSeqLift σ L S).depth ≤ max (d₀ + 1) dL := fun S hSd => by
    dsimp only [substModPSeqLift, AC0ModPSequent.depth] at hSd ⊢
    rw [listMaxDepth_append]
    have h1 := listMaxDepth_map_subst_le σ d₀ hd₀ S.lhs
    have h2 := listMaxDepth_map_subst_le σ d₀ hd₀ S.rhs
    omega
  have hsub_seq_s : ∀ S : AC0ModPSequent p m,
      (substModPSeqLift σ L S).size ≤ S.size * (s₀ + 1) + szL + 1 := fun S => by
    dsimp only [substModPSeqLift, AC0ModPSequent.size]
    rw [listSumSize_append]
    have h1 := listSumSize_map_subst_le σ s₀ hs₀ S.lhs
    have h2 := listSumSize_map_subst_le σ s₀ hs₀ S.rhs
    have hadd : (AC0ModPCircuit.size.listSumSize S.lhs + AC0ModPCircuit.size.listSumSize S.rhs + 1) *
        (s₀ + 1) =
        AC0ModPCircuit.size.listSumSize S.lhs * (s₀ + 1) +
        AC0ModPCircuit.size.listSumSize S.rhs * (s₀ + 1) + (s₀ + 1) := by ring
    omega
  have hpair_ok : ∀ (A B : AC0ModPFregeStep p n),
      (A.sequent hp).depth ≤ max (d₀ + 1) dL → (B.sequent hp).depth ≤ max (d₀ + 1) dL →
      (A.sequent hp).size ≤ 2 * (s.sequent hp).size * (s₀ + 1) + szL + 2 →
      (B.sequent hp).size ≤ 2 * (s.sequent hp).size * (s₀ + 1) + szL + 2 →
      (∀ st ∈ [A, B], (st.sequent hp).depth ≤ max (d₀ + 1) dL) ∧
      (∀ st ∈ [A, B], (st.sequent hp).size ≤ 2 * (s.sequent hp).size * (s₀ + 1) + szL + 2) := by
    intro A B hdA hdB hsA hsB
    refine ⟨fun st hst => ?_, fun st hst => ?_⟩
    · rcases List.mem_cons.mp hst with rfl | h2
      · exact hdA
      · rcases List.mem_singleton.mp h2 with rfl; exact hdB
    · rcases List.mem_cons.mp hst with rfl | h2
      · exact hsA
      · rcases List.mem_singleton.mp h2 with rfl; exact hsB
  have hLiftD := hsub_seq_d (s.sequent hp) hsd
  have hLiftS := hsub_seq_s (s.sequent hp)
  have hLiftS2 : (substModPSeqLift σ L (s.sequent hp)).size ≤
      2 * (s.sequent hp).size * (s₀ + 1) + szL + 2 := by
    have hmul : (s.sequent hp).size * (s₀ + 1) ≤ 2 * (s.sequent hp).size * (s₀ + 1) :=
      Nat.mul_le_mul_right (s₀ + 1) (by omega)
    omega
  cases s with
  | hyp c =>
      have hcd : (substAC0ModP σ (clauseToAC0ModP c)).depth ≤ d₀ + 1 := by
        have h1 := substAC0ModP_depth_le σ d₀ hd₀ (clauseToAC0ModP c)
        have h2 := clauseToAC0ModP_depth_le (p := p) c; omega
      have hcs : (substAC0ModP σ (clauseToAC0ModP c)).size ≤ (clauseToAC0ModP c).size * (s₀ + 1) :=
        substAC0ModP_size_le σ s₀ hs₀ (clauseToAC0ModP c)
      have hsz : 2 * (AC0ModPFregeStep.sequent hp (AC0ModPFregeStep.hyp c)).size * (s₀ + 1) =
          2 * ((clauseToAC0ModP (p := p) c).size * (s₀ + 1)) + 2 * (s₀ + 1) := by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]; ring
      dsimp only [compileModPStepPair]
      refine hpair_ok _ _ ?_ ?_ ?_ ?_
      · dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          AC0ModPCircuit.depth.listMaxDepth]; omega
      · dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          AC0ModPCircuit.depth.listMaxDepth]; omega
      · dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize] at hsz ⊢; omega
      · dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize] at hsz ⊢; omega
  | ax φ =>
      have hφd : (substAC0ModP σ φ).depth ≤ d₀ + 1 := by
        have h1 := substAC0ModP_depth_le σ d₀ hd₀ φ
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          AC0ModPCircuit.depth.listMaxDepth] at hsd; omega
      have hφs : (substAC0ModP σ φ).size ≤ φ.size * (s₀ + 1) := substAC0ModP_size_le σ s₀ hs₀ φ
      have hsz : 2 * (AC0ModPFregeStep.sequent hp (AC0ModPFregeStep.ax φ)).size * (s₀ + 1) =
          4 * (φ.size * (s₀ + 1)) + 2 * (s₀ + 1) := by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]; ring
      dsimp only [compileModPStepPair]
      refine hpair_ok _ _ ?_ ?_ ?_ ?_
      · dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          AC0ModPCircuit.depth.listMaxDepth]; omega
      · simpa [substModPSeqLift, AC0ModPFregeStep.sequent] using hLiftD
      · dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize] at hsz ⊢; omega
      · simpa [substModPSeqLift, AC0ModPFregeStep.sequent] using hLiftS2
  | constFalseL =>
      dsimp only [compileModPStepPair]
      refine hpair_ok _ _ (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth])
        (by simpa [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP] using hLiftD)
        (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size])
        (by simpa [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP] using hLiftS2)
  | constTrueR =>
      dsimp only [compileModPStepPair]
      refine hpair_ok _ _ (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth])
        (by simpa [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP] using hLiftD)
        (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size])
        (by simpa [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP] using hLiftS2)
  | struct _ l r | cut _ _ _ l r | negL _ _ l r | negR _ _ l r | andL _ _ _ l r
  | andR _ _ l r | orL _ _ l r | orR _ _ _ l r =>
      dsimp only [compileModPStepPair]
      refine hpair_ok _ _ ?_ ?_ ?_ ?_
      · simpa [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP,
          substAC0ModP_substList_eq_map] using hLiftD
      · simpa [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP,
          substAC0ModP_substList_eq_map] using hLiftD
      · simpa [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP,
          substAC0ModP_substList_eq_map] using hLiftS2
      · simpa [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP,
          substAC0ModP_substList_eq_map] using hLiftS2
  | modPEmptyTrue | modPEmptyFalse _ | modPStepTrueIn _ _ _ | modPStepTrueOut _ _ _
  | modPStepFalseIn _ _ _ | modPStepFalseOut _ _ _ | modPUnique _ _ _ | modPExhaust _ =>
      dsimp only [compileModPStepPair]
      refine hpair_ok _ _ ?_ ?_ ?_ ?_
      · have hB : (substModPSeqLift σ L (AC0ModPFregeStep.sequent hp _)).depth ≤ max (d₀ + 1) dL := hLiftD
        dsimp only [substModPSeqLift, AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          Function.comp_def] at hB ⊢
        simp only [substAC0ModP, substAC0ModP_substList_eq_map, listMaxDepth_append, List.map_cons,
          List.map_nil, List.map_map, Function.comp_def] at hB ⊢
        omega
      · simpa [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP,
          substAC0ModP_substList_eq_map, Function.comp_def] using hLiftD
      · have hB : (substModPSeqLift σ L (AC0ModPFregeStep.sequent hp _)).size ≤
            2 * (AC0ModPFregeStep.sequent hp _).size * (s₀ + 1) + szL + 2 := hLiftS2
        dsimp only [substModPSeqLift, AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          Function.comp_def] at hB ⊢
        simp only [substAC0ModP, substAC0ModP_substList_eq_map, listSumSize_append, List.map_cons,
          List.map_nil, List.map_map, Function.comp_def] at hB ⊢
        omega
      · simpa [substModPSeqLift, AC0ModPFregeStep.sequent, substAC0ModP,
          substAC0ModP_substList_eq_map, Function.comp_def] using hLiftS2

private theorem ac0ModPRun_eq_append_map {p n : Nat} (hp : 0 < p)
    (prev : List (AC0ModPSequent p n)) (steps : List (AC0ModPFregeStep p n)) :
    ac0ModPRun hp prev steps = prev ++ steps.map (AC0ModPFregeStep.sequent hp) := by
  induction steps generalizing prev with
  | nil => simp [ac0ModPRun]
  | cons s rest ih =>
      rw [ac0ModPRun, ih, List.append_assoc]; rfl

private theorem foldl_max_depth_le_of_all {p n : Nat} (hp : 0 < p) (D : Nat)
    (steps : List (AC0ModPFregeStep p n))
    (hall : ∀ s ∈ steps, (s.sequent hp).depth ≤ D) :
    (ac0ModPRun hp [] steps).foldl (fun acc S => max acc S.depth) 0 ≤ D := by
  rw [ac0ModPRun_eq_append_map, List.nil_append]
  have aux : ∀ (l : List (AC0ModPSequent p n)) (init : Nat),
      init ≤ D → (∀ S ∈ l, S.depth ≤ D) → l.foldl (fun acc S => max acc S.depth) init ≤ D := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons S rest ih =>
        intro init hi hmem
        exact ih (max init S.depth) (Nat.max_le.mpr ⟨hi, hmem S List.mem_cons_self⟩)
          fun T hT => hmem T (List.mem_cons_of_mem _ hT)
  refine aux _ 0 (Nat.zero_le D) fun S hS => ?_
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hS
  exact hall st hst

private theorem foldl_max_mem_le_modP {p n : Nat} :
    ∀ (l : List (AC0ModPSequent p n)) (init D : Nat),
      l.foldl (fun acc S => max acc S.depth) init ≤ D →
      ∀ S ∈ l, S.depth ≤ D
  | [], _, _, _, _, h => by cases h
  | S :: rest, init, D, hfold, T, hT => by
      dsimp only [List.foldl_cons] at hfold
      have hge : ∀ (xs : List (AC0ModPSequent p n)) (a : Nat),
          a ≤ xs.foldl (fun acc X => max acc X.depth) a := by
        intro xs
        induction xs with
        | nil => intro a; exact Nat.le_refl a
        | cons X xs ih =>
            intro a; dsimp only [List.foldl_cons]
            exact le_trans (Nat.le_max_left _ _) (ih (max a X.depth))
      have hmax : max init S.depth ≤ D := le_trans (hge rest _) hfold
      rcases List.mem_cons.mp hT with rfl | hrest
      · exact le_trans (Nat.le_max_right _ _) hmax
      · exact foldl_max_mem_le_modP rest (max init S.depth) D hfold T hrest

private theorem foldl_sum_size_le_of_mul {p n : Nat} (hp : 0 < p)
    (steps : List (AC0ModPFregeStep p n)) (B : Nat)
    (hall : ∀ s ∈ steps, (s.sequent hp).size ≤ B) :
    (ac0ModPRun hp [] steps).foldl (fun acc S => acc + S.size) 0 ≤ steps.length * B := by
  rw [ac0ModPRun_eq_append_map, List.nil_append]
  have aux : ∀ (l : List (AC0ModPFregeStep p n)) (init : Nat),
      (∀ s ∈ l, (s.sequent hp).size ≤ B) →
      (l.map (AC0ModPFregeStep.sequent hp)).foldl (fun acc S => acc + S.size) init ≤
        init + l.length * B := by
    intro l
    induction l with
    | nil => intro init _; simp
    | cons s rest ih =>
        intro init hmem
        simp only [List.map_cons, List.foldl_cons, List.length_cons]
        have hs := hmem s List.mem_cons_self
        have hrest := ih (init + (s.sequent hp).size) fun t ht => hmem t (List.mem_cons_of_mem _ ht)
        rw [Nat.succ_mul]; omega
  simpa using aux steps 0 hall

private theorem foldl_sum_mem_le_modP {p n : Nat} :
    ∀ (l : List (AC0ModPSequent p n)) (init : Nat),
      ∀ S ∈ l, S.size ≤ l.foldl (fun acc X => acc + X.size) init
  | [], _, _, h => by cases h
  | S :: rest, init, T, hT => by
      dsimp only [List.foldl_cons]
      have hge : ∀ (xs : List (AC0ModPSequent p n)) (a : Nat),
          a ≤ xs.foldl (fun acc X => acc + X.size) a := by
        intro xs
        induction xs with
        | nil => intro a; exact Nat.le_refl a
        | cons X xs ih =>
            intro a; dsimp only [List.foldl_cons]
            exact le_trans (Nat.le_add_right _ _) (ih (a + X.size))
      rcases List.mem_cons.mp hT with rfl | hrest
      · exact le_trans (Nat.le_add_left _ _) (hge rest _)
      · exact foldl_sum_mem_le_modP rest (init + S.size) T hrest

private theorem foldl_sum_len_le_modP {p n : Nat} :
    ∀ (l : List (AC0ModPSequent p n)) (init : Nat),
      init + l.length ≤ l.foldl (fun acc X => acc + X.size) init
  | [], init => by simp
  | S :: rest, init => by
      simp only [List.foldl_cons, List.length_cons]
      have h1 : 1 ≤ S.size := by dsimp only [AC0ModPSequent.size]; omega
      have h2 := foldl_sum_len_le_modP rest (init + S.size)
      omega

/-- **Substitution and Antecedent-Lifting Compiler for `AC⁰[p]`-Frege:**
lifts any depth-`1` `AC⁰[p]`-Frege refutation `π₀` of `cnf₁` along a substitution `σ` into a
derivation of `⟨cnf₁.map (substAC0ModP σ ∘ clauseToAC0ModP), []⟩` over any target CNF `cnf₂` at
depth `≤ max (d₀ + 1) dL` and polynomial size `≤ 2 * π₀.symbolSize * (2 * π₀.symbolSize * (s₀ + 1) + szL + 2) + 1`. -/
def liftModPRefutationToAxiom {p m n : Nat} (hp : 0 < p) {cnf₁ : CNF m} (cnf₂ : CNF n)
    (π₀ : AC0ModPFregeRefutation p hp cnf₁ 1)
    (σ : Fin m → AC0ModPFormula p n) (d₀ s₀ dL szL : Nat)
    (hd₀ : ∀ v, (σ v).depth ≤ d₀) (hs₀ : ∀ v, (σ v).size ≤ s₀)
    (hdL : AC0ModPCircuit.depth.listMaxDepth (cnf₁.map fun c => substAC0ModP σ (clauseToAC0ModP c)) ≤ dL)
    (hszL : AC0ModPCircuit.size.listSumSize (cnf₁.map fun c => substAC0ModP σ (clauseToAC0ModP c)) ≤ szL) :
    { D : AC0ModPFregeDerivation p hp cnf₂ (max (d₀ + 1) dL)
        ⟨cnf₁.map (fun c => substAC0ModP σ (clauseToAC0ModP c)), []⟩ //
      D.symbolSize ≤ 2 * π₀.symbolSize * (2 * π₀.symbolSize * (s₀ + 1) + szL + 2) + 1 } := by
  let L := cnf₁.map fun c => substAC0ModP σ (clauseToAC0ModP c)
  let steps' := compileModPStepsAux hp σ L 0 π₀.steps
  have hL : ∀ c ∈ cnf₁, substAC0ModP σ (clauseToAC0ModP c) ∈ L := fun c hc =>
    List.mem_map.mpr ⟨c, hc, rfl⟩
  have hvm := compileModPStepsAux_valid_and_match hp cnf₁ cnf₂ σ L hL π₀.steps [] [] rfl
    (fun _ _ h => by cases h) π₀.valid
  have hpos : 0 < π₀.steps.length := List.length_pos_of_ne_nil π₀.nonempty
  have hlen' : steps'.length = 2 * π₀.steps.length := compileModPStepsAux_len hp σ L 0 π₀.steps
  have hne' : steps' ≠ [] := List.ne_nil_of_length_pos (by rw [hlen']; omega)
  have hlast0 : ac0ModPGet (ac0ModPRun hp [] π₀.steps) (π₀.steps.length - 1) = some ⟨[], []⟩ := by
    have hlt : π₀.steps.length - 1 < (ac0ModPRun hp [] π₀.steps).length := by
      rw [ac0ModPRun_length, List.length_nil, Nat.zero_add]; omega
    have h := π₀.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h
    dsimp only [ac0ModPGet]
    rw [List.getElem?_eq_getElem hlt, h]
  have hlast' : (ac0ModPRun hp [] steps').getD (steps'.length - 1) ⟨[], []⟩ = ⟨L, []⟩ := by
    have hm := hvm.2 (π₀.steps.length - 1) ⟨[], []⟩ hlast0
    have hidx : 2 * (π₀.steps.length - 1) + 1 = steps'.length - 1 := by rw [hlen']; omega
    rw [hidx] at hm
    dsimp only [ac0ModPGet, substModPSeqLift] at hm
    dsimp only [List.length_nil] at hm
    let run' := ac0ModPRun hp [] steps'
    have hm' : run'[steps'.length - 1]? = some ⟨L, []⟩ := hm
    change run'.getD (steps'.length - 1) ⟨[], []⟩ = ⟨L, []⟩
    rw [List.getD_eq_getElem?_getD, hm']; rfl
  have hall_steps : ∀ st ∈ steps',
      (st.sequent hp).depth ≤ max (d₀ + 1) dL ∧
      (st.sequent hp).size ≤ 2 * π₀.symbolSize * (s₀ + 1) + szL + 2 := by
    have hstep_d : ∀ s ∈ π₀.steps, (s.sequent hp).depth ≤ 1 ∧ (s.sequent hp).size ≤ π₀.symbolSize := by
      intro s hs
      have hmem : s.sequent hp ∈ ac0ModPRun hp [] π₀.steps := by
        rw [ac0ModPRun_eq_append_map, List.nil_append]
        exact List.mem_map.mpr ⟨s, hs, rfl⟩
      refine ⟨foldl_max_mem_le_modP _ 0 1 π₀.depth_le _ hmem, ?_⟩
      have h1 := foldl_sum_mem_le_modP (ac0ModPRun hp [] π₀.steps) 0 _ hmem
      dsimp only [AC0ModPFregeDerivation.symbolSize]; omega
    have aux : ∀ (k : Nat) (ss : List (AC0ModPFregeStep p m)),
        (∀ s ∈ ss, (s.sequent hp).depth ≤ 1 ∧ (s.sequent hp).size ≤ π₀.symbolSize) →
        ∀ st ∈ compileModPStepsAux hp σ L k ss,
          (st.sequent hp).depth ≤ max (d₀ + 1) dL ∧
          (st.sequent hp).size ≤ 2 * π₀.symbolSize * (s₀ + 1) + szL + 2 := by
      intro k ss
      induction ss generalizing k with
      | nil => intro _ _ h; cases h
      | cons s rest ih =>
          intro hss st hst
          rcases List.mem_append.mp hst with h1 | h2
          · have hs := hss s List.mem_cons_self
            have hds := compileModPStepPair_depth_size hp σ L d₀ s₀ dL szL hd₀ hs₀ hdL hszL k s hs.1
            refine ⟨hds.1 st h1, le_trans (hds.2 st h1) ?_⟩
            have hmul := Nat.mul_le_mul_right (s₀ + 1) (Nat.mul_le_mul_left 2 hs.2)
            omega
          · exact ih (k + 1) (fun t ht => hss t (List.mem_cons_of_mem _ ht)) st h2
    exact aux 0 π₀.steps hstep_d
  let D : AC0ModPFregeDerivation p hp cnf₂ (max (d₀ + 1) dL) ⟨L, []⟩ :=
    { steps := steps'
      valid := hvm.1
      nonempty := hne'
      last_eq := hlast'
      depth_le := foldl_max_depth_le_of_all hp _ steps' (fun st hst => (hall_steps st hst).1) }
  refine ⟨D, ?_⟩
  have hsum := foldl_sum_size_le_of_mul hp steps' (2 * π₀.symbolSize * (s₀ + 1) + szL + 2)
    (fun st hst => (hall_steps st hst).2)
  have hlen_le : π₀.steps.length ≤ π₀.symbolSize := by
    have h1 := foldl_sum_len_le_modP (ac0ModPRun hp [] π₀.steps) 0
    rw [ac0ModPRun_length, List.length_nil, Nat.zero_add, Nat.zero_add] at h1
    dsimp only [AC0ModPFregeDerivation.symbolSize]; omega
  rw [hlen'] at hsum
  have hmul := Nat.mul_le_mul_right (2 * π₀.symbolSize * (s₀ + 1) + szL + 2)
    (Nat.mul_le_mul_left 2 hlen_le)
  change (ac0ModPRun hp [] steps').foldl (fun acc S => acc + S.size) 0 + 1 ≤ _
  omega

/-! ### Intrinsic Parameter Bounds for `countAxiomSequent` and Full `AC⁰[p]`-Frege Simulation -/

private theorem uniformCountSpec_edge_mem_inc {p : Nat} (hp : 2 ≤ p) (S : UniformCountSpec p)
    (e : Fin S.numE) : ∃ v : Fin S.numV, e ∈ S.inc v := by
  have hmem : e ∈ (List.finRange S.numE).flatMap (List.replicate p) := by
    rw [List.mem_flatMap]
    refine ⟨e, List.mem_finRange e, List.mem_replicate.mpr ⟨by omega, rfl⟩⟩
  have hmem2 : e ∈ (List.finRange S.numV).flatMap S.inc := S.uniform.mem_iff.mpr hmem
  obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hmem2
  exact ⟨v, hv⟩

private theorem sumSize_ac02_ge_len {n : Nat} :
    ∀ fs : List (AC02Formula n), fs.length ≤ AC02Formula.size.sumSize fs
  | [] => Nat.le_refl 0
  | f :: rest => by
      simp only [List.length_cons, AC02Formula.size.sumSize]
      have h1 : 1 ≤ f.size := by
        cases f <;> simp [AC02Formula.size]
      have h2 := sumSize_ac02_ge_len rest
      omega

private theorem sumSize_ac02_mem_le {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (f : AC02Formula n), f ∈ fs → f.size ≤ AC02Formula.size.sumSize fs
  | [], _, h => by cases h
  | g :: rest, f, hf => by
      dsimp only [AC02Formula.size.sumSize]
      rcases List.mem_cons.mp hf with rfl | hr
      · omega
      · have := sumSize_ac02_mem_le rest f hr; omega

private theorem maxDepth_ac02_mem_le {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (f : AC02Formula n), f ∈ fs → f.depth ≤ AC02Formula.depth.maxDepth fs
  | [], _, h => by cases h
  | g :: rest, f, hf => by
      dsimp only [AC02Formula.depth.maxDepth]
      rcases List.mem_cons.mp hf with rfl | hr
      · exact Nat.le_max_left _ _
      · exact le_trans (maxDepth_ac02_mem_le rest f hr) (Nat.le_max_right _ _)

private theorem countAxiomSequent_bounds {p n : Nat} (hp : 2 ≤ p) (S : UniformCountSpec p)
    (σ : Fin S.numE → AC02Formula n) :
    let seq := countAxiomSequent S σ
    S.numV ≤ seq.size ∧ S.numE ≤ seq.size ∧
    (∀ v : Fin S.numV, (S.inc v).length ≤ seq.size) ∧
    (∀ e : Fin S.numE, (σ e).size ≤ seq.size) ∧
    (∀ e : Fin S.numE, (σ e).depth ≤ seq.depth) := by
  intro seq
  have hcov_mem : ∀ v : Fin S.numV,
      substAC02 σ (clauseToAC02 ((S.inc v).map fun e => ⟨e, true⟩)) ∈ seq.lhs := fun v => by
    refine List.mem_map.mpr ⟨(S.inc v).map fun e => ⟨e, true⟩, ?_, rfl⟩
    dsimp only [countCNF, modPPartitionCNF, UniformCountSpec.toModPPartitionSpec]
    exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_cons_self⟩
  have hcov_subst : ∀ v : Fin S.numV,
      substAC02 σ (clauseToAC02 ((S.inc v).map fun e => ⟨e, true⟩)) =
        .orList ((S.inc v).map σ) := fun v => by
    dsimp only [clauseToAC02, substAC02]
    congr 1
    induction S.inc v with
    | nil => rfl
    | cons e rest ih =>
        simp only [List.map_cons, litToAC02, ↓reduceIte, substAC02.substList, substAC02]
        rw [ih]
  have hnumV : S.numV ≤ seq.size := by
    have hlen : S.numV ≤ (countCNF S).length := by
      dsimp only [countCNF, modPPartitionCNF, UniformCountSpec.toModPPartitionSpec]
      have aux : ∀ vs : List (Fin S.numV),
          vs.length ≤ (vs.flatMap fun v => modPExactlyOneClauses (S.inc v)).length := by
        intro vs
        induction vs with
        | nil => simp
        | cons v rest ih =>
            rw [List.flatMap_cons, List.length_append, List.length_cons]
            have h1 : 1 ≤ (modPExactlyOneClauses (S.inc v)).length := by
              dsimp only [modPExactlyOneClauses]; simp
            omega
      simpa using aux (List.finRange S.numV)
    have h1 := sumSize_ac02_ge_len seq.lhs
    dsimp only [seq, countAxiomSequent, AC0Sequent.size] at h1 ⊢
    rw [List.length_map] at h1
    omega
  have hinc_le : ∀ v : Fin S.numV, (S.inc v).length ≤ seq.size := fun v => by
    have hm := sumSize_ac02_mem_le seq.lhs _ (hcov_mem v)
    rw [hcov_subst v] at hm
    have h1 := sumSize_ac02_ge_len ((S.inc v).map σ)
    rw [List.length_map] at h1
    dsimp only [AC02Formula.size, AC0Sequent.size] at hm ⊢
    omega
  have hnumE : S.numE ≤ seq.size := by
    have hflat_len : p * S.numE = ((List.finRange S.numV).flatMap S.inc).length := by
      have hperm := S.uniform.length_eq
      rw [hperm]
      have aux : ∀ es : List (Fin S.numE),
          (es.flatMap (List.replicate p)).length = p * es.length := by
        intro es
        induction es with
        | nil => simp
        | cons _ rest ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_replicate, ih,
              List.length_cons]
            rw [Nat.mul_succ, Nat.add_comm]
      rw [aux, List.length_finRange]
    have hsum_inc : ((List.finRange S.numV).flatMap S.inc).length ≤ seq.size := by
      have aux : ∀ vs : List (Fin S.numV),
          (vs.flatMap S.inc).length ≤
            AC02Formula.size.sumSize
              ((vs.flatMap fun v => modPExactlyOneClauses (S.inc v)).map
                fun c => substAC02 σ (clauseToAC02 c)) := by
        intro vs
        induction vs with
        | nil => simp [AC02Formula.size.sumSize]
        | cons v rest ih =>
            simp only [List.flatMap_cons, List.length_append, List.map_append]
            have hsum_app : ∀ l₁ l₂ : List (AC02Formula n),
                AC02Formula.size.sumSize (l₁ ++ l₂) =
                  AC02Formula.size.sumSize l₁ + AC02Formula.size.sumSize l₂ := by
              intro l₁ l₂
              induction l₁ with
              | nil => simp [AC02Formula.size.sumSize]
              | cons a as iha => simp [AC02Formula.size.sumSize, iha, Nat.add_assoc]
            rw [hsum_app]
            have hhead : (S.inc v).length ≤
                AC02Formula.size.sumSize
                  ((modPExactlyOneClauses (S.inc v)).map fun c => substAC02 σ (clauseToAC02 c)) := by
              dsimp only [modPExactlyOneClauses]
              rw [List.map_cons, AC02Formula.size.sumSize, hcov_subst v]
              have h1 := sumSize_ac02_ge_len ((S.inc v).map σ)
              rw [List.length_map] at h1
              dsimp only [AC02Formula.size]; omega
            omega
      have h1 := aux (List.finRange S.numV)
      dsimp only [seq, countAxiomSequent, countCNF, modPPartitionCNF,
        UniformCountSpec.toModPPartitionSpec, AC0Sequent.size] at h1 ⊢
      omega
    have hmul : S.numE ≤ p * S.numE := Nat.le_mul_of_pos_left S.numE (by omega)
    omega
  have hσ_sz : ∀ e : Fin S.numE, (σ e).size ≤ seq.size := fun e => by
    obtain ⟨v, hv⟩ := uniformCountSpec_edge_mem_inc hp S e
    have hm := sumSize_ac02_mem_le seq.lhs _ (hcov_mem v)
    rw [hcov_subst v] at hm
    have hm2 := sumSize_ac02_mem_le ((S.inc v).map σ) (σ e) (List.mem_map.mpr ⟨e, hv, rfl⟩)
    dsimp only [AC02Formula.size, AC0Sequent.size] at hm ⊢
    omega
  have hσ_d : ∀ e : Fin S.numE, (σ e).depth ≤ seq.depth := fun e => by
    obtain ⟨v, hv⟩ := uniformCountSpec_edge_mem_inc hp S e
    have hm := maxDepth_ac02_mem_le seq.lhs _ (hcov_mem v)
    rw [hcov_subst v] at hm
    have hm2 := maxDepth_ac02_mem_le ((S.inc v).map σ) (σ e) (List.mem_map.mpr ⟨e, hv, rfl⟩)
    dsimp only [AC02Formula.depth, AC0Sequent.depth] at hm ⊢
    omega
  exact ⟨hnumV, hnumE, hinc_le, hσ_sz, hσ_d⟩

private def ac0SeqToModPCore {p n : Nat} (S : AC0Sequent n) : AC0ModPSequent p n :=
  ⟨S.lhs.map ac02ToModP, S.rhs.map ac02ToModP⟩

mutual
  private theorem ac02ToModP_depth_eq {p n : Nat} :
      ∀ φ : AC02Formula n, φ.hasNoXor = true → (ac02ToModP (p := p) φ).depth = φ.depth
    | .var _, _ => by simp [ac02ToModP, AC0ModPCircuit.depth, AC02Formula.depth]
    | .const _, _ => by simp [ac02ToModP, AC0ModPCircuit.depth, AC02Formula.depth]
    | .neg ψ, h => by
        simp only [ac02ToModP, AC0ModPCircuit.depth, AC02Formula.depth]
        exact ac02ToModP_depth_eq ψ h
    | .orList fs, h => by
        simp only [ac02ToModP, AC0ModPCircuit.depth, AC02Formula.depth]
        rw [ac02ToModP_maxDepth_eq fs (by simpa [AC02Formula.hasNoXor] using h)]
    | .andList fs, h => by
        simp only [ac02ToModP, AC0ModPCircuit.depth, AC02Formula.depth]
        rw [ac02ToModP_maxDepth_eq fs (by simpa [AC02Formula.hasNoXor] using h)]
    | .xorList _, h => by cases h

  private theorem ac02ToModP_maxDepth_eq {p n : Nat} :
      ∀ l : List (AC02Formula n), AC02Formula.hasNoXor.allNoXor l = true →
        AC0ModPCircuit.depth.listMaxDepth (l.map (ac02ToModP (p := p))) =
          AC02Formula.depth.maxDepth l
    | [], _ => rfl
    | g :: gs, hl => by
        dsimp only [AC02Formula.hasNoXor.allNoXor] at hl
        rw [Bool.and_eq_true] at hl
        simp only [List.map_cons, AC0ModPCircuit.depth.listMaxDepth, AC02Formula.depth.maxDepth]
        rw [ac02ToModP_depth_eq g hl.1, ac02ToModP_maxDepth_eq gs hl.2]
end

mutual
  private theorem ac02ToModP_size_eq {p n : Nat} :
      ∀ φ : AC02Formula n, φ.hasNoXor = true → (ac02ToModP (p := p) φ).size = φ.size
    | .var _, _ => by simp [ac02ToModP, AC0ModPCircuit.size, AC02Formula.size]
    | .const _, _ => by simp [ac02ToModP, AC0ModPCircuit.size, AC02Formula.size]
    | .neg ψ, h => by
        simp only [ac02ToModP, AC0ModPCircuit.size, AC02Formula.size]
        rw [ac02ToModP_size_eq ψ h]
    | .orList fs, h => by
        simp only [ac02ToModP, AC0ModPCircuit.size, AC02Formula.size]
        rw [ac02ToModP_sumSize_eq fs (by simpa [AC02Formula.hasNoXor] using h)]
    | .andList fs, h => by
        simp only [ac02ToModP, AC0ModPCircuit.size, AC02Formula.size]
        rw [ac02ToModP_sumSize_eq fs (by simpa [AC02Formula.hasNoXor] using h)]
    | .xorList _, h => by cases h

  private theorem ac02ToModP_sumSize_eq {p n : Nat} :
      ∀ l : List (AC02Formula n), AC02Formula.hasNoXor.allNoXor l = true →
        AC0ModPCircuit.size.listSumSize (l.map (ac02ToModP (p := p))) =
          AC02Formula.size.sumSize l
    | [], _ => rfl
    | g :: gs, hl => by
        dsimp only [AC02Formula.hasNoXor.allNoXor] at hl
        rw [Bool.and_eq_true] at hl
        simp only [List.map_cons, AC0ModPCircuit.size.listSumSize, AC02Formula.size.sumSize]
        rw [ac02ToModP_size_eq g hl.1, ac02ToModP_sumSize_eq gs hl.2]
end

private theorem ac0SeqToModPCore_depth_size {p n : Nat} (S : AC0Sequent n)
    (hnx : S.hasNoXor = true) :
    (ac0SeqToModPCore (p := p) S).depth = S.depth ∧
    (ac0SeqToModPCore (p := p) S).size = S.size := by
  dsimp only [AC0Sequent.hasNoXor] at hnx
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hnx
  have hd : ∀ l : List (AC02Formula n), (∀ f ∈ l, f.hasNoXor = true) →
      AC0ModPCircuit.depth.listMaxDepth (l.map (ac02ToModP (p := p))) =
        AC02Formula.depth.maxDepth l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons f rest ih =>
        simp only [List.map_cons, AC0ModPCircuit.depth.listMaxDepth, AC02Formula.depth.maxDepth]
        rw [ac02ToModP_depth_eq f (hl f List.mem_cons_self),
          ih fun g hg => hl g (List.mem_cons_of_mem _ hg)]
  have hs : ∀ l : List (AC02Formula n), (∀ f ∈ l, f.hasNoXor = true) →
      AC0ModPCircuit.size.listSumSize (l.map (ac02ToModP (p := p))) =
        AC02Formula.size.sumSize l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons f rest ih =>
        simp only [List.map_cons, AC0ModPCircuit.size.listSumSize, AC02Formula.size.sumSize]
        rw [ac02ToModP_size_eq f (hl f List.mem_cons_self),
          ih fun g hg => hl g (List.mem_cons_of_mem _ hg)]
  exact ⟨by dsimp only [ac0SeqToModPCore, AC0ModPSequent.depth, AC0Sequent.depth]
            rw [hd _ hnx.1, hd _ hnx.2],
         by dsimp only [ac0SeqToModPCore, AC0ModPSequent.size, AC0Sequent.size]
            rw [hs _ hnx.1, hs _ hnx.2]⟩

private theorem listSubsetBool_mem_imp {n : Nat} [DecidableEq (AC02Formula n)]
    (l₁ l₂ : List (AC02Formula n))
    (hsub : listSubsetBool l₁ l₂ = true) : ∀ φ ∈ l₁, φ ∈ l₂ := by
  intro φ hφ
  have h1 := List.all_eq_true.mp hsub φ hφ
  simpa using h1

private theorem ac0ModP_append_steps_get {p n : Nat} (hp : 0 < p)
    (prev : List (AC0ModPSequent p n)) (ss : List (AC0ModPFregeStep p n))
    (i : Nat) (S : AC0ModPSequent p n) (h : ac0ModPGet prev i = some S) :
    ac0ModPGet (ac0ModPRun hp prev ss) i = some S := by
  rw [ac0ModPRun_eq_append_map]
  dsimp only [ac0ModPGet] at h ⊢
  have hlt : i < prev.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
  rw [List.getElem?_append_left hlt]; exact h

private theorem ac0ModPStep_shift_valid {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (pref : List (AC0ModPSequent p n)) (prev : List (AC0ModPSequent p n))
    (s : AC0ModPFregeStep p n) (hv : s.isValid hp cnf prev = true) :
    (s.shift pref.length).isValid hp cnf (pref ++ prev) = true := by
  have hget : ∀ i, ac0ModPGet (pref ++ prev) (i + pref.length) = ac0ModPGet prev i := fun i => by
    dsimp only [ac0ModPGet]
    rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
  cases s with
  | hyp _ | ax _ | constFalseL | constTrueR | modPEmptyTrue | modPEmptyFalse _
  | modPStepTrueIn _ _ _ | modPStepTrueOut _ _ _ | modPStepFalseIn _ _ _
  | modPStepFalseOut _ _ _ | modPUnique _ _ _ | modPExhaust _ => exact hv
  | struct idx l r =>
      dsimp only [AC0ModPFregeStep.shift, AC0ModPFregeStep.isValid] at hv ⊢
      rw [hget idx]; exact hv
  | cut i j φ l r =>
      dsimp only [AC0ModPFregeStep.shift, AC0ModPFregeStep.isValid] at hv ⊢
      rw [hget i, hget j]; exact hv
  | negL i φ l r | negR i φ l r | andL i _ _ l r | orR i _ _ l r =>
      dsimp only [AC0ModPFregeStep.shift, AC0ModPFregeStep.isValid] at hv ⊢
      rw [hget i]; exact hv
  | andR ks fs l r =>
      dsimp only [AC0ModPFregeStep.shift, AC0ModPFregeStep.isValid] at hv ⊢
      rw [Bool.and_eq_true] at hv ⊢
      refine ⟨by simpa using hv.1, ?_⟩
      have aux : ∀ (ks' : List Nat) (fs' : List (AC0ModPFormula p n)),
          ((ks'.zip fs').all fun pr => decide (ac0ModPGet prev pr.1 = some ⟨l, pr.2 :: r⟩)) = true →
          (((ks'.map (· + pref.length)).zip fs').all fun pr =>
            decide (ac0ModPGet (pref ++ prev) pr.1 = some ⟨l, pr.2 :: r⟩)) = true := by
        intro ks' fs'
        induction ks' generalizing fs' with
        | nil => intro _; rfl
        | cons k ks' ih =>
            cases fs' with
            | nil => intro _; rfl
            | cons f fs' =>
                simp only [List.zip_cons_cons, List.all_cons, List.map_cons, Bool.and_eq_true]
                intro h
                exact ⟨by rw [hget k]; exact h.1, ih fs' h.2⟩
      exact aux ks fs hv.2
  | orL ks fs l r =>
      dsimp only [AC0ModPFregeStep.shift, AC0ModPFregeStep.isValid] at hv ⊢
      rw [Bool.and_eq_true] at hv ⊢
      refine ⟨by simpa using hv.1, ?_⟩
      have aux : ∀ (ks' : List Nat) (fs' : List (AC0ModPFormula p n)),
          ((ks'.zip fs').all fun pr => decide (ac0ModPGet prev pr.1 = some ⟨pr.2 :: l, r⟩)) = true →
          (((ks'.map (· + pref.length)).zip fs').all fun pr =>
            decide (ac0ModPGet (pref ++ prev) pr.1 = some ⟨pr.2 :: l, r⟩)) = true := by
        intro ks' fs'
        induction ks' generalizing fs' with
        | nil => intro _; rfl
        | cons k ks' ih =>
            cases fs' with
            | nil => intro _; rfl
            | cons f fs' =>
                simp only [List.zip_cons_cons, List.all_cons, List.map_cons, Bool.and_eq_true]
                intro h
                exact ⟨by rw [hget k]; exact h.1, ih fs' h.2⟩
      exact aux ks fs hv.2

private theorem ac0ModPStepsValid_shift {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (pref : List (AC0ModPSequent p n)) :
    ∀ (steps : List (AC0ModPFregeStep p n)) (prev : List (AC0ModPSequent p n)),
      ac0ModPStepsValid hp cnf prev steps = true →
      ac0ModPStepsValid hp cnf (pref ++ prev) (steps.map (AC0ModPFregeStep.shift pref.length)) = true
  | [], _, _ => rfl
  | s :: rest, prev, hv => by
      simp only [ac0ModPStepsValid, List.map_cons, Bool.and_eq_true] at hv ⊢
      refine ⟨ac0ModPStep_shift_valid hp cnf pref prev s hv.1, ?_⟩
      rw [AC0ModPFregeStep.sequent_shift, List.append_assoc]
      exact ac0ModPStepsValid_shift hp cnf pref rest (prev ++ [s.sequent hp]) hv.2

private def countAxBase : Nat := 8000000

private def countAxCoeff : Nat := 7 * (countAxBase * countAxBase)

private theorem countAxCoeff_pos : 1 ≤ countAxCoeff := by
  dsimp only [countAxCoeff, countAxBase]; omega

private theorem countAxiom_modP_poly_bound (p sz : Nat) :
    let u := sz * (500 * p * p * (sz + 12) ^ 3) +
      6000 * p ^ 3 * (p * sz + sz * sz + sz + p + 12) ^ 4 + 1
    2 * u * (2 * u * (sz + 1) + sz + 2) + 1 ≤
      (countAxCoeff * (p + 2) ^ 14) * (sz + 2) ^ 17 := by
  intro u
  have hs1 : 1 ≤ sz + 2 := by omega
  have hp1 : 1 ≤ p + 2 := by omega
  have hsz12 : sz + 12 ≤ 6 * (sz + 2) := by omega
  have h1 : sz * (500 * p * p * (sz + 12) ^ 3) ≤ 108000 * (p + 2) ^ 2 * (sz + 2) ^ 4 := by
    have ha : (sz + 12) ^ 3 ≤ (6 * (sz + 2)) ^ 3 := Nat.pow_le_pow_left hsz12 3
    rw [mul_pow] at ha
    have hb : sz ≤ sz + 2 := by omega
    have hc : p * p ≤ (p + 2) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    have hmul : sz * (500 * (p * p) * (sz + 12) ^ 3) ≤
        (sz + 2) * (500 * (p + 2) ^ 2 * (6 ^ 3 * (sz + 2) ^ 3)) :=
      Nat.mul_le_mul hb (Nat.mul_le_mul (Nat.mul_le_mul_left 500 hc) ha)
    have hrew : ∀ P S : Nat, S * (500 * P ^ 2 * (6 ^ 3 * S ^ 3)) = 108000 * P ^ 2 * S ^ 4 :=
      fun P S => by ring
    have hassoc : sz * (500 * p * p * (sz + 12) ^ 3) = sz * (500 * (p * p) * (sz + 12) ^ 3) := by
      rw [Nat.mul_assoc 500 p p]
    rw [hassoc]
    rwa [hrew (p + 2) (sz + 2)] at hmul
  have hlin : p * sz + sz * sz + sz + p + 12 ≤ 6 * (p + 2) * (sz + 2) ^ 2 := by
    have hsq : (sz + 2) ^ 2 = sz * sz + 4 * sz + 4 := by ring
    have heq : 6 * (p + 2) * (sz + 2) ^ 2 =
        6 * (p * (sz * sz + 4 * sz + 4)) + 12 * (sz * sz + 4 * sz + 4) := by rw [hsq]; ring
    have hp_sz : p * sz + p ≤ p * (sz * sz + 4 * sz + 4) := by
      have : sz + 1 ≤ sz * sz + 4 * sz + 4 := by omega
      have hm := Nat.mul_le_mul_left p this
      rw [Nat.mul_add, Nat.mul_one] at hm; exact hm
    omega
  have h2 : 6000 * p ^ 3 * (p * sz + sz * sz + sz + p + 12) ^ 4 ≤
      7776000 * (p + 2) ^ 7 * (sz + 2) ^ 8 := by
    have hpow := Nat.pow_le_pow_left hlin 4
    rw [mul_pow, mul_pow, ← Nat.pow_mul] at hpow
    have hp3 : p ^ 3 ≤ (p + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 6000 hp3) hpow
    have hrew : ∀ P S : Nat, 6000 * P ^ 3 * (6 ^ 4 * P ^ 4 * S ^ (2 * 4)) =
        7776000 * P ^ 7 * S ^ 8 := fun P S => by ring
    rwa [hrew (p + 2) (sz + 2)] at hmul
  have hu_le : u ≤ countAxBase * (p + 2) ^ 7 * (sz + 2) ^ 8 := by
    have h1' : 108000 * (p + 2) ^ 2 * (sz + 2) ^ 4 ≤ 108000 * (p + 2) ^ 7 * (sz + 2) ^ 8 :=
      Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp1 (by decide : 2 ≤ 7)))
        (Nat.pow_le_pow_right hs1 (by decide : 4 ≤ 8))
    have h1pos : 1 ≤ (p + 2) ^ 7 * (sz + 2) ^ 8 := Nat.mul_pos (Nat.pow_pos hp1) (Nat.pow_pos hs1)
    have hcomb : ∀ M : Nat, 1 ≤ M → 108000 * M + 7776000 * M + 1 ≤ countAxBase * M := by
      intro M hM
      have h1m : 108000 * M + 7776000 * M + M = 7884001 * M := by ring
      have hle : 7884001 * M ≤ countAxBase * M :=
        Nat.mul_le_mul_right M (by dsimp only [countAxBase]; omega)
      omega
    have hc := hcomb ((p + 2) ^ 7 * (sz + 2) ^ 8) h1pos
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc] at hc
    dsimp only [u]; omega
  have hU_ge : sz + 2 ≤ countAxBase * (p + 2) ^ 7 * (sz + 2) ^ 8 := by
    have hpow : sz + 2 ≤ (sz + 2) ^ 8 := by
      calc sz + 2 = (sz + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (sz + 2) ^ 8 := Nat.pow_le_pow_right hs1 (by decide)
    have hcoeff : 1 ≤ countAxBase * (p + 2) ^ 7 :=
      Nat.mul_pos (by dsimp only [countAxBase]; omega) (Nat.pow_pos hp1)
    exact le_trans hpow (Nat.le_mul_of_pos_left ((sz + 2) ^ 8) hcoeff)
  have hquad : ∀ (a b s : Nat), a ≤ b → s + 2 ≤ b →
      2 * a * (2 * a * (s + 1) + s + 2) + 1 ≤ 7 * b * b * (s + 2) := by
    intro a b s hab hsb
    have hm1 : 2 * a * (s + 1) ≤ 2 * b * (s + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hab) (by omega)
    have hU2 : s + 2 ≤ b * (s + 2) := Nat.le_mul_of_pos_left (s + 2) (by omega)
    have hinner : 2 * a * (s + 1) + s + 2 ≤ 3 * b * (s + 2) := by
      have : 3 * b * (s + 2) = 2 * b * (s + 2) + b * (s + 2) := by ring
      omega
    have hm2 : 2 * a * (2 * a * (s + 1) + s + 2) ≤ 2 * b * (3 * b * (s + 2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hab) hinner
    have h6 : 2 * b * (3 * b * (s + 2)) = 6 * b * b * (s + 2) := by ring
    have hpos : 1 ≤ b * b * (s + 2) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have h7 : 7 * b * b * (s + 2) = 6 * b * b * (s + 2) + b * b * (s + 2) := by ring
    omega
  have houter := hquad u (countAxBase * (p + 2) ^ 7 * (sz + 2) ^ 8) sz hu_le hU_ge
  have hU_sq : ∀ K P S : Nat,
      7 * (K * P ^ 7 * S ^ 8) * (K * P ^ 7 * S ^ 8) * S =
      ((7 * (K * K)) * P ^ 14) * S ^ 17 := fun K P S => by ring
  dsimp only [countAxCoeff]
  exact le_trans houter (le_of_eq (hU_sq countAxBase (p + 2) (sz + 2)))

private structure ModPSimAcc (p n d : Nat) (hp : 0 < p) (cnf : CNF n)
    (srcPrev : List (AC0Sequent n)) where
  steps : List (AC0ModPFregeStep p n)
  valid : ac0ModPStepsValid hp cnf [] steps = true
  depth_le : (ac0ModPRun hp [] steps).foldl (fun acc S => max acc S.depth) 0 ≤ d
  idxs : List Nat
  idxs_len : idxs.length = srcPrev.length
  idxs_ok : ∀ (i : Nat) (S : AC0Sequent n), srcPrev[i]? = some S →
    ac0ModPGet (ac0ModPRun hp [] steps) (idxs.getD i 0) = some (ac0SeqToModPCore (p := p) S)

private theorem ac0ModPStepsValid_push_one {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (ss : List (AC0ModPFregeStep p n)) (st : AC0ModPFregeStep p n)
    (h1 : ac0ModPStepsValid hp cnf [] ss = true)
    (h2 : st.isValid hp cnf (ac0ModPRun hp [] ss) = true) :
    ac0ModPStepsValid hp cnf [] (ss ++ [st]) = true := by
  rw [ac0ModPStepsValid_append_loc, Bool.and_eq_true]
  exact ⟨h1, by simp [ac0ModPStepsValid, h2]⟩

private theorem foldl_max_append_modP {p n : Nat} (l₁ l₂ : List (AC0ModPSequent p n))
    (D : Nat) (h1 : l₁.foldl (fun acc S => max acc S.depth) 0 ≤ D)
    (h2 : ∀ S ∈ l₂, S.depth ≤ D) :
    (l₁ ++ l₂).foldl (fun acc S => max acc S.depth) 0 ≤ D := by
  rw [List.foldl_append]
  have aux : ∀ (xs : List (AC0ModPSequent p n)) (init : Nat),
      init ≤ D → (∀ S ∈ xs, S.depth ≤ D) → xs.foldl (fun acc S => max acc S.depth) init ≤ D := by
    intro xs
    induction xs with
    | nil => intro init hi _; exact hi
    | cons S rest ih =>
        intro init hi hmem
        exact ih (max init S.depth) (Nat.max_le.mpr ⟨hi, hmem S List.mem_cons_self⟩)
          fun T hT => hmem T (List.mem_cons_of_mem _ hT)
  exact aux l₂ _ h1 h2

private theorem foldl_sum_append_modP {p n : Nat} (l₁ l₂ : List (AC0ModPSequent p n)) :
    (l₁ ++ l₂).foldl (fun acc S => acc + S.size) 0 =
      l₁.foldl (fun acc S => acc + S.size) 0 + l₂.foldl (fun acc S => acc + S.size) 0 := by
  rw [List.foldl_append]
  have aux : ∀ (xs : List (AC0ModPSequent p n)) (init : Nat),
      xs.foldl (fun acc S => acc + S.size) init =
        init + xs.foldl (fun acc S => acc + S.size) 0 := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons S rest ih =>
        intro init
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (init + S.size), ih S.size, Nat.add_assoc]
  exact aux l₂ _

private theorem list_getD_append_left_loc {α : Type} (l₁ l₂ : List α) (d : α) (i : Nat)
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem list_getD_append_singleton_loc {α : Type} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private def pushSingleModPStep {p n d : Nat} {hp : 0 < p} {cnf : CNF n}
    {srcPrev : List (AC0Sequent n)} (acc : ModPSimAcc p n d hp cnf srcPrev)
    (srcSeq : AC0Sequent n) (st : AC0ModPFregeStep p n)
    (hv : st.isValid hp cnf (ac0ModPRun hp [] acc.steps) = true)
    (hseq : st.sequent hp = ac0SeqToModPCore (p := p) srcSeq)
    (hdep : (st.sequent hp).depth ≤ d) :
    { acc' : ModPSimAcc p n d hp cnf (srcPrev ++ [srcSeq]) //
      (ac0ModPRun hp [] acc'.steps).foldl (fun a S => a + S.size) 0 =
        (ac0ModPRun hp [] acc.steps).foldl (fun a S => a + S.size) 0 + (st.sequent hp).size } := by
  let newIdx := (ac0ModPRun hp [] acc.steps).length
  have hrun : ac0ModPRun hp [] (acc.steps ++ [st]) =
      ac0ModPRun hp [] acc.steps ++ [st.sequent hp] := by
    rw [ac0ModPRun_append]; rfl
  refine ⟨{
    steps := acc.steps ++ [st]
    valid := ac0ModPStepsValid_push_one hp cnf acc.steps st acc.valid hv
    depth_le := by
      rw [hrun]
      exact foldl_max_append_modP _ _ d acc.depth_le fun S hS => by
        rcases List.mem_singleton.mp hS with rfl; exact hdep
    idxs := acc.idxs ++ [newIdx]
    idxs_len := by simp [acc.idxs_len]
    idxs_ok := fun i S hi => by
      rw [hrun]
      by_cases hlt : i < srcPrev.length
      · rw [List.getElem?_append_left hlt] at hi
        rw [list_getD_append_left_loc _ _ _ _ (by rw [acc.idxs_len]; exact hlt)]
        exact ac0ModP_append_steps_get hp _ [st] _ _ (acc.idxs_ok i S hi)
      · by_cases heq : i = srcPrev.length
        · subst heq
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
          rw [← acc.idxs_len, list_getD_append_singleton_loc]
          dsimp only [ac0ModPGet, newIdx]
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          simp [hseq]
        · rw [List.getElem?_append_right (by omega)] at hi
          rw [List.getElem?_eq_none (by simp; omega)] at hi
          cases hi
  }, ?_⟩
  rw [hrun, foldl_sum_append_modP]
  simp

private def compileCountAxStep {p n d : Nat} (hp : 2 ≤ p) (cnf : CNF n)
    (srcPrev : List (AC0Sequent n))
    (acc : ModPSimAcc p n (d + 2) (by omega) cnf srcPrev)
    (S : UniformCountSpec p) (hndiv : ¬ (p ∣ S.numV))
    (σ : Fin S.numE → AC02Formula n)
    (hv : (AC0CountFregeStep.countAx S hndiv σ).isValid cnf srcPrev = true)
    (hs_prop : (countAxiomSequent S σ).depth ≤ d ∧ (countAxiomSequent S σ).hasNoXor = true) :
    { acc1 : ModPSimAcc p n (d + 2) (by omega) cnf (srcPrev ++ [countAxiomSequent S σ]) //
      (ac0ModPRun (by omega) [] acc1.steps).foldl (fun a T => a + T.size) 0 ≤
        (ac0ModPRun (by omega) [] acc.steps).foldl (fun a T => a + T.size) 0 +
          (countAxCoeff * (p + 2) ^ 14) * ((countAxiomSequent S σ).size + 2) ^ 17 } := by
  have hp0 : 0 < p := by omega
  have hs_ds := ac0SeqToModPCore_depth_size (p := p) (countAxiomSequent S σ) hs_prop.2
  have hσ_nx : ∀ e : Fin S.numE, (σ e).hasNoXor = true := fun e =>
    (List.all_eq_true.mp hv) e (List.mem_finRange e)
  have hbd := countAxiomSequent_bounds hp S σ
  let sz := (countAxiomSequent S σ).size
  let σM : Fin S.numE → AC0ModPFormula p n := fun e => ac02ToModP (p := p) (σ e)
  have hσM_d : ∀ e, (σM e).depth ≤ d := fun e => by
    dsimp only [σM]; rw [ac02ToModP_depth_eq (σ e) (hσ_nx e)]
    exact le_trans (hbd.2.2.2.2 e) hs_prop.1
  have hσM_s : ∀ e, (σM e).size ≤ sz := fun e => by
    dsimp only [σM]; rw [ac02ToModP_size_eq (σ e) (hσ_nx e)]
    exact hbd.2.2.2.1 e
  let ⟨π₀, hπ₀⟩ := countCNF_ac0ModPFrege_poly_refutation (p := p) (m := p) (d := 1)
    (Δ := sz) hp (Nat.le_refl 1) (dvd_refl p) S hbd.2.2.1 hndiv
  have hL_eq : (countCNF S).map (fun c => substAC0ModP σM (clauseToAC0ModP c)) =
      (ac0SeqToModPCore (p := p) (countAxiomSequent S σ)).lhs := by
    dsimp only [ac0SeqToModPCore, countAxiomSequent]
    rw [List.map_map]
    refine List.map_congr_left fun c _ => ?_
    dsimp only [Function.comp_def]
    rw [ac02ToModP_substAC02 σ hσ_nx (clauseToAC02 c) (clauseToAC02_hasNoXor_core c),
      ac02ToModP_clauseToAC02]
  have hdL : AC0ModPCircuit.depth.listMaxDepth
      ((countCNF S).map fun c => substAC0ModP σM (clauseToAC0ModP c)) ≤ d := by
    rw [hL_eq]
    have h1 : (ac0SeqToModPCore (p := p) (countAxiomSequent S σ)).depth ≤ d := by
      rw [hs_ds.1]; exact hs_prop.1
    dsimp only [AC0ModPSequent.depth] at h1; omega
  have hszL : AC0ModPCircuit.size.listSumSize
      ((countCNF S).map fun c => substAC0ModP σM (clauseToAC0ModP c)) ≤ sz := by
    rw [hL_eq]
    have h1 : (ac0SeqToModPCore (p := p) (countAxiomSequent S σ)).size = sz := hs_ds.2
    dsimp only [AC0ModPSequent.size] at h1; omega
  let ⟨D, hD⟩ := liftModPRefutationToAxiom hp0 cnf π₀ σM d sz d sz hσM_d hσM_s hdL hszL
  let pref := ac0ModPRun hp0 [] acc.steps
  let shSteps := D.steps.map (AC0ModPFregeStep.shift pref.length)
  have hrun_sh : ac0ModPRun hp0 [] (acc.steps ++ shSteps) =
      pref ++ ac0ModPRun hp0 [] D.steps := by
    rw [ac0ModPRun_append]
    change ac0ModPRun hp0 pref shSteps = pref ++ ac0ModPRun hp0 [] D.steps
    rw [ac0ModPRun_eq_append_map, ac0ModPRun_eq_append_map, List.nil_append]
    congr 1
    dsimp only [shSteps]
    rw [List.map_map]
    refine List.map_congr_left fun st _ => AC0ModPFregeStep.sequent_shift hp0 _ st
  have hval_sh : ac0ModPStepsValid hp0 cnf [] (acc.steps ++ shSteps) = true := by
    rw [ac0ModPStepsValid_append_loc, Bool.and_eq_true]
    refine ⟨acc.valid, ?_⟩
    simpa [pref] using ac0ModPStepsValid_shift hp0 cnf pref D.steps [] D.valid
  have hdep_sh : (ac0ModPRun hp0 [] (acc.steps ++ shSteps)).foldl
      (fun a T => max a T.depth) 0 ≤ d + 2 := by
    rw [hrun_sh]
    refine foldl_max_append_modP _ _ (d + 2) acc.depth_le fun T hT => ?_
    exact le_trans (foldl_max_mem_le_modP _ 0 _ D.depth_le T hT) (by omega)
  have hD_pos : 0 < D.steps.length := List.length_pos_of_ne_nil D.nonempty
  let newIdx := pref.length + (D.steps.length - 1)
  have hD_last : ac0ModPGet (pref ++ ac0ModPRun hp0 [] D.steps) newIdx =
      some (ac0SeqToModPCore (p := p) (countAxiomSequent S σ)) := by
    dsimp only [ac0ModPGet, newIdx]
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have hlt : D.steps.length - 1 < (ac0ModPRun hp0 [] D.steps).length := by
      rw [ac0ModPRun_length, List.length_nil, Nat.zero_add]; omega
    have hlast := D.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hlast
    have hseq_eq : (⟨List.map (fun c => substAC0ModP σM (clauseToAC0ModP c)) (countCNF S), []⟩ :
        AC0ModPSequent p n) = ac0SeqToModPCore (p := p) (countAxiomSequent S σ) := by
      rw [hL_eq]; rfl
    rw [List.getElem?_eq_getElem hlt, hlast, hseq_eq]
  have hπ₀_sz : π₀.symbolSize ≤
      sz * (500 * p * p * (sz + 12) ^ 3) +
      6000 * p ^ 3 * (p * sz + sz * sz + sz + p + 12) ^ 4 + 1 := by
    have ha := Nat.mul_le_mul_right (500 * p * p * (sz + 12) ^ 3) hbd.1
    have hb1 : p * S.numE + S.numV * sz + S.numV + p + 12 ≤
        p * sz + sz * sz + sz + p + 12 := by
      have hm1 : p * S.numE ≤ p * sz := Nat.mul_le_mul_left p hbd.2.1
      have hm2 : S.numV * sz ≤ sz * sz := Nat.mul_le_mul_right sz hbd.1
      have hnv : S.numV ≤ sz := hbd.1
      omega
    have hb := Nat.mul_le_mul_left (6000 * p ^ 3) (Nat.pow_le_pow_left hb1 4)
    exact le_trans hπ₀ (le_trans (Nat.add_le_add ha hb) (Nat.le_succ _))
  have hD_bd : (ac0ModPRun hp0 [] D.steps).foldl (fun a T => a + T.size) 0 ≤
      (countAxCoeff * (p + 2) ^ 14) * (sz + 2) ^ 17 := by
    let u := sz * (500 * p * p * (sz + 12) ^ 3) +
      6000 * p ^ 3 * (p * sz + sz * sz + sz + p + 12) ^ 4 + 1
    have h1 : (ac0ModPRun hp0 [] D.steps).foldl (fun a T => a + T.size) 0 ≤ D.symbolSize := by
      dsimp only [AC0ModPFregeDerivation.symbolSize]; omega
    have h2 : 2 * π₀.symbolSize * (2 * π₀.symbolSize * (sz + 1) + sz + 2) + 1 ≤
        2 * u * (2 * u * (sz + 1) + sz + 2) + 1 := by
      have hle_u : π₀.symbolSize ≤ u := hπ₀_sz
      have hm1 := Nat.mul_le_mul_right (sz + 1) (Nat.mul_le_mul_left 2 hle_u)
      have hm2 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hle_u)
        (Nat.add_le_add_right (Nat.add_le_add_right hm1 sz) 2)
      exact Nat.add_le_add_right hm2 1
    exact le_trans h1 (le_trans hD (le_trans h2 (countAxiom_modP_poly_bound p sz)))
  refine ⟨{
    steps := acc.steps ++ shSteps
    valid := hval_sh
    depth_le := hdep_sh
    idxs := acc.idxs ++ [newIdx]
    idxs_len := by simp [acc.idxs_len]
    idxs_ok := fun i T hi => by
      rw [hrun_sh]
      by_cases hlt : i < srcPrev.length
      · rw [List.getElem?_append_left hlt] at hi
        rw [list_getD_append_left_loc _ _ _ _ (by rw [acc.idxs_len]; exact hlt)]
        have hm := acc.idxs_ok i T hi
        dsimp only [ac0ModPGet, pref] at hm ⊢
        have hlt' : acc.idxs.getD i 0 < (ac0ModPRun hp0 [] acc.steps).length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hm; cases hm
        rw [List.getElem?_append_left hlt']; exact hm
      · by_cases heq : i = srcPrev.length
        · subst heq
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
          rw [← acc.idxs_len, list_getD_append_singleton_loc]
          exact hD_last
        · rw [List.getElem?_append_right (by omega)] at hi
          rw [List.getElem?_eq_none (by simp; omega)] at hi
          cases hi
  }, ?_⟩
  rw [hrun_sh, foldl_sum_append_modP]
  exact Nat.add_le_add_left hD_bd _

private def compileSingleCountStep {p n d : Nat} (hp : 2 ≤ p) (cnf : CNF n)
    (srcPrev : List (AC0Sequent n))
    (acc : ModPSimAcc p n (d + 2) (by omega) cnf srcPrev)
    (s : AC0CountFregeStep p n) (hv : s.isValid cnf srcPrev = true)
    (hs_prop : s.sequent.depth ≤ d ∧ s.sequent.hasNoXor = true) :
    { acc1 : ModPSimAcc p n (d + 2) (by omega) cnf (srcPrev ++ [s.sequent]) //
      (ac0ModPRun (by omega) [] acc1.steps).foldl (fun a S => a + S.size) 0 ≤
        (ac0ModPRun (by omega) [] acc.steps).foldl (fun a S => a + S.size) 0 +
          (countAxCoeff * (p + 2) ^ 14) * (s.sequent.size + 2) ^ 17 } := by
  have hp0 : 0 < p := by omega
  have hs_ds := ac0SeqToModPCore_depth_size (p := p) s.sequent hs_prop.2
  have hcost_ge : s.sequent.size ≤ (countAxCoeff * (p + 2) ^ 14) * (s.sequent.size + 2) ^ 17 := by
    have hc : 1 ≤ countAxCoeff * (p + 2) ^ 14 :=
      Nat.mul_pos countAxCoeff_pos (Nat.pow_pos (by omega))
    have hp17 : s.sequent.size + 2 ≤ (s.sequent.size + 2) ^ 17 := by
      calc s.sequent.size + 2 = (s.sequent.size + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (s.sequent.size + 2) ^ 17 := Nat.pow_le_pow_right (by omega) (by decide)
    have hm := Nat.le_mul_of_pos_left ((s.sequent.size + 2) ^ 17) hc
    omega
  cases s with
  | countAx S hndiv σ =>
      exact compileCountAxStep hp cnf srcPrev acc S hndiv σ hv hs_prop
  | ax φ =>
      dsimp only [AC0CountFregeStep.sequent] at hs_ds hs_prop hcost_ge
      have hseq : (AC0ModPFregeStep.ax (p := p) (ac02ToModP φ)).sequent hp0 =
          ac0SeqToModPCore ⟨[φ], [φ]⟩ := rfl
      let r := pushSingleModPStep acc ⟨[φ], [φ]⟩ (.ax (ac02ToModP φ)) rfl hseq
        (by rw [hseq, hs_ds.1]; exact le_trans hs_prop.1 (by omega))
      exact ⟨r.1, by rw [r.2, hseq, hs_ds.2]; exact Nat.add_le_add_left hcost_ge _⟩
  | hyp c =>
      dsimp only [AC0CountFregeStep.sequent] at hs_ds hs_prop hcost_ge
      have hc : c ∈ cnf := of_decide_eq_true hv
      have hseq : (AC0ModPFregeStep.hyp (p := p) c).sequent hp0 =
          ac0SeqToModPCore ⟨[], [clauseToAC02 c]⟩ := by
        simp [AC0ModPFregeStep.sequent, ac0SeqToModPCore, ac02ToModP_clauseToAC02]
      let r := pushSingleModPStep acc ⟨[], [clauseToAC02 c]⟩ (.hyp c) (decide_eq_true hc) hseq
        (by rw [hseq, hs_ds.1]; exact le_trans hs_prop.1 (by omega))
      exact ⟨r.1, by rw [r.2, hseq, hs_ds.2]; exact Nat.add_le_add_left hcost_ge _⟩
  | constFalseL =>
      dsimp only [AC0CountFregeStep.sequent] at hs_ds hs_prop hcost_ge
      have hseq : (AC0ModPFregeStep.constFalseL (p := p) (n := n)).sequent hp0 =
          ac0SeqToModPCore ⟨[.const false], []⟩ := by
        simp [AC0ModPFregeStep.sequent, ac0SeqToModPCore, ac02ToModP]
      let r := pushSingleModPStep acc ⟨[.const false], []⟩ .constFalseL rfl hseq
        (by rw [hseq, hs_ds.1]; exact le_trans hs_prop.1 (by omega))
      exact ⟨r.1, by rw [r.2, hseq, hs_ds.2]; exact Nat.add_le_add_left hcost_ge _⟩
  | constTrueR =>
      dsimp only [AC0CountFregeStep.sequent] at hs_ds hs_prop hcost_ge
      have hseq : (AC0ModPFregeStep.constTrueR (p := p) (n := n)).sequent hp0 =
          ac0SeqToModPCore ⟨[], [.const true]⟩ := by
        simp [AC0ModPFregeStep.sequent, ac0SeqToModPCore, ac02ToModP]
      let r := pushSingleModPStep acc ⟨[], [.const true]⟩ .constTrueR rfl hseq
        (by rw [hseq, hs_ds.1]; exact le_trans hs_prop.1 (by omega))
      exact ⟨r.1, by rw [r.2, hseq, hs_ds.2]; exact Nat.add_le_add_left hcost_ge _⟩
  | struct i Γ' Δ' =>
      dsimp only [AC0CountFregeStep.sequent] at hs_ds hs_prop hcost_ge
      dsimp only [AC0CountFregeStep.isValid, AC0FregeStep.isValid] at hv
      cases hi : srcPrev[i]? with
      | none => rw [hi] at hv; simp at hv
      | some S =>
          rw [hi] at hv; simp only [Bool.and_eq_true] at hv
          have hL := @listSubsetBool_mem_imp _ instDecEqAC02FormulaCF S.lhs Γ' hv.1.1.1
          have hR := @listSubsetBool_mem_imp _ instDecEqAC02FormulaCF S.rhs Δ' hv.1.1.2
          have hget' := acc.idxs_ok i S hi
          have hv' : (AC0ModPFregeStep.struct (acc.idxs.getD i 0)
              (Γ'.map ac02ToModP) (Δ'.map ac02ToModP)).isValid hp0 cnf
              (ac0ModPRun hp0 [] acc.steps) = true := by
            dsimp only [AC0ModPFregeStep.isValid]; rw [hget']
            simp only [ac0SeqToModPCore, Bool.and_eq_true]
            exact ⟨decide_eq_true fun φ hφ => by
                obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hφ
                exact List.mem_map.mpr ⟨χ, hL χ hχ, rfl⟩,
              decide_eq_true fun ψ hψ => by
                obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ
                exact List.mem_map.mpr ⟨χ, hR χ hχ, rfl⟩⟩
          have hseq : (AC0ModPFregeStep.struct (p := p) (acc.idxs.getD i 0)
              (Γ'.map ac02ToModP) (Δ'.map ac02ToModP)).sequent hp0 =
              ac0SeqToModPCore ⟨Γ', Δ'⟩ := rfl
          let r := pushSingleModPStep acc ⟨Γ', Δ'⟩
            (.struct (acc.idxs.getD i 0) (Γ'.map ac02ToModP) (Δ'.map ac02ToModP)) hv' hseq
            (by rw [hseq, hs_ds.1]; exact le_trans hs_prop.1 (by omega))
          exact ⟨r.1, by rw [r.2, hseq, hs_ds.2]; exact Nat.add_le_add_left hcost_ge _⟩
  | cut i j φ Γ Δ =>
      dsimp only [AC0CountFregeStep.sequent] at hs_ds hs_prop hcost_ge
      dsimp only [AC0CountFregeStep.isValid, AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have hi' := acc.idxs_ok i ⟨Γ, φ :: Δ⟩ hv.1
      have hj' := acc.idxs_ok j ⟨φ :: Γ, Δ⟩ hv.2
      have hv' : (AC0ModPFregeStep.cut (acc.idxs.getD i 0) (acc.idxs.getD j 0)
          (ac02ToModP φ) (Γ.map ac02ToModP) (Δ.map ac02ToModP)).isValid hp0 cnf
          (ac0ModPRun hp0 [] acc.steps) = true := by
        dsimp only [AC0ModPFregeStep.isValid]; rw [hi', hj']; simp [ac0SeqToModPCore]
      have hseq : (AC0ModPFregeStep.cut (p := p) (acc.idxs.getD i 0) (acc.idxs.getD j 0)
          (ac02ToModP φ) (Γ.map ac02ToModP) (Δ.map ac02ToModP)).sequent hp0 =
          ac0SeqToModPCore ⟨Γ, Δ⟩ := rfl
      let r := pushSingleModPStep acc ⟨Γ, Δ⟩
        (.cut (acc.idxs.getD i 0) (acc.idxs.getD j 0)
          (ac02ToModP φ) (Γ.map ac02ToModP) (Δ.map ac02ToModP)) hv' hseq
        (by rw [hseq, hs_ds.1]; exact le_trans hs_prop.1 (by omega))
      exact ⟨r.1, by rw [r.2, hseq, hs_ds.2]; exact Nat.add_le_add_left hcost_ge _⟩
  | negL i φ Γ Δ =>
      dsimp only [AC0CountFregeStep.sequent] at hs_ds hs_prop hcost_ge
      dsimp only [AC0CountFregeStep.isValid, AC0FregeStep.isValid] at hv
      have hi' := acc.idxs_ok i ⟨Γ, φ :: Δ⟩ (of_decide_eq_true hv)
      have hv' : (AC0ModPFregeStep.negL (acc.idxs.getD i 0) (ac02ToModP φ)
          (Γ.map ac02ToModP) (Δ.map ac02ToModP)).isValid hp0 cnf
          (ac0ModPRun hp0 [] acc.steps) = true := by
        dsimp only [AC0ModPFregeStep.isValid]; rw [hi']; simp [ac0SeqToModPCore]
      have hseq : (AC0ModPFregeStep.negL (p := p) (acc.idxs.getD i 0) (ac02ToModP φ)
          (Γ.map ac02ToModP) (Δ.map ac02ToModP)).sequent hp0 =
          ac0SeqToModPCore ⟨.neg φ :: Γ, Δ⟩ := by
        simp [AC0ModPFregeStep.sequent, ac0SeqToModPCore, ac02ToModP]
      let r := pushSingleModPStep acc ⟨.neg φ :: Γ, Δ⟩
        (.negL (acc.idxs.getD i 0) (ac02ToModP φ) (Γ.map ac02ToModP) (Δ.map ac02ToModP)) hv' hseq
        (by rw [hseq, hs_ds.1]; exact le_trans hs_prop.1 (by omega))
      exact ⟨r.1, by rw [r.2, hseq, hs_ds.2]; exact Nat.add_le_add_left hcost_ge _⟩
  | negR i φ Γ Δ =>
      dsimp only [AC0CountFregeStep.sequent] at hs_ds hs_prop hcost_ge
      dsimp only [AC0CountFregeStep.isValid, AC0FregeStep.isValid] at hv
      have hi' := acc.idxs_ok i ⟨φ :: Γ, Δ⟩ (of_decide_eq_true hv)
      have hv' : (AC0ModPFregeStep.negR (acc.idxs.getD i 0) (ac02ToModP φ)
          (Γ.map ac02ToModP) (Δ.map ac02ToModP)).isValid hp0 cnf
          (ac0ModPRun hp0 [] acc.steps) = true := by
        dsimp only [AC0ModPFregeStep.isValid]; rw [hi']; simp [ac0SeqToModPCore]
      have hseq : (AC0ModPFregeStep.negR (p := p) (acc.idxs.getD i 0) (ac02ToModP φ)
          (Γ.map ac02ToModP) (Δ.map ac02ToModP)).sequent hp0 =
          ac0SeqToModPCore ⟨Γ, .neg φ :: Δ⟩ := by
        simp [AC0ModPFregeStep.sequent, ac0SeqToModPCore, ac02ToModP]
      let r := pushSingleModPStep acc ⟨Γ, .neg φ :: Δ⟩
        (.negR (acc.idxs.getD i 0) (ac02ToModP φ) (Γ.map ac02ToModP) (Δ.map ac02ToModP)) hv' hseq
        (by rw [hseq, hs_ds.1]; exact le_trans hs_prop.1 (by omega))
      exact ⟨r.1, by rw [r.2, hseq, hs_ds.2]; exact Nat.add_le_add_left hcost_ge _⟩
  | andL i k fs Γ Δ =>
      dsimp only [AC0CountFregeStep.sequent] at hs_ds hs_prop hcost_ge
      dsimp only [AC0CountFregeStep.isValid, AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have hk : k < fs.length := hv.1.1
      have hi' := acc.idxs_ok i ⟨fs.getD k (.const false) :: Γ, Δ⟩ hv.2
      have hgetD : (fs.map (ac02ToModP (p := p))).getD k (.const true) =
          ac02ToModP (fs.getD k (.const false)) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hk]), List.getElem?_eq_getElem hk,
          Option.getD_some, Option.getD_some, List.getElem_map]
      have hv' : (AC0ModPFregeStep.andL (acc.idxs.getD i 0) k (fs.map ac02ToModP)
          (Γ.map ac02ToModP) (Δ.map ac02ToModP)).isValid hp0 cnf
          (ac0ModPRun hp0 [] acc.steps) = true := by
        dsimp only [AC0ModPFregeStep.isValid]; rw [hi', hgetD]; simp [ac0SeqToModPCore, hk]
      have hseq : (AC0ModPFregeStep.andL (p := p) (acc.idxs.getD i 0) k (fs.map ac02ToModP)
          (Γ.map ac02ToModP) (Δ.map ac02ToModP)).sequent hp0 =
          ac0SeqToModPCore ⟨.andList fs :: Γ, Δ⟩ := by
        simp [AC0ModPFregeStep.sequent, ac0SeqToModPCore, ac02ToModP]
      let r := pushSingleModPStep acc ⟨.andList fs :: Γ, Δ⟩
        (.andL (acc.idxs.getD i 0) k (fs.map ac02ToModP) (Γ.map ac02ToModP) (Δ.map ac02ToModP))
        hv' hseq (by rw [hseq, hs_ds.1]; exact le_trans hs_prop.1 (by omega))
      exact ⟨r.1, by rw [r.2, hseq, hs_ds.2]; exact Nat.add_le_add_left hcost_ge _⟩
  | andR idxs fs Γ Δ =>
      dsimp only [AC0CountFregeStep.sequent] at hs_ds hs_prop hcost_ge
      dsimp only [AC0CountFregeStep.isValid, AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true] at hv
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1.1.1
      have hall := List.all_eq_true.mp hv.2
      have hzip : (((idxs.map fun j => acc.idxs.getD j 0).zip (fs.map (ac02ToModP (p := p)))).all
          fun pr => decide (ac0ModPGet (ac0ModPRun hp0 [] acc.steps) pr.1 =
            some ⟨Γ.map ac02ToModP, pr.2 :: Δ.map ac02ToModP⟩)) = true := by
        rw [List.all_eq_true]
        intro pr hpr
        obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp hpr
        simp only [List.length_zip, List.length_map, hlen, min_self] at hk
        have hpr_eq : pr = (acc.idxs.getD (idxs[k]'(by omega)) 0, ac02ToModP (fs[k]'hk)) := by
          rw [← hgetk]; simp
        rw [hpr_eq]
        have hmem_orig : (idxs[k]'(by omega), fs[k]'hk) ∈ idxs.zip fs := by
          rw [List.mem_iff_getElem]
          exact ⟨k, by simp [hlen, hk], by simp⟩
        have hok := of_decide_eq_true (hall _ hmem_orig)
        exact decide_eq_true (acc.idxs_ok _ ⟨Γ, (fs[k]'hk) :: Δ⟩ hok)
      have hv' : (AC0ModPFregeStep.andR (idxs.map fun j => acc.idxs.getD j 0)
          (fs.map ac02ToModP) (Γ.map ac02ToModP) (Δ.map ac02ToModP)).isValid hp0 cnf
          (ac0ModPRun hp0 [] acc.steps) = true := by
        dsimp only [AC0ModPFregeStep.isValid]
        simp only [List.length_map, hlen, decide_true, Bool.true_and]
        exact hzip
      have hseq : (AC0ModPFregeStep.andR (p := p) (idxs.map fun j => acc.idxs.getD j 0)
          (fs.map ac02ToModP) (Γ.map ac02ToModP) (Δ.map ac02ToModP)).sequent hp0 =
          ac0SeqToModPCore ⟨Γ, .andList fs :: Δ⟩ := by
        simp [AC0ModPFregeStep.sequent, ac0SeqToModPCore, ac02ToModP]
      let r := pushSingleModPStep acc ⟨Γ, .andList fs :: Δ⟩
        (.andR (idxs.map fun j => acc.idxs.getD j 0)
          (fs.map ac02ToModP) (Γ.map ac02ToModP) (Δ.map ac02ToModP)) hv' hseq
        (by rw [hseq, hs_ds.1]; exact le_trans hs_prop.1 (by omega))
      exact ⟨r.1, by rw [r.2, hseq, hs_ds.2]; exact Nat.add_le_add_left hcost_ge _⟩
  | orL idxs fs Γ Δ =>
      dsimp only [AC0CountFregeStep.sequent] at hs_ds hs_prop hcost_ge
      dsimp only [AC0CountFregeStep.isValid, AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true] at hv
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1.1.1
      have hall := List.all_eq_true.mp hv.2
      have hzip : (((idxs.map fun j => acc.idxs.getD j 0).zip (fs.map (ac02ToModP (p := p)))).all
          fun pr => decide (ac0ModPGet (ac0ModPRun hp0 [] acc.steps) pr.1 =
            some ⟨pr.2 :: Γ.map ac02ToModP, Δ.map ac02ToModP⟩)) = true := by
        rw [List.all_eq_true]
        intro pr hpr
        obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp hpr
        simp only [List.length_zip, List.length_map, hlen, min_self] at hk
        have hpr_eq : pr = (acc.idxs.getD (idxs[k]'(by omega)) 0, ac02ToModP (fs[k]'hk)) := by
          rw [← hgetk]; simp
        rw [hpr_eq]
        have hmem_orig : (idxs[k]'(by omega), fs[k]'hk) ∈ idxs.zip fs := by
          rw [List.mem_iff_getElem]
          exact ⟨k, by simp [hlen, hk], by simp⟩
        have hok := of_decide_eq_true (hall _ hmem_orig)
        exact decide_eq_true (acc.idxs_ok _ ⟨(fs[k]'hk) :: Γ, Δ⟩ hok)
      have hv' : (AC0ModPFregeStep.orL (idxs.map fun j => acc.idxs.getD j 0)
          (fs.map ac02ToModP) (Γ.map ac02ToModP) (Δ.map ac02ToModP)).isValid hp0 cnf
          (ac0ModPRun hp0 [] acc.steps) = true := by
        dsimp only [AC0ModPFregeStep.isValid]
        simp only [List.length_map, hlen, decide_true, Bool.true_and]
        exact hzip
      have hseq : (AC0ModPFregeStep.orL (p := p) (idxs.map fun j => acc.idxs.getD j 0)
          (fs.map ac02ToModP) (Γ.map ac02ToModP) (Δ.map ac02ToModP)).sequent hp0 =
          ac0SeqToModPCore ⟨.orList fs :: Γ, Δ⟩ := by
        simp [AC0ModPFregeStep.sequent, ac0SeqToModPCore, ac02ToModP]
      let r := pushSingleModPStep acc ⟨.orList fs :: Γ, Δ⟩
        (.orL (idxs.map fun j => acc.idxs.getD j 0)
          (fs.map ac02ToModP) (Γ.map ac02ToModP) (Δ.map ac02ToModP)) hv' hseq
        (by rw [hseq, hs_ds.1]; exact le_trans hs_prop.1 (by omega))
      exact ⟨r.1, by rw [r.2, hseq, hs_ds.2]; exact Nat.add_le_add_left hcost_ge _⟩
  | orR i k fs Γ Δ =>
      dsimp only [AC0CountFregeStep.sequent] at hs_ds hs_prop hcost_ge
      dsimp only [AC0CountFregeStep.isValid, AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have hk : k < fs.length := hv.1.1
      have hi' := acc.idxs_ok i ⟨Γ, fs.getD k (.const false) :: Δ⟩ hv.2
      have hgetD : (fs.map (ac02ToModP (p := p))).getD k (.const false) =
          ac02ToModP (fs.getD k (.const false)) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hk]), List.getElem?_eq_getElem hk,
          Option.getD_some, Option.getD_some, List.getElem_map]
      have hv' : (AC0ModPFregeStep.orR (acc.idxs.getD i 0) k (fs.map ac02ToModP)
          (Γ.map ac02ToModP) (Δ.map ac02ToModP)).isValid hp0 cnf
          (ac0ModPRun hp0 [] acc.steps) = true := by
        dsimp only [AC0ModPFregeStep.isValid]; rw [hi', hgetD]; simp [ac0SeqToModPCore, hk]
      have hseq : (AC0ModPFregeStep.orR (p := p) (acc.idxs.getD i 0) k (fs.map ac02ToModP)
          (Γ.map ac02ToModP) (Δ.map ac02ToModP)).sequent hp0 =
          ac0SeqToModPCore ⟨Γ, .orList fs :: Δ⟩ := by
        simp [AC0ModPFregeStep.sequent, ac0SeqToModPCore, ac02ToModP]
      let r := pushSingleModPStep acc ⟨Γ, .orList fs :: Δ⟩
        (.orR (acc.idxs.getD i 0) k (fs.map ac02ToModP) (Γ.map ac02ToModP) (Δ.map ac02ToModP))
        hv' hseq (by rw [hseq, hs_ds.1]; exact le_trans hs_prop.1 (by omega))
      exact ⟨r.1, by rw [r.2, hseq, hs_ds.2]; exact Nat.add_le_add_left hcost_ge _⟩

private def compileCountStepsToModP {p n d : Nat} (hp : 2 ≤ p) (cnf : CNF n)
    (steps : List (AC0CountFregeStep p n)) :
    ∀ (srcPrev : List (AC0Sequent n))
      (acc : ModPSimAcc p n (d + 2) (by omega) cnf srcPrev),
      ac0CountFregeStepsValid cnf srcPrev steps = true →
      (∀ s ∈ steps, s.sequent.depth ≤ d ∧ s.sequent.hasNoXor = true) →
      { acc' : ModPSimAcc p n (d + 2) (by omega) cnf (ac0CountFregeRun srcPrev steps) //
        (ac0ModPRun (by omega) [] acc'.steps).foldl (fun a S => a + S.size) 0 ≤
          (ac0ModPRun (by omega) [] acc.steps).foldl (fun a S => a + S.size) 0 +
            (steps.map AC0CountFregeStep.sequent).foldl
              (fun a S => a + (countAxCoeff * (p + 2) ^ 14) * (S.size + 2) ^ 17) 0 } :=
  match steps with
  | [] => fun _ acc _ _ => ⟨acc, by simp⟩
  | s :: rest => fun srcPrev acc hv hprops => by
      simp only [ac0CountFregeStepsValid, Bool.and_eq_true] at hv
      let stepAcc := compileSingleCountStep hp cnf srcPrev acc s hv.1
        (hprops s List.mem_cons_self)
      let ih := compileCountStepsToModP hp cnf rest (srcPrev ++ [s.sequent]) stepAcc.1 hv.2
        (fun t ht => hprops t (List.mem_cons_of_mem _ ht))
      refine ⟨ih.1, ?_⟩
      have hfold_cons : ∀ (xs : List (AC0Sequent n)) (x : AC0Sequent n) (f : AC0Sequent n → Nat),
          (x :: xs).foldl (fun a S => a + f S) 0 = f x + xs.foldl (fun a S => a + f S) 0 := by
        intro xs x f
        simp only [List.foldl_cons, Nat.zero_add]
        have aux : ∀ (l : List (AC0Sequent n)) (init : Nat),
            l.foldl (fun a S => a + f S) init = init + l.foldl (fun a S => a + f S) 0 := by
          intro l
          induction l with
          | nil => intro init; simp
          | cons y ys ihy =>
              intro init
              simp only [List.foldl_cons, Nat.zero_add]
              rw [ihy (init + f y), ihy (f y), Nat.add_assoc]
        exact aux xs (f x)
      rw [List.map_cons, hfold_cons]
      have h1 := ih.2
      have h2 := stepAcc.2
      omega

private theorem foldl_poly_sum_le_pow {n : Nat} (C : Nat) :
    ∀ (l : List (AC0Sequent n)) (init : Nat),
      l.foldl (fun a S => a + C * (S.size + 2) ^ 17) init ≤
        init + C * (l.foldl (fun a S => a + S.size) 0 + 2 * l.length + 2) ^ 17 := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons S rest ih =>
      intro init
      have hshift : ∀ (xs : List (AC0Sequent n)) (a : Nat) (f : AC0Sequent n → Nat),
          xs.foldl (fun acc X => acc + f X) a = a + xs.foldl (fun acc X => acc + f X) 0 := by
        intro xs
        induction xs with
        | nil => intro a _; simp
        | cons x xs ihx =>
            intro a f; simp only [List.foldl_cons, Nat.zero_add]
            rw [ihx (a + f x) f, ihx (f x) f, Nat.add_assoc]
      simp only [List.foldl_cons, List.length_cons, Nat.zero_add]
      rw [hshift rest (init + C * (S.size + 2) ^ 17), hshift rest S.size]
      have hrec := ih 0
      rw [Nat.zero_add] at hrec
      have hpow_add : ∀ a b : Nat, a ^ 17 + b ^ 17 ≤ (a + b) ^ 17 := by
        intro a b
        have haux : ∀ k : Nat, 1 ≤ k → a ^ k + b ^ k ≤ (a + b) ^ k := by
          intro k
          induction k with
          | zero => intro h; omega
          | succ m ihm =>
              intro _
              cases m with
              | zero => simp
              | succ m' =>
                  have h1 := ihm (by omega)
                  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
                  have ha := Nat.mul_le_mul_right a (Nat.pow_le_pow_left (by omega : a ≤ a + b) (m' + 1))
                  have hb := Nat.mul_le_mul_right b (Nat.pow_le_pow_left (by omega : b ≤ a + b) (m' + 1))
                  have hdist : (a + b) ^ (m' + 1) * (a + b) =
                      (a + b) ^ (m' + 1) * a + (a + b) ^ (m' + 1) * b := Nat.mul_add _ _ _
                  exact le_trans (Nat.add_le_add ha hb) (le_of_eq hdist.symm)
        exact haux 17 (by decide)
      have h1 := hpow_add (S.size + 2) (rest.foldl (fun a X => a + X.size) 0 + 2 * rest.length + 2)
      have h2 : (S.size + 2) + (rest.foldl (fun a X => a + X.size) 0 + 2 * rest.length + 2) ≤
          S.size + rest.foldl (fun a X => a + X.size) 0 + 2 * (rest.length + 1) + 2 := by omega
      have h3 := le_trans h1 (Nat.pow_le_pow_left h2 17)
      have h4 := Nat.mul_le_mul_left C h3
      rw [Nat.mul_add] at h4
      omega

private theorem foldl_sum_len_le_ac0 {n : Nat} :
    ∀ (l : List (AC0Sequent n)) (init : Nat),
      init + l.length ≤ l.foldl (fun acc S => acc + S.size) init
  | [], init => by simp
  | S :: rest, init => by
      simp only [List.foldl_cons, List.length_cons]
      have h1 : 1 ≤ S.size := by dsimp only [AC0Sequent.size]; omega
      have h2 := foldl_sum_len_le_ac0 rest (init + S.size)
      omega

private theorem foldl_max_mem_le_ac0 {n : Nat} :
    ∀ (l : List (AC0Sequent n)) (init D : Nat),
      l.foldl (fun acc S => max acc S.depth) init ≤ D →
      ∀ S ∈ l, S.depth ≤ D
  | [], _, _, _, _, h => by cases h
  | S :: rest, init, D, hfold, T, hT => by
      dsimp only [List.foldl_cons] at hfold
      have hge : ∀ (xs : List (AC0Sequent n)) (a : Nat),
          a ≤ xs.foldl (fun acc X => max acc X.depth) a := by
        intro xs
        induction xs with
        | nil => intro a; exact Nat.le_refl a
        | cons X xs ih =>
            intro a; dsimp only [List.foldl_cons]
            exact le_trans (Nat.le_max_left _ _) (ih (max a X.depth))
      have hmax : max init S.depth ≤ D := le_trans (hge rest _) hfold
      rcases List.mem_cons.mp hT with rfl | hrest
      · exact le_trans (Nat.le_max_right _ _) hmax
      · exact foldl_max_mem_le_ac0 rest (max init S.depth) D hfold T hrest

/-- **Unconditional Upward `p`-Simulation `AC⁰_d-Frege + Count_p ≤_p AC⁰[p]-Frege`:**
for every modulus `p ≥ 2` and depth `d : Nat`, depth-`(d + 2)` `AC⁰[p]`-Frege polynomially
simulates `AC⁰_d-Frege + Count_p`. -/
theorem ac0ModPFrege_p_simulates_ac0CountFrege (p d : Nat) (hp : 2 ≤ p) :
    PSimulates (ac0ModPFregeSystem p (d + 2) (by omega)) (ac0CountFregeSystem p d) := by
  have hp0 : 0 < p := by omega
  let C : Nat := countAxCoeff * (p + 2) ^ 14
  refine ⟨3 ^ 17 * C + 2, 17, fun {n cnf} π => ?_⟩
  have hprops : ∀ s ∈ π.steps, s.sequent.depth ≤ d ∧ s.sequent.hasNoXor = true := by
    intro s hs
    have hmem : s.sequent ∈ ac0CountFregeRun [] π.steps := by
      rw [ac0CountFregeRun_eq_append_map, List.nil_append]
      exact List.mem_map.mpr ⟨s, hs, rfl⟩
    exact ⟨foldl_max_mem_le_ac0 _ 0 d π.depth_le _ hmem,
      (List.all_eq_true.mp π.no_xor) _ hmem⟩
  let acc0 : ModPSimAcc p n (d + 2) hp0 cnf [] :=
    { steps := []
      valid := rfl
      depth_le := Nat.zero_le _
      idxs := []
      idxs_len := rfl
      idxs_ok := fun _ _ h => by cases h }
  let res := compileCountStepsToModP (d := d) hp cnf π.steps [] acc0 π.valid hprops
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let runSrc := ac0CountFregeRun [] π.steps
  have hlt : π.steps.length - 1 < runSrc.length := by
    dsimp only [runSrc]; rw [ac0CountFregeRun_length, List.length_nil, Nat.zero_add]; omega
  have hlast_src : runSrc[π.steps.length - 1]? = some ⟨[], []⟩ := by
    have h := π.last_eq
    change runSrc.getD (π.steps.length - 1) ⟨[], []⟩ = ⟨[], []⟩ at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h
    rw [List.getElem?_eq_getElem hlt, h]
  have hbot_get := res.1.idxs_ok (π.steps.length - 1) ⟨[], []⟩ hlast_src
  let idxBot := res.1.idxs.getD (π.steps.length - 1) 0
  let finalStep : AC0ModPFregeStep p n := .struct idxBot [] []
  have hfinal_v : finalStep.isValid hp0 cnf (ac0ModPRun hp0 [] res.1.steps) = true := by
    dsimp only [finalStep, AC0ModPFregeStep.isValid, idxBot]
    rw [hbot_get]; rfl
  let stepsFinal := res.1.steps ++ [finalStep]
  have hrun_fin : ac0ModPRun hp0 [] stepsFinal = ac0ModPRun hp0 [] res.1.steps ++ [⟨[], []⟩] := by
    dsimp only [stepsFinal, finalStep]; rw [ac0ModPRun_append]; rfl
  let πM : AC0ModPFregeRefutation p hp0 cnf (d + 2) :=
    { steps := stepsFinal
      valid := ac0ModPStepsValid_push_one hp0 cnf res.1.steps finalStep res.1.valid hfinal_v
      nonempty := by intro h; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) h
      last_eq := by
        rw [hrun_fin]
        have hlen : stepsFinal.length - 1 = (ac0ModPRun hp0 [] res.1.steps).length := by
          dsimp only [stepsFinal]
          rw [ac0ModPRun_length, List.length_append, List.length_singleton, List.length_nil,
            Nat.zero_add]
          omega
        rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self]
        rfl
      depth_le := by
        rw [hrun_fin]
        exact foldl_max_append_modP _ _ (d + 2) res.1.depth_le fun S hS => by
          rcases List.mem_singleton.mp hS with rfl; exact Nat.zero_le _ }
  refine ⟨πM, ?_⟩
  show πM.symbolSize ≤ (3 ^ 17 * C + 2) * (π.symbolSize + cnfSize cnf + n + 2) ^ 17
  have hsz_fin : πM.symbolSize =
      (ac0ModPRun hp0 [] res.1.steps).foldl (fun a S => a + S.size) 0 + 2 := by
    dsimp only [πM, AC0ModPFregeDerivation.symbolSize]
    rw [hrun_fin, foldl_sum_append_modP]
    simp [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
  have hbd1 : (ac0ModPRun hp0 [] res.1.steps).foldl (fun a S => a + S.size) 0 ≤
      C * ((π.steps.map AC0CountFregeStep.sequent).foldl (fun a S => a + S.size) 0 +
        2 * (π.steps.map AC0CountFregeStep.sequent).length + 2) ^ 17 := by
    have h0 := res.2
    dsimp only [acc0, ac0ModPRun] at h0
    simp only [List.foldl_nil, Nat.zero_add] at h0
    exact le_trans h0 (by simpa [C] using foldl_poly_sum_le_pow C (π.steps.map AC0CountFregeStep.sequent) 0)
  have hrun_src : π.steps.map AC0CountFregeStep.sequent = ac0CountFregeRun [] π.steps := by
    rw [ac0CountFregeRun_eq_append_map, List.nil_append]
  have hlen_le : (ac0CountFregeRun [] π.steps).length ≤ π.symbolSize := by
    have h := foldl_sum_len_le_ac0 (ac0CountFregeRun [] π.steps) 0
    rw [Nat.zero_add] at h
    dsimp only [AC0CountFregeDerivation.symbolSize]; omega
  have hbase : (π.steps.map AC0CountFregeStep.sequent).foldl (fun a S => a + S.size) 0 +
      2 * (π.steps.map AC0CountFregeStep.sequent).length + 2 ≤
      3 * (π.symbolSize + cnfSize cnf + n + 2) := by
    rw [hrun_src]
    dsimp only [AC0CountFregeDerivation.symbolSize] at hlen_le ⊢
    omega
  have hpow17 := Nat.pow_le_pow_left hbase 17
  rw [mul_pow] at hpow17
  have hbd2 := le_trans hbd1 (Nat.mul_le_mul_left C hpow17)
  have hpos17 : 1 ≤ (π.symbolSize + cnfSize cnf + n + 2) ^ 17 := Nat.pow_pos (by omega)
  have hrew : C * (3 ^ 17 * (π.symbolSize + cnfSize cnf + n + 2) ^ 17) =
      (3 ^ 17 * C) * (π.symbolSize + cnfSize cnf + n + 2) ^ 17 := by
    rw [← Nat.mul_assoc, Nat.mul_comm C (3 ^ 17)]
  rw [hsz_fin]
  rw [hrew] at hbd2
  have hdist : (3 ^ 17 * C + 2) * (π.symbolSize + cnfSize cnf + n + 2) ^ 17 =
      (3 ^ 17 * C) * (π.symbolSize + cnfSize cnf + n + 2) ^ 17 +
      2 * (π.symbolSize + cnfSize cnf + n + 2) ^ 17 := Nat.add_mul _ _ _
  omega

/-! ## Section 3: Unconditional Strict First Separation `AC⁰_d-Frege ⊊_p AC⁰_d-Frege + Count_p` -/

mutual
  private theorem substAC02_var_id {n : Nat} : ∀ φ : AC02Formula n, substAC02 AC02Formula.var φ = φ
    | .var _ => rfl
    | .const _ => rfl
    | .neg ψ => by dsimp only [substAC02]; rw [substAC02_var_id ψ]
    | .andList fs => by dsimp only [substAC02]; rw [substAC02_substList_var_id fs]
    | .orList fs => by dsimp only [substAC02]; rw [substAC02_substList_var_id fs]
    | .xorList fs => by dsimp only [substAC02]; rw [substAC02_substList_var_id fs]

  private theorem substAC02_substList_var_id {n : Nat} :
      ∀ fs : List (AC02Formula n), substAC02.substList AC02Formula.var fs = fs
    | [] => rfl
    | f :: rest => by
        dsimp only [substAC02.substList]
        rw [substAC02_var_id f, substAC02_substList_var_id rest]
end

private def elimClausesSteps {p n : Nat} :
    (curIdx : Nat) → (cs : List (Clause n)) → List (AC0CountFregeStep p n)
  | _, [] => []
  | curIdx, c :: rest =>
      [.hyp c,
       .struct (curIdx + 1) (rest.map clauseToAC02) [clauseToAC02 c],
       .cut (curIdx + 2) curIdx (clauseToAC02 c) (rest.map clauseToAC02) []] ++
      elimClausesSteps (curIdx + 3) rest

private theorem elimClausesSteps_len {p n : Nat} :
    ∀ (curIdx : Nat) (cs : List (Clause n)),
      (elimClausesSteps (p := p) curIdx cs).length = 3 * cs.length
  | _, [] => rfl
  | curIdx, _ :: rest => by
      simp only [elimClausesSteps, List.length_append, List.length_cons, List.length_nil,
        elimClausesSteps_len (curIdx + 3) rest]
      omega

private theorem ac0CountFregeStepsValid_append_loc {p n : Nat} (cnf : CNF n)
    (prev : List (AC0Sequent n)) (s₁ s₂ : List (AC0CountFregeStep p n)) :
    ac0CountFregeStepsValid cnf prev (s₁ ++ s₂) =
      (ac0CountFregeStepsValid cnf prev s₁ &&
        ac0CountFregeStepsValid cnf (ac0CountFregeRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [ac0CountFregeStepsValid, ac0CountFregeRun]
  | cons s rest ih =>
      simp only [List.cons_append, ac0CountFregeStepsValid, ac0CountFregeRun, ih, Bool.and_assoc]

private theorem clauseList_hasNoXor_and_depth {n : Nat} :
    ∀ cs : List (Clause n),
      (cs.map clauseToAC02).all AC02Formula.hasNoXor = true ∧
      AC02Formula.depth.maxDepth (cs.map clauseToAC02) ≤ 1
  | [] => ⟨rfl, Nat.zero_le 1⟩
  | c :: rest => by
      have ih := clauseList_hasNoXor_and_depth rest
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.all_cons, Bool.and_eq_true]
        exact ⟨clauseToAC02_hasNoXor_core c, ih.1⟩
      · simp only [List.map_cons, AC02Formula.depth.maxDepth]
        have hc := clauseToAC02_depth c
        omega

private theorem elimClausesSteps_spec {p n : Nat} (cnf : CNF n) :
    ∀ (cs : List (Clause n)) (prev : List (AC0Sequent n)) (curIdx : Nat),
      curIdx + 1 = prev.length →
      prev[curIdx]? = some ⟨cs.map clauseToAC02, []⟩ →
      (∀ c ∈ cs, c ∈ cnf) →
      ac0CountFregeStepsValid cnf prev (elimClausesSteps (p := p) curIdx cs) = true ∧
      (ac0CountFregeRun prev (elimClausesSteps (p := p) curIdx cs)).getD
        (prev.length + 3 * cs.length - 1) ⟨[], []⟩ = ⟨[], []⟩ ∧
      (∀ st ∈ elimClausesSteps (p := p) curIdx cs,
        st.sequent.depth ≤ 2 ∧ st.sequent.hasNoXor = true) ∧
      (∀ st ∈ elimClausesSteps (p := p) curIdx cs,
        st.sequent.size ≤ AC02Formula.size.sumSize (cs.map clauseToAC02) + 2)
  | [], prev, curIdx, hlen, hget, _ => by
      refine ⟨rfl, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
      simp only [elimClausesSteps, ac0CountFregeRun, List.length_nil, Nat.mul_zero, Nat.add_zero]
      have hidx : prev.length - 1 = curIdx := by omega
      rw [hidx, List.getD_eq_getElem?_getD, hget]; rfl
  | c :: rest, prev, curIdx, hlen, hget, hmem => by
      have hc : c ∈ cnf := hmem c List.mem_cons_self
      have hrest_props := clauseList_hasNoXor_and_depth rest
      have hc_nx : (clauseToAC02 c).hasNoXor = true := clauseToAC02_hasNoXor_core c
      let s1 : AC0CountFregeStep p n := .hyp c
      let s2 : AC0CountFregeStep p n := .struct (curIdx + 1) (rest.map clauseToAC02) [clauseToAC02 c]
      let s3 : AC0CountFregeStep p n := .cut (curIdx + 2) curIdx (clauseToAC02 c) (rest.map clauseToAC02) []
      let pref := [s1, s2, s3]
      let prev1 := prev ++ [s1.sequent]
      let prev2 := prev1 ++ [s2.sequent]
      let prev3 := prev2 ++ [s3.sequent]
      have hget1 : prev1[curIdx + 1]? = some ⟨[], [clauseToAC02 c]⟩ := by
        dsimp only [prev1, s1]
        rw [hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hget2_cur : prev2[curIdx]? = some ⟨clauseToAC02 c :: rest.map clauseToAC02, []⟩ := by
        dsimp only [prev2, prev1]
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega)]
        exact hget
      have hget2_s2 : prev2[curIdx + 2]? = some ⟨rest.map clauseToAC02, [clauseToAC02 c]⟩ := by
        dsimp only [prev2, prev1, s2]
        have hlen1 : prev1.length = curIdx + 2 := by simp [prev1]; omega
        rw [← hlen1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hpref_v : ac0CountFregeStepsValid cnf prev pref = true := by
        dsimp only [pref, ac0CountFregeStepsValid]
        simp only [Bool.and_eq_true, Bool.and_true]
        refine ⟨decide_eq_true hc, ?_, ?_⟩
        · dsimp only [s2, AC0CountFregeStep.isValid, AC0FregeStep.isValid]
          rw [show prev ++ [s1.sequent] = prev1 from rfl, hget1]
          simp [listSubsetBool, hrest_props.1, hc_nx]
        · dsimp only [s3, AC0CountFregeStep.isValid, AC0FregeStep.isValid]
          rw [show (prev ++ [s1.sequent]) ++ [s2.sequent] = prev2 from rfl, hget2_s2, hget2_cur]
          simp
      have hlen3 : (curIdx + 3) + 1 = prev3.length := by simp [prev3, prev2, prev1]; omega
      have hget3 : prev3[curIdx + 3]? = some ⟨rest.map clauseToAC02, []⟩ := by
        dsimp only [prev3, prev2, prev1, s3]
        have hlen2 : prev2.length = curIdx + 3 := by simp [prev2, prev1]; omega
        rw [← hlen2, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have ih := elimClausesSteps_spec (p := p) cnf rest prev3 (curIdx + 3) hlen3 hget3
        (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))
      have hrun_pref : ac0CountFregeRun prev pref = prev3 := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [elimClausesSteps]
        rw [ac0CountFregeStepsValid_append_loc, hrun_pref, Bool.and_eq_true]
        exact ⟨hpref_v, ih.1⟩
      · dsimp only [elimClausesSteps]
        rw [ac0CountFregeRun_append, hrun_pref]
        have hidx_eq : prev.length + 3 * (c :: rest).length - 1 = prev3.length + 3 * rest.length - 1 := by
          simp [prev3, prev2, prev1]; omega
        rw [hidx_eq]; exact ih.2.1
      · intro st hst
        rcases List.mem_append.mp hst with h1 | h2
        · have hc_d : (clauseToAC02 c).depth = 1 := clauseToAC02_depth c
          rcases List.mem_cons.mp h1 with rfl | h1'
          · refine ⟨?_, ?_⟩
            · dsimp only [s1, AC0CountFregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
              rw [hc_d]; omega
            · simp [s1, AC0CountFregeStep.sequent, AC0Sequent.hasNoXor, hc_nx]
          · rcases List.mem_cons.mp h1' with rfl | h1''
            · refine ⟨?_, ?_⟩
              · dsimp only [s2, AC0CountFregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                rw [hc_d]; have := hrest_props.2; omega
              · simp [s2, AC0CountFregeStep.sequent, AC0Sequent.hasNoXor, hc_nx, hrest_props.1]
            · rcases List.mem_singleton.mp h1'' with rfl
              refine ⟨?_, ?_⟩
              · dsimp only [s3, AC0CountFregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                have := hrest_props.2; omega
              · simp [s3, AC0CountFregeStep.sequent, AC0Sequent.hasNoXor, hrest_props.1]
        · exact ih.2.2.1 st h2
      · intro st hst
        rcases List.mem_append.mp hst with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · simp only [s1, AC0CountFregeStep.sequent, AC0Sequent.size, List.map_cons,
              AC02Formula.size.sumSize]; omega
          · rcases List.mem_cons.mp h1' with rfl | h1''
            · simp only [s2, AC0CountFregeStep.sequent, AC0Sequent.size, List.map_cons,
                AC02Formula.size.sumSize]; omega
            · rcases List.mem_singleton.mp h1'' with rfl
              simp only [s3, AC0CountFregeStep.sequent, AC0Sequent.size, List.map_cons,
                AC02Formula.size.sumSize]; omega
        · have hsub := ih.2.2.2 st h2
          simp only [List.map_cons, AC02Formula.size.sumSize]
          omega

private theorem sumSize_clauseToAC02_le_cnfSize {n : Nat} :
    ∀ cs : CNF n, AC02Formula.size.sumSize (cs.map clauseToAC02) ≤ 3 * cnfSize cs + cs.length
  | [] => Nat.zero_le _
  | c :: rest => by
      have ih := sumSize_clauseToAC02_le_cnfSize rest
      have hcl : (clauseToAC02 c).size ≤ 2 * c.length + 1 := by
        dsimp only [clauseToAC02, AC02Formula.size]
        have aux : ∀ ls : Clause n, AC02Formula.size.sumSize (ls.map litToAC02) ≤ 2 * ls.length := by
          intro ls
          induction ls with
          | nil => simp [AC02Formula.size.sumSize]
          | cons l ts ihl =>
              simp only [List.map_cons, AC02Formula.size.sumSize, List.length_cons]
              have hl : (litToAC02 l).size ≤ 2 := by
                dsimp only [litToAC02]; cases l.sign <;> simp [AC02Formula.size]
              omega
        have := aux c; omega
      simp only [List.map_cons, AC02Formula.size.sumSize, List.length_cons, cnfSize, List.foldl_cons]
      omega

/-- **Constructive Polynomial-Size Depth-`d` (`2 ≤ d`) `AC⁰_d-Frege + Count_p` Refutation of
`countCNF S`:** invokes a single `.countAx S hndiv AC02Formula.var` step and cuts out all clauses
of `countCNF S` against `.hyp c`, achieving symbol size `≤ (3 * |countCNF S| + 1) * (4 * cnfSize + 3) + 1`. -/
def countCNF_ac0CountFrege_poly_refutation {p d : Nat} (hd : 2 ≤ d)
    (S : UniformCountSpec p) (hndiv : ¬ (p ∣ S.numV)) :
    { π : AC0CountFregeRefutation p (countCNF S) d //
      π.symbolSize ≤ (3 * (countCNF S).length + 1) * (4 * cnfSize (countCNF S) + 3) + 1 } := by
  let axStep : AC0CountFregeStep p S.numE := .countAx S hndiv AC02Formula.var
  have hax_seq : axStep.sequent = ⟨(countCNF S).map clauseToAC02, []⟩ := by
    dsimp only [axStep, AC0CountFregeStep.sequent, countAxiomSequent]
    congr 1
    refine List.map_congr_left fun c _ => substAC02_var_id (clauseToAC02 c)
  have hax_v : axStep.isValid (countCNF S) [] = true := by
    dsimp only [axStep, AC0CountFregeStep.isValid]
    rw [List.all_eq_true]; intro e _; rfl
  let tail := elimClausesSteps (p := p) 0 (countCNF S)
  have hspec := elimClausesSteps_spec (p := p) (countCNF S) (countCNF S) [axStep.sequent] 0 rfl
    (by simp [hax_seq]) (fun _ h => h)
  let allSteps := axStep :: tail
  have hcl_props := clauseList_hasNoXor_and_depth (countCNF S)
  have hall_d_nx : ∀ st ∈ allSteps, st.sequent.depth ≤ d ∧ st.sequent.hasNoXor = true := by
    intro st hst
    rcases List.mem_cons.mp hst with rfl | hrest
    · rw [hax_seq]
      refine ⟨?_, ?_⟩
      · dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
        have := hcl_props.2; omega
      · simp [AC0Sequent.hasNoXor, hcl_props.1]
    · have h := hspec.2.2.1 st hrest
      exact ⟨le_trans h.1 hd, h.2⟩
  let π : AC0CountFregeRefutation p (countCNF S) d :=
    { steps := allSteps
      valid := by
        dsimp only [allSteps, ac0CountFregeStepsValid]
        rw [Bool.and_eq_true]
        exact ⟨hax_v, hspec.1⟩
      nonempty := List.cons_ne_nil _ _
      last_eq := by
        simp only [allSteps, ac0CountFregeRun, List.length_cons, tail, elimClausesSteps_len]
        have hidx : 3 * (countCNF S).length + 1 - 1 =
            ([axStep.sequent] : List _).length + 3 * (countCNF S).length - 1 := by simp
        rw [hidx]; exact hspec.2.1
      depth_le := by
        rw [ac0CountFregeRun_eq_append_map, List.nil_append]
        have aux : ∀ (l : List (AC0Sequent S.numE)) (init : Nat),
            init ≤ d → (∀ T ∈ l, T.depth ≤ d) → l.foldl (fun a T => max a T.depth) init ≤ d := by
          intro l
          induction l with
          | nil => intro init hi _; exact hi
          | cons T ts iht =>
              intro init hi hm
              exact iht (max init T.depth) (Nat.max_le.mpr ⟨hi, hm T List.mem_cons_self⟩)
                fun U hU => hm U (List.mem_cons_of_mem _ hU)
        refine aux _ 0 (Nat.zero_le d) fun T hT => ?_
        obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hT
        exact (hall_d_nx st hst).1
      no_xor := by
        rw [ac0CountFregeRun_eq_append_map, List.nil_append, List.all_eq_true]
        intro T hT
        obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hT
        exact (hall_d_nx st hst).2 }
  refine ⟨π, ?_⟩
  have hsum_bd : AC02Formula.size.sumSize ((countCNF S).map clauseToAC02) + 2 ≤
      4 * cnfSize (countCNF S) + 3 := by
    have h1 := sumSize_clauseToAC02_le_cnfSize (countCNF S)
    have hlen_le : (countCNF S).length ≤ cnfSize (countCNF S) := by
      have aux : ∀ cs : CNF S.numE, cs.length ≤ cnfSize cs := by
        intro cs
        induction cs with
        | nil => simp [cnfSize]
        | cons _ ts iha => simp [cnfSize]; omega
      exact aux (countCNF S)
    omega
  have hall_sz : ∀ st ∈ allSteps, st.sequent.size ≤ 4 * cnfSize (countCNF S) + 3 := by
    intro st hst
    rcases List.mem_cons.mp hst with rfl | hrest
    · rw [hax_seq]
      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega
    · exact le_trans (hspec.2.2.2 st hrest) hsum_bd
  dsimp only [π, AC0CountFregeDerivation.symbolSize]
  rw [ac0CountFregeRun_eq_append_map, List.nil_append]
  have aux : ∀ (l : List (AC0CountFregeStep p S.numE)) (init : Nat),
      (∀ st ∈ l, st.sequent.size ≤ 4 * cnfSize (countCNF S) + 3) →
      (l.map AC0CountFregeStep.sequent).foldl (fun a T => a + T.size) init ≤
        init + l.length * (4 * cnfSize (countCNF S) + 3) := by
    intro l
    induction l with
    | nil => intro init _; simp
    | cons st rest ih =>
        intro init hm
        simp only [List.map_cons, List.foldl_cons, List.length_cons]
        have hs := hm st List.mem_cons_self
        have hr := ih (init + st.sequent.size) fun t ht => hm t (List.mem_cons_of_mem _ ht)
        rw [Nat.succ_mul]; omega
  have hfin := aux allSteps 0 hall_sz
  have hlen_all : allSteps.length = 3 * (countCNF S).length + 1 := by
    dsimp only [allSteps, tail]; rw [List.length_cons, elimClausesSteps_len]
  rw [hlen_all, Nat.zero_add] at hfin
  omega

/-- **Unconditional Strict First Separation `AC⁰_d-Frege ⊊_p AC⁰_d-Frege + Count_p` (`∀ p ≥ 2, d ≥ 2`):**
for every modulus `p ≥ 2` and depth `d ≥ 2`, `ac0CountFregeSystem p d` strictly `p`-dominates
`ac0PKFregeSystem d`, `ac0FregeSystem d`, and `dagResSystem`; moreover no fixed depth `d₀` of pure
`AC⁰`-Frege can `p`-simulate `ac0CountFregeSystem p d`. -/
theorem ac0CountFrege_strictly_p_dominates_ac0Frege (p d : Nat) (hp : 2 ≤ p) (hd : 2 ≤ d) :
    StrictPSimulates (ac0CountFregeSystem p d) (ac0PKFregeSystem d) ∧
    StrictPSimulates (ac0CountFregeSystem p d) (ac0FregeSystem d) ∧
    StrictPSimulates (ac0CountFregeSystem p d) dagResSystem ∧
    (∀ d₀ : Nat, ¬ PSimulates (ac0PKFregeSystem d₀) (ac0CountFregeSystem p d)) := by
  have hno_sim : ∀ d₀ : Nat, ¬ PSimulates (ac0PKFregeSystem d₀) (ac0CountFregeSystem p d) := by
    intro d₀ ⟨c, k, hsim⟩
    let C_tot := c * 20 ^ k + 1
    let K_tot := 2 * k
    obtain ⟨n, hn1, hlb⟩ := countCompleteCNF_ac0Frege_superpoly_lower_bound p d₀ K_tot C_tot hp
    have hndiv : ¬ (p ∣ p * n + 1) := by
      intro hdvd
      have h1 : p ∣ 1 := (Nat.dvd_add_right ⟨n, rfl⟩).mp hdvd
      exact absurd (Nat.le_of_dvd Nat.one_pos h1) (by omega)
    let cnf := countCompleteCNF p (p * n + 1)
    let ⟨πc, hπc⟩ := countCNF_ac0CountFrege_poly_refutation (p := p) (d := d) hd
      (completeCountSpec p (p * n + 1)) hndiv
    obtain ⟨π0, hπ0⟩ := hsim (n := (combLists p (p * n + 1)).length) (cnf := cnf) πc
    let S_p := (combLists p (p * n + 1)).length + cnfSize cnf + p * n + 10
    have hlen_le : cnf.length ≤ cnfSize cnf := by
      have aux : ∀ cs : CNF (combLists p (p * n + 1)).length, cs.length ≤ cnfSize cs := by
        intro cs
        induction cs with
        | nil => simp [cnfSize]
        | cons _ ts iha => simp [cnfSize]; omega
      exact aux cnf
    have hπc_le : πc.symbolSize ≤ 18 * S_p ^ 2 := by
      have hπc' : πc.symbolSize ≤ (3 * cnf.length + 1) * (4 * cnfSize cnf + 3) + 1 := hπc
      have h1 : 3 * cnf.length + 1 ≤ 3 * S_p := by dsimp only [S_p]; omega
      have h2 : 4 * cnfSize cnf + 3 ≤ 5 * S_p := by dsimp only [S_p]; omega
      have hm := Nat.mul_le_mul h1 h2
      have hsq : 3 * S_p * (5 * S_p) = 15 * S_p ^ 2 := by ring
      have hpos : 1 ≤ S_p ^ 2 := Nat.pow_pos (by dsimp only [S_p]; omega)
      omega
    have harg : πc.symbolSize + cnfSize cnf + (combLists p (p * n + 1)).length + 2 ≤ 20 * S_p ^ 2 := by
      have hS_sq : S_p ≤ S_p ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left S_p (by dsimp only [S_p]; omega)
      omega
    have hpow := Nat.pow_le_pow_left harg k
    rw [mul_pow, ← Nat.pow_mul] at hpow
    have hbd : c * (πc.symbolSize + cnfSize cnf + (combLists p (p * n + 1)).length + 2) ^ k ≤
        C_tot * S_p ^ K_tot := by
      have h1 := Nat.mul_le_mul_left c hpow
      have hrew : c * (20 ^ k * S_p ^ (2 * k)) = (c * 20 ^ k) * S_p ^ K_tot := by
        dsimp only [K_tot]; ring
      rw [hrew] at h1
      exact le_trans h1 (Nat.mul_le_mul_right _ (by dsimp only [C_tot]; omega))
    exact Nat.not_lt_of_ge (le_trans hπ0 hbd) (hlb π0)
  exact ⟨⟨ac0CountFrege_p_simulates_ac0PKFrege p d, hno_sim d⟩,
    ⟨ac0CountFrege_p_simulates_ac0Frege p d,
      fun h => hno_sim d (psimulates_trans (ac0PKFrege_p_simulates_ac0Frege d) h)⟩,
    ⟨ac0CountFrege_p_simulates_dagRes p d (by omega),
      fun h => hno_sim d (psimulates_trans (ac0PKFrege_p_simulates_dagRes_ge (by omega)) h)⟩,
    hno_sim⟩

/-! ## Section 4: Bounded Arithmetic `V⁰ ⊊ V⁰ + Count_p ⊊ V⁰(p)` -/

/-- List of `Σ^B_0`-substituted `Count_p` axiom instances generated by a finite family
`Fs : List SigmaB0StrDef` of `Σ^B_0`-definable string functions. -/
def countSubstAxioms (p : Nat) (Fs : List SigmaB0StrDef) : List SigmaB0Form :=
  countSigmaB0Form p :: Fs.map (fun F => (countSigmaB0Form p).substStr 0 F)

/-- Two-sorted bounded arithmetic `V⁰ + Count_p` (`V0PlusCountProof p Fs Γ Δ`) over `Σ^B_0`
formulas: `V⁰` augmented with `countSigmaB0Form p` and arbitrary `Σ^B_0`-definable string
substitution instances `(countSigmaB0Form p).substStr 0 F` (`F ∈ Fs`), without native `MOD_p`
connectives. -/
abbrev V0PlusCountProof (p : Nat) (Fs : List SigmaB0StrDef) (Γ Δ : List SigmaB0Form) : Type :=
  V0Proof (countSubstAxioms p Fs ++ Γ) Δ

/-- Two-sorted `Σ^B_1` fragment `V⁰ + Count_p` (`V0PlusCountSigmaB1Proof p Fs L Γ Δ`): strictly
`Σ^B_0`-comprehension plus the `Count_p` axiom schema `countSubstAxioms p Fs`, without `MOD_p`
connectives inside comprehension or cut formulas. -/
abbrev V0PlusCountSigmaB1Proof (p : Nat) (Fs : List SigmaB0StrDef)
    (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SigmaB1Form) : Type :=
  V0SigmaB1Proof L (countSubstAxioms p Fs ++ Γ) Δ

private theorem updateEnv_singleStr_zero (w u : Word) :
    updateEnv (singleStr w) 0 u = singleStr u := by
  funext X
  by_cases hX : X = 0
  · subst hX; simp [updateEnv_same, singleStr]
  · simp [updateEnv_ne _ _ hX, singleStr, hX]

/-- Every formula in `countSubstAxioms p Fs` is true in the standard model on every input word
`w : Word` whenever `2 ≤ p`. -/
theorem countSubstAxioms_true_standard {p : Nat} (hp : 2 ≤ p) (Fs : List SigmaB0StrDef) (w : Word) :
    ∀ φ ∈ countSubstAxioms p Fs, satSigmaB0 (fun _ => 0) (singleStr w) φ = true := by
  intro φ hφ
  dsimp only [countSubstAxioms] at hφ
  rcases List.mem_cons.mp hφ with rfl | hrest
  · exact countSigmaB0Form_true_standard p hp w
  · obtain ⟨F, _, rfl⟩ := List.mem_map.mp hrest
    rw [satSigmaB0_substStr, updateEnv_singleStr_zero]
    exact countSigmaB0Form_true_standard p hp (F.eval (fun _ => 0) (singleStr w))

/-- Soundness of `V0PlusCountProof p Fs Γ Δ` on every input word `w : Word` whenever `2 ≤ p`. -/
theorem v0PlusCountProof_sound {p : Nat} (hp : 2 ≤ p) {Fs : List SigmaB0StrDef}
    {Γ Δ : List SigmaB0Form} (π : V0PlusCountProof p Fs Γ Δ) (w : Word) :
    satV0Sequent (fun _ => 0) (singleStr w) Γ Δ := by
  intro hΓ
  refine v0Proof_sound π (fun _ => 0) (singleStr w) fun γ hγ => ?_
  rcases List.mem_append.mp hγ with hax | hγ'
  · exact countSubstAxioms_true_standard hp Fs w γ hax
  · exact hΓ γ hγ'

private def v0Proof_weakL_list : ∀ (A : List SigmaB0Form) {Γ Δ : List SigmaB0Form},
    V0Proof Γ Δ → V0Proof (A ++ Γ) Δ
  | [], _, _, π => π
  | φ :: A, _, _, π => .weakL φ (v0Proof_weakL_list A π)

private def v0SigmaB1Proof_weakL_list : ∀ (A : List SigmaB0Form)
    {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form},
    V0SigmaB1Proof L Γ Δ → V0SigmaB1Proof L (A ++ Γ) Δ
  | [], _, _, _, π => π
  | φ :: A, _, _, _, π => .weakL φ (v0SigmaB1Proof_weakL_list A π)

/-- Faithful embedding `V⁰ ⊆ V⁰ + Count_p` on `Σ^B_0` sequents. -/
def v0ProofToV0PlusCount (p : Nat) (Fs : List SigmaB0StrDef) {Γ Δ : List SigmaB0Form}
    (π : V0Proof Γ Δ) : V0PlusCountProof p Fs Γ Δ :=
  v0Proof_weakL_list (countSubstAxioms p Fs) π

/-- Faithful embedding `V⁰ ⊆ V⁰ + Count_p` on `Σ^B_1` sequents. -/
def v0SigmaB1ToV0PlusCount (p : Nat) (Fs : List SigmaB0StrDef)
    {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : V0SigmaB1Proof L Γ Δ) : V0PlusCountSigmaB1Proof p Fs L Γ Δ :=
  v0SigmaB1Proof_weakL_list (countSubstAxioms p Fs) π

/-- `V⁰ + Count_p` directly proves `countSigmaB0Form p` in a single axiom step. -/
def v0PlusCount_proves_count (p : Nat) : V0PlusCountProof p [] [] [countSigmaB0Form p] :=
  .ax (countSigmaB0Form p)

/-- **Unconditional Strict First Bounded-Arithmetic Separation `V⁰ ⊊ V⁰ + Count_p` (`∀ p ≥ 2`):**
`V⁰` embeds faithfully into `V⁰ + Count_p`, `V⁰ + Count_p` proves `countSigmaB0Form p`, and
`V⁰` cannot prove `countSigmaB0Form p`. -/
theorem v0_strictly_below_v0PlusCount (p : Nat) (hp : 2 ≤ p) :
    (∀ {Γ Δ : List SigmaB0Form}, Nonempty (V0Proof Γ Δ) → Nonempty (V0PlusCountProof p [] Γ Δ)) ∧
    Nonempty (V0PlusCountProof p [] [] [countSigmaB0Form p]) ∧
    IsEmpty (V0Proof [] [countSigmaB0Form p]) :=
  ⟨fun ⟨π⟩ => ⟨v0ProofToV0PlusCount p [] π⟩, ⟨v0PlusCount_proves_count p⟩,
    v0_cannot_prove_count_m p hp⟩

/-- **Constructive `Σ^B_1` Witnessing in `AC⁰` for `V⁰ + Count_p` (`∀ p ≥ 2`):**
every `V⁰ + Count_p`-provable `∀X₀, ∃Y` (of length `t`), `φ(X₀, Y)` (even using arbitrary
`Σ^B_0`-substituted `Count_p` axiom instances `Fs`) is witnessed by an explicit `AC⁰`-definable
`SigmaB0StrDef` string function `F`. -/
theorem v0PlusCount_sigma11_witnessing_in_ac0 {p : Nat} (hp : 2 ≤ p)
    (Fs : List SigmaB0StrDef) (t : NumTerm) (φ : SigmaB0Form)
    (π : V0PlusCountSigmaB1Proof p Fs [] [] [.bExStr 1 t φ]) :
    ∃ F : SigmaB0StrDef,
      F.lenTerm = t ∧
      (∀ w : Word,
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 (F.eval (fun _ => 0) (singleStr w))) φ = true) := by
  let r := extractV0Witness π
  let F := r.1.1.1
  have hFlen : F.lenTerm = t := r.1.1.2
  refine ⟨F, hFlen, fun w => ?_⟩
  have hsat := r.2 (fun _ => 0) (singleStr w) (fun _ h => by cases h) (fun γ hγ => by
    rw [List.append_nil] at hγ
    exact countSubstAxioms_true_standard hp Fs w γ hγ)
  rcases hsat with h1 | h2
  · exact h1
  · exact False.elim h2

/-- **Unconditional Independence of `MOD_p`-Prefix Comprehension in `V⁰ + Count_p` (All Primes `p`):**
for EVERY prime `p` and EVERY finite family `Fs : List SigmaB0StrDef` of `Σ^B_0`-substituted `Count_p`
axioms, `V⁰ + Count_p` cannot prove `∀X₀, ∃Y` (of length `p · |X₀|`), `isModQPrefixForm p`. -/
theorem v0PlusCount_cannot_prove_modP_comprehension (p : Nat) [Fact p.Prime]
    (Fs : List SigmaB0StrDef) :
    IsEmpty (V0PlusCountSigmaB1Proof p Fs [] []
      [.bExStr 1 (.mul (numConst p) (.len 0)) (isModQPrefixForm p)]) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨hq, hne_pq⟩ := distinctPrime_spec p
  have : Fact (distinctPrime p).Prime := ⟨hq⟩
  have hne : distinctPrime p ≠ p := fun h => hne_pq h.symm
  refine ⟨fun π => ?_⟩
  obtain ⟨F, hFlen, hFsat⟩ := v0PlusCount_sigma11_witnessing_in_ac0 hp2 Fs
    (.mul (numConst p) (.len 0)) (isModQPrefixForm p) π
  let q := distinctPrime p
  let hq0 : 0 < q := hq.pos
  let d := (toModP q F.bitForm).qdepth
  let k := (toModP q F.bitForm).sizeExp
  let C : (n : Nat) → AC0ModPCircuit q n := fun n =>
    if n = 0 then .const true
    else pwTranslateModP hq0 n (updateEnv (fun _ => 0) F.bitVar ((n - 1) * p)) (toModP q F.bitForm)
  have hnot := modQ_not_in_ac0ModP (p := q) (q := p) hp hne d (k * (p + 2)) C
  apply hnot
  · intro n
    dsimp only [C]; split_ifs with h0
    · exact Nat.zero_le d
    · exact pwTranslateModP_depth_le hq0 n (toModP q F.bitForm) _
  · intro n
    dsimp only [C]; split_ifs with h0
    · exact Nat.pow_pos (by omega)
    · let B := (n + 2) ^ (p + 2)
      have hB : n + 2 ≤ B := by
        dsimp only [B]
        calc n + 2 = (n + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (n + 2) ^ (p + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hρ : ∀ y, updateEnv (fun _ => 0) F.bitVar ((n - 1) * p) y ≤ B := fun y => by
        by_cases hy : y = F.bitVar
        · subst hy; rw [updateEnv_same]
          have h1 : (n - 1) * p ≤ n * p := Nat.mul_le_mul_right p (Nat.sub_le n 1)
          have h2 : n * p ≤ (n + 2) * (p + 2) := Nat.mul_le_mul (by omega) (by omega)
          have h3 : (n + 2) * (p + 2) ≤ (n + 2) ^ (p + 2) := by
            have hp_le : p + 2 ≤ (n + 2) ^ (p + 1) := by
              have haux : ∀ m : Nat, m + 1 ≤ 2 ^ m := by
                intro m
                induction m with
                | zero => decide
                | succ m ihm => rw [Nat.pow_succ]; omega
              exact le_trans (haux (p + 1)) (Nat.pow_le_pow_left (by omega) (p + 1))
            calc (n + 2) * (p + 2) ≤ (n + 2) * (n + 2) ^ (p + 1) := Nat.mul_le_mul_left _ hp_le
              _ = (n + 2) ^ (p + 2) := by rw [Nat.pow_succ (n + 2) (p + 1), Nat.mul_comm]
          exact le_trans h1 (le_trans h2 h3)
        · rw [updateEnv_ne _ _ hy]; exact Nat.zero_le _
      have hsz := pwTranslateModP_size_le_pow hq0 n (toModP q F.bitForm) B hB _ hρ
      have hpow_eq : B ^ k = (n + 2) ^ (k * (p + 2)) := by
        dsimp only [B]; rw [← Nat.pow_mul, Nat.mul_comm]
      rw [hpow_eq] at hsz
      exact hsz
  · intro n x
    let w : Word := List.ofFn x
    have hw : w.length = n := List.length_ofFn
    have hwf : wordToFin w hw = x := by
      funext i; dsimp only [wordToFin, w]; simp
    dsimp only [C]
    by_cases h0 : n = 0
    · subst h0
      simp only [↓reduceIte, AC0ModPCircuit.eval, modQFin, hammingWeight]; simp
    · simp only [h0, ↓reduceIte]
      have hi : (n - 1) * p < p * n := by
        cases n with
        | zero => omega
        | succ m => simp [Nat.mul_comm, Nat.mul_succ]; omega
      have hev := eval_pwTranslateModP hq0 n w hw (toModP q F.bitForm)
        (updateEnv (fun _ => 0) F.bitVar ((n - 1) * p))
      rw [← hwf, hev, satSigmaB0ModP_toModP]
      have hlen_eval : F.lenTerm.eval (fun _ => 0) (singleStr w) = p * n := by
        rw [hFlen]; simp [NumTerm.eval, NumTerm.evalLen, numConst_evalLen, singleStr, hw]
      have hlook : OracleCircuit.lookup (F.eval (fun _ => 0) (singleStr w)) ((n - 1) * p) =
          satSigmaB0 (updateEnv (fun _ => 0) F.bitVar ((n - 1) * p)) (singleStr w) F.bitForm := by
        rw [SigmaB0StrDef.eval_lookup, hlen_eval, decide_eq_true hi, Bool.true_and]
      rw [← hlook]
      have hbit := isModQPrefixForm_bit_eq hp2 w (F.eval (fun _ => 0) (singleStr w)) (hFsat w)
        (n - 1) (by omega) 0 hp.pos
      rw [Nat.add_zero] at hbit
      rw [hbit, show n - 1 + 1 = w.length by omega, List.take_length, ← hammingWeight_wordToFin w hw]
      rfl

/-- **Unconditional Independence of Parity-Prefix Comprehension in `V⁰ + Count_2`:**
at `p = 2`, `V⁰ + Count_2` (with arbitrary `Σ^B_0`-substituted `Count_2` axioms `Fs`) cannot prove
`∀X₀, ∃Y` (of length `|X₀|`), `isParityPrefixForm`. -/
theorem v0PlusCount2_cannot_prove_parity_comprehension (Fs : List SigmaB0StrDef) :
    IsEmpty (V0PlusCountSigmaB1Proof 2 Fs [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨F, hFlen, hFsat⟩ := v0PlusCount_sigma11_witnessing_in_ac0 (Nat.le_refl 2) Fs
    (.len 0) isParityPrefixForm π
  let d := F.bitForm.qdepth
  let k := F.bitForm.sizeExp
  let G : (n : Nat) → AC02Formula n := fun n =>
    if n = 0 then .const false
    else pwTranslate n (updateEnv (fun _ => 0) F.bitVar (n - 1)) F.bitForm
  have hGnox : ∀ n, (G n).hasNoXor = true := fun n => by
    dsimp only [G]; split_ifs with h0; rfl; exact pwTranslate_hasNoXor n F.bitForm _
  let C : Nat → AC0ParityLowerBound.AC0Circuit := fun n =>
    (pwNoXorToAC0Circuit (G n) (hGnox n)).1
  have hnot := AC0ParityLowerBound.parity_not_in_AC0 d 1 k C
    (fun n => (pwNoXorToAC0Circuit (G n) (hGnox n)).2.1)
    (fun n => (pwNoXorToAC0Circuit (G n) (hGnox n)).2.2.1)
    (fun n => Nat.le_trans (pwNoXorToAC0Circuit (G n) (hGnox n)).2.2.2.1 (by
      dsimp only [G]; split_ifs with h0
      · exact Nat.zero_le d
      · exact pwTranslate_depth_le n F.bitForm _))
    (fun n => by
      rw [(pwNoXorToAC0Circuit (G n) (hGnox n)).2.2.2.2.1, Nat.one_mul]
      dsimp only [G]
      split_ifs with h0
      · exact Nat.pow_pos (by omega)
      · refine pwTranslate_size_le_pow n F.bitForm (n + 2) (Nat.le_refl _) _ fun y => ?_
        by_cases hy : y = F.bitVar
        · subst hy; rw [updateEnv_same]; omega
        · rw [updateEnv_ne _ _ hy]; exact Nat.zero_le _)
  apply hnot
  intro n w hw
  have hwl : w.length = n := (ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw
  rw [(pwNoXorToAC0Circuit (G n) (hGnox n)).2.2.2.2.2 w hwl]
  dsimp only [G]
  by_cases h0 : n = 0
  · subst h0
    simp only [↓reduceIte, AC02Formula.eval]
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero hwl
    rfl
  · simp only [h0, ↓reduceIte]
    rw [eval_pwTranslate_word hwl]
    have hlen_eval : F.lenTerm.eval (fun _ => 0) (singleStr w) = n := by
      rw [hFlen]; simp [NumTerm.eval, NumTerm.evalLen, singleStr, hwl]
    have hlook : OracleCircuit.lookup (F.eval (fun _ => 0) (singleStr w)) (n - 1) =
        satSigmaB0 (updateEnv (fun _ => 0) F.bitVar (n - 1)) (singleStr w) F.bitForm := by
      rw [SigmaB0StrDef.eval_lookup, hlen_eval, decide_eq_true (by omega : n - 1 < n), Bool.true_and]
    rw [← hlook]
    have hbit := isParityPrefixForm_bit_eq w (F.eval (fun _ => 0) (singleStr w)) (hFsat w)
      (n - 1) (by omega)
    rw [hbit, show n - 1 + 1 = w.length by omega, List.take_length]

/-- **Unconditional Full Bounded-Arithmetic Separation Chain `V⁰ ⊊ V⁰ + Count_p ⊊ V⁰(p)` (All Primes `p`):**
for EVERY prime `p`:
1. `V⁰` embeds into `V⁰ + Count_p`, `V⁰ + Count_p` proves `countSigmaB0Form p`, while `V⁰` cannot;
2. `V⁰ + Count_p` embeds semantically into `V⁰(p)` via `toModP p`, and every `V⁰ + Count_p`-provable
   `Σ^B_1` sentence is witnessed in `AC⁰`;
3. `V⁰ + Count_p` (with arbitrary `Σ^B_0`-substituted `Count_p` axioms) CANNOT prove
   `isModQPrefixForm p`, whereas `V⁰(p)` witnesses `isModQPrefixForm p` via `modQPrefixStrDef p`. -/
theorem v0_strictly_below_v0PlusCount_strictly_below_v0ModP (p : Nat) [Fact p.Prime] :
    ((∀ {Γ Δ : List SigmaB0Form}, Nonempty (V0Proof Γ Δ) → Nonempty (V0PlusCountProof p [] Γ Δ)) ∧
      Nonempty (V0PlusCountProof p [] [] [countSigmaB0Form p]) ∧
      IsEmpty (V0Proof [] [countSigmaB0Form p])) ∧
    (∀ (φ : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word),
      satSigmaB0ModP ρ σ (toModP p φ) = satSigmaB0 ρ σ φ) ∧
    (∀ Fs : List SigmaB0StrDef,
      IsEmpty (V0PlusCountSigmaB1Proof p Fs [] []
        [.bExStr 1 (.mul (numConst p) (.len 0)) (isModQPrefixForm p)])) ∧
    (∀ w : Word,
      let y := (modQPrefixStrDef p).eval (fun _ => 0) (singleStr w)
      y.length = p * w.length ∧
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm p) = true) :=
  ⟨v0_strictly_below_v0PlusCount p (Fact.out : p.Prime).two_le,
   fun φ ρ σ => satSigmaB0ModP_toModP p ρ σ φ,
   fun Fs => v0PlusCount_cannot_prove_modP_comprehension p Fs,
   fun w => v0_modq_witnesses_modq_prefix (Fact.out : p.Prime).two_le w⟩

end PNP.AC0FregeWithCountingAxiomsCore



