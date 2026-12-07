/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ParisWilkieAC0FregeCore

/-!
# Buss (1987) Core: Unrestricted Frege (`PK`), Truth-Table Completeness, and Polynomial-Size Counting

This module develops the proof-theoretic and formula-theoretic machinery behind Buss's theorem
(*Polynomial size proofs of the propositional pigeonhole principle*, J. Symbolic Logic 52(4), 1987)
that the pigeonhole principle has polynomial-size Frege proofs. The pigeonhole refutation itself,
the explicit polynomial bound, and the resulting proof-complexity separations are in
`PNP.BussFregePHPPolyProof`, which imports this module. All definitions and theorems are proved
constructively without `Classical.choice` (axiom footprint within `[propext, Quot.sound]`).

## Main Components

1. **Unrestricted Propositional Frege as Gentzen `PK` with Symbol Size:**
   - `FregeDerivation cnf target` and `FregeRefutation cnf` are line-based sequent derivations using
     exactly the inference steps of `ParisWilkieAC0FregeIndependence.AC0FregeStep` (axiom, clause
     hypothesis, constants, structural rule, cut, and left/right rules for `¬`, `⋀`, `⋁`), but with
     no bound on formula depth. `FregeDerivation.symbolSize` sums the sizes of all derived sequents.
   - `ac0Frege_embeds_in_frege`: every depth-`d` `AC0FregeRefutation` is a `FregeRefutation` of the
     same symbol size; conversely `FregeDerivation.toAC0Frege` reads a Frege derivation as an
     `AC⁰`-Frege derivation at its own depth, which yields soundness (`frege_refutation_sound`) and
     the proof system `pkFregeSystem : CNFProofSystem`.

2. **Binary Formulas `BForm` and a Budgeted Derivability Calculus:**
   - `BForm α` (variables, constants, `¬`, binary `∧`, `∨`) embeds into XOR-free `AC02Formula n`
     via `BForm.toAC`; `BForm Nat` formulas serve as substitution templates (`BForm.subst`).
   - `Derives cnf avail w S k` states that every valid Frege trace containing the lines `avail`
     extends by at most `k` steps of width at most `w` to a trace containing the sequent `S`. All
     `PK` rules are lemmas about `Derives` (`Derives.cut`, `Derives.andR`, `Derives.orL`, …),
     clause axioms enter through `Derives.clause`, and `Derives.toRefutation` extracts a concrete
     `FregeRefutation` of symbol size at most `k * w + 2`.

3. **Kalmár Evaluation and Truth-Table Completeness over Substituted Atoms:**
   - `kalmar` derives or refutes a substituted template under a truth assignment to its atoms in
     `2 * T.size` steps; `Derives.caseSplit` splits on a list of atom formulas by cuts.
   - `derives_of_valid`: a template sequent that is valid under all Boolean assignments to
     `|atoms|` template variables is derivable, after substituting arbitrary formulas for the
     variables, in `2 ^ |atoms| * (2 * M + 2)` steps. With logarithmically many atoms (the bits of
     a constant number of counts) this is polynomial, and reduces all arithmetic reasoning inside
     Frege to semantic statements about natural numbers.

4. **Bit-Vector Formulas with Polynomial Size:**
   - `addBits` is ripple-carry addition of little-endian bit-vector formulas with exact semantics
     `bval_map_addBits` (the sum has one more bit, so no overflow occurs).
   - `countBits leaf h off` counts the true leaves among `2 ^ h` formulas by a balanced tree of
     such adders. The weighted invariant `SzB.addBits` (each output bit mentions each lower-order
     input bit a constant number of times) gives `countBits_size_le`: every bit of the count has
     size at most `2 * 78 ^ H * s`, which is polynomial in the number `2 ^ H` of leaves.
   - `tt X P` is a decision-tree formula for an arbitrary Boolean predicate `P` of the truth values
     of `X` (`eval_tt`), instantiated to `eqF` (value equals a constant), `relF` (single-bit
     relation between two counts), and `kF` (value at most a constant plus a bit).

5. **Polynomial-Size Frege Reasoning about Counts:**
   - `frege_count_inc_single_bit` (the single-bit increment lemma): if two leaf vectors differ
     only at position `t`, Frege proves `val (count leaf') + [leaf t] = val (count leaf) + [leaf' t]`
     by induction along one root-to-leaf path of the adder tree.
   - `frege_count_const`: if every leaf is provable or refutable, Frege proves the exact value of
     the count.
   - `frege_le_step`, `frege_le_init`, `frege_le_weaken`, `frege_le_contra`: propagation of the
     invariant `val C ≤ ℓ + [P]` used by the pigeonhole argument.

6. **Biconditional Toolkit:** `frege_iff_refl`, `frege_iff_symm`, `frege_iff_trans`,
   `frege_iff_mp`, and the congruences `frege_iff_congr_neg`, `frege_iff_congr_and`,
   `frege_iff_congr_or`, each in a constant number of steps, together with the replacement theorem
   `frege_iff_congr` (`Γ ⇒ T[σ] ↔ T[σ']` from `Γ ⇒ σ i ↔ σ' i`, in a number of steps linear in the
   size of the template `T`).

## Modeling Boundaries

- `FregeRefutation` is the sequent calculus `PK` over unbounded fan-in `⋀`/`⋁` and `¬`, measured by
  total symbol size. It is a different object from the Hilbert-style
  `BoundedDepthFregeAndInterpolation.FregeProof` (over `→`/`⊥`, measured by number of steps); the
  Cook–Reckhow `p`-equivalence between Frege systems is not formalized here.
- `Derives` is a proposition asserting the existence of trace extensions; refutations are obtained
  as existence statements (`∃ π : FregeRefutation cnf, …`), without choice.
- The counting formulas use ripple-carry adders rather than Buss's carry-save adders. This already
  yields polynomial *size* (the quantity bounded here); logarithmic *depth* of the counting
  formulas is not claimed.
-/

namespace PNP.BussFregePHP

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word

/-! ## Section 1: Unrestricted Propositional Frege (Gentzen `PK`) with Symbol Size -/

/-- Unrestricted propositional Frege derivation of `target` from `cnf`: a line-based Gentzen `PK`
sequent derivation over the XOR-free `AC02Formula n` syntax using exactly the inference steps of
`AC0FregeStep`, but with no bound on the alternation depth of the formulas involved. -/
structure FregeDerivation {n : Nat} (cnf : CNF n) (target : AC0Sequent n) where
  -- The inference steps, each referring to earlier lines by index.
  steps : List (AC0FregeStep n)
  -- Every step is locally valid relative to `cnf` and the earlier lines.
  valid : ac0FregeStepsValid cnf [] steps = true
  -- The derivation has at least one line.
  nonempty : steps ≠ []
  -- The last derived line is `target`.
  last_eq : (ac0FregeRun [] steps).getD (steps.length - 1) ⟨[], []⟩ = target

/-- Total symbol size of a `FregeDerivation`: the sum of the sizes of all derived sequents, plus
`1` (the same measure as `AC0FregeDerivation.symbolSize`). -/
def FregeDerivation.symbolSize {n : Nat} {cnf : CNF n} {target : AC0Sequent n}
    (π : FregeDerivation cnf target) : Nat :=
  (ac0FregeRun [] π.steps).foldl (fun acc S => acc + S.size) 0 + 1

/-- Number of inference steps of a `FregeDerivation`. -/
def FregeDerivation.stepCount {n : Nat} {cnf : CNF n} {target : AC0Sequent n}
    (π : FregeDerivation cnf target) : Nat :=
  π.steps.length

/-- Maximum alternation depth of a formula occurring in a `FregeDerivation`. -/
def FregeDerivation.depth {n : Nat} {cnf : CNF n} {target : AC0Sequent n}
    (π : FregeDerivation cnf target) : Nat :=
  (ac0FregeRun [] π.steps).foldl (fun acc S => max acc S.depth) 0

/-- Unrestricted propositional Frege refutation of `cnf`: a `FregeDerivation` of the empty
sequent. -/
abbrev FregeRefutation {n : Nat} (cnf : CNF n) :=
  FregeDerivation cnf ⟨[], []⟩

/-- The trace of a step list is the starting trace followed by the sequents of the steps. -/
theorem ac0FregeRun_eq_append_map {n : Nat} (prev : List (AC0Sequent n))
    (ss : List (AC0FregeStep n)) :
    ac0FregeRun prev ss = prev ++ ss.map AC0FregeStep.sequent := by
  induction ss generalizing prev with
  | nil => simp only [ac0FregeRun, List.map_nil, List.append_nil]
  | cons s ss ih =>
      rw [ac0FregeRun, ih, List.map_cons, List.append_assoc, List.singleton_append]

/-- The trace of a step list started from the empty trace is the list of its step sequents. -/
theorem ac0FregeRun_nil_eq_map {n : Nat} (ss : List (AC0FregeStep n)) :
    ac0FregeRun [] ss = ss.map AC0FregeStep.sequent := by
  rw [ac0FregeRun_eq_append_map, List.nil_append]

/-- Every sequent of a valid step list is XOR-free, provided the starting trace is. -/
theorem stepsValid_hasNoXor {n : Nat} (cnf : CNF n) (steps : List (AC0FregeStep n)) :
    ∀ prev : List (AC0Sequent n), ac0FregeStepsValid cnf prev steps = true →
      (∀ S ∈ prev, S.hasNoXor = true) → ∀ S ∈ ac0FregeRun prev steps, S.hasNoXor = true := by
  induction steps with
  | nil => intro prev _ hprev S hS; exact hprev S hS
  | cons s ss ih =>
      intro prev hv hprev S hS
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
      apply ih (prev ++ [s.sequent]) hv.2
      · intro T hT
        rcases List.mem_append.mp hT with h1 | h2
        · exact hprev T h1
        · obtain rfl := List.mem_singleton.mp h2
          exact AC0FregeStep.hasNoXor_of_valid hv.1 hprev
      · exact hS

/-- **Every bounded-depth `AC⁰`-Frege derivation is an unrestricted Frege derivation:** forgetting
the depth bound of an `AC0FregeDerivation` yields a `FregeDerivation` with the same steps. -/
def ac0FregeDerivation_to_frege {n : Nat} {cnf : CNF n} {d : Nat} {target : AC0Sequent n}
    (π : AC0FregeDerivation cnf d target) : FregeDerivation cnf target where
  steps := π.steps
  valid := π.valid
  nonempty := π.nonempty
  last_eq := π.last_eq

/-- **`AC⁰`-Frege embeds into Frege with identical size:** every depth-`d` `AC0FregeRefutation` of
`cnf` is an unrestricted `FregeRefutation` of `cnf` with the same symbol size, the same number of
steps, and depth at most `d`. -/
theorem ac0Frege_embeds_in_frege {n : Nat} {cnf : CNF n} {d : Nat}
    (π : AC0FregeRefutation cnf d) :
    ∃ π' : FregeRefutation cnf,
      π'.symbolSize = π.symbolSize ∧ π'.stepCount = π.stepCount ∧ π'.depth ≤ d :=
  ⟨ac0FregeDerivation_to_frege π, rfl, rfl, π.depth_le⟩

/-- **Every unrestricted Frege derivation is an `AC⁰`-Frege derivation at its own depth:** the
converse embedding, at depth bound `π.depth`, with the same steps. -/
def FregeDerivation.toAC0Frege {n : Nat} {cnf : CNF n} {target : AC0Sequent n}
    (π : FregeDerivation cnf target) : AC0FregeDerivation cnf π.depth target where
  steps := π.steps
  valid := π.valid
  nonempty := π.nonempty
  last_eq := π.last_eq
  depth_le := Nat.le_refl _
  no_xor := List.all_eq_true.mpr
    (stepsValid_hasNoXor cnf π.steps [] π.valid (fun _ h => nomatch h))

/-- The `AC⁰`-Frege image of a Frege derivation has the same symbol size. -/
theorem FregeDerivation.toAC0Frege_symbolSize {n : Nat} {cnf : CNF n} {target : AC0Sequent n}
    (π : FregeDerivation cnf target) : π.toAC0Frege.symbolSize = π.symbolSize := rfl

/-- **Soundness of unrestricted Frege derivations:** every assignment satisfying `cnf` satisfies
the derived `target` sequent. -/
theorem frege_sound {n : Nat} {cnf : CNF n} {target : AC0Sequent n}
    (π : FregeDerivation cnf target) :
    ∀ a : Assignment n, cnf.eval a = true → target.eval a = true :=
  ac0Frege_sound π.toAC0Frege

/-- **Soundness of unrestricted Frege refutations:** a `FregeRefutation` of `cnf` certifies that
`cnf` is unsatisfiable. -/
theorem frege_refutation_sound {n : Nat} {cnf : CNF n} (π : FregeRefutation cnf) :
    cnf.Unsatisfiable :=
  ac0Frege_refutation_sound π.toAC0Frege

/-- Unrestricted propositional Frege (Gentzen `PK` with symbol-size measure) packaged as a
`CNFProofSystem`. -/
def pkFregeSystem : CNFProofSystem where
  Proof := fun cnf => FregeRefutation cnf
  size := fun π => π.symbolSize
  sound := fun π => frege_refutation_sound π

/-! ## Section 2: Binary Formulas `BForm` and Their Embedding into `AC02Formula` -/

/-- Propositional formulas over an arbitrary variable type `α` with constants, negation, and
binary conjunction and disjunction. Formulas over `Fin n` embed into XOR-free `AC02Formula n`
(`BForm.toAC`); formulas over `Nat` serve as substitution templates. -/
inductive BForm (α : Type) where
  | var (v : α)
  | cst (b : Bool)
  | neg (φ : BForm α)
  | and (φ ψ : BForm α)
  | or (φ ψ : BForm α)
  deriving DecidableEq, Repr

namespace BForm

variable {α β : Type}

/-- Boolean evaluation of a `BForm` under a variable assignment. -/
def eval (a : α → Bool) : BForm α → Bool
  | var v => a v
  | cst b => b
  | neg φ => !(φ.eval a)
  | and φ ψ => φ.eval a && ψ.eval a
  | or φ ψ => φ.eval a || ψ.eval a

/-- Symbol size of a `BForm` (number of nodes of its syntax tree). -/
def size : BForm α → Nat
  | var _ => 1
  | cst _ => 1
  | neg φ => φ.size + 1
  | and φ ψ => φ.size + ψ.size + 1
  | or φ ψ => φ.size + ψ.size + 1

/-- Simultaneous substitution of formulas for variables. -/
def subst (σ : α → BForm β) : BForm α → BForm β
  | var v => σ v
  | cst b => cst b
  | neg φ => neg (φ.subst σ)
  | and φ ψ => and (φ.subst σ) (ψ.subst σ)
  | or φ ψ => or (φ.subst σ) (ψ.subst σ)

/-- Every formula has positive size. -/
theorem size_pos (φ : BForm α) : 1 ≤ φ.size := by
  cases φ <;> simp only [size] <;> omega

/-- Evaluating a substituted formula evaluates the template under the induced assignment. -/
theorem eval_subst (a : β → Bool) (σ : α → BForm β) (φ : BForm α) :
    (φ.subst σ).eval a = φ.eval (fun v => (σ v).eval a) := by
  induction φ with
  | var v => rfl
  | cst b => rfl
  | neg φ ih => simp only [subst, eval, ih]
  | and φ ψ ih₁ ih₂ => simp only [subst, eval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp only [subst, eval, ih₁, ih₂]

/-- Embedding of `BForm (Fin n)` into `AC02Formula n` using fan-in-two `andList` and `orList`
gates. -/
def toAC {n : Nat} : BForm (Fin n) → AC02Formula n
  | var v => .var v
  | cst b => .const b
  | neg φ => .neg φ.toAC
  | and φ ψ => .andList [φ.toAC, ψ.toAC]
  | or φ ψ => .orList [φ.toAC, ψ.toAC]

/-- The embedding `toAC` never produces parity gates. -/
theorem toAC_hasNoXor {n : Nat} (φ : BForm (Fin n)) : φ.toAC.hasNoXor = true := by
  induction φ with
  | var v => rfl
  | cst b => rfl
  | neg φ ih => simpa only [toAC, AC02Formula.hasNoXor] using ih
  | and φ ψ ih₁ ih₂ =>
      simp only [toAC, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, ih₁, ih₂, Bool.and_self]
  | or φ ψ ih₁ ih₂ =>
      simp only [toAC, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, ih₁, ih₂, Bool.and_self]

/-- The embedding `toAC` preserves symbol size. -/
theorem toAC_size {n : Nat} (φ : BForm (Fin n)) : φ.toAC.size = φ.size := by
  induction φ with
  | var v => rfl
  | cst b => rfl
  | neg φ ih => simp only [toAC, AC02Formula.size, size, ih]; omega
  | and φ ψ ih₁ ih₂ =>
      simp only [toAC, AC02Formula.size, AC02Formula.size.sumSize, size, ih₁, ih₂]; omega
  | or φ ψ ih₁ ih₂ =>
      simp only [toAC, AC02Formula.size, AC02Formula.size.sumSize, size, ih₁, ih₂]; omega

/-- Material implication `φ → ψ`, encoded as `¬φ ∨ ψ`. -/
def imp (φ ψ : BForm α) : BForm α := or (neg φ) ψ

/-- Biconditional `φ ↔ ψ`, encoded as `(φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : BForm α) : BForm α := and (imp φ ψ) (imp ψ φ)

/-- Evaluation of `imp`. -/
@[simp] theorem eval_imp (a : α → Bool) (φ ψ : BForm α) :
    (imp φ ψ).eval a = (!(φ.eval a) || ψ.eval a) := rfl

/-- Evaluation of `iff`: the two sides evaluate to the same truth value. -/
theorem eval_iff (a : α → Bool) (φ ψ : BForm α) :
    (iff φ ψ).eval a = decide (φ.eval a = ψ.eval a) := by
  simp only [iff, imp, eval]
  cases φ.eval a <;> cases ψ.eval a <;> rfl

end BForm

/-- Total symbol size of a list of formulas. -/
def fsum {α : Type} : List (BForm α) → Nat
  | [] => 0
  | φ :: Γ => φ.size + fsum Γ

/-- `fsum` of the empty list. -/
@[simp] theorem fsum_nil {α : Type} : fsum ([] : List (BForm α)) = 0 := rfl

/-- `fsum` of a cons. -/
@[simp] theorem fsum_cons {α : Type} (φ : BForm α) (Γ : List (BForm α)) :
    fsum (φ :: Γ) = φ.size + fsum Γ := rfl

/-- `fsum` is additive over list concatenation. -/
@[simp] theorem fsum_append {α : Type} (Γ Δ : List (BForm α)) :
    fsum (Γ ++ Δ) = fsum Γ + fsum Δ := by
  induction Γ with
  | nil => simp only [List.nil_append, fsum_nil, Nat.zero_add]
  | cons φ Γ ih => simp only [List.cons_append, fsum_cons, ih]; omega

/-- A member of a list has size at most the total size of the list. -/
theorem size_le_fsum_of_mem {α : Type} {φ : BForm α} {Γ : List (BForm α)} (h : φ ∈ Γ) :
    φ.size ≤ fsum Γ := by
  induction Γ with
  | nil => cases h
  | cons ψ Γ ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · simp only [fsum_cons]; omega
      · have := ih h'; simp only [fsum_cons]; omega

/-- The sequent `Γ ⇒ Δ` over `BForm (Fin n)`, embedded as an `AC0Sequent n`. -/
def bseq {n : Nat} (Γ Δ : List (BForm (Fin n))) : AC0Sequent n :=
  ⟨Γ.map BForm.toAC, Δ.map BForm.toAC⟩

/-- The `sumSize` of an embedded formula list is its `fsum`. -/
theorem sumSize_map_toAC {n : Nat} (Γ : List (BForm (Fin n))) :
    AC02Formula.size.sumSize (Γ.map BForm.toAC) = fsum Γ := by
  induction Γ with
  | nil => rfl
  | cons φ Γ ih =>
      simp only [List.map_cons, AC02Formula.size.sumSize, fsum_cons, ih, BForm.toAC_size]

/-- Size of an embedded sequent. -/
theorem bseq_size {n : Nat} (Γ Δ : List (BForm (Fin n))) :
    (bseq Γ Δ).size = fsum Γ + fsum Δ + 1 := by
  simp only [bseq, AC0Sequent.size, sumSize_map_toAC]

/-- Every formula of an embedded list is XOR-free. -/
theorem all_hasNoXor_map_toAC {n : Nat} (Γ : List (BForm (Fin n))) :
    (Γ.map BForm.toAC).all AC02Formula.hasNoXor = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hx
  exact BForm.toAC_hasNoXor φ

/-! ## Section 3: Derivability with Explicit Step and Width Budgets -/

/-- `DerivesL cnf avail w Ss k`: every valid Frege trace over `cnf` that already contains all
sequents of `avail` can be extended by at most `k` further valid steps, each deriving a sequent of
size at most `w`, so that the extended trace contains every sequent of `Ss`. -/
def DerivesL {n : Nat} (cnf : CNF n) (avail : List (AC0Sequent n)) (w : Nat)
    (Ss : List (AC0Sequent n)) (k : Nat) : Prop :=
  ∀ pre : List (AC0FregeStep n), ac0FregeStepsValid cnf [] pre = true →
    (∀ A ∈ avail, A ∈ pre.map AC0FregeStep.sequent) →
    ∃ ext : List (AC0FregeStep n),
      ac0FregeStepsValid cnf [] (pre ++ ext) = true ∧ ext.length ≤ k ∧
      (∀ s ∈ ext, s.sequent.size ≤ w) ∧
      ∀ S ∈ Ss, S ∈ (pre ++ ext).map AC0FregeStep.sequent

/-- `Derives cnf avail w S k`: the single sequent `S` is derivable from `cnf` and the available
lines `avail` in at most `k` steps of width at most `w`. -/
abbrev Derives {n : Nat} (cnf : CNF n) (avail : List (AC0Sequent n)) (w : Nat)
    (S : AC0Sequent n) (k : Nat) : Prop :=
  DerivesL cnf avail w [S] k

section Rules

variable {n : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)} {w : Nat}

/-- The empty list of sequents is derivable in zero steps. -/
theorem DerivesL.nil : DerivesL cnf avail w [] 0 := by
  intro pre hpre _
  refine ⟨[], by rw [List.append_nil]; exact hpre, Nat.le_refl _, ?_, ?_⟩
  · intro s hs; cases hs
  · intro S hS; cases hS

/-- Derivability is monotone in the available lines, the width budget, and the step budget. -/
theorem DerivesL.mono {avail' : List (AC0Sequent n)} {w' k k' : Nat} {Ss : List (AC0Sequent n)}
    (h : DerivesL cnf avail w Ss k) (hav : ∀ A ∈ avail, A ∈ avail') (hw : w ≤ w') (hk : k ≤ k') :
    DerivesL cnf avail' w' Ss k' := by
  intro pre hpre hav'
  obtain ⟨ext, hv, hl, hs, hm⟩ := h pre hpre (fun A hA => hav' A (hav A hA))
  exact ⟨ext, hv, Nat.le_trans hl hk, fun s hs' => Nat.le_trans (hs s hs') hw, hm⟩

/-- Weakening of the step budget only. -/
theorem DerivesL.steps_le {k k' : Nat} {Ss : List (AC0Sequent n)}
    (h : DerivesL cnf avail w Ss k) (hk : k ≤ k') : DerivesL cnf avail w Ss k' :=
  h.mono (fun _ hA => hA) (Nat.le_refl w) hk

/-- Two derivations performed one after the other derive the union of their targets. -/
theorem DerivesL.append {k₁ k₂ : Nat} {Ss Ts : List (AC0Sequent n)}
    (h₁ : DerivesL cnf avail w Ss k₁) (h₂ : DerivesL cnf avail w Ts k₂) :
    DerivesL cnf avail w (Ss ++ Ts) (k₁ + k₂) := by
  intro pre hpre hav
  obtain ⟨e₁, hv₁, hl₁, hs₁, hm₁⟩ := h₁ pre hpre hav
  obtain ⟨e₂, hv₂, hl₂, hs₂, hm₂⟩ := h₂ (pre ++ e₁) hv₁ (fun A hA => by
    rw [List.map_append]; exact List.mem_append_left _ (hav A hA))
  refine ⟨e₁ ++ e₂, by rw [← List.append_assoc]; exact hv₂,
    by rw [List.length_append]; omega, ?_, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact hs₁ s h
    · exact hs₂ s h
  · intro S hS
    rw [← List.append_assoc]
    rcases List.mem_append.mp hS with h | h
    · rw [List.map_append]; exact List.mem_append_left _ (hm₁ S h)
    · exact hm₂ S h

/-- Prepend one derived sequent to a derived list of sequents. -/
theorem DerivesL.cons {k₁ k₂ : Nat} {S : AC0Sequent n} {Ss : List (AC0Sequent n)}
    (h₁ : Derives cnf avail w S k₁) (h₂ : DerivesL cnf avail w Ss k₂) :
    DerivesL cnf avail w (S :: Ss) (k₁ + k₂) :=
  DerivesL.append h₁ h₂

/-- Derived targets can be discarded. -/
theorem DerivesL.subset {k : Nat} {Ss Ts : List (AC0Sequent n)}
    (h : DerivesL cnf avail w Ss k) (hsub : ∀ T ∈ Ts, T ∈ Ss) : DerivesL cnf avail w Ts k := by
  intro pre hpre hav
  obtain ⟨ext, hv, hl, hs, hm⟩ := h pre hpre hav
  exact ⟨ext, hv, hl, hs, fun T hT => hm T (hsub T hT)⟩

/-- Lemma sharing (keeping the lemmas): sequents derived once become available lines for a
subsequent derivation, and remain among the derived targets. -/
theorem DerivesL.chain_keep {k₁ k₂ : Nat} {Ss Ts : List (AC0Sequent n)}
    (h₁ : DerivesL cnf avail w Ss k₁) (h₂ : DerivesL cnf (Ss ++ avail) w Ts k₂) :
    DerivesL cnf avail w (Ss ++ Ts) (k₁ + k₂) := by
  intro pre hpre hav
  obtain ⟨e₁, hv₁, hl₁, hs₁, hm₁⟩ := h₁ pre hpre hav
  obtain ⟨e₂, hv₂, hl₂, hs₂, hm₂⟩ := h₂ (pre ++ e₁) hv₁ (fun A hA => by
    rcases List.mem_append.mp hA with h | h
    · exact hm₁ A h
    · rw [List.map_append]; exact List.mem_append_left _ (hav A h))
  refine ⟨e₁ ++ e₂, by rw [← List.append_assoc]; exact hv₂,
    by rw [List.length_append]; omega, ?_, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact hs₁ s h
    · exact hs₂ s h
  · intro S hS
    rw [← List.append_assoc]
    rcases List.mem_append.mp hS with h | h
    · rw [List.map_append]; exact List.mem_append_left _ (hm₁ S h)
    · exact hm₂ S h

/-- Lemma sharing: sequents derived once become available lines for a subsequent derivation. -/
theorem DerivesL.chain {k₁ k₂ : Nat} {Ss Ts : List (AC0Sequent n)}
    (h₁ : DerivesL cnf avail w Ss k₁) (h₂ : DerivesL cnf (Ss ++ avail) w Ts k₂) :
    DerivesL cnf avail w Ts (k₁ + k₂) :=
  (DerivesL.chain_keep h₁ h₂).subset (fun _ hT => List.mem_append_right _ hT)

/-- Available lines are derivable in zero steps. -/
theorem DerivesL.of_avail {Ss : List (AC0Sequent n)} (h : ∀ S ∈ Ss, S ∈ avail) :
    DerivesL cnf avail w Ss 0 := by
  intro pre hpre hav
  refine ⟨[], by rw [List.append_nil]; exact hpre, Nat.le_refl _, ?_, ?_⟩
  · intro s hs; cases hs
  · intro S hS; rw [List.append_nil]; exact hav S (h S hS)

/-- Generic single-step extension: if the premises `Ss` are derivable and any trace containing
them admits a valid step deriving `S`, then `S` is derivable with one more step. -/
theorem DerivesL.step {k : Nat} {Ss : List (AC0Sequent n)} (S : AC0Sequent n)
    (h : DerivesL cnf avail w Ss k)
    (hstep : ∀ tr : List (AC0Sequent n), (∀ T ∈ Ss, T ∈ tr) →
      ∃ s : AC0FregeStep n, s.isValid cnf tr = true ∧ s.sequent = S)
    (hw : S.size ≤ w) : Derives cnf avail w S (k + 1) := by
  intro pre hpre hav
  obtain ⟨ext, hv, hl, hs, hm⟩ := h pre hpre hav
  obtain ⟨s, hsv, hseq⟩ := hstep _ hm
  refine ⟨ext ++ [s], ?_, ?_, ?_, ?_⟩
  · rw [← List.append_assoc, ac0FregeStepsValid_append, hv, Bool.true_and, ac0FregeRun_nil_eq_map]
    simp only [ac0FregeStepsValid, hsv, Bool.and_self]
  · rw [List.length_append, List.length_singleton]; omega
  · intro t ht
    rcases List.mem_append.mp ht with h' | h'
    · exact hs t h'
    · rw [List.mem_singleton.mp h', hseq]; exact hw
  · intro T hT
    rw [List.mem_singleton.mp hT, ← List.append_assoc, List.map_append, List.map_singleton, hseq]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- Structural rule (weakening, contraction, exchange) on raw sequents. -/
theorem Derives.structRaw {S : AC0Sequent n} {Γ' Δ' : List (AC02Formula n)} {k : Nat}
    (h : Derives cnf avail w S k)
    (hΓ : ∀ x ∈ S.lhs, x ∈ Γ') (hΔ : ∀ x ∈ S.rhs, x ∈ Δ')
    (hxΓ : Γ'.all AC02Formula.hasNoXor = true) (hxΔ : Δ'.all AC02Formula.hasNoXor = true)
    (hw : (⟨Γ', Δ'⟩ : AC0Sequent n).size ≤ w) : Derives cnf avail w ⟨Γ', Δ'⟩ (k + 1) := by
  refine DerivesL.step _ h (fun tr htr => ?_) hw
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr S (List.mem_singleton.mpr rfl))
  refine ⟨.struct i Γ' Δ', ?_, rfl⟩
  simp only [AC0FregeStep.isValid, hi, Bool.and_eq_true]
  exact ⟨⟨⟨(listSubsetBool_ac0_eq_true_iff _ _).mpr hΓ,
    (listSubsetBool_ac0_eq_true_iff _ _).mpr hΔ⟩, hxΓ⟩, hxΔ⟩

/-- Cut rule on raw sequents. -/
theorem Derives.cutRaw {Γ Δ : List (AC02Formula n)} (φ : AC02Formula n) {k₁ k₂ : Nat}
    (h₁ : Derives cnf avail w ⟨Γ, φ :: Δ⟩ k₁) (h₂ : Derives cnf avail w ⟨φ :: Γ, Δ⟩ k₂)
    (hw : (⟨Γ, Δ⟩ : AC0Sequent n).size ≤ w) : Derives cnf avail w ⟨Γ, Δ⟩ (k₁ + k₂ + 1) := by
  refine DerivesL.step _ (DerivesL.cons h₁ h₂) (fun tr htr => ?_) hw
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ List.mem_cons_self)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (htr _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
  refine ⟨.cut i j φ Γ Δ, ?_, rfl⟩
  simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hi, hj⟩

variable {Γ Δ : List (BForm (Fin n))}

/-- Structural rule (weakening, contraction, exchange) on `BForm` sequents. -/
theorem Derives.struct {Γ' Δ' : List (BForm (Fin n))} {k : Nat}
    (h : Derives cnf avail w (bseq Γ Δ) k) (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ')
    (hw : fsum Γ' + fsum Δ' + 1 ≤ w) : Derives cnf avail w (bseq Γ' Δ') (k + 1) :=
  Derives.structRaw h
    (fun x hx => by
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (hΓ φ hφ))
    (fun x hx => by
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (hΔ φ hφ))
    (all_hasNoXor_map_toAC Γ') (all_hasNoXor_map_toAC Δ')
    (Nat.le_trans (Nat.le_of_eq (bseq_size Γ' Δ')) hw)

/-- Cut rule on `BForm` sequents. -/
theorem Derives.cut (φ : BForm (Fin n)) {k₁ k₂ : Nat}
    (h₁ : Derives cnf avail w (bseq Γ (φ :: Δ)) k₁) (h₂ : Derives cnf avail w (bseq (φ :: Γ) Δ) k₂)
    (hw : fsum Γ + fsum Δ + 1 ≤ w) : Derives cnf avail w (bseq Γ Δ) (k₁ + k₂ + 1) :=
  Derives.cutRaw φ.toAC h₁ h₂ (Nat.le_trans (Nat.le_of_eq (bseq_size Γ Δ)) hw)

/-- Identity axiom `φ ⇒ φ`. -/
theorem Derives.axRaw (φ : BForm (Fin n)) (hw : 2 * φ.size + 1 ≤ w) :
    Derives cnf avail w (bseq [φ] [φ]) 1 := by
  refine DerivesL.step _ DerivesL.nil (fun tr _ => ⟨.ax φ.toAC, BForm.toAC_hasNoXor φ, rfl⟩) ?_
  rw [bseq_size]; simp only [fsum_cons, fsum_nil]; omega

/-- Identity axiom with weakening: `Γ ⇒ Δ` whenever some formula occurs on both sides. -/
theorem Derives.ax (φ : BForm (Fin n)) (hΓ : φ ∈ Γ) (hΔ : φ ∈ Δ)
    (hw : fsum Γ + fsum Δ + 1 ≤ w) : Derives cnf avail w (bseq Γ Δ) 2 := by
  have h₁ := size_le_fsum_of_mem hΓ
  have h₂ := size_le_fsum_of_mem hΔ
  exact Derives.struct (Derives.axRaw φ (by omega))
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hΓ)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hΔ) hw

/-- Falsum on the left with weakening: `Γ ⇒ Δ` whenever `⊥ ∈ Γ`. -/
theorem Derives.falseL (hΓ : BForm.cst false ∈ Γ) (hw : fsum Γ + fsum Δ + 1 ≤ w) :
    Derives cnf avail w (bseq Γ Δ) 2 := by
  have h₁ := size_le_fsum_of_mem hΓ
  simp only [BForm.size] at h₁
  have h₀ : Derives cnf avail w (bseq [BForm.cst false] []) 1 := by
    refine DerivesL.step _ DerivesL.nil (fun tr _ => ⟨.constFalseL, rfl, rfl⟩) ?_
    rw [bseq_size]; simp only [fsum_cons, fsum_nil, BForm.size]; omega
  exact Derives.struct h₀ (fun x hx => by rw [List.mem_singleton.mp hx]; exact hΓ)
    (fun x hx => by cases hx) hw

/-- Verum on the right with weakening: `Γ ⇒ Δ` whenever `⊤ ∈ Δ`. -/
theorem Derives.trueR (hΔ : BForm.cst true ∈ Δ) (hw : fsum Γ + fsum Δ + 1 ≤ w) :
    Derives cnf avail w (bseq Γ Δ) 2 := by
  have h₁ := size_le_fsum_of_mem hΔ
  simp only [BForm.size] at h₁
  have h₀ : Derives cnf avail w (bseq [] [BForm.cst true]) 1 := by
    refine DerivesL.step _ DerivesL.nil (fun tr _ => ⟨.constTrueR, rfl, rfl⟩) ?_
    rw [bseq_size]; simp only [fsum_cons, fsum_nil, BForm.size]; omega
  exact Derives.struct h₀ (fun x hx => by cases hx)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hΔ) hw

/-- Negation-left rule. -/
theorem Derives.negL (φ : BForm (Fin n)) {k : Nat}
    (h : Derives cnf avail w (bseq Γ (φ :: Δ)) k)
    (hw : fsum (BForm.neg φ :: Γ) + fsum Δ + 1 ≤ w) :
    Derives cnf avail w (bseq (BForm.neg φ :: Γ) Δ) (k + 1) := by
  refine DerivesL.step _ h (fun tr htr => ?_) (Nat.le_trans (Nat.le_of_eq (bseq_size _ _)) hw)
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ (List.mem_singleton.mpr rfl))
  refine ⟨.negL i φ.toAC (Γ.map BForm.toAC) (Δ.map BForm.toAC), ?_, rfl⟩
  simp only [AC0FregeStep.isValid, decide_eq_true_eq]
  exact hi

/-- Negation-right rule. -/
theorem Derives.negR (φ : BForm (Fin n)) {k : Nat}
    (h : Derives cnf avail w (bseq (φ :: Γ) Δ) k)
    (hw : fsum Γ + fsum (BForm.neg φ :: Δ) + 1 ≤ w) :
    Derives cnf avail w (bseq Γ (BForm.neg φ :: Δ)) (k + 1) := by
  refine DerivesL.step _ h (fun tr htr => ?_) (Nat.le_trans (Nat.le_of_eq (bseq_size _ _)) hw)
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ (List.mem_singleton.mpr rfl))
  refine ⟨.negR i φ.toAC (Γ.map BForm.toAC) (Δ.map BForm.toAC), ?_, rfl⟩
  simp only [AC0FregeStep.isValid, decide_eq_true_eq]
  exact hi

/-- Conjunction-left rule selecting the first conjunct. -/
theorem Derives.andL₁ (φ ψ : BForm (Fin n)) {k : Nat}
    (h : Derives cnf avail w (bseq (φ :: Γ) Δ) k)
    (hw : fsum (BForm.and φ ψ :: Γ) + fsum Δ + 1 ≤ w) :
    Derives cnf avail w (bseq (BForm.and φ ψ :: Γ) Δ) (k + 1) := by
  refine DerivesL.step _ h (fun tr htr => ?_) (Nat.le_trans (Nat.le_of_eq (bseq_size _ _)) hw)
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ (List.mem_singleton.mpr rfl))
  refine ⟨.andL i 0 [φ.toAC, ψ.toAC] (Γ.map BForm.toAC) (Δ.map BForm.toAC), ?_, rfl⟩
  simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_cons,
    List.all_nil, Bool.and_true, BForm.toAC_hasNoXor]
  exact ⟨by simp only [List.length_cons, List.length_nil]; omega, hi⟩

/-- Conjunction-left rule selecting the second conjunct. -/
theorem Derives.andL₂ (φ ψ : BForm (Fin n)) {k : Nat}
    (h : Derives cnf avail w (bseq (ψ :: Γ) Δ) k)
    (hw : fsum (BForm.and φ ψ :: Γ) + fsum Δ + 1 ≤ w) :
    Derives cnf avail w (bseq (BForm.and φ ψ :: Γ) Δ) (k + 1) := by
  refine DerivesL.step _ h (fun tr htr => ?_) (Nat.le_trans (Nat.le_of_eq (bseq_size _ _)) hw)
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ (List.mem_singleton.mpr rfl))
  refine ⟨.andL i 1 [φ.toAC, ψ.toAC] (Γ.map BForm.toAC) (Δ.map BForm.toAC), ?_, rfl⟩
  simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_cons,
    List.all_nil, Bool.and_true, BForm.toAC_hasNoXor]
  exact ⟨by simp only [List.length_cons, List.length_nil]; omega, hi⟩

/-- Conjunction-right rule. -/
theorem Derives.andR (φ ψ : BForm (Fin n)) {k₁ k₂ : Nat}
    (h₁ : Derives cnf avail w (bseq Γ (φ :: Δ)) k₁) (h₂ : Derives cnf avail w (bseq Γ (ψ :: Δ)) k₂)
    (hw : fsum Γ + fsum (BForm.and φ ψ :: Δ) + 1 ≤ w) :
    Derives cnf avail w (bseq Γ (BForm.and φ ψ :: Δ)) (k₁ + k₂ + 1) := by
  refine DerivesL.step _ (DerivesL.cons h₁ h₂) (fun tr htr => ?_)
    (Nat.le_trans (Nat.le_of_eq (bseq_size _ _)) hw)
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ List.mem_cons_self)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (htr _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
  refine ⟨.andR [i, j] [φ.toAC, ψ.toAC] (Γ.map BForm.toAC) (Δ.map BForm.toAC), ?_, rfl⟩
  simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.zip_cons_cons,
    List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, all_hasNoXor_map_toAC,
    List.length_cons, List.length_nil]
  exact ⟨trivial, hi, hj⟩

/-- Disjunction-left rule. -/
theorem Derives.orL (φ ψ : BForm (Fin n)) {k₁ k₂ : Nat}
    (h₁ : Derives cnf avail w (bseq (φ :: Γ) Δ) k₁) (h₂ : Derives cnf avail w (bseq (ψ :: Γ) Δ) k₂)
    (hw : fsum (BForm.or φ ψ :: Γ) + fsum Δ + 1 ≤ w) :
    Derives cnf avail w (bseq (BForm.or φ ψ :: Γ) Δ) (k₁ + k₂ + 1) := by
  refine DerivesL.step _ (DerivesL.cons h₁ h₂) (fun tr htr => ?_)
    (Nat.le_trans (Nat.le_of_eq (bseq_size _ _)) hw)
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ List.mem_cons_self)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (htr _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
  refine ⟨.orL [i, j] [φ.toAC, ψ.toAC] (Γ.map BForm.toAC) (Δ.map BForm.toAC), ?_, rfl⟩
  simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.zip_cons_cons,
    List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, all_hasNoXor_map_toAC,
    List.length_cons, List.length_nil]
  exact ⟨trivial, hi, hj⟩

/-- Disjunction-right rule selecting the first disjunct. -/
theorem Derives.orR₁ (φ ψ : BForm (Fin n)) {k : Nat}
    (h : Derives cnf avail w (bseq Γ (φ :: Δ)) k)
    (hw : fsum Γ + fsum (BForm.or φ ψ :: Δ) + 1 ≤ w) :
    Derives cnf avail w (bseq Γ (BForm.or φ ψ :: Δ)) (k + 1) := by
  refine DerivesL.step _ h (fun tr htr => ?_) (Nat.le_trans (Nat.le_of_eq (bseq_size _ _)) hw)
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ (List.mem_singleton.mpr rfl))
  refine ⟨.orR i 0 [φ.toAC, ψ.toAC] (Γ.map BForm.toAC) (Δ.map BForm.toAC), ?_, rfl⟩
  simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_cons,
    List.all_nil, Bool.and_true, BForm.toAC_hasNoXor]
  exact ⟨by simp only [List.length_cons, List.length_nil]; omega, hi⟩

/-- Disjunction-right rule selecting the second disjunct. -/
theorem Derives.orR₂ (φ ψ : BForm (Fin n)) {k : Nat}
    (h : Derives cnf avail w (bseq Γ (ψ :: Δ)) k)
    (hw : fsum Γ + fsum (BForm.or φ ψ :: Δ) + 1 ≤ w) :
    Derives cnf avail w (bseq Γ (BForm.or φ ψ :: Δ)) (k + 1) := by
  refine DerivesL.step _ h (fun tr htr => ?_) (Nat.le_trans (Nat.le_of_eq (bseq_size _ _)) hw)
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ (List.mem_singleton.mpr rfl))
  refine ⟨.orR i 1 [φ.toAC, ψ.toAC] (Γ.map BForm.toAC) (Δ.map BForm.toAC), ?_, rfl⟩
  simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_cons,
    List.all_nil, Bool.and_true, BForm.toAC_hasNoXor]
  exact ⟨by simp only [List.length_cons, List.length_nil]; omega, hi⟩

end Rules

/-! ### CNF Clause Axioms, Derived Rules, and Extraction of Refutations -/

/-- A CNF literal as a `BForm`. -/
def litB {n : Nat} (l : Lit n) : BForm (Fin n) :=
  if l.sign then .var l.var else .neg (.var l.var)

/-- The `BForm` literal embeds to the `AC02Formula` literal `litToAC02`. -/
theorem litB_toAC {n : Nat} (l : Lit n) : (litB l).toAC = litToAC02 l := by
  unfold litB litToAC02
  cases l.sign <;> rfl

/-- A `BForm` literal has size at most `2`. -/
theorem litB_size_le {n : Nat} (l : Lit n) : (litB l).size ≤ 2 := by
  unfold litB
  cases l.sign <;> simp only [Bool.false_eq_true, ↓reduceIte, BForm.size] <;> omega

/-- The list-level XOR-freeness check agrees with `List.all`. -/
theorem allNoXor_eq_all {n : Nat} (fs : List (AC02Formula n)) :
    AC02Formula.hasNoXor.allNoXor fs = fs.all AC02Formula.hasNoXor := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [AC02Formula.hasNoXor.allNoXor, List.all_cons, ih]

/-- If a list has a Boolean test failing on the whole, some member fails it. -/
theorem exists_false_of_all_false {α : Type} (p : α → Bool) :
    ∀ l : List α, l.all p = false → ∃ x ∈ l, p x = false
  | [], h => by cases h
  | x :: l, h => by
      rw [List.all_cons, Bool.and_eq_false_iff] at h
      rcases h with h | h
      · exact ⟨x, List.mem_cons_self, h⟩
      · obtain ⟨y, hy, hpy⟩ := exists_false_of_all_false p l h
        exact ⟨y, List.mem_cons_of_mem _ hy, hpy⟩

/-- Premise indices for an unbounded fan-in left rule: if every premise occurs in the trace, a
matching index list exists. -/
theorem exists_premise_idxs {n : Nat} (tr : List (AC0Sequent n)) (Γ Δ : List (AC02Formula n)) :
    ∀ fs : List (AC02Formula n), (∀ f ∈ fs, (⟨f :: Γ, Δ⟩ : AC0Sequent n) ∈ tr) →
      ∃ idxs : List Nat, idxs.length = fs.length ∧
        ∀ p ∈ idxs.zip fs, tr[p.1]? = some ⟨p.2 :: Γ, Δ⟩
  | [], _ => ⟨[], rfl, fun _ hp => by cases hp⟩
  | f :: fs, h => by
      obtain ⟨idxs, hl, ha⟩ :=
        exists_premise_idxs tr Γ Δ fs (fun g hg => h g (List.mem_cons_of_mem _ hg))
      obtain ⟨i, hi⟩ := List.getElem?_of_mem (h f List.mem_cons_self)
      refine ⟨i :: idxs, by simp only [List.length_cons, hl], ?_⟩
      intro p hp
      rw [List.zip_cons_cons] at hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hi
      · exact ha p hp'

section ClauseAndExtraction

variable {n : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)} {w : Nat}

/-- **Clause axioms:** every clause `c` of `cnf` yields the sequent `⇒ l₁, …, l_k` listing its
literals on the right, in `2 * |c| + 4` steps. -/
theorem Derives.clause {c : Clause n} (hc : c ∈ cnf) (hw : 2 * fsum (c.map litB) + 2 ≤ w) :
    Derives cnf avail w (bseq [] (c.map litB)) (2 * c.length + 4) := by
  have hΔ : (c.map litB).map BForm.toAC = c.map litToAC02 := by
    rw [List.map_map]
    exact List.map_congr_left (fun l _ => litB_toAC l)
  have hsz : AC02Formula.size.sumSize (c.map litToAC02) = fsum (c.map litB) := by
    rw [← hΔ, sumSize_map_toAC]
  have hcl : (clauseToAC02 c).size = 1 + fsum (c.map litB) := by
    simp only [clauseToAC02, AC02Formula.size, hsz]
  have h_hyp : Derives cnf avail w ⟨[], [clauseToAC02 c]⟩ 1 := by
    refine DerivesL.step _ DerivesL.nil (fun tr _ => ⟨.hyp c, decide_eq_true hc, rfl⟩) ?_
    simp only [AC0Sequent.size, AC02Formula.size.sumSize, hcl]; omega
  have hprem : ∀ c' : Clause n, (∀ l ∈ c', l ∈ c) →
      DerivesL cnf avail w (c'.map fun l => bseq [litB l] (c.map litB)) (2 * c'.length) := by
    intro c'
    induction c' with
    | nil => intro _; exact DerivesL.nil
    | cons l c' ih =>
        intro hsub
        have hl : litB l ∈ c.map litB := List.mem_map_of_mem (hsub l List.mem_cons_self)
        have hsl := size_le_fsum_of_mem hl
        have h₁ : Derives cnf avail w (bseq [litB l] (c.map litB)) 2 :=
          Derives.ax (litB l) (List.mem_singleton.mpr rfl) hl
            (by simp only [fsum_cons, fsum_nil]; omega)
        exact (DerivesL.cons h₁ (ih fun x hx => hsub x (List.mem_cons_of_mem _ hx))).steps_le
          (by simp only [List.length_cons]; omega)
  have h_or : Derives cnf avail w ⟨[clauseToAC02 c], (c.map litB).map BForm.toAC⟩
      (2 * c.length + 1) := by
    refine DerivesL.step _ (hprem c fun _ h => h) (fun tr htr => ?_) ?_
    · obtain ⟨idxs, hl, ha⟩ := exists_premise_idxs tr [] ((c.map litB).map BForm.toAC)
        (c.map litToAC02) (fun f hf => by
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
          have := htr _ (List.mem_map_of_mem (f := fun l => bseq [litB l] (c.map litB)) hl)
          rw [← litB_toAC]; exact this)
      refine ⟨.orL idxs (c.map litToAC02) [] ((c.map litB).map BForm.toAC), ?_, rfl⟩
      simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_nil,
        all_hasNoXor_map_toAC, List.all_eq_true]
      exact ⟨⟨⟨hl, trivial⟩, trivial⟩, fun p hp => ha p hp⟩
    · simp only [AC0Sequent.size, AC02Formula.size.sumSize, hcl, sumSize_map_toAC]; omega
  have h_w : Derives cnf avail w ⟨[], clauseToAC02 c :: (c.map litB).map BForm.toAC⟩ 2 := by
    refine Derives.structRaw h_hyp (fun x hx => by cases hx)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self) rfl ?_ ?_
    · rw [List.all_cons, all_hasNoXor_map_toAC, Bool.and_true]
      simp only [clauseToAC02, AC02Formula.hasNoXor, allNoXor_eq_all]
      rw [← hΔ]; exact all_hasNoXor_map_toAC _
    · simp only [AC0Sequent.size, AC02Formula.size.sumSize, hcl, sumSize_map_toAC]; omega
  refine (Derives.cutRaw (clauseToAC02 c) h_w h_or ?_).steps_le (by omega)
  simp only [AC0Sequent.size, AC02Formula.size.sumSize, sumSize_map_toAC]; omega

/-- The size fold over a trace is bounded by the number of lines times the maximum width. -/
theorem foldl_size_le (w : Nat) : ∀ (l : List (AC0Sequent n)) (acc : Nat),
    (∀ S ∈ l, S.size ≤ w) → l.foldl (fun a S => a + S.size) acc ≤ acc + l.length * w
  | [], _, _ => by simp only [List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
  | S :: l, acc, h => by
      have ih := foldl_size_le w l (acc + S.size) (fun T hT => h T (List.mem_cons_of_mem _ hT))
      have hS := h S List.mem_cons_self
      simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
      omega

/-- **Extraction of a refutation:** a derivation of the empty sequent within `k` steps of width
`w` yields a concrete `FregeRefutation` of symbol size at most `k * w + 2`. -/
theorem Derives.toRefutation {k : Nat} (h : Derives cnf [] w ⟨[], []⟩ k) :
    ∃ π : FregeRefutation cnf, π.symbolSize ≤ k * w + 2 := by
  obtain ⟨ext, hv, hl, hs, hm⟩ := h [] rfl (fun _ hA => by cases hA)
  rw [List.nil_append] at hv hm
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (hm _ (List.mem_singleton.mpr rfl))
  have hfin : (AC0FregeStep.struct i [] [] : AC0FregeStep n).isValid cnf
      (ext.map AC0FregeStep.sequent) = true := by
    simp only [AC0FregeStep.isValid, hi, Bool.and_eq_true]
    exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  have hvalid : ac0FregeStepsValid cnf [] (ext ++ [AC0FregeStep.struct i [] []]) = true := by
    rw [ac0FregeStepsValid_append, hv, Bool.true_and, ac0FregeRun_nil_eq_map]
    simp only [ac0FregeStepsValid, hfin, Bool.and_self]
  have hrun : ac0FregeRun [] (ext ++ [AC0FregeStep.struct i [] []]) =
      ext.map AC0FregeStep.sequent ++ [⟨[], []⟩] := by
    rw [ac0FregeRun_nil_eq_map, List.map_append]; rfl
  refine ⟨⟨ext ++ [AC0FregeStep.struct i [] []], hvalid,
    List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩, ?_⟩
  · rw [hrun, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_of_eq (List.length_map _)),
      List.length_map, Nat.sub_self]
    rfl
  · show (ac0FregeRun [] (ext ++ [AC0FregeStep.struct i [] []])).foldl
      (fun acc S => acc + S.size) 0 + 1 ≤ k * w + 2
    rw [hrun, List.foldl_append]
    have hb := foldl_size_le w (ext.map AC0FregeStep.sequent) 0 (fun S hS => by
      obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hS
      exact hs s hs')
    rw [List.length_map, Nat.zero_add] at hb
    have hmul : ext.length * w ≤ k * w := Nat.mul_le_mul_right w hl
    have h1 : (⟨[], []⟩ : AC0Sequent n).size = 1 := rfl
    simp only [List.foldl_cons, List.foldl_nil, h1]
    omega

variable {Γ Δ : List (BForm (Fin n))}

/-- Inverse of negation-right: from `Γ ⇒ ¬φ, Δ` derive `φ, Γ ⇒ Δ`. -/
theorem Derives.negR_inv (φ : BForm (Fin n)) {k : Nat}
    (h : Derives cnf avail w (bseq Γ (BForm.neg φ :: Δ)) k)
    (hw : fsum (BForm.neg φ :: φ :: Γ) + fsum (φ :: Δ) + 1 ≤ w) :
    Derives cnf avail w (bseq (φ :: Γ) Δ) (k + 5) := by
  simp only [fsum_cons, BForm.size] at hw
  have h₁ : Derives cnf avail w (bseq (φ :: Γ) (φ :: Δ)) 2 :=
    Derives.ax φ List.mem_cons_self List.mem_cons_self (by simp only [fsum_cons]; omega)
  have h₂ : Derives cnf avail w (bseq (BForm.neg φ :: φ :: Γ) Δ) 3 :=
    Derives.negL φ h₁ (by simp only [fsum_cons, BForm.size]; omega)
  have h₃ : Derives cnf avail w (bseq (φ :: Γ) (BForm.neg φ :: Δ)) (k + 1) :=
    Derives.struct h (fun x hx => List.mem_cons_of_mem _ hx) (fun x hx => hx)
      (by simp only [fsum_cons, BForm.size]; omega)
  exact (Derives.cut (BForm.neg φ) h₃ h₂ (by simp only [fsum_cons]; omega)).steps_le (by omega)

/-- Inverse of negation-left: from `¬φ, Γ ⇒ Δ` derive `Γ ⇒ φ, Δ`. -/
theorem Derives.negL_inv (φ : BForm (Fin n)) {k : Nat}
    (h : Derives cnf avail w (bseq (BForm.neg φ :: Γ) Δ) k)
    (hw : fsum (φ :: Γ) + fsum (BForm.neg φ :: φ :: Δ) + 1 ≤ w) :
    Derives cnf avail w (bseq Γ (φ :: Δ)) (k + 5) := by
  simp only [fsum_cons, BForm.size] at hw
  have h₁ : Derives cnf avail w (bseq (φ :: Γ) (φ :: Δ)) 2 :=
    Derives.ax φ List.mem_cons_self List.mem_cons_self (by simp only [fsum_cons]; omega)
  have h₂ : Derives cnf avail w (bseq Γ (BForm.neg φ :: φ :: Δ)) 3 :=
    Derives.negR φ h₁ (by simp only [fsum_cons, BForm.size]; omega)
  have h₃ : Derives cnf avail w (bseq (BForm.neg φ :: Γ) (φ :: Δ)) (k + 1) :=
    Derives.struct h (fun x hx => hx) (fun x hx => List.mem_cons_of_mem _ hx)
      (by simp only [fsum_cons, BForm.size]; omega)
  exact (Derives.cut (BForm.neg φ) h₂ h₃ (by simp only [fsum_cons]; omega)).steps_le (by omega)

end ClauseAndExtraction

/-! ## Section 4: Kalmár Evaluation and Truth-Table Completeness over Substituted Atoms -/

/-- Substitution sending template variable `i` to the `i`-th atom (`⊥` beyond the list). -/
def atomσ {n : Nat} (atoms : List (BForm (Fin n))) : Nat → BForm (Fin n) :=
  fun i => atoms.getD i (.cst false)

/-- Assignment sending template variable `i` to the `i`-th Boolean (`false` beyond the list). -/
def asg (bs : List Bool) : Nat → Bool :=
  fun i => bs.getD i false

/-- Reading a list beyond its length returns the default (choice-free). -/
theorem getD_of_length_le {α : Type} (d : α) :
    ∀ (l : List α) (i : Nat), l.length ≤ i → l.getD i d = d
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, i + 1, h => by
      rw [List.getD_cons_succ]
      exact getD_of_length_le d l i (Nat.le_of_succ_le_succ h)

/-- Atoms assigned `true` by `bs`, accumulated onto `P`. -/
def ctxP {α : Type} : List α → List Bool → List α → List α
  | A :: As, true :: bs, P => ctxP As bs (A :: P)
  | _ :: As, false :: bs, P => ctxP As bs P
  | _, _, P => P

/-- Atoms assigned `false` by `bs`, accumulated onto `N`. -/
def ctxN {α : Type} : List α → List Bool → List α → List α
  | _ :: As, true :: bs, N => ctxN As bs N
  | A :: As, false :: bs, N => ctxN As bs (A :: N)
  | _, _, N => N

/-- The accumulator is contained in `ctxP`. -/
theorem mem_ctxP_of_mem {α : Type} {x : α} :
    ∀ (As : List α) (bs : List Bool) (P : List α), x ∈ P → x ∈ ctxP As bs P
  | [], _, _, h => h
  | _ :: _, [], _, h => h
  | _ :: As, true :: bs, _, h => mem_ctxP_of_mem As bs _ (List.mem_cons_of_mem _ h)
  | _ :: As, false :: bs, _, h => mem_ctxP_of_mem As bs _ h

/-- The accumulator is contained in `ctxN`. -/
theorem mem_ctxN_of_mem {α : Type} {x : α} :
    ∀ (As : List α) (bs : List Bool) (N : List α), x ∈ N → x ∈ ctxN As bs N
  | [], _, _, h => h
  | _ :: _, [], _, h => h
  | _ :: As, true :: bs, _, h => mem_ctxN_of_mem As bs _ h
  | _ :: As, false :: bs, _, h => mem_ctxN_of_mem As bs _ (List.mem_cons_of_mem _ h)

/-- Each atom lands in `ctxP` or `ctxN` according to its assigned truth value. -/
theorem ctx_spec {α : Type} (d : α) :
    ∀ (As : List α) (bs : List Bool) (P N : List α) (i : Nat), i < As.length →
      bs.length = As.length →
      (bs.getD i false = true → As.getD i d ∈ ctxP As bs P) ∧
      (bs.getD i false = false → As.getD i d ∈ ctxN As bs N)
  | [], _, _, _, _, hi, _ => by cases hi
  | _ :: _, [], _, _, _, _, hl => by cases hl
  | A :: As, true :: bs, P, N, 0, _, _ =>
      ⟨fun _ => mem_ctxP_of_mem As bs _ List.mem_cons_self,
        fun h => (by rw [List.getD_cons_zero] at h; cases h)⟩
  | A :: As, false :: bs, P, N, 0, _, _ =>
      ⟨fun h => (by rw [List.getD_cons_zero] at h; cases h),
        fun _ => mem_ctxN_of_mem As bs _ List.mem_cons_self⟩
  | A :: As, true :: bs, P, N, i + 1, hi, hl =>
      ctx_spec d As bs (A :: P) N i (Nat.lt_of_succ_lt_succ hi) (Nat.succ.inj hl)
  | A :: As, false :: bs, P, N, i + 1, hi, hl =>
      ctx_spec d As bs P (A :: N) i (Nat.lt_of_succ_lt_succ hi) (Nat.succ.inj hl)

/-- The two contexts together have the total size of the atoms plus the accumulators. -/
theorem fsum_ctx {α : Type} :
    ∀ (As : List (BForm α)) (bs : List Bool) (P N : List (BForm α)), bs.length = As.length →
      fsum (ctxP As bs P) + fsum (ctxN As bs N) = fsum As + fsum P + fsum N
  | [], [], _, _, _ => by simp only [ctxP, ctxN, fsum_nil, Nat.zero_add]
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | A :: As, true :: bs, P, N, h => by
      have ih := fsum_ctx As bs (A :: P) N (Nat.succ.inj h)
      simp only [ctxP, ctxN, fsum_cons] at ih ⊢
      omega
  | A :: As, false :: bs, P, N, h => by
      have ih := fsum_ctx As bs P (A :: N) (Nat.succ.inj h)
      simp only [ctxP, ctxN, fsum_cons] at ih ⊢
      omega

section Kalmar

variable {n : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)} {w : Nat}

/-- **Kalmár evaluation lemma:** under an assignment `a` of the template variables whose true
atoms all occur in `P` and whose false atoms occur in `N` (or are literally `⊥`), a substituted
template is derivable on the right if it evaluates to `true` and refutable on the left if it
evaluates to `false`, in `2 * T.size` steps. -/
theorem kalmar {σ : Nat → BForm (Fin n)} {a : Nat → Bool} {P N : List (BForm (Fin n))}
    (H : ∀ i, (a i = true → σ i ∈ P) ∧ (a i = false → σ i ∈ N ∨ σ i = BForm.cst false))
    (T : BForm Nat) (hw : fsum P + fsum N + (T.subst σ).size + 1 ≤ w) :
    (T.eval a = true → Derives cnf avail w (bseq P (T.subst σ :: N)) (2 * T.size)) ∧
    (T.eval a = false → Derives cnf avail w (bseq (T.subst σ :: P) N) (2 * T.size)) := by
  induction T with
  | var i =>
      simp only [BForm.subst, BForm.eval, BForm.size] at hw ⊢
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact Derives.ax (σ i) ((H i).1 h) List.mem_cons_self (by simp only [fsum_cons]; omega)
      · rcases (H i).2 h with hN | hbot
        · exact Derives.ax (σ i) List.mem_cons_self hN (by simp only [fsum_cons]; omega)
        · rw [hbot] at hw ⊢
          exact Derives.falseL List.mem_cons_self (by simp only [fsum_cons]; omega)
  | cst b =>
      simp only [BForm.subst, BForm.eval, BForm.size] at hw ⊢
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [h]; exact Derives.trueR List.mem_cons_self (by simp only [fsum_cons, BForm.size]; omega)
      · rw [h]; exact Derives.falseL List.mem_cons_self (by simp only [fsum_cons, BForm.size]; omega)
  | neg T ih =>
      simp only [BForm.subst, BForm.eval, BForm.size] at hw ⊢
      have ih' := ih (by omega)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hT : T.eval a = false := by cases hT : T.eval a <;> simp_all
        exact (Derives.negR _ (ih'.2 hT) (by simp only [fsum_cons, BForm.size]; omega)).steps_le
          (by omega)
      · have hT : T.eval a = true := by cases hT : T.eval a <;> simp_all
        exact (Derives.negL _ (ih'.1 hT) (by simp only [fsum_cons, BForm.size]; omega)).steps_le
          (by omega)
  | and T₁ T₂ ih₁ ih₂ =>
      simp only [BForm.subst, BForm.eval, BForm.size] at hw ⊢
      have ih₁' := ih₁ (by omega)
      have ih₂' := ih₂ (by omega)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [Bool.and_eq_true] at h
        exact (Derives.andR _ _ (ih₁'.1 h.1) (ih₂'.1 h.2)
          (by simp only [fsum_cons, BForm.size]; omega)).steps_le (by omega)
      · rw [Bool.and_eq_false_iff] at h
        rcases h with h | h
        · exact (Derives.andL₁ _ _ (ih₁'.2 h)
            (by simp only [fsum_cons, BForm.size]; omega)).steps_le (by omega)
        · exact (Derives.andL₂ _ _ (ih₂'.2 h)
            (by simp only [fsum_cons, BForm.size]; omega)).steps_le (by omega)
  | or T₁ T₂ ih₁ ih₂ =>
      simp only [BForm.subst, BForm.eval, BForm.size] at hw ⊢
      have ih₁' := ih₁ (by omega)
      have ih₂' := ih₂ (by omega)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [Bool.or_eq_true] at h
        rcases h with h | h
        · exact (Derives.orR₁ _ _ (ih₁'.1 h)
            (by simp only [fsum_cons, BForm.size]; omega)).steps_le (by omega)
        · exact (Derives.orR₂ _ _ (ih₂'.1 h)
            (by simp only [fsum_cons, BForm.size]; omega)).steps_le (by omega)
      · rw [Bool.or_eq_false_iff] at h
        exact (Derives.orL _ _ (ih₁'.2 h.1) (ih₂'.2 h.2)
          (by simp only [fsum_cons, BForm.size]; omega)).steps_le (by omega)

/-- **Case split on a list of atoms by cuts:** if the sequent is derivable in `k` steps under
every truth assignment to the atoms (true atoms added on the left, false atoms on the right),
then it is derivable outright in fewer than `2 ^ |atoms| * (k + 1)` steps. -/
theorem Derives.caseSplit (As : List (BForm (Fin n))) :
    ∀ (P N Γ Δ : List (BForm (Fin n))) (k : Nat),
      (∀ bs : List Bool, bs.length = As.length →
        Derives cnf avail w (bseq (ctxP As bs P ++ Γ) (ctxN As bs N ++ Δ)) k) →
      fsum As + fsum P + fsum N + fsum Γ + fsum Δ + 1 ≤ w →
      Derives cnf avail w (bseq (P ++ Γ) (N ++ Δ)) (2 ^ As.length * (k + 1) - 1) := by
  induction As with
  | nil =>
      intro P N Γ Δ k h _
      exact (h [] rfl).steps_le (by simp only [List.length_nil, Nat.pow_zero, Nat.one_mul]; omega)
  | cons A As ih =>
      intro P N Γ Δ k h hw
      simp only [fsum_cons] at hw
      have hT := ih (A :: P) N Γ Δ k
        (fun bs hbs => h (true :: bs) (by simp only [List.length_cons, hbs]))
        (by simp only [fsum_cons]; omega)
      have hF := ih P (A :: N) Γ Δ k
        (fun bs hbs => h (false :: bs) (by simp only [List.length_cons, hbs]))
        (by simp only [fsum_cons]; omega)
      have hX : 1 ≤ 2 ^ As.length * (k + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos k)
      have hE : 2 ^ (A :: As).length * (k + 1) = 2 * (2 ^ As.length * (k + 1)) := by
        rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ As.length) 2, Nat.mul_assoc]
      refine (Derives.cut (Γ := P ++ Γ) (Δ := N ++ Δ) A hF hT
        (by simp only [fsum_append]; omega)).steps_le ?_
      rw [hE]
      generalize 2 ^ As.length * (k + 1) = X at hX ⊢
      omega

/-- **Truth-table completeness over substituted atoms:** if a template sequent `Γ ⇒ Δ` over
template variables `0, …, |atoms| - 1` is valid under every Boolean assignment, then its
substitution instance at `atoms` is derivable in `2 ^ |atoms| * (2 * M + 2)` steps, where `M`
bounds the template sizes. -/
theorem derives_of_valid (atoms : List (BForm (Fin n))) (Γ Δ : List (BForm Nat)) (M : Nat)
    (hvalid : ∀ bs : List Bool, bs.length = atoms.length →
      (∀ γ ∈ Γ, γ.eval (asg bs) = true) → ∃ δ ∈ Δ, δ.eval (asg bs) = true)
    (hM : ∀ T ∈ Γ ++ Δ, T.size ≤ M)
    (hw : fsum atoms + fsum (Γ.map (BForm.subst (atomσ atoms))) +
      fsum (Δ.map (BForm.subst (atomσ atoms))) + 1 ≤ w) :
    Derives cnf avail w
      (bseq (Γ.map (BForm.subst (atomσ atoms))) (Δ.map (BForm.subst (atomσ atoms))))
      (2 ^ atoms.length * (2 * M + 2)) := by
  refine (Derives.caseSplit atoms [] [] _ _ (2 * M + 1) (fun bs hbs => ?_)
    (by simp only [fsum_nil]; omega)).steps_le (Nat.sub_le _ _)
  have hctx := fsum_ctx atoms bs [] [] hbs
  simp only [fsum_nil, Nat.add_zero] at hctx
  have H : ∀ i, (asg bs i = true → atomσ atoms i ∈ ctxP atoms bs []) ∧
      (asg bs i = false → atomσ atoms i ∈ ctxN atoms bs [] ∨ atomσ atoms i = BForm.cst false) := by
    intro i
    rcases Nat.lt_or_ge i atoms.length with hi | hi
    · have hs := ctx_spec (BForm.cst false) atoms bs [] [] i hi hbs
      exact ⟨hs.1, fun h => Or.inl (hs.2 h)⟩
    · refine ⟨fun h => ?_, fun _ => Or.inr ?_⟩
      · have : bs.getD i false = false := getD_of_length_le _ _ _ (by omega)
        simp only [asg, this] at h
        cases h
      · exact getD_of_length_le _ _ _ hi
  cases hall : Γ.all (fun γ => γ.eval (asg bs)) with
  | true =>
      obtain ⟨δ, hδ, hev⟩ := hvalid bs hbs (fun γ hγ => List.all_eq_true.mp hall γ hγ)
      have hmem : δ.subst (atomσ atoms) ∈ Δ.map (BForm.subst (atomσ atoms)) :=
        List.mem_map_of_mem hδ
      have hsz := size_le_fsum_of_mem hmem
      have hδM := hM δ (List.mem_append_right _ hδ)
      refine (Derives.struct ((kalmar H δ (by omega)).1 hev)
        (fun x hx => List.mem_append_left _ hx)
        (fun x hx => ?_) (by simp only [fsum_append]; omega)).steps_le (by omega)
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_append_right _ hmem
      · exact List.mem_append_left _ hx'
  | false =>
      obtain ⟨γ, hγ, hev⟩ := exists_false_of_all_false _ Γ hall
      have hmem : γ.subst (atomσ atoms) ∈ Γ.map (BForm.subst (atomσ atoms)) :=
        List.mem_map_of_mem hγ
      have hsz := size_le_fsum_of_mem hmem
      have hγM := hM γ (List.mem_append_left _ hγ)
      refine (Derives.struct ((kalmar H γ (by omega)).2 hev)
        (fun x hx => ?_) (fun x hx => List.mem_append_left _ hx)
        (by simp only [fsum_append]; omega)).steps_le (by omega)
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_append_right _ hmem
      · exact List.mem_append_left _ hx'

/-- Truth-table completeness with the substitution instances supplied up to equality. -/
theorem derives_of_valid_eq (atoms : List (BForm (Fin n))) (Γt Δt : List (BForm Nat)) (M : Nat)
    {Γ Δ : List (BForm (Fin n))}
    (hΓ : Γ = Γt.map (BForm.subst (atomσ atoms))) (hΔ : Δ = Δt.map (BForm.subst (atomσ atoms)))
    (hvalid : ∀ bs : List Bool, bs.length = atoms.length →
      (∀ γ ∈ Γt, γ.eval (asg bs) = true) → ∃ δ ∈ Δt, δ.eval (asg bs) = true)
    (hM : ∀ T ∈ Γt ++ Δt, T.size ≤ M)
    (hw : fsum atoms + fsum Γ + fsum Δ + 1 ≤ w) :
    Derives cnf avail w (bseq Γ Δ) (2 ^ atoms.length * (2 * M + 2)) := by
  subst hΓ hΔ
  exact derives_of_valid atoms Γt Δt M hvalid hM hw

end Kalmar

/-! ## Section 5: Bit-Vector Formulas, Ripple-Carry Addition, and Truth-Table Predicates -/

namespace BForm

variable {α β : Type}

/-- Exclusive or of two formulas. -/
def xor2 (u v : BForm α) : BForm α := or (and u (neg v)) (and (neg u) v)

/-- Sum bit of a full adder: exclusive or of three formulas. -/
def xor3 (x y c : BForm α) : BForm α := xor2 (xor2 x y) c

/-- Carry bit of a full adder: majority of three formulas, with the carry-in occurring once. -/
def maj (x y c : BForm α) : BForm α := or (and x y) (and (or x y) c)

/-- Evaluation of the full-adder sum bit. -/
theorem eval_xor3 (a : α → Bool) (x y c : BForm α) :
    (xor3 x y c).eval a = xor (xor (x.eval a) (y.eval a)) (c.eval a) := by
  simp only [xor3, xor2, eval]
  cases x.eval a <;> cases y.eval a <;> cases c.eval a <;> rfl

/-- Evaluation of the full-adder carry bit. -/
theorem eval_maj (a : α → Bool) (x y c : BForm α) :
    (maj x y c).eval a = ((x.eval a && y.eval a) || ((x.eval a || y.eval a) && c.eval a)) := rfl

/-- Size of the full-adder sum bit. -/
theorem size_xor3 (x y c : BForm α) :
    (xor3 x y c).size = 4 * x.size + 4 * y.size + 2 * c.size + 15 := by
  simp only [xor3, xor2, size]; omega

/-- Size of the full-adder carry bit. -/
theorem size_maj (x y c : BForm α) : (maj x y c).size = 2 * x.size + 2 * y.size + c.size + 4 := by
  simp only [maj, size]; omega

end BForm

/-- Value of a little-endian list of bits. -/
def bval : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * bval bs

/-- The full-adder identity `s + 2 * c' = x + y + c` on Booleans. -/
theorem full_adder_identity (x y c : Bool) :
    (xor (xor x y) c).toNat + 2 * ((x && y) || ((x || y) && c)).toNat =
      x.toNat + y.toNat + c.toNat := by
  cases x <;> cases y <;> cases c <;> rfl

/-- Ripple-carry addition of two little-endian bit-vector formulas with carry-in `c`; the result
has one more bit than the inputs (the final carry). -/
def addAux {α : Type} : BForm α → List (BForm α) → List (BForm α) → List (BForm α)
  | c, x :: xs, y :: ys => BForm.xor3 x y c :: addAux (BForm.maj x y c) xs ys
  | c, _, _ => [c]

/-- Ripple-carry addition of two little-endian bit-vector formulas of equal length. Each output bit
mentions each lower-order input bit a constant number of times. -/
def addBits {α : Type} (X Y : List (BForm α)) : List (BForm α) :=
  addAux (.cst false) X Y

/-- The sum of two `v`-bit vectors has `v + 1` bits. -/
theorem addAux_length {α : Type} :
    ∀ (X Y : List (BForm α)) (c : BForm α), X.length = Y.length →
      (addAux c X Y).length = X.length + 1
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => absurd h.symm (Nat.succ_ne_zero _)
  | _ :: _, [], _, h => absurd h (Nat.succ_ne_zero _)
  | x :: xs, y :: ys, c, h => by
      simp only [addAux, List.length_cons, addAux_length xs ys _ (Nat.succ.inj h)]

/-- The sum of two `v`-bit vectors has `v + 1` bits. -/
theorem addBits_length {α : Type} (X Y : List (BForm α)) (h : X.length = Y.length) :
    (addBits X Y).length = X.length + 1 :=
  addAux_length X Y _ h

/-- **Semantic correctness of ripple-carry addition (with carry-in).** -/
theorem bval_map_addAux {α : Type} (a : α → Bool) :
    ∀ (X Y : List (BForm α)) (c : BForm α), X.length = Y.length →
      bval ((addAux c X Y).map (BForm.eval a)) =
        bval (X.map (BForm.eval a)) + bval (Y.map (BForm.eval a)) + (c.eval a).toNat
  | [], [], c, _ => by simp only [addAux, List.map_cons, List.map_nil, bval]; omega
  | [], _ :: _, _, h => absurd h.symm (Nat.succ_ne_zero _)
  | _ :: _, [], _, h => absurd h (Nat.succ_ne_zero _)
  | x :: xs, y :: ys, c, h => by
      have ih := bval_map_addAux a xs ys (BForm.maj x y c) (Nat.succ.inj h)
      have hfa := full_adder_identity (x.eval a) (y.eval a) (c.eval a)
      simp only [addAux, List.map_cons, bval, ih, BForm.eval_xor3, BForm.eval_maj]
      omega

/-- **Semantic correctness of ripple-carry addition:** the value of the sum vector is the sum of
the values, exactly (no overflow, thanks to the extra output bit). -/
theorem bval_map_addBits {α : Type} (a : α → Bool) (X Y : List (BForm α))
    (h : X.length = Y.length) :
    bval ((addBits X Y).map (BForm.eval a)) =
      bval (X.map (BForm.eval a)) + bval (Y.map (BForm.eval a)) := by
  rw [addBits, bval_map_addAux a X Y _ h]
  rfl

/-- Substitution commutes with ripple-carry addition (with carry-in). -/
theorem map_subst_addAux {α β : Type} (σ : α → BForm β) :
    ∀ (X Y : List (BForm α)) (c : BForm α),
      (addAux c X Y).map (BForm.subst σ) =
        addAux (c.subst σ) (X.map (BForm.subst σ)) (Y.map (BForm.subst σ))
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, c => by
      simp only [addAux, List.map_cons, map_subst_addAux σ xs ys]
      rfl

/-- Substitution commutes with ripple-carry addition. -/
theorem map_subst_addBits {α β : Type} (σ : α → BForm β) (X Y : List (BForm α)) :
    (addBits X Y).map (BForm.subst σ) =
      addBits (X.map (BForm.subst σ)) (Y.map (BForm.subst σ)) :=
  map_subst_addAux σ X Y _

/-- Weighted size bound for a little-endian bit vector: the `k`-th formula has size at most
`B * 2 ^ k`. -/
def SzB {α : Type} : Nat → List (BForm α) → Prop
  | _, [] => True
  | B, x :: xs => x.size ≤ B ∧ SzB (2 * B) xs

/-- The weighted size bound is monotone in `B`. -/
theorem SzB.mono {α : Type} : ∀ (X : List (BForm α)) {B B' : Nat}, B ≤ B' → SzB B X → SzB B' X
  | [], _, _, _, _ => trivial
  | _ :: xs, _, _, hB, h => ⟨Nat.le_trans h.1 hB, SzB.mono xs (Nat.mul_le_mul_left 2 hB) h.2⟩

/-- A uniform size bound implies the weighted size bound. -/
theorem SzB.of_forall_le {α : Type} :
    ∀ (X : List (BForm α)) {B : Nat}, (∀ x ∈ X, x.size ≤ B) → SzB B X
  | [], _, _ => trivial
  | x :: xs, B, h =>
      ⟨h x List.mem_cons_self,
        SzB.mono xs (by omega) (SzB.of_forall_le xs fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

/-- Every formula of a weighted-bounded vector has size at most `B * 2 ^ |X|`. -/
theorem SzB.size_le {α : Type} :
    ∀ (X : List (BForm α)) {B : Nat}, SzB B X → ∀ x ∈ X, x.size ≤ B * 2 ^ X.length
  | [], _, _, _, hx => by cases hx
  | y :: ys, B, h, x, hx => by
      have hpos : 1 ≤ 2 ^ ys.length := Nat.pow_pos (by decide)
      have hE : B * 2 ^ (y :: ys).length = 2 * B * 2 ^ ys.length := by
        rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ ys.length) 2, ← Nat.mul_assoc,
          Nat.mul_comm B 2]
      rw [hE]
      rcases List.mem_cons.mp hx with rfl | hx'
      · have h1 : 2 * B * 1 ≤ 2 * B * 2 ^ ys.length := Nat.mul_le_mul_left _ hpos
        have := h.1
        omega
      · exact SzB.size_le ys h.2 x hx'

/-- **Polynomial formula-size invariant for ripple-carry addition:** adding two vectors with
weighted bound `B` (and a carry-in of size at most `8 * B`) yields a vector with weighted bound
`39 * B`, independently of the bit width. -/
theorem SzB.addAux {α : Type} :
    ∀ (X Y : List (BForm α)) (c : BForm α) {B : Nat}, 1 ≤ B → c.size ≤ 8 * B →
      SzB B X → SzB B Y → SzB (39 * B) (addAux c X Y)
  | [], _, c, B, _, hc, _, _ => ⟨by omega, trivial⟩
  | _ :: _, [], c, B, _, hc, _, _ => ⟨by omega, trivial⟩
  | x :: xs, y :: ys, c, B, hB, hc, hX, hY => by
      have ih := SzB.addAux xs ys (BForm.maj x y c) (B := 2 * B) (by omega)
        (by rw [BForm.size_maj]; have := hX.1; have := hY.1; omega) hX.2 hY.2
      refine ⟨by rw [BForm.size_xor3]; have := hX.1; have := hY.1; omega, ?_⟩
      have hE : 39 * (2 * B) = 2 * (39 * B) := by omega
      rw [← hE]
      exact ih

/-- Polynomial formula-size invariant for ripple-carry addition. -/
theorem SzB.addBits {α : Type} (X Y : List (BForm α)) {B : Nat} (hB : 1 ≤ B)
    (hX : SzB B X) (hY : SzB B Y) : SzB (39 * B) (addBits X Y) :=
  SzB.addAux X Y _ hB (by simp only [BForm.size]; omega) hX hY

/-! ### Truth-Table (Decision-Tree) Formulas -/

/-- Decision-tree formula expressing an arbitrary Boolean predicate `P` of the truth values of the
formulas `X`: `tt X P` is true exactly when `P` holds of the list of truth values of `X`. -/
def tt {α : Type} : List (BForm α) → (List Bool → Bool) → BForm α
  | [], P => .cst (P [])
  | x :: xs, P =>
      .or (.and x (tt xs fun bs => P (true :: bs))) (.and (.neg x) (tt xs fun bs => P (false :: bs)))

/-- Semantics of `tt`: it evaluates to `P` applied to the truth values of `X`. -/
theorem eval_tt {α : Type} (a : α → Bool) :
    ∀ (X : List (BForm α)) (P : List Bool → Bool), (tt X P).eval a = P (X.map (BForm.eval a))
  | [], _ => rfl
  | x :: xs, P => by
      simp only [tt, BForm.eval, eval_tt a xs, List.map_cons]
      cases x.eval a
      · simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or]
      · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]

/-- Substitution commutes with `tt`. -/
theorem subst_tt {α β : Type} (σ : α → BForm β) :
    ∀ (X : List (BForm α)) (P : List Bool → Bool),
      (tt X P).subst σ = tt (X.map (BForm.subst σ)) P
  | [], _ => rfl
  | x :: xs, P => by
      simp only [tt, BForm.subst, List.map_cons, subst_tt σ xs]

/-- Size of `tt`: at most `2 ^ |X| * (2 * s + 5)` when every formula of `X` has size at most `s`
(sharp form with slack, suited to induction). -/
theorem size_tt_aux {α : Type} (s : Nat) :
    ∀ (X : List (BForm α)) (P : List Bool → Bool), (∀ x ∈ X, x.size ≤ s) →
      (tt X P).size + (2 * s + 4) ≤ 2 ^ X.length * (2 * s + 5)
  | [], _, _ => by simp only [tt, BForm.size, List.length_nil, Nat.pow_zero, Nat.one_mul]; omega
  | x :: xs, P, h => by
      have h₁ := size_tt_aux s xs (fun bs => P (true :: bs))
        (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have h₂ := size_tt_aux s xs (fun bs => P (false :: bs))
        (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have hx := h x List.mem_cons_self
      have hE : 2 ^ (x :: xs).length * (2 * s + 5) = 2 * (2 ^ xs.length * (2 * s + 5)) := by
        rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ xs.length) 2, Nat.mul_assoc]
      rw [hE]
      simp only [tt, BForm.size]
      generalize 2 ^ xs.length * (2 * s + 5) = Z at h₁ h₂ ⊢
      omega

/-- Size of `tt`: at most `2 ^ K * (2 * s + 5)` when `X` has at most `K` formulas, each of size
at most `s`. -/
theorem size_tt_le {α : Type} {s K : Nat} (X : List (BForm α)) (P : List Bool → Bool)
    (hX : ∀ x ∈ X, x.size ≤ s) (hK : X.length ≤ K) : (tt X P).size ≤ 2 ^ K * (2 * s + 5) := by
  have h₁ := size_tt_aux s X P hX
  have h₂ : 2 ^ X.length * (2 * s + 5) ≤ 2 ^ K * (2 * s + 5) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hK)
  omega

/-- `eqF X u`: the bit vector `X` has value exactly `u`. -/
def eqF {α : Type} (X : List (BForm α)) (u : Nat) : BForm α :=
  tt X fun bs => decide (bval bs = u)

/-- Semantics of `eqF`. -/
theorem eval_eqF {α : Type} (a : α → Bool) (X : List (BForm α)) (u : Nat) :
    (eqF X u).eval a = decide (bval (X.map (BForm.eval a)) = u) :=
  eval_tt a X _

/-- Substitution commutes with `eqF`. -/
theorem subst_eqF {α β : Type} (σ : α → BForm β) (X : List (BForm α)) (u : Nat) :
    (eqF X u).subst σ = eqF (X.map (BForm.subst σ)) u :=
  subst_tt σ X _

/-- Predicate underlying `relF`: for a truth-value list `b :: b' :: (x ++ x')` with `|x| = v`,
`val x' + b = val x + b'`. -/
def relP (v : Nat) : List Bool → Bool
  | b :: b' :: rest => decide (bval (rest.drop v) + b.toNat = bval (rest.take v) + b'.toNat)
  | _ => false

/-- `relF y y' X X'`: the bit vectors satisfy `val X' + [y] = val X + [y']`, i.e. replacing the
bit `y` by `y'` changes the value from `val X` to `val X'`. -/
def relF {α : Type} (y y' : BForm α) (X X' : List (BForm α)) : BForm α :=
  tt (y :: y' :: (X ++ X')) (relP X.length)

/-- Semantics of `relF`. -/
theorem eval_relF {α : Type} (a : α → Bool) (y y' : BForm α) (X X' : List (BForm α)) :
    (relF y y' X X').eval a =
      decide (bval (X'.map (BForm.eval a)) + (y.eval a).toNat =
        bval (X.map (BForm.eval a)) + (y'.eval a).toNat) := by
  rw [relF, eval_tt]
  simp only [List.map_cons, List.map_append, relP]
  rw [List.take_left' (List.length_map _), List.drop_left' (List.length_map _)]

/-- Substitution commutes with `relF`. -/
theorem subst_relF {α β : Type} (σ : α → BForm β) (y y' : BForm α) (X X' : List (BForm α)) :
    (relF y y' X X').subst σ =
      relF (y.subst σ) (y'.subst σ) (X.map (BForm.subst σ)) (X'.map (BForm.subst σ)) := by
  simp only [relF, subst_tt, List.map_cons, List.map_append, List.length_map]

/-- Predicate underlying `kF`: for a truth-value list `p :: c`, `val c ≤ ℓ + p`. -/
def leP (ℓ : Nat) : List Bool → Bool
  | p :: rest => decide (bval rest ≤ ℓ + p.toNat)
  | [] => false

/-- `kF ℓ P C`: the bit vector `C` has value at most `ℓ + [P]`. -/
def kF {α : Type} (ℓ : Nat) (P : BForm α) (C : List (BForm α)) : BForm α :=
  tt (P :: C) (leP ℓ)

/-- Semantics of `kF`. -/
theorem eval_kF {α : Type} (a : α → Bool) (ℓ : Nat) (P : BForm α) (C : List (BForm α)) :
    (kF ℓ P C).eval a = decide (bval (C.map (BForm.eval a)) ≤ ℓ + (P.eval a).toNat) := by
  rw [kF, eval_tt]
  rfl

/-- Substitution commutes with `kF`. -/
theorem subst_kF {α β : Type} (σ : α → BForm β) (ℓ : Nat) (P : BForm α) (C : List (BForm α)) :
    (kF ℓ P C).subst σ = kF ℓ (P.subst σ) (C.map (BForm.subst σ)) := by
  simp only [kF, subst_tt, List.map_cons]

/-! ### Template Variables and Atom Lookup -/

/-- The template bit vector `var off, var (off + 1), …, var (off + v - 1)`. -/
def varsFrom : Nat → Nat → List (BForm Nat)
  | _, 0 => []
  | off, v + 1 => .var off :: varsFrom (off + 1) v

/-- Length of `varsFrom`. -/
theorem varsFrom_length : ∀ off v : Nat, (varsFrom off v).length = v
  | _, 0 => rfl
  | off, v + 1 => by simp only [varsFrom, List.length_cons, varsFrom_length (off + 1) v]

/-- Every template variable has size `1`. -/
theorem varsFrom_size : ∀ (off v : Nat), ∀ x ∈ varsFrom off v, x.size ≤ 1
  | _, 0, _, hx => by cases hx
  | off, v + 1, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_refl 1
      · exact varsFrom_size (off + 1) v x hx'

/-- Reading position `|pre|` of `pre ++ x :: rest` returns `x`. -/
theorem getD_append_cons {α : Type} (d x : α) (rest : List α) :
    ∀ pre : List α, (pre ++ x :: rest).getD pre.length d = x
  | [] => rfl
  | _ :: pre => by
      rw [List.cons_append, List.length_cons, List.getD_cons_succ]
      exact getD_append_cons d x rest pre

/-- Substituting the atom list `pre ++ X ++ post` into the template vector occupying the positions
of `X` returns `X`. -/
theorem varsFrom_subst {n : Nat} :
    ∀ (X pre post : List (BForm (Fin n))),
      (varsFrom pre.length X.length).map (BForm.subst (atomσ (pre ++ X ++ post))) = X
  | [], _, _ => rfl
  | x :: xs, pre, post => by
      have ih := varsFrom_subst xs (pre ++ [x]) post
      have e : pre ++ [x] ++ xs ++ post = pre ++ (x :: xs) ++ post := by
        simp only [List.append_assoc, List.singleton_append]
      rw [List.length_append, List.length_singleton, e] at ih
      have h0 : atomσ (pre ++ (x :: xs) ++ post) pre.length = x := by
        rw [List.append_assoc, List.cons_append]
        exact getD_append_cons _ x (xs ++ post) pre
      simp only [List.length_cons, varsFrom, List.map_cons, BForm.subst, h0, ih]

/-- Atom lookup for a template vector, with the decomposition of the atom list supplied up to
equality. -/
theorem varsFrom_subst_eq {n : Nat} {atoms pre X post : List (BForm (Fin n))} {off v : Nat}
    (h : atoms = pre ++ X ++ post) (hoff : off = pre.length) (hv : v = X.length) :
    (varsFrom off v).map (BForm.subst (atomσ atoms)) = X := by
  subst h hoff hv
  exact varsFrom_subst X pre post

/-! ### The Counting Formula: a Balanced Tree of Ripple-Carry Adders -/

/-- `countBits leaf h off`: binary representation (as `h + 1` little-endian formulas) of the number
of true formulas among `leaf off, …, leaf (off + 2 ^ h - 1)`, computed by a balanced binary tree of
ripple-carry adders of height `h`. -/
def countBits {α : Type} (leaf : Nat → BForm α) : Nat → Nat → List (BForm α)
  | 0, off => [leaf off]
  | h + 1, off => addBits (countBits leaf h off) (countBits leaf h (off + 2 ^ h))

/-- The count at height `h` has `h + 1` bits. -/
theorem countBits_length {α : Type} (leaf : Nat → BForm α) :
    ∀ h off : Nat, (countBits leaf h off).length = h + 1
  | 0, _ => rfl
  | h + 1, off => by
      rw [countBits, addBits_length _ _ (by rw [countBits_length leaf h, countBits_length leaf h]),
        countBits_length leaf h]

/-- The count depends only on the leaves in its range. -/
theorem countBits_congr {α : Type} (leaf leaf' : Nat → BForm α) :
    ∀ h off : Nat, (∀ i, off ≤ i → i < off + 2 ^ h → leaf i = leaf' i) →
      countBits leaf h off = countBits leaf' h off
  | 0, off, h => by
      simp only [countBits, h off (Nat.le_refl _) (by simp only [Nat.pow_zero]; omega)]
  | h + 1, off, hl => by
      have hp : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ]; omega
      rw [countBits, countBits,
        countBits_congr leaf leaf' h off (fun i h₁ h₂ => hl i h₁ (by omega)),
        countBits_congr leaf leaf' h (off + 2 ^ h) (fun i h₁ h₂ => hl i (by omega) (by omega))]

/-- **Polynomial size of the counting formula (weighted form):** with leaves of size at most `s`,
the `k`-th bit of the count at height `h` has size at most `39 ^ h * s * 2 ^ k`. -/
theorem countBits_SzB {α : Type} (leaf : Nat → BForm α) {s : Nat} (hs1 : 1 ≤ s)
    (hs : ∀ i, (leaf i).size ≤ s) : ∀ h off : Nat, SzB (39 ^ h * s) (countBits leaf h off)
  | 0, off => ⟨by simp only [Nat.pow_zero, Nat.one_mul]; exact hs off, trivial⟩
  | h + 1, off => by
      have hB : 1 ≤ 39 ^ h * s := Nat.mul_pos (Nat.pow_pos (by decide)) hs1
      have hE : 39 ^ (h + 1) * s = 39 * (39 ^ h * s) := by
        rw [Nat.pow_succ, Nat.mul_comm (39 ^ h) 39, Nat.mul_assoc]
      rw [hE, countBits]
      exact SzB.addBits _ _ hB (countBits_SzB leaf hs1 hs h off)
        (countBits_SzB leaf hs1 hs h (off + 2 ^ h))

/-- **Polynomial size of the counting formula:** with leaves of size at most `s`, every bit of
the count at height `h ≤ H` has size at most `2 * 78 ^ H * s`. -/
theorem countBits_size_le {α : Type} (leaf : Nat → BForm α) {s : Nat} (hs1 : 1 ≤ s)
    (hs : ∀ i, (leaf i).size ≤ s) {h H : Nat} (hH : h ≤ H) (off : Nat) :
    ∀ x ∈ countBits leaf h off, x.size ≤ 2 * 78 ^ H * s := by
  intro x hx
  have h₁ := SzB.size_le _ (countBits_SzB leaf hs1 hs h off) x hx
  rw [countBits_length] at h₁
  have h₂ : 39 ^ h * s * 2 ^ (h + 1) = 2 * 78 ^ h * s := by
    have h78 : (78 : Nat) ^ h = 39 ^ h * 2 ^ h := by
      rw [← Nat.mul_pow]
    rw [h78, Nat.pow_succ]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have h₃ : 2 * 78 ^ h * s ≤ 2 * 78 ^ H * s :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hH))
  omega

/-! ## Section 6: Polynomial-Size Frege Reasoning about Counts -/

/-- Uniform size bound for truth-table formulas over at most `2 * H + 4` formulas of size at most
`E`. -/
def ttSize (H E : Nat) : Nat := 2 ^ (2 * H + 4) * (2 * E + 5)

/-- Uniform size bound for the truth-table templates used at tree height at most `H`. -/
def tmplSize (H : Nat) : Nat := ttSize H (78 * 2 ^ H)

/-- Number of steps of one truth-table completeness argument at tree height at most `H`. -/
def bacSteps (H : Nat) : Nat := 2 ^ (3 * H + 5) * (2 * tmplSize H + 2)

/-- Width budget sufficient for all counting arguments at tree height at most `H` with bit
formulas of size at most `E`. -/
def widthReq (H E : Nat) : Nat := (3 * H + 8) * E + 4 * ttSize H E + 8

/-- The total size of a list is at most its length times a uniform bound. -/
theorem fsum_le_length_mul {α : Type} {E : Nat} :
    ∀ X : List (BForm α), (∀ x ∈ X, x.size ≤ E) → fsum X ≤ X.length * E
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      have ih := fsum_le_length_mul xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have hx := h x List.mem_cons_self
      simp only [fsum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Size bound for `eqF`. -/
theorem size_eqF_le {α : Type} {s K : Nat} (X : List (BForm α)) (u : Nat)
    (hX : ∀ x ∈ X, x.size ≤ s) (hK : X.length ≤ K) : (eqF X u).size ≤ 2 ^ K * (2 * s + 5) :=
  size_tt_le X _ hX hK

/-- Size bound for `relF`. -/
theorem size_relF_le {α : Type} {s K : Nat} (y y' : BForm α) (X X' : List (BForm α))
    (hy : y.size ≤ s) (hy' : y'.size ≤ s) (hX : ∀ x ∈ X, x.size ≤ s) (hX' : ∀ x ∈ X', x.size ≤ s)
    (hK : X.length + X'.length + 2 ≤ K) : (relF y y' X X').size ≤ 2 ^ K * (2 * s + 5) := by
  refine size_tt_le _ _ (fun x hx => ?_) (by simp only [List.length_cons, List.length_append]; omega)
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hy'
    · rcases List.mem_append.mp hx with h | h
      · exact hX x h
      · exact hX' x h

/-- Size bound for `kF`. -/
theorem size_kF_le {α : Type} {s K : Nat} (ℓ : Nat) (P : BForm α) (C : List (BForm α))
    (hP : P.size ≤ s) (hC : ∀ x ∈ C, x.size ≤ s) (hK : C.length + 1 ≤ K) :
    (kF ℓ P C).size ≤ 2 ^ K * (2 * s + 5) := by
  refine size_tt_le _ _ (fun x hx => ?_) (by simp only [List.length_cons]; omega)
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hP
  · exact hC x hx

/-- The template element bound is at least `78`. -/
theorem le_tmpl (H : Nat) : 78 ≤ 78 * 2 ^ H :=
  Nat.le_mul_of_pos_right 78 (Nat.pow_pos (by decide))

/-- Template variables respect the template element bound. -/
theorem tmpl_vars_size (H off v : Nat) : ∀ x ∈ varsFrom off v, x.size ≤ 78 * 2 ^ H := by
  intro x hx
  have h₁ := varsFrom_size off v x hx
  have h₂ := le_tmpl H
  omega

/-- Sums of template variable vectors of width at most `H` respect the template element bound. -/
theorem tmpl_add_size {H v : Nat} (hv : v ≤ H) (o o' : Nat) :
    ∀ x ∈ addBits (varsFrom o v) (varsFrom o' v), x.size ≤ 78 * 2 ^ H := by
  intro x hx
  have hS : SzB (39 * 1) (addBits (varsFrom o v) (varsFrom o' v)) :=
    SzB.addBits _ _ (Nat.le_refl 1) (SzB.of_forall_le _ (varsFrom_size o v))
      (SzB.of_forall_le _ (varsFrom_size o' v))
  have h₁ := SzB.size_le _ hS x hx
  rw [addBits_length _ _ (by rw [varsFrom_length, varsFrom_length]), varsFrom_length] at h₁
  have h₂ : 2 ^ (v + 1) ≤ 2 ^ (H + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 39 * 1 * 2 ^ (v + 1) ≤ 39 * 1 * 2 ^ (H + 1) := Nat.mul_le_mul_left _ h₂
  have h₄ : 39 * 1 * 2 ^ (H + 1) = 78 * 2 ^ H := by rw [Nat.pow_succ]; omega
  omega

/-- A property of the single element of a singleton list holds for all its members. -/
theorem forall_mem_one {α : Type} {p : α → Prop} {a : α} (ha : p a) : ∀ x ∈ [a], p x :=
  fun x hx => by rw [List.mem_singleton.mp hx]; exact ha

/-- A property of both elements of a two-element list holds for all its members. -/
theorem forall_mem_two {α : Type} {p : α → Prop} {a b : α} (ha : p a) (hb : p b) :
    ∀ x ∈ [a, b], p x :=
  fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact forall_mem_one hb x hx

/-- A property of all three elements of a three-element list holds for all its members. -/
theorem forall_mem_three {α : Type} {p : α → Prop} {a b c : α} (ha : p a) (hb : p b) (hc : p c) :
    ∀ x ∈ [a, b, c], p x :=
  fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact forall_mem_two hb hc x hx

/-- Every property holds for all members of the empty list. -/
theorem forall_mem_nil {α : Type} {p : α → Prop} : ∀ x ∈ ([] : List α), p x :=
  fun _ hx => by cases hx

section CountLemmas

variable {n : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)} {w : Nat}

/-- Modus ponens with built-in weakening: from `Γ ⇒ A` and `A, Γ ⇒ Δ` derive `Γ ⇒ Δ`. -/
theorem Derives.mp {Γ Δ : List (BForm (Fin n))} (A : BForm (Fin n)) {k₁ k₂ : Nat}
    (h₁ : Derives cnf avail w (bseq Γ [A]) k₁) (h₂ : Derives cnf avail w (bseq (A :: Γ) Δ) k₂)
    (hw : fsum Γ + fsum (A :: Δ) + 1 ≤ w) : Derives cnf avail w (bseq Γ Δ) (k₁ + k₂ + 2) := by
  simp only [fsum_cons] at hw
  have h₁' : Derives cnf avail w (bseq Γ (A :: Δ)) (k₁ + 1) :=
    Derives.struct h₁ (fun x hx => hx)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (by simp only [fsum_cons]; omega)
  exact (Derives.cut A h₁' h₂ (by omega)).steps_le (by omega)

/-- **Truth-table completeness, packaged with the uniform budgets:** a valid template sequent
whose substitution instance has at most four formulas, each of size at most `ttSize H E`, over at
most `3 * H + 5` atoms of size at most `E`, is derivable in `bacSteps H` steps. -/
theorem bac {H E : Nat} (atoms : List (BForm (Fin n))) (Γt Δt : List (BForm Nat))
    {Γ Δ : List (BForm (Fin n))}
    (hΓ : Γ = Γt.map (BForm.subst (atomσ atoms))) (hΔ : Δ = Δt.map (BForm.subst (atomσ atoms)))
    (hvalid : ∀ bs : List Bool, bs.length = atoms.length →
      (∀ γ ∈ Γt, γ.eval (asg bs) = true) → ∃ δ ∈ Δt, δ.eval (asg bs) = true)
    (hlen : atoms.length ≤ 3 * H + 5) (hE : ∀ x ∈ atoms, x.size ≤ E)
    (hMΓ : ∀ T ∈ Γt, T.size ≤ tmplSize H) (hMΔ : ∀ T ∈ Δt, T.size ≤ tmplSize H)
    (hsΓ : ∀ φ ∈ Γ, φ.size ≤ ttSize H E) (hsΔ : ∀ φ ∈ Δ, φ.size ≤ ttSize H E)
    (hcard : Γ.length + Δ.length ≤ 4)
    (hw : widthReq H E ≤ w) : Derives cnf avail w (bseq Γ Δ) (bacSteps H) := by
  have h₁ : fsum atoms ≤ (3 * H + 5) * E :=
    Nat.le_trans (fsum_le_length_mul atoms hE) (Nat.mul_le_mul_right E hlen)
  have h₂ := fsum_le_length_mul Γ hsΓ
  have h₂' := fsum_le_length_mul Δ hsΔ
  have h₃ : (Γ.length + Δ.length) * ttSize H E ≤ 4 * ttSize H E :=
    Nat.mul_le_mul_right _ hcard
  rw [Nat.add_mul] at h₃
  have h₄ : (3 * H + 5) * E ≤ (3 * H + 8) * E := Nat.mul_le_mul_right E (by omega)
  have hw' : fsum atoms + fsum Γ + fsum Δ + 1 ≤ w := by
    unfold widthReq at hw
    omega
  exact (derives_of_valid_eq atoms Γt Δt (tmplSize H) hΓ hΔ hvalid
    (fun T hT => (List.mem_append.mp hT).elim (hMΓ T) (hMΔ T)) hw').steps_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hlen))

/-- **Leaf case of the single-bit lemma:** `⇒ val [y'] + [y] = val [y] + [y']`. -/
theorem frege_rel_leaf {H E : Nat} (y y' : BForm (Fin n)) (hy : y.size ≤ E) (hy' : y'.size ≤ E)
    (hw : widthReq H E ≤ w) :
    Derives cnf avail w (bseq [] [relF y y' [y] [y']]) (bacSteps H) := by
  have h78 := le_tmpl H
  refine bac (H := H) (E := E) [y, y'] [] [relF (.var 0) (.var 1) [.var 0] [.var 1]] rfl
    (by simp only [List.map_cons, List.map_nil, subst_relF]; rfl) ?_
    (by simp only [List.length_cons, List.length_nil]; omega) (forall_mem_two hy hy')
    forall_mem_nil (forall_mem_one ?_) forall_mem_nil (forall_mem_one ?_)
    (by simp only [List.length_cons, List.length_nil]; omega) hw
  · intro bs _ _
    refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    rw [eval_relF, decide_eq_true_eq]
    simp only [List.map_cons, List.map_nil, bval, BForm.eval]
    omega
  · exact size_relF_le _ _ _ _ (by simp only [BForm.size]; omega) (by simp only [BForm.size]; omega)
      (forall_mem_one (by simp only [BForm.size]; omega))
      (forall_mem_one (by simp only [BForm.size]; omega))
      (by simp only [List.length_cons, List.length_nil]; omega)
  · exact size_relF_le _ _ _ _ hy hy' (forall_mem_one hy) (forall_mem_one hy')
      (by simp only [List.length_cons, List.length_nil]; omega)

/-- **Node case of the single-bit lemma (changed bit in the left summand):**
`val L' + [y] = val L + [y']  ⇒  val (L' + R) + [y] = val (L + R) + [y']`. -/
theorem frege_rel_add_left {H E v : Nat} (y y' : BForm (Fin n)) (L L' R : List (BForm (Fin n)))
    (hL : L.length = v) (hL' : L'.length = v) (hR : R.length = v) (hv : v ≤ H)
    (hy : y.size ≤ E) (hy' : y'.size ≤ E) (hEL : ∀ x ∈ L, x.size ≤ E)
    (hEL' : ∀ x ∈ L', x.size ≤ E) (hER : ∀ x ∈ R, x.size ≤ E)
    (hEP : ∀ x ∈ addBits L R, x.size ≤ E) (hEP' : ∀ x ∈ addBits L' R, x.size ≤ E)
    (hw : widthReq H E ≤ w) :
    Derives cnf avail w (bseq [relF y y' L L'] [relF y y' (addBits L R) (addBits L' R)])
      (bacSteps H) := by
  have eL : (varsFrom 2 v).map (BForm.subst (atomσ (y :: y' :: (L ++ L' ++ R)))) = L :=
    varsFrom_subst_eq (pre := [y, y']) (post := L' ++ R)
      (by simp only [List.append_assoc, List.cons_append, List.nil_append]) rfl hL.symm
  have eL' : (varsFrom (2 + v) v).map (BForm.subst (atomσ (y :: y' :: (L ++ L' ++ R)))) = L' :=
    varsFrom_subst_eq (pre := y :: y' :: L) (post := R)
      (by simp only [List.append_assoc, List.cons_append])
      (by simp only [List.length_cons, hL]; omega) hL'.symm
  have eR : (varsFrom (2 + 2 * v) v).map (BForm.subst (atomσ (y :: y' :: (L ++ L' ++ R)))) = R :=
    varsFrom_subst_eq (pre := y :: y' :: (L ++ L')) (post := [])
      (by simp only [List.append_nil, List.cons_append])
      (by simp only [List.length_cons, List.length_append, hL, hL']; omega) hR.symm
  have hvv : ∀ o o' : Nat, (varsFrom o v).length = (varsFrom o' v).length := fun o o' => by
    rw [varsFrom_length, varsFrom_length]
  have h78 := le_tmpl H
  refine bac (H := H) (E := E) (y :: y' :: (L ++ L' ++ R))
    [relF (.var 0) (.var 1) (varsFrom 2 v) (varsFrom (2 + v) v)]
    [relF (.var 0) (.var 1) (addBits (varsFrom 2 v) (varsFrom (2 + 2 * v) v))
      (addBits (varsFrom (2 + v) v) (varsFrom (2 + 2 * v) v))]
    (by simp only [List.map_cons, List.map_nil, subst_relF, eL, eL']; rfl)
    (by simp only [List.map_cons, List.map_nil, subst_relF, map_subst_addBits, eL, eL', eR]; rfl)
    ?_ (by simp only [List.length_cons, List.length_append, hL, hL', hR]; omega) ?_
    (forall_mem_one ?_) (forall_mem_one ?_) (forall_mem_one ?_) (forall_mem_one ?_)
    (by simp only [List.length_cons, List.length_nil]; omega) hw
  · intro bs _ hΓ
    refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    have h₁ := hΓ _ (List.mem_singleton.mpr rfl)
    rw [eval_relF, decide_eq_true_eq] at h₁ ⊢
    rw [bval_map_addBits _ _ _ (hvv _ _), bval_map_addBits _ _ _ (hvv _ _)]
    omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hy'
      · rcases List.mem_append.mp hx with h | h
        · rcases List.mem_append.mp h with h | h
          · exact hEL x h
          · exact hEL' x h
        · exact hER x h
  · exact size_relF_le _ _ _ _ (by simp only [BForm.size]; omega)
      (by simp only [BForm.size]; omega) (tmpl_vars_size H _ _) (tmpl_vars_size H _ _)
      (by rw [varsFrom_length, varsFrom_length]; omega)
  · exact size_relF_le _ _ _ _ (by simp only [BForm.size]; omega)
      (by simp only [BForm.size]; omega) (tmpl_add_size hv _ _) (tmpl_add_size hv _ _)
      (by rw [addBits_length _ _ (hvv _ _), addBits_length _ _ (hvv _ _), varsFrom_length,
        varsFrom_length]; omega)
  · exact size_relF_le _ _ _ _ hy hy' hEL hEL' (by omega)
  · exact size_relF_le _ _ _ _ hy hy' hEP hEP'
      (by rw [addBits_length _ _ (by omega), addBits_length _ _ (by omega)]; omega)

/-- **Node case of the single-bit lemma (changed bit in the right summand):**
`val R' + [y] = val R + [y']  ⇒  val (L + R') + [y] = val (L + R) + [y']`. -/
theorem frege_rel_add_right {H E v : Nat} (y y' : BForm (Fin n)) (L R R' : List (BForm (Fin n)))
    (hL : L.length = v) (hR : R.length = v) (hR' : R'.length = v) (hv : v ≤ H)
    (hy : y.size ≤ E) (hy' : y'.size ≤ E) (hEL : ∀ x ∈ L, x.size ≤ E)
    (hER : ∀ x ∈ R, x.size ≤ E) (hER' : ∀ x ∈ R', x.size ≤ E)
    (hEP : ∀ x ∈ addBits L R, x.size ≤ E) (hEP' : ∀ x ∈ addBits L R', x.size ≤ E)
    (hw : widthReq H E ≤ w) :
    Derives cnf avail w (bseq [relF y y' R R'] [relF y y' (addBits L R) (addBits L R')])
      (bacSteps H) := by
  have eL : (varsFrom 2 v).map (BForm.subst (atomσ (y :: y' :: (L ++ R ++ R')))) = L :=
    varsFrom_subst_eq (pre := [y, y']) (post := R ++ R')
      (by simp only [List.append_assoc, List.cons_append, List.nil_append]) rfl hL.symm
  have eR : (varsFrom (2 + v) v).map (BForm.subst (atomσ (y :: y' :: (L ++ R ++ R')))) = R :=
    varsFrom_subst_eq (pre := y :: y' :: L) (post := R')
      (by simp only [List.append_assoc, List.cons_append])
      (by simp only [List.length_cons, hL]; omega) hR.symm
  have eR' : (varsFrom (2 + 2 * v) v).map (BForm.subst (atomσ (y :: y' :: (L ++ R ++ R')))) = R' :=
    varsFrom_subst_eq (pre := y :: y' :: (L ++ R)) (post := [])
      (by simp only [List.append_nil, List.cons_append])
      (by simp only [List.length_cons, List.length_append, hL, hR]; omega) hR'.symm
  have hvv : ∀ o o' : Nat, (varsFrom o v).length = (varsFrom o' v).length := fun o o' => by
    rw [varsFrom_length, varsFrom_length]
  have h78 := le_tmpl H
  refine bac (H := H) (E := E) (y :: y' :: (L ++ R ++ R'))
    [relF (.var 0) (.var 1) (varsFrom (2 + v) v) (varsFrom (2 + 2 * v) v)]
    [relF (.var 0) (.var 1) (addBits (varsFrom 2 v) (varsFrom (2 + v) v))
      (addBits (varsFrom 2 v) (varsFrom (2 + 2 * v) v))]
    (by simp only [List.map_cons, List.map_nil, subst_relF, eR, eR']; rfl)
    (by simp only [List.map_cons, List.map_nil, subst_relF, map_subst_addBits, eL, eR, eR']; rfl)
    ?_ (by simp only [List.length_cons, List.length_append, hL, hR, hR']; omega) ?_
    (forall_mem_one ?_) (forall_mem_one ?_) (forall_mem_one ?_) (forall_mem_one ?_)
    (by simp only [List.length_cons, List.length_nil]; omega) hw
  · intro bs _ hΓ
    refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    have h₁ := hΓ _ (List.mem_singleton.mpr rfl)
    rw [eval_relF, decide_eq_true_eq] at h₁ ⊢
    rw [bval_map_addBits _ _ _ (hvv _ _), bval_map_addBits _ _ _ (hvv _ _)]
    omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hy'
      · rcases List.mem_append.mp hx with h | h
        · rcases List.mem_append.mp h with h | h
          · exact hEL x h
          · exact hER x h
        · exact hER' x h
  · exact size_relF_le _ _ _ _ (by simp only [BForm.size]; omega)
      (by simp only [BForm.size]; omega) (tmpl_vars_size H _ _) (tmpl_vars_size H _ _)
      (by rw [varsFrom_length, varsFrom_length]; omega)
  · exact size_relF_le _ _ _ _ (by simp only [BForm.size]; omega)
      (by simp only [BForm.size]; omega) (tmpl_add_size hv _ _) (tmpl_add_size hv _ _)
      (by rw [addBits_length _ _ (hvv _ _), addBits_length _ _ (hvv _ _), varsFrom_length]; omega)
  · exact size_relF_le _ _ _ _ hy hy' hER hER' (by omega)
  · exact size_relF_le _ _ _ _ hy hy' hEP hEP'
      (by rw [addBits_length _ _ (by omega), addBits_length _ _ (by omega)]; omega)

/-- **Addition of known values:** `val L = u, val R = u'  ⇒  val (L + R) = u + u'`. -/
theorem frege_eq_add {H E v : Nat} (L R : List (BForm (Fin n))) (u u' : Nat)
    (hL : L.length = v) (hR : R.length = v) (hv : v ≤ H)
    (hEL : ∀ x ∈ L, x.size ≤ E) (hER : ∀ x ∈ R, x.size ≤ E)
    (hEP : ∀ x ∈ addBits L R, x.size ≤ E) (hw : widthReq H E ≤ w) :
    Derives cnf avail w (bseq [eqF L u, eqF R u'] [eqF (addBits L R) (u + u')]) (bacSteps H) := by
  have eL : (varsFrom 0 v).map (BForm.subst (atomσ (L ++ R))) = L :=
    varsFrom_subst_eq (pre := []) (post := R) (by simp only [List.nil_append]) rfl hL.symm
  have eR : (varsFrom v v).map (BForm.subst (atomσ (L ++ R))) = R :=
    varsFrom_subst_eq (pre := L) (post := []) (by simp only [List.append_nil]) hL.symm hR.symm
  have hvv : (varsFrom 0 v).length = (varsFrom v v).length := by
    rw [varsFrom_length, varsFrom_length]
  refine bac (H := H) (E := E) (L ++ R)
    [eqF (varsFrom 0 v) u, eqF (varsFrom v v) u'] [eqF (addBits (varsFrom 0 v) (varsFrom v v)) (u + u')]
    (by simp only [List.map_cons, List.map_nil, subst_eqF, eL, eR])
    (by simp only [List.map_cons, List.map_nil, subst_eqF, map_subst_addBits, eL, eR])
    ?_ (by simp only [List.length_append, hL, hR]; omega) ?_
    (forall_mem_two ?_ ?_) (forall_mem_one ?_) (forall_mem_two ?_ ?_) (forall_mem_one ?_)
    (by simp only [List.length_cons, List.length_nil]; omega) hw
  · intro bs _ hΓ
    refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    have h₁ := hΓ _ List.mem_cons_self
    have h₂ := hΓ _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    rw [eval_eqF, decide_eq_true_eq] at h₁ h₂ ⊢
    rw [bval_map_addBits _ _ _ hvv]
    omega
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hEL x h
    · exact hER x h
  · exact size_eqF_le _ _ (tmpl_vars_size H _ _) (by rw [varsFrom_length]; omega)
  · exact size_eqF_le _ _ (tmpl_vars_size H _ _) (by rw [varsFrom_length]; omega)
  · exact size_eqF_le _ _ (tmpl_add_size hv _ _)
      (by rw [addBits_length _ _ hvv, varsFrom_length]; omega)
  · exact size_eqF_le _ _ hEL (by omega)
  · exact size_eqF_le _ _ hER (by omega)
  · exact size_eqF_le _ _ hEP (by rw [addBits_length _ _ (by omega)]; omega)

/-- **Value of a single bit:** `y ⇒ val [y] = 1`, and `⇒ y, val [y] = 0`. -/
theorem frege_eq_leaf {H E : Nat} (y : BForm (Fin n)) (hy : y.size ≤ E)
    (hw : widthReq H E ≤ w) :
    Derives cnf avail w (bseq [y] [eqF [y] 1]) (bacSteps H) ∧
    Derives cnf avail w (bseq [] [y, eqF [y] 0]) (bacSteps H) := by
  have h78 := le_tmpl H
  have hsT : ∀ u : Nat, (eqF [BForm.var (0 : Nat)] u).size ≤ tmplSize H := fun u =>
    size_eqF_le _ _ (forall_mem_one (by simp only [BForm.size]; omega))
      (by simp only [List.length_cons, List.length_nil]; omega)
  have hsR : ∀ u : Nat, (eqF [y] u).size ≤ ttSize H E := fun u =>
    size_eqF_le _ _ (forall_mem_one hy) (by simp only [List.length_cons, List.length_nil]; omega)
  have hyT : y.size ≤ ttSize H E := by
    have h₁ : 1 * (2 * E + 5) ≤ 2 ^ (2 * H + 4) * (2 * E + 5) :=
      Nat.mul_le_mul_right _ (Nat.pow_pos (by decide))
    unfold ttSize
    omega
  have hvT : (BForm.var (0 : Nat)).size ≤ tmplSize H := by
    have h₁ : 1 * (2 * (78 * 2 ^ H) + 5) ≤ 2 ^ (2 * H + 4) * (2 * (78 * 2 ^ H) + 5) :=
      Nat.mul_le_mul_right _ (Nat.pow_pos (by decide))
    unfold tmplSize ttSize
    simp only [BForm.size]
    omega
  constructor
  · refine bac (H := H) (E := E) [y] [.var 0] [eqF [.var 0] 1] rfl
      (by simp only [List.map_cons, List.map_nil, subst_eqF]; rfl) ?_
      (by simp only [List.length_cons, List.length_nil]; omega) (forall_mem_one hy)
      (forall_mem_one hvT) (forall_mem_one (hsT 1)) (forall_mem_one hyT) (forall_mem_one (hsR 1))
      (by simp only [List.length_cons, List.length_nil]; omega) hw
    intro bs _ hΓ
    refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    have h₁ := hΓ _ (List.mem_singleton.mpr rfl)
    rw [eval_eqF, decide_eq_true_eq]
    simp only [BForm.eval] at h₁
    simp only [List.map_cons, List.map_nil, bval, BForm.eval, h₁, Bool.toNat_true]
  · refine bac (H := H) (E := E) [y] [] [.var 0, eqF [.var 0] 0] rfl
      (by simp only [List.map_cons, List.map_nil, subst_eqF]; rfl) ?_
      (by simp only [List.length_cons, List.length_nil]; omega) (forall_mem_one hy)
      forall_mem_nil (forall_mem_two hvT (hsT 0)) forall_mem_nil (forall_mem_two hyT (hsR 0))
      (by simp only [List.length_cons, List.length_nil]; omega) hw
    intro bs _ _
    cases hb : asg bs 0 with
    | true => exact ⟨_, List.mem_cons_self, hb⟩
    | false =>
        refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), ?_⟩
        rw [eval_eqF, decide_eq_true_eq]
        simp only [List.map_cons, List.map_nil, bval, BForm.eval, hb, Bool.toNat_false]

end CountLemmas

/-- Size hypothesis for a counting tree: every bit of every subtree count of height at most `H`
has size at most `E`. -/
def CountSizeOK {α : Type} (leaf : Nat → BForm α) (H E : Nat) : Prop :=
  ∀ h, h ≤ H → ∀ off, ∀ x ∈ countBits leaf h off, x.size ≤ E

/-- Under `CountSizeOK`, every leaf has size at most `E`. -/
theorem CountSizeOK.leaf {α : Type} {leaf : Nat → BForm α} {H E : Nat}
    (hS : CountSizeOK leaf H E) (i : Nat) : (leaf i).size ≤ E :=
  hS 0 (Nat.zero_le _) i _ (List.mem_singleton.mpr rfl)

/-- Leaves of size at most `s` satisfy `CountSizeOK` with the polynomial bound `2 * 78 ^ H * s`. -/
theorem countSizeOK_of_leaf {α : Type} {leaf : Nat → BForm α} {s : Nat} (hs1 : 1 ≤ s)
    (hs : ∀ i, (leaf i).size ≤ s) (H : Nat) : CountSizeOK leaf H (2 * 78 ^ H * s) :=
  fun _ hH off => countBits_size_le leaf hs1 hs hH off

/-- Number of indices `i` in `[off, off + len)` with `g i = true`. -/
def cntRange (g : Nat → Bool) (off : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => cntRange g off len + (g (off + len)).toNat

/-- `cntRange` is additive over adjacent ranges. -/
theorem cntRange_add (g : Nat → Bool) (off a : Nat) :
    ∀ b : Nat, cntRange g off (a + b) = cntRange g off a + cntRange g (off + a) b
  | 0 => rfl
  | b + 1 => by
      rw [← Nat.add_assoc]
      simp only [cntRange, cntRange_add g off a b, Nat.add_assoc]

/-- Step count of the constant-evaluation induction over a tree of height `h` with per-node cost
`c`. -/
def cstSteps (c : Nat) : Nat → Nat
  | 0 => c
  | h + 1 => 2 * cstSteps c h + c

/-- Closed-form bound for `cstSteps`. -/
theorem cstSteps_le (c : Nat) : ∀ h : Nat, cstSteps c h + c ≤ 2 ^ (h + 1) * c
  | 0 => by simp only [cstSteps, Nat.zero_add, Nat.pow_one]; omega
  | h + 1 => by
      have ih := cstSteps_le c h
      have hE : 2 ^ (h + 1 + 1) * c = 2 * (2 ^ (h + 1) * c) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ (h + 1)) 2, Nat.mul_assoc]
      rw [hE]
      simp only [cstSteps]
      omega

/-- The uniform truth-table bound dominates `2 * E + 5`. -/
theorem le_ttSize (H E : Nat) : 2 * E + 5 ≤ ttSize H E := by
  have h₁ : 1 * (2 * E + 5) ≤ 2 ^ (2 * H + 4) * (2 * E + 5) :=
    Nat.mul_le_mul_right _ (Nat.pow_pos (by decide))
  unfold ttSize
  omega

/-- The uniform template bound is at least `161`. -/
theorem le_tmplSize (H : Nat) : 161 ≤ tmplSize H := by
  have h₁ := le_ttSize H (78 * 2 ^ H)
  have h₂ := le_tmpl H
  unfold tmplSize
  omega

/-- The width budget dominates `E` and four truth-table formulas. -/
theorem le_widthReq (H E : Nat) : E + 4 * ttSize H E + 8 ≤ widthReq H E := by
  have h₁ : 1 * E ≤ (3 * H + 8) * E := Nat.mul_le_mul_right E (by omega)
  unfold widthReq
  omega

/-- Arithmetic core of the invariant step: with at most one of `p`, `P` true, replacing `y` by
`y ∨ p` raises a count bounded by `ℓ + [P]` to one bounded by `ℓ + [P ∨ p]`. -/
theorem le_step_arith (P p y : Bool) (c c' ℓ : Nat) (h₁ : (!(p && P)) = true)
    (h₂ : c' + y.toNat = c + (y || p).toNat) (h₃ : c ≤ ℓ + P.toNat) :
    c' ≤ ℓ + (P || p).toNat := by
  cases P <;> cases p <;> cases y <;> simp at h₁ h₂ h₃ ⊢ <;> omega

section TreeLemmas

variable {n : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)} {w : Nat}

/-- **Single-bit increment lemma (Buss 1987):** if two leaf vectors agree everywhere except at
position `t`, then Frege proves `val (count leaf') + [leaf t] = val (count leaf) + [leaf' t]` in
`(h + 1) * (bacSteps H + 2)` steps, by induction along the root-to-leaf path of position `t` in the
adder tree of height `h`. -/
theorem frege_count_inc_single_bit {H E : Nat} (leaf leaf' : Nat → BForm (Fin n)) (t : Nat)
    (hS : CountSizeOK leaf H E) (hS' : CountSizeOK leaf' H E) (hw : widthReq H E ≤ w) :
    ∀ (h off : Nat), h ≤ H → off ≤ t → t < off + 2 ^ h →
      (∀ i, off ≤ i → i < off + 2 ^ h → i ≠ t → leaf i = leaf' i) →
      Derives cnf avail w
        (bseq [] [relF (leaf t) (leaf' t) (countBits leaf h off) (countBits leaf' h off)])
        ((h + 1) * (bacSteps H + 2))
  | 0, off, _, h1, h2, _ => by
      have ht : t = off := by simp only [Nat.pow_zero] at h2; omega
      subst ht
      exact (frege_rel_leaf (H := H) (leaf t) (leaf' t) (hS.leaf t) (hS'.leaf t) hw).steps_le
        (by omega)
  | h + 1, off, hH, h1, h2, hag => by
      have hp : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ]; omega
      have hlen : ∀ (lf : Nat → BForm (Fin n)) (o : Nat), (countBits lf h o).length = h + 1 :=
        fun lf o => countBits_length lf h o
      have hW := le_widthReq H E
      have hE : (h + 1 + 1) * (bacSteps H + 2) =
          (h + 1) * (bacSteps H + 2) + (bacSteps H + 2) := Nat.succ_mul _ _
      rcases Nat.lt_or_ge t (off + 2 ^ h) with hlt | hge
      · have ih := frege_count_inc_single_bit leaf leaf' t hS hS' hw h off (by omega) h1 hlt
          (fun i a b c => hag i a (by omega) c)
        have hR : countBits leaf h (off + 2 ^ h) = countBits leaf' h (off + 2 ^ h) :=
          countBits_congr _ _ h _ (fun i a b => hag i (by omega) (by omega) (by omega))
        have hP' : ∀ x ∈ addBits (countBits leaf' h off) (countBits leaf h (off + 2 ^ h)),
            x.size ≤ E := by
          rw [hR]; exact hS' (h + 1) hH off
        have hnode := frege_rel_add_left (cnf := cnf) (avail := avail) (H := H) (leaf t) (leaf' t)
          (countBits leaf h off) (countBits leaf' h off) (countBits leaf h (off + 2 ^ h))
          (hlen _ _) (hlen _ _) (hlen _ _) (by omega) (hS.leaf t) (hS'.leaf t)
          (hS h (by omega) off) (hS' h (by omega) off) (hS h (by omega) _) (hS (h + 1) hH off)
          hP' hw
        have hA := size_relF_le (K := 2 * H + 4) (leaf t) (leaf' t) _ _ (hS.leaf t) (hS'.leaf t)
          (hS h (by omega) off) (hS' h (by omega) off) (by rw [hlen, hlen]; omega)
        have hB : (relF (leaf t) (leaf' t)
            (addBits (countBits leaf h off) (countBits leaf h (off + 2 ^ h)))
            (addBits (countBits leaf' h off) (countBits leaf h (off + 2 ^ h)))).size ≤
            ttSize H E :=
          size_relF_le (K := 2 * H + 4) (leaf t) (leaf' t) _ _ (hS.leaf t) (hS'.leaf t)
            (hS (h + 1) hH off) hP'
            (by rw [addBits_length _ _ (by rw [hlen, hlen]), addBits_length _ _ (by rw [hlen, hlen]),
              hlen, hlen]; omega)
        show Derives cnf avail w (bseq [] [relF (leaf t) (leaf' t)
          (addBits (countBits leaf h off) (countBits leaf h (off + 2 ^ h)))
          (addBits (countBits leaf' h off) (countBits leaf' h (off + 2 ^ h)))]) _
        rw [← hR]
        refine (Derives.mp _ ih hnode ?_).steps_le (by omega)
        simp only [fsum_cons, fsum_nil]
        change _ ≤ ttSize H E at hA
        omega
      · have ih := frege_count_inc_single_bit leaf leaf' t hS hS' hw h (off + 2 ^ h) (by omega)
          hge (by omega) (fun i a b c => hag i (by omega) (by omega) c)
        have hL : countBits leaf h off = countBits leaf' h off :=
          countBits_congr _ _ h _ (fun i a b => hag i a (by omega) (by omega))
        have hP' : ∀ x ∈ addBits (countBits leaf h off) (countBits leaf' h (off + 2 ^ h)),
            x.size ≤ E := by
          rw [hL]; exact hS' (h + 1) hH off
        have hnode := frege_rel_add_right (cnf := cnf) (avail := avail) (H := H) (leaf t) (leaf' t)
          (countBits leaf h off) (countBits leaf h (off + 2 ^ h)) (countBits leaf' h (off + 2 ^ h))
          (hlen _ _) (hlen _ _) (hlen _ _) (by omega) (hS.leaf t) (hS'.leaf t)
          (hS h (by omega) off) (hS h (by omega) _) (hS' h (by omega) _) (hS (h + 1) hH off)
          hP' hw
        have hA := size_relF_le (K := 2 * H + 4) (leaf t) (leaf' t) _ _ (hS.leaf t) (hS'.leaf t)
          (hS h (by omega) (off + 2 ^ h)) (hS' h (by omega) (off + 2 ^ h))
          (by rw [hlen, hlen]; omega)
        have hB : (relF (leaf t) (leaf' t)
            (addBits (countBits leaf h off) (countBits leaf h (off + 2 ^ h)))
            (addBits (countBits leaf h off) (countBits leaf' h (off + 2 ^ h)))).size ≤
            ttSize H E :=
          size_relF_le (K := 2 * H + 4) (leaf t) (leaf' t) _ _ (hS.leaf t) (hS'.leaf t)
            (hS (h + 1) hH off) hP'
            (by rw [addBits_length _ _ (by rw [hlen, hlen]), addBits_length _ _ (by rw [hlen, hlen]),
              hlen]; omega)
        show Derives cnf avail w (bseq [] [relF (leaf t) (leaf' t)
          (addBits (countBits leaf h off) (countBits leaf h (off + 2 ^ h)))
          (addBits (countBits leaf' h off) (countBits leaf' h (off + 2 ^ h)))]) _
        rw [← hL]
        refine (Derives.mp _ ih hnode ?_).steps_le (by omega)
        simp only [fsum_cons, fsum_nil]
        change _ ≤ ttSize H E at hA
        omega

/-- **Evaluation of a count on decided leaves:** if every leaf in the range is either provable
(`g i = true`) or refutable (`g i = false`) in `kL` steps, then Frege proves that the count has
exactly the value `cntRange g off (2 ^ h)`. -/
theorem frege_count_const {H E kL : Nat} (leaf : Nat → BForm (Fin n)) (g : Nat → Bool)
    (hS : CountSizeOK leaf H E) (hw : widthReq H E ≤ w) :
    ∀ (h off : Nat), h ≤ H →
      (∀ i, off ≤ i → i < off + 2 ^ h →
        (g i = true → Derives cnf avail w (bseq [] [leaf i]) kL) ∧
        (g i = false → Derives cnf avail w (bseq [leaf i] []) kL)) →
      Derives cnf avail w (bseq [] [eqF (countBits leaf h off) (cntRange g off (2 ^ h))])
        (cstSteps (kL + bacSteps H + 4) h)
  | 0, off, _, hleaf => by
      have hW := le_widthReq H E
      have hy := hS.leaf off
      have hc : cntRange g off (2 ^ 0) = (g off).toNat := by
        show 0 + (g (off + 0)).toNat = _
        rw [Nat.zero_add]; rfl
      have hsz : ∀ u : Nat, (eqF [leaf off] u).size ≤ ttSize H E := fun u =>
        size_eqF_le _ _ (forall_mem_one hy) (by simp only [List.length_cons, List.length_nil]; omega)
      have hl := hleaf off (Nat.le_refl _) (by simp only [Nat.pow_zero]; omega)
      have hb := frege_eq_leaf (cnf := cnf) (avail := avail) (H := H) (leaf off) hy hw
      show Derives cnf avail w (bseq [] [eqF [leaf off] (cntRange g off (2 ^ 0))]) _
      rw [hc]
      cases hg : g off with
      | true =>
          have h1 := hsz 1
          exact (Derives.mp (leaf off) (hl.1 hg) hb.1
            (by simp only [fsum_cons, fsum_nil]; omega)).steps_le
            (by simp only [cstSteps]; omega)
      | false =>
          have h0 := hsz 0
          have h₂ : Derives cnf avail w (bseq [leaf off] [eqF [leaf off] 0]) (kL + 1) :=
            Derives.struct (hl.2 hg) (fun x hx => hx) (fun x hx => by cases hx)
              (by simp only [fsum_cons, fsum_nil]; omega)
          exact (Derives.cut (leaf off) hb.2 h₂ (by simp only [fsum_cons, fsum_nil]; omega)).steps_le
            (by simp only [cstSteps]; omega)
  | h + 1, off, hH, hleaf => by
      have hW := le_widthReq H E
      have hp : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ]; omega
      have hlen : ∀ o : Nat, (countBits leaf h o).length = h + 1 := fun o => countBits_length leaf h o
      have ihL := frege_count_const leaf g hS hw h off (by omega)
        (fun i a b => hleaf i a (by omega))
      have ihR := frege_count_const leaf g hS hw h (off + 2 ^ h) (by omega)
        (fun i a b => hleaf i (by omega) (by omega))
      have hnode := frege_eq_add (cnf := cnf) (avail := avail) (H := H)
        (countBits leaf h off) (countBits leaf h (off + 2 ^ h))
        (cntRange g off (2 ^ h)) (cntRange g (off + 2 ^ h) (2 ^ h)) (hlen _) (hlen _) (by omega)
        (hS h (by omega) off) (hS h (by omega) _) (hS (h + 1) hH off) hw
      have hA := size_eqF_le (K := 2 * H + 4) _ (cntRange g off (2 ^ h)) (hS h (by omega) off)
        (by rw [hlen]; omega)
      have hB := size_eqF_le (K := 2 * H + 4) _ (cntRange g (off + 2 ^ h) (2 ^ h))
        (hS h (by omega) (off + 2 ^ h)) (by rw [hlen]; omega)
      have hC := size_eqF_le (K := 2 * H + 4) _
        (cntRange g off (2 ^ h) + cntRange g (off + 2 ^ h) (2 ^ h)) (hS (h + 1) hH off)
        (by rw [countBits_length]; omega)
      change _ ≤ ttSize H E at hA
      change _ ≤ ttSize H E at hB
      change _ ≤ ttSize H E at hC
      rw [hp, cntRange_add]
      have hL' : Derives cnf avail w (bseq [eqF (countBits leaf h (off + 2 ^ h))
          (cntRange g (off + 2 ^ h) (2 ^ h))]
          [eqF (countBits leaf h off) (cntRange g off (2 ^ h)),
            eqF (countBits leaf (h + 1) off)
              (cntRange g off (2 ^ h) + cntRange g (off + 2 ^ h) (2 ^ h))]) _ :=
        Derives.struct ihL (fun x hx => by cases hx)
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (by simp only [fsum_cons, fsum_nil]; omega)
      have hcut := Derives.cut _ hL' hnode (by simp only [fsum_cons, fsum_nil]; omega)
      exact (Derives.mp _ ihR hcut (by simp only [fsum_cons, fsum_nil]; omega)).steps_le
        (by simp only [cstSteps]; omega)

/-- **Invariant step:** if at most one of `p`, `P` holds, the count `C'` arises from `C` by
replacing the bit `y` by `y ∨ p`, and `val C ≤ ℓ + [P]`, then `val C' ≤ ℓ + [P ∨ p]`. -/
theorem frege_le_step {H E v ℓ : Nat} (P p y : BForm (Fin n)) (C C' : List (BForm (Fin n)))
    (hC : C.length = v) (hC' : C'.length = v) (hv : v ≤ H + 1)
    (hP : P.size ≤ E) (hy : y.size ≤ E)
    (hy' : (BForm.or y p).size ≤ E) (hP' : (BForm.or P p).size ≤ E)
    (hEC : ∀ x ∈ C, x.size ≤ E) (hEC' : ∀ x ∈ C', x.size ≤ E) (hw : widthReq H E ≤ w) :
    Derives cnf avail w
      (bseq [BForm.neg (BForm.and p P), relF y (BForm.or y p) C C', kF ℓ P C]
        [kF ℓ (BForm.or P p) C']) (bacSteps H) := by
  have hp : p.size ≤ E := by simp only [BForm.size] at hy'; omega
  have eC : (varsFrom 3 v).map (BForm.subst (atomσ (P :: p :: y :: (C ++ C')))) = C :=
    varsFrom_subst_eq (pre := [P, p, y]) (post := C')
      (by simp only [List.cons_append, List.nil_append]) rfl hC.symm
  have eC' : (varsFrom (3 + v) v).map (BForm.subst (atomσ (P :: p :: y :: (C ++ C')))) = C' :=
    varsFrom_subst_eq (pre := P :: p :: y :: C) (post := [])
      (by simp only [List.append_nil, List.cons_append])
      (by simp only [List.length_cons, hC]; omega) hC'.symm
  have h78 := le_tmpl H
  have h161 := le_tmplSize H
  have hTT := le_ttSize H E
  refine bac (H := H) (E := E) (P :: p :: y :: (C ++ C'))
    [.neg (.and (.var 1) (.var 0)),
      relF (.var 2) (.or (.var 2) (.var 1)) (varsFrom 3 v) (varsFrom (3 + v) v),
      kF ℓ (.var 0) (varsFrom 3 v)]
    [kF ℓ (.or (.var 0) (.var 1)) (varsFrom (3 + v) v)]
    (by simp only [List.map_cons, List.map_nil, subst_relF, subst_kF, eC, eC']; rfl)
    (by simp only [List.map_cons, List.map_nil, subst_kF, eC']; rfl)
    ?_ (by simp only [List.length_cons, List.length_append, hC, hC']; omega) ?_
    (forall_mem_three ?_ ?_ ?_) (forall_mem_one ?_) (forall_mem_three ?_ ?_ ?_) (forall_mem_one ?_)
    (by simp only [List.length_cons, List.length_nil]; omega) hw
  · intro bs _ hΓ
    refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    have h₁ := hΓ _ List.mem_cons_self
    have h₂ := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h₃ := hΓ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
    rw [eval_relF, decide_eq_true_eq] at h₂
    rw [eval_kF, decide_eq_true_eq] at h₃ ⊢
    exact le_step_arith _ _ _ _ _ _ h₁ h₂ h₃
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hP
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hp
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hy
        · rcases List.mem_append.mp hx with h | h
          · exact hEC x h
          · exact hEC' x h
  · simp only [BForm.size]; omega
  · exact size_relF_le _ _ _ _ (by simp only [BForm.size]; omega)
      (by simp only [BForm.size]; omega) (tmpl_vars_size H _ _) (tmpl_vars_size H _ _)
      (by rw [varsFrom_length, varsFrom_length]; omega)
  · exact size_kF_le _ _ _ (by simp only [BForm.size]; omega) (tmpl_vars_size H _ _)
      (by rw [varsFrom_length]; omega)
  · exact size_kF_le _ _ _ (by simp only [BForm.size]; omega) (tmpl_vars_size H _ _)
      (by rw [varsFrom_length]; omega)
  · simp only [BForm.size]; omega
  · exact size_relF_le _ _ _ _ hy hy' hEC hEC' (by omega)
  · exact size_kF_le _ _ _ hP hEC (by omega)
  · exact size_kF_le _ _ _ hP' hEC' (by omega)

/-- **Invariant initialization:** `val C = 0  ⇒  val C ≤ 0 + [⊥]`. -/
theorem frege_le_init {H E v : Nat} (C : List (BForm (Fin n))) (hC : C.length = v)
    (hv : v ≤ H + 1) (hE1 : 1 ≤ E) (hEC : ∀ x ∈ C, x.size ≤ E) (hw : widthReq H E ≤ w) :
    Derives cnf avail w (bseq [eqF C 0] [kF 0 (.cst false) C]) (bacSteps H) := by
  have eC : (varsFrom 0 v).map (BForm.subst (atomσ C)) = C :=
    varsFrom_subst_eq (pre := []) (post := [])
      (by simp only [List.append_nil, List.nil_append]) rfl hC.symm
  have h78 := le_tmpl H
  refine bac (H := H) (E := E) C [eqF (varsFrom 0 v) 0] [kF 0 (.cst false) (varsFrom 0 v)]
    (by simp only [List.map_cons, List.map_nil, subst_eqF, eC])
    (by simp only [List.map_cons, List.map_nil, subst_kF, eC]; rfl)
    ?_ (by omega) hEC (forall_mem_one ?_) (forall_mem_one ?_) (forall_mem_one ?_)
    (forall_mem_one ?_) (by simp only [List.length_cons, List.length_nil]; omega) hw
  · intro bs _ hΓ
    refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    have h₁ := hΓ _ (List.mem_singleton.mpr rfl)
    rw [eval_eqF, decide_eq_true_eq] at h₁
    rw [eval_kF, decide_eq_true_eq, h₁]
    exact Nat.zero_le _
  · exact size_eqF_le _ _ (tmpl_vars_size H _ _) (by rw [varsFrom_length]; omega)
  · exact size_kF_le _ _ _ (by simp only [BForm.size]; omega) (tmpl_vars_size H _ _)
      (by rw [varsFrom_length]; omega)
  · exact size_eqF_le _ _ hEC (by omega)
  · exact size_kF_le _ _ _ (by simp only [BForm.size]; omega) hEC (by omega)

/-- **Invariant weakening between phases:** `val C ≤ ℓ + [P]  ⇒  val C ≤ (ℓ + 1) + [⊥]`. -/
theorem frege_le_weaken {H E v ℓ : Nat} (P : BForm (Fin n)) (C : List (BForm (Fin n)))
    (hC : C.length = v) (hv : v ≤ H + 1) (hE1 : 1 ≤ E) (hP : P.size ≤ E)
    (hEC : ∀ x ∈ C, x.size ≤ E) (hw : widthReq H E ≤ w) :
    Derives cnf avail w (bseq [kF ℓ P C] [kF (ℓ + 1) (.cst false) C]) (bacSteps H) := by
  have eC : (varsFrom 1 v).map (BForm.subst (atomσ (P :: C))) = C :=
    varsFrom_subst_eq (pre := [P]) (post := [])
      (by simp only [List.append_nil, List.cons_append, List.nil_append]) rfl hC.symm
  have h78 := le_tmpl H
  refine bac (H := H) (E := E) (P :: C) [kF ℓ (.var 0) (varsFrom 1 v)]
    [kF (ℓ + 1) (.cst false) (varsFrom 1 v)]
    (by simp only [List.map_cons, List.map_nil, subst_kF, eC]; rfl)
    (by simp only [List.map_cons, List.map_nil, subst_kF, eC]; rfl)
    ?_ (by simp only [List.length_cons, hC]; omega) ?_ (forall_mem_one ?_) (forall_mem_one ?_)
    (forall_mem_one ?_) (forall_mem_one ?_)
    (by simp only [List.length_cons, List.length_nil]; omega) hw
  · intro bs _ hΓ
    refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    have h₁ := hΓ _ (List.mem_singleton.mpr rfl)
    rw [eval_kF, decide_eq_true_eq] at h₁ ⊢
    have h₂ := Bool.toNat_le ((BForm.var 0).eval (asg bs))
    omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hP
    · exact hEC x hx
  · exact size_kF_le _ _ _ (by simp only [BForm.size]; omega) (tmpl_vars_size H _ _)
      (by rw [varsFrom_length]; omega)
  · exact size_kF_le _ _ _ (by simp only [BForm.size]; omega) (tmpl_vars_size H _ _)
      (by rw [varsFrom_length]; omega)
  · exact size_kF_le _ _ _ hP hEC (by omega)
  · exact size_kF_le _ _ _ (by simp only [BForm.size]; omega) hEC (by omega)

/-- **Final contradiction:** `val C ≤ ℓ + [⊥]` and `val C = ℓ + 1` are jointly refutable. -/
theorem frege_le_contra {H E v ℓ : Nat} (C : List (BForm (Fin n))) (hC : C.length = v)
    (hv : v ≤ H + 1) (hE1 : 1 ≤ E) (hEC : ∀ x ∈ C, x.size ≤ E) (hw : widthReq H E ≤ w) :
    Derives cnf avail w (bseq [kF ℓ (.cst false) C, eqF C (ℓ + 1)] []) (bacSteps H) := by
  have eC : (varsFrom 0 v).map (BForm.subst (atomσ C)) = C :=
    varsFrom_subst_eq (pre := []) (post := [])
      (by simp only [List.append_nil, List.nil_append]) rfl hC.symm
  have h78 := le_tmpl H
  refine bac (H := H) (E := E) C [kF ℓ (.cst false) (varsFrom 0 v), eqF (varsFrom 0 v) (ℓ + 1)] []
    (by simp only [List.map_cons, List.map_nil, subst_kF, subst_eqF, eC]; rfl) rfl
    ?_ (by omega) hEC (forall_mem_two ?_ ?_) forall_mem_nil (forall_mem_two ?_ ?_) forall_mem_nil
    (by simp only [List.length_cons, List.length_nil]; omega) hw
  · intro bs _ hΓ
    exfalso
    have h₁ := hΓ _ List.mem_cons_self
    have h₂ := hΓ _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    rw [eval_kF, decide_eq_true_eq] at h₁
    rw [eval_eqF, decide_eq_true_eq] at h₂
    simp only [BForm.eval, Bool.toNat_false] at h₁
    omega
  · exact size_kF_le _ _ _ (by simp only [BForm.size]; omega) (tmpl_vars_size H _ _)
      (by rw [varsFrom_length]; omega)
  · exact size_eqF_le _ _ (tmpl_vars_size H _ _) (by rw [varsFrom_length]; omega)
  · exact size_kF_le _ _ _ (by simp only [BForm.size]; omega) hEC (by omega)
  · exact size_eqF_le _ _ hEC (by omega)

end TreeLemmas

/-! ## Section 7: Biconditional Toolkit -/

/-- A property holding on two lists holds on their concatenation. -/
theorem forall_mem_append {α : Type} {p : α → Prop} {l₁ l₂ : List α}
    (h₁ : ∀ x ∈ l₁, p x) (h₂ : ∀ x ∈ l₂, p x) : ∀ x ∈ l₁ ++ l₂, p x :=
  fun x hx => (List.mem_append.mp hx).elim (h₁ x) (h₂ x)

section IffToolkit

variable {n : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)} {w : Nat}

/-- Reflexivity of the biconditional: `⇒ φ ↔ φ` in a constant number of steps. -/
theorem frege_iff_refl (φ : BForm (Fin n)) (hw : φ.size + (BForm.iff φ φ).size + 1 ≤ w) :
    Derives cnf avail w (bseq [] [BForm.iff φ φ]) (2 ^ 1 * (2 * 9 + 2)) := by
  refine derives_of_valid_eq [φ] [] [BForm.iff (.var 0) (.var 0)] 9 rfl rfl ?_
    (forall_mem_append forall_mem_nil (forall_mem_one (by decide)))
    (by simp only [fsum_cons, fsum_nil]; omega)
  intro bs _ _
  exact ⟨_, List.mem_singleton.mpr rfl, by rw [BForm.eval_iff]; exact decide_eq_true rfl⟩

/-- Symmetry of the biconditional: `φ ↔ ψ ⇒ ψ ↔ φ` in a constant number of steps. -/
theorem frege_iff_symm (φ ψ : BForm (Fin n))
    (hw : φ.size + ψ.size + (BForm.iff φ ψ).size + (BForm.iff ψ φ).size + 1 ≤ w) :
    Derives cnf avail w (bseq [BForm.iff φ ψ] [BForm.iff ψ φ]) (2 ^ 2 * (2 * 9 + 2)) := by
  refine derives_of_valid_eq [φ, ψ] [BForm.iff (.var 0) (.var 1)] [BForm.iff (.var 1) (.var 0)] 9
    rfl rfl ?_ (forall_mem_append (forall_mem_one (by decide)) (forall_mem_one (by decide)))
    (by simp only [fsum_cons, fsum_nil]; omega)
  intro bs _ hΓ
  have h₁ := hΓ _ (List.mem_singleton.mpr rfl)
  rw [BForm.eval_iff, decide_eq_true_eq] at h₁
  exact ⟨_, List.mem_singleton.mpr rfl, by rw [BForm.eval_iff]; exact decide_eq_true h₁.symm⟩

/-- Transitivity of the biconditional: `φ ↔ ψ, ψ ↔ χ ⇒ φ ↔ χ` in a constant number of steps. -/
theorem frege_iff_trans (φ ψ χ : BForm (Fin n))
    (hw : φ.size + ψ.size + χ.size + (BForm.iff φ ψ).size + (BForm.iff ψ χ).size +
      (BForm.iff φ χ).size + 1 ≤ w) :
    Derives cnf avail w (bseq [BForm.iff φ ψ, BForm.iff ψ χ] [BForm.iff φ χ])
      (2 ^ 3 * (2 * 9 + 2)) := by
  refine derives_of_valid_eq [φ, ψ, χ] [BForm.iff (.var 0) (.var 1), BForm.iff (.var 1) (.var 2)]
    [BForm.iff (.var 0) (.var 2)] 9 rfl rfl ?_
    (forall_mem_append (forall_mem_two (by decide) (by decide)) (forall_mem_one (by decide)))
    (by simp only [fsum_cons, fsum_nil]; omega)
  intro bs _ hΓ
  have h₁ := hΓ _ List.mem_cons_self
  have h₂ := hΓ _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
  rw [BForm.eval_iff, decide_eq_true_eq] at h₁ h₂
  exact ⟨_, List.mem_singleton.mpr rfl, by
    rw [BForm.eval_iff]; exact decide_eq_true (h₁.trans h₂)⟩

/-- Modus ponens for the biconditional: `φ ↔ ψ, φ ⇒ ψ` in a constant number of steps. -/
theorem frege_iff_mp (φ ψ : BForm (Fin n))
    (hw : 2 * φ.size + 2 * ψ.size + (BForm.iff φ ψ).size + 1 ≤ w) :
    Derives cnf avail w (bseq [BForm.iff φ ψ, φ] [ψ]) (2 ^ 2 * (2 * 9 + 2)) := by
  refine derives_of_valid_eq [φ, ψ] [BForm.iff (.var 0) (.var 1), .var 0] [.var 1] 9
    rfl rfl ?_ (forall_mem_append (forall_mem_two (by decide) (by decide))
      (forall_mem_one (by decide)))
    (by simp only [fsum_cons, fsum_nil]; omega)
  intro bs _ hΓ
  have h₁ := hΓ _ List.mem_cons_self
  have h₂ := hΓ _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
  rw [BForm.eval_iff, decide_eq_true_eq] at h₁
  exact ⟨_, List.mem_singleton.mpr rfl, h₁ ▸ h₂⟩

/-- Congruence of the biconditional under negation. -/
theorem frege_iff_congr_neg (φ φ' : BForm (Fin n))
    (hw : φ.size + φ'.size + (BForm.iff φ φ').size +
      (BForm.iff (BForm.neg φ) (BForm.neg φ')).size + 1 ≤ w) :
    Derives cnf avail w (bseq [BForm.iff φ φ'] [BForm.iff (BForm.neg φ) (BForm.neg φ')])
      (2 ^ 2 * (2 * 17 + 2)) := by
  refine derives_of_valid_eq [φ, φ'] [BForm.iff (.var 0) (.var 1)]
    [BForm.iff (.neg (.var 0)) (.neg (.var 1))] 17 rfl rfl ?_
    (forall_mem_append (forall_mem_one (by decide)) (forall_mem_one (by decide)))
    (by simp only [fsum_cons, fsum_nil]; omega)
  intro bs _ hΓ
  have h₁ := hΓ _ (List.mem_singleton.mpr rfl)
  rw [BForm.eval_iff, decide_eq_true_eq] at h₁
  simp only [BForm.eval] at h₁
  exact ⟨_, List.mem_singleton.mpr rfl, by
    rw [BForm.eval_iff]; simp only [BForm.eval, h₁]; exact decide_eq_true trivial⟩

/-- Congruence of the biconditional under conjunction. -/
theorem frege_iff_congr_and (φ φ' ψ ψ' : BForm (Fin n))
    (hw : φ.size + φ'.size + ψ.size + ψ'.size + (BForm.iff φ φ').size + (BForm.iff ψ ψ').size +
      (BForm.iff (BForm.and φ ψ) (BForm.and φ' ψ')).size + 1 ≤ w) :
    Derives cnf avail w
      (bseq [BForm.iff φ φ', BForm.iff ψ ψ'] [BForm.iff (BForm.and φ ψ) (BForm.and φ' ψ')])
      (2 ^ 4 * (2 * 17 + 2)) := by
  refine derives_of_valid_eq [φ, φ', ψ, ψ']
    [BForm.iff (.var 0) (.var 1), BForm.iff (.var 2) (.var 3)]
    [BForm.iff (.and (.var 0) (.var 2)) (.and (.var 1) (.var 3))] 17 rfl rfl ?_
    (forall_mem_append (forall_mem_two (by decide) (by decide)) (forall_mem_one (by decide)))
    (by simp only [fsum_cons, fsum_nil]; omega)
  intro bs _ hΓ
  have h₁ := hΓ _ List.mem_cons_self
  have h₂ := hΓ _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
  rw [BForm.eval_iff, decide_eq_true_eq] at h₁ h₂
  simp only [BForm.eval] at h₁ h₂
  exact ⟨_, List.mem_singleton.mpr rfl, by
    rw [BForm.eval_iff]; simp only [BForm.eval, h₁, h₂]; exact decide_eq_true trivial⟩

/-- Congruence of the biconditional under disjunction. -/
theorem frege_iff_congr_or (φ φ' ψ ψ' : BForm (Fin n))
    (hw : φ.size + φ'.size + ψ.size + ψ'.size + (BForm.iff φ φ').size + (BForm.iff ψ ψ').size +
      (BForm.iff (BForm.or φ ψ) (BForm.or φ' ψ')).size + 1 ≤ w) :
    Derives cnf avail w
      (bseq [BForm.iff φ φ', BForm.iff ψ ψ'] [BForm.iff (BForm.or φ ψ) (BForm.or φ' ψ')])
      (2 ^ 4 * (2 * 17 + 2)) := by
  refine derives_of_valid_eq [φ, φ', ψ, ψ']
    [BForm.iff (.var 0) (.var 1), BForm.iff (.var 2) (.var 3)]
    [BForm.iff (.or (.var 0) (.var 2)) (.or (.var 1) (.var 3))] 17 rfl rfl ?_
    (forall_mem_append (forall_mem_two (by decide) (by decide)) (forall_mem_one (by decide)))
    (by simp only [fsum_cons, fsum_nil]; omega)
  intro bs _ hΓ
  have h₁ := hΓ _ List.mem_cons_self
  have h₂ := hΓ _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
  rw [BForm.eval_iff, decide_eq_true_eq] at h₁ h₂
  simp only [BForm.eval] at h₁ h₂
  exact ⟨_, List.mem_singleton.mpr rfl, by
    rw [BForm.eval_iff]; simp only [BForm.eval, h₁, h₂]; exact decide_eq_true trivial⟩

/-- **Replacement theorem for the biconditional:** if `Γ ⇒ σ i ↔ σ' i` is derivable for every
variable `i`, then for every template `T` the sequent `Γ ⇒ T[σ] ↔ T[σ']` is derivable in a number
of steps linear in the size of `T`. -/
theorem frege_iff_congr {Γ : List (BForm (Fin n))} (σ σ' : Nat → BForm (Fin n)) {kv : Nat}
    (hvar : ∀ i, Derives cnf avail w (bseq Γ [BForm.iff (σ i) (σ' i)]) kv) (T : BForm Nat)
    (hw : fsum Γ + 9 * ((T.subst σ).size + (T.subst σ').size) + 40 ≤ w) :
    Derives cnf avail w (bseq Γ [BForm.iff (T.subst σ) (T.subst σ')]) (T.size * (kv + 600)) := by
  induction T with
  | var i =>
      simp only [BForm.subst, BForm.size]
      exact (hvar i).steps_le (by omega)
  | cst b =>
      simp only [BForm.subst, BForm.size] at hw ⊢
      have h₀ := frege_iff_refl (cnf := cnf) (avail := avail) (w := w) (BForm.cst b : BForm (Fin n))
        (by simp only [BForm.iff, BForm.imp, BForm.size]; omega)
      exact (Derives.struct h₀ (fun x hx => by cases hx) (fun x hx => hx)
        (by simp only [fsum_cons, fsum_nil, BForm.iff, BForm.imp, BForm.size]; omega)).steps_le
        (by omega)
  | neg T ih =>
      simp only [BForm.subst, BForm.size] at hw ⊢
      have ih' := ih (by omega)
      have hc := frege_iff_congr_neg (cnf := cnf) (avail := avail) (w := w) (T.subst σ) (T.subst σ')
        (by simp only [BForm.iff, BForm.imp, BForm.size]; omega)
      have hc' : Derives cnf avail w
          (bseq (BForm.iff (T.subst σ) (T.subst σ') :: Γ)
            [BForm.iff (BForm.neg (T.subst σ)) (BForm.neg (T.subst σ'))]) _ :=
        Derives.struct hc (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (fun x hx => hx)
          (by simp only [fsum_cons, fsum_nil, BForm.iff, BForm.imp, BForm.size]; omega)
      have hE : (T.size + 1) * (kv + 600) = T.size * (kv + 600) + (kv + 600) := Nat.succ_mul _ _
      exact (Derives.mp _ ih' hc'
        (by simp only [fsum_cons, fsum_nil, BForm.iff, BForm.imp, BForm.size]; omega)).steps_le
        (by omega)
  | and T₁ T₂ ih₁ ih₂ =>
      simp only [BForm.subst, BForm.size] at hw ⊢
      have ih₁' := ih₁ (by omega)
      have ih₂' := ih₂ (by omega)
      have hc := frege_iff_congr_and (cnf := cnf) (avail := avail) (w := w) (T₁.subst σ)
        (T₁.subst σ') (T₂.subst σ) (T₂.subst σ')
        (by simp only [BForm.iff, BForm.imp, BForm.size]; omega)
      have hc' : Derives cnf avail w
          (bseq (BForm.iff (T₁.subst σ) (T₁.subst σ') :: BForm.iff (T₂.subst σ) (T₂.subst σ') :: Γ)
            [BForm.iff (BForm.and (T₁.subst σ) (T₂.subst σ))
              (BForm.and (T₁.subst σ') (T₂.subst σ'))]) _ :=
        Derives.struct hc (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          (fun x hx => hx)
          (by simp only [fsum_cons, fsum_nil, BForm.iff, BForm.imp, BForm.size]; omega)
      have h₁ : Derives cnf avail w
          (bseq (BForm.iff (T₂.subst σ) (T₂.subst σ') :: Γ)
            [BForm.iff (T₁.subst σ) (T₁.subst σ'),
              BForm.iff (BForm.and (T₁.subst σ) (T₂.subst σ))
                (BForm.and (T₁.subst σ') (T₂.subst σ'))]) _ :=
        Derives.struct ih₁' (fun x hx => List.mem_cons_of_mem _ hx)
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (by simp only [fsum_cons, fsum_nil, BForm.iff, BForm.imp, BForm.size]; omega)
      have hcut := Derives.cut _ h₁ hc'
        (by simp only [fsum_cons, fsum_nil, BForm.iff, BForm.imp, BForm.size]; omega)
      have hE : (T₁.size + T₂.size + 1) * (kv + 600) =
          T₁.size * (kv + 600) + T₂.size * (kv + 600) + (kv + 600) := by
        rw [Nat.succ_mul, Nat.add_mul]
      exact (Derives.mp _ ih₂' hcut
        (by simp only [fsum_cons, fsum_nil, BForm.iff, BForm.imp, BForm.size]; omega)).steps_le
        (by omega)
  | or T₁ T₂ ih₁ ih₂ =>
      simp only [BForm.subst, BForm.size] at hw ⊢
      have ih₁' := ih₁ (by omega)
      have ih₂' := ih₂ (by omega)
      have hc := frege_iff_congr_or (cnf := cnf) (avail := avail) (w := w) (T₁.subst σ)
        (T₁.subst σ') (T₂.subst σ) (T₂.subst σ')
        (by simp only [BForm.iff, BForm.imp, BForm.size]; omega)
      have hc' : Derives cnf avail w
          (bseq (BForm.iff (T₁.subst σ) (T₁.subst σ') :: BForm.iff (T₂.subst σ) (T₂.subst σ') :: Γ)
            [BForm.iff (BForm.or (T₁.subst σ) (T₂.subst σ))
              (BForm.or (T₁.subst σ') (T₂.subst σ'))]) _ :=
        Derives.struct hc (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          (fun x hx => hx)
          (by simp only [fsum_cons, fsum_nil, BForm.iff, BForm.imp, BForm.size]; omega)
      have h₁ : Derives cnf avail w
          (bseq (BForm.iff (T₂.subst σ) (T₂.subst σ') :: Γ)
            [BForm.iff (T₁.subst σ) (T₁.subst σ'),
              BForm.iff (BForm.or (T₁.subst σ) (T₂.subst σ))
                (BForm.or (T₁.subst σ') (T₂.subst σ'))]) _ :=
        Derives.struct ih₁' (fun x hx => List.mem_cons_of_mem _ hx)
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (by simp only [fsum_cons, fsum_nil, BForm.iff, BForm.imp, BForm.size]; omega)
      have hcut := Derives.cut _ h₁ hc'
        (by simp only [fsum_cons, fsum_nil, BForm.iff, BForm.imp, BForm.size]; omega)
      have hE : (T₁.size + T₂.size + 1) * (kv + 600) =
          T₁.size * (kv + 600) + T₂.size * (kv + 600) + (kv + 600) := by
        rw [Nat.succ_mul, Nat.add_mul]
      exact (Derives.mp _ ih₂' hcut
        (by simp only [fsum_cons, fsum_nil, BForm.iff, BForm.imp, BForm.size]; omega)).steps_le
        (by omega)

end IffToolkit

end PNP.BussFregePHP
