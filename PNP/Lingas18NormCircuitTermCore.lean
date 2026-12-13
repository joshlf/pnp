/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized Boolean Circuits, Term Sets, Semi-Disjoint Bilinear Forms & Section 2–3 Lemmata (`Lingas18`)

Module 1 of the strictly additive, zero-black-box formalization of Andrzej Lingas,
*"Small Normalized Boolean Circuits for Semi-disjoint Bilinear Forms Require Logarithmic
Conjunction-depth"* (*CCC 2018*, `10.4230/LIPIcs.CCC.2018.26`; *ECCC TR18-108*,
`https://eccc.weizmann.ac.il/report/2018/108/`; *Theoretical Computer Science* 2020,
`10.1016/j.tcs.2020.03.005`), covering Sections 2–3 and the explicit `[Lingas18-E1]`
counterexample to printed syntactic `Lemma 6`:

1. **Normalized Boolean Circuits & Term Semantics (`Section 2`):**
   - `Lit n`, `Term n`, `NormGate n`, `NormCircuit n l`, `WellFormed`, `IsMonotone`,
     `andGateCount`, `orGateCount`, `nonInputSize`, `evalGate`, `evalOut`, `termSet`,
     `gateConjDepth`, `conjDepth`, `zeroVars`, and `replaceWithOne`.
   - Exact equivalence `evalGate_eq_exists_termSet` and non-emptiness `termSet_nonempty`.
2. **Semi-Disjoint Bilinear Forms, `Conv_n`, `BMM_n`, and `Fact 1` (`Section 2`):**
   - `BilinearForm nx ny l`, `IsSemiDisjoint`, `totalPrimeImplicants`, `convForm`, `bmmForm`.
   - Constructive monotone depth-`1` upper bound `lingas18_fact1_monotone_depth1` (`p` AND-gates,
     `≤ p - l` OR-gates) with instantiations for `Conv_n` (`n^2` AND-gates) and `BMM_n` (`n^3`).
3. **Section 3 Lemmata (`Lemmas 2, 3, 4`):**
   - `lingas18_lemma2_monotone_prime_implicant` and `lingas18_lemma2_bilinear`.
   - Completely discrete `ℚ`-weighted zero-variable restriction `lingas18_lemma3_zero_restriction`
     and `lingas18_lemma3_bilinear` (`≥ p * β^2 * (1 - β)^(k - 2)`).
   - Conjunction-depth literal bound `lingas18_lemma4_conjDepth_lits_le` (`≤ 2^d` literals).
4. **Explicit `[Lingas18-E1]` Refutation of Printed Syntactic `Lemma 6`:**
   - Explicit `11`-gate `1`-irreducible normalized circuit `e1CounterexampleCircuit` computing
     `x_0 ∧ y_0` with `|S_g| = 1`, yet both direct predecessors `h_1, h_2` have zero single-variable
     terms in `termSet`, motivating the semantic prime-implicant repair in Module 2.
-/

set_option autoImplicit false

namespace PNP.Lingas18

/-! ## Section 1: Literals and Syntactic Monom Terms -/

/-- A Boolean literal on `n` variables: `pos = true` is `x_var`, `pos = false` is `¬x_var`. -/
structure Lit (n : Nat) where
  var : Fin n
  pos : Bool
  deriving DecidableEq, Repr

/-- Evaluate a literal `ℓ` under a Boolean assignment `α : Fin n → Bool`. -/
def Lit.eval {n : Nat} (α : Fin n → Bool) (ℓ : Lit n) : Bool :=
  if ℓ.pos then α ℓ.var else !(α ℓ.var)

/-- Positive literal `x_v`. -/
def Lit.mkPos {n : Nat} (v : Fin n) : Lit n := ⟨v, true⟩

/-- Negated literal `¬x_v`. -/
def Lit.mkNeg {n : Nat} (v : Fin n) : Lit n := ⟨v, false⟩

/-- Evaluating a positive literal `x_v` returns `α v`. -/
@[simp] theorem Lit.eval_mkPos {n : Nat} (α : Fin n → Bool) (v : Fin n) :
    (Lit.mkPos v).eval α = α v := rfl

/-- Evaluating a negated literal `¬x_v` returns `!(α v)`. -/
@[simp] theorem Lit.eval_mkNeg {n : Nat} (α : Fin n → Bool) (v : Fin n) :
    (Lit.mkNeg v).eval α = !(α v) := rfl

/-- Syntactic term (monom) in `T(g)`: tracks whether constant `0` appears (`hasZero`)
and the finite set `lits` of distinct literals occurring in the term. -/
@[ext]
structure Term (n : Nat) where
  hasZero : Bool
  lits : Finset (Lit n)
  deriving DecidableEq

/-- The unit term representing Boolean constant `1` (zero literals, no `0`). -/
def Term.one (n : Nat) : Term n := ⟨false, ∅⟩

/-- The zero term representing Boolean constant `0`. -/
def Term.zero (n : Nat) : Term n := ⟨true, ∅⟩

/-- The singleton term for a literal `ℓ`. -/
def Term.ofLit {n : Nat} (ℓ : Lit n) : Term n := ⟨false, {ℓ}⟩

/-- Concatenation (conjunction) of two syntactic terms `t₁` and `t₂`. -/
def Term.mul {n : Nat} (t₁ t₂ : Term n) : Term n :=
  ⟨t₁.hasZero || t₂.hasZero, t₁.lits ∪ t₂.lits⟩

/-- Semantic evaluation (monom) of a syntactic term `t` under assignment `α`. -/
def Term.eval {n : Nat} (α : Fin n → Bool) (t : Term n) : Bool :=
  !t.hasZero && decide (∀ ℓ ∈ t.lits, ℓ.eval α = true)

/-- A term is a zero-term iff it contains constant `0` or a complementary pair `x_v, ¬x_v`. -/
def Term.isZeroTerm {n : Nat} (t : Term n) : Prop :=
  t.hasZero = true ∨ ∃ v : Fin n, Lit.mkPos v ∈ t.lits ∧ Lit.mkNeg v ∈ t.lits

/-- Evaluating `Term.one` always yields `true`. -/
@[simp] theorem Term.eval_one {n : Nat} (α : Fin n → Bool) :
    (Term.one n).eval α = true := by
  simp [Term.eval, Term.one]

/-- Evaluating `Term.zero` always yields `false`. -/
@[simp] theorem Term.eval_zero {n : Nat} (α : Fin n → Bool) :
    (Term.zero n).eval α = false := by
  simp [Term.eval, Term.zero]

/-- Evaluating `Term.ofLit ℓ` agrees with `ℓ.eval α`. -/
@[simp] theorem Term.eval_ofLit {n : Nat} (α : Fin n → Bool) (ℓ : Lit n) :
    (Term.ofLit ℓ).eval α = ℓ.eval α := by
  cases h : ℓ.eval α <;> simp [Term.eval, Term.ofLit, h]

/-- Characterization of `t.eval α = true` in terms of `hasZero` and `lits`. -/
theorem Term.eval_eq_true_iff {n : Nat} {α : Fin n → Bool} {t : Term n} :
    t.eval α = true ↔ t.hasZero = false ∧ ∀ ℓ ∈ t.lits, ℓ.eval α = true := by
  cases hz : t.hasZero <;> simp [Term.eval, hz]

/-- Evaluating `t₁.mul t₂` equals the Boolean conjunction of `t₁.eval α` and `t₂.eval α`. -/
@[simp] theorem Term.eval_mul {n : Nat} (α : Fin n → Bool) (t₁ t₂ : Term n) :
    (t₁.mul t₂).eval α = (t₁.eval α && t₂.eval α) := by
  apply Bool.eq_iff_iff.mpr
  rw [Term.eval_eq_true_iff, Bool.and_eq_true, Term.eval_eq_true_iff, Term.eval_eq_true_iff]
  simp only [Term.mul, Bool.or_eq_false_iff, Finset.mem_union]
  constructor
  · rintro ⟨⟨h1, h2⟩, hall⟩
    exact ⟨⟨h1, fun ℓ hℓ => hall ℓ (Or.inl hℓ)⟩, ⟨h2, fun ℓ hℓ => hall ℓ (Or.inr hℓ)⟩⟩
  · rintro ⟨⟨h1, ha1⟩, ⟨h2, ha2⟩⟩
    exact ⟨⟨h1, h2⟩, fun ℓ hℓ => hℓ.elim (ha1 ℓ) (ha2 ℓ)⟩

/-- Every zero-term evaluates identically to `false`. -/
theorem Term.eval_eq_false_of_isZeroTerm {n : Nat} {t : Term n} (hz : t.isZeroTerm)
    (α : Fin n → Bool) : t.eval α = false := by
  rcases hz with h0 | ⟨v, hp, hn⟩
  · simp [Term.eval, h0]
  · cases h : t.eval α with
    | false => rfl
    | true =>
        obtain ⟨_, hall⟩ := Term.eval_eq_true_iff.mp h
        have h1 := hall (Lit.mkPos v) hp
        have h2 := hall (Lit.mkNeg v) hn
        simp [Lit.eval_mkPos, Lit.eval_mkNeg] at h1 h2
        rw [h1] at h2
        exact Bool.noConfusion h2

/-- A term evaluates to `false` on every assignment iff it is a zero-term. -/
theorem Term.isZeroTerm_iff_forall_eval_false {n : Nat} (t : Term n) :
    t.isZeroTerm ↔ ∀ α : Fin n → Bool, t.eval α = false := by
  constructor
  · intro hz α
    exact Term.eval_eq_false_of_isZeroTerm hz α
  · intro hall
    by_contra hnz
    have hnot0 : t.hasZero = false := by
      cases hz : t.hasZero
      · rfl
      · exact False.elim (hnz (Or.inl hz))
    let α : Fin n → Bool := fun v => decide (Lit.mkPos v ∈ t.lits)
    have htrue : t.eval α = true := by
      rw [Term.eval_eq_true_iff]
      refine ⟨hnot0, fun ℓ hℓ => ?_⟩
      rcases ℓ with ⟨v, pos⟩
      cases pos
      · simp only [Lit.eval, α]
        by_cases hp : Lit.mkPos v ∈ t.lits
        · exact False.elim (hnz (Or.inr ⟨v, hp, hℓ⟩))
        · simp [hp]
      · simp only [Lit.eval, α]
        exact decide_eq_true hℓ
    rw [hall α] at htrue
    exact Bool.noConfusion htrue

/-- Substitution of Boolean constant `0` for all variables in `Z : Finset (Fin n)` inside a term:
any positive literal `x_v` (`v ∈ Z`) turns the term into a zero-term (`hasZero := true`),
while any negated literal `¬x_v` (`v ∈ Z`) becomes constant `1` and is dropped. -/
def Term.zeroVars {n : Nat} (Z : Finset (Fin n)) (t : Term n) : Term n :=
  { hasZero := t.hasZero || decide (∃ v ∈ Z, Lit.mkPos v ∈ t.lits)
    lits := t.lits.filter fun ℓ => decide (ℓ.var ∉ Z) }

/-- Zeroing variables `Z` inside an assignment `α`. -/
def zeroAssign {n : Nat} (Z : Finset (Fin n)) (α : Fin n → Bool) : Fin n → Bool :=
  fun v => if v ∈ Z then false else α v

/-- Zeroing variables never introduces new literals: `(t.zeroVars Z).lits ⊆ t.lits`. -/
theorem Term.zeroVars_lits_subset {n : Nat} (Z : Finset (Fin n)) (t : Term n) :
    (t.zeroVars Z).lits ⊆ t.lits :=
  Finset.filter_subset _ _

/-- Zeroing variables preserves the literal-count upper bound. -/
theorem Term.zeroVars_lits_card_le {n : Nat} (Z : Finset (Fin n)) (t : Term n) :
    (t.zeroVars Z).lits.card ≤ t.lits.card :=
  Finset.card_le_card (Term.zeroVars_lits_subset Z t)

/-- `Term.zeroVars` commutes with `Term.mul`. -/
theorem Term.zeroVars_mul {n : Nat} (Z : Finset (Fin n)) (t₁ t₂ : Term n) :
    (t₁.mul t₂).zeroVars Z = (t₁.zeroVars Z).mul (t₂.zeroVars Z) := by
  ext1
  · simp only [Term.zeroVars, Term.mul, Finset.mem_union]
    cases hz1 : t₁.hasZero <;> cases hz2 : t₂.hasZero <;> simp only [Bool.true_or, Bool.false_or,
      Bool.or_true, Bool.or_false]
    · by_cases h1 : ∃ v ∈ Z, Lit.mkPos v ∈ t₁.lits
      · have hu : ∃ v ∈ Z, Lit.mkPos v ∈ t₁.lits ∨ Lit.mkPos v ∈ t₂.lits := by
          rcases h1 with ⟨v, hv, h⟩; exact ⟨v, hv, Or.inl h⟩
        simp [h1, hu]
      · by_cases h2 : ∃ v ∈ Z, Lit.mkPos v ∈ t₂.lits
        · have hu : ∃ v ∈ Z, Lit.mkPos v ∈ t₁.lits ∨ Lit.mkPos v ∈ t₂.lits := by
            rcases h2 with ⟨v, hv, h⟩; exact ⟨v, hv, Or.inr h⟩
          simp [h1, h2, hu]
        · have hu : ¬ ∃ v ∈ Z, Lit.mkPos v ∈ t₁.lits ∨ Lit.mkPos v ∈ t₂.lits := by
            rintro ⟨v, hv, h | h⟩
            · exact h1 ⟨v, hv, h⟩
            · exact h2 ⟨v, hv, h⟩
          simp [h1, h2, hu]
  · simp only [Term.zeroVars, Term.mul, Finset.filter_union]

/-- Evaluating `t.zeroVars Z` at `α` agrees with evaluating `t` at `zeroAssign Z α`. -/
theorem Term.eval_zeroVars {n : Nat} (Z : Finset (Fin n)) (t : Term n) (α : Fin n → Bool) :
    (t.zeroVars Z).eval α = t.eval (zeroAssign Z α) := by
  cases h : t.eval (zeroAssign Z α)
  · cases h' : (t.zeroVars Z).eval α
    · rfl
    · obtain ⟨hz', hall'⟩ := Term.eval_eq_true_iff.mp h'
      simp only [Term.zeroVars, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists,
        not_and] at hz'
      have ht : t.eval (zeroAssign Z α) = true := by
        rw [Term.eval_eq_true_iff]
        refine ⟨hz'.1, fun ℓ hℓ => ?_⟩
        by_cases hv : ℓ.var ∈ Z
        · rcases ℓ with ⟨v, pos⟩
          cases pos
          · simp [Lit.eval, zeroAssign, hv]
          · exact False.elim (hz'.2 v hv hℓ)
        · have hmem : ℓ ∈ (t.zeroVars Z).lits :=
            Finset.mem_filter.mpr ⟨hℓ, decide_eq_true hv⟩
          have hev := hall' ℓ hmem
          rcases ℓ with ⟨v, pos⟩
          cases pos <;> simp [Lit.eval, zeroAssign, hv] at hev ⊢ <;> exact hev
      rw [ht] at h
      exact Bool.noConfusion h
  · obtain ⟨hz, hall⟩ := Term.eval_eq_true_iff.mp h
    rw [Term.eval_eq_true_iff]
    refine ⟨?_, fun ℓ hℓ => ?_⟩
    · simp only [Term.zeroVars, hz, Bool.false_or, decide_eq_false_iff_not]
      rintro ⟨v, hv, hp⟩
      have hev := hall (Lit.mkPos v) hp
      simp [Lit.eval_mkPos, zeroAssign, hv] at hev
    · obtain ⟨hℓt, hnotZ⟩ := Finset.mem_filter.mp hℓ
      have hv : ℓ.var ∉ Z := of_decide_eq_true hnotZ
      have hev := hall ℓ hℓt
      rcases ℓ with ⟨v, pos⟩
      cases pos <;> simp [Lit.eval, zeroAssign, hv] at hev ⊢ <;> exact hev

/-! ## Section 2: Normalized Boolean Circuits, Term Sets & Conjunction-Depth -/

/-- A gate in a normalized Boolean circuit on `n` variables (negations strictly at input leaves). -/
inductive NormGate (n : Nat) where
  | const (b : Bool)
  | lit (var : Fin n) (pos : Bool)
  | and (lhs rhs : Nat)
  | or (lhs rhs : Nat)
  deriving DecidableEq, Repr

/-- Predicate identifying an AND-gate. -/
def NormGate.isAnd {n : Nat} : NormGate n → Bool
  | .and _ _ => true
  | _ => false

/-- Predicate identifying an OR-gate. -/
def NormGate.isOr {n : Nat} : NormGate n → Bool
  | .or _ _ => true
  | _ => false

/-- Predicate identifying a non-input gate (`and` or `or`). -/
def NormGate.isNonInput {n : Nat} : NormGate n → Bool
  | .and _ _ => true
  | .or _ _ => true
  | _ => false

/-- Predicate identifying a monotone gate (no negated input literal). -/
def NormGate.isMonotone {n : Nat} : NormGate n → Bool
  | .lit _ false => false
  | _ => true

/-- A multi-output normalized Boolean circuit on `n` variables with `l` output gates,
stored as a topologically ordered list of gates. -/
structure NormCircuit (n l : Nat) where
  gates : List (NormGate n)
  outGate : Fin l → Nat

/-- Topological well-formedness of a normalized Boolean circuit: every binary gate
references strictly earlier gate indices and every output gate index is in bounds. -/
def NormCircuit.WellFormed {n l : Nat} (C : NormCircuit n l) : Prop :=
  (∀ o : Fin l, C.outGate o < C.gates.length) ∧
  (∀ (v : Nat) (hv : v < C.gates.length),
    match C.gates[v] with
    | .and a b => a < v ∧ b < v
    | .or a b => a < v ∧ b < v
    | _ => True)

/-- A normalized Boolean circuit is monotone iff it contains no negated variable input gates. -/
def NormCircuit.IsMonotone {n l : Nat} (C : NormCircuit n l) : Prop :=
  ∀ g ∈ C.gates, g.isMonotone = true

/-- Number of AND-gates in `C`. -/
def NormCircuit.andGateCount {n l : Nat} (C : NormCircuit n l) : Nat :=
  (C.gates.filter NormGate.isAnd).length

/-- Number of OR-gates in `C`. -/
def NormCircuit.orGateCount {n l : Nat} (C : NormCircuit n l) : Nat :=
  (C.gates.filter NormGate.isOr).length

/-- Total number of non-input gates (AND-gates plus OR-gates) in `C`. -/
def NormCircuit.nonInputSize {n l : Nat} (C : NormCircuit n l) : Nat :=
  (C.gates.filter NormGate.isNonInput).length

/-- Non-input size equals the sum of AND-gate and OR-gate counts. -/
theorem NormCircuit.nonInputSize_eq_add {n l : Nat} (C : NormCircuit n l) :
    C.nonInputSize = C.andGateCount + C.orGateCount := by
  unfold NormCircuit.nonInputSize NormCircuit.andGateCount NormCircuit.orGateCount
  generalize C.gates = gs
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      cases g <;>
        simp only [List.filter_cons, List.length_cons, NormGate.isNonInput, NormGate.isAnd,
          NormGate.isOr, ↓reduceIte, Bool.false_eq_true, ih] <;> omega

/-- Structurally recursive fuel-bounded evaluator for normalized circuit gate lists
(enabling direct kernel `decide` reduction without well-founded recursion blockers). -/
def evalGateFuel {n : Nat} : Nat → List (NormGate n) → (Fin n → Bool) → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, gates, α, v =>
      match gates[v]? with
      | none => false
      | some (.const b) => b
      | some (.lit x pos) => if pos then α x else !(α x)
      | some (.and a b) =>
          if a < v ∧ b < v then
            evalGateFuel fuel gates α a && evalGateFuel fuel gates α b
          else false
      | some (.or a b) =>
          if a < v ∧ b < v then
            evalGateFuel fuel gates α a || evalGateFuel fuel gates α b
          else false

/-- Any fuel strictly greater than `v` yields the exact same evaluation as fuel `v + 1`. -/
theorem evalGateFuel_eq_of_gt {n : Nat} (gates : List (NormGate n)) (α : Fin n → Bool) :
    ∀ (fuel v : Nat), v < fuel → evalGateFuel fuel gates α v = evalGateFuel (v + 1) gates α v := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      intro v hv
      cases fuel with
      | zero => omega
      | succ f =>
          by_cases hvf : v = f
          · subst hvf; rfl
          · have hlt : v < f := by omega
            simp only [evalGateFuel]
            cases gates[v]? with
            | none => rfl
            | some g =>
                cases g with
                | const b => rfl
                | lit x pos => rfl
                | and a b =>
                    by_cases hab : a < v ∧ b < v
                    · simp only [hab, and_self, ↓reduceIte]
                      rw [ih f (Nat.lt_succ_self f) a (Nat.lt_trans hab.1 hlt),
                        ih f (Nat.lt_succ_self f) b (Nat.lt_trans hab.2 hlt),
                        ih v (Nat.lt_trans hlt (Nat.lt_succ_self f)) a hab.1,
                        ih v (Nat.lt_trans hlt (Nat.lt_succ_self f)) b hab.2]
                    · simp [hab]
                | or a b =>
                    by_cases hab : a < v ∧ b < v
                    · simp only [hab, and_self, ↓reduceIte]
                      rw [ih f (Nat.lt_succ_self f) a (Nat.lt_trans hab.1 hlt),
                        ih f (Nat.lt_succ_self f) b (Nat.lt_trans hab.2 hlt),
                        ih v (Nat.lt_trans hlt (Nat.lt_succ_self f)) a hab.1,
                        ih v (Nat.lt_trans hlt (Nat.lt_succ_self f)) b hab.2]
                    · simp [hab]

/-- Evaluate gate `v` of a gate list under Boolean assignment `α`. -/
def evalGateAux {n : Nat} (gates : List (NormGate n)) (α : Fin n → Bool) (v : Nat) : Bool :=
  evalGateFuel (v + 1) gates α v

/-- Unfolding equation for `evalGateAux`. -/
theorem evalGateAux_eq {n : Nat} (gates : List (NormGate n)) (α : Fin n → Bool) (v : Nat) :
    evalGateAux gates α v =
      match gates[v]? with
      | none => false
      | some (.const b) => b
      | some (.lit x pos) => if pos then α x else !(α x)
      | some (.and a b) =>
          if a < v ∧ b < v then
            evalGateAux gates α a && evalGateAux gates α b
          else false
      | some (.or a b) =>
          if a < v ∧ b < v then
            evalGateAux gates α a || evalGateAux gates α b
          else false := by
  conv_lhs => unfold evalGateAux; simp only [evalGateFuel]
  cases gates[v]? with
  | none => rfl
  | some g =>
      cases g with
      | const b => rfl
      | lit x pos => rfl
      | and a b =>
          by_cases hab : a < v ∧ b < v
          · simp only [hab, and_self, ↓reduceIte]
            rw [evalGateFuel_eq_of_gt gates α v a hab.1, evalGateFuel_eq_of_gt gates α v b hab.2]
            rfl
          · simp [hab]
      | or a b =>
          by_cases hab : a < v ∧ b < v
          · simp only [hab, and_self, ↓reduceIte]
            rw [evalGateFuel_eq_of_gt gates α v a hab.1, evalGateFuel_eq_of_gt gates α v b hab.2]
            rfl
          · simp [hab]

/-- Evaluate gate `v` of normalized circuit `C` on assignment `α`. -/
def NormCircuit.evalGate {n l : Nat} (C : NormCircuit n l) (α : Fin n → Bool) (v : Nat) : Bool :=
  evalGateAux C.gates α v

/-- Evaluate output `o` of normalized circuit `C` on assignment `α`. -/
def NormCircuit.evalOut {n l : Nat} (C : NormCircuit n l) (o : Fin l) (α : Fin n → Bool) : Bool :=
  C.evalGate α (C.outGate o)

/-- Simplification of `evalGate` at a constant gate. -/
theorem NormCircuit.evalGate_const {n l : Nat} {C : NormCircuit n l} {α : Fin n → Bool}
    {v : Nat} {b : Bool} (hg : C.gates[v]? = some (.const b)) :
    C.evalGate α v = b := by
  unfold NormCircuit.evalGate
  rw [evalGateAux_eq, hg]

/-- Simplification of `evalGate` at a literal gate. -/
theorem NormCircuit.evalGate_lit {n l : Nat} {C : NormCircuit n l} {α : Fin n → Bool}
    {v : Nat} {x : Fin n} {pos : Bool} (hg : C.gates[v]? = some (.lit x pos)) :
    C.evalGate α v = (Lit.mk x pos).eval α := by
  unfold NormCircuit.evalGate
  rw [evalGateAux_eq, hg]
  rfl

/-- Simplification of `evalGate` at a well-formed AND-gate. -/
theorem NormCircuit.evalGate_and {n l : Nat} {C : NormCircuit n l} (hwf : C.WellFormed)
    {α : Fin n → Bool} {v a b : Nat} (hg : C.gates[v]? = some (.and a b)) :
    C.evalGate α v = (C.evalGate α a && C.evalGate α b) := by
  have hv : v < C.gates.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hg
    cases hg
  have hlt := hwf.2 v hv
  rw [List.getElem?_eq_getElem hv] at hg
  injection hg with heq
  rw [heq] at hlt
  unfold NormCircuit.evalGate
  rw [evalGateAux_eq, List.getElem?_eq_getElem hv, heq]
  simp [hlt]

/-- Simplification of `evalGate` at a well-formed OR-gate. -/
theorem NormCircuit.evalGate_or {n l : Nat} {C : NormCircuit n l} (hwf : C.WellFormed)
    {α : Fin n → Bool} {v a b : Nat} (hg : C.gates[v]? = some (.or a b)) :
    C.evalGate α v = (C.evalGate α a || C.evalGate α b) := by
  have hv : v < C.gates.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hg
    cases hg
  have hlt := hwf.2 v hv
  rw [List.getElem?_eq_getElem hv] at hg
  injection hg with heq
  rw [heq] at hlt
  unfold NormCircuit.evalGate
  rw [evalGateAux_eq, List.getElem?_eq_getElem hv, heq]
  simp [hlt]

/-- Syntactic term set `T(v)` associated with gate `v` in a normalized circuit gate list. -/
def termSetAux {n : Nat} (gates : List (NormGate n)) (v : Nat) : Finset (Term n) :=
  match gates[v]? with
  | none => ∅
  | some (.const false) => {Term.zero n}
  | some (.const true) => {Term.one n}
  | some (.lit x pos) => {Term.ofLit ⟨x, pos⟩}
  | some (.and a b) =>
      if _ : a < v ∧ b < v then
        (termSetAux gates a).biUnion fun t₁ =>
          (termSetAux gates b).image fun t₂ => t₁.mul t₂
      else ∅
  | some (.or a b) =>
      if _ : a < v ∧ b < v then
        termSetAux gates a ∪ termSetAux gates b
      else ∅
termination_by v

/-- Syntactic term set `T_C(v)` at gate `v` of normalized circuit `C`. -/
def NormCircuit.termSet {n l : Nat} (C : NormCircuit n l) (v : Nat) : Finset (Term n) :=
  termSetAux C.gates v

/-- Simplification of `termSet` at `.const false`. -/
theorem NormCircuit.termSet_const_false {n l : Nat} {C : NormCircuit n l} {v : Nat}
    (hg : C.gates[v]? = some (.const false)) :
    C.termSet v = {Term.zero n} := by
  unfold NormCircuit.termSet; rw [termSetAux, hg]

/-- Simplification of `termSet` at `.const true`. -/
theorem NormCircuit.termSet_const_true {n l : Nat} {C : NormCircuit n l} {v : Nat}
    (hg : C.gates[v]? = some (.const true)) :
    C.termSet v = {Term.one n} := by
  unfold NormCircuit.termSet; rw [termSetAux, hg]

/-- Simplification of `termSet` at `.lit x pos`. -/
theorem NormCircuit.termSet_lit {n l : Nat} {C : NormCircuit n l} {v : Nat}
    {x : Fin n} {pos : Bool} (hg : C.gates[v]? = some (.lit x pos)) :
    C.termSet v = {Term.ofLit ⟨x, pos⟩} := by
  unfold NormCircuit.termSet; rw [termSetAux, hg]

/-- Simplification of `termSet` at a well-formed AND-gate. -/
theorem NormCircuit.termSet_and {n l : Nat} {C : NormCircuit n l} (hwf : C.WellFormed)
    {v a b : Nat} (hg : C.gates[v]? = some (.and a b)) :
    C.termSet v = (C.termSet a).biUnion fun t₁ => (C.termSet b).image fun t₂ => t₁.mul t₂ := by
  have hv : v < C.gates.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hg
    cases hg
  have hlt := hwf.2 v hv
  rw [List.getElem?_eq_getElem hv] at hg
  injection hg with heq
  rw [heq] at hlt
  unfold NormCircuit.termSet
  rw [termSetAux, List.getElem?_eq_getElem hv, heq]
  simp [hlt]

/-- Simplification of `termSet` at a well-formed OR-gate. -/
theorem NormCircuit.termSet_or {n l : Nat} {C : NormCircuit n l} (hwf : C.WellFormed)
    {v a b : Nat} (hg : C.gates[v]? = some (.or a b)) :
    C.termSet v = C.termSet a ∪ C.termSet b := by
  have hv : v < C.gates.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hg
    cases hg
  have hlt := hwf.2 v hv
  rw [List.getElem?_eq_getElem hv] at hg
  injection hg with heq
  rw [heq] at hlt
  unfold NormCircuit.termSet
  rw [termSetAux, List.getElem?_eq_getElem hv, heq]
  simp [hlt]

/-- Every valid gate in a well-formed normalized circuit has a non-empty syntactic term set. -/
theorem NormCircuit.termSet_nonempty {n l : Nat} {C : NormCircuit n l} (hwf : C.WellFormed) :
    ∀ {v : Nat}, v < C.gates.length → (C.termSet v).Nonempty := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
      intro hv
      have hget : C.gates[v]? = some C.gates[v] := List.getElem?_eq_getElem hv
      have hlt := hwf.2 v hv
      cases hg : C.gates[v] with
      | const b =>
          rw [hg] at hget
          cases b
          · rw [C.termSet_const_false hget]; exact ⟨Term.zero n, Finset.mem_singleton_self _⟩
          · rw [C.termSet_const_true hget]; exact ⟨Term.one n, Finset.mem_singleton_self _⟩
      | lit x pos =>
          rw [hg] at hget
          rw [C.termSet_lit hget]
          exact ⟨Term.ofLit ⟨x, pos⟩, Finset.mem_singleton_self _⟩
      | and a b =>
          rw [hg] at hget hlt
          rw [C.termSet_and hwf hget]
          obtain ⟨t₁, ht₁⟩ := ih a hlt.1 (Nat.lt_trans hlt.1 hv)
          obtain ⟨t₂, ht₂⟩ := ih b hlt.2 (Nat.lt_trans hlt.2 hv)
          exact ⟨t₁.mul t₂, Finset.mem_biUnion.mpr ⟨t₁, ht₁, Finset.mem_image.mpr ⟨t₂, ht₂, rfl⟩⟩⟩
      | or a b =>
          rw [hg] at hget hlt
          rw [C.termSet_or hwf hget]
          obtain ⟨t₁, ht₁⟩ := ih a hlt.1 (Nat.lt_trans hlt.1 hv)
          exact ⟨t₁, Finset.mem_union_left _ ht₁⟩

/-- Fundamental DNF-expansion theorem (Lingas Section 2): the Boolean function computed at any
gate `v` is the disjunction of the monoms represented by terms in `C.termSet v`. -/
theorem NormCircuit.evalGate_eq_exists_termSet {n l : Nat} {C : NormCircuit n l}
    (hwf : C.WellFormed) (α : Fin n → Bool) :
    ∀ {v : Nat}, v < C.gates.length →
      (C.evalGate α v = true ↔ ∃ t ∈ C.termSet v, t.eval α = true) := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
      intro hv
      have hget : C.gates[v]? = some C.gates[v] := List.getElem?_eq_getElem hv
      have hlt := hwf.2 v hv
      cases hg : C.gates[v] with
      | const b =>
          rw [hg] at hget
          rw [C.evalGate_const hget]
          cases b
          · rw [C.termSet_const_false hget]; simp
          · rw [C.termSet_const_true hget]; simp
      | lit x pos =>
          rw [hg] at hget
          rw [C.evalGate_lit hget, C.termSet_lit hget]
          simp
      | and a b =>
          rw [hg] at hget hlt
          rw [C.evalGate_and hwf hget, C.termSet_and hwf hget, Bool.and_eq_true,
            ih a hlt.1 (Nat.lt_trans hlt.1 hv), ih b hlt.2 (Nat.lt_trans hlt.2 hv)]
          constructor
          · rintro ⟨⟨t₁, ht₁, he₁⟩, ⟨t₂, ht₂, he₂⟩⟩
            exact ⟨t₁.mul t₂, Finset.mem_biUnion.mpr ⟨t₁, ht₁, Finset.mem_image.mpr ⟨t₂, ht₂, rfl⟩⟩,
              by simp [he₁, he₂]⟩
          · rintro ⟨t, ht, het⟩
            obtain ⟨t₁, ht₁, ht'⟩ := Finset.mem_biUnion.mp ht
            obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp ht'
            simp only [Term.eval_mul, Bool.and_eq_true] at het
            exact ⟨⟨t₁, ht₁, het.1⟩, ⟨t₂, ht₂, het.2⟩⟩
      | or a b =>
          rw [hg] at hget hlt
          rw [C.evalGate_or hwf hget, C.termSet_or hwf hget, Bool.or_eq_true,
            ih a hlt.1 (Nat.lt_trans hlt.1 hv), ih b hlt.2 (Nat.lt_trans hlt.2 hv)]
          constructor
          · rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
            · exact ⟨t, Finset.mem_union_left _ ht, he⟩
            · exact ⟨t, Finset.mem_union_right _ ht, he⟩
          · rintro ⟨t, ht, he⟩
            rcases Finset.mem_union.mp ht with ht | ht
            · exact Or.inl ⟨t, ht, he⟩
            · exact Or.inr ⟨t, ht, he⟩

/-- Maximum number of AND-gates along any directed path ending at gate `v`. -/
def gateConjDepthAux {n : Nat} (gates : List (NormGate n)) (v : Nat) : Nat :=
  match gates[v]? with
  | some (.and a b) =>
      if _ : a < v ∧ b < v then
        max (gateConjDepthAux gates a) (gateConjDepthAux gates b) + 1
      else 0
  | some (.or a b) =>
      if _ : a < v ∧ b < v then
        max (gateConjDepthAux gates a) (gateConjDepthAux gates b)
      else 0
  | _ => 0
termination_by v

/-- Conjunction-depth of gate `v` in circuit `C`. -/
def NormCircuit.gateConjDepth {n l : Nat} (C : NormCircuit n l) (v : Nat) : Nat :=
  gateConjDepthAux C.gates v

/-- Conjunction-depth of circuit `C`: maximum conjunction-depth over all gates (in particular
all directed paths to output gates). -/
def NormCircuit.conjDepth {n l : Nat} (C : NormCircuit n l) : Nat :=
  (Finset.range C.gates.length).sup C.gateConjDepth

/-- Output conjunction-depth of `C`: maximum conjunction-depth over all output gates. -/
def NormCircuit.outConjDepth {n l : Nat} (C : NormCircuit n l) : Nat :=
  Finset.univ.sup fun o : Fin l => C.gateConjDepth (C.outGate o)

/-- Output conjunction-depth is at most full circuit conjunction-depth. -/
theorem NormCircuit.outConjDepth_le_conjDepth {n l : Nat} {C : NormCircuit n l}
    (hwf : C.WellFormed) : C.outConjDepth ≤ C.conjDepth := by
  apply Finset.sup_le
  intro o _
  exact Finset.le_sup (f := C.gateConjDepth) (Finset.mem_range.mpr (hwf.1 o))

/-- Simplification of `gateConjDepth` at a constant gate. -/
theorem NormCircuit.gateConjDepth_const {n l : Nat} {C : NormCircuit n l} {v : Nat} {b : Bool}
    (hg : C.gates[v]? = some (.const b)) : C.gateConjDepth v = 0 := by
  unfold NormCircuit.gateConjDepth; rw [gateConjDepthAux, hg]

/-- Simplification of `gateConjDepth` at a literal gate. -/
theorem NormCircuit.gateConjDepth_lit {n l : Nat} {C : NormCircuit n l} {v : Nat}
    {x : Fin n} {pos : Bool} (hg : C.gates[v]? = some (.lit x pos)) : C.gateConjDepth v = 0 := by
  unfold NormCircuit.gateConjDepth; rw [gateConjDepthAux, hg]

/-- Simplification of `gateConjDepth` at a well-formed AND-gate. -/
theorem NormCircuit.gateConjDepth_and {n l : Nat} {C : NormCircuit n l} (hwf : C.WellFormed)
    {v a b : Nat} (hg : C.gates[v]? = some (.and a b)) :
    C.gateConjDepth v = max (C.gateConjDepth a) (C.gateConjDepth b) + 1 := by
  have hv : v < C.gates.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hg
    cases hg
  have hlt := hwf.2 v hv
  rw [List.getElem?_eq_getElem hv] at hg
  injection hg with heq
  rw [heq] at hlt
  unfold NormCircuit.gateConjDepth
  rw [gateConjDepthAux, List.getElem?_eq_getElem hv, heq]
  simp [hlt]

/-- Simplification of `gateConjDepth` at a well-formed OR-gate. -/
theorem NormCircuit.gateConjDepth_or {n l : Nat} {C : NormCircuit n l} (hwf : C.WellFormed)
    {v a b : Nat} (hg : C.gates[v]? = some (.or a b)) :
    C.gateConjDepth v = max (C.gateConjDepth a) (C.gateConjDepth b) := by
  have hv : v < C.gates.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hg
    cases hg
  have hlt := hwf.2 v hv
  rw [List.getElem?_eq_getElem hv] at hg
  injection hg with heq
  rw [heq] at hlt
  unfold NormCircuit.gateConjDepth
  rw [gateConjDepthAux, List.getElem?_eq_getElem hv, heq]
  simp [hlt]

/-- **Lemma 4 (Lingas '18, Section 3):** Every term `t ∈ T_C(v)` at gate `v` includes at most
`2 ^ (C.gateConjDepth v)` distinct literals. -/
theorem lingas18_lemma4_gate {n l : Nat} {C : NormCircuit n l} (hwf : C.WellFormed) :
    ∀ {v : Nat}, v < C.gates.length →
      ∀ t ∈ C.termSet v, t.lits.card ≤ 2 ^ C.gateConjDepth v := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
      intro hv t ht
      have hget : C.gates[v]? = some C.gates[v] := List.getElem?_eq_getElem hv
      have hlt := hwf.2 v hv
      cases hg : C.gates[v] with
      | const b =>
          rw [hg] at hget
          rw [C.gateConjDepth_const hget]
          cases b
          · rw [C.termSet_const_false hget, Finset.mem_singleton] at ht
            subst ht; simp [Term.zero]
          · rw [C.termSet_const_true hget, Finset.mem_singleton] at ht
            subst ht; simp [Term.one]
      | lit x pos =>
          rw [hg] at hget
          rw [C.gateConjDepth_lit hget]
          rw [C.termSet_lit hget, Finset.mem_singleton] at ht
          subst ht; simp [Term.ofLit]
      | and a b =>
          rw [hg] at hget hlt
          rw [C.termSet_and hwf hget] at ht
          rw [C.gateConjDepth_and hwf hget]
          obtain ⟨t₁, ht₁, ht'⟩ := Finset.mem_biUnion.mp ht
          obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp ht'
          have h1 := ih a hlt.1 (Nat.lt_trans hlt.1 hv) t₁ ht₁
          have h2 := ih b hlt.2 (Nat.lt_trans hlt.2 hv) t₂ ht₂
          have hpow1 : 2 ^ C.gateConjDepth a ≤ 2 ^ max (C.gateConjDepth a) (C.gateConjDepth b) :=
            Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
          have hpow2 : 2 ^ C.gateConjDepth b ≤ 2 ^ max (C.gateConjDepth a) (C.gateConjDepth b) :=
            Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
          calc (t₁.mul t₂).lits.card
              ≤ t₁.lits.card + t₂.lits.card := Finset.card_union_le _ _
            _ ≤ 2 ^ max (C.gateConjDepth a) (C.gateConjDepth b) +
                2 ^ max (C.gateConjDepth a) (C.gateConjDepth b) :=
                  Nat.add_le_add (le_trans h1 hpow1) (le_trans h2 hpow2)
            _ = 2 ^ (max (C.gateConjDepth a) (C.gateConjDepth b) + 1) := by
                rw [Nat.pow_succ, Nat.mul_two]
      | or a b =>
          rw [hg] at hget hlt
          rw [C.termSet_or hwf hget] at ht
          rw [C.gateConjDepth_or hwf hget]
          rcases Finset.mem_union.mp ht with ht | ht
          · exact le_trans (ih a hlt.1 (Nat.lt_trans hlt.1 hv) t ht)
              (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
          · exact le_trans (ih b hlt.2 (Nat.lt_trans hlt.2 hv) t ht)
              (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))

/-- **Lemma 4 (Output Form, Lingas '18):** In a normalized circuit of conjunction-depth at most `d`,
every output term includes at most `2 ^ d` distinct literals. -/
theorem lingas18_lemma4_conjDepth_lits_le {n l d : Nat} {C : NormCircuit n l}
    (hwf : C.WellFormed) (hd : C.outConjDepth ≤ d) (o : Fin l) {t : Term n}
    (ht : t ∈ C.termSet (C.outGate o)) : t.lits.card ≤ 2 ^ d := by
  have ho : C.gateConjDepth (C.outGate o) ≤ d :=
    le_trans (Finset.le_sup (f := fun o' : Fin l => C.gateConjDepth (C.outGate o')) (Finset.mem_univ o)) hd
  exact le_trans (lingas18_lemma4_gate hwf (hwf.1 o) t ht) (Nat.pow_le_pow_right (by decide) ho)

/-! ## Section 3: Circuit Transformations (`zeroVars` and `replaceWithOne`) -/

/-- Transform a single normalized gate by setting variables in `Z` to Boolean constant `0`. -/
def NormGate.zeroVars {n : Nat} (Z : Finset (Fin n)) : NormGate n → NormGate n
  | .const b => .const b
  | .lit x true => if x ∈ Z then .const false else .lit x true
  | .lit x false => if x ∈ Z then .const true else .lit x false
  | .and a b => .and a b
  | .or a b => .or a b

/-- Set a subset `Z` of input variables to Boolean constant `0` in a normalized circuit `C`. -/
def NormCircuit.zeroVars {n l : Nat} (C : NormCircuit n l) (Z : Finset (Fin n)) :
    NormCircuit n l :=
  { gates := C.gates.map (NormGate.zeroVars Z)
    outGate := C.outGate }

/-- `NormCircuit.zeroVars` preserves gate count. -/
@[simp] theorem NormCircuit.zeroVars_gates_length {n l : Nat} (C : NormCircuit n l)
    (Z : Finset (Fin n)) : (C.zeroVars Z).gates.length = C.gates.length := by
  simp [NormCircuit.zeroVars]

/-- `NormCircuit.zeroVars` preserves `WellFormed`. -/
theorem NormCircuit.zeroVars_wellFormed {n l : Nat} {C : NormCircuit n l} (hwf : C.WellFormed)
    (Z : Finset (Fin n)) : (C.zeroVars Z).WellFormed := by
  refine ⟨fun o => by simpa [NormCircuit.zeroVars] using hwf.1 o, fun v hv => ?_⟩
  have hv' : v < C.gates.length := by simpa [NormCircuit.zeroVars] using hv
  have hlt := hwf.2 v hv'
  simp only [NormCircuit.zeroVars, List.getElem_map]
  cases hg : C.gates[v] with
  | const b => trivial
  | lit x pos =>
      cases pos <;> by_cases hx : x ∈ Z <;> simp [NormGate.zeroVars, hx]
  | and a b => rw [hg] at hlt; exact hlt
  | or a b => rw [hg] at hlt; exact hlt

/-- `NormCircuit.zeroVars` preserves the exact number of AND-gates. -/
theorem NormCircuit.zeroVars_andGateCount {n l : Nat} (C : NormCircuit n l)
    (Z : Finset (Fin n)) : (C.zeroVars Z).andGateCount = C.andGateCount := by
  unfold NormCircuit.andGateCount NormCircuit.zeroVars
  dsimp only
  generalize C.gates = gs
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      cases g with
      | const b =>
          simp only [List.map_cons, NormGate.zeroVars, List.filter_cons, NormGate.isAnd,
            Bool.false_eq_true, ↓reduceIte, ih]
      | lit x pos =>
          cases pos <;> by_cases hx : x ∈ Z <;>
            simp only [List.map_cons, NormGate.zeroVars, hx, ↓reduceIte, List.filter_cons,
              NormGate.isAnd, Bool.false_eq_true, ih]
      | and a b =>
          simp only [List.map_cons, NormGate.zeroVars, List.filter_cons, NormGate.isAnd,
            ↓reduceIte, List.length_cons, ih]
      | or a b =>
          simp only [List.map_cons, NormGate.zeroVars, List.filter_cons, NormGate.isAnd,
            Bool.false_eq_true, ↓reduceIte, ih]

/-- Evaluating gate `v` in `C.zeroVars Z` at `α` equals evaluating gate `v` in `C` at
`zeroAssign Z α`. -/
theorem NormCircuit.evalGate_zeroVars {n l : Nat} {C : NormCircuit n l} (hwf : C.WellFormed)
    (Z : Finset (Fin n)) (α : Fin n → Bool) :
    ∀ {v : Nat}, v < C.gates.length →
      (C.zeroVars Z).evalGate α v = C.evalGate (zeroAssign Z α) v := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
      intro hv
      have hwfZ := C.zeroVars_wellFormed hwf Z
      have hget : C.gates[v]? = some C.gates[v] := List.getElem?_eq_getElem hv
      have hgetZ : (C.zeroVars Z).gates[v]? = some (C.gates[v].zeroVars Z) := by
        simp [NormCircuit.zeroVars, List.getElem?_map, hget]
      have hlt := hwf.2 v hv
      cases hg : C.gates[v] with
      | const b =>
          rw [hg] at hget hgetZ
          rw [(C.zeroVars Z).evalGate_const hgetZ, C.evalGate_const hget]
      | lit x pos =>
          rw [hg] at hget hgetZ
          rw [C.evalGate_lit hget]
          cases pos <;> by_cases hx : x ∈ Z <;> simp [NormGate.zeroVars, hx] at hgetZ
          · rw [(C.zeroVars Z).evalGate_const hgetZ]; simp [Lit.eval, zeroAssign, hx]
          · rw [(C.zeroVars Z).evalGate_lit hgetZ]; simp [Lit.eval, zeroAssign, hx]
          · rw [(C.zeroVars Z).evalGate_const hgetZ]; simp [Lit.eval, zeroAssign, hx]
          · rw [(C.zeroVars Z).evalGate_lit hgetZ]; simp [Lit.eval, zeroAssign, hx]
      | and a b =>
          rw [hg] at hget hgetZ hlt
          rw [(C.zeroVars Z).evalGate_and hwfZ hgetZ, C.evalGate_and hwf hget,
            ih a hlt.1 (Nat.lt_trans hlt.1 hv), ih b hlt.2 (Nat.lt_trans hlt.2 hv)]
      | or a b =>
          rw [hg] at hget hgetZ hlt
          rw [(C.zeroVars Z).evalGate_or hwfZ hgetZ, C.evalGate_or hwf hget,
            ih a hlt.1 (Nat.lt_trans hlt.1 hv), ih b hlt.2 (Nat.lt_trans hlt.2 hv)]

/-- `termSet` commutes exactly with `zeroVars`: `T_{C.zeroVars Z}(v) = (T_C(v)).image (Term.zeroVars Z)`. -/
theorem NormCircuit.termSet_zeroVars {n l : Nat} {C : NormCircuit n l} (hwf : C.WellFormed)
    (Z : Finset (Fin n)) :
    ∀ {v : Nat}, v < C.gates.length →
      (C.zeroVars Z).termSet v = (C.termSet v).image (Term.zeroVars Z) := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
      intro hv
      have hwfZ := C.zeroVars_wellFormed hwf Z
      have hget : C.gates[v]? = some C.gates[v] := List.getElem?_eq_getElem hv
      have hgetZ : (C.zeroVars Z).gates[v]? = some (C.gates[v].zeroVars Z) := by
        simp [NormCircuit.zeroVars, List.getElem?_map, hget]
      have hlt := hwf.2 v hv
      cases hg : C.gates[v] with
      | const b =>
          rw [hg] at hget hgetZ
          cases b
          · rw [(C.zeroVars Z).termSet_const_false hgetZ, C.termSet_const_false hget]
            simp [Term.zeroVars, Term.zero]
          · rw [(C.zeroVars Z).termSet_const_true hgetZ, C.termSet_const_true hget]
            simp [Term.zeroVars, Term.one]
      | lit x pos =>
          rw [hg] at hget hgetZ
          rw [C.termSet_lit hget]
          cases pos <;> by_cases hx : x ∈ Z <;> simp [NormGate.zeroVars, hx] at hgetZ
          · rw [(C.zeroVars Z).termSet_const_true hgetZ, Finset.image_singleton]
            congr 1; ext1
            · simp [Term.zeroVars, Term.ofLit, Term.one, Lit.mkPos]
            · ext ℓ; simp [Term.zeroVars, Term.ofLit, Term.one]; rintro rfl; exact hx
          · rw [(C.zeroVars Z).termSet_lit hgetZ, Finset.image_singleton]
            congr 1; ext1
            · simp [Term.zeroVars, Term.ofLit, Lit.mkPos]
            · ext ℓ; simp [Term.zeroVars, Term.ofLit]; rintro rfl; exact hx
          · rw [(C.zeroVars Z).termSet_const_false hgetZ, Finset.image_singleton]
            congr 1; ext1
            · simp [Term.zeroVars, Term.ofLit, Term.zero, Lit.mkPos, hx]
            · ext ℓ; simp [Term.zeroVars, Term.ofLit, Term.zero]; rintro rfl; exact hx
          · rw [(C.zeroVars Z).termSet_lit hgetZ, Finset.image_singleton]
            congr 1; ext1
            · simp [Term.zeroVars, Term.ofLit, Lit.mkPos, hx]
            · ext ℓ; simp [Term.zeroVars, Term.ofLit]; rintro rfl; exact hx
      | and a b =>
          rw [hg] at hget hgetZ hlt
          rw [(C.zeroVars Z).termSet_and hwfZ hgetZ, C.termSet_and hwf hget,
            ih a hlt.1 (Nat.lt_trans hlt.1 hv), ih b hlt.2 (Nat.lt_trans hlt.2 hv)]
          ext t
          simp only [Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨t₁, ht₁, rfl⟩, _, ⟨t₂, ht₂, rfl⟩, rfl⟩
            exact ⟨t₁.mul t₂, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, Term.zeroVars_mul Z t₁ t₂⟩
          · rintro ⟨_, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, rfl⟩
            exact ⟨t₁.zeroVars Z, ⟨t₁, ht₁, rfl⟩, t₂.zeroVars Z, ⟨t₂, ht₂, rfl⟩,
              (Term.zeroVars_mul Z t₁ t₂).symm⟩
      | or a b =>
          rw [hg] at hget hgetZ hlt
          rw [(C.zeroVars Z).termSet_or hwfZ hgetZ, C.termSet_or hwf hget,
            ih a hlt.1 (Nat.lt_trans hlt.1 hv), ih b hlt.2 (Nat.lt_trans hlt.2 hv),
            Finset.image_union]

/-- Replace gate `h` in normalized circuit `C` by the Boolean constant `1` (`.const true`). -/
def NormCircuit.replaceWithOne {n l : Nat} (C : NormCircuit n l) (h : Nat) :
    NormCircuit n l :=
  { gates := C.gates.set h (.const true)
    outGate := C.outGate }

/-- `replaceWithOne` preserves gate list length. -/
@[simp] theorem NormCircuit.replaceWithOne_gates_length {n l : Nat} (C : NormCircuit n l)
    (h : Nat) : (C.replaceWithOne h).gates.length = C.gates.length := by
  simp [NormCircuit.replaceWithOne]

/-- `replaceWithOne` preserves topological well-formedness. -/
theorem NormCircuit.replaceWithOne_wellFormed {n l : Nat} {C : NormCircuit n l}
    (hwf : C.WellFormed) (h : Nat) : (C.replaceWithOne h).WellFormed := by
  refine ⟨fun o => by simpa [NormCircuit.replaceWithOne] using hwf.1 o, fun v hv => ?_⟩
  have hv' : v < C.gates.length := by simpa [NormCircuit.replaceWithOne] using hv
  simp only [NormCircuit.replaceWithOne, List.getElem_set]
  by_cases heq : h = v
  · simp [heq]
  · simp only [heq, ↓reduceIte]
    exact hwf.2 v hv'

/-- Helper: setting an element of a list to `x` with `p x = false` never increases the filtered
length for predicate `p`, and strictly decreases it when the old element satisfied `p`. -/
theorem list_filter_set_le {α : Type} (p : α → Bool) (xs : List α) (h : Nat) (x : α)
    (hx : p x = false) : ((xs.set h x).filter p).length ≤ (xs.filter p).length := by
  induction xs generalizing h with
  | nil => simp
  | cons y ys ih =>
      cases h with
      | zero =>
          simp only [List.set_cons_zero, List.filter_cons, hx]
          cases p y <;> simp
      | succ h' =>
          simp only [List.set_cons_succ, List.filter_cons]
          cases p y <;> simp [ih h']

/-- Helper: setting an element `xs[h]` satisfying `p xs[h] = true` to `x` with `p x = false`
strictly decreases the filtered length by `1`. -/
theorem list_filter_set_lt {α : Type} (p : α → Bool) (xs : List α) {h : Nat}
    (hh : h < xs.length) (hy : p xs[h] = true) (x : α) (hx : p x = false) :
    ((xs.set h x).filter p).length < (xs.filter p).length := by
  induction xs generalizing h with
  | nil => exact absurd hh (Nat.not_lt_zero _)
  | cons y ys ih =>
      cases h with
      | zero =>
          simp only [List.getElem_cons_zero] at hy
          simp [List.set_cons_zero, hx, hy]
      | succ h' =>
          simp only [List.getElem_cons_succ] at hy
          have hh' : h' < ys.length := Nat.lt_of_succ_lt_succ hh
          simp only [List.set_cons_succ, List.filter_cons]
          cases p y <;> simp [ih hh' hy]

/-- Replacing any gate by constant `1` never increases `andGateCount`. -/
theorem NormCircuit.replaceWithOne_andGateCount_le {n l : Nat} (C : NormCircuit n l) (h : Nat) :
    (C.replaceWithOne h).andGateCount ≤ C.andGateCount :=
  list_filter_set_le NormGate.isAnd C.gates h (.const true) rfl

/-- Replacing any non-input gate (`and` or `or`) by constant `1` strictly decreases `nonInputSize`. -/
theorem NormCircuit.replaceWithOne_nonInputSize_lt {n l : Nat} (C : NormCircuit n l) {h : Nat}
    (hh : h < C.gates.length) (hni : C.gates[h].isNonInput = true) :
    (C.replaceWithOne h).nonInputSize < C.nonInputSize :=
  list_filter_set_lt NormGate.isNonInput C.gates hh hni (.const true) rfl

/-! ## Section 4: Semi-Disjoint Bilinear Forms, `Conv_n`, `BMM_n`, and `Fact 1` -/

/-- Left (`X`) variable embedding `Fin nx → Fin (nx + ny)`. -/
def xVar {nx ny : Nat} (i : Fin nx) : Fin (nx + ny) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right nx ny)⟩

/-- Right (`Y`) variable embedding `Fin ny → Fin (nx + ny)`. -/
def yVar {nx ny : Nat} (j : Fin ny) : Fin (nx + ny) :=
  ⟨nx + j.val, Nat.add_lt_add_left j.isLt nx⟩

/-- `xVar` is injective. -/
theorem xVar_injective {nx ny : Nat} : Function.Injective (@xVar nx ny) := by
  intro i₁ i₂ h
  exact Fin.ext (by simpa [xVar] using congrArg Fin.val h)

/-- `yVar` is injective. -/
theorem yVar_injective {nx ny : Nat} : Function.Injective (@yVar nx ny) := by
  intro j₁ j₂ h
  have hv : nx + j₁.val = nx + j₂.val := by simpa [yVar] using congrArg Fin.val h
  exact Fin.ext (Nat.add_left_cancel hv)

/-- `X`-variables and `Y`-variables are always disjoint. -/
theorem xVar_ne_yVar {nx ny : Nat} (i : Fin nx) (j : Fin ny) :
    xVar i ≠ yVar j := by
  intro h
  have hv : i.val = nx + j.val := by simpa [xVar, yVar] using congrArg Fin.val h
  omega

/-- Every variable in `Fin (nx + ny)` is either an `X`-variable or a `Y`-variable. -/
theorem fin_add_cases {nx ny : Nat} (v : Fin (nx + ny)) :
    (∃ i : Fin nx, v = xVar i) ∨ (∃ j : Fin ny, v = yVar j) := by
  by_cases h : v.val < nx
  · exact Or.inl ⟨⟨v.val, h⟩, Fin.ext rfl⟩
  · refine Or.inr ⟨⟨v.val - nx, by omega⟩, Fin.ext ?_⟩
    simp [yVar]; omega

/-- A Boolean bilinear form with `l` output functions on `nx` `X`-variables and `ny` `Y`-variables,
specified by the finite set `pairs o ⊆ Fin nx × Fin ny` of bilinear monomials `x_i ∧ y_j` in
output function `o`. -/
structure BilinearForm (nx ny l : Nat) where
  pairs : Fin l → Finset (Fin nx × Fin ny)

/-- Evaluate output `o` of bilinear form `F` on assignment `α : Fin (nx + ny) → Bool`. -/
def BilinearForm.eval {nx ny l : Nat} (F : BilinearForm nx ny l) (o : Fin l)
    (α : Fin (nx + ny) → Bool) : Bool :=
  decide (∃ p ∈ F.pairs o, α (xVar p.1) = true ∧ α (yVar p.2) = true)

/-- Lingas's three semi-disjointness axioms (Section 1.1):
1. Within each output `o`, every `x_i` has at most one `y`-mate and every `y_j` has at most one
   `x`-mate.
2. Pairwise disjointness: distinct outputs share no bilinear monomial `(i, j)`. -/
def BilinearForm.IsSemiDisjoint {nx ny l : Nat} (F : BilinearForm nx ny l) : Prop :=
  (∀ o : Fin l, ∀ i j₁ j₂, (i, j₁) ∈ F.pairs o → (i, j₂) ∈ F.pairs o → j₁ = j₂) ∧
  (∀ o : Fin l, ∀ i₁ i₂ j, (i₁, j) ∈ F.pairs o → (i₂, j) ∈ F.pairs o → i₁ = i₂) ∧
  (∀ o₁ o₂ : Fin l, o₁ ≠ o₂ → Disjoint (F.pairs o₁) (F.pairs o₂))

/-- Total number `p` of prime implicants across all output functions of `F`. -/
def BilinearForm.totalPrimeImplicants {nx ny l : Nat} (F : BilinearForm nx ny l) : Nat :=
  ∑ o : Fin l, (F.pairs o).card

/-- Set of all `(o, (i, j))` prime-implicant occurrences of `F`. -/
def BilinearForm.allTaggedPairs {nx ny l : Nat} (F : BilinearForm nx ny l) :
    Finset (Fin l × (Fin nx × Fin ny)) :=
  Finset.univ.biUnion fun o => (F.pairs o).image fun p => (o, p)

/-- Cardinality of `F.allTaggedPairs` equals `F.totalPrimeImplicants`. -/
theorem BilinearForm.card_allTaggedPairs {nx ny l : Nat} (F : BilinearForm nx ny l) :
    F.allTaggedPairs.card = F.totalPrimeImplicants := by
  unfold BilinearForm.allTaggedPairs BilinearForm.totalPrimeImplicants
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun o _ => ?_
    exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  · intro o₁ _ o₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨p₂, _, heq⟩ := Finset.mem_image.mp hx₂
    exact hne (Prod.mk.inj heq).1.symm

/-- Setting variables `Z` to `0` restricts `F` to pairs whose variables both lie outside `Z`. -/
def BilinearForm.zeroVars {nx ny l : Nat} (F : BilinearForm nx ny l)
    (Z : Finset (Fin (nx + ny))) : BilinearForm nx ny l :=
  { pairs := fun o => (F.pairs o).filter fun p => decide (xVar p.1 ∉ Z ∧ yVar p.2 ∉ Z) }

/-- `BilinearForm.zeroVars` preserves semi-disjointness. -/
theorem BilinearForm.zeroVars_isSemiDisjoint {nx ny l : Nat} {F : BilinearForm nx ny l}
    (hsd : F.IsSemiDisjoint) (Z : Finset (Fin (nx + ny))) :
    (F.zeroVars Z).IsSemiDisjoint := by
  refine ⟨fun o i j₁ j₂ h₁ h₂ => ?_, fun o i₁ i₂ j h₁ h₂ => ?_, fun o₁ o₂ hne => ?_⟩
  · exact hsd.1 o i j₁ j₂ (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1
  · exact hsd.2.1 o i₁ i₂ j (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1
  · exact (hsd.2.2 o₁ o₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Evaluating `F.zeroVars Z` at `α` agrees with evaluating `F` at `zeroAssign Z α`. -/
theorem BilinearForm.eval_zeroVars {nx ny l : Nat} (F : BilinearForm nx ny l)
    (Z : Finset (Fin (nx + ny))) (o : Fin l) (α : Fin (nx + ny) → Bool) :
    (F.zeroVars Z).eval o α = F.eval o (zeroAssign Z α) := by
  unfold BilinearForm.eval BilinearForm.zeroVars
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨p, hp, hx, hy⟩
    obtain ⟨hpm, hnot⟩ := Finset.mem_filter.mp hp
    obtain ⟨hnx, hny⟩ := of_decide_eq_true hnot
    exact ⟨p, hpm, by simp [zeroAssign, hnx, hx], by simp [zeroAssign, hny, hy]⟩
  · rintro ⟨p, hpm, hx, hy⟩
    have hnx : xVar p.1 ∉ Z := by
      intro hm; simp [zeroAssign, hm] at hx
    have hny : yVar p.2 ∉ Z := by
      intro hm; simp [zeroAssign, hm] at hy
    refine ⟨p, Finset.mem_filter.mpr ⟨hpm, decide_eq_true ⟨hnx, hny⟩⟩, ?_, ?_⟩
    · simpa [zeroAssign, hnx] using hx
    · simpa [zeroAssign, hny] using hy

/-- Normalized circuit `C` computes bilinear form `F`. -/
def NormCircuit.ComputesForm {nx ny l : Nat} (C : NormCircuit (nx + ny) l)
    (F : BilinearForm nx ny l) : Prop :=
  ∀ (o : Fin l) (α : Fin (nx + ny) → Bool), C.evalOut o α = F.eval o α

/-- Zeroing variables `Z` in `C` computes `F.zeroVars Z`. -/
theorem NormCircuit.zeroVars_computesForm {nx ny l : Nat} {C : NormCircuit (nx + ny) l}
    (hwf : C.WellFormed) {F : BilinearForm nx ny l} (hc : C.ComputesForm F)
    (Z : Finset (Fin (nx + ny))) : (C.zeroVars Z).ComputesForm (F.zeroVars Z) := by
  intro o α
  change (C.zeroVars Z).evalGate α (C.outGate o) = (F.zeroVars Z).eval o α
  rw [C.evalGate_zeroVars hwf Z α (hwf.1 o), F.eval_zeroVars]
  exact hc o (zeroAssign Z α)

/-- Boolean vector convolution `Conv_n`: `n`-bit vectors `a, b` produce `2n - 1` outputs
`c_o = ⋁_{i + j = o} (a_i ∧ b_j)`. -/
def convForm (n : Nat) : BilinearForm n n (2 * n - 1) :=
  { pairs := fun o =>
      (Finset.univ : Finset (Fin n × Fin n)).filter fun p => decide (p.1.val + p.2.val = o.val) }

/-- `Conv_n` is a semi-disjoint bilinear form for every `n`. -/
theorem convForm_isSemiDisjoint (n : Nat) : (convForm n).IsSemiDisjoint := by
  refine ⟨fun o i j₁ j₂ h₁ h₂ => ?_, fun o i₁ i₂ j h₁ h₂ => ?_, fun o₁ o₂ hne => ?_⟩
  · have e₁ : i.val + j₁.val = o.val := of_decide_eq_true (Finset.mem_filter.mp h₁).2
    have e₂ : i.val + j₂.val = o.val := of_decide_eq_true (Finset.mem_filter.mp h₂).2
    exact Fin.ext (by omega)
  · have e₁ : i₁.val + j.val = o.val := of_decide_eq_true (Finset.mem_filter.mp h₁).2
    have e₂ : i₂.val + j.val = o.val := of_decide_eq_true (Finset.mem_filter.mp h₂).2
    exact Fin.ext (by omega)
  · rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have e₁ : p.1.val + p.2.val = o₁.val := of_decide_eq_true (Finset.mem_filter.mp hp₁).2
    have e₂ : p.1.val + p.2.val = o₂.val := of_decide_eq_true (Finset.mem_filter.mp hp₂).2
    exact hne (Fin.ext (by omega))

/-- For `n ≥ 1`, every output of `Conv_n` has at least one prime implicant. -/
theorem convForm_pairs_nonempty {n : Nat} (hn : 1 ≤ n) (o : Fin (2 * n - 1)) :
    ((convForm n).pairs o).Nonempty := by
  by_cases ho : o.val < n
  · refine ⟨(⟨o.val, ho⟩, ⟨0, by omega⟩), ?_⟩
    simp [convForm]
  · refine ⟨(⟨n - 1, by omega⟩, ⟨o.val - (n - 1), by omega⟩), ?_⟩
    simp only [convForm, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    omega

/-- `Conv_n` has exactly `n ^ 2` prime implicants for every `n ≥ 1`. -/
theorem convForm_totalPrimeImplicants {n : Nat} (hn : 1 ≤ n) :
    (convForm n).totalPrimeImplicants = n ^ 2 := by
  rw [← (convForm n).card_allTaggedPairs]
  have hbij : (convForm n).allTaggedPairs.card = (Finset.univ : Finset (Fin n × Fin n)).card := by
    refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨o₁, _, h₁⟩ := Finset.mem_biUnion.mp hx₁
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨o₂, _, h₂⟩ := Finset.mem_biUnion.mp hx₂
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp h₂
      dsimp only at heq
      subst heq
      have e₁ : p₁.1.val + p₁.2.val = o₁.val := of_decide_eq_true (Finset.mem_filter.mp hp₁).2
      have e₂ : p₁.1.val + p₁.2.val = o₂.val := of_decide_eq_true (Finset.mem_filter.mp hp₂).2
      have ho : o₁ = o₂ := Fin.ext (by omega)
      subst ho; rfl
    · intro p _
      have hlt : p.1.val + p.2.val < 2 * n - 1 := by omega
      refine ⟨(⟨p.1.val + p.2.val, hlt⟩, p), ?_, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨⟨p.1.val + p.2.val, hlt⟩, Finset.mem_univ _, ?_⟩
      refine Finset.mem_image.mpr ⟨p, ?_, rfl⟩
      simp [convForm]
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

/-- `n × n` Boolean matrix product `BMM_n`: matrices `A, B` (indexed by `Fin (n * n)` in
row-major order `row * n + col`) produce `n * n` outputs `C_{i,j} = ⋁_k (A_{i,k} ∧ B_{k,j})`. -/
def bmmForm (n : Nat) : BilinearForm (n * n) (n * n) (n * n) :=
  { pairs := fun o =>
      (Finset.univ : Finset (Fin n)).image fun k =>
        (⟨(o.val / n) * n + k.val, by
            have h1 : o.val / n < n := Nat.div_lt_of_lt_mul o.isLt
            have h2 : (o.val / n + 1) * n ≤ n * n := Nat.mul_le_mul_right n h1
            have : (o.val / n) * n + n = (o.val / n + 1) * n := by ring
            omega⟩,
         ⟨k.val * n + o.val % n, by
            have h1 : o.val % n < n := Nat.mod_lt _ (Nat.pos_of_ne_zero (by
              intro hz; subst hz; exact Nat.not_lt_zero _ o.isLt))
            have h2 : (k.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n k.isLt
            have : k.val * n + n = (k.val + 1) * n := by ring
            omega⟩) }

/-- `BMM_n` is a semi-disjoint bilinear form for every `n`. -/
theorem bmmForm_isSemiDisjoint (n : Nat) : (bmmForm n).IsSemiDisjoint := by
  refine ⟨fun o i j₁ j₂ h₁ h₂ => ?_, fun o i₁ i₂ j h₁ h₂ => ?_, fun o₁ o₂ hne => ?_⟩
  · obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp h₂
    have e₁ := congrArg Fin.val (Prod.mk.inj hk₁).1
    have e₂ := congrArg Fin.val (Prod.mk.inj hk₂).1
    dsimp only at e₁ e₂
    have hk : k₁ = k₂ := Fin.ext (by omega)
    subst hk
    exact ((Prod.mk.inj hk₁).2.symm.trans (Prod.mk.inj hk₂).2)
  · obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp h₂
    have e₁ := congrArg Fin.val (Prod.mk.inj hk₁).2
    have e₂ := congrArg Fin.val (Prod.mk.inj hk₂).2
    dsimp only at e₁ e₂
    have hn : 0 < n := Nat.pos_of_ne_zero fun hz => by subst hz; exact Nat.not_lt_zero _ k₁.isLt
    have hk : k₁.val = k₂.val := by
      have hdiv1 : (k₁.val * n + o.val % n) / n = k₁.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (Nat.mod_lt _ hn), Nat.add_zero]
      have hdiv2 : (k₂.val * n + o.val % n) / n = k₂.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (Nat.mod_lt _ hn), Nat.add_zero]
      rw [← hdiv1, ← hdiv2, e₁, e₂]
    have hkf : k₁ = k₂ := Fin.ext hk
    subst hkf
    exact ((Prod.mk.inj hk₁).1.symm.trans (Prod.mk.inj hk₂).1)
  · rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp hp₁
    obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp hp₂
    have hn : 0 < n := Nat.pos_of_ne_zero fun hz => by subst hz; exact Nat.not_lt_zero _ k₁.isLt
    have e₁ := congrArg Fin.val (Prod.mk.inj hk₁).1
    have e₂ := congrArg Fin.val (Prod.mk.inj hk₂).1
    have f₁ := congrArg Fin.val (Prod.mk.inj hk₁).2
    have f₂ := congrArg Fin.val (Prod.mk.inj hk₂).2
    dsimp only at e₁ e₂ f₁ f₂
    have hrow : o₁.val / n = o₂.val / n := by
      have d1 : ((o₁.val / n) * n + k₁.val) / n = o₁.val / n := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt k₁.isLt, Nat.add_zero]
      have d2 : ((o₂.val / n) * n + k₂.val) / n = o₂.val / n := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt k₂.isLt, Nat.add_zero]
      rw [← d1, ← d2, e₁, e₂]
    have hcol : o₁.val % n = o₂.val % n := by
      have m1 : (k₁.val * n + o₁.val % n) % n = o₁.val % n := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod]
      have m2 : (k₂.val * n + o₂.val % n) % n = o₂.val % n := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod]
      rw [← m1, ← m2, f₁, f₂]
    have hval : o₁.val = o₂.val := by
      rw [← Nat.div_add_mod o₁.val n, ← Nat.div_add_mod o₂.val n, hrow, hcol]
    exact hne (Fin.ext hval)

/-- For `n ≥ 1`, every output of `BMM_n` has `n` prime implicants (in particular is non-empty). -/
theorem bmmForm_pairs_card (n : Nat) (o : Fin (n * n)) :
    ((bmmForm n).pairs o).card = n := by
  unfold bmmForm
  rw [Finset.card_image_of_injective]
  · simp
  · intro k₁ k₂ h
    have e := congrArg Fin.val (Prod.mk.inj h).1
    dsimp only at e
    exact Fin.ext (by omega)

/-- `BMM_n` has exactly `n ^ 3` prime implicants for every `n`. -/
theorem bmmForm_totalPrimeImplicants (n : Nat) :
    (bmmForm n).totalPrimeImplicants = n ^ 3 := by
  unfold BilinearForm.totalPrimeImplicants
  simp [bmmForm_pairs_card]
  ring

/-! ### Constructive Monotone Depth-1 Circuit (`Fact 1`) -/

/-- Append a chain of OR-gates over wire indices `ws`, returning the extended gate list and the
wire index computing the disjunction (or `constFalseIdx` if `ws` is empty). -/
def buildOrChain {n : Nat} (constFalseIdx : Nat) :
    List (NormGate n) → List Nat → List (NormGate n) × Nat
  | gs, [] => (gs, constFalseIdx)
  | gs, [w] => (gs, w)
  | gs, w :: w' :: rest =>
      let (gs', acc) := buildOrChain constFalseIdx gs (w' :: rest)
      (gs' ++ [.or w acc], gs'.length)

/-- `buildOrChain` appends strictly OR-gates and preserves existing gates as a prefix. -/
theorem buildOrChain_prefix {n : Nat} (cIdx : Nat) (gs : List (NormGate n)) (ws : List Nat) :
    ∃ extra : List (NormGate n),
      (buildOrChain cIdx gs ws).1 = gs ++ extra ∧
      (∀ g ∈ extra, g.isOr = true) ∧
      extra.length = ws.length - 1 := by
  induction ws with
  | nil => exact ⟨[], by simp [buildOrChain], by simp, rfl⟩
  | cons w rest ih =>
      cases rest with
      | nil => exact ⟨[], by simp [buildOrChain], by simp, rfl⟩
      | cons w' rest' =>
          obtain ⟨extra, heq, hor, hlen⟩ := ih
          refine ⟨extra ++ [.or w (buildOrChain cIdx gs (w' :: rest')).2], ?_, ?_, ?_⟩
          · simp only [buildOrChain, heq, List.append_assoc]
          · intro g hg
            rcases List.mem_append.mp hg with hg | hg
            · exact hor g hg
            · simp only [List.mem_singleton] at hg; subst hg; rfl
          · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
            omega

/-- Extending a gate list with new gates never alters `evalGateAux` at existing indices. -/
theorem evalGateAux_append_prefix {n : Nat} (gs extra : List (NormGate n)) (α : Fin n → Bool) :
    ∀ (v : Nat), v < gs.length → evalGateAux (gs ++ extra) α v = evalGateAux gs α v := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
      intro hv
      rw [evalGateAux_eq, evalGateAux_eq, List.getElem?_append_left hv]
      cases hg : gs[v]? with
      | none => rfl
      | some g =>
          cases g with
          | const b => rfl
          | lit x pos => rfl
          | and a b =>
              by_cases hlt : a < v ∧ b < v
              · simp [hlt, ih a hlt.1 (Nat.lt_trans hlt.1 hv), ih b hlt.2 (Nat.lt_trans hlt.2 hv)]
              · simp [hlt]
          | or a b =>
              by_cases hlt : a < v ∧ b < v
              · simp [hlt, ih a hlt.1 (Nat.lt_trans hlt.1 hv), ih b hlt.2 (Nat.lt_trans hlt.2 hv)]
              · simp [hlt]

/-- Extending a gate list never alters `gateConjDepthAux` at existing indices. -/
theorem gateConjDepthAux_append_prefix {n : Nat} (gs extra : List (NormGate n)) :
    ∀ (v : Nat), v < gs.length → gateConjDepthAux (gs ++ extra) v = gateConjDepthAux gs v := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
      intro hv
      rw [gateConjDepthAux, gateConjDepthAux, List.getElem?_append_left hv]
      cases hg : gs[v]? with
      | none => rfl
      | some g =>
          cases g with
          | const b => rfl
          | lit x pos => rfl
          | and a b =>
              by_cases hlt : a < v ∧ b < v
              · simp [hlt, ih a hlt.1 (Nat.lt_trans hlt.1 hv), ih b hlt.2 (Nat.lt_trans hlt.2 hv)]
              · simp [hlt]
          | or a b =>
              by_cases hlt : a < v ∧ b < v
              · simp [hlt, ih a hlt.1 (Nat.lt_trans hlt.1 hv), ih b hlt.2 (Nat.lt_trans hlt.2 hv)]
              · simp [hlt]

/-- Well-formedness, evaluation, and conjunction-depth specification of `buildOrChain`. -/
theorem buildOrChain_spec {n : Nat} (cIdx : Nat) (gs : List (NormGate n)) (ws : List Nat)
    (hc : cIdx < gs.length)
    (hcf : ∀ α, evalGateAux gs α cIdx = false)
    (hwf_gs : ∀ (v : Nat) (hv : v < gs.length),
      match gs[v] with | .and a b => a < v ∧ b < v | .or a b => a < v ∧ b < v | _ => True)
    (hws_lt : ∀ w ∈ ws, w < gs.length)
    (hws_cd : ∀ w ∈ ws, gateConjDepthAux gs w ≤ 1) :
    let res := buildOrChain cIdx gs ws
    res.2 < res.1.length ∧
    (∀ (v : Nat) (hv : v < res.1.length),
      match res.1[v] with | .and a b => a < v ∧ b < v | .or a b => a < v ∧ b < v | _ => True) ∧
    (∀ α, evalGateAux res.1 α res.2 = decide (∃ w ∈ ws, evalGateAux gs α w = true)) ∧
    (∀ v, v < res.1.length → (∀ u < gs.length, gateConjDepthAux gs u ≤ 1) →
      gateConjDepthAux res.1 v ≤ 1) := by
  induction ws with
  | nil =>
      refine ⟨hc, hwf_gs, fun α => by simp [buildOrChain, hcf α], fun v hv hall => hall v hv⟩
  | cons w rest ih =>
      cases rest with
      | nil =>
          have hw : w < gs.length := hws_lt w (by simp)
          refine ⟨hw, hwf_gs, fun α => ?_, fun v hv hall => hall v hv⟩
          cases h : evalGateAux gs α w <;> simp [buildOrChain, h]
      | cons w' rest' =>
          have ih' := ih (fun u hu => hws_lt u (List.mem_cons_of_mem w hu))
            (fun u hu => hws_cd u (List.mem_cons_of_mem w hu))
          rcases ih' with ⟨hacc_lt, hwf', heval', hcd'⟩
          obtain ⟨extra, heq, _, _⟩ := buildOrChain_prefix cIdx gs (w' :: rest')
          generalize hres : buildOrChain cIdx gs (w' :: rest') = p at hacc_lt hwf' heval' hcd' heq
          rcases p with ⟨gs', acc⟩
          dsimp only at hacc_lt hwf' heval' hcd' heq
          have hw_lt : w < gs.length := hws_lt w (by simp)
          have hw_lt' : w < gs'.length := by rw [heq, List.length_append]; omega
          have hstep_eq : buildOrChain cIdx gs (w :: w' :: rest') = (gs' ++ [.or w acc], gs'.length) := by
            simp only [buildOrChain, hres]
          rw [hstep_eq]
          refine ⟨by simp, ?_, ?_, ?_⟩
          · intro v hv
            simp only [List.length_append, List.length_singleton] at hv
            by_cases hlt : v < gs'.length
            · rw [List.getElem_append_left hlt]
              exact hwf' v hlt
            · have hv_eq : v = gs'.length := by omega
              subst hv_eq
              rw [List.getElem_append_right (Nat.le_refl _)]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              exact ⟨hw_lt', hacc_lt⟩
          · intro α
            dsimp only
            rw [evalGateAux_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero]
            simp only [hw_lt', hacc_lt, and_self, ↓reduceIte]
            rw [evalGateAux_append_prefix gs' [.or w acc] α w hw_lt',
              evalGateAux_append_prefix gs' [.or w acc] α acc hacc_lt]
            have hw_eq : evalGateAux gs' α w = evalGateAux gs α w := by
              rw [heq]; exact evalGateAux_append_prefix gs extra α w hw_lt
            rw [hw_eq, heval' α]
            cases hwa : evalGateAux gs α w <;> simp [hwa]
          · intro v hv hall
            simp only [List.length_append, List.length_singleton] at hv
            by_cases hlt : v < gs'.length
            · rw [gateConjDepthAux_append_prefix gs' [.or w acc] v hlt]
              exact hcd' v hlt hall
            · have hv_eq : v = gs'.length := by omega
              subst hv_eq
              dsimp only
              rw [gateConjDepthAux, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero]
              simp only [hw_lt', hacc_lt, and_self, ↓reduceDIte]
              rw [gateConjDepthAux_append_prefix gs' [.or w acc] w hw_lt',
                gateConjDepthAux_append_prefix gs' [.or w acc] acc hacc_lt]
              exact Nat.max_le.mpr ⟨hcd' w hw_lt' hall, hcd' acc hacc_lt hall⟩

/-- Sequential builder folding `buildOrChain` across all `l` outputs of a bilinear form,
tracking each output's pair-wire list. -/
def buildAllOutputs {n : Nat} (cIdx : Nat) (gs : List (NormGate n)) :
    List (List Nat) → List (NormGate n) × List Nat
  | [] => (gs, [])
  | ws :: rest =>
      let (gs₁, wOut) := buildOrChain cIdx gs ws
      let (gs₂, outs) := buildAllOutputs cIdx gs₁ rest
      (gs₂, wOut :: outs)

/-- Length of the output wire list produced by `buildAllOutputs` equals `wss.length`. -/
theorem buildAllOutputs_out_length {n : Nat} (cIdx : Nat) (gs : List (NormGate n))
    (wss : List (List Nat)) : (buildAllOutputs cIdx gs wss).2.length = wss.length := by
  induction wss generalizing gs with
  | nil => rfl
  | cons ws rest ih => simp [buildAllOutputs, ih]

/-- `buildAllOutputs` appends strictly OR-gates whose count is `∑ (ws.length - 1)`. -/
theorem buildAllOutputs_spec {n : Nat} (cIdx : Nat) (gs : List (NormGate n))
    (wss : List (List Nat))
    (hc : cIdx < gs.length)
    (hcf : ∀ α, evalGateAux gs α cIdx = false)
    (hwf_gs : ∀ (v : Nat) (hv : v < gs.length),
      match gs[v] with | .and a b => a < v ∧ b < v | .or a b => a < v ∧ b < v | _ => True)
    (hcd_gs : ∀ v < gs.length, gateConjDepthAux gs v ≤ 1)
    (hwss_lt : ∀ ws ∈ wss, ∀ w ∈ ws, w < gs.length) :
    let res := buildAllOutputs cIdx gs wss
    (∃ extra : List (NormGate n),
      res.1 = gs ++ extra ∧
      (∀ g ∈ extra, g.isOr = true) ∧
      extra.length = (wss.map fun ws => ws.length - 1).sum) ∧
    (∀ (k : Nat) (hk : k < wss.length),
      res.2[k]'(by rw [buildAllOutputs_out_length]; exact hk) < res.1.length ∧
      ∀ α, evalGateAux res.1 α (res.2[k]'(by rw [buildAllOutputs_out_length]; exact hk)) =
        decide (∃ w ∈ wss[k], evalGateAux gs α w = true)) ∧
    (∀ (v : Nat) (hv : v < res.1.length),
      match res.1[v] with | .and a b => a < v ∧ b < v | .or a b => a < v ∧ b < v | _ => True) ∧
    (∀ v < res.1.length, gateConjDepthAux res.1 v ≤ 1) := by
  induction wss generalizing gs with
  | nil =>
      refine ⟨⟨[], by simp [buildAllOutputs], by simp, rfl⟩,
        fun k hk => absurd hk (Nat.not_lt_zero _), hwf_gs, hcd_gs⟩
  | cons ws rest ih =>
      obtain ⟨extra1, heq1, hor1, hlen1⟩ := buildOrChain_prefix cIdx gs ws
      have hsp1 := buildOrChain_spec cIdx gs ws hc hcf hwf_gs
        (hwss_lt ws (by simp)) (fun w hw => hcd_gs w (hwss_lt ws (by simp) w hw))
      rcases hsp1 with ⟨hwOut_lt, hwf1, heval1, hcd1⟩
      generalize hres1 : buildOrChain cIdx gs ws = p1 at heq1 hwOut_lt hwf1 heval1 hcd1
      rcases p1 with ⟨gs₁, wOut⟩
      dsimp only at heq1 hwOut_lt hwf1 heval1 hcd1
      have hgs_le1 : gs.length ≤ gs₁.length := by rw [heq1, List.length_append]; omega
      have ih' := ih gs₁ (Nat.lt_of_lt_of_le hc hgs_le1)
        (fun α => by rw [heq1, evalGateAux_append_prefix gs extra1 α cIdx hc]; exact hcf α)
        hwf1 (fun v hv => hcd1 v hv hcd_gs)
        (fun ws' hws' w hw => Nat.lt_of_lt_of_le (hwss_lt ws' (List.mem_cons_of_mem ws hws') w hw) hgs_le1)
      rcases ih' with ⟨⟨extra2, heq2, hor2, hlen2⟩, houts_ev, hwf2, hcd2⟩
      have hstep_eq : buildAllOutputs cIdx gs (ws :: rest) =
          ((buildAllOutputs cIdx gs₁ rest).1, wOut :: (buildAllOutputs cIdx gs₁ rest).2) := by
        simp only [buildAllOutputs, hres1]
      dsimp only
      refine ⟨⟨extra1 ++ extra2, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [hstep_eq]; dsimp only; rw [heq2, heq1, List.append_assoc]
      · intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact hor1 g hg
        · exact hor2 g hg
      · simp [List.length_append, hlen1, hlen2]
      · intro k hk
        cases k with
        | zero =>
            refine ⟨by simp only [hstep_eq, List.getElem_cons_zero]; rw [heq2, List.length_append]; omega,
              fun α => ?_⟩
            simp only [hstep_eq, List.getElem_cons_zero]
            rw [heq2, evalGateAux_append_prefix gs₁ extra2 α wOut hwOut_lt]
            exact heval1 α
        | succ k' =>
            have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
            obtain ⟨hlt_k', hev_k'⟩ := houts_ev k' hk'
            refine ⟨by simp only [hstep_eq, List.getElem_cons_succ]; exact hlt_k', fun α => ?_⟩
            simp only [hstep_eq, List.getElem_cons_succ]
            rw [hev_k' α]
            apply decide_eq_decide.mpr
            constructor
            · rintro ⟨w, hw, hev⟩
              have hw_lt : w < gs.length :=
                hwss_lt rest[k'] (List.mem_cons_of_mem ws (List.getElem_mem hk')) w hw
              rw [heq1, evalGateAux_append_prefix gs extra1 α w hw_lt] at hev
              exact ⟨w, hw, hev⟩
            · rintro ⟨w, hw, hev⟩
              have hw_lt : w < gs.length :=
                hwss_lt rest[k'] (List.mem_cons_of_mem ws (List.getElem_mem hk')) w hw
              refine ⟨w, hw, ?_⟩
              rw [heq1, evalGateAux_append_prefix gs extra1 α w hw_lt]
              exact hev
      · intro v hv; simp only [hstep_eq] at hv ⊢; exact hwf2 v hv
      · intro v hv; simp only [hstep_eq] at hv ⊢; exact hcd2 v hv

/-- Compute contiguous wire index slices for each output list of bilinear pairs starting at offset `off`. -/
def sliceIndices {α : Type} (off : Nat) : List (List α) → List (List Nat)
  | [] => []
  | ps :: rest => ((List.range ps.length).map fun k => off + k) :: sliceIndices (off + ps.length) rest

/-- `sliceIndices` preserves the number of slices. -/
theorem sliceIndices_length {α : Type} (off : Nat) (pls : List (List α)) :
    (sliceIndices off pls).length = pls.length := by
  induction pls generalizing off with
  | nil => rfl
  | cons ps rest ih => simp [sliceIndices, ih]

/-- `sliceIndices` preserves each slice's `length - 1`. -/
theorem sliceIndices_item_len {α : Type} (off : Nat) (pls : List (List α)) :
    ((sliceIndices off pls).map fun ws => ws.length - 1) = (pls.map fun ps => ps.length - 1) := by
  induction pls generalizing off with
  | nil => rfl
  | cons ps rest ih => simp [sliceIndices, ih]

/-- Every wire index in `sliceIndices off pls` lies in `[off, off + pls.flatten.length)`. -/
theorem sliceIndices_bound {α : Type} (off : Nat) (pls : List (List α)) (ws : List Nat)
    (hws : ws ∈ sliceIndices off pls) : ∀ w ∈ ws, off ≤ w ∧ w < off + pls.flatten.length := by
  induction pls generalizing off with
  | nil => exact absurd hws List.not_mem_nil
  | cons ps rest ih =>
      intro w hw
      simp only [sliceIndices, List.mem_cons] at hws
      rcases hws with rfl | hrest
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
        have hk' : k < ps.length := List.mem_range.mp hk
        simp only [List.flatten_cons, List.length_append]
        omega
      · obtain ⟨h1, h2⟩ := ih (off + ps.length) hrest w hw
        simp only [List.flatten_cons, List.length_append]
        omega

/-- Forward lookup from `(k, m)` in `pls[k][m]` to a flat index in `pls.flatten` and its wire in `sliceIndices`. -/
theorem sliceIndices_get {α : Type} (off : Nat) (pls : List (List α))
    (k : Nat) (hk : k < pls.length) (m : Nat) (hm : m < pls[k].length) :
    ∃ (idx : Nat) (hidx : idx < pls.flatten.length),
      off + idx ∈ (sliceIndices off pls)[k]'(by rw [sliceIndices_length]; exact hk) ∧
      pls.flatten[idx]'hidx = pls[k][m] := by
  induction pls generalizing off k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons ps rest ih =>
      cases k with
      | zero =>
          simp only [List.getElem_cons_zero] at hm ⊢
          refine ⟨m, by simp only [List.flatten_cons, List.length_append]; omega, ?_, ?_⟩
          · simp only [sliceIndices, List.getElem_cons_zero, List.mem_map, List.mem_range]
            exact ⟨m, hm, rfl⟩
          · simp [List.flatten_cons, List.getElem_append_left hm]
      | succ k' =>
          simp only [List.getElem_cons_succ] at hm ⊢
          have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
          obtain ⟨idx, hidx, hmem, heq⟩ := ih (off + ps.length) k' hk' hm
          refine ⟨ps.length + idx, by simp only [List.flatten_cons, List.length_append]; omega, ?_, ?_⟩
          · simp only [sliceIndices, List.getElem_cons_succ]
            have : off + (ps.length + idx) = off + ps.length + idx := by omega
            rw [this]; exact hmem
          · simp only [List.flatten_cons, List.getElem_append_right (Nat.le_add_right ps.length idx),
              Nat.add_sub_cancel_left]
            exact heq

/-- Reverse lookup from any wire `w` in `(sliceIndices off pls)[k]` to an entry of `pls[k]`. -/
theorem sliceIndices_mem_to_pair {α : Type} (off : Nat) (pls : List (List α))
    (k : Nat) (hk : k < pls.length) (w : Nat)
    (hw : w ∈ (sliceIndices off pls)[k]'(by rw [sliceIndices_length]; exact hk)) :
    ∃ (idx : Nat) (hidx : idx < pls.flatten.length),
      w = off + idx ∧ pls.flatten[idx]'hidx ∈ pls[k] := by
  induction pls generalizing off k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons ps rest ih =>
      cases k with
      | zero =>
          simp only [sliceIndices, List.getElem_cons_zero, List.mem_map, List.mem_range] at hw
          obtain ⟨m, hm, rfl⟩ := hw
          refine ⟨m, by simp only [List.flatten_cons, List.length_append]; omega, rfl, ?_⟩
          simp [List.flatten_cons, List.getElem_append_left hm]
      | succ k' =>
          simp only [sliceIndices, List.getElem_cons_succ] at hw
          have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
          obtain ⟨idx, hidx, rfl, hmem⟩ := ih (off + ps.length) k' hk' hw
          refine ⟨ps.length + idx, by simp only [List.flatten_cons, List.length_append]; omega,
            by omega, ?_⟩
          simp only [List.flatten_cons, List.getElem_append_right (Nat.le_add_right ps.length idx),
            Nat.add_sub_cancel_left]
          exact hmem

/-- **Fact 1 (Lingas '18, Section 2):** Every semi-disjoint bilinear form `F` on `nx + ny`
variables with `l` outputs and `p = F.totalPrimeImplicants` prime implicants can be computed
by a well-formed **monotone** normalized Boolean circuit of conjunction-depth `≤ 1` using
exactly `p` AND-gates and `∑ o, ((F.pairs o).card - 1)` OR-gates (which equals `p - l`
whenever every output function has at least one prime implicant, and satisfies `p ≤ nx * ny`). -/
theorem lingas18_fact1_monotone_depth1 {nx ny l : Nat} (F : BilinearForm nx ny l)
    (hsd : F.IsSemiDisjoint) :
    F.totalPrimeImplicants ≤ nx * ny ∧
    ∃ C : NormCircuit (nx + ny) l,
      C.WellFormed ∧
      C.IsMonotone ∧
      C.ComputesForm F ∧
      C.conjDepth ≤ 1 ∧
      C.andGateCount = F.totalPrimeImplicants ∧
      C.orGateCount = ∑ o : Fin l, ((F.pairs o).card - 1) ∧
      ((∀ o : Fin l, (F.pairs o).Nonempty) → C.orGateCount + l = F.totalPrimeImplicants) := by
  have hp_le : F.totalPrimeImplicants ≤ nx * ny := by
    unfold BilinearForm.totalPrimeImplicants
    rw [← Finset.card_biUnion (fun o₁ _ o₂ _ hne => hsd.2.2 o₁ o₂ hne)]
    calc (Finset.univ.biUnion F.pairs).card
        ≤ (Finset.univ : Finset (Fin nx × Fin ny)).card := Finset.card_le_univ _
      _ = nx * ny := by simp
  let litGates : List (NormGate (nx + ny)) :=
    .const false :: (List.finRange (nx + ny)).map fun v => .lit v true
  let outLists : List (Fin l) := List.finRange l
  let pairLists : List (List (Fin nx × Fin ny)) := outLists.map fun o => (F.pairs o).toList
  let flatPairs : List (Fin nx × Fin ny) := pairLists.flatten
  let baseLen : Nat := litGates.length
  let andGates : List (NormGate (nx + ny)) :=
    flatPairs.map fun p => .and (1 + (@xVar nx ny p.1).val) (1 + (@yVar nx ny p.2).val)
  let baseAndGates : List (NormGate (nx + ny)) := litGates ++ andGates
  let outSlices : List (List Nat) := sliceIndices baseLen pairLists
  have hlit_len : litGates.length = 1 + (nx + ny) := by
    simp [litGates, Nat.add_comm]
  have hbase_wf : ∀ (v : Nat) (hv : v < baseAndGates.length),
      match baseAndGates[v] with
      | .and a b => a < v ∧ b < v
      | .or a b => a < v ∧ b < v
      | _ => True := by
    intro v hv
    by_cases hlt : v < litGates.length
    · rw [List.getElem_append_left hlt]
      cases v with
      | zero => trivial
      | succ v' => simp [litGates]
    · have hidx : v - litGates.length < flatPairs.length := by
        simp only [baseAndGates, List.length_append, andGates, List.length_map] at hv; omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      simp only [andGates, List.getElem_map]
      have hx : 1 + (@xVar nx ny (flatPairs[v - litGates.length]'hidx).1).val < litGates.length := by
        have h1 : 1 + (@xVar nx ny (flatPairs[v - litGates.length]'hidx).1).val < 1 + (nx + ny) :=
          Nat.add_lt_add_left (@xVar nx ny _).isLt 1
        omega
      have hy : 1 + (@yVar nx ny (flatPairs[v - litGates.length]'hidx).2).val < litGates.length := by
        have h1 : 1 + (@yVar nx ny (flatPairs[v - litGates.length]'hidx).2).val < 1 + (nx + ny) :=
          Nat.add_lt_add_left (@yVar nx ny _).isLt 1
        omega
      omega
  have hbase_cd_lit : ∀ u : Fin (nx + ny),
      gateConjDepthAux baseAndGates (1 + u.val) = 0 := by
    intro u
    have hu_lt : 1 + u.val < litGates.length := by omega
    have hu_lt' : 1 + u.val < baseAndGates.length := by simp [baseAndGates]; omega
    rw [gateConjDepthAux, List.getElem?_eq_getElem hu_lt', List.getElem_append_left hu_lt]
    simp [litGates, Nat.add_comm]
  have hbase_cd : ∀ v < baseAndGates.length, gateConjDepthAux baseAndGates v ≤ 1 := by
    intro v hv
    by_cases hlt : v < litGates.length
    · rw [gateConjDepthAux, List.getElem?_eq_getElem hv, List.getElem_append_left hlt]
      cases v with
      | zero => simp [litGates]
      | succ v' => simp [litGates]
    · have hidx : v - litGates.length < flatPairs.length := by
        simp only [baseAndGates, List.length_append, andGates, List.length_map] at hv; omega
      have ha_lt : 1 + (@xVar nx ny (flatPairs[v - litGates.length]'hidx).1).val < litGates.length := by
        have h1 : 1 + (@xVar nx ny (flatPairs[v - litGates.length]'hidx).1).val < 1 + (nx + ny) :=
          Nat.add_lt_add_left (@xVar nx ny _).isLt 1
        omega
      have hb_lt : 1 + (@yVar nx ny (flatPairs[v - litGates.length]'hidx).2).val < litGates.length := by
        have h1 : 1 + (@yVar nx ny (flatPairs[v - litGates.length]'hidx).2).val < 1 + (nx + ny) :=
          Nat.add_lt_add_left (@yVar nx ny _).isLt 1
        omega
      have ha_v : 1 + (@xVar nx ny (flatPairs[v - litGates.length]'hidx).1).val < v := by omega
      have hb_v : 1 + (@yVar nx ny (flatPairs[v - litGates.length]'hidx).2).val < v := by omega
      rw [gateConjDepthAux, List.getElem?_eq_getElem hv, List.getElem_append_right (Nat.le_of_not_lt hlt)]
      simp only [andGates, List.getElem_map, ha_v, hb_v, and_self, ↓reduceDIte]
      rw [hbase_cd_lit (@xVar nx ny (flatPairs[v - litGates.length]'hidx).1),
        hbase_cd_lit (@yVar nx ny (flatPairs[v - litGates.length]'hidx).2)]
      simp
  have hc_lt : 0 < baseAndGates.length := by simp [baseAndGates, litGates]
  have hcf : ∀ α, evalGateAux baseAndGates α 0 = false := by
    intro α; rw [evalGateAux_eq]; simp [baseAndGates, litGates]
  have hbase_eval_lit : ∀ α (u : Fin (nx + ny)),
      evalGateAux baseAndGates α (1 + u.val) = α u := by
    intro α u
    have hu_lt : 1 + u.val < litGates.length := by rw [hlit_len]; omega
    have hu_lt' : 1 + u.val < baseAndGates.length := by simp [baseAndGates]; omega
    rw [evalGateAux_eq, List.getElem?_eq_getElem hu_lt', List.getElem_append_left hu_lt]
    simp [litGates, Nat.add_comm]
  have hbase_eval_and : ∀ α (idx : Nat) (hidx : idx < flatPairs.length),
      evalGateAux baseAndGates α (baseLen + idx) =
        (α (@xVar nx ny flatPairs[idx].1) && α (@yVar nx ny flatPairs[idx].2)) := by
    intro α idx hidx
    have hv_lt : litGates.length + idx < baseAndGates.length := by
      simp [baseAndGates, andGates, hidx]
    have ha_lt : 1 + (@xVar nx ny flatPairs[idx].1).val < litGates.length := by
      rw [hlit_len]; exact Nat.add_lt_add_left (@xVar nx ny _).isLt 1
    have hb_lt : 1 + (@yVar nx ny flatPairs[idx].2).val < litGates.length := by
      rw [hlit_len]; exact Nat.add_lt_add_left (@yVar nx ny _).isLt 1
    have ha_v : 1 + (@xVar nx ny flatPairs[idx].1).val < litGates.length + idx := by omega
    have hb_v : 1 + (@yVar nx ny flatPairs[idx].2).val < litGates.length + idx := by omega
    change evalGateAux baseAndGates α (litGates.length + idx) = _
    rw [evalGateAux_eq, List.getElem?_eq_getElem hv_lt,
      List.getElem_append_right (Nat.le_add_right litGates.length idx)]
    simp only [Nat.add_sub_cancel_left, andGates, List.getElem_map, ha_v, hb_v, and_self, ↓reduceIte]
    rw [hbase_eval_lit α (@xVar nx ny flatPairs[idx].1), hbase_eval_lit α (@yVar nx ny flatPairs[idx].2)]
  have hout_spec := buildAllOutputs_spec 0 baseAndGates outSlices hc_lt hcf
    (fun v hv => by have h := hbase_wf v hv; cases hg : baseAndGates[v] <;> rw [hg] at h <;> exact h) hbase_cd
    (fun ws hws w hw => by
      obtain ⟨_, hlt⟩ := sliceIndices_bound baseLen pairLists ws hws w hw
      simp only [baseAndGates, List.length_append, andGates, List.length_map]
      exact hlt)
  rcases hout_spec with ⟨⟨extra, heq_gates, hor_extra, hlen_extra⟩, houts_ev, hwf_all, hcd_all⟩
  set finalGates := (buildAllOutputs 0 baseAndGates outSlices).1
  set finalOuts := (buildAllOutputs 0 baseAndGates outSlices).2
  have hfinalOuts_len : finalOuts.length = l := by
    rw [buildAllOutputs_out_length, sliceIndices_length]; simp [pairLists, outLists]
  let C : NormCircuit (nx + ny) l :=
    { gates := finalGates
      outGate := fun o => finalOuts[o.val]'(by rw [hfinalOuts_len]; exact o.isLt) }
  have hflat_len : flatPairs.length = F.totalPrimeImplicants := by
    unfold flatPairs pairLists outLists BilinearForm.totalPrimeImplicants
    rw [List.length_flatten, List.map_map]
    simp only [Function.comp_def, Finset.length_toList]
    rw [← Fin.sum_univ_def]
  have hwf_C : C.WellFormed := by
    refine ⟨fun o => ?_, hwf_all⟩
    have ho : o.val < outSlices.length := by rw [sliceIndices_length]; simp [pairLists, outLists]
    exact (houts_ev o.val ho).1
  have hmono_C : C.IsMonotone := by
    intro g hg
    change g ∈ finalGates at hg
    rw [heq_gates] at hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · simp only [litGates, List.mem_cons, List.mem_map] at hg
        rcases hg with rfl | ⟨v, _, rfl⟩ <;> rfl
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg
        rfl
    · have hor := hor_extra g hg
      cases g <;> simp [NormGate.isOr] at hor
      rfl
  have hcomp_C : C.ComputesForm F := by
    intro o α
    unfold NormCircuit.evalOut NormCircuit.evalGate BilinearForm.eval
    have ho_sl : o.val < outSlices.length := by rw [sliceIndices_length]; simp [pairLists, outLists]
    have ho_pl : o.val < pairLists.length := by simp [pairLists, outLists]
    have hev := (houts_ev o.val ho_sl).2 α
    change evalGateAux finalGates α (finalOuts[o.val]'(by rw [hfinalOuts_len]; exact o.isLt)) = _
    rw [hev]
    apply decide_eq_decide.mpr
    have hpl_o : pairLists[o.val]'ho_pl = (F.pairs o).toList := by
      simp [pairLists, outLists]
    constructor
    · rintro ⟨w, hw, hevw⟩
      obtain ⟨idx, hidx, rfl, hmem⟩ := sliceIndices_mem_to_pair baseLen pairLists o.val ho_pl w hw
      rw [hpl_o, Finset.mem_toList] at hmem
      rw [hbase_eval_and α idx hidx, Bool.and_eq_true] at hevw
      exact ⟨flatPairs[idx], hmem, hevw.1, hevw.2⟩
    · rintro ⟨p, hp, hx, hy⟩
      have hp_mem : p ∈ pairLists[o.val]'ho_pl := by rw [hpl_o, Finset.mem_toList]; exact hp
      obtain ⟨m, hm, hpm⟩ := List.getElem_of_mem hp_mem
      obtain ⟨idx, hidx, hmem_sl, hfeq⟩ := sliceIndices_get baseLen pairLists o.val ho_pl m hm
      refine ⟨baseLen + idx, hmem_sl, ?_⟩
      rw [hbase_eval_and α idx hidx, hfeq, hpm, hx, hy]; rfl
  have hcd_C : C.conjDepth ≤ 1 := by
    apply Finset.sup_le
    intro v hv
    exact hcd_all v (Finset.mem_range.mp hv)
  have hand_C : C.andGateCount = F.totalPrimeImplicants := by
    unfold NormCircuit.andGateCount
    change (finalGates.filter NormGate.isAnd).length = F.totalPrimeImplicants
    rw [heq_gates, List.filter_append, List.filter_append, List.length_append, List.length_append]
    have h1 : (litGates.filter NormGate.isAnd).length = 0 := by
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      · intro g hg
        simp only [litGates, List.mem_cons, List.mem_map] at hg
        rcases hg with rfl | ⟨_, _, rfl⟩ <;> simp [NormGate.isAnd]
    have h2 : (andGates.filter NormGate.isAnd).length = flatPairs.length := by
      rw [List.filter_eq_self.mpr]
      · simp [andGates]
      · intro g hg
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
        rfl
    have h3 : (extra.filter NormGate.isAnd).length = 0 := by
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      · intro g hg
        have hor := hor_extra g hg
        cases g <;> simp [NormGate.isOr] at hor
        simp [NormGate.isAnd]
    omega
  have hor_C : C.orGateCount = ∑ o : Fin l, ((F.pairs o).card - 1) := by
    unfold NormCircuit.orGateCount
    change (finalGates.filter NormGate.isOr).length = _
    rw [heq_gates, List.filter_append, List.filter_append, List.length_append, List.length_append]
    have h1 : (litGates.filter NormGate.isOr).length = 0 := by
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      · intro g hg
        simp only [litGates, List.mem_cons, List.mem_map] at hg
        rcases hg with rfl | ⟨_, _, rfl⟩ <;> simp [NormGate.isOr]
    have h2 : (andGates.filter NormGate.isOr).length = 0 := by
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      · intro g hg
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
        simp [NormGate.isOr]
    have h3 : (extra.filter NormGate.isOr).length = extra.length := by
      rw [List.filter_eq_self.mpr hor_extra]
    rw [h1, h2, h3, hlen_extra, sliceIndices_item_len]
    simp only [pairLists, outLists, List.map_map, Function.comp_def, Finset.length_toList,
      Nat.zero_add]
    rw [← Fin.sum_univ_def]
  have hor_ne : (∀ o : Fin l, (F.pairs o).Nonempty) → C.orGateCount + l = F.totalPrimeImplicants := by
    intro hne
    rw [hor_C]
    unfold BilinearForm.totalPrimeImplicants
    calc (∑ o : Fin l, ((F.pairs o).card - 1)) + l
        = (∑ o : Fin l, ((F.pairs o).card - 1)) + ∑ _o : Fin l, 1 := by simp
      _ = ∑ o : Fin l, (((F.pairs o).card - 1) + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ o : Fin l, (F.pairs o).card := by
          refine Finset.sum_congr rfl fun o _ => ?_
          have hpos : 1 ≤ (F.pairs o).card := Finset.Nonempty.card_pos (hne o)
          omega
  exact ⟨hp_le, C, hwf_C, hmono_C, hcomp_C, hcd_C, hand_C, hor_C, hor_ne⟩

/-! ## Section 5: Section 3 Lemmata (`Lemma 2` and Finite Rational `Lemma 3`) -/

/-- A positive subset `S : Finset (Fin n)` is a monotone prime implicant of Boolean function `f`
iff `f` is `true` whenever all variables in `S` are `true`, and `f` is `false` on the minimal
indicator assignment of every strict subset `S.erase u` (`u ∈ S`). -/
def IsPosPrimeImplicant {n : Nat} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : Prop :=
  (∀ α : Fin n → Bool, (∀ v ∈ S, α v = true) → f α = true) ∧
  (∀ u ∈ S, f (fun v => decide (v ∈ S.erase u)) = false)

/-- Every pair `(i, j) ∈ F.pairs o` of a bilinear form gives a `2`-variable positive prime
implicant `{xVar i, yVar j}` of `F.eval o`. -/
theorem bilinearForm_pair_isPosPrimeImplicant {nx ny l : Nat} (F : BilinearForm nx ny l)
    (o : Fin l) {i : Fin nx} {j : Fin ny} (hp : (i, j) ∈ F.pairs o) :
    IsPosPrimeImplicant (F.eval o) {xVar i, yVar j} := by
  refine ⟨fun α hα => ?_, fun u hu => ?_⟩
  · unfold BilinearForm.eval
    exact decide_eq_true ⟨(i, j), hp, hα (xVar i) (by simp), hα (yVar j) (by simp)⟩
  · unfold BilinearForm.eval
    rw [decide_eq_false_iff_not]
    rintro ⟨p, _, hx, hy⟩
    have hx' : xVar p.1 ∈ ({xVar i, yVar j} : Finset (Fin (nx + ny))).erase u :=
      of_decide_eq_true hx
    have hy' : yVar p.2 ∈ ({xVar i, yVar j} : Finset (Fin (nx + ny))).erase u :=
      of_decide_eq_true hy
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · have hmem := Finset.mem_erase.mp hx'
      rcases Finset.mem_insert.mp hmem.2 with heq | hmem2
      · exact hmem.1 heq
      · exact xVar_ne_yVar p.1 j (Finset.mem_singleton.mp hmem2)
    · have hu_eq : u = yVar j := Finset.mem_singleton.mp hu'
      subst hu_eq
      have hmem := Finset.mem_erase.mp hy'
      rcases Finset.mem_insert.mp hmem.2 with heq | hmem2
      · exact (xVar_ne_yVar i p.2) heq.symm
      · exact hmem.1 (Finset.mem_singleton.mp hmem2)

/-- **Lemma 2 (Lingas '18, Section 3):** If normalized circuit `C` computes `f` at gate `v`
and `S` is a positive prime implicant of `f`, then there exists a term `t ∈ C.termSet v` with
`t.hasZero = false` and a set `N` of negated variables disjoint from `S` such that
`t.lits = S.image Lit.mkPos ∪ N.image Lit.mkNeg`. -/
theorem lingas18_lemma2_monotone_prime_implicant {n l : Nat} {C : NormCircuit n l}
    (hwf : C.WellFormed) {v : Nat} (hv : v < C.gates.length)
    {S : Finset (Fin n)} (hpi : IsPosPrimeImplicant (C.evalGate · v) S) :
    ∃ t ∈ C.termSet v, ∃ N : Finset (Fin n),
      Disjoint S N ∧
      t.hasZero = false ∧
      t.lits = S.image Lit.mkPos ∪ N.image Lit.mkNeg := by
  let αS : Fin n → Bool := fun x => decide (x ∈ S)
  have hfS : C.evalGate αS v = true := hpi.1 αS fun x hx => decide_eq_true hx
  obtain ⟨t, ht_mem, ht_ev⟩ := (C.evalGate_eq_exists_termSet hwf αS hv).mp hfS
  obtain ⟨hnot0, hall⟩ := Term.eval_eq_true_iff.mp ht_ev
  let N : Finset (Fin n) := Finset.univ.filter fun x => Lit.mkNeg x ∈ t.lits
  have hdisj : Disjoint S N := by
    rw [Finset.disjoint_left]
    intro x hxS hxN
    have hneg : Lit.mkNeg x ∈ t.lits := (Finset.mem_filter.mp hxN).2
    have hev := hall (Lit.mkNeg x) hneg
    simp [Lit.eval_mkNeg, αS, hxS] at hev
  have hlits_eq : t.lits = S.image Lit.mkPos ∪ N.image Lit.mkNeg := by
    ext ℓ
    rcases ℓ with ⟨x, pos⟩
    cases pos
    · simp only [Finset.mem_union, Finset.mem_image, N, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro hℓ
        exact Or.inr ⟨x, hℓ, rfl⟩
      · rintro (⟨y, _, h⟩ | ⟨y, hy, h⟩)
        · exact Bool.noConfusion (congrArg Lit.pos h)
        · have : y = x := congrArg Lit.var h
          subst this; exact hy
    · simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · intro hℓ
        have hev := hall ⟨x, true⟩ hℓ
        have hxS : x ∈ S := of_decide_eq_true hev
        exact Or.inl ⟨x, hxS, rfl⟩
      · rintro (⟨y, hyS, h⟩ | ⟨y, _, h⟩)
        · have hyx : y = x := congrArg Lit.var h
          subst hyx
          by_contra hnot
          let α' : Fin n → Bool := fun z => decide (z ∈ S.erase y)
          have ht' : t.eval α' = true := by
            rw [Term.eval_eq_true_iff]
            refine ⟨hnot0, fun ℓ' hℓ' => ?_⟩
            rcases ℓ' with ⟨z, pos'⟩
            cases pos'
            · have hzN : z ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ'⟩
              have hz_notS : z ∉ S := Finset.disjoint_right.mp hdisj hzN
              simp [Lit.eval, α', hz_notS]
            · have hzS : z ∈ S := of_decide_eq_true (hall ⟨z, true⟩ hℓ')
              have hzy : z ≠ y := by
                intro heq; subst heq; exact hnot hℓ'
              simp [Lit.eval, α', Finset.mem_erase, hzy, hzS]
          have hf' : C.evalGate α' v = true :=
            (C.evalGate_eq_exists_termSet hwf α' hv).mpr ⟨t, ht_mem, ht'⟩
          have hf0 : C.evalGate α' v = false := hpi.2 y hyS
          rw [hf0] at hf'
          exact Bool.noConfusion hf'
        · exact Bool.noConfusion (congrArg Lit.pos h)
  exact ⟨t, ht_mem, N, hdisj, hnot0, hlits_eq⟩

/-- **Lemma 2 (Bilinear Specialization):** For any bilinear form `F` computed by `C` and any
`(i, j) ∈ F.pairs o`, there exists `t ∈ C.termSet (C.outGate o)` representing
`x_i ∧ y_j ∧ ⋀_{z ∈ N} ¬z` for some set `N` disjoint from `{xVar i, yVar j}`. -/
theorem lingas18_lemma2_bilinear {nx ny l : Nat} {C : NormCircuit (nx + ny) l}
    (hwf : C.WellFormed) {F : BilinearForm nx ny l} (hc : C.ComputesForm F)
    (o : Fin l) {i : Fin nx} {j : Fin ny} (hp : (i, j) ∈ F.pairs o) :
    ∃ t ∈ C.termSet (C.outGate o), ∃ N : Finset (Fin (nx + ny)),
      Disjoint ({xVar i, yVar j} : Finset (Fin (nx + ny))) N ∧
      t.hasZero = false ∧
      t.lits = ({xVar i, yVar j} : Finset (Fin (nx + ny))).image Lit.mkPos ∪ N.image Lit.mkNeg := by
  have hpi : IsPosPrimeImplicant (C.evalGate · (C.outGate o)) {xVar i, yVar j} := by
    have heq : (fun α => C.evalGate α (C.outGate o)) = F.eval o := funext fun α => hc o α
    rw [heq]
    exact bilinearForm_pair_isPosPrimeImplicant F o hp
  exact lingas18_lemma2_monotone_prime_implicant hwf (hwf.1 o) hpi

/-- Product weight over `Z : Finset (Fin n)` setting each variable to `0` independently with
rational probability `1 - β` (keeping it alive with probability `β`). -/
def zeroProb {n : Nat} (β : ℚ) (Z : Finset (Fin n)) : ℚ :=
  ∏ v : Fin n, if v ∈ Z then (1 - β) else β

/-- `zeroProb β Z ≥ 0` whenever `0 ≤ β ≤ 1`. -/
theorem zeroProb_nonneg {n : Nat} {β : ℚ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (Z : Finset (Fin n)) :
    0 ≤ zeroProb β Z := by
  apply Finset.prod_nonneg
  intro v _
  split <;> linarith

/-- General factored-product sum over all subsets `Z ⊆ S`:
`∑ Z ∈ S.powerset, ∏ v ∈ S, (if v ∈ Z then f v else g v) = ∏ v ∈ S, (f v + g v)`. -/
theorem sum_powerset_prod_ite {n : Nat} (f g : Fin n → ℚ) :
    ∀ (S : Finset (Fin n)),
      ∑ Z ∈ S.powerset, (∏ v ∈ S, if v ∈ Z then f v else g v) = ∏ v ∈ S, (f v + g v) := by
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert ha]
      · have h1 : ∑ Z ∈ s.powerset, ∏ v ∈ insert a s, (if v ∈ Z then f v else g v) =
            g a * ∑ Z ∈ s.powerset, ∏ v ∈ s, (if v ∈ Z then f v else g v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Z hZ => ?_
          rw [Finset.prod_insert ha]
          have haZ : a ∉ Z := fun h => ha (Finset.mem_powerset.mp hZ h)
          simp [haZ]
        have h2 : ∑ Z ∈ s.powerset.image (insert a),
            ∏ v ∈ insert a s, (if v ∈ Z then f v else g v) =
            f a * ∑ Z ∈ s.powerset, ∏ v ∈ s, (if v ∈ Z then f v else g v) := by
          rw [Finset.sum_image, Finset.mul_sum]
          · refine Finset.sum_congr rfl fun Z hZ => ?_
            rw [Finset.prod_insert ha]
            have hmem : a ∈ insert a Z := Finset.mem_insert_self a Z
            simp only [hmem, ↓reduceIte]
            congr 1
            refine Finset.prod_congr rfl fun v hv => ?_
            have hva : v ≠ a := fun h => ha (h ▸ hv)
            simp [Finset.mem_insert, hva]
          · intro Z₁ hZ₁ Z₂ hZ₂ heq
            have ha₁ : a ∉ Z₁ := fun h => ha (Finset.mem_powerset.mp hZ₁ h)
            have ha₂ : a ∉ Z₂ := fun h => ha (Finset.mem_powerset.mp hZ₂ h)
            have := congrArg (fun T => T.erase a) heq
            simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
        rw [h1, h2, ih]
        ring
      · rw [Finset.disjoint_left]
        intro Z hZ₁ hZ₂
        obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hZ₂
        exact ha (Finset.mem_powerset.mp hZ₁ (Finset.mem_insert_self a W))

/-- Total weight `∑ Z : Finset (Fin n), zeroProb β Z = 1`. -/
theorem sum_zeroProb_eq_one {n : Nat} (β : ℚ) :
    ∑ Z : Finset (Fin n), zeroProb β Z = 1 := by
  have hpow : (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset := by
    ext Z; simp
  change ∑ Z ∈ (Finset.univ : Finset (Finset (Fin n))), _ = 1
  rw [hpow]
  unfold zeroProb
  rw [sum_powerset_prod_ite]
  simp

/-- Exact probability of keeping every variable in `A` alive (`Disjoint A Z`) and zeroing every
variable in `B` (`B ⊆ Z`) when `A` and `B` are disjoint: equals `β ^ A.card * (1 - β) ^ B.card`. -/
theorem sum_zeroProb_event {n : Nat} (β : ℚ) {A B : Finset (Fin n)} (hdisj : Disjoint A B) :
    ∑ Z ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun Z => Disjoint A Z ∧ B ⊆ Z),
      zeroProb β Z = β ^ A.card * (1 - β) ^ B.card := by
  let f : Fin n → ℚ := fun v => if v ∈ A then 0 else (1 - β)
  let g : Fin n → ℚ := fun v => if v ∈ B then 0 else β
  have hterm : ∀ Z : Finset (Fin n),
      (∏ v : Fin n, if v ∈ Z then f v else g v) =
        if Disjoint A Z ∧ B ⊆ Z then zeroProb β Z else 0 := by
    intro Z
    by_cases hcond : Disjoint A Z ∧ B ⊆ Z
    · rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
      unfold zeroProb
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases hv : v ∈ Z
      · have hna : v ∉ A := Finset.disjoint_right.mp hcond.1 hv
        simp [hv, f, hna]
      · have hnb : v ∉ B := fun hb => hv (hcond.2 hb)
        simp [hv, g, hnb]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hcond]
      rw [Finset.prod_eq_zero_iff]
      by_cases h1 : Disjoint A Z
      · have h2 : ¬ (B ⊆ Z) := fun hb => hcond ⟨h1, hb⟩
        rw [Finset.not_subset] at h2
        obtain ⟨v, hvB, hvZ⟩ := h2
        exact ⟨v, Finset.mem_univ _, by simp [hvZ, g, hvB]⟩
      · rw [Finset.not_disjoint_iff] at h1
        obtain ⟨v, hvA, hvZ⟩ := h1
        exact ⟨v, Finset.mem_univ _, by simp [hvZ, f, hvA]⟩
  have hsum_eq :
      ∑ Z ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun Z => Disjoint A Z ∧ B ⊆ Z),
        zeroProb β Z =
      ∑ Z ∈ (Finset.univ : Finset (Fin n)).powerset, ∏ v : Fin n, if v ∈ Z then f v else g v := by
    rw [Finset.sum_filter]
    have hpow : (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset := by
      ext Z; simp
    rw [← hpow]
    refine Finset.sum_congr rfl fun Z _ => (hterm Z).symm
  rw [hsum_eq, sum_powerset_prod_ite]
  have hprod_val : ∀ v : Fin n,
      f v + g v = (if v ∈ A then β else 1) * (if v ∈ B then (1 - β) else 1) := by
    intro v
    by_cases hvA : v ∈ A
    · have hvB : v ∉ B := Finset.disjoint_left.mp hdisj hvA
      simp [f, g, hvA, hvB]
    · by_cases hvB : v ∈ B
      · simp [f, g, hvA, hvB]
      · simp [f, g, hvA, hvB]
  calc ∏ v : Fin n, (f v + g v)
      = ∏ v : Fin n, ((if v ∈ A then β else 1) * (if v ∈ B then (1 - β) else 1)) :=
          Finset.prod_congr rfl fun v _ => hprod_val v
    _ = (∏ v : Fin n, if v ∈ A then β else 1) * (∏ v : Fin n, if v ∈ B then (1 - β) else 1) :=
          Finset.prod_mul_distrib
    _ = β ^ A.card * (1 - β) ^ B.card := by
          simp [Finset.prod_ite_mem]

/-- A positive subset `S : Finset (Fin n)` is represented by a single term at gate `v` iff
`termSet C v` contains `{ hasZero := false, lits := S.image Lit.mkPos }`. -/
def SingleTermRepSet {n l : Nat} (C : NormCircuit n l) (v : Nat) (S : Finset (Fin n)) : Prop :=
  ⟨false, S.image Lit.mkPos⟩ ∈ C.termSet v

/-- A prime implicant `(i, j)` is represented by a single term at gate `v` iff
`termSet C v` contains the exact positive bilinear term `{xVar i, yVar j}`. -/
def SingleTermRep {nx ny l : Nat} (C : NormCircuit (nx + ny) l) (v : Nat)
    (i : Fin nx) (j : Fin ny) : Prop :=
  SingleTermRepSet C v {xVar i, yVar j}

/-- Decidability of `SingleTermRepSet`. -/
instance {n l : Nat} (C : NormCircuit n l) (v : Nat) (S : Finset (Fin n)) :
    Decidable (SingleTermRepSet C v S) :=
  inferInstanceAs (Decidable (_ ∈ C.termSet v))

/-- Decidability of `SingleTermRep`. -/
instance {nx ny l : Nat} (C : NormCircuit (nx + ny) l) (v : Nat) (i : Fin nx) (j : Fin ny) :
    Decidable (SingleTermRep C v i j) :=
  inferInstanceAs (Decidable (SingleTermRepSet C v {xVar i, yVar j}))

/-- Semantic characterization of `SingleTermRep`: a term `t` satisfies `t.eval α = (α (xVar i) && α (yVar j))`
for every assignment `α` iff `t = ⟨false, ({xVar i, yVar j}).image Lit.mkPos⟩`. -/
theorem term_equiv_pair_iff {nx ny : Nat} (t : Term (nx + ny)) (i : Fin nx) (j : Fin ny) :
    (∀ α : Fin (nx + ny) → Bool, t.eval α = (α (xVar i) && α (yVar j))) ↔
      t = ⟨false, ({xVar i, yVar j} : Finset (Fin (nx + ny))).image Lit.mkPos⟩ := by
  constructor
  · intro heq
    let αAll : Fin (nx + ny) → Bool := fun _ => true
    have hAll : t.eval αAll = true := by simpa [αAll] using heq αAll
    obtain ⟨hnot0, hallAll⟩ := Term.eval_eq_true_iff.mp hAll
    let αPair : Fin (nx + ny) → Bool := fun v => decide (v = xVar i ∨ v = yVar j)
    have hPair : t.eval αPair = true := by simpa [αPair] using heq αPair
    obtain ⟨_, hallPair⟩ := Term.eval_eq_true_iff.mp hPair
    have hlits : t.lits = ({xVar i, yVar j} : Finset (Fin (nx + ny))).image Lit.mkPos := by
      ext ℓ
      rcases ℓ with ⟨v, pos⟩
      cases pos
      · simp only [Finset.mem_image]
        constructor
        · intro hℓ
          have h := hallAll ⟨v, false⟩ hℓ
          simp [Lit.eval, αAll] at h
        · rintro ⟨w, _, h⟩
          exact Bool.noConfusion (congrArg Lit.pos h)
      · simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hℓ
          have h := hallPair ⟨v, true⟩ hℓ
          have hv : v = xVar i ∨ v = yVar j := of_decide_eq_true h
          exact ⟨v, hv, rfl⟩
        · rintro ⟨w, hw | hw, hmk⟩
          · have hv : v = xVar i := (congrArg Lit.var hmk).symm.trans hw
            subst hv
            by_contra hnot
            let αy : Fin (nx + ny) → Bool := fun u => decide (u = yVar j)
            have ht : t.eval αy = true := by
              rw [Term.eval_eq_true_iff]
              refine ⟨hnot0, fun ℓ' hℓ' => ?_⟩
              rcases ℓ' with ⟨u, pos'⟩
              cases pos'
              · have h := hallAll ⟨u, false⟩ hℓ'; simp [Lit.eval, αAll] at h
              · have hu : u = xVar i ∨ u = yVar j := of_decide_eq_true (hallPair ⟨u, true⟩ hℓ')
                rcases hu with rfl | rfl
                · exact False.elim (hnot hℓ')
                · simp [Lit.eval, αy]
            have hf : t.eval αy = false := by
              rw [heq αy]
              have hne : xVar i ≠ yVar j := xVar_ne_yVar i j
              simp [αy, hne]
            rw [ht] at hf; exact Bool.noConfusion hf
          · have hv : v = yVar j := (congrArg Lit.var hmk).symm.trans hw
            subst hv
            by_contra hnot
            let αx : Fin (nx + ny) → Bool := fun u => decide (u = xVar i)
            have ht : t.eval αx = true := by
              rw [Term.eval_eq_true_iff]
              refine ⟨hnot0, fun ℓ' hℓ' => ?_⟩
              rcases ℓ' with ⟨u, pos'⟩
              cases pos'
              · have h := hallAll ⟨u, false⟩ hℓ'; simp [Lit.eval, αAll] at h
              · have hu : u = xVar i ∨ u = yVar j := of_decide_eq_true (hallPair ⟨u, true⟩ hℓ')
                rcases hu with rfl | rfl
                · simp [Lit.eval, αx]
                · exact False.elim (hnot hℓ')
            have hf : t.eval αx = false := by
              rw [heq αx]
              have hne : yVar j ≠ xVar i := (xVar_ne_yVar i j).symm
              simp [αx, hne]
            rw [ht] at hf; exact Bool.noConfusion hf
    cases t
    simp only [Term.mk.injEq] at hnot0 hlits ⊢
    exact ⟨hnot0, hlits⟩
  · rintro rfl α
    cases hx : α (xVar i) <;> cases hy : α (yVar j) <;>
      simp [Term.eval, Lit.eval_mkPos, hx, hy]

/-- When `t` has `hasZero = false` and `lits = S.image mkPos ∪ N.image mkNeg`,
zeroing any `Z` with `Disjoint S Z` and `N ⊆ Z` transforms `t` into `⟨false, S.image mkPos⟩`. -/
theorem term_zeroVars_eq_pos_of_event {n : Nat} {t : Term n} {S N Z : Finset (Fin n)}
    (hnot0 : t.hasZero = false)
    (hlits : t.lits = S.image Lit.mkPos ∪ N.image Lit.mkNeg)
    (hdisjSZ : Disjoint S Z) (hNZ : N ⊆ Z) :
    t.zeroVars Z = ⟨false, S.image Lit.mkPos⟩ := by
  ext1
  · simp only [Term.zeroVars, hnot0, Bool.false_or, decide_eq_false_iff_not]
    rintro ⟨v, hvZ, hp⟩
    rw [hlits, Finset.mem_union] at hp
    rcases hp with hp | hp
    · obtain ⟨w, hwS, hmk⟩ := Finset.mem_image.mp hp
      have : w = v := congrArg Lit.var hmk
      subst this
      exact Finset.disjoint_left.mp hdisjSZ hwS hvZ
    · obtain ⟨_, _, hmk⟩ := Finset.mem_image.mp hp
      exact Bool.noConfusion (congrArg Lit.pos hmk)
  · ext ℓ
    simp only [Term.zeroVars, Finset.mem_filter, hlits, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨(⟨w, hwS, rfl⟩ | ⟨w, hwN, rfl⟩), hnotZ⟩
      · exact ⟨w, hwS, rfl⟩
      · exact False.elim (of_decide_eq_true hnotZ (hNZ hwN))
    · rintro ⟨w, hwS, rfl⟩
      refine ⟨Or.inl ⟨w, hwS, rfl⟩, decide_eq_true ?_⟩
      exact Finset.disjoint_left.mp hdisjSZ hwS

/-- Finite probabilistic averaging lemma: if `∑ Z, w Z = 1`, `w Z ≥ 0`, and
`∑ Z, w Z * (f Z : ℚ) ≥ M`, then there exists `Z` with `(f Z : ℚ) ≥ M`. -/
theorem exists_ge_of_weighted_sum_ge {α : Type} [Fintype α]
    (w : α → ℚ) (f : α → Nat) (M : ℚ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (hsum : M ≤ ∑ a, w a * (f a : ℚ)) :
    ∃ a : α, M ≤ (f a : ℚ) := by
  by_contra hnot
  push Not at hnot
  have hlt : ∑ a, w a * (f a : ℚ) < ∑ a, w a * M := by
    have hle : ∀ a ∈ (Finset.univ : Finset α), w a * (f a : ℚ) ≤ w a * M :=
      fun a _ => mul_le_mul_of_nonneg_left (le_of_lt (hnot a)) (hw0 a)
    have hex : ∃ a ∈ (Finset.univ : Finset α), w a * (f a : ℚ) < w a * M := by
      by_contra hno
      push Not at hno
      have hzero : ∀ a : α, w a = 0 := by
        intro a
        have h1 := hno a (Finset.mem_univ a)
        have h2 := hnot a
        have h3 := hw0 a
        rcases eq_or_lt_of_le h3 with h3' | h3'
        · exact h3'.symm
        · exact False.elim (not_lt_of_ge h1 (mul_lt_mul_of_pos_left h2 h3'))
      have hsum0 : ∑ a : α, w a = 0 := Finset.sum_eq_zero fun a _ => hzero a
      linarith
    exact Finset.sum_lt_sum hle hex
  rw [← Finset.sum_mul, hw1, one_mul] at hlt
  linarith

/-- **Lemma 3 (General Monotone Form, Lingas '18, Section 3):**
Let `C` be a well-formed normalized Boolean circuit on `n` variables with `l` outputs, where
every output term contains at most `k` distinct literals. Let `P` be a finite set of tagged
positive prime implicants `(o, S)` of the output functions of `C`, each with `S.card = q`.
Then for any rational `0 < β < 1`, there exists `Z : Finset (Fin n)` such that the count of
`(o, S) ∈ P` satisfying `Disjoint S Z` and `SingleTermRepSet (C.zeroVars Z) (C.outGate o) S`
is at least `(P.card : ℚ) * β ^ q * (1 - β) ^ (k - q)`. -/
theorem lingas18_lemma3_zero_restriction {n l k q : Nat} {C : NormCircuit n l}
    (hwf : C.WellFormed)
    (hk : ∀ (o : Fin l), ∀ t ∈ C.termSet (C.outGate o), t.lits.card ≤ k)
    (P : Finset (Fin l × Finset (Fin n)))
    (hP_pi : ∀ x ∈ P, IsPosPrimeImplicant (C.evalGate · (C.outGate x.1)) x.2)
    (hP_card : ∀ x ∈ P, x.2.card = q)
    {β : ℚ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∃ Z : Finset (Fin n),
      (P.card : ℚ) * β ^ q * (1 - β) ^ (k - q) ≤
        ((P.filter fun x => Disjoint x.2 Z ∧ SingleTermRepSet (C.zeroVars Z) (C.outGate x.1) x.2).card : ℚ) := by
  classical
  -- Choose a witness term `t_x` and negated variable set `N_x` for each `x ∈ P` via Lemma 2.
  have hwit : ∀ x ∈ P, ∃ N : Finset (Fin n),
      Disjoint x.2 N ∧ N.card ≤ k - q ∧
      ∀ Z : Finset (Fin n), Disjoint x.2 Z → N ⊆ Z →
        SingleTermRepSet (C.zeroVars Z) (C.outGate x.1) x.2 := by
    intro x hx
    obtain ⟨t, ht_mem, N, hdisj, hnot0, hlits⟩ :=
      lingas18_lemma2_monotone_prime_implicant hwf (hwf.1 x.1) (hP_pi x hx)
    have hdisj_img : Disjoint (x.2.image Lit.mkPos) (N.image Lit.mkNeg) := by
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, hmk⟩ := Finset.mem_image.mp h2
      exact Bool.noConfusion (congrArg Lit.pos hmk)
    have hcard_lits : t.lits.card = x.2.card + N.card := by
      rw [hlits, Finset.card_union_of_disjoint hdisj_img,
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Lit.var h),
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Lit.var h)]
    have htk : t.lits.card ≤ k := hk x.1 t ht_mem
    have hq : x.2.card = q := hP_card x hx
    have hNle : N.card ≤ k - q := by omega
    refine ⟨N, hdisj, hNle, fun Z hSZ hNZ => ?_⟩
    unfold SingleTermRepSet
    rw [C.termSet_zeroVars hwf Z (hwf.1 x.1)]
    refine Finset.mem_image.mpr ⟨t, ht_mem, ?_⟩
    exact term_zeroVars_eq_pos_of_event hnot0 hlits hSZ hNZ
  let NOf : Fin l × Finset (Fin n) → Finset (Fin n) := fun x =>
    if hx : x ∈ P then (hwit x hx).choose else ∅
  let goodCount : Finset (Fin n) → Nat := fun Z =>
    (P.filter fun x => Disjoint x.2 Z ∧ SingleTermRepSet (C.zeroVars Z) (C.outGate x.1) x.2).card
  have havg : (P.card : ℚ) * β ^ q * (1 - β) ^ (k - q) ≤
      ∑ Z : Finset (Fin n), zeroProb β Z * (goodCount Z : ℚ) := by
    have hstep1 :
        ∑ Z : Finset (Fin n), zeroProb β Z * (goodCount Z : ℚ) =
        ∑ x ∈ P, ∑ Z ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun Z => Disjoint x.2 Z ∧ SingleTermRepSet (C.zeroVars Z) (C.outGate x.1) x.2),
          zeroProb β Z := by
      trans ∑ Z : Finset (Fin n),
          ∑ x ∈ P, (if Disjoint x.2 Z ∧ SingleTermRepSet (C.zeroVars Z) (C.outGate x.1) x.2
            then zeroProb β Z else 0)
      · refine Finset.sum_congr rfl fun Z _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_filter]
    rw [hstep1]
    have h1sub0 : 0 ≤ 1 - β := by linarith
    have h1sub1 : 1 - β ≤ 1 := by linarith
    have hper : ∀ x ∈ P,
        β ^ q * (1 - β) ^ (k - q) ≤
        ∑ Z ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun Z => Disjoint x.2 Z ∧ SingleTermRepSet (C.zeroVars Z) (C.outGate x.1) x.2),
          zeroProb β Z := by
      intro x hx
      have hspec := (hwit x hx).choose_spec
      have hN : NOf x = (hwit x hx).choose := by simp only [NOf, hx, ↓reduceDIte]
      have hsub :
          (Finset.univ : Finset (Finset (Fin n))).filter (fun Z => Disjoint x.2 Z ∧ NOf x ⊆ Z) ⊆
          (Finset.univ : Finset (Finset (Fin n))).filter
            (fun Z => Disjoint x.2 Z ∧ SingleTermRepSet (C.zeroVars Z) (C.outGate x.1) x.2) := by
        intro Z hZ
        obtain ⟨_, hSZ, hNZ⟩ := Finset.mem_filter.mp hZ
        rw [hN] at hNZ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSZ, hspec.2.2 Z hSZ hNZ⟩
      have hsum_le :
          ∑ Z ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun Z => Disjoint x.2 Z ∧ NOf x ⊆ Z),
            zeroProb β Z ≤
          ∑ Z ∈ (Finset.univ : Finset (Finset (Fin n))).filter
              (fun Z => Disjoint x.2 Z ∧ SingleTermRepSet (C.zeroVars Z) (C.outGate x.1) x.2),
            zeroProb β Z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun Z _ _ => zeroProb_nonneg hβ0 hβ1 Z
      have hev := sum_zeroProb_event β (A := x.2) (B := NOf x) (by rw [hN]; exact hspec.1)
      have hpow_le : (1 - β) ^ (k - q) ≤ (1 - β) ^ (NOf x).card :=
        pow_le_pow_of_le_one h1sub0 h1sub1 (by rw [hN]; exact hspec.2.1)
      have hmul_le : β ^ q * (1 - β) ^ (k - q) ≤ β ^ x.2.card * (1 - β) ^ (NOf x).card := by
        rw [hP_card x hx]
        exact mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hβ0 q)
      linarith
    calc (P.card : ℚ) * β ^ q * (1 - β) ^ (k - q)
        = ∑ _x ∈ P, (β ^ q * (1 - β) ^ (k - q)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ x ∈ P, ∑ Z ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun Z => Disjoint x.2 Z ∧ SingleTermRepSet (C.zeroVars Z) (C.outGate x.1) x.2),
            zeroProb β Z := Finset.sum_le_sum hper
  exact exists_ge_of_weighted_sum_ge (zeroProb β) goodCount
    ((P.card : ℚ) * β ^ q * (1 - β) ^ (k - q))
    (zeroProb_nonneg hβ0 hβ1) (sum_zeroProb_eq_one β) havg

/-- Tagged surviving prime implicants of `F` represented by a single output term in `C`. -/
def singleTermOutputPairs {nx ny l : Nat} (C : NormCircuit (nx + ny) l)
    (F : BilinearForm nx ny l) : Finset (Fin l × (Fin nx × Fin ny)) :=
  F.allTaggedPairs.filter fun x => SingleTermRep C (C.outGate x.1) x.2.1 x.2.2

/-- **Lemma 3 (Bilinear Specialization, `q = 2`, Lingas '18):**
For any normalized circuit `C` computing a bilinear form `F` with `p = F.totalPrimeImplicants`
whose output terms have at most `k` distinct literals, and any rational `0 ≤ β ≤ 1`,
there exists a subset `Z` of variables such that in `C.zeroVars Z` (computing `F.zeroVars Z`),
at least `p * β ^ 2 * (1 - β) ^ (k - 2)` prime implicants of `F.zeroVars Z` are represented
by single output terms. -/
theorem lingas18_lemma3_bilinear {nx ny l k : Nat} {C : NormCircuit (nx + ny) l}
    (hwf : C.WellFormed) {F : BilinearForm nx ny l} (hc : C.ComputesForm F)
    (hk : ∀ o : Fin l, ∀ t ∈ C.termSet (C.outGate o), t.lits.card ≤ k)
    {β : ℚ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∃ Z : Finset (Fin (nx + ny)),
      (F.totalPrimeImplicants : ℚ) * β ^ 2 * (1 - β) ^ (k - 2) ≤
        ((singleTermOutputPairs (C.zeroVars Z) (F.zeroVars Z)).card : ℚ) := by
  let tagMap : Fin l × (Fin nx × Fin ny) → Fin l × Finset (Fin (nx + ny)) :=
    fun x => (x.1, {xVar x.2.1, yVar x.2.2})
  have htag_inj : Function.Injective tagMap := by
    rintro ⟨o₁, i₁, j₁⟩ ⟨o₂, i₂, j₂⟩ heq
    have ho : o₁ = o₂ := (Prod.mk.inj heq).1
    have hs : ({xVar i₁, yVar j₁} : Finset (Fin (nx + ny))) = {xVar i₂, yVar j₂} :=
      (Prod.mk.inj heq).2
    have hi_mem : xVar i₁ ∈ ({xVar i₂, yVar j₂} : Finset (Fin (nx + ny))) := by
      rw [← hs]; simp
    have hi : i₁ = i₂ := by
      rcases Finset.mem_insert.mp hi_mem with h | h
      · exact xVar_injective h
      · exact False.elim (xVar_ne_yVar i₁ j₂ (Finset.mem_singleton.mp h))
    have hj_mem : yVar j₁ ∈ ({xVar i₂, yVar j₂} : Finset (Fin (nx + ny))) := by
      rw [← hs]; simp
    have hj : j₁ = j₂ := by
      rcases Finset.mem_insert.mp hj_mem with h | h
      · exact False.elim (xVar_ne_yVar i₂ j₁ h.symm)
      · exact yVar_injective (Finset.mem_singleton.mp h)
    subst ho hi hj; rfl
  let P : Finset (Fin l × Finset (Fin (nx + ny))) := F.allTaggedPairs.image tagMap
  have hP_card_eq : P.card = F.totalPrimeImplicants := by
    rw [Finset.card_image_of_injective _ htag_inj, F.card_allTaggedPairs]
  have hP_pi : ∀ y ∈ P, IsPosPrimeImplicant (C.evalGate · (C.outGate y.1)) y.2 := by
    intro y hy
    obtain ⟨⟨o, i, j⟩, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨o', _, hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hx'
    have ho : o' = o := (Prod.mk.inj heq).1
    have hp_eq : p = (i, j) := (Prod.mk.inj heq).2
    subst ho; subst hp_eq
    have hev : (fun α => C.evalGate α (C.outGate o')) = F.eval o' := funext fun α => hc o' α
    rw [hev]
    exact bilinearForm_pair_isPosPrimeImplicant F o' hp
  have hP_sz : ∀ y ∈ P, y.2.card = 2 := by
    intro y hy
    obtain ⟨⟨o, i, j⟩, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.card_pair (xVar_ne_yVar i j)
  obtain ⟨Z, hZ⟩ := lingas18_lemma3_zero_restriction hwf hk P hP_pi hP_sz hβ0 hβ1
  refine ⟨Z, ?_⟩
  rw [hP_card_eq] at hZ
  have hsub_img :
      (P.filter fun y => Disjoint y.2 Z ∧ SingleTermRepSet (C.zeroVars Z) (C.outGate y.1) y.2) ⊆
      (singleTermOutputPairs (C.zeroVars Z) (F.zeroVars Z)).image tagMap := by
    intro y hy
    obtain ⟨hyP, hdisj, hrep⟩ := Finset.mem_filter.mp hy
    obtain ⟨⟨o, i, j⟩, hx_mem, rfl⟩ := Finset.mem_image.mp hyP
    obtain ⟨o', _, hx'⟩ := Finset.mem_biUnion.mp hx_mem
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hx'
    have ho : o' = o := (Prod.mk.inj heq).1
    have hp_eq : p = (i, j) := (Prod.mk.inj heq).2
    subst ho; subst hp_eq
    dsimp only [tagMap] at hdisj hrep
    have hnx : xVar i ∉ Z := Finset.disjoint_left.mp hdisj (by simp)
    have hny : yVar j ∉ Z := Finset.disjoint_left.mp hdisj (by simp)
    refine Finset.mem_image.mpr ⟨(o', (i, j)), ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, hrep⟩
    refine Finset.mem_biUnion.mpr ⟨o', Finset.mem_univ _, Finset.mem_image.mpr ⟨(i, j), ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨hp, decide_eq_true ⟨hnx, hny⟩⟩
  have hcard_le :
      (P.filter fun y => Disjoint y.2 Z ∧ SingleTermRepSet (C.zeroVars Z) (C.outGate y.1) y.2).card ≤
      (singleTermOutputPairs (C.zeroVars Z) (F.zeroVars Z)).card := by
    calc (P.filter fun y => Disjoint y.2 Z ∧ SingleTermRepSet (C.zeroVars Z) (C.outGate y.1) y.2).card
        ≤ ((singleTermOutputPairs (C.zeroVars Z) (F.zeroVars Z)).image tagMap).card :=
          Finset.card_le_card hsub_img
      _ = (singleTermOutputPairs (C.zeroVars Z) (F.zeroVars Z)).card :=
          Finset.card_image_of_injective _ htag_inj
  have hcard_q :
      ((P.filter fun y => Disjoint y.2 Z ∧ SingleTermRepSet (C.zeroVars Z) (C.outGate y.1) y.2).card : ℚ) ≤
      ((singleTermOutputPairs (C.zeroVars Z) (F.zeroVars Z)).card : ℚ) := by
    exact_mod_cast hcard_le
  exact le_trans hZ hcard_q

/-! ## Section 6: Explicit `[Lingas18-E1]` Refutation of Printed Syntactic `Lemma 6` -/

/-- The `1`-output semi-disjoint bilinear form `x_0 ∧ y_0` on `1 + 1` variables. -/
def e1BilinearForm : BilinearForm 1 1 1 :=
  { pairs := fun _ => {(⟨0, by decide⟩, ⟨0, by decide⟩)} }

/-- Explicit `11`-gate normalized Boolean circuit refuting printed syntactic `Lemma 6`:
- `0..3`: `x_0`, `y_0`, `¬x_0`, `¬y_0`
- `4`: `x_0 ∧ y_0`, `5`: `x_0 ∧ ¬y_0`, `6 (h_1)`: `(x_0 ∧ y_0) ∨ (x_0 ∧ ¬y_0) ≡ x_0`
- `7`: `y_0 ∧ x_0`, `8`: `y_0 ∧ ¬x_0`, `9 (h_2)`: `(y_0 ∧ x_0) ∨ (y_0 ∧ ¬x_0) ≡ y_0`
- `10 (g)`: `h_1 ∧ h_2 ≡ x_0 ∧ y_0` (output gate).
Every AND/OR gate is `1`-irreducible, `x_0 ∧ y_0 ∈ S_g` (`|S_g| = 1`), yet BOTH `T(h_1)` and
`T(h_2)` contain **zero** single-variable terms. -/
def e1CounterexampleCircuit : NormCircuit (1 + 1) 1 :=
  { gates :=
      [ .lit ⟨0, by decide⟩ true,   -- 0: x_0
        .lit ⟨1, by decide⟩ true,   -- 1: y_0
        .lit ⟨0, by decide⟩ false,  -- 2: ¬x_0
        .lit ⟨1, by decide⟩ false,  -- 3: ¬y_0
        .and 0 1,                   -- 4: x_0 ∧ y_0
        .and 0 3,                   -- 5: x_0 ∧ ¬y_0
        .or 4 5,                    -- 6 (h_1): (x_0 ∧ y_0) ∨ (x_0 ∧ ¬y_0)
        .and 1 0,                   -- 7: y_0 ∧ x_0
        .and 1 2,                   -- 8: y_0 ∧ ¬x_0
        .or 7 8,                    -- 9 (h_2): (y_0 ∧ x_0) ∨ (y_0 ∧ ¬x_0)
        .and 6 9 ]                  -- 10 (g): h_1 ∧ h_2
    outGate := fun _ => 10 }

/-- Predicate checking whether a term in `T(v)` represents a single positive variable `x_z`. -/
def HasSyntacticSingleVarTerm {n l : Nat} (C : NormCircuit n l) (v : Nat) : Prop :=
  ∃ z : Fin n, SingleTermRepSet C v {z}

/-- `e1CounterexampleCircuit` is well-formed. -/
theorem e1CounterexampleCircuit_wellFormed : e1CounterexampleCircuit.WellFormed := by
  refine ⟨fun o => by simp [e1CounterexampleCircuit], fun v hv => ?_⟩
  match v with
  | 0 | 1 | 2 | 3 => trivial
  | 4 | 5 | 6 | 7 | 8 | 9 | 10 => simp [e1CounterexampleCircuit]
  | v + 11 => simp [e1CounterexampleCircuit] at hv

/-- `e1BilinearForm` is semi-disjoint with `1` prime implicant. -/
theorem e1BilinearForm_isSemiDisjoint :
    e1BilinearForm.IsSemiDisjoint ∧ e1BilinearForm.totalPrimeImplicants = 1 := by
  refine ⟨⟨fun _ _ j₁ j₂ _ _ => Subsingleton.elim j₁ j₂,
    fun _ i₁ i₂ _ _ _ => Subsingleton.elim i₁ i₂,
    fun o₁ o₂ hne => False.elim (hne (Subsingleton.elim o₁ o₂))⟩, by decide⟩

/-- Helper decomposing any `α : Fin 2 → Bool` into its two coordinate values. -/
theorem fin2_eq_if (α : Fin 2 → Bool) :
    α = fun v : Fin 2 => if v.val = 0 then α ⟨0, by decide⟩ else α ⟨1, by decide⟩ := by
  funext v
  rcases v with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl
  | v + 2 => omega

/-- `e1CounterexampleCircuit` computes `e1BilinearForm` (`x_0 ∧ y_0`). -/
theorem e1CounterexampleCircuit_computes :
    e1CounterexampleCircuit.ComputesForm e1BilinearForm := by
  intro o α
  have ho : o = ⟨0, by decide⟩ := Subsingleton.elim o _
  subst ho
  rw [fin2_eq_if α]
  cases α ⟨0, by decide⟩ <;> cases α ⟨1, by decide⟩ <;> decide

/-- Every non-input gate `h ∈ {4, 5, 6, 7, 8, 9, 10}` of `e1CounterexampleCircuit` is
`1`-irreducible: replacing it by constant `1` strictly alters the computed output function. -/
theorem e1CounterexampleCircuit_oneIrreducible :
    ∀ (h : Nat) (hh : h < e1CounterexampleCircuit.gates.length),
      (e1CounterexampleCircuit.gates[h]'hh).isNonInput = true →
      ¬ (e1CounterexampleCircuit.replaceWithOne h).ComputesForm e1BilinearForm := by
  intro h hh hni hcomp
  match h with
  | 0 | 1 | 2 | 3 => simp [e1CounterexampleCircuit, NormGate.isNonInput] at hni
  | 4 | 5 | 6 =>
      have h01 := hcomp ⟨0, by decide⟩ (fun v => decide (v.val = 1))
      revert h01; decide
  | 7 | 8 | 9 | 10 =>
      have h10 := hcomp ⟨0, by decide⟩ (fun v => decide (v.val = 0))
      revert h10; decide
  | h + 11 => simp [e1CounterexampleCircuit] at hh

/-- Exact term set of `h_1` (gate `6`) in `e1CounterexampleCircuit`. -/
theorem e1CounterexampleCircuit_termSet_6 :
    e1CounterexampleCircuit.termSet 6 =
      { ⟨false, {Lit.mkPos ⟨0, by decide⟩, Lit.mkPos ⟨1, by decide⟩}⟩,
        ⟨false, {Lit.mkPos ⟨0, by decide⟩, Lit.mkNeg ⟨1, by decide⟩}⟩ } := by
  have h0 : e1CounterexampleCircuit.termSet 0 = {Term.ofLit (Lit.mkPos ⟨0, by decide⟩)} :=
    e1CounterexampleCircuit.termSet_lit rfl
  have h1 : e1CounterexampleCircuit.termSet 1 = {Term.ofLit (Lit.mkPos ⟨1, by decide⟩)} :=
    e1CounterexampleCircuit.termSet_lit rfl
  have h3 : e1CounterexampleCircuit.termSet 3 = {Term.ofLit (Lit.mkNeg ⟨1, by decide⟩)} :=
    e1CounterexampleCircuit.termSet_lit rfl
  have h4 : e1CounterexampleCircuit.termSet 4 =
      {⟨false, {Lit.mkPos ⟨0, by decide⟩, Lit.mkPos ⟨1, by decide⟩}⟩} := by
    rw [e1CounterexampleCircuit.termSet_and e1CounterexampleCircuit_wellFormed rfl, h0, h1]
    ext t
    simp only [Finset.singleton_biUnion, Finset.image_singleton, Finset.mem_singleton, Term.ofLit,
      Term.mul, Bool.or_false, Finset.singleton_union]
  have h5 : e1CounterexampleCircuit.termSet 5 =
      {⟨false, {Lit.mkPos ⟨0, by decide⟩, Lit.mkNeg ⟨1, by decide⟩}⟩} := by
    rw [e1CounterexampleCircuit.termSet_and e1CounterexampleCircuit_wellFormed rfl, h0, h3]
    ext t
    simp only [Finset.singleton_biUnion, Finset.image_singleton, Finset.mem_singleton, Term.ofLit,
      Term.mul, Bool.or_false, Finset.singleton_union]
  rw [e1CounterexampleCircuit.termSet_or e1CounterexampleCircuit_wellFormed rfl, h4, h5]
  ext t; simp

/-- Exact term set of `h_2` (gate `9`) in `e1CounterexampleCircuit`. -/
theorem e1CounterexampleCircuit_termSet_9 :
    e1CounterexampleCircuit.termSet 9 =
      { ⟨false, {Lit.mkPos ⟨1, by decide⟩, Lit.mkPos ⟨0, by decide⟩}⟩,
        ⟨false, {Lit.mkPos ⟨1, by decide⟩, Lit.mkNeg ⟨0, by decide⟩}⟩ } := by
  have h0 : e1CounterexampleCircuit.termSet 0 = {Term.ofLit (Lit.mkPos ⟨0, by decide⟩)} :=
    e1CounterexampleCircuit.termSet_lit rfl
  have h1 : e1CounterexampleCircuit.termSet 1 = {Term.ofLit (Lit.mkPos ⟨1, by decide⟩)} :=
    e1CounterexampleCircuit.termSet_lit rfl
  have h2 : e1CounterexampleCircuit.termSet 2 = {Term.ofLit (Lit.mkNeg ⟨0, by decide⟩)} :=
    e1CounterexampleCircuit.termSet_lit rfl
  have h7 : e1CounterexampleCircuit.termSet 7 =
      {⟨false, {Lit.mkPos ⟨1, by decide⟩, Lit.mkPos ⟨0, by decide⟩}⟩} := by
    rw [e1CounterexampleCircuit.termSet_and e1CounterexampleCircuit_wellFormed rfl, h1, h0]
    ext t
    simp only [Finset.singleton_biUnion, Finset.image_singleton, Finset.mem_singleton, Term.ofLit,
      Term.mul, Bool.or_false, Finset.singleton_union]
  have h8 : e1CounterexampleCircuit.termSet 8 =
      {⟨false, {Lit.mkPos ⟨1, by decide⟩, Lit.mkNeg ⟨0, by decide⟩}⟩} := by
    rw [e1CounterexampleCircuit.termSet_and e1CounterexampleCircuit_wellFormed rfl, h1, h2]
    ext t
    simp only [Finset.singleton_biUnion, Finset.image_singleton, Finset.mem_singleton, Term.ofLit,
      Term.mul, Bool.or_false, Finset.singleton_union]
  rw [e1CounterexampleCircuit.termSet_or e1CounterexampleCircuit_wellFormed rfl, h7, h8]
  ext t; simp

/-- **Refutation of Printed Syntactic `Lemma 6` (`[Lingas18-E1]`):**
In the `1`-irreducible normalized circuit `e1CounterexampleCircuit` computing `x_0 ∧ y_0`:
1. At output AND-gate `g = 10` (`h_1 = 6`, `h_2 = 9`), `x_0 ∧ y_0` is a prime implicant of `f_g`
   represented by a single term in `T(g)`.
2. At `h_1 = 6`, `f_{h_1} = x_0`, so `x_0 ∧ y_0` is NOT a prime implicant of `f_{h_1}`;
   at `h_2 = 9`, `f_{h_2} = y_0`, so `x_0 ∧ y_0` is NOT a prime implicant of `f_{h_2}`.
   Thus `x_0 ∧ y_0 ∈ S_g` (`|S_g| = 1`).
3. Yet BOTH `T(h_1)` and `T(h_2)` contain **zero** single-variable terms, refuting the printed
   syntactic claim of `Lemma 6` that some predecessor `h ∈ {h_1, h_2}` has `≥ √|S_g| = 1`
   single-variable prime implicant represented by a single term in `T(h)`. -/
theorem lingas18_e1_syntactic_lemma6_refutation :
    e1CounterexampleCircuit.WellFormed ∧
    e1CounterexampleCircuit.ComputesForm e1BilinearForm ∧
    SingleTermRep e1CounterexampleCircuit 10 ⟨0, by decide⟩ ⟨0, by decide⟩ ∧
    (∀ α : Fin 2 → Bool, e1CounterexampleCircuit.evalGate α 6 = α ⟨0, by decide⟩) ∧
    (∀ α : Fin 2 → Bool, e1CounterexampleCircuit.evalGate α 9 = α ⟨1, by decide⟩) ∧
    ¬ HasSyntacticSingleVarTerm e1CounterexampleCircuit 6 ∧
    ¬ HasSyntacticSingleVarTerm e1CounterexampleCircuit 9 := by
  refine ⟨e1CounterexampleCircuit_wellFormed, e1CounterexampleCircuit_computes, ?_,
    ?_, ?_, ?_, ?_⟩
  · unfold SingleTermRep SingleTermRepSet
    rw [e1CounterexampleCircuit.termSet_and e1CounterexampleCircuit_wellFormed rfl,
      e1CounterexampleCircuit_termSet_6, e1CounterexampleCircuit_termSet_9]
    refine Finset.mem_biUnion.mpr ⟨⟨false, {Lit.mkPos ⟨0, by decide⟩, Lit.mkPos ⟨1, by decide⟩}⟩,
      by simp, Finset.mem_image.mpr ⟨⟨false, {Lit.mkPos ⟨1, by decide⟩, Lit.mkPos ⟨0, by decide⟩}⟩,
        by simp, ?_⟩⟩
    ext1
    · rfl
    · ext ℓ
      simp only [Term.mul, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.image_insert, Finset.image_singleton, xVar, yVar]
      tauto
  · intro α
    rw [fin2_eq_if α]; cases α ⟨0, by decide⟩ <;> cases α ⟨1, by decide⟩ <;> decide
  · intro α
    rw [fin2_eq_if α]; cases α ⟨0, by decide⟩ <;> cases α ⟨1, by decide⟩ <;> decide
  · rintro ⟨z, hz⟩
    unfold SingleTermRepSet at hz
    rw [e1CounterexampleCircuit_termSet_6] at hz
    have hcard : ({Lit.mkPos z} : Finset (Lit 2)).card = 1 := Finset.card_singleton _
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.image_singleton] at hz
    rcases hz with heq | heq
    · have hl : ({Lit.mkPos z} : Finset (Lit 2)).card =
          ({Lit.mkPos ⟨0, by decide⟩, Lit.mkPos ⟨1, by decide⟩} : Finset (Lit 2)).card :=
        congrArg (fun t : Term 2 => t.lits.card) heq
      have h2 : ({Lit.mkPos ⟨0, by decide⟩, Lit.mkPos ⟨1, by decide⟩} : Finset (Lit 2)).card = 2 :=
        Finset.card_pair (by decide)
      omega
    · have hl : ({Lit.mkPos z} : Finset (Lit 2)).card =
          ({Lit.mkPos ⟨0, by decide⟩, Lit.mkNeg ⟨1, by decide⟩} : Finset (Lit 2)).card :=
        congrArg (fun t : Term 2 => t.lits.card) heq
      have h2 : ({Lit.mkPos ⟨0, by decide⟩, Lit.mkNeg ⟨1, by decide⟩} : Finset (Lit 2)).card = 2 :=
        Finset.card_pair (by decide)
      omega
  · rintro ⟨z, hz⟩
    unfold SingleTermRepSet at hz
    rw [e1CounterexampleCircuit_termSet_9] at hz
    have hcard : ({Lit.mkPos z} : Finset (Lit 2)).card = 1 := Finset.card_singleton _
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.image_singleton] at hz
    rcases hz with heq | heq
    · have hl : ({Lit.mkPos z} : Finset (Lit 2)).card =
          ({Lit.mkPos ⟨1, by decide⟩, Lit.mkPos ⟨0, by decide⟩} : Finset (Lit 2)).card :=
        congrArg (fun t : Term 2 => t.lits.card) heq
      have h2 : ({Lit.mkPos ⟨1, by decide⟩, Lit.mkPos ⟨0, by decide⟩} : Finset (Lit 2)).card = 2 :=
        Finset.card_pair (by decide)
      omega
    · have hl : ({Lit.mkPos z} : Finset (Lit 2)).card =
          ({Lit.mkPos ⟨1, by decide⟩, Lit.mkNeg ⟨0, by decide⟩} : Finset (Lit 2)).card :=
        congrArg (fun t : Term 2 => t.lits.card) heq
      have h2 : ({Lit.mkPos ⟨1, by decide⟩, Lit.mkNeg ⟨0, by decide⟩} : Finset (Lit 2)).card = 2 :=
        Finset.card_pair (by decide)
      omega

end PNP.Lingas18
