/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrajicekPudlakQPCWitnessCore

/-!
# Krajíček–Pudlák Propositional Witnessing for `G_i^*` Proofs with Low-Rank Cuts

This is the second of four modules on Krajíček and Pudlák, *Quantified propositional calculi and
fragments of bounded arithmetic* (1990). It mechanizes a propositional witnessing theorem in the
style of Krajíček and Pudlák: from a tree-like `G_i^*` proof of a sequent whose succedent consists
of strict `Σ^q_{o+1}` formulas, we construct an explicit *oracle decision tree* that computes
witnesses for one of the succedent formulas, with oracle queries restricted to `Σ^q_o ∪ Π^q_o`.

## The witness model

An `OracleTree` is a finite tree with three kinds of nodes:

* `query φ yes no` branches on the truth value of the formula `φ` in the current assignment;
* `assign q φ next` overwrites variable `q` with the truth value of `φ` and continues;
* `leaf δ ts` halts and reports a succedent formula `δ` with a list of quantifier-free witness
  terms `ts` for its leading existential quantifiers.

When every queried and assigned formula lies in `Σ^q_o ∪ Π^q_o`, such a tree is a polynomial-size
procedure with a `Σ^q_o`-oracle (for `o = 0`, all tests are quantifier-free, so the tree is an
ordinary Boolean decision procedure). Witness validity `WitOK ρ δ ts` means that instantiating the
leading existential block of `δ` by `ts` (`instT`) yields a formula without a leading existential
quantifier that is true under `ρ`.

## Main theorem

`kp_low_cut_witnessing`: let `π : GStarProof i Γ Δ` be a tree-like proof in which every cut formula
lies in `Σ^q_o ∪ Π^q_o`, every antecedent formula lies in `Σ^q_o ∪ Π^q_o`, and every succedent
formula is either in `Σ^q_o ∪ Π^q_o` or a strict `Σ^q_{o+1}` formula (an existential block over a
`Π^q_o` matrix). Then there is an oracle tree `T` such that

1. every oracle query of `T` lies in `Σ^q_o ∪ Π^q_o`;
2. `T.size ≤ 15 · (gStarSize π)^3`;
3. for every assignment `ρ` satisfying `Γ`, running `T` from `ρ` reports some `δ ∈ Δ` and witness
   terms `ts` with `WitOK ρ' δ ts` in the final assignment `ρ'`, where `ρ'` agrees with `ρ` on every
   free variable of `δ`.

`kp_g0Star_boolean_witnessing` specializes this to `G_0^*` proofs with quantifier-free antecedents
and strict `Σ^q_1` succedents: the witness procedure only ever tests quantifier-free formulas.
`kp_gStar_witnessing_rank` is the specialization to `G_o^*` proofs of strict `Σ^q_{o+1}` sequents,
where the cut condition holds automatically.

## Method

The procedure walks from the end-sequent towards a leaf while maintaining the invariant "every
antecedent formula is true and every succedent formula of the oracle class is false". At each rule
it either chooses the premise that preserves the invariant (using at most one oracle query on a
principal or cut formula), or, at an `∃R` rule whose instance enters the oracle class and is true,
halts and completes the witness by oracle self-reduction. Eigenvariables of `∃L` and `∀R` are set
by one oracle query each. Because the invariant excludes all initial sequents, the walk always
halts at an `∃R` step or at the initial checks of the end-sequent.

## Scope

The cut formulas are required to lie in `Σ^q_o ∪ Π^q_o`. Krajíček and Pudlák's theorem for full
`G_{o+1}^*` also allows cuts on strict `Σ^q_{o+1}` formulas, which requires composing the witness
procedures of both cut premises (and, for general proofs, a free-cut elimination step); that
composition is not mechanized here. For `o = 0` the hypothesis covers `G_0^*` proofs, and the
public module `PNP.QuantifiedFregeGEquiv` separately provides the translation `G_1^* ≤_p EF` for
quantifier-free end-sequents.
-/

set_option autoImplicit false

namespace PNP.KrajicekPudlakQPC

open PNP.QuantifiedFregeG

/-! ## Section 1: Instantiating Existential Blocks by Witness Terms -/

/-- Whether a formula is an existential quantification. -/
def isExQ : QForm → Bool
  | .ex _ => true
  | _ => false

/-- Instantiate the leading existential quantifiers of a formula by the given terms, outermost
first. Surplus terms are ignored once no leading existential quantifier remains. -/
def instT : QForm → List QForm → QForm
  | φ, [] => φ
  | .ex A, t :: ts => instT (openQ 0 t A) ts
  | .bot, _ :: _ => .bot
  | .top, _ :: _ => .top
  | .fvar v, _ :: _ => .fvar v
  | .bvar k, _ :: _ => .bvar k
  | .neg φ, _ :: _ => .neg φ
  | .and φ ψ, _ :: _ => .and φ ψ
  | .or φ ψ, _ :: _ => .or φ ψ
  | .imp φ ψ, _ :: _ => .imp φ ψ
  | .all A, _ :: _ => .all A

/-- Instantiating an existential formula consumes one term. -/
theorem instT_ex_cons (A t : QForm) (ts : List QForm) :
    instT (.ex A) (t :: ts) = instT (openQ 0 t A) ts := rfl

/-- Instantiation leaves formulas without a leading existential quantifier unchanged. -/
theorem instT_of_not_ex {φ : QForm} (h : isExQ φ = false) : ∀ ts : List QForm, instT φ ts = φ
  | [] => rfl
  | _ :: _ => by
      cases φ with
      | ex _ => exact Bool.noConfusion h
      | _ => rfl

/-- Instantiation by a concatenation is iterated instantiation. -/
theorem instT_append : ∀ (ts us : List QForm) (φ : QForm), instT φ (ts ++ us) = instT (instT φ ts) us
  | [], _, _ => rfl
  | t :: ts, us, φ => by
      cases φ with
      | ex A => exact instT_append ts us (openQ 0 t A)
      | _ => exact (instT_of_not_ex rfl us).symm

/-- Witness validity: instantiating the leading existential block of `δ` by `ts` gives a formula
with no leading existential quantifier that is true under `ρ`. -/
def WitOK (ρ : Nat → Bool) (δ : QForm) (ts : List QForm) : Prop :=
  qEval ρ (instT δ ts) = true ∧ isExQ (instT δ ts) = false

/-- Top-level semantics of an existential formula. -/
theorem qEval_ex (ρ : Nat → Bool) (A : QForm) :
    qEval ρ (.ex A) = (evalQ [false] ρ A || evalQ [true] ρ A) := rfl

/-- Top-level semantics of a universal formula. -/
theorem qEval_all (ρ : Nat → Bool) (A : QForm) :
    qEval ρ (.all A) = (evalQ [false] ρ A && evalQ [true] ρ A) := rfl

/-- Top-level semantics of a negation. -/
theorem qEval_neg (ρ : Nat → Bool) (A : QForm) : qEval ρ (.neg A) = !(qEval ρ A) := rfl

/-- Top-level semantics of a conjunction. -/
theorem qEval_and (ρ : Nat → Bool) (A B : QForm) :
    qEval ρ (.and A B) = (qEval ρ A && qEval ρ B) := rfl

/-- Top-level semantics of a disjunction. -/
theorem qEval_or (ρ : Nat → Bool) (A B : QForm) :
    qEval ρ (.or A B) = (qEval ρ A || qEval ρ B) := rfl

/-- Top-level semantics of an implication. -/
theorem qEval_imp (ρ : Nat → Bool) (A B : QForm) :
    qEval ρ (.imp A B) = (!(qEval ρ A) || qEval ρ B) := rfl

/-- Quantifier-free formulas are locally closed. -/
theorem lcQ_of_isQFree {t : QForm} (h : IsQFree t = true) : lcQ 0 t = true :=
  ((Bool.and_eq_true _ _).mp h).2

/-- Quantifier-free formulas contain no quantifiers. -/
theorem noQuant_of_isQFree {t : QForm} (h : IsQFree t = true) : noQuant t = true :=
  ((Bool.and_eq_true _ _).mp h).1

/-- **Witnesses certify truth.** If a true instance of a locally closed formula is obtained by
quantifier-free witness terms, the formula itself is true. -/
theorem qEval_of_instT {ρ : Nat → Bool} :
    ∀ (ts : List QForm) (φ : QForm), lcQ 0 φ = true → (∀ t ∈ ts, IsQFree t = true) →
      qEval ρ (instT φ ts) = true → qEval ρ φ = true
  | [], _, _, _, h => h
  | t :: ts, φ, hlc, hts, h => by
      cases φ with
      | ex A =>
          have ht := lcQ_of_isQFree (hts t List.mem_cons_self)
          have hA : lcQ 1 A = true := hlc
          have h1 := qEval_of_instT ts (openQ 0 t A) (lcQ_openQ ht 0 A hA)
            (fun u hu => hts u (List.mem_cons_of_mem _ hu)) h
          rw [qEval_openQ ht hA] at h1
          rw [qEval_ex]
          cases hb : qEval ρ t <;> rw [hb] at h1 <;> simp only [h1, Bool.or_true, Bool.true_or]
      | _ => exact h

/-! ## Section 2: Free Variables, Opening, and Agreement -/

/-- Evaluation depends only on the values of the free variables that occur. -/
theorem evalQ_congr_vars :
    ∀ (φ : QForm) (β : List Bool) {ρ ρ' : Nat → Bool},
      (∀ v, usesVarQ v φ = true → ρ v = ρ' v) → evalQ β ρ φ = evalQ β ρ' φ
  | .bot, _, _, _, _ | .top, _, _, _, _ | .bvar _, _, _, _, _ => rfl
  | .fvar v, _, _, _, h => h v (by simp only [usesVarQ, decide_true])
  | .neg φ, β, _, _, h => congrArg Bool.not (evalQ_congr_vars φ β h)
  | .and φ ψ, β, _, _, h => by
      simp only [evalQ]
      rw [evalQ_congr_vars φ β (fun v hv => h v (by simp only [usesVarQ, hv, Bool.true_or])),
        evalQ_congr_vars ψ β (fun v hv => h v (by simp only [usesVarQ, hv, Bool.or_true]))]
  | .or φ ψ, β, _, _, h => by
      simp only [evalQ]
      rw [evalQ_congr_vars φ β (fun v hv => h v (by simp only [usesVarQ, hv, Bool.true_or])),
        evalQ_congr_vars ψ β (fun v hv => h v (by simp only [usesVarQ, hv, Bool.or_true]))]
  | .imp φ ψ, β, _, _, h => by
      simp only [evalQ]
      rw [evalQ_congr_vars φ β (fun v hv => h v (by simp only [usesVarQ, hv, Bool.true_or])),
        evalQ_congr_vars ψ β (fun v hv => h v (by simp only [usesVarQ, hv, Bool.or_true]))]
  | .ex φ, β, _, _, h => by
      simp only [evalQ]
      rw [evalQ_congr_vars φ (false :: β) h, evalQ_congr_vars φ (true :: β) h]
  | .all φ, β, _, _, h => by
      simp only [evalQ]
      rw [evalQ_congr_vars φ (false :: β) h, evalQ_congr_vars φ (true :: β) h]

/-- Every free variable of an opened formula comes from the body or from the inserted term. -/
theorem usesVarQ_openQ (v : Nat) (B : QForm) :
    ∀ (k : Nat) (φ : QForm), usesVarQ v (openQ k B φ) = true →
      usesVarQ v φ = true ∨ usesVarQ v B = true
  | _, .bot, h | _, .top, h => Bool.noConfusion h
  | _, .fvar _, h => Or.inl h
  | k, .bvar m, h => by
      by_cases hm : m = k
      · simp only [openQ, hm, ↓reduceIte] at h; exact Or.inr h
      · simp only [openQ, hm, ↓reduceIte, usesVarQ, Bool.false_eq_true] at h
  | k, .neg φ, h => usesVarQ_openQ v B k φ h
  | k, .ex φ, h | k, .all φ, h => usesVarQ_openQ v B (k + 1) φ h
  | k, .and φ ψ, h | k, .or φ ψ, h | k, .imp φ ψ, h => by
      simp only [openQ, usesVarQ, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · rcases usesVarQ_openQ v B k φ h with h' | h'
        · exact Or.inl (Or.inl h')
        · exact Or.inr h'
      · rcases usesVarQ_openQ v B k ψ h with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'

/-- Opening never removes free variables. -/
theorem usesVarQ_openQ_of (v : Nat) (B : QForm) :
    ∀ (k : Nat) (φ : QForm), usesVarQ v φ = true → usesVarQ v (openQ k B φ) = true
  | _, .bot, h | _, .top, h | _, .bvar _, h => Bool.noConfusion h
  | _, .fvar _, h => h
  | k, .neg φ, h => usesVarQ_openQ_of v B k φ h
  | k, .ex φ, h | k, .all φ, h => usesVarQ_openQ_of v B (k + 1) φ h
  | k, .and φ ψ, h | k, .or φ ψ, h | k, .imp φ ψ, h => by
      simp only [openQ, usesVarQ, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (usesVarQ_openQ_of v B k φ h)
      · exact Or.inr (usesVarQ_openQ_of v B k ψ h)

/-- Opening with a term either never matters or embeds the term as a subformula. -/
theorem openQ_const_or_size (B : QForm) :
    ∀ (k : Nat) (A : QForm), (∀ C, openQ k C A = openQ k B A) ∨ qSize B ≤ qSize (openQ k B A)
  | _, .bot => Or.inl fun _ => rfl
  | _, .top => Or.inl fun _ => rfl
  | _, .fvar _ => Or.inl fun _ => rfl
  | k, .bvar m => by
      by_cases hm : m = k
      · exact Or.inr (by simp only [openQ, hm, ↓reduceIte, Nat.le_refl])
      · exact Or.inl fun C => by simp only [openQ, hm, ↓reduceIte]
  | k, .neg φ => by
      rcases openQ_const_or_size B k φ with h | h
      · exact Or.inl fun C => by simp only [openQ, h C]
      · exact Or.inr (by simp only [openQ, qSize]; omega)
  | k, .ex φ => by
      rcases openQ_const_or_size B (k + 1) φ with h | h
      · exact Or.inl fun C => by simp only [openQ, h C]
      · exact Or.inr (by simp only [openQ, qSize]; omega)
  | k, .all φ => by
      rcases openQ_const_or_size B (k + 1) φ with h | h
      · exact Or.inl fun C => by simp only [openQ, h C]
      · exact Or.inr (by simp only [openQ, qSize]; omega)
  | k, .and φ ψ => by
      rcases openQ_const_or_size B k φ with h | h
      · rcases openQ_const_or_size B k ψ with h' | h'
        · exact Or.inl fun C => by simp only [openQ, h C, h' C]
        · exact Or.inr (by simp only [openQ, qSize]; omega)
      · exact Or.inr (by simp only [openQ, qSize]; omega)
  | k, .or φ ψ => by
      rcases openQ_const_or_size B k φ with h | h
      · rcases openQ_const_or_size B k ψ with h' | h'
        · exact Or.inl fun C => by simp only [openQ, h C, h' C]
        · exact Or.inr (by simp only [openQ, qSize]; omega)
      · exact Or.inr (by simp only [openQ, qSize]; omega)
  | k, .imp φ ψ => by
      rcases openQ_const_or_size B k φ with h | h
      · rcases openQ_const_or_size B k ψ with h' | h'
        · exact Or.inl fun C => by simp only [openQ, h C, h' C]
        · exact Or.inr (by simp only [openQ, qSize]; omega)
      · exact Or.inr (by simp only [openQ, qSize]; omega)

/-- The witness term recorded for an `∃R` instance: the instantiating term if it occurs in the
instance, and `⊥` otherwise. This keeps every recorded term no larger than its instance. -/
def witTerm (A B : QForm) : QForm :=
  if openQ 0 B A = openQ 0 .bot A then .bot else B

/-- The recorded witness term produces the same instance. -/
theorem openQ_witTerm (A B : QForm) : openQ 0 (witTerm A B) A = openQ 0 B A := by
  unfold witTerm; split
  · rename_i h; exact h.symm
  · rfl

/-- The recorded witness term is quantifier-free when the instantiating term is. -/
theorem isQFree_witTerm {A B : QForm} (hB : IsQFree B = true) : IsQFree (witTerm A B) = true := by
  unfold witTerm; split
  · rfl
  · exact hB

/-- The recorded witness term is no larger than the instance. -/
theorem qSize_witTerm_le (A B : QForm) : qSize (witTerm A B) ≤ qSize (openQ 0 B A) := by
  unfold witTerm; split
  · exact qSize_pos _
  · rename_i h
    rcases openQ_const_or_size B 0 A with h' | h'
    · exact absurd (h' .bot).symm h
    · exact h'

/-- An eigenvariable set to `b` instantiates a body as the bound value `b`. -/
theorem qEval_openQ_fvar_update {A : QForm} {q : Nat} (hA : lcQ 1 A = true)
    (hq : usesVarQ q A = false) (ρ : Nat → Bool) (b : Bool) :
    qEval (updateEnv ρ q b) (openQ 0 (.fvar q) A) = evalQ [b] ρ A := by
  rw [qEval_openQ rfl hA]
  have hv : qEval (updateEnv ρ q b) (.fvar q) = b := updateEnv_self ρ q b
  rw [hv]
  exact evalQ_update_of_not_usesVarQ q b A [b] ρ hq

/-- Instantiating by `⊤` evaluates the body at bound value `true`. -/
theorem qEval_openQ_top {A : QForm} (hA : lcQ 1 A = true) (ρ : Nat → Bool) :
    qEval ρ (openQ 0 .top A) = evalQ [true] ρ A := by
  rw [qEval_openQ rfl hA]; rfl

/-- Every member of a list is at most the total list size. -/
theorem qSize_le_qListSize {φ : QForm} : ∀ {l : List QForm}, φ ∈ l → qSize φ ≤ qListSize l
  | _ :: rest, h => by
      simp only [qListSize]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := qSize_le_qListSize h; omega

/-! ## Section 3: Oracle Decision Trees -/

/-- Oracle decision trees: branch on a formula, set a variable to the value of a formula, or halt
with a reported formula and its witness terms. -/
inductive OracleTree : Type
  | leaf (δ : QForm) (ts : List QForm)
  | query (φ : QForm) (yes no : OracleTree)
  | assign (q : Nat) (φ : QForm) (next : OracleTree)

namespace OracleTree

/-- Run a tree from an assignment, returning the final assignment, the reported formula, and the
witness terms. -/
def run : OracleTree → (Nat → Bool) → (Nat → Bool) × QForm × List QForm
  | .leaf δ ts, ρ => (ρ, δ, ts)
  | .query φ t f, ρ => if qEval ρ φ = true then t.run ρ else f.run ρ
  | .assign q φ t, ρ => t.run (updateEnv ρ q (qEval ρ φ))

/-- Syntactic size of a tree: one per node plus the sizes of all formulas it contains. -/
def size : OracleTree → Nat
  | .leaf δ ts => 1 + qSize δ + qListSize ts
  | .query φ t f => 1 + qSize φ + t.size + f.size
  | .assign _ φ t => 1 + qSize φ + t.size

/-- Number of leaves. -/
def leaves : OracleTree → Nat
  | .leaf _ _ => 1
  | .query _ t f => t.leaves + f.leaves
  | .assign _ _ t => t.leaves

/-- Every queried or assigned formula satisfies `P`. -/
def QueriesIn (P : QForm → Prop) : OracleTree → Prop
  | .leaf _ _ => True
  | .query φ t f => P φ ∧ t.QueriesIn P ∧ f.QueriesIn P
  | .assign _ φ t => P φ ∧ t.QueriesIn P

/-- Transform every leaf. -/
def mapLeaves (g : QForm → List QForm → QForm × List QForm) : OracleTree → OracleTree
  | .leaf δ ts => .leaf (g δ ts).1 (g δ ts).2
  | .query φ t f => .query φ (t.mapLeaves g) (f.mapLeaves g)
  | .assign q φ t => .assign q φ (t.mapLeaves g)

/-- Running a query node. -/
theorem run_query (φ : QForm) (t f : OracleTree) (ρ : Nat → Bool) :
    (OracleTree.query φ t f).run ρ = if qEval ρ φ = true then t.run ρ else f.run ρ := rfl

/-- Running an assignment node. -/
theorem run_assign (q : Nat) (φ : QForm) (t : OracleTree) (ρ : Nat → Bool) :
    (OracleTree.assign q φ t).run ρ = t.run (updateEnv ρ q (qEval ρ φ)) := rfl

/-- Running a tree with transformed leaves transforms the result. -/
theorem run_mapLeaves (g : QForm → List QForm → QForm × List QForm) :
    ∀ (t : OracleTree) (ρ : Nat → Bool),
      (t.mapLeaves g).run ρ = ((t.run ρ).1, g (t.run ρ).2.1 (t.run ρ).2.2)
  | .leaf _ _, _ => rfl
  | .query φ t f, ρ => by
      simp only [mapLeaves, run_query]
      split
      · exact run_mapLeaves g t ρ
      · exact run_mapLeaves g f ρ
  | .assign q φ t, ρ => by simp only [mapLeaves, run_assign]; exact run_mapLeaves g t _

/-- Transforming leaves preserves the queried formulas. -/
theorem queriesIn_mapLeaves {P : QForm → Prop} (g : QForm → List QForm → QForm × List QForm) :
    ∀ t : OracleTree, t.QueriesIn P → (t.mapLeaves g).QueriesIn P
  | .leaf _ _, _ => trivial
  | .query _ t f, h => ⟨h.1, queriesIn_mapLeaves g t h.2.1, queriesIn_mapLeaves g f h.2.2⟩
  | .assign _ _ t, h => ⟨h.1, queriesIn_mapLeaves g t h.2⟩

/-- Transforming leaves preserves the number of leaves. -/
theorem leaves_mapLeaves (g : QForm → List QForm → QForm × List QForm) :
    ∀ t : OracleTree, (t.mapLeaves g).leaves = t.leaves
  | .leaf _ _ => rfl
  | .query _ t f => by simp only [mapLeaves, leaves, leaves_mapLeaves g t, leaves_mapLeaves g f]
  | .assign _ _ t => by simp only [mapLeaves, leaves, leaves_mapLeaves g t]

/-- Size growth of a leaf transformation that grows each leaf by at most `c`. -/
theorem size_mapLeaves_le (g : QForm → List QForm → QForm × List QForm) (c : Nat)
    (hg : ∀ δ ts, qSize (g δ ts).1 + qListSize (g δ ts).2 ≤ qSize δ + qListSize ts + c) :
    ∀ t : OracleTree, (t.mapLeaves g).size ≤ t.size + t.leaves * c
  | .leaf δ ts => by have := hg δ ts; simp only [mapLeaves, size, leaves]; omega
  | .query φ t f => by
      have h1 := size_mapLeaves_le g c hg t; have h2 := size_mapLeaves_le g c hg f
      simp only [mapLeaves, size, leaves, Nat.add_mul]; omega
  | .assign q φ t => by
      have h1 := size_mapLeaves_le g c hg t
      simp only [mapLeaves, size, leaves]; omega

/-- Every tree has at least one leaf. -/
theorem leaves_pos : ∀ t : OracleTree, 1 ≤ t.leaves
  | .leaf _ _ => Nat.le_refl 1
  | .query _ t _ => Nat.le_trans (leaves_pos t) (Nat.le_add_right _ _)
  | .assign _ _ t => leaves_pos t

end OracleTree

open OracleTree

/-! ## Section 4: Oracle Self-Reduction for Existential Blocks -/

/-- Variables of a formula are all below `N`. -/
def VarsLt (N : Nat) (φ : QForm) : Prop :=
  ∀ v, usesVarQ v φ = true → v < N

/-- Oracle self-reduction: fix the leading existential variables of the current formula one at a
time into fresh registers `r, r + 1, …`, each by one query, and report `tag` with the accumulated
witness terms. -/
def selfRed (tag : QForm) : Nat → Nat → QForm → List QForm → OracleTree
  | 0, _, _, acc => .leaf tag acc
  | fuel + 1, r, .ex A, acc =>
      .assign r (openQ 0 .top A) (selfRed tag fuel (r + 1) (openQ 0 (.fvar r) A) (acc ++ [.fvar r]))
  | _ + 1, _, .bot, acc => .leaf tag acc
  | _ + 1, _, .top, acc => .leaf tag acc
  | _ + 1, _, .fvar _, acc => .leaf tag acc
  | _ + 1, _, .bvar _, acc => .leaf tag acc
  | _ + 1, _, .neg _, acc => .leaf tag acc
  | _ + 1, _, .and _ _, acc => .leaf tag acc
  | _ + 1, _, .or _ _, acc => .leaf tag acc
  | _ + 1, _, .imp _ _, acc => .leaf tag acc
  | _ + 1, _, .all _, acc => .leaf tag acc

/-- Self-reduction has exactly one leaf. -/
theorem selfRed_leaves (tag : QForm) :
    ∀ (fuel r : Nat) (φ : QForm) (acc : List QForm), (selfRed tag fuel r φ acc).leaves = 1
  | 0, _, _, _ => rfl
  | fuel + 1, r, φ, acc => by
      cases φ with
      | ex A => exact selfRed_leaves tag fuel (r + 1) _ _
      | _ => rfl

/-- Self-reduction queries only instances of oracle-class formulas. -/
theorem selfRed_queries (o : Nat) (tag : QForm) :
    ∀ (fuel r : Nat) (φ : QForm) (acc : List QForm), isSigOrPi o φ = true →
      (selfRed tag fuel r φ acc).QueriesIn (fun ψ => isSigOrPi o ψ = true)
  | 0, _, _, _, _ => trivial
  | fuel + 1, r, φ, acc, h => by
      cases φ with
      | ex A =>
          exact ⟨isSigOrPi_openQ_ex h rfl,
            selfRed_queries o tag fuel (r + 1) _ _ (isSigOrPi_openQ_ex h (isQFree_fvar r))⟩
      | _ => trivial

/-- Size of self-reduction. -/
theorem selfRed_size (tag : QForm) :
    ∀ (fuel r : Nat) (φ : QForm) (acc : List QForm),
      (selfRed tag fuel r φ acc).size ≤
        fuel * (qSize φ + 1) + 1 + qSize tag + qListSize acc + fuel
  | 0, _, _, _ => by simp only [selfRed, size]; omega
  | fuel + 1, r, φ, acc => by
      cases φ with
      | ex A =>
          have ih := selfRed_size tag fuel (r + 1) (openQ 0 (.fvar r) A) (acc ++ [.fvar r])
          have h1 : qSize (openQ 0 (.fvar r) A) ≤ qSize A := by
            have := qSize_openQ_le 0 (.fvar r) A; simp only [qSize, Nat.mul_one] at this; exact this
          have h2 : qSize (openQ 0 .top A) ≤ qSize A := by
            have := qSize_openQ_le 0 .top A; simp only [qSize, Nat.mul_one] at this; exact this
          have h3 : qListSize (acc ++ [.fvar r]) = qListSize acc + 1 := by
            rw [qListSize_append]; simp only [qListSize, qSize]
          have h4 : fuel * (qSize (openQ 0 (.fvar r) A) + 1) ≤ fuel * (qSize A + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          simp only [selfRed, size, qSize, Nat.succ_mul] at ih ⊢
          rw [h3] at ih
          have h5 : fuel * (qSize A + 1 + 1) = fuel * (qSize A + 1) + fuel := by
            rw [Nat.mul_succ]
          omega
      | _ => simp only [selfRed, size]; omega

/-- Output specification of self-reduction: it reports `tag` with valid quantifier-free witnesses
and leaves every variable below the register base `r` unchanged. -/
def SROut (tag : QForm) (r : Nat) (ρ : Nat → Bool) (res : (Nat → Bool) × QForm × List QForm) :
    Prop :=
  res.2.1 = tag ∧ WitOK res.1 tag res.2.2 ∧ (∀ t ∈ res.2.2, IsQFree t = true) ∧
    ∀ v, v < r → res.1 v = ρ v

/-- **Correctness of self-reduction.** If the current formula is a true oracle-class formula whose
variables lie below the register base `r`, and it is the instantiation of `tag` by `acc`, then
self-reduction reports `tag` with full quantifier-free witness terms, changing only registers. -/
theorem selfRed_correct (o : Nat) (tag : QForm) :
    ∀ (fuel r : Nat) (φ : QForm) (acc : List QForm) (ρ : Nat → Bool),
      instT tag acc = φ → isSigOrPi o φ = true → VarsLt r φ → qEval ρ φ = true →
      (∀ t ∈ acc, IsQFree t = true) → qSize φ ≤ fuel →
      SROut tag r ρ ((selfRed tag fuel r φ acc).run ρ)
  | 0, _, φ, _, _, _, _, _, _, _, hf => absurd hf (by have := qSize_pos φ; omega)
  | fuel + 1, r, φ, acc, ρ, hinst, horc, hvar, htrue, hacc, hf => by
      cases φ with
      | ex A =>
          have hlc : lcQ 1 A = true := lcQ_of_isSigOrPi horc
          have hrA : usesVarQ r A = false := by
            cases h : usesVarQ r A
            · rfl
            · exact absurd (hvar r h) (Nat.lt_irrefl r)
          let b := qEval ρ (openQ 0 .top A)
          have hb : b = evalQ [true] ρ A := qEval_openQ_top hlc ρ
          have hnew : qEval (updateEnv ρ r b) (openQ 0 (.fvar r) A) = true := by
            rw [qEval_openQ_fvar_update hlc hrA]
            rw [qEval_ex] at htrue
            cases hbv : b
            · rw [hbv] at hb
              simp only [← hb, Bool.or_false] at htrue; exact htrue
            · rw [hbv] at hb; exact hb.symm
          have hinst' : instT tag (acc ++ [.fvar r]) = openQ 0 (.fvar r) A := by
            rw [instT_append, hinst]; rfl
          have horc' := isSigOrPi_openQ_ex horc (isQFree_fvar r)
          have hvar' : VarsLt (r + 1) (openQ 0 (.fvar r) A) := fun v hv => by
            rcases usesVarQ_openQ v (.fvar r) 0 A hv with h | h
            · exact Nat.lt_succ_of_lt (hvar v h)
            · simp only [usesVarQ, decide_eq_true_eq] at h; omega
          have hacc' : ∀ t ∈ acc ++ [.fvar r], IsQFree t = true := fun t ht => by
            rcases List.mem_append.mp ht with ht | ht
            · exact hacc t ht
            · rw [List.mem_singleton.mp ht]; rfl
          have hf' : qSize (openQ 0 (.fvar r) A) ≤ fuel := by
            have := qSize_openQ_le 0 (.fvar r) A; simp only [qSize, Nat.mul_one] at this hf; omega
          have ih := selfRed_correct o tag fuel (r + 1) _ _ (updateEnv ρ r b) hinst' horc' hvar'
            hnew hacc' hf'
          show SROut tag r ρ ((selfRed tag fuel (r + 1) (openQ 0 (.fvar r) A)
            (acc ++ [.fvar r])).run (updateEnv ρ r b))
          obtain ⟨i1, i2, i3, i4⟩ := ih
          refine ⟨i1, i2, i3, fun v hv => ?_⟩
          rw [i4 v (Nat.lt_succ_of_lt hv)]
          exact updateEnv_ne ρ (Nat.ne_of_lt hv) b
      | _ =>
          show SROut tag r ρ (ρ, tag, acc)
          exact ⟨rfl, ⟨by rw [hinst]; exact htrue, by rw [hinst]; rfl⟩, hacc, fun _ _ => rfl⟩

/-! ## Section 5: Node Predicates on Tree-Like Proofs -/

/-- Every sequent of the proof satisfies `P`. -/
def AllNodes {i : Nat} (P : List QForm → List QForm → Prop) {Γ Δ : List QForm}
    (d : GStarProof i Γ Δ) : Prop :=
  P Γ Δ ∧ match d with
  | .ax _ _ _ | .botL _ | .topR _ => True
  | .weakenL _ d | .weakenR _ d | .contractL _ d | .contractR _ d => AllNodes P d
  | .exchangeL _ _ d | .exchangeR _ _ d | .negL _ d | .negR _ d => AllNodes P d
  | .andL _ _ d | .orR _ _ d | .impR _ _ d => AllNodes P d
  | .exR _ _ _ d | .exL _ _ _ d | .allL _ _ _ d | .allR _ _ _ d => AllNodes P d
  | .andR _ _ d₁ d₂ | .orL _ _ d₁ d₂ | .impL _ _ d₁ d₂ | .cut _ _ d₁ d₂ =>
      AllNodes P d₁ ∧ AllNodes P d₂

/-- The predicate of `AllNodes` holds at the end-sequent. -/
theorem allNodes_root {i : Nat} {P : List QForm → List QForm → Prop} {Γ Δ : List QForm}
    (π : GStarProof i Γ Δ) (h : AllNodes P π) : P Γ Δ := by
  unfold AllNodes at h; exact h.1

/-- `AllNodes` is monotone in the predicate. -/
theorem allNodes_mono {i : Nat} {P Q : List QForm → List QForm → Prop}
    (hPQ : ∀ Γ Δ, P Γ Δ → Q Γ Δ) {Γ Δ : List QForm} (π : GStarProof i Γ Δ) :
    AllNodes P π → AllNodes Q π := by
  induction π with
  | ax | botL | topR => exact fun h => ⟨hPQ _ _ h.1, trivial⟩
  | weakenL _ _ ih | weakenR _ _ ih | contractL _ _ ih | contractR _ _ ih | exchangeL _ _ _ ih
  | exchangeR _ _ _ ih | negL _ _ ih | negR _ _ ih | andL _ _ _ ih | orR _ _ _ ih | impR _ _ _ ih
  | exR _ _ _ _ ih | exL _ _ _ _ ih | allL _ _ _ _ ih | allR _ _ _ _ ih =>
      exact fun h => ⟨hPQ _ _ h.1, ih h.2⟩
  | andR _ _ _ _ ih₁ ih₂ | orL _ _ _ _ ih₁ ih₂ | impL _ _ _ _ ih₁ ih₂ | cut _ _ _ _ ih₁ ih₂ =>
      exact fun h => ⟨hPQ _ _ h.1, ih₁ h.2.1, ih₂ h.2.2⟩

/-- Every cut formula of the proof satisfies `Q`. -/
def CutsIn {i : Nat} (Q : QForm → Prop) : {Γ Δ : List QForm} → GStarProof i Γ Δ → Prop
  | _, _, .ax _ _ _ | _, _, .botL _ | _, _, .topR _ => True
  | _, _, .weakenL _ d | _, _, .weakenR _ d | _, _, .contractL _ d | _, _, .contractR _ d => CutsIn Q d
  | _, _, .exchangeL _ _ d | _, _, .exchangeR _ _ d | _, _, .negL _ d | _, _, .negR _ d => CutsIn Q d
  | _, _, .andL _ _ d | _, _, .orR _ _ d | _, _, .impR _ _ d => CutsIn Q d
  | _, _, .exR _ _ _ d | _, _, .exL _ _ _ d | _, _, .allL _ _ _ d | _, _, .allR _ _ _ d => CutsIn Q d
  | _, _, .andR _ _ d₁ d₂ | _, _, .orL _ _ d₁ d₂ | _, _, .impL _ _ d₁ d₂ =>
      CutsIn Q d₁ ∧ CutsIn Q d₂
  | _, _, .cut A _ d₁ d₂ => Q A ∧ CutsIn Q d₁ ∧ CutsIn Q d₂

/-- In a `G_o^*` proof every cut formula lies in the oracle class `Σ^q_o ∪ Π^q_o`. -/
theorem cutsIn_of_gStar_rank {o : Nat} {Γ Δ : List QForm} (π : GStarProof o Γ Δ) :
    CutsIn (fun A => isSigOrPi o A = true) π := by
  induction π with
  | ax | botL | topR => trivial
  | weakenL _ _ ih | weakenR _ _ ih | contractL _ _ ih | contractR _ _ ih | exchangeL _ _ _ ih
  | exchangeR _ _ _ ih | negL _ _ ih | negR _ _ ih | andL _ _ _ ih | orR _ _ _ ih | impR _ _ _ ih
  | exR _ _ _ _ ih | exL _ _ _ _ ih | allL _ _ _ _ ih | allR _ _ _ _ ih => exact ih
  | andR _ _ _ _ ih₁ ih₂ | orL _ _ _ _ ih₁ ih₂ | impL _ _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | cut _ hSig _ _ ih₁ ih₂ => exact ⟨isSigOrPi_of_isSigmaQ hSig, ih₁, ih₂⟩

/-- All formulas of a sequent have their free variables below `N`. -/
def SeqVarsLt (N : Nat) (Γ Δ : List QForm) : Prop :=
  ∀ φ, φ ∈ Γ ∨ φ ∈ Δ → VarsLt N φ

/-- One more than the largest free variable of a formula. -/
def varBound : QForm → Nat
  | .bot | .top | .bvar _ => 0
  | .fvar v => v + 1
  | .neg φ | .ex φ | .all φ => varBound φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => max (varBound φ) (varBound ψ)

/-- Every free variable lies below `varBound`. -/
theorem varsLt_varBound : ∀ φ : QForm, VarsLt (varBound φ) φ
  | .bot, _, h | .top, _, h | .bvar _, _, h => Bool.noConfusion h
  | .fvar w, v, h => by
      simp only [usesVarQ, decide_eq_true_eq] at h; simp only [varBound]; omega
  | .neg φ, v, h | .ex φ, v, h | .all φ, v, h => varsLt_varBound φ v h
  | .and φ ψ, v, h | .or φ ψ, v, h | .imp φ ψ, v, h => by
      simp only [usesVarQ, Bool.or_eq_true] at h
      simp only [varBound]
      rcases h with h | h
      · exact Nat.lt_of_lt_of_le (varsLt_varBound φ v h) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (varsLt_varBound ψ v h) (Nat.le_max_right _ _)

/-- One more than the largest free variable of a list of formulas. -/
def listVarBound : List QForm → Nat
  | [] => 0
  | φ :: rest => max (varBound φ) (listVarBound rest)

/-- Every free variable of a list member lies below `listVarBound`. -/
theorem varsLt_listVarBound {φ : QForm} : ∀ {l : List QForm}, φ ∈ l → VarsLt (listVarBound l) φ
  | _ :: rest, h => fun v hv => by
      simp only [listVarBound]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.lt_of_lt_of_le (varsLt_varBound _ v hv) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (varsLt_listVarBound h v hv) (Nat.le_max_right _ _)

/-- Variable bounds are monotone. -/
theorem seqVarsLt_mono {N M : Nat} (h : N ≤ M) {Γ Δ : List QForm} (hs : SeqVarsLt N Γ Δ) :
    SeqVarsLt M Γ Δ :=
  fun φ hφ v hv => Nat.lt_of_lt_of_le (hs φ hφ v hv) h

/-- Each sequent has a variable bound. -/
theorem seqVarsLt_bound (Γ Δ : List QForm) :
    SeqVarsLt (max (listVarBound Γ) (listVarBound Δ)) Γ Δ := fun φ hφ v hv => by
  rcases hφ with hφ | hφ
  · exact Nat.lt_of_lt_of_le (varsLt_listVarBound hφ v hv) (Nat.le_max_left _ _)
  · exact Nat.lt_of_lt_of_le (varsLt_listVarBound hφ v hv) (Nat.le_max_right _ _)

/-- Every tree-like proof has a global bound on the free variables of all its sequents. -/
theorem exists_proof_var_bound {i : Nat} {Γ Δ : List QForm} (π : GStarProof i Γ Δ) :
    ∃ N, AllNodes (SeqVarsLt N) π := by
  induction π with
  | ax | botL | topR => exact ⟨_, seqVarsLt_bound _ _, trivial⟩
  | weakenL _ d ih | weakenR _ d ih | contractL _ d ih | contractR _ d ih | exchangeL _ _ d ih
  | exchangeR _ _ d ih | negL _ d ih | negR _ d ih | andL _ _ d ih | orR _ _ d ih | impR _ _ d ih
  | exR _ _ _ d ih | exL _ _ _ d ih | allL _ _ _ d ih | allR _ _ _ d ih =>
      obtain ⟨N, hN⟩ := ih
      exact ⟨_, seqVarsLt_mono (Nat.le_max_right N _) (seqVarsLt_bound _ _),
        allNodes_mono (fun _ _ h => seqVarsLt_mono (Nat.le_max_left _ _) h) d hN⟩
  | andR _ _ d₁ d₂ ih₁ ih₂ | orL _ _ d₁ d₂ ih₁ ih₂ | impL _ _ d₁ d₂ ih₁ ih₂
  | cut _ _ d₁ d₂ ih₁ ih₂ =>
      obtain ⟨N₁, hN₁⟩ := ih₁
      obtain ⟨N₂, hN₂⟩ := ih₂
      exact ⟨_, seqVarsLt_mono (Nat.le_max_right (max N₁ N₂) _) (seqVarsLt_bound _ _),
        allNodes_mono (fun _ _ h => seqVarsLt_mono
          (Nat.le_trans (Nat.le_max_left N₁ N₂) (Nat.le_max_left _ _)) h) d₁ hN₁,
        allNodes_mono (fun _ _ h => seqVarsLt_mono
          (Nat.le_trans (Nat.le_max_right N₁ N₂) (Nat.le_max_left _ _)) h) d₂ hN₂⟩

/-! ## Section 6: Extraction of the Witness Procedure -/

/-- Leaf transformation at an `∃R` step: a report of the instance `openQ 0 B A` becomes a report
of `∃ A` with the recorded witness term prepended. -/
def exRemap (A B : QForm) (δ : QForm) (ts : List QForm) : QForm × List QForm :=
  if δ = openQ 0 B A then (.ex A, witTerm A B :: ts) else (δ, ts)

/-- The `∃R` step: if the instance lies in the oracle class, ask whether it is true and, if so,
complete its witness by self-reduction; otherwise continue in the premise. -/
def exRStep (o N : Nat) (A B : QForm) (t : OracleTree) : OracleTree :=
  if isSigOrPi o (openQ 0 B A) = true then
    .query (openQ 0 B A) (selfRed (.ex A) (qSize (openQ 0 B A)) N (openQ 0 B A) [witTerm A B])
      (t.mapLeaves (exRemap A B))
  else t.mapLeaves (exRemap A B)

/-- The witness procedure extracted from a tree-like proof, with self-reduction registers starting
at `N`. Initial sequents are unreachable under the invariant and become dummy leaves. -/
def witnessTreeAux {i : Nat} (o N : Nat) : {Γ Δ : List QForm} → GStarProof i Γ Δ → OracleTree
  | _, _, .ax _ _ _ | _, _, .botL _ | _, _, .topR _ => .leaf .bot []
  | _, _, .weakenL _ d | _, _, .weakenR _ d | _, _, .contractL _ d => witnessTreeAux o N d
  | _, _, .contractR _ d | _, _, .exchangeL _ _ d | _, _, .exchangeR _ _ d => witnessTreeAux o N d
  | _, _, .negL _ d | _, _, .negR _ d | _, _, .andL _ _ d => witnessTreeAux o N d
  | _, _, .orR _ _ d | _, _, .impR _ _ d | _, _, .allL _ _ _ d => witnessTreeAux o N d
  | _, _, .andR A _ d₁ d₂ => .query A (witnessTreeAux o N d₂) (witnessTreeAux o N d₁)
  | _, _, .orL A _ d₁ d₂ => .query A (witnessTreeAux o N d₁) (witnessTreeAux o N d₂)
  | _, _, .impL A _ d₁ d₂ => .query A (witnessTreeAux o N d₂) (witnessTreeAux o N d₁)
  | _, _, .cut A _ d₁ d₂ => .query A (witnessTreeAux o N d₂) (witnessTreeAux o N d₁)
  | _, _, .exR A B _ d => exRStep o N A B (witnessTreeAux o N d)
  | _, _, .exL A q _ d => .assign q (openQ 0 .top A) (witnessTreeAux o N d)
  | _, _, .allR A q _ d => .assign q (.neg (openQ 0 .top A)) (witnessTreeAux o N d)

/-- Initial checks of the end-sequent: every succedent formula of the oracle class is asked
about, and if true its witness is completed by self-reduction. -/
def rootChecks (o N : Nat) : List QForm → OracleTree → OracleTree
  | [], t => t
  | δ :: Δ, t =>
      if isSigOrPi o δ = true then .query δ (selfRed δ (qSize δ) N δ []) (rootChecks o N Δ t)
      else rootChecks o N Δ t

/-- The full witness procedure of a proof. -/
def witnessTree {i : Nat} (o N : Nat) {Γ Δ : List QForm} (π : GStarProof i Γ Δ) : OracleTree :=
  rootChecks o N Δ (witnessTreeAux o N π)

/-! ## Section 7: The Walk Invariant -/

/-- Succedent formulas handled by the walk: oracle-class formulas or strict `Σ^q_{o+1}` formulas. -/
def DClass (o : Nat) (φ : QForm) : Prop :=
  isSigOrPi o φ = true ∨ IsStrictSigmaQ o φ

/-- Handled succedent formulas are locally closed. -/
theorem lcQ_of_dClass {o : Nat} {φ : QForm} (h : DClass o φ) : lcQ 0 φ = true := by
  rcases h with h | h
  · exact lcQ_of_isSigOrPi h
  · exact lcQ_of_isStrictSigmaQ h

/-- A handled succedent formula without a leading existential quantifier is in the oracle class. -/
theorem isSigOrPi_of_dClass {o : Nat} {φ : QForm} (h : DClass o φ) (hx : isExQ φ = false) :
    isSigOrPi o φ = true := by
  rcases h with h | ⟨k, ψ, rfl, hpi, hlc⟩
  · exact h
  · cases k with
    | zero => exact isSigOrPi_of_isStrictSigmaQ_zero hpi hlc
    | succ k => exact absurd hx (by simp only [exBlock, isExQ]; decide)

/-- Instances of handled existential formulas are handled. -/
theorem dClass_openQ {o : Nat} {A B : QForm} (h : DClass o (.ex A)) (hB : IsQFree B = true) :
    DClass o (openQ 0 B A) := by
  rcases h with h | h
  · exact Or.inl (isSigOrPi_openQ_ex h hB)
  · exact Or.inr (isStrictSigmaQ_openQ h hB)

/-- The walk invariant at assignment `ρ`: antecedent formulas are true oracle-class formulas, and
succedent formulas are handled, with every oracle-class succedent formula false. -/
def Inv (o : Nat) (ρ : Nat → Bool) (Γ Δ : List QForm) : Prop :=
  (∀ γ ∈ Γ, isSigOrPi o γ = true ∧ qEval ρ γ = true) ∧
    ∀ δ ∈ Δ, DClass o δ ∧ (isSigOrPi o δ = true → qEval ρ δ = false)

/-- Correct output relative to the starting assignment `ρ` and succedent `Δ`: a member of `Δ`
with valid quantifier-free witness terms, whose free variables are unchanged. -/
def Out (ρ : Nat → Bool) (Δ : List QForm) (r : (Nat → Bool) × QForm × List QForm) : Prop :=
  r.2.1 ∈ Δ ∧ WitOK r.1 r.2.1 r.2.2 ∧ (∀ t ∈ r.2.2, IsQFree t = true) ∧
    ∀ v, usesVarQ v r.2.1 = true → r.1 v = ρ v

/-- Correct outputs survive enlarging the succedent. -/
theorem out_mono {ρ : Nat → Bool} {Δ Δ' : List QForm} (h : ∀ x ∈ Δ, x ∈ Δ')
    {r : (Nat → Bool) × QForm × List QForm} (hr : Out ρ Δ r) : Out ρ Δ' r :=
  ⟨h _ hr.1, hr.2⟩

/-- A false oracle-class formula is never reported. -/
theorem out_drop {o : Nat} {ρ : Nat → Bool} {X : QForm} {Δ : List QForm}
    {r : (Nat → Bool) × QForm × List QForm} (hr : Out ρ (X :: Δ) r)
    (hX : isSigOrPi o X = true) (hf : qEval ρ X = false) : Out ρ Δ r := by
  obtain ⟨hm, hw, hq, ha⟩ := hr
  rcases List.mem_cons.mp hm with heq | hm
  · exfalso
    rw [heq] at hw ha
    have h1 := qEval_of_instT r.2.2 X (lcQ_of_isSigOrPi hX) hq hw.1
    have h2 : qEval r.1 X = qEval ρ X := evalQ_congr_vars X [] ha
    rw [h2, hf] at h1; exact Bool.noConfusion h1
  · exact ⟨hm, hw, hq, ha⟩

/-- Outputs computed after setting a variable fresh for `Δ` are correct for the original
assignment. -/
theorem out_update {ρ : Nat → Bool} {q : Nat} {b : Bool} {Δ : List QForm}
    {r : (Nat → Bool) × QForm × List QForm} (hr : Out (updateEnv ρ q b) Δ r)
    (hq : ∀ δ ∈ Δ, usesVarQ q δ = false) : Out ρ Δ r := by
  obtain ⟨hm, hw, hqf, ha⟩ := hr
  refine ⟨hm, hw, hqf, fun v hv => ?_⟩
  rw [ha v hv]
  have hne : v ≠ q := fun h => by subst h; rw [hq _ hm] at hv; exact Bool.noConfusion hv
  exact updateEnv_ne ρ hne b

/-- Leaf transformation at an `∃R` step preserves correctness. -/
theorem out_exRemap {ρ : Nat → Bool} {A B : QForm} {Δ : List QForm} (hB : IsQFree B = true)
    {r : (Nat → Bool) × QForm × List QForm} (hr : Out ρ (openQ 0 B A :: Δ) r) :
    Out ρ (.ex A :: Δ) (r.1, exRemap A B r.2.1 r.2.2) := by
  obtain ⟨hm, hw, hq, ha⟩ := hr
  unfold exRemap
  split
  · rename_i heq
    rw [heq] at hw ha
    refine ⟨List.mem_cons_self, ?_, ?_, ?_⟩
    · show WitOK r.1 (.ex A) (witTerm A B :: r.2.2)
      unfold WitOK; rw [instT_ex_cons, openQ_witTerm]; exact hw
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact isQFree_witTerm hB
      · exact hq t ht
    · intro v hv
      exact ha v (usesVarQ_openQ_of v B 0 A hv)
  · rename_i hne
    rcases List.mem_cons.mp hm with h | h
    · exact absurd h hne
    · exact ⟨List.mem_cons_of_mem _ h, hw, hq, ha⟩

/-- Freshness of an eigenvariable, unpacked. -/
theorem fresh_unpack {q : Nat} {Γ Δ : List QForm} {A : QForm} (h : freshForSeq q Γ Δ A = true) :
    (∀ γ ∈ Γ, usesVarQ q γ = false) ∧ (∀ δ ∈ Δ, usesVarQ q δ = false) ∧ usesVarQ q A = false := by
  simp only [freshForSeq, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    Bool.not_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Membership transfer for the exchange rule. -/
theorem mem_exchange {x a b : QForm} {l₁ l₂ : List QForm} (h : x ∈ l₁ ++ a :: b :: l₂) :
    x ∈ l₁ ++ b :: a :: l₂ := by
  simp only [List.mem_append, List.mem_cons] at h ⊢
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

/-- Membership transfer for the contraction rule. -/
theorem mem_contract {x a : QForm} {l : List QForm} (h : x ∈ a :: a :: l) : x ∈ a :: l := by
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ List.mem_cons_self
  · exact h

/-- Updating a variable that does not occur in a formula leaves its value unchanged. -/
theorem qEval_update_fresh {ρ : Nat → Bool} {q : Nat} {b : Bool} {φ : QForm}
    (h : usesVarQ q φ = false) : qEval (updateEnv ρ q b) φ = qEval ρ φ :=
  evalQ_update_of_not_usesVarQ q b φ [] ρ h

/-! ## Section 8: Correctness of the Walk -/

/-- **Correctness of the extracted walk.** Under the walk invariant, the extracted tree reports a
succedent formula with valid quantifier-free witnesses. -/
theorem witnessTreeAux_correct (o N : Nat) {i : Nat} {Γ Δ : List QForm} (π : GStarProof i Γ Δ) :
    CutsIn (fun A => isSigOrPi o A = true) π → AllNodes (SeqVarsLt N) π →
      ∀ ρ, Inv o ρ Γ Δ → Out ρ Δ ((witnessTreeAux o N π).run ρ) := by
  induction π with
  | ax A hL hR =>
      intro _ _ ρ hI
      exfalso
      have hA := hI.1 A hL
      have h2 := (hI.2 A hR).2 hA.1
      rw [hA.2] at h2; exact Bool.noConfusion h2
  | botL h =>
      intro _ _ ρ hI
      exact Bool.noConfusion (hI.1 _ h).2
  | topR h =>
      intro _ _ ρ hI
      exact Bool.noConfusion ((hI.2 _ h).2 (isSigOrPi_of_isQFree o rfl))
  | weakenL A d ih =>
      intro hc hv ρ hI
      exact ih hc hv.2 ρ ⟨fun γ hγ => hI.1 γ (List.mem_cons_of_mem _ hγ), hI.2⟩
  | weakenR A d ih =>
      intro hc hv ρ hI
      exact out_mono (fun x hx => List.mem_cons_of_mem _ hx)
        (ih hc hv.2 ρ ⟨hI.1, fun δ hδ => hI.2 δ (List.mem_cons_of_mem _ hδ)⟩)
  | contractL A d ih =>
      intro hc hv ρ hI
      exact ih hc hv.2 ρ ⟨fun γ hγ => hI.1 γ (mem_contract hγ), hI.2⟩
  | contractR A d ih =>
      intro hc hv ρ hI
      exact out_mono (fun x hx => mem_contract hx)
        (ih hc hv.2 ρ ⟨hI.1, fun δ hδ => hI.2 δ (mem_contract hδ)⟩)
  | exchangeL A B d ih =>
      intro hc hv ρ hI
      exact ih hc hv.2 ρ ⟨fun γ hγ => hI.1 γ (mem_exchange hγ), hI.2⟩
  | exchangeR A B d ih =>
      intro hc hv ρ hI
      exact out_mono (fun x hx => mem_exchange hx)
        (ih hc hv.2 ρ ⟨hI.1, fun δ hδ => hI.2 δ (mem_exchange hδ)⟩)
  | negL A d ih =>
      intro hc hv ρ hI
      have hN := hI.1 _ List.mem_cons_self
      have hAo : isSigOrPi o A = true := by rw [← isSigOrPi_neg]; exact hN.1
      have hAf : qEval ρ A = false := by
        have h := hN.2; rw [qEval_neg] at h; simpa using h
      refine out_drop (ih hc hv.2 ρ ⟨fun γ hγ => hI.1 γ (List.mem_cons_of_mem _ hγ),
        fun δ hδ => ?_⟩) hAo hAf
      rcases List.mem_cons.mp hδ with rfl | hδ
      · exact ⟨Or.inl hAo, fun _ => hAf⟩
      · exact hI.2 δ hδ
  | negR A d ih =>
      intro hc hv ρ hI
      have hD := hI.2 _ List.mem_cons_self
      have hNo := isSigOrPi_of_dClass hD.1 rfl
      have hAo : isSigOrPi o A = true := by rw [← isSigOrPi_neg]; exact hNo
      have hAt : qEval ρ A = true := by
        have h := hD.2 hNo; rw [qEval_neg] at h; simpa using h
      refine out_mono (fun x hx => List.mem_cons_of_mem _ hx) (ih hc hv.2 ρ ⟨fun γ hγ => ?_,
        fun δ hδ => hI.2 δ (List.mem_cons_of_mem _ hδ)⟩)
      rcases List.mem_cons.mp hγ with rfl | hγ
      · exact ⟨hAo, hAt⟩
      · exact hI.1 γ hγ
  | andL A B d ih =>
      intro hc hv ρ hI
      have hC := hI.1 _ List.mem_cons_self
      have ho := isSigOrPi_and hC.1
      have ht := hC.2; rw [qEval_and, Bool.and_eq_true] at ht
      refine ih hc hv.2 ρ ⟨fun γ hγ => ?_, hI.2⟩
      rcases List.mem_cons.mp hγ with rfl | hγ
      · exact ⟨ho.1, ht.1⟩
      rcases List.mem_cons.mp hγ with rfl | hγ
      · exact ⟨ho.2, ht.2⟩
      · exact hI.1 γ (List.mem_cons_of_mem _ hγ)
  | andR A B d₁ d₂ ih₁ ih₂ =>
      intro hc hv ρ hI
      have hD := hI.2 _ List.mem_cons_self
      have hCo := isSigOrPi_of_dClass hD.1 rfl
      have hCf := hD.2 hCo
      have ho := isSigOrPi_and hCo
      rw [qEval_and] at hCf
      show Out ρ _ (OracleTree.run (.query A _ _) ρ)
      rw [run_query]
      split
      · rename_i hA
        have hBf : qEval ρ B = false := by rw [hA, Bool.true_and] at hCf; exact hCf
        refine out_mono (fun x hx => List.mem_cons_of_mem _ hx) (out_drop (ih₂ hc.2 hv.2.2 ρ
          ⟨hI.1, fun δ hδ => ?_⟩) ho.2 hBf)
        rcases List.mem_cons.mp hδ with rfl | hδ
        · exact ⟨Or.inl ho.2, fun _ => hBf⟩
        · exact hI.2 δ (List.mem_cons_of_mem _ hδ)
      · rename_i hA
        have hAf : qEval ρ A = false := by simpa using hA
        refine out_mono (fun x hx => List.mem_cons_of_mem _ hx) (out_drop (ih₁ hc.1 hv.2.1 ρ
          ⟨hI.1, fun δ hδ => ?_⟩) ho.1 hAf)
        rcases List.mem_cons.mp hδ with rfl | hδ
        · exact ⟨Or.inl ho.1, fun _ => hAf⟩
        · exact hI.2 δ (List.mem_cons_of_mem _ hδ)
  | orL A B d₁ d₂ ih₁ ih₂ =>
      intro hc hv ρ hI
      have hC := hI.1 _ List.mem_cons_self
      have ho := isSigOrPi_or hC.1
      have ht := hC.2; rw [qEval_or] at ht
      show Out ρ _ (OracleTree.run (.query A _ _) ρ)
      rw [run_query]
      split
      · rename_i hA
        refine ih₁ hc.1 hv.2.1 ρ ⟨fun γ hγ => ?_, hI.2⟩
        rcases List.mem_cons.mp hγ with rfl | hγ
        · exact ⟨ho.1, hA⟩
        · exact hI.1 γ (List.mem_cons_of_mem _ hγ)
      · rename_i hA
        have hBt : qEval ρ B = true := by
          have hAf : qEval ρ A = false := by simpa using hA
          rw [hAf, Bool.false_or] at ht; exact ht
        refine ih₂ hc.2 hv.2.2 ρ ⟨fun γ hγ => ?_, hI.2⟩
        rcases List.mem_cons.mp hγ with rfl | hγ
        · exact ⟨ho.2, hBt⟩
        · exact hI.1 γ (List.mem_cons_of_mem _ hγ)
  | orR A B d ih =>
      intro hc hv ρ hI
      have hD := hI.2 _ List.mem_cons_self
      have hCo := isSigOrPi_of_dClass hD.1 rfl
      have hCf := hD.2 hCo
      have ho := isSigOrPi_or hCo
      rw [qEval_or, Bool.or_eq_false_iff] at hCf
      have h := ih hc hv.2 ρ ⟨hI.1, fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | hδ
        · exact ⟨Or.inl ho.1, fun _ => hCf.1⟩
        rcases List.mem_cons.mp hδ with rfl | hδ
        · exact ⟨Or.inl ho.2, fun _ => hCf.2⟩
        · exact hI.2 δ (List.mem_cons_of_mem _ hδ)⟩
      exact out_mono (fun x hx => List.mem_cons_of_mem _ hx) (out_drop (out_drop h ho.1 hCf.1) ho.2 hCf.2)
  | impL A B d₁ d₂ ih₁ ih₂ =>
      intro hc hv ρ hI
      have hC := hI.1 _ List.mem_cons_self
      have ho := isSigOrPi_imp hC.1
      have ht := hC.2; rw [qEval_imp] at ht
      show Out ρ _ (OracleTree.run (.query A _ _) ρ)
      rw [run_query]
      split
      · rename_i hA
        have hBt : qEval ρ B = true := by rw [hA] at ht; simpa using ht
        refine ih₂ hc.2 hv.2.2 ρ ⟨fun γ hγ => ?_, hI.2⟩
        rcases List.mem_cons.mp hγ with rfl | hγ
        · exact ⟨ho.2, hBt⟩
        · exact hI.1 γ (List.mem_cons_of_mem _ hγ)
      · rename_i hA
        have hAf : qEval ρ A = false := by simpa using hA
        exact out_drop (ih₁ hc.1 hv.2.1 ρ ⟨fun γ hγ => hI.1 γ (List.mem_cons_of_mem _ hγ),
          fun δ hδ => by
            rcases List.mem_cons.mp hδ with rfl | hδ
            · exact ⟨Or.inl ho.1, fun _ => hAf⟩
            · exact hI.2 δ hδ⟩) ho.1 hAf
  | impR A B d ih =>
      intro hc hv ρ hI
      have hD := hI.2 _ List.mem_cons_self
      have hCo := isSigOrPi_of_dClass hD.1 rfl
      have hCf := hD.2 hCo
      have ho := isSigOrPi_imp hCo
      rw [qEval_imp, Bool.or_eq_false_iff] at hCf
      have hAt : qEval ρ A = true := by simpa using hCf.1
      have h := ih hc hv.2 ρ ⟨fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | hγ
          · exact ⟨ho.1, hAt⟩
          · exact hI.1 γ hγ,
        fun δ hδ => by
          rcases List.mem_cons.mp hδ with rfl | hδ
          · exact ⟨Or.inl ho.2, fun _ => hCf.2⟩
          · exact hI.2 δ (List.mem_cons_of_mem _ hδ)⟩
      exact out_mono (fun x hx => List.mem_cons_of_mem _ hx) (out_drop h ho.2 hCf.2)
  | exR A B hB d ih =>
      intro hc hv ρ hI
      have hD := hI.2 _ List.mem_cons_self
      have hInstD := dClass_openQ hD.1 hB
      have hExV : VarsLt N (.ex A) := hv.1 _ (Or.inr List.mem_cons_self)
      have hInstV : VarsLt N (openQ 0 B A) :=
        (allNodes_root d hv.2) _ (Or.inr List.mem_cons_self)
      show Out ρ _ ((exRStep o N A B (witnessTreeAux o N d)).run ρ)
      unfold exRStep
      split
      · rename_i hInstO
        rw [run_query]
        split
        · rename_i hq
          have hs := selfRed_correct o (.ex A) (qSize (openQ 0 B A)) N (openQ 0 B A)
            [witTerm A B] ρ (by rw [instT_ex_cons, openQ_witTerm]; rfl) hInstO hInstV hq
            (fun t ht => by rw [List.mem_singleton.mp ht]; exact isQFree_witTerm hB) (Nat.le_refl _)
          refine ⟨?_, ?_, hs.2.2.1, fun v hv' => ?_⟩
          · rw [hs.1]; exact List.mem_cons_self
          · rw [hs.1]; exact hs.2.1
          · rw [hs.1] at hv'; exact hs.2.2.2 v (hExV v hv')
        · rename_i hq
          have hqf : qEval ρ (openQ 0 B A) = false := by simpa using hq
          rw [run_mapLeaves]
          exact out_exRemap hB (ih hc hv.2 ρ ⟨hI.1, fun δ hδ => by
            rcases List.mem_cons.mp hδ with rfl | hδ
            · exact ⟨hInstD, fun _ => hqf⟩
            · exact hI.2 δ (List.mem_cons_of_mem _ hδ)⟩)
      · rename_i hInstO
        rw [run_mapLeaves]
        exact out_exRemap hB (ih hc hv.2 ρ ⟨hI.1, fun δ hδ => by
          rcases List.mem_cons.mp hδ with rfl | hδ
          · exact ⟨hInstD, fun h => absurd h hInstO⟩
          · exact hI.2 δ (List.mem_cons_of_mem _ hδ)⟩)
  | exL A q hF d ih =>
      intro hc hv ρ hI
      have hE := hI.1 _ List.mem_cons_self
      have hlc : lcQ 1 A = true := lcQ_of_isSigOrPi hE.1
      obtain ⟨hFΓ, hFΔ, hFA⟩ := fresh_unpack hF
      show Out ρ _ (OracleTree.run (.assign q _ _) ρ)
      rw [run_assign]
      have hnew : qEval (updateEnv ρ q (qEval ρ (openQ 0 .top A))) (openQ 0 (.fvar q) A) = true := by
        rw [qEval_openQ_fvar_update hlc hFA, qEval_openQ_top hlc]
        have ht := hE.2; rw [qEval_ex] at ht
        cases hb : evalQ [true] ρ A
        · rw [hb, Bool.or_false] at ht; exact ht
        · exact hb
      refine out_update (ih hc hv.2 _ ⟨fun γ hγ => ?_, fun δ hδ => ?_⟩) hFΔ
      · rcases List.mem_cons.mp hγ with rfl | hγ
        · exact ⟨isSigOrPi_openQ_ex hE.1 (isQFree_fvar q), hnew⟩
        · have h := hI.1 γ (List.mem_cons_of_mem _ hγ)
          exact ⟨h.1, by rw [qEval_update_fresh (hFΓ γ hγ)]; exact h.2⟩
      · have h := hI.2 δ hδ
        exact ⟨h.1, fun ho => by rw [qEval_update_fresh (hFΔ δ hδ)]; exact h.2 ho⟩
  | allL A B hB d ih =>
      intro hc hv ρ hI
      have hE := hI.1 _ List.mem_cons_self
      have hlc : lcQ 1 A = true := lcQ_of_isSigOrPi hE.1
      have hinst : qEval ρ (openQ 0 B A) = true := by
        rw [qEval_openQ (lcQ_of_isQFree hB) hlc]
        have ht := hE.2; rw [qEval_all, Bool.and_eq_true] at ht
        cases qEval ρ B
        · exact ht.1
        · exact ht.2
      refine ih hc hv.2 ρ ⟨fun γ hγ => ?_, hI.2⟩
      rcases List.mem_cons.mp hγ with rfl | hγ
      · exact ⟨isSigOrPi_openQ_all hE.1 hB, hinst⟩
      · exact hI.1 γ (List.mem_cons_of_mem _ hγ)
  | allR A q hF d ih =>
      intro hc hv ρ hI
      have hD := hI.2 _ List.mem_cons_self
      have hCo := isSigOrPi_of_dClass hD.1 rfl
      have hCf := hD.2 hCo
      have hlc : lcQ 1 A = true := lcQ_of_isSigOrPi hCo
      obtain ⟨hFΓ, hFΔ, hFA⟩ := fresh_unpack hF
      show Out ρ _ (OracleTree.run (.assign q _ _) ρ)
      rw [run_assign]
      have hInstO := isSigOrPi_openQ_all hCo (isQFree_fvar q)
      have hnew : qEval (updateEnv ρ q (qEval ρ (.neg (openQ 0 .top A))))
          (openQ 0 (.fvar q) A) = false := by
        rw [qEval_openQ_fvar_update hlc hFA, qEval_neg, qEval_openQ_top hlc]
        rw [qEval_all] at hCf
        cases hb : evalQ [true] ρ A
        · exact hb
        · rw [hb, Bool.and_true] at hCf; exact hCf
      have h := ih hc hv.2 (updateEnv ρ q (qEval ρ (.neg (openQ 0 .top A)))) ⟨fun γ hγ => by
          have h := hI.1 γ hγ
          exact ⟨h.1, by rw [qEval_update_fresh (hFΓ γ hγ)]; exact h.2⟩,
        fun δ hδ => by
          rcases List.mem_cons.mp hδ with rfl | hδ
          · exact ⟨Or.inl hInstO, fun _ => hnew⟩
          · have h := hI.2 δ (List.mem_cons_of_mem _ hδ)
            exact ⟨h.1, fun ho => by rw [qEval_update_fresh (hFΔ δ hδ)]; exact h.2 ho⟩⟩
      exact out_mono (fun x hx => List.mem_cons_of_mem _ hx) (out_update (out_drop h hInstO hnew) hFΔ)
  | cut A hSig d₁ d₂ ih₁ ih₂ =>
      intro hc hv ρ hI
      have hAo : isSigOrPi o A = true := hc.1
      show Out ρ _ (OracleTree.run (.query A _ _) ρ)
      rw [run_query]
      split
      · rename_i hA
        exact ih₂ hc.2.2 hv.2.2 ρ ⟨fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | hγ
          · exact ⟨hAo, hA⟩
          · exact hI.1 γ hγ, hI.2⟩
      · rename_i hA
        have hAf : qEval ρ A = false := by simpa using hA
        exact out_drop (ih₁ hc.2.1 hv.2.1 ρ ⟨hI.1, fun δ hδ => by
          rcases List.mem_cons.mp hδ with rfl | hδ
          · exact ⟨Or.inl hAo, fun _ => hAf⟩
          · exact hI.2 δ hδ⟩) hAo hAf

/-- Correctness of the initial checks of the end-sequent. -/
theorem rootChecks_correct (o N : Nat) (Δ : List QForm) (ρ : Nat → Bool) (t : OracleTree) :
    ∀ L : List QForm, (∀ δ ∈ L, δ ∈ Δ ∧ VarsLt N δ) →
      ((∀ δ ∈ L, isSigOrPi o δ = true → qEval ρ δ = false) → Out ρ Δ (t.run ρ)) →
      Out ρ Δ ((rootChecks o N L t).run ρ)
  | [], _, ht => ht (fun _ h => absurd h List.not_mem_nil)
  | δ :: L, hL, ht => by
      have hrest := rootChecks_correct o N Δ ρ t L (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      simp only [rootChecks]
      split
      · rename_i hδo
        rw [run_query]
        split
        · rename_i hq
          have hs := selfRed_correct o δ (qSize δ) N δ [] ρ rfl hδo (hL δ List.mem_cons_self).2 hq
            (fun _ h => absurd h List.not_mem_nil) (Nat.le_refl _)
          refine ⟨?_, ?_, hs.2.2.1, fun v hv => ?_⟩
          · rw [hs.1]; exact (hL δ List.mem_cons_self).1
          · rw [hs.1]; exact hs.2.1
          · rw [hs.1] at hv; exact hs.2.2.2 v ((hL δ List.mem_cons_self).2 v hv)
        · rename_i hq
          have hqf : qEval ρ δ = false := by simpa using hq
          exact hrest (fun h => ht (fun x hx hxo => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hqf
            · exact h x hx hxo))
      · rename_i hδo
        exact hrest (fun h => ht (fun x hx hxo => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd hxo hδo
          · exact h x hx hxo))

/-! ## Section 9: Oracle Queries and Size -/

/-- Syntactic part of the walk invariant. -/
def SInv (o : Nat) (Γ Δ : List QForm) : Prop :=
  (∀ γ ∈ Γ, isSigOrPi o γ = true) ∧ ∀ δ ∈ Δ, DClass o δ

/-- All oracle queries of the extracted walk lie in `Σ^q_o ∪ Π^q_o`. -/
theorem witnessTreeAux_queries (o N : Nat) {i : Nat} {Γ Δ : List QForm} (π : GStarProof i Γ Δ) :
    CutsIn (fun A => isSigOrPi o A = true) π → SInv o Γ Δ →
      (witnessTreeAux o N π).QueriesIn (fun φ => isSigOrPi o φ = true) := by
  induction π with
  | ax | botL | topR => intros; trivial
  | weakenL A d ih => exact fun hc hS => ih hc ⟨fun γ hγ => hS.1 γ (List.mem_cons_of_mem _ hγ), hS.2⟩
  | weakenR A d ih => exact fun hc hS => ih hc ⟨hS.1, fun δ hδ => hS.2 δ (List.mem_cons_of_mem _ hδ)⟩
  | contractL A d ih => exact fun hc hS => ih hc ⟨fun γ hγ => hS.1 γ (mem_contract hγ), hS.2⟩
  | contractR A d ih => exact fun hc hS => ih hc ⟨hS.1, fun δ hδ => hS.2 δ (mem_contract hδ)⟩
  | exchangeL A B d ih => exact fun hc hS => ih hc ⟨fun γ hγ => hS.1 γ (mem_exchange hγ), hS.2⟩
  | exchangeR A B d ih => exact fun hc hS => ih hc ⟨hS.1, fun δ hδ => hS.2 δ (mem_exchange hδ)⟩
  | negL A d ih =>
      intro hc hS
      have hAo : isSigOrPi o A = true := by rw [← isSigOrPi_neg]; exact hS.1 _ List.mem_cons_self
      exact ih hc ⟨fun γ hγ => hS.1 γ (List.mem_cons_of_mem _ hγ), fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | hδ
        · exact Or.inl hAo
        · exact hS.2 δ hδ⟩
  | negR A d ih =>
      intro hc hS
      have hAo : isSigOrPi o A = true := by
        rw [← isSigOrPi_neg]; exact isSigOrPi_of_dClass (hS.2 _ List.mem_cons_self) rfl
      exact ih hc ⟨fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hγ
        · exact hAo
        · exact hS.1 γ hγ, fun δ hδ => hS.2 δ (List.mem_cons_of_mem _ hδ)⟩
  | andL A B d ih =>
      intro hc hS
      have ho := isSigOrPi_and (hS.1 _ List.mem_cons_self)
      exact ih hc ⟨fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hγ
        · exact ho.1
        rcases List.mem_cons.mp hγ with rfl | hγ
        · exact ho.2
        · exact hS.1 γ (List.mem_cons_of_mem _ hγ), hS.2⟩
  | andR A B d₁ d₂ ih₁ ih₂ =>
      intro hc hS
      have ho := isSigOrPi_and (isSigOrPi_of_dClass (hS.2 _ List.mem_cons_self) rfl)
      refine ⟨ho.1, ih₂ hc.2 ⟨hS.1, fun δ hδ => ?_⟩, ih₁ hc.1 ⟨hS.1, fun δ hδ => ?_⟩⟩
      · rcases List.mem_cons.mp hδ with rfl | hδ
        · exact Or.inl ho.2
        · exact hS.2 δ (List.mem_cons_of_mem _ hδ)
      · rcases List.mem_cons.mp hδ with rfl | hδ
        · exact Or.inl ho.1
        · exact hS.2 δ (List.mem_cons_of_mem _ hδ)
  | orL A B d₁ d₂ ih₁ ih₂ =>
      intro hc hS
      have ho := isSigOrPi_or (hS.1 _ List.mem_cons_self)
      refine ⟨ho.1, ih₁ hc.1 ⟨fun γ hγ => ?_, hS.2⟩, ih₂ hc.2 ⟨fun γ hγ => ?_, hS.2⟩⟩
      · rcases List.mem_cons.mp hγ with rfl | hγ
        · exact ho.1
        · exact hS.1 γ (List.mem_cons_of_mem _ hγ)
      · rcases List.mem_cons.mp hγ with rfl | hγ
        · exact ho.2
        · exact hS.1 γ (List.mem_cons_of_mem _ hγ)
  | orR A B d ih =>
      intro hc hS
      have ho := isSigOrPi_or (isSigOrPi_of_dClass (hS.2 _ List.mem_cons_self) rfl)
      exact ih hc ⟨hS.1, fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | hδ
        · exact Or.inl ho.1
        rcases List.mem_cons.mp hδ with rfl | hδ
        · exact Or.inl ho.2
        · exact hS.2 δ (List.mem_cons_of_mem _ hδ)⟩
  | impL A B d₁ d₂ ih₁ ih₂ =>
      intro hc hS
      have ho := isSigOrPi_imp (hS.1 _ List.mem_cons_self)
      refine ⟨ho.1, ih₂ hc.2 ⟨fun γ hγ => ?_, hS.2⟩,
        ih₁ hc.1 ⟨fun γ hγ => hS.1 γ (List.mem_cons_of_mem _ hγ), fun δ hδ => ?_⟩⟩
      · rcases List.mem_cons.mp hγ with rfl | hγ
        · exact ho.2
        · exact hS.1 γ (List.mem_cons_of_mem _ hγ)
      · rcases List.mem_cons.mp hδ with rfl | hδ
        · exact Or.inl ho.1
        · exact hS.2 δ hδ
  | impR A B d ih =>
      intro hc hS
      have ho := isSigOrPi_imp (isSigOrPi_of_dClass (hS.2 _ List.mem_cons_self) rfl)
      exact ih hc ⟨fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | hγ
          · exact ho.1
          · exact hS.1 γ hγ,
        fun δ hδ => by
          rcases List.mem_cons.mp hδ with rfl | hδ
          · exact Or.inl ho.2
          · exact hS.2 δ (List.mem_cons_of_mem _ hδ)⟩
  | exR A B hB d ih =>
      intro hc hS
      have hInstD := dClass_openQ (hS.2 _ List.mem_cons_self) hB
      have ht := ih hc ⟨hS.1, fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | hδ
        · exact hInstD
        · exact hS.2 δ (List.mem_cons_of_mem _ hδ)⟩
      show (exRStep o N A B (witnessTreeAux o N d)).QueriesIn _
      unfold exRStep
      split
      · rename_i hInstO
        exact ⟨hInstO, selfRed_queries o _ _ _ _ _ hInstO, queriesIn_mapLeaves _ _ ht⟩
      · exact queriesIn_mapLeaves _ _ ht
  | exL A q hF d ih =>
      intro hc hS
      have hE := hS.1 _ List.mem_cons_self
      refine ⟨isSigOrPi_openQ_ex hE rfl, ih hc ⟨fun γ hγ => ?_, hS.2⟩⟩
      rcases List.mem_cons.mp hγ with rfl | hγ
      · exact isSigOrPi_openQ_ex hE (isQFree_fvar q)
      · exact hS.1 γ (List.mem_cons_of_mem _ hγ)
  | allL A B hB d ih =>
      intro hc hS
      have hE := hS.1 _ List.mem_cons_self
      exact ih hc ⟨fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hγ
        · exact isSigOrPi_openQ_all hE hB
        · exact hS.1 γ (List.mem_cons_of_mem _ hγ), hS.2⟩
  | allR A q hF d ih =>
      intro hc hS
      have hCo := isSigOrPi_of_dClass (hS.2 _ List.mem_cons_self) rfl
      refine ⟨by show isSigOrPi o (.neg _) = true; rw [isSigOrPi_neg]; exact isSigOrPi_openQ_all hCo rfl,
        ih hc ⟨hS.1, fun δ hδ => ?_⟩⟩
      rcases List.mem_cons.mp hδ with rfl | hδ
      · exact Or.inl (isSigOrPi_openQ_all hCo (isQFree_fvar q))
      · exact hS.2 δ (List.mem_cons_of_mem _ hδ)
  | cut A hSig d₁ d₂ ih₁ ih₂ =>
      intro hc hS
      refine ⟨hc.1, ih₂ hc.2.2 ⟨fun γ hγ => ?_, hS.2⟩, ih₁ hc.2.1 ⟨hS.1, fun δ hδ => ?_⟩⟩
      · rcases List.mem_cons.mp hγ with rfl | hγ
        · exact hc.1
        · exact hS.1 γ hγ
      · rcases List.mem_cons.mp hδ with rfl | hδ
        · exact Or.inl hc.1
        · exact hS.2 δ hδ

/-- The initial checks query only oracle-class formulas. -/
theorem rootChecks_queries (o N : Nat) (t : OracleTree)
    (ht : t.QueriesIn (fun φ => isSigOrPi o φ = true)) :
    ∀ L : List QForm, (rootChecks o N L t).QueriesIn (fun φ => isSigOrPi o φ = true)
  | [] => ht
  | δ :: L => by
      simp only [rootChecks]
      split
      · rename_i h
        exact ⟨h, selfRed_queries o δ _ _ _ _ h, rootChecks_queries o N t ht L⟩
      · exact rootChecks_queries o N t ht L

/-- The extracted walk has at most as many leaves as the proof has size. -/
theorem witnessTreeAux_leaves (o N : Nat) {i : Nat} {Γ Δ : List QForm} (π : GStarProof i Γ Δ) :
    (witnessTreeAux o N π).leaves ≤ gStarSize π := by
  induction π with
  | ax | botL | topR => simp only [witnessTreeAux, leaves, gStarSize, seqSize]; omega
  | weakenL _ _ ih | weakenR _ _ ih | contractL _ _ ih | contractR _ _ ih | exchangeL _ _ _ ih
  | exchangeR _ _ _ ih | negL _ _ ih | negR _ _ ih | andL _ _ _ ih | orR _ _ _ ih | impR _ _ _ ih
  | allL _ _ _ _ ih | exL _ _ _ _ ih | allR _ _ _ _ ih =>
      simp only [witnessTreeAux, leaves, gStarSize] at ih ⊢; omega
  | andR _ _ _ _ ih₁ ih₂ | orL _ _ _ _ ih₁ ih₂ | impL _ _ _ _ ih₁ ih₂ | cut _ _ _ _ ih₁ ih₂ =>
      simp only [witnessTreeAux, leaves, gStarSize] at ih₁ ih₂ ⊢; omega
  | exR A B _ d ih =>
      show (exRStep o N A B (witnessTreeAux o N d)).leaves ≤ _
      unfold exRStep
      split
      · simp only [leaves, selfRed_leaves, leaves_mapLeaves, gStarSize, seqSize]; omega
      · simp only [leaves_mapLeaves, gStarSize]; omega

private theorem cube_step (s S T E : Nat) (hs : 1 ≤ s) (_hS : 1 ≤ S) (hT : T ≤ 8 * S ^ 3)
    (hE : E ≤ 20 * (S * S) + 20 * (S * s) + 8 * s) : T + E ≤ 8 * (s + S) ^ 3 := by
  have h1 : S * S ≤ S * S * s := Nat.le_mul_of_pos_right _ hs
  have h2 : S * s ≤ S * s * s := Nat.le_mul_of_pos_right _ hs
  have h3 : s ≤ s * s * s := by
    have := Nat.le_mul_of_pos_right s hs
    exact Nat.le_trans this (Nat.le_mul_of_pos_right _ hs)
  have e : (s + S) ^ 3 = S ^ 3 + 3 * (S * S * s) + 3 * (S * s * s) + s * s * s := by ring
  rw [e]
  omega

private theorem cube_step₂ (s S₁ S₂ T₁ T₂ E : Nat) (hs : 1 ≤ s) (hS₁ : 1 ≤ S₁) (hS₂ : 1 ≤ S₂)
    (hT₁ : T₁ ≤ 8 * S₁ ^ 3) (hT₂ : T₂ ≤ 8 * S₂ ^ 3) (hE : E ≤ S₁ + 1) :
    T₁ + T₂ + E ≤ 8 * (s + (S₁ + S₂)) ^ 3 := by
  have h1 : (1 + (S₁ + S₂)) ^ 3 ≤ (s + (S₁ + S₂)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have e : (1 + (S₁ + S₂)) ^ 3 = 1 + 3 * (S₁ + S₂) + 3 * (S₁ + S₂) ^ 2 + (S₁ + S₂) ^ 3 := by ring
  have e2 : (S₁ + S₂) ^ 3 = S₁ ^ 3 + S₂ ^ 3 + 3 * S₁ * S₂ * (S₁ + S₂) := by ring
  have z1 := Nat.zero_le (3 * S₁ * S₂ * (S₁ + S₂))
  have z2 := Nat.zero_le ((S₁ + S₂) ^ 2)
  linarith

private theorem two_le_cube (x : Nat) (hx : 1 ≤ x) : 2 ≤ 8 * x ^ 3 := by
  have := Nat.one_le_pow 3 x hx; omega

/-- Positivity of tree-like proof size. -/
theorem gStarSize_pos' {i : Nat} {Γ Δ : List QForm} (π : GStarProof i Γ Δ) : 1 ≤ gStarSize π :=
  Nat.le_trans (by simp only [seqSize]; omega) (gStarSize_ge_seqSize π).1

/-- Membership in a sequent bounds formula size by the sequent size. -/
theorem qSize_le_seqSize_of_mem {φ : QForm} {Γ Δ : List QForm} (h : φ ∈ Γ ∨ φ ∈ Δ) :
    qSize φ ≤ seqSize Γ Δ := by
  simp only [seqSize]
  rcases h with h | h
  · have := qSize_le_qListSize h; omega
  · have := qSize_le_qListSize h; omega

/-- Every sequent has positive size. -/
theorem seqSize_pos (Γ Δ : List QForm) : 1 ≤ seqSize Γ Δ := by
  simp only [seqSize]; omega

/-- Size of an instantiation by `⊤` is at most the size of the body. -/
theorem qSize_openQ_top_le (A : QForm) : qSize (openQ 0 .top A) ≤ qSize A := by
  have := qSize_openQ_le 0 .top A; simp only [qSize, Nat.mul_one] at this; exact this

/-- **Size bound.** The extracted walk has size at most `8 · (gStarSize π)^3`. -/
theorem witnessTreeAux_size (o N : Nat) {i : Nat} {Γ Δ : List QForm} (π : GStarProof i Γ Δ) :
    (witnessTreeAux o N π).size ≤ 8 * gStarSize π ^ 3 := by
  induction π with
  | ax A hL hR => exact two_le_cube _ (gStarSize_pos' (GStarProof.ax (i := i) A hL hR))
  | botL h => exact two_le_cube _ (gStarSize_pos' (GStarProof.botL (i := i) h))
  | topR h => exact two_le_cube _ (gStarSize_pos' (GStarProof.topR (i := i) h))
  | weakenL _ d ih | weakenR _ d ih | contractL _ d ih | contractR _ d ih | exchangeL _ _ d ih
  | exchangeR _ _ d ih | negL _ d ih | negR _ d ih | andL _ _ d ih | orR _ _ d ih | impR _ _ d ih
  | allL _ _ _ d ih =>
      show (witnessTreeAux o N d).size ≤ 8 * (seqSize _ _ + gStarSize d) ^ 3
      exact Nat.le_trans ih (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left _ _) _))
  | @andR Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
      have hA : qSize A ≤ gStarSize d₁ := Nat.le_trans
        (qSize_le_seqSize_of_mem (Or.inr List.mem_cons_self)) (gStarSize_ge_seqSize d₁).1
      show 1 + qSize A + (witnessTreeAux o N d₂).size + (witnessTreeAux o N d₁).size ≤
        8 * (seqSize Γ' (.and A B :: Δ') + (gStarSize d₁ + gStarSize d₂)) ^ 3
      have h := cube_step₂ _ _ _ _ _ (1 + qSize A) (seqSize_pos Γ' (.and A B :: Δ'))
        (gStarSize_pos' d₁) (gStarSize_pos' d₂) ih₁ ih₂ (by omega)
      omega
  | @orL Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
      have hA : qSize A ≤ gStarSize d₁ := Nat.le_trans
        (qSize_le_seqSize_of_mem (Or.inl List.mem_cons_self)) (gStarSize_ge_seqSize d₁).1
      show 1 + qSize A + (witnessTreeAux o N d₁).size + (witnessTreeAux o N d₂).size ≤
        8 * (seqSize (.or A B :: Γ') Δ' + (gStarSize d₁ + gStarSize d₂)) ^ 3
      have h := cube_step₂ _ _ _ _ _ (1 + qSize A) (seqSize_pos (.or A B :: Γ') Δ')
        (gStarSize_pos' d₁) (gStarSize_pos' d₂) ih₁ ih₂ (by omega)
      omega
  | @impL Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
      have hA : qSize A ≤ gStarSize d₁ := Nat.le_trans
        (qSize_le_seqSize_of_mem (Or.inr List.mem_cons_self)) (gStarSize_ge_seqSize d₁).1
      show 1 + qSize A + (witnessTreeAux o N d₂).size + (witnessTreeAux o N d₁).size ≤
        8 * (seqSize (.imp A B :: Γ') Δ' + (gStarSize d₁ + gStarSize d₂)) ^ 3
      have h := cube_step₂ _ _ _ _ _ (1 + qSize A) (seqSize_pos (.imp A B :: Γ') Δ')
        (gStarSize_pos' d₁) (gStarSize_pos' d₂) ih₁ ih₂ (by omega)
      omega
  | @cut Γ' Δ' A hSig d₁ d₂ ih₁ ih₂ =>
      have hA : qSize A ≤ gStarSize d₁ := Nat.le_trans
        (qSize_le_seqSize_of_mem (Or.inr List.mem_cons_self)) (gStarSize_ge_seqSize d₁).1
      show 1 + qSize A + (witnessTreeAux o N d₂).size + (witnessTreeAux o N d₁).size ≤
        8 * (seqSize Γ' Δ' + (gStarSize d₁ + gStarSize d₂)) ^ 3
      have h := cube_step₂ _ _ _ _ _ (1 + qSize A) (seqSize_pos Γ' Δ')
        (gStarSize_pos' d₁) (gStarSize_pos' d₂) ih₁ ih₂ (by omega)
      omega
  | @exL Γ' Δ' A q hF d ih =>
      have hA : qSize (QForm.ex A) ≤ seqSize (QForm.ex A :: Γ') Δ' :=
        qSize_le_seqSize_of_mem (Or.inl List.mem_cons_self)
      have h2 := qSize_openQ_top_le A
      show 1 + qSize (openQ 0 .top A) + (witnessTreeAux o N d).size ≤
        8 * (seqSize (QForm.ex A :: Γ') Δ' + gStarSize d) ^ 3
      have h := cube_step (seqSize (QForm.ex A :: Γ') Δ') _ _ (1 + qSize (openQ 0 .top A))
        (seqSize_pos _ _) (gStarSize_pos' d) ih (by simp only [qSize] at hA; omega)
      omega
  | @allR Γ' Δ' A q hF d ih =>
      have hA : qSize (QForm.all A) ≤ seqSize Γ' (QForm.all A :: Δ') :=
        qSize_le_seqSize_of_mem (Or.inr List.mem_cons_self)
      have h2 := qSize_openQ_top_le A
      show 1 + qSize (QForm.neg (openQ 0 .top A)) + (witnessTreeAux o N d).size ≤
        8 * (seqSize Γ' (QForm.all A :: Δ') + gStarSize d) ^ 3
      have h := cube_step (seqSize Γ' (QForm.all A :: Δ')) _ _
        (1 + qSize (QForm.neg (openQ 0 .top A)))
        (seqSize_pos _ _) (gStarSize_pos' d) ih (by simp only [qSize] at hA ⊢; omega)
      omega
  | @exR Γ' Δ' A B hB d ih =>
      have hEx : qSize (QForm.ex A) ≤ seqSize Γ' (QForm.ex A :: Δ') :=
        qSize_le_seqSize_of_mem (Or.inr List.mem_cons_self)
      have hI : qSize (openQ 0 B A) ≤ gStarSize d := Nat.le_trans
        (qSize_le_seqSize_of_mem (Or.inr List.mem_cons_self)) (gStarSize_ge_seqSize d).1
      have hW := qSize_witTerm_le A B
      have hL := witnessTreeAux_leaves o N d
      have hmap := size_mapLeaves_le (exRemap A B) (qSize (QForm.ex A) + qSize (witTerm A B))
        (fun δ ts => by
          unfold exRemap; split
          · show qSize (QForm.ex A) + qListSize (witTerm A B :: ts) ≤
              qSize δ + qListSize ts + (qSize (QForm.ex A) + qSize (witTerm A B))
            simp only [qListSize]; omega
          · show qSize δ + qListSize ts ≤ qSize δ + qListSize ts + _
            omega) (witnessTreeAux o N d)
      have hLc : (witnessTreeAux o N d).leaves * (qSize (QForm.ex A) + qSize (witTerm A B)) ≤
          gStarSize d * seqSize Γ' (QForm.ex A :: Δ') + gStarSize d * gStarSize d := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul hL (by omega)
      have hsr := selfRed_size (.ex A) (qSize (openQ 0 B A)) N (openQ 0 B A) [witTerm A B]
      have hsq : qSize (openQ 0 B A) * (qSize (openQ 0 B A) + 1) ≤
          gStarSize d * gStarSize d + gStarSize d := by
        rw [Nat.mul_succ]; exact Nat.add_le_add (Nat.mul_le_mul hI hI) hI
      have hs1 := seqSize_pos Γ' (QForm.ex A :: Δ')
      have hSd := gStarSize_pos' d
      have hSS : gStarSize d ≤ gStarSize d * gStarSize d := Nat.le_mul_of_pos_right _ hSd
      have hgoal : ∀ E, E ≤ 20 * (gStarSize d * gStarSize d) + 20 * (gStarSize d *
          seqSize Γ' (QForm.ex A :: Δ')) + 8 * seqSize Γ' (QForm.ex A :: Δ') →
          (witnessTreeAux o N d).size + E ≤ 8 * (seqSize Γ' (QForm.ex A :: Δ') + gStarSize d) ^ 3 :=
        fun E hE => cube_step _ _ _ E hs1 hSd ih hE
      show (exRStep o N A B (witnessTreeAux o N d)).size ≤
        8 * (seqSize Γ' (QForm.ex A :: Δ') + gStarSize d) ^ 3
      unfold exRStep
      split
      · have := hgoal ((1 + qSize (openQ 0 B A) + (selfRed (.ex A) (qSize (openQ 0 B A)) N
            (openQ 0 B A) [witTerm A B]).size) + (witnessTreeAux o N d).leaves *
            (qSize (QForm.ex A) + qSize (witTerm A B))) (by
              simp only [qListSize] at hsr
              omega)
        simp only [size]; omega
      · have := hgoal ((witnessTreeAux o N d).leaves * (qSize (QForm.ex A) + qSize (witTerm A B)))
          (by omega)
        omega

/-- Size of the initial checks. -/
theorem rootChecks_size (o N : Nat) (t : OracleTree) :
    ∀ L : List QForm, (rootChecks o N L t).size ≤ t.size + 7 * qListSize L * qListSize L
  | [] => by simp only [rootChecks, qListSize]; omega
  | δ :: L => by
      have ih := rootChecks_size o N t L
      have hsr := selfRed_size δ (qSize δ) N δ []
      have hδ := qSize_pos δ
      simp only [rootChecks, qListSize]
      split
      · simp only [size, qListSize] at hsr ⊢
        nlinarith
      · nlinarith

/-! ## Section 10: The Witnessing Theorems -/

/-- **Krajíček–Pudlák witnessing for `G_i^*` proofs with oracle-class cuts.** From a tree-like
proof whose cut formulas and antecedent formulas lie in `Σ^q_o ∪ Π^q_o`, and whose succedent
formulas lie in `Σ^q_o ∪ Π^q_o` or are strict `Σ^q_{o+1}` formulas, one constructs an oracle
decision tree with `Σ^q_o ∪ Π^q_o` queries and size `≤ 15 · (gStarSize π)^3` that, on every
assignment satisfying the antecedent, reports a succedent formula together with valid
quantifier-free witnesses, without changing the free variables of the reported formula. -/
theorem kp_low_cut_witnessing {o i : Nat} {Γ Δ : List QForm} (π : GStarProof i Γ Δ)
    (hcut : CutsIn (fun A => isSigOrPi o A = true) π) (hΓ : ∀ γ ∈ Γ, isSigOrPi o γ = true)
    (hΔ : ∀ δ ∈ Δ, isSigOrPi o δ = true ∨ IsStrictSigmaQ o δ) :
    ∃ T : OracleTree,
      T.QueriesIn (fun φ => isSigOrPi o φ = true) ∧ T.size ≤ 15 * gStarSize π ^ 3 ∧
      ∀ ρ : Nat → Bool, (∀ γ ∈ Γ, qEval ρ γ = true) →
        (T.run ρ).2.1 ∈ Δ ∧ WitOK (T.run ρ).1 (T.run ρ).2.1 (T.run ρ).2.2 ∧
        (∀ t ∈ (T.run ρ).2.2, IsQFree t = true) ∧
        ∀ v, usesVarQ v (T.run ρ).2.1 = true → (T.run ρ).1 v = ρ v := by
  obtain ⟨N, hN⟩ := exists_proof_var_bound π
  refine ⟨witnessTree o N π, ?_, ?_, fun ρ hρ => ?_⟩
  · exact rootChecks_queries o N _ (witnessTreeAux_queries o N π hcut ⟨hΓ, hΔ⟩) Δ
  · have h1 := rootChecks_size o N (witnessTreeAux o N π) Δ
    have h2 := witnessTreeAux_size o N π
    have h3 : qListSize Δ ≤ gStarSize π := by
      have := (gStarSize_ge_seqSize π).1; simp only [seqSize] at this; omega
    have h4 := gStarSize_pos' π
    have h5 : qListSize Δ * qListSize Δ ≤ gStarSize π ^ 3 := by
      calc qListSize Δ * qListSize Δ ≤ gStarSize π * gStarSize π := Nat.mul_le_mul h3 h3
        _ ≤ gStarSize π ^ 3 := by
          rw [show gStarSize π ^ 3 = gStarSize π * gStarSize π * gStarSize π by ring]
          exact Nat.le_mul_of_pos_right _ h4
    unfold witnessTree
    nlinarith
  · have hroot := allNodes_root π hN
    exact rootChecks_correct o N Δ ρ _ Δ (fun δ hδ => ⟨hδ, hroot δ (Or.inr hδ)⟩)
      (fun hf => witnessTreeAux_correct o N π hcut hN ρ
        ⟨fun γ hγ => ⟨hΓ γ hγ, hρ γ hγ⟩, fun δ hδ => ⟨hΔ δ hδ, hf δ hδ⟩⟩)

/-- **Witnessing for `G_o^*` proofs of strict `Σ^q_{o+1}` sequents.** In a `G_o^*` proof every cut
formula lies in `Σ^q_o`, so the cut hypothesis of `kp_low_cut_witnessing` holds automatically. -/
theorem kp_gStar_witnessing_rank {o : Nat} {Γ Δ : List QForm} (π : GStarProof o Γ Δ)
    (hΓ : ∀ γ ∈ Γ, isSigOrPi o γ = true) (hΔ : ∀ δ ∈ Δ, IsStrictSigmaQ o δ) :
    ∃ T : OracleTree,
      T.QueriesIn (fun φ => isSigOrPi o φ = true) ∧ T.size ≤ 15 * gStarSize π ^ 3 ∧
      ∀ ρ : Nat → Bool, (∀ γ ∈ Γ, qEval ρ γ = true) →
        (T.run ρ).2.1 ∈ Δ ∧ WitOK (T.run ρ).1 (T.run ρ).2.1 (T.run ρ).2.2 ∧
        (∀ t ∈ (T.run ρ).2.2, IsQFree t = true) ∧
        ∀ v, usesVarQ v (T.run ρ).2.1 = true → (T.run ρ).1 v = ρ v :=
  kp_low_cut_witnessing π (cutsIn_of_gStar_rank π) hΓ (fun δ hδ => Or.inr (hΔ δ hδ))

/-- **Boolean witnessing for `G_0^*`.** From a `G_0^*` proof (quantifier-free cuts) of a sequent
with quantifier-free antecedent and strict `Σ^q_1` succedent, one constructs a decision tree whose
tests and assignments are all quantifier-free formulas, of size `≤ 15 · (gStarSize π)^3`, that
computes quantifier-free witnesses for some succedent formula on every satisfying assignment. -/
theorem kp_g0Star_boolean_witnessing {Γ Δ : List QForm} (π : GStarProof 0 Γ Δ)
    (hΓ : ∀ γ ∈ Γ, IsQFree γ = true) (hΔ : ∀ δ ∈ Δ, IsStrictSigmaQ 0 δ) :
    ∃ T : OracleTree,
      T.QueriesIn (fun φ => IsQFree φ = true) ∧ T.size ≤ 15 * gStarSize π ^ 3 ∧
      ∀ ρ : Nat → Bool, (∀ γ ∈ Γ, qEval ρ γ = true) →
        (T.run ρ).2.1 ∈ Δ ∧ WitOK (T.run ρ).1 (T.run ρ).2.1 (T.run ρ).2.2 ∧
        (∀ t ∈ (T.run ρ).2.2, IsQFree t = true) ∧
        ∀ v, usesVarQ v (T.run ρ).2.1 = true → (T.run ρ).1 v = ρ v := by
  obtain ⟨T, hq, hs, hc⟩ :=
    kp_gStar_witnessing_rank π (fun γ hγ => by rw [isSigOrPi_zero]; exact hΓ γ hγ) hΔ
  refine ⟨T, ?_, hs, hc⟩
  have key : ∀ t : OracleTree, t.QueriesIn (fun φ => isSigOrPi 0 φ = true) →
      t.QueriesIn (fun φ => IsQFree φ = true) := by
    intro t; induction t with
    | leaf => exact fun _ => trivial
    | query φ _ _ ih₁ ih₂ =>
        exact fun h => ⟨by show IsQFree φ = true; rw [← isSigOrPi_zero]; exact h.1, ih₁ h.2.1,
          ih₂ h.2.2⟩
    | assign _ φ _ ih =>
        exact fun h => ⟨by show IsQFree φ = true; rw [← isSigOrPi_zero]; exact h.1, ih h.2⟩
  exact key T hq

/-- The reported witnesses certify the truth of the reported formula in the original assignment:
the witnessing procedure is in particular a constructive soundness proof for the proved sequent. -/
theorem kp_witness_certifies {o i : Nat} {Γ Δ : List QForm} (π : GStarProof i Γ Δ)
    (hcut : CutsIn (fun A => isSigOrPi o A = true) π) (hΓ : ∀ γ ∈ Γ, isSigOrPi o γ = true)
    (hΔ : ∀ δ ∈ Δ, isSigOrPi o δ = true ∨ IsStrictSigmaQ o δ) (ρ : Nat → Bool)
    (hρ : ∀ γ ∈ Γ, qEval ρ γ = true) : ∃ δ ∈ Δ, qEval ρ δ = true := by
  obtain ⟨T, -, -, hc⟩ := kp_low_cut_witnessing π hcut hΓ hΔ
  obtain ⟨hm, hw, hq, ha⟩ := hc ρ hρ
  refine ⟨_, hm, ?_⟩
  have hlc : lcQ 0 (T.run ρ).2.1 = true := by
    rcases hΔ _ hm with h | h
    · exact lcQ_of_isSigOrPi h
    · exact lcQ_of_isStrictSigmaQ h
  have h1 := qEval_of_instT _ _ hlc hq hw.1
  have h2 : qEval (T.run ρ).1 (T.run ρ).2.1 = qEval ρ (T.run ρ).2.1 := evalQ_congr_vars _ [] ha
  rw [h2] at h1
  exact h1

end PNP.KrajicekPudlakQPC
