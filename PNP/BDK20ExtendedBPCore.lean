/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BDK20Depth1LKSimTheorem

/-!
# Buss–Das–Knop (2020): Extended Decision-Tree & Branching-Program Sequent Calculi (`eLDT`, `eLNDT`)

This module formalizes Section 5 of Sam Buss, Anupam Das, and Alexander Knop (*CSL 2020*,
LIPIcs Vol. 152, pp. 12:1–12:17, `doi:10.4230/LIPIcs.CSL.2020.12`):

1. **Section 1 — Extended Formulas & Acyclic Extension Environments (Definitions 5.1–5.3):**
   - `EDTForm n` and `ENDTForm n` with extension variables `e_i` disjoint from Boolean literals,
     acyclic extension environments `EDTExtEnv n` and `ENDTExtEnv n` (`e_i ↔ A_i` using only `e_j`
     with `j < i`), well-founded evaluation semantics, and faithful embeddings from `DTForm`/`NDTForm`.
2. **Section 2 — `eLDT` & `eLNDT` Sequent Calculi, Buffers, & Sound `CNFProofSystem`s (Definition 5.4):**
   - DAG-like `eLDT` and `eLNDT` proofs with extension unfolding rules `extL`/`extR`, unconditional
     soundness (`eldt_sound`, `elndt_sound`), append-only proof buffers (`ELDTBuf`, `ELNDTBuf`),
     embedding `eLDT ≤_p eLNDT`, `LDT ≤_p eLDT`, and `CNFProofSystem` instances `eLDTCNFSystem`
     and `eLNDTCNFSystem`.
3. **Section 3 — Deterministic & Nondeterministic Branching Programs & Example 5.5 (`AtLeast2of4`):**
   - Explicit acyclic DAG branching programs `DetBP n` and `NondetBP n` with linear-size,
     semantics-preserving bidirectional translations to `EDTForm`/`ENDTForm` over `ExtEnv`.
   - Ordered branching program (OBDD) verification of Buss–Das–Knop Example 5.5 (`AtLeast2of4`).
4. **Section 4 — Leaf Substitution, Lemma 5.10 (a)–(f), & Lemma 5.11 (Definitions 5.6–5.7):**
   - `substLeaf0`, `substLeaf1`, `envSubst0`, `envSubst1` with exact disjunction/conjunction
     semantics, cut-free polynomial-size `eLDT` proofs of all six sequents of Lemma 5.10 (a)–(f),
     and cut-free polynomial-size `eLDT` extension-variable renaming equivalence (Lemma 5.11).

## Literature Reference

- S. Buss, A. Das, & A. Knop, *Proof Complexity of Systems of (Non-Deterministic) Decision Trees
  and Branching Programs*, *28th EACSL Annual Conference on Computer Science Logic (CSL 2020)*,
  LIPIcs Vol. 152, pp. 12:1–12:17, `doi:10.4230/LIPIcs.CSL.2020.12`.
-/

set_option autoImplicit false

namespace PNP.BDK20ExtendedBPCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates)
open PNP.BDK20DecisionTreeSequentCore
open PNP.BDK20Depth1LKSimTheorem

/-! ## Section 1: Extended Decision-Tree Formulas & Acyclic Extension Environments -/

/-- Extended deterministic decision-tree (`eDT`) formula over `n` Boolean variables (Buss–Das–Knop
Definition 5.1): constants `0`/`1`, atomic literals `p`, extension variables `e_i` (disjoint from
Boolean literals), and literal-conditioned branching `ite lo p hi`. Decision literals `p` may never
be extension variables. -/
inductive EDTForm (n : Nat) where
  | const (b : Bool)
  | atom (p : Lit n)
  | ext (i : Nat)
  | ite (lo : EDTForm n) (p : Lit n) (hi : EDTForm n)
  deriving DecidableEq, Repr

/-- Syntactic size of an `EDTForm n` (`≥ 1`). -/
def EDTForm.size {n : Nat} : EDTForm n → Nat
  | .const _ => 1
  | .atom _ => 1
  | .ext _ => 1
  | .ite lo _ hi => lo.size + hi.size + 1

/-- Every `EDTForm` has syntactic size at least `1`. -/
theorem EDTForm.size_pos {n : Nat} : ∀ A : EDTForm n, 1 ≤ A.size
  | .const _ => Nat.le_refl 1
  | .atom _ => Nat.le_refl 1
  | .ext _ => Nat.le_refl 1
  | .ite _ _ _ => by dsimp only [EDTForm.size]; omega

/-- Predicate checking that every extension variable occurring in `A` has index `< bound`. -/
def EDTForm.extVarsLt {n : Nat} (bound : Nat) : EDTForm n → Bool
  | .const _ => true
  | .atom _ => true
  | .ext i => decide (i < bound)
  | .ite lo _ hi => lo.extVarsLt bound && hi.extVarsLt bound

/-- Monotonicity of `EDTForm.extVarsLt` in the upper bound. -/
theorem EDTForm.extVarsLt_mono {n : Nat} {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ A : EDTForm n, A.extVarsLt b₁ = true → A.extVarsLt b₂ = true
  | .const _, _ => rfl
  | .atom _, _ => rfl
  | .ext i, h => by
      simp only [EDTForm.extVarsLt, decide_eq_true_eq] at h ⊢; omega
  | .ite lo _ hi, h => by
      simp only [EDTForm.extVarsLt, Bool.and_eq_true] at h ⊢
      exact ⟨lo.extVarsLt_mono hle h.1, hi.extVarsLt_mono hle h.2⟩

/-- Uniform renaming of extension variables inside an `EDTForm n`. -/
def EDTForm.rename {n : Nat} (f : Nat → Nat) : EDTForm n → EDTForm n
  | .const b => .const b
  | .atom p => .atom p
  | .ext i => .ext (f i)
  | .ite lo p hi => .ite (lo.rename f) p (hi.rename f)

/-- `EDTForm.rename` preserves syntactic size identically. -/
theorem EDTForm.size_rename {n : Nat} (f : Nat → Nat) :
    ∀ A : EDTForm n, (A.rename f).size = A.size
  | .const _ => rfl
  | .atom _ => rfl
  | .ext _ => rfl
  | .ite lo _ hi => by simp [EDTForm.rename, EDTForm.size, lo.size_rename f, hi.size_rename f]

/-- Identity renaming is the identity function on `EDTForm n`. -/
theorem EDTForm.rename_id {n : Nat} : ∀ A : EDTForm n, A.rename id = A
  | .const _ => rfl
  | .atom _ => rfl
  | .ext _ => rfl
  | .ite lo _ hi => by simp [EDTForm.rename, lo.rename_id, hi.rename_id]

/-- Evaluating an `EDTForm n` given a Boolean assignment `α` and extension-variable valuation `ρe`. -/
def EDTForm.evalWith {n : Nat} (α : Assignment n) (ρe : Nat → Bool) : EDTForm n → Bool
  | .const b => b
  | .atom p => p.eval α
  | .ext i => ρe i
  | .ite lo p hi => if p.eval α then hi.evalWith α ρe else lo.evalWith α ρe

/-- Congruence of `EDTForm.evalWith` for valuations agreeing below `bound`. -/
theorem EDTForm.evalWith_congr_lt {n : Nat} (α : Assignment n) (ρ₁ ρ₂ : Nat → Bool)
    (bound : Nat) (heq : ∀ j < bound, ρ₁ j = ρ₂ j) :
    ∀ A : EDTForm n, A.extVarsLt bound = true → A.evalWith α ρ₁ = A.evalWith α ρ₂
  | .const _, _ => rfl
  | .atom _, _ => rfl
  | .ext i, h => heq i (of_decide_eq_true h)
  | .ite lo p hi, h => by
      simp only [EDTForm.extVarsLt, Bool.and_eq_true] at h
      simp only [EDTForm.evalWith, lo.evalWith_congr_lt α ρ₁ ρ₂ bound heq h.1,
        hi.evalWith_congr_lt α ρ₁ ρ₂ bound heq h.2]

/-- Generic index-bounded acyclicity checker over a list. -/
private def acyclicListAux {α : Type} (p : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | off, a :: rest => p off a && acyclicListAux p (off + 1) rest

private theorem acyclicListAux_iff {α : Type} (p : Nat → α → Bool) :
    ∀ (off : Nat) (xs : List α),
      acyclicListAux p off xs = true ↔
        ∀ (i : Nat) (a : α), xs[i]? = some a → p (off + i) a = true
  | _, [] => by simp [acyclicListAux]
  | off, a :: rest => by
      simp only [acyclicListAux, Bool.and_eq_true, acyclicListAux_iff p (off + 1) rest]
      constructor
      · rintro ⟨h0, hr⟩ i x hx
        cases i with
        | zero => simp at hx; subst hx; simpa using h0
        | succ j =>
            simp only [List.getElem?_cons_succ] at hx
            have := hr j x hx; rwa [Nat.add_right_comm, Nat.add_assoc] at this
      · intro h
        refine ⟨by simpa using h 0 a rfl, fun j x hx => ?_⟩
        have := h (j + 1) x (by simpa using hx); rwa [Nat.add_assoc, Nat.add_comm 1 j]

/-- Auxiliary acyclicity checker starting at extension index `off`. -/
def acyclicEDTDefsAux {n : Nat} : Nat → List (EDTForm n) → Bool :=
  acyclicListAux EDTForm.extVarsLt

/-- Acyclicity predicate for an extension definition list `defs`: entry `i` uses only `e_j`
with `j < i`. -/
def acyclicEDTDefs {n : Nat} (defs : List (EDTForm n)) : Bool :=
  acyclicEDTDefsAux 0 defs

/-- Characterization of `acyclicEDTDefsAux` by pointwise indexing. -/
theorem acyclicEDTDefsAux_iff {n : Nat} (off : Nat) (defs : List (EDTForm n)) :
    acyclicEDTDefsAux off defs = true ↔
      ∀ (i : Nat) (A : EDTForm n), defs[i]? = some A → A.extVarsLt (off + i) = true :=
  acyclicListAux_iff EDTForm.extVarsLt off defs

/-- Characterization of `acyclicEDTDefs`: every `defs[i]` uses only extension variables `< i`. -/
theorem acyclicEDTDefs_iff {n : Nat} (defs : List (EDTForm n)) :
    acyclicEDTDefs defs = true ↔
      ∀ (i : Nat) (A : EDTForm n), defs[i]? = some A → A.extVarsLt i = true := by
  simpa [acyclicEDTDefs] using acyclicEDTDefsAux_iff 0 defs

/-- Acyclicity distributes across list concatenation. -/
theorem acyclicEDTDefsAux_append {n : Nat} :
    ∀ (off : Nat) (d₁ d₂ : List (EDTForm n)),
      acyclicEDTDefsAux off (d₁ ++ d₂) =
        (acyclicEDTDefsAux off d₁ && acyclicEDTDefsAux (off + d₁.length) d₂)
  | _, [], _ => by simp [acyclicEDTDefsAux, acyclicListAux]
  | off, A :: rest, d₂ => by
      have ih := acyclicEDTDefsAux_append (off + 1) rest d₂
      change (A.extVarsLt off && acyclicEDTDefsAux (off + 1) (rest ++ d₂)) =
        ((A.extVarsLt off && acyclicEDTDefsAux (off + 1) rest) &&
          acyclicEDTDefsAux (off + (rest.length + 1)) d₂)
      rw [ih, Bool.and_assoc, show off + 1 + rest.length = off + (rest.length + 1) by omega]

/-- Acyclic extension environment `{e_i ↔ A_i}_{i < m}` for `eLDT` (Buss–Das–Knop §5.1). -/
structure EDTExtEnv (n : Nat) where
  defs : List (EDTForm n)
  acyclic : acyclicEDTDefs defs = true
  deriving DecidableEq, Repr

/-- Empty `eLDT` extension environment. -/
def EDTExtEnv.empty (n : Nat) : EDTExtEnv n :=
  ⟨[], rfl⟩

/-- Syntactic size of an `EDTExtEnv n` (counting `1` for each LHS `e_i` plus its RHS size). -/
def EDTExtEnv.size {n : Nat} (env : EDTExtEnv n) : Nat :=
  (env.defs.map (fun A => A.size + 1)).sum

/-- The number of extension definitions is at most `env.size`. -/
theorem EDTExtEnv.length_le_size {n : Nat} (env : EDTExtEnv n) : env.defs.length ≤ env.size := by
  dsimp only [EDTExtEnv.size]
  induction env.defs with
  | nil => simp
  | cons A rest ih =>
      have := A.size_pos
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- Bottom-up well-founded evaluation of extension variable `e_i` under `defs` and `α`. -/
def evalEDTExtVal {n : Nat} (α : Assignment n) (defs : List (EDTForm n)) (i : Nat) : Bool :=
  match defs[i]? with
  | none => false
  | some A => A.evalWith α (fun j => if j < i then evalEDTExtVal α defs j else false)
termination_by i

/-- Under acyclicity, `evalEDTExtVal α defs i` equals the evaluation of `defs[i]`. -/
theorem evalEDTExtVal_eq {n : Nat} (α : Assignment n) (defs : List (EDTForm n))
    {i : Nat} {A : EDTForm n} (hdef : defs[i]? = some A) (hacyc : A.extVarsLt i = true) :
    evalEDTExtVal α defs i = A.evalWith α (evalEDTExtVal α defs) := by
  rw [evalEDTExtVal.eq_def, hdef]
  exact A.evalWith_congr_lt α _ _ i (fun j hj => by simp [hj]) hacyc

/-- Appending new definitions on the right preserves `evalEDTExtVal` on all existing indices. -/
theorem evalEDTExtVal_append {n : Nat} (α : Assignment n) (d₁ d₂ : List (EDTForm n)) :
    ∀ i < d₁.length, evalEDTExtVal α (d₁ ++ d₂) i = evalEDTExtVal α d₁ i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi
      rw [evalEDTExtVal.eq_def, evalEDTExtVal.eq_def, List.getElem?_append_left hi]
      cases hdef : d₁[i]? with
      | none => rfl
      | some A =>
          have hcongr : ∀ (X : EDTForm n),
              X.evalWith α (fun j => if j < i then evalEDTExtVal α (d₁ ++ d₂) j else false) =
              X.evalWith α (fun j => if j < i then evalEDTExtVal α d₁ j else false) := by
            intro X
            induction X with
            | const _ => rfl
            | atom _ => rfl
            | ext j =>
                dsimp only [EDTForm.evalWith]
                split
                · rename_i hj; exact ih j hj (Nat.lt_trans hj hi)
                · rfl
            | ite lo p hi' ihl ihr => dsimp only [EDTForm.evalWith]; rw [ihl, ihr]
          exact hcongr A

/-- Boolean evaluation of an `EDTForm n` relative to an acyclic extension environment `env`. -/
def EDTForm.eval {n : Nat} (env : EDTExtEnv n) (α : Assignment n) (A : EDTForm n) : Bool :=
  A.evalWith α (evalEDTExtVal α env.defs)

/-- Extension-definition semantic soundness: `e_i` evaluates identically to `env.defs[i]`. -/
theorem EDTForm.eval_ext_eq {n : Nat} (env : EDTExtEnv n) (α : Assignment n)
    {i : Nat} {A : EDTForm n} (hdef : env.defs[i]? = some A) :
    (EDTForm.ext i).eval env α = A.eval env α :=
  evalEDTExtVal_eq α env.defs hdef ((acyclicEDTDefs_iff env.defs).mp env.acyclic i A hdef)

/-- Canonical embedding of plain decision trees `DTForm n` into `EDTForm n`. -/
def dtToEDT {n : Nat} : DTForm n → EDTForm n
  | .const b => .const b
  | .atom p => .atom p
  | .ite lo p hi => .ite (dtToEDT lo) p (dtToEDT hi)

/-- Embedded `DTForm`s contain no extension variables (`extVarsLt bound = true` for any `bound`). -/
theorem dtToEDT_extVarsLt {n : Nat} (bound : Nat) :
    ∀ A : DTForm n, (dtToEDT A).extVarsLt bound = true
  | .const _ => rfl
  | .atom _ => rfl
  | .ite lo _ hi => by
      simp [dtToEDT, EDTForm.extVarsLt, dtToEDT_extVarsLt bound lo, dtToEDT_extVarsLt bound hi]

/-- `dtToEDT` preserves Boolean semantics under any extension environment. -/
theorem eval_dtToEDT {n : Nat} (env : EDTExtEnv n) (α : Assignment n) :
    ∀ A : DTForm n, (dtToEDT A).eval env α = A.eval α
  | .const _ => rfl
  | .atom _ => rfl
  | .ite lo p hi => by
      dsimp only [dtToEDT, EDTForm.eval, EDTForm.evalWith, DTForm.eval]
      have h1 := eval_dtToEDT env α lo; have h2 := eval_dtToEDT env α hi
      dsimp only [EDTForm.eval] at h1 h2; rw [h1, h2]

/-- `dtToEDT` preserves syntactic size identically. -/
theorem size_dtToEDT {n : Nat} : ∀ A : DTForm n, (dtToEDT A).size = A.size
  | .const _ => rfl
  | .atom _ => rfl
  | .ite lo _ hi => by simp [dtToEDT, EDTForm.size, DTForm.size, size_dtToEDT lo, size_dtToEDT hi]

/-- Extended nondeterministic decision-tree (`eNDT`) formula over `n` Boolean variables
(Buss–Das–Knop Definition 5.2): `eDT` constructors plus binary disjunction `or`. -/
inductive ENDTForm (n : Nat) where
  | const (b : Bool)
  | atom (p : Lit n)
  | ext (i : Nat)
  | ite (lo : ENDTForm n) (p : Lit n) (hi : ENDTForm n)
  | or (A B : ENDTForm n)
  deriving DecidableEq, Repr

/-- Syntactic size of an `ENDTForm n` (`≥ 1`). -/
def ENDTForm.size {n : Nat} : ENDTForm n → Nat
  | .const _ => 1
  | .atom _ => 1
  | .ext _ => 1
  | .ite lo _ hi => lo.size + hi.size + 1
  | .or A B => A.size + B.size + 1

/-- Every `ENDTForm` has syntactic size at least `1`. -/
theorem ENDTForm.size_pos {n : Nat} : ∀ A : ENDTForm n, 1 ≤ A.size
  | .const _ => Nat.le_refl 1
  | .atom _ => Nat.le_refl 1
  | .ext _ => Nat.le_refl 1
  | .ite _ _ _ => by dsimp only [ENDTForm.size]; omega
  | .or _ _ => by dsimp only [ENDTForm.size]; omega

/-- Predicate checking that every extension variable occurring in an `ENDTForm` is `< bound`. -/
def ENDTForm.extVarsLt {n : Nat} (bound : Nat) : ENDTForm n → Bool
  | .const _ => true
  | .atom _ => true
  | .ext i => decide (i < bound)
  | .ite lo _ hi => lo.extVarsLt bound && hi.extVarsLt bound
  | .or A B => A.extVarsLt bound && B.extVarsLt bound

/-- Monotonicity of `ENDTForm.extVarsLt`. -/
theorem ENDTForm.extVarsLt_mono {n : Nat} {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ A : ENDTForm n, A.extVarsLt b₁ = true → A.extVarsLt b₂ = true
  | .const _, _ => rfl
  | .atom _, _ => rfl
  | .ext i, h => by simp only [ENDTForm.extVarsLt, decide_eq_true_eq] at h ⊢; omega
  | .ite lo _ hi, h => by
      simp only [ENDTForm.extVarsLt, Bool.and_eq_true] at h ⊢
      exact ⟨lo.extVarsLt_mono hle h.1, hi.extVarsLt_mono hle h.2⟩
  | .or A B, h => by
      simp only [ENDTForm.extVarsLt, Bool.and_eq_true] at h ⊢
      exact ⟨A.extVarsLt_mono hle h.1, B.extVarsLt_mono hle h.2⟩

/-- Evaluation of an `ENDTForm n` given assignment `α` and extension valuation `ρe`. -/
def ENDTForm.evalWith {n : Nat} (α : Assignment n) (ρe : Nat → Bool) : ENDTForm n → Bool
  | .const b => b
  | .atom p => p.eval α
  | .ext i => ρe i
  | .ite lo p hi => if p.eval α then hi.evalWith α ρe else lo.evalWith α ρe
  | .or A B => A.evalWith α ρe || B.evalWith α ρe

/-- Congruence of `ENDTForm.evalWith` for valuations agreeing below `bound`. -/
theorem ENDTForm.evalWith_congr_lt {n : Nat} (α : Assignment n) (ρ₁ ρ₂ : Nat → Bool)
    (bound : Nat) (heq : ∀ j < bound, ρ₁ j = ρ₂ j) :
    ∀ A : ENDTForm n, A.extVarsLt bound = true → A.evalWith α ρ₁ = A.evalWith α ρ₂
  | .const _, _ => rfl
  | .atom _, _ => rfl
  | .ext i, h => heq i (of_decide_eq_true h)
  | .ite lo p hi, h => by
      simp only [ENDTForm.extVarsLt, Bool.and_eq_true] at h
      simp only [ENDTForm.evalWith, lo.evalWith_congr_lt α ρ₁ ρ₂ bound heq h.1,
        hi.evalWith_congr_lt α ρ₁ ρ₂ bound heq h.2]
  | .or A B, h => by
      simp only [ENDTForm.extVarsLt, Bool.and_eq_true] at h
      simp only [ENDTForm.evalWith, A.evalWith_congr_lt α ρ₁ ρ₂ bound heq h.1,
        B.evalWith_congr_lt α ρ₁ ρ₂ bound heq h.2]

/-- Auxiliary acyclicity checker for `ENDTForm` extension definitions. -/
def acyclicENDTDefsAux {n : Nat} : Nat → List (ENDTForm n) → Bool :=
  acyclicListAux ENDTForm.extVarsLt

/-- Acyclicity predicate for an `eLNDT` extension definition list. -/
def acyclicENDTDefs {n : Nat} (defs : List (ENDTForm n)) : Bool :=
  acyclicENDTDefsAux 0 defs

/-- Characterization of `acyclicENDTDefsAux` by pointwise indexing. -/
theorem acyclicENDTDefsAux_iff {n : Nat} (off : Nat) (defs : List (ENDTForm n)) :
    acyclicENDTDefsAux off defs = true ↔
      ∀ (i : Nat) (A : ENDTForm n), defs[i]? = some A → A.extVarsLt (off + i) = true :=
  acyclicListAux_iff ENDTForm.extVarsLt off defs

/-- Characterization of `acyclicENDTDefs`. -/
theorem acyclicENDTDefs_iff {n : Nat} (defs : List (ENDTForm n)) :
    acyclicENDTDefs defs = true ↔
      ∀ (i : Nat) (A : ENDTForm n), defs[i]? = some A → A.extVarsLt i = true := by
  simpa [acyclicENDTDefs] using acyclicENDTDefsAux_iff 0 defs

/-- Acyclic extension environment for `eLNDT`. -/
structure ENDTExtEnv (n : Nat) where
  defs : List (ENDTForm n)
  acyclic : acyclicENDTDefs defs = true
  deriving DecidableEq, Repr

/-- Syntactic size of an `ENDTExtEnv n`. -/
def ENDTExtEnv.size {n : Nat} (env : ENDTExtEnv n) : Nat :=
  (env.defs.map (fun A => A.size + 1)).sum

/-- Number of extension definitions is bounded by `env.size`. -/
theorem ENDTExtEnv.length_le_size {n : Nat} (env : ENDTExtEnv n) : env.defs.length ≤ env.size := by
  dsimp only [ENDTExtEnv.size]
  induction env.defs with
  | nil => simp
  | cons A rest ih =>
      have := A.size_pos
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- Well-founded evaluation of extension variable `e_i` under `ENDTForm` definitions. -/
def evalENDTExtVal {n : Nat} (α : Assignment n) (defs : List (ENDTForm n)) (i : Nat) : Bool :=
  match defs[i]? with
  | none => false
  | some A => A.evalWith α (fun j => if j < i then evalENDTExtVal α defs j else false)
termination_by i

/-- Under acyclicity, `evalENDTExtVal α defs i` agrees with `defs[i]`. -/
theorem evalENDTExtVal_eq {n : Nat} (α : Assignment n) (defs : List (ENDTForm n))
    {i : Nat} {A : ENDTForm n} (hdef : defs[i]? = some A) (hacyc : A.extVarsLt i = true) :
    evalENDTExtVal α defs i = A.evalWith α (evalENDTExtVal α defs) := by
  rw [evalENDTExtVal.eq_def, hdef]
  exact A.evalWith_congr_lt α _ _ i (fun j hj => by simp [hj]) hacyc

/-- Boolean evaluation of an `ENDTForm n` relative to an acyclic `ENDTExtEnv n`. -/
def ENDTForm.eval {n : Nat} (env : ENDTExtEnv n) (α : Assignment n) (A : ENDTForm n) : Bool :=
  A.evalWith α (evalENDTExtVal α env.defs)

/-- Extension-definition soundness for `ENDTForm`. -/
theorem ENDTForm.eval_ext_eq {n : Nat} (env : ENDTExtEnv n) (α : Assignment n)
    {i : Nat} {A : ENDTForm n} (hdef : env.defs[i]? = some A) :
    (ENDTForm.ext i).eval env α = A.eval env α :=
  evalENDTExtVal_eq α env.defs hdef ((acyclicENDTDefs_iff env.defs).mp env.acyclic i A hdef)

/-- Canonical embedding of `EDTForm n` into `ENDTForm n`. -/
def EDTForm.toENDT {n : Nat} : EDTForm n → ENDTForm n
  | .const b => .const b
  | .atom p => .atom p
  | .ext i => .ext i
  | .ite lo p hi => .ite lo.toENDT p hi.toENDT

/-- `EDTForm.toENDT` preserves `extVarsLt`. -/
theorem EDTForm.toENDT_extVarsLt {n : Nat} (bound : Nat) :
    ∀ A : EDTForm n, A.toENDT.extVarsLt bound = A.extVarsLt bound
  | .const _ => rfl
  | .atom _ => rfl
  | .ext _ => rfl
  | .ite lo _ hi => by
      simp [EDTForm.toENDT, ENDTForm.extVarsLt, EDTForm.extVarsLt,
        lo.toENDT_extVarsLt, hi.toENDT_extVarsLt]

/-- `EDTForm.toENDT` preserves syntactic size identically. -/
theorem EDTForm.size_toENDT {n : Nat} : ∀ A : EDTForm n, A.toENDT.size = A.size
  | .const _ => rfl
  | .atom _ => rfl
  | .ext _ => rfl
  | .ite lo _ hi => by
      simp [EDTForm.toENDT, ENDTForm.size, EDTForm.size, lo.size_toENDT, hi.size_toENDT]

/-- `EDTForm.toENDT` preserves `evalWith`. -/
theorem EDTForm.evalWith_toENDT {n : Nat} (α : Assignment n) (ρe : Nat → Bool) :
    ∀ A : EDTForm n, A.toENDT.evalWith α ρe = A.evalWith α ρe
  | .const _ => rfl
  | .atom _ => rfl
  | .ext _ => rfl
  | .ite lo _ hi => by
      simp [EDTForm.toENDT, ENDTForm.evalWith, EDTForm.evalWith,
        lo.evalWith_toENDT, hi.evalWith_toENDT]

/-- Lift an `EDTExtEnv n` to an `ENDTExtEnv n`. -/
def EDTExtEnv.toENDT {n : Nat} (env : EDTExtEnv n) : ENDTExtEnv n where
  defs := env.defs.map EDTForm.toENDT
  acyclic := by
    rw [acyclicENDTDefs_iff]
    intro i A hA
    rw [List.getElem?_map] at hA
    cases hdef : env.defs[i]? with
    | none => rw [hdef] at hA; cases hA
    | some D =>
        rw [hdef] at hA; cases hA
        rw [D.toENDT_extVarsLt]
        exact (acyclicEDTDefs_iff env.defs).mp env.acyclic i D hdef

/-- `EDTExtEnv.toENDT` preserves environment size identically. -/
theorem EDTExtEnv.size_toENDT {n : Nat} (env : EDTExtEnv n) : env.toENDT.size = env.size := by
  dsimp only [EDTExtEnv.toENDT, ENDTExtEnv.size, EDTExtEnv.size]
  rw [List.map_map]
  congr 1; apply List.map_congr_left; intro A _; exact congrArg (· + 1) A.size_toENDT

/-- `EDTForm.toENDT` preserves evaluation under `env.toENDT`. -/
theorem EDTForm.eval_toENDT {n : Nat} (env : EDTExtEnv n) (α : Assignment n) (A : EDTForm n) :
    A.toENDT.eval env.toENDT α = A.eval env α := by
  have hval : ∀ i, evalENDTExtVal α env.toENDT.defs i = evalEDTExtVal α env.defs i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
        rw [evalENDTExtVal.eq_def, evalEDTExtVal.eq_def]
        dsimp only [EDTExtEnv.toENDT]
        rw [List.getElem?_map]
        cases hdef : env.defs[i]? with
        | none => rfl
        | some D =>
            dsimp only [Option.map_some]
            rw [D.evalWith_toENDT]
            have hcongr : ∀ (X : EDTForm n),
                X.evalWith α (fun j => if j < i then evalENDTExtVal α (env.defs.map EDTForm.toENDT) j
                  else false) =
                X.evalWith α (fun j => if j < i then evalEDTExtVal α env.defs j else false) := by
              intro X
              induction X with
              | const _ => rfl
              | atom _ => rfl
              | ext j =>
                  dsimp only [EDTForm.evalWith]
                  split
                  · rename_i hj; exact ih j hj
                  · rfl
              | ite lo _ hi ihl ihr => dsimp only [EDTForm.evalWith]; rw [ihl, ihr]
            exact hcongr D
  dsimp only [ENDTForm.eval, EDTForm.eval]
  rw [A.evalWith_toENDT]
  have hfn : evalENDTExtVal α env.toENDT.defs = evalEDTExtVal α env.defs := funext hval
  rw [hfn]

/-- Canonical embedding of plain `NDTForm n` into `ENDTForm n`. -/
def ndtToENDT {n : Nat} : NDTForm n → ENDTForm n
  | .const b => .const b
  | .atom p => .atom p
  | .ite lo p hi => .ite (ndtToENDT lo) p (ndtToENDT hi)
  | .or A B => .or (ndtToENDT A) (ndtToENDT B)

/-- `ndtToENDT` preserves Boolean evaluation under any `ENDTExtEnv`. -/
theorem eval_ndtToENDT {n : Nat} (env : ENDTExtEnv n) (α : Assignment n) :
    ∀ A : NDTForm n, (ndtToENDT A).eval env α = A.eval α
  | .const _ => rfl
  | .atom _ => rfl
  | .ite lo p hi => by
      dsimp only [ndtToENDT, ENDTForm.eval, ENDTForm.evalWith, NDTForm.eval]
      have h1 := eval_ndtToENDT env α lo; have h2 := eval_ndtToENDT env α hi
      dsimp only [ENDTForm.eval] at h1 h2; rw [h1, h2]
  | .or A B => by
      dsimp only [ndtToENDT, ENDTForm.eval, ENDTForm.evalWith, NDTForm.eval]
      have h1 := eval_ndtToENDT env α A; have h2 := eval_ndtToENDT env α B
      dsimp only [ENDTForm.eval] at h1 h2; rw [h1, h2]

/-! ## Section 2: `eLDT` & `eLNDT` Sequent Calculi, Buffers, & `CNFProofSystem`s -/

/-- Single inference step in DAG-like `eLDT` (Buss–Das–Knop Definition 5.4), extending `LDT` with
extension-variable unfolding rules `extL` and `extR`. -/
inductive ELDTStep (n : Nat) where
  | axId (p : Lit n) (S : BDKSeq (EDTForm n))
  | axEM (p : Lit n) (S : BDKSeq (EDTForm n))
  | axContra (p : Lit n) (S : BDKSeq (EDTForm n))
  | axFalse (S : BDKSeq (EDTForm n))
  | axTrue (S : BDKSeq (EDTForm n))
  | struct (i : Nat) (S : BDKSeq (EDTForm n))
  | cut (i₁ i₂ : Nat) (A : EDTForm n) (S : BDKSeq (EDTForm n))
  | decL (i₁ i₂ : Nat) (A B : EDTForm n) (p : Lit n) (S : BDKSeq (EDTForm n))
  | decR (i₁ i₂ : Nat) (A B : EDTForm n) (p : Lit n) (S : BDKSeq (EDTForm n))
  | extL (k : Nat) (i : Nat) (S : BDKSeq (EDTForm n))
  | extR (k : Nat) (i : Nat) (S : BDKSeq (EDTForm n))
  deriving DecidableEq, Repr

/-- Conclusion sequent of an `ELDTStep`. -/
def ELDTStep.sequent {n : Nat} : ELDTStep n → BDKSeq (EDTForm n)
  | .axId _ S | .axEM _ S | .axContra _ S | .axFalse S | .axTrue S
  | .struct _ S | .cut _ _ _ S | .decL _ _ _ _ _ S | .decR _ _ _ _ _ S
  | .extL _ _ S | .extR _ _ S => S

/-- Cut-freeness predicate on a single `ELDTStep`. -/
def ELDTStep.isCutFree {n : Nat} : ELDTStep n → Bool
  | .cut _ _ _ _ => false
  | _ => true

/-- Decidable local validity check for an `ELDTStep` relative to extension environment `env` and
prior sequents `prev`. -/
def ELDTStep.isValid {n : Nat} (env : EDTExtEnv n) (prev : List (BDKSeq (EDTForm n))) :
    ELDTStep n → Bool
  | .axId p S => decide (.atom p ∈ S.ant) && decide (.atom p ∈ S.suc)
  | .axEM p S => decide (.atom p ∈ S.suc) && decide (.atom (negLit p) ∈ S.suc)
  | .axContra p S => decide (.atom p ∈ S.ant) && decide (.atom (negLit p) ∈ S.ant)
  | .axFalse S => decide (.const false ∈ S.ant)
  | .axTrue S => decide (.const true ∈ S.suc)
  | .struct i S =>
      match prev[i]? with
      | some S₁ => listSubBool S₁.ant S.ant && listSubBool S₁.suc S.suc
      | none => false
  | .cut i₁ i₂ A S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: S.suc) &&
          listSubBool S₂.ant (A :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .decL i₁ i₂ A B p S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (.ite A p B ∈ S.ant) &&
          listSubBool S₁.ant (A :: S.ant) && listSubBool S₁.suc (.atom p :: S.suc) &&
          listSubBool S₂.ant (.atom p :: B :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .decR i₁ i₂ A B p S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (.ite A p B ∈ S.suc) &&
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: .atom p :: S.suc) &&
          listSubBool S₂.ant (.atom p :: S.ant) && listSubBool S₂.suc (B :: S.suc)
      | _, _ => false
  | .extL k i S =>
      match prev[k]?, env.defs[i]? with
      | some S₁, some A =>
          decide (.ext i ∈ S.ant) &&
          listSubBool S₁.ant (A :: S.ant) && listSubBool S₁.suc S.suc
      | _, _ => false
  | .extR k i S =>
      match prev[k]?, env.defs[i]? with
      | some S₁, some A =>
          decide (.ext i ∈ S.suc) &&
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: S.suc)
      | _, _ => false

/-- Sequential validity checker for a list of `ELDTStep`s under `env`. -/
def eldtStepsValid {n : Nat} (env : EDTExtEnv n) :
    List (BDKSeq (EDTForm n)) → List (ELDTStep n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid env prev && eldtStepsValid env (prev ++ [s.sequent]) ss

/-- `eldtStepsValid` distributes across list concatenation. -/
theorem eldtStepsValid_append {n : Nat} (env : EDTExtEnv n) :
    ∀ (prev : List (BDKSeq (EDTForm n))) (s₁ s₂ : List (ELDTStep n)),
      eldtStepsValid env prev (s₁ ++ s₂) =
        (eldtStepsValid env prev s₁ &&
          eldtStepsValid env (prev ++ s₁.map ELDTStep.sequent) s₂)
  | _, [], _ => by simp [eldtStepsValid]
  | prev, s :: s₁, s₂ => by
      simp only [List.cons_append, eldtStepsValid, List.map_cons,
        eldtStepsValid_append env (prev ++ [s.sequent]) s₁ s₂, List.append_assoc,
        List.nil_append, Bool.and_assoc]

/-- Valid DAG-like `eLDT` proof of a target sequent `goal` (Buss–Das–Knop Definition 5.4). -/
structure ELDTProof {n : Nat} (goal : BDKSeq (EDTForm n)) where
  env : EDTExtEnv n
  steps : List (ELDTStep n)
  valid : eldtStepsValid env [] steps = true
  nonempty : steps ≠ []
  last_eq : (steps.getLast nonempty).sequent = goal

/-- Total symbol size of an `ELDTProof`, counting both the extension environment and proof lines. -/
def ELDTProof.size {n : Nat} {goal : BDKSeq (EDTForm n)} (π : ELDTProof goal) : Nat :=
  π.env.size + (π.steps.map (fun s => s.sequent.size EDTForm.size)).sum

/-- Cut-freeness predicate on an `ELDTProof`. -/
def ELDTProof.cutFree {n : Nat} {goal : BDKSeq (EDTForm n)} (π : ELDTProof goal) : Bool :=
  π.steps.all ELDTStep.isCutFree

/-- Append-only valid DAG `eLDT` proof buffer over a fixed extension environment `env`. -/
structure ELDTBuf (n : Nat) (env : EDTExtEnv n) where
  steps : List (ELDTStep n)
  valid : eldtStepsValid env [] steps = true

/-- Empty `ELDTBuf`. -/
def ELDTBuf.empty {n : Nat} (env : EDTExtEnv n) : ELDTBuf n env :=
  ⟨[], rfl⟩

/-- Derived sequent at line `i` in an `ELDTBuf`. -/
def ELDTBuf.seqAt {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env) (i : Nat) :
    Option (BDKSeq (EDTForm n)) :=
  getElem? (b.steps.map ELDTStep.sequent) i

/-- Total symbol size of the steps accumulated in an `ELDTBuf`. -/
def ELDTBuf.size {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env) : Nat :=
  (b.steps.map (fun s => s.sequent.size EDTForm.size)).sum

/-- Cut-freeness predicate for an `ELDTBuf`. -/
def ELDTBuf.cutFree {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env) : Bool :=
  b.steps.all ELDTStep.isCutFree

/-- Append one valid `ELDTStep` to an `ELDTBuf`. -/
def ELDTBuf.push {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env) (s : ELDTStep n)
    (hs : s.isValid env (b.steps.map ELDTStep.sequent) = true) : ELDTBuf n env :=
  { steps := b.steps ++ [s]
    valid := by rw [eldtStepsValid_append]; simp [b.valid, eldtStepsValid, hs] }

/-- Previously derived lines persist across `ELDTBuf.push`. -/
theorem ELDTBuf.push_old {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env) (s : ELDTStep n) (hs)
    {i : Nat} {S} (hi : b.seqAt i = some S) : (b.push s hs).seqAt i = some S := by
  dsimp only [ELDTBuf.seqAt, ELDTBuf.push]; rw [List.map_append]
  exact getElem?_append_left_some hi

/-- The newly pushed line sits at index `b.steps.length`. -/
theorem ELDTBuf.push_new {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env) (s : ELDTStep n) (hs) :
    (b.push s hs).seqAt b.steps.length = some s.sequent := by
  dsimp only [ELDTBuf.seqAt, ELDTBuf.push]; rw [List.map_append]
  have hlen : (b.steps.map ELDTStep.sequent).length = b.steps.length := List.length_map _
  rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

/-- Symbol size update for `ELDTBuf.push`. -/
theorem ELDTBuf.push_size {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env) (s : ELDTStep n) (hs) :
    (b.push s hs).size = b.size + s.sequent.size EDTForm.size := by
  simp [ELDTBuf.size, ELDTBuf.push]

/-- Cut-freeness update for `ELDTBuf.push`. -/
theorem ELDTBuf.push_cutFree {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env) (s : ELDTStep n)
    (hs) (hcf : b.cutFree = true) (hscf : s.isCutFree = true) : (b.push s hs).cutFree = true := by
  simp only [ELDTBuf.cutFree, ELDTBuf.push, List.all_append, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true]
  exact ⟨hcf, hscf⟩

/-- Extract an `ELDTProof` from a buffer given a valid derived line index for `goal`. -/
def ELDTBuf.toProof {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env) {idx : Nat}
    {goal : BDKSeq (EDTForm n)} (hidx : b.seqAt idx = some goal) : ELDTProof goal :=
  have hv : (ELDTStep.struct idx goal).isValid env (b.steps.map ELDTStep.sequent) = true := by
    dsimp only [ELDTBuf.seqAt] at hidx
    simp only [ELDTStep.isValid, hidx, Bool.and_eq_true, listSubBool_eq_true_iff]
    exact ⟨fun _ h => h, fun _ h => h⟩
  let b' := b.push (.struct idx goal) hv
  { env := env
    steps := b'.steps
    valid := b'.valid
    nonempty := by simp [b', ELDTBuf.push]
    last_eq := by simp [b', ELDTBuf.push, ELDTStep.sequent] }

/-- Size of `ELDTBuf.toProof`. -/
theorem ELDTBuf.toProof_size {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env) {idx : Nat}
    {goal : BDKSeq (EDTForm n)} (hidx : b.seqAt idx = some goal) :
    (b.toProof hidx).size = env.size + b.size + goal.size EDTForm.size := by
  simp [ELDTBuf.toProof, ELDTProof.size, ELDTBuf.push, ELDTBuf.size, ELDTStep.sequent]; omega

/-- `ELDTBuf.toProof` preserves cut-freeness. -/
theorem ELDTBuf.toProof_cutFree {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env) {idx : Nat}
    {goal : BDKSeq (EDTForm n)} (hidx : b.seqAt idx = some goal) (hcf : b.cutFree = true) :
    (b.toProof hidx).cutFree = true := by
  simp only [ELDTBuf.toProof, ELDTProof.cutFree, ELDTBuf.push, List.all_append, List.all_cons,
    List.all_nil, ELDTStep.isCutFree, Bool.and_true]
  exact hcf

/-- Single inference step in DAG-like `eLNDT` (Buss–Das–Knop Definition 5.4): `eLDT` rules plus
`orL` and `orR`. -/
inductive ELNDTStep (n : Nat) where
  | axId (p : Lit n) (S : BDKSeq (ENDTForm n))
  | axEM (p : Lit n) (S : BDKSeq (ENDTForm n))
  | axContra (p : Lit n) (S : BDKSeq (ENDTForm n))
  | axFalse (S : BDKSeq (ENDTForm n))
  | axTrue (S : BDKSeq (ENDTForm n))
  | struct (i : Nat) (S : BDKSeq (ENDTForm n))
  | cut (i₁ i₂ : Nat) (A : ENDTForm n) (S : BDKSeq (ENDTForm n))
  | decL (i₁ i₂ : Nat) (A B : ENDTForm n) (p : Lit n) (S : BDKSeq (ENDTForm n))
  | decR (i₁ i₂ : Nat) (A B : ENDTForm n) (p : Lit n) (S : BDKSeq (ENDTForm n))
  | orL (i₁ i₂ : Nat) (A B : ENDTForm n) (S : BDKSeq (ENDTForm n))
  | orR (i : Nat) (A B : ENDTForm n) (S : BDKSeq (ENDTForm n))
  | extL (k : Nat) (i : Nat) (S : BDKSeq (ENDTForm n))
  | extR (k : Nat) (i : Nat) (S : BDKSeq (ENDTForm n))
  deriving DecidableEq, Repr

/-- Conclusion sequent of an `ELNDTStep`. -/
def ELNDTStep.sequent {n : Nat} : ELNDTStep n → BDKSeq (ENDTForm n)
  | .axId _ S | .axEM _ S | .axContra _ S | .axFalse S | .axTrue S
  | .struct _ S | .cut _ _ _ S | .decL _ _ _ _ _ S | .decR _ _ _ _ _ S
  | .orL _ _ _ _ S | .orR _ _ _ S | .extL _ _ S | .extR _ _ S => S

/-- Cut-freeness predicate for an `ELNDTStep`. -/
def ELNDTStep.isCutFree {n : Nat} : ELNDTStep n → Bool
  | .cut _ _ _ _ => false
  | _ => true

/-- Decidable local validity check for an `ELNDTStep`. -/
def ELNDTStep.isValid {n : Nat} (env : ENDTExtEnv n) (prev : List (BDKSeq (ENDTForm n))) :
    ELNDTStep n → Bool
  | .axId p S => decide (.atom p ∈ S.ant) && decide (.atom p ∈ S.suc)
  | .axEM p S => decide (.atom p ∈ S.suc) && decide (.atom (negLit p) ∈ S.suc)
  | .axContra p S => decide (.atom p ∈ S.ant) && decide (.atom (negLit p) ∈ S.ant)
  | .axFalse S => decide (.const false ∈ S.ant)
  | .axTrue S => decide (.const true ∈ S.suc)
  | .struct i S =>
      match prev[i]? with
      | some S₁ => listSubBool S₁.ant S.ant && listSubBool S₁.suc S.suc
      | none => false
  | .cut i₁ i₂ A S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: S.suc) &&
          listSubBool S₂.ant (A :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .decL i₁ i₂ A B p S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (.ite A p B ∈ S.ant) &&
          listSubBool S₁.ant (A :: S.ant) && listSubBool S₁.suc (.atom p :: S.suc) &&
          listSubBool S₂.ant (.atom p :: B :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .decR i₁ i₂ A B p S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (.ite A p B ∈ S.suc) &&
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: .atom p :: S.suc) &&
          listSubBool S₂.ant (.atom p :: S.ant) && listSubBool S₂.suc (B :: S.suc)
      | _, _ => false
  | .orL i₁ i₂ A B S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (.or A B ∈ S.ant) &&
          listSubBool S₁.ant (A :: S.ant) && listSubBool S₁.suc S.suc &&
          listSubBool S₂.ant (B :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .orR i A B S =>
      match prev[i]? with
      | some S₁ =>
          decide (.or A B ∈ S.suc) &&
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: B :: S.suc)
      | none => false
  | .extL k i S =>
      match prev[k]?, env.defs[i]? with
      | some S₁, some A =>
          decide (.ext i ∈ S.ant) &&
          listSubBool S₁.ant (A :: S.ant) && listSubBool S₁.suc S.suc
      | _, _ => false
  | .extR k i S =>
      match prev[k]?, env.defs[i]? with
      | some S₁, some A =>
          decide (.ext i ∈ S.suc) &&
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: S.suc)
      | _, _ => false

/-- Sequential validity checker for a list of `ELNDTStep`s under `env`. -/
def elndtStepsValid {n : Nat} (env : ENDTExtEnv n) :
    List (BDKSeq (ENDTForm n)) → List (ELNDTStep n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid env prev && elndtStepsValid env (prev ++ [s.sequent]) ss

/-- Soundness of a single `ELNDTStep`. -/
theorem ELNDTStep.sound {n : Nat} {env : ENDTExtEnv n} {prev : List (BDKSeq (ENDTForm n))}
    {s : ELNDTStep n} (hv : s.isValid env prev = true)
    (hprev : ∀ S ∈ prev, S.Valid (ENDTForm.eval env)) :
    s.sequent.Valid (ENDTForm.eval env) := by
  intro α
  cases s with
  | axId p S =>
      simp only [ELNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [ELNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true]
      cases hp : p.eval α
      · exact Or.inl ⟨.atom p, hv.1, by simp [ENDTForm.eval, ENDTForm.evalWith, hp]⟩
      · exact Or.inr ⟨.atom p, hv.2, by simp [ENDTForm.eval, ENDTForm.evalWith, hp]⟩
  | axEM p S =>
      simp only [ELNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [ELNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true]
      cases hp : p.eval α
      · exact Or.inr ⟨.atom (negLit p), hv.2, by simp [ENDTForm.eval, ENDTForm.evalWith, hp]⟩
      · exact Or.inr ⟨.atom p, hv.1, by simp [ENDTForm.eval, ENDTForm.evalWith, hp]⟩
  | axContra p S =>
      simp only [ELNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [ELNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true]
      cases hp : p.eval α
      · exact Or.inl ⟨.atom p, hv.1, by simp [ENDTForm.eval, ENDTForm.evalWith, hp]⟩
      · exact Or.inl ⟨.atom (negLit p), hv.2, by simp [ENDTForm.eval, ENDTForm.evalWith, hp]⟩
  | axFalse S =>
      simp only [ELNDTStep.isValid, decide_eq_true_eq] at hv
      exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨.const false, hv, rfl⟩))
  | axTrue S =>
      simp only [ELNDTStep.isValid, decide_eq_true_eq] at hv
      exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨.const true, hv, rfl⟩))
  | struct i S =>
      dsimp only [ELNDTStep.isValid] at hv
      cases h1 : prev[i]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      rw [h1] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      exact BDKSeq.eval_mono hv.1 hv.2 (hprev S₁ (List.mem_of_getElem? h1) α)
  | cut i₁ i₂ A S =>
      dsimp only [ELNDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      exact BDKSeq.eval_cut hv.1.1.1 (fun Y hY => List.mem_cons.mp (hv.1.1.2 Y hY))
        (fun X hX => List.mem_cons.mp (hv.1.2 X hX)) hv.2
        (hprev S₁ (List.mem_of_getElem? h1) α) (hprev S₂ (List.mem_of_getElem? h2) α)
  | decL i₁ i₂ A B p S =>
      dsimp only [ELNDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
      have hS2 := hprev S₂ (List.mem_of_getElem? h2) α
      simp only [ELNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at hS1 hS2 ⊢
      cases hp : p.eval α
      · rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
        · rcases List.mem_cons.mp (hv.1.1.1.2 X hX) with hEq | hXa
          · rw [hEq] at hXf
            exact Or.inl ⟨.ite A p B, hv.1.1.1.1,
              by simp [ENDTForm.eval, ENDTForm.evalWith, hp] at hXf ⊢; exact hXf⟩
          · exact Or.inl ⟨X, hXa, hXf⟩
        · rcases List.mem_cons.mp (hv.1.1.2 Y hY) with hEq | hYs
          · rw [hEq] at hYt; simp [ENDTForm.eval, ENDTForm.evalWith, hp] at hYt
          · exact Or.inr ⟨Y, hYs, hYt⟩
      · rcases hS2 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
        · rcases List.mem_cons.mp (hv.1.2 X hX) with hEq | hX'
          · rw [hEq] at hXf; simp [ENDTForm.eval, ENDTForm.evalWith, hp] at hXf
          · rcases List.mem_cons.mp hX' with hEq | hXa
            · rw [hEq] at hXf
              exact Or.inl ⟨.ite A p B, hv.1.1.1.1,
                by simp [ENDTForm.eval, ENDTForm.evalWith, hp] at hXf ⊢; exact hXf⟩
            · exact Or.inl ⟨X, hXa, hXf⟩
        · exact Or.inr ⟨Y, hv.2 Y hY, hYt⟩
  | decR i₁ i₂ A B p S =>
      dsimp only [ELNDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
      have hS2 := hprev S₂ (List.mem_of_getElem? h2) α
      simp only [ELNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at hS1 hS2 ⊢
      cases hp : p.eval α
      · rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
        · exact Or.inl ⟨X, hv.1.1.1.2 X hX, hXf⟩
        · rcases List.mem_cons.mp (hv.1.1.2 Y hY) with hEq | hY'
          · rw [hEq] at hYt
            exact Or.inr ⟨.ite A p B, hv.1.1.1.1,
              by simp [ENDTForm.eval, ENDTForm.evalWith, hp] at hYt ⊢; exact hYt⟩
          · rcases List.mem_cons.mp hY' with hEq | hYs
            · rw [hEq] at hYt; simp [ENDTForm.eval, ENDTForm.evalWith, hp] at hYt
            · exact Or.inr ⟨Y, hYs, hYt⟩
      · rcases hS2 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
        · rcases List.mem_cons.mp (hv.1.2 X hX) with hEq | hXa
          · rw [hEq] at hXf; simp [ENDTForm.eval, ENDTForm.evalWith, hp] at hXf
          · exact Or.inl ⟨X, hXa, hXf⟩
        · rcases List.mem_cons.mp (hv.2 Y hY) with hEq | hYs
          · rw [hEq] at hYt
            exact Or.inr ⟨.ite A p B, hv.1.1.1.1,
              by simp [ENDTForm.eval, ENDTForm.evalWith, hp] at hYt ⊢; exact hYt⟩
          · exact Or.inr ⟨Y, hYs, hYt⟩
  | orL i₁ i₂ A B S =>
      dsimp only [ELNDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
      have hS2 := hprev S₂ (List.mem_of_getElem? h2) α
      simp only [ELNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at hS1 hS2 ⊢
      rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
      · rcases List.mem_cons.mp (hv.1.1.1.2 X hX) with hEq1 | hXa
        · rw [hEq1] at hXf
          rcases hS2 with ⟨Z, hZ, hZf⟩ | ⟨Y, hY, hYt⟩
          · rcases List.mem_cons.mp (hv.1.2 Z hZ) with hEq2 | hZa
            · rw [hEq2] at hZf
              exact Or.inl ⟨.or A B, hv.1.1.1.1,
                by simp [ENDTForm.eval, ENDTForm.evalWith] at hXf hZf ⊢; exact ⟨hXf, hZf⟩⟩
            · exact Or.inl ⟨Z, hZa, hZf⟩
          · exact Or.inr ⟨Y, hv.2 Y hY, hYt⟩
        · exact Or.inl ⟨X, hXa, hXf⟩
      · exact Or.inr ⟨Y, hv.1.1.2 Y hY, hYt⟩
  | orR i A B S =>
      dsimp only [ELNDTStep.isValid] at hv
      cases h1 : prev[i]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      rw [h1] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
      simp only [ELNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at hS1 ⊢
      rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
      · exact Or.inl ⟨X, hv.1.2 X hX, hXf⟩
      · rcases List.mem_cons.mp (hv.2 Y hY) with hEq1 | hY'
        · rw [hEq1] at hYt
          exact Or.inr ⟨.or A B, hv.1.1,
            by simp [ENDTForm.eval, ENDTForm.evalWith] at hYt ⊢; exact Or.inl hYt⟩
        · rcases List.mem_cons.mp hY' with hEq2 | hYs
          · rw [hEq2] at hYt
            exact Or.inr ⟨.or A B, hv.1.1,
              by simp [ENDTForm.eval, ENDTForm.evalWith] at hYt ⊢; exact Or.inr hYt⟩
          · exact Or.inr ⟨Y, hYs, hYt⟩
  | extL k i S =>
      dsimp only [ELNDTStep.isValid] at hv
      cases h1 : prev[k]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases hdef : env.defs[i]? with | none => rw [h1, hdef] at hv; cases hv | some A =>
      rw [h1, hdef] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hS1 := hprev S₁ (List.mem_of_getElem? h1) α; have heq := ENDTForm.eval_ext_eq env α hdef
      simp only [ELNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at hS1 ⊢
      rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
      · rcases List.mem_cons.mp (hv.1.2 X hX) with rfl | hXa
        · exact Or.inl ⟨.ext i, hv.1.1, by rw [heq]; exact hXf⟩
        · exact Or.inl ⟨X, hXa, hXf⟩
      · exact Or.inr ⟨Y, hv.2 Y hY, hYt⟩
  | extR k i S =>
      dsimp only [ELNDTStep.isValid] at hv
      cases h1 : prev[k]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases hdef : env.defs[i]? with | none => rw [h1, hdef] at hv; cases hv | some A =>
      rw [h1, hdef] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hS1 := hprev S₁ (List.mem_of_getElem? h1) α; have heq := ENDTForm.eval_ext_eq env α hdef
      simp only [ELNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at hS1 ⊢
      rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
      · exact Or.inl ⟨X, hv.1.2 X hX, hXf⟩
      · rcases List.mem_cons.mp (hv.2 Y hY) with rfl | hYs
        · exact Or.inr ⟨.ext i, hv.1.1, by rw [heq]; exact hYt⟩
        · exact Or.inr ⟨Y, hYs, hYt⟩

/-- Valid DAG-like `eLNDT` proof of a target sequent `goal`. -/
structure ELNDTProof {n : Nat} (goal : BDKSeq (ENDTForm n)) where
  env : ENDTExtEnv n
  steps : List (ELNDTStep n)
  valid : elndtStepsValid env [] steps = true
  nonempty : steps ≠ []
  last_eq : (steps.getLast nonempty).sequent = goal

/-- Total symbol size of an `ELNDTProof`. -/
def ELNDTProof.size {n : Nat} {goal : BDKSeq (ENDTForm n)} (π : ELNDTProof goal) : Nat :=
  π.env.size + (π.steps.map (fun s => s.sequent.size ENDTForm.size)).sum

/-- Cut-freeness predicate on an `ELNDTProof`. -/
def ELNDTProof.cutFree {n : Nat} {goal : BDKSeq (ENDTForm n)} (π : ELNDTProof goal) : Bool :=
  π.steps.all ELNDTStep.isCutFree

/-- Unconditional soundness of DAG-like `eLNDT`. -/
theorem elndt_sound {n : Nat} {goal : BDKSeq (ENDTForm n)} (π : ELNDTProof goal) :
    goal.Valid (ENDTForm.eval π.env) := by
  have hinv : ∀ (prev : List (BDKSeq (ENDTForm n))) (ss : List (ELNDTStep n)),
      elndtStepsValid π.env prev ss = true →
      (∀ S ∈ prev, S.Valid (ENDTForm.eval π.env)) →
      ∀ s ∈ ss, s.sequent.Valid (ENDTForm.eval π.env) := by
    intro prev ss
    induction ss generalizing prev with
    | nil => intro _ _ _ h; cases h
    | cons hd tl ih =>
        intro hv hp s hs
        simp only [elndtStepsValid, Bool.and_eq_true] at hv
        have hhd := ELNDTStep.sound hv.1 hp
        rcases List.mem_cons.mp hs with rfl | htl
        · exact hhd
        · exact ih (prev ++ [hd.sequent]) hv.2 (fun S hS => by
            rcases List.mem_append.mp hS with h1 | h2
            · exact hp S h1
            · obtain rfl := List.mem_singleton.mp h2; exact hhd) s htl
  have hlast := hinv [] π.steps π.valid (fun _ h => nomatch h) _ (List.getLast_mem π.nonempty)
  rwa [π.last_eq] at hlast

/-- Map a sequent of `EDTForm`s to a sequent of `ENDTForm`s via `EDTForm.toENDT`. -/
def seqEDTToENDT {n : Nat} (S : BDKSeq (EDTForm n)) : BDKSeq (ENDTForm n) :=
  ⟨S.ant.map EDTForm.toENDT, S.suc.map EDTForm.toENDT⟩

/-- Lift a single `ELDTStep` to an `ELNDTStep`. -/
def ELDTStep.toELNDT {n : Nat} : ELDTStep n → ELNDTStep n
  | .axId p S => .axId p (seqEDTToENDT S)
  | .axEM p S => .axEM p (seqEDTToENDT S)
  | .axContra p S => .axContra p (seqEDTToENDT S)
  | .axFalse S => .axFalse (seqEDTToENDT S)
  | .axTrue S => .axTrue (seqEDTToENDT S)
  | .struct i S => .struct i (seqEDTToENDT S)
  | .cut i₁ i₂ A S => .cut i₁ i₂ A.toENDT (seqEDTToENDT S)
  | .decL i₁ i₂ A B p S => .decL i₁ i₂ A.toENDT B.toENDT p (seqEDTToENDT S)
  | .decR i₁ i₂ A B p S => .decR i₁ i₂ A.toENDT B.toENDT p (seqEDTToENDT S)
  | .extL k i S => .extL k i (seqEDTToENDT S)
  | .extR k i S => .extR k i (seqEDTToENDT S)

private theorem listSubBool_map {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) {xs ys : List α} (h : listSubBool xs ys = true) :
    listSubBool (xs.map f) (ys.map f) = true := by
  rw [listSubBool_eq_true_iff] at h ⊢
  intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact List.mem_map_of_mem (h x hx)

private theorem ELDTStep.isValid_toELNDT {n : Nat} (env : EDTExtEnv n)
    (prev : List (BDKSeq (EDTForm n))) (s : ELDTStep n)
    (hv : s.isValid env prev = true) :
    s.toELNDT.isValid env.toENDT (prev.map seqEDTToENDT) = true := by
  cases s with
  | axId p S | axEM p S | axContra p S =>
      simp only [ELDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [ELDTStep.toELNDT, ELNDTStep.isValid, seqEDTToENDT, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨List.mem_map.mpr ⟨_, hv.1, rfl⟩, List.mem_map.mpr ⟨_, hv.2, rfl⟩⟩
  | axFalse S | axTrue S =>
      simp only [ELDTStep.isValid, decide_eq_true_eq] at hv
      simp only [ELDTStep.toELNDT, ELNDTStep.isValid, seqEDTToENDT, decide_eq_true_eq]
      exact List.mem_map.mpr ⟨_, hv, rfl⟩
  | struct i S =>
      dsimp only [ELDTStep.isValid] at hv
      cases h1 : prev[i]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      rw [h1] at hv; simp only [Bool.and_eq_true] at hv
      simp only [ELDTStep.toELNDT, ELNDTStep.isValid, List.getElem?_map, h1, Option.map_some,
        seqEDTToENDT, Bool.and_eq_true]
      exact ⟨listSubBool_map _ hv.1, listSubBool_map _ hv.2⟩
  | cut i₁ i₂ A S =>
      dsimp only [ELDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true] at hv
      simp only [ELDTStep.toELNDT, ELNDTStep.isValid, List.getElem?_map, h1, h2, Option.map_some,
        seqEDTToENDT, Bool.and_eq_true]
      exact ⟨⟨⟨listSubBool_map _ hv.1.1.1,
        by simpa only [List.map_cons] using listSubBool_map EDTForm.toENDT hv.1.1.2⟩,
        by simpa only [List.map_cons] using listSubBool_map EDTForm.toENDT hv.1.2⟩,
        listSubBool_map _ hv.2⟩
  | decL i₁ i₂ A B p S =>
      dsimp only [ELDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [ELDTStep.toELNDT, ELNDTStep.isValid, List.getElem?_map, h1, h2, Option.map_some,
        seqEDTToENDT, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨List.mem_map.mpr ⟨.ite A p B, hv.1.1.1.1, rfl⟩,
        by simpa only [List.map_cons, EDTForm.toENDT] using listSubBool_map EDTForm.toENDT hv.1.1.1.2⟩,
        by simpa only [List.map_cons, EDTForm.toENDT] using listSubBool_map EDTForm.toENDT hv.1.1.2⟩,
        by simpa only [List.map_cons, EDTForm.toENDT] using listSubBool_map EDTForm.toENDT hv.1.2⟩,
        listSubBool_map _ hv.2⟩
  | decR i₁ i₂ A B p S =>
      dsimp only [ELDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [ELDTStep.toELNDT, ELNDTStep.isValid, List.getElem?_map, h1, h2, Option.map_some,
        seqEDTToENDT, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨List.mem_map.mpr ⟨.ite A p B, hv.1.1.1.1, rfl⟩,
        listSubBool_map _ hv.1.1.1.2⟩,
        by simpa only [List.map_cons, EDTForm.toENDT] using listSubBool_map EDTForm.toENDT hv.1.1.2⟩,
        by simpa only [List.map_cons, EDTForm.toENDT] using listSubBool_map EDTForm.toENDT hv.1.2⟩,
        by simpa only [List.map_cons, EDTForm.toENDT] using listSubBool_map EDTForm.toENDT hv.2⟩
  | extL k i S =>
      dsimp only [ELDTStep.isValid] at hv
      cases h1 : prev[k]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases hdef : env.defs[i]? with | none => rw [h1, hdef] at hv; cases hv | some A =>
      rw [h1, hdef] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [ELDTStep.toELNDT, ELNDTStep.isValid, EDTExtEnv.toENDT, List.getElem?_map,
        h1, hdef, Option.map_some, seqEDTToENDT, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨List.mem_map.mpr ⟨.ext i, hv.1.1, rfl⟩,
        by simpa only [List.map_cons] using listSubBool_map EDTForm.toENDT hv.1.2⟩,
        listSubBool_map _ hv.2⟩
  | extR k i S =>
      dsimp only [ELDTStep.isValid] at hv
      cases h1 : prev[k]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases hdef : env.defs[i]? with | none => rw [h1, hdef] at hv; cases hv | some A =>
      rw [h1, hdef] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [ELDTStep.toELNDT, ELNDTStep.isValid, EDTExtEnv.toENDT, List.getElem?_map,
        h1, hdef, Option.map_some, seqEDTToENDT, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨List.mem_map.mpr ⟨.ext i, hv.1.1, rfl⟩, listSubBool_map _ hv.1.2⟩,
        by simpa only [List.map_cons] using listSubBool_map EDTForm.toENDT hv.2⟩

/-- Lift any `ELDTProof` to an `ELNDTProof` of exact same size and cut-freeness. -/
def ELDTProof.toELNDT {n : Nat} {goal : BDKSeq (EDTForm n)} (π : ELDTProof goal) :
    ELNDTProof (seqEDTToENDT goal) :=
  have hval : ∀ (prev : List (BDKSeq (EDTForm n))) (ss : List (ELDTStep n)),
      eldtStepsValid π.env prev ss = true →
      elndtStepsValid π.env.toENDT (prev.map seqEDTToENDT) (ss.map ELDTStep.toELNDT) = true := by
    intro prev ss
    induction ss generalizing prev with
    | nil => intro _; rfl
    | cons hd tl ih =>
        intro hv
        simp only [eldtStepsValid, Bool.and_eq_true] at hv
        simp only [List.map_cons, elndtStepsValid, Bool.and_eq_true]
        have hseq : hd.toELNDT.sequent = seqEDTToENDT hd.sequent := by cases hd <;> rfl
        refine ⟨hd.isValid_toELNDT π.env prev hv.1, ?_⟩
        rw [hseq, ← List.map_singleton, ← List.map_append]
        exact ih (prev ++ [hd.sequent]) hv.2
  { env := π.env.toENDT
    steps := π.steps.map ELDTStep.toELNDT
    valid := hval [] π.steps π.valid
    nonempty := by simp [π.nonempty]
    last_eq := by
      rw [List.getLast_map (by simp [π.nonempty])]
      have hseq : (π.steps.getLast π.nonempty).toELNDT.sequent =
          seqEDTToENDT (π.steps.getLast π.nonempty).sequent := by
        cases π.steps.getLast π.nonempty <;> rfl
      rw [hseq, π.last_eq] }

/-- Unconditional soundness of DAG-like `eLDT` (derived via `ELDTProof.toELNDT` and
`elndt_sound`). -/
theorem eldt_sound {n : Nat} {goal : BDKSeq (EDTForm n)} (π : ELDTProof goal) :
    goal.Valid (EDTForm.eval π.env) := by
  intro α
  have h := elndt_sound π.toELNDT α
  simp only [ELDTProof.toELNDT, seqEDTToENDT, BDKSeq.eval, Bool.or_eq_true,
    List.any_eq_true, List.any_map, Function.comp_def, EDTForm.eval_toENDT] at h ⊢
  exact h

/-- Exact size preservation of `ELDTProof.toELNDT`. -/
theorem ELDTProof.size_toELNDT {n : Nat} {goal : BDKSeq (EDTForm n)} (π : ELDTProof goal) :
    π.toELNDT.size = π.size := by
  have hseqsz : ∀ S : BDKSeq (EDTForm n),
      (seqEDTToENDT S).size ENDTForm.size = S.size EDTForm.size := by
    intro S
    have hmap : ∀ xs : List (EDTForm n),
        ((xs.map EDTForm.toENDT).map ENDTForm.size).sum = (xs.map EDTForm.size).sum := by
      intro xs; rw [List.map_map]; congr 1
      apply List.map_congr_left; intro A _; exact A.size_toENDT
    dsimp only [seqEDTToENDT, BDKSeq.size]; rw [hmap, hmap]
  dsimp only [ELDTProof.toELNDT, ELNDTProof.size, ELDTProof.size]
  rw [π.env.size_toENDT, List.map_map]
  congr 1; congr 1; apply List.map_congr_left
  intro s _; have hs : s.toELNDT.sequent = seqEDTToENDT s.sequent := by cases s <;> rfl
  simp only [Function.comp_apply, hs, hseqsz]

/-- Cut-freeness preservation of `ELDTProof.toELNDT`. -/
theorem ELDTProof.cutFree_toELNDT {n : Nat} {goal : BDKSeq (EDTForm n)} (π : ELDTProof goal)
    (hcf : π.cutFree = true) : π.toELNDT.cutFree = true := by
  simp only [ELDTProof.toELNDT, ELNDTProof.cutFree, List.all_map, List.all_eq_true,
    Function.comp_apply]
  simp only [ELDTProof.cutFree, List.all_eq_true] at hcf
  intro s hs; have := hcf s hs; cases s <;> simp_all [ELDTStep.toELNDT, ELDTStep.isCutFree,
    ELNDTStep.isCutFree]

/-- CNF target sequent for `eLDT` (`dtDisj C` embedded into `EDTForm` for each clause `C`). -/
def cnfEDTSeq {n : Nat} (cnf : CNF n) : BDKSeq (EDTForm n) :=
  ⟨cnf.map (fun C => dtToEDT (dtDisj C)), []⟩

/-- CNF target sequent for `eLNDT`. -/
def cnfENDTSeq {n : Nat} (cnf : CNF n) : BDKSeq (ENDTForm n) :=
  seqEDTToENDT (cnfEDTSeq cnf)

/-- Validity of `cnfEDTSeq cnf` implies unsatisfiability of `cnf`. -/
theorem unsat_of_cnfEDTSeq_valid {n : Nat} {cnf : CNF n} {env : EDTExtEnv n}
    (h : (cnfEDTSeq cnf).Valid (EDTForm.eval env)) : cnf.Unsatisfiable := by
  apply unsat_of_cnfDTSeq_valid
  intro α; have hα := h α
  simp only [BDKSeq.eval, cnfEDTSeq, cnfDTSeq, List.any_nil, Bool.or_false, List.any_eq_true,
    Bool.not_eq_true'] at hα ⊢
  obtain ⟨A, hA, hAf⟩ := hα; obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hA
  exact ⟨dtDisj C, List.mem_map_of_mem hC, by rwa [eval_dtToEDT] at hAf⟩

/-- Validity of `cnfENDTSeq cnf` implies unsatisfiability of `cnf`. -/
theorem unsat_of_cnfENDTSeq_valid {n : Nat} {cnf : CNF n} {env : ENDTExtEnv n}
    (h : (cnfENDTSeq cnf).Valid (ENDTForm.eval env)) : cnf.Unsatisfiable := by
  apply unsat_of_cnfDTSeq_valid
  intro α; have hα := h α
  simp only [BDKSeq.eval, cnfENDTSeq, seqEDTToENDT, cnfEDTSeq, cnfDTSeq, List.map_nil,
    List.any_nil, Bool.or_false, List.any_eq_true, Bool.not_eq_true'] at hα ⊢
  obtain ⟨A, hA, hAf⟩ := hα; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
  have hev : ∀ D : DTForm n, (dtToEDT D).toENDT.eval env α = D.eval α := by
    intro D; induction D with
    | const _ => rfl
    | atom _ => rfl
    | ite lo p hi ihl ihr =>
        dsimp only [dtToEDT, EDTForm.toENDT, ENDTForm.eval, ENDTForm.evalWith, DTForm.eval]
        dsimp only [ENDTForm.eval] at ihl ihr; rw [ihl, ihr]
  exact ⟨dtDisj C, List.mem_map_of_mem hC, by rwa [hev] at hAf⟩

/-- DAG-like `eLDT` packaged as a sound `CNFProofSystem`. -/
def eLDTCNFSystem : CNFProofSystem where
  Proof := fun cnf => ELDTProof (cnfEDTSeq cnf)
  size := fun π => π.size
  sound := fun π => unsat_of_cnfEDTSeq_valid (eldt_sound π)

/-- DAG-like `eLNDT` packaged as a sound `CNFProofSystem`. -/
def eLNDTCNFSystem : CNFProofSystem where
  Proof := fun cnf => ELNDTProof (cnfENDTSeq cnf)
  size := fun π => π.size
  sound := fun π => unsat_of_cnfENDTSeq_valid (elndt_sound π)

/-- Direct linear `p`-simulation `eLDT ≤_p eLNDT` (with zero size overhead). -/
theorem eLNDT_p_simulates_eLDT : PSimulates eLNDTCNFSystem eLDTCNFSystem := by
  refine ⟨1, 1, fun {n cnf} π => ⟨π.toELNDT, ?_⟩⟩
  change π.toELNDT.size ≤ 1 * (π.size + cnfSize cnf + n + 2) ^ 1
  rw [π.size_toELNDT, Nat.one_mul, Nat.pow_one]; omega

/-- Map a `DTForm` sequent to an `EDTForm` sequent via `dtToEDT`. -/
def seqDTToEDT {n : Nat} (S : BDKSeq (DTForm n)) : BDKSeq (EDTForm n) :=
  ⟨S.ant.map dtToEDT, S.suc.map dtToEDT⟩

/-- Lift a single `LDTStep` into an `ELDTStep`. -/
def ldtStepToELDT {n : Nat} : LDTStep n → ELDTStep n
  | .axId p S => .axId p (seqDTToEDT S)
  | .axEM p S => .axEM p (seqDTToEDT S)
  | .axContra p S => .axContra p (seqDTToEDT S)
  | .axFalse S => .axFalse (seqDTToEDT S)
  | .axTrue S => .axTrue (seqDTToEDT S)
  | .struct i S => .struct i (seqDTToEDT S)
  | .cut i₁ i₂ A S => .cut i₁ i₂ (dtToEDT A) (seqDTToEDT S)
  | .decL i₁ i₂ A B p S => .decL i₁ i₂ (dtToEDT A) (dtToEDT B) p (seqDTToEDT S)
  | .decR i₁ i₂ A B p S => .decR i₁ i₂ (dtToEDT A) (dtToEDT B) p (seqDTToEDT S)

private theorem isValid_ldtStepToELDT {n : Nat} (prev : List (BDKSeq (DTForm n)))
    (s : LDTStep n) (hv : s.isValid prev = true) :
    (ldtStepToELDT s).isValid (EDTExtEnv.empty n) (prev.map seqDTToEDT) = true := by
  cases s with
  | axId p S | axEM p S | axContra p S =>
      simp only [LDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [ldtStepToELDT, ELDTStep.isValid, seqDTToEDT, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨List.mem_map.mpr ⟨_, hv.1, rfl⟩, List.mem_map.mpr ⟨_, hv.2, rfl⟩⟩
  | axFalse S | axTrue S =>
      simp only [LDTStep.isValid, decide_eq_true_eq] at hv
      simp only [ldtStepToELDT, ELDTStep.isValid, seqDTToEDT, decide_eq_true_eq]
      exact List.mem_map.mpr ⟨_, hv, rfl⟩
  | struct i S =>
      dsimp only [LDTStep.isValid] at hv
      cases h1 : prev[i]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      rw [h1] at hv; simp only [Bool.and_eq_true] at hv
      simp only [ldtStepToELDT, ELDTStep.isValid, List.getElem?_map, h1, Option.map_some,
        seqDTToEDT, Bool.and_eq_true]
      exact ⟨listSubBool_map _ hv.1, listSubBool_map _ hv.2⟩
  | cut i₁ i₂ A S =>
      dsimp only [LDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true] at hv
      simp only [ldtStepToELDT, ELDTStep.isValid, List.getElem?_map, h1, h2, Option.map_some,
        seqDTToEDT, Bool.and_eq_true]
      exact ⟨⟨⟨listSubBool_map _ hv.1.1.1,
        by simpa only [List.map_cons] using listSubBool_map dtToEDT hv.1.1.2⟩,
        by simpa only [List.map_cons] using listSubBool_map dtToEDT hv.1.2⟩,
        listSubBool_map _ hv.2⟩
  | decL i₁ i₂ A B p S =>
      dsimp only [LDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [ldtStepToELDT, ELDTStep.isValid, List.getElem?_map, h1, h2, Option.map_some,
        seqDTToEDT, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨List.mem_map.mpr ⟨.ite A p B, hv.1.1.1.1, rfl⟩,
        by simpa only [List.map_cons, dtToEDT] using listSubBool_map dtToEDT hv.1.1.1.2⟩,
        by simpa only [List.map_cons, dtToEDT] using listSubBool_map dtToEDT hv.1.1.2⟩,
        by simpa only [List.map_cons, dtToEDT] using listSubBool_map dtToEDT hv.1.2⟩,
        listSubBool_map _ hv.2⟩
  | decR i₁ i₂ A B p S =>
      dsimp only [LDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [ldtStepToELDT, ELDTStep.isValid, List.getElem?_map, h1, h2, Option.map_some,
        seqDTToEDT, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨List.mem_map.mpr ⟨.ite A p B, hv.1.1.1.1, rfl⟩,
        listSubBool_map _ hv.1.1.1.2⟩,
        by simpa only [List.map_cons, dtToEDT] using listSubBool_map dtToEDT hv.1.1.2⟩,
        by simpa only [List.map_cons, dtToEDT] using listSubBool_map dtToEDT hv.1.2⟩,
        by simpa only [List.map_cons, dtToEDT] using listSubBool_map dtToEDT hv.2⟩

/-- Lift any `LDTProof` to an `ELDTProof` over the empty extension environment with identical size. -/
def ldtProofToELDT {n : Nat} {goal : BDKSeq (DTForm n)} (π : LDTProof goal) :
    ELDTProof (seqDTToEDT goal) :=
  have hval : ∀ (prev : List (BDKSeq (DTForm n))) (ss : List (LDTStep n)),
      ldtStepsValid prev ss = true →
      eldtStepsValid (EDTExtEnv.empty n) (prev.map seqDTToEDT) (ss.map ldtStepToELDT) = true := by
    intro prev ss
    induction ss generalizing prev with
    | nil => intro _; rfl
    | cons hd tl ih =>
        intro hv
        simp only [ldtStepsValid, Bool.and_eq_true] at hv
        simp only [List.map_cons, eldtStepsValid, Bool.and_eq_true]
        have hseq : (ldtStepToELDT hd).sequent = seqDTToEDT hd.sequent := by cases hd <;> rfl
        refine ⟨isValid_ldtStepToELDT prev hd hv.1, ?_⟩
        rw [hseq, ← List.map_singleton, ← List.map_append]
        exact ih (prev ++ [hd.sequent]) hv.2
  { env := EDTExtEnv.empty n
    steps := π.steps.map ldtStepToELDT
    valid := hval [] π.steps π.valid
    nonempty := by simp [π.nonempty]
    last_eq := by
      rw [List.getLast_map (by simp [π.nonempty])]
      have hseq : (ldtStepToELDT (π.steps.getLast π.nonempty)).sequent =
          seqDTToEDT (π.steps.getLast π.nonempty).sequent := by
        cases π.steps.getLast π.nonempty <;> rfl
      rw [hseq, π.last_eq] }

/-- Direct linear `p`-simulation `LDT ≤_p eLDT`. -/
theorem eLDT_p_simulates_ldt : PSimulates eLDTCNFSystem ldtCNFSystem := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  have hseq : seqDTToEDT (cnfDTSeq cnf) = cnfEDTSeq cnf := by
    simp [seqDTToEDT, cnfDTSeq, cnfEDTSeq, List.map_map, Function.comp_def]
  let π' := ldtProofToELDT π
  have hsz : π'.size = π.size := by
    have hseqsz : ∀ S : BDKSeq (DTForm n),
        (seqDTToEDT S).size EDTForm.size = S.size DTForm.size := by
      intro S
      have hmap : ∀ xs : List (DTForm n),
          ((xs.map dtToEDT).map EDTForm.size).sum = (xs.map DTForm.size).sum := by
        intro xs; rw [List.map_map]; congr 1
        apply List.map_congr_left; intro A _; exact size_dtToEDT A
      dsimp only [seqDTToEDT, BDKSeq.size]; rw [hmap, hmap]
    dsimp only [π', ldtProofToELDT, ELDTProof.size, LDTProof.size, EDTExtEnv.empty, EDTExtEnv.size]
    simp only [List.map_nil, List.sum_nil, Nat.zero_add, List.map_map]
    congr 1; apply List.map_congr_left
    intro s _; have hs : (ldtStepToELDT s).sequent = seqDTToEDT s.sequent := by cases s <;> rfl
    simp only [Function.comp_apply, hs, hseqsz]
  refine ⟨{ env := π'.env, steps := π'.steps, valid := π'.valid,
            nonempty := π'.nonempty, last_eq := by rw [π'.last_eq, hseq] }, ?_⟩
  change π'.size ≤ 1 * (π.size + cnfSize cnf + n + 2) ^ 1
  rw [hsz, Nat.one_mul, Nat.pow_one]; omega

/-! ## Section 3: Deterministic & Nondeterministic Branching Programs & Example 5.5 -/

/-- Node of a deterministic branching program (`DetBP`) DAG (Buss–Das–Knop §5.1): either a
Boolean sink `0`/`1` or an internal literal-branching node with `0`-child `lo` and `1`-child `hi`. -/
inductive DetBPNode (n : Nat) where
  | sink (b : Bool)
  | branch (p : Lit n) (lo hi : Nat)
  deriving DecidableEq, Repr

/-- Acyclicity check on a single `DetBPNode`: every outgoing child index is `< bound`. -/
def DetBPNode.childrenLt {n : Nat} (bound : Nat) : DetBPNode n → Bool
  | .sink _ => true
  | .branch _ lo hi => decide (lo < bound) && decide (hi < bound)

/-- Auxiliary topological-order acyclicity checker for `DetBPNode` lists. -/
def acyclicDetBPAux {n : Nat} : Nat → List (DetBPNode n) → Bool :=
  acyclicListAux DetBPNode.childrenLt

/-- Topological acyclicity predicate for deterministic branching programs. -/
def acyclicDetBP {n : Nat} (nodes : List (DetBPNode n)) : Bool :=
  acyclicDetBPAux 0 nodes

/-- Pointwise characterization of `acyclicDetBPAux`. -/
theorem acyclicDetBPAux_iff {n : Nat} (off : Nat) (nodes : List (DetBPNode n)) :
    acyclicDetBPAux off nodes = true ↔
      ∀ (i : Nat) (nd : DetBPNode n), nodes[i]? = some nd → nd.childrenLt (off + i) = true :=
  acyclicListAux_iff DetBPNode.childrenLt off nodes

/-- Pointwise characterization of `acyclicDetBP`. -/
theorem acyclicDetBP_iff {n : Nat} (nodes : List (DetBPNode n)) :
    acyclicDetBP nodes = true ↔
      ∀ (i : Nat) (nd : DetBPNode n), nodes[i]? = some nd → nd.childrenLt i = true := by
  simpa [acyclicDetBP] using acyclicDetBPAux_iff 0 nodes

/-- Deterministic branching program (decision DAG) over `n` Boolean variables. -/
structure DetBP (n : Nat) where
  nodes : List (DetBPNode n)
  acyclic : acyclicDetBP nodes = true
  root : Nat
  root_lt : root < nodes.length
  deriving DecidableEq, Repr

/-- Node-count size of a deterministic branching program. -/
def DetBP.size {n : Nat} (bp : DetBP n) : Nat := bp.nodes.length

/-- Well-founded evaluation of node `i` in a deterministic branching program. -/
def evalDetBPAt {n : Nat} (α : Assignment n) (nodes : List (DetBPNode n)) (i : Nat) : Bool :=
  match nodes[i]? with
  | none => false
  | some (.sink b) => b
  | some (.branch p lo hi) =>
      if p.eval α then
        if hi < i then evalDetBPAt α nodes hi else false
      else
        if lo < i then evalDetBPAt α nodes lo else false
termination_by i

/-- Boolean evaluation of a `DetBP n` from its source node `root`. -/
def DetBP.eval {n : Nat} (bp : DetBP n) (α : Assignment n) : Bool :=
  evalDetBPAt α bp.nodes bp.root

/-- Appending nodes to a `DetBP` node list preserves evaluation of all earlier nodes. -/
theorem evalDetBPAt_append {n : Nat} (α : Assignment n) (ns₁ ns₂ : List (DetBPNode n)) :
    ∀ i < ns₁.length, evalDetBPAt α (ns₁ ++ ns₂) i = evalDetBPAt α ns₁ i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi
      rw [evalDetBPAt.eq_def, evalDetBPAt.eq_def, List.getElem?_append_left hi]
      cases hnd : ns₁[i]? with
      | none => rfl
      | some nd =>
          cases nd with
          | sink _ => rfl
          | branch p lo h =>
              dsimp only
              split
              · split
                · rename_i hlt; exact ih h hlt (Nat.lt_trans hlt hi)
                · rfl
              · split
                · rename_i hlt; exact ih lo hlt (Nat.lt_trans hlt hi)
                · rfl

/-- Convert a `DetBPNode` to its corresponding `EDTForm` definition. -/
def DetBPNode.toEDT {n : Nat} : DetBPNode n → EDTForm n
  | .sink b => .const b
  | .branch p lo hi => .ite (.ext lo) p (.ext hi)

/-- Convert any `DetBP n` into an equivalent `(EDTExtEnv n, EDTForm n)` pair of linear size. -/
def DetBP.toEDT {n : Nat} (bp : DetBP n) : EDTExtEnv n × EDTForm n :=
  let env : EDTExtEnv n :=
    { defs := bp.nodes.map DetBPNode.toEDT
      acyclic := by
        rw [acyclicEDTDefs_iff]
        intro i A hA; rw [List.getElem?_map] at hA
        cases hnd : bp.nodes[i]? with
        | none => rw [hnd] at hA; cases hA
        | some nd =>
            rw [hnd] at hA; cases hA
            have hlt := (acyclicDetBP_iff bp.nodes).mp bp.acyclic i nd hnd
            cases nd with
            | sink _ => rfl
            | branch _ _ _ => simpa [DetBPNode.toEDT, DetBPNode.childrenLt, EDTForm.extVarsLt] using hlt }
  (env, .ext bp.root)

/-- Exact semantic equivalence between a deterministic branching program and its `eDT` encoding. -/
theorem DetBP.eval_toEDT {n : Nat} (bp : DetBP n) (α : Assignment n) :
    (bp.toEDT.2).eval bp.toEDT.1 α = bp.eval α := by
  have hnode : ∀ i, evalEDTExtVal α (bp.nodes.map DetBPNode.toEDT) i = evalDetBPAt α bp.nodes i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
        rw [evalEDTExtVal.eq_def, evalDetBPAt.eq_def, List.getElem?_map]
        cases hnd : bp.nodes[i]? with
        | none => rfl
        | some nd =>
            cases nd with
            | sink b => rfl
            | branch p lo hi =>
                simp only [Option.map_some, DetBPNode.toEDT, EDTForm.evalWith]
                cases p.eval α
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  split
                  · rename_i hlt; exact ih lo hlt
                  · rfl
                · simp only [↓reduceIte]
                  split
                  · rename_i hlt; exact ih hi hlt
                  · rfl
  exact hnode bp.root

/-- Linear size bound for `DetBP.toEDT`: `env.size + form.size ≤ 4 * bp.size + 1`. -/
theorem DetBP.toEDT_size_le {n : Nat} (bp : DetBP n) :
    bp.toEDT.1.size + bp.toEDT.2.size ≤ 4 * bp.size + 1 := by
  have hsum : ∀ ns : List (DetBPNode n),
      ((ns.map DetBPNode.toEDT).map (fun A => A.size + 1)).sum ≤ 4 * ns.length := by
    intro ns; induction ns with
    | nil => simp
    | cons nd rest ih =>
        have hnd : nd.toEDT.size ≤ 3 := by cases nd <;> simp [DetBPNode.toEDT, EDTForm.size]
        simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  dsimp only [DetBP.toEDT, EDTExtEnv.size, EDTForm.size, DetBP.size]
  have := hsum bp.nodes; omega

/-- Helper compiling an `EDTForm` into an acyclic `DetBPNode` table given node indices for
previously compiled extension variables `extIdx`. -/
def compileEDTToBP {n : Nat} (extIdx : Nat → Nat) (nodes : List (DetBPNode n)) :
    EDTForm n → List (DetBPNode n) × Nat
  | .const b => (nodes ++ [.sink b], nodes.length)
  | .atom p =>
      let idxF := nodes.length
      let idxT := nodes.length + 1
      let idxR := nodes.length + 2
      (nodes ++ [.sink false, .sink true, .branch p idxF idxT], idxR)
  | .ext i => (nodes, extIdx i)
  | .ite lo p hi =>
      let (nodes₁, rLo) := compileEDTToBP extIdx nodes lo
      let (nodes₂, rHi) := compileEDTToBP extIdx nodes₁ hi
      (nodes₂ ++ [.branch p rLo rHi], nodes₂.length)

private theorem acyclicDetBP_append_one {n : Nat} {ns : List (DetBPNode n)} {nd : DetBPNode n}
    (hac : acyclicDetBP ns = true) (hnd : nd.childrenLt ns.length = true) :
    acyclicDetBP (ns ++ [nd]) = true := by
  rw [acyclicDetBP_iff] at hac ⊢
  intro i x hx
  by_cases hi : i < ns.length
  · rw [List.getElem?_append_left hi] at hx; exact hac i x hx
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hx
    cases hk : i - ns.length with
    | zero => simp [hk] at hx; subst hx; rwa [show i = ns.length by omega]
    | succ _ => simp [hk] at hx

private theorem compileEDTToBP_spec {n : Nat} (extIdx : Nat → Nat) (bound : Nat)
    (α : Assignment n) (ρe : Nat → Bool) :
    ∀ (A : EDTForm n) (nodes : List (DetBPNode n)),
      acyclicDetBP nodes = true → A.extVarsLt bound = true →
      (∀ j < bound, extIdx j < nodes.length ∧ evalDetBPAt α nodes (extIdx j) = ρe j) →
      let p := compileEDTToBP extIdx nodes A
      (∃ extra, p.1 = nodes ++ extra) ∧ acyclicDetBP p.1 = true ∧ p.2 < p.1.length ∧
      p.1.length ≤ nodes.length + 3 * A.size ∧ evalDetBPAt α p.1 p.2 = A.evalWith α ρe := by
  intro A; induction A with
  | const b =>
      intro nodes hacyc _ _
      dsimp only [compileEDTToBP]
      refine ⟨⟨[.sink b], rfl⟩, acyclicDetBP_append_one hacyc rfl, by simp,
        by simp [EDTForm.size], ?_⟩
      rw [evalDetBPAt.eq_def, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  | atom p =>
      intro nodes hacyc _ _
      dsimp only [compileEDTToBP]
      have hac1 := acyclicDetBP_append_one hacyc (nd := .sink false) rfl
      have hac2 := acyclicDetBP_append_one hac1 (nd := .sink true) rfl
      have hac3 := acyclicDetBP_append_one hac2 (nd := .branch p nodes.length (nodes.length + 1))
        (by simp [DetBPNode.childrenLt])
      have heq : nodes ++ [.sink false, .sink true, .branch p nodes.length (nodes.length + 1)] =
          (nodes ++ [.sink false]) ++ [.sink true] ++
            [.branch p nodes.length (nodes.length + 1)] := by simp [List.append_assoc]
      refine ⟨⟨[.sink false, .sink true, .branch p nodes.length (nodes.length + 1)], rfl⟩,
        by rwa [heq], by simp, by simp [EDTForm.size], ?_⟩
      set ns' := nodes ++ [.sink false, .sink true, .branch p nodes.length (nodes.length + 1)]
      have hgetR : ns'[nodes.length + 2]? = some (.branch p nodes.length (nodes.length + 1)) := by
        dsimp only [ns']; rw [List.getElem?_append_right (by omega),
          show nodes.length + 2 - nodes.length = 2 by omega]; rfl
      have hgetF : ns'[nodes.length]? = some (.sink false) := by
        dsimp only [ns']; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hgetT : ns'[nodes.length + 1]? = some (.sink true) := by
        dsimp only [ns']; rw [List.getElem?_append_right (by omega),
          show nodes.length + 1 - nodes.length = 1 by omega]; rfl
      rw [evalDetBPAt.eq_def, hgetR]
      cases hp : p.eval α
      · simp only [Bool.false_eq_true, ↓reduceIte, EDTForm.evalWith, hp,
          show nodes.length < nodes.length + 2 by omega]; rw [evalDetBPAt.eq_def, hgetF]
      · simp only [↓reduceIte, EDTForm.evalWith, hp,
          show nodes.length + 1 < nodes.length + 2 by omega]; rw [evalDetBPAt.eq_def, hgetT]
  | ext i =>
      intro nodes hacyc hlt hext
      dsimp only [compileEDTToBP]
      have hi : i < bound := of_decide_eq_true hlt
      exact ⟨⟨[], by simp⟩, hacyc, (hext i hi).1, by simp [EDTForm.size], (hext i hi).2⟩
  | ite lo p hi ihl ihr =>
      intro nodes hacyc hlt hext
      dsimp only [compileEDTToBP]
      simp only [EDTForm.extVarsLt, Bool.and_eq_true] at hlt
      obtain ⟨⟨ex₁, hns₁⟩, hac₁, hr₁, hlen₁, hev₁⟩ := ihl nodes hacyc hlt.1 hext
      set ns₁ := (compileEDTToBP extIdx nodes lo).1; set r₁ := (compileEDTToBP extIdx nodes lo).2
      have hext₁ : ∀ j < bound, extIdx j < ns₁.length ∧ evalDetBPAt α ns₁ (extIdx j) = ρe j := by
        intro j hj; have ⟨hjl, hje⟩ := hext j hj
        have hle : nodes.length ≤ ns₁.length := by rw [hns₁]; simp
        exact ⟨by omega, by rw [hns₁, evalDetBPAt_append α nodes ex₁ _ hjl, hje]⟩
      obtain ⟨⟨ex₂, hns₂⟩, hac₂, hr₂, hlen₂, hev₂⟩ := ihr ns₁ hac₁ hlt.2 hext₁
      set ns₂ := (compileEDTToBP extIdx ns₁ hi).1; set r₂ := (compileEDTToBP extIdx ns₁ hi).2
      have hr₁₂ : r₁ < ns₂.length := by rw [hns₂]; simp; omega
      have hev₁₂ : evalDetBPAt α ns₂ r₁ = lo.evalWith α ρe := by
        rw [hns₂, evalDetBPAt_append α ns₁ ex₂ r₁ hr₁, hev₁]
      refine ⟨⟨ex₁ ++ ex₂ ++ [.branch p r₁ r₂], by
        show ns₂ ++ [DetBPNode.branch p r₁ r₂] = nodes ++ (ex₁ ++ ex₂ ++ [DetBPNode.branch p r₁ r₂])
        rw [hns₂, hns₁]; simp [List.append_assoc]⟩,
        acyclicDetBP_append_one hac₂ (by simp [DetBPNode.childrenLt]; omega),
        by simp, by simp only [List.length_append, List.length_cons, List.length_nil,
          EDTForm.size]; omega, ?_⟩
      set ns₃ := ns₂ ++ [DetBPNode.branch p r₁ r₂]
      rw [evalDetBPAt.eq_def]
      have hget : ns₃[ns₂.length]? = some (.branch p r₁ r₂) := by
        dsimp only [ns₃]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      rw [hget]
      cases hp : p.eval α
      · simp only [Bool.false_eq_true, ↓reduceIte, EDTForm.evalWith, hp, hr₁₂]
        rw [evalDetBPAt_append α ns₂ [.branch p r₁ r₂] r₁ hr₁₂, hev₁₂]
      · simp only [↓reduceIte, EDTForm.evalWith, hp, hr₂]
        rw [evalDetBPAt_append α ns₂ [.branch p r₁ r₂] r₂ hr₂, hev₂]

/-- Compile an entire `EDTExtEnv` sequentially into a `DetBPNode` table and extension-to-node map. -/
def compileEDTEnvToBP {n : Nat} :
    List (EDTForm n) → List (DetBPNode n) → List Nat → List (DetBPNode n) × List Nat
  | [], nodes, idxs => (nodes, idxs)
  | A :: rest, nodes, idxs =>
      let (nodes', r) := compileEDTToBP (fun j => idxs.getD j 0) nodes A
      compileEDTEnvToBP rest nodes' (idxs ++ [r])

private theorem compileEDTEnvToBP_spec {n : Nat} (α : Assignment n) (allDefs : List (EDTForm n)) :
    ∀ (off : Nat) (rem : List (EDTForm n)) (nodes : List (DetBPNode n)) (idxs : List Nat),
      acyclicDetBP nodes = true → idxs.length = off →
      (∀ k, k < rem.length → allDefs[off + k]? = rem[k]?) →
      acyclicEDTDefsAux off rem = true →
      (∀ j < off, idxs.getD j 0 < nodes.length ∧
        evalDetBPAt α nodes (idxs.getD j 0) = evalEDTExtVal α allDefs j) →
      let p := compileEDTEnvToBP rem nodes idxs
      acyclicDetBP p.1 = true ∧ p.2.length = off + rem.length ∧
      p.1.length ≤ nodes.length + 3 * (rem.map (fun A => A.size + 1)).sum ∧
      (∀ j < off + rem.length, p.2.getD j 0 < p.1.length ∧
        evalDetBPAt α p.1 (p.2.getD j 0) = evalEDTExtVal α allDefs j) := by
  intro off rem; induction rem generalizing off with
  | nil =>
      intro nodes idxs hac hlen _ _ hext
      dsimp only [compileEDTEnvToBP]
      exact ⟨hac, by simpa using hlen, by simp, by simpa using hext⟩
  | cons A rest ih =>
      intro nodes idxs hac hlen hmatch hacyc hext
      dsimp only [compileEDTEnvToBP]
      simp only [acyclicEDTDefsAux, acyclicListAux, Bool.and_eq_true] at hacyc
      obtain ⟨⟨ex, hns⟩, hac₁, hr, hlen₁, hev₁⟩ :=
        compileEDTToBP_spec (fun j => idxs.getD j 0) off α (evalEDTExtVal α allDefs)
          A nodes hac hacyc.1 hext
      set ns₁ := (compileEDTToBP (fun j => idxs.getD j 0) nodes A).1
      set r := (compileEDTToBP (fun j => idxs.getD j 0) nodes A).2
      have hdef0 : allDefs[off]? = some A := by simpa using hmatch 0 (by simp)
      have hevA : evalDetBPAt α ns₁ r = evalEDTExtVal α allDefs off := by
        rw [hev₁, ← evalEDTExtVal_eq α allDefs hdef0 hacyc.1]
      have hext₁ : ∀ j < off + 1, (idxs ++ [r]).getD j 0 < ns₁.length ∧
          evalDetBPAt α ns₁ ((idxs ++ [r]).getD j 0) = evalEDTExtVal α allDefs j := by
        intro j hj
        by_cases hjlt : j < off
        · have hget : (idxs ++ [r]).getD j 0 = idxs.getD j 0 := by
            simp only [List.getD, List.getElem?_append_left (by omega : j < idxs.length)]
          rw [hget]; have ⟨hjl, hje⟩ := hext j hjlt
          have hlen_le : nodes.length ≤ ns₁.length := by rw [hns]; simp
          exact ⟨by omega, by rw [hns, evalDetBPAt_append α nodes ex _ hjl, hje]⟩
        · have hjeq : j = off := by omega
          subst hjeq
          have hget : (idxs ++ [r]).getD j 0 = r := by
            simp only [List.getD, List.getElem?_append_right (by omega : idxs.length ≤ j), hlen,
              Nat.sub_self]; rfl
          rw [hget]; exact ⟨hr, hevA⟩
      have hmatch₁ : ∀ k, k < rest.length → allDefs[(off + 1) + k]? = rest[k]? := by
        intro k hk; have := hmatch (k + 1) (by simp; omega)
        rwa [show off + (k + 1) = (off + 1) + k by omega] at this
      obtain ⟨hac', hlen', hsz', hext'⟩ :=
        ih (off + 1) ns₁ (idxs ++ [r]) hac₁ (by simp [hlen]) hmatch₁ hacyc.2 hext₁
      refine ⟨hac', ?_, ?_, ?_⟩
      · show (compileEDTEnvToBP rest ns₁ (idxs ++ [r])).2.length = off + (rest.length + 1); omega
      · show (compileEDTEnvToBP rest ns₁ (idxs ++ [r])).1.length ≤
            nodes.length + 3 * ((A.size + 1) + (rest.map (fun X => X.size + 1)).sum); omega
      · intro j hj; exact hext' j (by simp only [List.length_cons] at hj; omega)

/-- Convert any `EDTForm n` over an acyclic `EDTExtEnv n` into an equivalent linear-size `DetBP n`
(Buss–Das–Knop §5.1). -/
def EDTForm.toDetBP {n : Nat} (env : EDTExtEnv n) (A : EDTForm n)
    (hA : A.extVarsLt env.defs.length = true) : DetBP n :=
  let p1 := compileEDTEnvToBP env.defs [] []
  let p2 := compileEDTToBP (fun j => p1.2.getD j 0) p1.1 A
  have h1 := compileEDTEnvToBP_spec (fun _ => false) env.defs 0 env.defs [] []
    rfl rfl (fun _ _ => by simp) env.acyclic (fun _ h => absurd h (Nat.not_lt_zero _))
  have h2 := compileEDTToBP_spec (fun j => p1.2.getD j 0) env.defs.length
    (fun _ => false) (evalEDTExtVal (fun _ => false) env.defs) A p1.1
    h1.1 hA (by simpa only [Nat.zero_add] using h1.2.2.2)
  { nodes := p2.1, acyclic := h2.2.1, root := p2.2, root_lt := h2.2.2.1 }

/-- Exact semantic equivalence of `EDTForm.toDetBP`. -/
theorem EDTForm.eval_toDetBP {n : Nat} (env : EDTExtEnv n) (A : EDTForm n)
    (hA : A.extVarsLt env.defs.length = true) (α : Assignment n) :
    (A.toDetBP env hA).eval α = A.eval env α := by
  have h1 := compileEDTEnvToBP_spec α env.defs 0 env.defs [] []
    rfl rfl (fun _ _ => by simp) env.acyclic (fun _ h => absurd h (Nat.not_lt_zero _))
  have h2 := compileEDTToBP_spec (fun j => (compileEDTEnvToBP env.defs [] []).2.getD j 0)
    env.defs.length α (evalEDTExtVal α env.defs) A (compileEDTEnvToBP env.defs [] []).1
    h1.1 hA (by simpa only [Nat.zero_add] using h1.2.2.2)
  exact h2.2.2.2.2

/-- Linear size bound for `EDTForm.toDetBP`: `bp.size ≤ 3 * (env.size + A.size)`. -/
theorem EDTForm.toDetBP_size_le {n : Nat} (env : EDTExtEnv n) (A : EDTForm n)
    (hA : A.extVarsLt env.defs.length = true) :
    (A.toDetBP env hA).size ≤ 3 * (env.size + A.size) := by
  have h1 := compileEDTEnvToBP_spec (fun _ => false) env.defs 0 env.defs [] []
    rfl rfl (fun _ _ => by simp) env.acyclic (fun _ h => absurd h (Nat.not_lt_zero _))
  have h2 := compileEDTToBP_spec (fun j => (compileEDTEnvToBP env.defs [] []).2.getD j 0)
    env.defs.length (fun _ => false) (evalEDTExtVal (fun _ => false) env.defs)
    A (compileEDTEnvToBP env.defs [] []).1 h1.1 hA (by simpa only [Nat.zero_add] using h1.2.2.2)
  have hsz1 := h1.2.2.1; have hsz2 := h2.2.2.2.1
  dsimp only [EDTForm.toDetBP, DetBP.size, EDTExtEnv.size] at hsz1 hsz2 ⊢
  simp only [List.length_nil, Nat.zero_add] at hsz1
  omega

/-- Node of a nondeterministic branching program (`NondetBP`) DAG (Buss–Das–Knop §5.1): adds
nondeterministic disjunction gates `orNode l r`. -/
inductive NondetBPNode (n : Nat) where
  | sink (b : Bool)
  | branch (p : Lit n) (lo hi : Nat)
  | orNode (l r : Nat)
  deriving DecidableEq, Repr

/-- Acyclicity check for a single `NondetBPNode`. -/
def NondetBPNode.childrenLt {n : Nat} (bound : Nat) : NondetBPNode n → Bool
  | .sink _ => true
  | .branch _ lo hi => decide (lo < bound) && decide (hi < bound)
  | .orNode l r => decide (l < bound) && decide (r < bound)

/-- Auxiliary topological-order acyclicity checker for `NondetBPNode` lists. -/
def acyclicNondetBPAux {n : Nat} : Nat → List (NondetBPNode n) → Bool :=
  acyclicListAux NondetBPNode.childrenLt

/-- Topological acyclicity predicate for nondeterministic branching programs. -/
def acyclicNondetBP {n : Nat} (nodes : List (NondetBPNode n)) : Bool :=
  acyclicNondetBPAux 0 nodes

/-- Pointwise characterization of `acyclicNondetBPAux`. -/
theorem acyclicNondetBPAux_iff {n : Nat} (off : Nat) (nodes : List (NondetBPNode n)) :
    acyclicNondetBPAux off nodes = true ↔
      ∀ (i : Nat) (nd : NondetBPNode n), nodes[i]? = some nd → nd.childrenLt (off + i) = true :=
  acyclicListAux_iff NondetBPNode.childrenLt off nodes

/-- Pointwise characterization of `acyclicNondetBP`. -/
theorem acyclicNondetBP_iff {n : Nat} (nodes : List (NondetBPNode n)) :
    acyclicNondetBP nodes = true ↔
      ∀ (i : Nat) (nd : NondetBPNode n), nodes[i]? = some nd → nd.childrenLt i = true := by
  simpa [acyclicNondetBP] using acyclicNondetBPAux_iff 0 nodes

/-- Nondeterministic branching program (nondeterministic decision DAG) over `n` Boolean variables. -/
structure NondetBP (n : Nat) where
  nodes : List (NondetBPNode n)
  acyclic : acyclicNondetBP nodes = true
  root : Nat
  root_lt : root < nodes.length
  deriving DecidableEq, Repr

/-- Node-count size of a `NondetBP n`. -/
def NondetBP.size {n : Nat} (bp : NondetBP n) : Nat := bp.nodes.length

/-- Well-founded evaluation of node `i` in a `NondetBP`. -/
def evalNondetBPAt {n : Nat} (α : Assignment n) (nodes : List (NondetBPNode n)) (i : Nat) : Bool :=
  match nodes[i]? with
  | none => false
  | some (.sink b) => b
  | some (.branch p lo hi) =>
      if p.eval α then
        if hi < i then evalNondetBPAt α nodes hi else false
      else
        if lo < i then evalNondetBPAt α nodes lo else false
  | some (.orNode l r) =>
      (if l < i then evalNondetBPAt α nodes l else false) ||
      (if r < i then evalNondetBPAt α nodes r else false)
termination_by i

/-- Boolean evaluation of a `NondetBP n`. -/
def NondetBP.eval {n : Nat} (bp : NondetBP n) (α : Assignment n) : Bool :=
  evalNondetBPAt α bp.nodes bp.root

/-- Appending nodes preserves evaluation of all existing nodes in a `NondetBP`. -/
theorem evalNondetBPAt_append {n : Nat} (α : Assignment n) (ns₁ ns₂ : List (NondetBPNode n)) :
    ∀ i < ns₁.length, evalNondetBPAt α (ns₁ ++ ns₂) i = evalNondetBPAt α ns₁ i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi
      rw [evalNondetBPAt.eq_def, evalNondetBPAt.eq_def, List.getElem?_append_left hi]
      cases hnd : ns₁[i]? with
      | none => rfl
      | some nd =>
          cases nd with
          | sink _ => rfl
          | branch p lo h =>
              dsimp only
              split
              · split
                · rename_i hlt; exact ih h hlt (Nat.lt_trans hlt hi)
                · rfl
              · split
                · rename_i hlt; exact ih lo hlt (Nat.lt_trans hlt hi)
                · rfl
          | orNode l r =>
              dsimp only; congr 1
              · split
                · rename_i hlt; exact ih l hlt (Nat.lt_trans hlt hi)
                · rfl
              · split
                · rename_i hlt; exact ih r hlt (Nat.lt_trans hlt hi)
                · rfl

/-- Convert a `NondetBPNode` to its defining `ENDTForm`. -/
def NondetBPNode.toENDT {n : Nat} : NondetBPNode n → ENDTForm n
  | .sink b => .const b
  | .branch p lo hi => .ite (.ext lo) p (.ext hi)
  | .orNode l r => .or (.ext l) (.ext r)

/-- Convert any `NondetBP n` to an equivalent linear-size `(ENDTExtEnv n, ENDTForm n)`. -/
def NondetBP.toENDT {n : Nat} (bp : NondetBP n) : ENDTExtEnv n × ENDTForm n :=
  let env : ENDTExtEnv n :=
    { defs := bp.nodes.map NondetBPNode.toENDT
      acyclic := by
        rw [acyclicENDTDefs_iff]
        intro i A hA; rw [List.getElem?_map] at hA
        cases hnd : bp.nodes[i]? with
        | none => rw [hnd] at hA; cases hA
        | some nd =>
            rw [hnd] at hA; cases hA
            have hlt := (acyclicNondetBP_iff bp.nodes).mp bp.acyclic i nd hnd
            cases nd <;> simp [NondetBPNode.toENDT, NondetBPNode.childrenLt,
              ENDTForm.extVarsLt] at hlt ⊢ <;> exact hlt }
  (env, .ext bp.root)

/-- Exact semantic equivalence between a `NondetBP` and its `eNDT` encoding. -/
theorem NondetBP.eval_toENDT {n : Nat} (bp : NondetBP n) (α : Assignment n) :
    (bp.toENDT.2).eval bp.toENDT.1 α = bp.eval α := by
  have hnode : ∀ i, evalENDTExtVal α (bp.nodes.map NondetBPNode.toENDT) i =
      evalNondetBPAt α bp.nodes i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
        rw [evalENDTExtVal.eq_def, evalNondetBPAt.eq_def, List.getElem?_map]
        cases hnd : bp.nodes[i]? with
        | none => rfl
        | some nd =>
            cases nd with
            | sink _ => rfl
            | branch p lo hi =>
                simp only [Option.map_some, NondetBPNode.toENDT, ENDTForm.evalWith]
                cases p.eval α
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  split
                  · rename_i hlt; exact ih lo hlt
                  · rfl
                · simp only [↓reduceIte]
                  split
                  · rename_i hlt; exact ih hi hlt
                  · rfl
            | orNode l r =>
                simp only [Option.map_some, NondetBPNode.toENDT, ENDTForm.evalWith]
                congr 1
                · split
                  · rename_i hlt; exact ih l hlt
                  · rfl
                · split
                  · rename_i hlt; exact ih r hlt
                  · rfl
  exact hnode bp.root

/-- Linear size bound for `NondetBP.toENDT`. -/
theorem NondetBP.toENDT_size_le {n : Nat} (bp : NondetBP n) :
    bp.toENDT.1.size + bp.toENDT.2.size ≤ 4 * bp.size + 1 := by
  have hsum : ∀ ns : List (NondetBPNode n),
      ((ns.map NondetBPNode.toENDT).map (fun A => A.size + 1)).sum ≤ 4 * ns.length := by
    intro ns; induction ns with
    | nil => simp
    | cons nd rest ih =>
        have hnd : nd.toENDT.size ≤ 3 := by cases nd <;> simp [NondetBPNode.toENDT, ENDTForm.size]
        simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  dsimp only [NondetBP.toENDT, ENDTExtEnv.size, ENDTForm.size, NondetBP.size]
  have := hsum bp.nodes; omega

/-- Helper compiling an `ENDTForm` into an acyclic `NondetBPNode` table. -/
def compileENDTToNBP {n : Nat} (extIdx : Nat → Nat) (nodes : List (NondetBPNode n)) :
    ENDTForm n → List (NondetBPNode n) × Nat
  | .const b => (nodes ++ [.sink b], nodes.length)
  | .atom p =>
      let idxF := nodes.length
      let idxT := nodes.length + 1
      let idxR := nodes.length + 2
      (nodes ++ [.sink false, .sink true, .branch p idxF idxT], idxR)
  | .ext i => (nodes, extIdx i)
  | .ite lo p hi =>
      let (nodes₁, rLo) := compileENDTToNBP extIdx nodes lo
      let (nodes₂, rHi) := compileENDTToNBP extIdx nodes₁ hi
      (nodes₂ ++ [.branch p rLo rHi], nodes₂.length)
  | .or A B =>
      let (nodes₁, rA) := compileENDTToNBP extIdx nodes A
      let (nodes₂, rB) := compileENDTToNBP extIdx nodes₁ B
      (nodes₂ ++ [.orNode rA rB], nodes₂.length)

private theorem acyclicNondetBP_append_one {n : Nat} {ns : List (NondetBPNode n)}
    {nd : NondetBPNode n} (hac : acyclicNondetBP ns = true) (hnd : nd.childrenLt ns.length = true) :
    acyclicNondetBP (ns ++ [nd]) = true := by
  rw [acyclicNondetBP_iff] at hac ⊢
  intro i x hx
  by_cases hi : i < ns.length
  · rw [List.getElem?_append_left hi] at hx; exact hac i x hx
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hx
    cases hk : i - ns.length with
    | zero => simp [hk] at hx; subst hx; rwa [show i = ns.length by omega]
    | succ _ => simp [hk] at hx

private theorem compileENDTToNBP_spec {n : Nat} (extIdx : Nat → Nat) (bound : Nat)
    (α : Assignment n) (ρe : Nat → Bool) :
    ∀ (A : ENDTForm n) (nodes : List (NondetBPNode n)),
      acyclicNondetBP nodes = true → A.extVarsLt bound = true →
      (∀ j < bound, extIdx j < nodes.length ∧ evalNondetBPAt α nodes (extIdx j) = ρe j) →
      let p := compileENDTToNBP extIdx nodes A
      (∃ extra, p.1 = nodes ++ extra) ∧ acyclicNondetBP p.1 = true ∧ p.2 < p.1.length ∧
      p.1.length ≤ nodes.length + 3 * A.size ∧ evalNondetBPAt α p.1 p.2 = A.evalWith α ρe := by
  intro A; induction A with
  | const b =>
      intro nodes hacyc _ _
      dsimp only [compileENDTToNBP]
      refine ⟨⟨[.sink b], rfl⟩, acyclicNondetBP_append_one hacyc rfl, by simp,
        by simp [ENDTForm.size], ?_⟩
      rw [evalNondetBPAt.eq_def, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  | atom p =>
      intro nodes hacyc _ _
      dsimp only [compileENDTToNBP]
      have hac1 := acyclicNondetBP_append_one hacyc (nd := .sink false) rfl
      have hac2 := acyclicNondetBP_append_one hac1 (nd := .sink true) rfl
      have hac3 := acyclicNondetBP_append_one hac2 (nd := .branch p nodes.length (nodes.length + 1))
        (by simp [NondetBPNode.childrenLt])
      have heq : nodes ++ [.sink false, .sink true, .branch p nodes.length (nodes.length + 1)] =
          (nodes ++ [.sink false]) ++ [.sink true] ++
            [.branch p nodes.length (nodes.length + 1)] := by simp [List.append_assoc]
      refine ⟨⟨[.sink false, .sink true, .branch p nodes.length (nodes.length + 1)], rfl⟩,
        by rwa [heq], by simp, by simp [ENDTForm.size], ?_⟩
      set ns' := nodes ++ [.sink false, .sink true, .branch p nodes.length (nodes.length + 1)]
      have hgetR : ns'[nodes.length + 2]? = some (.branch p nodes.length (nodes.length + 1)) := by
        dsimp only [ns']; rw [List.getElem?_append_right (by omega),
          show nodes.length + 2 - nodes.length = 2 by omega]; rfl
      have hgetF : ns'[nodes.length]? = some (.sink false) := by
        dsimp only [ns']; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hgetT : ns'[nodes.length + 1]? = some (.sink true) := by
        dsimp only [ns']; rw [List.getElem?_append_right (by omega),
          show nodes.length + 1 - nodes.length = 1 by omega]; rfl
      rw [evalNondetBPAt.eq_def, hgetR]
      cases hp : p.eval α
      · simp only [Bool.false_eq_true, ↓reduceIte, ENDTForm.evalWith, hp,
          show nodes.length < nodes.length + 2 by omega]; rw [evalNondetBPAt.eq_def, hgetF]
      · simp only [↓reduceIte, ENDTForm.evalWith, hp,
          show nodes.length + 1 < nodes.length + 2 by omega]; rw [evalNondetBPAt.eq_def, hgetT]
  | ext i =>
      intro nodes hacyc hlt hext
      dsimp only [compileENDTToNBP]
      have hi : i < bound := of_decide_eq_true hlt
      exact ⟨⟨[], by simp⟩, hacyc, (hext i hi).1, by simp [ENDTForm.size], (hext i hi).2⟩
  | ite lo p hi ihl ihr =>
      intro nodes hacyc hlt hext
      dsimp only [compileENDTToNBP]
      simp only [ENDTForm.extVarsLt, Bool.and_eq_true] at hlt
      obtain ⟨⟨ex₁, hns₁⟩, hac₁, hr₁, hlen₁, hev₁⟩ := ihl nodes hacyc hlt.1 hext
      set ns₁ := (compileENDTToNBP extIdx nodes lo).1; set r₁ := (compileENDTToNBP extIdx nodes lo).2
      have hext₁ : ∀ j < bound, extIdx j < ns₁.length ∧ evalNondetBPAt α ns₁ (extIdx j) = ρe j := by
        intro j hj; have ⟨hjl, hje⟩ := hext j hj
        have hlen_le : nodes.length ≤ ns₁.length := by rw [hns₁]; simp
        exact ⟨by omega, by rw [hns₁, evalNondetBPAt_append α nodes ex₁ _ hjl, hje]⟩
      obtain ⟨⟨ex₂, hns₂⟩, hac₂, hr₂, hlen₂, hev₂⟩ := ihr ns₁ hac₁ hlt.2 hext₁
      set ns₂ := (compileENDTToNBP extIdx ns₁ hi).1; set r₂ := (compileENDTToNBP extIdx ns₁ hi).2
      have hr₁₂ : r₁ < ns₂.length := by rw [hns₂]; simp; omega
      have hev₁₂ : evalNondetBPAt α ns₂ r₁ = lo.evalWith α ρe := by
        rw [hns₂, evalNondetBPAt_append α ns₁ ex₂ r₁ hr₁, hev₁]
      refine ⟨⟨ex₁ ++ ex₂ ++ [.branch p r₁ r₂], by
        show ns₂ ++ [NondetBPNode.branch p r₁ r₂] =
          nodes ++ (ex₁ ++ ex₂ ++ [NondetBPNode.branch p r₁ r₂])
        rw [hns₂, hns₁]; simp [List.append_assoc]⟩,
        acyclicNondetBP_append_one hac₂ (by simp [NondetBPNode.childrenLt]; omega),
        by simp, by simp only [List.length_append, List.length_cons, List.length_nil,
          ENDTForm.size]; omega, ?_⟩
      set ns₃ := ns₂ ++ [NondetBPNode.branch p r₁ r₂]
      rw [evalNondetBPAt.eq_def]
      have hget : ns₃[ns₂.length]? = some (.branch p r₁ r₂) := by
        dsimp only [ns₃]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      rw [hget]
      cases hp : p.eval α
      · simp only [Bool.false_eq_true, ↓reduceIte, ENDTForm.evalWith, hp, hr₁₂]
        rw [evalNondetBPAt_append α ns₂ [.branch p r₁ r₂] r₁ hr₁₂, hev₁₂]
      · simp only [↓reduceIte, ENDTForm.evalWith, hp, hr₂]
        rw [evalNondetBPAt_append α ns₂ [.branch p r₁ r₂] r₂ hr₂, hev₂]
  | or A B ihA ihB =>
      intro nodes hacyc hlt hext
      dsimp only [compileENDTToNBP]
      simp only [ENDTForm.extVarsLt, Bool.and_eq_true] at hlt
      obtain ⟨⟨ex₁, hns₁⟩, hac₁, hr₁, hlen₁, hev₁⟩ := ihA nodes hacyc hlt.1 hext
      set ns₁ := (compileENDTToNBP extIdx nodes A).1; set r₁ := (compileENDTToNBP extIdx nodes A).2
      have hext₁ : ∀ j < bound, extIdx j < ns₁.length ∧ evalNondetBPAt α ns₁ (extIdx j) = ρe j := by
        intro j hj; have ⟨hjl, hje⟩ := hext j hj
        have hlen_le : nodes.length ≤ ns₁.length := by rw [hns₁]; simp
        exact ⟨by omega, by rw [hns₁, evalNondetBPAt_append α nodes ex₁ _ hjl, hje]⟩
      obtain ⟨⟨ex₂, hns₂⟩, hac₂, hr₂, hlen₂, hev₂⟩ := ihB ns₁ hac₁ hlt.2 hext₁
      set ns₂ := (compileENDTToNBP extIdx ns₁ B).1; set r₂ := (compileENDTToNBP extIdx ns₁ B).2
      have hr₁₂ : r₁ < ns₂.length := by rw [hns₂]; simp; omega
      have hev₁₂ : evalNondetBPAt α ns₂ r₁ = A.evalWith α ρe := by
        rw [hns₂, evalNondetBPAt_append α ns₁ ex₂ r₁ hr₁, hev₁]
      refine ⟨⟨ex₁ ++ ex₂ ++ [.orNode r₁ r₂], by
        show ns₂ ++ [NondetBPNode.orNode r₁ r₂] =
          nodes ++ (ex₁ ++ ex₂ ++ [NondetBPNode.orNode r₁ r₂])
        rw [hns₂, hns₁]; simp [List.append_assoc]⟩,
        acyclicNondetBP_append_one hac₂ (by simp [NondetBPNode.childrenLt]; omega),
        by simp, by simp only [List.length_append, List.length_cons, List.length_nil,
          ENDTForm.size]; omega, ?_⟩
      set ns₃ := ns₂ ++ [NondetBPNode.orNode r₁ r₂]
      rw [evalNondetBPAt.eq_def]
      have hget : ns₃[ns₂.length]? = some (.orNode r₁ r₂) := by
        dsimp only [ns₃]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      rw [hget]
      simp only [hr₁₂, hr₂, ↓reduceIte, ENDTForm.evalWith]
      rw [evalNondetBPAt_append α ns₂ [.orNode r₁ r₂] r₁ hr₁₂,
        evalNondetBPAt_append α ns₂ [.orNode r₁ r₂] r₂ hr₂, hev₁₂, hev₂]

/-- Compile an `ENDTExtEnv` sequentially into a `NondetBPNode` table. -/
def compileENDTEnvToNBP {n : Nat} :
    List (ENDTForm n) → List (NondetBPNode n) → List Nat → List (NondetBPNode n) × List Nat
  | [], nodes, idxs => (nodes, idxs)
  | A :: rest, nodes, idxs =>
      let (nodes', r) := compileENDTToNBP (fun j => idxs.getD j 0) nodes A
      compileENDTEnvToNBP rest nodes' (idxs ++ [r])

private theorem compileENDTEnvToNBP_spec {n : Nat} (α : Assignment n)
    (allDefs : List (ENDTForm n)) :
    ∀ (off : Nat) (rem : List (ENDTForm n)) (nodes : List (NondetBPNode n)) (idxs : List Nat),
      acyclicNondetBP nodes = true → idxs.length = off →
      (∀ k, k < rem.length → allDefs[off + k]? = rem[k]?) →
      acyclicENDTDefsAux off rem = true →
      (∀ j < off, idxs.getD j 0 < nodes.length ∧
        evalNondetBPAt α nodes (idxs.getD j 0) = evalENDTExtVal α allDefs j) →
      let p := compileENDTEnvToNBP rem nodes idxs
      acyclicNondetBP p.1 = true ∧ p.2.length = off + rem.length ∧
      p.1.length ≤ nodes.length + 3 * (rem.map (fun A => A.size + 1)).sum ∧
      (∀ j < off + rem.length, p.2.getD j 0 < p.1.length ∧
        evalNondetBPAt α p.1 (p.2.getD j 0) = evalENDTExtVal α allDefs j) := by
  intro off rem; induction rem generalizing off with
  | nil =>
      intro nodes idxs hac hlen _ _ hext
      dsimp only [compileENDTEnvToNBP]
      exact ⟨hac, by simpa using hlen, by simp, by simpa using hext⟩
  | cons A rest ih =>
      intro nodes idxs hac hlen hmatch hacyc hext
      dsimp only [compileENDTEnvToNBP]
      simp only [acyclicENDTDefsAux, acyclicListAux, Bool.and_eq_true] at hacyc
      obtain ⟨⟨ex, hns⟩, hac₁, hr, hlen₁, hev₁⟩ :=
        compileENDTToNBP_spec (fun j => idxs.getD j 0) off α (evalENDTExtVal α allDefs)
          A nodes hac hacyc.1 hext
      set ns₁ := (compileENDTToNBP (fun j => idxs.getD j 0) nodes A).1
      set r := (compileENDTToNBP (fun j => idxs.getD j 0) nodes A).2
      have hdef0 : allDefs[off]? = some A := by simpa using hmatch 0 (by simp)
      have hevA : evalNondetBPAt α ns₁ r = evalENDTExtVal α allDefs off := by
        rw [hev₁, ← evalENDTExtVal_eq α allDefs hdef0 hacyc.1]
      have hext₁ : ∀ j < off + 1, (idxs ++ [r]).getD j 0 < ns₁.length ∧
          evalNondetBPAt α ns₁ ((idxs ++ [r]).getD j 0) = evalENDTExtVal α allDefs j := by
        intro j hj
        by_cases hjlt : j < off
        · have hget : (idxs ++ [r]).getD j 0 = idxs.getD j 0 := by
            simp only [List.getD, List.getElem?_append_left (by omega : j < idxs.length)]
          rw [hget]; have ⟨hjl, hje⟩ := hext j hjlt
          have hlen_le : nodes.length ≤ ns₁.length := by rw [hns]; simp
          exact ⟨by omega, by rw [hns, evalNondetBPAt_append α nodes ex _ hjl, hje]⟩
        · have hjeq : j = off := by omega
          subst hjeq
          have hget : (idxs ++ [r]).getD j 0 = r := by
            simp only [List.getD, List.getElem?_append_right (by omega : idxs.length ≤ j), hlen,
              Nat.sub_self]; rfl
          rw [hget]; exact ⟨hr, hevA⟩
      have hmatch₁ : ∀ k, k < rest.length → allDefs[(off + 1) + k]? = rest[k]? := by
        intro k hk; have := hmatch (k + 1) (by simp; omega)
        rwa [show off + (k + 1) = (off + 1) + k by omega] at this
      obtain ⟨hac', hlen', hsz', hext'⟩ :=
        ih (off + 1) ns₁ (idxs ++ [r]) hac₁ (by simp [hlen]) hmatch₁ hacyc.2 hext₁
      refine ⟨hac', ?_, ?_, ?_⟩
      · show (compileENDTEnvToNBP rest ns₁ (idxs ++ [r])).2.length = off + (rest.length + 1); omega
      · show (compileENDTEnvToNBP rest ns₁ (idxs ++ [r])).1.length ≤
            nodes.length + 3 * ((A.size + 1) + (rest.map (fun X => X.size + 1)).sum); omega
      · intro j hj; exact hext' j (by simp only [List.length_cons] at hj; omega)

/-- Convert any `ENDTForm n` over an acyclic `ENDTExtEnv n` into an equivalent linear-size
`NondetBP n` (Buss–Das–Knop §5.1). -/
def ENDTForm.toNondetBP {n : Nat} (env : ENDTExtEnv n) (A : ENDTForm n)
    (hA : A.extVarsLt env.defs.length = true) : NondetBP n :=
  let p1 := compileENDTEnvToNBP env.defs [] []
  let p2 := compileENDTToNBP (fun j => p1.2.getD j 0) p1.1 A
  have h1 := compileENDTEnvToNBP_spec (fun _ => false) env.defs 0 env.defs [] []
    rfl rfl (fun _ _ => by simp) env.acyclic (fun _ h => absurd h (Nat.not_lt_zero _))
  have h2 := compileENDTToNBP_spec (fun j => p1.2.getD j 0) env.defs.length
    (fun _ => false) (evalENDTExtVal (fun _ => false) env.defs) A p1.1
    h1.1 hA (by simpa only [Nat.zero_add] using h1.2.2.2)
  { nodes := p2.1, acyclic := h2.2.1, root := p2.2, root_lt := h2.2.2.1 }

/-- Exact semantic equivalence of `ENDTForm.toNondetBP`. -/
theorem ENDTForm.eval_toNondetBP {n : Nat} (env : ENDTExtEnv n) (A : ENDTForm n)
    (hA : A.extVarsLt env.defs.length = true) (α : Assignment n) :
    (A.toNondetBP env hA).eval α = A.eval env α := by
  have h1 := compileENDTEnvToNBP_spec α env.defs 0 env.defs [] []
    rfl rfl (fun _ _ => by simp) env.acyclic (fun _ h => absurd h (Nat.not_lt_zero _))
  have h2 := compileENDTToNBP_spec (fun j => (compileENDTEnvToNBP env.defs [] []).2.getD j 0)
    env.defs.length α (evalENDTExtVal α env.defs) A (compileENDTEnvToNBP env.defs [] []).1
    h1.1 hA (by simpa only [Nat.zero_add] using h1.2.2.2)
  exact h2.2.2.2.2

/-- Linear size bound for `ENDTForm.toNondetBP`: `bp.size ≤ 3 * (env.size + A.size)`. -/
theorem ENDTForm.toNondetBP_size_le {n : Nat} (env : ENDTExtEnv n) (A : ENDTForm n)
    (hA : A.extVarsLt env.defs.length = true) :
    (A.toNondetBP env hA).size ≤ 3 * (env.size + A.size) := by
  have h1 := compileENDTEnvToNBP_spec (fun _ => false) env.defs 0 env.defs [] []
    rfl rfl (fun _ _ => by simp) env.acyclic (fun _ h => absurd h (Nat.not_lt_zero _))
  have h2 := compileENDTToNBP_spec (fun j => (compileENDTEnvToNBP env.defs [] []).2.getD j 0)
    env.defs.length (fun _ => false) (evalENDTExtVal (fun _ => false) env.defs)
    A (compileENDTEnvToNBP env.defs [] []).1 h1.1 hA (by simpa only [Nat.zero_add] using h1.2.2.2)
  have hsz1 := h1.2.2.1; have hsz2 := h2.2.2.2.1
  dsimp only [ENDTForm.toNondetBP, NondetBP.size, ENDTExtEnv.size] at hsz1 hsz2 ⊢
  simp only [List.length_nil, Nat.zero_add] at hsz1
  omega

/-! ### Example 5.5 (`AtLeast2of4` OBDD / Branching Program in `eLDT`) -/

/-- OBDD orderedness check for a `DetBP n` under the canonical variable order `0 < 1 < ... < n-1`:
every branch edge from a node querying variable `v` to a branch node querying variable `v'`
strictly increases the variable index (`v < v'`). -/
def DetBP.isOrdered {n : Nat} (bp : DetBP n) : Bool :=
  let childOk (v : Nat) (c : Nat) : Bool :=
    match bp.nodes[c]? with
    | some (.branch q _ _) => decide (v < q.var.val)
    | _ => true
  bp.nodes.all fun nd =>
    match nd with
    | .sink _ => true
    | .branch p lo hi => childOk p.var.val lo && childOk p.var.val hi

/-- Reference Boolean specification of `AtLeast2of4`: true iff at least two of the four input
variables `(w, x, y, z)` are `true` (Buss–Das–Knop Example 5.5). -/
def atLeast2of4Spec (α : Assignment 4) : Bool :=
  let c := (if α 0 then 1 else 0) + (if α 1 then 1 else 0) +
           (if α 2 then 1 else 0) + (if α 3 then 1 else 0)
  decide (2 ≤ c)

/-- Explicit `eLDT` extension environment for Example 5.5 (`AtLeast2of4`), ordered bottom-up:
`e_0 ↔ 0 z 1` (`e_{3,1}`), `e_1 ↔ 0 y e_0` (`e_{2,0}`), `e_2 ↔ e_0 y 1` (`e_{2,1}`),
`e_3 ↔ e_1 x e_2` (`e_{1,0}`), `e_4 ↔ e_2 x 1` (`e_{1,1}`). -/
def atLeast2of4Env : EDTExtEnv 4 where
  defs :=
    [ .ite (.const false) ⟨3, true⟩ (.const true),
      .ite (.const false) ⟨2, true⟩ (.ext 0),
      .ite (.ext 0) ⟨2, true⟩ (.const true),
      .ite (.ext 1) ⟨1, true⟩ (.ext 2),
      .ite (.ext 2) ⟨1, true⟩ (.const true) ]
  acyclic := by decide

/-- Root `eDT` formula `e_{1,0} w e_{1,1}` (`e_3 w e_4`) for Example 5.5 (`AtLeast2of4`). -/
def atLeast2of4EDT : EDTForm 4 :=
  .ite (.ext 3) ⟨0, true⟩ (.ext 4)

/-- Explicit OBDD (`DetBP 4`) for Example 5.5 (`AtLeast2of4`), with nodes `0 = sink 0`,
`1 = sink 1`, `2 = z`, `3 = y_0`, `4 = y_1`, `5 = x_0`, `6 = x_1`, `7 = w` (root). -/
def atLeast2of4BP : DetBP 4 where
  nodes :=
    [ .sink false,
      .sink true,
      .branch ⟨3, true⟩ 0 1,
      .branch ⟨2, true⟩ 0 2,
      .branch ⟨2, true⟩ 2 1,
      .branch ⟨1, true⟩ 3 4,
      .branch ⟨1, true⟩ 4 1,
      .branch ⟨0, true⟩ 5 6 ]
  acyclic := by decide
  root := 7
  root_lt := by decide

/-- Example 5.5 (`AtLeast2of4`) is an ordered branching program (OBDD) under `w < x < y < z`. -/
theorem atLeast2of4_obdd_ordered : atLeast2of4BP.isOrdered = true := by decide

/-- Exact evaluation equivalence of the Example 5.5 `eLDT` representation (`atLeast2of4EDT`) with
`atLeast2of4Spec` across all `16` truth assignments. -/
theorem atLeast2of4_edt_eval_eq (α : Assignment 4) :
    atLeast2of4EDT.eval atLeast2of4Env α = atLeast2of4Spec α := by
  have hd0 : atLeast2of4Env.defs[0]? = some (.ite (.const false) ⟨3, true⟩ (.const true)) := rfl
  have hd1 : atLeast2of4Env.defs[1]? = some (.ite (.const false) ⟨2, true⟩ (.ext 0)) := rfl
  have hd2 : atLeast2of4Env.defs[2]? = some (.ite (.ext 0) ⟨2, true⟩ (.const true)) := rfl
  have hd3 : atLeast2of4Env.defs[3]? = some (.ite (.ext 1) ⟨1, true⟩ (.ext 2)) := rfl
  have hd4 : atLeast2of4Env.defs[4]? = some (.ite (.ext 2) ⟨1, true⟩ (.const true)) := rfl
  have he0 : evalEDTExtVal α atLeast2of4Env.defs 0 = α 3 := by
    rw [evalEDTExtVal.eq_def, hd0]; simp [EDTForm.evalWith, Lit.eval]
  have he1 : evalEDTExtVal α atLeast2of4Env.defs 1 = (α 2 && α 3) := by
    rw [evalEDTExtVal.eq_def, hd1]; simp [EDTForm.evalWith, Lit.eval, he0]
  have he2 : evalEDTExtVal α atLeast2of4Env.defs 2 = (α 2 || α 3) := by
    rw [evalEDTExtVal.eq_def, hd2]; simp [EDTForm.evalWith, Lit.eval, he0]
  have he3 : evalEDTExtVal α atLeast2of4Env.defs 3 = (if α 1 then α 2 || α 3 else α 2 && α 3) := by
    rw [evalEDTExtVal.eq_def, hd3]; simp [EDTForm.evalWith, Lit.eval, he1, he2]
  have he4 : evalEDTExtVal α atLeast2of4Env.defs 4 = (α 1 || α 2 || α 3) := by
    rw [evalEDTExtVal.eq_def, hd4]; simp [EDTForm.evalWith, Lit.eval, he2]; cases α 1 <;> simp
  dsimp only [atLeast2of4EDT, EDTForm.eval, EDTForm.evalWith, atLeast2of4Spec, Lit.eval]
  rw [he3, he4]
  rcases Bool.eq_false_or_eq_true (α 0) with h0 | h0 <;> rcases Bool.eq_false_or_eq_true (α 1) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (α 2) with h2 | h2 <;> rcases Bool.eq_false_or_eq_true (α 3) with h3 | h3 <;>
    simp [h0, h1, h2, h3]

/-- Exact evaluation equivalence of the Example 5.5 OBDD (`atLeast2of4BP`) with both
`atLeast2of4Spec` and `atLeast2of4EDT`. -/
theorem atLeast2of4_bp_eval_eq (α : Assignment 4) :
    atLeast2of4BP.eval α = atLeast2of4Spec α ∧
    atLeast2of4BP.eval α = atLeast2of4EDT.eval atLeast2of4Env α := by
  have hg0 : atLeast2of4BP.nodes[0]? = some (.sink false) := rfl
  have hg1 : atLeast2of4BP.nodes[1]? = some (.sink true) := rfl
  have hg2 : atLeast2of4BP.nodes[2]? = some (.branch ⟨3, true⟩ 0 1) := rfl
  have hg3 : atLeast2of4BP.nodes[3]? = some (.branch ⟨2, true⟩ 0 2) := rfl
  have hg4 : atLeast2of4BP.nodes[4]? = some (.branch ⟨2, true⟩ 2 1) := rfl
  have hg5 : atLeast2of4BP.nodes[5]? = some (.branch ⟨1, true⟩ 3 4) := rfl
  have hg6 : atLeast2of4BP.nodes[6]? = some (.branch ⟨1, true⟩ 4 1) := rfl
  have hg7 : atLeast2of4BP.nodes[7]? = some (.branch ⟨0, true⟩ 5 6) := rfl
  have h0 : evalDetBPAt α atLeast2of4BP.nodes 0 = false := by rw [evalDetBPAt.eq_def, hg0]
  have h1 : evalDetBPAt α atLeast2of4BP.nodes 1 = true := by rw [evalDetBPAt.eq_def, hg1]
  have h2 : evalDetBPAt α atLeast2of4BP.nodes 2 = α 3 := by
    rw [evalDetBPAt.eq_def, hg2]; simp [Lit.eval, h0, h1]
  have h3 : evalDetBPAt α atLeast2of4BP.nodes 3 = (α 2 && α 3) := by
    rw [evalDetBPAt.eq_def, hg3]; simp [Lit.eval, h0, h2]
  have h4 : evalDetBPAt α atLeast2of4BP.nodes 4 = (α 2 || α 3) := by
    rw [evalDetBPAt.eq_def, hg4]; simp [Lit.eval, h1, h2]
  have h5 : evalDetBPAt α atLeast2of4BP.nodes 5 = (if α 1 then α 2 || α 3 else α 2 && α 3) := by
    rw [evalDetBPAt.eq_def, hg5]; simp [Lit.eval, h3, h4]
  have h6 : evalDetBPAt α atLeast2of4BP.nodes 6 = (α 1 || α 2 || α 3) := by
    rw [evalDetBPAt.eq_def, hg6]; simp [Lit.eval, h1, h4]; cases α 1 <;> simp
  have hbp : atLeast2of4BP.eval α = atLeast2of4Spec α := by
    change evalDetBPAt α atLeast2of4BP.nodes 7 = atLeast2of4Spec α
    rw [evalDetBPAt.eq_def, hg7]; simp [atLeast2of4Spec, Lit.eval, h5, h6]
    rcases Bool.eq_false_or_eq_true (α 0) with h0' | h0' <;> rcases Bool.eq_false_or_eq_true (α 1) with h1' | h1' <;>
      rcases Bool.eq_false_or_eq_true (α 2) with h2' | h2' <;> rcases Bool.eq_false_or_eq_true (α 3) with h3' | h3' <;>
      simp [h0', h1', h2', h3']
  exact ⟨hbp, hbp.trans (atLeast2of4_edt_eval_eq α).symm⟩

/-! ## Section 4: Leaf Substitution, Lemma 5.10 (a)–(f), & Lemma 5.11 -/

/-- Leaf `0`-substitution `A[0/B]` (Buss–Das–Knop Definition 5.6) with extension-variable shift
`shift`, realizing `A ∨ B`: replaces `false` with `B`, each leaf literal `p` with `B p p`, and
each extension variable `e_i` with `e_{i + shift}`. -/
def substLeaf0 {n : Nat} (B : EDTForm n) (shift : Nat) : EDTForm n → EDTForm n
  | .const false => B
  | .const true => .const true
  | .atom p => .ite B p (.atom p)
  | .ext i => .ext (i + shift)
  | .ite lo p hi => .ite (substLeaf0 B shift lo) p (substLeaf0 B shift hi)

/-- Leaf `1`-substitution `A[1/B]` (Buss–Das–Knop Definition 5.6) with extension-variable shift
`shift`, realizing `A ∧ B`: replaces `true` with `B`, each leaf literal `p` with `p p B`, and
each extension variable `e_i` with `e_{i + shift}`. -/
def substLeaf1 {n : Nat} (B : EDTForm n) (shift : Nat) : EDTForm n → EDTForm n
  | .const false => .const false
  | .const true => B
  | .atom p => .ite (.atom p) p B
  | .ext i => .ext (i + shift)
  | .ite lo p hi => .ite (substLeaf1 B shift lo) p (substLeaf1 B shift hi)

/-- Size bound for `substLeaf0`: `(substLeaf0 B shift A).size ≤ A.size * (B.size + 2)`. -/
theorem substLeaf0_size_le {n : Nat} (B : EDTForm n) (shift : Nat) :
    ∀ A : EDTForm n, (substLeaf0 B shift A).size ≤ A.size * (B.size + 2)
  | .const false | .const true | .atom _ | .ext _ => by simp [substLeaf0, EDTForm.size]
  | .ite lo _ hi => by
      have h1 := substLeaf0_size_le B shift lo; have h2 := substLeaf0_size_le B shift hi
      simp only [substLeaf0, EDTForm.size, Nat.add_mul, Nat.one_mul]; omega

/-- Size bound for `substLeaf1`: `(substLeaf1 B shift A).size ≤ A.size * (B.size + 2)`. -/
theorem substLeaf1_size_le {n : Nat} (B : EDTForm n) (shift : Nat) :
    ∀ A : EDTForm n, (substLeaf1 B shift A).size ≤ A.size * (B.size + 2)
  | .const false | .const true | .ext _ => by simp [substLeaf1, EDTForm.size]
  | .atom _ => by simp [substLeaf1, EDTForm.size]; omega
  | .ite lo _ hi => by
      have h1 := substLeaf1_size_le B shift lo; have h2 := substLeaf1_size_le B shift hi
      simp only [substLeaf1, EDTForm.size, Nat.add_mul, Nat.one_mul]; omega

/-- Extension-variable bound preservation for `substLeaf0`. -/
theorem substLeaf0_extVarsLt {n : Nat} {B : EDTForm n} {shift bound : Nat}
    (hB : B.extVarsLt (bound + shift) = true) :
    ∀ A : EDTForm n, A.extVarsLt bound = true →
      (substLeaf0 B shift A).extVarsLt (bound + shift) = true
  | .const false, _ => hB
  | .const true, _ => rfl
  | .atom _, _ => by simp [substLeaf0, EDTForm.extVarsLt, hB]
  | .ext i, h => by
      simp only [EDTForm.extVarsLt, decide_eq_true_eq] at h
      simp only [substLeaf0, EDTForm.extVarsLt, decide_eq_true_eq]; omega
  | .ite lo _ hi, h => by
      simp only [EDTForm.extVarsLt, Bool.and_eq_true] at h
      simp only [substLeaf0, EDTForm.extVarsLt, Bool.and_eq_true]
      exact ⟨substLeaf0_extVarsLt hB lo h.1, substLeaf0_extVarsLt hB hi h.2⟩

/-- Extension-variable bound preservation for `substLeaf1`. -/
theorem substLeaf1_extVarsLt {n : Nat} {B : EDTForm n} {shift bound : Nat}
    (hB : B.extVarsLt (bound + shift) = true) :
    ∀ A : EDTForm n, A.extVarsLt bound = true →
      (substLeaf1 B shift A).extVarsLt (bound + shift) = true
  | .const false, _ => rfl
  | .const true, _ => hB
  | .atom _, _ => by simp [substLeaf1, EDTForm.extVarsLt, hB]
  | .ext i, h => by
      simp only [EDTForm.extVarsLt, decide_eq_true_eq] at h
      simp only [substLeaf1, EDTForm.extVarsLt, decide_eq_true_eq]; omega
  | .ite lo _ hi, h => by
      simp only [EDTForm.extVarsLt, Bool.and_eq_true] at h
      simp only [substLeaf1, EDTForm.extVarsLt, Bool.and_eq_true]
      exact ⟨substLeaf1_extVarsLt hB lo h.1, substLeaf1_extVarsLt hB hi h.2⟩

private theorem acyclicEDTDefs_append_map {n : Nat} (env : EDTExtEnv n) (f : EDTForm n → EDTForm n)
    (hf : ∀ (b : Nat) (D : EDTForm n), D.extVarsLt b = true →
      (f D).extVarsLt (b + env.defs.length) = true) :
    acyclicEDTDefs (env.defs ++ env.defs.map f) = true := by
  rw [acyclicEDTDefs_iff]; intro i X hX
  by_cases hi : i < env.defs.length
  · rw [List.getElem?_append_left hi] at hX
    exact (acyclicEDTDefs_iff env.defs).mp env.acyclic i X hX
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi), List.getElem?_map] at hX
    cases hdef : env.defs[i - env.defs.length]? with
    | none => rw [hdef] at hX; cases hX
    | some D =>
        rw [hdef] at hX; cases hX
        have hD := (acyclicEDTDefs_iff env.defs).mp env.acyclic (i - env.defs.length) D hdef
        simpa only [show (i - env.defs.length) + env.defs.length = i by omega] using
          hf (i - env.defs.length) D hD

/-- Extended environment `env[0/B]` (Buss–Das–Knop Definition 5.7): keeps original definitions at
indices `0 .. m-1` and appends `e_{m+i} ↔ (env.defs[i])[0/B]` for `0 ≤ i < m`. -/
def envSubst0 {n : Nat} (env : EDTExtEnv n) (B : EDTForm n)
    (hB : B.extVarsLt env.defs.length = true) : EDTExtEnv n where
  defs := env.defs ++ env.defs.map (substLeaf0 B env.defs.length)
  acyclic := acyclicEDTDefs_append_map env _ fun b D hD =>
    substLeaf0_extVarsLt (B.extVarsLt_mono (by omega) hB) D hD

/-- Extended environment `env[1/B]` (Buss–Das–Knop Definition 5.7). -/
def envSubst1 {n : Nat} (env : EDTExtEnv n) (B : EDTForm n)
    (hB : B.extVarsLt env.defs.length = true) : EDTExtEnv n where
  defs := env.defs ++ env.defs.map (substLeaf1 B env.defs.length)
  acyclic := acyclicEDTDefs_append_map env _ fun b D hD =>
    substLeaf1_extVarsLt (B.extVarsLt_mono (by omega) hB) D hD

/-- Environment doubling `env ∪ env[+m]` for Lemma 5.11 renaming equivalence. -/
def envCopy {n : Nat} (env : EDTExtEnv n) : EDTExtEnv n where
  defs := env.defs ++ env.defs.map (EDTForm.rename (· + env.defs.length))
  acyclic := acyclicEDTDefs_append_map env _ (by
    intro b D
    induction D with
    | const _ | atom _ => intro _; rfl
    | ext j =>
        intro h; simp only [EDTForm.extVarsLt, decide_eq_true_eq] at h
        simp only [EDTForm.rename, EDTForm.extVarsLt, decide_eq_true_eq]; omega
    | ite lo _ hi ihl ihr =>
        intro h; simp only [EDTForm.extVarsLt, Bool.and_eq_true] at h
        simp only [EDTForm.rename, EDTForm.extVarsLt, Bool.and_eq_true]; exact ⟨ihl h.1, ihr h.2⟩)

private theorem map_size_le_mul {n : Nat} (f : EDTForm n → EDTForm n) (k : Nat)
    (hf : ∀ D, (f D).size ≤ D.size * k) (hk : 1 ≤ k) :
    ∀ ds : List (EDTForm n),
      ((ds.map f).map (fun A => A.size + 1)).sum ≤ (ds.map (fun A => A.size + 1)).sum * k
  | [] => by simp
  | D :: rest => by
      have h1 := hf D; have h2 := map_size_le_mul f k hf hk rest
      simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]; omega

/-- Size bound for `envSubst0`: `(envSubst0 env B hB).size ≤ env.size * (B.size + 3)`. -/
theorem envSubst0_size_le {n : Nat} (env : EDTExtEnv n) (B : EDTForm n)
    (hB : B.extVarsLt env.defs.length = true) :
    (envSubst0 env B hB).size ≤ env.size * (B.size + 3) := by
  dsimp only [envSubst0, EDTExtEnv.size]; rw [List.map_append, List.sum_append]
  have := map_size_le_mul (substLeaf0 B env.defs.length) (B.size + 2)
    (substLeaf0_size_le B env.defs.length) (by omega) env.defs
  simp only [Nat.mul_add] at this ⊢; omega

/-- Size bound for `envSubst1`: `(envSubst1 env B hB).size ≤ env.size * (B.size + 3)`. -/
theorem envSubst1_size_le {n : Nat} (env : EDTExtEnv n) (B : EDTForm n)
    (hB : B.extVarsLt env.defs.length = true) :
    (envSubst1 env B hB).size ≤ env.size * (B.size + 3) := by
  dsimp only [envSubst1, EDTExtEnv.size]; rw [List.map_append, List.sum_append]
  have := map_size_le_mul (substLeaf1 B env.defs.length) (B.size + 2)
    (substLeaf1_size_le B env.defs.length) (by omega) env.defs
  simp only [Nat.mul_add] at this ⊢; omega

/-- Exact size of `envCopy`: `(envCopy env).size = 2 * env.size`. -/
theorem envCopy_size {n : Nat} (env : EDTExtEnv n) : (envCopy env).size = 2 * env.size := by
  have hmap : ((env.defs.map (EDTForm.rename (· + env.defs.length))).map
      (fun A => A.size + 1)).sum = (env.defs.map (fun A => A.size + 1)).sum := by
    rw [List.map_map]; congr 1
    exact List.map_congr_left fun A _ => by simp [EDTForm.size_rename]
  dsimp only [envCopy, EDTExtEnv.size]; rw [List.map_append, List.sum_append, hmap]; omega

private theorem eval_substLeaf_gen {n : Nat} (env env' : EDTExtEnv n) (f : EDTForm n → EDTForm n)
    (op : Bool → Bool) (α : Assignment n)
    (hdef_copy : ∀ j (hj : j < env.defs.length), env'.defs[j + env.defs.length]? =
      some (f (env.defs[j]'hj)))
    (hconst : ∀ c, (f (.const c)).eval env' α = op c)
    (hatom : ∀ p, (f (.atom p)).eval env' α = op (p.eval α))
    (hext_f : ∀ j, f (.ext j) = .ext (j + env.defs.length))
    (hite_f : ∀ lo p hi, f (.ite lo p hi) = .ite (f lo) p (f hi)) :
    ∀ (A : EDTForm n), A.extVarsLt env.defs.length = true →
      (f A).eval env' α = op (A.eval env α) := by
  set m := env.defs.length
  have hstep : ∀ (X : EDTForm n) (b : Nat), X.extVarsLt b = true → b ≤ m →
      (∀ j < b, evalEDTExtVal α env'.defs (j + m) = op (evalEDTExtVal α env.defs j)) →
      (f X).eval env' α = op (X.eval env α) := by
    intro X b hX hbm hj
    induction X with
    | const c => exact hconst c
    | atom p => exact hatom p
    | ext j =>
        rw [hext_f]; exact hj j (of_decide_eq_true hX)
    | ite lo p hi ihl ihr =>
        simp only [EDTForm.extVarsLt, Bool.and_eq_true] at hX
        rw [hite_f]; dsimp only [EDTForm.eval, EDTForm.evalWith]
        cases hp : p.eval α
        · simpa [EDTForm.eval] using ihl hX.1
        · simpa [EDTForm.eval] using ihr hX.2
  have hext : ∀ j < m, evalEDTExtVal α env'.defs (j + m) = op (evalEDTExtVal α env.defs j) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
        intro hjm
        have hdef0 : env.defs[j]? = some (env.defs[j]'hjm) := List.getElem?_eq_getElem hjm
        have hD := (acyclicEDTDefs_iff env.defs).mp env.acyclic j _ hdef0
        have h1 := EDTForm.eval_ext_eq env' α (hdef_copy j hjm)
        have h2 := EDTForm.eval_ext_eq env α hdef0
        dsimp only [EDTForm.eval, EDTForm.evalWith] at h1 h2
        rw [h1, h2]
        exact hstep (env.defs[j]'hjm) j hD (Nat.le_of_lt hjm)
          (fun k hk => ih k hk (Nat.lt_trans hk hjm))
  intro A hA; exact hstep A m hA (Nat.le_refl m) hext

/-- Exact disjunction semantics of `substLeaf0` relative to `envSubst0` (Buss–Das–Knop §5.2). -/
theorem eval_substLeaf0 {n : Nat} (env : EDTExtEnv n) (B : EDTForm n)
    (hB : B.extVarsLt env.defs.length = true) (α : Assignment n) :
    ∀ (A : EDTForm n), A.extVarsLt env.defs.length = true →
      (substLeaf0 B env.defs.length A).eval (envSubst0 env B hB) α =
        (A.eval env α || B.eval env α) := by
  have hBev : B.eval (envSubst0 env B hB) α = B.eval env α :=
    B.evalWith_congr_lt α _ _ env.defs.length (fun j hj => evalEDTExtVal_append α env.defs _ j hj) hB
  exact eval_substLeaf_gen env (envSubst0 env B hB) (substLeaf0 B env.defs.length)
    (· || B.eval env α) α
    (fun j hj => by
      dsimp only [envSubst0]
      rw [List.getElem?_append_right (by omega), show j + env.defs.length - env.defs.length = j
        by omega, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl)
    (fun c => by cases c
                 · simpa [substLeaf0, EDTForm.eval, EDTForm.evalWith] using hBev
                 · simp [substLeaf0, EDTForm.eval, EDTForm.evalWith])
    (fun p => by dsimp only [substLeaf0, EDTForm.eval, EDTForm.evalWith]
                 cases hp : p.eval α
                 · simpa [EDTForm.eval] using hBev
                 · rfl)
    (fun _ => rfl) (fun _ _ _ => rfl)

/-- Exact conjunction semantics of `substLeaf1` relative to `envSubst1` (Buss–Das–Knop §5.2). -/
theorem eval_substLeaf1 {n : Nat} (env : EDTExtEnv n) (B : EDTForm n)
    (hB : B.extVarsLt env.defs.length = true) (α : Assignment n) :
    ∀ (A : EDTForm n), A.extVarsLt env.defs.length = true →
      (substLeaf1 B env.defs.length A).eval (envSubst1 env B hB) α =
        (A.eval env α && B.eval env α) := by
  have hBev : B.eval (envSubst1 env B hB) α = B.eval env α :=
    B.evalWith_congr_lt α _ _ env.defs.length (fun j hj => evalEDTExtVal_append α env.defs _ j hj) hB
  exact eval_substLeaf_gen env (envSubst1 env B hB) (substLeaf1 B env.defs.length)
    (· && B.eval env α) α
    (fun j hj => by
      dsimp only [envSubst1]
      rw [List.getElem?_append_right (by omega), show j + env.defs.length - env.defs.length = j
        by omega, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl)
    (fun c => by cases c
                 · simp [substLeaf1, EDTForm.eval, EDTForm.evalWith]
                 · simpa [substLeaf1, EDTForm.eval, EDTForm.evalWith] using hBev)
    (fun p => by dsimp only [substLeaf1, EDTForm.eval, EDTForm.evalWith]
                 cases hp : p.eval α
                 · rfl
                 · simpa [EDTForm.eval] using hBev)
    (fun _ => rfl) (fun _ _ _ => rfl)

/-! ### Reusable Cut-Free `ELDTBuf` Combinators -/

/-- Helper: push a single cut-free `ELDTStep` preserving all existing derived lines. -/
theorem eldtBuf_push_cf {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env) (s : ELDTStep n)
    (hs : s.isValid env (b.steps.map ELDTStep.sequent) = true)
    (hcf : b.cutFree = true) (hscf : s.isCutFree = true) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧
      b'.cutFree = true ∧
      b'.seqAt idx = some s.sequent ∧
      b'.size = b.size + s.sequent.size EDTForm.size :=
  ⟨b.push s hs, b.steps.length, fun _ _ h => b.push_old s hs h,
    b.push_cutFree s hs hcf hscf, b.push_new s hs, b.push_size s hs⟩

/-- Helper: push a cut-free `axId` step returning `some S` directly. -/
theorem eldtBuf_push_axId {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env) (p : Lit n)
    (S : BDKSeq (EDTForm n)) (h1 : .atom p ∈ S.ant) (h2 : .atom p ∈ S.suc)
    (hcf : b.cutFree = true) :
    ∃ (b' : ELDTBuf n env) (idx : Nat), (∀ k S', b.seqAt k = some S' → b'.seqAt k = some S') ∧
      b'.cutFree = true ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size EDTForm.size :=
  eldtBuf_push_cf b (.axId p S) (by simp [ELDTStep.isValid, h1, h2]) hcf rfl

/-- Helper: push an `axFalse` step returning `some S` directly. -/
theorem eldtBuf_push_axFalse {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env)
    (S : BDKSeq (EDTForm n)) (h : .const false ∈ S.ant) (hcf : b.cutFree = true) :
    ∃ (b' : ELDTBuf n env) (idx : Nat), (∀ k S', b.seqAt k = some S' → b'.seqAt k = some S') ∧
      b'.cutFree = true ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size EDTForm.size :=
  eldtBuf_push_cf b (.axFalse S) (by simp [ELDTStep.isValid, h]) hcf rfl

/-- Helper: push an `axTrue` step returning `some S` directly. -/
theorem eldtBuf_push_axTrue {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env)
    (S : BDKSeq (EDTForm n)) (h : .const true ∈ S.suc) (hcf : b.cutFree = true) :
    ∃ (b' : ELDTBuf n env) (idx : Nat), (∀ k S', b.seqAt k = some S' → b'.seqAt k = some S') ∧
      b'.cutFree = true ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size EDTForm.size :=
  eldtBuf_push_cf b (.axTrue S) (by simp [ELDTStep.isValid, h]) hcf rfl

/-- Helper: push a structural weakening/contraction step in `ELDTBuf`. -/
theorem eldtBuf_push_struct {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env)
    (i : Nat) (S₀ S : BDKSeq (EDTForm n)) (hi : b.seqAt i = some S₀) (hcf : b.cutFree = true)
    (hant : ∀ X ∈ S₀.ant, X ∈ S.ant) (hsuc : ∀ Y ∈ S₀.suc, Y ∈ S.suc) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ k S', b.seqAt k = some S' → b'.seqAt k = some S') ∧
      b'.cutFree = true ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size EDTForm.size := by
  have hv : (ELDTStep.struct i S).isValid env (b.steps.map ELDTStep.sequent) = true := by
    dsimp only [ELDTBuf.seqAt] at hi
    simp only [ELDTStep.isValid, hi, Bool.and_eq_true, listSubBool_eq_true_iff]; exact ⟨hant, hsuc⟩
  exact eldtBuf_push_cf b (.struct i S) hv hcf rfl

/-- Helper: push a `decL` step in `ELDTBuf`. -/
theorem eldtBuf_push_decL {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env)
    (i₁ i₂ : Nat) (A B : EDTForm n) (p : Lit n) (S₁ S₂ S : BDKSeq (EDTForm n))
    (h1 : b.seqAt i₁ = some S₁) (h2 : b.seqAt i₂ = some S₂) (hcf : b.cutFree = true)
    (hmem : EDTForm.ite A p B ∈ S.ant)
    (ha1 : ∀ X ∈ S₁.ant, X = A ∨ X ∈ S.ant) (hs1 : ∀ Y ∈ S₁.suc, Y = .atom p ∨ Y ∈ S.suc)
    (ha2 : ∀ X ∈ S₂.ant, X = .atom p ∨ X = B ∨ X ∈ S.ant) (hs2 : ∀ Y ∈ S₂.suc, Y ∈ S.suc) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ k S', b.seqAt k = some S' → b'.seqAt k = some S') ∧
      b'.cutFree = true ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size EDTForm.size := by
  have hv : (ELDTStep.decL i₁ i₂ A B p S).isValid env (b.steps.map ELDTStep.sequent) = true := by
    dsimp only [ELDTBuf.seqAt] at h1 h2
    simp only [ELDTStep.isValid, h1, h2, Bool.and_eq_true, decide_eq_true_eq,
      listSubBool_eq_true_iff]
    refine ⟨⟨⟨⟨hmem, fun X hX => ?_⟩, fun Y hY => ?_⟩, fun X hX => ?_⟩, hs2⟩
    · rcases ha1 X hX with rfl | h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ h
    · rcases hs1 Y hY with rfl | h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ h
    · rcases ha2 X hX with rfl | rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  exact eldtBuf_push_cf b (.decL i₁ i₂ A B p S) hv hcf rfl

/-- Helper: push a `decR` step in `ELDTBuf`. -/
theorem eldtBuf_push_decR {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env)
    (i₁ i₂ : Nat) (A B : EDTForm n) (p : Lit n) (S₁ S₂ S : BDKSeq (EDTForm n))
    (h1 : b.seqAt i₁ = some S₁) (h2 : b.seqAt i₂ = some S₂) (hcf : b.cutFree = true)
    (hmem : EDTForm.ite A p B ∈ S.suc)
    (ha1 : ∀ X ∈ S₁.ant, X ∈ S.ant) (hs1 : ∀ Y ∈ S₁.suc, Y = .atom p ∨ Y = A ∨ Y ∈ S.suc)
    (ha2 : ∀ X ∈ S₂.ant, X = .atom p ∨ X ∈ S.ant) (hs2 : ∀ Y ∈ S₂.suc, Y = B ∨ Y ∈ S.suc) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ k S', b.seqAt k = some S' → b'.seqAt k = some S') ∧
      b'.cutFree = true ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size EDTForm.size := by
  have hv : (ELDTStep.decR i₁ i₂ A B p S).isValid env (b.steps.map ELDTStep.sequent) = true := by
    dsimp only [ELDTBuf.seqAt] at h1 h2
    simp only [ELDTStep.isValid, h1, h2, Bool.and_eq_true, decide_eq_true_eq,
      listSubBool_eq_true_iff]
    refine ⟨⟨⟨⟨hmem, ha1⟩, fun Y hY => ?_⟩, fun X hX => ?_⟩, fun Y hY => ?_⟩
    · rcases hs1 Y hY with rfl | rfl | h
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · rcases ha2 X hX with rfl | h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ h
    · rcases hs2 Y hY with rfl | h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ h
  exact eldtBuf_push_cf b (.decR i₁ i₂ A B p S) hv hcf rfl

/-- Helper: push an `extL` step in `ELDTBuf`. -/
theorem eldtBuf_push_extL {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env)
    (i k : Nat) (D : EDTForm n) (S₁ S : BDKSeq (EDTForm n))
    (h1 : b.seqAt i = some S₁) (hdef : env.defs[k]? = some D) (hcf : b.cutFree = true)
    (hmem : EDTForm.ext k ∈ S.ant)
    (ha : ∀ X ∈ S₁.ant, X = D ∨ X ∈ S.ant) (hs : ∀ Y ∈ S₁.suc, Y ∈ S.suc) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ m S', b.seqAt m = some S' → b'.seqAt m = some S') ∧
      b'.cutFree = true ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size EDTForm.size := by
  have hv : (ELDTStep.extL i k S).isValid env (b.steps.map ELDTStep.sequent) = true := by
    dsimp only [ELDTBuf.seqAt] at h1
    simp only [ELDTStep.isValid, h1, hdef, Bool.and_eq_true, decide_eq_true_eq,
      listSubBool_eq_true_iff]
    refine ⟨⟨hmem, fun X hX => ?_⟩, hs⟩
    rcases ha X hX with rfl | h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ h
  exact eldtBuf_push_cf b (.extL i k S) hv hcf rfl

/-- Helper: push an `extR` step in `ELDTBuf`. -/
theorem eldtBuf_push_extR {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env)
    (i k : Nat) (D : EDTForm n) (S₁ S : BDKSeq (EDTForm n))
    (h1 : b.seqAt i = some S₁) (hdef : env.defs[k]? = some D) (hcf : b.cutFree = true)
    (hmem : EDTForm.ext k ∈ S.suc)
    (ha : ∀ X ∈ S₁.ant, X ∈ S.ant) (hs : ∀ Y ∈ S₁.suc, Y = D ∨ Y ∈ S.suc) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ m S', b.seqAt m = some S' → b'.seqAt m = some S') ∧
      b'.cutFree = true ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size EDTForm.size := by
  have hv : (ELDTStep.extR i k S).isValid env (b.steps.map ELDTStep.sequent) = true := by
    dsimp only [ELDTBuf.seqAt] at h1
    simp only [ELDTStep.isValid, h1, hdef, Bool.and_eq_true, decide_eq_true_eq,
      listSubBool_eq_true_iff]
    refine ⟨⟨hmem, ha⟩, fun Y hY => ?_⟩
    rcases hs Y hY with rfl | h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ h
  exact eldtBuf_push_cf b (.extR i k S) hv hcf rfl

/-- Reusable 5-step cut-free `ite`-congruence gadget in `ELDTBuf`: given derived lines for
`A₁, Γ ⟹ A₂, p, Δ` and `B₁, p, Γ ⟹ B₂, Δ`, appends 5 cut-free steps deriving
`ite A₁ p B₁, Γ ⟹ ite A₂ p B₂, Δ`. -/
theorem eldtBuf_ite_cong {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env)
    (A₁ B₁ A₂ B₂ : EDTForm n) (p : Lit n) (Γ Δ : List (EDTForm n)) (iL iR : Nat)
    (hL : b.seqAt iL = some ⟨A₁ :: Γ, A₂ :: .atom p :: Δ⟩)
    (hR : b.seqAt iR = some ⟨B₁ :: .atom p :: Γ, B₂ :: Δ⟩) (hcf : b.cutFree = true) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧ b'.cutFree = true ∧
      b'.seqAt idx = some ⟨.ite A₁ p B₁ :: Γ, .ite A₂ p B₂ :: Δ⟩ ∧
      b'.size ≤ b.size + 5 * (2 * (EDTForm.ite A₁ p B₁).size + 2 * (EDTForm.ite A₂ p B₂).size +
        (Γ.map EDTForm.size).sum + (Δ.map EDTForm.size).sum + 3) := by
  obtain ⟨b1, j1, h1o, h1c, h1s, h1z⟩ := eldtBuf_push_axId b p
    ⟨.atom p :: B₁ :: Γ, A₂ :: .atom p :: Δ⟩ (by simp) (by simp) hcf
  obtain ⟨b2, j2, h2o, h2c, h2s, h2z⟩ := eldtBuf_push_decL b1 iL j1 A₁ B₁ p _ _
    ⟨.ite A₁ p B₁ :: Γ, A₂ :: .atom p :: Δ⟩ (h1o _ _ hL) h1s h1c List.mem_cons_self
    (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto)
    (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
    (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto) (fun _ h => h)
  obtain ⟨b3, j3, h3o, h3c, h3s, h3z⟩ := eldtBuf_push_axId b2 p
    ⟨A₁ :: .atom p :: Γ, .atom p :: B₂ :: Δ⟩ (by simp) (by simp) h2c
  obtain ⟨b4, j4, h4o, h4c, h4s, h4z⟩ := eldtBuf_push_decL b3 j3 iR A₁ B₁ p _ _
    ⟨.atom p :: .ite A₁ p B₁ :: Γ, B₂ :: Δ⟩ h3s (h3o _ _ (h2o _ _ (h1o _ _ hR))) h3c
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto)
    (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
    (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto) (fun _ h => h)
  obtain ⟨b5, j5, h5o, h5c, h5s, h5z⟩ := eldtBuf_push_decR b4 j2 j4 A₂ B₂ p _ _
    ⟨.ite A₁ p B₁ :: Γ, .ite A₂ p B₂ :: Δ⟩ (h4o _ _ (h3o _ _ h2s)) h4s h4c List.mem_cons_self
    (fun _ h => h) (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
    (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto)
    (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
  refine ⟨b5, j5, fun k S hk => h5o _ _ (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hk)))), h5c, h5s, ?_⟩
  have := A₁.size_pos; have := B₁.size_pos; have := A₂.size_pos; have := B₂.size_pos
  simp only [BDKSeq.size, List.map_cons, List.sum_cons, EDTForm.size] at h1z h2z h3z h4z h5z ⊢
  omega

/-- Reusable `extL` + `extR` wrapper in `ELDTBuf`: given `A₁, Γ ⟹ A₂, Δ`, derives
`e_{i₁}, Γ ⟹ e_{i₂}, Δ` in 2 cut-free steps. -/
theorem eldtBuf_ext_lr {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env)
    (i₁ i₂ : Nat) (A₁ A₂ : EDTForm n) (Γ Δ : List (EDTForm n)) (k : Nat)
    (hdef₁ : env.defs[i₁]? = some A₁) (hdef₂ : env.defs[i₂]? = some A₂)
    (hk : b.seqAt k = some ⟨A₁ :: Γ, A₂ :: Δ⟩) (hcf : b.cutFree = true) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ j S, b.seqAt j = some S → b'.seqAt j = some S) ∧ b'.cutFree = true ∧
      b'.seqAt idx = some ⟨.ext i₁ :: Γ, .ext i₂ :: Δ⟩ ∧
      b'.size ≤ b.size + 2 * (A₂.size + (Γ.map EDTForm.size).sum +
        (Δ.map EDTForm.size).sum + 3) := by
  obtain ⟨b1, j1, h1o, h1c, h1s, h1z⟩ := eldtBuf_push_extL b k i₁ A₁ _ ⟨.ext i₁ :: Γ, A₂ :: Δ⟩
    hk hdef₁ hcf List.mem_cons_self (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto)
    (fun _ h => h)
  obtain ⟨b2, j2, h2o, h2c, h2s, h2z⟩ := eldtBuf_push_extR b1 j1 i₂ A₂ _
    ⟨.ext i₁ :: Γ, .ext i₂ :: Δ⟩ h1s hdef₂ h1c List.mem_cons_self (fun _ h => h)
    (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
  refine ⟨b2, j2, fun j S hj => h2o _ _ (h1o _ _ hj), h2c, h2s, ?_⟩
  have := A₂.size_pos
  simp only [BDKSeq.size, List.map_cons, List.sum_cons, EDTForm.size] at h1z h2z ⊢; omega

/-- Generic `ite`-structural induction in `ELDTBuf` deriving `F_L C, Γ ⟹ F_R C, Δ` whenever `F_L`
and `F_R` distribute over `ite`. -/
private theorem eldtBuf_ite_ind_both {n : Nat} {env : EDTExtEnv n}
    (F_L F_R : EDTForm n → EDTForm n) (bound K : Nat)
    (Pbuf : ELDTBuf n env → Prop) (inv : List (EDTForm n) → List (EDTForm n) → Prop)
    (hPbuf : ∀ b b', Pbuf b → (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) → Pbuf b')
    (hinvL : ∀ x Γ Δ, inv Γ Δ → inv (x :: Γ) Δ)
    (hinvR : ∀ x Γ Δ, inv Γ Δ → inv Γ (x :: Δ))
    (hL_ite : ∀ lo p hi, F_L (.ite lo p hi) = .ite (F_L lo) p (F_L hi))
    (hR_ite : ∀ lo p hi, F_R (.ite lo p hi) = .ite (F_R lo) p (F_R hi))
    (hsz : ∀ C, (F_L C).size + (F_R C).size ≤ C.size * K) (hK : 2 ≤ K)
    (hbase : ∀ (C : EDTForm n) (Γ Δ : List (EDTForm n)) (b : ELDTBuf n env),
      (∀ lo p hi, C ≠ .ite lo p hi) → C.extVarsLt bound = true → b.cutFree = true →
      Pbuf b → inv Γ Δ →
      ∃ (b' : ELDTBuf n env) (idx : Nat),
        (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧ b'.cutFree = true ∧
        b'.seqAt idx = some ⟨F_L C :: Γ, F_R C :: Δ⟩ ∧
        b'.size ≤ b.size + 5 * (2 * C.size * K +
          (Γ.map EDTForm.size).sum + (Δ.map EDTForm.size).sum + 3)) :
    ∀ (C : EDTForm n) (Γ Δ : List (EDTForm n)) (b : ELDTBuf n env),
      C.extVarsLt bound = true → b.cutFree = true → Pbuf b → inv Γ Δ →
      ∃ (b' : ELDTBuf n env) (idx : Nat),
        (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧ b'.cutFree = true ∧
        b'.seqAt idx = some ⟨F_L C :: Γ, F_R C :: Δ⟩ ∧
        b'.size ≤ b.size + 5 * C.size * (2 * C.size * K +
          (Γ.map EDTForm.size).sum + (Δ.map EDTForm.size).sum + 3) := by
  intro C; induction C with
  | const c =>
      intro Γ Δ b hlt hcf hP hinv
      simpa [EDTForm.size] using hbase (.const c) Γ Δ b (by intro _ _ _ h; cases h) hlt hcf hP hinv
  | atom p =>
      intro Γ Δ b hlt hcf hP hinv
      simpa [EDTForm.size] using hbase (.atom p) Γ Δ b (by intro _ _ _ h; cases h) hlt hcf hP hinv
  | ext j =>
      intro Γ Δ b hlt hcf hP hinv
      simpa [EDTForm.size] using hbase (.ext j) Γ Δ b (by intro _ _ _ h; cases h) hlt hcf hP hinv
  | ite lo p hi ihl ihr =>
      intro Γ Δ b hlt hcf hP hinv
      simp only [EDTForm.extVarsLt, Bool.and_eq_true] at hlt
      obtain ⟨b1, iL, h1o, h1c, h1s, h1z⟩ := ihl Γ (.atom p :: Δ) b hlt.1 hcf hP (hinvR _ _ _ hinv)
      obtain ⟨b2, iR, h2o, h2c, h2s, h2z⟩ :=
        ihr (.atom p :: Γ) Δ b1 hlt.2 h1c (hPbuf b b1 hP h1o) (hinvL _ _ _ hinv)
      obtain ⟨b3, idx, h3o, h3c, h3s, h3z⟩ :=
        eldtBuf_ite_cong b2 (F_L lo) (F_L hi) (F_R lo) (F_R hi) p Γ Δ iL iR (h2o _ _ h1s) h2s h2c
      rw [hL_ite, hR_ite]
      refine ⟨b3, idx, fun k S hk => h3o _ _ (h2o _ _ (h1o _ _ hk)), h3c, h3s, ?_⟩
      set g := (Γ.map EDTForm.size).sum; set d := (Δ.map EDTForm.size).sum
      set M := 2 * (lo.size + hi.size + 1) * K + g + d + 3
      have hlo : 2 * lo.size * K + g + ((EDTForm.atom p :: Δ).map EDTForm.size).sum + 3 ≤ M := by
        have := hi.size_pos; simp only [List.map_cons, List.sum_cons, EDTForm.size, M, d]; nlinarith
      have hhi : 2 * hi.size * K + ((EDTForm.atom p :: Γ).map EDTForm.size).sum + d + 3 ≤ M := by
        have := lo.size_pos; simp only [List.map_cons, List.sum_cons, EDTForm.size, M, g]; nlinarith
      have h1' := Nat.le_trans h1z (Nat.add_le_add_left (Nat.mul_le_mul_left _ hlo) _)
      have h2' := Nat.le_trans h2z (Nat.add_le_add_left (Nat.mul_le_mul_left _ hhi) _)
      have h3' : 5 * (2 * (EDTForm.ite (F_L lo) p (F_L hi)).size +
          2 * (EDTForm.ite (F_R lo) p (F_R hi)).size + g + d + 3) ≤ 5 * M := by
        have hs := hsz (.ite lo p hi); rw [hL_ite, hR_ite] at hs
        have h2s : 2 * ((EDTForm.ite (F_L lo) p (F_L hi)).size +
            (EDTForm.ite (F_R lo) p (F_R hi)).size) ≤ 2 * ((EDTForm.ite lo p hi).size * K) :=
          Nat.mul_le_mul_left 2 hs
        simp only [EDTForm.size, M] at h2s ⊢; nlinarith
      have h5M : 5 * (EDTForm.ite lo p hi).size * M = 5 * lo.size * M + 5 * hi.size * M + 5 * M := by
        simp only [EDTForm.size]; ring
      change b3.size ≤ b.size + 5 * (EDTForm.ite lo p hi).size * M
      rw [h5M]; omega

/-- Generic sequential extension-table builder over `defs₀` in `ELDTBuf`. -/
private theorem eldtBuf_build_ext_table {n : Nat} {env' : EDTExtEnv n}
    (defs₀ : List (EDTForm n)) (hacyc₀ : acyclicEDTDefs defs₀ = true)
    (P : Nat → BDKSeq (EDTForm n)) (C K : Nat) (b₀ : ELDTBuf n env') (hcf₀ : b₀.cutFree = true)
    (hstep : ∀ (k : Nat) (D : EDTForm n) (b : ELDTBuf n env') (tab : Nat → Nat),
      defs₀[k]? = some D → D.extVarsLt k = true →
      (∀ m S, b₀.seqAt m = some S → b.seqAt m = some S) → b.cutFree = true →
      (∀ j < k, b.seqAt (tab j) = some (P j)) →
      ∃ (b' : ELDTBuf n env') (idx : Nat),
        (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧ b'.cutFree = true ∧
        b'.seqAt idx = some (P k) ∧ b'.size ≤ b.size + C * (D.size + 1) ^ 2 * K) :
    ∃ (b : ELDTBuf n env') (tab : Nat → Nat),
      (∀ m S, b₀.seqAt m = some S → b.seqAt m = some S) ∧ b.cutFree = true ∧
      (∀ j < defs₀.length, b.seqAt (tab j) = some (P j)) ∧
      b.size ≤ b₀.size + C * (defs₀.map (fun D => D.size + 1)).sum ^ 2 * K := by
  have hbuild : ∀ k ≤ defs₀.length, ∃ (b : ELDTBuf n env') (tab : Nat → Nat),
      (∀ m S, b₀.seqAt m = some S → b.seqAt m = some S) ∧ b.cutFree = true ∧
      (∀ j < k, b.seqAt (tab j) = some (P j)) ∧
      b.size ≤ b₀.size + C * ((defs₀.take k).map (fun D => D.size + 1)).sum ^ 2 * K := by
    intro k; induction k with
    | zero => intro _; exact ⟨b₀, fun _ => 0, fun _ _ h => h, hcf₀,
        fun _ h => absurd h (Nat.not_lt_zero _), by simp⟩
    | succ k ih =>
        intro hk
        obtain ⟨b, tab, hold, hcf, htab, hsz⟩ := ih (by omega)
        set D := defs₀[k]'(by omega)
        have hdef : defs₀[k]? = some D := List.getElem?_eq_getElem (by omega)
        have hDlt : D.extVarsLt k = true := (acyclicEDTDefs_iff defs₀).mp hacyc₀ k D hdef
        obtain ⟨b', idx, hold', hcf', hseq', hsz'⟩ := hstep k D b tab hdef hDlt hold hcf htab
        refine ⟨b', fun j => if j = k then idx else tab j,
          fun m S hm => hold' _ _ (hold _ _ hm), hcf', ?_, ?_⟩
        · intro j hj
          by_cases heq : j = k
          · subst heq; simp only [↓reduceIte]; exact hseq'
          · simp only [heq, ↓reduceIte]; exact hold' _ _ (htab j (by omega))
        · have htake : defs₀.take (k + 1) = defs₀.take k ++ [D] :=
            List.take_succ_eq_append_getElem (by omega)
          rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          set Q := ((defs₀.take k).map (fun X => X.size + 1)).sum
          have hq : Q ^ 2 + (D.size + 1) ^ 2 ≤ (Q + (D.size + 1)) ^ 2 := by
            have : (Q + (D.size + 1)) ^ 2 = Q ^ 2 + 2 * Q * (D.size + 1) + (D.size + 1) ^ 2 := by
              ring
            omega
          have hm : C * (Q ^ 2 + (D.size + 1) ^ 2) * K ≤ C * (Q + (D.size + 1)) ^ 2 * K :=
            Nat.mul_le_mul_right K (Nat.mul_le_mul_left C hq)
          have hlin : C * Q ^ 2 * K + C * (D.size + 1) ^ 2 * K =
              C * (Q ^ 2 + (D.size + 1) ^ 2) * K := by ring
          omega
  obtain ⟨b, tab, hold, hcf, htab, hsz⟩ := hbuild defs₀.length (Nat.le_refl _)
  rw [List.take_length] at hsz; exact ⟨b, tab, hold, hcf, htab, hsz⟩

private theorem eldtBuf_rename_form {n : Nat} {env : EDTExtEnv n} (f₁ f₂ : Nat → Nat)
    (bound : Nat) (tab : Nat → Nat) (A : EDTForm n) (Γ Δ : List (EDTForm n)) (b : ELDTBuf n env)
    (hlt : A.extVarsLt bound = true) (hcf : b.cutFree = true)
    (htab : ∀ j < bound, b.seqAt (tab j) = some ⟨[.ext (f₁ j)], [.ext (f₂ j)]⟩) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧ b'.cutFree = true ∧
      b'.seqAt idx = some ⟨A.rename f₁ :: Γ, A.rename f₂ :: Δ⟩ ∧
      b'.size ≤ b.size + 5 * A.size * (4 * A.size + (Γ.map EDTForm.size).sum +
        (Δ.map EDTForm.size).sum + 3) := by
  have h := eldtBuf_ite_ind_both (EDTForm.rename f₁) (EDTForm.rename f₂) bound 2
    (fun b => ∀ j < bound, b.seqAt (tab j) = some ⟨[.ext (f₁ j)], [.ext (f₂ j)]⟩)
    (fun _ _ => True) (fun _ _ hp ho j hj => ho _ _ (hp j hj)) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun C => by simp only [EDTForm.size_rename]; omega) (by omega)
    (fun C Γ Δ b hni hlt hcf hp _ => by
      cases C with
      | const c =>
          cases c
          · obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_axFalse b
              ⟨.const false :: Γ, .const false :: Δ⟩ List.mem_cons_self hcf
            refine ⟨b', i, ho, hc, hs, ?_⟩
            simp only [BDKSeq.size, List.map_cons, List.sum_cons, EDTForm.size] at hz ⊢; omega
          · obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_axTrue b
              ⟨.const true :: Γ, .const true :: Δ⟩ List.mem_cons_self hcf
            refine ⟨b', i, ho, hc, hs, ?_⟩
            simp only [BDKSeq.size, List.map_cons, List.sum_cons, EDTForm.size] at hz ⊢; omega
      | atom p =>
          obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_axId b p
            ⟨.atom p :: Γ, .atom p :: Δ⟩ List.mem_cons_self List.mem_cons_self hcf
          refine ⟨b', i, ho, hc, hs, ?_⟩
          simp only [BDKSeq.size, List.map_cons, List.sum_cons, EDTForm.size] at hz ⊢; omega
      | ext j =>
          obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_struct b (tab j) _
            ⟨.ext (f₁ j) :: Γ, .ext (f₂ j) :: Δ⟩ (hp j (of_decide_eq_true hlt)) hcf
            (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
            (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
          refine ⟨b', i, ho, hc, hs, ?_⟩
          simp only [BDKSeq.size, List.map_cons, List.sum_cons, EDTForm.size] at hz ⊢; omega
      | ite lo p hi => exact absurd rfl (hni lo p hi))
    A Γ Δ b hlt hcf htab trivial
  simpa only [show ∀ a, 2 * a * 2 = 4 * a by omega] using h

/-- General cut-free extension-variable renaming equivalence in `ELDTBuf` (underpinning both
Lemma 5.11 and generalized `eLDT` identity `A ⟹ A`). -/
theorem eldtBuf_rename_gen {n : Nat} (env : EDTExtEnv n) (defs₀ : List (EDTForm n))
    (hacyc₀ : acyclicEDTDefs defs₀ = true) (f₁ f₂ : Nat → Nat)
    (hf₁ : ∀ i D, defs₀[i]? = some D → env.defs[f₁ i]? = some (D.rename f₁))
    (hf₂ : ∀ i D, defs₀[i]? = some D → env.defs[f₂ i]? = some (D.rename f₂))
    (A : EDTForm n) (hA : A.extVarsLt defs₀.length = true) (b₀ : ELDTBuf n env)
    (hcf₀ : b₀.cutFree = true) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ k S, b₀.seqAt k = some S → b'.seqAt k = some S) ∧ b'.cutFree = true ∧
      b'.seqAt idx = some ⟨[A.rename f₁], [A.rename f₂]⟩ ∧
      b'.size ≤ b₀.size + 40 * ((defs₀.map (fun D => D.size + 1)).sum + A.size + 1) ^ 2 := by
  obtain ⟨b1, tab, hold1, hcf1, htab1, hsz1⟩ :=
    eldtBuf_build_ext_table defs₀ hacyc₀ (fun j => ⟨[.ext (f₁ j)], [.ext (f₂ j)]⟩) 40 1 b₀ hcf₀
      (fun k D b tab hdef hDlt _ hcf htab => by
        obtain ⟨b1, i1, h1o, h1c, h1s, h1z⟩ :=
          eldtBuf_rename_form f₁ f₂ k tab D [] [] b hDlt hcf htab
        obtain ⟨b2, i2, h2o, h2c, h2s, h2z⟩ := eldtBuf_ext_lr b1 (f₁ k) (f₂ k) (D.rename f₁)
          (D.rename f₂) [] [] i1 (hf₁ k D hdef) (hf₂ k D hdef) h1s h1c
        refine ⟨b2, i2, fun m S hm => h2o _ _ (h1o _ _ hm), h2c, h2s, ?_⟩
        simp only [List.map_nil, List.sum_nil, Nat.add_zero, EDTForm.size_rename] at h1z h2z
        have := D.size_pos; nlinarith)
  obtain ⟨b2, idx, hold2, hcf2, hseq2, hsz2⟩ :=
    eldtBuf_rename_form f₁ f₂ defs₀.length tab A [] [] b1 hA hcf1 htab1
  refine ⟨b2, idx, fun k S hk => hold2 _ _ (hold1 _ _ hk), hcf2, hseq2, ?_⟩
  set E := (defs₀.map (fun D => D.size + 1)).sum
  simp only [List.map_nil, List.sum_nil, Nat.add_zero, Nat.mul_one] at hsz1 hsz2
  have h1 : 5 * A.size * (4 * A.size + 3) = 20 * A.size ^ 2 + 15 * A.size := by ring
  have h2 : 40 * (E + A.size + 1) ^ 2 =
      40 * E ^ 2 + 80 * E * (A.size + 1) + 40 * A.size ^ 2 + 80 * A.size + 40 := by ring
  omega

/-- Cut-free polynomial-size `eLDT` proof of generalized identity `A ⟹ A` in any `env`. -/
theorem eldtBuf_id {n : Nat} (env : EDTExtEnv n) (A : EDTForm n)
    (hA : A.extVarsLt env.defs.length = true) (b₀ : ELDTBuf n env) (hcf₀ : b₀.cutFree = true) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ k S, b₀.seqAt k = some S → b'.seqAt k = some S) ∧ b'.cutFree = true ∧
      b'.seqAt idx = some ⟨[A], [A]⟩ ∧
      b'.size ≤ b₀.size + 40 * (env.size + A.size + 1) ^ 2 := by
  have h := eldtBuf_rename_gen env env.defs env.acyclic id id
    (fun i D hD => by simpa [EDTForm.rename_id] using hD)
    (fun i D hD => by simpa [EDTForm.rename_id] using hD) A hA b₀ hcf₀
  simpa only [EDTForm.rename_id, EDTExtEnv.size] using h

/-- **Lemma 5.11 (Buss–Das–Knop 2020 — Extension-Variable Renaming Equivalence):**
For any `A` over `env = {e_i ↔ A_i}_{i < m}`, letting `B = A[f/e]` over the renamed copy
`envCopy env` (`f_i = e_{i + m}`), `eLDT` has cut-free polynomial-size proofs of BOTH `A ⟹ B`
and `B ⟹ A`. -/
theorem lemma5_11_rename_equiv {n : Nat} (env : EDTExtEnv n) (A : EDTForm n)
    (hA : A.extVarsLt env.defs.length = true) :
    let m := env.defs.length
    let B := A.rename (· + m)
    (∃ π : ELDTProof ⟨[A], [B]⟩,
      π.env = envCopy env ∧ π.cutFree = true ∧ π.size ≤ 44 * (env.size + A.size + 1) ^ 2) ∧
    (∃ π : ELDTProof ⟨[B], [A]⟩,
      π.env = envCopy env ∧ π.cutFree = true ∧ π.size ≤ 44 * (env.size + A.size + 1) ^ 2) := by
  set m := env.defs.length; set env' := envCopy env
  have hf1 : ∀ (i : Nat) (D : EDTForm n), env.defs[i]? = some D → env'.defs[id i]? = some (D.rename id) := by
    intro i D hD
    have hi : i < m := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hD; cases hD
    dsimp only [env', envCopy, id]; rw [List.getElem?_append_left hi, hD, D.rename_id]
  have hf2 : ∀ (i : Nat) (D : EDTForm n), env.defs[i]? = some D →
      env'.defs[i + m]? = some (D.rename (· + m)) := by
    intro i D hD; dsimp only [env', envCopy, m]
    rw [List.getElem?_append_right (by omega), show i + env.defs.length - env.defs.length = i
      by omega, List.getElem?_map, hD]; rfl
  obtain ⟨b1, i1, _, hcf1, hseq1, hsz1⟩ :=
    eldtBuf_rename_gen env' env.defs env.acyclic id (· + m) hf1 hf2 A hA (.empty env') rfl
  obtain ⟨b2, i2, _, hcf2, hseq2, hsz2⟩ :=
    eldtBuf_rename_gen env' env.defs env.acyclic (· + m) id hf2 hf1 A hA (.empty env') rfl
  rw [A.rename_id] at hseq1 hseq2
  have henvsz : env'.size = 2 * env.size := envCopy_size env
  refine ⟨⟨b1.toProof hseq1, rfl, b1.toProof_cutFree hseq1 hcf1, ?_⟩,
    ⟨b2.toProof hseq2, rfl, b2.toProof_cutFree hseq2 hcf2, ?_⟩⟩
  · rw [b1.toProof_size hseq1, henvsz]
    simp only [ELDTBuf.empty, ELDTBuf.size, List.map_nil, List.sum_nil, Nat.zero_add, BDKSeq.size,
      List.map_cons, List.sum_cons, EDTForm.size_rename, EDTExtEnv.size] at hsz1 ⊢; nlinarith
  · rw [b2.toProof_size hseq2, henvsz]
    simp only [ELDTBuf.empty, ELDTBuf.size, List.map_nil, List.sum_nil, Nat.zero_add, BDKSeq.size,
      List.map_cons, List.sum_cons, EDTForm.size_rename, EDTExtEnv.size] at hsz2 ⊢; nlinarith

/-! ### Lemma 5.10 (a)–(f): Cut-Free Polynomial-Size `eLDT` Proofs for Leaf Substitution -/

private theorem eldtBuf_subst_ite_arith {sz0 sz1 sz2 sz3 lo hi b g d r1 r2 : Nat}
    (_hlo_pos : 1 ≤ lo) (_hhi_pos : 1 ≤ hi) (hr1 : r1 ≤ lo * (b + 2)) (hr2 : r2 ≤ hi * (b + 2))
    (h1 : sz1 ≤ sz0 + 3 * lo * (lo * (b + 2) + b + g + (1 + d) + 3))
    (h2 : sz2 ≤ sz1 + 3 * hi * (hi * (b + 2) + b + (1 + g) + d + 3))
    (h3 : sz3 = sz2 + (b + g + ((r1 + r2 + 1) + d) + 1)) :
    sz3 ≤ sz0 + 3 * (lo + hi + 1) * ((lo + hi + 1) * (b + 2) + b + g + d + 3) := by
  set M := (lo + hi + 1) * (b + 2) + b + g + d + 3
  have hlo : lo * (b + 2) + b + g + (1 + d) + 3 ≤ M := by dsimp only [M]; nlinarith
  have hhi : hi * (b + 2) + b + (1 + g) + d + 3 ≤ M := by dsimp only [M]; nlinarith
  have h1' := Nat.le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hlo) _)
  have h2' := Nat.le_trans h2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hhi) _)
  have h3' : sz3 ≤ sz2 + M := by dsimp only [M]; simp only [Nat.add_mul, Nat.one_mul]; omega
  have h3M : 3 * (lo + hi + 1) * M = 3 * lo * M + 3 * hi * M + 3 * M := by ring
  rw [h3M]; omega

private theorem eldtBuf_subst0_a_form {n : Nat} {env : EDTExtEnv n} (B : EDTForm n)
    (shift bound idxB : Nat) (tab : Nat → Nat) :
    ∀ (C : EDTForm n) (Γ Δ : List (EDTForm n)) (b : ELDTBuf n env),
      C.extVarsLt bound = true → b.cutFree = true →
      b.seqAt idxB = some ⟨[B], [B]⟩ →
      (∀ j < bound, b.seqAt (tab j) = some ⟨[B], [.ext (j + shift)]⟩) →
      ∃ (b' : ELDTBuf n env) (idx : Nat),
        (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧ b'.cutFree = true ∧
        b'.seqAt idx = some ⟨B :: Γ, substLeaf0 B shift C :: Δ⟩ ∧
        b'.size ≤ b.size + 3 * C.size * (C.size * (B.size + 2) + B.size +
          (Γ.map EDTForm.size).sum + (Δ.map EDTForm.size).sum + 3) := by
  intro C; induction C with
  | const c =>
      intro Γ Δ b _ hcf hB _
      cases c
      · obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_struct b idxB _ ⟨B :: Γ, B :: Δ⟩ hB hcf
          (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
          (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
        exact ⟨b', i, ho, hc, hs, by simp [BDKSeq.size, EDTForm.size] at hz ⊢; omega⟩
      · obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_axTrue b ⟨B :: Γ, .const true :: Δ⟩
          List.mem_cons_self hcf
        exact ⟨b', i, ho, hc, hs, by simp [BDKSeq.size, EDTForm.size] at hz ⊢; omega⟩
  | atom p =>
      intro Γ Δ b _ hcf hB _
      obtain ⟨b1, j1, h1o, h1c, h1s, h1z⟩ := eldtBuf_push_struct b idxB _
        ⟨B :: Γ, B :: .atom p :: Δ⟩ hB hcf
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
      obtain ⟨b2, j2, h2o, h2c, h2s, h2z⟩ := eldtBuf_push_axId b1 p ⟨.atom p :: B :: Γ, .atom p :: Δ⟩
        List.mem_cons_self List.mem_cons_self h1c
      obtain ⟨b3, j3, h3o, h3c, h3s, h3z⟩ := eldtBuf_push_decR b2 j1 j2 B (.atom p) p _ _
        ⟨B :: Γ, .ite B p (.atom p) :: Δ⟩ (h2o _ _ h1s) h2s h2c List.mem_cons_self (fun _ h => h)
        (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
        (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto)
        (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
      exact ⟨b3, j3, fun _ _ h => h3o _ _ (h2o _ _ (h1o _ _ h)), h3c, h3s, by
        simp [BDKSeq.size, EDTForm.size] at h1z h2z h3z ⊢; omega⟩
  | ext j =>
      intro Γ Δ b hlt hcf _ htab
      obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_struct b (tab j) _
        ⟨B :: Γ, .ext (j + shift) :: Δ⟩ (htab j (of_decide_eq_true hlt)) hcf
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
      exact ⟨b', i, ho, hc, hs, by simp [BDKSeq.size, EDTForm.size] at hz ⊢; omega⟩
  | ite lo p hi ihl ihr =>
      intro Γ Δ b hlt hcf hB htab
      simp only [EDTForm.extVarsLt, Bool.and_eq_true] at hlt
      obtain ⟨b1, iL, h1o, h1c, h1s, h1z⟩ := ihl Γ (.atom p :: Δ) b hlt.1 hcf hB htab
      obtain ⟨b2, iR, h2o, h2c, h2s, h2z⟩ :=
        ihr (.atom p :: Γ) Δ b1 hlt.2 h1c (h1o _ _ hB) (fun j hj => h1o _ _ (htab j hj))
      obtain ⟨b3, idx, h3o, h3c, h3s, h3z⟩ := eldtBuf_push_decR b2 iL iR
        (substLeaf0 B shift lo) (substLeaf0 B shift hi) p _ _
        ⟨B :: Γ, .ite (substLeaf0 B shift lo) p (substLeaf0 B shift hi) :: Δ⟩
        (h2o _ _ h1s) h2s h2c List.mem_cons_self (fun _ h => h)
        (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
        (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto)
        (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
      refine ⟨b3, idx, fun _ _ h => h3o _ _ (h2o _ _ (h1o _ _ h)), h3c, h3s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.sum_cons, EDTForm.size] at h1z h2z h3z ⊢
      exact eldtBuf_subst_ite_arith lo.size_pos hi.size_pos (substLeaf0_size_le B shift lo)
        (substLeaf0_size_le B shift hi) h1z h2z h3z

private theorem eldtBuf_subst1_d_form {n : Nat} {env : EDTExtEnv n} (B : EDTForm n)
    (shift bound idxB : Nat) (tab : Nat → Nat) :
    ∀ (C : EDTForm n) (Γ Δ : List (EDTForm n)) (b : ELDTBuf n env),
      C.extVarsLt bound = true → b.cutFree = true →
      b.seqAt idxB = some ⟨[B], [B]⟩ →
      (∀ j < bound, b.seqAt (tab j) = some ⟨[.ext (j + shift)], [B]⟩) →
      ∃ (b' : ELDTBuf n env) (idx : Nat),
        (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧ b'.cutFree = true ∧
        b'.seqAt idx = some ⟨substLeaf1 B shift C :: Γ, B :: Δ⟩ ∧
        b'.size ≤ b.size + 3 * C.size * (C.size * (B.size + 2) + B.size +
          (Γ.map EDTForm.size).sum + (Δ.map EDTForm.size).sum + 3) := by
  intro C; induction C with
  | const c =>
      intro Γ Δ b _ hcf hB _
      cases c
      · obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_axFalse b ⟨.const false :: Γ, B :: Δ⟩
          List.mem_cons_self hcf
        exact ⟨b', i, ho, hc, hs, by simp [BDKSeq.size, EDTForm.size] at hz ⊢; omega⟩
      · obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_struct b idxB _ ⟨B :: Γ, B :: Δ⟩ hB hcf
          (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
          (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
        exact ⟨b', i, ho, hc, hs, by simp [BDKSeq.size, EDTForm.size] at hz ⊢; omega⟩
  | atom p =>
      intro Γ Δ b _ hcf hB _
      obtain ⟨b1, j1, h1o, h1c, h1s, h1z⟩ := eldtBuf_push_axId b p ⟨.atom p :: Γ, .atom p :: B :: Δ⟩
        List.mem_cons_self List.mem_cons_self hcf
      obtain ⟨b2, j2, h2o, h2c, h2s, h2z⟩ := eldtBuf_push_struct b1 idxB _
        ⟨.atom p :: B :: Γ, B :: Δ⟩ (h1o _ _ hB) h1c
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
      obtain ⟨b3, j3, h3o, h3c, h3s, h3z⟩ := eldtBuf_push_decL b2 j1 j2 (.atom p) B p _ _
        ⟨.ite (.atom p) p B :: Γ, B :: Δ⟩ (h2o _ _ h1s) h2s h2c List.mem_cons_self
        (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto)
        (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
        (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto) (fun _ h => h)
      exact ⟨b3, j3, fun _ _ h => h3o _ _ (h2o _ _ (h1o _ _ h)), h3c, h3s, by
        simp [BDKSeq.size, EDTForm.size] at h1z h2z h3z ⊢; omega⟩
  | ext j =>
      intro Γ Δ b hlt hcf _ htab
      obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_struct b (tab j) _
        ⟨.ext (j + shift) :: Γ, B :: Δ⟩ (htab j (of_decide_eq_true hlt)) hcf
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
      exact ⟨b', i, ho, hc, hs, by simp [BDKSeq.size, EDTForm.size] at hz ⊢; omega⟩
  | ite lo p hi ihl ihr =>
      intro Γ Δ b hlt hcf hB htab
      simp only [EDTForm.extVarsLt, Bool.and_eq_true] at hlt
      obtain ⟨b1, iL, h1o, h1c, h1s, h1z⟩ := ihl Γ (.atom p :: Δ) b hlt.1 hcf hB htab
      obtain ⟨b2, iR, h2o, h2c, h2s, h2z⟩ :=
        ihr (.atom p :: Γ) Δ b1 hlt.2 h1c (h1o _ _ hB) (fun j hj => h1o _ _ (htab j hj))
      obtain ⟨b3, idx, h3o, h3c, h3s, h3z⟩ := eldtBuf_push_decL b2 iL iR
        (substLeaf1 B shift lo) (substLeaf1 B shift hi) p _ _
        ⟨.ite (substLeaf1 B shift lo) p (substLeaf1 B shift hi) :: Γ, B :: Δ⟩
        (h2o _ _ h1s) h2s h2c List.mem_cons_self
        (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto)
        (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
        (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto) (fun _ h => h)
      refine ⟨b3, idx, fun _ _ h => h3o _ _ (h2o _ _ (h1o _ _ h)), h3c, h3s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.sum_cons, EDTForm.size] at h1z h2z h3z ⊢
      exact eldtBuf_subst_ite_arith lo.size_pos hi.size_pos (substLeaf1_size_le B shift lo)
        (substLeaf1_size_le B shift hi) h1z h2z (by omega)

private theorem eldtBuf_subst0_b_form {n : Nat} {env : EDTExtEnv n} (B : EDTForm n)
    (shift bound : Nat) (tab : Nat → Nat) (C : EDTForm n) (Γ Δ : List (EDTForm n))
    (b : ELDTBuf n env) (hlt : C.extVarsLt bound = true) (hcf : b.cutFree = true)
    (htab : ∀ j < bound, b.seqAt (tab j) = some ⟨[.ext j], [.ext (j + shift)]⟩) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧ b'.cutFree = true ∧
      b'.seqAt idx = some ⟨C :: Γ, substLeaf0 B shift C :: Δ⟩ ∧
      b'.size ≤ b.size + 5 * C.size * (2 * C.size * (B.size + 3) +
        (Γ.map EDTForm.size).sum + (Δ.map EDTForm.size).sum + 3) :=
  eldtBuf_ite_ind_both id (substLeaf0 B shift) bound (B.size + 3)
    (fun b => ∀ j < bound, b.seqAt (tab j) = some ⟨[.ext j], [.ext (j + shift)]⟩)
    (fun _ _ => True) (fun _ _ hp ho j hj => ho _ _ (hp j hj)) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun X => by have := substLeaf0_size_le B shift X; dsimp only [id]; nlinarith) (by omega)
    (fun X Γ Δ b hni hlt hcf hp _ => by
      cases X with
      | const c =>
          cases c
          · obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_axFalse b
              ⟨.const false :: Γ, B :: Δ⟩ List.mem_cons_self hcf
            exact ⟨b', i, ho, hc, hs, by simp [BDKSeq.size, EDTForm.size] at hz ⊢; omega⟩
          · obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_axTrue b
              ⟨.const true :: Γ, .const true :: Δ⟩ List.mem_cons_self hcf
            exact ⟨b', i, ho, hc, hs, by simp [BDKSeq.size, EDTForm.size] at hz ⊢; omega⟩
      | atom p =>
          obtain ⟨b1, j1, h1o, h1c, h1s, h1z⟩ := eldtBuf_push_axId b p
            ⟨.atom p :: Γ, B :: .atom p :: Δ⟩ List.mem_cons_self (by simp) hcf
          obtain ⟨b2, j2, h2o, h2c, h2s, h2z⟩ := eldtBuf_push_axId b1 p
            ⟨.atom p :: .atom p :: Γ, .atom p :: Δ⟩ List.mem_cons_self List.mem_cons_self h1c
          obtain ⟨b3, j3, h3o, h3c, h3s, h3z⟩ := eldtBuf_push_decR b2 j1 j2 B (.atom p) p _ _
            ⟨.atom p :: Γ, .ite B p (.atom p) :: Δ⟩ (h2o _ _ h1s) h2s h2c List.mem_cons_self
            (fun _ h => h) (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
            (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto)
            (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
          exact ⟨b3, j3, fun _ _ h => h3o _ _ (h2o _ _ (h1o _ _ h)), h3c, h3s, by
            simp [BDKSeq.size, EDTForm.size] at h1z h2z h3z ⊢; omega⟩
      | ext j =>
          obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_struct b (tab j) _
            ⟨.ext j :: Γ, .ext (j + shift) :: Δ⟩ (hp j (of_decide_eq_true hlt)) hcf
            (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
            (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
          exact ⟨b', i, ho, hc, hs, by simp [BDKSeq.size, EDTForm.size] at hz ⊢; omega⟩
      | ite lo p hi => exact absurd rfl (hni lo p hi))
    C Γ Δ b hlt hcf htab trivial

private theorem eldtBuf_subst0_c_form {n : Nat} {env : EDTExtEnv n} (B : EDTForm n)
    (shift bound idxB : Nat) (tab : Nat → Nat) (C : EDTForm n) (Γ Δ : List (EDTForm n))
    (b : ELDTBuf n env) (hlt : C.extVarsLt bound = true) (hcf : b.cutFree = true)
    (hB : b.seqAt idxB = some ⟨[B], [B]⟩)
    (htab : ∀ j < bound, b.seqAt (tab j) = some ⟨[.ext (j + shift)], [.ext j, B]⟩)
    (hBmem : B ∈ Δ) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧ b'.cutFree = true ∧
      b'.seqAt idx = some ⟨substLeaf0 B shift C :: Γ, C :: Δ⟩ ∧
      b'.size ≤ b.size + 5 * C.size * (2 * C.size * (B.size + 3) +
        (Γ.map EDTForm.size).sum + (Δ.map EDTForm.size).sum + 3) :=
  eldtBuf_ite_ind_both (substLeaf0 B shift) id bound (B.size + 3)
    (fun b => b.seqAt idxB = some ⟨[B], [B]⟩ ∧
      ∀ j < bound, b.seqAt (tab j) = some ⟨[.ext (j + shift)], [.ext j, B]⟩)
    (fun _ Δ => B ∈ Δ) (fun _ _ hp ho => ⟨ho _ _ hp.1, fun j hj => ho _ _ (hp.2 j hj)⟩)
    (fun _ _ _ h => h) (fun _ _ _ h => List.mem_cons_of_mem _ h) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun X => by have := substLeaf0_size_le B shift X; dsimp only [id]; nlinarith) (by omega)
    (fun X Γ Δ b hni hlt hcf hp hmem => by
      cases X with
      | const c =>
          cases c
          · obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_struct b idxB _
              ⟨B :: Γ, .const false :: Δ⟩ hp.1 hcf
              (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
              (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ hmem)
            exact ⟨b', i, ho, hc, hs, by simp [BDKSeq.size, EDTForm.size] at hz ⊢; omega⟩
          · obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_axTrue b
              ⟨.const true :: Γ, .const true :: Δ⟩ List.mem_cons_self hcf
            exact ⟨b', i, ho, hc, hs, by simp [BDKSeq.size, EDTForm.size] at hz ⊢; omega⟩
      | atom p =>
          obtain ⟨b1, j1, h1o, h1c, h1s, h1z⟩ := eldtBuf_push_struct b idxB _
            ⟨B :: Γ, .atom p :: Δ⟩ hp.1 hcf
            (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
            (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ hmem)
          obtain ⟨b2, j2, h2o, h2c, h2s, h2z⟩ := eldtBuf_push_axId b1 p
            ⟨.atom p :: .atom p :: Γ, .atom p :: Δ⟩ List.mem_cons_self List.mem_cons_self h1c
          obtain ⟨b3, j3, h3o, h3c, h3s, h3z⟩ := eldtBuf_push_decL b2 j1 j2 B (.atom p) p _ _
            ⟨.ite B p (.atom p) :: Γ, .atom p :: Δ⟩ (h2o _ _ h1s) h2s h2c List.mem_cons_self
            (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto)
            (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
            (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto) (fun _ h => h)
          exact ⟨b3, j3, fun _ _ h => h3o _ _ (h2o _ _ (h1o _ _ h)), h3c, h3s, by
            simp [BDKSeq.size, EDTForm.size] at h1z h2z h3z ⊢; omega⟩
      | ext j =>
          obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_struct b (tab j) _
            ⟨.ext (j + shift) :: Γ, .ext j :: Δ⟩ (hp.2 j (of_decide_eq_true hlt)) hcf
            (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
            (fun Y hY => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
                            rcases hY with rfl | rfl; exact List.mem_cons_self; exact List.mem_cons_of_mem _ hmem)
          exact ⟨b', i, ho, hc, hs, by simp [BDKSeq.size, EDTForm.size] at hz ⊢; omega⟩
      | ite lo p hi => exact absurd rfl (hni lo p hi))
    C Γ Δ b hlt hcf ⟨hB, htab⟩ hBmem

private theorem eldtBuf_subst1_e_form {n : Nat} {env : EDTExtEnv n} (B : EDTForm n)
    (shift bound : Nat) (tab : Nat → Nat) (C : EDTForm n) (Γ Δ : List (EDTForm n))
    (b : ELDTBuf n env) (hlt : C.extVarsLt bound = true) (hcf : b.cutFree = true)
    (htab : ∀ j < bound, b.seqAt (tab j) = some ⟨[.ext (j + shift)], [.ext j]⟩) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧ b'.cutFree = true ∧
      b'.seqAt idx = some ⟨substLeaf1 B shift C :: Γ, C :: Δ⟩ ∧
      b'.size ≤ b.size + 5 * C.size * (2 * C.size * (B.size + 3) +
        (Γ.map EDTForm.size).sum + (Δ.map EDTForm.size).sum + 3) :=
  eldtBuf_ite_ind_both (substLeaf1 B shift) id bound (B.size + 3)
    (fun b => ∀ j < bound, b.seqAt (tab j) = some ⟨[.ext (j + shift)], [.ext j]⟩)
    (fun _ _ => True) (fun _ _ hp ho j hj => ho _ _ (hp j hj)) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun X => by have := substLeaf1_size_le B shift X; dsimp only [id]; nlinarith) (by omega)
    (fun X Γ Δ b hni hlt hcf hp _ => by
      cases X with
      | const c =>
          cases c
          · obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_axFalse b
              ⟨.const false :: Γ, .const false :: Δ⟩ List.mem_cons_self hcf
            exact ⟨b', i, ho, hc, hs, by simp [BDKSeq.size, EDTForm.size] at hz ⊢; omega⟩
          · obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_axTrue b
              ⟨B :: Γ, .const true :: Δ⟩ List.mem_cons_self hcf
            exact ⟨b', i, ho, hc, hs, by simp [BDKSeq.size, EDTForm.size] at hz ⊢; omega⟩
      | atom p =>
          obtain ⟨b1, j1, h1o, h1c, h1s, h1z⟩ := eldtBuf_push_axId b p
            ⟨.atom p :: Γ, .atom p :: Δ⟩ List.mem_cons_self List.mem_cons_self hcf
          obtain ⟨b2, j2, h2o, h2c, h2s, h2z⟩ := eldtBuf_push_axId b1 p
            ⟨.atom p :: B :: Γ, .atom p :: Δ⟩ List.mem_cons_self List.mem_cons_self h1c
          obtain ⟨b3, j3, h3o, h3c, h3s, h3z⟩ := eldtBuf_push_decL b2 j1 j2 (.atom p) B p _ _
            ⟨.ite (.atom p) p B :: Γ, .atom p :: Δ⟩ (h2o _ _ h1s) h2s h2c List.mem_cons_self
            (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto)
            (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
            (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto) (fun _ h => h)
          exact ⟨b3, j3, fun _ _ h => h3o _ _ (h2o _ _ (h1o _ _ h)), h3c, h3s, by
            simp [BDKSeq.size, EDTForm.size] at h1z h2z h3z ⊢; omega⟩
      | ext j =>
          obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_struct b (tab j) _
            ⟨.ext (j + shift) :: Γ, .ext j :: Δ⟩ (hp j (of_decide_eq_true hlt)) hcf
            (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
            (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
          exact ⟨b', i, ho, hc, hs, by simp [BDKSeq.size, EDTForm.size] at hz ⊢; omega⟩
      | ite lo p hi => exact absurd rfl (hni lo p hi))
    C Γ Δ b hlt hcf htab trivial

private theorem eldtBuf_subst1_f_form {n : Nat} {env : EDTExtEnv n} (B : EDTForm n)
    (shift bound idxB : Nat) (tab : Nat → Nat) (C : EDTForm n) (Γ Δ : List (EDTForm n))
    (b : ELDTBuf n env) (hlt : C.extVarsLt bound = true) (hcf : b.cutFree = true)
    (hB : b.seqAt idxB = some ⟨[B], [B]⟩)
    (htab : ∀ j < bound, b.seqAt (tab j) = some ⟨[.ext j, B], [.ext (j + shift)]⟩)
    (hBmem : B ∈ Γ) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧ b'.cutFree = true ∧
      b'.seqAt idx = some ⟨C :: Γ, substLeaf1 B shift C :: Δ⟩ ∧
      b'.size ≤ b.size + 5 * C.size * (2 * C.size * (B.size + 3) +
        (Γ.map EDTForm.size).sum + (Δ.map EDTForm.size).sum + 3) :=
  eldtBuf_ite_ind_both id (substLeaf1 B shift) bound (B.size + 3)
    (fun b => b.seqAt idxB = some ⟨[B], [B]⟩ ∧
      ∀ j < bound, b.seqAt (tab j) = some ⟨[.ext j, B], [.ext (j + shift)]⟩)
    (fun Γ _ => B ∈ Γ) (fun _ _ hp ho => ⟨ho _ _ hp.1, fun j hj => ho _ _ (hp.2 j hj)⟩)
    (fun _ _ _ h => List.mem_cons_of_mem _ h) (fun _ _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun X => by have := substLeaf1_size_le B shift X; dsimp only [id]; nlinarith) (by omega)
    (fun X Γ Δ b hni hlt hcf hp hmem => by
      cases X with
      | const c =>
          cases c
          · obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_axFalse b
              ⟨.const false :: Γ, .const false :: Δ⟩ List.mem_cons_self hcf
            exact ⟨b', i, ho, hc, hs, by simp [BDKSeq.size, EDTForm.size] at hz ⊢; omega⟩
          · obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_struct b idxB _
              ⟨.const true :: Γ, B :: Δ⟩ hp.1 hcf
              (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_of_mem _ hmem)
              (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
            exact ⟨b', i, ho, hc, hs, by simp [BDKSeq.size, EDTForm.size] at hz ⊢; omega⟩
      | atom p =>
          obtain ⟨b1, j1, h1o, h1c, h1s, h1z⟩ := eldtBuf_push_axId b p
            ⟨.atom p :: Γ, .atom p :: .atom p :: Δ⟩ List.mem_cons_self List.mem_cons_self hcf
          obtain ⟨b2, j2, h2o, h2c, h2s, h2z⟩ := eldtBuf_push_struct b1 idxB _
            ⟨.atom p :: .atom p :: Γ, B :: Δ⟩ (h1o _ _ hp.1) h1c
            (fun X hX => by
              obtain rfl := List.mem_singleton.mp hX
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
            (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
          obtain ⟨b3, j3, h3o, h3c, h3s, h3z⟩ := eldtBuf_push_decR b2 j1 j2 (.atom p) B p _ _
            ⟨.atom p :: Γ, .ite (.atom p) p B :: Δ⟩ (h2o _ _ h1s) h2s h2c List.mem_cons_self
            (fun _ h => h) (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
            (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto)
            (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
          exact ⟨b3, j3, fun _ _ h => h3o _ _ (h2o _ _ (h1o _ _ h)), h3c, h3s, by
            simp [BDKSeq.size, EDTForm.size] at h1z h2z h3z ⊢; omega⟩
      | ext j =>
          obtain ⟨b', i, ho, hc, hs, hz⟩ := eldtBuf_push_struct b (tab j) _
            ⟨.ext j :: Γ, .ext (j + shift) :: Δ⟩ (hp.2 j (of_decide_eq_true hlt)) hcf
            (fun X hX => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
                            rcases hX with rfl | rfl; exact List.mem_cons_self; exact List.mem_cons_of_mem _ hmem)
            (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
          exact ⟨b', i, ho, hc, hs, by simp [BDKSeq.size, EDTForm.size] at hz ⊢; omega⟩
      | ite lo p hi => exact absurd rfl (hni lo p hi))
    C Γ Δ b hlt hcf ⟨hB, htab⟩ hBmem

private theorem lemma5_10_arith {e a b e' a' sz0 sz1 sz2 : Nat}
    (he' : e' ≤ e * (b + 3)) (ha' : a' ≤ a * (b + 2))
    (h0 : sz0 ≤ 40 * (e' + b + 1) ^ 2)
    (h1 : sz1 ≤ sz0 + 25 * e ^ 2 * (b + 4))
    (h2 : sz2 ≤ sz1 + 5 * a * (2 * a * (b + 3) + b + 3)) :
    e' + sz2 + (a + b + a' + 1) ≤ 100 * (e + a + b + 2) ^ 4 := by
  set S := e + a + b + 2
  have hSd : S = e + a + b + 2 := rfl
  have hS2 : S ≤ S ^ 2 := by nlinarith
  have hS3 : S ^ 2 ≤ S ^ 3 := by
    calc S ^ 2 = S ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ S ^ 2 * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hS4 : S ^ 3 ≤ S ^ 4 := by
    calc S ^ 3 = S ^ 3 * 1 := (Nat.mul_one _).symm
      _ ≤ S ^ 3 * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 4 := by ring
  have h40 : 40 * (e' + b + 1) ^ 2 ≤ 40 * S ^ 4 := by
    have ht : e' + b + 1 ≤ S ^ 2 := by nlinarith
    have hp := Nat.pow_le_pow_left ht 2
    have hr : (S ^ 2) ^ 2 = S ^ 4 := by ring
    omega
  have he3 : e ^ 2 * (b + 4) ≤ 2 * S ^ 3 := by
    have hp := Nat.mul_le_mul (Nat.pow_le_pow_left (show e ≤ S by omega) 2)
      (show b + 4 ≤ 2 * S by omega)
    have hr : S ^ 2 * (2 * S) = 2 * S ^ 3 := by ring
    omega
  have ha3 : a * (2 * a * (b + 3) + b + 3) ≤ 5 * S ^ 3 := by
    have hq : 2 * a * (b + 3) + b + 3 ≤ 5 * S ^ 2 := by nlinarith
    have hp := Nat.mul_le_mul (show a ≤ S by omega) hq
    have hr : S * (5 * S ^ 2) = 5 * S ^ 3 := by ring
    omega
  have ha'2 : a' ≤ S ^ 2 := by nlinarith
  have he'2 : e' ≤ 2 * S ^ 2 := by nlinarith
  have h2S4 : 2 * S ^ 3 ≤ S ^ 4 := by
    calc 2 * S ^ 3 = S ^ 3 * 2 := by ring
      _ ≤ S ^ 3 * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 4 := by ring
  have h1' : 25 * e ^ 2 * (b + 4) = 25 * (e ^ 2 * (b + 4)) := by ring
  have h2' : 5 * a * (2 * a * (b + 3) + b + 3) = 5 * (a * (2 * a * (b + 3) + b + 3)) := by ring
  omega

private theorem append_map_get_orig {n : Nat} (ds : List (EDTForm n)) (f : EDTForm n → EDTForm n)
    {j : Nat} {D : EDTForm n} (hD : ds[j]? = some D) : getElem? (ds ++ ds.map f) j = some D := by
  have hj : j < ds.length := by
    by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hD; cases hD
  rw [List.getElem?_append_left hj, hD]

private theorem append_map_get_copy {n : Nat} (ds : List (EDTForm n)) (f : EDTForm n → EDTForm n)
    {j : Nat} {D : EDTForm n} (hD : ds[j]? = some D) :
    getElem? (ds ++ ds.map f) (j + ds.length) = some (f D) := by
  rw [List.getElem?_append_right (by omega), show j + ds.length - ds.length = j by omega,
    List.getElem?_map, hD]; rfl

/-- **Lemma 5.10 (a)–(c) (Buss–Das–Knop 2020):** Cut-free polynomial-size `eLDT` proofs of
`(a) B ⟹ A[0/B]`, `(b) A ⟹ A[0/B]`, and `(c) A[0/B] ⟹ A, B` relative to `envSubst0 env B hB`. -/
theorem lemma5_10_subst0_abc {n : Nat} (env : EDTExtEnv n) (A B : EDTForm n)
    (hA : A.extVarsLt env.defs.length = true) (hB : B.extVarsLt env.defs.length = true) :
    let m := env.defs.length
    let env' := envSubst0 env B hB
    let A0 := substLeaf0 B m A
    (∃ π : ELDTProof ⟨[B], [A0]⟩, π.env = env' ∧ π.cutFree = true ∧
      π.size ≤ 100 * (env.size + A.size + B.size + 2) ^ 4) ∧
    (∃ π : ELDTProof ⟨[A], [A0]⟩, π.env = env' ∧ π.cutFree = true ∧
      π.size ≤ 100 * (env.size + A.size + B.size + 2) ^ 4) ∧
    (∃ π : ELDTProof ⟨[A0], [A, B]⟩, π.env = env' ∧ π.cutFree = true ∧
      π.size ≤ 100 * (env.size + A.size + B.size + 2) ^ 4) := by
  set m := env.defs.length; set env' := envSubst0 env B hB
  have hB' : B.extVarsLt env'.defs.length = true := B.extVarsLt_mono (by simp [env', envSubst0, m]) hB
  have henv'sz : env'.size ≤ env.size * (B.size + 3) := envSubst0_size_le env B hB
  have hA0 := substLeaf0_size_le B m A
  have hdef_orig : ∀ j D, env.defs[j]? = some D → env'.defs[j]? = some D :=
    fun _ _ hD => append_map_get_orig env.defs _ hD
  have hdef_copy : ∀ j D, env.defs[j]? = some D → env'.defs[j + m]? = some (substLeaf0 B m D) :=
    fun _ _ hD => append_map_get_copy env.defs _ hD
  have hpa : ∃ π : ELDTProof ⟨[B], [substLeaf0 B m A]⟩, π.env = env' ∧ π.cutFree = true ∧
      π.size ≤ 100 * (env.size + A.size + B.size + 2) ^ 4 := by
    obtain ⟨b0, idxB, _, hcf0, hseqB, hsz0⟩ := eldtBuf_id env' B hB' (.empty env') rfl
    obtain ⟨b1, tab, h1o, h1c, h1t, h1z⟩ := eldtBuf_build_ext_table env.defs env.acyclic
      (fun j => ⟨[B], [.ext (j + m)]⟩) 12 (B.size + 3) b0 hcf0
      (fun k D b tab hdef hDlt ho hc ht => by
        obtain ⟨b1, i1, ha, hca, hsa, hza⟩ :=
          eldtBuf_subst0_a_form B m k idxB tab D [] [] b hDlt hc (ho _ _ hseqB) ht
        obtain ⟨b2, i2, hb, hcb, hsb, hzb⟩ := eldtBuf_push_extR b1 i1 (k + m) (substLeaf0 B m D) _
          ⟨[B], [.ext (k + m)]⟩ hsa (hdef_copy k D hdef) hca List.mem_cons_self (fun _ h => h)
          (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact Or.inl rfl)
        exact ⟨b2, i2, fun _ _ hm => hb _ _ (ha _ _ hm), hcb, hsb, by
          simp [BDKSeq.size, EDTForm.size] at hza hzb; have := D.size_pos; nlinarith⟩)
    obtain ⟨b2, idx, _, hcf2, hseq2, hsz2⟩ :=
      eldtBuf_subst0_a_form B m m idxB tab A [] [] b1 hA h1c (h1o _ _ hseqB) h1t
    refine ⟨b2.toProof hseq2, rfl, b2.toProof_cutFree hseq2 hcf2, ?_⟩
    rw [b2.toProof_size hseq2]
    have h0 : b0.size ≤ 40 * (env'.size + B.size + 1) ^ 2 := by simpa [ELDTBuf.empty, ELDTBuf.size] using hsz0
    have h1 : b1.size ≤ b0.size + 25 * env.size ^ 2 * (B.size + 4) := by
      dsimp only [EDTExtEnv.size] at h1z ⊢; nlinarith
    have h2 : b2.size ≤ b1.size + 5 * A.size * (2 * A.size * (B.size + 3) + B.size + 3) := by
      simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hsz2; nlinarith
    have hb := lemma5_10_arith henv'sz hA0 h0 h1 h2; simp [BDKSeq.size] at hb ⊢; omega
  have hpb : ∃ π : ELDTProof ⟨[A], [substLeaf0 B m A]⟩, π.env = env' ∧ π.cutFree = true ∧
      π.size ≤ 100 * (env.size + A.size + B.size + 2) ^ 4 := by
    obtain ⟨b1, tab, _, h1c, h1t, h1z⟩ := eldtBuf_build_ext_table env.defs env.acyclic
      (fun j => ⟨[.ext j], [.ext (j + m)]⟩) 20 (B.size + 4) (.empty env') rfl
      (fun k D b tab hdef hDlt _ hc ht => by
        obtain ⟨b1, i1, ha, hca, hsa, hza⟩ := eldtBuf_subst0_b_form B m k tab D [] [] b hDlt hc ht
        obtain ⟨b2, i2, hb, hcb, hsb, hzb⟩ := eldtBuf_ext_lr b1 k (k + m) D (substLeaf0 B m D) [] [] i1
          (hdef_orig k D hdef) (hdef_copy k D hdef) hsa hca
        exact ⟨b2, i2, fun _ _ hm => hb _ _ (ha _ _ hm), hcb, hsb, by
          have := substLeaf0_size_le B m D; have := D.size_pos
          simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hza hzb; nlinarith⟩)
    obtain ⟨b2, idx, _, hcf2, hseq2, hsz2⟩ := eldtBuf_subst0_b_form B m m tab A [] [] b1 hA h1c h1t
    refine ⟨b2.toProof hseq2, rfl, b2.toProof_cutFree hseq2 hcf2, ?_⟩
    rw [b2.toProof_size hseq2]
    have he0 : (ELDTBuf.empty env').size = 0 := rfl
    have h1 : b1.size ≤ 0 + 25 * env.size ^ 2 * (B.size + 4) := by
      rw [he0] at h1z; dsimp only [EDTExtEnv.size] at h1z ⊢; nlinarith
    have h2 : b2.size ≤ b1.size + 5 * A.size * (2 * A.size * (B.size + 3) + B.size + 3) := by
      simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hsz2; nlinarith
    have hb := lemma5_10_arith henv'sz hA0 (Nat.zero_le _) h1 h2; simp [BDKSeq.size] at hb ⊢; omega
  have hpc : ∃ π : ELDTProof ⟨[substLeaf0 B m A], [A, B]⟩, π.env = env' ∧ π.cutFree = true ∧
      π.size ≤ 100 * (env.size + A.size + B.size + 2) ^ 4 := by
    obtain ⟨b0, idxB, _, hcf0, hseqB, hsz0⟩ := eldtBuf_id env' B hB' (.empty env') rfl
    obtain ⟨b1, tab, h1o, h1c, h1t, h1z⟩ := eldtBuf_build_ext_table env.defs env.acyclic
      (fun j => ⟨[.ext (j + m)], [.ext j, B]⟩) 25 (B.size + 4) b0 hcf0
      (fun k D b tab hdef hDlt ho hc ht => by
        obtain ⟨b1, i1, ha, hca, hsa, hza⟩ :=
          eldtBuf_subst0_c_form B m k idxB tab D [] [B] b hDlt hc (ho _ _ hseqB) ht List.mem_cons_self
        obtain ⟨b2, i2, hb, hcb, hsb, hzb⟩ := eldtBuf_ext_lr b1 (k + m) k (substLeaf0 B m D) D [] [B] i1
          (hdef_copy k D hdef) (hdef_orig k D hdef) hsa hca
        exact ⟨b2, i2, fun _ _ hm => hb _ _ (ha _ _ hm), hcb, hsb, by
          have := D.size_pos; simp at hza hzb; nlinarith⟩)
    obtain ⟨b2, idx, _, hcf2, hseq2, hsz2⟩ :=
      eldtBuf_subst0_c_form B m m idxB tab A [] [B] b1 hA h1c (h1o _ _ hseqB) h1t List.mem_cons_self
    refine ⟨b2.toProof hseq2, rfl, b2.toProof_cutFree hseq2 hcf2, ?_⟩
    rw [b2.toProof_size hseq2]
    have h0 : b0.size ≤ 40 * (env'.size + B.size + 1) ^ 2 := by simpa [ELDTBuf.empty, ELDTBuf.size] using hsz0
    have h2 : b2.size ≤ b1.size + 5 * A.size * (2 * A.size * (B.size + 3) + B.size + 3) := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsz2; exact hsz2
    have hb := lemma5_10_arith henv'sz hA0 h0 h1z h2; simp [BDKSeq.size] at hb ⊢; omega
  exact ⟨hpa, hpb, hpc⟩

/-- **Lemma 5.10 (d)–(f) (Buss–Das–Knop 2020):** Cut-free polynomial-size `eLDT` proofs of
`(d) A[1/B] ⟹ B`, `(e) A[1/B] ⟹ A`, and `(f) A, B ⟹ A[1/B]` relative to `envSubst1 env B hB`. -/
theorem lemma5_10_subst1_def {n : Nat} (env : EDTExtEnv n) (A B : EDTForm n)
    (hA : A.extVarsLt env.defs.length = true) (hB : B.extVarsLt env.defs.length = true) :
    let m := env.defs.length
    let env' := envSubst1 env B hB
    let A1 := substLeaf1 B m A
    (∃ π : ELDTProof ⟨[A1], [B]⟩, π.env = env' ∧ π.cutFree = true ∧
      π.size ≤ 100 * (env.size + A.size + B.size + 2) ^ 4) ∧
    (∃ π : ELDTProof ⟨[A1], [A]⟩, π.env = env' ∧ π.cutFree = true ∧
      π.size ≤ 100 * (env.size + A.size + B.size + 2) ^ 4) ∧
    (∃ π : ELDTProof ⟨[A, B], [A1]⟩, π.env = env' ∧ π.cutFree = true ∧
      π.size ≤ 100 * (env.size + A.size + B.size + 2) ^ 4) := by
  set m := env.defs.length; set env' := envSubst1 env B hB
  have hB' : B.extVarsLt env'.defs.length = true := B.extVarsLt_mono (by simp [env', envSubst1, m]) hB
  have henv'sz : env'.size ≤ env.size * (B.size + 3) := envSubst1_size_le env B hB
  have hA1 := substLeaf1_size_le B m A
  have hdef_orig : ∀ j D, env.defs[j]? = some D → env'.defs[j]? = some D :=
    fun _ _ hD => append_map_get_orig env.defs _ hD
  have hdef_copy : ∀ j D, env.defs[j]? = some D → env'.defs[j + m]? = some (substLeaf1 B m D) :=
    fun _ _ hD => append_map_get_copy env.defs _ hD
  have hpd : ∃ π : ELDTProof ⟨[substLeaf1 B m A], [B]⟩, π.env = env' ∧ π.cutFree = true ∧
      π.size ≤ 100 * (env.size + A.size + B.size + 2) ^ 4 := by
    obtain ⟨b0, idxB, _, hcf0, hseqB, hsz0⟩ := eldtBuf_id env' B hB' (.empty env') rfl
    obtain ⟨b1, tab, h1o, h1c, h1t, h1z⟩ := eldtBuf_build_ext_table env.defs env.acyclic
      (fun j => ⟨[.ext (j + m)], [B]⟩) 12 (B.size + 3) b0 hcf0
      (fun k D b tab hdef hDlt ho hc ht => by
        obtain ⟨b1, i1, ha, hca, hsa, hza⟩ :=
          eldtBuf_subst1_d_form B m k idxB tab D [] [] b hDlt hc (ho _ _ hseqB) ht
        obtain ⟨b2, i2, hb, hcb, hsb, hzb⟩ := eldtBuf_push_extL b1 i1 (k + m) (substLeaf1 B m D) _
          ⟨[.ext (k + m)], [B]⟩ hsa (hdef_copy k D hdef) hca List.mem_cons_self
          (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact Or.inl rfl) (fun _ h => h)
        exact ⟨b2, i2, fun _ _ hm => hb _ _ (ha _ _ hm), hcb, hsb, by
          simp [BDKSeq.size, EDTForm.size] at hza hzb; have := D.size_pos; nlinarith⟩)
    obtain ⟨b2, idx, _, hcf2, hseq2, hsz2⟩ :=
      eldtBuf_subst1_d_form B m m idxB tab A [] [] b1 hA h1c (h1o _ _ hseqB) h1t
    refine ⟨b2.toProof hseq2, rfl, b2.toProof_cutFree hseq2 hcf2, ?_⟩
    rw [b2.toProof_size hseq2]
    have h0 : b0.size ≤ 40 * (env'.size + B.size + 1) ^ 2 := by simpa [ELDTBuf.empty, ELDTBuf.size] using hsz0
    have h1 : b1.size ≤ b0.size + 25 * env.size ^ 2 * (B.size + 4) := by
      dsimp only [EDTExtEnv.size] at h1z ⊢; nlinarith
    have h2 : b2.size ≤ b1.size + 5 * A.size * (2 * A.size * (B.size + 3) + B.size + 3) := by
      simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hsz2; nlinarith
    have hb := lemma5_10_arith henv'sz hA1 h0 h1 h2; simp [BDKSeq.size] at hb ⊢; omega
  have hpe : ∃ π : ELDTProof ⟨[substLeaf1 B m A], [A]⟩, π.env = env' ∧ π.cutFree = true ∧
      π.size ≤ 100 * (env.size + A.size + B.size + 2) ^ 4 := by
    obtain ⟨b1, tab, _, h1c, h1t, h1z⟩ := eldtBuf_build_ext_table env.defs env.acyclic
      (fun j => ⟨[.ext (j + m)], [.ext j]⟩) 20 (B.size + 4) (.empty env') rfl
      (fun k D b tab hdef hDlt _ hc ht => by
        obtain ⟨b1, i1, ha, hca, hsa, hza⟩ := eldtBuf_subst1_e_form B m k tab D [] [] b hDlt hc ht
        obtain ⟨b2, i2, hb, hcb, hsb, hzb⟩ := eldtBuf_ext_lr b1 (k + m) k (substLeaf1 B m D) D [] [] i1
          (hdef_copy k D hdef) (hdef_orig k D hdef) hsa hca
        exact ⟨b2, i2, fun _ _ hm => hb _ _ (ha _ _ hm), hcb, hsb, by
          have := D.size_pos; simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hza hzb; nlinarith⟩)
    obtain ⟨b2, idx, _, hcf2, hseq2, hsz2⟩ := eldtBuf_subst1_e_form B m m tab A [] [] b1 hA h1c h1t
    refine ⟨b2.toProof hseq2, rfl, b2.toProof_cutFree hseq2 hcf2, ?_⟩
    rw [b2.toProof_size hseq2]
    have he0 : (ELDTBuf.empty env').size = 0 := rfl
    have h1 : b1.size ≤ 0 + 25 * env.size ^ 2 * (B.size + 4) := by
      rw [he0] at h1z; dsimp only [EDTExtEnv.size] at h1z ⊢; nlinarith
    have h2 : b2.size ≤ b1.size + 5 * A.size * (2 * A.size * (B.size + 3) + B.size + 3) := by
      simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hsz2; nlinarith
    have hb := lemma5_10_arith henv'sz hA1 (Nat.zero_le _) h1 h2; simp [BDKSeq.size] at hb ⊢; omega
  have hpf : ∃ π : ELDTProof ⟨[A, B], [substLeaf1 B m A]⟩, π.env = env' ∧ π.cutFree = true ∧
      π.size ≤ 100 * (env.size + A.size + B.size + 2) ^ 4 := by
    obtain ⟨b0, idxB, _, hcf0, hseqB, hsz0⟩ := eldtBuf_id env' B hB' (.empty env') rfl
    obtain ⟨b1, tab, h1o, h1c, h1t, h1z⟩ := eldtBuf_build_ext_table env.defs env.acyclic
      (fun j => ⟨[.ext j, B], [.ext (j + m)]⟩) 25 (B.size + 4) b0 hcf0
      (fun k D b tab hdef hDlt ho hc ht => by
        obtain ⟨b1, i1, ha, hca, hsa, hza⟩ :=
          eldtBuf_subst1_f_form B m k idxB tab D [B] [] b hDlt hc (ho _ _ hseqB) ht List.mem_cons_self
        obtain ⟨b2, i2, hb, hcb, hsb, hzb⟩ := eldtBuf_ext_lr b1 k (k + m) D (substLeaf1 B m D) [B] [] i1
          (hdef_orig k D hdef) (hdef_copy k D hdef) hsa hca
        exact ⟨b2, i2, fun _ _ hm => hb _ _ (ha _ _ hm), hcb, hsb, by
          have := substLeaf1_size_le B m D; have := D.size_pos; simp at hza hzb; nlinarith⟩)
    obtain ⟨b2, idx, _, hcf2, hseq2, hsz2⟩ :=
      eldtBuf_subst1_f_form B m m idxB tab A [B] [] b1 hA h1c (h1o _ _ hseqB) h1t List.mem_cons_self
    refine ⟨b2.toProof hseq2, rfl, b2.toProof_cutFree hseq2 hcf2, ?_⟩
    rw [b2.toProof_size hseq2]
    have h0 : b0.size ≤ 40 * (env'.size + B.size + 1) ^ 2 := by simpa [ELDTBuf.empty, ELDTBuf.size] using hsz0
    have h2 : b2.size ≤ b1.size + 5 * A.size * (2 * A.size * (B.size + 3) + B.size + 3) := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsz2; exact hsz2
    have hb := lemma5_10_arith henv'sz hA1 h0 h1z h2; simp [BDKSeq.size] at hb ⊢; omega
  exact ⟨hpd, hpe, hpf⟩

/-- **Unified Lemma 5.10 (a)–(f) (Buss–Das–Knop 2020):** All six cut-free polynomial-size `eLDT`
(and hence `eLNDT`) leaf-substitution derivability sequents bundled together. -/
theorem lemma5_10_all {n : Nat} (env : EDTExtEnv n) (A B : EDTForm n)
    (hA : A.extVarsLt env.defs.length = true) (hB : B.extVarsLt env.defs.length = true) :
    let m := env.defs.length
    let env0 := envSubst0 env B hB
    let env1 := envSubst1 env B hB
    let A0 := substLeaf0 B m A
    let A1 := substLeaf1 B m A
    let bound := 100 * (env.size + A.size + B.size + 2) ^ 4
    ((∃ π : ELDTProof ⟨[B], [A0]⟩, π.env = env0 ∧ π.cutFree = true ∧ π.size ≤ bound) ∧
     (∃ π : ELDTProof ⟨[A], [A0]⟩, π.env = env0 ∧ π.cutFree = true ∧ π.size ≤ bound) ∧
     (∃ π : ELDTProof ⟨[A0], [A, B]⟩, π.env = env0 ∧ π.cutFree = true ∧ π.size ≤ bound)) ∧
    ((∃ π : ELDTProof ⟨[A1], [B]⟩, π.env = env1 ∧ π.cutFree = true ∧ π.size ≤ bound) ∧
     (∃ π : ELDTProof ⟨[A1], [A]⟩, π.env = env1 ∧ π.cutFree = true ∧ π.size ≤ bound) ∧
     (∃ π : ELDTProof ⟨[A, B], [A1]⟩, π.env = env1 ∧ π.cutFree = true ∧ π.size ≤ bound)) :=
  ⟨lemma5_10_subst0_abc env A B hA hB, lemma5_10_subst1_def env A B hA hB⟩

end PNP.BDK20ExtendedBPCore
