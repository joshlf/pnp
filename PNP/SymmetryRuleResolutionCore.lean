/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PigeonholeTreeResolution
import PNP.DAGResolutionWidthSize
import PNP.BussFregePHPPolyProof
import PNP.BoundedDepthFregeAndInterpolation

/-!
# Symmetry-Augmented Resolution Core (`Sym-Res`, `Sym-Tree-Res`, `Sym-Frege`, `Sym-PC`)

This module formalizes the foundational symmetry rule infrastructure of Krishnamurthy (1985) and
Urquhart (1999) on top of propositional CNF resolution (`DAGResProof`) and Hilbert-style Frege
(`FregeProof`), with choice-free (`[propext, Quot.sound]`) soundness for `Sym-Res` and
`Sym-Tree-Res`:

1. **Signed Permutations (`SignedPerm n`):** literal bijections commuting with negation, packaged
   with their group operations (`id`, `comp`, `invPerm`), equivariant actions on literals, clauses,
   CNFs, and total Boolean assignments (`actLit`, `actClause`, `actCNF`, `actAssign`), and
   `clauseWidth` invariance (`clauseWidth_actClause`).
2. **Global and Local CNF Automorphisms (`IsCNFAutomorphism`, `CNFAutomorphism`, `IsLocalSymmetry`):**
   clause-set preservation modulo literal-set equivalence (`ClauseEquiv`), group closure,
   decidable verification (`isCNFAutBool`), and strict rigidity (`IsRigidCNF`).
3. **Symmetry-Augmented Proof Systems (`SymResProof`, `SymTreeResProof`, `SymFregeProof`):**
   - `SymResProof F` extends `DAGResProof F` with the Symmetry Rule: from a derived clause `C` and
     a verified automorphism `π ∈ Aut(F)`, derive `π(C)` (up to `ClauseEquiv`) in one step.
   - Semantic soundness (`symRes_sound` and `symTreeRes_sound` choice-free; `symFrege_sound`).
   - Exact simulation of `DAGRes` (`dagRes_le_symRes`) and `Sym-Tree-Res` (`symTreeRes_le_symRes`).
4. **Quotient Unfolding & Rigidity Collapse:**
   - **Bounded-Automorphism-Group Quotient Lemma (`symRes_to_dagRes_of_aut_bound`):** whenever a
     finite composition-closed list `G` of automorphisms of `F` contains `id` and every symmetry
     applied in `π : SymResProof F`, `π` unfolds constructively into a standard `DAGResProof F`
     of size at most `G.length * π.size` and width at most `π.width`.
   - **Strict Automorphism-Triviality Collapse (`symRes_eq_dagRes_of_rigid`):** whenever
     `IsRigidCNF F` (`Aut(F) = {id}`), every `SymResProof F` collapses step-for-step to a
     `DAGResProof F` of the exact same size (`= π.size`) and width (`≤ π.width`, and equal when
     every step preserves width).
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SymmetryRule

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP
open PNP.BoundedDepthFregeAndInterpolation hiding Word

/-! ## Section 1: Signed Literal Permutations and Group Actions -/

/-- A signed permutation on `n` Boolean variables: a bijection `fwd` / `inv` on `Fin n` paired with
a sign-flip mask `flip : Fin n → Bool`. Acting on a literal `⟨v, s⟩` maps `v ↦ fwd v` and flips
the polarity iff `flip v = true`. -/
structure SignedPerm (n : Nat) where
  fwd : Fin n → Fin n
  inv : Fin n → Fin n
  left_inv : ∀ v : Fin n, inv (fwd v) = v
  right_inv : ∀ v : Fin n, fwd (inv v) = v
  flip : Fin n → Bool

/-- Extensionality for `SignedPerm n`: two signed permutations are equal iff their forward maps
and sign-flip masks agree pointwise. -/
theorem SignedPerm.ext {n : Nat} {p₁ p₂ : SignedPerm n}
    (hfwd : ∀ v : Fin n, p₁.fwd v = p₂.fwd v)
    (hflip : ∀ v : Fin n, p₁.flip v = p₂.flip v) : p₁ = p₂ := by
  have h1 : p₁.fwd = p₂.fwd := funext hfwd
  have h2 : p₁.flip = p₂.flip := funext hflip
  have h3 : p₁.inv = p₂.inv := funext fun v => by
    have hr := p₂.right_inv v
    rw [← h1] at hr
    have hl := p₁.left_inv (p₂.inv v)
    rw [hr] at hl
    exact hl
  cases p₁
  cases p₂
  cases h1
  cases h2
  cases h3
  rfl

/-- Identity signed permutation on `Fin n`. -/
def SignedPerm.id (n : Nat) : SignedPerm n where
  fwd := fun v => v
  inv := fun v => v
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  flip := fun _ => false

/-- Composition `(p₁.comp p₂)` applying `p₂` first, then `p₁`. -/
def SignedPerm.comp {n : Nat} (p₁ p₂ : SignedPerm n) : SignedPerm n where
  fwd := fun v => p₁.fwd (p₂.fwd v)
  inv := fun v => p₂.inv (p₁.inv v)
  left_inv := fun v => by rw [p₁.left_inv, p₂.left_inv]
  right_inv := fun v => by rw [p₂.right_inv, p₁.right_inv]
  flip := fun v => xor (p₂.flip v) (p₁.flip (p₂.fwd v))

/-- Group inverse `π.invPerm` of a signed permutation `π`. -/
def SignedPerm.invPerm {n : Nat} (π : SignedPerm n) : SignedPerm n where
  fwd := π.inv
  inv := π.fwd
  left_inv := π.right_inv
  right_inv := π.left_inv
  flip := fun v => π.flip (π.inv v)

/-- Construct a pure (sign-preserving) signed permutation from a bijection on `Fin n`. -/
def SignedPerm.ofVarPerm {n : Nat} (fwd inv : Fin n → Fin n)
    (hl : ∀ v, inv (fwd v) = v) (hr : ∀ v, fwd (inv v) = v) : SignedPerm n where
  fwd := fwd
  inv := inv
  left_inv := hl
  right_inv := hr
  flip := fun _ => false

/-- Swap two variable indices `a` and `b` on `Fin n` without flipping signs. -/
def swapFin {n : Nat} (a b : Fin n) (v : Fin n) : Fin n :=
  if v = a then b else if v = b then a else v

/-- `swapFin a b` is an involution on `Fin n`. -/
theorem swapFin_invol {n : Nat} (a b v : Fin n) : swapFin a b (swapFin a b v) = v := by
  dsimp only [swapFin]
  cases h1 : decide (v = a) with
  | true =>
      have hva : v = a := of_decide_eq_true h1
      subst hva
      simp only [↓reduceIte]
      cases h2 : decide (b = v) with
      | true =>
          have hbv : b = v := of_decide_eq_true h2
          subst hbv; simp
      | false =>
          have hbv : b ≠ v := of_decide_eq_false h2
          simp [hbv]
  | false =>
      have hva : v ≠ a := of_decide_eq_false h1
      simp only [hva, ↓reduceIte]
      cases h2 : decide (v = b) with
      | true =>
          have hvb : v = b := of_decide_eq_true h2
          subst hvb; simp
      | false =>
          have hvb : v ≠ b := of_decide_eq_false h2
          simp [hva, hvb]

/-- Signed permutation swapping variables `a` and `b` with no sign flips. -/
def SignedPerm.varSwap {n : Nat} (a b : Fin n) : SignedPerm n :=
  SignedPerm.ofVarPerm (swapFin a b) (swapFin a b) (swapFin_invol a b) (swapFin_invol a b)

/-- Decidable equality check on `SignedPerm n` via exhaustive inspection of `Fin n`. -/
def SignedPerm.beq {n : Nat} (p₁ p₂ : SignedPerm n) : Bool :=
  (List.finRange n).all fun v =>
    decide (p₁.fwd v = p₂.fwd v) && decide (p₁.flip v = p₂.flip v)

/-- `SignedPerm.beq` reflects propositional equality `p₁ = p₂`. -/
theorem SignedPerm.beq_eq_true_iff {n : Nat} (p₁ p₂ : SignedPerm n) :
    p₁.beq p₂ = true ↔ p₁ = p₂ := by
  constructor
  · intro h
    dsimp only [SignedPerm.beq] at h
    have hall := List.all_eq_true.mp h
    refine SignedPerm.ext (fun v => ?_) (fun v => ?_)
    · have hv := hall v (List.mem_finRange v)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.1
    · have hv := hall v (List.mem_finRange v)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.2
  · intro h
    subst h
    dsimp only [SignedPerm.beq]
    exact List.all_eq_true.mpr fun v _ => by simp

/-- Decidable equality instance on `SignedPerm n`. -/
instance {n : Nat} : DecidableEq (SignedPerm n) := fun p₁ p₂ =>
  match h : p₁.beq p₂ with
  | true => isTrue ((SignedPerm.beq_eq_true_iff p₁ p₂).mp h)
  | false => isFalse fun heq => by
      have ht := (SignedPerm.beq_eq_true_iff p₁ p₂).mpr heq
      rw [ht] at h
      cases h

/-- Left identity law for `SignedPerm.comp`. -/
@[simp] theorem SignedPerm.id_comp {n : Nat} (π : SignedPerm n) :
    (SignedPerm.id n).comp π = π :=
  SignedPerm.ext (fun _ => rfl) (fun v => by simp [SignedPerm.comp, SignedPerm.id])

/-- Right identity law for `SignedPerm.comp`. -/
@[simp] theorem SignedPerm.comp_id {n : Nat} (π : SignedPerm n) :
    π.comp (SignedPerm.id n) = π :=
  SignedPerm.ext (fun _ => rfl) (fun v => by simp [SignedPerm.comp, SignedPerm.id])

/-- Associativity of `SignedPerm.comp`. -/
theorem SignedPerm.comp_assoc {n : Nat} (p₁ p₂ p₃ : SignedPerm n) :
    (p₁.comp p₂).comp p₃ = p₁.comp (p₂.comp p₃) :=
  SignedPerm.ext (fun _ => rfl) (fun v => by
    dsimp only [SignedPerm.comp]
    cases p₃.flip v <;> cases p₂.flip (p₃.fwd v) <;> cases p₁.flip (p₂.fwd (p₃.fwd v)) <;> rfl)

/-- Left inverse law `π.invPerm.comp π = id`. -/
@[simp] theorem SignedPerm.invPerm_comp {n : Nat} (π : SignedPerm n) :
    π.invPerm.comp π = SignedPerm.id n :=
  SignedPerm.ext (fun v => π.left_inv v) (fun v => by
    dsimp only [SignedPerm.comp, SignedPerm.invPerm, SignedPerm.id]
    rw [π.left_inv v]
    cases π.flip v <;> rfl)

/-- Right inverse law `π.comp π.invPerm = id`. -/
@[simp] theorem SignedPerm.comp_invPerm {n : Nat} (π : SignedPerm n) :
    π.comp π.invPerm = SignedPerm.id n :=
  SignedPerm.ext (fun v => π.right_inv v) (fun v => by
    dsimp only [SignedPerm.comp, SignedPerm.invPerm, SignedPerm.id]
    cases π.flip (π.inv v) <;> rfl)

/-- Involution law `π.invPerm.invPerm = π`. -/
@[simp] theorem SignedPerm.invPerm_invPerm {n : Nat} (π : SignedPerm n) :
    π.invPerm.invPerm = π :=
  SignedPerm.ext (fun _ => rfl) (fun v => by
    dsimp only [SignedPerm.invPerm]
    rw [π.left_inv v])

/-- Inverse of the identity signed permutation is the identity. -/
@[simp] theorem SignedPerm.invPerm_id (n : Nat) :
    (SignedPerm.id n).invPerm = SignedPerm.id n :=
  SignedPerm.ext (fun _ => rfl) (fun _ => rfl)

/-- Anti-homomorphism law `(p₁.comp p₂).invPerm = p₂.invPerm.comp p₁.invPerm`. -/
theorem SignedPerm.invPerm_comp_eq {n : Nat} (p₁ p₂ : SignedPerm n) :
    (p₁.comp p₂).invPerm = p₂.invPerm.comp p₁.invPerm :=
  SignedPerm.ext (fun _ => rfl) (fun v => by
    dsimp only [SignedPerm.invPerm, SignedPerm.comp]
    rw [p₂.right_inv (p₁.inv v)]
    cases p₁.flip (p₁.inv v) <;> cases p₂.flip (p₂.inv (p₁.inv v)) <;> rfl)

/-- Action of a signed permutation on a literal `⟨v, s⟩`. -/
def SignedPerm.actLit {n : Nat} (π : SignedPerm n) (l : Lit n) : Lit n :=
  ⟨π.fwd l.var, xor l.sign (π.flip l.var)⟩

/-- Identity acts trivially on literals. -/
@[simp] theorem SignedPerm.id_actLit {n : Nat} (l : Lit n) :
    (SignedPerm.id n).actLit l = l := by
  cases l with
  | mk v s =>
      dsimp only [SignedPerm.actLit, SignedPerm.id]
      cases s <;> rfl

/-- Composition acts sequentially on literals. -/
theorem SignedPerm.comp_actLit {n : Nat} (p₁ p₂ : SignedPerm n) (l : Lit n) :
    (p₁.comp p₂).actLit l = p₁.actLit (p₂.actLit l) := by
  cases l with
  | mk v s =>
      dsimp only [SignedPerm.actLit, SignedPerm.comp]
      congr 1
      cases s <;> cases p₂.flip v <;> cases p₁.flip (p₂.fwd v) <;> rfl

/-- Inverse action cancels forward action on literals. -/
@[simp] theorem SignedPerm.invPerm_actLit {n : Nat} (π : SignedPerm n) (l : Lit n) :
    π.invPerm.actLit (π.actLit l) = l := by
  rw [← SignedPerm.comp_actLit, SignedPerm.invPerm_comp, SignedPerm.id_actLit]

/-- Forward action cancels inverse action on literals. -/
@[simp] theorem SignedPerm.actLit_invPerm {n : Nat} (π : SignedPerm n) (l : Lit n) :
    π.actLit (π.invPerm.actLit l) = l := by
  rw [← SignedPerm.comp_actLit, SignedPerm.comp_invPerm, SignedPerm.id_actLit]

/-- `π.actLit` is injective on `Lit n`. -/
theorem SignedPerm.actLit_injective {n : Nat} (π : SignedPerm n) {l₁ l₂ : Lit n}
    (h : π.actLit l₁ = π.actLit l₂) : l₁ = l₂ := by
  have := congrArg π.invPerm.actLit h
  simpa only [SignedPerm.invPerm_actLit] using this

/-- `π.actLit` commutes with literal negation `negLit`. -/
theorem SignedPerm.actLit_negLit {n : Nat} (π : SignedPerm n) (l : Lit n) :
    π.actLit (negLit l) = negLit (π.actLit l) := by
  cases l with
  | mk v s =>
      dsimp only [SignedPerm.actLit, negLit]
      congr 1
      cases s <;> cases π.flip v <;> rfl

/-- Action of a signed permutation on a total assignment `α : Assignment n`, defined so that
`(π.actLit l).eval (π.actAssign α) = l.eval α`. -/
def SignedPerm.actAssign {n : Nat} (π : SignedPerm n) (α : Assignment n) : Assignment n :=
  fun v => xor (α (π.inv v)) (π.flip (π.inv v))

/-- Exact literal-evaluation transport: `(π.actLit l).eval α = l.eval (π.invPerm.actAssign α)`. -/
theorem SignedPerm.actLit_eval {n : Nat} (π : SignedPerm n) (l : Lit n) (α : Assignment n) :
    (π.actLit l).eval α = l.eval (π.invPerm.actAssign α) := by
  cases l with
  | mk v s =>
      dsimp only [SignedPerm.actLit, Lit.eval, SignedPerm.actAssign, SignedPerm.invPerm]
      rw [π.left_inv v]
      cases α (π.fwd v) <;> cases s <;> cases π.flip v <;> rfl

/-- Forward literal-evaluation transport: `(π.actLit l).eval (π.actAssign α) = l.eval α`. -/
theorem SignedPerm.actLit_eval_actAssign {n : Nat} (π : SignedPerm n) (l : Lit n)
    (α : Assignment n) : (π.actLit l).eval (π.actAssign α) = l.eval α := by
  cases l with
  | mk v s =>
      dsimp only [SignedPerm.actLit, Lit.eval, SignedPerm.actAssign]
      rw [π.left_inv v]
      cases α v <;> cases s <;> cases π.flip v <;> rfl

/-- Action of a signed permutation on a clause (elementwise on literals). -/
def SignedPerm.actClause {n : Nat} (π : SignedPerm n) (c : Clause n) : Clause n :=
  c.map π.actLit

/-- Identity acts trivially on clauses. -/
@[simp] theorem SignedPerm.id_actClause {n : Nat} (c : Clause n) :
    (SignedPerm.id n).actClause c = c := by
  dsimp only [SignedPerm.actClause]
  induction c with
  | nil => rfl
  | cons l ls ih => simp [ih]

/-- Composition acts sequentially on clauses. -/
theorem SignedPerm.comp_actClause {n : Nat} (p₁ p₂ : SignedPerm n) (c : Clause n) :
    (p₁.comp p₂).actClause c = p₁.actClause (p₂.actClause c) := by
  dsimp only [SignedPerm.actClause]
  rw [List.map_map]
  exact List.map_congr_left fun l _ => SignedPerm.comp_actLit p₁ p₂ l

/-- Inverse action cancels forward action on clauses. -/
@[simp] theorem SignedPerm.invPerm_actClause {n : Nat} (π : SignedPerm n) (c : Clause n) :
    π.invPerm.actClause (π.actClause c) = c := by
  rw [← SignedPerm.comp_actClause, SignedPerm.invPerm_comp, SignedPerm.id_actClause]

/-- Forward action cancels inverse action on clauses. -/
@[simp] theorem SignedPerm.actClause_invPerm {n : Nat} (π : SignedPerm n) (c : Clause n) :
    π.actClause (π.invPerm.actClause c) = c := by
  rw [← SignedPerm.comp_actClause, SignedPerm.comp_invPerm, SignedPerm.id_actClause]

/-- Acting on the empty clause yields the empty clause. -/
@[simp] theorem SignedPerm.actClause_nil {n : Nat} (π : SignedPerm n) :
    π.actClause [] = [] := rfl

/-- Membership characterization for `π.actClause c`. -/
theorem SignedPerm.mem_actClause_iff {n : Nat} (π : SignedPerm n) {c : Clause n} {l : Lit n} :
    l ∈ π.actClause c ↔ π.invPerm.actLit l ∈ c := by
  dsimp only [SignedPerm.actClause]
  constructor
  · intro h
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp h
    simpa only [SignedPerm.invPerm_actLit] using hl₀
  · intro h
    exact List.mem_map.mpr ⟨π.invPerm.actLit l, h, π.actLit_invPerm l⟩

/-- Exact clause-evaluation transport: `(π.actClause c).eval α = c.eval (π.invPerm.actAssign α)`. -/
theorem SignedPerm.actClause_eval {n : Nat} (π : SignedPerm n) (c : Clause n) (α : Assignment n) :
    (π.actClause c).eval α = c.eval (π.invPerm.actAssign α) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [SignedPerm.actClause, List.map_cons, Clause.eval_cons] at ih ⊢
      rw [SignedPerm.actLit_eval, ih]

/-- Forward clause-evaluation transport. -/
theorem SignedPerm.actClause_eval_actAssign {n : Nat} (π : SignedPerm n) (c : Clause n)
    (α : Assignment n) : (π.actClause c).eval (π.actAssign α) = c.eval α := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [SignedPerm.actClause, List.map_cons, Clause.eval_cons] at ih ⊢
      rw [SignedPerm.actLit_eval_actAssign, ih]

/-- Acting on a clause preserves `clauseWidth` (number of distinct literals). -/
theorem SignedPerm.clauseWidth_actClause {n : Nat} (π : SignedPerm n) (c : Clause n) :
    clauseWidth (π.actClause c) = clauseWidth c := by
  apply Nat.le_antisymm
  · have hsub : ∀ l ∈ π.actClause c, l ∈ (dedupLits c).map π.actLit := fun l hl => by
      obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
      exact List.mem_map.mpr ⟨l₀, (mem_dedupLits).mpr hl₀, rfl⟩
    have hle : clauseWidth (π.actClause c) ≤ ((dedupLits c).map π.actLit).length := by
      have hsub2 : ∀ x ∈ dedupLits (π.actClause c), x ∈ (dedupLits c).map π.actLit :=
        fun x hx => hsub x ((mem_dedupLits).mp hx)
      exact nodup_length_le_of_subset _ _ (nodup_dedupLits _) hsub2
    simpa only [List.length_map, clauseWidth] using hle
  · have hsub : ∀ l ∈ c, l ∈ (dedupLits (π.actClause c)).map π.invPerm.actLit := fun l hl => by
      refine List.mem_map.mpr ⟨π.actLit l, ?_, π.invPerm_actLit l⟩
      exact (mem_dedupLits).mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
    have hle : clauseWidth c ≤ ((dedupLits (π.actClause c)).map π.invPerm.actLit).length := by
      have hsub2 : ∀ x ∈ dedupLits c, x ∈ (dedupLits (π.actClause c)).map π.invPerm.actLit :=
        fun x hx => hsub x ((mem_dedupLits).mp hx)
      exact nodup_length_le_of_subset _ _ (nodup_dedupLits _) hsub2
    simpa only [List.length_map, clauseWidth] using hle

/-- Action of a signed permutation on a CNF (elementwise on clauses). -/
def SignedPerm.actCNF {n : Nat} (π : SignedPerm n) (F : CNF n) : CNF n :=
  F.map π.actClause

/-- Exact CNF-evaluation transport. -/
theorem SignedPerm.actCNF_eval {n : Nat} (π : SignedPerm n) (F : CNF n) (α : Assignment n) :
    (π.actCNF F).eval α = F.eval (π.invPerm.actAssign α) := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      simp only [SignedPerm.actCNF, List.map_cons, CNF.eval, List.all_cons] at ih ⊢
      rw [SignedPerm.actClause_eval, ih]

/-! ## Section 2: Clause Equivalence, Global & Local CNF Automorphisms, and Rigidity -/

/-- Literal-set equivalence of two clauses (`c₁` and `c₂` contain the exact same literals). -/
def ClauseEquiv {n : Nat} (c₁ c₂ : Clause n) : Prop :=
  ∀ l : Lit n, l ∈ c₁ ↔ l ∈ c₂

/-- Decidable check for `ClauseEquiv c₁ c₂`. -/
def clauseEquivBool {n : Nat} (c₁ c₂ : Clause n) : Bool :=
  c₁.all (fun l => decide (l ∈ c₂)) && c₂.all (fun l => decide (l ∈ c₁))

/-- `clauseEquivBool` reflects `ClauseEquiv`. -/
theorem clauseEquivBool_eq_true_iff {n : Nat} (c₁ c₂ : Clause n) :
    clauseEquivBool c₁ c₂ = true ↔ ClauseEquiv c₁ c₂ := by
  dsimp only [clauseEquivBool, ClauseEquiv]
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩ l
    exact ⟨fun hl => decide_eq_true_eq.mp (h1 l hl), fun hl => decide_eq_true_eq.mp (h2 l hl)⟩
  · intro h
    exact ⟨fun l hl => decide_eq_true ((h l).mp hl), fun l hl => decide_eq_true ((h l).mpr hl)⟩

/-- Reflexivity of `ClauseEquiv`. -/
theorem ClauseEquiv.refl {n : Nat} (c : Clause n) : ClauseEquiv c c :=
  fun _ => Iff.rfl

/-- Symmetry of `ClauseEquiv`. -/
theorem ClauseEquiv.symm {n : Nat} {c₁ c₂ : Clause n} (h : ClauseEquiv c₁ c₂) :
    ClauseEquiv c₂ c₁ :=
  fun l => (h l).symm

/-- Transitivity of `ClauseEquiv`. -/
theorem ClauseEquiv.trans {n : Nat} {c₁ c₂ c₃ : Clause n}
    (h₁ : ClauseEquiv c₁ c₂) (h₂ : ClauseEquiv c₂ c₃) : ClauseEquiv c₁ c₃ :=
  fun l => (h₁ l).trans (h₂ l)

/-- Equivalent clauses evaluate identically under every assignment. -/
theorem ClauseEquiv.eval_eq {n : Nat} {c₁ c₂ : Clause n} (h : ClauseEquiv c₁ c₂)
    (α : Assignment n) : c₁.eval α = c₂.eval α := by
  cases h1 : c₁.eval α with
  | true =>
      obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff c₁ α).mp h1
      exact ((Clause.eval_eq_true_iff c₂ α).mpr ⟨l, (h l).mp hl, hle⟩).symm
  | false =>
      cases h2 : c₂.eval α with
      | false => rfl
      | true =>
          obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff c₂ α).mp h2
          have ht := (Clause.eval_eq_true_iff c₁ α).mpr ⟨l, (h l).mpr hl, hle⟩
          rw [h1] at ht; cases ht

/-- Equivalent clauses have equal `clauseWidth`. -/
theorem ClauseEquiv.clauseWidth_eq {n : Nat} {c₁ c₂ : Clause n} (h : ClauseEquiv c₁ c₂) :
    clauseWidth c₁ = clauseWidth c₂ :=
  Nat.le_antisymm
    (clauseWidth_subset_le fun l hl => (h l).mp hl)
    (clauseWidth_subset_le fun l hl => (h l).mpr hl)

/-- `SignedPerm.actClause` preserves `ClauseEquiv`. -/
theorem SignedPerm.actClause_congr {n : Nat} (π : SignedPerm n) {c₁ c₂ : Clause n}
    (h : ClauseEquiv c₁ c₂) : ClauseEquiv (π.actClause c₁) (π.actClause c₂) := fun l => by
  rw [SignedPerm.mem_actClause_iff, SignedPerm.mem_actClause_iff]
  exact h (π.invPerm.actLit l)

/-- Global CNF automorphism predicate `IsCNFAutomorphism F π`: both `π` and `π⁻¹` preserve the
clause set of `F` modulo literal-set equivalence `ClauseEquiv`. -/
def IsCNFAutomorphism {n : Nat} (F : CNF n) (π : SignedPerm n) : Prop :=
  (∀ c ∈ F, ∃ c' ∈ F, ClauseEquiv (π.actClause c) c') ∧
  (∀ c ∈ F, ∃ c' ∈ F, ClauseEquiv (π.invPerm.actClause c) c')

/-- Decidable check for `IsCNFAutomorphism F π`. -/
def isCNFAutBool {n : Nat} (F : CNF n) (π : SignedPerm n) : Bool :=
  F.all (fun c => F.any (fun c' => clauseEquivBool (π.actClause c) c')) &&
  F.all (fun c => F.any (fun c' => clauseEquivBool (π.invPerm.actClause c) c'))

/-- `isCNFAutBool` reflects `IsCNFAutomorphism`. -/
theorem isCNFAutBool_eq_true_iff {n : Nat} (F : CNF n) (π : SignedPerm n) :
    isCNFAutBool F π = true ↔ IsCNFAutomorphism F π := by
  dsimp only [isCNFAutBool, IsCNFAutomorphism]
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨c', hc', heq⟩ := List.any_eq_true.mp (h1 c hc)
      exact ⟨c', hc', (clauseEquivBool_eq_true_iff _ _).mp heq⟩
    · obtain ⟨c', hc', heq⟩ := List.any_eq_true.mp (h2 c hc)
      exact ⟨c', hc', (clauseEquivBool_eq_true_iff _ _).mp heq⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨c', hc', heq⟩ := h1 c hc
      exact List.any_eq_true.mpr ⟨c', hc', (clauseEquivBool_eq_true_iff _ _).mpr heq⟩
    · obtain ⟨c', hc', heq⟩ := h2 c hc
      exact List.any_eq_true.mpr ⟨c', hc', (clauseEquivBool_eq_true_iff _ _).mpr heq⟩

/-- The identity permutation is always an automorphism of `F`. -/
theorem isCNFAutomorphism_id {n : Nat} (F : CNF n) : IsCNFAutomorphism F (SignedPerm.id n) :=
  ⟨fun c hc => ⟨c, hc, by rw [SignedPerm.id_actClause]; exact ClauseEquiv.refl c⟩,
   fun c hc => ⟨c, hc, by rw [SignedPerm.invPerm_id, SignedPerm.id_actClause]; exact ClauseEquiv.refl c⟩⟩

/-- Automorphisms of `F` are closed under inversion. -/
theorem IsCNFAutomorphism.invPerm {n : Nat} {F : CNF n} {π : SignedPerm n}
    (h : IsCNFAutomorphism F π) : IsCNFAutomorphism F π.invPerm :=
  ⟨h.2, by simpa only [SignedPerm.invPerm_invPerm] using h.1⟩

/-- Automorphisms of `F` are closed under composition. -/
theorem IsCNFAutomorphism.comp {n : Nat} {F : CNF n} {p₁ p₂ : SignedPerm n}
    (h₁ : IsCNFAutomorphism F p₁) (h₂ : IsCNFAutomorphism F p₂) :
    IsCNFAutomorphism F (p₁.comp p₂) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨c₁, hc₁, heq₁⟩ := h₂.1 c hc
    obtain ⟨c₂, hc₂, heq₂⟩ := h₁.1 c₁ hc₁
    refine ⟨c₂, hc₂, ?_⟩
    rw [SignedPerm.comp_actClause]
    exact (p₁.actClause_congr heq₁).trans heq₂
  · rw [SignedPerm.invPerm_comp_eq]
    obtain ⟨c₁, hc₁, heq₁⟩ := h₁.2 c hc
    obtain ⟨c₂, hc₂, heq₂⟩ := h₂.2 c₁ hc₁
    refine ⟨c₂, hc₂, ?_⟩
    rw [SignedPerm.comp_actClause]
    exact (p₂.invPerm.actClause_congr heq₁).trans heq₂

/-- If `π ∈ Aut(F)` and `α` satisfies `F`, then `π⁻¹ · α` also satisfies `F`. -/
theorem IsCNFAutomorphism.preserves_eval {n : Nat} {F : CNF n} {π : SignedPerm n}
    (hπ : IsCNFAutomorphism F π) {α : Assignment n} (hF : F.eval α = true) :
    F.eval (π.invPerm.actAssign α) = true := by
  rw [CNF.eval_eq_true_iff] at hF ⊢
  intro c hc
  obtain ⟨c', hc', heq⟩ := hπ.1 c hc
  rw [← SignedPerm.actClause_eval, heq.eval_eq α]
  exact hF c' hc'

/-- Bundled global CNF automorphism `π ∈ Aut(F)`. -/
structure CNFAutomorphism {n : Nat} (F : CNF n) where
  perm : SignedPerm n
  isAut : IsCNFAutomorphism F perm

/-- Identity element of `CNFAutomorphism F`. -/
def CNFAutomorphism.id {n : Nat} (F : CNF n) : CNFAutomorphism F :=
  ⟨SignedPerm.id n, isCNFAutomorphism_id F⟩

/-- Composition in the automorphism group `CNFAutomorphism F`. -/
def CNFAutomorphism.comp {n : Nat} {F : CNF n} (a b : CNFAutomorphism F) : CNFAutomorphism F :=
  ⟨a.perm.comp b.perm, a.isAut.comp b.isAut⟩

/-- Inverse in the automorphism group `CNFAutomorphism F`. -/
def CNFAutomorphism.inv {n : Nat} {F : CNF n} (a : CNFAutomorphism F) : CNFAutomorphism F :=
  ⟨a.perm.invPerm, a.isAut.invPerm⟩

/-- Local symmetry predicate `IsLocalSymmetry F ctx π`: relative to a base formula `F` and a local
derived clause context `ctx`, `π` preserves the base formula `F` (`IsCNFAutomorphism F π`) and maps
every clause in `ctx` to a clause semantically implied by `F`. -/
def IsLocalSymmetry {n : Nat} (F ctx : CNF n) (π : SignedPerm n) : Prop :=
  IsCNFAutomorphism F π ∧
  ∀ c ∈ ctx, ∀ α : Assignment n, F.eval α = true → (π.actClause c).eval α = true

/-- Every global automorphism `π ∈ Aut(F)` induces a local symmetry on any `F`-implied context `ctx`. -/
theorem isLocalSymmetry_of_aut {n : Nat} {F ctx : CNF n} {π : SignedPerm n}
    (hπ : IsCNFAutomorphism F π)
    (hctx : ∀ c ∈ ctx, ∀ α : Assignment n, F.eval α = true → c.eval α = true) :
    IsLocalSymmetry F ctx π :=
  ⟨hπ, fun c hc α hF => by
    rw [SignedPerm.actClause_eval]
    exact hctx c hc (π.invPerm.actAssign α) (hπ.preserves_eval hF)⟩

/-- Strict rigidity of a CNF: its global automorphism group is trivial (`Aut(F) = {id}`). -/
def IsRigidCNF {n : Nat} (F : CNF n) : Prop :=
  ∀ π : SignedPerm n, IsCNFAutomorphism F π → π = SignedPerm.id n

/-! ## Section 3: Symmetry-Augmented Resolution (`Sym-Res` & `Sym-Tree-Res`) -/

/-- A single step in a Symmetry-Augmented DAG Resolution (`Sym-Res`) derivation over `n` variables. -/
inductive SymResStep (n : Nat) where
  | axiomClause (c : Clause n)
  | weaken (idx : Nat) (c : Clause n)
  | resolve (v : Fin n) (iL iR : Nat) (c : Clause n)
  | sym (idx : Nat) (π : SignedPerm n) (c : Clause n)

/-- Extract the clause derived by a `SymResStep`. -/
def SymResStep.clause {n : Nat} : SymResStep n → Clause n
  | .axiomClause c => c
  | .weaken _ c => c
  | .resolve _ _ _ c => c
  | .sym _ _ c => c

/-- Check validity of a single `SymResStep` relative to `cnf` and previously derived clauses `prev`. -/
def SymResStep.isValid {n : Nat} (cnf : CNF n) (prev : List (Clause n)) : SymResStep n → Bool
  | .axiomClause c => decide (c ∈ cnf)
  | .weaken idx c =>
      match prev[idx]? with
      | none => false
      | some c₀ => c₀.all (fun lt => decide (lt ∈ c))
  | .resolve v iL iR c =>
      match prev[iL]?, prev[iR]? with
      | some cL, some cR =>
          decide (⟨v, true⟩ ∈ cL) && decide (⟨v, false⟩ ∈ cR) &&
          cL.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
          cR.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))
      | _, _ => false
  | .sym idx π c =>
      isCNFAutBool cnf π &&
      match prev[idx]? with
      | none => false
      | some c₀ => clauseEquivBool (π.actClause c₀) c

/-- Check sequential validity of a list of `SymResStep`s. -/
def symStepsValid {n : Nat} (cnf : CNF n) : List (Clause n) → List (SymResStep n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid cnf prev && symStepsValid cnf (prev ++ [s.clause]) ss

/-- Valid Symmetry-Augmented DAG Resolution (`Sym-Res`) refutation deriving `[]` from `cnf`. -/
structure SymResProof {n : Nat} (cnf : CNF n) where
  steps : List (SymResStep n)
  valid : symStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_nil : (steps.getLast nonempty).clause = []

/-- Proof size (`π.steps.length`) of a `SymResProof`. -/
def SymResProof.size {n : Nat} {cnf : CNF n} (π : SymResProof cnf) : Nat :=
  π.steps.length

/-- Maximum `clauseWidth` attained across a list of `SymResStep`s. -/
def symStepsWidth {n : Nat} (steps : List (SymResStep n)) : Nat :=
  steps.foldl (fun m s => max m (clauseWidth s.clause)) 0

/-- Proof width (`symStepsWidth π.steps`) of a `SymResProof`. -/
def SymResProof.width {n : Nat} {cnf : CNF n} (π : SymResProof cnf) : Nat :=
  symStepsWidth π.steps

/-- Every step's clause width is bounded by `symStepsWidth steps`. -/
theorem clauseWidth_le_symStepsWidth {n : Nat} {steps : List (SymResStep n)} {s : SymResStep n}
    (hs : s ∈ steps) : clauseWidth s.clause ≤ symStepsWidth steps := by
  suffices h : ∀ (ss : List (SymResStep n)) (init : Nat),
      (∀ x ∈ ss, clauseWidth x.clause ≤ ss.foldl (fun m d => max m (clauseWidth d.clause)) init) ∧
      init ≤ ss.foldl (fun m d => max m (clauseWidth d.clause)) init from
    (h steps 0).1 s hs
  intro ss
  induction ss with
  | nil => intro init; exact ⟨fun _ hx => False.elim (by cases hx), Nat.le_refl init⟩
  | cons d ds ih =>
      intro init
      have hrec := ih (max init (clauseWidth d.clause))
      refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) hrec.2⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) hrec.2
      · exact hrec.1 x hmem

/-- Upper bound on `symStepsWidth` from a uniform per-step width bound. -/
theorem symStepsWidth_le_of_all {n : Nat} {steps : List (SymResStep n)} {w : Nat}
    (h : ∀ s ∈ steps, clauseWidth s.clause ≤ w) : symStepsWidth steps ≤ w := by
  suffices hgen : ∀ (ss : List (SymResStep n)) (init : Nat),
      init ≤ w → (∀ x ∈ ss, clauseWidth x.clause ≤ w) →
      ss.foldl (fun m d => max m (clauseWidth d.clause)) init ≤ w from
    hgen steps 0 (Nat.zero_le w) h
  intro ss
  induction ss with
  | nil => intro init hi _; exact hi
  | cons d ds ih =>
      intro init hi hcs
      apply ih (max init (clauseWidth d.clause))
      · exact Nat.max_le.mpr ⟨hi, hcs d List.mem_cons_self⟩
      · exact fun x hx => hcs x (List.mem_cons_of_mem _ hx)

/-- Every `SymResProof` has at least one step. -/
theorem SymResProof.one_le_size {n : Nat} {cnf : CNF n} (π : SymResProof cnf) : 1 ≤ π.size :=
  List.length_pos_of_ne_nil π.nonempty

private theorem symStep_sound_eval {n : Nat} {cnf : CNF n} {prev : List (Clause n)}
    {s : SymResStep n} (hval : s.isValid cnf prev = true)
    (hprev : ∀ c ∈ prev, ∀ α : Assignment n, cnf.eval α = true → c.eval α = true) :
    ∀ α : Assignment n, cnf.eval α = true → s.clause.eval α = true := by
  intro α hcnf
  cases s with
  | axiomClause c =>
      dsimp only [SymResStep.isValid, SymResStep.clause] at hval ⊢
      exact (CNF.eval_eq_true_iff cnf α).mp hcnf c (decide_eq_true_eq.mp hval)
  | weaken idx c =>
      dsimp only [SymResStep.isValid, SymResStep.clause] at hval ⊢
      cases hget : prev[idx]? with
      | none => rw [hget] at hval; cases hval
      | some c₀ =>
          rw [hget] at hval
          have hc₀_mem : c₀ ∈ prev := List.mem_of_getElem? hget
          have hc₀_eval : c₀.eval α = true := hprev c₀ hc₀_mem α hcnf
          obtain ⟨lt, hlt, hlt_eval⟩ := (Clause.eval_eq_true_iff c₀ α).mp hc₀_eval
          have hsub := decide_eq_true_eq.mp (List.all_eq_true.mp hval lt hlt)
          exact (Clause.eval_eq_true_iff c α).mpr ⟨lt, hsub, hlt_eval⟩
  | resolve v iL iR c =>
      dsimp only [SymResStep.isValid, SymResStep.clause] at hval ⊢
      cases hL : prev[iL]? with
      | none => rw [hL] at hval; cases hval
      | some cL =>
          cases hR : prev[iR]? with
          | none => rw [hL, hR] at hval; cases hval
          | some cR =>
              rw [hL, hR] at hval
              simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                decide_eq_true_eq] at hval
              have hcL_eval := hprev cL (List.mem_of_getElem? hL) α hcnf
              have hcR_eval := hprev cR (List.mem_of_getElem? hR) α hcnf
              cases hav : α v with
              | true =>
                  obtain ⟨lt, hlt, hlt_eval⟩ := (Clause.eval_eq_true_iff cR α).mp hcR_eval
                  rcases hval.2 lt hlt with rfl | hmem
                  · dsimp only [Lit.eval] at hlt_eval; rw [hav] at hlt_eval; cases hlt_eval
                  · exact (Clause.eval_eq_true_iff c α).mpr ⟨lt, hmem, hlt_eval⟩
              | false =>
                  obtain ⟨lt, hlt, hlt_eval⟩ := (Clause.eval_eq_true_iff cL α).mp hcL_eval
                  rcases hval.1.2 lt hlt with rfl | hmem
                  · dsimp only [Lit.eval] at hlt_eval; rw [hav] at hlt_eval; cases hlt_eval
                  · exact (Clause.eval_eq_true_iff c α).mpr ⟨lt, hmem, hlt_eval⟩
  | sym idx π c =>
      dsimp only [SymResStep.isValid, SymResStep.clause] at hval ⊢
      rw [Bool.and_eq_true] at hval
      have haut : IsCNFAutomorphism cnf π := (isCNFAutBool_eq_true_iff cnf π).mp hval.1
      cases hget : prev[idx]? with
      | none => rw [hget] at hval; cases hval.2
      | some c₀ =>
          rw [hget] at hval
          have heq : ClauseEquiv (π.actClause c₀) c :=
            (clauseEquivBool_eq_true_iff (π.actClause c₀) c).mp hval.2
          have hc₀_mem : c₀ ∈ prev := List.mem_of_getElem? hget
          have htrans := hprev c₀ hc₀_mem (π.invPerm.actAssign α) (haut.preserves_eval hcnf)
          rw [← heq.eval_eq α, SignedPerm.actClause_eval]
          exact htrans

/-- Choice-free induction step for `symStepsValid` semantic soundness. -/
theorem symStepsValid_sound_eval {n : Nat} {cnf : CNF n} {steps : List (SymResStep n)}
    {prev : List (Clause n)} (hval : symStepsValid cnf prev steps = true)
    (hprev : ∀ c ∈ prev, ∀ α : Assignment n, cnf.eval α = true → c.eval α = true) :
    ∀ s ∈ steps, ∀ α : Assignment n, cnf.eval α = true → s.clause.eval α = true := by
  induction steps generalizing prev with
  | nil => intro _ hs; cases hs
  | cons s ss ih =>
      dsimp only [symStepsValid] at hval
      rw [Bool.and_eq_true] at hval
      have hs_ok := symStep_sound_eval hval.1 hprev
      have hprev' : ∀ c ∈ prev ++ [s.clause], ∀ α : Assignment n,
          cnf.eval α = true → c.eval α = true := fun c hc α hcnf => by
        rcases List.mem_append.mp hc with h | h
        · exact hprev c h α hcnf
        · rw [List.mem_singleton.mp h]; exact hs_ok α hcnf
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hs_ok
      · exact ih hval.2 hprev' x hmem

/-- **Choice-Free Semantic Soundness of `Sym-Res` (`symRes_sound`):**
Every valid `SymResProof cnf` implies `cnf.Unsatisfiable` via assignment transport along
automorphisms in `Aut(cnf)`. -/
theorem symRes_sound {n : Nat} {cnf : CNF n} (π : SymResProof cnf) : cnf.Unsatisfiable := by
  intro α
  cases hev : cnf.eval α with
  | false => rfl
  | true =>
      have hlast_mem : π.steps.getLast π.nonempty ∈ π.steps := List.getLast_mem π.nonempty
      have hlast_eval := symStepsValid_sound_eval π.valid (fun _ h => by cases h)
        (π.steps.getLast π.nonempty) hlast_mem α hev
      rw [π.last_nil, Clause.eval_nil] at hlast_eval
      cases hlast_eval

/-- `Sym-Res` packaged as a `CNFProofSystem` (size = number of proof lines). -/
def symResSystem : CNFProofSystem where
  Proof := fun cnf => SymResProof cnf
  size := fun π => π.size
  sound := fun π => symRes_sound π

/-- Lift a `DAGResStep` directly into a `SymResStep`. -/
def dagStepToSymStep {n : Nat} : DAGResStep n → SymResStep n
  | .axiomClause c => .axiomClause c
  | .weaken idx c => .weaken idx c
  | .resolve v iL iR c => .resolve v iL iR c

private theorem dagStepToSymStep_clause {n : Nat} (s : DAGResStep n) :
    (dagStepToSymStep s).clause = s.clause := by
  cases s <;> rfl

private theorem dagStepToSymStep_isValid {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (s : DAGResStep n) : (dagStepToSymStep s).isValid cnf prev = s.isValid cnf prev := by
  cases s <;> rfl

private theorem dagStepsValid_to_sym {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (ss : List (DAGResStep n)) (h : dagStepsValid cnf prev ss = true) :
    symStepsValid cnf prev (ss.map dagStepToSymStep) = true := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      dsimp only [dagStepsValid] at h
      rw [Bool.and_eq_true] at h
      simp only [List.map_cons, symStepsValid]
      rw [dagStepToSymStep_isValid, dagStepToSymStep_clause, h.1, Bool.true_and]
      exact ih (prev ++ [s.clause]) h.2

/-- Exact embedding of any `DAGResProof cnf` into a `SymResProof cnf` of identical size and width. -/
def dagResToSymRes {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : SymResProof cnf where
  steps := π.steps.map dagStepToSymStep
  valid := dagStepsValid_to_sym cnf [] π.steps π.valid
  nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  last_nil := by
    rw [List.getLast_map, dagStepToSymStep_clause, π.last_nil]

/-- `dagResToSymRes` preserves proof size and width identically. -/
theorem dagResToSymRes_size_and_width {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    (dagResToSymRes π).size = π.size ∧ (dagResToSymRes π).width = π.width := by
  refine ⟨List.length_map .., ?_⟩
  dsimp only [SymResProof.width, symStepsWidth, DAGResProof.width, dagStepsWidth, dagResToSymRes]
  suffices h : ∀ (ss : List (DAGResStep n)) (init : Nat),
      (ss.map dagStepToSymStep).foldl (fun m s => max m (clauseWidth s.clause)) init =
      ss.foldl (fun m s => max m (clauseWidth s.clause)) init from h π.steps 0
  intro ss
  induction ss with
  | nil => intro _; rfl
  | cons s ss ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons]
      rw [dagStepToSymStep_clause]
      exact ih _

/-- **`Sym-Res` `p`-simulates `DAGRes` (`dagRes_le_symRes`)** with zero overhead (`c = 1, k = 1`). -/
theorem dagRes_le_symRes : PSimulates symResSystem dagResSystem := by
  refine ⟨1, 1, fun {n cnf} π => ⟨dagResToSymRes π, ?_⟩⟩
  change (dagResToSymRes π).size ≤ 1 * (π.size + cnfSize cnf + n + 2) ^ 1
  rw [(dagResToSymRes_size_and_width π).1, Nat.pow_one, Nat.one_mul]
  omega

/-- Tree-like Symmetry-Augmented Resolution derivation tree (`Sym-Tree-Res`). -/
inductive SymTreeResTree (n : Nat) where
  | leaf (c : Clause n)
  | weaken (t : SymTreeResTree n) (c : Clause n)
  | resolve (v : Fin n) (tL tR : SymTreeResTree n) (c : Clause n)
  | sym (π : SignedPerm n) (t : SymTreeResTree n) (c : Clause n)

/-- Root clause derived by a `SymTreeResTree`. -/
def SymTreeResTree.clause {n : Nat} : SymTreeResTree n → Clause n
  | .leaf c => c
  | .weaken _ c => c
  | .resolve _ _ _ c => c
  | .sym _ _ c => c

/-- Node count of a `SymTreeResTree`. -/
def SymTreeResTree.size {n : Nat} : SymTreeResTree n → Nat
  | .leaf _ => 1
  | .weaken t _ => t.size + 1
  | .resolve _ tL tR _ => tL.size + tR.size + 1
  | .sym _ t _ => t.size + 1

/-- Validity checker for a `SymTreeResTree` relative to `cnf`. -/
def SymTreeResTree.isValid {n : Nat} (cnf : CNF n) : SymTreeResTree n → Bool
  | .leaf c => decide (c ∈ cnf)
  | .weaken t c => t.isValid cnf && t.clause.all (fun lt => decide (lt ∈ c))
  | .resolve v tL tR c =>
      tL.isValid cnf && tR.isValid cnf &&
      decide (⟨v, true⟩ ∈ tL.clause) && decide (⟨v, false⟩ ∈ tR.clause) &&
      tL.clause.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
      tR.clause.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))
  | .sym π t c =>
      t.isValid cnf && isCNFAutBool cnf π && clauseEquivBool (π.actClause t.clause) c

/-- Valid Symmetry-Augmented Tree Resolution (`Sym-Tree-Res`) refutation of `cnf`. -/
structure SymTreeResProof {n : Nat} (cnf : CNF n) where
  tree : SymTreeResTree n
  valid : tree.isValid cnf = true
  root_nil : tree.clause = []

/-- Choice-free semantic soundness of `SymTreeResTree`. -/
theorem symTreeResTree_sound {n : Nat} {cnf : CNF n} :
    ∀ t : SymTreeResTree n, t.isValid cnf = true →
      ∀ α : Assignment n, cnf.eval α = true → t.clause.eval α = true
  | .leaf c, hval, α, hcnf => by
      dsimp only [SymTreeResTree.isValid, SymTreeResTree.clause] at hval ⊢
      exact (CNF.eval_eq_true_iff cnf α).mp hcnf c (decide_eq_true_eq.mp hval)
  | .weaken t c, hval, α, hcnf => by
      dsimp only [SymTreeResTree.isValid, SymTreeResTree.clause] at hval ⊢
      rw [Bool.and_eq_true, List.all_eq_true] at hval
      have ht := symTreeResTree_sound t hval.1 α hcnf
      obtain ⟨lt, hlt, hlt_eval⟩ := (Clause.eval_eq_true_iff t.clause α).mp ht
      exact (Clause.eval_eq_true_iff c α).mpr ⟨lt, decide_eq_true_eq.mp (hval.2 lt hlt), hlt_eval⟩
  | .resolve v tL tR c, hval, α, hcnf => by
      dsimp only [SymTreeResTree.isValid, SymTreeResTree.clause] at hval ⊢
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hval
      have hL := symTreeResTree_sound tL hval.1.1.1.1.1 α hcnf
      have hR := symTreeResTree_sound tR hval.1.1.1.1.2 α hcnf
      cases hav : α v with
      | true =>
          obtain ⟨lt, hlt, hlt_eval⟩ := (Clause.eval_eq_true_iff tR.clause α).mp hR
          rcases hval.2 lt hlt with rfl | hmem
          · dsimp only [Lit.eval] at hlt_eval; rw [hav] at hlt_eval; cases hlt_eval
          · exact (Clause.eval_eq_true_iff c α).mpr ⟨lt, hmem, hlt_eval⟩
      | false =>
          obtain ⟨lt, hlt, hlt_eval⟩ := (Clause.eval_eq_true_iff tL.clause α).mp hL
          rcases hval.1.2 lt hlt with rfl | hmem
          · dsimp only [Lit.eval] at hlt_eval; rw [hav] at hlt_eval; cases hlt_eval
          · exact (Clause.eval_eq_true_iff c α).mpr ⟨lt, hmem, hlt_eval⟩
  | .sym π t c, hval, α, hcnf => by
      dsimp only [SymTreeResTree.isValid, SymTreeResTree.clause] at hval ⊢
      simp only [Bool.and_eq_true] at hval
      have haut : IsCNFAutomorphism cnf π := (isCNFAutBool_eq_true_iff cnf π).mp hval.1.2
      have heq : ClauseEquiv (π.actClause t.clause) c :=
        (clauseEquivBool_eq_true_iff _ _).mp hval.2
      have ht := symTreeResTree_sound t hval.1.1 (π.invPerm.actAssign α) (haut.preserves_eval hcnf)
      rw [← heq.eval_eq α, SignedPerm.actClause_eval]
      exact ht

/-- Choice-free semantic soundness of `SymTreeResProof`. -/
theorem symTreeRes_sound {n : Nat} {cnf : CNF n} (t : SymTreeResProof cnf) : cnf.Unsatisfiable := by
  intro α
  cases hev : cnf.eval α with
  | false => rfl
  | true =>
      have h := symTreeResTree_sound t.tree t.valid α hev
      rw [t.root_nil, Clause.eval_nil] at h
      cases h

/-- `Sym-Tree-Res` packaged as a `CNFProofSystem`. -/
def symTreeResSystem : CNFProofSystem where
  Proof := fun cnf => SymTreeResProof cnf
  size := fun t => t.tree.size
  sound := fun t => symTreeRes_sound t

/-- Shift all prior-line indices inside a `SymResStep` by `off`. -/
def shiftSymStep {n : Nat} (off : Nat) : SymResStep n → SymResStep n
  | .axiomClause c => .axiomClause c
  | .weaken idx c => .weaken (idx + off) c
  | .resolve v iL iR c => .resolve v (iL + off) (iR + off) c
  | .sym idx π c => .sym (idx + off) π c

private theorem shiftSymStep_clause {n : Nat} (off : Nat) (s : SymResStep n) :
    (shiftSymStep off s).clause = s.clause := by
  cases s <;> rfl

private theorem shiftSymStep_isValid {n : Nat} {cnf : CNF n} (pref prev : List (Clause n))
    (s : SymResStep n) (h : s.isValid cnf prev = true) :
    (shiftSymStep pref.length s).isValid cnf (pref ++ prev) = true := by
  have hget : ∀ (idx : Nat), getElem? (pref ++ prev) (idx + pref.length) = prev[idx]? := fun idx => by
    have hle : pref.length ≤ idx + pref.length := Nat.le_add_left _ _
    have h1 : getElem? (pref ++ prev) (idx + pref.length) = prev[idx + pref.length - pref.length]? :=
      List.getElem?_append_right hle
    rw [h1, Nat.add_sub_cancel]
  cases s with
  | axiomClause c => exact h
  | weaken idx c =>
      dsimp only [shiftSymStep, SymResStep.isValid] at h ⊢
      rw [hget idx]; exact h
  | resolve v iL iR c =>
      dsimp only [shiftSymStep, SymResStep.isValid] at h ⊢
      rw [hget iL, hget iR]; exact h
  | sym idx π c =>
      dsimp only [shiftSymStep, SymResStep.isValid] at h ⊢
      rw [hget idx]; exact h

private theorem symStepsValid_shift_append {n : Nat} {cnf : CNF n}
    (pref prev : List (Clause n)) (ss : List (SymResStep n))
    (h : symStepsValid cnf prev ss = true) :
    symStepsValid cnf (pref ++ prev) (ss.map (shiftSymStep pref.length)) = true := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      dsimp only [symStepsValid] at h
      rw [Bool.and_eq_true] at h
      simp only [List.map_cons, symStepsValid, Bool.and_eq_true]
      refine ⟨shiftSymStep_isValid pref prev s h.1, ?_⟩
      rw [shiftSymStep_clause, List.append_assoc]
      exact ih (prev ++ [s.clause]) h.2

private theorem symStepsValid_append {n : Nat} {cnf : CNF n} {prev : List (Clause n)}
    {s₁ s₂ : List (SymResStep n)}
    (h1 : symStepsValid cnf prev s₁ = true)
    (h2 : symStepsValid cnf (prev ++ s₁.map SymResStep.clause) s₂ = true) :
    symStepsValid cnf prev (s₁ ++ s₂) = true := by
  induction s₁ generalizing prev with
  | nil => simpa using h2
  | cons d ds ih =>
      dsimp only [List.cons_append, symStepsValid] at h1 ⊢
      rw [Bool.and_eq_true] at h1 ⊢
      refine ⟨h1.1, ih h1.2 ?_⟩
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using h2

/-- Flatten a `SymTreeResTree` into a sequential list of `SymResStep`s. -/
def symTreeToSteps {n : Nat} : SymTreeResTree n → List (SymResStep n)
  | .leaf c => [.axiomClause c]
  | .weaken t c =>
      let ss := symTreeToSteps t
      ss ++ [.weaken (ss.length - 1) c]
  | .resolve v tL tR c =>
      let sL := symTreeToSteps tL
      let sR := symTreeToSteps tR
      sL ++ sR.map (shiftSymStep sL.length) ++
        [.resolve v (sL.length - 1) (sL.length + sR.length - 1) c]
  | .sym π t c =>
      let ss := symTreeToSteps t
      ss ++ [.sym (ss.length - 1) π c]

private theorem symTreeToSteps_props {n : Nat} {cnf : CNF n} (t : SymTreeResTree n)
    (hval : t.isValid cnf = true) :
    (symTreeToSteps t).length = t.size ∧
    symTreeToSteps t ≠ [] ∧
    (∀ hne : symTreeToSteps t ≠ [], ((symTreeToSteps t).getLast hne).clause = t.clause) ∧
    symStepsValid cnf [] (symTreeToSteps t) = true := by
  induction t with
  | leaf c =>
      refine ⟨rfl, List.cons_ne_nil _ _, fun _ => rfl, ?_⟩
      dsimp only [symTreeToSteps, symStepsValid, SymResStep.isValid]
      dsimp only [SymTreeResTree.isValid] at hval
      rw [hval]; rfl
  | weaken t c ih =>
      dsimp only [SymTreeResTree.isValid] at hval
      rw [Bool.and_eq_true] at hval
      obtain ⟨hlen, hne, hlast, hsv⟩ := ih hval.1
      have hpos : 0 < (symTreeToSteps t).length := List.length_pos_of_ne_nil hne
      have hget : getElem? ((symTreeToSteps t).map SymResStep.clause) ((symTreeToSteps t).length - 1) =
          some t.clause := by
        let ss := symTreeToSteps t
        have hpos_ss : 0 < ss.length := hpos
        let ms := ss.map SymResStep.clause
        change ms[ss.length - 1]? = some t.clause
        dsimp only [ms]
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some]
        congr 1
        have hgl : ss[ss.length - 1] = ss.getLast hne := (List.getLast_eq_getElem hne).symm
        rw [hgl]
        exact hlast hne
      refine ⟨by simp [symTreeToSteps, SymTreeResTree.size, hlen],
        List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
        fun hne' => by
          have hgl := List.getLast_append_of_ne_nil hne'
            (List.cons_ne_nil (SymResStep.weaken ((symTreeToSteps t).length - 1) c) [])
          exact congrArg SymResStep.clause hgl, ?_⟩
      dsimp only [symTreeToSteps]
      refine symStepsValid_append hsv ?_
      simp only [List.nil_append, symStepsValid, SymResStep.isValid, hget, hval.2, Bool.and_true]
  | resolve v tL tR c ihL ihR =>
      dsimp only [SymTreeResTree.isValid] at hval
      simp only [Bool.and_eq_true] at hval
      obtain ⟨hlenL, hneL, hlastL, hsvL⟩ := ihL hval.1.1.1.1.1
      obtain ⟨hlenR, hneR, hlastR, hsvR⟩ := ihR hval.1.1.1.1.2
      let sL := symTreeToSteps tL
      let sR := symTreeToSteps tR
      have hposL : 0 < sL.length := List.length_pos_of_ne_nil hneL
      have hposR : 0 < sR.length := List.length_pos_of_ne_nil hneR
      let sR' := sR.map (shiftSymStep sL.length)
      have hsR'_clauses : sR'.map SymResStep.clause = sR.map SymResStep.clause := by
        dsimp only [sR']
        rw [List.map_map]
        exact List.map_congr_left fun s _ => shiftSymStep_clause sL.length s
      have hsvLR : symStepsValid cnf [] (sL ++ sR') = true := by
        refine symStepsValid_append hsvL ?_
        have hsh := symStepsValid_shift_append (sL.map SymResStep.clause) [] sR hsvR
        simp only [List.append_nil, List.length_map] at hsh
        simpa only [List.nil_append, sR'] using hsh
      have hgetL : getElem? ((sL ++ sR').map SymResStep.clause) (sL.length - 1) = some tL.clause := by
        let allC := (sL ++ sR').map SymResStep.clause
        change allC[sL.length - 1]? = some tL.clause
        dsimp only [allC]
        rw [List.map_append, List.getElem?_append_left (by rw [List.length_map]; omega),
          List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some]
        congr 1
        have hgl : sL[sL.length - 1] = sL.getLast hneL := (List.getLast_eq_getElem hneL).symm
        rw [hgl]; exact hlastL hneL
      have hgetR : getElem? ((sL ++ sR').map SymResStep.clause) (sL.length + sR.length - 1) =
          some tR.clause := by
        let allC := (sL ++ sR').map SymResStep.clause
        change allC[sL.length + sR.length - 1]? = some tR.clause
        dsimp only [allC]
        rw [List.map_append, hsR'_clauses,
          List.getElem?_append_right (by rw [List.length_map]; omega),
          List.length_map, show sL.length + sR.length - 1 - sL.length = sR.length - 1 by omega,
          List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some]
        congr 1
        have hgl : sR[sR.length - 1] = sR.getLast hneR := (List.getLast_eq_getElem hneR).symm
        rw [hgl]; exact hlastR hneR
      refine ⟨by
          dsimp only [symTreeToSteps, SymTreeResTree.size]
          simp only [List.length_append, List.length_map, List.length_singleton, hlenL, hlenR],
        List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
        fun hne' => by
          have hgl := List.getLast_append_of_ne_nil hne'
            (List.cons_ne_nil (SymResStep.resolve v (sL.length - 1) (sL.length + sR.length - 1) c) [])
          exact congrArg SymResStep.clause hgl, ?_⟩
      change symStepsValid cnf [] ((sL ++ sR') ++
        [SymResStep.resolve v (sL.length - 1) (sL.length + sR.length - 1) c]) = true
      refine symStepsValid_append hsvLR ?_
      simp only [List.nil_append, symStepsValid, SymResStep.isValid, hgetL, hgetR,
        hval.1.1.1.2, hval.1.1.2, hval.1.2, hval.2, Bool.and_true]
  | sym π t c ih =>
      dsimp only [SymTreeResTree.isValid] at hval
      simp only [Bool.and_eq_true] at hval
      obtain ⟨hlen, hne, hlast, hsv⟩ := ih hval.1.1
      let ss := symTreeToSteps t
      have hpos_ss : 0 < ss.length := List.length_pos_of_ne_nil hne
      have hget : getElem? (ss.map SymResStep.clause) (ss.length - 1) = some t.clause := by
        let ms := ss.map SymResStep.clause
        change ms[ss.length - 1]? = some t.clause
        dsimp only [ms]
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some]
        congr 1
        have hgl : ss[ss.length - 1] = ss.getLast hne := (List.getLast_eq_getElem hne).symm
        rw [hgl]; exact hlast hne
      refine ⟨by simp [symTreeToSteps, SymTreeResTree.size, hlen],
        List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
        fun hne' => by
          have hgl := List.getLast_append_of_ne_nil hne'
            (List.cons_ne_nil (SymResStep.sym (ss.length - 1) π c) [])
          exact congrArg SymResStep.clause hgl, ?_⟩
      change symStepsValid cnf [] (ss ++ [SymResStep.sym (ss.length - 1) π c]) = true
      refine symStepsValid_append hsv ?_
      simp only [List.nil_append, symStepsValid, SymResStep.isValid, hget, hval.1.2, hval.2,
        Bool.and_true]

/-- Convert any `SymTreeResProof cnf` into a `SymResProof cnf` of the exact same size. -/
def symTreeResToSymRes {n : Nat} {cnf : CNF n} (t : SymTreeResProof cnf) : SymResProof cnf :=
  let h := symTreeToSteps_props t.tree t.valid
  { steps := symTreeToSteps t.tree
    valid := h.2.2.2
    nonempty := h.2.1
    last_nil := by rw [h.2.2.1 h.2.1, t.root_nil] }

/-- **`Sym-Res` `p`-simulates `Sym-Tree-Res` (`symTreeRes_le_symRes`)** with zero overhead. -/
theorem symTreeRes_le_symRes : PSimulates symResSystem symTreeResSystem := by
  refine ⟨1, 1, fun {n cnf} t => ⟨symTreeResToSymRes t, ?_⟩⟩
  change (symTreeToSteps t.tree).length ≤ 1 * (t.tree.size + cnfSize cnf + n + 2) ^ 1
  rw [(symTreeToSteps_props t.tree t.valid).1, Nat.pow_one, Nat.one_mul]
  omega

/-- Append-only proof builder for constructing `SymResProof cnf` derivations incrementally. -/
structure SymResBuilder {n : Nat} (cnf : CNF n) where
  steps : List (SymResStep n)
  valid : symStepsValid cnf [] steps = true

/-- Empty `SymResBuilder` with zero steps. -/
def SymResBuilder.empty {n : Nat} (cnf : CNF n) : SymResBuilder cnf :=
  ⟨[], rfl⟩

/-- List of clauses derived so far in a `SymResBuilder`. -/
def SymResBuilder.clauses {n : Nat} {cnf : CNF n} (b : SymResBuilder cnf) : List (Clause n) :=
  b.steps.map SymResStep.clause

/-- Push one validated `SymResStep` onto a `SymResBuilder`, returning the updated builder and the
index of the newly appended clause. -/
def SymResBuilder.push {n : Nat} {cnf : CNF n} (b : SymResBuilder cnf) (s : SymResStep n)
    (hs : s.isValid cnf b.clauses = true) : SymResBuilder cnf × Nat :=
  ({ steps := b.steps ++ [s]
     valid := symStepsValid_append b.valid (by
       dsimp only [SymResBuilder.clauses] at hs
       simp only [List.nil_append, symStepsValid, hs, Bool.and_true]) },
   b.steps.length)

/-- Pushing a step preserves all earlier derived clauses and places `s.clause` at `b.steps.length`. -/
theorem SymResBuilder.push_spec {n : Nat} {cnf : CNF n} (b : SymResBuilder cnf) (s : SymResStep n)
    (hs : s.isValid cnf b.clauses = true) :
    let res := b.push s hs
    res.1.steps.length = b.steps.length + 1 ∧
    res.2 = b.steps.length ∧
    (∀ (i : Nat) (c : Clause n), b.clauses[i]? = some c → res.1.clauses[i]? = some c) ∧
    res.1.clauses[res.2]? = some s.clause := by
  refine ⟨by simp [SymResBuilder.push], rfl, ?_, ?_⟩
  · intro i c hi
    dsimp only [SymResBuilder.push, SymResBuilder.clauses] at hi ⊢
    have hlt : i < (b.steps.map SymResStep.clause).length := (List.getElem?_eq_some_iff.mp hi).1
    rw [List.map_append, List.getElem?_append_left hlt]
    exact hi
  · dsimp only [SymResBuilder.push, SymResBuilder.clauses]
    rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]),
      List.length_map, Nat.sub_self]
    rfl

/-- Finish a `SymResBuilder` into a `SymResProof cnf` once the empty clause `[]` has been derived
at index `idx`. -/
def SymResBuilder.finish {n : Nat} {cnf : CNF n} (b : SymResBuilder cnf) (idx : Nat)
    (hidx : b.clauses[idx]? = some []) : SymResProof cnf :=
  let sEnd : SymResStep n := .weaken idx []
  have hsEnd : sEnd.isValid cnf b.clauses = true := by
    dsimp only [sEnd, SymResStep.isValid]
    rw [hidx]; rfl
  let bFin := (b.push sEnd hsEnd).1
  { steps := bFin.steps
    valid := bFin.valid
    nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    last_nil := by
      have hne' : bFin.steps ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hgl := List.getLast_append_of_ne_nil hne' (List.cons_ne_nil sEnd [])
      exact congrArg SymResStep.clause hgl }

/-- Size of `b.finish idx hidx` is `b.steps.length + 1`. -/
theorem SymResBuilder.finish_size {n : Nat} {cnf : CNF n} (b : SymResBuilder cnf) (idx : Nat)
    (hidx : b.clauses[idx]? = some []) : (b.finish idx hidx).size = b.steps.length + 1 := by
  simp [SymResBuilder.finish, SymResBuilder.push, SymResProof.size]

/-- Clause-subset lifting of `SymResProof`: if `cnf₁ ⊆ cnf₂` and every symmetry used in
`π : SymResProof cnf₁` is also an automorphism of `cnf₂`, then `π` is already a valid
`SymResProof cnf₂` of the exact same size and width. -/
def symResProof_lift_subset {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂)
    (π : SymResProof cnf₁)
    (haut : ∀ s ∈ π.steps, ∀ idx p c, s = .sym idx p c → IsCNFAutomorphism cnf₂ p) :
    SymResProof cnf₂ := by
  have hval : ∀ (ss : List (SymResStep n)) (prev : List (Clause n)),
      symStepsValid cnf₁ prev ss = true →
      (∀ s ∈ ss, ∀ idx p c, s = .sym idx p c → IsCNFAutomorphism cnf₂ p) →
      symStepsValid cnf₂ prev ss = true := by
    intro ss
    induction ss with
    | nil => intro _ _ _; rfl
    | cons s rest ih =>
        intro prev hv ha
        dsimp only [symStepsValid] at hv ⊢
        rw [Bool.and_eq_true] at hv ⊢
        refine ⟨?_, ih (prev ++ [s.clause]) hv.2 (fun x hx => ha x (List.mem_cons_of_mem _ hx))⟩
        cases s with
        | axiomClause c =>
            dsimp only [SymResStep.isValid] at hv ⊢
            exact decide_eq_true (hsub c (decide_eq_true_eq.mp hv.1))
        | weaken idx c => exact hv.1
        | resolve v iL iR c => exact hv.1
        | sym idx p c =>
            dsimp only [SymResStep.isValid] at hv ⊢
            rw [Bool.and_eq_true] at hv ⊢
            exact ⟨(isCNFAutBool_eq_true_iff cnf₂ p).mpr (ha _ List.mem_cons_self idx p c rfl), hv.1.2⟩
  exact ⟨π.steps, hval π.steps [] π.valid haut, π.nonempty, π.last_nil⟩

/-! ## Section 4: `Sym-Frege` and `Sym-PC` Hooks -/

/-- Action of a signed permutation `π` on a Hilbert-style `FregeFormula n`. -/
def SignedPerm.actFregeFormula {n : Nat} (π : SignedPerm n) : FregeFormula n → FregeFormula n
  | .var v => litToFrege (π.actLit ⟨v, true⟩)
  | .falsum => .falsum
  | .imp φ ψ => .imp (π.actFregeFormula φ) (π.actFregeFormula ψ)

/-- Exact evaluation transport for `SignedPerm.actFregeFormula`. -/
theorem SignedPerm.actFregeFormula_eval {n : Nat} (π : SignedPerm n) (φ : FregeFormula n)
    (α : Assignment n) : (π.actFregeFormula φ).eval α = φ.eval (π.invPerm.actAssign α) := by
  induction φ with
  | var v =>
      dsimp only [SignedPerm.actFregeFormula, FregeFormula.eval, litToFrege]
      have hl := SignedPerm.actLit_eval π ⟨v, true⟩ α
      dsimp only [Lit.eval] at hl
      cases hs : (π.actLit ⟨v, true⟩).sign with
      | true =>
          simp only [↓reduceIte, FregeFormula.eval]
          rw [hs] at hl
          simpa using hl
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, FregeFormula.neg, FregeFormula.eval,
            Bool.or_false]
          rw [hs] at hl
          cases ha : α (π.actLit ⟨v, true⟩).var with
          | true =>
              rw [ha] at hl
              change (!true) = (π.invPerm.actAssign α) v
              cases hb : (π.invPerm.actAssign α) v with
              | false => rfl
              | true => rw [hb] at hl; cases hl
          | false =>
              rw [ha] at hl
              change (!false) = (π.invPerm.actAssign α) v
              cases hb : (π.invPerm.actAssign α) v with
              | true => rfl
              | false => rw [hb] at hl; cases hl
  | falsum => rfl
  | imp φ ψ ih1 ih2 =>
      dsimp only [SignedPerm.actFregeFormula, FregeFormula.eval]
      rw [ih1, ih2]

/-- Single step in Symmetry-Augmented Hilbert Frege (`Sym-Frege`). -/
inductive SymFregeStep (n : Nat) where
  | hyp (c : Clause n)
  | axK (φ ψ : FregeFormula n)
  | axS (φ ψ χ : FregeFormula n)
  | axDN (φ : FregeFormula n)
  | mp (i j : Nat)
  | sym (idx : Nat) (π : SignedPerm n)

/-- Formula produced by a `SymFregeStep` given prior derived formulas `prev`. -/
def SymFregeStep.formula {n : Nat} (prev : List (FregeFormula n)) : SymFregeStep n → FregeFormula n
  | .hyp c => clauseToFrege c
  | .axK φ ψ => .imp φ (.imp ψ φ)
  | .axS φ ψ χ => .imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))
  | .axDN φ => .imp (.neg (.neg φ)) φ
  | .mp _ j => match prev.getD j .falsum with | .imp _ ψ => ψ | _ => .falsum
  | .sym idx π => π.actFregeFormula (prev.getD idx .falsum)

/-- Validity checker for a `SymFregeStep` against `cnf` and `prev`. -/
def SymFregeStep.isValid {n : Nat} (cnf : CNF n) (prev : List (FregeFormula n)) :
    SymFregeStep n → Bool
  | .hyp c => decide (c ∈ cnf)
  | .axK _ _ => true
  | .axS _ _ _ => true
  | .axDN _ => true
  | .mp i j =>
      decide (i < prev.length) && decide (j < prev.length) &&
      match prev.getD j .falsum with
      | .imp φ _ => decide (prev.getD i .falsum = φ)
      | _ => false
  | .sym idx π => decide (idx < prev.length) && isCNFAutBool cnf π

/-- Execute a list of `SymFregeStep`s, accumulating derived formulas. -/
def symFregeRun {n : Nat} (prev : List (FregeFormula n)) :
    List (SymFregeStep n) → List (FregeFormula n)
  | [] => prev
  | s :: ss => symFregeRun (prev ++ [s.formula prev]) ss

/-- Sequential validity checker for a list of `SymFregeStep`s. -/
def symFregeStepsValid {n : Nat} (cnf : CNF n) (prev : List (FregeFormula n)) :
    List (SymFregeStep n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf prev && symFregeStepsValid cnf (prev ++ [s.formula prev]) ss

/-- Valid Symmetry-Augmented Hilbert Frege (`Sym-Frege`) refutation of `cnf`. -/
structure SymFregeProof {n : Nat} (cnf : CNF n) where
  steps : List (SymFregeStep n)
  valid : symFregeStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_falsum : (symFregeRun [] steps).getLast (by
    have hlen : ∀ (p : List (FregeFormula n)) (ss : List (SymFregeStep n)),
        (symFregeRun p ss).length = p.length + ss.length := by
      intro p ss
      induction ss generalizing p with
      | nil => simp [symFregeRun]
      | cons s ss ih => simp [symFregeRun, ih]; omega
    intro hnil
    have h0 := congrArg List.length hnil
    rw [hlen [] steps] at h0
    have hpos := List.length_pos_of_ne_nil nonempty
    omega) = .falsum

private theorem symFregeStep_sound {n : Nat} {cnf : CNF n} {prev : List (FregeFormula n)}
    {s : SymFregeStep n} (hval : s.isValid cnf prev = true)
    (hprev : ∀ φ ∈ prev, ∀ α : Assignment n, cnf.eval α = true → φ.eval α = true) :
    ∀ α : Assignment n, cnf.eval α = true → (s.formula prev).eval α = true := by
  intro α hcnf
  cases s with
  | hyp c =>
      dsimp only [SymFregeStep.isValid, SymFregeStep.formula] at hval ⊢
      rw [clauseToFrege_eval]
      exact (CNF.eval_eq_true_iff cnf α).mp hcnf c (decide_eq_true_eq.mp hval)
  | axK φ ψ =>
      dsimp only [SymFregeStep.formula, FregeFormula.eval]
      cases φ.eval α <;> cases ψ.eval α <;> rfl
  | axS φ ψ χ =>
      dsimp only [SymFregeStep.formula, FregeFormula.eval]
      cases φ.eval α <;> cases ψ.eval α <;> cases χ.eval α <;> rfl
  | axDN φ =>
      dsimp only [SymFregeStep.formula, FregeFormula.neg, FregeFormula.eval]
      cases φ.eval α <;> rfl
  | mp i j =>
      dsimp only [SymFregeStep.isValid, SymFregeStep.formula] at hval ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hval
      have hi : prev.getD i .falsum ∈ prev := by
        rw [List.getD_eq_getElem _ _ hval.1.1]
        exact List.getElem_mem hval.1.1
      have hj : prev.getD j .falsum ∈ prev := by
        rw [List.getD_eq_getElem _ _ hval.1.2]
        exact List.getElem_mem hval.1.2
      have hje := hprev _ hj α hcnf
      have hie := hprev _ hi α hcnf
      cases hgj : prev.getD j .falsum with
      | var _ => rw [hgj] at hval; cases hval.2
      | falsum => rw [hgj] at hval; cases hval.2
      | imp φ ψ =>
          rw [hgj] at hval hje
          have hφ : prev.getD i .falsum = φ := decide_eq_true_eq.mp hval.2
          rw [hφ] at hie
          dsimp only [FregeFormula.eval] at hje
          rw [hie] at hje
          simpa using hje
  | sym idx π =>
      dsimp only [SymFregeStep.isValid, SymFregeStep.formula] at hval ⊢
      rw [Bool.and_eq_true, decide_eq_true_eq] at hval
      have haut : IsCNFAutomorphism cnf π := (isCNFAutBool_eq_true_iff cnf π).mp hval.2
      have hmem : prev.getD idx .falsum ∈ prev := by
        rw [List.getD_eq_getElem _ _ hval.1]
        exact List.getElem_mem hval.1
      rw [SignedPerm.actFregeFormula_eval]
      exact hprev _ hmem (π.invPerm.actAssign α) (haut.preserves_eval hcnf)

/-- **Semantic Soundness of `Sym-Frege` (`symFrege_sound`).** -/
theorem symFrege_sound {n : Nat} {cnf : CNF n} (π : SymFregeProof cnf) : cnf.Unsatisfiable := by
  have hall : ∀ (ss : List (SymFregeStep n)) (prev : List (FregeFormula n)),
      symFregeStepsValid cnf prev ss = true →
      (∀ φ ∈ prev, ∀ α : Assignment n, cnf.eval α = true → φ.eval α = true) →
      ∀ φ ∈ symFregeRun prev ss, ∀ α : Assignment n, cnf.eval α = true → φ.eval α = true := by
    intro ss
    induction ss with
    | nil => intro prev _ hp; exact hp
    | cons s ss ih =>
        intro prev hval hp
        dsimp only [symFregeStepsValid, symFregeRun] at hval ⊢
        rw [Bool.and_eq_true] at hval
        apply ih (prev ++ [s.formula prev]) hval.2
        intro φ hφ α hcnf
        rcases List.mem_append.mp hφ with h | h
        · exact hp φ h α hcnf
        · rw [List.mem_singleton.mp h]; exact symFregeStep_sound hval.1 hp α hcnf
  intro α
  cases hev : cnf.eval α with
  | false => rfl
  | true =>
      have hmem := List.getLast_mem (l := symFregeRun [] π.steps) (by
        have hlen : ∀ (p : List (FregeFormula n)) (ss : List (SymFregeStep n)),
            (symFregeRun p ss).length = p.length + ss.length := by
          intro p ss
          induction ss generalizing p with
          | nil => simp [symFregeRun]
          | cons s ss ih => simp [symFregeRun, ih]; omega
        intro hnil
        have h0 := congrArg List.length hnil
        rw [hlen [] π.steps] at h0
        have hpos := List.length_pos_of_ne_nil π.nonempty
        omega)
      have h := hall π.steps [] π.valid (fun _ hm => by cases hm) _ hmem α hev
      rw [π.last_falsum] at h
      cases h

/-- `Sym-Frege` packaged as a `CNFProofSystem`. -/
def symFregeSystem : CNFProofSystem where
  Proof := fun cnf => SymFregeProof cnf
  size := fun π => π.steps.length
  sound := fun π => symFrege_sound π

/-- **Symmetry-Augmented Polynomial Calculus (`Sym-PC`) Semantic Transport Hook:**
for any semantic polynomial-vanishing predicate `P : Assignment n → Prop` satisfied on all
models of `cnf` and any `π ∈ Aut(cnf)`, the transported predicate `fun α => P (π.invPerm.actAssign α)`
also holds on all models of `cnf`. -/
theorem symPC_semantic_transport {n : Nat} {cnf : CNF n} {π : SignedPerm n}
    (hπ : IsCNFAutomorphism cnf π) {P : Assignment n → Prop}
    (hP : ∀ α : Assignment n, cnf.eval α = true → P α) :
    ∀ α : Assignment n, cnf.eval α = true → P (π.invPerm.actAssign α) :=
  fun α hcnf => hP (π.invPerm.actAssign α) (hπ.preserves_eval hcnf)

/-! ## Section 5: Bounded-Automorphism-Group Quotient Unfolding & Rigidity Collapse -/

/-- A finite subgroup witness `G : List (SignedPerm n)` for `cnf`: every element is an automorphism
of `cnf`, `G` is nonempty, and `G` is closed under composition (`g₁.comp g₂ ∈ G`). -/
structure AutSubgroupList {n : Nat} (cnf : CNF n) where
  elems : List (SignedPerm n)
  nonempty : elems ≠ []
  all_aut : ∀ g ∈ elems, IsCNFAutomorphism cnf g
  id_mem : SignedPerm.id n ∈ elems
  comp_closed : ∀ g₁ ∈ elems, ∀ g₂ ∈ elems, g₁.comp g₂ ∈ elems

/-- Find the first clause in `cnf` that is `ClauseEquiv` to `target` (fallback: `target`). -/
def findEquivClause {n : Nat} (cnf : CNF n) (target : Clause n) : Clause n :=
  match cnf.find? (fun c' => clauseEquivBool target c') with
  | some c' => c'
  | none => target

/-- If some clause in `cnf` is `ClauseEquiv` to `target`, then `findEquivClause cnf target`
belongs to `cnf` and is `ClauseEquiv` to `target`. -/
theorem findEquivClause_spec {n : Nat} {cnf : CNF n} {target : Clause n}
    (hex : ∃ c' ∈ cnf, ClauseEquiv target c') :
    findEquivClause cnf target ∈ cnf ∧ ClauseEquiv target (findEquivClause cnf target) := by
  dsimp only [findEquivClause]
  cases hf : cnf.find? (fun c' => clauseEquivBool target c') with
  | some c' =>
      exact ⟨List.mem_of_find?_eq_some hf,
        (clauseEquivBool_eq_true_iff target c').mp (List.find?_some hf)⟩
  | none =>
      exfalso
      obtain ⟨c', hc', heq⟩ := hex
      have hfalse := List.find?_eq_none.mp hf c' hc'
      have htrue := (clauseEquivBool_eq_true_iff target c').mpr heq
      rw [htrue] at hfalse
      exact hfalse rfl

/-- Find the index of `target` in `xs` (returning `0` if absent). -/
def findPermIdx {n : Nat} (xs : List (SignedPerm n)) (target : SignedPerm n) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => if x = target then 0 else findPermIdx rest target + 1

/-- If `target ∈ xs`, then `findPermIdx xs target < xs.length` and `xs[findPermIdx xs target]? = some target`. -/
theorem findPermIdx_spec {n : Nat} {xs : List (SignedPerm n)} {target : SignedPerm n}
    (hmem : target ∈ xs) :
    findPermIdx xs target < xs.length ∧ xs[findPermIdx xs target]? = some target := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
      dsimp only [findPermIdx]
      cases hdec : decide (x = target) with
      | true =>
          have hx : x = target := of_decide_eq_true hdec
          subst hx
          simp
      | false =>
          have hx : x ≠ target := of_decide_eq_false hdec
          simp only [hx, ↓reduceIte]
          have hmem' : target ∈ rest := by
            rcases List.mem_cons.mp hmem with rfl | h
            · exact False.elim (hx rfl)
            · exact h
          obtain ⟨hlt, hget⟩ := ih hmem'
          exact ⟨Nat.succ_lt_succ hlt, by simpa using hget⟩

/-- Unfold one `SymResStep` under one group element `g ∈ G` into a single `DAGResStep`. -/
def unfoldOneStep {n : Nat} (cnf : CNF n) (G : List (SignedPerm n)) (k : Nat) (g : SignedPerm n) :
    SymResStep n → DAGResStep n
  | .axiomClause c => .axiomClause (findEquivClause cnf (g.actClause c))
  | .weaken idx c => .weaken (idx * G.length + k) (g.actClause c)
  | .resolve v iL iR c =>
      let lv := g.actLit ⟨v, true⟩
      if lv.sign then
        .resolve lv.var (iL * G.length + k) (iR * G.length + k) (g.actClause c)
      else
        .resolve lv.var (iR * G.length + k) (iL * G.length + k) (g.actClause c)
  | .sym idx π c =>
      let k' := findPermIdx G (g.comp π)
      .weaken (idx * G.length + k') (g.actClause c)

/-- Unfold one `SymResStep` across an indexed suffix `gs` of `G` (starting at index `k`). -/
def unfoldStepRowAux {n : Nat} (cnf : CNF n) (G : List (SignedPerm n))
    (s : SymResStep n) : Nat → List (SignedPerm n) → List (DAGResStep n)
  | _, [] => []
  | k, g :: gs => unfoldOneStep cnf G k g s :: unfoldStepRowAux cnf G s (k + 1) gs

/-- Unfold one `SymResStep` across the full subgroup list `G` (emitting `G.length` steps). -/
def unfoldStepRow {n : Nat} (cnf : CNF n) (G : List (SignedPerm n))
    (s : SymResStep n) : List (DAGResStep n) :=
  unfoldStepRowAux cnf G s 0 G

/-- Unfold an entire sequence of `SymResStep`s across `G`. -/
def unfoldSymSteps {n : Nat} (cnf : CNF n) (G : List (SignedPerm n)) :
    List (SymResStep n) → List (DAGResStep n)
  | [] => []
  | s :: ss => unfoldStepRow cnf G s ++ unfoldSymSteps cnf G ss

private theorem unfoldStepRowAux_length {n : Nat} (cnf : CNF n) (G : List (SignedPerm n))
    (s : SymResStep n) (k : Nat) (gs : List (SignedPerm n)) :
    (unfoldStepRowAux cnf G s k gs).length = gs.length := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih => simp [unfoldStepRowAux, ih]

private theorem unfoldStepRow_length {n : Nat} (cnf : CNF n) (G : List (SignedPerm n))
    (s : SymResStep n) : (unfoldStepRow cnf G s).length = G.length :=
  unfoldStepRowAux_length cnf G s 0 G

private theorem unfoldSymSteps_length {n : Nat} (cnf : CNF n) (G : List (SignedPerm n))
    (ss : List (SymResStep n)) :
    (unfoldSymSteps cnf G ss).length = ss.length * G.length := by
  induction ss with
  | nil => simp [unfoldSymSteps]
  | cons s ss ih =>
      simp only [unfoldSymSteps, List.length_append, unfoldStepRow_length, ih,
        List.length_cons, Nat.succ_mul]
      omega

private theorem unfoldOneStep_clauseEquiv {n : Nat} (cnf : CNF n) (G : AutSubgroupList cnf)
    (k : Nat) (g : SignedPerm n) (hg : g ∈ G.elems) (s : SymResStep n)
    (hax : ∀ c, s = .axiomClause c → c ∈ cnf) :
    ClauseEquiv (unfoldOneStep cnf G.elems k g s).clause (g.actClause s.clause) := by
  cases s with
  | axiomClause c =>
      dsimp only [unfoldOneStep, DAGResStep.clause, SymResStep.clause]
      have hc : c ∈ cnf := hax c rfl
      exact (findEquivClause_spec ((G.all_aut g hg).1 c hc)).2.symm
  | weaken idx c => exact ClauseEquiv.refl _
  | resolve v iL iR c =>
      dsimp only [unfoldOneStep]
      cases (g.actLit ⟨v, true⟩).sign <;> exact ClauseEquiv.refl _
  | sym idx π c => exact ClauseEquiv.refl _

private theorem unfoldOneStep_width_le {n : Nat} (cnf : CNF n) (G : AutSubgroupList cnf)
    (k : Nat) (g : SignedPerm n) (hg : g ∈ G.elems) (s : SymResStep n)
    (hax : ∀ c, s = .axiomClause c → c ∈ cnf) :
    clauseWidth (unfoldOneStep cnf G.elems k g s).clause ≤ clauseWidth s.clause := by
  have heq := unfoldOneStep_clauseEquiv cnf G k g hg s hax
  rw [heq.clauseWidth_eq, SignedPerm.clauseWidth_actClause]

/-- Invariant relating a prefix `origPrev` of original `Sym-Res` clauses to the unfolded prefix
`dagPrev` of `DAGRes` clauses (of length `origPrev.length * G.elems.length`). -/
private def UnfoldInv {n : Nat} (G : List (SignedPerm n))
    (origPrev dagPrev : List (Clause n)) : Prop :=
  dagPrev.length = origPrev.length * G.length ∧
  ∀ (t : Nat) (c : Clause n), origPrev[t]? = some c →
    ∀ (k : Nat) (g : SignedPerm n), G[k]? = some g →
      ∃ d : Clause n, dagPrev[t * G.length + k]? = some d ∧ ClauseEquiv d (g.actClause c)

private theorem dagStepsValid_append {n : Nat} {cnf : CNF n} {prev : List (Clause n)}
    {s₁ s₂ : List (DAGResStep n)}
    (h1 : dagStepsValid cnf prev s₁ = true)
    (h2 : dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂ = true) :
    dagStepsValid cnf prev (s₁ ++ s₂) = true := by
  induction s₁ generalizing prev with
  | nil => simpa using h2
  | cons d ds ih =>
      dsimp only [List.cons_append, dagStepsValid] at h1 ⊢
      rw [Bool.and_eq_true] at h1 ⊢
      refine ⟨h1.1, ih h1.2 ?_⟩
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using h2

private theorem unfoldOneStep_isValid {n : Nat} {cnf : CNF n} (G : AutSubgroupList cnf)
    {origPrev dagPrev : List (Clause n)} (hinv : UnfoldInv G.elems origPrev dagPrev)
    {s : SymResStep n} (hval : s.isValid cnf origPrev = true)
    (hmemG : ∀ idx π c, s = .sym idx π c → π ∈ G.elems)
    {k : Nat} {g : SignedPerm n} (hgk : G.elems[k]? = some g)
    (extra : List (Clause n)) :
    (unfoldOneStep cnf G.elems k g s).isValid cnf (dagPrev ++ extra) = true := by
  have hg : g ∈ G.elems := List.mem_of_getElem? hgk
  have hget_ext : ∀ {idx : Nat} {d : Clause n}, dagPrev[idx]? = some d →
      getElem? (dagPrev ++ extra) idx = some d := by
    intro idx d hd
    have hlt : idx < dagPrev.length := (List.getElem?_eq_some_iff.mp hd).1
    have hle : getElem? (dagPrev ++ extra) idx = dagPrev[idx]? := List.getElem?_append_left hlt
    rw [hle]
    exact hd
  cases s with
  | axiomClause c =>
      dsimp only [SymResStep.isValid] at hval
      dsimp only [unfoldOneStep, DAGResStep.isValid]
      exact decide_eq_true (findEquivClause_spec ((G.all_aut g hg).1 c (decide_eq_true_eq.mp hval))).1
  | weaken idx c =>
      dsimp only [SymResStep.isValid] at hval
      cases hget : origPrev[idx]? with
      | none => rw [hget] at hval; cases hval
      | some c₀ =>
          rw [hget] at hval
          obtain ⟨d, hd, heqd⟩ := hinv.2 idx c₀ hget k g hgk
          dsimp only [unfoldOneStep, DAGResStep.isValid]
          rw [hget_ext hd, List.all_eq_true]
          intro lt hlt
          have hlt' : lt ∈ g.actClause c₀ := (heqd lt).mp hlt
          rw [SignedPerm.mem_actClause_iff] at hlt'
          exact decide_eq_true ((SignedPerm.mem_actClause_iff g).mpr
            (decide_eq_true_eq.mp (List.all_eq_true.mp hval _ hlt')))
  | resolve v iL iR c =>
      dsimp only [SymResStep.isValid] at hval
      cases hL : origPrev[iL]? with
      | none => rw [hL] at hval; cases hval
      | some cL =>
          cases hR : origPrev[iR]? with
          | none => rw [hL, hR] at hval; cases hval
          | some cR =>
              rw [hL, hR] at hval
              simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                decide_eq_true_eq] at hval
              obtain ⟨dL, hdL, heqL⟩ := hinv.2 iL cL hL k g hgk
              obtain ⟨dR, hdR, heqR⟩ := hinv.2 iR cR hR k g hgk
              dsimp only [unfoldOneStep]
              have hneg : g.actLit ⟨v, false⟩ = negLit (g.actLit ⟨v, true⟩) := by
                have := g.actLit_negLit ⟨v, true⟩
                simpa [negLit] using this
              cases hsign : (g.actLit ⟨v, true⟩).sign with
              | true =>
                  simp only [↓reduceIte, DAGResStep.isValid, hget_ext hdL, hget_ext hdR,
                    Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
                  have hpos_eq : (⟨(g.actLit ⟨v, true⟩).var, true⟩ : Lit n) = g.actLit ⟨v, true⟩ := by
                    cases hlv : g.actLit ⟨v, true⟩ with
                    | mk w s => rw [hlv] at hsign; dsimp only at hsign; subst hsign; rfl
                  have hneg_eq : (⟨(g.actLit ⟨v, true⟩).var, false⟩ : Lit n) = g.actLit ⟨v, false⟩ := by
                    rw [hneg, ← hpos_eq]; rfl
                  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
                  · rw [hpos_eq, heqL, SignedPerm.mem_actClause_iff, SignedPerm.invPerm_actLit]
                    exact hval.1.1.1
                  · rw [hneg_eq, heqR, SignedPerm.mem_actClause_iff, SignedPerm.invPerm_actLit]
                    exact hval.1.1.2
                  · intro lt hlt
                    have hlt' : g.invPerm.actLit lt ∈ cL :=
                      (SignedPerm.mem_actClause_iff g).mp ((heqL lt).mp hlt)
                    rcases hval.1.2 _ hlt' with heql | hmem
                    · left; rw [hpos_eq, ← heql, SignedPerm.actLit_invPerm]
                    · right; exact (SignedPerm.mem_actClause_iff g).mpr hmem
                  · intro lt hlt
                    have hlt' : g.invPerm.actLit lt ∈ cR :=
                      (SignedPerm.mem_actClause_iff g).mp ((heqR lt).mp hlt)
                    rcases hval.2 _ hlt' with heql | hmem
                    · left; rw [hneg_eq, ← heql, SignedPerm.actLit_invPerm]
                    · right; exact (SignedPerm.mem_actClause_iff g).mpr hmem
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, DAGResStep.isValid, hget_ext hdR,
                    hget_ext hdL, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                    decide_eq_true_eq]
                  have hneg_eq : (⟨(g.actLit ⟨v, true⟩).var, false⟩ : Lit n) = g.actLit ⟨v, true⟩ := by
                    cases hlv : g.actLit ⟨v, true⟩ with
                    | mk w s => rw [hlv] at hsign; dsimp only at hsign; subst hsign; rfl
                  have hpos_eq : (⟨(g.actLit ⟨v, true⟩).var, true⟩ : Lit n) = g.actLit ⟨v, false⟩ := by
                    rw [hneg, ← hneg_eq]; rfl
                  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
                  · rw [hpos_eq, heqR, SignedPerm.mem_actClause_iff, SignedPerm.invPerm_actLit]
                    exact hval.1.1.2
                  · rw [hneg_eq, heqL, SignedPerm.mem_actClause_iff, SignedPerm.invPerm_actLit]
                    exact hval.1.1.1
                  · intro lt hlt
                    have hlt' : g.invPerm.actLit lt ∈ cR :=
                      (SignedPerm.mem_actClause_iff g).mp ((heqR lt).mp hlt)
                    rcases hval.2 _ hlt' with heql | hmem
                    · left; rw [hpos_eq, ← heql, SignedPerm.actLit_invPerm]
                    · right; exact (SignedPerm.mem_actClause_iff g).mpr hmem
                  · intro lt hlt
                    have hlt' : g.invPerm.actLit lt ∈ cL :=
                      (SignedPerm.mem_actClause_iff g).mp ((heqL lt).mp hlt)
                    rcases hval.1.2 _ hlt' with heql | hmem
                    · left; rw [hneg_eq, ← heql, SignedPerm.actLit_invPerm]
                    · right; exact (SignedPerm.mem_actClause_iff g).mpr hmem
  | sym idx π c =>
      dsimp only [SymResStep.isValid] at hval
      rw [Bool.and_eq_true] at hval
      cases hget : origPrev[idx]? with
      | none => rw [hget] at hval; cases hval.2
      | some c₀ =>
          rw [hget] at hval
          have heq : ClauseEquiv (π.actClause c₀) c :=
            (clauseEquivBool_eq_true_iff _ _).mp hval.2
          have hπ : π ∈ G.elems := hmemG idx π c rfl
          have hcomp_mem : g.comp π ∈ G.elems := G.comp_closed g hg π hπ
          obtain ⟨_, hgk'⟩ := findPermIdx_spec hcomp_mem
          obtain ⟨d, hd, heqd⟩ := hinv.2 idx c₀ hget (findPermIdx G.elems (g.comp π)) (g.comp π) hgk'
          dsimp only [unfoldOneStep, DAGResStep.isValid]
          rw [hget_ext hd, List.all_eq_true]
          intro lt hlt
          have h1 : lt ∈ (g.comp π).actClause c₀ := (heqd lt).mp hlt
          rw [SignedPerm.comp_actClause] at h1
          have h2 : lt ∈ g.actClause c := (g.actClause_congr heq lt).mp h1
          exact decide_eq_true h2

private theorem unfoldStepRowAux_valid {n : Nat} {cnf : CNF n} (G : AutSubgroupList cnf)
    {origPrev dagPrev : List (Clause n)} (hinv : UnfoldInv G.elems origPrev dagPrev)
    {s : SymResStep n} (hval : s.isValid cnf origPrev = true)
    (hmemG : ∀ idx π c, s = .sym idx π c → π ∈ G.elems)
    (k : Nat) (gs : List (SignedPerm n))
    (hgs : ∀ (j : Nat) (g : SignedPerm n), gs[j]? = some g → G.elems[k + j]? = some g)
    (extra : List (Clause n)) :
    dagStepsValid cnf (dagPrev ++ extra) (unfoldStepRowAux cnf G.elems s k gs) = true := by
  induction gs generalizing k extra with
  | nil => rfl
  | cons g gs ih =>
      dsimp only [unfoldStepRowAux, dagStepsValid]
      rw [Bool.and_eq_true]
      have hg0 : G.elems[k]? = some g := by
        have := hgs 0 g (by rfl)
        simpa using this
      refine ⟨unfoldOneStep_isValid G hinv hval hmemG hg0 extra, ?_⟩
      rw [List.append_assoc]
      refine ih (k + 1) (fun j g' hj => ?_) (extra ++ [(unfoldOneStep cnf G.elems k g s).clause])
      have := hgs (j + 1) g' (by simpa using hj)
      have heq : k + (j + 1) = k + 1 + j := by omega
      rwa [heq] at this

private theorem unfoldStepRowAux_getElem {n : Nat} (cnf : CNF n) (G : List (SignedPerm n))
    (s : SymResStep n) (k : Nat) (gs : List (SignedPerm n)) (j : Nat) (g : SignedPerm n)
    (hgj : gs[j]? = some g) :
    getElem? (unfoldStepRowAux cnf G s k gs) j =
      some (unfoldOneStep cnf G (k + j) g s) := by
  induction gs generalizing k j with
  | nil => simp at hgj
  | cons g₀ rest ih =>
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hgj
          subst hgj
          simp [unfoldStepRowAux]
      | succ j' =>
          simp only [List.getElem?_cons_succ] at hgj ⊢
          dsimp only [unfoldStepRowAux]
          rw [List.getElem?_cons_succ, ih (k + 1) j' hgj]
          have heq : k + 1 + j' = k + (j' + 1) := by omega
          rw [heq]

private theorem unfoldSymSteps_valid {n : Nat} {cnf : CNF n} (G : AutSubgroupList cnf)
    (ss : List (SymResStep n))
    (origPrev dagPrev : List (Clause n))
    (hinv : UnfoldInv G.elems origPrev dagPrev)
    (hval : symStepsValid cnf origPrev ss = true)
    (hmemG : ∀ s ∈ ss, ∀ idx π c, s = .sym idx π c → π ∈ G.elems) :
    dagStepsValid cnf dagPrev (unfoldSymSteps cnf G.elems ss) = true := by
  induction ss generalizing origPrev dagPrev with
  | nil => rfl
  | cons s ss ih =>
      dsimp only [symStepsValid] at hval
      rw [Bool.and_eq_true] at hval
      dsimp only [unfoldSymSteps]
      have hrow_val : dagStepsValid cnf dagPrev (unfoldStepRow cnf G.elems s) = true := by
        dsimp only [unfoldStepRow]
        have := unfoldStepRowAux_valid G hinv hval.1
          (hmemG s List.mem_cons_self) 0 G.elems (fun j g hj => by simpa using hj) []
        simpa using this
      refine dagStepsValid_append hrow_val ?_
      apply ih (origPrev ++ [s.clause])
        (dagPrev ++ (unfoldStepRow cnf G.elems s).map DAGResStep.clause)
      · refine ⟨?_, ?_⟩
        · simp only [List.length_append, List.length_map, unfoldStepRow_length,
            List.length_singleton, hinv.1, Nat.add_mul, Nat.one_mul]
        · intro t c ht k g hgk
          have hlt_k : k < G.elems.length := (List.getElem?_eq_some_iff.mp hgk).1
          cases hcmp : decide (t < origPrev.length) with
          | true =>
              have ht_old : t < origPrev.length := of_decide_eq_true hcmp
              rw [List.getElem?_append_left ht_old] at ht
              obtain ⟨d, hd, heqd⟩ := hinv.2 t c ht k g hgk
              have hlt_dag : t * G.elems.length + k < dagPrev.length := by
                rw [hinv.1]
                have : (t + 1) * G.elems.length ≤ origPrev.length * G.elems.length :=
                  Nat.mul_le_mul_right _ ht_old
                rw [Nat.add_mul, Nat.one_mul] at this
                omega
              refine ⟨d, ?_, heqd⟩
              rw [List.getElem?_append_left hlt_dag]
              exact hd
          | false =>
              have ht_old : ¬ t < origPrev.length := of_decide_eq_false hcmp
              have ht_len : t < origPrev.length + 1 := by
                have := (List.getElem?_eq_some_iff.mp ht).1
                simpa using this
              have ht_eq : t = origPrev.length := by omega
              subst ht_eq
              rw [List.getElem?_append_right (Nat.le_refl _)] at ht
              simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at ht
              subst ht
              have hge : dagPrev.length ≤ origPrev.length * G.elems.length + k := by
                rw [hinv.1]; omega
              rw [List.getElem?_append_right hge]
              have hsub : origPrev.length * G.elems.length + k - dagPrev.length = k := by
                rw [hinv.1]; omega
              rw [hsub, List.getElem?_map]
              have hstep := unfoldStepRowAux_getElem cnf G.elems s 0 G.elems k g hgk
              dsimp only [unfoldStepRow]
              rw [hstep]
              simp only [Option.map_some, Nat.zero_add]
              refine ⟨(unfoldOneStep cnf G.elems k g s).clause, rfl, ?_⟩
              refine unfoldOneStep_clauseEquiv cnf G k g (List.mem_of_getElem? hgk) s ?_
              intro c' hs'
              subst hs'
              exact decide_eq_true_eq.mp hval.1
      · exact hval.2
      · exact fun x hx => hmemG x (List.mem_cons_of_mem _ hx)

private theorem unfoldSymSteps_mem_width {n : Nat} {cnf : CNF n} (G : AutSubgroupList cnf)
    (ss : List (SymResStep n))
    (hax : ∀ s ∈ ss, ∀ c, s = .axiomClause c → c ∈ cnf) :
    ∀ d ∈ unfoldSymSteps cnf G.elems ss, clauseWidth d.clause ≤ symStepsWidth ss := by
  intro d hd
  have hex : ∃ s ∈ ss, ∃ k, ∃ g ∈ G.elems, d = unfoldOneStep cnf G.elems k g s := by
    induction ss with
    | nil => cases hd
    | cons s ss ih =>
        dsimp only [unfoldSymSteps] at hd
        rcases List.mem_append.mp hd with hrow | hrest
        · have hrow_mem : ∀ (k0 : Nat) (gs : List (SignedPerm n)),
              (∀ g ∈ gs, g ∈ G.elems) →
              d ∈ unfoldStepRowAux cnf G.elems s k0 gs →
              ∃ k, ∃ g ∈ G.elems, d = unfoldOneStep cnf G.elems k g s := by
            intro k0 gs hsub hdm
            induction gs generalizing k0 with
            | nil => cases hdm
            | cons g gs ihg =>
                rcases List.mem_cons.mp hdm with rfl | hdm'
                · exact ⟨k0, g, hsub g List.mem_cons_self, rfl⟩
                · exact ihg (k0 + 1) (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hdm'
          obtain ⟨k, g, hg, rfl⟩ := hrow_mem 0 G.elems (fun _ hx => hx) hrow
          exact ⟨s, List.mem_cons_self, k, g, hg, rfl⟩
        · obtain ⟨s', hs', k, g, hg, rfl⟩ := ih (fun x hx => hax x (List.mem_cons_of_mem _ hx)) hrest
          exact ⟨s', List.mem_cons_of_mem _ hs', k, g, hg, rfl⟩
  obtain ⟨s, hs, k, g, hg, rfl⟩ := hex
  exact Nat.le_trans (unfoldOneStep_width_le cnf G k g hg s (hax s hs))
    (clauseWidth_le_symStepsWidth hs)

private theorem symStepsValid_axiom_mem {n : Nat} {cnf : CNF n} (ss : List (SymResStep n))
    (prev : List (Clause n)) (hval : symStepsValid cnf prev ss = true) :
    ∀ s ∈ ss, ∀ c, s = .axiomClause c → c ∈ cnf := by
  induction ss generalizing prev with
  | nil => intro _ hs; cases hs
  | cons s ss ih =>
      dsimp only [symStepsValid] at hval
      rw [Bool.and_eq_true] at hval
      intro x hx c hxc
      rcases List.mem_cons.mp hx with rfl | hmem
      · subst hxc
        exact decide_eq_true_eq.mp hval.1
      · exact ih (prev ++ [s.clause]) hval.2 x hmem c hxc

/-- **Bounded-Automorphism-Group Quotient Unfolding (`symRes_to_dagRes_of_aut_bound`):**
Given any finite composition-closed subgroup list `G : AutSubgroupList cnf` containing every
symmetry applied in `π : SymResProof cnf`, `π` unfolds constructively into a standard
`DAGResProof cnf` of size **`= G.elems.length * π.size`** (hence `≤ B * π.size` whenever
`G.elems.length ≤ B`) and width **`≤ π.width`**. -/
def symResUnfoldToDAG {n : Nat} {cnf : CNF n} (G : AutSubgroupList cnf)
    (π : SymResProof cnf)
    (hmemG : ∀ s ∈ π.steps, ∀ idx p c, s = .sym idx p c → p ∈ G.elems) :
    DAGResProof cnf := by
  let steps' := unfoldSymSteps cnf G.elems π.steps
  have hval' : dagStepsValid cnf [] steps' = true :=
    unfoldSymSteps_valid G π.steps [] [] ⟨by simp, fun _ _ h => by simp at h⟩ π.valid hmemG
  have hne' : steps' ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    dsimp only [steps'] at hlen
    rw [unfoldSymSteps_length, List.length_nil] at hlen
    have h1 := List.length_pos_of_ne_nil π.nonempty
    have h2 := List.length_pos_of_ne_nil G.nonempty
    have h3 : 0 < π.steps.length * G.elems.length := Nat.mul_pos h1 h2
    omega
  have hlast' : (steps'.getLast hne').clause = [] := by
    have hlen_eq : steps'.length = π.steps.length * G.elems.length :=
      unfoldSymSteps_length cnf G.elems π.steps
    have hG_pos : 0 < G.elems.length := List.length_pos_of_ne_nil G.nonempty
    have hS_pos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hsplit : ∃ pref sLast, π.steps = pref ++ [sLast] :=
      ⟨π.steps.dropLast, π.steps.getLast π.nonempty, (List.dropLast_append_getLast π.nonempty).symm⟩
    obtain ⟨pref, sLast, hsteps_eq⟩ := hsplit
    have hsLast_cl : sLast.clause = [] := by
      have hg : π.steps.getLast π.nonempty = sLast := by
        simp [hsteps_eq]
      rw [← hg]; exact π.last_nil
    have hunfold_app : ∀ (a b : List (SymResStep n)),
        unfoldSymSteps cnf G.elems (a ++ b) =
        unfoldSymSteps cnf G.elems a ++ unfoldSymSteps cnf G.elems b := by
      intro a b
      induction a with
      | nil => rfl
      | cons x xs ih => simp [unfoldSymSteps, ih, List.append_assoc]
    have hsteps'_eq : steps' =
        unfoldSymSteps cnf G.elems pref ++ unfoldStepRow cnf G.elems sLast := by
      dsimp only [steps']
      rw [hsteps_eq, hunfold_app]
      simp [unfoldSymSteps]
    have hrow_ne : unfoldStepRow cnf G.elems sLast ≠ [] := by
      intro hnil
      have h0 := congrArg List.length hnil
      rw [unfoldStepRow_length, List.length_nil] at h0
      omega
    have hgl : steps'.getLast hne' = (unfoldStepRow cnf G.elems sLast).getLast hrow_ne := by
      have : ∀ (l₁ l₂ : List (DAGResStep n)) (h₂ : l₂ ≠ []) (h₁₂ : l₁ ++ l₂ ≠ []),
          (l₁ ++ l₂).getLast h₁₂ = l₂.getLast h₂ := fun _ _ h₂ h₁₂ =>
        List.getLast_append_of_ne_nil h₁₂ h₂
      have htmp : (unfoldSymSteps cnf G.elems pref ++ unfoldStepRow cnf G.elems sLast).getLast
          (by rw [← hsteps'_eq]; exact hne') =
          (unfoldStepRow cnf G.elems sLast).getLast hrow_ne :=
        this _ _ hrow_ne _
      simpa only [← hsteps'_eq] using htmp
    rw [hgl]
    have hmem_row : (unfoldStepRow cnf G.elems sLast).getLast hrow_ne ∈
        unfoldStepRow cnf G.elems sLast := List.getLast_mem hrow_ne
    have hrow_ex : ∀ (k0 : Nat) (gs : List (SignedPerm n)) (d : DAGResStep n),
        (∀ g ∈ gs, g ∈ G.elems) →
        d ∈ unfoldStepRowAux cnf G.elems sLast k0 gs →
        ∃ k, ∃ g ∈ G.elems, d = unfoldOneStep cnf G.elems k g sLast := by
      intro k0 gs d hsub hdm
      induction gs generalizing k0 with
      | nil => cases hdm
      | cons g gs ihg =>
          rcases List.mem_cons.mp hdm with rfl | hdm'
          · exact ⟨k0, g, hsub g List.mem_cons_self, rfl⟩
          · exact ihg (k0 + 1) (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hdm'
    obtain ⟨k, g, hg, hd_eq⟩ := hrow_ex 0 G.elems _ (fun _ hx => hx) hmem_row
    rw [hd_eq]
    have hax : ∀ c, sLast = .axiomClause c → c ∈ cnf :=
      symStepsValid_axiom_mem π.steps [] π.valid sLast
        (by rw [hsteps_eq]; exact List.mem_append_right _ List.mem_cons_self)
    have heq := unfoldOneStep_clauseEquiv cnf G k g hg sLast hax
    rw [hsLast_cl, SignedPerm.actClause_nil] at heq
    cases hcl : (unfoldOneStep cnf G.elems k g sLast).clause with
    | nil => rfl
    | cons lt rest =>
        have : lt ∈ ([] : Clause n) := (heq lt).mp (by rw [hcl]; exact List.mem_cons_self)
        cases this
  exact ⟨steps', hval', hne', hlast'⟩

/-- **Bounded-Automorphism-Group Quotient Lemma (`symRes_to_dagRes_of_aut_bound`):**
If `G : AutSubgroupList cnf` has `G.elems.length ≤ B` and contains every symmetry used in
`π : SymResProof cnf`, then `π` unfolds constructively into a `DAGResProof cnf` of size `≤ B * π.size`
and width `≤ π.width`. -/
theorem symRes_to_dagRes_of_aut_bound {n B : Nat} {cnf : CNF n}
    (G : AutSubgroupList cnf) (hB : G.elems.length ≤ B)
    (π : SymResProof cnf)
    (hmemG : ∀ s ∈ π.steps, ∀ idx p c, s = .sym idx p c → p ∈ G.elems) :
    ∃ π' : DAGResProof cnf,
      π'.size = π.size * G.elems.length ∧
      π'.size ≤ B * π.size ∧
      π'.width ≤ π.width := by
  let π' := symResUnfoldToDAG G π hmemG
  have hsteps : π'.steps = unfoldSymSteps cnf G.elems π.steps := rfl
  have hsz : π'.size = π.size * G.elems.length := by
    dsimp only [DAGResProof.size, SymResProof.size]
    rw [hsteps]
    exact unfoldSymSteps_length cnf G.elems π.steps
  have hle : π'.size ≤ B * π.size := by
    rw [hsz, Nat.mul_comm]
    exact Nat.mul_le_mul_right π.size hB
  have hw : π'.width ≤ π.width := by
    dsimp only [DAGResProof.width, SymResProof.width]
    rw [hsteps]
    exact dagStepsWidth_le_of_all (unfoldSymSteps_mem_width G π.steps
      (symStepsValid_axiom_mem π.steps [] π.valid))
  exact ⟨π', hsz, hle, hw⟩

/-- **Strict Automorphism-Triviality Collapse (`symRes_eq_dagRes_of_rigid`):**
Whenever `cnf` is rigid (`IsRigidCNF cnf`, i.e., `Aut(cnf) = {id}`), every `SymResProof cnf`
collapses constructively step-for-step into a `DAGResProof cnf` of the **exact same size**
(`π'.size = π.size`) and width at most `π.width`. -/
theorem symRes_eq_dagRes_of_rigid {n : Nat} {cnf : CNF n}
    (hrigid : IsRigidCNF cnf) (π : SymResProof cnf) :
    ∃ π' : DAGResProof cnf, π'.size = π.size ∧ π'.width ≤ π.width := by
  let G : AutSubgroupList cnf :=
    { elems := [SignedPerm.id n]
      nonempty := List.cons_ne_nil _ _
      all_aut := fun g hg => by
        rw [List.mem_singleton.mp hg]
        exact isCNFAutomorphism_id cnf
      id_mem := List.mem_cons_self
      comp_closed := fun g₁ hg₁ g₂ hg₂ => by
        rw [List.mem_singleton.mp hg₁, List.mem_singleton.mp hg₂, SignedPerm.id_comp]
        exact List.mem_cons_self }
  have hmemG : ∀ s ∈ π.steps, ∀ idx p c, s = .sym idx p c → p ∈ G.elems := by
    intro s hs idx p c hseq
    have haut : IsCNFAutomorphism cnf p := by
      have hvalid_s : ∀ (ss : List (SymResStep n)) (prev : List (Clause n)),
          symStepsValid cnf prev ss = true →
          ∀ x ∈ ss, ∀ idx' p' c', x = .sym idx' p' c' → IsCNFAutomorphism cnf p' := by
        intro ss
        induction ss with
        | nil => intro _ _ _ hx; cases hx
        | cons y ys ih =>
            intro prev hv x hx idx' p' c' hxy
            dsimp only [symStepsValid] at hv
            rw [Bool.and_eq_true] at hv
            rcases List.mem_cons.mp hx with rfl | hmem
            · subst hxy
              dsimp only [SymResStep.isValid] at hv
              rw [Bool.and_eq_true] at hv
              exact (isCNFAutBool_eq_true_iff cnf p').mp hv.1.1
            · exact ih (prev ++ [y.clause]) hv.2 x hmem idx' p' c' hxy
      exact hvalid_s π.steps [] π.valid s hs idx p c hseq
    rw [hrigid p haut]
    exact List.mem_cons_self
  obtain ⟨π', hsz, _, hw⟩ := symRes_to_dagRes_of_aut_bound G (Nat.le_refl 1) π hmemG
  refine ⟨π', ?_, hw⟩
  simpa only [G, List.length_singleton, Nat.mul_one] using hsz

end PNP.SymmetryRule
