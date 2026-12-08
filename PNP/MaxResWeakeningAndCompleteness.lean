/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MaxSATResolutionCore

/-!
# `MaxResW`, `TreeRes` Simulation & Completeness, and `DT_1` Exponential `TreeRes`-vs-`MaxRes` Gap

This module formalizes Section 3 of Filmus, Mahajan, Sood, and Vinyals (*SAT 2020*, LNCS 12178,
pp. 295–311, `doi:10.1007/978-3-030-51825-7_21`; *ACM Trans. Comput. Log.* **24**(1):8, 2023,
`doi:10.1145/3565363`):

1. **`MaxResW` (MaxSAT Resolution with Split Weakening `A ↦ A ∨ x, A ∨ ¬x`):**
   - Extends `MaxRes` from `PNP.MaxSATResolutionCore` with the split-weakening rule, proving exact
     `viol_F` invariance (`maxResWDeriv_violCount_eq`), non-tautology preservation, clause-count
     growth bounds, soundness (`maxResWRefutation_sound`), inclusion `MaxRes ≤_p MaxResW`, and
     polynomial simulation by DAG Resolution (`MaxResW ≤_p DAGRes`).
2. **Lemma 3.1 (`size_MaxResW ≤ 2 * size_TreeRes`) & Completeness (`maxResW_complete`):**
   - Compiles any `TreeResProof F` (even non-regular) via `TreeResProof.toDPLL` into a
     `MaxResWRefutation F` of size at most `2 * t.tree.leaves ≤ 2 * t.tree.size` using per-axiom
     top-down split weakening followed by bottom-up pure `MaxRes` resolution.
   - Proves constructive DPLL completeness (`dpll_complete_cf`) and deduces refutational
     completeness of `MaxResW` (`maxResW_complete`) for every unsatisfiable non-tautologous CNF.
3. **Pyramid Pebbling with Sibling Hints (`PebHint(P_h) ◦ OR`) & Linear `MaxRes` Upper Bound
   (Lemma 3.2):**
   - Defines acyclic binary-predecessor pebbling DAGs (`PebDAG`), the height-`h` pyramid
     `pyramidDAG h` (`n = (h + 1) * (h + 2) / 2` vertices), `pebHintCNF`, and general `OR`-gadget
     composition `composeOR`.
   - Constructs an explicit weakening-free `MaxResRefutation (composeOR (pebHintCNF (pyramidDAG h)))`
     of linear size `≤ 8 * pyramidNumV h + 2 = Θ(n)`.
4. **One-Sided Query Complexity `DT_1`, Black Pebbling `bpeb`, & Theorem 3.8 Separation:**
   - Formalizes black pebbling `bpeb(P → w)` on `PebDAG`, proves Cook's (1974) pyramid lower bound
     `h + 1 ≤ bpeb(pyramidDAG h)` (Lemma 3.3) and the intermediate-node inequality
     `bpeb(P → v) ≤ max (bpeb(P → w)) (bpeb(P ∪ {w} → v) + 1)` (Lemma 3.4).
   - Proves `bpeb(G) - 1 ≤ DT_1(Search(pebHintCNF G))` via the path-and-pebble adversarial invariant
     (Lemma 3.5), lifts `DT_1(Search(F))` to a `2 ^ DT_1` lower bound on `TreeResProof (composeOR F)`
     (Lemma 3.7, paired with Pudlák–Impagliazzo Prover–Delayer Lemma 3.6), and deduces Theorem 3.8:
     an exponential `O(h^2)`-vs-`2^h` separation of `MaxRes` (without weakening) and `MaxResW` over
     `TreeRes`.
   - Formalizes the Section 3.1 necessity counterexample `Peb'(P_h) ◦ OR` (all literal signs flipped):
     standard query depth satisfies `h ≤ DT(Search(Peb'(P_h)))`, yet `Peb'(P_h) ◦ OR` admits a
     linear `O(h^2)` `TreeResProof`, proving that `DT_1` cannot be replaced by `DT` in Lemma 3.7.

## References

- Yuval Filmus, Meena Mahajan, Gaurav Sood, and Marc Vinyals (2020/2023), *"MaxSAT Resolution and
  Subcube Sums"*, *SAT 2020* (`doi:10.1007/978-3-030-51825-7_21`) and *ACM Trans. Comput. Log.*
  **24**(1):8 (`doi:10.1145/3565363`, full OA `arXiv:2005.11589v3`).
- Stephen A. Cook (1974), *"An observation on time-storage trade off"*, *J. Comput. System Sci.*
  **9**(3):308–316 (`doi:10.1016/s0022-0000(74)80046-2`).
- Eli Ben-Sasson, Russell Impagliazzo, and Avi Wigderson (2004), *"Near optimal separation of
  tree-like and general resolution"*, *Combinatorica* **24**(4):585–603
  (`doi:10.1007/s00493-004-0036-5`).
- Pavel Pudlák and Russell Impagliazzo (2000), *"A lower bound for DLL algorithms for k-SAT"*,
  *SODA 2000*, pp. 128–136.
-/

set_option autoImplicit false

namespace PNP.MaxResWeakeningAndCompleteness

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.MaxSATResolutionCore

/-! ## Section 1: `MaxResW` (MaxSAT Resolution with Split Weakening) -/

/-- Split-weakening outputs for clause `c` on variable `v`: `[v ∨ c, ¬v ∨ c]` after deduplicating
literals and dropping tautologies. -/
def splitWeakenOutputs {n : Nat} (v : Fin n) (c : Clause n) : CNF n :=
  dropTauts [dedupLits (⟨v, true⟩ :: c), dedupLits (⟨v, false⟩ :: c)]

/-- Exact `viol` preservation of split weakening: `viol(v ∨ c) + viol(¬v ∨ c) = viol(c)`. -/
theorem violCount_splitWeakenOutputs {n : Nat} (v : Fin n) (c : Clause n) (a : Assignment n) :
    violCount (splitWeakenOutputs v c) a = violClause c a := by
  dsimp only [splitWeakenOutputs]
  rw [violCount_dropTauts, violCount_cons, violCount_cons, violCount_nil,
    violClause_dedupLits, violClause_dedupLits, Nat.add_zero]
  simp only [violClause, Clause.eval_cons, Lit.eval]
  by_cases hv : a v = true <;> by_cases hc : c.eval a = true <;> simp [hv, hc]

/-- Every clause emitted by `splitWeakenOutputs` is non-tautologous. -/
theorem isTautClause_of_mem_splitWeakenOutputs {n : Nat} {v : Fin n} {c d : Clause n}
    (hd : d ∈ splitWeakenOutputs v c) : IsTautClause d = false :=
  isTautClause_of_mem_dropTauts hd

/-- `splitWeakenOutputs` emits at most `2` clauses. -/
theorem splitWeakenOutputs_length_le {n : Nat} (v : Fin n) (c : Clause n) :
    (splitWeakenOutputs v c).length ≤ 2 := by
  dsimp only [splitWeakenOutputs, dropTauts]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_refl 2)

/-- A single split-weakening step replacing `c ∈ F` with `splitWeakenOutputs v c`. -/
structure SplitWeakenStep {n : Nat} (F F' : CNF n) where
  pivot : Fin n
  clause : Clause n
  nontaut : IsTautClause clause = false
  clause_mem : clause ∈ F
  next_perm : F'.Perm (splitWeakenOutputs pivot clause ++ removeFirst clause F)

/-- Exact `viol` invariance of a `SplitWeakenStep`. -/
theorem splitWeakenStep_violCount_eq {n : Nat} {F F' : CNF n} (st : SplitWeakenStep F F')
    (a : Assignment n) : violCount F' a = violCount F a := by
  rw [violCount_perm st.next_perm a, violCount_append, violCount_splitWeakenOutputs,
    ← violCount_eq_add_removeFirst st.clause_mem a]

/-- Non-tautology preservation of a `SplitWeakenStep`. -/
theorem splitWeakenStep_preserves_nontaut {n : Nat} {F F' : CNF n} (st : SplitWeakenStep F F')
    (hnt : ∀ c ∈ F, IsTautClause c = false) : ∀ c ∈ F', IsTautClause c = false := by
  intro c hc
  rcases List.mem_append.mp (st.next_perm.subset hc) with hout | hrem
  · exact isTautClause_of_mem_splitWeakenOutputs hout
  · exact hnt c ((perm_cons_removeFirst st.clause_mem).symm.subset (List.mem_cons_of_mem _ hrem))

/-- Single split-weakening step increases clause count by at most `1`. -/
theorem splitWeakenStep_length_le {n : Nat} {F F' : CNF n} (st : SplitWeakenStep F F') :
    F'.length ≤ F.length + 1 := by
  have h1 := st.next_perm.length_eq
  have h2 := length_removeFirst_of_mem st.clause_mem
  have h3 := splitWeakenOutputs_length_le st.pivot st.clause
  simp only [List.length_append] at h1
  omega

private theorem removeFirst_append_local {α : Type} [DecidableEq α] {x : α} {xs ys : List α}
    (hx : x ∈ xs) : removeFirst x (xs ++ ys) = removeFirst x xs ++ ys := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
      simp only [List.cons_append, removeFirst]
      by_cases ha : a = x
      · simp [ha]
      · simp only [ha, ↓reduceIte, List.cons_append]
        have hm : x ∈ rest := by
          rcases List.mem_cons.mp hx with rfl | hr
          · exact False.elim (ha rfl)
          · exact hr
        rw [ih hm]

/-- Lift a `SplitWeakenStep` across extra context clauses `E`. -/
def SplitWeakenStep.addContext {n : Nat} {F F' : CNF n} (st : SplitWeakenStep F F') (E : CNF n) :
    SplitWeakenStep (F ++ E) (F' ++ E) where
  pivot := st.pivot
  clause := st.clause
  nontaut := st.nontaut
  clause_mem := List.mem_append_left E st.clause_mem
  next_perm := by
    rw [removeFirst_append_local st.clause_mem, ← List.append_assoc]
    exact st.next_perm.append_right E

/-- A single `MaxResW` inference step: either a `MaxResStep` or a `SplitWeakenStep`. -/
inductive MaxResWStep {n : Nat} (F F' : CNF n) where
  | res (st : MaxResStep F F')
  | weaken (st : SplitWeakenStep F F')

/-- Lift a `MaxResWStep` across extra context clauses `E`. -/
def MaxResWStep.addContext {n : Nat} {F F' : CNF n} :
    MaxResWStep F F' → (E : CNF n) → MaxResWStep (F ++ E) (F' ++ E)
  | .res st, E => .res (st.addContext E)
  | .weaken st, E => .weaken (st.addContext E)

/-- Multi-step `MaxResW` derivation `F₀ ⊢_MaxResW F_s`. -/
inductive MaxResWDeriv {n : Nat} : CNF n → CNF n → Type where
  | refl (F : CNF n) : MaxResWDeriv F F
  | step {F₀ F₁ F₂ : CNF n} (st : MaxResWStep F₀ F₁) (rest : MaxResWDeriv F₁ F₂) :
      MaxResWDeriv F₀ F₂

/-- Step count (size) of a `MaxResWDeriv`. -/
def MaxResWDeriv.size {n : Nat} {F₀ F₁ : CNF n} : MaxResWDeriv F₀ F₁ → Nat
  | .refl _ => 0
  | .step _ rest => 1 + rest.size

/-- Transitive composition of two `MaxResWDeriv` derivations. -/
def MaxResWDeriv.append {n : Nat} {F₀ F₁ F₂ : CNF n} :
    MaxResWDeriv F₀ F₁ → MaxResWDeriv F₁ F₂ → MaxResWDeriv F₀ F₂
  | .refl _, d₂ => d₂
  | .step st rest, d₂ => .step st (rest.append d₂)

/-- Step count is additive under `MaxResWDeriv.append`. -/
theorem MaxResWDeriv.size_append {n : Nat} {F₀ F₁ F₂ : CNF n}
    (d₁ : MaxResWDeriv F₀ F₁) (d₂ : MaxResWDeriv F₁ F₂) :
    (d₁.append d₂).size = d₁.size + d₂.size := by
  induction d₁ with
  | refl _ => simp [append, size]
  | step _ _ ih => simp only [append, size, ih]; omega

/-- Context monotonicity for `MaxResWDeriv`. -/
def MaxResWDeriv.addContext {n : Nat} {F₀ F₁ : CNF n} :
    MaxResWDeriv F₀ F₁ → (E : CNF n) → MaxResWDeriv (F₀ ++ E) (F₁ ++ E)
  | .refl F, E => .refl (F ++ E)
  | .step st rest, E => .step (st.addContext E) (rest.addContext E)

/-- Context lifting preserves step count. -/
theorem MaxResWDeriv.size_addContext {n : Nat} {F₀ F₁ : CNF n}
    (d : MaxResWDeriv F₀ F₁) (E : CNF n) :
    (d.addContext E).size = d.size := by
  induction d with
  | refl _ => rfl
  | step _ _ ih => simp only [addContext, size, ih]

/-- Transport a `SplitWeakenStep` across an initial multiset permutation `F₀'.Perm F₀`. -/
def SplitWeakenStep.permLeft {n : Nat} {F₀ F₀' F₁ : CNF n} (hp : F₀'.Perm F₀)
    (st : SplitWeakenStep F₀ F₁) : SplitWeakenStep F₀' F₁ where
  pivot := st.pivot
  clause := st.clause
  nontaut := st.nontaut
  clause_mem := hp.symm.subset st.clause_mem
  next_perm := by
    have hr : (removeFirst st.clause F₀).Perm (removeFirst st.clause F₀') :=
      perm_removeFirst_of_perm hp.symm st.clause_mem
    exact st.next_perm.trans (hr.append_left _)

/-- Transport a `MaxResWStep` across an initial multiset permutation `F₀'.Perm F₀`. -/
def MaxResWStep.permLeft {n : Nat} {F₀ F₀' F₁ : CNF n} (hp : F₀'.Perm F₀) :
    MaxResWStep F₀ F₁ → MaxResWStep F₀' F₁
  | .res st => .res (maxResStepPermLeft hp st)
  | .weaken st => .weaken (st.permLeft hp)

/-- Transport a `MaxResWDeriv` across an initial permutation with exact size preservation. -/
theorem maxResWDeriv_permLeft {n : Nat} {F₀ F₀' F₁ : CNF n} (hp : F₀'.Perm F₀)
    (d : MaxResWDeriv F₀ F₁) :
    ∃ F₁' : CNF n, F₁'.Perm F₁ ∧ ∃ d' : MaxResWDeriv F₀' F₁', d'.size = d.size := by
  cases d with
  | refl _ => exact ⟨F₀', hp, .refl F₀', rfl⟩
  | step st rest => exact ⟨F₁, List.Perm.refl _, .step (st.permLeft hp) rest, rfl⟩

/-- Embed any pure `MaxResDeriv` into `MaxResWDeriv` preserving exact step count. -/
def maxResDerivToMaxResW {n : Nat} {F₀ F₁ : CNF n} :
    MaxResDeriv F₀ F₁ → MaxResWDeriv F₀ F₁
  | .refl F => .refl F
  | .step st rest => .step (.res st) (maxResDerivToMaxResW rest)

/-- Embedding `MaxResDeriv` into `MaxResWDeriv` preserves exact step count. -/
@[simp] theorem maxResDerivToMaxResW_size {n : Nat} {F₀ F₁ : CNF n}
    (d : MaxResDeriv F₀ F₁) : (maxResDerivToMaxResW d).size = d.size := by
  induction d with
  | refl _ => rfl
  | step _ _ ih => simp only [maxResDerivToMaxResW, MaxResWDeriv.size, MaxResDeriv.size, ih]

/-- **Exact Multi-Step `viol_F` Invariance for `MaxResW` (`maxResWDeriv_violCount_eq`):**
Every `MaxResW` derivation preserves `violCount` identically on every truth assignment. -/
theorem maxResWDeriv_violCount_eq {n : Nat} {F₀ F₁ : CNF n} (d : MaxResWDeriv F₀ F₁)
    (a : Assignment n) : violCount F₁ a = violCount F₀ a := by
  induction d with
  | refl _ => rfl
  | step st _ ih =>
      rw [ih]
      cases st with
      | res s => exact maxResStep_violCount_eq s a
      | weaken s => exact splitWeakenStep_violCount_eq s a

/-- Non-tautology preservation for `MaxResWDeriv`. -/
theorem maxResWDeriv_preserves_nontaut {n : Nat} {F₀ F₁ : CNF n} (d : MaxResWDeriv F₀ F₁)
    (hnt : ∀ c ∈ F₀, IsTautClause c = false) : ∀ c ∈ F₁, IsTautClause c = false := by
  induction d with
  | refl _ => exact hnt
  | step st _ ih =>
      apply ih
      cases st with
      | res s => exact maxResStep_preserves_nontaut s hnt
      | weaken s => exact splitWeakenStep_preserves_nontaut s hnt

/-- Clause-count growth bound for `MaxResWDeriv`: `F₁.length ≤ F₀.length + max (n - 2) 1 * d.size`. -/
theorem maxResWDeriv_length_le {n : Nat} {F₀ F₁ : CNF n} (d : MaxResWDeriv F₀ F₁) :
    F₁.length ≤ F₀.length + max (n - 2) 1 * d.size := by
  induction d with
  | refl _ => simp [MaxResWDeriv.size]
  | step st rest ih =>
      simp only [MaxResWDeriv.size]
      have hmul : max (n - 2) 1 * (1 + rest.size) = max (n - 2) 1 + max (n - 2) 1 * rest.size := by
        rw [Nat.mul_add, Nat.mul_one]
      cases st with
      | res s =>
          have hs := maxResStep_length_le s
          have hm : n - 2 ≤ max (n - 2) 1 := Nat.le_max_left _ _
          omega
      | weaken s =>
          have hs := splitWeakenStep_length_le s
          have hm : 1 ≤ max (n - 2) 1 := Nat.le_max_right _ _
          omega

/-- A `MaxResW` refutation of `F`: a `MaxResWDeriv` deriving a multiset containing `[]`. -/
structure MaxResWRefutation {n : Nat} (F : CNF n) where
  final : CNF n
  deriv : MaxResWDeriv F final
  has_empty : ([] : Clause n) ∈ final

/-- Step count (size) of a `MaxResWRefutation`. -/
def MaxResWRefutation.size {n : Nat} {F : CNF n} (π : MaxResWRefutation F) : Nat :=
  π.deriv.size

/-- Embed any `MaxResRefutation` directly into `MaxResWRefutation` with identical size. -/
def maxResRefutationToMaxResW {n : Nat} {F : CNF n} (π : MaxResRefutation F) :
    MaxResWRefutation F :=
  ⟨π.final, maxResDerivToMaxResW π.deriv, π.has_empty⟩

/-- Embedding `MaxResRefutation` into `MaxResWRefutation` preserves exact size. -/
@[simp] theorem maxResRefutationToMaxResW_size {n : Nat} {F : CNF n} (π : MaxResRefutation F) :
    (maxResRefutationToMaxResW π).size = π.size :=
  maxResDerivToMaxResW_size π.deriv

/-- **Unconditional Soundness of `MaxResW` (`maxResWRefutation_sound`):**
Any `MaxResWRefutation F` certifies `F.Unsatisfiable`. -/
theorem maxResWRefutation_sound {n : Nat} {F : CNF n} (π : MaxResWRefutation F) :
    F.Unsatisfiable := by
  rw [unsat_iff_one_le_violCount]
  intro a
  rw [← maxResWDeriv_violCount_eq π.deriv a, violCount_eq_add_removeFirst π.has_empty a,
    violClause_nil]
  omega

/-- Word-level soundness of `MaxResWRefutation` against `OptimalProofSystems.unSatWord`. -/
theorem maxResWRefutation_sound_unSatWord {n : Nat} {F : CNF n} (π : MaxResWRefutation F) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (CNF.toFormula F)) = true :=
  (CNF.unsat_iff_unSatWord F).mp (maxResWRefutation_sound π)

/-! ## Section 2: Lemma 3.1 (`size_MaxResW ≤ 2 * size_TreeRes`) & Completeness -/

/-- Count how many leaves of a `DPLLTree` are labeled by clause `A`. -/
def dpllLeafCount {n : Nat} (A : Clause n) : DPLLTree n → Nat
  | .falsified c => if c = A then 1 else 0
  | .branch _ l r => dpllLeafCount A l + dpllLeafCount A r

/-- List of all clause labels appearing at the leaves of a `DPLLTree` (with multiplicity). -/
def dpllLeafClauses {n : Nat} : DPLLTree n → CNF n
  | .falsified c => [c]
  | .branch _ l r => dpllLeafClauses l ++ dpllLeafClauses r

/-- `dpllLeafClauses t` has length equal to `t.leaves`. -/
theorem dpllLeafClauses_length {n : Nat} (t : DPLLTree n) :
    (dpllLeafClauses t).length = t.leaves := by
  induction t with
  | falsified _ => rfl
  | branch _ _ _ ihL ihR => simp only [dpllLeafClauses, DPLLTree.leaves, List.length_append, ihL, ihR]

/-- `dpllLeafCount A t` equals `countEq (dpllLeafClauses t) A`. -/
theorem dpllLeafCount_eq_countEq {n : Nat} (A : Clause n) (t : DPLLTree n) :
    dpllLeafCount A t = countEq (dpllLeafClauses t) A := by
  induction t with
  | falsified c =>
      simp only [dpllLeafCount, dpllLeafClauses, countEq]
      by_cases h : c = A <;> simp [h]
  | branch _ l r ihL ihR =>
      simp only [dpllLeafCount, dpllLeafClauses, ihL, ihR]
      have hadd : ∀ (xs ys : List (Clause n)), countEq (xs ++ ys) A = countEq xs A + countEq ys A := by
        intro xs ys
        induction xs with
        | nil => simp [countEq]
        | cons x rest ih =>
            simp only [List.cons_append, countEq]
            by_cases h : x = A
            · simp [h, ih]; omega
            · simp [h, ih]
      exact (hadd _ _).symm

/-- Every leaf clause in a valid `DPLLTree` belongs to `cnf`. -/
theorem mem_cnf_of_mem_dpllLeafClauses {n : Nat} {cnf : CNF n} {ρ : PartialAssign n}
    {t : DPLLTree n} (hv : t.isValid cnf ρ = true) {c : Clause n} (hc : c ∈ dpllLeafClauses t) :
    c ∈ cnf := by
  induction t generalizing ρ with
  | falsified d =>
      simp only [dpllLeafClauses, List.mem_singleton] at hc
      subst hc
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.1
  | branch v l r ihL ihR =>
      simp only [DPLLTree.isValid, Bool.and_eq_true] at hv
      rcases List.mem_append.mp hc with hl | hr
      · exact ihL hv.1.2 hl
      · exact ihR hv.2 hr

/-- Predicate stating that every literal of clause `A` is falsified whenever `A` is used as a leaf
in `t` under path extensions of `ρ`. -/
def ValidAtLeaves {n : Nat} (A : Clause n) (target : Clause n) : PartialAssign n → DPLLTree n → Prop
  | ρ, .falsified c => c = A → target.falsifiedBy ρ = true
  | ρ, .branch v l r =>
      ValidAtLeaves A target (assignSet ρ v false) l ∧
      ValidAtLeaves A target (assignSet ρ v true) r

private theorem validAtLeaves_of_dpll_valid {n : Nat} {cnf : CNF n} (A : Clause n)
    (ρ : PartialAssign n) (t : DPLLTree n) (hv : t.isValid cnf ρ = true) :
    ValidAtLeaves A A ρ t := by
  induction t generalizing ρ with
  | falsified c =>
      intro heq
      subst heq
      simp only [DPLLTree.isValid, Bool.and_eq_true] at hv
      exact hv.2
  | branch v l r ihL ihR =>
      simp only [DPLLTree.isValid, Bool.and_eq_true] at hv
      exact ⟨ihL _ hv.1.2, ihR _ hv.2⟩

/-- A literal `⟨v, b⟩` cannot appear in a clause falsified at some `A`-leaf below a partial
assignment `ρ` where `ρ v = some b` and `t` is valid at `ρ`. -/
private theorem not_mem_of_validAtLeaves_branch {n : Nat} {cnf : CNF n} {A target : Clause n}
    {ρ : PartialAssign n} {t : DPLLTree n} {v : Fin n} {b : Bool}
    (hv : t.isValid cnf ρ = true)
    (hval : ValidAtLeaves A target ρ t) (hρv : ρ v = some b)
    (hcnt : 0 < dpllLeafCount A t) :
    ⟨v, b⟩ ∉ target := by
  induction t generalizing ρ with
  | falsified c =>
      dsimp only [dpllLeafCount] at hcnt
      by_cases hca : c = A
      · have hf : target.falsifiedBy ρ = true := hval hca
        intro hmem
        have hlt := (Clause.falsifiedBy_iff ρ target).mp hf ⟨v, b⟩ hmem
        rw [hρv] at hlt
        cases b <;> cases hlt
      · simp only [hca, ↓reduceIte] at hcnt; omega
  | branch u l r ihL ihR =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      have huv : v ≠ u := by
        intro heq; subst heq; rw [hv.1.1] at hρv; cases hρv
      dsimp only [dpllLeafCount] at hcnt
      have hsetF : assignSet ρ u false v = some b := by
        dsimp only [assignSet]; simp only [huv, ↓reduceIte]; exact hρv
      have hsetT : assignSet ρ u true v = some b := by
        dsimp only [assignSet]; simp only [huv, ↓reduceIte]; exact hρv
      by_cases hl : 0 < dpllLeafCount A l
      · exact ihL hv.1.2 hval.1 hsetF hl
      · exact ihR hv.2 hval.2 hsetT (by omega)

/-- Predicate stating that `cs` supplies one non-tautologous clause falsified at each leaf of `t`
labeled by an axiom in `As` (and no clauses at other leaves). -/
def SetLeafCover {n : Nat} (As : CNF n) : DPLLTree n → PartialAssign n → CNF n → Prop
  | .falsified c, ρ, cs =>
      if c ∈ As then ∃ d, cs = [d] ∧ IsTautClause d = false ∧ d.falsifiedBy ρ = true
      else cs = []
  | .branch v l r, ρ, cs =>
      ∃ csL csR, cs.Perm (csL ++ csR) ∧
        SetLeafCover As l (assignSet ρ v false) csL ∧
        SetLeafCover As r (assignSet ρ v true) csR

/-- Full leaf cover: `cs` supplies one non-tautologous falsified clause for every leaf of `t`. -/
def LeafCover {n : Nat} : DPLLTree n → PartialAssign n → CNF n → Prop
  | .falsified _, ρ, cs =>
      ∃ d, cs = [d] ∧ IsTautClause d = false ∧ d.falsifiedBy ρ = true
  | .branch v l r, ρ, cs =>
      ∃ csL csR, cs.Perm (csL ++ csR) ∧
        LeafCover l (assignSet ρ v false) csL ∧
        LeafCover r (assignSet ρ v true) csR

private theorem setLeafCover_perm {n : Nat} {As : CNF n} {t : DPLLTree n} {ρ : PartialAssign n}
    {cs₁ cs₂ : CNF n} (hp : cs₁.Perm cs₂) (hc : SetLeafCover As t ρ cs₁) :
    SetLeafCover As t ρ cs₂ := by
  cases t with
  | falsified c =>
      dsimp only [SetLeafCover] at hc ⊢
      split_ifs at hc ⊢ with hmem
      · obtain ⟨d, rfl, hnt, hf⟩ := hc
        exact ⟨d, (List.Perm.singleton_eq hp).symm, hnt, hf⟩
      · subst hc
        exact (List.Perm.nil_eq hp).symm
  | branch v l r =>
      obtain ⟨csL, csR, hperm, hL, hR⟩ := hc
      exact ⟨csL, csR, hp.symm.trans hperm, hL, hR⟩

private theorem setLeafCover_nil_of_zero {n : Nat} {A : Clause n} {t : DPLLTree n}
    {ρ : PartialAssign n} (h0 : dpllLeafCount A t = 0) :
    SetLeafCover [A] t ρ [] := by
  induction t generalizing ρ with
  | falsified c =>
      simp only [dpllLeafCount] at h0
      have hne : c ≠ A := by
        intro heq; simp [heq] at h0
      simp [SetLeafCover, hne]
  | branch v l r ihL ihR =>
      simp only [dpllLeafCount] at h0
      exact ⟨[], [], List.Perm.refl [], ihL (by omega), ihR (by omega)⟩

private theorem validAtLeaves_cons_lit {n : Nat} {cnf : CNF n} {A target : Clause n}
    {v : Fin n} {b : Bool} {ρ : PartialAssign n} {t : DPLLTree n}
    (hval : ValidAtLeaves A target ρ t) (hρv : ρ v = some b) (hv : t.isValid cnf ρ = true) :
    ValidAtLeaves A (dedupLits (⟨v, !b⟩ :: target)) ρ t := by
  induction t generalizing ρ with
  | falsified c =>
      intro hca
      have hf := hval hca
      rw [Clause.falsifiedBy_iff] at hf ⊢
      intro lt hlt
      have hmem := mem_dedupLits.mp hlt
      rcases List.mem_cons.mp hmem with rfl | ht
      · simp only [hρv, Bool.not_not]
      · exact hf lt ht
  | branch u l r ihL ihR =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      have huv : v ≠ u := by
        intro heq; subst heq; rw [hv.1.1] at hρv; cases hρv
      have hsetF : assignSet ρ u false v = some b := by
        dsimp only [assignSet]; simp only [huv, ↓reduceIte]; exact hρv
      have hsetT : assignSet ρ u true v = some b := by
        dsimp only [assignSet]; simp only [huv, ↓reduceIte]; exact hρv
      exact ⟨ihL hval.1 hsetF hv.1.2, ihR hval.2 hsetT hv.2⟩

/-- **Per-Axiom Top-Down Split Weakening (`axiom_splitWeaken_cover`):**
Using exactly `dpllLeafCount A t - 1` split-weakening steps, a single non-tautologous clause
`target` (valid at all `A`-leaves of `t`) splits into one non-tautologous falsified clause per
`A`-leaf of `t`. -/
theorem axiom_splitWeaken_cover {n : Nat} {cnf : CNF n} (A : Clause n) :
    ∀ (t : DPLLTree n) (ρ : PartialAssign n) (target : Clause n),
      t.isValid cnf ρ = true →
      IsTautClause target = false →
      ValidAtLeaves A target ρ t →
      0 < dpllLeafCount A t →
      ∃ outs : CNF n, SetLeafCover [A] t ρ outs ∧
        ∃ d : MaxResWDeriv [target] outs, d.size = dpllLeafCount A t - 1 := by
  intro t
  induction t with
  | falsified c =>
      intro ρ target _ hnt hval hcnt
      dsimp only [dpllLeafCount] at hcnt ⊢
      by_cases hca : c = A
      · refine ⟨[target], ?_, .refl [target], ?_⟩
        · simp only [SetLeafCover, List.mem_singleton, hca, ↓reduceIte]
          exact ⟨target, rfl, hnt, hval hca⟩
        · simp [hca, MaxResWDeriv.size]
      · simp only [hca, ↓reduceIte] at hcnt; omega
  | branch v l r ihL ihR =>
      intro ρ target hv hnt hval hcnt
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      dsimp only [dpllLeafCount] at hcnt ⊢
      by_cases hL0 : dpllLeafCount A l = 0
      · have hRpos : 0 < dpllLeafCount A r := by omega
        obtain ⟨outsR, hcovR, dR, hszR⟩ := ihR (assignSet ρ v true) target hv.2 hnt hval.2 hRpos
        refine ⟨outsR, ⟨[], outsR, List.Perm.refl _, setLeafCover_nil_of_zero hL0, hcovR⟩,
          dR, ?_⟩
        omega
      · by_cases hR0 : dpllLeafCount A r = 0
        · have hLpos : 0 < dpllLeafCount A l := by omega
          obtain ⟨outsL, hcovL, dL, hszL⟩ :=
            ihL (assignSet ρ v false) target hv.1.2 hnt hval.1 hLpos
          refine ⟨outsL, ⟨outsL, [], by simp, hcovL, setLeafCover_nil_of_zero hR0⟩, dL, ?_⟩
          omega
        · have hLpos : 0 < dpllLeafCount A l := by omega
          have hRpos : 0 < dpllLeafCount A r := by omega
          have hsetF : assignSet ρ v false v = some false := by
            dsimp only [assignSet]; simp
          have hsetT : assignSet ρ v true v = some true := by
            dsimp only [assignSet]; simp
          have hnf : ⟨v, false⟩ ∉ target :=
            not_mem_of_validAtLeaves_branch hv.1.2 hval.1 hsetF hLpos
          have hnt_v : ⟨v, true⟩ ∉ target :=
            not_mem_of_validAtLeaves_branch hv.2 hval.2 hsetT hRpos
          let tL := dedupLits (⟨v, true⟩ :: target)
          let tR := dedupLits (⟨v, false⟩ :: target)
          have hntL : IsTautClause tL = false := by
            dsimp only [tL]
            rw [isTautClause_dedupLits]
            cases h : IsTautClause (⟨v, true⟩ :: target) with
            | false => rfl
            | true =>
                exfalso
                obtain ⟨u, hu, hnu⟩ := (isTautClause_eq_true_iff _).mp h
                rcases List.mem_cons.mp hu with rfl | huT <;>
                rcases List.mem_cons.mp hnu with h1 | hnuT
                · exact negLit_ne_self _ h1
                · exact hnf (by simpa [negLit] using hnuT)
                · have hnn : u = ⟨v, false⟩ := by
                    have h2 := congrArg negLit h1
                    rw [MaxSATResolutionCore.negLit_negLit] at h2
                    exact h2
                  exact hnf (hnn ▸ huT)
                · have ht : IsTautClause target = true :=
                    (isTautClause_eq_true_iff target).mpr ⟨u, huT, hnuT⟩
                  rw [hnt] at ht; cases ht
          have hntR : IsTautClause tR = false := by
            dsimp only [tR]
            rw [isTautClause_dedupLits]
            cases h : IsTautClause (⟨v, false⟩ :: target) with
            | false => rfl
            | true =>
                exfalso
                obtain ⟨u, hu, hnu⟩ := (isTautClause_eq_true_iff _).mp h
                rcases List.mem_cons.mp hu with rfl | huT <;>
                rcases List.mem_cons.mp hnu with h1 | hnuT
                · exact negLit_ne_self _ h1
                · exact hnt_v (by simpa [negLit] using hnuT)
                · have hnn : u = ⟨v, true⟩ := by
                    have h2 := congrArg negLit h1
                    rw [MaxSATResolutionCore.negLit_negLit] at h2
                    exact h2
                  exact hnt_v (hnn ▸ huT)
                · have ht : IsTautClause target = true :=
                    (isTautClause_eq_true_iff target).mpr ⟨u, huT, hnuT⟩
                  rw [hnt] at ht; cases ht
          have hsplit_eq : splitWeakenOutputs v target = [tL, tR] := by
            simp [splitWeakenOutputs, dropTauts, tL, tR, hntL, hntR]
          have stSplit : SplitWeakenStep [target] [tL, tR] := {
            pivot := v
            clause := target
            nontaut := hnt
            clause_mem := List.mem_cons_self
            next_perm := by simp [hsplit_eq, removeFirst]
          }
          have hvalL : ValidAtLeaves A tL (assignSet ρ v false) l :=
            validAtLeaves_cons_lit hval.1 hsetF hv.1.2
          have hvalR : ValidAtLeaves A tR (assignSet ρ v true) r :=
            validAtLeaves_cons_lit hval.2 hsetT hv.2
          obtain ⟨outsL, hcovL, dL, hszL⟩ := ihL (assignSet ρ v false) tL hv.1.2 hntL hvalL hLpos
          obtain ⟨outsR, hcovR, dR, hszR⟩ := ihR (assignSet ρ v true) tR hv.2 hntR hvalR hRpos
          let dL' : MaxResWDeriv [tL, tR] (outsL ++ [tR]) := dL.addContext [tR]
          have hpMid : (outsL ++ [tR]).Perm ([tR] ++ outsL) := List.perm_append_comm
          obtain ⟨outsFinal, hpFinal, dR', hszR'⟩ :=
            maxResWDeriv_permLeft hpMid (dR.addContext outsL)
          have hcovFinal : SetLeafCover [A] (.branch v l r) ρ outsFinal :=
            ⟨outsL, outsR, hpFinal.trans List.perm_append_comm, hcovL, hcovR⟩
          refine ⟨outsFinal, hcovFinal, .step (.weaken stSplit) (dL'.append dR'), ?_⟩
          simp only [MaxResWDeriv.size, MaxResWDeriv.size_append, dL', MaxResWDeriv.size_addContext,
            hszR', hszL, hszR]
          omega

private theorem setLeafCover_union {n : Nat} {A : Clause n} {As : CNF n}
    (hnin : A ∉ As) {t : DPLLTree n} {ρ : PartialAssign n} {cs₁ cs₂ : CNF n}
    (h₁ : SetLeafCover [A] t ρ cs₁) (h₂ : SetLeafCover As t ρ cs₂) :
    SetLeafCover (A :: As) t ρ (cs₁ ++ cs₂) := by
  induction t generalizing ρ cs₁ cs₂ with
  | falsified c =>
      dsimp only [SetLeafCover] at h₁ h₂ ⊢
      by_cases hca : c = A
      · subst hca
        simp only [List.mem_singleton, ↓reduceIte] at h₁
        simp only [hnin, ↓reduceIte] at h₂
        simp only [List.mem_cons, true_or, ↓reduceIte]
        obtain ⟨d, rfl, hnt, hf⟩ := h₁
        subst h₂
        exact ⟨d, rfl, hnt, hf⟩
      · simp only [List.mem_singleton, hca, ↓reduceIte] at h₁
        subst h₁
        simp only [List.nil_append, List.mem_cons, hca, false_or]
        exact h₂
  | branch v l r ihL ihR =>
      obtain ⟨l₁, r₁, hp₁, hL₁, hR₁⟩ := h₁
      obtain ⟨l₂, r₂, hp₂, hL₂, hR₂⟩ := h₂
      refine ⟨l₁ ++ l₂, r₁ ++ r₂, ?_, ihL hL₁ hL₂, ihR hR₁ hR₂⟩
      have h1 : (cs₁ ++ cs₂).Perm ((l₁ ++ r₁) ++ (l₂ ++ r₂)) := hp₁.append hp₂
      have h2 : ((l₁ ++ r₁) ++ (l₂ ++ r₂)).Perm ((l₁ ++ l₂) ++ (r₁ ++ r₂)) := by
        simp only [List.append_assoc]
        apply List.Perm.append_left
        have hs : (r₁ ++ (l₂ ++ r₂)).Perm ((l₂ ++ r₁) ++ r₂) := by
          rw [← List.append_assoc]
          exact List.perm_append_comm.append_right r₂
        exact hs.trans (by simp [List.append_assoc])
      exact h1.trans h2

private theorem setLeafCover_to_leafCover {n : Nat} {As : CNF n} {t : DPLLTree n}
    {ρ : PartialAssign n} {cs : CNF n}
    (hall : ∀ c ∈ dpllLeafClauses t, c ∈ As) (hc : SetLeafCover As t ρ cs) :
    LeafCover t ρ cs := by
  induction t generalizing ρ cs with
  | falsified c =>
      have hmem : c ∈ As := hall c (by simp [dpllLeafClauses])
      simpa [SetLeafCover, LeafCover, hmem] using hc
  | branch v l r ihL ihR =>
      obtain ⟨csL, csR, hp, hL, hR⟩ := hc
      exact ⟨csL, csR, hp,
        ihL (fun c hc => hall c (List.mem_append_left _ hc)) hL,
        ihR (fun c hc => hall c (List.mem_append_right _ hc)) hR⟩

private theorem splitWeaken_multiAxiom {n : Nat} {cnf : CNF n} (t : DPLLTree n)
    (ρ : PartialAssign n) (hv : t.isValid cnf ρ = true)
    (hnt : ∀ c ∈ cnf, IsTautClause c = false) :
    ∀ (As : CNF n), As.Nodup → (∀ A ∈ As, A ∈ cnf ∧ 0 < dpllLeafCount A t) →
      ∃ outs : CNF n, SetLeafCover As t ρ outs ∧
        ∃ d : MaxResWDeriv As outs,
          d.size + As.length = (As.map (fun A => dpllLeafCount A t)).sum := by
  intro As
  induction As with
  | nil =>
      intro _ _
      refine ⟨[], ?_, .refl [], rfl⟩
      clear hv hnt
      have hnil : ∀ (u : DPLLTree n) (σ : PartialAssign n), SetLeafCover [] u σ [] := by
        intro u
        induction u with
        | falsified _ => intro _; simp [SetLeafCover]
        | branch v l r ihL ihR => intro σ; exact ⟨[], [], List.Perm.refl [], ihL _, ihR _⟩
      exact hnil t ρ
  | cons A rest ih =>
      intro hnd hall
      obtain ⟨hAnin, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hA := hall A List.mem_cons_self
      obtain ⟨outsA, hcovA, dA, hszA⟩ :=
        axiom_splitWeaken_cover A t ρ A hv (hnt A hA.1) (validAtLeaves_of_dpll_valid A ρ t hv) hA.2
      obtain ⟨outsR, hcovR, dR, hszR⟩ :=
        ih hrest_nd (fun B hB => hall B (List.mem_cons_of_mem _ hB))
      let d1 : MaxResWDeriv (A :: rest) (outsA ++ rest) := dA.addContext rest
      have hpMid : (outsA ++ rest).Perm (rest ++ outsA) := List.perm_append_comm
      obtain ⟨outsFinal, hpFinal, d2, hsz2⟩ :=
        maxResWDeriv_permLeft hpMid (dR.addContext outsA)
      have hcovFinal : SetLeafCover (A :: rest) t ρ outsFinal :=
        setLeafCover_perm (hpFinal.trans List.perm_append_comm).symm
          (setLeafCover_union hAnin hcovA hcovR)
      refine ⟨outsFinal, hcovFinal, d1.append d2, ?_⟩
      simp only [MaxResWDeriv.size_append, d1, MaxResWDeriv.size_addContext, hsz2, hszA,
        List.length_cons, List.map_cons, List.sum_cons]
      have hcntA := hA.2
      omega

private theorem sum_countEq_dedup {α : Type} [DecidableEq α] (xs : List α) :
    ∀ (As : List α), As.Nodup → (∀ x ∈ xs, x ∈ As) →
      (As.map (fun a => countEq xs a)).sum = xs.length := by
  intro As hnd hcov
  induction xs generalizing As with
  | nil =>
      induction As with
      | nil => rfl
      | cons a rest _ => simp [countEq]
  | cons y ys ih =>
      have hy : y ∈ As := hcov y List.mem_cons_self
      have hstep : ∀ (bs : List α), bs.Nodup → y ∈ bs →
          (bs.map (fun a => countEq (y :: ys) a)).sum =
            1 + (bs.map (fun a => countEq ys a)).sum := by
        intro bs hndb hyb
        induction bs with
        | nil => cases hyb
        | cons b br ihb =>
            obtain ⟨hbn, hbr⟩ := List.nodup_cons.mp hndb
            simp only [List.map_cons, List.sum_cons]
            by_cases hby : y = b
            · subst hby
              have hhead : countEq (y :: ys) y = 1 + countEq ys y := by simp [countEq]
              have hrest : ∀ z ∈ br, countEq (y :: ys) z = countEq ys z := by
                intro z hz
                have hne : y ≠ z := fun heq => hbn (heq ▸ hz)
                simp [countEq, hne]
              have hmap : br.map (fun a => countEq (y :: ys) a) = br.map (fun a => countEq ys a) :=
                List.map_congr_left hrest
              rw [hhead, hmap]; omega
            · have hyr : y ∈ br := by
                rcases List.mem_cons.mp hyb with rfl | h
                · exact False.elim (hby rfl)
                · exact h
              have hhead : countEq (y :: ys) b = countEq ys b := by simp [countEq, hby]
              have hrec := ihb hbr hyr
              rw [hhead, hrec]; omega
      rw [hstep As hnd hy, ih As hnd (fun z hz => hcov z (List.mem_cons_of_mem _ hz)),
        List.length_cons]
      omega

private theorem perm_sublist_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ (As F : List α), As.Nodup → (∀ a ∈ As, a ∈ F) →
      ∃ rem : List α, F.Perm (As ++ rem) := by
  intro As
  induction As with
  | nil => intro F _ _; exact ⟨F, List.Perm.refl F⟩
  | cons a rest ih =>
      intro F hnd hsub
      obtain ⟨hanin, hrest_nd⟩ := List.nodup_cons.mp hnd
      have haF : a ∈ F := hsub a List.mem_cons_self
      have hsub_rem : ∀ b ∈ rest, b ∈ removeFirst a F := by
        intro b hb
        have hbF := hsub b (List.mem_cons_of_mem _ hb)
        have hmem := (perm_cons_removeFirst haF).subset hbF
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact False.elim (hanin hb)
        · exact hr
      obtain ⟨rem, hrem⟩ := ih (removeFirst a F) hrest_nd hsub_rem
      exact ⟨rem, (perm_cons_removeFirst haF).trans (List.Perm.cons a hrem)⟩

private theorem falsifiedBy_of_assignSet_not_mem {n : Nat} {C : Clause n} {ρ : PartialAssign n}
    {v : Fin n} {b : Bool} (hf : C.falsifiedBy (assignSet ρ v b) = true)
    (hnot : ⟨v, !b⟩ ∉ C) : C.falsifiedBy ρ = true := by
  rw [Clause.falsifiedBy_iff] at hf ⊢
  intro lt hlt
  have h1 := hf lt hlt
  by_cases hv : lt.var = v
  · exfalso
    rcases lt with ⟨lv, ls⟩
    dsimp only at hv; subst hv
    simp only [assignSet, ↓reduceIte] at h1
    have hsb : ls = !b := by cases b <;> cases ls <;> simp_all
    subst hsb
    exact hnot hlt
  · simp only [assignSet, hv, ↓reduceIte] at h1
    exact h1

/-- **Phase 2 Bottom-Up Pure `MaxRes` Resolution (`leafCover_bottomUp_maxRes`):**
Given a `LeafCover t ρ cs`, pure `MaxRes` (zero weakening steps) derives in at most `t.leaves - 1`
steps a multiset `final` containing a non-tautologous clause `C` falsified by `ρ`. -/
theorem leafCover_bottomUp_maxRes {n : Nat} :
    ∀ (t : DPLLTree n) (ρ : PartialAssign n) (cs : CNF n),
      LeafCover t ρ cs →
      ∃ (final : CNF n) (C : Clause n),
        C ∈ final ∧ IsTautClause C = false ∧ C.falsifiedBy ρ = true ∧
        ∃ d : MaxResDeriv cs final, d.size ≤ t.leaves - 1 := by
  intro t
  induction t with
  | falsified _ =>
      intro ρ cs hcov
      obtain ⟨c, rfl, hnt, hf⟩ := hcov
      exact ⟨[c], c, List.mem_cons_self, hnt, hf, .refl [c], Nat.le_refl 0⟩
  | branch v l r ihL ihR =>
      intro ρ cs hcov
      obtain ⟨csL, csR, hp, hcovL, hcovR⟩ := hcov
      obtain ⟨fL, CL, hCL_mem, hCL_nt, hCL_f, dL, hszL⟩ := ihL (assignSet ρ v false) csL hcovL
      obtain ⟨fR, CR, hCR_mem, hCR_nt, hCR_f, dR, hszR⟩ := ihR (assignSet ρ v true) csR hcovR
      obtain ⟨fMid1, hpMid1, dL', hszL'⟩ := maxResDeriv_permLeft hp (dL.addContext csR)
      have hpSwap : fMid1.Perm (csR ++ fL) := hpMid1.trans List.perm_append_comm
      obtain ⟨fMid2, hpMid2, dR', hszR'⟩ := maxResDeriv_permLeft hpSwap (dR.addContext fL)
      let dBoth : MaxResDeriv cs fMid2 := dL'.append dR'
      have hszBoth : dBoth.size ≤ (l.leaves - 1) + (r.leaves - 1) := by
        simp only [dBoth, MaxResDeriv.size_append, hszL', hszR', MaxResDeriv.size_addContext]
        omega
      have hCL_mid : CL ∈ fMid2 := hpMid2.symm.subset (List.mem_append_right _ hCL_mem)
      have hCR_mid : CR ∈ fMid2 := hpMid2.symm.subset (List.mem_append_left _ hCR_mem)
      have hl1 : 1 ≤ l.leaves := l.one_le_leaves
      have hr1 : 1 ≤ r.leaves := r.one_le_leaves
      by_cases hLpos : ⟨v, true⟩ ∈ CL
      · by_cases hRneg : ⟨v, false⟩ ∈ CR
        · have hCR_rem : CR ∈ removeFirst CL fMid2 := by
            have hp1 : fMid2.Perm (fR ++ fL) := hpMid2
            have hp2 : (fR ++ fL).Perm (CL :: (fR ++ removeFirst CL fL)) :=
              (List.Perm.append_left fR (perm_cons_removeFirst hCL_mem)).trans List.perm_middle
            have hp3 : (removeFirst CL fMid2).Perm (fR ++ removeFirst CL fL) :=
              ((perm_cons_removeFirst hCL_mid).symm.trans (hp1.trans hp2)).cons_inv
            exact hp3.symm.subset (List.mem_append_left _ hCR_mem)
          let A := clauseWithoutVar v CL
          let B := clauseWithoutVar v CR
          let R : Clause n := dedupLits (A ++ B)
          have hR_f : Clause.falsifiedBy ρ R = true := by
            rw [Clause.falsifiedBy_iff]
            intro lt hlt
            rcases List.mem_append.mp (mem_dedupLits.mp hlt) with hA | hB
            · obtain ⟨hmem, hne⟩ := (mem_clauseWithoutVar_iff v CL lt).mp hA
              have h1 := (Clause.falsifiedBy_iff _ _).mp hCL_f lt hmem
              simpa [assignSet, hne] using h1
            · obtain ⟨hmem, hne⟩ := (mem_clauseWithoutVar_iff v CR lt).mp hB
              have h1 := (Clause.falsifiedBy_iff _ _).mp hCR_f lt hmem
              simpa [assignSet, hne] using h1
          have hR_nt : IsTautClause R = false := by
            cases ht : IsTautClause R with
            | false => rfl
            | true =>
                exfalso
                obtain ⟨u, hu, hnu⟩ := (isTautClause_eq_true_iff R).mp ht
                have h1 := (Clause.falsifiedBy_iff _ _).mp hR_f u hu
                have h2 := (Clause.falsifiedBy_iff _ _).mp hR_f (negLit u) hnu
                simp only [negLit] at h2
                cases hρu : ρ u.var with
                | none => rw [hρu] at h1; cases h1
                | some bv =>
                    rw [hρu] at h1 h2
                    rcases u with ⟨uv, us⟩
                    cases bv <;> cases us <;> simp_all
          let fFinal := maxResOutputs v A B ++ removeFirst CR (removeFirst CL fMid2)
          have stRes : MaxResStep fMid2 fFinal := {
            pivot := v
            c₁ := CL
            c₂ := CR
            nontaut₁ := hCL_nt
            nontaut₂ := hCR_nt
            pos_mem := hLpos
            neg_mem := hRneg
            c₁_mem := hCL_mid
            c₂_mem := hCR_rem
            next_perm := List.Perm.refl _
          }
          have hR_mem : R ∈ fFinal := by
            apply List.mem_append_left
            dsimp only [maxResOutputs, dropTauts]
            rw [List.mem_filter]
            exact ⟨List.mem_map.mpr ⟨A ++ B, List.mem_cons_self, rfl⟩, by simp [hR_nt]⟩
          refine ⟨fFinal, R, hR_mem, hR_nt, hR_f, dBoth.append (.step stRes (.refl fFinal)), ?_⟩
          simp only [MaxResDeriv.size_append, MaxResDeriv.size, DPLLTree.leaves]
          omega
        · refine ⟨fMid2, CR, hCR_mid, hCR_nt, falsifiedBy_of_assignSet_not_mem hCR_f hRneg,
            dBoth, ?_⟩
          simp only [DPLLTree.leaves]; omega
      · refine ⟨fMid2, CL, hCL_mid, hCL_nt, falsifiedBy_of_assignSet_not_mem hCL_f hLpos,
          dBoth, ?_⟩
        simp only [DPLLTree.leaves]; omega

/-- **Lemma 3.1 (`maxResW_simulates_dpll`):**
Every valid `DPLLRefutation F` of a non-tautologous CNF `F` compiles to a `MaxResWRefutation F`
of size at most `2 * d.tree.leaves - 2 ≤ 2 * d.tree.leaves`. -/
theorem maxResW_simulates_dpll {n : Nat} {F : CNF n}
    (hnt : ∀ c ∈ F, IsTautClause c = false) (d : DPLLRefutation F) :
    ∃ π : MaxResWRefutation F, π.size ≤ 2 * d.tree.leaves := by
  let used := dedupLits (dpllLeafClauses d.tree)
  have hused_nd : used.Nodup := nodup_dedupLits _
  have hused_sub : ∀ A ∈ used, A ∈ F := fun A hA =>
    mem_cnf_of_mem_dpllLeafClauses d.valid (mem_dedupLits.mp hA)
  have hused_pos : ∀ A ∈ used, 0 < dpllLeafCount A d.tree := fun A hA => by
    rw [dpllLeafCount_eq_countEq]
    have hmem : A ∈ dpllLeafClauses d.tree := mem_dedupLits.mp hA
    generalize dpllLeafClauses d.tree = xs at hmem ⊢
    induction xs with
    | nil => cases hmem
    | cons x rest ih =>
        simp only [countEq]
        rcases List.mem_cons.mp hmem with rfl | hrest
        · simp
        · by_cases hx : x = A
          · simp [hx]
          · simp only [hx, ↓reduceIte]
            have := ih hrest; omega
  obtain ⟨rem, hpF⟩ := perm_sublist_of_nodup_subset used F hused_nd hused_sub
  obtain ⟨outs, hcovSet, dSplit, hszSplit⟩ :=
    splitWeaken_multiAxiom d.tree (emptyAssign n) d.valid hnt used hused_nd
      (fun A hA => ⟨hused_sub A hA, hused_pos A hA⟩)
  have hcovLeaf : LeafCover d.tree (emptyAssign n) outs :=
    setLeafCover_to_leafCover (fun c hc => mem_dedupLits.mpr hc) hcovSet
  have hsum_eq : (used.map (fun A => dpllLeafCount A d.tree)).sum = d.tree.leaves := by
    have h1 : used.map (fun A => dpllLeafCount A d.tree) =
        used.map (fun A => countEq (dpllLeafClauses d.tree) A) :=
      List.map_congr_left (fun A _ => dpllLeafCount_eq_countEq A d.tree)
    rw [h1, sum_countEq_dedup (dpllLeafClauses d.tree) used hused_nd
      (fun x hx => mem_dedupLits.mpr hx), dpllLeafClauses_length]
  obtain ⟨fRes, C, hC_mem, _, hC_f, dRes, hszRes⟩ :=
    leafCover_bottomUp_maxRes d.tree (emptyAssign n) outs hcovLeaf
  have hC_nil : C = [] := (Clause.falsifiedBy_emptyAssign_iff C).mp hC_f
  subst hC_nil
  obtain ⟨mid1, hpMid1, d1, hsz1⟩ := maxResWDeriv_permLeft hpF (dSplit.addContext rem)
  obtain ⟨final, hpFinal, d2, hsz2⟩ :=
    maxResWDeriv_permLeft hpMid1 ((maxResDerivToMaxResW dRes).addContext rem)
  have hnil_final : ([] : Clause n) ∈ final :=
    hpFinal.symm.subset (List.mem_append_left rem hC_mem)
  refine ⟨⟨final, d1.append d2, hnil_final⟩, ?_⟩
  simp only [MaxResWRefutation.size, MaxResWDeriv.size_append, hsz1, hsz2,
    MaxResWDeriv.size_addContext, maxResDerivToMaxResW_size]
  omega

/-- **Lemma 3.1 (`maxResW_simulates_treeRes` — `size(F ⊢_MaxResW □) ≤ 2 * size(F ⊢_TreeRes □)`):**
Every `TreeResProof F` of a non-tautologous CNF `F` compiles to a `MaxResWRefutation F` of size
at most `2 * t.tree.leaves ≤ 2 * t.tree.size`. -/
theorem maxResW_simulates_treeRes {n : Nat} {F : CNF n}
    (hnt : ∀ c ∈ F, IsTautClause c = false) (t : TreeResProof F) :
    ∃ π : MaxResWRefutation F, π.size ≤ 2 * t.tree.leaves ∧ π.size ≤ 2 * t.tree.size := by
  obtain ⟨π, hsz⟩ := maxResW_simulates_dpll hnt t.toDPLL
  have h1 : t.toDPLL.tree.leaves ≤ t.tree.leaves :=
    treeResToDPLL_leaves_le t.tree (emptyAssign n)
  have h2 : t.tree.leaves ≤ t.tree.size := t.tree.leaves_le_size
  exact ⟨π, by omega, by omega⟩

/-- Constructive DPLL completeness: every unsatisfiable `CNF n` has a `DPLLRefutation`. -/
theorem dpll_complete_cf {n : Nat} {F : CNF n} (huns : F.Unsatisfiable) :
    ∃ d : DPLLRefutation F, d.tree.leaves ≤ 2 ^ n := by
  let unassigned (ρ : PartialAssign n) : List (Fin n) :=
    (List.finRange n).filter (fun v => (ρ v).isNone)
  have haux : ∀ (k : Nat) (ρ : PartialAssign n), (unassigned ρ).length ≤ k →
      ∃ t : DPLLTree n, t.isValid F ρ = true ∧ t.leaves ≤ 2 ^ k := by
    intro k
    induction k with
    | zero =>
        intro ρ hk
        have hall : ∀ v : Fin n, ∃ b, ρ v = some b := by
          intro v
          cases hv : ρ v with
          | some b => exact ⟨b, rfl⟩
          | none =>
              exfalso
              have hm : v ∈ unassigned ρ := List.mem_filter.mpr ⟨List.mem_finRange v, by simp [hv]⟩
              have hpos := List.length_pos_of_mem hm
              omega
        let a : Assignment n := fun v => (ρ v).getD false
        have hρa : ∀ v, ρ v = some (a v) := fun v => by
          obtain ⟨b, hb⟩ := hall v
          simp [a, hb]
        have hf : F.eval a = false := huns a
        have hex : ∃ c ∈ F, c.eval a = false := by
          by_contra hno
          have ht : F.eval a = true := by
            rw [CNF.eval_eq_true_iff]
            intro c hc
            cases he : c.eval a with
            | true => rfl
            | false => exact False.elim (hno ⟨c, hc, he⟩)
          rw [hf] at ht; cases ht
        obtain ⟨c, hcF, hcf⟩ := hex
        have hcfρ : c.falsifiedBy ρ = true := by
          rw [Clause.falsifiedBy_iff]
          intro lt hlt
          have hltf : lt.eval a = false := by
            cases he : lt.eval a with
            | false => rfl
            | true =>
                have ht : c.eval a = true := (Clause.eval_eq_true_iff c a).mpr ⟨lt, hlt, he⟩
                rw [hcf] at ht; cases ht
          rw [hρa lt.var]
          rcases lt with ⟨v, s⟩
          simp only [Lit.eval] at hltf
          cases hav : a v <;> cases s <;> simp_all
        refine ⟨.falsified c, ?_, Nat.le_refl 1⟩
        simp [DPLLTree.isValid, hcF, hcfρ]
    | succ k ih =>
        intro ρ hk
        cases hu : unassigned ρ with
        | nil =>
            have h0 : (unassigned ρ).length ≤ k := by rw [hu]; exact Nat.zero_le k
            obtain ⟨t, hv, hl⟩ := ih ρ h0
            exact ⟨t, hv, Nat.le_trans hl (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ k))⟩
        | cons v rest =>
            have hv_none : ρ v = none := by
              have hm : v ∈ unassigned ρ := by rw [hu]; exact List.mem_cons_self
              exact Option.isNone_iff_eq_none.mp (List.mem_filter.mp hm).2
            have hlen_dec : ∀ b : Bool, (unassigned (assignSet ρ v b)).length ≤ k := by
              intro b
              have hsub : ∀ x ∈ unassigned (assignSet ρ v b), x ∈ rest := by
                intro x hx
                have hxn : assignSet ρ v b x = none :=
                  Option.isNone_iff_eq_none.mp (List.mem_filter.mp hx).2
                have hxv : x ≠ v := by
                  intro heq; subst heq; simp [assignSet] at hxn
                have hxρ : ρ x = none := by simpa [assignSet, hxv] using hxn
                have hxm : x ∈ unassigned ρ :=
                  List.mem_filter.mpr ⟨List.mem_finRange x, by simp [hxρ]⟩
                rw [hu] at hxm
                rcases List.mem_cons.mp hxm with rfl | hr
                · exact False.elim (hxv rfl)
                · exact hr
              have hnd : (unassigned (assignSet ρ v b)).Nodup :=
                (List.nodup_finRange n).filter _
              have hle := nodup_length_le_of_subset _ rest hnd hsub
              have hlen : (unassigned ρ).length = rest.length + 1 := by rw [hu]; rfl
              omega
            obtain ⟨tL, hvL, hlL⟩ := ih (assignSet ρ v false) (hlen_dec false)
            obtain ⟨tR, hvR, hlR⟩ := ih (assignSet ρ v true) (hlen_dec true)
            refine ⟨.branch v tL tR, ?_, ?_⟩
            · simp [DPLLTree.isValid, hv_none, hvL, hvR]
            · simp only [DPLLTree.leaves, Nat.pow_succ]; omega
  have hlen0 : (unassigned (emptyAssign n)).length ≤ n := by
    have := List.length_filter_le (fun v : Fin n => (emptyAssign n v).isNone) (List.finRange n)
    simpa using this
  obtain ⟨t, hv, hl⟩ := haux n (emptyAssign n) hlen0
  exact ⟨⟨t, hv⟩, hl⟩

/-- **Completeness of `MaxResW` (`maxResW_complete`):**
Every unsatisfiable non-tautologous CNF `F` over `n` variables admits a `MaxResWRefutation F` of
size at most `2 ^ (n + 1)`. -/
theorem maxResW_complete {n : Nat} {F : CNF n}
    (hnt : ∀ c ∈ F, IsTautClause c = false) (huns : F.Unsatisfiable) :
    ∃ π : MaxResWRefutation F, π.size ≤ 2 ^ (n + 1) := by
  obtain ⟨d, hdl⟩ := dpll_complete_cf huns
  obtain ⟨π, hsz⟩ := maxResW_simulates_dpll hnt d
  exact ⟨π, by rw [Nat.pow_succ]; omega⟩



/-! ## Section 4: Black Pebbling, `DT_1` Lower Bounds, and `TreeRes` vs. `MaxRes` Separation

We prove **Lemmas 3.3–3.5 and 3.7** and **Theorem 3.8** of Filmus–Mahajan–Sood–Vinyals
(*SAT 2020* / *ACM ToCL 2023*, `arXiv:2005.11589v3`):
- Black pebbling space `bpeb G P w` satisfies the intermediate-vertex inequality
  `bpeb G P v ≤ max (bpeb G P w) (bpeb G (w :: P) v + 1)` (**Lemma 3.4**) and Cook's pyramid
  lower bound `h + 1 ≤ bpeb (pyramidDAG h) [] (pyramidDAG h).sink` (**Lemma 3.3**).
- Every decision tree `T` solving `Search(pebHintCNF G hints)` with valid sibling hints has
  1-branch depth `T.oneDepth ≥ bpeb G [] G.sink - 1` (**Lemma 3.5**).
- Every `DPLLRefutation` (hence every `TreeResProof`) of `composeOR F` yields a `SearchDT F`
  with `2 ^ T.oneDepth ≤ d.tree.leaves` (**Lemma 3.7**), giving an exponential `2 ^ h` lower
  bound for `TreeResProof (pyramidPebHintOR h)` against the linear `8 * pyramidNumV h + 2`
  weakening-free `MaxResRefutation` upper bound (**Theorem 3.8**).
- Finally (§3.1), flipping polarities (`pebFlippedCNF (pyramidDAG h)`) preserves standard
  decision-tree depth `≥ h` while collapsing `TreeResProof (composeOR (pebFlippedCNF ...))`
  to linear size `≤ 4 * pyramidNumV h + 1`, proving that `DT_1` (not standard `DT`) is the
  necessary measure for `OR`-composition. -/

/-- Reachability of a black-pebble configuration `S` (vertices outside the free persistent set `P`)
on `G : PebDAG` within pebble budget `k`. -/
inductive PebbleReach (G : PebDAG) (P : List (Fin G.numV)) (k : Nat) :
    List (Fin G.numV) → Prop where
  | init : PebbleReach G P k []
  | sub {S S' : List (Fin G.numV)} :
      PebbleReach G P k S → (∀ x ∈ S', x ∈ S) → S'.length ≤ k → PebbleReach G P k S'
  | place {S : List (Fin G.numV)} (v : Fin G.numV) :
      PebbleReach G P k S →
      (∀ u, G.HasEdge u v → u ∈ S ∨ u ∈ P) →
      (v :: S).length ≤ k →
      PebbleReach G P k (v :: S)

/-- Vertex `w` can be black-pebbled on `G` using at most `k` pebbles outside `P`. -/
def CanPebble (G : PebDAG) (P : List (Fin G.numV)) (w : Fin G.numV) (k : Nat) : Prop :=
  ∃ S : List (Fin G.numV), PebbleReach G P k S ∧ (w ∈ S ∨ w ∈ P)

private theorem pebbleReach_mono_k {G : PebDAG} {P : List (Fin G.numV)} {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) {S : List (Fin G.numV)} (hr : PebbleReach G P k₁ S) :
    PebbleReach G P k₂ S := by
  induction hr with
  | init => exact .init
  | sub _ hsub hlen ih => exact .sub ih hsub (Nat.le_trans hlen hk)
  | place v _ hpr hlen ih => exact .place v ih hpr (Nat.le_trans hlen hk)

private theorem pebbleReach_mono_P {G : PebDAG} {P₁ P₂ : List (Fin G.numV)}
    (hP : ∀ x ∈ P₁, x ∈ P₂) {k : Nat} {S : List (Fin G.numV)} (hr : PebbleReach G P₁ k S) :
    PebbleReach G P₂ k S := by
  induction hr with
  | init => exact .init
  | sub _ hsub hlen ih => exact .sub ih hsub hlen
  | place v _ hpr hlen ih =>
      refine .place v ih (fun u he => ?_) hlen
      rcases hpr u he with hS | hIn
      · exact Or.inl hS
      · exact Or.inr (hP u hIn)

/-- Every vertex in `G : PebDAG` can be black-pebbled with `G.numV` pebbles by sweeping vertices
in topological order `0, 1, ..., G.numV - 1`. -/
theorem canPebble_numV (G : PebDAG) (P : List (Fin G.numV)) (w : Fin G.numV) :
    CanPebble G P w G.numV := by
  have hprefix : ∀ (m : Nat) (hm : m ≤ G.numV),
      ∃ S : List (Fin G.numV), PebbleReach G P G.numV S ∧ S.length = m ∧
        ∀ v : Fin G.numV, v.val < m → v ∈ S := by
    intro m
    induction m with
    | zero => intro _; exact ⟨[], .init, rfl, fun _ h => by omega⟩
    | succ m ih =>
        intro hm
        obtain ⟨S, hr, hlen, hcov⟩ := ih (by omega)
        let v : Fin G.numV := ⟨m, hm⟩
        have hpr : ∀ u, G.HasEdge u v → u ∈ S ∨ u ∈ P := by
          intro u ⟨p₁, p₂, hp, hor⟩
          have hac := G.acyclic v p₁ p₂ hp
          have hv : v.val = m := rfl
          refine Or.inl (hcov u ?_)
          rcases hor with rfl | rfl <;> omega
        refine ⟨v :: S, .place v hr hpr (by simp [hlen]; exact hm), by simp [hlen], ?_⟩
        intro u hu
        by_cases heq : u.val = m
        · have huv : u = v := Fin.ext heq
          subst huv; exact List.mem_cons_self
        · exact List.mem_cons_of_mem v (hcov u (by omega))
  obtain ⟨S, hr, _, hcov⟩ := hprefix G.numV (Nat.le_refl _)
  exact ⟨S, hr, Or.inl (hcov w w.isLt)⟩

private theorem nat_exists_min_of_bound (Q : Nat → Prop) (B : Nat) (hB : Q B) :
    ∃ m, Q m ∧ ∀ k, Q k → m ≤ k := by
  induction B with
  | zero => exact ⟨0, hB, fun _ _ => Nat.zero_le _⟩
  | succ B ih =>
      by_cases hex : ∃ m ≤ B, Q m
      · obtain ⟨m, hmle, hQm⟩ := hex
        have haux : ∀ n, (∃ m ≤ n, Q m) → ∃ m₀, Q m₀ ∧ ∀ k, Q k → m₀ ≤ k := by
          intro n
          induction n with
          | zero =>
              rintro ⟨m, hm, hQm⟩
              have hm0 : m = 0 := by omega
              subst hm0
              exact ⟨0, hQm, fun _ _ => Nat.zero_le _⟩
          | succ n ihn =>
              rintro ⟨m, hm, hQm⟩
              by_cases hex' : ∃ m' ≤ n, Q m'
              · exact ihn hex'
              · refine ⟨n + 1, ?_, fun k hQk => ?_⟩
                · have hmeq : m = n + 1 := by
                    by_contra hne
                    exact hex' ⟨m, by omega, hQm⟩
                  simpa [hmeq] using hQm
                · by_contra hlt
                  exact hex' ⟨k, by omega, hQk⟩
        exact haux B ⟨m, hmle, hQm⟩
      · refine ⟨B + 1, hB, fun k hQk => ?_⟩
        by_contra hlt
        exact hex ⟨k, by omega, hQk⟩

/-- Minimum black pebbling space `bpeb G P w` needed to pebble `w` on `G` with persistent free
pebbles `P` (`bpeb(P → w)` in Filmus–Mahajan–Sood–Vinyals §3). -/
noncomputable def bpeb (G : PebDAG) (P : List (Fin G.numV)) (w : Fin G.numV) : Nat :=
  Classical.choose (nat_exists_min_of_bound (CanPebble G P w) G.numV (canPebble_numV G P w))

/-- `bpeb G P w` achieves a valid black pebbling of `w` from `P`. -/
theorem canPebble_bpeb (G : PebDAG) (P : List (Fin G.numV)) (w : Fin G.numV) :
    CanPebble G P w (bpeb G P w) :=
  (Classical.choose_spec (nat_exists_min_of_bound (CanPebble G P w) G.numV (canPebble_numV G P w))).1

/-- Any valid `k`-pebble strategy for `w` from `P` upper-bounds `bpeb G P w`. -/
theorem bpeb_le_of_canPebble {G : PebDAG} {P : List (Fin G.numV)} {w : Fin G.numV} {k : Nat}
    (hk : CanPebble G P w k) : bpeb G P w ≤ k :=
  (Classical.choose_spec (nat_exists_min_of_bound (CanPebble G P w) G.numV (canPebble_numV G P w))).2
    k hk

/-- If `w ∈ P`, zero additional pebbles are required (`bpeb G P w = 0`). -/
theorem bpeb_eq_zero_of_mem {G : PebDAG} {P : List (Fin G.numV)} {w : Fin G.numV} (hw : w ∈ P) :
    bpeb G P w = 0 :=
  Nat.eq_zero_of_le_zero (bpeb_le_of_canPebble ⟨[], .init, Or.inr hw⟩)

/-- **Lemma 3.4 (`bpeb_intermediate`):** For every intermediate vertex `w`,
`bpeb G P v ≤ max (bpeb G P w) (bpeb G (w :: P) v + 1)`. -/
theorem bpeb_intermediate (G : PebDAG) (P : List (Fin G.numV)) (w v : Fin G.numV) :
    bpeb G P v ≤ max (bpeb G P w) (bpeb G (w :: P) v + 1) := by
  let k₁ := bpeb G P w
  let k₂ := bpeb G (w :: P) v
  let K := max k₁ (k₂ + 1)
  have hK1 : k₁ ≤ K := Nat.le_max_left _ _
  have hK2 : k₂ + 1 ≤ K := Nat.le_max_right _ _
  apply bpeb_le_of_canPebble
  obtain ⟨S₁, hr₁, hw₁⟩ := canPebble_bpeb G P w
  obtain ⟨S₂, hr₂, hv₂⟩ := canPebble_bpeb G (w :: P) v
  rcases hw₁ with hwS₁ | hwP
  · have hlen1 : 1 ≤ k₁ := by
      have hpos : 0 < S₁.length := List.length_pos_of_mem hwS₁
      have hS₁le : ∀ {S}, PebbleReach G P k₁ S → S.length ≤ k₁ := by
        intro S h
        cases h with
        | init => exact Nat.zero_le _
        | sub _ _ hl => exact hl
        | place _ _ _ hl => exact hl
      exact Nat.le_trans hpos (hS₁le hr₁)
    have hreachW : PebbleReach G P K [w] :=
      .sub (pebbleReach_mono_k hK1 hr₁)
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hwS₁)
        (by simp; omega)
    have hlift : ∀ {S}, PebbleReach G (w :: P) k₂ S → PebbleReach G P K (w :: S) := by
      intro S h
      induction h with
      | init => exact hreachW
      | sub _ hsub hlen ih =>
          refine .sub ih (fun x hx => ?_) (by simp; omega)
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem w (hsub x hx')
      | @place S₀ u _ hpr hlen ih =>
          have hpr' : ∀ p, G.HasEdge p u → p ∈ w :: S₀ ∨ p ∈ P := by
            intro p he
            rcases hpr p he with hpS | hpWP
            · exact Or.inl (List.mem_cons_of_mem w hpS)
            · rcases List.mem_cons.mp hpWP with rfl | hpP
              · exact Or.inl List.mem_cons_self
              · exact Or.inr hpP
          have hstep : PebbleReach G P K (u :: w :: S₀) :=
            .place u ih hpr' (by simp at hlen ⊢; omega)
          refine .sub hstep (fun x hx => ?_) (by simp at hlen ⊢; omega)
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_of_mem u List.mem_cons_self
          · rcases List.mem_cons.mp hx' with rfl | hx''
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem u (List.mem_cons_of_mem w hx'')
    refine ⟨w :: S₂, hlift hr₂, ?_⟩
    rcases hv₂ with hvS₂ | hvWP
    · exact Or.inl (List.mem_cons_of_mem w hvS₂)
    · rcases List.mem_cons.mp hvWP with rfl | hvP
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hvP
  · have hsubP : ∀ x ∈ w :: P, x ∈ P := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hwP
      · exact hx'
    refine ⟨S₂, pebbleReach_mono_k (by omega) (pebbleReach_mono_P hsubP hr₂), ?_⟩
    rcases hv₂ with hvS₂ | hvWP
    · exact Or.inl hvS₂
    · exact Or.inr (hsubP v hvWP)

/-- Existence of a pebble-free directed path in `pyramidDAG h` from row `0` to `(r, c)`. -/
def PyrOpenPath (h : Nat) (S : List (Fin (pyramidNumV h))) :
    (r c : Nat) → r ≤ h → c ≤ h - r → Prop
  | 0, c, hr, hc => pyrIdx h 0 c hr hc ∉ S
  | r + 1, c, hr, hc =>
      pyrIdx h (r + 1) c hr hc ∉ S ∧
      (PyrOpenPath h S r c (by omega) (by omega) ∨
       PyrOpenPath h S r (c + 1) (by omega) (by omega))

private theorem pyrOpenPath_nil (h : Nat) :
    ∀ (r c : Nat) (hr : r ≤ h) (hc : c ≤ h - r), PyrOpenPath h [] r c hr hc
  | 0, _, _, _ => by simp [PyrOpenPath]
  | r + 1, c, hr, hc =>
      ⟨by simp, Or.inl (pyrOpenPath_nil h r c (by omega) (by omega))⟩

private theorem pyrOpenPath_mono {h : Nat} {S₁ S₂ : List (Fin (pyramidNumV h))}
    (hsub : ∀ x ∈ S₁, x ∈ S₂) :
    ∀ {r c : Nat} (hr : r ≤ h) (hc : c ≤ h - r),
      PyrOpenPath h S₂ r c hr hc → PyrOpenPath h S₁ r c hr hc
  | 0, _, _, _, hopen => fun hm => hopen (hsub _ hm)
  | r + 1, c, hr, hc, ⟨hnot, hor⟩ =>
      ⟨fun hm => hnot (hsub _ hm),
        hor.elim
          (fun hL => Or.inl (pyrOpenPath_mono hsub (by omega) (by omega) hL))
          (fun hR => Or.inr (pyrOpenPath_mono hsub (by omega) (by omega) hR))⟩

private theorem length_filterMap_add_one_le {α β : Type} (l : List α) (f : α → Option β)
    (hnone : ∃ w ∈ l, f w = none) : (l.filterMap f).length + 1 ≤ l.length := by
  induction l with
  | nil => obtain ⟨_, h, _⟩ := hnone; cases h
  | cons a as ih =>
      obtain ⟨w, hw, hfw⟩ := hnone
      rcases List.mem_cons.mp hw with rfl | hwas
      · simp only [List.filterMap_cons, hfw, List.length_cons]
        have hle : (as.filterMap f).length ≤ as.length := List.length_filterMap_le f as
        omega
      · have hih := ih ⟨w, hwas, hfw⟩
        simp only [List.filterMap_cons, List.length_cons]
        cases f a with
        | none => dsimp only; omega
        | some _ => dsimp only; simp only [List.length_cons]; omega

private def projPyrL (h : Nat) (w : Fin (pyramidNumV (h + 1))) : Option (Fin (pyramidNumV h)) :=
  if hrc : (pyrDecode (h + 1) w).1 + (pyrDecode (h + 1) w).2 ≤ h then
    some (pyrIdx h (pyrDecode (h + 1) w).1 (pyrDecode (h + 1) w).2 (by omega) (by omega))
  else none

private def projPyrR (h : Nat) (w : Fin (pyramidNumV (h + 1))) : Option (Fin (pyramidNumV h)) :=
  if hrc : 1 ≤ (pyrDecode (h + 1) w).2 ∧ (pyrDecode (h + 1) w).1 ≤ h then
    have hsp := pyrDecode_spec (h + 1) w
    some (pyrIdx h (pyrDecode (h + 1) w).1 ((pyrDecode (h + 1) w).2 - 1) hrc.2 (by omega))
  else none

private theorem projPyrL_pyrIdx (h r c : Nat) (hr : r ≤ h + 1) (hc : c ≤ h + 1 - r) :
    projPyrL h (pyrIdx (h + 1) r c hr hc) =
      if hrc : r + c ≤ h then some (pyrIdx h r c (by omega) (by omega)) else none := by
  dsimp only [projPyrL]
  have hdec := pyrDecode_pyrIdx (h + 1) r c hr hc
  have h1 : (pyrDecode (h + 1) (pyrIdx (h + 1) r c hr hc)).1 = r := congrArg Prod.fst hdec
  have h2 : (pyrDecode (h + 1) (pyrIdx (h + 1) r c hr hc)).2 = c := congrArg Prod.snd hdec
  by_cases hrc : r + c ≤ h
  · have hrc' : (pyrDecode (h + 1) (pyrIdx (h + 1) r c hr hc)).1 +
        (pyrDecode (h + 1) (pyrIdx (h + 1) r c hr hc)).2 ≤ h := by rw [h1, h2]; exact hrc
    simp only [hrc, hrc', ↓reduceDIte, Option.some.injEq]
    exact Fin.ext (congrArg₂ (fun a b => pyrRowOffset h a + b) h1 h2)
  · have hrc' : ¬ ((pyrDecode (h + 1) (pyrIdx (h + 1) r c hr hc)).1 +
        (pyrDecode (h + 1) (pyrIdx (h + 1) r c hr hc)).2 ≤ h) := by rw [h1, h2]; exact hrc
    simp only [hrc, hrc', ↓reduceDIte]

private theorem projPyrR_pyrIdx (h r c : Nat) (hr : r ≤ h + 1) (hc : c ≤ h + 1 - r) :
    projPyrR h (pyrIdx (h + 1) r c hr hc) =
      if hrc : 1 ≤ c ∧ r ≤ h then some (pyrIdx h r (c - 1) hrc.2 (by omega)) else none := by
  dsimp only [projPyrR]
  have hdec := pyrDecode_pyrIdx (h + 1) r c hr hc
  have h1 : (pyrDecode (h + 1) (pyrIdx (h + 1) r c hr hc)).1 = r := congrArg Prod.fst hdec
  have h2 : (pyrDecode (h + 1) (pyrIdx (h + 1) r c hr hc)).2 = c := congrArg Prod.snd hdec
  by_cases hrc : 1 ≤ c ∧ r ≤ h
  · have hrc' : 1 ≤ (pyrDecode (h + 1) (pyrIdx (h + 1) r c hr hc)).2 ∧
        (pyrDecode (h + 1) (pyrIdx (h + 1) r c hr hc)).1 ≤ h := by rw [h1, h2]; exact hrc
    simp only [hrc, hrc', and_self, ↓reduceDIte, Option.some.injEq]
    exact Fin.ext (congrArg₂ (fun a b => pyrRowOffset h a + (b - 1)) h1 h2)
  · have hrc' : ¬ (1 ≤ (pyrDecode (h + 1) (pyrIdx (h + 1) r c hr hc)).2 ∧
        (pyrDecode (h + 1) (pyrIdx (h + 1) r c hr hc)).1 ≤ h) := by rw [h1, h2]; exact hrc
    simp only [hrc, hrc', ↓reduceDIte]

private theorem mem_filterMap_projPyrL {h : Nat} {S : List (Fin (pyramidNumV (h + 1)))}
    {r c : Nat} (hr : r ≤ h) (hc : c ≤ h - r) :
    pyrIdx h r c hr hc ∈ S.filterMap (projPyrL h) ↔
      pyrIdx (h + 1) r c (by omega) (by omega) ∈ S := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨w, hwS, hpw⟩
    dsimp only [projPyrL] at hpw
    split_ifs at hpw with hrc
    · have hsp := pyrDecode_spec (h + 1) w
      have hfin : pyrIdx h (pyrDecode (h + 1) w).1 (pyrDecode (h + 1) w).2
          (by omega) (by omega) = pyrIdx h r c hr hc := Option.some.inj hpw
      have hpair := (pyrIdx_eq_iff h (by omega) (by omega) hr hc).mp hfin
      have hval : w = pyrIdx (h + 1) r c (by omega) (by omega) := by
        apply Fin.ext; dsimp only [pyrIdx]; rw [← hsp.2.2, hpair.1, hpair.2]
      rwa [← hval]
  · intro hm
    refine ⟨pyrIdx (h + 1) r c (by omega) (by omega), hm, ?_⟩
    rw [projPyrL_pyrIdx]
    have hrc : r + c ≤ h := by omega
    simp only [hrc, ↓reduceDIte]

private theorem mem_filterMap_projPyrR {h : Nat} {S : List (Fin (pyramidNumV (h + 1)))}
    {r c : Nat} (hr : r ≤ h) (hc : c ≤ h - r) :
    pyrIdx h r c hr hc ∈ S.filterMap (projPyrR h) ↔
      pyrIdx (h + 1) r (c + 1) (by omega) (by omega) ∈ S := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨w, hwS, hpw⟩
    dsimp only [projPyrR] at hpw
    split_ifs at hpw with hrc
    · have hsp := pyrDecode_spec (h + 1) w
      have hfin : pyrIdx h (pyrDecode (h + 1) w).1 ((pyrDecode (h + 1) w).2 - 1)
          hrc.2 (by omega) = pyrIdx h r c hr hc := Option.some.inj hpw
      have hpair := (pyrIdx_eq_iff h hrc.2 (by omega) hr hc).mp hfin
      have hval : w = pyrIdx (h + 1) r (c + 1) (by omega) (by omega) := by
        apply Fin.ext; dsimp only [pyrIdx]; rw [← hsp.2.2, hpair.1]; omega
      rwa [← hval]
  · intro hm
    refine ⟨pyrIdx (h + 1) r (c + 1) (by omega) (by omega), hm, ?_⟩
    rw [projPyrR_pyrIdx]
    have hcond : 1 ≤ c + 1 ∧ r ≤ h := ⟨by omega, hr⟩
    simp only [hcond, and_self, ↓reduceDIte, Nat.add_sub_cancel]

private theorem pyrOpenPath_iff_projL {h : Nat} (S : List (Fin (pyramidNumV (h + 1)))) :
    ∀ {r c : Nat} (hr : r ≤ h) (hc : c ≤ h - r),
      PyrOpenPath h (S.filterMap (projPyrL h)) r c hr hc ↔
        PyrOpenPath (h + 1) S r c (by omega) (by omega)
  | 0, c, hr, hc => by
      simp only [PyrOpenPath, mem_filterMap_projPyrL hr hc]
  | r + 1, c, hr, hc => by
      dsimp only [PyrOpenPath]
      rw [mem_filterMap_projPyrL hr hc,
        pyrOpenPath_iff_projL S (r := r) (c := c) (by omega) (by omega),
        pyrOpenPath_iff_projL S (r := r) (c := c + 1) (by omega) (by omega)]

private theorem pyrOpenPath_iff_projR {h : Nat} (S : List (Fin (pyramidNumV (h + 1)))) :
    ∀ {r c : Nat} (hr : r ≤ h) (hc : c ≤ h - r),
      PyrOpenPath h (S.filterMap (projPyrR h)) r c hr hc ↔
        PyrOpenPath (h + 1) S r (c + 1) (by omega) (by omega)
  | 0, c, hr, hc => by
      simp only [PyrOpenPath, mem_filterMap_projPyrR hr hc]
  | r + 1, c, hr, hc => by
      dsimp only [PyrOpenPath]
      rw [mem_filterMap_projPyrR hr hc,
        pyrOpenPath_iff_projR S (r := r) (c := c) (by omega) (by omega),
        pyrOpenPath_iff_projR S (r := r) (c := c + 1) (by omega) (by omega)]

private theorem pyrOpenPath_col_cast {h : Nat} {S : List (Fin (pyramidNumV h))} {r c₁ c₂ : Nat}
    (hr : r ≤ h) (h1 : c₁ ≤ h - r) (h2 : c₂ ≤ h - r) (heq : c₁ = c₂)
    (ho : PyrOpenPath h S r c₁ hr h1) : PyrOpenPath h S r c₂ hr h2 := by
  subst heq; exact ho

private theorem pyr_right_diag_hit {h : Nat} {S : List (Fin (pyramidNumV (h + 1)))}
    (hclosed : ¬ PyrOpenPath (h + 1) S h 1 (by omega) (by omega)) :
    ∃ r, ∃ hr : r ≤ h, pyrIdx (h + 1) r (h + 1 - r) (by omega) (by omega) ∈ S := by
  have haux : ∀ r (hr : r ≤ h),
      (∀ k (hk : k ≤ r), pyrIdx (h + 1) k (h + 1 - k) (by omega) (by omega) ∉ S) →
      PyrOpenPath (h + 1) S r (h + 1 - r) (by omega) (by omega) := by
    intro r
    induction r with
    | zero => intro _ hall; exact hall 0 (Nat.le_refl 0)
    | succ r ih =>
        intro hr hall
        refine ⟨hall (r + 1) (Nat.le_refl _), Or.inr ?_⟩
        exact pyrOpenPath_col_cast (by omega) (by omega) (by omega) (by omega)
          (ih (by omega) (fun k hk => hall k (by omega)))
  by_contra hno
  have hall : ∀ k (hk : k ≤ h), pyrIdx (h + 1) k (h + 1 - k) (by omega) (by omega) ∉ S :=
    fun k hk hm => hno ⟨k, hk, hm⟩
  have hopen := haux h (Nat.le_refl h) hall
  exact hclosed (pyrOpenPath_col_cast (by omega) (by omega) (by omega) (by omega) hopen)

private theorem pyr_left_diag_hit {h : Nat} {S : List (Fin (pyramidNumV (h + 1)))}
    (hclosed : ¬ PyrOpenPath (h + 1) S h 0 (by omega) (by omega)) :
    ∃ r, ∃ hr : r ≤ h, pyrIdx (h + 1) r 0 (by omega) (by omega) ∈ S := by
  have haux : ∀ r (hr : r ≤ h),
      (∀ k (hk : k ≤ r), pyrIdx (h + 1) k 0 (by omega) (by omega) ∉ S) →
      PyrOpenPath (h + 1) S r 0 (by omega) (by omega) := by
    intro r
    induction r with
    | zero => intro _ hall; exact hall 0 (Nat.le_refl 0)
    | succ r ih =>
        intro hr hall
        exact ⟨hall (r + 1) (Nat.le_refl _),
          Or.inl (ih (by omega) (fun k hk => hall k (by omega)))⟩
  by_contra hno
  exact hclosed (haux h (Nat.le_refl h) (fun k hk hm => hno ⟨k, hk, hm⟩))

private theorem pyramid_close_source_length_ge :
    ∀ (h : Nat) (S : List (Fin (pyramidNumV h))) (j : Nat) (hj : j ≤ h),
      PyrOpenPath h S h 0 (Nat.le_refl h) (by omega) →
      ¬ PyrOpenPath h (pyrIdx h 0 j (Nat.zero_le h) (by omega) :: S) h 0 (Nat.le_refl h) (by omega) →
      h ≤ S.length
  | 0, _, _, _, _, _ => Nat.zero_le _
  | h + 1, S, j, hj, ⟨hnotApex, hor⟩, hclosed => by
      have hnotApex' : pyrIdx (h + 1) (h + 1) 0 (Nat.le_refl _) (by omega) ∉
          pyrIdx (h + 1) 0 j (Nat.zero_le _) (by omega) :: S := by
        intro hm
        rcases List.mem_cons.mp hm with heq | hS
        · have hpair := (pyrIdx_eq_iff (h + 1) (Nat.le_refl _) (by omega)
            (Nat.zero_le _) (by omega)).mp heq
          omega
        · exact hnotApex hS
      have hclL : ¬ PyrOpenPath (h + 1) (pyrIdx (h + 1) 0 j (Nat.zero_le _) (by omega) :: S)
          h 0 (by omega) (by omega) := fun hL => hclosed ⟨hnotApex', Or.inl hL⟩
      have hclR : ¬ PyrOpenPath (h + 1) (pyrIdx (h + 1) 0 j (Nat.zero_le _) (by omega) :: S)
          h 1 (by omega) (by omega) := fun hR => hclosed ⟨hnotApex', Or.inr hR⟩
      rcases hor with hopenL | hopenR
      · have hjle : j ≤ h := by
          by_contra hgt
          have hjh1 : j = h + 1 := by omega
          have hproj_none : projPyrL h (pyrIdx (h + 1) 0 j (Nat.zero_le _) (by omega)) = none := by
            rw [projPyrL_pyrIdx]; simp [hjh1]
          have hSL_eq : (pyrIdx (h + 1) 0 j (Nat.zero_le _) (by omega) :: S).filterMap (projPyrL h) =
              S.filterMap (projPyrL h) := by
            simp [hproj_none]
          have hL1 := (pyrOpenPath_iff_projL S (Nat.le_refl h) (by omega)).mpr hopenL
          rw [← hSL_eq] at hL1
          exact hclL ((pyrOpenPath_iff_projL _ (Nat.le_refl h) (by omega)).mp hL1)
        have hproj_j : projPyrL h (pyrIdx (h + 1) 0 j (Nat.zero_le _) (by omega)) =
            some (pyrIdx h 0 j (Nat.zero_le h) (by omega)) := by
          rw [projPyrL_pyrIdx]
          have h0j : 0 + j ≤ h := by omega
          simp only [h0j, ↓reduceDIte]
        have hopenSL : PyrOpenPath h (S.filterMap (projPyrL h)) h 0 (Nat.le_refl h) (by omega) :=
          (pyrOpenPath_iff_projL S (Nat.le_refl h) (by omega)).mpr hopenL
        have hclosedSL : ¬ PyrOpenPath h
            (pyrIdx h 0 j (Nat.zero_le h) (by omega) :: S.filterMap (projPyrL h))
            h 0 (Nat.le_refl h) (by omega) := by
          intro hop
          have heq : (pyrIdx (h + 1) 0 j (Nat.zero_le _) (by omega) :: S).filterMap (projPyrL h) =
              pyrIdx h 0 j (Nat.zero_le h) (by omega) :: S.filterMap (projPyrL h) := by
            simp [hproj_j]
          rw [← heq] at hop
          exact hclL ((pyrOpenPath_iff_projL _ (Nat.le_refl h) (by omega)).mp hop)
        have hih := pyramid_close_source_length_ge h (S.filterMap (projPyrL h)) j hjle
          hopenSL hclosedSL
        obtain ⟨r, hr, hmem⟩ := pyr_right_diag_hit hclR
        have hmemS : pyrIdx (h + 1) r (h + 1 - r) (by omega) (by omega) ∈ S := by
          rcases List.mem_cons.mp hmem with heq | hS
          · have hpair := (pyrIdx_eq_iff (h + 1) (by omega) (by omega)
              (Nat.zero_le _) (by omega)).mp heq
            omega
          · exact hS
        have hnone : projPyrL h (pyrIdx (h + 1) r (h + 1 - r) (by omega) (by omega)) = none := by
          rw [projPyrL_pyrIdx]
          have hnot : ¬ (r + (h + 1 - r) ≤ h) := by omega
          simp [hnot]
        have hlen := length_filterMap_add_one_le S (projPyrL h) ⟨_, hmemS, hnone⟩
        omega
      · have hjge : 1 ≤ j := by
          by_contra hlt
          have hj0 : j = 0 := by omega
          have hproj_none : projPyrR h (pyrIdx (h + 1) 0 j (Nat.zero_le _) (by omega)) = none := by
            rw [projPyrR_pyrIdx]; simp [hj0]
          have hSR_eq : (pyrIdx (h + 1) 0 j (Nat.zero_le _) (by omega) :: S).filterMap (projPyrR h) =
              S.filterMap (projPyrR h) := by
            simp [hproj_none]
          have hR1 := (pyrOpenPath_iff_projR S (Nat.le_refl h) (by omega)).mpr hopenR
          rw [← hSR_eq] at hR1
          exact hclR ((pyrOpenPath_iff_projR _ (Nat.le_refl h) (by omega)).mp hR1)
        have hproj_j : projPyrR h (pyrIdx (h + 1) 0 j (Nat.zero_le _) (by omega)) =
            some (pyrIdx h 0 (j - 1) (Nat.zero_le h) (by omega)) := by
          rw [projPyrR_pyrIdx]
          have hc : 1 ≤ j ∧ 0 ≤ h := ⟨hjge, Nat.zero_le h⟩
          simp only [hc, and_self, ↓reduceDIte]
        have hopenSR : PyrOpenPath h (S.filterMap (projPyrR h)) h 0 (Nat.le_refl h) (by omega) :=
          (pyrOpenPath_iff_projR S (Nat.le_refl h) (by omega)).mpr hopenR
        have hclosedSR : ¬ PyrOpenPath h
            (pyrIdx h 0 (j - 1) (Nat.zero_le h) (by omega) :: S.filterMap (projPyrR h))
            h 0 (Nat.le_refl h) (by omega) := by
          intro hop
          have heq : (pyrIdx (h + 1) 0 j (Nat.zero_le _) (by omega) :: S).filterMap (projPyrR h) =
              pyrIdx h 0 (j - 1) (Nat.zero_le h) (by omega) :: S.filterMap (projPyrR h) := by
            simp [hproj_j]
          rw [← heq] at hop
          exact hclR ((pyrOpenPath_iff_projR _ (Nat.le_refl h) (by omega)).mp hop)
        have hih := pyramid_close_source_length_ge h (S.filterMap (projPyrR h)) (j - 1) (by omega)
          hopenSR hclosedSR
        obtain ⟨r, hr, hmem⟩ := pyr_left_diag_hit hclL
        have hmemS : pyrIdx (h + 1) r 0 (by omega) (by omega) ∈ S := by
          rcases List.mem_cons.mp hmem with heq | hS
          · have hpair := (pyrIdx_eq_iff (h + 1) (by omega) (by omega)
              (Nat.zero_le _) (by omega)).mp heq
            omega
          · exact hS
        have hnone : projPyrR h (pyrIdx (h + 1) r 0 (by omega) (by omega)) = none := by
          rw [projPyrR_pyrIdx]; simp
        have hlen := length_filterMap_add_one_le S (projPyrR h) ⟨_, hmemS, hnone⟩
        omega

private theorem pyrOpenPath_place_nonSource {h : Nat} {S : List (Fin (pyramidNumV h))}
    {v : Fin (pyramidNumV h)} (hpos : 0 < (pyrDecode h v).1)
    (hpreds : ∀ u, (pyramidDAG h).HasEdge u v → u ∈ S) :
    ∀ {r c : Nat} (hr : r ≤ h) (hc : c ≤ h - r),
      PyrOpenPath h S r c hr hc → PyrOpenPath h (v :: S) r c hr hc
  | 0, c, hr, hc, hopen => by
      intro hm
      rcases List.mem_cons.mp hm with heq | hS
      · rw [← heq, pyrDecode_pyrIdx] at hpos; omega
      · exact hopen hS
  | r + 1, c, hr, hc, ⟨hnot, hor⟩ => by
      refine ⟨fun hm => ?_, ?_⟩
      · rcases List.mem_cons.mp hm with heq | hS
        · have he1 : (pyramidDAG h).HasEdge (pyrIdx h r c (by omega) (by omega)) v := by
            refine ⟨pyrIdx h r c (by omega) (by omega), pyrIdx h r (c + 1) (by omega) (by omega),
              ?_, Or.inl rfl⟩
            rw [← heq, pyramidDAG_preds_pyrIdx]
            simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]; rfl
          have he2 : (pyramidDAG h).HasEdge (pyrIdx h r (c + 1) (by omega) (by omega)) v := by
            refine ⟨pyrIdx h r c (by omega) (by omega), pyrIdx h r (c + 1) (by omega) (by omega),
              ?_, Or.inr rfl⟩
            rw [← heq, pyramidDAG_preds_pyrIdx]
            simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]; rfl
          have hm1 := hpreds _ he1
          have hm2 := hpreds _ he2
          rcases hor with hL | hR
          · cases r with
            | zero => exact hL hm1
            | succ _ => exact hL.1 hm1
          · cases r with
            | zero => exact hR hm2
            | succ _ => exact hR.1 hm2
        · exact hnot hS
      · exact hor.elim
          (fun hL => Or.inl (pyrOpenPath_place_nonSource hpos hpreds (by omega) (by omega) hL))
          (fun hR => Or.inr (pyrOpenPath_place_nonSource hpos hpreds (by omega) (by omega) hR))

private theorem pyr_pebbleReach_closed (h k : Nat) {S' : List (Fin (pyramidDAG h).numV)}
    (hr' : PebbleReach (pyramidDAG h) [] k S') :
    ¬ PyrOpenPath h S' h 0 (Nat.le_refl h) (by omega) → h + 1 ≤ k := by
  induction hr' with
  | init =>
      intro hcl
      exact False.elim (hcl (pyrOpenPath_nil h h 0 (Nat.le_refl h) (by omega)))
  | sub _ hsub _ ih =>
      intro hcl
      exact ih (fun ho => hcl (pyrOpenPath_mono hsub (Nat.le_refl h) (by omega) ho))
  | @place S₀ v _ hpr hlen ih =>
      intro hcl
      by_cases hopen : PyrOpenPath h S₀ h 0 (Nat.le_refl h) (by omega)
      · by_cases hpos : 0 < (pyrDecode h v).1
        · have hpr' : ∀ u, (pyramidDAG h).HasEdge u v → u ∈ S₀ := fun u he =>
            (hpr u he).elim id (fun hm => by cases hm)
          exact False.elim (hcl (pyrOpenPath_place_nonSource hpos hpr'
            (Nat.le_refl h) (by omega) hopen))
        · have hsp := pyrDecode_spec h v
          have hr0 : (pyrDecode h v).1 = 0 := by omega
          have hjle : (pyrDecode h v).2 ≤ h := by omega
          have hv_eq : v = pyrIdx h 0 (pyrDecode h v).2 (Nat.zero_le h) (by omega) := by
            apply Fin.ext
            change v.val = pyrRowOffset h 0 + (pyrDecode h v).2
            rw [← hsp.2.2, hr0]
          rw [hv_eq] at hcl
          have hge : h ≤ S₀.length :=
            pyramid_close_source_length_ge h S₀ (pyrDecode h v).2 hjle hopen hcl
          simp only [List.length_cons] at hlen
          exact Nat.le_trans (Nat.succ_le_succ hge) hlen
      · exact ih hopen

/-- **Lemma 3.3 (`bpeb_pyramid_lb`, Cook 1974):** The black pebbling space of the height-`h`
pyramid `pyramidDAG h` is at least `h + 1`. -/
theorem bpeb_pyramid_lb (h : Nat) :
    h + 1 ≤ bpeb (pyramidDAG h) [] (pyramidDAG h).sink := by
  obtain ⟨S, hr, hmem⟩ := canPebble_bpeb (pyramidDAG h) [] (pyramidDAG h).sink
  have hmemS : pyrIdx h h 0 (Nat.le_refl h) (by omega) ∈ S := by
    rcases hmem with hS | hNil
    · exact hS
    · cases hNil
  have hclosed : ¬ PyrOpenPath h S h 0 (Nat.le_refl h) (by omega) := by
    cases h with
    | zero => exact fun ho => ho hmemS
    | succ h' => exact fun ho => ho.1 hmemS
  exact pyr_pebbleReach_closed h _ hr hclosed

/-- Decision tree solving the CNF search problem `Search(F)`: internal nodes query a variable
`v : Fin n` and branch on `false` (`onFalse`) vs. `true` (`onTrue`); leaves output a clause
`c ∈ F`. -/
inductive SearchDT {n : Nat} (F : CNF n) : Type where
  | leaf (c : Clause n) (hc : c ∈ F)
  | branch (v : Fin n) (onFalse onTrue : SearchDT F)

/-- Validity of a `SearchDT F` under partial assignment `ρ`: every root-to-leaf path falsifies
its output clause. -/
def SearchDT.Valid {n : Nat} {F : CNF n} : SearchDT F → PartialAssign n → Prop
  | .leaf c _, ρ => c.falsifiedBy ρ = true
  | .branch v t0 t1, ρ => t0.Valid (assignSet ρ v false) ∧ t1.Valid (assignSet ρ v true)

/-- Standard decision-tree depth `DT(T)`. -/
def SearchDT.depth {n : Nat} {F : CNF n} : SearchDT F → Nat
  | .leaf _ _ => 0
  | .branch _ t0 t1 => max t0.depth t1.depth + 1

/-- Asymmetric 1-branch depth `DT_1(T)` (maximum number of `true`-branches along any path). -/
def SearchDT.oneDepth {n : Nat} {F : CNF n} : SearchDT F → Nat
  | .leaf _ _ => 0
  | .branch _ t0 t1 => max t0.oneDepth (t1.oneDepth + 1)

/-- For every `SearchDT`, `T.oneDepth ≤ T.depth`. -/
theorem searchDT_oneDepth_le_depth {n : Nat} {F : CNF n} (T : SearchDT F) :
    T.oneDepth ≤ T.depth := by
  induction T with
  | leaf _ _ => exact Nat.le_refl 0
  | branch _ _ _ ih0 ih1 => simp only [SearchDT.oneDepth, SearchDT.depth]; omega

private inductive DirPath (G : PebDAG) : Fin G.numV → Fin G.numV → List (Fin G.numV) → Prop where
  | single (v : Fin G.numV) : DirPath G v v [v]
  | cons {u m w : Fin G.numV} {π : List (Fin G.numV)} :
      G.HasEdge u m → DirPath G m w π → DirPath G u w (u :: π)

private theorem dirPath_head_mem {G : PebDAG} {u w : Fin G.numV} {π : List (Fin G.numV)}
    (hp : DirPath G u w π) : u ∈ π := by
  cases hp <;> exact List.mem_cons_self

private theorem dirPath_end_mem {G : PebDAG} {u w : Fin G.numV} {π : List (Fin G.numV)}
    (hp : DirPath G u w π) : w ∈ π := by
  induction hp with
  | single _ => exact List.mem_cons_self
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

private theorem dirPath_reach_head {G : PebDAG} {u w : Fin G.numV} {π : List (Fin G.numV)}
    (hp : DirPath G u w π) : ∀ z ∈ π, G.Reach u z := by
  induction hp with
  | single v => intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact .refl _
  | cons he _ ih =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact .refl _
      · exact .step he (ih z hz')

private theorem dirPath_pairwise_reach {G : PebDAG} {u w : Fin G.numV} {π : List (Fin G.numV)}
    (hp : DirPath G u w π) : ∀ x ∈ π, ∀ y ∈ π, G.Reach x y ∨ G.Reach y x := by
  induction hp with
  | single v =>
      intro x hx y hy
      simp only [List.mem_singleton] at hx hy; subst hx; subst hy; exact Or.inl (.refl _)
  | cons he htail ih =>
      intro x hx y hy
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact Or.inl (.refl _)
        · exact Or.inl (.step he (dirPath_reach_head htail y hy'))
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact Or.inr (.step he (dirPath_reach_head htail x hx'))
        · exact ih x hx' y hy'

private theorem dirPath_pred_mem {G : PebDAG} {u w : Fin G.numV} {π : List (Fin G.numV)}
    (hp : DirPath G u w π) : ∀ z ∈ π, z ≠ u → ∃ p ∈ π, G.HasEdge p z := by
  induction hp with
  | single v => intro z hz hne; simp only [List.mem_singleton] at hz; exact False.elim (hne hz)
  | @cons u m w π' he htail ih =>
      intro z hz hne
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact False.elim (hne rfl)
      · by_cases hzm : z = m
        · subst hzm; exact ⟨u, List.mem_cons_self, he⟩
        · obtain ⟨p, hp', hpe⟩ := ih z hz' hzm
          exact ⟨p, List.mem_cons_of_mem u hp', hpe⟩

private theorem dirPath_append {G : PebDAG} {u m w : Fin G.numV} {p1 p2 : List (Fin G.numV)}
    (h1 : DirPath G u m p1) (h2 : DirPath G m w p2) :
    ∃ p : List (Fin G.numV), DirPath G u w p ∧
      (∀ x ∈ p2, x ∈ p) ∧ (∀ x ∈ p, x ∈ p1 ∨ x ∈ p2) := by
  induction h1 with
  | single _ => exact ⟨p2, h2, fun _ h => h, fun _ h => Or.inr h⟩
  | cons he _ ih =>
      obtain ⟨p, hp, hsub2, hcov⟩ := ih h2
      refine ⟨_ :: p, .cons he hp, fun x hx => List.mem_cons_of_mem _ (hsub2 x hx), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl List.mem_cons_self
      · rcases hcov x hx' with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

private inductive RFreeReach (G : PebDAG) (R : List (Fin G.numV)) :
    Fin G.numV → Fin G.numV → Prop where
  | refl (w : Fin G.numV) : w ∉ R → RFreeReach G R w w
  | step {u m w : Fin G.numV} :
      u ∉ R → G.HasEdge u m → RFreeReach G R m w → RFreeReach G R u w

private theorem rFreeReach_to_dirPath {G : PebDAG} {R : List (Fin G.numV)} {u w : Fin G.numV}
    (hr : RFreeReach G R u w) :
    ∃ π : List (Fin G.numV), DirPath G u w π ∧ ∀ z ∈ π, z ∉ R := by
  induction hr with
  | refl w hw =>
      exact ⟨[w], .single w, fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact hw⟩
  | step hu he _ ih =>
      obtain ⟨π, hp, hdisj⟩ := ih
      refine ⟨_ :: π, .cons he hp, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hu
      · exact hdisj z hz'

private theorem bpeb_cons_eq_of_not_rFreeReach {G : PebDAG} {R : List (Fin G.numV)}
    {v w : Fin G.numV} (hw : w ∉ R) (hnr : ¬ RFreeReach G R v w) :
    bpeb G (v :: R) w = bpeb G R w := by
  apply Nat.le_antisymm
  · obtain ⟨S, hr, hmem⟩ := canPebble_bpeb G R w
    refine bpeb_le_of_canPebble ⟨S, pebbleReach_mono_P (fun x hx => List.mem_cons_of_mem v hx) hr, ?_⟩
    exact hmem.elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem v h))
  · classical
    obtain ⟨S, hr, hmem⟩ := canPebble_bpeb G (v :: R) w
    let filt : List (Fin G.numV) → List (Fin G.numV) := fun L => L.filter (fun x => decide (RFreeReach G R x w))
    have hfilt : ∀ {S' : List (Fin G.numV)}, PebbleReach G (v :: R) (bpeb G (v :: R) w) S' →
        PebbleReach G R (bpeb G (v :: R) w) (filt S') := by
      intro S' hr'
      induction hr' with
      | init => exact .init
      | sub _ hsub hlen ih =>
          refine .sub ih (fun x hx => ?_) (Nat.le_trans (List.length_filter_le _ _) hlen)
          rw [List.mem_filter] at hx ⊢
          exact ⟨hsub x hx.1, hx.2⟩
      | @place S₀ u _ hpr hlen ih =>
          by_cases hfr : RFreeReach G R u w
          · have hpr' : ∀ p, G.HasEdge p u → p ∈ filt S₀ ∨ p ∈ R := by
              intro p he
              by_cases hpR : p ∈ R
              · exact Or.inr hpR
              · have hpfr : RFreeReach G R p w := .step hpR he hfr
                have hpne : p ≠ v := fun heq => hnr (heq ▸ hpfr)
                rcases hpr p he with hpS | hpVR
                · exact Or.inl (List.mem_filter.mpr ⟨hpS, decide_eq_true hpfr⟩)
                · rcases List.mem_cons.mp hpVR with rfl | hpR'
                  · exact False.elim (hpne rfl)
                  · exact Or.inr hpR'
            have hcons : filt (u :: S₀) = u :: filt S₀ := by
              dsimp only [filt]; simp [hfr]
            rw [hcons]
            exact .place u ih hpr' (by
              have hl : (filt S₀).length ≤ S₀.length := List.length_filter_le _ S₀
              simp only [List.length_cons] at hlen ⊢; omega)
          · have hcons : filt (u :: S₀) = filt S₀ := by
              dsimp only [filt]; simp [hfr]
            rw [hcons]; exact ih
    refine bpeb_le_of_canPebble ⟨filt S, hfilt hr, ?_⟩
    rcases hmem with hS | hVR
    · exact Or.inl (List.mem_filter.mpr ⟨hS, decide_eq_true (.refl w hw)⟩)
    · rcases List.mem_cons.mp hVR with rfl | hR
      · exact False.elim (hnr (.refl _ hw))
      · exact False.elim (hw hR)

private theorem assignSet_eq_of_eq {n : Nat} {ρ : PartialAssign n} {v : Fin n} {b : Bool}
    (h : ρ v = some b) : assignSet ρ v b = ρ := by
  funext x
  dsimp only [assignSet]
  by_cases hxv : x = v
  · subst hxv; simp [h]
  · simp [hxv]

private theorem pebHint_dt1_inv {G : PebDAG} {hints : List (Fin G.numV × Fin G.numV)}
    (hhints : ∀ p ∈ hints, G.IsSibling p.1 p.2) (T : SearchDT (pebHintCNF G hints)) :
    ∀ (ρ : PartialAssign G.numV) (R : List (Fin G.numV)) (w : Fin G.numV) (π : List (Fin G.numV)),
      T.Valid ρ →
      (∀ x, x ∈ R ↔ ρ x = some true) →
      (∀ z, ρ z = some false → z ∈ π) →
      DirPath G w G.sink π →
      (∀ z ∈ π, z ∉ R) →
      bpeb G R w - 1 ≤ T.oneDepth := by
  induction T with
  | leaf c hc =>
      intro ρ R w π hval hR hZ hpath hdisj
      by_cases hle1 : bpeb G R w ≤ 1
      · simp only [SearchDT.oneDepth]; omega
      · exfalso
        have hge2 : 2 ≤ bpeb G R w := by omega
        have hfals : ∀ l ∈ c, ρ l.var = some (!l.sign) := (Clause.falsifiedBy_iff ρ c).mp hval
        dsimp only [pebHintCNF] at hc
        rcases List.mem_append.mp hc with hAB | hHint
        · rcases List.mem_append.mp hAB with hVert | hSink
          · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hVert
            cases hpr : G.preds u with
            | none =>
                have hfu : ρ u = some false := hfals ⟨u, true⟩ (by simp [hpr])
                have huπ : u ∈ π := hZ u hfu
                by_cases huw : u = w
                · subst huw
                  have hcan1 : CanPebble G R u 1 :=
                    ⟨[u], .place u .init (fun p ⟨p₁, p₂, hp, _⟩ => by rw [hpr] at hp; cases hp)
                      (Nat.le_refl 1), Or.inl List.mem_cons_self⟩
                  have := bpeb_le_of_canPebble hcan1; omega
                · obtain ⟨p, _, p₁, p₂, hp, _⟩ := dirPath_pred_mem hpath u huπ huw
                  rw [hpr] at hp; cases hp
            | some uv =>
                rcases uv with ⟨p₁, p₂⟩
                have h1 : ρ p₁ = some true := hfals ⟨p₁, false⟩ (by simp [hpr])
                have h2 : ρ p₂ = some true := hfals ⟨p₂, false⟩ (by simp [hpr])
                have h3 : ρ u = some false := hfals ⟨u, true⟩ (by simp [hpr])
                have huπ : u ∈ π := hZ u h3
                by_cases huw : u = w
                · subst huw
                  have hcan1 : CanPebble G R u 1 := by
                    refine ⟨[u], .place u .init (fun q ⟨q₁, q₂, hp, hor⟩ => ?_) (Nat.le_refl 1),
                      Or.inl List.mem_cons_self⟩
                    rw [hpr] at hp; cases hp
                    rcases hor with rfl | rfl
                    · exact Or.inr ((hR q).mpr h1)
                    · exact Or.inr ((hR q).mpr h2)
                  have := bpeb_le_of_canPebble hcan1; omega
                · obtain ⟨q, hqπ, q₁, q₂, hp, hor⟩ := dirPath_pred_mem hpath u huπ huw
                  rw [hpr] at hp; cases hp
                  rcases hor with rfl | rfl
                  · exact hdisj q hqπ ((hR q).mpr h1)
                  · exact hdisj q hqπ ((hR q).mpr h2)
          · simp only [List.mem_singleton] at hSink; subst hSink
            have hs1 : ρ G.sink = some true := hfals ⟨G.sink, false⟩ (by simp)
            exact hdisj G.sink (dirPath_end_mem hpath) ((hR G.sink).mpr hs1)
        · obtain ⟨⟨s₁, s₂⟩, hmem, rfl⟩ := List.mem_map.mp hHint
          have hsib := hhints (s₁, s₂) hmem
          have h1 : ρ s₁ = some false := hfals ⟨s₁, true⟩ (by simp)
          have h2 : ρ s₂ = some false := hfals ⟨s₂, true⟩ (by simp)
          rcases dirPath_pairwise_reach hpath s₁ (hZ s₁ h1) s₂ (hZ s₂ h2) with hr | hr
          · exact hsib.2.2.1 hr
          · exact hsib.2.2.2 hr
  | branch v t0 t1 ih0 ih1 =>
      intro ρ R w π ⟨hval0, hval1⟩ hR hZ hpath hdisj
      by_cases hle1 : bpeb G R w ≤ 1
      · simp only [SearchDT.oneDepth]; omega
      · have hge2 : 2 ≤ bpeb G R w := by omega
        have hwR : w ∉ R := hdisj w (dirPath_head_mem hpath)
        cases hρv : ρ v with
        | some b =>
            cases b with
            | false =>
                rw [assignSet_eq_of_eq hρv] at hval0
                have h0 := ih0 ρ R w π hval0 hR hZ hpath hdisj
                simp only [SearchDT.oneDepth]; omega
            | true =>
                rw [assignSet_eq_of_eq hρv] at hval1
                have h1 := ih1 ρ R w π hval1 hR hZ hpath hdisj
                simp only [SearchDT.oneDepth]; omega
        | none =>
            have hR_set0 : ∀ x, x ∈ R ↔ assignSet ρ v false x = some true := by
              intro x; dsimp only [assignSet]; by_cases hx : x = v
              · subst hx; simp [hR x, hρv]
              · simp [hx, hR x]
            have hR_set1 : ∀ x, x ∈ v :: R ↔ assignSet ρ v true x = some true := by
              intro x; dsimp only [assignSet]; by_cases hx : x = v
              · subst hx; simp
              · simp [hx, hR x]
            have hZ_set1 : ∀ z, assignSet ρ v true z = some false → z ∈ π := by
              intro z hz; dsimp only [assignSet] at hz; split_ifs at hz
              · cases hz
              · exact hZ z hz
            by_cases hvπ : v ∈ π
            · have hZ0 : ∀ z, assignSet ρ v false z = some false → z ∈ π := by
                intro z hz; dsimp only [assignSet] at hz; split_ifs at hz with hzv
                · exact hzv ▸ hvπ
                · exact hZ z hz
              have h0 := ih0 (assignSet ρ v false) R w π hval0 hR_set0 hZ0 hpath hdisj
              simp only [SearchDT.oneDepth]; omega
            · by_cases hfr : RFreeReach G R v w
              · have hstep := bpeb_intermediate G R v w
                by_cases hcmp : bpeb G (v :: R) w + 1 ≤ bpeb G R v
                · obtain ⟨p1, hp1, hdisj1⟩ := rFreeReach_to_dirPath hfr
                  obtain ⟨p', hp', hsub2, hcov⟩ := dirPath_append hp1 hpath
                  have hZ0 : ∀ z, assignSet ρ v false z = some false → z ∈ p' := by
                    intro z hz; dsimp only [assignSet] at hz; split_ifs at hz with hzv
                    · exact hzv ▸ dirPath_head_mem hp'
                    · exact hsub2 z (hZ z hz)
                  have hdisj' : ∀ z ∈ p', z ∉ R := fun z hz =>
                    (hcov z hz).elim (hdisj1 z) (hdisj z)
                  have h0 := ih0 (assignSet ρ v false) R v p' hval0 hR_set0 hZ0 hp' hdisj'
                  simp only [SearchDT.oneDepth]; omega
                · have hdisj1 : ∀ z ∈ π, z ∉ v :: R := fun z hz hm =>
                    (List.mem_cons.mp hm).elim (fun heq => hvπ (heq ▸ hz)) (hdisj z hz)
                  have h1 := ih1 (assignSet ρ v true) (v :: R) w π hval1 hR_set1 hZ_set1 hpath hdisj1
                  simp only [SearchDT.oneDepth]; omega
              · have heq := bpeb_cons_eq_of_not_rFreeReach hwR hfr
                have hdisj1 : ∀ z ∈ π, z ∉ v :: R := fun z hz hm =>
                  (List.mem_cons.mp hm).elim (fun heq => hvπ (heq ▸ hz)) (hdisj z hz)
                have h1 := ih1 (assignSet ρ v true) (v :: R) w π hval1 hR_set1 hZ_set1 hpath hdisj1
                rw [heq] at h1
                simp only [SearchDT.oneDepth]; omega

/-- **Lemma 3.5 (`pebHint_dt1_ge_bpeb_sub_one`):** Every valid decision tree `T` solving
`Search(pebHintCNF G hints)` (with valid sibling hints) has 1-branch depth
`bpeb G [] G.sink - 1 ≤ T.oneDepth`. -/
theorem pebHint_dt1_ge_bpeb_sub_one {G : PebDAG} {hints : List (Fin G.numV × Fin G.numV)}
    (hhints : ∀ p ∈ hints, G.IsSibling p.1 p.2) (T : SearchDT (pebHintCNF G hints))
    (hval : T.Valid (emptyAssign G.numV)) :
    bpeb G [] G.sink - 1 ≤ T.oneDepth :=
  pebHint_dt1_inv hhints T (emptyAssign G.numV) [] G.sink [G.sink] hval
    (fun _ => by simp [emptyAssign]) (fun _ h => by simp [emptyAssign] at h)
    (.single G.sink) (fun _ _ hm => by cases hm)

/-- Compatibility invariant linking a partial assignment `ρF` on `F` with a partial assignment
`ρOR` on `composeOR F` for the constructive Lemma 3.7 extraction. -/
def ORCompat {n : Nat} (ρF : PartialAssign n) (ρOR : PartialAssign (2 * n)) : Prop :=
  ∀ x : Fin n,
    (ρF x = none → ρOR (orVar0 x) = none ∧ ρOR (orVar1 x) = none) ∧
    (ρF x = some false → ρOR (orVar0 x) ≠ some true ∧ ρOR (orVar1 x) ≠ some true) ∧
    (ρF x = some true → ¬ (ρOR (orVar0 x) = some false ∧ ρOR (orVar1 x) = some false))

private theorem clauseComposeOR_falsified {n : Nat} {ρF : PartialAssign n}
    {ρOR : PartialAssign (2 * n)} (hcomp : ORCompat ρF ρOR) :
    ∀ {c : Clause n} {c' : Clause (2 * n)},
      c' ∈ clauseComposeOR c → c'.falsifiedBy ρOR = true → c.falsifiedBy ρF = true
  | [], c', hc', _ => by simp [Clause.falsifiedBy]
  | ⟨v, true⟩ :: rest, c', hc', hfals => by
      dsimp only [clauseComposeOR] at hc'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc'
      have hf := (Clause.falsifiedBy_iff ρOR _).mp hfals
      have h0 : ρOR (orVar0 v) = some false := hf ⟨orVar0 v, true⟩ (by simp)
      have h1 : ρOR (orVar1 v) = some false := hf ⟨orVar1 v, true⟩ (by simp)
      have hv : ρF v = some false := by
        rcases hcomp v with ⟨hN, _, hT⟩
        cases hfv : ρF v with
        | none => have h := (hN hfv).1; rw [h0] at h; cases h
        | some b =>
            cases b with
            | false => rfl
            | true => exact False.elim (hT hfv ⟨h0, h1⟩)
      have hrest : Clause.falsifiedBy ρOR r = true :=
        (Clause.falsifiedBy_iff ρOR r).mpr (fun l hl => hf l (by simp [hl]))
      exact (Clause.falsifiedBy_iff ρF _).mpr (fun l hl => by
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact hv
        · exact (Clause.falsifiedBy_iff ρF rest).mp
            (clauseComposeOR_falsified hcomp hr hrest) l hl')
  | ⟨v, false⟩ :: rest, c', hc', hfals => by
      dsimp only [clauseComposeOR] at hc'
      have hf := (Clause.falsifiedBy_iff ρOR _).mp hfals
      have hsub : ∃ r ∈ clauseComposeOR rest,
          (ρOR (orVar0 v) = some true ∨ ρOR (orVar1 v) = some true) ∧
          Clause.falsifiedBy ρOR r = true := by
        rcases List.mem_append.mp hc' with hL | hR
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
          exact ⟨r, hr, Or.inl (hf ⟨orVar0 v, false⟩ (by simp)),
            (Clause.falsifiedBy_iff ρOR r).mpr (fun l hl => hf l (by simp [hl]))⟩
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hR
          exact ⟨r, hr, Or.inr (hf ⟨orVar1 v, false⟩ (by simp)),
            (Clause.falsifiedBy_iff ρOR r).mpr (fun l hl => hf l (by simp [hl]))⟩
      obtain ⟨r, hr, htr, hrest⟩ := hsub
      have hv : ρF v = some true := by
        rcases hcomp v with ⟨hN, hF, _⟩
        cases hfv : ρF v with
        | none =>
            rcases htr with h0 | h1
            · have h := (hN hfv).1; rw [h0] at h; cases h
            · have h := (hN hfv).2; rw [h1] at h; cases h
        | some b =>
            cases b with
            | false =>
                rcases htr with h0 | h1
                · exact False.elim ((hF hfv).1 h0)
                · exact False.elim ((hF hfv).2 h1)
            | true => rfl
      exact (Clause.falsifiedBy_iff ρF _).mpr (fun l hl => by
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact hv
        · exact (Clause.falsifiedBy_iff ρF rest).mp
            (clauseComposeOR_falsified hcomp hr hrest) l hl')

private theorem dpll_extract_searchDT {n : Nat} {F : CNF n} (d : DPLLTree (2 * n)) :
    ∀ (ρF : PartialAssign n) (ρOR : PartialAssign (2 * n)),
      ORCompat ρF ρOR → d.isValid (composeOR F) ρOR = true →
      ∃ T : SearchDT F, T.Valid ρF ∧ 2 ^ T.oneDepth ≤ d.leaves := by
  induction d with
  | falsified c' =>
      intro ρF ρOR hcomp hval
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨c, hcF, hc'⟩ := List.mem_flatMap.mp hval.1
      exact ⟨.leaf c hcF, clauseComposeOR_falsified hcomp hc' hval.2, Nat.le_refl 1⟩
  | branch w d0 d1 ih0 ih1 =>
      intro ρF ρOR hcomp hval
      simp only [DPLLTree.isValid, Bool.and_eq_true] at hval
      let x : Fin n := ⟨w.val / 2, by omega⟩
      have hw_or : w = orVar0 x ∨ w = orVar1 x := by
        by_cases heven : w.val % 2 = 0
        · exact Or.inl (Fin.ext (by dsimp only [orVar0, x]; omega))
        · exact Or.inr (Fin.ext (by dsimp only [orVar1, x]; omega))
      have hne_other : ∀ y : Fin n, y ≠ x → orVar0 y ≠ w ∧ orVar1 y ≠ w := by
        intro y hy
        have hvy : y.val ≠ x.val := fun heq => hy (Fin.ext heq)
        constructor
        · intro heq; have hv := congrArg Fin.val heq
          dsimp only [orVar0, x] at hv hvy; omega
        · intro heq; have hv := congrArg Fin.val heq
          dsimp only [orVar1, x] at hv hvy; omega
      cases hρx : ρF x with
      | some b =>
          cases b with
          | false =>
              have hcomp0 : ORCompat ρF (assignSet ρOR w false) := by
                intro y
                by_cases hy : y = x
                · subst hy
                  have hF := (hcomp x).2.1 hρx
                  refine ⟨fun h => (by rw [hρx] at h; cases h), fun _ => ?_,
                    fun h => (by rw [hρx] at h; cases h)⟩
                  dsimp only [assignSet]; constructor <;> (split_ifs <;> simp [hF])
                · obtain ⟨h0, h1⟩ := hne_other y hy
                  have hA : assignSet ρOR w false (orVar0 y) = ρOR (orVar0 y) := by simp [assignSet, h0]
                  have hB : assignSet ρOR w false (orVar1 y) = ρOR (orVar1 y) := by simp [assignSet, h1]
                  simpa only [hA, hB] using hcomp y
              obtain ⟨T, hTv, hTl⟩ := ih0 ρF (assignSet ρOR w false) hcomp0 hval.1.2
              exact ⟨T, hTv, Nat.le_trans hTl (Nat.le_add_right _ _)⟩
          | true =>
              have hcomp1 : ORCompat ρF (assignSet ρOR w true) := by
                intro y
                by_cases hy : y = x
                · subst hy
                  refine ⟨fun h => (by rw [hρx] at h; cases h), fun h => (by rw [hρx] at h; cases h),
                    fun _ => ?_⟩
                  dsimp only [assignSet]
                  rcases hw_or with hw0 | hw1
                  · rw [hw0]; simp
                  · rw [hw1]; simp
                · obtain ⟨h0, h1⟩ := hne_other y hy
                  have hA : assignSet ρOR w true (orVar0 y) = ρOR (orVar0 y) := by simp [assignSet, h0]
                  have hB : assignSet ρOR w true (orVar1 y) = ρOR (orVar1 y) := by simp [assignSet, h1]
                  simpa only [hA, hB] using hcomp y
              obtain ⟨T, hTv, hTl⟩ := ih1 ρF (assignSet ρOR w true) hcomp1 hval.2
              exact ⟨T, hTv, Nat.le_trans hTl (Nat.le_add_left _ _)⟩
      | none =>
          have hN := (hcomp x).1 hρx
          have hcomp0 : ORCompat (assignSet ρF x false) (assignSet ρOR w false) := by
            intro y
            by_cases hy : y = x
            · subst hy
              refine ⟨fun h => by simp [assignSet] at h, fun _ => ?_,
                fun h => by simp [assignSet] at h⟩
              dsimp only [assignSet]; constructor <;> (split_ifs <;> simp [hN])
            · obtain ⟨h0, h1⟩ := hne_other y hy
              have hF : assignSet ρF x false y = ρF y := by simp [assignSet, hy]
              have hA : assignSet ρOR w false (orVar0 y) = ρOR (orVar0 y) := by simp [assignSet, h0]
              have hB : assignSet ρOR w false (orVar1 y) = ρOR (orVar1 y) := by simp [assignSet, h1]
              simpa only [hF, hA, hB] using hcomp y
          have hcomp1a : ORCompat (assignSet ρF x true) (assignSet ρOR w false) := by
            intro y
            by_cases hy : y = x
            · subst hy
              refine ⟨fun h => by simp [assignSet] at h, fun h => by simp [assignSet] at h,
                fun _ => ?_⟩
              dsimp only [assignSet]
              rcases hw_or with hw0 | hw1
              · rw [hw0]
                have hne01 : orVar1 x ≠ orVar0 x := by
                  intro heq; have hv := congrArg Fin.val heq; dsimp only [orVar0, orVar1] at hv; omega
                simp [hne01, hN.2]
              · rw [hw1]
                have hne01 : orVar0 x ≠ orVar1 x := by
                  intro heq; have hv := congrArg Fin.val heq; dsimp only [orVar0, orVar1] at hv; omega
                simp [hne01, hN.1]
            · obtain ⟨h0, h1⟩ := hne_other y hy
              have hF : assignSet ρF x true y = ρF y := by simp [assignSet, hy]
              have hA : assignSet ρOR w false (orVar0 y) = ρOR (orVar0 y) := by simp [assignSet, h0]
              have hB : assignSet ρOR w false (orVar1 y) = ρOR (orVar1 y) := by simp [assignSet, h1]
              simpa only [hF, hA, hB] using hcomp y
          have hcomp1b : ORCompat (assignSet ρF x true) (assignSet ρOR w true) := by
            intro y
            by_cases hy : y = x
            · subst hy
              refine ⟨fun h => by simp [assignSet] at h, fun h => by simp [assignSet] at h,
                fun _ => ?_⟩
              dsimp only [assignSet]
              rcases hw_or with hw0 | hw1
              · rw [hw0]; simp
              · rw [hw1]; simp
            · obtain ⟨h0, h1⟩ := hne_other y hy
              have hF : assignSet ρF x true y = ρF y := by simp [assignSet, hy]
              have hA : assignSet ρOR w true (orVar0 y) = ρOR (orVar0 y) := by simp [assignSet, h0]
              have hB : assignSet ρOR w true (orVar1 y) = ρOR (orVar1 y) := by simp [assignSet, h1]
              simpa only [hF, hA, hB] using hcomp y
          obtain ⟨T0, hT0v, hT0l⟩ := ih0 (assignSet ρF x false) (assignSet ρOR w false) hcomp0 hval.1.2
          obtain ⟨T1a, hT1av, hT1al⟩ := ih0 (assignSet ρF x true) (assignSet ρOR w false) hcomp1a hval.1.2
          obtain ⟨T1b, hT1bv, hT1bl⟩ := ih1 (assignSet ρF x true) (assignSet ρOR w true) hcomp1b hval.2
          let T1 := if T1a.oneDepth ≤ T1b.oneDepth then T1a else T1b
          have hT1v : T1.Valid (assignSet ρF x true) := by
            dsimp only [T1]; split_ifs <;> assumption
          have hT1_le : 2 ^ (T1.oneDepth + 1) ≤ d0.leaves + d1.leaves := by
            dsimp only [T1]
            split_ifs with hle
            · have hpow : 2 ^ T1a.oneDepth ≤ 2 ^ T1b.oneDepth := Nat.pow_le_pow_right (by decide) hle
              rw [Nat.pow_succ]; omega
            · have hpow : 2 ^ T1b.oneDepth ≤ 2 ^ T1a.oneDepth := Nat.pow_le_pow_right (by decide) (by omega)
              rw [Nat.pow_succ]; omega
          refine ⟨.branch x T0 T1, ⟨hT0v, hT1v⟩, ?_⟩
          simp only [SearchDT.oneDepth, DPLLTree.leaves]
          by_cases hm : T0.oneDepth ≤ T1.oneDepth + 1
          · rw [Nat.max_eq_right hm]; exact hT1_le
          · rw [Nat.max_eq_left (by omega)]; exact Nat.le_trans hT0l (Nat.le_add_right _ _)

/-- **Lemma 3.7 (`composeOR_dpll_exp_lb`):** Every `DPLLRefutation` of `composeOR F` yields a
valid `SearchDT F` with `2 ^ T.oneDepth ≤ d.tree.leaves`. -/
theorem composeOR_dpll_exp_lb {n : Nat} {F : CNF n} (d : DPLLRefutation (composeOR F)) :
    ∃ T : SearchDT F, T.Valid (emptyAssign n) ∧ 2 ^ T.oneDepth ≤ d.tree.leaves :=
  dpll_extract_searchDT d.tree (emptyAssign n) (emptyAssign (2 * n))
    (fun _ => ⟨fun _ => ⟨rfl, rfl⟩, fun h => by simp [emptyAssign] at h, fun h => by simp [emptyAssign] at h⟩)
    d.valid

/-- **Lemma 3.7 for `TreeResProof` (`composeOR_treeRes_exp_lb`):** Every `TreeResProof` of
`composeOR F` yields a valid `SearchDT F` with `2 ^ T.oneDepth ≤ t.tree.leaves ≤ t.tree.size`. -/
theorem composeOR_treeRes_exp_lb {n : Nat} {F : CNF n} (t : TreeResProof (composeOR F)) :
    ∃ T : SearchDT F, T.Valid (emptyAssign n) ∧
      2 ^ T.oneDepth ≤ t.tree.leaves ∧ 2 ^ T.oneDepth ≤ t.tree.size := by
  obtain ⟨T, hTv, hTl⟩ := composeOR_dpll_exp_lb t.toDPLL
  have h1 : 2 ^ T.oneDepth ≤ t.tree.leaves :=
    Nat.le_trans hTl (treeResToDPLL_leaves_le t.tree (emptyAssign (2 * n)))
  exact ⟨T, hTv, h1, Nat.le_trans h1 t.tree.leaves_le_size⟩

/-- **Theorem 3.8 (`treeRes_vs_maxRes_exp_separation` — Exponential `TreeRes` vs. `MaxRes`
Separation):** For every pyramid height `h`, `PebHint(P_h) ◦ OR` (on `2 * pyramidNumV h`
variables, where `pyramidNumV h = (h + 1) * (h + 2) / 2`) admits a weakening-free
`MaxResRefutation` (and `MaxResWRefutation`) of linear size `≤ 8 * pyramidNumV h + 2`, whereas
every `TreeResProof` has at least `2 ^ h` leaves and size at least `2 ^ h`. -/
theorem treeRes_vs_maxRes_exp_separation (h : Nat) :
    (∃ π : MaxResRefutation (pyramidPebHintOR h), π.size ≤ 8 * pyramidNumV h + 2) ∧
    (∃ πw : MaxResWRefutation (pyramidPebHintOR h), πw.size ≤ 8 * pyramidNumV h + 2) ∧
    (∀ t : TreeResProof (pyramidPebHintOR h),
      2 ^ h ≤ t.tree.leaves ∧ 2 ^ h ≤ t.tree.size) := by
  obtain ⟨π, hπ⟩ := pyramid_pebHintOR_maxRes_linear h
  refine ⟨⟨π, hπ⟩, ⟨maxResRefutationToMaxResW π, by simpa using hπ⟩, fun t => ?_⟩
  obtain ⟨T, hTv, hTl, hTs⟩ := composeOR_treeRes_exp_lb t
  have hdt1 : bpeb (pyramidDAG h) [] (pyramidDAG h).sink - 1 ≤ T.oneDepth :=
    pebHint_dt1_ge_bpeb_sub_one (pyramidHints_valid h) T hTv
  have hcook := bpeb_pyramid_lb h
  have hge : h ≤ T.oneDepth := Nat.le_trans (Nat.le_sub_of_add_le hcook) hdt1
  have hpow : 2 ^ h ≤ 2 ^ T.oneDepth := Nat.pow_le_pow_right (by decide) hge
  exact ⟨Nat.le_trans hpow hTl, Nat.le_trans hpow hTs⟩

/-! ### §3.1 Necessity of `DT_1`: Flipped Pebbling Counterexample `Peb'(P_h) ◦ OR` -/

/-- Polarity-flipped pebbling formula `Peb'(G)`: sources `[¬w]`, internal `[u, v, ¬w]`, sink
`[G.sink]`. -/
def pebFlippedCNF (G : PebDAG) : CNF G.numV :=
  (List.finRange G.numV).map (fun w =>
    match G.preds w with
    | none => [⟨w, false⟩]
    | some (u, v) => [⟨u, true⟩, ⟨v, true⟩, ⟨w, false⟩]) ++
  [[⟨G.sink, true⟩]]

private def flipClause {n : Nat} (c : Clause n) : Clause n :=
  c.map negLit

private def flipAssign {n : Nat} (ρ : PartialAssign n) : PartialAssign n :=
  fun v => (ρ v).map (!·)

private def flipSearchDT {G : PebDAG} :
    SearchDT (pebFlippedCNF G) → SearchDT (pebHintCNF G [])
  | .leaf c hc =>
      .leaf (flipClause c) (by
        dsimp only [pebFlippedCNF] at hc
        dsimp only [pebHintCNF]
        simp only [List.map_nil, List.append_nil]
        rcases List.mem_append.mp hc with hL | hR
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hL
          refine List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, ?_⟩)
          cases G.preds w <;> rfl
        · simp only [List.mem_singleton] at hR; subst hR
          exact List.mem_append_right _ (by simp [flipClause, negLit]))
  | .branch v t0 t1 => .branch v (flipSearchDT t1) (flipSearchDT t0)

private theorem flipSearchDT_depth {G : PebDAG} (T : SearchDT (pebFlippedCNF G)) :
    (flipSearchDT T).depth = T.depth := by
  induction T with
  | leaf _ _ => rfl
  | branch _ _ _ ih0 ih1 => simp only [flipSearchDT, SearchDT.depth, ih0, ih1, Nat.max_comm]

private theorem flipSearchDT_valid {G : PebDAG} (T : SearchDT (pebFlippedCNF G)) :
    ∀ ρ : PartialAssign G.numV, T.Valid ρ → (flipSearchDT T).Valid (flipAssign ρ) := by
  induction T with
  | leaf c hc =>
      intro ρ hval
      have hf := (Clause.falsifiedBy_iff ρ c).mp hval
      refine (Clause.falsifiedBy_iff (flipAssign ρ) (flipClause c)).mpr (fun l hl => ?_)
      obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
      have h0 := hf l₀ hl₀
      dsimp only [flipAssign, negLit]
      rw [h0]; cases l₀.sign <;> rfl
  | branch v t0 t1 ih0 ih1 =>
      intro ρ ⟨hv0, hv1⟩
      have hA : assignSet (flipAssign ρ) v false = flipAssign (assignSet ρ v true) := by
        funext x; dsimp only [assignSet, flipAssign]; split_ifs <;> rfl
      have hB : assignSet (flipAssign ρ) v true = flipAssign (assignSet ρ v false) := by
        funext x; dsimp only [assignSet, flipAssign]; split_ifs <;> rfl
      exact ⟨hA ▸ ih1 _ hv1, hB ▸ ih0 _ hv0⟩

/-- Standard decision-tree depth of `Search(pebFlippedCNF (pyramidDAG h))` is still at least `h`. -/
theorem pebFlipped_dt_ge_height (h : Nat) (T : SearchDT (pebFlippedCNF (pyramidDAG h)))
    (hval : T.Valid (emptyAssign (pyramidNumV h))) : h ≤ T.depth := by
  have hfv : (flipSearchDT T).Valid (emptyAssign (pyramidNumV h)) := by
    have he : flipAssign (emptyAssign (pyramidNumV h)) = emptyAssign (pyramidNumV h) := by
      funext _; rfl
    exact he ▸ flipSearchDT_valid T _ hval
  have h1 := pebHint_dt1_ge_bpeb_sub_one (hints := []) (fun _ hm => by cases hm) _ hfv
  have h2 := searchDT_oneDepth_le_depth (flipSearchDT T)
  have h3 := bpeb_pyramid_lb h
  rw [flipSearchDT_depth] at h2
  omega

private def pebFlippedOR_dpll_aux (G : PebDAG) :
    (i : Nat) → i ≤ G.numV → DPLLTree (2 * G.numV)
  | i, _ =>
      if hlt : i < G.numV then
        let w : Fin G.numV := ⟨i, hlt⟩
        let c0 : Clause (2 * G.numV) := match G.preds w with
          | none => [⟨orVar0 w, false⟩]
          | some (u, v) =>
              [⟨orVar0 u, true⟩, ⟨orVar1 u, true⟩, ⟨orVar0 v, true⟩, ⟨orVar1 v, true⟩,
               ⟨orVar0 w, false⟩]
        let c1 : Clause (2 * G.numV) := match G.preds w with
          | none => [⟨orVar1 w, false⟩]
          | some (u, v) =>
              [⟨orVar0 u, true⟩, ⟨orVar1 u, true⟩, ⟨orVar0 v, true⟩, ⟨orVar1 v, true⟩,
               ⟨orVar1 w, false⟩]
        .branch (orVar0 w)
          (.branch (orVar1 w) (pebFlippedOR_dpll_aux G (i + 1) hlt) (.falsified c1))
          (.falsified c0)
      else .falsified [⟨orVar0 G.sink, true⟩, ⟨orVar1 G.sink, true⟩]
  termination_by i _ => G.numV - i

private theorem pebFlippedOR_dpll_aux_leaves (G : PebDAG) (i : Nat) (hi : i ≤ G.numV) :
    (pebFlippedOR_dpll_aux G i hi).leaves = 2 * (G.numV - i) + 1 := by
  unfold pebFlippedOR_dpll_aux
  split_ifs with hlt
  · simp only [DPLLTree.leaves, pebFlippedOR_dpll_aux_leaves G (i + 1) hlt]; omega
  · simp only [DPLLTree.leaves]; omega
  termination_by G.numV - i

private theorem pebFlippedOR_dpll_aux_valid (G : PebDAG) (i : Nat) (hi : i ≤ G.numV)
    (ρ : PartialAssign (2 * G.numV))
    (hinv : ∀ u : Fin G.numV, u.val < i → ρ (orVar0 u) = some false ∧ ρ (orVar1 u) = some false)
    (hnone : ∀ u : Fin G.numV, i ≤ u.val → ρ (orVar0 u) = none ∧ ρ (orVar1 u) = none) :
    (pebFlippedOR_dpll_aux G i hi).isValid (composeOR (pebFlippedCNF G)) ρ = true := by
  unfold pebFlippedOR_dpll_aux
  split_ifs with hlt
  · let w : Fin G.numV := ⟨i, hlt⟩
    have hmem_ax : ∀ (isSecond : Bool),
        (match G.preds w with
         | none => [⟨if isSecond then orVar1 w else orVar0 w, false⟩]
         | some (u, v) =>
             [⟨orVar0 u, true⟩, ⟨orVar1 u, true⟩, ⟨orVar0 v, true⟩, ⟨orVar1 v, true⟩,
              ⟨if isSecond then orVar1 w else orVar0 w, false⟩]) ∈
          composeOR (pebFlippedCNF G) := by
      intro isSecond
      refine List.mem_flatMap.mpr ⟨_, List.mem_append_left _ (List.mem_map.mpr
        ⟨w, List.mem_finRange w, rfl⟩), ?_⟩
      cases hpr : G.preds w with
      | none => cases isSecond <;> simp [clauseComposeOR]
      | some uv => cases isSecond <;> simp [clauseComposeOR]
    have hne01w : orVar0 w ≠ orVar1 w := by
      intro h; have hv := congrArg Fin.val h; dsimp only [orVar0, orVar1] at hv; omega
    have hnext_inv : ∀ u : Fin G.numV, u.val < i + 1 →
        assignSet (assignSet ρ (orVar0 w) false) (orVar1 w) false (orVar0 u) = some false ∧
        assignSet (assignSet ρ (orVar0 w) false) (orVar1 w) false (orVar1 u) = some false := by
      intro u hu
      by_cases huw : u = w
      · subst huw; simp [assignSet, hne01w]
      · have hlti : u.val < i := by
          have : u.val ≠ i := fun h => huw (Fin.ext h); omega
        have h00 : orVar0 u ≠ orVar0 w := fun h =>
          huw (Fin.ext (by have := congrArg Fin.val h; dsimp [orVar0] at this; omega))
        have h01 : orVar0 u ≠ orVar1 w := fun h => by
          have := congrArg Fin.val h; dsimp [orVar0, orVar1] at this; omega
        have h10 : orVar1 u ≠ orVar0 w := fun h => by
          have := congrArg Fin.val h; dsimp [orVar0, orVar1] at this; omega
        have h11 : orVar1 u ≠ orVar1 w := fun h =>
          huw (Fin.ext (by have := congrArg Fin.val h; dsimp [orVar1] at this; omega))
        simp [assignSet, h00, h01, h10, h11, hinv u hlti]
    have hnext_none : ∀ u : Fin G.numV, i + 1 ≤ u.val →
        assignSet (assignSet ρ (orVar0 w) false) (orVar1 w) false (orVar0 u) = none ∧
        assignSet (assignSet ρ (orVar0 w) false) (orVar1 w) false (orVar1 u) = none := by
      intro u hu
      have h00 : orVar0 u ≠ orVar0 w := fun h => by have := congrArg Fin.val h; dsimp [orVar0, w] at this; omega
      have h01 : orVar0 u ≠ orVar1 w := fun h => by have := congrArg Fin.val h; dsimp [orVar0, orVar1, w] at this; omega
      have h10 : orVar1 u ≠ orVar0 w := fun h => by have := congrArg Fin.val h; dsimp [orVar0, orVar1, w] at this; omega
      have h11 : orVar1 u ≠ orVar1 w := fun h => by have := congrArg Fin.val h; dsimp [orVar1, w] at this; omega
      simp [assignSet, h00, h01, h10, h11, hnone u (by omega)]
    have hih := pebFlippedOR_dpll_aux_valid G (i + 1) hlt _ hnext_inv hnext_none
    have hw_none := hnone w (Nat.le_refl i)
    dsimp only [w] at hw_none hne01w
    simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ⟨⟨?_, hih⟩, ?_, ?_⟩⟩, ?_, ?_⟩
    · simp [hw_none.1]
    · simp [assignSet, hne01w.symm, hw_none.2]
    · simpa using hmem_ax true
    · cases hpr : G.preds w with
      | none => simp [Clause.falsifiedBy, Lit.falsifiedBy, assignSet]
      | some uv =>
          rcases uv with ⟨u, v⟩
          have hac := G.acyclic w u v hpr
          have hu := hinv u (by exact hac.1)
          have hv := hinv v (by exact hac.2)
          have hne : ∀ x : Fin G.numV, x.val < i →
              orVar0 x ≠ orVar0 w ∧ orVar0 x ≠ orVar1 w ∧ orVar1 x ≠ orVar0 w ∧ orVar1 x ≠ orVar1 w := by
            intro x hx
            refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp [orVar0, orVar1, w] at this; omega)
          have hnu := hne u hac.1
          have hnv := hne v hac.2
          dsimp only [w] at hnu hnv
          simp [Clause.falsifiedBy, Lit.falsifiedBy, assignSet, hnu, hnv, hu, hv]
    · simpa using hmem_ax false
    · cases hpr : G.preds w with
      | none => simp [Clause.falsifiedBy, Lit.falsifiedBy, assignSet]
      | some uv =>
          rcases uv with ⟨u, v⟩
          have hac := G.acyclic w u v hpr
          have hu := hinv u (by exact hac.1)
          have hv := hinv v (by exact hac.2)
          have hne : ∀ x : Fin G.numV, x.val < i → orVar0 x ≠ orVar0 w ∧ orVar1 x ≠ orVar0 w := by
            intro x hx
            constructor <;> (intro h; have := congrArg Fin.val h; dsimp [orVar0, orVar1, w] at this; omega)
          have hnu := hne u hac.1
          have hnv := hne v hac.2
          dsimp only [w] at hnu hnv
          simp [Clause.falsifiedBy, Lit.falsifiedBy, assignSet, hnu, hnv, hu, hv]
  · have hi_eq : i = G.numV := by omega
    have hmem_sink : [⟨orVar0 G.sink, true⟩, ⟨orVar1 G.sink, true⟩] ∈ composeOR (pebFlippedCNF G) :=
      List.mem_flatMap.mpr ⟨[⟨G.sink, true⟩], List.mem_append_right _ (by simp), by simp [clauseComposeOR]⟩
    have hs := hinv G.sink (hi_eq ▸ G.sink.isLt)
    simp [DPLLTree.isValid, hmem_sink, Clause.falsifiedBy, Lit.falsifiedBy, hs]
  termination_by G.numV - i

private theorem treeResTree_size_le_two_mul_leaves {n : Nat} (t : TreeResTree n) :
    t.size + 1 = 2 * t.leaves := by
  induction t with
  | leaf _ => rfl
  | resolve _ _ _ _ ihL ihR => simp only [TreeResTree.size, TreeResTree.leaves]; omega

/-- **§3.1 Necessity of `DT_1` (`dt1_necessity_counterexample`):** On the polarity-flipped
pyramid `Peb'(P_h)`, standard decision-tree depth remains `≥ h`, yet `Peb'(P_h) ◦ OR` admits
both a linear `DPLLRefutation` (`2 * pyramidNumV h + 1` leaves) and a linear `TreeResProof`
(`size ≤ 4 * pyramidNumV h + 1`). -/
theorem dt1_necessity_counterexample (h : Nat) :
    (∀ T : SearchDT (pebFlippedCNF (pyramidDAG h)),
      T.Valid (emptyAssign (pyramidNumV h)) → h ≤ T.depth) ∧
    (∃ d : DPLLRefutation (composeOR (pebFlippedCNF (pyramidDAG h))),
      d.tree.leaves = 2 * pyramidNumV h + 1) ∧
    (∃ t : TreeResProof (composeOR (pebFlippedCNF (pyramidDAG h))),
      t.tree.size ≤ 4 * pyramidNumV h + 1) := by
  let d : DPLLRefutation (composeOR (pebFlippedCNF (pyramidDAG h))) :=
    ⟨pebFlippedOR_dpll_aux (pyramidDAG h) 0 (Nat.zero_le _),
     pebFlippedOR_dpll_aux_valid (pyramidDAG h) 0 (Nat.zero_le _) (emptyAssign _)
       (fun _ hlt => by omega) (fun _ _ => ⟨rfl, rfl⟩)⟩
  have hd_leaves : d.tree.leaves = 2 * pyramidNumV h + 1 := by
    simpa [d, pyramidDAG] using pebFlippedOR_dpll_aux_leaves (pyramidDAG h) 0 (Nat.zero_le _)
  let t := d.toTreeRes
  have ht_leaves : t.tree.leaves ≤ d.tree.leaves := dpllToTreeRes_leaves_le d.tree (emptyAssign _)
  have ht_sz := treeResTree_size_le_two_mul_leaves t.tree
  exact ⟨pebFlipped_dt_ge_height h, ⟨d, hd_leaves⟩, ⟨t, by omega⟩⟩

end PNP.MaxResWeakeningAndCompleteness
