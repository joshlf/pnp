/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DAGResolutionWidthSize

/-!
# MaxSAT Resolution (`MaxRes`) Core: Multiset Derivations, Exact `viol_F` Invariance, & Soundness

This module formalizes the foundational MaxSAT Resolution (`MaxRes`) proof system following
Filmus, Mahajan, Sood, and Vinyals (*SAT 2020*, LNCS 12178, pp. 295–311,
`doi:10.1007/978-3-030-51825-7_21`; *ACM Trans. Comput. Log.* **24**(1):8, 2023,
`doi:10.1145/3565363`):

1. **Multiset Violation Counter (`violClause`, `violCount`) & Non-Tautology Filtering (`dropTauts`):**
   - Models multisets of clauses directly as `CNF n = List (Clause n)` where list multiplicity
     equals multiset multiplicity, proving exact invariance of `violCount` under list permutations
     (`List.Perm`), literal deduplication (`dedupLits`), and removal of tautologous clauses
     (`dropTauts`).
2. **Disjoint Weakening Chain (`weakenChain`) & Multi-Output `MaxRes` Rule (`maxResOutputs`):**
   - Formalizes the exact multi-output `MaxRes` rule resolving `x ∨ A` and `¬x ∨ B` into the
     standard resolvent `A ∨ B` together with the disjoint weakening chains
     `x ∨ A ∨ b_1 ∨ ... ∨ b_{k-1} ∨ ¬b_k` and `¬x ∨ B ∨ a_1 ∨ ... ∨ a_{k-1} ∨ ¬a_k` (discarding
     tautologies and deduplicating literals).
   - Proves the exact telescoping identity `violCount_weakenChain_add`, exact pointwise violation
     preservation `violCount_maxResOutputs`, non-tautology preservation, and the sharp output-count
     bound `(maxResOutputs v A B).length ≤ n` for `1 ≤ n` (yielding net multiset growth `≤ n - 2`
     per step for `2 ≤ n`).
3. **Multiset `MaxRes` Derivations (`MaxResDeriv`, `MaxResRefutation`), Soundness, & Structural Laws:**
   - Proves exact `viol_F` invariance (`maxResDeriv_violCount_eq`), MaxSAT lower-bound soundness
     (`maxResDeriv_maxSAT_sound`), refutation soundness (`maxResRefutation_sound`,
     `maxResRefutation_sound_unSatWord`), derivation composition (`MaxResDeriv.append`),
     context monotonicity (`MaxResDeriv.addContext`), and clause-count growth bounds.
4. **Polynomial Simulation by General DAG Resolution (`maxResRefutation_to_dagRes`):**
   - Compiles any `s`-step `MaxResRefutation F` into a valid `DAGResProof F` of size
     `≤ F.length + max n 1 * s + 1`, establishing `MaxRes ≤_p DAGRes`.
5. **Executable Ground-Truth Witness & Residual-Drop Negative Control:**
   - Exhibits an explicit 3-step `MaxResRefutation` of an unsatisfiable 2-variable formula and
     proves that dropping residual weakening clauses breaks exact `viol_F` invariance.
6. **Variable Renaming / Permutation Transport & Linear Weakening-Free `MaxRes` Pebbling
   Refutations (`Lemma 3.2`, `pyramid_pebHintOR_maxRes_linear`):**
   - Establishes variable-renaming functoriality for `MaxResDeriv` / `MaxResRefutation` and
     constructs explicit linear-size weakening-free `MaxResRefutation`s of the `OR`-composed
     pebbling-with-hints formulas `PebHint(Π_h) ◦ OR_2` of size `≤ 8 * pyramidNumV h + 2`.

## Scope & Primary Literature

- **Primary source:** Yuval Filmus, Meena Mahajan, Gaurav Sood, and Marc Vinyals,
  *"MaxSAT Resolution and Subcube Sums"*, *SAT 2020* (LNCS 12178, pp. 295–311),
  `doi:10.1007/978-3-030-51825-7_21`; journal version *ACM Trans. Comput. Log.* **24**(1):8 (2023),
  `doi:10.1145/3565363` (self-contained open-access preprint `arXiv:2005.11589v3`).
- **Scope note:** All results in this module concern finite propositional CNF formulas and
  multiset resolution derivations; they do not claim any unrelativized complexity-class separation.
-/

set_option autoImplicit false

namespace PNP.MaxSATResolutionCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize

/-! ## Section 1: Clause Violation Counting, Non-Tautology, & Multiset Invariance -/

/-- Violation indicator of a single clause `c` under assignment `a`: `1` if `c` is falsified,
`0` if `c` is satisfied. -/
def violClause {n : Nat} (c : Clause n) (a : Assignment n) : Nat :=
  if c.eval a then 0 else 1

/-- Multiset violation count `viol_F(a)`: total number of clauses in `F` (counted with
multiplicity) falsified by assignment `a`. -/
def violCount {n : Nat} : CNF n → Assignment n → Nat
  | [], _ => 0
  | c :: cs, a => violClause c a + violCount cs a

/-- Violation indicator of the empty clause is identically `1`. -/
@[simp] theorem violClause_nil {n : Nat} (a : Assignment n) :
    violClause ([] : Clause n) a = 1 := rfl

/-- `violClause c a = 0` iff `c.eval a = true`. -/
theorem violClause_eq_zero_iff {n : Nat} (c : Clause n) (a : Assignment n) :
    violClause c a = 0 ↔ c.eval a = true := by
  dsimp only [violClause]
  cases c.eval a <;> simp

/-- `violClause c a = 1` iff `c.eval a = false`. -/
theorem violClause_eq_one_iff {n : Nat} (c : Clause n) (a : Assignment n) :
    violClause c a = 1 ↔ c.eval a = false := by
  dsimp only [violClause]
  cases c.eval a <;> simp

/-- `violClause c a` is always at most `1`. -/
theorem violClause_le_one {n : Nat} (c : Clause n) (a : Assignment n) :
    violClause c a ≤ 1 := by
  dsimp only [violClause]
  cases c.eval a <;> decide

/-- `violClause` depends only on literal membership equivalence. -/
theorem violClause_congr_mem {n : Nat} {c₁ c₂ : Clause n}
    (h : ∀ l : Lit n, l ∈ c₁ ↔ l ∈ c₂) (a : Assignment n) :
    violClause c₁ a = violClause c₂ a := by
  have hev : c₁.eval a = c₂.eval a := by
    cases h1 : c₁.eval a <;> cases h2 : c₂.eval a
    · rfl
    · exfalso
      obtain ⟨l, hl, he⟩ := (Clause.eval_eq_true_iff c₂ a).mp h2
      have h1t : c₁.eval a = true := (Clause.eval_eq_true_iff c₁ a).mpr ⟨l, (h l).mpr hl, he⟩
      rw [h1] at h1t; cases h1t
    · exfalso
      obtain ⟨l, hl, he⟩ := (Clause.eval_eq_true_iff c₁ a).mp h1
      have h2t : c₂.eval a = true := (Clause.eval_eq_true_iff c₂ a).mpr ⟨l, (h l).mp hl, he⟩
      rw [h2] at h2t; cases h2t
    · rfl
  simp only [violClause, hev]

/-- Evaluating a concatenated clause `c₁ ++ c₂` is the Boolean OR of the evaluations. -/
@[simp] theorem clause_eval_append {n : Nat} (c₁ c₂ : Clause n) (a : Assignment n) :
    (c₁ ++ c₂).eval a = (c₁.eval a || c₂.eval a) := by
  simp only [Clause.eval, List.any_append]

/-- Literal deduplication preserves `violClause`. -/
@[simp] theorem violClause_dedupLits {n : Nat} (c : Clause n) (a : Assignment n) :
    violClause (dedupLits c) a = violClause c a :=
  violClause_congr_mem (fun _ => mem_dedupLits) a

/-- Violation count of the empty CNF is `0`. -/
@[simp] theorem violCount_nil {n : Nat} (a : Assignment n) :
    violCount ([] : CNF n) a = 0 := rfl

/-- Violation count of a cons CNF `c :: cs`. -/
@[simp] theorem violCount_cons {n : Nat} (c : Clause n) (cs : CNF n) (a : Assignment n) :
    violCount (c :: cs) a = violClause c a + violCount cs a := rfl

/-- Violation count is additive across list concatenation. -/
theorem violCount_append {n : Nat} (F₁ F₂ : CNF n) (a : Assignment n) :
    violCount (F₁ ++ F₂) a = violCount F₁ a + violCount F₂ a := by
  induction F₁ with
  | nil => simp
  | cons c cs ih => simp only [List.cons_append, violCount_cons, ih]; omega

/-- Violation count is invariant under multiset permutation (`List.Perm`). -/
theorem violCount_perm {n : Nat} {F₁ F₂ : CNF n} (hp : F₁.Perm F₂) (a : Assignment n) :
    violCount F₁ a = violCount F₂ a := by
  induction hp with
  | nil => rfl
  | cons c _ ih => simp only [violCount_cons, ih]
  | swap c₁ c₂ cs => simp only [violCount_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Violation count is always bounded above by the number of clauses in `F`. -/
theorem violCount_le_length {n : Nat} (F : CNF n) (a : Assignment n) :
    violCount F a ≤ F.length := by
  induction F with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
      simp only [violCount_cons, List.length_cons]
      have hc := violClause_le_one c a
      omega

/-- `violCount F a = 0` iff `F.eval a = true`. -/
theorem violCount_eq_zero_iff {n : Nat} (F : CNF n) (a : Assignment n) :
    violCount F a = 0 ↔ F.eval a = true := by
  induction F with
  | nil => simp [CNF.eval]
  | cons c cs ih =>
      simp only [violCount_cons, CNF.eval, List.all_cons, Bool.and_eq_true]
      constructor
      · intro h
        have h1 : violClause c a = 0 := by omega
        have h2 : violCount cs a = 0 := by omega
        exact ⟨(violClause_eq_zero_iff c a).mp h1, ih.mp h2⟩
      · intro ⟨h1, h2⟩
        rw [(violClause_eq_zero_iff c a).mpr h1, ih.mpr h2]

/-- A CNF formula is unsatisfiable iff every assignment falsifies at least one clause. -/
theorem unsat_iff_one_le_violCount {n : Nat} (F : CNF n) :
    F.Unsatisfiable ↔ ∀ a : Assignment n, 1 ≤ violCount F a := by
  constructor
  · intro huns a
    by_contra hlt
    have h0 : violCount F a = 0 := by omega
    have ht := (violCount_eq_zero_iff F a).mp h0
    have hf := huns a
    rw [hf] at ht; cases ht
  · intro hge a
    cases he : F.eval a with
    | false => rfl
    | true =>
        have h0 := (violCount_eq_zero_iff F a).mpr he
        have h1 := hge a
        omega

/-- Every occurrence of the empty clause `[]` in `F` contributes `1` to `violCount F a`. -/
theorem countEq_nil_le_violCount {n : Nat} (F : CNF n) (a : Assignment n) :
    countEq F ([] : Clause n) ≤ violCount F a := by
  induction F with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
      simp only [countEq, violCount_cons]
      by_cases h : c = []
      · subst h
        simp only [↓reduceIte, violClause_nil]
        omega
      · simp only [h, ↓reduceIte]
        omega

/-- Removing the first occurrence of `c ∈ F` yields a permutation of `F`. -/
theorem perm_cons_removeFirst {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (hx : x ∈ xs) : xs.Perm (x :: removeFirst x xs) := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      dsimp only [removeFirst]
      by_cases hxy : y = x
      · subst hxy
        simp only [↓reduceIte]
        exact List.Perm.refl _
      · have hmem : x ∈ ys := by
          rcases List.mem_cons.mp hx with rfl | hys
          · exact False.elim (hxy rfl)
          · exact hys
        simp only [hxy, ↓reduceIte]
        exact (List.Perm.cons y (ih hmem)).trans (List.Perm.swap x y (removeFirst x ys))

/-- Removing the first occurrence of `c ∈ F` subtracts `violClause c a` from `violCount F a`. -/
theorem violCount_eq_add_removeFirst {n : Nat} {c : Clause n} {F : CNF n}
    (hc : c ∈ F) (a : Assignment n) :
    violCount F a = violClause c a + violCount (removeFirst c F) a :=
  violCount_perm (perm_cons_removeFirst hc) a

/-- Removing the first occurrence of `c ∈ F` decreases length by `1`. -/
theorem length_removeFirst_of_mem {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (hx : x ∈ xs) : (removeFirst x xs).length + 1 = xs.length := by
  have hp := perm_cons_removeFirst hx
  have hlen := hp.length_eq
  simp only [List.length_cons] at hlen
  omega

/-- Decidable test checking whether clause `c` is tautologous (contains complementary literals). -/
def IsTautClause {n : Nat} (c : Clause n) : Bool :=
  c.any (fun l => decide (negLit l ∈ c))

/-- `IsTautClause c = true` iff `c` contains a complementary pair `l` and `negLit l`. -/
theorem isTautClause_eq_true_iff {n : Nat} (c : Clause n) :
    IsTautClause c = true ↔ ∃ l ∈ c, negLit l ∈ c := by
  simp only [IsTautClause, List.any_eq_true, decide_eq_true_eq]

/-- Negating a literal twice is the identity. -/
@[simp] theorem negLit_negLit {n : Nat} (l : Lit n) : negLit (negLit l) = l := by
  rcases l with ⟨v, (_ | _)⟩ <;> rfl

/-- Negating a literal complements its evaluation under every assignment. -/
@[simp] theorem lit_eval_negLit {n : Nat} (l : Lit n) (a : Assignment n) :
    (negLit l).eval a = !l.eval a := by
  rcases l with ⟨v, (_ | _)⟩ <;> cases h : a v <;> simp [negLit, Lit.eval, h]

/-- Every tautologous clause evaluates to `true` under every assignment. -/
theorem clause_eval_of_isTaut {n : Nat} {c : Clause n}
    (ht : IsTautClause c = true) (a : Assignment n) : c.eval a = true := by
  obtain ⟨l, hl, hnl⟩ := (isTautClause_eq_true_iff c).mp ht
  cases h : l.eval a with
  | true => exact (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, h⟩
  | false =>
      have hn : (negLit l).eval a = true := by rw [lit_eval_negLit, h]; rfl
      exact (Clause.eval_eq_true_iff c a).mpr ⟨negLit l, hnl, hn⟩

/-- Every tautologous clause has `violClause = 0`. -/
theorem violClause_of_isTaut {n : Nat} {c : Clause n}
    (ht : IsTautClause c = true) (a : Assignment n) : violClause c a = 0 :=
  (violClause_eq_zero_iff c a).mpr (clause_eval_of_isTaut ht a)

/-- Non-tautology is invariant under literal deduplication. -/
@[simp] theorem isTautClause_dedupLits {n : Nat} (c : Clause n) :
    IsTautClause (dedupLits c) = IsTautClause c := by
  cases h1 : IsTautClause (dedupLits c) <;> cases h2 : IsTautClause c
  · rfl
  · exfalso
    obtain ⟨l, hl, hnl⟩ := (isTautClause_eq_true_iff c).mp h2
    have ht : IsTautClause (dedupLits c) = true :=
      (isTautClause_eq_true_iff _).mpr ⟨l, mem_dedupLits.mpr hl, mem_dedupLits.mpr hnl⟩
    rw [h1] at ht; cases ht
  · exfalso
    obtain ⟨l, hl, hnl⟩ := (isTautClause_eq_true_iff (dedupLits c)).mp h1
    have ht : IsTautClause c = true :=
      (isTautClause_eq_true_iff _).mpr ⟨l, mem_dedupLits.mp hl, mem_dedupLits.mp hnl⟩
    rw [h2] at ht; cases ht
  · rfl

/-- Filter out all tautologous clauses from a clause multiset. -/
def dropTauts {n : Nat} (F : CNF n) : CNF n :=
  F.filter (fun c => !IsTautClause c)

/-- Every clause surviving `dropTauts F` is non-tautologous. -/
theorem isTautClause_of_mem_dropTauts {n : Nat} {F : CNF n} {c : Clause n}
    (hc : c ∈ dropTauts F) : IsTautClause c = false := by
  simp only [dropTauts, List.mem_filter, Bool.not_eq_true'] at hc
  exact hc.2

/-- Filtering tautologies preserves `violCount` identically on every assignment. -/
@[simp] theorem violCount_dropTauts {n : Nat} (F : CNF n) (a : Assignment n) :
    violCount (dropTauts F) a = violCount F a := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      simp only [dropTauts, List.filter_cons, violCount_cons]
      cases ht : IsTautClause c with
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [violClause_of_isTaut ht, Nat.zero_add]
          exact ih
      | false =>
          simp only [Bool.not_false, ↓reduceIte, violCount_cons]
          exact congrArg (violClause c a + ·) ih

/-- Deduplicating literals inside every clause preserves `violCount`. -/
@[simp] theorem violCount_map_dedupLits {n : Nat} (F : CNF n) (a : Assignment n) :
    violCount (F.map dedupLits) a = violCount F a := by
  induction F with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, violCount_cons, violClause_dedupLits, ih]

/-- `dropTauts` commutes with list append. -/
theorem dropTauts_append {n : Nat} (F₁ F₂ : CNF n) :
    dropTauts (F₁ ++ F₂) = dropTauts F₁ ++ dropTauts F₂ :=
  List.filter_append F₁ F₂

/-! ## Section 2: Disjoint Weakening Chain & Multi-Output `MaxRes` Rule -/

/-- Exact disjoint weakening chain `base ∨ ¬l_1, base ∨ l_1 ∨ ¬l_2, ..., base ∨ l_1 ∨ ... ∨ ¬l_t`. -/
def weakenChain {n : Nat} (base : Clause n) : List (Lit n) → CNF n
  | [] => []
  | l :: ls => (base ++ [negLit l]) :: weakenChain (base ++ [l]) ls

/-- Length of `weakenChain base ls` equals `ls.length`. -/
@[simp] theorem weakenChain_length {n : Nat} (base : Clause n) (ls : List (Lit n)) :
    (weakenChain base ls).length = ls.length := by
  induction ls generalizing base with
  | nil => rfl
  | cons l rest ih => simp only [weakenChain, List.length_cons, ih]

/-- Every clause produced by `weakenChain base ls` is a superset (weakening) of `base`. -/
theorem subset_of_mem_weakenChain {n : Nat} (base : Clause n) (ls : List (Lit n))
    {c : Clause n} (hc : c ∈ weakenChain base ls) : ∀ lt ∈ base, lt ∈ c := by
  induction ls generalizing base with
  | nil => cases hc
  | cons l rest ih =>
      simp only [weakenChain, List.mem_cons] at hc
      rcases hc with rfl | hrest
      · intro lt hlt; exact List.mem_append_left _ hlt
      · intro lt hlt
        exact ih (base ++ [l]) hrest lt (List.mem_append_left _ hlt)

/-- **Exact Single-Literal Splitting Identity:**
`viol(base ∨ ¬l) + viol(base ∨ l) = viol(base)` on every assignment `a`. -/
theorem violClause_split_lit {n : Nat} (base : Clause n) (l : Lit n) (a : Assignment n) :
    violClause (base ++ [negLit l]) a + violClause (base ++ [l]) a = violClause base a := by
  simp only [violClause, clause_eval_append, Clause.eval_cons, Clause.eval_nil,
    Bool.or_false, lit_eval_negLit]
  cases base.eval a <;> cases l.eval a <;> rfl

/-- **Exact Telescoping Identity for `weakenChain`:**
For any clause `base`, literal list `ls`, and assignment `a`,
`violCount (weakenChain base ls) a + violClause (base ++ ls) a = violClause base a`. -/
theorem violCount_weakenChain_add {n : Nat} (base : Clause n) (ls : List (Lit n))
    (a : Assignment n) :
    violCount (weakenChain base ls) a + violClause (base ++ ls) a = violClause base a := by
  induction ls generalizing base with
  | nil => simp [weakenChain]
  | cons l rest ih =>
      simp only [weakenChain, violCount_cons]
      have hassoc : violClause (base ++ l :: rest) a = violClause ((base ++ [l]) ++ rest) a := by
        simp [List.append_assoc]
      rw [hassoc, Nat.add_assoc, ih (base ++ [l]), violClause_split_lit]

/-- Extract the residual literals of a clause after deleting pivot variable `v` and deduplicating. -/
def clauseWithoutVar {n : Nat} (v : Fin n) (c : Clause n) : Clause n :=
  (dedupLits c).filter (fun l => decide (l.var ≠ v))

/-- Every literal in `clauseWithoutVar v c` belongs to `c` and has variable `≠ v`. -/
theorem mem_clauseWithoutVar_iff {n : Nat} (v : Fin n) (c : Clause n) (l : Lit n) :
    l ∈ clauseWithoutVar v c ↔ l ∈ c ∧ l.var ≠ v := by
  simp only [clauseWithoutVar, List.mem_filter, mem_dedupLits, decide_eq_true_eq]

/-- `clauseWithoutVar v c` is duplicate-free. -/
theorem nodup_clauseWithoutVar {n : Nat} (v : Fin n) (c : Clause n) :
    (clauseWithoutVar v c).Nodup :=
  (nodup_dedupLits c).filter _

/-- For a non-tautologous clause `c` containing `⟨v, s⟩`, `c` is equivalent to `⟨v, s⟩ :: clauseWithoutVar v c`. -/
theorem violClause_eq_pivot_cons {n : Nat} {v : Fin n} {s : Bool} {c : Clause n}
    (hnt : IsTautClause c = false) (hmem : ⟨v, s⟩ ∈ c) (a : Assignment n) :
    violClause c a = violClause (⟨v, s⟩ :: clauseWithoutVar v c) a := by
  apply violClause_congr_mem
  intro l
  rw [List.mem_cons, mem_clauseWithoutVar_iff]
  constructor
  · intro hl
    by_cases hv : l.var = v
    · left
      rcases l with ⟨lv, ls⟩
      dsimp only at hv
      subst hv
      cases hs : s <;> cases hls : ls
      · rfl
      · exfalso
        have ht : IsTautClause c = true := by
          rw [isTautClause_eq_true_iff]
          refine ⟨⟨lv, false⟩, hs ▸ hmem, ?_⟩
          simpa [negLit] using hls ▸ hl
        rw [hnt] at ht; cases ht
      · exfalso
        have ht : IsTautClause c = true := by
          rw [isTautClause_eq_true_iff]
          refine ⟨⟨lv, true⟩, hs ▸ hmem, ?_⟩
          simpa [negLit] using hls ▸ hl
        rw [hnt] at ht; cases ht
      · rfl
    · right; exact ⟨hl, hv⟩
  · intro h
    rcases h with rfl | ⟨hl, _⟩
    · exact hmem
    · exact hl

/-- Exact multi-output `MaxRes` consequents for resolving `⟨v, true⟩ ∨ A` and `⟨v, false⟩ ∨ B`,
deduplicated and with all tautologies removed. -/
def maxResOutputs {n : Nat} (v : Fin n) (A B : Clause n) : CNF n :=
  dropTauts
    (((A ++ B) :: weakenChain (⟨v, true⟩ :: A) B ++ weakenChain (⟨v, false⟩ :: B) A).map dedupLits)

/-- **Exact `viol` Preservation of a Single `MaxRes` Rule Application (`violCount_maxResOutputs`):**
For any pivot `v` and residual clauses `A, B`, the multiset of non-tautologous `MaxRes` outputs has
the exact same violation count as `[⟨v, true⟩ :: A, ⟨v, false⟩ :: B]` on every assignment `a`. -/
theorem violCount_maxResOutputs {n : Nat} (v : Fin n) (A B : Clause n) (a : Assignment n) :
    violCount (maxResOutputs v A B) a =
      violClause (⟨v, true⟩ :: A) a + violClause (⟨v, false⟩ :: B) a := by
  dsimp only [maxResOutputs]
  rw [violCount_dropTauts, violCount_map_dedupLits]
  have hsplit :
      violCount ((A ++ B) :: weakenChain (⟨v, true⟩ :: A) B ++ weakenChain (⟨v, false⟩ :: B) A) a =
      violClause (A ++ B) a + violCount (weakenChain (⟨v, true⟩ :: A) B) a +
        violCount (weakenChain (⟨v, false⟩ :: B) A) a := by
    rw [List.cons_append, violCount_cons, violCount_append]
    omega
  rw [hsplit]
  have hw1 := violCount_weakenChain_add (⟨v, true⟩ :: A) B a
  have hw2 := violCount_weakenChain_add (⟨v, false⟩ :: B) A a
  have hres :
      violClause ((⟨v, true⟩ :: A) ++ B) a + violClause ((⟨v, false⟩ :: B) ++ A) a =
      violClause (A ++ B) a := by
    have hAB : violClause ((⟨v, false⟩ :: B) ++ A) a = violClause (⟨v, false⟩ :: (A ++ B)) a := by
      apply violClause_congr_mem
      intro l
      simp only [List.cons_append, List.mem_cons, List.mem_append]
      tauto
    rw [hAB]
    simp only [violClause, List.cons_append, Clause.eval_cons, clause_eval_append, Lit.eval]
    cases a v <;> cases A.eval a <;> cases B.eval a <;> rfl
  omega

/-- Every clause emitted by `maxResOutputs` is non-tautologous. -/
theorem isTautClause_of_mem_maxResOutputs {n : Nat} {v : Fin n} {A B c : Clause n}
    (hc : c ∈ maxResOutputs v A B) : IsTautClause c = false :=
  isTautClause_of_mem_dropTauts hc

/-! ## Section 3: Sharp Output-Count Bound (`≤ n` Outputs, Net Growth `≤ n - 2`) -/

/-- Count literals in `ls` whose negation already appears in `base`. -/
def oppCount {n : Nat} (base : Clause n) (ls : List (Lit n)) : Nat :=
  (ls.filter (fun l => decide (negLit l ∈ base))).length

/-- Count literals in `ls` whose variable is genuinely fresh relative to `base`
(neither `l` nor `negLit l` belongs to `base`). -/
def freshLitCount {n : Nat} (base : Clause n) (ls : List (Lit n)) : Nat :=
  (ls.filter (fun l => decide (l ∉ base ∧ negLit l ∉ base))).length

private theorem filter_length_le_of_imp_local {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
      simp only [List.filter_cons]
      have hx := h x List.mem_cons_self
      have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      cases hpx : p x <;> cases hqx : q x
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih'
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · rw [hpx, hqx] at hx; exact False.elim (Bool.false_ne_true (hx rfl))
      · simp only [↓reduceIte, List.length_cons]; omega

private theorem dropTauts_weakenChain_nil_of_taut {n : Nat} {base : Clause n}
    (ht : IsTautClause base = true) (ls : List (Lit n)) :
    dropTauts ((weakenChain base ls).map dedupLits) = [] := by
  induction ls generalizing base with
  | nil => rfl
  | cons l rest ih =>
      simp only [weakenChain, List.map_cons, dropTauts, List.filter_cons, isTautClause_dedupLits]
      obtain ⟨u, hu, hnu⟩ := (isTautClause_eq_true_iff base).mp ht
      have ht1 : IsTautClause (base ++ [negLit l]) = true :=
        (isTautClause_eq_true_iff _).mpr ⟨u, List.mem_append_left _ hu, List.mem_append_left _ hnu⟩
      have ht2 : IsTautClause (base ++ [l]) = true :=
        (isTautClause_eq_true_iff _).mpr ⟨u, List.mem_append_left _ hu, List.mem_append_left _ hnu⟩
      simp only [ht1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih ht2

/-- Sharp count bound on non-tautologous weakenings in `weakenChain base ls`:
at most `freshLitCount base ls` when `oppCount base ls = 0`, and at most
`freshLitCount base ls + 1` in general (stopping at the first complementary literal). -/
theorem dropTauts_weakenChain_length_le {n : Nat} (base : Clause n) (ls : List (Lit n)) :
    (dropTauts ((weakenChain base ls).map dedupLits)).length ≤
      freshLitCount base ls + if oppCount base ls = 0 then 0 else 1 := by
  induction ls generalizing base with
  | nil => simp [weakenChain, dropTauts, freshLitCount, oppCount]
  | cons l rest ih =>
      simp only [weakenChain, List.map_cons, dropTauts, List.filter_cons, isTautClause_dedupLits]
      have hfresh_mono : freshLitCount (base ++ [l]) rest ≤ freshLitCount base rest := by
        apply filter_length_le_of_imp_local
        intro x _ hx
        simp only [decide_eq_true_eq] at hx ⊢
        exact ⟨fun hm => hx.1 (List.mem_append_left _ hm),
          fun hm => hx.2 (List.mem_append_left _ hm)⟩
      by_cases hneg : negLit l ∈ base
      · have ht2 : IsTautClause (base ++ [l]) = true :=
          (isTautClause_eq_true_iff _).mpr ⟨l, List.mem_append_right _ List.mem_cons_self,
            List.mem_append_left _ hneg⟩
        have htail : dropTauts ((weakenChain (base ++ [l]) rest).map dedupLits) = [] :=
          dropTauts_weakenChain_nil_of_taut ht2 rest
        have hopp : oppCount base (l :: rest) ≠ 0 := by
          simp only [oppCount, List.filter_cons, decide_eq_true hneg, ↓reduceIte, List.length_cons]
          omega
        simp only [dropTauts] at htail
        rw [htail]
        simp only [hopp, ↓reduceIte]
        cases IsTautClause (base ++ [negLit l]) <;> simp
      · by_cases hpos : l ∈ base
        · have ht1 : IsTautClause (base ++ [negLit l]) = true :=
            (isTautClause_eq_true_iff _).mpr ⟨l, List.mem_append_left _ hpos,
              List.mem_append_right _ List.mem_cons_self⟩
          simp only [ht1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hsub_opp : oppCount (base ++ [l]) rest = oppCount base (l :: rest) := by
            simp only [oppCount, List.filter_cons, decide_eq_false hneg, Bool.false_eq_true,
              ↓reduceIte]
            congr 1
            apply List.filter_congr
            intro x _
            simp only [List.mem_append, List.mem_singleton]
            by_cases hxb : negLit x ∈ base
            · simp [hxb]
            · have hne : negLit x ≠ l := fun heq => hxb (heq ▸ hpos)
              simp [hxb, hne]
          have hih := ih (base ++ [l])
          simp only [dropTauts] at hih
          rw [hsub_opp] at hih
          have hfresh_cons : freshLitCount base (l :: rest) = freshLitCount base rest := by
            simp only [freshLitCount, List.filter_cons]
            have hf : ¬ (l ∉ base ∧ negLit l ∉ base) := fun h => h.1 hpos
            simp [hf]
          rw [hfresh_cons]
          omega
        · have hfresh_cons : freshLitCount base (l :: rest) = freshLitCount base rest + 1 := by
            simp only [freshLitCount, List.filter_cons, decide_eq_true (And.intro hpos hneg),
              ↓reduceIte, List.length_cons]
          have hih := ih (base ++ [l])
          simp only [dropTauts] at hih
          by_cases hopp0 : oppCount base (l :: rest) = 0
          · have hopp_rest : oppCount base rest = 0 := by
              simp only [oppCount, List.filter_cons, decide_eq_false hneg, Bool.false_eq_true,
                ↓reduceIte] at hopp0
              exact hopp0
            by_cases hrest_nl : negLit l ∈ rest
            · have hfresh_drop : freshLitCount (base ++ [l]) rest + 1 ≤ freshLitCount base rest := by
                have hmem_f : negLit l ∈ rest.filter (fun x => decide (x ∉ base ∧ negLit x ∉ base)) := by
                  rw [List.mem_filter, decide_eq_true_eq]
                  refine ⟨hrest_nl, hneg, ?_⟩
                  have hnn : negLit (negLit l) = l := by
                    rcases l with ⟨v, (_ | _)⟩ <;> rfl
                  rw [hnn]; exact hpos
                have hnot_f : negLit l ∉ rest.filter
                    (fun x => decide (x ∉ base ++ [l] ∧ negLit x ∉ base ++ [l])) := by
                  rw [List.mem_filter, decide_eq_true_eq]
                  intro h
                  have hnn : negLit (negLit l) = l := by
                    rcases l with ⟨v, (_ | _)⟩ <;> rfl
                  rw [hnn] at h
                  exact h.2.2 (List.mem_append_right _ List.mem_cons_self)
                have hle : ∀ (ys : List (Lit n)), negLit l ∈ ys →
                    (ys.filter (fun x => decide (x ∉ base ++ [l] ∧ negLit x ∉ base ++ [l]))).length + 1 ≤
                    (ys.filter (fun x => decide (x ∉ base ∧ negLit x ∉ base))).length := by
                  intro ys hmy
                  induction ys with
                  | nil => cases hmy
                  | cons y yrs ihy =>
                      simp only [List.filter_cons]
                      rcases List.mem_cons.mp hmy with rfl | hmyr
                      · have ht : decide (negLit l ∉ base ∧ negLit (negLit l) ∉ base) = true :=
                          decide_eq_true ⟨hneg, by simpa using hpos⟩
                        have hf : decide (negLit l ∉ base ++ [l] ∧
                            negLit (negLit l) ∉ base ++ [l]) = false :=
                          decide_eq_false (fun h => h.2 (by simp))
                        rw [ht, hf]
                        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                        have hm := filter_length_le_of_imp_local yrs
                          (fun x => decide (x ∉ base ++ [l] ∧ negLit x ∉ base ++ [l]))
                          (fun x => decide (x ∉ base ∧ negLit x ∉ base))
                          (fun z _ hz => by
                            simp only [decide_eq_true_eq] at hz ⊢
                            exact ⟨fun hm => hz.1 (List.mem_append_left _ hm),
                              fun hm => hz.2 (List.mem_append_left _ hm)⟩)
                        omega
                      · have ih' := ihy hmyr
                        have himp : decide (y ∉ base ++ [l] ∧ negLit y ∉ base ++ [l]) = true →
                            decide (y ∉ base ∧ negLit y ∉ base) = true := by
                          simp only [decide_eq_true_eq]
                          intro hz
                          exact ⟨fun hm => hz.1 (List.mem_append_left _ hm),
                            fun hm => hz.2 (List.mem_append_left _ hm)⟩
                        cases h1 : decide (y ∉ base ++ [l] ∧ negLit y ∉ base ++ [l]) <;>
                        cases h2 : decide (y ∉ base ∧ negLit y ∉ base)
                        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih'
                        · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
                        · rw [h1, h2] at himp; exact False.elim (Bool.false_ne_true (himp rfl))
                        · simp only [↓reduceIte, List.length_cons]; omega
                exact hle rest hrest_nl
              rw [hfresh_cons]
              simp only [hopp0, ↓reduceIte]
              cases IsTautClause (base ++ [negLit l]) <;>
                simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                  List.length_cons] <;>
                split_ifs at hih <;> omega
            · have hopp2 : oppCount (base ++ [l]) rest = 0 := by
                have hall : ∀ x ∈ rest, negLit x ∉ base := by
                  intro x hx hxb
                  have hne0 : 0 < oppCount base rest := by
                    dsimp only [oppCount]
                    have hm : x ∈ rest.filter (fun z => decide (negLit z ∈ base)) :=
                      List.mem_filter.mpr ⟨hx, decide_eq_true hxb⟩
                    exact List.length_pos_of_mem hm
                  omega
                dsimp only [oppCount]
                have hnil : rest.filter (fun x => decide (negLit x ∈ base ++ [l])) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro x hx
                  simp only [decide_eq_true_eq, List.mem_append, List.mem_singleton]
                  intro hmem
                  rcases hmem with h1 | h2
                  · exact hall x hx h1
                  · have hx_eq : x = negLit l := by
                      have := congrArg negLit h2
                      simpa using this
                    exact hrest_nl (hx_eq ▸ hx)
                rw [hnil]; rfl
              rw [hfresh_cons]
              simp only [hopp0, ↓reduceIte]
              simp only [hopp2, ↓reduceIte] at hih
              cases IsTautClause (base ++ [negLit l]) <;>
                simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                  List.length_cons] <;> omega
          · rw [hfresh_cons]
            simp only [hopp0, ↓reduceIte]
            cases IsTautClause (base ++ [negLit l]) <;>
              simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                List.length_cons] <;>
              split_ifs at hih <;> omega

private theorem nodup_map_var_of_nontaut {n : Nat} {c : Clause n}
    (hnd : c.Nodup) (hnt : IsTautClause c = false) : (c.map Lit.var).Nodup := by
  induction c with
  | nil => exact List.nodup_nil
  | cons l ls ih =>
      obtain ⟨hln, hls⟩ := List.nodup_cons.mp hnd
      have hnt_ls : IsTautClause ls = false := by
        cases h : IsTautClause ls with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨u, hu, hnu⟩ := (isTautClause_eq_true_iff ls).mp h
            have ht : IsTautClause (l :: ls) = true :=
              (isTautClause_eq_true_iff _).mpr ⟨u, List.mem_cons_of_mem _ hu,
                List.mem_cons_of_mem _ hnu⟩
            rw [hnt] at ht; cases ht
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hls hnt_ls⟩
      intro hmem
      obtain ⟨u, hu, huv⟩ := List.mem_map.mp hmem
      rcases l with ⟨lv, lsgn⟩
      rcases u with ⟨uv, usgn⟩
      dsimp only at huv
      subst huv
      cases lsgn <;> cases usgn
      · exact hln hu
      · have ht : IsTautClause (⟨uv, false⟩ :: ls) = true :=
          (isTautClause_eq_true_iff _).mpr ⟨⟨uv, false⟩, List.mem_cons_self,
            List.mem_cons_of_mem _ (by simpa [negLit] using hu)⟩
        rw [hnt] at ht; cases ht
      · have ht : IsTautClause (⟨uv, true⟩ :: ls) = true :=
          (isTautClause_eq_true_iff _).mpr ⟨⟨uv, true⟩, List.mem_cons_self,
            List.mem_cons_of_mem _ (by simpa [negLit] using hu)⟩
        rw [hnt] at ht; cases ht
      · exact hln hu

/-- **Sharp `MaxRes` Output-Count Bound (`maxResOutputs_length_le`):**
For any two non-tautologous clauses `c₁` (containing `⟨v, true⟩`) and `c₂` (containing `⟨v, false⟩`)
over `n` variables, `maxResOutputs v (clauseWithoutVar v c₁) (clauseWithoutVar v c₂)` contains at
most `n` clauses. -/
theorem maxResOutputs_length_le {n : Nat} (v : Fin n) {c₁ c₂ : Clause n}
    (hnt₁ : IsTautClause c₁ = false) (hnt₂ : IsTautClause c₂ = false) :
    (maxResOutputs v (clauseWithoutVar v c₁) (clauseWithoutVar v c₂)).length ≤ n := by
  let A := clauseWithoutVar v c₁
  let B := clauseWithoutVar v c₂
  have hA_nt : IsTautClause A = false := by
    cases h : IsTautClause A with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨u, hu, hnu⟩ := (isTautClause_eq_true_iff A).mp h
        have hu1 := ((mem_clauseWithoutVar_iff v c₁ u).mp hu).1
        have hnu1 := ((mem_clauseWithoutVar_iff v c₁ (negLit u)).mp hnu).1
        have ht : IsTautClause c₁ = true := (isTautClause_eq_true_iff c₁).mpr ⟨u, hu1, hnu1⟩
        rw [hnt₁] at ht; cases ht
  have hB_nt : IsTautClause B = false := by
    cases h : IsTautClause B with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨u, hu, hnu⟩ := (isTautClause_eq_true_iff B).mp h
        have hu2 := ((mem_clauseWithoutVar_iff v c₂ u).mp hu).1
        have hnu2 := ((mem_clauseWithoutVar_iff v c₂ (negLit u)).mp hnu).1
        have ht : IsTautClause c₂ = true := (isTautClause_eq_true_iff c₂).mpr ⟨u, hu2, hnu2⟩
        rw [hnt₂] at ht; cases ht
  have hA_var_nd : (A.map Lit.var).Nodup :=
    nodup_map_var_of_nontaut (nodup_clauseWithoutVar v c₁) hA_nt
  have hB_var_nd : (B.map Lit.var).Nodup :=
    nodup_map_var_of_nontaut (nodup_clauseWithoutVar v c₂) hB_nt
  have hvA : ∀ l ∈ A, l.var ≠ v := fun l hl => ((mem_clauseWithoutVar_iff v c₁ l).mp hl).2
  have hvB : ∀ l ∈ B, l.var ≠ v := fun l hl => ((mem_clauseWithoutVar_iff v c₂ l).mp hl).2
  have hfreshB_eq : freshLitCount (⟨v, true⟩ :: A) B = freshLitCount A B := by
    dsimp only [freshLitCount]
    congr 1
    apply List.filter_congr
    intro l hl
    have hne := hvB l hl
    have h1 : l ≠ ⟨v, true⟩ := fun heq => hne (by rw [heq])
    have h2 : negLit l ≠ ⟨v, true⟩ := fun heq => hne (by
      have := congrArg Lit.var heq
      rcases l with ⟨lv, (_ | _)⟩ <;> exact this)
    simp [List.mem_cons, h1, h2]
  have hfreshA_eq : freshLitCount (⟨v, false⟩ :: B) A = freshLitCount B A := by
    dsimp only [freshLitCount]
    congr 1
    apply List.filter_congr
    intro l hl
    have hne := hvA l hl
    have h1 : l ≠ ⟨v, false⟩ := fun heq => hne (by rw [heq])
    have h2 : negLit l ≠ ⟨v, false⟩ := fun heq => hne (by
      have := congrArg Lit.var heq
      rcases l with ⟨lv, (_ | _)⟩ <;> exact this)
    simp [List.mem_cons, h1, h2]
  have hoppB_eq : oppCount (⟨v, true⟩ :: A) B = oppCount A B := by
    dsimp only [oppCount]
    congr 1
    apply List.filter_congr
    intro l hl
    have hne := hvB l hl
    have h2 : negLit l ≠ ⟨v, true⟩ := fun heq => hne (by
      have := congrArg Lit.var heq
      rcases l with ⟨lv, (_ | _)⟩ <;> exact this)
    simp [List.mem_cons, h2]
  have hoppA_eq : oppCount (⟨v, false⟩ :: B) A = oppCount B A := by
    dsimp only [oppCount]
    congr 1
    apply List.filter_congr
    intro l hl
    have hne := hvA l hl
    have h2 : negLit l ≠ ⟨v, false⟩ := fun heq => hne (by
      have := congrArg Lit.var heq
      rcases l with ⟨lv, (_ | _)⟩ <;> exact this)
    simp [List.mem_cons, h2]
  let varsA := (A.filter (fun l => decide (l ∉ B ∧ negLit l ∉ B))).map Lit.var
  let varsB := (B.filter (fun l => decide (l ∉ A ∧ negLit l ∉ A))).map Lit.var
  let varsOpp := (A.filter (fun l => decide (negLit l ∈ B))).map Lit.var
  have hcomb_nd : (v :: (varsA ++ varsB ++ varsOpp)).Nodup := by
    have hndA : varsA.Nodup :=
      nodup_map_var_of_nontaut ((nodup_clauseWithoutVar v c₁).filter _) (by
        cases h : IsTautClause (A.filter _) with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨u, hu, hnu⟩ := (isTautClause_eq_true_iff _).mp h
            have ht : IsTautClause A = true :=
              (isTautClause_eq_true_iff A).mpr ⟨u, (List.mem_filter.mp hu).1,
                (List.mem_filter.mp hnu).1⟩
            rw [hA_nt] at ht; cases ht)
    have hndB : varsB.Nodup :=
      nodup_map_var_of_nontaut ((nodup_clauseWithoutVar v c₂).filter _) (by
        cases h : IsTautClause (B.filter _) with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨u, hu, hnu⟩ := (isTautClause_eq_true_iff _).mp h
            have ht : IsTautClause B = true :=
              (isTautClause_eq_true_iff B).mpr ⟨u, (List.mem_filter.mp hu).1,
                (List.mem_filter.mp hnu).1⟩
            rw [hB_nt] at ht; cases ht)
    have hndO : varsOpp.Nodup :=
      nodup_map_var_of_nontaut ((nodup_clauseWithoutVar v c₁).filter _) (by
        cases h : IsTautClause (A.filter _) with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨u, hu, hnu⟩ := (isTautClause_eq_true_iff _).mp h
            have ht : IsTautClause A = true :=
              (isTautClause_eq_true_iff A).mpr ⟨u, (List.mem_filter.mp hu).1,
                (List.mem_filter.mp hnu).1⟩
            rw [hA_nt] at ht; cases ht)
    have hdisjAB : ∀ x, x ∈ varsA → x ∉ varsB := by
      intro x hxA hxB
      obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp hxA
      obtain ⟨l₂, hl₂, hveq⟩ := List.mem_map.mp hxB
      obtain ⟨hl₁A, hl₁f⟩ := List.mem_filter.mp hl₁
      obtain ⟨hl₂B, _⟩ := List.mem_filter.mp hl₂
      simp only [decide_eq_true_eq] at hl₁f
      rcases l₁ with ⟨v₁, s₁⟩
      rcases l₂ with ⟨v₂, s₂⟩
      dsimp only at hveq
      subst hveq
      cases s₁ <;> cases s₂
      · exact hl₁f.1 hl₂B
      · exact hl₁f.2 (by simpa [negLit] using hl₂B)
      · exact hl₁f.2 (by simpa [negLit] using hl₂B)
      · exact hl₁f.1 hl₂B
    have hdisjAO : ∀ x, x ∈ varsA → x ∉ varsOpp := by
      intro x hxA hxO
      obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp hxA
      obtain ⟨l₂, hl₂, hveq⟩ := List.mem_map.mp hxO
      obtain ⟨hl₁A, hl₁f⟩ := List.mem_filter.mp hl₁
      obtain ⟨hl₂A, hl₂o⟩ := List.mem_filter.mp hl₂
      simp only [decide_eq_true_eq] at hl₁f hl₂o
      have heq : l₁ = l₂ := by
        rcases l₁ with ⟨v₁, s₁⟩
        rcases l₂ with ⟨v₂, s₂⟩
        dsimp only at hveq
        subst hveq
        cases s₁ <;> cases s₂
        · rfl
        · exfalso
          have ht : IsTautClause A = true :=
            (isTautClause_eq_true_iff A).mpr ⟨⟨v₂, false⟩, hl₁A, by simpa [negLit] using hl₂A⟩
          rw [hA_nt] at ht; cases ht
        · exfalso
          have ht : IsTautClause A = true :=
            (isTautClause_eq_true_iff A).mpr ⟨⟨v₂, true⟩, hl₁A, by simpa [negLit] using hl₂A⟩
          rw [hA_nt] at ht; cases ht
        · rfl
      exact hl₁f.2 (heq ▸ hl₂o)
    have hdisjBO : ∀ x, x ∈ varsB → x ∉ varsOpp := by
      intro x hxB hxO
      obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp hxB
      obtain ⟨l₂, hl₂, hveq⟩ := List.mem_map.mp hxO
      obtain ⟨hl₁B, hl₁f⟩ := List.mem_filter.mp hl₁
      obtain ⟨hl₂A, _⟩ := List.mem_filter.mp hl₂
      simp only [decide_eq_true_eq] at hl₁f
      rcases l₁ with ⟨v₁, s₁⟩
      rcases l₂ with ⟨v₂, s₂⟩
      dsimp only at hveq
      subst hveq
      cases s₁ <;> cases s₂
      · exact hl₁f.1 hl₂A
      · exact hl₁f.2 (by simpa [negLit] using hl₂A)
      · exact hl₁f.2 (by simpa [negLit] using hl₂A)
      · exact hl₁f.1 hl₂A
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hvmem
      simp only [List.mem_append] at hvmem
      rcases hvmem with (h1 | h2) | h3
      · obtain ⟨l, hl, hlv⟩ := List.mem_map.mp h1
        exact hvA l (List.mem_filter.mp hl).1 hlv
      · obtain ⟨l, hl, hlv⟩ := List.mem_map.mp h2
        exact hvB l (List.mem_filter.mp hl).1 hlv
      · obtain ⟨l, hl, hlv⟩ := List.mem_map.mp h3
        exact hvA l (List.mem_filter.mp hl).1 hlv
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hndA, hndB, fun a ha b hb heq => hdisjAB a ha (heq ▸ hb)⟩, hndO, ?_⟩
      intro x hxAB y hyO heq
      rcases List.mem_append.mp hxAB with hxA | hxB
      · exact hdisjAO x hxA (heq ▸ hyO)
      · exact hdisjBO x hxB (heq ▸ hyO)
  have hsum_le_n : 1 + freshLitCount B A + freshLitCount A B + oppCount B A ≤ n := by
    have hle := nodup_length_le_of_subset (v :: (varsA ++ varsB ++ varsOpp)) (List.finRange n)
      hcomb_nd (fun x _ => List.mem_finRange x)
    simp only [List.length_cons, List.length_append, List.length_map, List.length_finRange,
      varsA, varsB, varsOpp] at hle
    dsimp only [freshLitCount, oppCount]
    omega
  have hsplit : (maxResOutputs v A B).length =
      (dropTauts [dedupLits (A ++ B)]).length +
      (dropTauts ((weakenChain (⟨v, true⟩ :: A) B).map dedupLits)).length +
      (dropTauts ((weakenChain (⟨v, false⟩ :: B) A).map dedupLits)).length := by
    dsimp only [maxResOutputs]
    have hmap : (((A ++ B) :: weakenChain (⟨v, true⟩ :: A) B ++
        weakenChain (⟨v, false⟩ :: B) A).map dedupLits) =
        [dedupLits (A ++ B)] ++
        (weakenChain (⟨v, true⟩ :: A) B).map dedupLits ++
        (weakenChain (⟨v, false⟩ :: B) A).map dedupLits := by
      simp [List.map_append]
    rw [hmap, dropTauts_append, dropTauts_append, List.length_append, List.length_append]
  have hwB := dropTauts_weakenChain_length_le (⟨v, true⟩ :: A) B
  have hwA := dropTauts_weakenChain_length_le (⟨v, false⟩ :: B) A
  rw [hfreshB_eq, hoppB_eq] at hwB
  rw [hfreshA_eq, hoppA_eq] at hwA
  have hopp_sym : oppCount A B = 0 ↔ oppCount B A = 0 := by
    constructor <;> intro h0
    · by_contra hne
      have hpos : 0 < oppCount B A := by omega
      obtain ⟨l, hl⟩ := List.exists_mem_of_length_pos hpos
      obtain ⟨hlA, hnlB⟩ := List.mem_filter.mp hl
      simp only [decide_eq_true_eq] at hnlB
      have hmem : negLit l ∈ B.filter (fun x => decide (negLit x ∈ A)) :=
        List.mem_filter.mpr ⟨hnlB, decide_eq_true (by simpa using hlA)⟩
      have hgt := List.length_pos_of_mem hmem
      dsimp only [oppCount] at h0; omega
    · by_contra hne
      have hpos : 0 < oppCount A B := by omega
      obtain ⟨l, hl⟩ := List.exists_mem_of_length_pos hpos
      obtain ⟨hlB, hnlA⟩ := List.mem_filter.mp hl
      simp only [decide_eq_true_eq] at hnlA
      have hmem : negLit l ∈ A.filter (fun x => decide (negLit x ∈ B)) :=
        List.mem_filter.mpr ⟨hnlA, decide_eq_true (by simpa using hlB)⟩
      have hgt := List.length_pos_of_mem hmem
      dsimp only [oppCount] at h0; omega
  change (maxResOutputs v A B).length ≤ n
  by_cases ho : oppCount B A = 0
  · have ho' : oppCount A B = 0 := hopp_sym.mpr ho
    simp only [ho', ↓reduceIte] at hwB
    simp only [ho, ↓reduceIte] at hwA
    have hhead : (dropTauts [dedupLits (A ++ B)]).length ≤ 1 := by
      simp only [dropTauts, List.filter_cons, List.filter_nil]
      cases IsTautClause (dedupLits (A ++ B)) <;> simp
    omega
  · have ho' : oppCount A B ≠ 0 := fun h => ho (hopp_sym.mp h)
    simp only [ho', ↓reduceIte] at hwB
    simp only [ho, ↓reduceIte] at hwA
    have hpos : 0 < oppCount B A := by omega
    obtain ⟨l, hl⟩ := List.exists_mem_of_length_pos hpos
    obtain ⟨hlA, hnlB⟩ := List.mem_filter.mp hl
    simp only [decide_eq_true_eq] at hnlB
    have hAB_taut : IsTautClause (A ++ B) = true :=
      (isTautClause_eq_true_iff _).mpr ⟨l, List.mem_append_left _ hlA, List.mem_append_right _ hnlB⟩
    have hhead0 : (dropTauts [dedupLits (A ++ B)]).length = 0 := by
      simp [dropTauts, isTautClause_dedupLits, hAB_taut]
    omega

/-! ## Section 4: Multiset `MaxRes` Derivations, Invariance, Soundness, & Structural Laws -/

/-- A single `MaxRes` step transforming multiset `F` to `F'` by removing two non-tautologous
clauses `c₁` (with `⟨v, true⟩ ∈ c₁`) and `c₂` (with `⟨v, false⟩ ∈ c₂`) and adding
`maxResOutputs v (clauseWithoutVar v c₁) (clauseWithoutVar v c₂)`. -/
structure MaxResStep {n : Nat} (F F' : CNF n) where
  pivot : Fin n
  c₁ : Clause n
  c₂ : Clause n
  nontaut₁ : IsTautClause c₁ = false
  nontaut₂ : IsTautClause c₂ = false
  pos_mem : ⟨pivot, true⟩ ∈ c₁
  neg_mem : ⟨pivot, false⟩ ∈ c₂
  c₁_mem : c₁ ∈ F
  c₂_mem : c₂ ∈ removeFirst c₁ F
  next_perm :
    F'.Perm (maxResOutputs pivot (clauseWithoutVar pivot c₁) (clauseWithoutVar pivot c₂) ++
      removeFirst c₂ (removeFirst c₁ F))

/-- **Exact Single-Step `viol` Invariance (`maxResStep_violCount_eq`):**
Every `MaxResStep F F'` preserves `violCount` identically on every truth assignment. -/
theorem maxResStep_violCount_eq {n : Nat} {F F' : CNF n} (st : MaxResStep F F')
    (a : Assignment n) : violCount F' a = violCount F a := by
  have hpF : F.Perm (st.c₁ :: st.c₂ :: removeFirst st.c₂ (removeFirst st.c₁ F)) :=
    (perm_cons_removeFirst st.c₁_mem).trans (List.Perm.cons st.c₁ (perm_cons_removeFirst st.c₂_mem))
  rw [violCount_perm st.next_perm a, violCount_append, violCount_maxResOutputs,
    ← violClause_eq_pivot_cons st.nontaut₁ st.pos_mem a,
    ← violClause_eq_pivot_cons st.nontaut₂ st.neg_mem a,
    violCount_perm hpF a, violCount_cons, violCount_cons]
  omega

/-- Single-step non-tautology preservation: if every clause of `F` is non-tautologous,
so is every clause of `F'`. -/
theorem maxResStep_preserves_nontaut {n : Nat} {F F' : CNF n} (st : MaxResStep F F')
    (hnt : ∀ c ∈ F, IsTautClause c = false) : ∀ c ∈ F', IsTautClause c = false := by
  intro c hc
  have hm := st.next_perm.subset hc
  rcases List.mem_append.mp hm with hout | hrem
  · exact isTautClause_of_mem_maxResOutputs hout
  · have hpF : F.Perm (st.c₁ :: st.c₂ :: removeFirst st.c₂ (removeFirst st.c₁ F)) :=
      (perm_cons_removeFirst st.c₁_mem).trans (List.Perm.cons st.c₁ (perm_cons_removeFirst st.c₂_mem))
    exact hnt c (hpF.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrem)))

/-- Single-step clause-count growth bound: `F'.length + 2 ≤ F.length + n`. -/
theorem maxResStep_length_le {n : Nat} {F F' : CNF n} (st : MaxResStep F F') :
    F'.length + 2 ≤ F.length + n := by
  have hpF : F.Perm (st.c₁ :: st.c₂ :: removeFirst st.c₂ (removeFirst st.c₁ F)) :=
    (perm_cons_removeFirst st.c₁_mem).trans (List.Perm.cons st.c₁ (perm_cons_removeFirst st.c₂_mem))
  have hlenF := hpF.length_eq
  have hlenF' := st.next_perm.length_eq
  simp only [List.length_cons, List.length_append] at hlenF hlenF'
  have hout := maxResOutputs_length_le st.pivot st.nontaut₁ st.nontaut₂
  omega

private theorem removeFirst_append_of_mem {α : Type} [DecidableEq α] {x : α} {xs ys : List α}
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

/-- Lifting a `MaxResStep` across extra context clauses `E`: `F ++ E → F' ++ E`. -/
def MaxResStep.addContext {n : Nat} {F F' : CNF n} (st : MaxResStep F F') (E : CNF n) :
    MaxResStep (F ++ E) (F' ++ E) where
  pivot := st.pivot
  c₁ := st.c₁
  c₂ := st.c₂
  nontaut₁ := st.nontaut₁
  nontaut₂ := st.nontaut₂
  pos_mem := st.pos_mem
  neg_mem := st.neg_mem
  c₁_mem := List.mem_append_left E st.c₁_mem
  c₂_mem := by
    rw [removeFirst_append_of_mem st.c₁_mem]
    exact List.mem_append_left E st.c₂_mem
  next_perm := by
    rw [removeFirst_append_of_mem st.c₁_mem, removeFirst_append_of_mem st.c₂_mem, ← List.append_assoc]
    exact st.next_perm.append_right E

/-- Multi-step `MaxRes` derivation `F₀ ⊢_MaxRes F_s` indexed by initial and final multisets. -/
inductive MaxResDeriv {n : Nat} : CNF n → CNF n → Type where
  | refl (F : CNF n) : MaxResDeriv F F
  | step {F₀ F₁ F₂ : CNF n} (st : MaxResStep F₀ F₁) (rest : MaxResDeriv F₁ F₂) :
      MaxResDeriv F₀ F₂

/-- Number of `MaxRes` inference steps in a `MaxResDeriv`. -/
def MaxResDeriv.size {n : Nat} {F₀ F₁ : CNF n} : MaxResDeriv F₀ F₁ → Nat
  | .refl _ => 0
  | .step _ rest => 1 + rest.size

/-- Transitive composition of two `MaxRes` derivations. -/
def MaxResDeriv.append {n : Nat} {F₀ F₁ F₂ : CNF n} :
    MaxResDeriv F₀ F₁ → MaxResDeriv F₁ F₂ → MaxResDeriv F₀ F₂
  | .refl _, d₂ => d₂
  | .step st rest, d₂ => .step st (rest.append d₂)

/-- Step count is additive under derivation composition. -/
theorem MaxResDeriv.size_append {n : Nat} {F₀ F₁ F₂ : CNF n}
    (d₁ : MaxResDeriv F₀ F₁) (d₂ : MaxResDeriv F₁ F₂) :
    (d₁.append d₂).size = d₁.size + d₂.size := by
  induction d₁ with
  | refl _ => simp [append, size]
  | step _ _ ih => simp only [append, size, ih]; omega

/-- Context monotonicity: any `MaxRes` derivation lifts unchanged across extra clauses `E`. -/
def MaxResDeriv.addContext {n : Nat} {F₀ F₁ : CNF n} :
    MaxResDeriv F₀ F₁ → (E : CNF n) → MaxResDeriv (F₀ ++ E) (F₁ ++ E)
  | .refl F, E => .refl (F ++ E)
  | .step st rest, E => .step (st.addContext E) (rest.addContext E)

/-- Lifting a derivation across extra context clauses preserves its step count. -/
theorem MaxResDeriv.size_addContext {n : Nat} {F₀ F₁ : CNF n}
    (d : MaxResDeriv F₀ F₁) (E : CNF n) :
    (d.addContext E).size = d.size := by
  induction d with
  | refl _ => rfl
  | step _ _ ih => simp only [addContext, size, ih]

/-- **Exact Multi-Step `viol_F` Invariance (`maxResDeriv_violCount_eq`):**
For every `MaxRes` derivation `F₀ ⊢_MaxRes F_s`, `violCount F_s a = violCount F₀ a` for every
Boolean assignment `a`. -/
theorem maxResDeriv_violCount_eq {n : Nat} {F₀ F₁ : CNF n} (d : MaxResDeriv F₀ F₁)
    (a : Assignment n) : violCount F₁ a = violCount F₀ a := by
  induction d with
  | refl _ => rfl
  | step st _ ih => rw [ih, maxResStep_violCount_eq st a]

/-- Multi-step non-tautology preservation for `MaxResDeriv`. -/
theorem maxResDeriv_preserves_nontaut {n : Nat} {F₀ F₁ : CNF n} (d : MaxResDeriv F₀ F₁)
    (hnt : ∀ c ∈ F₀, IsTautClause c = false) : ∀ c ∈ F₁, IsTautClause c = false := by
  induction d with
  | refl _ => exact hnt
  | step st _ ih => exact ih (maxResStep_preserves_nontaut st hnt)

/-- **MaxSAT Lower-Bound Soundness (`maxResDeriv_maxSAT_sound`):**
If a `MaxRes` derivation from `F₀` reaches `F₁`, then every assignment falsifies at least as many
clauses of `F₀` as the multiplicity of `[]` in `F₁`. -/
theorem maxResDeriv_maxSAT_sound {n : Nat} {F₀ F₁ : CNF n} (d : MaxResDeriv F₀ F₁)
    (a : Assignment n) : countEq F₁ ([] : Clause n) ≤ violCount F₀ a := by
  rw [← maxResDeriv_violCount_eq d a]
  exact countEq_nil_le_violCount F₁ a

/-- Multi-step clause-count growth bound: `F₁.length ≤ F₀.length + (n - 2) * d.size`. -/
theorem maxResDeriv_length_le {n : Nat} {F₀ F₁ : CNF n} (d : MaxResDeriv F₀ F₁) :
    F₁.length ≤ F₀.length + (n - 2) * d.size := by
  induction d with
  | refl _ => simp [MaxResDeriv.size]
  | step st rest ih =>
      have hs := maxResStep_length_le st
      simp only [MaxResDeriv.size]
      have hmul : (n - 2) * (1 + rest.size) = (n - 2) + (n - 2) * rest.size := by
        rw [Nat.mul_add, Nat.mul_one]
      omega

/-- A `MaxRes` refutation of `F`: a `MaxResDeriv` from `F` to some multiset `final` containing
the empty clause `[]`. -/
structure MaxResRefutation {n : Nat} (F : CNF n) where
  final : CNF n
  deriv : MaxResDeriv F final
  has_empty : ([] : Clause n) ∈ final

/-- Step count (size) of a `MaxResRefutation`. -/
def MaxResRefutation.size {n : Nat} {F : CNF n} (π : MaxResRefutation F) : Nat :=
  π.deriv.size

/-- **Unconditional Refutation Soundness of `MaxRes` (`maxResRefutation_sound`):**
Any `MaxResRefutation F` certifies `F.Unsatisfiable`. -/
theorem maxResRefutation_sound {n : Nat} {F : CNF n} (π : MaxResRefutation F) :
    F.Unsatisfiable := by
  rw [unsat_iff_one_le_violCount]
  intro a
  rw [← maxResDeriv_violCount_eq π.deriv a, violCount_eq_add_removeFirst π.has_empty a,
    violClause_nil]
  omega

/-- Word-level soundness of `MaxResRefutation` against `OptimalProofSystems.unSatWord`. -/
theorem maxResRefutation_sound_unSatWord {n : Nat} {F : CNF n} (π : MaxResRefutation F) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (CNF.toFormula F)) = true :=
  (CNF.unsat_iff_unSatWord F).mp (maxResRefutation_sound π)

/-! ## Section 5: Polynomial Simulation `MaxRes ≤_p DAGRes` -/

private theorem dagStepsValid_append_local {n : Nat} {cnf : CNF n}
    {prev : List (Clause n)} {s₁ s₂ : List (DAGResStep n)}
    (h₁ : dagStepsValid cnf prev s₁ = true)
    (h₂ : dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂ = true) :
    dagStepsValid cnf prev (s₁ ++ s₂) = true := by
  induction s₁ generalizing prev with
  | nil => simpa using h₂
  | cons s ss ih =>
      simp only [List.cons_append, dagStepsValid, Bool.and_eq_true] at h₁ ⊢
      refine ⟨h₁.1, ih h₁.2 ?_⟩
      simpa [List.append_assoc] using h₂

/-- Locate the first 0-based index of clause `c` inside a list of previously derived clauses. -/
def clauseIndexIn {n : Nat} (c : Clause n) : List (Clause n) → Nat
  | [] => 0
  | x :: xs => if x = c then 0 else clauseIndexIn c xs + 1

/-- Whenever `c ∈ prev`, looking up `clauseIndexIn c prev` returns `some c`. -/
theorem clauseIndexIn_spec {n : Nat} {c : Clause n} {prev : List (Clause n)}
    (hm : c ∈ prev) : prev[clauseIndexIn c prev]? = some c := by
  induction prev with
  | nil => cases hm
  | cons x xs ih =>
      dsimp only [clauseIndexIn]
      by_cases hx : x = c
      · subst hx; simp
      · simp only [hx, ↓reduceIte]
        have hxs : c ∈ xs := by
          rcases List.mem_cons.mp hm with rfl | h
          · exact False.elim (hx rfl)
          · exact h
        exact ih hxs

private def weakenOutputsToDAGSteps {n : Nat} (idx : Nat) (outs : CNF n) : List (DAGResStep n) :=
  outs.map (fun c => DAGResStep.weaken idx c)

private theorem weakenOutputsToDAGSteps_valid {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (idx : Nat) (base : Clause n) (hbase : prev[idx]? = some base) (outs : CNF n)
    (hsub : ∀ c ∈ outs, ∀ lt ∈ base, lt ∈ c) :
    dagStepsValid cnf prev (weakenOutputsToDAGSteps idx outs) = true := by
  induction outs generalizing prev with
  | nil => rfl
  | cons c cs ih =>
      simp only [weakenOutputsToDAGSteps, List.map_cons, dagStepsValid, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · simp only [DAGResStep.isValid, hbase, List.all_eq_true, decide_eq_true_eq]
        exact hsub c List.mem_cons_self
      · apply ih (prev ++ [c])
        · have hlt : idx < prev.length := by
            cases h : prev[idx]? with
            | none => rw [h] at hbase; cases hbase
            | some _ => exact (List.getElem?_eq_some_iff.mp h).1
          rw [List.getElem?_append_left hlt]; exact hbase
        · intro d hd; exact hsub d (List.mem_cons_of_mem _ hd)

private theorem maxResStep_to_dagSteps {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    {F F' : CNF n} (st : MaxResStep F F') (hcov : ∀ c ∈ F, c ∈ prev) :
    ∃ extra : List (DAGResStep n),
      dagStepsValid cnf prev extra = true ∧
      extra.length ≤ n ∧
      (∀ c ∈ F', c ∈ prev ++ extra.map DAGResStep.clause) := by
  let A := clauseWithoutVar st.pivot st.c₁
  let B := clauseWithoutVar st.pivot st.c₂
  let i₁ := clauseIndexIn st.c₁ prev
  let i₂ := clauseIndexIn st.c₂ prev
  have hi₁ : prev[i₁]? = some st.c₁ := clauseIndexIn_spec (hcov st.c₁ st.c₁_mem)
  have hc₂F : st.c₂ ∈ F := (perm_cons_removeFirst st.c₁_mem).symm.subset
    (List.mem_cons_of_mem _ st.c₂_mem)
  have hi₂ : prev[i₂]? = some st.c₂ := clauseIndexIn_spec (hcov st.c₂ hc₂F)
  let resList := dropTauts [dedupLits (A ++ B)]
  let w₁List := dropTauts ((weakenChain (⟨st.pivot, true⟩ :: A) B).map dedupLits)
  let w₂List := dropTauts ((weakenChain (⟨st.pivot, false⟩ :: B) A).map dedupLits)
  let resSteps : List (DAGResStep n) :=
    resList.map (fun c => DAGResStep.resolve st.pivot i₁ i₂ c)
  let w₁Steps := weakenOutputsToDAGSteps i₁ w₁List
  let w₂Steps := weakenOutputsToDAGSteps i₂ w₂List
  refine ⟨resSteps ++ w₁Steps ++ w₂Steps, ?_, ?_, ?_⟩
  · have hres_valid : dagStepsValid cnf prev resSteps = true := by
      dsimp only [resSteps, resList, dropTauts]
      simp only [List.filter_cons, List.filter_nil]
      cases IsTautClause (dedupLits (A ++ B)) with
      | true => rfl
      | false =>
          simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.map_nil, dagStepsValid,
            Bool.and_true, DAGResStep.isValid, hi₁, hi₂, Bool.and_eq_true, decide_eq_true_eq,
            List.all_eq_true, Bool.or_eq_true]
          refine ⟨⟨⟨st.pos_mem, st.neg_mem⟩, ?_⟩, ?_⟩
          · intro lt hlt
            by_cases hv : lt.var = st.pivot
            · left
              rcases lt with ⟨lv, ls⟩
              dsimp only at hv; subst hv
              cases ls with
              | true => rfl
              | false =>
                  exfalso
                  have ht : IsTautClause st.c₁ = true :=
                    (isTautClause_eq_true_iff st.c₁).mpr ⟨⟨st.pivot, true⟩, st.pos_mem,
                      by simpa [negLit] using hlt⟩
                  rw [st.nontaut₁] at ht; cases ht
            · right
              exact mem_dedupLits.mpr (List.mem_append_left B
                ((mem_clauseWithoutVar_iff st.pivot st.c₁ lt).mpr ⟨hlt, hv⟩))
          · intro lt hlt
            by_cases hv : lt.var = st.pivot
            · left
              rcases lt with ⟨lv, ls⟩
              dsimp only at hv; subst hv
              cases ls with
              | false => rfl
              | true =>
                  exfalso
                  have ht : IsTautClause st.c₂ = true :=
                    (isTautClause_eq_true_iff st.c₂).mpr ⟨⟨st.pivot, false⟩, st.neg_mem,
                      by simpa [negLit] using hlt⟩
                  rw [st.nontaut₂] at ht; cases ht
            · right
              exact mem_dedupLits.mpr (List.mem_append_right A
                ((mem_clauseWithoutVar_iff st.pivot st.c₂ lt).mpr ⟨hlt, hv⟩))
    let p₁ := prev ++ resSteps.map DAGResStep.clause
    have hprev1 : p₁[i₁]? = some st.c₁ := by
      have hlt : i₁ < prev.length := (List.getElem?_eq_some_iff.mp hi₁).1
      dsimp only [p₁]
      rw [List.getElem?_append_left hlt]; exact hi₁
    have hw₁_valid : dagStepsValid cnf p₁ w₁Steps = true := by
      apply weakenOutputsToDAGSteps_valid cnf p₁ i₁ st.c₁ hprev1 w₁List
      intro c hc lt hlt
      have hm : c ∈ (weakenChain (⟨st.pivot, true⟩ :: A) B).map dedupLits :=
        (List.mem_filter.mp hc).1
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hm
      apply mem_dedupLits.mpr
      apply subset_of_mem_weakenChain _ _ hc₀
      rw [List.mem_cons]
      by_cases hv : lt.var = st.pivot
      · left
        rcases lt with ⟨lv, ls⟩
        dsimp only at hv; subst hv
        cases ls with
        | true => rfl
        | false =>
            exfalso
            have ht : IsTautClause st.c₁ = true :=
              (isTautClause_eq_true_iff st.c₁).mpr ⟨⟨st.pivot, true⟩, st.pos_mem,
                by simpa [negLit] using hlt⟩
            rw [st.nontaut₁] at ht; cases ht
      · right
        exact (mem_clauseWithoutVar_iff st.pivot st.c₁ lt).mpr ⟨hlt, hv⟩
    let p₂ := prev ++ (resSteps ++ w₁Steps).map DAGResStep.clause
    have hprev2 : p₂[i₂]? = some st.c₂ := by
      have hlt : i₂ < prev.length := (List.getElem?_eq_some_iff.mp hi₂).1
      dsimp only [p₂]
      rw [List.getElem?_append_left hlt]; exact hi₂
    have hw₂_valid : dagStepsValid cnf p₂ w₂Steps = true := by
      apply weakenOutputsToDAGSteps_valid cnf p₂ i₂ st.c₂ hprev2 w₂List
      intro c hc lt hlt
      have hm : c ∈ (weakenChain (⟨st.pivot, false⟩ :: B) A).map dedupLits :=
        (List.mem_filter.mp hc).1
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hm
      apply mem_dedupLits.mpr
      apply subset_of_mem_weakenChain _ _ hc₀
      rw [List.mem_cons]
      by_cases hv : lt.var = st.pivot
      · left
        rcases lt with ⟨lv, ls⟩
        dsimp only at hv; subst hv
        cases ls with
        | false => rfl
        | true =>
            exfalso
            have ht : IsTautClause st.c₂ = true :=
              (isTautClause_eq_true_iff st.c₂).mpr ⟨⟨st.pivot, false⟩, st.neg_mem,
                by simpa [negLit] using hlt⟩
            rw [st.nontaut₂] at ht; cases ht
      · right
        exact (mem_clauseWithoutVar_iff st.pivot st.c₂ lt).mpr ⟨hlt, hv⟩
    exact dagStepsValid_append_local (dagStepsValid_append_local hres_valid hw₁_valid) hw₂_valid
  · have hlen_eq : (resSteps ++ w₁Steps ++ w₂Steps).length =
        (maxResOutputs st.pivot A B).length := by
      simp only [resSteps, w₁Steps, w₂Steps, weakenOutputsToDAGSteps, List.length_append,
        List.length_map]
      dsimp only [maxResOutputs, resList, w₁List, w₂List]
      have hmap : (((A ++ B) :: weakenChain (⟨st.pivot, true⟩ :: A) B ++
          weakenChain (⟨st.pivot, false⟩ :: B) A).map dedupLits) =
          [dedupLits (A ++ B)] ++
          (weakenChain (⟨st.pivot, true⟩ :: A) B).map dedupLits ++
          (weakenChain (⟨st.pivot, false⟩ :: B) A).map dedupLits := by
        simp [List.map_append]
      rw [hmap, dropTauts_append, dropTauts_append, List.length_append, List.length_append]
    rw [hlen_eq]
    exact maxResOutputs_length_le st.pivot st.nontaut₁ st.nontaut₂
  · intro c hc
    have hm := st.next_perm.subset hc
    rcases List.mem_append.mp hm with hout | hrem
    · apply List.mem_append_right
      have hclauses : (resSteps ++ w₁Steps ++ w₂Steps).map DAGResStep.clause =
          maxResOutputs st.pivot A B := by
        simp only [resSteps, w₁Steps, w₂Steps, weakenOutputsToDAGSteps, List.map_append,
          List.map_map]
        have hf1 : (DAGResStep.clause ∘ fun (c : Clause n) => DAGResStep.resolve st.pivot i₁ i₂ c) = id := rfl
        have hf2 : (DAGResStep.clause ∘ fun (c : Clause n) => DAGResStep.weaken i₁ c) = id := rfl
        have hf3 : (DAGResStep.clause ∘ fun (c : Clause n) => DAGResStep.weaken i₂ c) = id := rfl
        rw [hf1, hf2, hf3, List.map_id, List.map_id, List.map_id]
        dsimp only [maxResOutputs, resList, w₁List, w₂List]
        have hmap : (((A ++ B) :: weakenChain (⟨st.pivot, true⟩ :: A) B ++
            weakenChain (⟨st.pivot, false⟩ :: B) A).map dedupLits) =
            [dedupLits (A ++ B)] ++
            (weakenChain (⟨st.pivot, true⟩ :: A) B).map dedupLits ++
            (weakenChain (⟨st.pivot, false⟩ :: B) A).map dedupLits := by
          simp [List.map_append]
        rw [hmap, dropTauts_append, dropTauts_append]
      rw [hclauses]; exact hout
    · apply List.mem_append_left
      have hpF : F.Perm (st.c₁ :: st.c₂ :: removeFirst st.c₂ (removeFirst st.c₁ F)) :=
        (perm_cons_removeFirst st.c₁_mem).trans
          (List.Perm.cons st.c₁ (perm_cons_removeFirst st.c₂_mem))
      exact hcov c (hpF.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrem)))

private theorem maxResDeriv_to_dagSteps {n : Nat} (cnf : CNF n) {F₀ F₁ : CNF n}
    (d : MaxResDeriv F₀ F₁) (prev : List (Clause n)) (hcov : ∀ c ∈ F₀, c ∈ prev) :
    ∃ extra : List (DAGResStep n),
      dagStepsValid cnf prev extra = true ∧
      extra.length ≤ n * d.size ∧
      (∀ c ∈ F₁, c ∈ prev ++ extra.map DAGResStep.clause) := by
  induction d generalizing prev with
  | refl _ =>
      refine ⟨[], rfl, Nat.zero_le _, ?_⟩
      intro c hc; simpa using hcov c hc
  | step st rest ih =>
      obtain ⟨e₁, hv₁, hl₁, hc₁⟩ := maxResStep_to_dagSteps cnf prev st hcov
      obtain ⟨e₂, hv₂, hl₂, hc₂⟩ := ih (prev ++ e₁.map DAGResStep.clause) hc₁
      refine ⟨e₁ ++ e₂, dagStepsValid_append_local hv₁ hv₂, ?_, ?_⟩
      · simp only [List.length_append, MaxResDeriv.size]
        have hmul : n * (1 + rest.size) = n + n * rest.size := by rw [Nat.mul_add, Nat.mul_one]
        omega
      · intro c hc
        simpa [List.map_append, List.append_assoc] using hc₂ c hc

/-- **Polynomial Simulation `MaxRes ≤_p DAGRes` (`maxResRefutation_to_dagRes`):**
Every `s`-step `MaxResRefutation` of `F` compiles to a valid `DAGResProof F` of size
`≤ F.length + n * s + 1`. -/
theorem maxResRefutation_to_dagRes {n : Nat} {F : CNF n} (π : MaxResRefutation F) :
    ∃ δ : DAGResProof F, δ.size ≤ F.length + n * π.size + 1 := by
  let axSteps : List (DAGResStep n) := F.map DAGResStep.axiomClause
  have hax_clauses : axSteps.map DAGResStep.clause = F := by
    dsimp only [axSteps]
    rw [List.map_map]
    have hf : (DAGResStep.clause ∘ @DAGResStep.axiomClause n) = id := rfl
    rw [hf, List.map_id]
  have hax_valid : ∀ (cs : CNF n) (prev : List (Clause n)),
      (∀ c ∈ cs, c ∈ F) → dagStepsValid F prev (cs.map DAGResStep.axiomClause) = true := by
    intro cs
    induction cs with
    | nil => intro _ _; rfl
    | cons c rest ih =>
        intro prev hsub
        simp only [List.map_cons, dagStepsValid, Bool.and_eq_true, DAGResStep.isValid,
          decide_eq_true_eq]
        exact ⟨hsub c List.mem_cons_self, ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))⟩
  have h0 : dagStepsValid F [] axSteps = true := hax_valid F [] (fun _ h => h)
  obtain ⟨mid, hmid_v, hmid_l, hmid_cov⟩ :=
    maxResDeriv_to_dagSteps F π.deriv F (fun _ h => h)
  have hmid_nil : ([] : Clause n) ∈ F ++ mid.map DAGResStep.clause := hmid_cov [] π.has_empty
  let allPrev := F ++ mid.map DAGResStep.clause
  let nilIdx := clauseIndexIn [] allPrev
  have hnilIdx : allPrev[nilIdx]? = some [] := clauseIndexIn_spec hmid_nil
  let lastStep : DAGResStep n := DAGResStep.weaken nilIdx []
  have hlast_v : dagStepsValid F allPrev [lastStep] = true := by
    simp [dagStepsValid, DAGResStep.isValid, lastStep, hnilIdx]
  let steps := axSteps ++ mid ++ [lastStep]
  have hvalid : dagStepsValid F [] steps = true := by
    dsimp only [steps]
    have h1 : dagStepsValid F [] (axSteps ++ mid) = true := by
      apply dagStepsValid_append_local h0
      simpa [hax_clauses] using hmid_v
    apply dagStepsValid_append_local h1
    simpa [List.map_append, hax_clauses, allPrev] using hlast_v
  have hne : steps ≠ [] := by simp [steps]
  have hlast : (steps.getLast hne).clause = [] := by
    simp [steps, lastStep, DAGResStep.clause]
  refine ⟨⟨steps, hvalid, hne, hlast⟩, ?_⟩
  simp only [DAGResProof.size, steps, axSteps, List.length_append, List.length_map,
    List.length_singleton, MaxResRefutation.size]
  omega

/-! ## Section 6: Executable Ground-Truth Witness & Residual-Drop Negative Control -/

/-- Canonical 2-variable unsatisfiable CNF `[x₀ ∨ x₁, ¬x₀ ∨ x₁, ¬x₁]` with `3` clauses. -/
def sampleUnsat2Var : CNF 2 :=
  [[⟨⟨0, by decide⟩, true⟩, ⟨⟨1, by decide⟩, true⟩],
   [⟨⟨0, by decide⟩, false⟩, ⟨⟨1, by decide⟩, true⟩],
   [⟨⟨1, by decide⟩, false⟩]]

/-- Concrete 2-step `MaxResRefutation` of `sampleUnsat2Var` resolving `x₀` then `x₁`. -/
def sampleUnsat2Var_maxResRefutation : MaxResRefutation sampleUnsat2Var := by
  let v0 : Fin 2 := ⟨0, by decide⟩
  let v1 : Fin 2 := ⟨1, by decide⟩
  let c1 : Clause 2 := [⟨v0, true⟩, ⟨v1, true⟩]
  let c2 : Clause 2 := [⟨v0, false⟩, ⟨v1, true⟩]
  let c3 : Clause 2 := [⟨v1, false⟩]
  let F1 : CNF 2 := maxResOutputs v0 (clauseWithoutVar v0 c1) (clauseWithoutVar v0 c2) ++ [c3]
  have st1 : MaxResStep sampleUnsat2Var F1 := {
    pivot := v0
    c₁ := c1
    c₂ := c2
    nontaut₁ := by decide
    nontaut₂ := by decide
    pos_mem := by decide
    neg_mem := by decide
    c₁_mem := by decide
    c₂_mem := by decide
    next_perm := List.Perm.refl _
  }
  let r1 : Clause 2 := [⟨v1, true⟩]
  have hr1 : r1 ∈ F1 := by decide
  have hc3 : c3 ∈ removeFirst r1 F1 := by decide
  let F2 : CNF 2 :=
    maxResOutputs v1 (clauseWithoutVar v1 r1) (clauseWithoutVar v1 c3) ++
      removeFirst c3 (removeFirst r1 F1)
  have st2 : MaxResStep F1 F2 := {
    pivot := v1
    c₁ := r1
    c₂ := c3
    nontaut₁ := by decide
    nontaut₂ := by decide
    pos_mem := by decide
    neg_mem := by decide
    c₁_mem := hr1
    c₂_mem := hc3
    next_perm := List.Perm.refl _
  }
  exact ⟨F2, .step st1 (.step st2 (.refl F2)), by decide⟩

/-- **Residual-Drop Negative Control (`residual_drop_breaks_viol_invariance`):**
Resolving `x₀ ∨ x₁` with `¬x₀ ∨ ¬x₂` (on `3` variables) while discarding the residual weakenings
strictly violates `viol` invariance at the all-true assignment `(true, true, true)`. -/
theorem residual_drop_breaks_viol_invariance :
    let v0 : Fin 3 := ⟨0, by decide⟩
    let v1 : Fin 3 := ⟨1, by decide⟩
    let v2 : Fin 3 := ⟨2, by decide⟩
    let c1 : Clause 3 := [⟨v0, true⟩, ⟨v1, true⟩]
    let c2 : Clause 3 := [⟨v0, false⟩, ⟨v2, false⟩]
    let a : Assignment 3 := fun _ => true
    violCount [c1, c2] a = 1 ∧
      violCount [dedupLits (clauseWithoutVar v0 c1 ++ clauseWithoutVar v0 c2)] a = 0 ∧
      violCount (maxResOutputs v0 (clauseWithoutVar v0 c1) (clauseWithoutVar v0 c2)) a = 1 := by
  decide

/-! ## Section 5: Multiset Permutation Transport & Injective Variable Renaming -/

/-- Removing the first occurrence of `a` preserves `List.Perm`. -/
theorem perm_removeFirst_of_perm {α : Type} [DecidableEq α] {a : α} {xs ys : List α}
    (hp : xs.Perm ys) (ha : a ∈ xs) : (removeFirst a xs).Perm (removeFirst a ys) := by
  have ha' : a ∈ ys := hp.subset ha
  have h1 : (a :: removeFirst a xs).Perm (a :: removeFirst a ys) :=
    (perm_cons_removeFirst ha).symm.trans (hp.trans (perm_cons_removeFirst ha'))
  exact h1.cons_inv

/-- Transport a `MaxResStep` across an initial multiset permutation `F₀'.Perm F₀`. -/
def maxResStepPermLeft {n : Nat} {F₀ F₀' F₁ : CNF n} (hp : F₀'.Perm F₀)
    (st : MaxResStep F₀ F₁) : MaxResStep F₀' F₁ where
  pivot := st.pivot
  c₁ := st.c₁
  c₂ := st.c₂
  nontaut₁ := st.nontaut₁
  nontaut₂ := st.nontaut₂
  pos_mem := st.pos_mem
  neg_mem := st.neg_mem
  c₁_mem := hp.symm.subset st.c₁_mem
  c₂_mem := (perm_removeFirst_of_perm hp.symm st.c₁_mem).subset st.c₂_mem
  next_perm := by
    have hr1 : (removeFirst st.c₁ F₀).Perm (removeFirst st.c₁ F₀') :=
      perm_removeFirst_of_perm hp.symm st.c₁_mem
    have hr2 : (removeFirst st.c₂ (removeFirst st.c₁ F₀)).Perm
        (removeFirst st.c₂ (removeFirst st.c₁ F₀')) :=
      perm_removeFirst_of_perm hr1 st.c₂_mem
    exact st.next_perm.trans (hr2.append_left _)

/-- Transport a `MaxResDeriv` across an initial permutation with exact size preservation. -/
theorem maxResDeriv_permLeft {n : Nat} {F₀ F₀' F₁ : CNF n} (hp : F₀'.Perm F₀)
    (d : MaxResDeriv F₀ F₁) :
    ∃ F₁' : CNF n, F₁'.Perm F₁ ∧ ∃ d' : MaxResDeriv F₀' F₁', d'.size = d.size := by
  cases d with
  | refl _ => exact ⟨F₀', hp, .refl F₀', rfl⟩
  | step st rest => exact ⟨F₁, List.Perm.refl _, .step (maxResStepPermLeft hp st) rest, rfl⟩

/-- Rename the variable of a literal along `f : Fin k → Fin N`. -/
def mapLit {k N : Nat} (f : Fin k → Fin N) (l : Lit k) : Lit N :=
  ⟨f l.var, l.sign⟩

/-- Rename all literals in a clause along `f : Fin k → Fin N`. -/
def mapClause {k N : Nat} (f : Fin k → Fin N) (c : Clause k) : Clause N :=
  c.map (mapLit f)

/-- Rename all clauses in a CNF multiset along `f : Fin k → Fin N`. -/
def mapCNF {k N : Nat} (f : Fin k → Fin N) (F : CNF k) : CNF N :=
  F.map (mapClause f)

private theorem mapLit_inj {k N : Nat} {f : Fin k → Fin N} (hf : Function.Injective f) :
    Function.Injective (mapLit f) := by
  intro ⟨v₁, s₁⟩ ⟨v₂, s₂⟩ h
  have hv : f v₁ = f v₂ := congrArg Lit.var h
  have hs : s₁ = s₂ := congrArg Lit.sign h
  rw [hf hv, hs]

private theorem mapClause_inj {k N : Nat} {f : Fin k → Fin N} (hf : Function.Injective f) :
    Function.Injective (mapClause f) := by
  intro c₁ c₂ h
  induction c₁ generalizing c₂ with
  | nil => cases c₂ <;> simp [mapClause] at h ⊢
  | cons a as ih =>
      cases c₂ with
      | nil => simp [mapClause] at h
      | cons b bs =>
          simp only [mapClause, List.map_cons, List.cons.injEq] at h
          rw [mapLit_inj hf h.1, ih h.2]

private theorem mapLit_negLit {k N : Nat} (f : Fin k → Fin N) (l : Lit k) :
    mapLit f (negLit l) = negLit (mapLit f l) := by
  rcases l with ⟨v, (_ | _)⟩ <;> rfl

private theorem memBool_true_iff_local {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    memBool x xs = true ↔ x ∈ xs := by
  simp only [memBool, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private theorem mapClause_dedupLits {k N : Nat} {f : Fin k → Fin N} (hf : Function.Injective f)
    (c : Clause k) : mapClause f (dedupLits c) = dedupLits (mapClause f c) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [mapClause, List.map_cons, dedupLits]
      have hmem_iff : mapLit f l ∈ ls.map (mapLit f) ↔ l ∈ ls := by
        constructor
        · intro h
          obtain ⟨u, hu, heq⟩ := List.mem_map.mp h
          exact mapLit_inj hf heq ▸ hu
        · intro h; exact List.mem_map.mpr ⟨l, h, rfl⟩
      have hm1 : memBool l ls = memBool (mapLit f l) (ls.map (mapLit f)) := by
        cases h : memBool l ls <;> cases h2 : memBool (mapLit f l) (ls.map (mapLit f))
        · rfl
        · exfalso
          have hm := (memBool_true_iff_local _ _).mpr (hmem_iff.mp ((memBool_true_iff_local _ _).mp h2))
          rw [h] at hm; cases hm
        · exfalso
          have hm := (memBool_true_iff_local _ _).mpr (hmem_iff.mpr ((memBool_true_iff_local _ _).mp h))
          rw [h2] at hm; cases hm
        · rfl
      rw [← hm1]
      cases memBool l ls <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
      · exact congrArg (mapLit f l :: ·) ih
      · exact ih

private theorem isTautClause_mapClause {k N : Nat} {f : Fin k → Fin N} (hf : Function.Injective f)
    (c : Clause k) : IsTautClause (mapClause f c) = IsTautClause c := by
  cases h1 : IsTautClause (mapClause f c) <;> cases h2 : IsTautClause c
  · rfl
  · exfalso
    obtain ⟨l, hl, hnl⟩ := (isTautClause_eq_true_iff c).mp h2
    have ht : IsTautClause (mapClause f c) = true :=
      (isTautClause_eq_true_iff _).mpr ⟨mapLit f l, List.mem_map.mpr ⟨l, hl, rfl⟩,
        by rw [← mapLit_negLit]; exact List.mem_map.mpr ⟨negLit l, hnl, rfl⟩⟩
    rw [h1] at ht; cases ht
  · exfalso
    obtain ⟨l', hl', hnl'⟩ := (isTautClause_eq_true_iff (mapClause f c)).mp h1
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp hnl'
    have hu_eq : u = negLit l := mapLit_inj hf (heq.trans (mapLit_negLit f l).symm)
    have ht : IsTautClause c = true :=
      (isTautClause_eq_true_iff c).mpr ⟨l, hl, hu_eq ▸ hu⟩
    rw [h2] at ht; cases ht
  · rfl

private theorem mapCNF_dropTauts {k N : Nat} {f : Fin k → Fin N} (hf : Function.Injective f)
    (F : CNF k) : mapCNF f (dropTauts F) = dropTauts (mapCNF f F) := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      simp only [mapCNF, dropTauts, List.filter_cons, List.map_cons, isTautClause_mapClause hf]
      cases hc : IsTautClause c with
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ih
      | false =>
          simp only [Bool.not_false, ↓reduceIte, List.map_cons]
          exact congrArg (mapClause f c :: ·) ih

private theorem mapClause_clauseWithoutVar {k N : Nat} {f : Fin k → Fin N}
    (hf : Function.Injective f) (v : Fin k) (c : Clause k) :
    mapClause f (clauseWithoutVar v c) = clauseWithoutVar (f v) (mapClause f c) := by
  dsimp only [clauseWithoutVar]
  rw [← mapClause_dedupLits hf c]
  generalize dedupLits c = ds
  induction ds with
  | nil => rfl
  | cons l ls ih =>
      simp only [mapClause, List.map_cons, List.filter_cons]
      have hne_iff : (f l.var ≠ f v) ↔ (l.var ≠ v) :=
        ⟨fun h heq => h (congrArg f heq), fun h heq => h (hf heq)⟩
      by_cases hv : l.var = v
      · simp only [mapLit, hv, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        exact ih
      · have hfv : f l.var ≠ f v := hne_iff.mpr hv
        simp only [mapLit, hv, hfv, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
          List.map_cons]
        exact congrArg (⟨f l.var, l.sign⟩ :: ·) ih

private theorem mapCNF_weakenChain {k N : Nat} (f : Fin k → Fin N) (base : Clause k)
    (ls : List (Lit k)) :
    mapCNF f (weakenChain base ls) = weakenChain (mapClause f base) (ls.map (mapLit f)) := by
  induction ls generalizing base with
  | nil => rfl
  | cons l rest ih =>
      simp only [weakenChain, mapCNF, List.map_cons, mapClause, List.map_append, mapLit_negLit]
      congr 1
      simpa [mapCNF, mapClause, List.map_append] using ih (base ++ [l])

private theorem mapCNF_maxResOutputs {k N : Nat} {f : Fin k → Fin N} (hf : Function.Injective f)
    (v : Fin k) (A B : Clause k) :
    mapCNF f (maxResOutputs v A B) = maxResOutputs (f v) (mapClause f A) (mapClause f B) := by
  dsimp only [maxResOutputs]
  rw [mapCNF_dropTauts hf]
  congr 1
  simp only [mapCNF, List.map_map]
  have hfn : (mapClause f ∘ dedupLits) = (dedupLits ∘ mapClause f) := by
    funext c; exact mapClause_dedupLits hf c
  rw [hfn, ← List.map_map]
  congr 1
  simp only [List.cons_append, List.map_cons, List.map_append]
  have hAB : mapClause f (A ++ B) = mapClause f A ++ mapClause f B := List.map_append
  have hw1 := mapCNF_weakenChain f (⟨v, true⟩ :: A) B
  have hw2 := mapCNF_weakenChain f (⟨v, false⟩ :: B) A
  simp only [mapCNF, mapClause, List.map_cons, mapLit] at hw1 hw2
  rw [hAB, hw1, hw2]
  rfl

/-- Injective variable renaming commutes with `removeFirst` on clause multisets. -/
theorem mapCNF_removeFirst {k N : Nat} {f : Fin k → Fin N} (hf : Function.Injective f)
    (c : Clause k) (F : CNF k) :
    mapCNF f (removeFirst c F) = removeFirst (mapClause f c) (mapCNF f F) := by
  induction F with
  | nil => rfl
  | cons x xs ih =>
      simp only [mapCNF, List.map_cons, removeFirst]
      by_cases h : x = c
      · subst h; simp
      · have hne : mapClause f x ≠ mapClause f c := fun heq => h (mapClause_inj hf heq)
        simp only [h, hne, ↓reduceIte, List.map_cons]
        exact congrArg (mapClause f x :: ·) ih

/-- Lift a single `MaxResStep` along any injective variable embedding `f : Fin k → Fin N`. -/
def mapMaxResStep {k N : Nat} {f : Fin k → Fin N} (hf : Function.Injective f)
    {F F' : CNF k} (st : MaxResStep F F') : MaxResStep (mapCNF f F) (mapCNF f F') where
  pivot := f st.pivot
  c₁ := mapClause f st.c₁
  c₂ := mapClause f st.c₂
  nontaut₁ := by rw [isTautClause_mapClause hf]; exact st.nontaut₁
  nontaut₂ := by rw [isTautClause_mapClause hf]; exact st.nontaut₂
  pos_mem := List.mem_map.mpr ⟨⟨st.pivot, true⟩, st.pos_mem, rfl⟩
  neg_mem := List.mem_map.mpr ⟨⟨st.pivot, false⟩, st.neg_mem, rfl⟩
  c₁_mem := List.mem_map.mpr ⟨st.c₁, st.c₁_mem, rfl⟩
  c₂_mem := by rw [← mapCNF_removeFirst hf]; exact List.mem_map.mpr ⟨st.c₂, st.c₂_mem, rfl⟩
  next_perm := by
    rw [← mapClause_clauseWithoutVar hf, ← mapClause_clauseWithoutVar hf,
      ← mapCNF_maxResOutputs hf, ← mapCNF_removeFirst hf, ← mapCNF_removeFirst hf]
    have hp := st.next_perm.map (mapClause f)
    simpa [mapCNF, List.map_append] using hp

/-- Lift a multi-step `MaxResDeriv` along any injective variable embedding `f : Fin k → Fin N`. -/
def mapMaxResDeriv {k N : Nat} {f : Fin k → Fin N} (hf : Function.Injective f)
    {F₀ F₁ : CNF k} : MaxResDeriv F₀ F₁ → MaxResDeriv (mapCNF f F₀) (mapCNF f F₁)
  | .refl F => .refl (mapCNF f F)
  | .step st rest => .step (mapMaxResStep hf st) (mapMaxResDeriv hf rest)

/-- Variable embedding preserves exact `MaxResDeriv` step count. -/
@[simp] theorem mapMaxResDeriv_size {k N : Nat} {f : Fin k → Fin N} (hf : Function.Injective f)
    {F₀ F₁ : CNF k} (d : MaxResDeriv F₀ F₁) :
    (mapMaxResDeriv hf d).size = d.size := by
  induction d with
  | refl _ => rfl
  | step _ _ ih => simp only [mapMaxResDeriv, MaxResDeriv.size, ih]


/-! ## Section 6: `PebHint(P_h) ◦ OR` & Linear Weakening-Free `MaxRes` Upper Bound (Lemma 3.2) -/

/-- General `OR`-gadget substitution `F ◦ OR` on `2 * n` variables: variable `v` maps to
`orVar0 v = 2 * v` and `orVar1 v = 2 * v + 1`, expanding `v ↦ v₀ ∨ v₁` and `¬v ↦ ¬v₀ ∧ ¬v₁`. -/
def orVar0 {n : Nat} (v : Fin n) : Fin (2 * n) :=
  ⟨2 * v.val, by omega⟩

/-- Second gadget variable `2 * v + 1` for `v : Fin n` in `F ◦ OR`. -/
def orVar1 {n : Nat} (v : Fin n) : Fin (2 * n) :=
  ⟨2 * v.val + 1, by omega⟩

/-- Expand a single clause `c` under the `OR` gadget `v ↦ v₀ ∨ v₁`. -/
def clauseComposeOR {n : Nat} : Clause n → CNF (2 * n)
  | [] => [[]]
  | ⟨v, true⟩ :: rest =>
      (clauseComposeOR rest).map (fun c => ⟨orVar0 v, true⟩ :: ⟨orVar1 v, true⟩ :: c)
  | ⟨v, false⟩ :: rest =>
      (clauseComposeOR rest).map (fun c => ⟨orVar0 v, false⟩ :: c) ++
      (clauseComposeOR rest).map (fun c => ⟨orVar1 v, false⟩ :: c)

/-- Compose an entire CNF formula `F` with the 2-input `OR` gadget (`F ◦ OR`). -/
def composeOR {n : Nat} (F : CNF n) : CNF (2 * n) :=
  F.flatMap clauseComposeOR

/-- Finite topologically ordered binary-predecessor DAG with a designated sink. -/
structure PebDAG where
  numV : Nat
  preds : Fin numV → Option (Fin numV × Fin numV)
  acyclic : ∀ w u v, preds w = some (u, v) → u.val < w.val ∧ v.val < w.val
  sink : Fin numV

/-- Direct edge relation `u → w` in `G : PebDAG`. -/
def PebDAG.HasEdge (G : PebDAG) (u w : Fin G.numV) : Prop :=
  ∃ p₁ p₂, G.preds w = some (p₁, p₂) ∧ (u = p₁ ∨ u = p₂)

/-- Directed reachability `u ⇝ w` (reflexive-transitive closure of `HasEdge`) in `G`. -/
inductive PebDAG.Reach (G : PebDAG) : Fin G.numV → Fin G.numV → Prop where
  | refl (v : Fin G.numV) : G.Reach v v
  | step {u m w : Fin G.numV} (h : G.HasEdge u m) (hr : G.Reach m w) : G.Reach u w

/-- Every reachable pair `u ⇝ w` in `PebDAG` satisfies `u.val ≤ w.val`. -/
theorem PebDAG.Reach.val_le {G : PebDAG} {u w : Fin G.numV} (hr : G.Reach u w) :
    u.val ≤ w.val := by
  induction hr with
  | refl _ => exact Nat.le_refl _
  | step h _ ih =>
      obtain ⟨p₁, p₂, hp, hmem⟩ := h
      have hlt := G.acyclic _ p₁ p₂ hp
      rcases hmem with rfl | rfl <;> omega

/-- Transitivity of directed reachability in `PebDAG`. -/
theorem PebDAG.Reach.trans {G : PebDAG} {u m w : Fin G.numV}
    (h1 : G.Reach u m) (h2 : G.Reach m w) : G.Reach u w := by
  induction h1 with
  | refl _ => exact h2
  | step e _ ih => exact .step e (ih h2)

/-- Two vertices `s₁, s₂` are incomparable siblings if they share a common predecessor and
neither reaches the other. -/
def PebDAG.IsSibling (G : PebDAG) (s₁ s₂ : Fin G.numV) : Prop :=
  s₁ ≠ s₂ ∧ (∃ p, G.HasEdge p s₁ ∧ G.HasEdge p s₂) ∧ ¬ G.Reach s₁ s₂ ∧ ¬ G.Reach s₂ s₁

/-- Standard pebbling CNF augmented with explicit sibling hints `hints` (each pair `(s₁, s₂)`
in `hints` is verified to satisfy `G.IsSibling s₁ s₂`). -/
def pebHintCNF (G : PebDAG) (hints : List (Fin G.numV × Fin G.numV)) : CNF G.numV :=
  (List.finRange G.numV).map (fun w =>
    match G.preds w with
    | none => [⟨w, true⟩]
    | some (u, v) => [⟨u, false⟩, ⟨v, false⟩, ⟨w, true⟩]) ++
  [[⟨G.sink, false⟩]] ++
  hints.map (fun p => [⟨p.1, true⟩, ⟨p.2, true⟩])

/-- Row-start offset for the height-`h` pyramid DAG (row `0` has `h + 1` sources,
row `r` has `h + 1 - r` vertices, row `h` has the unique apex/sink). -/
def pyrRowOffset (h : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => pyrRowOffset h r + (h + 1 - r)

/-- Total number of vertices in the height-`h` pyramid `P_h` (`(h + 1) * (h + 2) / 2`). -/
def pyramidNumV (h : Nat) : Nat :=
  pyrRowOffset h (h + 1)

/-- Exact closed form `2 * pyramidNumV h = (h + 1) * (h + 2)`. -/
theorem two_mul_pyramidNumV (h : Nat) : 2 * pyramidNumV h = (h + 1) * (h + 2) := by
  have haux : ∀ r, r ≤ h + 1 → 2 * pyrRowOffset h r = r * (2 * h + 3 - r) := by
    intro r
    induction r with
    | zero => intro _; simp [pyrRowOffset]
    | succ r ih =>
        intro hr
        have h1 := ih (by omega)
        simp only [pyrRowOffset]
        have hstep : (r + 1) * (2 * h + 3 - (r + 1)) =
            r * (2 * h + 3 - r) + 2 * (h + 1 - r) := by
          have ha : 2 * h + 3 - r = (2 * h + 3 - (r + 1)) + 1 := by omega
          have hb : 2 * h + 3 - (r + 1) = 2 * (h + 1 - r) + r := by omega
          rw [ha, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul, hb]
          omega
        omega
  have hdone := haux (h + 1) (Nat.le_refl _)
  simpa [pyramidNumV, Nat.add_assoc, show 2 * h + 3 - (h + 1) = h + 2 by omega] using hdone

private theorem pyrRowOffset_mono (h : Nat) {r₁ r₂ : Nat} (h12 : r₁ ≤ r₂) :
    pyrRowOffset h r₁ ≤ pyrRowOffset h r₂ := by
  induction h12 with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
      simp only [pyrRowOffset]
      omega

/-- Flat vertex index `pyrIdx h r c : Fin (pyramidNumV h)` for pyramid row `r ≤ h`
and column `c ≤ h - r`. -/
def pyrIdx (h r c : Nat) (hr : r ≤ h) (hc : c ≤ h - r) : Fin (pyramidNumV h) :=
  ⟨pyrRowOffset h r + c, by
    have h1 : pyrRowOffset h r + c < pyrRowOffset h (r + 1) := by
      simp only [pyrRowOffset]; omega
    exact Nat.lt_of_lt_of_le h1 (pyrRowOffset_mono h (Nat.succ_le_of_lt (Nat.lt_succ_of_le hr)))⟩

/-- Decode a flat vertex index `k < pyramidNumV h` back into its `(row, col)` coordinates. -/
def pyrDecodeAux (h : Nat) : Nat → Nat → Nat × Nat
  | r, rem =>
      if r ≥ h then (h, 0)
      else if rem < h + 1 - r then (r, rem)
      else pyrDecodeAux h (r + 1) (rem - (h + 1 - r))
  termination_by r _ => h - r

/-- Decode `(row, col)` of vertex `v : Fin (pyramidNumV h)`. -/
def pyrDecode (h : Nat) (v : Fin (pyramidNumV h)) : Nat × Nat :=
  pyrDecodeAux h 0 v.val

private theorem pyrDecodeAux_spec (h : Nat) (r rem : Nat) (hr : r ≤ h)
    (hrem : rem < pyramidNumV h - pyrRowOffset h r) :
    let rc := pyrDecodeAux h r rem
    rc.1 ≤ h ∧ rc.2 ≤ h - rc.1 ∧ pyrRowOffset h rc.1 + rc.2 = pyrRowOffset h r + rem := by
  unfold pyrDecodeAux
  by_cases hge : r ≥ h
  · have heq : r = h := by omega
    subst heq
    have hrem0 : rem = 0 := by
      simp only [pyramidNumV, pyrRowOffset] at hrem
      omega
    simp [hrem0]
  · simp only [hge, ↓reduceIte]
    by_cases hlt : rem < h + 1 - r
    · simp only [hlt, ↓reduceIte]
      exact ⟨hr, by omega, trivial⟩
    · simp only [hlt, ↓reduceIte]
      have hr1 : r + 1 ≤ h := by omega
      have hrem1 : rem - (h + 1 - r) < pyramidNumV h - pyrRowOffset h (r + 1) := by
        simp only [pyrRowOffset]; omega
      have ih := pyrDecodeAux_spec h (r + 1) (rem - (h + 1 - r)) hr1 hrem1
      refine ⟨ih.1, ih.2.1, ?_⟩
      rw [ih.2.2]
      simp only [pyrRowOffset]
      omega
  termination_by h - r

/-- Decoding `v` yields valid pyramid coordinates `(r, c)` with `pyrIdx h r c = v`. -/
theorem pyrDecode_spec (h : Nat) (v : Fin (pyramidNumV h)) :
    let rc := pyrDecode h v
    rc.1 ≤ h ∧ rc.2 ≤ h - rc.1 ∧ pyrRowOffset h rc.1 + rc.2 = v.val := by
  have h0 : v.val < pyramidNumV h - pyrRowOffset h 0 := by
    simp only [pyrRowOffset, Nat.sub_zero]; exact v.isLt
  simpa [pyrDecode, pyrRowOffset] using pyrDecodeAux_spec h 0 v.val (Nat.zero_le h) h0

/-- Coordinates uniquely determine the flat pyramid index. -/
theorem pyrIdx_eq_iff (h : Nat) {r₁ c₁ r₂ c₂ : Nat}
    (hr₁ : r₁ ≤ h) (hc₁ : c₁ ≤ h - r₁) (hr₂ : r₂ ≤ h) (hc₂ : c₂ ≤ h - r₂) :
    pyrIdx h r₁ c₁ hr₁ hc₁ = pyrIdx h r₂ c₂ hr₂ hc₂ ↔ r₁ = r₂ ∧ c₁ = c₂ := by
  constructor
  · intro heq
    have hv := congrArg Fin.val heq
    dsimp only [pyrIdx] at hv
    rcases Nat.lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exfalso
      have h1 : pyrRowOffset h r₁ + c₁ < pyrRowOffset h (r₁ + 1) := by simp [pyrRowOffset]; omega
      have h2 : pyrRowOffset h (r₁ + 1) ≤ pyrRowOffset h r₂ := pyrRowOffset_mono h hlt
      omega
    · exact ⟨rfl, by omega⟩
    · exfalso
      have h1 : pyrRowOffset h r₂ + c₂ < pyrRowOffset h (r₂ + 1) := by simp [pyrRowOffset]; omega
      have h2 : pyrRowOffset h (r₂ + 1) ≤ pyrRowOffset h r₁ := pyrRowOffset_mono h hgt
      omega
  · rintro ⟨rfl, rfl⟩; rfl

/-- `pyrDecode h (pyrIdx h r c _ _) = (r, c)`. -/
theorem pyrDecode_pyrIdx (h r c : Nat) (hr : r ≤ h) (hc : c ≤ h - r) :
    pyrDecode h (pyrIdx h r c hr hc) = (r, c) := by
  have hsp := pyrDecode_spec h (pyrIdx h r c hr hc)
  have heq : pyrIdx h (pyrDecode h (pyrIdx h r c hr hc)).1
      (pyrDecode h (pyrIdx h r c hr hc)).2 hsp.1 hsp.2.1 = pyrIdx h r c hr hc := by
    apply Fin.ext; exact hsp.2.2
  have hpair := (pyrIdx_eq_iff h hsp.1 hsp.2.1 hr hc).mp heq
  exact Prod.ext hpair.1 hpair.2

/-- The height-`h` pyramid `PebDAG`: row `0` are sources, `(r + 1, c)` has predecessors
`(r, c)` and `(r, c + 1)`, and apex `(h, 0)` is the sink. -/
def pyramidDAG (h : Nat) : PebDAG where
  numV := pyramidNumV h
  preds := fun w =>
    if hpos : 0 < (pyrDecode h w).1 then
      let hsp := pyrDecode_spec h w
      some (pyrIdx h ((pyrDecode h w).1 - 1) (pyrDecode h w).2 (by omega) (by omega),
            pyrIdx h ((pyrDecode h w).1 - 1) ((pyrDecode h w).2 + 1) (by omega) (by omega))
    else none
  acyclic := by
    intro w u v hp
    dsimp only at hp
    split_ifs at hp with hpos
    · cases hp
      have hsp := pyrDecode_spec h w
      have h1 : pyrRowOffset h ((pyrDecode h w).1 - 1) + (pyrDecode h w).2 <
          pyrRowOffset h ((pyrDecode h w).1 - 1 + 1) := by
        simp only [pyrRowOffset]; omega
      have h2 : pyrRowOffset h ((pyrDecode h w).1 - 1) + ((pyrDecode h w).2 + 1) <
          pyrRowOffset h ((pyrDecode h w).1 - 1 + 1) := by
        simp only [pyrRowOffset]; omega
      have hsub : (pyrDecode h w).1 - 1 + 1 = (pyrDecode h w).1 := by omega
      rw [hsub] at h1 h2
      dsimp only [pyrIdx]
      omega
  sink := pyrIdx h h 0 (Nat.le_refl h) (by omega)

/-- Adjacent sibling pairs `(r, c)` and `(r, c + 1)` across all internal layers `1 ≤ r < h`
of the pyramid `P_h`. -/
def pyramidHints (h : Nat) : List (Fin (pyramidNumV h) × Fin (pyramidNumV h)) :=
  (List.range h).flatMap (fun r =>
    if hr : 1 ≤ r then
      (List.range (h - r)).map (fun c =>
        if hc : c < h - r then
          (pyrIdx h r c (by omega) (by omega), pyrIdx h r (c + 1) (by omega) (by omega))
        else (pyrIdx h h 0 (Nat.le_refl h) (by omega), pyrIdx h h 0 (Nat.le_refl h) (by omega)))
    else [])

/-- Predecessor lookup for `pyramidDAG h` at flat index `pyrIdx h r c`. -/
theorem pyramidDAG_preds_pyrIdx (h r c : Nat) (hr : r ≤ h) (hc : c ≤ h - r) :
    (pyramidDAG h).preds (pyrIdx h r c hr hc) =
      if hpos : 0 < r then
        some (pyrIdx h (r - 1) c (by omega) (by omega),
              pyrIdx h (r - 1) (c + 1) (by omega) (by omega))
      else none := by
  dsimp only [pyramidDAG]
  have hdec := pyrDecode_pyrIdx h r c hr hc
  have h1 : (pyrDecode h (pyrIdx h r c hr hc)).1 = r := congrArg Prod.fst hdec
  have h2 : (pyrDecode h (pyrIdx h r c hr hc)).2 = c := congrArg Prod.snd hdec
  by_cases hpos : 0 < r
  · have hpos' : 0 < (pyrDecode h (pyrIdx h r c hr hc)).1 := by rw [h1]; exact hpos
    simp only [hpos, hpos', ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
    exact ⟨Fin.ext (congrArg₂ (fun a b => pyrRowOffset h (a - 1) + b) h1 h2),
      Fin.ext (congrArg₂ (fun a b => pyrRowOffset h (a - 1) + (b + 1)) h1 h2)⟩
  · have hpos' : ¬ 0 < (pyrDecode h (pyrIdx h r c hr hc)).1 := by rw [h1]; exact hpos
    simp only [hpos, hpos', ↓reduceDIte]

private theorem reach_measure_lt {G : PebDAG} (f : Fin G.numV → Nat)
    (hf : ∀ x y, G.HasEdge x y → f x < f y) {u w : Fin G.numV} (hrc : G.Reach u w) :
    u = w ∨ f u < f w := by
  induction hrc with
  | refl _ => exact Or.inl rfl
  | step e _ ih =>
      have h1 := hf _ _ e
      rcases ih with rfl | hlt
      · exact Or.inr h1
      · exact Or.inr (Nat.lt_trans h1 hlt)

private theorem pyr_reach_row_le (h : Nat) {u w : Fin (pyramidNumV h)}
    (hrc : (pyramidDAG h).Reach u w) : u = w ∨ (pyrDecode h u).1 < (pyrDecode h w).1 := by
  refine reach_measure_lt (G := pyramidDAG h) (fun x => (pyrDecode h x).1) ?_ hrc
  intro x y ⟨p₁, p₂, hpr, hor⟩
  dsimp only [pyramidDAG] at hpr
  split_ifs at hpr with hpos
  · cases hpr
    rcases hor with rfl | rfl <;> rw [pyrDecode_pyrIdx] <;> omega

/-- Every pair in `pyramidHints h` is a genuine incomparable sibling pair of `pyramidDAG h`. -/
theorem pyramidHints_valid (h : Nat) :
    ∀ p ∈ pyramidHints h, (pyramidDAG h).IsSibling p.1 p.2 := by
  intro p hp
  dsimp only [pyramidHints] at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨r, hr_mem, hp⟩ := hp
  have hr_lt : r < h := List.mem_range.mp hr_mem
  split_ifs at hp with hr1
  · rw [List.mem_map] at hp
    obtain ⟨c, hc_mem, rfl⟩ := hp
    have hc_lt : c < h - r := List.mem_range.mp hc_mem
    simp only [hc_lt, ↓reduceDIte]
    have hne : pyrIdx h r c (by omega) (by omega) ≠ pyrIdx h r (c + 1) (by omega) (by omega) := by
      intro heq
      have h := (pyrIdx_eq_iff h (by omega) (by omega) (by omega) (by omega)).mp heq
      omega
    have hpos : 0 < r := by omega
    refine ⟨hne, ?_, ?_, ?_⟩
    · refine ⟨pyrIdx h (r - 1) (c + 1) (by omega) (by omega), ?_, ?_⟩
      · refine ⟨pyrIdx h (r - 1) c (by omega) (by omega),
          pyrIdx h (r - 1) (c + 1) (by omega) (by omega), ?_, Or.inr rfl⟩
        rw [pyramidDAG_preds_pyrIdx]
        simp only [hpos, ↓reduceDIte]
        rfl
      · refine ⟨pyrIdx h (r - 1) (c + 1) (by omega) (by omega),
          pyrIdx h (r - 1) (c + 2) (by omega) (by omega), ?_, Or.inl rfl⟩
        rw [pyramidDAG_preds_pyrIdx]
        simp only [hpos, ↓reduceDIte]
        rfl
    · intro hrc
      rcases pyr_reach_row_le h hrc with heq | hlt
      · exact hne heq
      · rw [pyrDecode_pyrIdx, pyrDecode_pyrIdx] at hlt; omega
    · intro hrc
      rcases pyr_reach_row_le h hrc with heq | hlt
      · exact hne heq.symm
      · rw [pyrDecode_pyrIdx, pyrDecode_pyrIdx] at hlt; omega
  · cases hp

/-- The `PebHint(P_h) ◦ OR` formula on `2 * pyramidNumV h` variables. -/
def pyramidPebHintOR (h : Nat) : CNF (2 * pyramidNumV h) :=
  composeOR (pebHintCNF (pyramidDAG h) (pyramidHints h))

/-! ### Ground-Truth 6-Step & 8-Step Local `MaxRes` Gadgets (Lifted via `mapMaxResDeriv`) -/

/-- Helper to construct a concrete `MaxResStep` when both antecedents appear in `F` and
the target multiset is definitionally `maxResOutputs ... ++ removeFirst c₂ (removeFirst c₁ F)`. -/
private def mkConcreteStep {n : Nat} (v : Fin n) (c₁ c₂ : Clause n) (F : CNF n)
    (hnt₁ : IsTautClause c₁ = false) (hnt₂ : IsTautClause c₂ = false)
    (hp : ⟨v, true⟩ ∈ c₁) (hn : ⟨v, false⟩ ∈ c₂)
    (hm₁ : c₁ ∈ F) (hm₂ : c₂ ∈ removeFirst c₁ F) :
    MaxResStep F
      (maxResOutputs v (clauseWithoutVar v c₁) (clauseWithoutVar v c₂) ++
        removeFirst c₂ (removeFirst c₁ F)) where
  pivot := v
  c₁ := c₁
  c₂ := c₂
  nontaut₁ := hnt₁
  nontaut₂ := hnt₂
  pos_mem := hp
  neg_mem := hn
  c₁_mem := hm₁
  c₂_mem := hm₂
  next_perm := List.Perm.refl _

/-- Helper: execute a scripted list of `(pivot, c₁, c₂)` `MaxRes` steps on concrete finite `Fin k`,
verifying every side condition by `decide`. -/
private def runMaxResScript {k : Nat} :
    (F : CNF k) → (script : List (Fin k × Clause k × Clause k)) →
    Option (Sigma fun F' : CNF k => MaxResDeriv F F')
  | F, [] => some ⟨F, .refl F⟩
  | F, (v, c₁, c₂) :: rest =>
      if h : IsTautClause c₁ = false ∧ IsTautClause c₂ = false ∧
          ⟨v, true⟩ ∈ c₁ ∧ ⟨v, false⟩ ∈ c₂ ∧
          c₁ ∈ F ∧ c₂ ∈ removeFirst c₁ F then
        let st := mkConcreteStep v c₁ c₂ F h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
        match runMaxResScript _ rest with
        | none => none
        | some ⟨F', d⟩ => some ⟨F', .step st d⟩
      else none

private theorem runMaxResScript_size {k : Nat} (F : CNF k)
    (script : List (Fin k × Clause k × Clause k)) (F' : CNF k) (d : MaxResDeriv F F')
    (h : runMaxResScript F script = some ⟨F', d⟩) : d.size = script.length := by
  induction script generalizing F F' with
  | nil =>
      simp only [runMaxResScript, Option.some.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, hd⟩ := h
      cases eq_of_heq hd; rfl
  | cons p rest ih =>
      rcases p with ⟨v, c₁, c₂⟩
      dsimp only [runMaxResScript] at h
      split_ifs at h with hcond
      · cases hr : runMaxResScript _ rest with
        | none => rw [hr] at h; cases h
        | some res =>
            rw [hr] at h
            simp only [Option.some.injEq, Sigma.mk.injEq] at h
            obtain ⟨rfl, hd⟩ := h
            cases eq_of_heq hd
            simp only [MaxResDeriv.size, List.length_cons, ih _ _ res.2 hr]
            omega

private def g6v (i : Nat) (hi : i < 6) : Fin 6 := ⟨i, hi⟩
private def g8v (i : Nat) (hi : i < 8) : Fin 8 := ⟨i, hi⟩

/-- Base 6-variable internal gadget (`u₁=0, u₂=1, v₁=2, v₂=3, s₁=4, s₂=5`) for Shape 0
(`C_u = [u₁, u₂]`, leftmost vertex in a pyramid row): derives `[s₁, s₂]` in `6` `MaxRes` steps. -/
private def gadget6Shape0Input : CNF 6 :=
  let u1 := g6v 0 (by decide); let u2 := g6v 1 (by decide)
  let v1 := g6v 2 (by decide); let v2 := g6v 3 (by decide)
  let s1 := g6v 4 (by decide); let s2 := g6v 5 (by decide)
  [[⟨u1, true⟩, ⟨u2, true⟩],
   [⟨v1, true⟩, ⟨v2, true⟩],
   [⟨u1, false⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
   [⟨u1, false⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
   [⟨u2, false⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
   [⟨u2, false⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]]

private def gadget6Shape0Script : List (Fin 6 × Clause 6 × Clause 6) :=
  let u1 := g6v 0 (by decide); let u2 := g6v 1 (by decide)
  let v1 := g6v 2 (by decide); let v2 := g6v 3 (by decide)
  let s1 := g6v 4 (by decide); let s2 := g6v 5 (by decide)
  [(u1, [⟨u1, true⟩, ⟨u2, true⟩], [⟨u1, false⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (u2, [⟨u2, true⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
        [⟨u2, false⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (u1, [⟨u1, true⟩, ⟨u2, true⟩, ⟨v1, true⟩],
        [⟨u1, false⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (u2, [⟨u2, true⟩, ⟨v1, true⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
        [⟨u2, false⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (v2, [⟨v1, true⟩, ⟨v2, true⟩], [⟨v1, true⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (v1, [⟨v1, true⟩, ⟨s1, true⟩, ⟨s2, true⟩], [⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩])]

/-- Base 6-variable internal gadget for Shape 1 (`C_u = [s₁, s₂, u₂, u₁]`): derives `[s₁, s₂]`
in `6` `MaxRes` steps. -/
private def gadget6Shape1Input : CNF 6 :=
  let u1 := g6v 0 (by decide); let u2 := g6v 1 (by decide)
  let v1 := g6v 2 (by decide); let v2 := g6v 3 (by decide)
  let s1 := g6v 4 (by decide); let s2 := g6v 5 (by decide)
  [[⟨s1, true⟩, ⟨s2, true⟩, ⟨u2, true⟩, ⟨u1, true⟩],
   [⟨v1, true⟩, ⟨v2, true⟩],
   [⟨u1, false⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
   [⟨u1, false⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
   [⟨u2, false⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
   [⟨u2, false⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]]

private def gadget6Shape1Script : List (Fin 6 × Clause 6 × Clause 6) :=
  let u1 := g6v 0 (by decide); let u2 := g6v 1 (by decide)
  let v1 := g6v 2 (by decide); let v2 := g6v 3 (by decide)
  let s1 := g6v 4 (by decide); let s2 := g6v 5 (by decide)
  [(u1, [⟨s1, true⟩, ⟨s2, true⟩, ⟨u2, true⟩, ⟨u1, true⟩],
        [⟨u1, false⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (u2, [⟨u2, true⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
        [⟨u2, false⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (u1, [⟨u1, true⟩, ⟨s1, true⟩, ⟨s2, true⟩, ⟨u2, true⟩, ⟨v1, true⟩],
        [⟨u1, false⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (u2, [⟨u2, true⟩, ⟨v1, true⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
        [⟨u2, false⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (v2, [⟨v1, true⟩, ⟨v2, true⟩], [⟨v1, true⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (v1, [⟨v1, true⟩, ⟨s1, true⟩, ⟨s2, true⟩], [⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩])]

/-- Base 8-variable internal+sibling gadget for Shape 0 (`C_u = [u₁, u₂]`): derives both
`[s₁, s₂]` and the sibling handoff `[t₁, t₂, v₂, v₁]` in `8` `MaxRes` steps. -/
private def gadget8Shape0Input : CNF 8 :=
  let u1 := g8v 0 (by decide); let u2 := g8v 1 (by decide)
  let v1 := g8v 2 (by decide); let v2 := g8v 3 (by decide)
  let s1 := g8v 4 (by decide); let s2 := g8v 5 (by decide)
  let t1 := g8v 6 (by decide); let t2 := g8v 7 (by decide)
  [[⟨u1, true⟩, ⟨u2, true⟩],
   [⟨v1, true⟩, ⟨v2, true⟩],
   [⟨u1, false⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
   [⟨u1, false⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
   [⟨u2, false⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
   [⟨u2, false⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
   [⟨s1, true⟩, ⟨s2, true⟩, ⟨t1, true⟩, ⟨t2, true⟩]]

private def gadget8Shape0Script : List (Fin 8 × Clause 8 × Clause 8) :=
  let u1 := g8v 0 (by decide); let u2 := g8v 1 (by decide)
  let v1 := g8v 2 (by decide); let v2 := g8v 3 (by decide)
  let s1 := g8v 4 (by decide); let s2 := g8v 5 (by decide)
  let t1 := g8v 6 (by decide); let t2 := g8v 7 (by decide)
  [(u1, [⟨u1, true⟩, ⟨u2, true⟩], [⟨u1, false⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (u2, [⟨u2, true⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
        [⟨u2, false⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (u1, [⟨u1, true⟩, ⟨u2, true⟩, ⟨v1, true⟩],
        [⟨u1, false⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (u2, [⟨u2, true⟩, ⟨v1, true⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
        [⟨u2, false⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (v2, [⟨v1, true⟩, ⟨v2, true⟩], [⟨v1, true⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (v1, [⟨v1, true⟩, ⟨s1, true⟩, ⟨s2, true⟩], [⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (s2, [⟨s1, true⟩, ⟨s2, true⟩, ⟨t1, true⟩, ⟨t2, true⟩],
        [⟨v2, true⟩, ⟨v1, true⟩, ⟨s1, true⟩, ⟨s2, false⟩]),
   (s1, [⟨t1, true⟩, ⟨t2, true⟩, ⟨v2, true⟩, ⟨v1, true⟩, ⟨s1, true⟩],
        [⟨v2, true⟩, ⟨v1, true⟩, ⟨s1, false⟩])]

/-- Base 8-variable internal+sibling gadget for Shape 1 (`C_u = [s₁, s₂, u₂, u₁]`): derives both
`[s₁, s₂]` and the sibling handoff `[t₁, t₂, v₂, v₁]` in `8` `MaxRes` steps. -/
private def gadget8Shape1Input : CNF 8 :=
  let u1 := g8v 0 (by decide); let u2 := g8v 1 (by decide)
  let v1 := g8v 2 (by decide); let v2 := g8v 3 (by decide)
  let s1 := g8v 4 (by decide); let s2 := g8v 5 (by decide)
  let t1 := g8v 6 (by decide); let t2 := g8v 7 (by decide)
  [[⟨s1, true⟩, ⟨s2, true⟩, ⟨u2, true⟩, ⟨u1, true⟩],
   [⟨v1, true⟩, ⟨v2, true⟩],
   [⟨u1, false⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
   [⟨u1, false⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
   [⟨u2, false⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
   [⟨u2, false⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
   [⟨s1, true⟩, ⟨s2, true⟩, ⟨t1, true⟩, ⟨t2, true⟩]]

private def gadget8Shape1Script : List (Fin 8 × Clause 8 × Clause 8) :=
  let u1 := g8v 0 (by decide); let u2 := g8v 1 (by decide)
  let v1 := g8v 2 (by decide); let v2 := g8v 3 (by decide)
  let s1 := g8v 4 (by decide); let s2 := g8v 5 (by decide)
  let t1 := g8v 6 (by decide); let t2 := g8v 7 (by decide)
  [(u1, [⟨s1, true⟩, ⟨s2, true⟩, ⟨u2, true⟩, ⟨u1, true⟩],
        [⟨u1, false⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (u2, [⟨u2, true⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
        [⟨u2, false⟩, ⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (u1, [⟨u1, true⟩, ⟨s1, true⟩, ⟨s2, true⟩, ⟨u2, true⟩, ⟨v1, true⟩],
        [⟨u1, false⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (u2, [⟨u2, true⟩, ⟨v1, true⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩],
        [⟨u2, false⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (v2, [⟨v1, true⟩, ⟨v2, true⟩], [⟨v1, true⟩, ⟨v2, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (v1, [⟨v1, true⟩, ⟨s1, true⟩, ⟨s2, true⟩], [⟨v1, false⟩, ⟨s1, true⟩, ⟨s2, true⟩]),
   (s2, [⟨s1, true⟩, ⟨s2, true⟩, ⟨t1, true⟩, ⟨t2, true⟩],
        [⟨v2, true⟩, ⟨v1, true⟩, ⟨s1, true⟩, ⟨s2, false⟩]),
   (s1, [⟨t1, true⟩, ⟨t2, true⟩, ⟨v2, true⟩, ⟨v1, true⟩, ⟨s1, true⟩],
        [⟨v2, true⟩, ⟨v1, true⟩, ⟨s1, false⟩])]

/-- Kernel-checked `6`-step `MaxRes` derivation for Shape 0 (`C_u = [u₁, u₂]`, no sibling). -/
private theorem gadget6Shape0_ok :
    ∃ F' : CNF 6, ∃ d : MaxResDeriv gadget6Shape0Input F',
      d.size = 6 ∧ [⟨g6v 4 (by decide), true⟩, ⟨g6v 5 (by decide), true⟩] ∈ F' := by
  have hok :
      (match runMaxResScript gadget6Shape0Input gadget6Shape0Script with
       | none => false
       | some ⟨F', _⟩ => decide ([⟨g6v 4 (by decide), true⟩, ⟨g6v 5 (by decide), true⟩] ∈ F')) = true := by
    decide
  cases hr : runMaxResScript gadget6Shape0Input gadget6Shape0Script with
  | none => rw [hr] at hok; cases hok
  | some res =>
      rw [hr] at hok
      exact ⟨res.1, res.2, runMaxResScript_size _ _ _ _ hr, of_decide_eq_true hok⟩

/-- Kernel-checked `6`-step `MaxRes` derivation for Shape 1 (`C_u = [s₁, s₂, u₂, u₁]`, no sibling). -/
private theorem gadget6Shape1_ok :
    ∃ F' : CNF 6, ∃ d : MaxResDeriv gadget6Shape1Input F',
      d.size = 6 ∧ [⟨g6v 4 (by decide), true⟩, ⟨g6v 5 (by decide), true⟩] ∈ F' := by
  have hok :
      (match runMaxResScript gadget6Shape1Input gadget6Shape1Script with
       | none => false
       | some ⟨F', _⟩ => decide ([⟨g6v 4 (by decide), true⟩, ⟨g6v 5 (by decide), true⟩] ∈ F')) = true := by
    decide
  cases hr : runMaxResScript gadget6Shape1Input gadget6Shape1Script with
  | none => rw [hr] at hok; cases hok
  | some res =>
      rw [hr] at hok
      exact ⟨res.1, res.2, runMaxResScript_size _ _ _ _ hr, of_decide_eq_true hok⟩

/-- Kernel-checked `8`-step `MaxRes` derivation for Shape 0 with sibling handoff. -/
private theorem gadget8Shape0_ok :
    ∃ F' : CNF 8, ∃ d : MaxResDeriv gadget8Shape0Input F',
      d.size = 8 ∧
      let cS : Clause 8 := [⟨g8v 4 (by decide), true⟩, ⟨g8v 5 (by decide), true⟩]
      let cNext : Clause 8 :=
        [⟨g8v 6 (by decide), true⟩, ⟨g8v 7 (by decide), true⟩,
         ⟨g8v 3 (by decide), true⟩, ⟨g8v 2 (by decide), true⟩]
      cS ∈ F' ∧ cNext ∈ removeFirst cS F' := by
  let cS : Clause 8 := [⟨g8v 4 (by decide), true⟩, ⟨g8v 5 (by decide), true⟩]
  let cNext : Clause 8 :=
    [⟨g8v 6 (by decide), true⟩, ⟨g8v 7 (by decide), true⟩,
     ⟨g8v 3 (by decide), true⟩, ⟨g8v 2 (by decide), true⟩]
  have hok :
      (match runMaxResScript gadget8Shape0Input gadget8Shape0Script with
       | none => false
       | some ⟨F', _⟩ => decide (cS ∈ F' ∧ cNext ∈ removeFirst cS F')) = true := by
    decide
  cases hr : runMaxResScript gadget8Shape0Input gadget8Shape0Script with
  | none => rw [hr] at hok; cases hok
  | some res =>
      rw [hr] at hok
      have hpair := of_decide_eq_true hok
      exact ⟨res.1, res.2, runMaxResScript_size _ _ _ _ hr, hpair.1, hpair.2⟩

/-- Kernel-checked `8`-step `MaxRes` derivation for Shape 1 with sibling handoff. -/
private theorem gadget8Shape1_ok :
    ∃ F' : CNF 8, ∃ d : MaxResDeriv gadget8Shape1Input F',
      d.size = 8 ∧
      let cS : Clause 8 := [⟨g8v 4 (by decide), true⟩, ⟨g8v 5 (by decide), true⟩]
      let cNext : Clause 8 :=
        [⟨g8v 6 (by decide), true⟩, ⟨g8v 7 (by decide), true⟩,
         ⟨g8v 3 (by decide), true⟩, ⟨g8v 2 (by decide), true⟩]
      cS ∈ F' ∧ cNext ∈ removeFirst cS F' := by
  let cS : Clause 8 := [⟨g8v 4 (by decide), true⟩, ⟨g8v 5 (by decide), true⟩]
  let cNext : Clause 8 :=
    [⟨g8v 6 (by decide), true⟩, ⟨g8v 7 (by decide), true⟩,
     ⟨g8v 3 (by decide), true⟩, ⟨g8v 2 (by decide), true⟩]
  have hok :
      (match runMaxResScript gadget8Shape1Input gadget8Shape1Script with
       | none => false
       | some ⟨F', _⟩ => decide (cS ∈ F' ∧ cNext ∈ removeFirst cS F')) = true := by
    decide
  cases hr : runMaxResScript gadget8Shape1Input gadget8Shape1Script with
  | none => rw [hr] at hok; cases hok
  | some res =>
      rw [hr] at hok
      have hpair := of_decide_eq_true hok
      exact ⟨res.1, res.2, runMaxResScript_size _ _ _ _ hr, hpair.1, hpair.2⟩

/-- Kernel-checked `2`-step `MaxRes` sink refutation from `[z₁ ∨ z₂, ¬z₁, ¬z₂]` to `[]`. -/
private theorem sinkGadget2_ok :
    let z1 : Fin 2 := ⟨0, by decide⟩
    let z2 : Fin 2 := ⟨1, by decide⟩
    let F0 : CNF 2 := [[⟨z1, true⟩, ⟨z2, true⟩], [⟨z1, false⟩], [⟨z2, false⟩]]
    ∃ F' : CNF 2, ∃ d : MaxResDeriv F0 F', d.size = 2 ∧ ([] : Clause 2) ∈ F' := by
  let z1 : Fin 2 := ⟨0, by decide⟩
  let z2 : Fin 2 := ⟨1, by decide⟩
  let F0 : CNF 2 := [[⟨z1, true⟩, ⟨z2, true⟩], [⟨z1, false⟩], [⟨z2, false⟩]]
  let scr : List (Fin 2 × Clause 2 × Clause 2) :=
    [(z1, [⟨z1, true⟩, ⟨z2, true⟩], [⟨z1, false⟩]),
     (z2, [⟨z2, true⟩], [⟨z2, false⟩])]
  have hok :
      (match runMaxResScript F0 scr with
       | none => false
       | some ⟨F', _⟩ => decide (([] : Clause 2) ∈ F')) = true := by
    decide
  cases hr : runMaxResScript F0 scr with
  | none => rw [hr] at hok; cases hok
  | some res =>
      rw [hr] at hok
      exact ⟨res.1, res.2, runMaxResScript_size _ _ _ _ hr, of_decide_eq_true hok⟩

/-- Positive pair clause `v₀ ∨ v₁` for vertex `v` in `F ◦ OR`. -/
def orPosPair {m : Nat} (v : Fin m) : Clause (2 * m) :=
  [⟨orVar0 v, true⟩, ⟨orVar1 v, true⟩]

/-- Handoff clause `s₀ ∨ s₁ ∨ u₁ ∨ u₀` passed between adjacent sibling steps in `MaxRes`. -/
def orHandoffClause {m : Nat} (u s : Fin m) : Clause (2 * m) :=
  [⟨orVar0 s, true⟩, ⟨orVar1 s, true⟩, ⟨orVar1 u, true⟩, ⟨orVar0 u, true⟩]

/-- The 4 `OR`-expanded implication clauses for internal node `s` with predecessors `(u, v)`. -/
def orInternalAxioms {m : Nat} (u v s : Fin m) : CNF (2 * m) :=
  [[⟨orVar0 u, false⟩, ⟨orVar0 v, false⟩, ⟨orVar0 s, true⟩, ⟨orVar1 s, true⟩],
   [⟨orVar0 u, false⟩, ⟨orVar1 v, false⟩, ⟨orVar0 s, true⟩, ⟨orVar1 s, true⟩],
   [⟨orVar1 u, false⟩, ⟨orVar0 v, false⟩, ⟨orVar0 s, true⟩, ⟨orVar1 s, true⟩],
   [⟨orVar1 u, false⟩, ⟨orVar1 v, false⟩, ⟨orVar0 s, true⟩, ⟨orVar1 s, true⟩]]

/-- `OR`-expanded sibling hint clause `s₀ ∨ s₁ ∨ t₀ ∨ t₁`. -/
def orHintClause {m : Nat} (s t : Fin m) : Clause (2 * m) :=
  [⟨orVar0 s, true⟩, ⟨orVar1 s, true⟩, ⟨orVar0 t, true⟩, ⟨orVar1 t, true⟩]

private theorem clauseComposeOR_internal {m : Nat} (u v s : Fin m) :
    clauseComposeOR [⟨u, false⟩, ⟨v, false⟩, ⟨s, true⟩] = orInternalAxioms u v s := rfl

private theorem clauseComposeOR_source {m : Nat} (v : Fin m) :
    clauseComposeOR [⟨v, true⟩] = [orPosPair v] := rfl

private theorem clauseComposeOR_sink {m : Nat} (z : Fin m) :
    clauseComposeOR [⟨z, false⟩] = [[⟨orVar0 z, false⟩], [⟨orVar1 z, false⟩]] := rfl

private theorem clauseComposeOR_hint {m : Nat} (s t : Fin m) :
    clauseComposeOR [⟨s, true⟩, ⟨t, true⟩] = [orHintClause s t] := rfl

private def embed6 {m : Nat} (u v s : Fin m) : Fin 6 → Fin (2 * m)
  | ⟨0, _⟩ => orVar0 u
  | ⟨1, _⟩ => orVar1 u
  | ⟨2, _⟩ => orVar0 v
  | ⟨3, _⟩ => orVar1 v
  | ⟨4, _⟩ => orVar0 s
  | ⟨5, _⟩ => orVar1 s

private theorem embed6_inj {m : Nat} {u v s : Fin m} (huv : u ≠ v) (hus : u ≠ s) (hvs : v ≠ s) :
    Function.Injective (embed6 u v s) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  have hval := congrArg Fin.val heq
  have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hus' : u.val ≠ s.val := fun h => hus (Fin.ext h)
  have hvs' : v.val ≠ s.val := fun h => hvs (Fin.ext h)
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 =>
      simp only [embed6, orVar0, orVar1] at hval; omega

private def embed8 {m : Nat} (u v s t : Fin m) : Fin 8 → Fin (2 * m)
  | ⟨0, _⟩ => orVar0 u
  | ⟨1, _⟩ => orVar1 u
  | ⟨2, _⟩ => orVar0 v
  | ⟨3, _⟩ => orVar1 v
  | ⟨4, _⟩ => orVar0 s
  | ⟨5, _⟩ => orVar1 s
  | ⟨6, _⟩ => orVar0 t
  | ⟨7, _⟩ => orVar1 t

private theorem embed8_inj {m : Nat} {u v s t : Fin m}
    (huv : u ≠ v) (hus : u ≠ s) (hut : u ≠ t)
    (hvs : v ≠ s) (hvt : v ≠ t) (hst : s ≠ t) :
    Function.Injective (embed8 u v s t) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  have hval := congrArg Fin.val heq
  have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hus' : u.val ≠ s.val := fun h => hus (Fin.ext h)
  have hut' : u.val ≠ t.val := fun h => hut (Fin.ext h)
  have hvs' : v.val ≠ s.val := fun h => hvs (Fin.ext h)
  have hvt' : v.val ≠ t.val := fun h => hvt (Fin.ext h)
  have hst' : s.val ≠ t.val := fun h => hst (Fin.ext h)
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 =>
      simp only [embed8, orVar0, orVar1] at hval; omega

private def maxResDerivCast {n : Nat} {F₀ F₀' F₁ : CNF n} (h : F₀ = F₀')
    (d : MaxResDeriv F₀ F₁) : MaxResDeriv F₀' F₁ :=
  h ▸ d

private theorem maxResDerivCast_size {n : Nat} {F₀ F₀' F₁ : CNF n} (h : F₀ = F₀')
    (d : MaxResDeriv F₀ F₁) : (maxResDerivCast h d).size = d.size := by
  subst h; rfl

/-- Lifted 6-step `MaxRes` derivation (no right sibling) from either `orPosPair u` or
`orHandoffClause u s` plus `orPosPair v` and `orInternalAxioms u v s` to `orPosPair s`. -/
private theorem lifted_gadget6 {m : Nat} {u v s : Fin m}
    (huv : u ≠ v) (hus : u ≠ s) (hvs : v ≠ s) (useHandoff : Bool) :
    let cu := if useHandoff then orHandoffClause u s else orPosPair u
    ∃ F' junk : CNF (2 * m), F'.Perm (orPosPair s :: junk) ∧
      ∃ d : MaxResDeriv (cu :: orPosPair v :: orInternalAxioms u v s) F', d.size = 6 := by
  have hinj := embed6_inj huv hus hvs
  cases useHandoff with
  | false =>
      obtain ⟨F', d, hsz, hmem⟩ := gadget6Shape0_ok
      have hmap_in : mapCNF (embed6 u v s) gadget6Shape0Input =
          orPosPair u :: orPosPair v :: orInternalAxioms u v s := rfl
      let dLifted := mapMaxResDeriv hinj d
      have hszL : dLifted.size = 6 := by rw [mapMaxResDeriv_size, hsz]
      have hmemL : orPosPair s ∈ mapCNF (embed6 u v s) F' :=
        List.mem_map.mpr ⟨_, hmem, rfl⟩
      exact ⟨mapCNF (embed6 u v s) F', removeFirst (orPosPair s) (mapCNF (embed6 u v s) F'),
        perm_cons_removeFirst hmemL, maxResDerivCast hmap_in dLifted,
        by rw [maxResDerivCast_size, hszL]⟩
  | true =>
      obtain ⟨F', d, hsz, hmem⟩ := gadget6Shape1_ok
      have hmap_in : mapCNF (embed6 u v s) gadget6Shape1Input =
          orHandoffClause u s :: orPosPair v :: orInternalAxioms u v s := rfl
      let dLifted := mapMaxResDeriv hinj d
      have hszL : dLifted.size = 6 := by rw [mapMaxResDeriv_size, hsz]
      have hmemL : orPosPair s ∈ mapCNF (embed6 u v s) F' :=
        List.mem_map.mpr ⟨_, hmem, rfl⟩
      exact ⟨mapCNF (embed6 u v s) F', removeFirst (orPosPair s) (mapCNF (embed6 u v s) F'),
        perm_cons_removeFirst hmemL, maxResDerivCast hmap_in dLifted,
        by rw [maxResDerivCast_size, hszL]⟩

/-- Lifted 8-step `MaxRes` derivation (with right sibling `t` and hint `orHintClause s t`)
producing both `orPosPair s` and the sibling handoff `orHandoffClause v t`. -/
private theorem lifted_gadget8 {m : Nat} {u v s t : Fin m}
    (huv : u ≠ v) (hus : u ≠ s) (hut : u ≠ t)
    (hvs : v ≠ s) (hvt : v ≠ t) (hst : s ≠ t) (useHandoff : Bool) :
    let cu := if useHandoff then orHandoffClause u s else orPosPair u
    ∃ F' junk : CNF (2 * m), F'.Perm (orPosPair s :: orHandoffClause v t :: junk) ∧
      ∃ d : MaxResDeriv
        (cu :: orPosPair v :: orInternalAxioms u v s ++ [orHintClause s t]) F', d.size = 8 := by
  have hinj := embed8_inj huv hus hut hvs hvt hst
  cases useHandoff with
  | false =>
      obtain ⟨F', d, hsz, hmemS, hmemN⟩ := gadget8Shape0_ok
      have hmap_in : mapCNF (embed8 u v s t) gadget8Shape0Input =
          orPosPair u :: orPosPair v :: orInternalAxioms u v s ++ [orHintClause s t] := rfl
      let dLifted := mapMaxResDeriv hinj d
      have hszL : dLifted.size = 8 := by rw [mapMaxResDeriv_size, hsz]
      have hmemSL : orPosPair s ∈ mapCNF (embed8 u v s t) F' :=
        List.mem_map.mpr ⟨_, hmemS, rfl⟩
      have hmemNL : orHandoffClause v t ∈ removeFirst (orPosPair s) (mapCNF (embed8 u v s t) F') := by
        have hms : mapClause (embed8 u v s t) [⟨⟨4, by decide⟩, true⟩, ⟨⟨5, by decide⟩, true⟩] =
            orPosPair s := rfl
        rw [← hms, ← mapCNF_removeFirst hinj]
        exact List.mem_map.mpr ⟨_, hmemN, rfl⟩
      have hp : (mapCNF (embed8 u v s t) F').Perm
          (orPosPair s :: orHandoffClause v t ::
            removeFirst (orHandoffClause v t) (removeFirst (orPosPair s) (mapCNF (embed8 u v s t) F'))) :=
        (perm_cons_removeFirst hmemSL).trans (List.Perm.cons _ (perm_cons_removeFirst hmemNL))
      exact ⟨mapCNF (embed8 u v s t) F', _, hp, maxResDerivCast hmap_in dLifted,
        by rw [maxResDerivCast_size, hszL]⟩
  | true =>
      obtain ⟨F', d, hsz, hmemS, hmemN⟩ := gadget8Shape1_ok
      have hmap_in : mapCNF (embed8 u v s t) gadget8Shape1Input =
          orHandoffClause u s :: orPosPair v :: orInternalAxioms u v s ++ [orHintClause s t] := rfl
      let dLifted := mapMaxResDeriv hinj d
      have hszL : dLifted.size = 8 := by rw [mapMaxResDeriv_size, hsz]
      have hmemSL : orPosPair s ∈ mapCNF (embed8 u v s t) F' :=
        List.mem_map.mpr ⟨_, hmemS, rfl⟩
      have hmemNL : orHandoffClause v t ∈ removeFirst (orPosPair s) (mapCNF (embed8 u v s t) F') := by
        have hms : mapClause (embed8 u v s t) [⟨⟨4, by decide⟩, true⟩, ⟨⟨5, by decide⟩, true⟩] =
            orPosPair s := rfl
        rw [← hms, ← mapCNF_removeFirst hinj]
        exact List.mem_map.mpr ⟨_, hmemN, rfl⟩
      have hp : (mapCNF (embed8 u v s t) F').Perm
          (orPosPair s :: orHandoffClause v t ::
            removeFirst (orHandoffClause v t) (removeFirst (orPosPair s) (mapCNF (embed8 u v s t) F'))) :=
        (perm_cons_removeFirst hmemSL).trans (List.Perm.cons _ (perm_cons_removeFirst hmemNL))
      exact ⟨mapCNF (embed8 u v s t) F', _, hp, maxResDerivCast hmap_in dLifted,
        by rw [maxResDerivCast_size, hszL]⟩

/-- Lifted 2-step `MaxRes` sink refutation from `[orPosPair z, [¬z₀], [¬z₁]]` to `[]`. -/
private theorem lifted_sink2 {m : Nat} (z : Fin m) :
    ∃ F' : CNF (2 * m), ([] : Clause (2 * m)) ∈ F' ∧
      ∃ d : MaxResDeriv [orPosPair z, [⟨orVar0 z, false⟩], [⟨orVar1 z, false⟩]] F',
        d.size = 2 := by
  let f : Fin 2 → Fin (2 * m) := fun i => if i.val = 0 then orVar0 z else orVar1 z
  have hf : Function.Injective f := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hval := congrArg Fin.val heq
    match i, j with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 | 1, 0 => simp [f, orVar0, orVar1] at hval
  obtain ⟨F', d, hsz, hnil⟩ := sinkGadget2_ok
  have hmap_in : mapCNF f [[⟨⟨0, by decide⟩, true⟩, ⟨⟨1, by decide⟩, true⟩],
      [⟨⟨0, by decide⟩, false⟩], [⟨⟨1, by decide⟩, false⟩]] =
      [orPosPair z, [⟨orVar0 z, false⟩], [⟨orVar1 z, false⟩]] := rfl
  let dLifted := mapMaxResDeriv hf d
  have hszL : dLifted.size = 2 := by rw [mapMaxResDeriv_size, hsz]
  have hnilL : ([] : Clause (2 * m)) ∈ mapCNF f F' := List.mem_map.mpr ⟨[], hnil, rfl⟩
  exact ⟨mapCNF f F', hnilL, maxResDerivCast hmap_in dLifted,
    by rw [maxResDerivCast_size, hszL]⟩

/-- List of positive pair clauses `orPosPair (r, c)` for columns `c ∈ [start, start + len)`
in pyramid row `r`. -/
private def pyrPosSlice (h r : Nat) (hr : r ≤ h) : (start len : Nat) →
    start + len ≤ h + 1 - r → CNF (2 * pyramidNumV h)
  | _, 0, _ => []
  | start, len + 1, hle =>
      orPosPair (pyrIdx h r start hr (by omega)) :: pyrPosSlice h r hr (start + 1) len (by omega)

/-- Internal axioms + sibling hints for row `r + 1`, columns `c ∈ [start, start + len)`. -/
private def pyrRowWorkSlice (h r : Nat) (hr : r < h) : (start len : Nat) →
    start + len ≤ h - r → CNF (2 * pyramidNumV h)
  | _, 0, _ => []
  | start, len + 1, hle =>
      let u := pyrIdx h r start (by omega) (by omega)
      let v := pyrIdx h r (start + 1) (by omega) (by omega)
      let s := pyrIdx h (r + 1) start (by omega) (by omega)
      let tail := pyrRowWorkSlice h r hr (start + 1) len (by omega)
      if hlen : 0 < len then
        let t := pyrIdx h (r + 1) (start + 1) (by omega) (by omega)
        orInternalAxioms u v s ++ [orHintClause s t] ++ tail
      else
        orInternalAxioms u v s ++ tail

/-- Left-to-right `MaxRes` sweep across row `r + 1` of the pyramid `P_h` (using `≤ 8 * len`
weakening-free `MaxRes` steps). -/
private theorem pyr_row_sweep_aux (h r : Nat) (hr : r < h) :
    ∀ (len start : Nat) (hle : start + len ≤ h - r) (hlen : 0 < len) (useHandoff : Bool),
      let u0 := pyrIdx h r start (by omega) (by omega)
      let s0 := pyrIdx h (r + 1) start (by omega) (by omega)
      let cu := if useHandoff then orHandoffClause u0 s0 else orPosPair u0
      let init := cu :: pyrPosSlice h r (by omega) (start + 1) len (by omega) ++
        pyrRowWorkSlice h r hr start len hle
      ∃ F' junk : CNF (2 * pyramidNumV h),
        F'.Perm (pyrPosSlice h (r + 1) (by omega) start len (by omega) ++ junk) ∧
        ∃ d : MaxResDeriv init F', d.size ≤ 8 * len := by
  intro len
  induction len with
  | zero => intro _ _ hlen; omega
  | succ len ih =>
      intro start hle _ useHandoff
      let u := pyrIdx h r start (by omega) (by omega)
      let v := pyrIdx h r (start + 1) (by omega) (by omega)
      let s := pyrIdx h (r + 1) start (by omega) (by omega)
      have huv : u ≠ v := by
        intro heq; have h1 := (pyrIdx_eq_iff h (by omega) (by omega) (by omega) (by omega)).mp heq; omega
      have hus : u ≠ s := by
        intro heq; have h1 := (pyrIdx_eq_iff h (by omega) (by omega) (by omega) (by omega)).mp heq; omega
      have hvs : v ≠ s := by
        intro heq; have h1 := (pyrIdx_eq_iff h (by omega) (by omega) (by omega) (by omega)).mp heq; omega
      cases len with
      | zero =>
          change ∃ F' junk : CNF (2 * pyramidNumV h),
            F'.Perm (pyrPosSlice h (r + 1) (by omega) start 1 (by omega) ++ junk) ∧
            ∃ d : MaxResDeriv
              ((if useHandoff then orHandoffClause u s else orPosPair u) ::
                orPosPair v :: orInternalAxioms u v s) F', d.size ≤ 8 * 1
          obtain ⟨F', junk, hp, d, hsz⟩ := lifted_gadget6 huv hus hvs useHandoff
          refine ⟨F', junk, ?_, d, by omega⟩
          simpa [pyrPosSlice, s] using hp
      | succ len' =>
          have hpos : 0 < len' + 1 := Nat.succ_pos len'
          let t := pyrIdx h (r + 1) (start + 1) (by omega) (by omega)
          have hut : u ≠ t := by
            intro heq; have h1 := (pyrIdx_eq_iff h (by omega) (by omega) (by omega) (by omega)).mp heq; omega
          have hvt : v ≠ t := by
            intro heq; have h1 := (pyrIdx_eq_iff h (by omega) (by omega) (by omega) (by omega)).mp heq; omega
          have hst : s ≠ t := by
            intro heq; have h1 := (pyrIdx_eq_iff h (by omega) (by omega) (by omega) (by omega)).mp heq; omega
          obtain ⟨F1, j1, hp1, d1, hsz1⟩ := lifted_gadget8 huv hus hut hvs hvt hst useHandoff
          obtain ⟨F2, j2, hp2, d2, hsz2⟩ := ih (start + 1) (by omega) hpos true
          let restPos := pyrPosSlice h r (by omega) (start + 2) (len' + 1) (by omega)
          let restWork := pyrRowWorkSlice h r hr (start + 1) (len' + 1) (by omega)
          let cu := if useHandoff then orHandoffClause u s else orPosPair u
          have hpInit :
              (cu :: pyrPosSlice h r (by omega) (start + 1) (len' + 2) (by omega) ++
                pyrRowWorkSlice h r hr start (len' + 2) hle).Perm
              ((cu :: orPosPair v :: orInternalAxioms u v s ++ [orHintClause s t]) ++
                (restPos ++ restWork)) := by
            have hpos_unfold :
                pyrPosSlice h r (by omega) (start + 1) (len' + 2) (by omega) =
                  orPosPair v :: restPos := rfl
            have hwork_unfold :
                pyrRowWorkSlice h r hr start (len' + 2) hle =
                  orInternalAxioms u v s ++ [orHintClause s t] ++ restWork := by
              unfold pyrRowWorkSlice
              simp only [hpos, ↓reduceDIte]
              rfl
            rw [hpos_unfold, hwork_unfold]
            simp only [List.cons_append, List.append_assoc]
            apply List.Perm.cons
            apply List.Perm.cons
            have hsw : (restPos ++ (orInternalAxioms u v s ++ ([orHintClause s t] ++ restWork))).Perm
                ((orInternalAxioms u v s ++ [orHintClause s t]) ++ (restPos ++ restWork)) := by
              have h1 : (restPos ++ (orInternalAxioms u v s ++ ([orHintClause s t] ++ restWork))).Perm
                  (restPos ++ ((orInternalAxioms u v s ++ [orHintClause s t]) ++ restWork)) := by
                simp only [List.append_assoc]; exact List.Perm.refl _
              have h2 : (restPos ++ ((orInternalAxioms u v s ++ [orHintClause s t]) ++ restWork)).Perm
                  ((orInternalAxioms u v s ++ [orHintClause s t]) ++ (restPos ++ restWork)) := by
                rw [← List.append_assoc restPos, ← List.append_assoc (orInternalAxioms u v s ++ [orHintClause s t])]
                exact (List.perm_append_comm (l₁ := restPos)).append_right restWork
              exact h1.trans h2
            simpa [List.append_assoc] using hsw
          obtain ⟨M1, hpM1, d1', hsz1'⟩ := maxResDeriv_permLeft hpInit (d1.addContext (restPos ++ restWork))
          have hpMid : M1.Perm
              ((orHandoffClause v t :: restPos ++ restWork) ++ (orPosPair s :: j1)) := by
            have h1 : M1.Perm ((orPosPair s :: orHandoffClause v t :: j1) ++ (restPos ++ restWork)) :=
              hpM1.trans (hp1.append_right _)
            have h2 : ((orPosPair s :: orHandoffClause v t :: j1) ++ (restPos ++ restWork)).Perm
                ((orHandoffClause v t :: (restPos ++ restWork)) ++ (orPosPair s :: j1)) := by
              simp only [List.cons_append, List.append_assoc]
              have hswap : (orPosPair s :: orHandoffClause v t :: (j1 ++ (restPos ++ restWork))).Perm
                  (orHandoffClause v t :: orPosPair s :: (j1 ++ (restPos ++ restWork))) :=
                List.Perm.swap _ _ _
              have htail : (orPosPair s :: (j1 ++ (restPos ++ restWork))).Perm
                  ((restPos ++ restWork) ++ (orPosPair s :: j1)) := by
                exact (List.Perm.cons _ List.perm_append_comm).trans List.perm_middle.symm
              simpa [List.append_assoc] using hswap.trans (List.Perm.cons _ htail)
            exact h1.trans h2
          obtain ⟨Ffin, hpFin, d2', hsz2'⟩ :=
            maxResDeriv_permLeft hpMid (d2.addContext (orPosPair s :: j1))
          refine ⟨Ffin, j2 ++ j1, ?_, d1'.append d2', ?_⟩
          · have h1 : Ffin.Perm
                ((pyrPosSlice h (r + 1) (by omega) (start + 1) (len' + 1) (by omega) ++ j2) ++
                  (orPosPair s :: j1)) :=
              hpFin.trans (hp2.append_right _)
            have h2 : ((pyrPosSlice h (r + 1) (by omega) (start + 1) (len' + 1) (by omega) ++ j2) ++
                (orPosPair s :: j1)).Perm
                (orPosPair s :: (pyrPosSlice h (r + 1) (by omega) (start + 1) (len' + 1) (by omega) ++
                  (j2 ++ j1))) := by
              have hm := List.perm_middle
                (l₁ := pyrPosSlice h (r + 1) (by omega) (start + 1) (len' + 1) (by omega) ++ j2)
                (a := orPosPair s) (l₂ := j1)
              simpa [List.append_assoc] using hm
            simpa [pyrPosSlice, s] using h1.trans h2
          · simp only [MaxResDeriv.size_append, hsz1', hsz2', MaxResDeriv.size_addContext]
            omega

/-- Full row `r` positive pair clauses `pyrPosSlice h r _ 0 (h + 1 - r)`. -/
private def pyrFullRowPos (h r : Nat) (hr : r ≤ h) : CNF (2 * pyramidNumV h) :=
  pyrPosSlice h r hr 0 (h + 1 - r) (by omega)

/-- Full row `r` internal axioms + row `r + 1` hints (`pyrRowWorkSlice h r _ 0 (h - r)`). -/
private def pyrFullRowWork (h r : Nat) (hr : r < h) : CNF (2 * pyramidNumV h) :=
  pyrRowWorkSlice h r hr 0 (h - r) (by omega)

private theorem pyrPosSlice_eq_of_len (h r : Nat) (hr : r ≤ h) (start len₁ len₂ : Nat)
    (h1 : start + len₁ ≤ h + 1 - r) (h2 : start + len₂ ≤ h + 1 - r) (heq : len₁ = len₂) :
    pyrPosSlice h r hr start len₁ h1 = pyrPosSlice h r hr start len₂ h2 := by
  subst heq; rfl

private theorem pyr_single_row_sweep (h r : Nat) (hr : r < h) :
    ∃ F' junk : CNF (2 * pyramidNumV h),
      F'.Perm (pyrFullRowPos h (r + 1) (by omega) ++ junk) ∧
      ∃ d : MaxResDeriv (pyrFullRowPos h r (by omega) ++ pyrFullRowWork h r hr) F',
        d.size ≤ 8 * (h - r) := by
  have hpos : 0 < h - r := by omega
  obtain ⟨F', junk, hp, d, hsz⟩ := pyr_row_sweep_aux h r hr (h - r) 0 (by omega) hpos false
  have hEq : pyrFullRowPos h r (by omega) =
      orPosPair (pyrIdx h r 0 (by omega) (by omega)) ::
        pyrPosSlice h r (by omega) 1 (h - r) (by omega) := by
    exact pyrPosSlice_eq_of_len h r (by omega) 0 (h + 1 - r) ((h - r) + 1)
      (by omega) (by omega) (by omega)
  have hEqNext : pyrFullRowPos h (r + 1) (by omega) =
      pyrPosSlice h (r + 1) (by omega) 0 (h - r) (by omega) :=
    pyrPosSlice_eq_of_len h (r + 1) (by omega) 0 (h + 1 - (r + 1)) (h - r)
      (by omega) (by omega) (by omega)
  rw [hEq, hEqNext]
  exact ⟨F', junk, hp, d, hsz⟩

private def pyrPrefixWork (h : Nat) : (k : Nat) → k ≤ h → CNF (2 * pyramidNumV h)
  | 0, _ => []
  | k + 1, hk => pyrPrefixWork h k (by omega) ++ pyrFullRowWork h k (by omega)

private theorem pyr_all_rows_sweep (h : Nat) :
    ∀ (k : Nat) (hk : k ≤ h),
      ∃ F' junk : CNF (2 * pyramidNumV h),
        F'.Perm (pyrFullRowPos h k hk ++ junk) ∧
        ∃ d : MaxResDeriv (pyrFullRowPos h 0 (Nat.zero_le h) ++ pyrPrefixWork h k hk) F',
          d.size ≤ 8 * pyrRowOffset h k := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨pyrFullRowPos h 0 (Nat.zero_le h) ++ [], [], by simp,
        .refl _, by simp [MaxResDeriv.size]⟩
  | succ k ih =>
      intro hk
      obtain ⟨F1, j1, hp1, d1, hsz1⟩ := ih (by omega)
      obtain ⟨F2, j2, hp2, d2, hsz2⟩ := pyr_single_row_sweep h k (by omega)
      let rowW := pyrFullRowWork h k (by omega)
      have hpStart : (pyrFullRowPos h 0 (Nat.zero_le h) ++ pyrPrefixWork h (k + 1) hk).Perm
          ((pyrFullRowPos h 0 (Nat.zero_le h) ++ pyrPrefixWork h k (by omega)) ++ rowW) := by
        simp [pyrPrefixWork, List.append_assoc, rowW]
      obtain ⟨M1, hpM1, d1', hsz1'⟩ := maxResDeriv_permLeft hpStart (d1.addContext rowW)
      have hpMid : M1.Perm ((pyrFullRowPos h k (by omega) ++ rowW) ++ j1) := by
        have h1 : M1.Perm ((pyrFullRowPos h k (by omega) ++ j1) ++ rowW) :=
          hpM1.trans (hp1.append_right rowW)
        have h2 : ((pyrFullRowPos h k (by omega) ++ j1) ++ rowW).Perm
            ((pyrFullRowPos h k (by omega) ++ rowW) ++ j1) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
        exact h1.trans h2
      obtain ⟨Ffin, hpFin, d2', hsz2'⟩ := maxResDeriv_permLeft hpMid (d2.addContext j1)
      refine ⟨Ffin, j2 ++ j1, ?_, d1'.append d2', ?_⟩
      · simpa [List.append_assoc] using hpFin.trans (hp2.append_right j1)
      · simp only [MaxResDeriv.size_append, hsz1', hsz2', MaxResDeriv.size_addContext, pyrRowOffset]
        omega

private theorem pyrWorkSlice_perm_split (h r : Nat) (hr : r < h) :
    ∀ (len start : Nat) (hle : start + len ≤ h - r),
      (pyrRowWorkSlice h r hr start len hle).Perm
        (((List.range len).flatMap (fun i =>
          if hi : i < len then
            orInternalAxioms
              (pyrIdx h r (start + i) (by omega) (by omega))
              (pyrIdx h r (start + i + 1) (by omega) (by omega))
              (pyrIdx h (r + 1) (start + i) (by omega) (by omega))
          else [])) ++
         ((List.range (len - 1)).map (fun i =>
          if hi : i < len - 1 then
            orHintClause
              (pyrIdx h (r + 1) (start + i) (by omega) (by omega))
              (pyrIdx h (r + 1) (start + i + 1) (by omega) (by omega))
          else []))) := by
  intro len
  induction len with
  | zero => intro _ _; simp [pyrRowWorkSlice]
  | succ len ih =>
      intro start hle
      dsimp only [pyrRowWorkSlice]
      cases len with
      | zero =>
          simp [pyrRowWorkSlice]
      | succ len' =>
          have hpos : 0 < len' + 1 := Nat.succ_pos len'
          simp only [hpos, ↓reduceDIte]
          have hih := ih (start + 1) (by omega)
          have h1 :
              (orInternalAxioms (pyrIdx h r start (by omega) (by omega))
                (pyrIdx h r (start + 1) (by omega) (by omega))
                (pyrIdx h (r + 1) start (by omega) (by omega)) ++
                [orHintClause (pyrIdx h (r + 1) start (by omega) (by omega))
                  (pyrIdx h (r + 1) (start + 1) (by omega) (by omega))] ++
                pyrRowWorkSlice h r hr (start + 1) (len' + 1) (by omega)).Perm
              ((orInternalAxioms (pyrIdx h r start (by omega) (by omega))
                (pyrIdx h r (start + 1) (by omega) (by omega))
                (pyrIdx h (r + 1) start (by omega) (by omega)) ++
                (List.range (len' + 1)).flatMap (fun i =>
                  if hi : i < len' + 1 then
                    orInternalAxioms
                      (pyrIdx h r (start + 1 + i) (by omega) (by omega))
                      (pyrIdx h r (start + 1 + i + 1) (by omega) (by omega))
                      (pyrIdx h (r + 1) (start + 1 + i) (by omega) (by omega))
                  else [])) ++
                (orHintClause (pyrIdx h (r + 1) start (by omega) (by omega))
                  (pyrIdx h (r + 1) (start + 1) (by omega) (by omega)) ::
                 (List.range len').map (fun i =>
                  if hi : i < len' then
                    orHintClause
                      (pyrIdx h (r + 1) (start + 1 + i) (by omega) (by omega))
                      (pyrIdx h (r + 1) (start + 1 + i + 1) (by omega) (by omega))
                  else []))) := by
            have hs := hih.append_left
              (orInternalAxioms (pyrIdx h r start (by omega) (by omega))
                (pyrIdx h r (start + 1) (by omega) (by omega))
                (pyrIdx h (r + 1) start (by omega) (by omega)) ++
                [orHintClause (pyrIdx h (r + 1) start (by omega) (by omega))
                  (pyrIdx h (r + 1) (start + 1) (by omega) (by omega))])
            have hmid :
                ∀ (A B C D : CNF (2 * pyramidNumV h)),
                  ((A ++ B) ++ (C ++ D)).Perm ((A ++ C) ++ (B ++ D)) := fun A B C D => by
              simp only [List.append_assoc]
              apply List.Perm.append_left
              rw [← List.append_assoc, ← List.append_assoc]
              exact (List.perm_append_comm (l₁ := B)).append_right D
            have hmid_inst := hmid
              (orInternalAxioms (pyrIdx h r start (by omega) (by omega))
                (pyrIdx h r (start + 1) (by omega) (by omega))
                (pyrIdx h (r + 1) start (by omega) (by omega)))
              [orHintClause (pyrIdx h (r + 1) start (by omega) (by omega))
                (pyrIdx h (r + 1) (start + 1) (by omega) (by omega))]
              ((List.range (len' + 1)).flatMap fun i =>
                if hi : i < len' + 1 then
                  orInternalAxioms
                    (pyrIdx h r (start + 1 + i) (by omega) (by omega))
                    (pyrIdx h r (start + 1 + i + 1) (by omega) (by omega))
                    (pyrIdx h (r + 1) (start + 1 + i) (by omega) (by omega))
                else [])
              ((List.range len').map fun i =>
                if hi : i < len' then
                  orHintClause
                    (pyrIdx h (r + 1) (start + 1 + i) (by omega) (by omega))
                    (pyrIdx h (r + 1) (start + 1 + i + 1) (by omega) (by omega))
                else [])
            simpa only [List.singleton_append] using hs.trans hmid_inst
          have haxEq :
              (List.range (len' + 2)).flatMap (fun i =>
                if hi : i < len' + 2 then
                  orInternalAxioms
                    (pyrIdx h r (start + i) (by omega) (by omega))
                    (pyrIdx h r (start + i + 1) (by omega) (by omega))
                    (pyrIdx h (r + 1) (start + i) (by omega) (by omega))
                else []) =
              orInternalAxioms (pyrIdx h r start (by omega) (by omega))
                (pyrIdx h r (start + 1) (by omega) (by omega))
                (pyrIdx h (r + 1) start (by omega) (by omega)) ++
              (List.range (len' + 1)).flatMap (fun i =>
                if hi : i < len' + 1 then
                  orInternalAxioms
                    (pyrIdx h r (start + 1 + i) (by omega) (by omega))
                    (pyrIdx h r (start + 1 + i + 1) (by omega) (by omega))
                    (pyrIdx h (r + 1) (start + 1 + i) (by omega) (by omega))
                else []) := by
            rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
            have h0 : (0 : Nat) < len' + 2 := Nat.zero_lt_succ _
            simp only [h0, ↓reduceDIte, Nat.add_zero]
            congr 1
            apply List.flatMap_congr
            intro i hi
            have hi' : i < len' + 1 := List.mem_range.mp hi
            have hi2 : i + 1 < len' + 2 := by omega
            simp only [hi', hi2, ↓reduceDIte]
            congr 1 <;> apply Fin.ext <;> simp [pyrIdx] <;> omega
          have hhintEq :
              (List.range (len' + 1)).map (fun i =>
                if hi : i < len' + 1 then
                  orHintClause
                    (pyrIdx h (r + 1) (start + i) (by omega) (by omega))
                    (pyrIdx h (r + 1) (start + i + 1) (by omega) (by omega))
                else []) =
              orHintClause (pyrIdx h (r + 1) start (by omega) (by omega))
                (pyrIdx h (r + 1) (start + 1) (by omega) (by omega)) ::
              (List.range len').map (fun i =>
                if hi : i < len' then
                  orHintClause
                    (pyrIdx h (r + 1) (start + 1 + i) (by omega) (by omega))
                    (pyrIdx h (r + 1) (start + 1 + i + 1) (by omega) (by omega))
                else []) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            have h0 : (0 : Nat) < len' + 1 := Nat.zero_lt_succ _
            simp only [h0, ↓reduceDIte, Nat.add_zero]
            congr 1
            apply List.map_congr_left
            intro i hi
            have hi' : i < len' := List.mem_range.mp hi
            have hi2 : i + 1 < len' + 1 := by omega
            simp only [Function.comp_apply, hi', hi2, ↓reduceDIte]
            congr 1 <;> apply Fin.ext <;> simp [pyrIdx] <;> omega
          have hhintEq' :
              (List.range (len' + 1 + 1 - 1)).map (fun i =>
                if hi : i < len' + 1 + 1 - 1 then
                  orHintClause
                    (pyrIdx h (r + 1) (start + i) (by omega) (by omega))
                    (pyrIdx h (r + 1) (start + i + 1) (by omega) (by omega))
                else []) =
              orHintClause (pyrIdx h (r + 1) start (by omega) (by omega))
                (pyrIdx h (r + 1) (start + 1) (by omega) (by omega)) ::
              (List.range len').map (fun i =>
                if hi : i < len' then
                  orHintClause
                    (pyrIdx h (r + 1) (start + 1 + i) (by omega) (by omega))
                    (pyrIdx h (r + 1) (start + 1 + i + 1) (by omega) (by omega))
                else []) := by
            simpa only [Nat.add_sub_cancel] using hhintEq
          rw [haxEq, hhintEq']
          exact h1

private theorem pyrFinRange_eq_rows (h : Nat) :
    List.finRange (pyramidNumV h) =
      (List.range (h + 1)).flatMap (fun r =>
        if hr : r ≤ h then
          (List.range (h + 1 - r)).map (fun c =>
            if hc : c ≤ h - r then pyrIdx h r c hr hc else pyrIdx h h 0 (Nat.le_refl h) (by omega))
        else []) := by
  have haux : ∀ k (hk : k ≤ h + 1),
      ((List.range (pyrRowOffset h k)).map (fun i =>
        if hi : i < pyramidNumV h then (⟨i, hi⟩ : Fin (pyramidNumV h))
        else pyrIdx h h 0 (Nat.le_refl h) (by omega))) =
      (List.range k).flatMap (fun r =>
        if hr : r ≤ h then
          (List.range (h + 1 - r)).map (fun c =>
            if hc : c ≤ h - r then pyrIdx h r c hr hc else pyrIdx h h 0 (Nat.le_refl h) (by omega))
        else []) := by
    intro k
    induction k with
    | zero => intro _; simp [pyrRowOffset]
    | succ k ih =>
        intro hk
        have hstep : List.range (pyrRowOffset h (k + 1)) =
            List.range (pyrRowOffset h k) ++
              (List.range (h + 1 - k)).map (fun c => pyrRowOffset h k + c) := by
          simp only [pyrRowOffset]
          rw [List.range_add]
        rw [hstep, List.map_append, ih (by omega), List.range_succ, List.flatMap_append,
          List.flatMap_singleton]
        congr 1
        have hkh : k ≤ h := by omega
        simp only [hkh, ↓reduceDIte, List.map_map]
        apply List.map_congr_left
        intro c hc
        have hclt : c < h + 1 - k := List.mem_range.mp hc
        have hcle : c ≤ h - k := by omega
        have hbound : pyrRowOffset h k + c < pyramidNumV h := (pyrIdx h k c hkh hcle).isLt
        simp only [Function.comp_apply, hbound, hcle, ↓reduceDIte, pyrIdx]
  have hfull := haux (h + 1) (Nat.le_refl _)
  rw [← hfull]
  dsimp only [pyramidNumV]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hlt : i < pyrRowOffset h (h + 1) := by simpa using hi1
    simp [hlt]

private theorem list_flatMap_flatMap {α β γ : Type} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun x => (f x).flatMap g) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, List.flatMap_append, ih]

private def pyrPreds (h : Nat) (w : Fin (pyramidNumV h)) :
    Option (Fin (pyramidNumV h) × Fin (pyramidNumV h)) :=
  (pyramidDAG h).preds w

private theorem pyramidPebHintOR_perm_structured (h : Nat) :
    (pyramidPebHintOR h).Perm
      (pyrFullRowPos h 0 (Nat.zero_le h) ++ pyrPrefixWork h h (Nat.le_refl h) ++
        [[⟨orVar0 (pyrIdx h h 0 (Nat.le_refl h) (by omega)), false⟩],
         [⟨orVar1 (pyrIdx h h 0 (Nat.le_refl h) (by omega)), false⟩]]) := by
  let sink : Fin (pyramidNumV h) := pyrIdx h h 0 (Nat.le_refl h) (by omega)
  let sinkAx : CNF (2 * pyramidNumV h) := [[⟨orVar0 sink, false⟩], [⟨orVar1 sink, false⟩]]
  let partA : CNF (pyramidNumV h) :=
    (List.finRange (pyramidNumV h)).map (fun w =>
      match pyrPreds h w with
      | none => [⟨w, true⟩]
      | some (u, v) => [⟨u, false⟩, ⟨v, false⟩, ⟨w, true⟩])
  let partB : CNF (pyramidNumV h) := [[⟨sink, false⟩]]
  let partC : CNF (pyramidNumV h) :=
    (pyramidHints h).map (fun p => [⟨p.1, true⟩, ⟨p.2, true⟩])
  have hpeb : (pebHintCNF (pyramidDAG h) (pyramidHints h) : CNF (pyramidNumV h)) =
      partA ++ partB ++ partC := by
    unfold pebHintCNF
    dsimp only [partA, partB, partC]
    congr 1
    congr 1
    apply List.map_congr_left
    intro w _
    dsimp only [pyrPreds]
    cases (pyramidDAG h).preds w <;> rfl
  have hunf : pyramidPebHintOR h =
      (List.finRange (pyramidNumV h)).flatMap (fun w =>
          clauseComposeOR (match pyrPreds h w with
            | none => [⟨w, true⟩]
            | some (u, v) => [⟨u, false⟩, ⟨v, false⟩, ⟨w, true⟩])) ++
        sinkAx ++
      (pyramidHints h).flatMap (fun p => clauseComposeOR [⟨p.1, true⟩, ⟨p.2, true⟩]) := by
    have hcomp : pyramidPebHintOR h = composeOR (partA ++ partB ++ partC) := by
      exact congrArg (composeOR (n := pyramidNumV h)) hpeb
    rw [hcomp]
    dsimp only [composeOR]
    rw [List.flatMap_append, List.flatMap_append]
    dsimp only [partA, partB, partC]
    rw [List.flatMap_singleton, clauseComposeOR_sink, List.flatMap_map, List.flatMap_map]
  rw [hunf]
  have hverts :
      (List.finRange (pyramidNumV h)).flatMap (fun w =>
        clauseComposeOR (match pyrPreds h w with
          | none => [⟨w, true⟩]
          | some (u, v) => [⟨u, false⟩, ⟨v, false⟩, ⟨w, true⟩])) =
      pyrFullRowPos h 0 (Nat.zero_le h) ++
      (List.range h).flatMap (fun r =>
        if hr : r < h then
          (List.range (h - r)).flatMap (fun c =>
            if hc : c < h - r then
              orInternalAxioms
                (pyrIdx h r c (by omega) (by omega))
                (pyrIdx h r (c + 1) (by omega) (by omega))
                (pyrIdx h (r + 1) c (by omega) (by omega))
            else [])
        else []) := by
    rw [pyrFinRange_eq_rows h, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.flatMap_append]
    have h0le : 0 ≤ h := Nat.zero_le h
    simp only [h0le, ↓reduceDIte, Nat.sub_zero]
    congr 1
    · have hrow0 : ∀ (len start : Nat) (hle : start + len ≤ h + 1),
          ((List.range len).map (fun i =>
            if hc : start + i ≤ h then pyrIdx h 0 (start + i) h0le (by omega)
            else pyrIdx h h 0 (Nat.le_refl h) (by omega))).flatMap (fun w =>
              clauseComposeOR (match pyrPreds h w with
                | none => [⟨w, true⟩]
                | some (u, v) => [⟨u, false⟩, ⟨v, false⟩, ⟨w, true⟩])) =
          pyrPosSlice h 0 h0le start len (by omega) := by
        intro len
        induction len with
        | zero => intro _ _; simp [pyrPosSlice]
        | succ len ih =>
            intro start hle
            rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.map_map]
            have hst : start ≤ h := by omega
            simp only [Nat.add_zero, hst, ↓reduceDIte]
            have hpred0 : pyrPreds h (pyrIdx h 0 start h0le hst) = none := by
              change (pyramidDAG h).preds _ = none
              rw [pyramidDAG_preds_pyrIdx]; rfl
            rw [hpred0, clauseComposeOR_source]
            simp only [pyrPosSlice, List.singleton_append]
            congr 1
            have hih := ih (start + 1) (by omega)
            rw [← hih]
            congr 1
            apply List.map_congr_left
            intro i hi
            have hi' : i < len := List.mem_range.mp hi
            have h1 : start + (i + 1) ≤ h := by omega
            have h2 : start + 1 + i ≤ h := by omega
            simp only [Function.comp_apply, h1, h2, ↓reduceDIte]
            apply Fin.ext; simp [pyrIdx]; omega
      simpa [pyrFullRowPos] using hrow0 (h + 1) 0 (by omega)
    · rw [list_flatMap_flatMap]
      apply List.flatMap_congr
      intro r hr_mem
      have hr : r < h := List.mem_range.mp hr_mem
      have hr1 : r + 1 ≤ h := by omega
      simp only [hr, hr1, ↓reduceDIte]
      have hsub : h + 1 - (r + 1) = h - r := by omega
      rw [hsub, List.flatMap_map]
      apply List.flatMap_congr
      intro c hc_mem
      have hc : c < h - r := List.mem_range.mp hc_mem
      have hcle : c ≤ h - (r + 1) := by omega
      simp only [hc, hcle, ↓reduceDIte]
      have hpred : pyrPreds h (pyrIdx h (r + 1) c hr1 hcle) =
          some (pyrIdx h r c (by omega) (by omega), pyrIdx h r (c + 1) (by omega) (by omega)) := by
        change (pyramidDAG h).preds _ = _
        rw [pyramidDAG_preds_pyrIdx]
        have hpos : 0 < r + 1 := Nat.succ_pos r
        simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel]
        rfl
      rw [hpred, clauseComposeOR_internal]
  have hhints :
      (pyramidHints h).flatMap (fun p => clauseComposeOR [⟨p.1, true⟩, ⟨p.2, true⟩]) =
      (List.range h).flatMap (fun r =>
        if hr : r < h then
          (List.range (h - r - 1)).map (fun c =>
            if hc : c < h - r - 1 then
              orHintClause
                (pyrIdx h (r + 1) c (by omega) (by omega))
                (pyrIdx h (r + 1) (c + 1) (by omega) (by omega))
            else [])
        else []) := by
    cases h with
    | zero => simp [pyramidHints]
    | succ h' =>
        dsimp only [pyramidHints]
        rw [list_flatMap_flatMap]
        have hLHS :
            (List.range (h' + 1)).flatMap (fun r =>
              (if hr : 1 ≤ r then
                (List.range (h' + 1 - r)).map (fun c =>
                  if hc : c < h' + 1 - r then
                    (pyrIdx (h' + 1) r c (by omega) (by omega),
                     pyrIdx (h' + 1) r (c + 1) (by omega) (by omega))
                  else (pyrIdx (h' + 1) (h' + 1) 0 (Nat.le_refl _) (by omega),
                        pyrIdx (h' + 1) (h' + 1) 0 (Nat.le_refl _) (by omega)))
              else []).flatMap (fun p => clauseComposeOR [⟨p.1, true⟩, ⟨p.2, true⟩])) =
            (List.range h').flatMap (fun r =>
              (List.range (h' - r)).map (fun c =>
                if hc : c < h' - r then
                  orHintClause
                    (pyrIdx (h' + 1) (r + 1) c (by omega) (by omega))
                    (pyrIdx (h' + 1) (r + 1) (c + 1) (by omega) (by omega))
                else [])) := by
          rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceDIte, List.flatMap_nil, List.nil_append]
          apply List.flatMap_congr
          intro r hr_mem
          have hr : r < h' := List.mem_range.mp hr_mem
          have h1 : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
          have hsub : h' + 1 - (r + 1) = h' - r := by omega
          simp only [h1, ↓reduceDIte, hsub, List.flatMap_map]
          have hflat : ∀ (l : List Nat) (f : Nat → Clause (2 * pyramidNumV (h' + 1))),
              l.flatMap (fun x => [f x]) = l.map f := by
            intro l f; induction l with | nil => rfl | cons a as ih => simp [ih]
          have hstep : (List.range (h' - r)).flatMap (fun c =>
              clauseComposeOR [⟨(if hc : c < h' - r then
                (pyrIdx (h' + 1) (r + 1) c (by omega) (by omega),
                 pyrIdx (h' + 1) (r + 1) (c + 1) (by omega) (by omega))
              else (pyrIdx (h' + 1) (h' + 1) 0 (Nat.le_refl _) (by omega),
                    pyrIdx (h' + 1) (h' + 1) 0 (Nat.le_refl _) (by omega))).1, true⟩,
                ⟨(if hc : c < h' - r then
                  (pyrIdx (h' + 1) (r + 1) c (by omega) (by omega),
                   pyrIdx (h' + 1) (r + 1) (c + 1) (by omega) (by omega))
                else (pyrIdx (h' + 1) (h' + 1) 0 (Nat.le_refl _) (by omega),
                      pyrIdx (h' + 1) (h' + 1) 0 (Nat.le_refl _) (by omega))).2, true⟩]) =
              (List.range (h' - r)).map (fun c =>
                if hc : c < h' - r then
                  orHintClause
                    (pyrIdx (h' + 1) (r + 1) c (by omega) (by omega))
                    (pyrIdx (h' + 1) (r + 1) (c + 1) (by omega) (by omega))
                else []) := by
            rw [← hflat]
            apply List.flatMap_congr
            intro c hc_mem
            have hc : c < h' - r := List.mem_range.mp hc_mem
            simp only [hc, ↓reduceDIte, clauseComposeOR_hint]
          exact hstep
        rw [hLHS]
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hlast : (if hr : h' < h' + 1 then
            (List.range (h' + 1 - h' - 1)).map (fun c =>
              if hc : c < h' + 1 - h' - 1 then
                orHintClause
                  (pyrIdx (h' + 1) (h' + 1) c (by omega) (by omega))
                  (pyrIdx (h' + 1) (h' + 1) (c + 1) (by omega) (by omega))
              else [])
          else []) = [] := by
          have h1 : h' < h' + 1 := Nat.lt_succ_self h'
          simp [h1]
        rw [hlast, List.append_nil]
        apply List.flatMap_congr
        intro r hr_mem
        have hr : r < h' := List.mem_range.mp hr_mem
        have hr2 : r < h' + 1 := by omega
        have hsub : h' + 1 - r - 1 = h' - r := by omega
        simp only [hr2, ↓reduceDIte, hsub]
  have hprefix_perm : ∀ k (hk : k ≤ h),
      (pyrPrefixWork h k hk).Perm
        ((List.range k).flatMap (fun r =>
          if hr : r < h then
            (List.range (h - r)).flatMap (fun c =>
              if hc : c < h - r then
                orInternalAxioms
                  (pyrIdx h r c (by omega) (by omega))
                  (pyrIdx h r (c + 1) (by omega) (by omega))
                  (pyrIdx h (r + 1) c (by omega) (by omega))
              else [])
          else []) ++
         (List.range k).flatMap (fun r =>
          if hr : r < h then
            (List.range (h - r - 1)).map (fun c =>
              if hc : c < h - r - 1 then
                orHintClause
                  (pyrIdx h (r + 1) c (by omega) (by omega))
                  (pyrIdx h (r + 1) (c + 1) (by omega) (by omega))
              else [])
          else [])) := by
    intro k
    induction k with
    | zero => intro _; simp [pyrPrefixWork]
    | succ k ih =>
        intro hk
        dsimp only [pyrPrefixWork]
        have hklt : k < h := by omega
        have h1 := (ih (by omega)).append (pyrWorkSlice_perm_split h k hklt (h - k) 0 (by omega))
        simp only [Nat.zero_add] at h1
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          List.flatMap_append, List.flatMap_singleton]
        simp only [hklt, ↓reduceDIte]
        have hmid :
            ∀ (A B C D : CNF (2 * pyramidNumV h)),
              ((A ++ B) ++ (C ++ D)).Perm ((A ++ C) ++ (B ++ D)) := fun A B C D => by
          simp only [List.append_assoc]
          apply List.Perm.append_left
          rw [← List.append_assoc, ← List.append_assoc]
          exact (List.perm_append_comm (l₁ := B)).append_right D
        exact h1.trans (hmid _ _ _ _)
  rw [hverts, hhints]
  have hrot : ∀ (A B S H : CNF (2 * pyramidNumV h)),
      ((A ++ B) ++ S ++ H).Perm ((A ++ (B ++ H)) ++ S) := fun A B S H => by
    simp only [List.append_assoc]
    apply List.Perm.append_left
    apply List.Perm.append_left
    exact List.perm_append_comm
  exact (hrot _ _ sinkAx _).trans (((hprefix_perm h (Nat.le_refl h)).symm.append_left _).append_right _)

/-- **Lemma 3.2 (`pyramid_pebHintOR_maxRes_linear` — Linear Weakening-Free `MaxRes` Upper Bound):**
For every pyramid height `h`, `PebHint(P_h) ◦ OR` (on `n = pyramidNumV h = (h + 1) * (h + 2) / 2`
vertices) admits a weakening-free `MaxResRefutation` of size at most `8 * pyramidNumV h + 2`. -/
theorem pyramid_pebHintOR_maxRes_linear (h : Nat) :
    ∃ π : MaxResRefutation (pyramidPebHintOR h), π.size ≤ 8 * pyramidNumV h + 2 := by
  let sink : Fin (pyramidNumV h) := pyrIdx h h 0 (Nat.le_refl h) (by omega)
  let sinkAx : CNF (2 * pyramidNumV h) := [[⟨orVar0 sink, false⟩], [⟨orVar1 sink, false⟩]]
  obtain ⟨F1, j1, hp1, d1, hsz1⟩ := pyr_all_rows_sweep h h (Nat.le_refl h)
  obtain ⟨F2, hnil2, d2, hsz2⟩ := lifted_sink2 sink
  obtain ⟨M1, hpM1, d1', hsz1'⟩ :=
    maxResDeriv_permLeft (pyramidPebHintOR_perm_structured h) (d1.addContext sinkAx)
  have hrowH : pyrFullRowPos h h (Nat.le_refl h) = [orPosPair sink] :=
    pyrPosSlice_eq_of_len h h (Nat.le_refl h) 0 (h + 1 - h) 1 (by omega) (by omega) (by omega)
  have hpMid : M1.Perm ([orPosPair sink, [⟨orVar0 sink, false⟩], [⟨orVar1 sink, false⟩]] ++ j1) := by
    have h1 : M1.Perm (([orPosPair sink] ++ j1) ++ sinkAx) := by
      rw [← hrowH]; exact hpM1.trans (hp1.append_right sinkAx)
    have h2 : (([orPosPair sink] ++ j1) ++ sinkAx).Perm
        (([orPosPair sink] ++ sinkAx) ++ j1) := by
      simp only [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    simpa [sinkAx] using h1.trans h2
  obtain ⟨Ffin, hpFin, d2', hsz2'⟩ := maxResDeriv_permLeft hpMid (d2.addContext j1)
  have hnilFin : ([] : Clause (2 * pyramidNumV h)) ∈ Ffin :=
    hpFin.symm.subset (List.mem_append_left j1 hnil2)
  refine ⟨⟨Ffin, d1'.append d2', hnilFin⟩, ?_⟩
  simp only [MaxResRefutation.size, MaxResDeriv.size_append, hsz1', hsz2',
    MaxResDeriv.size_addContext]
  have hoff : pyrRowOffset h h ≤ pyramidNumV h := pyrRowOffset_mono h (Nat.le_succ h)
  omega



end PNP.MaxSATResolutionCore
