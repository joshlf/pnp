/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BSWWidthSizeAndExpanderRes

/-!
# Ben-Sasson–Wigderson (`JACM 2001`) Width-Bounded Resolution & Sub-Exponential Automator

This module constructs and verifies the Ben-Sasson–Wigderson (*J. ACM* 2001, Section 6) computable
width-bounded resolution saturation algorithm and sub-exponential `n ^ {O(\sqrt{n \log S} + k)}`
general DAG Resolution automator strictly within `[propext, Quot.sound]` (`100%`
`Classical.choice`-free):

1. **Section 1 (Canonical Strictly-Sorted Clauses & `(2n + 1) ^ w` Width Counting):**
   - Defines canonical `Lit n` insertion/sorting (`canonInsert`, `canonSort`, `canonUnion`,
     `canonErase`, `canonResolve?`) strictly ordered by `litKey`, preserving literal membership and
     exact `clauseWidth`.
   - Proves the finite injective padding embedding (`padClause` into `allOptWords n w`) showing
     that any `Nodup` list of clauses of length `≤ w` has cardinality at most `(2 * n + 1) ^ w`.
2. **Section 2 (`widthBoundedResSearch` — Sound, Size-Bounded, & Width-Complete Saturation):**
   - Maintains an append-only closure state `SatState F wEff` pairing every derived canonical clause
     with a valid `DAGResProof` prefix (`steps.length ≤ 2 * entries.length`) and a cursor
     invariant `ClosedUpTo s cur` guaranteeing every `(i, j)` pair with `i, j < cur` has all
     width-`≤ wEff` resolvents present.
   - Proves `widthBoundedResSearch_sound` (any returned `π' : DAGResProof F` has
     `π'.width ≤ w`, `π'.size ≤ (2 * n + 1) ^ (min w (2 * n) + 1)`, and certifies
     `F.Unsatisfiable` and `OptimalProofSystems.unSatWord`) and
     `widthBoundedResSearch_complete_of_width` (subsumption completeness whenever any
     `π : DAGResProof F` has `π.width ≤ w`).
3. **Section 3 (Step Bound & Sub-Exponential `BSW` Automator `bswWidthAutomate`):**
   - Formalizes exact computable saturation work (`widthBoundedResSteps`, `bswWidthAutomateSteps`),
     proves the `O(|F| · n^{2w})` bound `widthBoundedResSteps_bound`, and proves
     `bsw_subexp_automates_dagRes` by constructive contraposition of
     `DAGResolutionWidthSize.bsw_dag_width_to_size`: every `DAGResProof F` of size `S` on a
     `k`-CNF is constructively automated within width budget
     `wStar := min (k + Nat.sqrt (8 * n * (Nat.log2 S + 1))) (2 * n)` and total work
     `≤ (F.length + 1) * (2 * n + 2) ^ (2 * wStar + 4) = |F| · n ^ {O(\sqrt{n \log S} + k)}`.

## Prior Art & Attribution

- Eli Ben-Sasson and Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  *J. ACM* 48(2):149–169.
- Constructively pairs width-bounded saturation with `PNP.DAGResolutionWidthSize`
  (`bsw_dag_width_to_size`) and `PNP.BSWWidthSizeAndExpanderRes` (`bsw_general_width_size_tradeoff`),
  and complements `cslib-community/cslib-frontier` (`Logics/Propositional/Resolution/SizeWidth.lean`)
  and `open-goat/pequalnp-proofs` (`ProofComplexity/Helpers/*`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BSWWidthBoundedResAutomator

open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BSWWidthSizeAndExpanderRes

/-! ## Section 1: Canonical Strictly-Sorted Clauses & `(2n + 1) ^ w` Width Counting -/

/-- Canonical integer key for `Lit n`, embedding literals injectively into `[0, 2 * n)`. -/
def litKey {n : Nat} (l : Lit n) : Nat :=
  2 * l.var.1 + if l.sign then 1 else 0

/-- `litKey` is strictly injective on `Lit n`. -/
theorem litKey_inj {n : Nat} {l₁ l₂ : Lit n} (h : litKey l₁ = litKey l₂) : l₁ = l₂ := by
  dsimp only [litKey] at h
  rcases l₁ with ⟨v₁, s₁⟩
  rcases l₂ with ⟨v₂, s₂⟩
  cases s₁ <;> cases s₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · have hv : v₁ = v₂ := Fin.ext (by omega)
    subst hv; rfl
  · omega
  · omega
  · have hv : v₁ = v₂ := Fin.ext (by omega)
    subst hv; rfl

/-- Canonical clause predicate: literals strictly increasing in `litKey`. -/
def IsCanonClause {n : Nat} (c : Clause n) : Prop :=
  c.Pairwise (fun a b => litKey a < litKey b)

/-- Every canonical clause is duplicate-free (`Nodup`). -/
theorem isCanonClause_nodup {n : Nat} {c : Clause n} (hc : IsCanonClause c) : c.Nodup :=
  hc.imp fun hlt heq => Nat.ne_of_lt hlt (congrArg litKey heq)

/-- Exact equality `clauseWidth c = c.length` for canonical clauses. -/
theorem isCanonClause_width_eq_length {n : Nat} {c : Clause n} (hc : IsCanonClause c) :
    clauseWidth c = c.length := by
  dsimp only [clauseWidth]
  have h1 : (dedupLits c).length ≤ c.length :=
    nodup_length_le_of_subset (dedupLits c) c (nodup_dedupLits c)
      (fun l hl => mem_dedupLits.mp hl)
  have h2 : c.length ≤ (dedupLits c).length :=
    nodup_length_le_of_subset c (dedupLits c) (isCanonClause_nodup hc)
      (fun l hl => mem_dedupLits.mpr hl)
  exact Nat.le_antisymm h1 h2

/-- Insert `l` into a canonical clause while maintaining strict `litKey` order and deduplication. -/
def canonInsert {n : Nat} (l : Lit n) : Clause n → Clause n
  | [] => [l]
  | x :: xs =>
      if litKey l < litKey x then l :: x :: xs
      else if l = x then x :: xs
      else x :: canonInsert l xs

/-- Membership equivalence for `canonInsert`. -/
theorem mem_canonInsert {n : Nat} (l : Lit n) (c : Clause n) (y : Lit n) :
    y ∈ canonInsert l c ↔ y = l ∨ y ∈ c := by
  induction c with
  | nil => simp [canonInsert]
  | cons x xs ih =>
      unfold canonInsert
      by_cases hlt : litKey l < litKey x
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        by_cases heq : l = x
        · subst heq; simp only [↓reduceIte, List.mem_cons]; tauto
        · simp only [heq, ↓reduceIte, List.mem_cons, ih]; tauto

/-- `canonInsert` preserves `IsCanonClause`. -/
theorem isCanonClause_canonInsert {n : Nat} (l : Lit n) {c : Clause n} (hc : IsCanonClause c) :
    IsCanonClause (canonInsert l c) := by
  induction c with
  | nil => exact List.pairwise_singleton _ l
  | cons x xs ih =>
      unfold canonInsert
      rw [IsCanonClause, List.pairwise_cons] at hc
      obtain ⟨hx_lt, hxs⟩ := hc
      by_cases hlt : litKey l < litKey x
      · simp only [hlt, ↓reduceIte, IsCanonClause, List.pairwise_cons]
        refine ⟨fun y hy => ?_, hx_lt, hxs⟩
        rcases List.mem_cons.mp hy with rfl | hy_xs
        · exact hlt
        · exact Nat.lt_trans hlt (hx_lt y hy_xs)
      · simp only [hlt, ↓reduceIte]
        by_cases heq : l = x
        · simp only [heq, ↓reduceIte, IsCanonClause, List.pairwise_cons]
          exact ⟨hx_lt, hxs⟩
        · simp only [heq, ↓reduceIte, IsCanonClause, List.pairwise_cons]
          refine ⟨fun y hy => ?_, ih hxs⟩
          rcases (mem_canonInsert l xs y).mp hy with hy_eq | hy_xs
          · subst hy_eq
            have hne_key : litKey y ≠ litKey x := fun hk => heq (litKey_inj hk)
            omega
          · exact hx_lt y hy_xs

/-- Sort and deduplicate any clause `c : Clause n` into its unique canonical form. -/
def canonSort {n : Nat} (c : Clause n) : Clause n :=
  c.foldr canonInsert []

/-- `canonSort c` is always canonical. -/
theorem isCanonClause_canonSort {n : Nat} (c : Clause n) : IsCanonClause (canonSort c) := by
  dsimp only [canonSort]
  induction c with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact isCanonClause_canonInsert x ih

/-- Membership equivalence `y ∈ canonSort c ↔ y ∈ c`. -/
theorem mem_canonSort {n : Nat} (c : Clause n) (y : Lit n) : y ∈ canonSort c ↔ y ∈ c := by
  dsimp only [canonSort]
  induction c with
  | nil => simp
  | cons x xs ih =>
      rw [List.foldr_cons, mem_canonInsert, ih, List.mem_cons]

/-- Length of `canonSort c` equals `clauseWidth c`. -/
theorem canonSort_length_eq_width {n : Nat} (c : Clause n) :
    (canonSort c).length = clauseWidth c := by
  rw [← isCanonClause_width_eq_length (isCanonClause_canonSort c)]
  dsimp only [clauseWidth]
  have h1 : (dedupLits (canonSort c)).length ≤ (dedupLits c).length :=
    nodup_length_le_of_subset (dedupLits (canonSort c)) (dedupLits c) (nodup_dedupLits _)
      (fun l hl => mem_dedupLits.mpr ((mem_canonSort c l).mp (mem_dedupLits.mp hl)))
  have h2 : (dedupLits c).length ≤ (dedupLits (canonSort c)).length :=
    nodup_length_le_of_subset (dedupLits c) (dedupLits (canonSort c)) (nodup_dedupLits _)
      (fun l hl => mem_dedupLits.mpr ((mem_canonSort c l).mpr (mem_dedupLits.mp hl)))
  exact Nat.le_antisymm h1 h2

/-- Canonical sorted union of two clauses. -/
def canonUnion {n : Nat} (c₁ c₂ : Clause n) : Clause n :=
  c₁.foldr canonInsert c₂

/-- `canonUnion c₁ c₂` is canonical whenever `c₂` is canonical. -/
theorem isCanonClause_canonUnion {n : Nat} (c₁ : Clause n) {c₂ : Clause n}
    (hc₂ : IsCanonClause c₂) : IsCanonClause (canonUnion c₁ c₂) := by
  dsimp only [canonUnion]
  induction c₁ with
  | nil => exact hc₂
  | cons x xs ih => exact isCanonClause_canonInsert x ih

/-- Membership equivalence `y ∈ canonUnion c₁ c₂ ↔ y ∈ c₁ ∨ y ∈ c₂`. -/
theorem mem_canonUnion {n : Nat} (c₁ c₂ : Clause n) (y : Lit n) :
    y ∈ canonUnion c₁ c₂ ↔ y ∈ c₁ ∨ y ∈ c₂ := by
  dsimp only [canonUnion]
  induction c₁ with
  | nil => simp
  | cons x xs ih =>
      rw [List.foldr_cons, mem_canonInsert, ih, List.mem_cons]
      tauto

/-- Remove a literal from a clause while preserving canonical ordering. -/
def canonErase {n : Nat} (l : Lit n) (c : Clause n) : Clause n :=
  c.filter (fun x => decide (x ≠ l))

/-- `canonErase` preserves `IsCanonClause`. -/
theorem isCanonClause_canonErase {n : Nat} (l : Lit n) {c : Clause n} (hc : IsCanonClause c) :
    IsCanonClause (canonErase l c) :=
  hc.filter _

/-- Membership equivalence `y ∈ canonErase l c ↔ y ∈ c ∧ y ≠ l`. -/
theorem mem_canonErase {n : Nat} (l : Lit n) (c : Clause n) (y : Lit n) :
    y ∈ canonErase l c ↔ y ∈ c ∧ y ≠ l := by
  simp only [canonErase, List.mem_filter, decide_eq_true_eq]

/-- Canonical resolution of `cL` (on `⟨v, true⟩`) and `cR` (on `⟨v, false⟩`). -/
def canonResolve? {n : Nat} (v : Fin n) (cL cR : Clause n) : Option (Clause n) :=
  if decide (⟨v, true⟩ ∈ cL) && decide (⟨v, false⟩ ∈ cR) then
    some (canonUnion (canonErase ⟨v, true⟩ cL) (canonErase ⟨v, false⟩ cR))
  else none

/-- Properties of `canonResolve?`: output is canonical, preserves exact resolvent membership,
and satisfies `DAGResStep.isValid` against `cL` and `cR`. -/
theorem canonResolve?_spec {n : Nat} {v : Fin n} {cL cR c : Clause n}
    (hcR : IsCanonClause cR) (h : canonResolve? v cL cR = some c) :
    ⟨v, true⟩ ∈ cL ∧ ⟨v, false⟩ ∈ cR ∧
    IsCanonClause c ∧
    (∀ x, x ∈ c ↔ (x ∈ cL ∧ x ≠ ⟨v, true⟩) ∨ (x ∈ cR ∧ x ≠ ⟨v, false⟩)) := by
  dsimp only [canonResolve?] at h
  by_cases hp : ⟨v, true⟩ ∈ cL ∧ ⟨v, false⟩ ∈ cR
  · simp only [hp.1, hp.2, decide_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at h
    subst h
    refine ⟨hp.1, hp.2,
      isCanonClause_canonUnion _ (isCanonClause_canonErase _ hcR), fun x => ?_⟩
    rw [mem_canonUnion, mem_canonErase, mem_canonErase]
  · have hbool : (decide (⟨v, true⟩ ∈ cL) && decide (⟨v, false⟩ ∈ cR)) = false := by
      cases h1 : decide (⟨v, true⟩ ∈ cL) <;> cases h2 : decide (⟨v, false⟩ ∈ cR)
      · rfl
      · rfl
      · rfl
      · exfalso; exact hp ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
    simp [hbool] at h

/-- Complete enumeration of `Option (Lit n)` with exact length `2 * n + 1`. -/
def allOptLits (n : Nat) : List (Option (Lit n)) :=
  none :: (List.finRange n).flatMap fun v => [some ⟨v, true⟩, some ⟨v, false⟩]

/-- `(allOptLits n).length = 2 * n + 1`. -/
theorem allOptLits_length (n : Nat) : (allOptLits n).length = 2 * n + 1 := by
  dsimp only [allOptLits]
  have hflat : ∀ l : List (Fin n),
      (l.flatMap fun v => ([some ⟨v, true⟩, some ⟨v, false⟩] : List (Option (Lit n)))).length =
        2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, ih]
        simp only [List.length_cons, List.length_nil]
        omega
  rw [List.length_cons, hflat, List.length_finRange]

/-- Every element of `Option (Lit n)` belongs to `allOptLits n`. -/
theorem mem_allOptLits (n : Nat) (x : Option (Lit n)) : x ∈ allOptLits n := by
  dsimp only [allOptLits]
  cases x with
  | none => exact List.mem_cons_self
  | some lt =>
      apply List.mem_cons_of_mem
      rw [List.mem_flatMap]
      refine ⟨lt.var, List.mem_finRange lt.var, ?_⟩
      rcases lt with ⟨v, (_ | _)⟩
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self

/-- Complete enumeration of `List (Option (Lit n))` of exact length `k`. -/
def allOptWords (n : Nat) : Nat → List (List (Option (Lit n)))
  | 0 => [[]]
  | k + 1 => (allOptLits n).flatMap fun x => (allOptWords n k).map (x :: ·)

/-- `(allOptWords n k).length = (2 * n + 1) ^ k`. -/
theorem allOptWords_length (n k : Nat) : (allOptWords n k).length = (2 * n + 1) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      unfold allOptWords
      have hconst : ∀ (ls : List (Option (Lit n))),
          (ls.flatMap fun x => (allOptWords n k).map (x :: ·)).length =
            ls.length * (allOptWords n k).length := by
        intro ls
        induction ls with
        | nil => simp
        | cons x xs ihx =>
            rw [List.flatMap_cons, List.length_append, List.length_map, ihx,
              List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hconst, allOptLits_length, ih, Nat.pow_succ']

/-- Every `xs : List (Option (Lit n))` of length `k` occurs in `allOptWords n k`. -/
theorem mem_allOptWords_of_length (n : Nat) :
    ∀ (k : Nat) (xs : List (Option (Lit n))), xs.length = k → xs ∈ allOptWords n k
  | 0, [], _ => List.mem_cons_self
  | 0, _ :: _, h => by simp at h
  | k + 1, [], h => by simp at h
  | k + 1, x :: xs, h => by
      unfold allOptWords
      rw [List.mem_flatMap]
      refine ⟨x, mem_allOptLits n x, List.mem_map.mpr ⟨xs, mem_allOptWords_of_length n k xs ?_, rfl⟩⟩
      simpa using h

/-- Pad any clause `c` of length `≤ w` with trailing `none`s to an exact length-`w` word. -/
def padClause (n w : Nat) (c : Clause n) : List (Option (Lit n)) :=
  c.map some ++ List.replicate (w - c.length) none

/-- Length of `padClause n w c` equals `w` whenever `c.length ≤ w`. -/
theorem padClause_length {n w : Nat} {c : Clause n} (hc : c.length ≤ w) :
    (padClause n w c).length = w := by
  dsimp only [padClause]
  rw [List.length_append, List.length_map, List.length_replicate]
  omega

/-- Stripping `none`s via `filterMap id` recovers `c` from `padClause n w c`. -/
theorem filterMap_padClause {n w : Nat} (c : Clause n) :
    (padClause n w c).filterMap id = c := by
  dsimp only [padClause]
  have h1 : (c.map (some : Lit n → Option (Lit n))).filterMap id = c := by
    induction c with
    | nil => rfl
    | cons x xs ih => simp [List.filterMap_cons, ih]
  have h2 : ∀ k : Nat, (List.replicate k (none : Option (Lit n))).filterMap id = [] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, List.filterMap_cons, ih]
  rw [List.filterMap_append, h1, h2, List.append_nil]

/-- **Width-`w` Clause Cardinality Bound (`clause_list_length_le`):**
Any duplicate-free list `S : List (Clause n)` whose members each have `length ≤ w` satisfies
`S.length ≤ (2 * n + 1) ^ w` (`[propext, Quot.sound]`). -/
theorem clause_list_length_le {n w : Nat} (S : List (Clause n)) (hnd : S.Nodup)
    (hlen : ∀ c ∈ S, c.length ≤ w) : S.length ≤ (2 * n + 1) ^ w := by
  let mapped := S.map (padClause n w)
  have hinj : ∀ c₁ c₂ : Clause n, padClause n w c₁ = padClause n w c₂ → c₁ = c₂ := by
    intro c₁ c₂ heq
    have hfm := congrArg (List.filterMap id) heq
    rwa [filterMap_padClause, filterMap_padClause] at hfm
  have hnd_map : mapped.Nodup := List.Nodup.map hinj hnd
  have hsub : ∀ xs ∈ mapped, xs ∈ allOptWords n w := by
    intro xs hxs
    obtain ⟨c, hcS, rfl⟩ := List.mem_map.mp hxs
    exact mem_allOptWords_of_length n w _ (padClause_length (hlen c hcS))
  have hle := nodup_length_le_of_subset mapped (allOptWords n w) hnd_map hsub
  rw [List.length_map, allOptWords_length] at hle
  exact hle

/-! ## Section 2: Width-Bounded Resolution Saturation & Soundness/Completeness -/

private abbrev optAt {α : Type} (xs : List α) (i : Nat) : Option α :=
  xs[i]?

private theorem dagStepsValid_append_one {n : Nat} (cnf : CNF n) :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)) (s : DAGResStep n),
      dagStepsValid cnf prev steps = true →
      s.isValid cnf (prev ++ steps.map DAGResStep.clause) = true →
      dagStepsValid cnf prev (steps ++ [s]) = true
  | [], prev, s, _, hs => by simpa [dagStepsValid] using hs
  | d :: ds, prev, s, h, hs => by
      unfold dagStepsValid at h
      rw [Bool.and_eq_true] at h
      change (d.isValid cnf prev && dagStepsValid cnf (prev ++ [d.clause]) (ds ++ [s])) = true
      rw [Bool.and_eq_true]
      refine ⟨h.1, ?_⟩
      apply dagStepsValid_append_one cnf ds (prev ++ [d.clause]) s h.2
      rwa [List.append_assoc,
        show [d.clause] ++ ds.map DAGResStep.clause = (d :: ds).map DAGResStep.clause from rfl]

private theorem list_getElem_append_left_opt {α : Type} (xs ys : List α) {i : Nat}
    (h : i < xs.length) : optAt (xs ++ ys) i = xs[i]? := by
  simp [optAt, List.getElem?_append_left h]

private theorem length_le_of_getElem?_eq {α : Type} {xs ys : List α}
    (h : ∀ i < xs.length, ys[i]? = xs[i]?) : xs.length ≤ ys.length := by
  by_contra hlt
  have h1 : ys.length < xs.length := Nat.lt_of_not_le hlt
  have h2 := h ys.length h1
  rw [List.getElem?_eq_none (Nat.le_refl _), List.getElem?_eq_some_iff.mpr ⟨h1, rfl⟩] at h2
  cases h2

private structure SatEntry (n : Nat) where
  clause : Clause n
  stepIdx : Nat
  deriving DecidableEq

private structure SatState {n : Nat} (F : CNF n) (w : Nat) where
  entries : List (SatEntry n)
  steps : List (DAGResStep n)
  steps_valid : dagStepsValid F [] steps = true
  steps_width : ∀ s ∈ steps, clauseWidth s.clause ≤ w
  entries_canon : ∀ e ∈ entries, IsCanonClause e.clause
  entries_width : ∀ e ∈ entries, e.clause.length ≤ w
  entries_nodup : (entries.map SatEntry.clause).Nodup
  entries_idx : ∀ e ∈ entries,
    e.stepIdx < steps.length ∧ optAt (steps.map DAGResStep.clause) e.stepIdx = some e.clause
  steps_len_le : steps.length ≤ 2 * entries.length

private def emptySatState {n : Nat} (F : CNF n) (w : Nat) : SatState F w where
  entries := []
  steps := []
  steps_valid := rfl
  steps_width := fun _ h => by cases h
  entries_canon := fun _ h => by cases h
  entries_width := fun _ h => by cases h
  entries_nodup := List.nodup_nil
  entries_idx := fun _ h => by cases h
  steps_len_le := Nat.le_refl 0

private def satAddAxiom {n : Nat} {F : CNF n} {w : Nat} (s : SatState F w)
    (a : Clause n) (ha : a ∈ F) : SatState F w :=
  let c := canonSort a
  if hcw : c.length ≤ w ∧ c ∉ s.entries.map SatEntry.clause then
    let i0 := s.steps.length
    let step1 : DAGResStep n := .axiomClause a
    let step2 : DAGResStep n := .weaken i0 c
    let steps1 := s.steps ++ [step1]
    let steps2 := steps1 ++ [step2]
    let hv1 : dagStepsValid F [] steps1 = true :=
      dagStepsValid_append_one F s.steps [] step1 s.steps_valid (decide_eq_true ha)
    let hv2 : dagStepsValid F [] steps2 = true := by
      refine dagStepsValid_append_one F steps1 [] step2 hv1 ?_
      dsimp only [DAGResStep.isValid, step2, step1, steps1]
      rw [List.nil_append, List.map_append, List.map_singleton]
      have hlen : (s.steps.map DAGResStep.clause).length = i0 := List.length_map _
      have hget : optAt (s.steps.map DAGResStep.clause ++ [a]) i0 = some a := by
        dsimp only [optAt]
        rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        rfl
      let xs := s.steps.map DAGResStep.clause ++ [a]
      change (match xs[i0]? with
        | none => false
        | some c₀ => c₀.all (fun lt => decide (lt ∈ c))) = true
      rw [show xs[i0]? = some a from hget]
      exact List.all_eq_true.mpr fun lt hlt => decide_eq_true ((mem_canonSort a lt).mpr hlt)
    let hc_canon : IsCanonClause c := isCanonClause_canonSort a
    let hc_w : clauseWidth a ≤ w := by rw [← canonSort_length_eq_width a]; exact hcw.1
    let hc_w2 : clauseWidth c ≤ w := by
      rw [isCanonClause_width_eq_length hc_canon]; exact hcw.1
    { entries := s.entries ++ [⟨c, i0 + 1⟩]
      steps := steps2
      steps_valid := hv2
      steps_width := fun st hst => by
        rcases List.mem_append.mp hst with h1 | h2
        · rcases List.mem_append.mp h1 with h0 | h1'
          · exact s.steps_width st h0
          · rw [List.mem_singleton.mp h1']; exact hc_w
        · rw [List.mem_singleton.mp h2]; exact hc_w2
      entries_canon := fun e he => by
        rcases List.mem_append.mp he with h0 | h1
        · exact s.entries_canon e h0
        · rw [List.mem_singleton.mp h1]; exact hc_canon
      entries_width := fun e he => by
        rcases List.mem_append.mp he with h0 | h1
        · exact s.entries_width e h0
        · rw [List.mem_singleton.mp h1]; exact hcw.1
      entries_nodup := by
        rw [List.map_append, List.map_singleton, List.nodup_append]
        exact ⟨s.entries_nodup, List.nodup_singleton _, fun x hx1 y hy2 heq => by
          rw [List.mem_singleton] at hy2; subst heq; subst hy2; exact hcw.2 hx1⟩
      entries_idx := fun e he => by
        rcases List.mem_append.mp he with h0 | h1
        · obtain ⟨hlt, hget⟩ := s.entries_idx e h0
          have hlt2 : e.stepIdx < steps2.length := by
            dsimp only [steps2, steps1]; rw [List.length_append, List.length_append]; omega
          refine ⟨hlt2, ?_⟩
          have hmap_lt : e.stepIdx < (s.steps.map DAGResStep.clause).length := by
            rw [List.length_map]; exact hlt
          dsimp only [steps2, steps1]
          rw [List.map_append, List.map_append, List.append_assoc,
            list_getElem_append_left_opt _ _ hmap_lt]
          exact hget
        · rw [List.mem_singleton.mp h1]
          have hlt2 : i0 + 1 < steps2.length := by
            simp only [steps2, steps1, List.length_append, List.length_singleton]; omega
          refine ⟨hlt2, ?_⟩
          dsimp only [steps2, steps1, step2, step1, optAt]
          rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton,
            List.getElem?_append_right (by simp [List.length_append, List.length_map, i0])]
          simp [List.length_append, List.length_map, i0, DAGResStep.clause]
      steps_len_le := by
        dsimp only [steps2, steps1]
        rw [List.length_append, List.length_append, List.length_append]
        simp only [List.length_singleton]
        have := s.steps_len_le
        omega }
  else s

private theorem satAddAxiom_entries_prefix {n : Nat} {F : CNF n} {w : Nat} (s : SatState F w)
    (a : Clause n) (ha : a ∈ F) :
    (∀ i < s.entries.length, (satAddAxiom s a ha).entries[i]? = s.entries[i]?) ∧
    s.entries.length ≤ (satAddAxiom s a ha).entries.length := by
  dsimp only [satAddAxiom]
  split_ifs with hcw
  · refine ⟨fun i hi => list_getElem_append_left_opt _ _ hi, ?_⟩
    rw [List.length_append, List.length_singleton]; exact Nat.le_succ _
  · exact ⟨fun _ _ => rfl, Nat.le_refl _⟩

private theorem mem_satAddAxiom {n : Nat} {F : CNF n} {w : Nat} (s : SatState F w)
    (a : Clause n) (ha : a ∈ F) :
    (∀ c ∈ s.entries.map SatEntry.clause, c ∈ (satAddAxiom s a ha).entries.map SatEntry.clause) ∧
    ((canonSort a).length ≤ w → canonSort a ∈ (satAddAxiom s a ha).entries.map SatEntry.clause) := by
  dsimp only [satAddAxiom]
  split_ifs with hcw
  · refine ⟨fun c hc => ?_, fun _ => ?_⟩
    · rw [List.map_append]; exact List.mem_append_left _ hc
    · rw [List.map_append, List.map_singleton]; exact List.mem_append_right _ List.mem_cons_self
  · refine ⟨fun _ h => h, fun hlen => ?_⟩
    by_contra hnin
    exact hcw ⟨hlen, hnin⟩

private def satAddResolved {n : Nat} {F : CNF n} {w : Nat} (s : SatState F w)
    (eL eR : SatEntry n) (heL : eL ∈ s.entries) (heR : eR ∈ s.entries) (v : Fin n) :
    SatState F w :=
  if hp : (⟨v, true⟩ : Lit n) ∈ eL.clause ∧ (⟨v, false⟩ : Lit n) ∈ eR.clause then
    let c := canonUnion (canonErase ⟨v, true⟩ eL.clause) (canonErase ⟨v, false⟩ eR.clause)
    if hcw : c.length ≤ w ∧ c ∉ s.entries.map SatEntry.clause then
      let step := DAGResStep.resolve v eL.stepIdx eR.stepIdx c
      let steps1 := s.steps ++ [step]
      let hc_canon : IsCanonClause c :=
        isCanonClause_canonUnion _ (isCanonClause_canonErase _ (s.entries_canon eR heR))
      let hspec : ∀ x, x ∈ c ↔
          (x ∈ eL.clause ∧ x ≠ ⟨v, true⟩) ∨ (x ∈ eR.clause ∧ x ≠ ⟨v, false⟩) := fun x => by
        dsimp only [c]; rw [mem_canonUnion, mem_canonErase, mem_canonErase]
      let hv1 : dagStepsValid F [] steps1 = true := by
        refine dagStepsValid_append_one F s.steps [] step s.steps_valid ?_
        dsimp only [DAGResStep.isValid, step]
        rw [List.nil_append]
        let cls := s.steps.map DAGResStep.clause
        change (match cls[eL.stepIdx]?, cls[eR.stepIdx]? with
          | some cL, some cR =>
              decide (⟨v, true⟩ ∈ cL) && decide (⟨v, false⟩ ∈ cR) &&
              cL.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
              cR.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))
          | _, _ => false) = true
        rw [show cls[eL.stepIdx]? = some eL.clause from (s.entries_idx eL heL).2,
          show cls[eR.stepIdx]? = some eR.clause from (s.entries_idx eR heR).2]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨hp.1, hp.2⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
        · by_cases heq : lt = ⟨v, true⟩
          · exact Or.inl heq
          · exact Or.inr ((hspec lt).mpr (Or.inl ⟨hlt, heq⟩))
        · by_cases heq : lt = ⟨v, false⟩
          · exact Or.inl heq
          · exact Or.inr ((hspec lt).mpr (Or.inr ⟨hlt, heq⟩))
      let hc_w : clauseWidth c ≤ w := by
        rw [isCanonClause_width_eq_length hc_canon]; exact hcw.1
      { entries := s.entries ++ [⟨c, s.steps.length⟩]
        steps := steps1
        steps_valid := hv1
        steps_width := fun st hst => by
          rcases List.mem_append.mp hst with h0 | h1
          · exact s.steps_width st h0
          · rw [List.mem_singleton.mp h1]; exact hc_w
        entries_canon := fun e he => by
          rcases List.mem_append.mp he with h0 | h1
          · exact s.entries_canon e h0
          · rw [List.mem_singleton.mp h1]; exact hc_canon
        entries_width := fun e he => by
          rcases List.mem_append.mp he with h0 | h1
          · exact s.entries_width e h0
          · rw [List.mem_singleton.mp h1]; exact hcw.1
        entries_nodup := by
          rw [List.map_append, List.map_singleton, List.nodup_append]
          exact ⟨s.entries_nodup, List.nodup_singleton _, fun x hx1 y hy2 heq => by
            rw [List.mem_singleton] at hy2; subst heq; subst hy2; exact hcw.2 hx1⟩
        entries_idx := fun e he => by
          rcases List.mem_append.mp he with h0 | h1
          · obtain ⟨hlt, hget⟩ := s.entries_idx e h0
            have hlt1 : e.stepIdx < steps1.length := by
              dsimp only [steps1]; rw [List.length_append]; omega
            refine ⟨hlt1, ?_⟩
            have hmap_lt : e.stepIdx < (s.steps.map DAGResStep.clause).length := by
              rw [List.length_map]; exact hlt
            dsimp only [steps1]
            rw [List.map_append, list_getElem_append_left_opt _ _ hmap_lt]
            exact hget
          · rw [List.mem_singleton.mp h1]
            refine ⟨by dsimp only [steps1]; rw [List.length_append, List.length_singleton]; omega, ?_⟩
            dsimp only [steps1, step, optAt]
            rw [List.map_append, List.map_singleton,
              List.getElem?_append_right (by simp [List.length_map])]
            simp [List.length_map, DAGResStep.clause]
        steps_len_le := by
          dsimp only [steps1]
          rw [List.length_append, List.length_append, List.length_singleton, List.length_singleton]
          have := s.steps_len_le
          omega }
    else s
  else s

private theorem satAddResolved_mono {n : Nat} {F : CNF n} {w : Nat} (s : SatState F w)
    (eL eR : SatEntry n) (heL : eL ∈ s.entries) (heR : eR ∈ s.entries) (v : Fin n) :
    let s' := satAddResolved s eL eR heL heR v
    (∀ i < s.entries.length, s'.entries[i]? = s.entries[i]?) ∧
    (∀ x ∈ s.entries, x ∈ s'.entries) ∧
    (∀ c ∈ s.entries.map SatEntry.clause, c ∈ s'.entries.map SatEntry.clause) ∧
    (∀ c, canonResolve? v eL.clause eR.clause = some c → c.length ≤ w →
      c ∈ s'.entries.map SatEntry.clause) := by
  dsimp only [satAddResolved]
  split_ifs with hp hcw
  · refine ⟨fun i hi => list_getElem_append_left_opt _ _ hi,
      fun _ h => List.mem_append_left _ h,
      fun _ h => by rw [List.map_append]; exact List.mem_append_left _ h,
      fun c' hc' _ => ?_⟩
    dsimp only [canonResolve?] at hc'
    simp only [hp.1, hp.2, decide_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hc'
    rw [← hc', List.map_append, List.map_singleton]
    exact List.mem_append_right _ List.mem_cons_self
  · refine ⟨fun _ _ => rfl, fun _ h => h, fun _ h => h, fun c' hc' hlen => ?_⟩
    dsimp only [canonResolve?] at hc'
    simp only [hp.1, hp.2, decide_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hc'
    rw [← hc'] at hlen ⊢
    by_contra hnin
    exact hcw ⟨hlen, hnin⟩
  · refine ⟨fun _ _ => rfl, fun _ h => h, fun _ h => h, fun c' hc' _ => ?_⟩
    exfalso
    obtain ⟨h1, h2, _, _⟩ := canonResolve?_spec (s.entries_canon eR heR) hc'
    exact hp ⟨h1, h2⟩

private def resolveVars {n : Nat} {F : CNF n} {w : Nat}
    (eL eR : SatEntry n) :
    List (Lit n) → ∀ (s : SatState F w),
      eL ∈ s.entries → eR ∈ s.entries → SatState F w
  | [], s, _, _ => s
  | l :: ls, s, heL, heR =>
      let s1 := if l.sign then satAddResolved s eL eR heL heR l.var else s
      have heL1 : eL ∈ s1.entries := by
        dsimp only [s1]; split_ifs
        · exact (satAddResolved_mono s eL eR heL heR l.var).2.1 eL heL
        · exact heL
      have heR1 : eR ∈ s1.entries := by
        dsimp only [s1]; split_ifs
        · exact (satAddResolved_mono s eL eR heL heR l.var).2.1 eR heR
        · exact heR
      resolveVars eL eR ls s1 heL1 heR1

private theorem resolveVars_mono {n : Nat} {F : CNF n} {w : Nat}
    (eL eR : SatEntry n) :
    ∀ (lits : List (Lit n)) (s : SatState F w) (heL : eL ∈ s.entries) (heR : eR ∈ s.entries),
      let s' := resolveVars eL eR lits s heL heR
      (∀ i < s.entries.length, s'.entries[i]? = s.entries[i]?) ∧
      (∀ x ∈ s.entries, x ∈ s'.entries) ∧
      (∀ c ∈ s.entries.map SatEntry.clause, c ∈ s'.entries.map SatEntry.clause) ∧
      (∀ v : Fin n, ⟨v, true⟩ ∈ lits → ∀ c, canonResolve? v eL.clause eR.clause = some c →
        c.length ≤ w → c ∈ s'.entries.map SatEntry.clause)
  | [], s, _, _ => ⟨fun _ _ => rfl, fun _ h => h, fun _ h => h, fun _ hm => by cases hm⟩
  | l :: ls, s, heL, heR => by
      dsimp only [resolveVars]
      let s1 := if l.sign then satAddResolved s eL eR heL heR l.var else s
      have hm1 :
          (∀ i < s.entries.length, s1.entries[i]? = s.entries[i]?) ∧
          (∀ x ∈ s.entries, x ∈ s1.entries) ∧
          (∀ c ∈ s.entries.map SatEntry.clause, c ∈ s1.entries.map SatEntry.clause) := by
        dsimp only [s1]; split_ifs
        · have m := satAddResolved_mono s eL eR heL heR l.var
          exact ⟨m.1, m.2.1, m.2.2.1⟩
        · exact ⟨fun _ _ => rfl, fun _ h => h, fun _ h => h⟩
      have heL1 : eL ∈ s1.entries := hm1.2.1 eL heL
      have heR1 : eR ∈ s1.entries := hm1.2.1 eR heR
      have hm2 := resolveVars_mono eL eR ls s1 heL1 heR1
      refine ⟨fun i hi => ?_, fun x hx => hm2.2.1 x (hm1.2.1 x hx),
        fun c hc => hm2.2.2.1 c (hm1.2.2 c hc), fun v hv c hc hlen => ?_⟩
      · have hi1 : i < s1.entries.length := Nat.lt_of_lt_of_le hi (length_le_of_getElem?_eq hm1.1)
        rw [hm2.1 i hi1, hm1.1 i hi]
      · rcases List.mem_cons.mp hv with heq | hmem
        · have hsign : l.sign = true := by rw [← heq]
          have hvar : l.var = v := by rw [← heq]
          have hs1_mem : c ∈ s1.entries.map SatEntry.clause := by
            dsimp only [s1]; simp only [hsign, ↓reduceIte, hvar]
            exact (satAddResolved_mono s eL eR heL heR v).2.2.2 c hc hlen
          exact hm2.2.2.1 c hs1_mem
        · exact hm2.2.2.2 v hmem c hc hlen

private def pairTwoEntries {n : Nat} {F : CNF n} {w : Nat} (s : SatState F w)
    (e1 e2 : SatEntry n) (h1 : e1 ∈ s.entries) (h2 : e2 ∈ s.entries) : SatState F w :=
  let s1 := resolveVars e1 e2 e1.clause s h1 h2
  have hm := resolveVars_mono e1 e2 e1.clause s h1 h2
  resolveVars e2 e1 e2.clause s1 (hm.2.1 e2 h2) (hm.2.1 e1 h1)

private theorem pairTwoEntries_mono {n : Nat} {F : CNF n} {w : Nat} (s : SatState F w)
    (e1 e2 : SatEntry n) (h1 : e1 ∈ s.entries) (h2 : e2 ∈ s.entries) :
    let s' := pairTwoEntries s e1 e2 h1 h2
    (∀ i < s.entries.length, s'.entries[i]? = s.entries[i]?) ∧
    (∀ x ∈ s.entries, x ∈ s'.entries) ∧
    (∀ c ∈ s.entries.map SatEntry.clause, c ∈ s'.entries.map SatEntry.clause) ∧
    (∀ v c, canonResolve? v e1.clause e2.clause = some c → c.length ≤ w →
      c ∈ s'.entries.map SatEntry.clause) ∧
    (∀ v c, canonResolve? v e2.clause e1.clause = some c → c.length ≤ w →
      c ∈ s'.entries.map SatEntry.clause) := by
  dsimp only [pairTwoEntries]
  have hm1 := resolveVars_mono e1 e2 e1.clause s h1 h2
  set s1 := resolveVars e1 e2 e1.clause s h1 h2
  have hm2 := resolveVars_mono e2 e1 e2.clause s1 (hm1.2.1 e2 h2) (hm1.2.1 e1 h1)
  refine ⟨fun i hi => ?_, fun x hx => hm2.2.1 x (hm1.2.1 x hx),
    fun c hc => hm2.2.2.1 c (hm1.2.2.1 c hc), ?_, ?_⟩
  · have hi1 : i < s1.entries.length := Nat.lt_of_lt_of_le hi (length_le_of_getElem?_eq hm1.1)
    rw [hm2.1 i hi1, hm1.1 i hi]
  · intro v c hc hlen
    have hv := (canonResolve?_spec (s.entries_canon e2 h2) hc).1
    exact hm2.2.2.1 c (hm1.2.2.2 v hv c hc hlen)
  · intro v c hc hlen
    have hv := (canonResolve?_spec (s.entries_canon e1 h1) hc).1
    exact hm2.2.2.2 v hv c hc hlen

private def pairCurWithIdx {n : Nat} {F : CNF n} {w : Nat} (cur : Nat)
    (eCur : SatEntry n) :
    ∀ (j : Nat) (s : SatState F w), eCur ∈ s.entries → j ≤ s.entries.length → SatState F w
  | 0, s, _, _ => s
  | j + 1, s, heCur, hj =>
      have hj_lt : j < s.entries.length := by omega
      let eJ := s.entries[j]
      let heJ : eJ ∈ s.entries := List.getElem_mem hj_lt
      let s1 := pairTwoEntries s eCur eJ heCur heJ
      have hm := pairTwoEntries_mono s eCur eJ heCur heJ
      have hj1 : j ≤ s1.entries.length :=
        Nat.le_trans (Nat.le_of_lt hj_lt) (length_le_of_getElem?_eq hm.1)
      pairCurWithIdx cur eCur j s1 (hm.2.1 eCur heCur) hj1

private theorem pairCurWithIdx_mono {n : Nat} {F : CNF n} {w : Nat} (cur : Nat)
    (eCur : SatEntry n) :
    ∀ (j : Nat) (s : SatState F w) (heCur : eCur ∈ s.entries) (hj : j ≤ s.entries.length),
      let s' := pairCurWithIdx cur eCur j s heCur hj
      (∀ i < s.entries.length, s'.entries[i]? = s.entries[i]?) ∧
      (∀ x ∈ s.entries, x ∈ s'.entries) ∧
      (∀ c ∈ s.entries.map SatEntry.clause, c ∈ s'.entries.map SatEntry.clause) ∧
      (∀ k, k < j → ∀ eK, s.entries[k]? = some eK →
        (∀ v c, canonResolve? v eCur.clause eK.clause = some c → c.length ≤ w →
          c ∈ s'.entries.map SatEntry.clause) ∧
        (∀ v c, canonResolve? v eK.clause eCur.clause = some c → c.length ≤ w →
          c ∈ s'.entries.map SatEntry.clause))
  | 0, s, _, _ => ⟨fun _ _ => rfl, fun _ h => h, fun _ h => h, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | j + 1, s, heCur, hj => by
      dsimp only [pairCurWithIdx]
      have hj_lt : j < s.entries.length := by omega
      let eJ := s.entries[j]
      let heJ : eJ ∈ s.entries := List.getElem_mem hj_lt
      have hm1 := pairTwoEntries_mono s eCur eJ heCur heJ
      set s1 := pairTwoEntries s eCur eJ heCur heJ
      have hj1 : j ≤ s1.entries.length :=
        Nat.le_trans (Nat.le_of_lt hj_lt) (length_le_of_getElem?_eq hm1.1)
      have hm2 := pairCurWithIdx_mono cur eCur j s1 (hm1.2.1 eCur heCur) hj1
      refine ⟨fun i hi => ?_, fun x hx => hm2.2.1 x (hm1.2.1 x hx),
        fun c hc => hm2.2.2.1 c (hm1.2.2.1 c hc), fun k hk eK heK => ?_⟩
      · have hi1 : i < s1.entries.length := Nat.lt_of_lt_of_le hi (length_le_of_getElem?_eq hm1.1)
        rw [hm2.1 i hi1, hm1.1 i hi]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · have heK1 : s1.entries[k]? = some eK := by rw [hm1.1 k (by omega)]; exact heK
          exact hm2.2.2.2 k hlt eK heK1
        · have heJ_eq : eK = eJ := by
            have h1 : s.entries[k]? = some eJ := List.getElem?_eq_some_iff.mpr ⟨hj_lt, rfl⟩
            rw [h1] at heK; injection heK with h; exact h.symm
          subst heJ_eq
          refine ⟨fun v c hc hlen => hm2.2.2.1 c (hm1.2.2.2.1 v c hc hlen),
            fun v c hc hlen => hm2.2.2.1 c (hm1.2.2.2.2 v c hc hlen)⟩

private def ClosedUpTo {n : Nat} {F : CNF n} {w : Nat} (s : SatState F w) (bound : Nat) : Prop :=
  ∀ i j : Nat, i < bound → j < bound → ∀ eI eJ,
    s.entries[i]? = some eI → s.entries[j]? = some eJ →
    ∀ v c, canonResolve? v eI.clause eJ.clause = some c → c.length ≤ w →
      c ∈ s.entries.map SatEntry.clause

private def saturateFrom {n : Nat} {F : CNF n} {w : Nat} :
    Nat → Nat → SatState F w → SatState F w
  | 0, _, s => s
  | fuel + 1, cur, s =>
      if h : cur < s.entries.length then
        let eCur := s.entries[cur]
        let s' := pairCurWithIdx cur eCur (cur + 1) s (List.getElem_mem h) h
        saturateFrom fuel (cur + 1) s'
      else s

private theorem saturateFrom_spec {n : Nat} {F : CNF n} {w : Nat} :
    ∀ (fuel cur : Nat) (s : SatState F w),
      ClosedUpTo s cur →
      cur + fuel ≥ (2 * n + 1) ^ w →
      let s' := saturateFrom fuel cur s
      (∀ c ∈ s.entries.map SatEntry.clause, c ∈ s'.entries.map SatEntry.clause) ∧
      ClosedUpTo s' s'.entries.length := by
  intro fuel
  induction fuel with
  | zero =>
      intro cur s hcl hbound
      have hge : s.entries.length ≤ cur := by
        have hcap := clause_list_length_le (s.entries.map SatEntry.clause) s.entries_nodup
          (fun c hc => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc; exact s.entries_width e he)
        rw [List.length_map] at hcap
        omega
      refine ⟨fun _ h => h, fun i j hi hj eI eJ heI heJ v c hc hlen => ?_⟩
      exact hcl i j (Nat.lt_of_lt_of_le hi hge) (Nat.lt_of_lt_of_le hj hge) eI eJ heI heJ v c hc hlen
  | succ fuel ih =>
      intro cur s hcl hbound
      dsimp only [saturateFrom]
      by_cases h : cur < s.entries.length
      · simp only [h, ↓reduceDIte]
        let eCur := s.entries[cur]
        have heCur : eCur ∈ s.entries := List.getElem_mem h
        have hm := pairCurWithIdx_mono cur eCur (cur + 1) s heCur h
        set s1 := pairCurWithIdx cur eCur (cur + 1) s heCur h
        have hcl1 : ClosedUpTo s1 (cur + 1) := by
          intro i j hi hj eI eJ heI heJ v c hres hlen
          have heCur_s : s.entries[cur]? = some eCur := List.getElem?_eq_some_iff.mpr ⟨h, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi_eq <;>
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj_eq
          · have hi_s : i < s.entries.length := Nat.lt_trans hi' h
            have hj_s : j < s.entries.length := Nat.lt_trans hj' h
            rw [hm.1 i hi_s] at heI
            rw [hm.1 j hj_s] at heJ
            exact hm.2.2.1 c (hcl i j hi' hj' eI eJ heI heJ v c hres hlen)
          · have hi_s : i < s.entries.length := Nat.lt_trans hi' h
            rw [hm.1 i hi_s] at heI
            rw [hj_eq, hm.1 cur h] at heJ
            have heJ_eq : eJ = eCur := by rw [heCur_s] at heJ; injection heJ with hh; exact hh.symm
            subst heJ_eq
            exact (hm.2.2.2 i (by omega) eI heI).2 v c hres hlen
          · have hj_s : j < s.entries.length := Nat.lt_trans hj' h
            rw [hi_eq, hm.1 cur h] at heI
            rw [hm.1 j hj_s] at heJ
            have heI_eq : eI = eCur := by rw [heCur_s] at heI; injection heI with hh; exact hh.symm
            subst heI_eq
            exact (hm.2.2.2 j (by omega) eJ heJ).1 v c hres hlen
          · rw [hi_eq, hm.1 cur h] at heI; rw [hj_eq, hm.1 cur h] at heJ
            have heI_eq : eI = eCur := by rw [heCur_s] at heI; injection heI with hh; exact hh.symm
            have heJ_eq : eJ = eCur := by rw [heCur_s] at heJ; injection heJ with hh; exact hh.symm
            subst heI_eq heJ_eq
            exact (hm.2.2.2 cur (Nat.lt_succ_self cur) eCur heCur_s).1 v c hres hlen
        have hrec := ih (cur + 1) s1 hcl1 (by omega)
        exact ⟨fun c hc => hrec.1 c (hm.2.2.1 c hc), hrec.2⟩
      · simp only [h, ↓reduceDIte]
        have hge : s.entries.length ≤ cur := Nat.le_of_not_lt h
        refine ⟨fun _ h => h, fun i j hi hj eI eJ heI heJ v c hres hlen => ?_⟩
        exact hcl i j (Nat.lt_of_lt_of_le hi hge) (Nat.lt_of_lt_of_le hj hge) eI eJ heI heJ v c
          hres hlen

private def addAllAxioms {n : Nat} (F : CNF n) (w : Nat) :
    ∀ (cs : List (Clause n)), (∀ c ∈ cs, c ∈ F) → SatState F w → SatState F w
  | [], _, s => s
  | c :: cs, hmem, s =>
      let s1 := satAddAxiom s c (hmem c List.mem_cons_self)
      addAllAxioms F w cs (fun x hx => hmem x (List.mem_cons_of_mem c hx)) s1

private theorem addAllAxioms_spec {n : Nat} (F : CNF n) (w : Nat) :
    ∀ (cs : List (Clause n)) (hmem : ∀ c ∈ cs, c ∈ F) (s : SatState F w),
      let s' := addAllAxioms F w cs hmem s
      (∀ c ∈ s.entries.map SatEntry.clause, c ∈ s'.entries.map SatEntry.clause) ∧
      (∀ a ∈ cs, (canonSort a).length ≤ w → canonSort a ∈ s'.entries.map SatEntry.clause)
  | [], _, s => ⟨fun _ h => h, fun _ ha => by cases ha⟩
  | c :: cs, hmem, s => by
      dsimp only [addAllAxioms]
      have hm1 := mem_satAddAxiom s c (hmem c List.mem_cons_self)
      have hm2 := addAllAxioms_spec F w cs
        (fun x hx => hmem x (List.mem_cons_of_mem c hx))
        (satAddAxiom s c (hmem c List.mem_cons_self))
      refine ⟨fun x hx => hm2.1 x (hm1.1 x hx), fun a ha hlen => ?_⟩
      rcases List.mem_cons.mp ha with rfl | htail
      · exact hm2.1 (canonSort a) (hm1.2 hlen)
      · exact hm2.2 a htail hlen

private def widthBoundedResCore {n : Nat} (F : CNF n) (w : Nat) : Option (DAGResProof F) :=
  if hnil : ([] : Clause n) ∈ F then
    some ⟨[.axiomClause []], by simp [dagStepsValid, DAGResStep.isValid, hnil], by simp, rfl⟩
  else if F = [] then none
  else
    let s0 := addAllAxioms F w F (fun _ h => h) (emptySatState F w)
    let sSat := saturateFrom ((2 * n + 1) ^ w) 0 s0
    match sSat.entries.find? (fun e => decide (e.clause = [])) with
    | none => none
    | some e =>
        if he : e ∈ sSat.entries ∧ e.clause = [] then
          let finStep : DAGResStep n := .weaken e.stepIdx []
          let allSteps := sSat.steps ++ [finStep]
          have hv : dagStepsValid F [] allSteps = true := by
            refine dagStepsValid_append_one F sSat.steps [] finStep sSat.steps_valid ?_
            dsimp only [DAGResStep.isValid, finStep]
            rw [List.nil_append]
            let cls := sSat.steps.map DAGResStep.clause
            change (match cls[e.stepIdx]? with
              | none => false
              | some c₀ => c₀.all (fun lt => decide (lt ∈ []))) = true
            rw [show cls[e.stepIdx]? = some e.clause from (sSat.entries_idx e he.1).2, he.2]
            rfl
          have hne : allSteps ≠ [] := by dsimp only [allSteps]; simp
          have hlast : (allSteps.getLast hne).clause = [] := by
            dsimp only [allSteps]
            rw [List.getLast_append_singleton]
            rfl
          some ⟨allSteps, hv, hne, hlast⟩
        else none

/-- Constructive width-`w` bounded resolution search: returns a valid `DAGResProof F` of width
`≤ w` and size `≤ (2 * n + 1) ^ (min w (2 * n) + 1)` whenever one exists of width `≤ w`. -/
def widthBoundedResSearch {n : Nat} (F : CNF n) (w : Nat) : Option (DAGResProof F) :=
  widthBoundedResCore F (min w (2 * n))

private theorem widthBoundedResCore_props {n : Nat} {F : CNF n} {w : Nat} {π : DAGResProof F}
    (h : widthBoundedResCore F w = some π) :
    π.width ≤ w ∧ π.size ≤ (2 * n + 1) ^ (w + 1) := by
  dsimp only [widthBoundedResCore] at h
  by_cases hnil : ([] : Clause n) ∈ F
  · simp only [hnil, ↓reduceDIte, Option.some.injEq] at h
    subst h
    refine ⟨?_, ?_⟩
    · refine dagStepsWidth_le_of_all fun st hst => ?_
      rw [List.mem_singleton.mp hst]; exact Nat.zero_le w
    · simp only [DAGResProof.size, List.length_singleton]
      exact Nat.one_le_pow (w + 1) (2 * n + 1) (by omega)
  · by_cases hEmpty : F = []
    · simp only [hnil, ↓reduceDIte, hEmpty, ↓reduceIte] at h
      cases h
    · simp only [hnil, ↓reduceDIte, hEmpty, ↓reduceIte] at h
      have hn_pos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exfalso
          cases F with
          | nil => exact hEmpty rfl
          | cons c cs =>
              cases c with
              | nil => exact hnil List.mem_cons_self
              | cons lt _ => exact lt.var.elim0
        · exact hpos
      set s0 := addAllAxioms F w F (fun _ h => h) (emptySatState F w)
      set sSat := saturateFrom ((2 * n + 1) ^ w) 0 s0
      cases hfind : sSat.entries.find? (fun e => decide (e.clause = [])) with
      | none => rw [hfind] at h; cases h
      | some e =>
          rw [hfind] at h
          dsimp only at h
          split_ifs at h with he
          injection h with heq; subst heq
          refine ⟨?_, ?_⟩
          · refine dagStepsWidth_le_of_all fun st hst => ?_
            rcases List.mem_append.mp hst with h1 | h2
            · exact sSat.steps_width st h1
            · rw [List.mem_singleton.mp h2]; exact Nat.zero_le w
          · dsimp only [DAGResProof.size]
            rw [List.length_append, List.length_singleton]
            have hcard := clause_list_length_le (sSat.entries.map SatEntry.clause) sSat.entries_nodup
              (fun c hc => by obtain ⟨e', he', rfl⟩ := List.mem_map.mp hc; exact sSat.entries_width e' he')
            rw [List.length_map] at hcard
            have hlen := sSat.steps_len_le
            have h2n1 : 3 ≤ 2 * n + 1 := by omega
            have hpow1 : 1 ≤ (2 * n + 1) ^ w := Nat.one_le_pow w (2 * n + 1) (by omega)
            have hmul : 3 * (2 * n + 1) ^ w ≤ (2 * n + 1) ^ (w + 1) := by
              rw [Nat.pow_succ']
              exact Nat.mul_le_mul_right ((2 * n + 1) ^ w) h2n1
            change sSat.steps.length + 1 ≤ (2 * n + 1) ^ (w + 1)
            omega

private theorem dagSteps_subsumed_by_saturated {n : Nat} {F : CNF n} {w : Nat}
    (s : SatState F w)
    (hax : ∀ a ∈ F, clauseWidth a ≤ w → canonSort a ∈ s.entries.map SatEntry.clause)
    (hcl : ClosedUpTo s s.entries.length) :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid F prev steps = true →
      (∀ st ∈ steps, clauseWidth st.clause ≤ w) →
      (∀ c₀ ∈ prev, ∃ e ∈ s.entries, ∀ x ∈ e.clause, x ∈ c₀) →
      ∀ c ∈ prev ++ steps.map DAGResStep.clause, ∃ e ∈ s.entries, ∀ x ∈ e.clause, x ∈ c
  | [], prev, _, _, hprev => by simpa using hprev
  | st :: ss, prev, hval, hwd, hprev => by
      dsimp only [dagStepsValid] at hval
      rw [Bool.and_eq_true] at hval
      have hst_sub : ∃ e ∈ s.entries, ∀ x ∈ e.clause, x ∈ st.clause := by
        have hst_w : clauseWidth st.clause ≤ w := hwd st List.mem_cons_self
        cases st with
        | axiomClause a =>
            have ha : a ∈ F := of_decide_eq_true hval.1
            have hmem := hax a ha hst_w
            obtain ⟨e, he, he_eq⟩ := List.mem_map.mp hmem
            refine ⟨e, he, fun x hx => ?_⟩
            rw [he_eq] at hx
            exact (mem_canonSort a x).mp hx
        | weaken idx c =>
            dsimp only [DAGResStep.isValid] at hval
            rcases hget : prev[idx]? with _ | c0
            · rw [hget] at hval; cases hval.1
            · rw [hget] at hval
              have hsub0 : ∀ x ∈ c0, x ∈ c := fun x hx =>
                of_decide_eq_true (List.all_eq_true.mp hval.1 x hx)
              obtain ⟨e, he, hes⟩ := hprev c0 (List.mem_of_getElem? hget)
              exact ⟨e, he, fun x hx => hsub0 x (hes x hx)⟩
        | resolve v iL iR c =>
            have hv := hval.1
            dsimp only [DAGResStep.isValid] at hv
            rcases hgL : prev[iL]? with _ | cL
            · rw [hgL] at hv; cases hv
            · rcases hgR : prev[iR]? with _ | cR
              · rw [hgL, hgR] at hv; cases hv
              · rw [hgL, hgR] at hv
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                  Bool.or_eq_true] at hv
                obtain ⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩ := hv
                obtain ⟨eL, heL, heL_sub⟩ := hprev cL (List.mem_of_getElem? hgL)
                obtain ⟨eR, heR, heR_sub⟩ := hprev cR (List.mem_of_getElem? hgR)
                by_cases hpL : (⟨v, true⟩ : Lit n) ∈ eL.clause
                · by_cases hpR : (⟨v, false⟩ : Lit n) ∈ eR.clause
                  · have hres : canonResolve? v eL.clause eR.clause =
                        some (canonUnion (canonErase ⟨v, true⟩ eL.clause)
                          (canonErase ⟨v, false⟩ eR.clause)) := by
                      dsimp only [canonResolve?]
                      simp [hpL, hpR]
                    set d := canonUnion (canonErase ⟨v, true⟩ eL.clause)
                      (canonErase ⟨v, false⟩ eR.clause)
                    have hd_sub : ∀ x ∈ d, x ∈ c := by
                      intro x hx
                      obtain ⟨_, _, _, hspec⟩ := canonResolve?_spec (s.entries_canon eR heR) hres
                      rcases (hspec x).mp hx with ⟨hxL, hne⟩ | ⟨hxR, hne⟩
                      · rcases hsubL x (heL_sub x hxL) with heq | hc
                        · exact absurd heq hne
                        · exact hc
                      · rcases hsubR x (heR_sub x hxR) with heq | hc
                        · exact absurd heq hne
                        · exact hc
                    have hd_canon : IsCanonClause d :=
                      isCanonClause_canonUnion _ (isCanonClause_canonErase _ (s.entries_canon eR heR))
                    have hd_len : d.length ≤ w := by
                      have hd_le : d.length ≤ (dedupLits c).length :=
                        nodup_length_le_of_subset d (dedupLits c) (isCanonClause_nodup hd_canon)
                          (fun x hx => mem_dedupLits.mpr (hd_sub x hx))
                      exact Nat.le_trans hd_le hst_w
                    obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem heL
                    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem heR
                    have hmem_d := hcl i j hi_lt hj_lt eL eR
                      (List.getElem?_eq_some_iff.mpr ⟨hi_lt, hi_eq⟩)
                      (List.getElem?_eq_some_iff.mpr ⟨hj_lt, hj_eq⟩)
                      v d hres hd_len
                    obtain ⟨e, he, he_eq⟩ := List.mem_map.mp hmem_d
                    exact ⟨e, he, fun x hx => hd_sub x (he_eq ▸ hx)⟩
                  · refine ⟨eR, heR, fun x hx => ?_⟩
                    rcases hsubR x (heR_sub x hx) with rfl | hc
                    · exact absurd hx hpR
                    · exact hc
                · refine ⟨eL, heL, fun x hx => ?_⟩
                  rcases hsubL x (heL_sub x hx) with rfl | hc
                  · exact absurd hx hpL
                  · exact hc
      have hprev' : ∀ c₀ ∈ prev ++ [st.clause], ∃ e ∈ s.entries, ∀ x ∈ e.clause, x ∈ c₀ := by
        intro c₀ hc₀
        rcases List.mem_append.mp hc₀ with h1 | h2
        · exact hprev c₀ h1
        · rw [List.mem_singleton.mp h2]; exact hst_sub
      have hrec := dagSteps_subsumed_by_saturated s hax hcl ss (prev ++ [st.clause]) hval.2
        (fun x hx => hwd x (List.mem_cons_of_mem st hx)) hprev'
      intro c hc
      have hc' : c ∈ (prev ++ [st.clause]) ++ ss.map DAGResStep.clause := by
        simpa [List.append_assoc] using hc
      exact hrec c hc'

private theorem widthBoundedResCore_complete {n : Nat} {F : CNF n} {w : Nat}
    (π : DAGResProof F) (hw : π.width ≤ w) :
    (widthBoundedResCore F w).isSome = true := by
  dsimp only [widthBoundedResCore]
  by_cases hnil : ([] : Clause n) ∈ F
  · simp [hnil]
  · by_cases hEmpty : F = []
    · exfalso
      subst hEmpty
      have hunsat := dagRes_sound π
      have heval : CNF.eval ([] : CNF n) (fun _ => false) = true := rfl
      rw [hunsat (fun _ => false)] at heval
      cases heval
    · simp only [hnil, ↓reduceDIte, hEmpty, ↓reduceIte]
      set s0 := addAllAxioms F w F (fun _ h => h) (emptySatState F w)
      set sSat := saturateFrom ((2 * n + 1) ^ w) 0 s0
      have hs0 := addAllAxioms_spec F w F (fun _ h => h) (emptySatState F w)
      have hsat := saturateFrom_spec ((2 * n + 1) ^ w) 0 s0
        (fun _ _ h0 => absurd h0 (Nat.not_lt_zero _)) (by omega)
      have hax : ∀ a ∈ F, clauseWidth a ≤ w → canonSort a ∈ sSat.entries.map SatEntry.clause := by
        intro a ha hwa
        rw [← canonSort_length_eq_width a] at hwa
        exact hsat.1 _ (hs0.2 a ha hwa)
      have hsub_all := dagSteps_subsumed_by_saturated sSat hax hsat.2 π.steps [] π.valid
        (fun st hst => Nat.le_trans (clauseWidth_le_dagStepsWidth hst) hw)
        (fun _ hc => by cases hc)
      have hnil_mem : [] ∈ [] ++ π.steps.map DAGResStep.clause := by
        rw [List.nil_append]
        have hgl : π.steps.getLast π.nonempty ∈ π.steps := List.getLast_mem π.nonempty
        rw [← π.last_nil]
        exact List.mem_map_of_mem hgl
      obtain ⟨e, he, he_sub⟩ := hsub_all [] hnil_mem
      have he_nil : e.clause = [] := by
        cases h : e.clause with
        | nil => rfl
        | cons x _ => exact False.elim (by cases he_sub x (h ▸ List.mem_cons_self))
      cases hfind : sSat.entries.find? (fun e' => decide (e'.clause = [])) with
      | some e' =>
          have he' : e' ∈ sSat.entries := List.mem_of_find?_eq_some hfind
          have he'_nil : e'.clause = [] :=
            of_decide_eq_true (List.find?_eq_some_iff_append.mp hfind).1
          have he'' : e' ∈ (saturateFrom ((2 * n + 1) ^ w) 0
              (addAllAxioms F w F (fun _ h => h) (emptySatState F w))).entries := he'
          simp [he'', he'_nil]
      | none =>
          exfalso
          have hn := List.find?_eq_none.mp hfind e he
          simp [he_nil] at hn

/-- **Soundness & Exact Size/Width Guarantee of `widthBoundedResSearch` (`[propext, Quot.sound]`):**
every returned `π'` is a valid `DAGResProof F` with `π'.width ≤ w` and
`π'.size ≤ (2 * n + 1) ^ (min w (2 * n) + 1)`, certifying `F.Unsatisfiable` and
`OptimalProofSystems.unSatWord`. -/
theorem widthBoundedResSearch_sound {n : Nat} {F : CNF n} {w : Nat} {π' : DAGResProof F}
    (h : widthBoundedResSearch F w = some π') :
    π'.width ≤ w ∧
    π'.size ≤ (2 * n + 1) ^ (min w (2 * n) + 1) ∧
    F.Unsatisfiable ∧
    OptimalProofSystems.unSatWord (encodeFormula F.toFormula) = true := by
  obtain ⟨hw, hsz⟩ := widthBoundedResCore_props h
  exact ⟨Nat.le_trans hw (Nat.min_le_left w (2 * n)), hsz, dagRes_sound π',
    dagRes_sound_unSatWord π'⟩

/-- **Width Completeness of `widthBoundedResSearch` (`[propext, Quot.sound]`):**
whenever `F` admits any `DAGResProof` `π` of width `≤ w`, `widthBoundedResSearch F w` succeeds
and returns a valid `DAGResProof F` of width `≤ w` and size `≤ (2 * n + 1) ^ (min w (2 * n) + 1)`. -/
theorem widthBoundedResSearch_complete_of_width {n : Nat} {F : CNF n} {w : Nat}
    (π : DAGResProof F) (hw : π.width ≤ w) :
    ∃ π' : DAGResProof F,
      widthBoundedResSearch F w = some π' ∧
      π'.width ≤ w ∧
      π'.size ≤ (2 * n + 1) ^ (min w (2 * n) + 1) := by
  have hweff : π.width ≤ min w (2 * n) := Nat.le_min.mpr ⟨hw, π.width_le_two_mul⟩
  have hok := widthBoundedResCore_complete π hweff
  rw [Option.isSome_iff_exists] at hok
  obtain ⟨π', hπ'⟩ := hok
  obtain ⟨hw', hsz', _, _⟩ := widthBoundedResSearch_sound hπ'
  exact ⟨π', hπ', hw', hsz'⟩

/-! ## Section 3: Explicit Step Count & Sub-Exponential `BSW` Automation Theorem -/

private def pairTwoEntriesSteps {n : Nat} (e1 e2 : SatEntry n) : Nat :=
  e1.clause.length + e2.clause.length

private def pairCurWithIdxSteps {n : Nat} {F : CNF n} {w : Nat} (cur : Nat)
    (eCur : SatEntry n) :
    ∀ (j : Nat) (s : SatState F w), eCur ∈ s.entries → j ≤ s.entries.length → Nat
  | 0, _, _, _ => 0
  | j + 1, s, heCur, hj =>
      have hj_lt : j < s.entries.length := by omega
      let eJ := s.entries[j]
      let heJ : eJ ∈ s.entries := List.getElem_mem hj_lt
      let s1 := pairTwoEntries s eCur eJ heCur heJ
      have hm := pairTwoEntries_mono s eCur eJ heCur heJ
      have hj1 : j ≤ s1.entries.length :=
        Nat.le_trans (Nat.le_of_lt hj_lt) (length_le_of_getElem?_eq hm.1)
      pairTwoEntriesSteps eCur eJ + pairCurWithIdxSteps cur eCur j s1 (hm.2.1 eCur heCur) hj1

private theorem pairCurWithIdxSteps_bound {n : Nat} {F : CNF n} {w : Nat} (cur : Nat)
    (eCur : SatEntry n) (hw_e : eCur.clause.length ≤ w) :
    ∀ (j : Nat) (s : SatState F w) (heCur : eCur ∈ s.entries) (hj : j ≤ s.entries.length),
      pairCurWithIdxSteps cur eCur j s heCur hj ≤ j * (2 * w)
  | 0, _, _, _ => by simp [pairCurWithIdxSteps]
  | j + 1, s, heCur, hj => by
      dsimp only [pairCurWithIdxSteps, pairTwoEntriesSteps]
      have hj_lt : j < s.entries.length := by omega
      have heJ : s.entries[j] ∈ s.entries := List.getElem_mem hj_lt
      have hw_j : s.entries[j].clause.length ≤ w := s.entries_width s.entries[j] heJ
      have hwe : (pairTwoEntries s eCur s.entries[j] heCur heJ).entries.length ≥ j :=
        Nat.le_trans (Nat.le_of_lt hj_lt)
          (length_le_of_getElem?_eq (pairTwoEntries_mono s eCur s.entries[j] heCur heJ).1)
      have hih := pairCurWithIdxSteps_bound cur eCur hw_e j
        (pairTwoEntries s eCur s.entries[j] heCur heJ)
        ((pairTwoEntries_mono s eCur s.entries[j] heCur heJ).2.1 eCur heCur) hwe
      have hdist : (j + 1) * (2 * w) = (2 * w) + j * (2 * w) := by ring
      omega

private def saturateFromSteps {n : Nat} {F : CNF n} {w : Nat} :
    Nat → Nat → SatState F w → Nat
  | 0, _, _ => 1
  | fuel + 1, cur, s =>
      if h : cur < s.entries.length then
        let eCur := s.entries[cur]
        let s' := pairCurWithIdx cur eCur (cur + 1) s (List.getElem_mem h) h
        1 + pairCurWithIdxSteps cur eCur (cur + 1) s (List.getElem_mem h) h +
          saturateFromSteps fuel (cur + 1) s'
      else 1

private theorem saturateFromSteps_bound {n : Nat} {F : CNF n} {w : Nat} :
    ∀ (fuel cur : Nat) (s : SatState F w),
      saturateFromSteps fuel cur s ≤ fuel * ((2 * n + 1) ^ w * (2 * w) + 1) + 1
  | 0, _, _ => by simp [saturateFromSteps]
  | fuel + 1, cur, s => by
      dsimp only [saturateFromSteps]
      by_cases h : cur < s.entries.length
      · simp only [h, ↓reduceDIte]
        have hstep := pairCurWithIdxSteps_bound cur s.entries[cur]
          (s.entries_width s.entries[cur] (List.getElem_mem h)) (cur + 1) s
          (List.getElem_mem h) h
        have hcard := clause_list_length_le (s.entries.map SatEntry.clause) s.entries_nodup
          (fun c hc => by obtain ⟨e', he', rfl⟩ := List.mem_map.mp hc; exact s.entries_width e' he')
        rw [List.length_map] at hcard
        have hcur1 : cur + 1 ≤ (2 * n + 1) ^ w := Nat.le_trans h hcard
        have hpair_le : pairCurWithIdxSteps cur s.entries[cur] (cur + 1) s (List.getElem_mem h) h ≤
            (2 * n + 1) ^ w * (2 * w) :=
          Nat.le_trans hstep (Nat.mul_le_mul_right (2 * w) hcur1)
        have hrec := saturateFromSteps_bound fuel (cur + 1)
          (pairCurWithIdx cur s.entries[cur] (cur + 1) s (List.getElem_mem h) h)
        have hdist : (fuel + 1) * ((2 * n + 1) ^ w * (2 * w) + 1) + 1 =
            ((2 * n + 1) ^ w * (2 * w) + 1) + (fuel * ((2 * n + 1) ^ w * (2 * w) + 1) + 1) := by
          ring
        omega
      · simp only [h, ↓reduceDIte]
        exact Nat.le_add_left 1 _

/-- Exact computable step count of `widthBoundedResSearch F w`. -/
def widthBoundedResSteps {n : Nat} (F : CNF n) (w : Nat) : Nat :=
  let wEff := min w (2 * n)
  if ([] : Clause n) ∈ F ∨ F = [] then F.length + 1
  else
    let s0 := addAllAxioms F wEff F (fun _ h => h) (emptySatState F wEff)
    (F.length + 1) + saturateFromSteps ((2 * n + 1) ^ wEff) 0 s0

/-- **Polynomial-in-`(2n+2)^{2w}` Step Bound (`widthBoundedResSteps_bound`):**
for all `n, w : Nat` and `F : CNF n`, letting `wEff := min w (2 * n)`, `widthBoundedResSteps F w`
is bounded by `(F.length + 1) * (2 * n + 2) ^ (2 * wEff + 3) = O(|F| · n^{2w})`. -/
theorem widthBoundedResSteps_bound {n : Nat} (F : CNF n) (w : Nat) :
    widthBoundedResSteps F w ≤ (F.length + 1) * (2 * n + 2) ^ (2 * min w (2 * n) + 3) := by
  dsimp only [widthBoundedResSteps]
  set wEff := min w (2 * n)
  have hwEff : wEff ≤ 2 * n := Nat.min_le_right w (2 * n)
  by_cases hnil : ([] : Clause n) ∈ F ∨ F = []
  · simp only [hnil, ↓reduceIte]
    have hpow1 : 1 ≤ (2 * n + 2) ^ (2 * wEff + 3) := Nat.one_le_pow _ _ (by omega)
    exact Nat.le_mul_of_pos_right (F.length + 1) hpow1
  · simp only [hnil, ↓reduceIte]
    have hsat := saturateFromSteps_bound ((2 * n + 1) ^ wEff) 0
      (addAllAxioms F wEff F (fun _ h => h) (emptySatState F wEff))
    set K := (2 * n + 1) ^ wEff
    have hK_le : K ≤ (2 * n + 2) ^ wEff := Nat.pow_le_pow_left (by omega) wEff
    have h4n1 : 2 * wEff + 1 ≤ (2 * n + 2) ^ 2 := by
      have hsq : (2 * n + 2) ^ 2 = 4 * n * n + 8 * n + 4 := by ring
      nlinarith [hwEff]
    have hinner : K * (2 * wEff) + 1 ≤ (2 * n + 2) ^ wEff * (2 * n + 2) ^ 2 := by
      have h1 : K * (2 * wEff) + 1 ≤ (2 * n + 2) ^ wEff * (2 * wEff + 1) := by
        have hpos : 1 ≤ (2 * n + 2) ^ wEff := Nat.one_le_pow _ _ (by omega)
        have hkm := Nat.mul_le_mul_right (2 * wEff) hK_le
        have hmul_add : (2 * n + 2) ^ wEff * (2 * wEff + 1) =
            (2 * n + 2) ^ wEff * (2 * wEff) + (2 * n + 2) ^ wEff := by ring
        omega
      exact Nat.le_trans h1 (Nat.mul_le_mul_left _ h4n1)
    have hprod : K * (K * (2 * wEff) + 1) + 1 ≤ (2 * n + 2) ^ (2 * wEff + 2) + 1 := by
      have h1 : K * (K * (2 * wEff) + 1) ≤ (2 * n + 2) ^ wEff * ((2 * n + 2) ^ wEff * (2 * n + 2) ^ 2) :=
        Nat.mul_le_mul hK_le hinner
      have hexp : (2 * n + 2) ^ wEff * ((2 * n + 2) ^ wEff * (2 * n + 2) ^ 2) =
          (2 * n + 2) ^ (2 * wEff + 2) := by
        rw [← Nat.pow_add, ← Nat.pow_add, show wEff + (wEff + 2) = 2 * wEff + 2 by omega]
      omega
    have hwrap : (F.length + 1) + ((2 * n + 2) ^ (2 * wEff + 2) + 1) ≤
        (F.length + 1) * (2 * n + 2) ^ (2 * wEff + 3) := by
      set X := (2 * n + 2) ^ (2 * wEff + 2)
      have hpow4 : 4 ≤ X :=
        Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
          (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ 2 * wEff + 2))
            (Nat.pow_le_pow_left (by omega : 2 ≤ 2 * n + 2) (2 * wEff + 2)))
      have h3m : (2 * n + 2) ^ (2 * wEff + 3) = (2 * n + 2) * X := by
        rw [Nat.pow_succ']
      have h2le : 2 ≤ 2 * n + 2 := by omega
      have hFl : 1 ≤ F.length + 1 := by omega
      have h2X : 2 * X ≤ (2 * n + 2) * X := Nat.mul_le_mul_right X h2le
      have hFX : 2 * ((F.length + 1) * X) ≤ (F.length + 1) * ((2 * n + 2) * X) := by
        rw [Nat.mul_left_comm 2 (F.length + 1) X]
        exact Nat.mul_le_mul_left (F.length + 1) h2X
      have h1X : (F.length + 1) * 4 ≤ (F.length + 1) * X := Nat.mul_le_mul_left (F.length + 1) hpow4
      have h1Y : 1 * X ≤ (F.length + 1) * X := Nat.mul_le_mul_right X hFl
      rw [h3m]
      omega
    omega

private def bswAutoFrom {n : Nat} (F : CNF n) (cur rem : Nat) : Option (DAGResProof F) :=
  match widthBoundedResSearch F cur with
  | some π => some π
  | none =>
      match rem with
      | 0 => none
      | r + 1 => bswAutoFrom F (cur + 1) r

/-- Iterative width-increasing Ben-Sasson–Wigderson (`2001`) automator trying width budgets
`0, 1, ..., maxW`. -/
def bswWidthAutomate {n : Nat} (F : CNF n) (maxW : Nat) : Option (DAGResProof F) :=
  bswAutoFrom F 0 maxW

private def bswAutoStepsFrom {n : Nat} (F : CNF n) (cur rem : Nat) : Nat :=
  widthBoundedResSteps F cur +
    match widthBoundedResSearch F cur with
    | some _ => 0
    | none =>
        match rem with
        | 0 => 0
        | r + 1 => bswAutoStepsFrom F (cur + 1) r

/-- Total search steps executed by `bswWidthAutomate F maxW`. -/
def bswWidthAutomateSteps {n : Nat} (F : CNF n) (maxW : Nat) : Nat :=
  bswAutoStepsFrom F 0 maxW

private theorem bswAutoFrom_sound {n : Nat} {F : CNF n} :
    ∀ (cur rem : Nat) {π : DAGResProof F},
      bswAutoFrom F cur rem = some π →
      ∃ w, cur ≤ w ∧ w ≤ cur + rem ∧ widthBoundedResSearch F w = some π := by
  intro cur rem
  induction rem generalizing cur with
  | zero =>
      intro π h
      unfold bswAutoFrom at h
      cases hs : widthBoundedResSearch F cur with
      | none => rw [hs] at h; cases h
      | some π₀ =>
          rw [hs] at h; injection h with heq; subst heq
          exact ⟨cur, Nat.le_refl _, Nat.le_refl _, hs⟩
  | succ rem ih =>
      intro π h
      unfold bswAutoFrom at h
      cases hs : widthBoundedResSearch F cur with
      | some π₀ =>
          rw [hs] at h; injection h with heq; subst heq
          exact ⟨cur, Nat.le_refl _, by omega, hs⟩
      | none =>
          rw [hs] at h
          obtain ⟨w, hw1, hw2, hws⟩ := ih (cur + 1) h
          exact ⟨w, by omega, by omega, hws⟩

private theorem bswAutoFrom_complete {n : Nat} {F : CNF n} :
    ∀ (rem cur wTarget : Nat),
      cur ≤ wTarget →
      wTarget ≤ cur + rem →
      (widthBoundedResSearch F wTarget).isSome = true →
      ∃ w ≤ wTarget, ∃ π : DAGResProof F,
        bswAutoFrom F cur rem = some π ∧ widthBoundedResSearch F w = some π := by
  intro rem
  induction rem with
  | zero =>
      intro cur wTarget h1 h2 hok
      have heq : cur = wTarget := by omega
      subst heq
      rw [Option.isSome_iff_exists] at hok
      obtain ⟨π, hπ⟩ := hok
      refine ⟨cur, Nat.le_refl _, π, ?_, hπ⟩
      unfold bswAutoFrom; rw [hπ]
  | succ rem ih =>
      intro cur wTarget h1 h2 hok
      cases hs : widthBoundedResSearch F cur with
      | some π =>
          exact ⟨cur, h1, π, by unfold bswAutoFrom; rw [hs], hs⟩
      | none =>
          have hlt : cur < wTarget := by
            rcases Nat.eq_or_lt_of_le h1 with rfl | hlt'
            · rw [Option.isSome_iff_exists] at hok
              obtain ⟨π, hπ⟩ := hok
              rw [hs] at hπ; cases hπ
            · exact hlt'
          obtain ⟨w, hw_le, π, hrec, hws⟩ := ih (cur + 1) wTarget hlt (by omega) hok
          refine ⟨w, hw_le, π, ?_, hws⟩
          unfold bswAutoFrom; rw [hs]; exact hrec

private theorem bswAutoStepsFrom_bound_target {n : Nat} (F : CNF n) :
    ∀ (rem cur wTarget : Nat),
      cur ≤ wTarget →
      wTarget ≤ cur + rem →
      (widthBoundedResSearch F wTarget).isSome = true →
      bswAutoStepsFrom F cur rem ≤
        (wTarget - cur + 1) * (F.length + 1) *
          (2 * n + 2) ^ (2 * min wTarget (2 * n) + 3) := by
  intro rem
  induction rem with
  | zero =>
      intro cur wTarget h1 h2 _
      have heq : cur = wTarget := by omega
      subst heq
      unfold bswAutoStepsFrom
      have h0 := widthBoundedResSteps_bound F cur
      cases widthBoundedResSearch F cur <;>
        simp only [Nat.add_zero, Nat.sub_self, Nat.zero_add, Nat.one_mul] <;> exact h0
  | succ rem ih =>
      intro cur wTarget h1 h2 hok
      unfold bswAutoStepsFrom
      have hcur := widthBoundedResSteps_bound F cur
      have hmin_le : min cur (2 * n) ≤ min wTarget (2 * n) := by omega
      have hpow_le : (2 * n + 2) ^ (2 * min cur (2 * n) + 3) ≤
          (2 * n + 2) ^ (2 * min wTarget (2 * n) + 3) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hcur' : widthBoundedResSteps F cur ≤
          (F.length + 1) * (2 * n + 2) ^ (2 * min wTarget (2 * n) + 3) :=
        Nat.le_trans hcur (Nat.mul_le_mul_left _ hpow_le)
      cases hs : widthBoundedResSearch F cur with
      | some _ =>
          dsimp only
          rw [Nat.add_zero]
          have hpos : 1 ≤ wTarget - cur + 1 := by omega
          have h1mul := Nat.le_mul_of_pos_left
            ((F.length + 1) * (2 * n + 2) ^ (2 * min wTarget (2 * n) + 3)) hpos
          rw [Nat.mul_assoc]
          exact Nat.le_trans hcur' h1mul
      | none =>
          dsimp only
          have hlt : cur < wTarget := by
            rcases Nat.eq_or_lt_of_le h1 with rfl | hlt'
            · rw [Option.isSome_iff_exists] at hok
              obtain ⟨π, hπ⟩ := hok
              rw [hs] at hπ; cases hπ
            · exact hlt'
          have hih := ih (cur + 1) wTarget hlt (by omega) hok
          have hdiff : wTarget - cur + 1 = 1 + (wTarget - (cur + 1) + 1) := by omega
          rw [hdiff]
          have hdist : (1 + (wTarget - (cur + 1) + 1)) * (F.length + 1) *
              (2 * n + 2) ^ (2 * min wTarget (2 * n) + 3) =
              (F.length + 1) * (2 * n + 2) ^ (2 * min wTarget (2 * n) + 3) +
              (wTarget - (cur + 1) + 1) * (F.length + 1) *
                (2 * n + 2) ^ (2 * min wTarget (2 * n) + 3) := by ring
          omega

/-- **Ben-Sasson–Wigderson (`JACM 2001`) Sub-Exponential DAG Resolution Automation Theorem
(`bsw_subexp_automates_dagRes`):**
1. *Choice-free soundness:* every `π'` returned by `bswWidthAutomate F maxW` is a valid
   `DAGResProof F` of width `≤ maxW` and size `≤ (2 * n + 1) ^ (min maxW (2 * n) + 1)`, certifying
   `F.Unsatisfiable` and `OptimalProofSystems.unSatWord`.
2. *Sub-exponential automation (`n ^ {O(\sqrt{n \log S} + k)}` on `k`-CNFs):* for ANY
   `π : DAGResProof F` of size `S := π.size`, letting
   `wStar := min (cnfWidth F + Nat.sqrt (8 * n * (Nat.log2 S + 1))) (2 * n)`,
   `bswWidthAutomate F wStar` succeeds constructively (`[propext, Quot.sound]`, zero `choice`) and
   returns `π' : DAGResProof F` with `π'.width ≤ wStar` and `π'.size ≤ (2 * n + 1) ^ (wStar + 1)`
   in total search steps at most `(F.length + 1) * (2 * n + 2) ^ (2 * wStar + 4)`. -/
theorem bsw_subexp_automates_dagRes {n : Nat} (F : CNF n) :
    (∀ (maxW : Nat) (π' : DAGResProof F),
      bswWidthAutomate F maxW = some π' →
      π'.width ≤ maxW ∧
      π'.size ≤ (2 * n + 1) ^ (min maxW (2 * n) + 1) ∧
      F.Unsatisfiable ∧
      OptimalProofSystems.unSatWord (encodeFormula F.toFormula) = true) ∧
    (∀ π : DAGResProof F,
      let wStar := min (cnfWidth F + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))) (2 * n)
      ∃ π' : DAGResProof F,
        bswWidthAutomate F wStar = some π' ∧
        π'.width ≤ wStar ∧
        π'.size ≤ (2 * n + 1) ^ (wStar + 1) ∧
        bswWidthAutomateSteps F wStar ≤
          (F.length + 1) * (2 * n + 2) ^ (2 * wStar + 4)) := by
  refine ⟨?_, ?_⟩
  · intro maxW π' h
    obtain ⟨w, _, hw_le, hws⟩ := bswAutoFrom_sound 0 maxW h
    obtain ⟨hw', hsz', hunsat, hword⟩ := widthBoundedResSearch_sound hws
    have hmin_le : min w (2 * n) ≤ min maxW (2 * n) := by omega
    exact ⟨Nat.le_trans hw' (by omega),
      Nat.le_trans hsz' (Nat.pow_le_pow_right (by omega) (by omega)), hunsat, hword⟩
  · intro π
    let wRaw := cnfWidth F + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))
    let wStar := min wRaw (2 * n)
    have hokTarget : (widthBoundedResSearch F wStar).isSome = true := by
      cases hs : widthBoundedResSearch F wStar with
      | some _ => rfl
      | none =>
          exfalso
          have hmin : ∀ π' : DAGResProof F, wStar + 1 ≤ π'.width := by
            intro π'
            by_contra hlt
            have hle : π'.width ≤ wStar := Nat.lt_succ_iff.mp (Nat.lt_of_not_le hlt)
            obtain ⟨_, hsome, _, _⟩ := widthBoundedResSearch_complete_of_width π' hle
            rw [hsome] at hs; cases hs
          rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · have hwe : π.width ≤ wStar := by
              have hle2n := π.width_le_two_mul
              rw [Nat.mul_zero] at hle2n
              omega
            have hlt := hmin π
            omega
          · have hgt : wRaw < wStar + 1 := by
              by_cases hcmp : wRaw ≤ 2 * n
              · simp [wStar, Nat.min_eq_left hcmp]
              · have hge2n : 2 * n < wStar + 1 := by simp [wStar, Nat.min_eq_right (Nat.le_of_not_ge hcmp)]
                have := hmin π
                have := π.width_le_two_mul
                omega
            have hbsw := bsw_dag_width_to_size hmin π
            have hΔ : Nat.sqrt (8 * n * (Nat.log2 π.size + 1)) + 1 ≤ wStar + 1 - cnfWidth F := by
              omega
            have hsq_lt : 8 * n * (Nat.log2 π.size + 1) <
                (Nat.sqrt (8 * n * (Nat.log2 π.size + 1)) + 1) ^ 2 := by
              simpa [Nat.pow_two] using Nat.lt_succ_sqrt (8 * n * (Nat.log2 π.size + 1))
            have hsq_le : 8 * n * (Nat.log2 π.size + 1) + 1 ≤ (wStar + 1 - cnfWidth F) ^ 2 := by
              have hm := Nat.mul_le_mul hΔ hΔ
              rw [← Nat.pow_two, ← Nat.pow_two] at hm
              omega
            have hdiv : Nat.log2 π.size + 1 ≤ (wStar + 1 - cnfWidth F) ^ 2 / (8 * n) := by
              rw [Nat.le_div_iff_mul_le (by omega)]
              rw [Nat.mul_comm]
              omega
            have hpow_le : 2 ^ (Nat.log2 π.size + 1) ≤ 2 ^ ((wStar + 1 - cnfWidth F) ^ 2 / (8 * n)) :=
              Nat.pow_le_pow_right (by decide) hdiv
            have hlt_pow : π.size < 2 ^ (Nat.log2 π.size + 1) :=
              (Nat.log2_lt (Nat.ne_of_gt π.one_le_size)).mp (Nat.lt_succ_self _)
            omega
    obtain ⟨w, hw_le, π', hauto, hπw⟩ := bswAutoFrom_complete wStar 0 wStar (Nat.zero_le _)
      (by omega) hokTarget
    obtain ⟨hw', hsz', _, _⟩ := widthBoundedResSearch_sound hπw
    have hw_star : π'.width ≤ wStar := Nat.le_trans hw' hw_le
    have hmin_w : min w (2 * n) ≤ wStar := by
      have : wStar ≤ 2 * n := Nat.min_le_right _ _
      omega
    have hsz_star : π'.size ≤ (2 * n + 1) ^ (wStar + 1) :=
      Nat.le_trans hsz' (Nat.pow_le_pow_right (by omega) (by omega))
    have hsteps := bswAutoStepsFrom_bound_target F wStar 0 wStar (Nat.zero_le _)
      (by omega) hokTarget
    rw [Nat.sub_zero] at hsteps
    have hw1_le : wStar + 1 ≤ 2 * n + 2 := by
      have : wStar ≤ 2 * n := Nat.min_le_right _ _
      omega
    have hmin_eq : min wStar (2 * n) = wStar := Nat.min_eq_left (Nat.min_le_right _ _)
    rw [hmin_eq] at hsteps
    have hmul : (wStar + 1) * (F.length + 1) * (2 * n + 2) ^ (2 * wStar + 3) ≤
        (F.length + 1) * (2 * n + 2) ^ (2 * wStar + 4) := by
      calc (wStar + 1) * (F.length + 1) * (2 * n + 2) ^ (2 * wStar + 3)
          = (F.length + 1) * ((wStar + 1) * (2 * n + 2) ^ (2 * wStar + 3)) := by ring
        _ ≤ (F.length + 1) * ((2 * n + 2) * (2 * n + 2) ^ (2 * wStar + 3)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hw1_le)
        _ = (F.length + 1) * (2 * n + 2) ^ (2 * wStar + 4) := by
            rw [← Nat.pow_succ']
    exact ⟨π', hauto, hw_star, hsz_star, Nat.le_trans hsteps hmul⟩

end PNP.BSWWidthBoundedResAutomator
