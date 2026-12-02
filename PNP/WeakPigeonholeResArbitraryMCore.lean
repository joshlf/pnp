/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WeakPigeonholeCompositionCore

/-!
# Weak Pigeonhole Principles with Arbitrary Pigeon Counts in Resolution

This module develops the arbitrary-`m` weak pigeonhole formulas and two resolution bounds whose
behaviour as `m` grows is the starting point of the Buss–Pitassi / Raz / Razborov line of work.

## Main Components

1. **Formulas (`wphpCNF m n`, `fwphpCNF m n`):** `wphpCNF m n` is the existing surplus CNF
   `wphpSurplusCNF m n` (pigeon clauses and hole-injectivity clauses); `fwphpCNF m n` adds the
   functionality clauses `¬x_{i, j₁} ∨ ¬x_{i, j₂}`. Every refutation of `wphpCNF m n` is a refutation of
   `fwphpCNF m n` of the same size (`dagRes_fwphp_of_wphp`), so upper bounds transfer from `wphp` to
   `fwphp` and lower bounds transfer from `fwphp` to `wphp`.
2. **Tree-like lower bound for every `m` (`treeRes_fwphp_arbitrary_m_lb`):** a Prover–Delayer
   strategy keeping the answered `1`-entries a partial matching scores `n` points against every
   Prover, so every tree-like refutation of `fwphpCNF m n` (hence of `wphpCNF m n`) has at least `2 ^ n`
   leaves, uniformly in `m`.
3. **Buss–Pitassi upper bound (`buss_pitassi_wphp_dagRes_ub_param`):** a clause-level derivation
   framework (`ResDeriv`) and an explicit block construction: groups of `k + 1` super-pigeons are merged
   into one super-pigeon while `k` holes are eliminated (a small pigeonhole sub-refutation over the
   `2 ^ (k + 1)` sub-families of groups). After `L ≥ n / k` rounds the merged super-pigeon has no
   hole left, which is the empty clause. With `M = (k + 1) ^ L ≤ m` the refutation has at most
   `M + L * M * k * 2 ^ (k + 1) * (2 * M * M + M) + 1` lines. Choosing
   `k = ⌊√(n log₂ n)⌋ + 1` gives size `≤ 2 ^ (24 * k)` whenever `m ≥ (k + 1) ^ (n / k + 1)`
   (`buss_pitassi_wphp_subexp_dagRes_ub`), i.e. `2 ^ O(√(n log n))`.

## Scope

The tree-like bound holds for all `m` and both `wphp` and `fwphp`. The Buss–Pitassi bound requires
`m ≥ (k + 1) ^ L`, which in the asymptotic instantiation is `2 ^ O(√(n log n))` pigeons; it holds for
`wphp` and transfers to `fwphp`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.WeakPigeonholeResArbitraryM

open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.ParallelKtAndWeakProofBarrier
open PNP.WeakPigeonholeComposition

/-! ## Section 1: Weak and Functional Weak Pigeonhole CNFs -/

/-- The weak pigeonhole CNF with `m` pigeons and `n` holes (pigeon and injectivity clauses). -/
abbrev wphpCNF (m n : Nat) : CNF (m * n) :=
  wphpSurplusCNF m n

/-- Functionality clause `¬x_{i, j₁} ∨ ¬x_{i, j₂}`: pigeon `i` does not sit in two holes. -/
def fwphpFunctionalityClause (m n : Nat) (i : Fin m) (j₁ j₂ : Fin n) : Clause (m * n) :=
  [⟨wphpVar m n i j₁, false⟩, ⟨wphpVar m n i j₂, false⟩]

/-- All functionality clauses for ordered hole pairs `j₁ < j₂`. -/
def fwphpFunctionalityClauses (m n : Nat) : CNF (m * n) :=
  (List.finRange m).flatMap fun i =>
    (List.finRange n).flatMap fun j₁ =>
      ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ =>
        fwphpFunctionalityClause m n i j₁ j₂

/-- The functional weak pigeonhole CNF: `wphpCNF m n` plus all functionality clauses. -/
def fwphpCNF (m n : Nat) : CNF (m * n) :=
  wphpCNF m n ++ fwphpFunctionalityClauses m n

/-- Every clause of `wphpCNF m n` is a clause of `fwphpCNF m n`. -/
theorem mem_fwphpCNF_of_mem_wphpCNF {m n : Nat} {c : Clause (m * n)} (hc : c ∈ wphpCNF m n) :
    c ∈ fwphpCNF m n :=
  List.mem_append_left _ hc

/-- Ordered functionality clauses belong to `fwphpCNF m n`. -/
theorem fwphpFunctionalityClause_mem {m n : Nat} (i : Fin m) {j₁ j₂ : Fin n}
    (hlt : j₁.val < j₂.val) : fwphpFunctionalityClause m n i j₁ j₂ ∈ fwphpCNF m n := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  refine List.mem_flatMap.mpr ⟨j₁, List.mem_finRange j₁, ?_⟩
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange j₂, decide_eq_true hlt⟩)

/-- Shape of the clauses of `fwphpCNF m n`: pigeon, injectivity, or functionality clauses. -/
theorem mem_fwphpCNF_cases {m n : Nat} {c : Clause (m * n)} (hc : c ∈ fwphpCNF m n) :
    (∃ i : Fin m, c = wphpTotalityClause m n i) ∨
    (∃ (i₁ i₂ : Fin m) (j : Fin n), i₁.val < i₂.val ∧ c = wphpInjectivityClause m n i₁ i₂ j) ∨
    (∃ (i : Fin m) (j₁ j₂ : Fin n), j₁.val < j₂.val ∧ c = fwphpFunctionalityClause m n i j₁ j₂) := by
  rcases List.mem_append.mp hc with hw | hf
  · dsimp only [wphpCNF, wphpSurplusCNF, weakPhpCNF] at hw
    rcases List.mem_append.mp hw with ht | hi
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      exact Or.inl ⟨i, rfl⟩
    · obtain ⟨i₁, _, h₁⟩ := List.mem_flatMap.mp hi
      obtain ⟨i₂, hi₂, h₂⟩ := List.mem_flatMap.mp h₁
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h₂
      exact Or.inr (Or.inl ⟨i₁, i₂, j, of_decide_eq_true (List.mem_filter.mp hi₂).2, rfl⟩)
  · obtain ⟨i, _, h₁⟩ := List.mem_flatMap.mp hf
    obtain ⟨j₁, _, h₂⟩ := List.mem_flatMap.mp h₁
    obtain ⟨j₂, hj₂, rfl⟩ := List.mem_map.mp h₂
    exact Or.inr (Or.inr ⟨i, j₁, j₂, of_decide_eq_true (List.mem_filter.mp hj₂).2, rfl⟩)

/-- `fwphpCNF m n` is unsatisfiable whenever `n + 1 ≤ m`. -/
theorem fwphpCNF_unsat (m n : Nat) (hm : n + 1 ≤ m) : (fwphpCNF m n).Unsatisfiable := by
  intro a
  have hw := wphpSurplusCNF_unsat m n hm a
  cases h : CNF.eval (fwphpCNF m n) a with
  | false => rfl
  | true =>
      exfalso
      have hall := (CNF.eval_eq_true_iff _ a).mp h
      have : CNF.eval (wphpCNF m n) a = true :=
        (CNF.eval_eq_true_iff _ a).mpr fun c hc => hall c (mem_fwphpCNF_of_mem_wphpCNF hc)
      rw [this] at hw
      cases hw

/-- `dagStepsValid` is monotone in the axiom set. -/
theorem dagStepsValid_mono_cnf {N : Nat} {F G : CNF N} (hFG : ∀ c ∈ F, c ∈ G) :
    ∀ (steps : List (DAGResStep N)) (prev : List (Clause N)),
      dagStepsValid F prev steps = true → dagStepsValid G prev steps = true := by
  intro steps
  induction steps with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro prev h
      simp only [dagStepsValid, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih _ h.2⟩
      cases s with
      | axiomClause c =>
          exact decide_eq_true (hFG c (of_decide_eq_true h.1))
      | weaken idx c => exact h.1
      | resolve v iL iR c => exact h.1

/-- Re-read a `DAGResProof` of `F` as a `DAGResProof` of any superset `G` of the axioms. -/
def dagResOfSubCNF {N : Nat} {F G : CNF N} (hFG : ∀ c ∈ F, c ∈ G) (π : DAGResProof F) :
    DAGResProof G where
  steps := π.steps
  valid := dagStepsValid_mono_cnf hFG π.steps [] π.valid
  nonempty := π.nonempty
  last_nil := π.last_nil

/-- Every `DAGRes` refutation of `wphpCNF m n` is a `DAGRes` refutation of `fwphpCNF m n` of equal size. -/
theorem dagRes_fwphp_of_wphp {m n : Nat} (π : DAGResProof (wphpCNF m n)) :
    ∃ π' : DAGResProof (fwphpCNF m n), π'.size = π.size :=
  ⟨dagResOfSubCNF (fun _ hc => mem_fwphpCNF_of_mem_wphpCNF hc) π, rfl⟩

/-- Tree-like validity is monotone in the axiom set. -/
theorem treeResTree_isValid_mono_cnf {N : Nat} {F G : CNF N} (hFG : ∀ c ∈ F, c ∈ G) :
    ∀ t : TreeResTree N, t.isValid F = true → t.isValid G = true := by
  intro t
  induction t with
  | leaf c => intro h; exact decide_eq_true (hFG c (of_decide_eq_true h))
  | resolve v c l r ihL ihR =>
      intro h
      simp only [TreeResTree.isValid, Bool.and_eq_true] at h ⊢
      obtain ⟨⟨⟨⟨⟨hl, hr⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
      exact ⟨⟨⟨⟨⟨ihL hl, ihR hr⟩, h3⟩, h4⟩, h5⟩, h6⟩

/-- Re-read a tree-like refutation of `F` as one of any superset `G`. -/
def treeResOfSubCNF {N : Nat} {F G : CNF N} (hFG : ∀ c ∈ F, c ∈ G) (t : TreeResProof F) :
    TreeResProof G where
  tree := t.tree
  valid := treeResTree_isValid_mono_cnf hFG t.tree t.valid
  root_nil := t.root_nil

/-! ## Section 2: Tree-Like Lower Bound `2 ^ n` for Every Pigeon Count -/

/-- Hole `j` already receives a pigeon answered `1` under `ρ`. -/
def holeTaken {m n : Nat} (ρ : PartialAssign (m * n)) (j : Fin n) : Bool :=
  (List.finRange m).any fun i => ρ (wphpVar m n i j) == some true

/-- Pigeon `i` already sits in a hole answered `1` under `ρ`. -/
def pigeonPlaced {m n : Nat} (ρ : PartialAssign (m * n)) (i : Fin m) : Bool :=
  (List.finRange n).any fun j => ρ (wphpVar m n i j) == some true

/-- Holes still available to pigeon `i`: untaken and not answered `0` for `i`. -/
def availHoles {m n : Nat} (ρ : PartialAssign (m * n)) (i : Fin m) : Nat :=
  (List.finRange n).countP fun j => !holeTaken ρ j && !(ρ (wphpVar m n i j) == some false)

/-- Per-pigeon potential: `n` for placed pigeons, the available-hole count otherwise. -/
def pigeonTerm {m n : Nat} (ρ : PartialAssign (m * n)) (i : Fin m) : Nat :=
  if pigeonPlaced ρ i then n else availHoles ρ i

/-- Delayer potential: the minimum per-pigeon potential (capped at `n`). -/
def delayerPot {m n : Nat} (ρ : PartialAssign (m * n)) : Nat :=
  (List.finRange m).foldr (fun i acc => min (pigeonTerm ρ i) acc) n

/-- Delayer invariant: the variables answered `1` form a partial matching. -/
def MatchingInv {m n : Nat} (ρ : PartialAssign (m * n)) : Prop :=
  (∀ (i : Fin m) (j₁ j₂ : Fin n), ρ (wphpVar m n i j₁) = some true →
      ρ (wphpVar m n i j₂) = some true → j₁ = j₂) ∧
  (∀ (i₁ i₂ : Fin m) (j : Fin n), ρ (wphpVar m n i₁ j) = some true →
      ρ (wphpVar m n i₂ j) = some true → i₁ = i₂)

/-- Characterization of lower bounds on a `min`-fold. -/
theorem le_foldr_min_iff {α : Type} (f : α → Nat) (c init : Nat) :
    ∀ l : List α, c ≤ l.foldr (fun i acc => min (f i) acc) init ↔ c ≤ init ∧ ∀ i ∈ l, c ≤ f i := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.foldr_cons, Nat.le_min, ih, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
      · rintro ⟨h2, h1, h3⟩; exact ⟨h1, h2, h3⟩

/-- A `min`-fold is bounded by each of its terms. -/
theorem foldr_min_le {α : Type} (f : α → Nat) (init : Nat) :
    ∀ l : List α, ∀ i ∈ l, l.foldr (fun i acc => min (f i) acc) init ≤ f i := by
  intro l
  induction l with
  | nil => intro i hi; cases hi
  | cons a l ih =>
      intro i hi
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hi with rfl | h
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih i h)

/-- `countP` is monotone in the predicate. -/
theorem countP_mono_pred {α : Type} {p q : α → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, l.countP p ≤ l.countP q :=
  fun _ => List.countP_mono_left fun x _ hx => h x hx

/-- Two predicates agreeing (one way) away from a single point `a` on a duplicate-free list have
`countP` differing by at most one. -/
theorem countP_le_succ_of_except {α : Type} [DecidableEq α] {p q : α → Bool} (a : α)
    (h : ∀ x, x ≠ a → p x = true → q x = true) :
    ∀ l : List α, l.Nodup → l.countP p ≤ l.countP q + 1 := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons b l ih =>
      intro hnd
      have hb : b ∉ l := (List.nodup_cons.mp hnd).1
      have hl : l.Nodup := (List.nodup_cons.mp hnd).2
      simp only [List.countP_cons]
      by_cases hba : b = a
      · subst hba
        have hrest : l.countP p ≤ l.countP q := by
          apply List.countP_mono_left
          intro x hx hpx
          exact h x (fun hxe => hb (hxe ▸ hx)) hpx
        split <;> split <;> omega
      · have ih' := ih hl
        cases hpb : p b
        · cases hqb : q b <;> simp <;> omega
        · have hqb := h b hba hpb
          simp [hqb]; omega

/-- Decode an arbitrary variable of `m * n` into a pigeon–hole pair. -/
theorem exists_wphpVar_eq {m n : Nat} (v : Fin (m * n)) :
    ∃ (i : Fin m) (j : Fin n), wphpVar m n i j = v := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    have h1 := v.isLt
    have h2 : m * n = 0 := by rw [h, Nat.mul_zero]
    omega
  exact ⟨decodeWphpPigeon hn v, decodeWphpHole hn v, wphpVar_decode hn v⟩

/-- Updating a different variable leaves a read unchanged (variable form). -/
theorem assignSet_wphpVar_ne {m n : Nat} (ρ : PartialAssign (m * n)) {i i' : Fin m} {j j' : Fin n}
    (hne : ¬(i' = i ∧ j' = j)) (b : Bool) :
    assignSet ρ (wphpVar m n i j) b (wphpVar m n i' j') = ρ (wphpVar m n i' j') := by
  apply assignSet_ne
  intro h
  exact hne (wphpVar_inj h)

/-- A `0`-answer never changes which holes are taken (when the variable was unset). -/
theorem holeTaken_assignSet_false {m n : Nat} (ρ : PartialAssign (m * n)) (i : Fin m) (j : Fin n)
    (hnone : ρ (wphpVar m n i j) = none) (j' : Fin n) :
    holeTaken (assignSet ρ (wphpVar m n i j) false) j' = holeTaken ρ j' := by
  unfold holeTaken
  congr 1
  funext i'
  by_cases h : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := h
    rw [assignSet_self, hnone]; rfl
  · rw [assignSet_wphpVar_ne ρ h]

/-- A `0`-answer never changes which pigeons are placed (when the variable was unset). -/
theorem pigeonPlaced_assignSet_false {m n : Nat} (ρ : PartialAssign (m * n)) (i : Fin m) (j : Fin n)
    (hnone : ρ (wphpVar m n i j) = none) (i' : Fin m) :
    pigeonPlaced (assignSet ρ (wphpVar m n i j) false) i' = pigeonPlaced ρ i' := by
  unfold pigeonPlaced
  congr 1
  funext j'
  by_cases h : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := h
    rw [assignSet_self, hnone]; rfl
  · rw [assignSet_wphpVar_ne ρ h]

/-- Rows of pigeons other than `i` are untouched by an update at `(i, j)`. -/
theorem availHoles_assignSet_other {m n : Nat} (ρ : PartialAssign (m * n)) (i i' : Fin m) (j : Fin n)
    (b : Bool) (hi : i' ≠ i)
    (hcol : ∀ j', holeTaken (assignSet ρ (wphpVar m n i j) b) j' = holeTaken ρ j') :
    availHoles (assignSet ρ (wphpVar m n i j) b) i' = availHoles ρ i' := by
  unfold availHoles
  congr 1
  funext j'
  rw [hcol j', assignSet_wphpVar_ne ρ (fun h => hi h.1)]

/-- Available holes are at most `n`. -/
theorem availHoles_le {m n : Nat} (ρ : PartialAssign (m * n)) (i : Fin m) : availHoles ρ i ≤ n := by
  unfold availHoles
  exact Nat.le_trans (List.countP_le_length) (by rw [List.length_finRange])

/-- Per-pigeon potential is at most `n`. -/
theorem pigeonTerm_le {m n : Nat} (ρ : PartialAssign (m * n)) (i : Fin m) : pigeonTerm ρ i ≤ n := by
  unfold pigeonTerm
  split
  · exact Nat.le_refl n
  · exact availHoles_le ρ i

/-- Delayer potential is at most every per-pigeon potential. -/
theorem delayerPot_le_term {m n : Nat} (ρ : PartialAssign (m * n)) (i : Fin m) :
    delayerPot ρ ≤ pigeonTerm ρ i :=
  foldr_min_le _ _ _ i (List.mem_finRange i)

/-- Lower bounds on the delayer potential from lower bounds on all per-pigeon terms. -/
theorem le_delayerPot {m n : Nat} (ρ : PartialAssign (m * n)) (c : Nat) (hc : c ≤ n)
    (h : ∀ i, c ≤ pigeonTerm ρ i) : c ≤ delayerPot ρ :=
  (le_foldr_min_iff _ c n (List.finRange m)).mpr ⟨hc, fun i _ => h i⟩

/-- `pigeonPlaced` unfolded. -/
theorem pigeonPlaced_iff {m n : Nat} (ρ : PartialAssign (m * n)) (i : Fin m) :
    pigeonPlaced ρ i = true ↔ ∃ j, ρ (wphpVar m n i j) = some true := by
  simp only [pigeonPlaced, List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]

/-- `holeTaken` unfolded. -/
theorem holeTaken_iff {m n : Nat} (ρ : PartialAssign (m * n)) (j : Fin n) :
    holeTaken ρ j = true ↔ ∃ i, ρ (wphpVar m n i j) = some true := by
  simp only [holeTaken, List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]

/-- With positive potential and the matching invariant, no clause of `fwphpCNF m n` is falsified. -/
theorem delayer_no_falsified {m n : Nat} (ρ : PartialAssign (m * n)) (hinv : MatchingInv ρ)
    (hpot : 0 < delayerPot ρ) : CNF.hasFalsifiedClause ρ (fwphpCNF m n) = false := by
  cases hf : CNF.hasFalsifiedClause ρ (fwphpCNF m n) with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨c, hc, hcf⟩ := List.any_eq_true.mp hf
      have hfal := (Clause.falsifiedBy_iff ρ c).mp hcf
      rcases mem_fwphpCNF_cases hc with ⟨i, rfl⟩ | ⟨i₁, i₂, j, hlt, rfl⟩ | ⟨i, j₁, j₂, hlt, rfl⟩
      · have hzero : ∀ j, ρ (wphpVar m n i j) = some false := fun j =>
          hfal ⟨wphpVar m n i j, true⟩ (List.mem_map_of_mem (List.mem_finRange j))
        have hnp : pigeonPlaced ρ i = false := by
          cases h : pigeonPlaced ρ i with
          | false => rfl
          | true =>
              obtain ⟨j, hj⟩ := (pigeonPlaced_iff ρ i).mp h
              rw [hzero j] at hj; cases hj
        have hav : availHoles ρ i = 0 := by
          unfold availHoles
          apply List.countP_eq_zero.mpr
          intro j _
          simp [hzero j]
        have hle := delayerPot_le_term ρ i
        simp only [pigeonTerm, hnp, Bool.false_eq_true, ↓reduceIte, hav] at hle
        omega
      · have h1 : ρ (wphpVar m n i₁ j) = some true := hfal _ List.mem_cons_self
        have h2 : ρ (wphpVar m n i₂ j) = some true :=
          hfal _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have := hinv.2 i₁ i₂ j h1 h2
        subst this
        omega
      · have h1 : ρ (wphpVar m n i j₁) = some true := hfal _ List.mem_cons_self
        have h2 : ρ (wphpVar m n i j₂) = some true :=
          hfal _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have := hinv.1 i j₁ j₂ h1 h2
        subst this
        omega

/-- A `0`-answer preserves the matching invariant. -/
theorem matchingInv_assignSet_false {m n : Nat} (ρ : PartialAssign (m * n)) (v : Fin (m * n))
    (hinv : MatchingInv ρ) : MatchingInv (assignSet ρ v false) := by
  have hpres : ∀ u, assignSet ρ v false u = some true → ρ u = some true := by
    intro u hu
    by_cases h : u = v
    · rw [h, assignSet_self] at hu; cases hu
    · rwa [assignSet_ne _ h] at hu
  exact ⟨fun i j₁ j₂ h₁ h₂ => hinv.1 i j₁ j₂ (hpres _ h₁) (hpres _ h₂),
    fun i₁ i₂ j h₁ h₂ => hinv.2 i₁ i₂ j (hpres _ h₁) (hpres _ h₂)⟩

/-- A `1`-answer at an unplaced pigeon and untaken hole preserves the matching invariant. -/
theorem matchingInv_assignSet_true {m n : Nat} (ρ : PartialAssign (m * n)) (i : Fin m) (j : Fin n)
    (hinv : MatchingInv ρ) (hp : pigeonPlaced ρ i = false) (hh : holeTaken ρ j = false) :
    MatchingInv (assignSet ρ (wphpVar m n i j) true) := by
  have hnp : ∀ j', ρ (wphpVar m n i j') ≠ some true := fun j' hj' => by
    have := (pigeonPlaced_iff ρ i).mpr ⟨j', hj'⟩
    rw [hp] at this; cases this
  have hnh : ∀ i', ρ (wphpVar m n i' j) ≠ some true := fun i' hi' => by
    have := (holeTaken_iff ρ j).mpr ⟨i', hi'⟩
    rw [hh] at this; cases this
  refine ⟨fun a b₁ b₂ h₁ h₂ => ?_, fun a₁ a₂ b h₁ h₂ => ?_⟩
  · by_cases e₁ : a = i ∧ b₁ = j
    · by_cases e₂ : a = i ∧ b₂ = j
      · rw [e₁.2, e₂.2]
      · rw [assignSet_wphpVar_ne ρ e₂] at h₂
        exact absurd (e₁.1 ▸ h₂) (hnp b₂)
    · rw [assignSet_wphpVar_ne ρ e₁] at h₁
      by_cases e₂ : a = i ∧ b₂ = j
      · exact absurd (e₂.1 ▸ h₁) (hnp b₁)
      · rw [assignSet_wphpVar_ne ρ e₂] at h₂
        exact hinv.1 a b₁ b₂ h₁ h₂
  · by_cases e₁ : a₁ = i ∧ b = j
    · by_cases e₂ : a₂ = i ∧ b = j
      · rw [e₁.1, e₂.1]
      · rw [assignSet_wphpVar_ne ρ e₂] at h₂
        exact absurd (e₁.2 ▸ h₂) (hnh a₂)
    · rw [assignSet_wphpVar_ne ρ e₁] at h₁
      by_cases e₂ : a₂ = i ∧ b = j
      · exact absurd (e₂.2 ▸ h₁) (hnh a₁)
      · rw [assignSet_wphpVar_ne ρ e₂] at h₂
        exact hinv.2 a₁ a₂ b h₁ h₂

/-- After a `0`-answer at `(i, j)` (previously unset), every per-pigeon term drops by at most one. -/
theorem pigeonTerm_assignSet_false_succ {m n : Nat} (ρ : PartialAssign (m * n)) (i : Fin m)
    (j : Fin n) (hnone : ρ (wphpVar m n i j) = none) (i' : Fin m) :
    pigeonTerm ρ i' ≤ pigeonTerm (assignSet ρ (wphpVar m n i j) false) i' + 1 := by
  unfold pigeonTerm
  rw [pigeonPlaced_assignSet_false ρ i j hnone i']
  split
  · omega
  · by_cases hii : i' = i
    · subst hii
      unfold availHoles
      apply countP_le_succ_of_except j _ _ (List.nodup_finRange n)
      intro j' hj' hp
      rw [holeTaken_assignSet_false ρ i' j hnone j',
        assignSet_wphpVar_ne ρ (fun h => hj' h.2)]
      exact hp
    · rw [availHoles_assignSet_other ρ i i' j false hii (holeTaken_assignSet_false ρ i j hnone)]
      omega

/-- After a forced `0`-answer at a placed pigeon or a taken hole, no per-pigeon term drops. -/
theorem pigeonTerm_assignSet_false_forced {m n : Nat} (ρ : PartialAssign (m * n)) (i : Fin m)
    (j : Fin n) (hnone : ρ (wphpVar m n i j) = none)
    (hforced : pigeonPlaced ρ i = true ∨ holeTaken ρ j = true) (i' : Fin m) :
    pigeonTerm ρ i' ≤ pigeonTerm (assignSet ρ (wphpVar m n i j) false) i' := by
  unfold pigeonTerm
  rw [pigeonPlaced_assignSet_false ρ i j hnone i']
  split
  · omega
  · rename_i hnp
    by_cases hii : i' = i
    · subst hii
      have hht : holeTaken ρ j = true := by
        rcases hforced with h | h
        · exact absurd h hnp
        · exact h
      unfold availHoles
      apply countP_mono_pred
      intro j' hp
      rw [holeTaken_assignSet_false ρ i' j hnone j']
      by_cases hj : j' = j
      · subst hj; simp [hht] at hp
      · rw [assignSet_wphpVar_ne ρ (fun h => hj h.2)]; exact hp
    · rw [availHoles_assignSet_other ρ i i' j false hii (holeTaken_assignSet_false ρ i j hnone)]

/-- After a `1`-answer at an unplaced pigeon `i` and untaken hole `j`, every per-pigeon term drops by
at most one. -/
theorem pigeonTerm_assignSet_true_succ {m n : Nat} (ρ : PartialAssign (m * n)) (i : Fin m)
    (j : Fin n) (i' : Fin m) :
    pigeonTerm ρ i' ≤ pigeonTerm (assignSet ρ (wphpVar m n i j) true) i' + 1 := by
  by_cases hii : i' = i
  · subst hii
    have hpl : pigeonPlaced (assignSet ρ (wphpVar m n i' j) true) i' = true :=
      (pigeonPlaced_iff _ i').mpr ⟨j, assignSet_self _ _ _⟩
    have h1 := pigeonTerm_le ρ i'
    have heq : pigeonTerm (assignSet ρ (wphpVar m n i' j) true) i' = n := by
      unfold pigeonTerm; rw [hpl]; simp
    omega
  · have hrow : pigeonPlaced (assignSet ρ (wphpVar m n i j) true) i' = pigeonPlaced ρ i' := by
      unfold pigeonPlaced
      congr 1
      funext j'
      rw [assignSet_wphpVar_ne ρ (fun h => hii h.1)]
    unfold pigeonTerm
    rw [hrow]
    split
    · omega
    · unfold availHoles
      apply countP_le_succ_of_except j _ _ (List.nodup_finRange n)
      intro j' hj' hp
      have hcol : holeTaken (assignSet ρ (wphpVar m n i j) true) j' = holeTaken ρ j' := by
        unfold holeTaken
        congr 1
        funext a
        rw [assignSet_wphpVar_ne ρ (fun h => hj' h.2)]
      rw [hcol, assignSet_wphpVar_ne ρ (fun h => hii h.1)]
      exact hp

/-- The matching Delayer for `fwphpCNF m n`, scoring a point whenever the Prover queries an unplaced
pigeon at an untaken hole. -/
def wphpDelayer (m n : Nat) : DelayerStrategy (fwphpCNF m n) where
  State := PartialAssign (m * n)
  assignOf := id
  pot := delayerPot
  Inv := MatchingInv
  no_falsified := fun s hs hp => delayer_no_falsified s hs hp
  move := by
    intro s hs _ v hv
    obtain ⟨i, j, rfl⟩ := exists_wphpVar_eq v
    have hv' : s (wphpVar m n i j) = none := hv
    by_cases hforced : pigeonPlaced s i = true ∨ holeTaken s j = true
    · refine Or.inl ⟨assignSet s (wphpVar m n i j) false, matchingInv_assignSet_false s _ hs, rfl, ?_⟩
      apply le_delayerPot _ _ (by
        have := pigeonTerm_le s i
        exact Nat.le_trans (delayerPot_le_term s i) this)
      intro i'
      exact Nat.le_trans (delayerPot_le_term s i') (pigeonTerm_assignSet_false_forced s i j hv' hforced i')
    · have hp : pigeonPlaced s i = false := by
        cases h : pigeonPlaced s i
        · rfl
        · exact absurd (Or.inl h) hforced
      have hh : holeTaken s j = false := by
        cases h : holeTaken s j
        · rfl
        · exact absurd (Or.inr h) hforced
      refine Or.inr (Or.inr ⟨assignSet s (wphpVar m n i j) false, assignSet s (wphpVar m n i j) true,
        matchingInv_assignSet_false s _ hs, matchingInv_assignSet_true s i j hs hp hh, rfl, rfl, ?_, ?_⟩)
      · have hle : delayerPot s - 1 ≤ delayerPot (assignSet s (wphpVar m n i j) false) := by
          apply le_delayerPot
          · exact Nat.le_trans (Nat.sub_le _ _)
              (Nat.le_trans (delayerPot_le_term s i) (pigeonTerm_le s i))
          · intro i'
            have h1 := delayerPot_le_term s i'
            have h2 := pigeonTerm_assignSet_false_succ s i j hv' i'
            omega
        change delayerPot s ≤ delayerPot (assignSet s (wphpVar m n i j) false) + 1
        omega
      · have hle : delayerPot s - 1 ≤ delayerPot (assignSet s (wphpVar m n i j) true) := by
          apply le_delayerPot
          · exact Nat.le_trans (Nat.sub_le _ _)
              (Nat.le_trans (delayerPot_le_term s i) (pigeonTerm_le s i))
          · intro i'
            have h1 := delayerPot_le_term s i'
            have h2 := pigeonTerm_assignSet_true_succ s i j i'
            omega
        change delayerPot s ≤ delayerPot (assignSet s (wphpVar m n i j) true) + 1
        omega

/-- The empty partial assignment has Delayer potential exactly `n`. -/
theorem delayerPot_empty (m n : Nat) : n ≤ delayerPot (emptyAssign (m * n)) := by
  apply le_delayerPot _ _ (Nat.le_refl n)
  intro i
  have hnp : pigeonPlaced (emptyAssign (m * n)) i = false := by
    cases h : pigeonPlaced (emptyAssign (m * n)) i with
    | false => rfl
    | true =>
        obtain ⟨j, hj⟩ := (pigeonPlaced_iff _ i).mp h
        cases hj
  have hnt : ∀ j : Fin n, holeTaken (emptyAssign (m * n)) j = false := by
    intro j
    cases h : holeTaken (emptyAssign (m * n)) j with
    | false => rfl
    | true =>
        obtain ⟨i', hi'⟩ := (holeTaken_iff _ j).mp h
        cases hi'
  have hav : availHoles (emptyAssign (m * n)) i = n := by
    unfold availHoles
    rw [List.countP_eq_length.mpr]
    · exact List.length_finRange
    · intro j _
      simp [hnt j, emptyAssign]
  simp only [pigeonTerm, hnp, Bool.false_eq_true, ↓reduceIte, hav, Nat.le_refl]

/-- **DPLL lower bound for every pigeon count:** every valid DPLL refutation tree of `fwphpCNF m n`
has at least `2 ^ n` leaves, for every `m`. -/
theorem dpll_fwphp_arbitrary_m_lb (m n : Nat) (d : DPLLTree (m * n))
    (hd : d.isValid (fwphpCNF m n) (emptyAssign (m * n)) = true) : 2 ^ n ≤ d.leaves := by
  have hinv : MatchingInv (emptyAssign (m * n)) :=
    ⟨fun _ _ _ h _ => by simp [emptyAssign] at h, fun _ _ _ h _ => by simp [emptyAssign] at h⟩
  have hge := prover_delayer_dpll_lower_bound (wphpDelayer m n) d (emptyAssign (m * n)) hinv hd
  exact Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (delayerPot_empty m n)) hge

/-- **Tree-like resolution lower bound for every pigeon count (`fwphp`):** every tree-like
refutation of `fwphpCNF m n` has at least `2 ^ n` leaves and size at least `2 ^ n`, uniformly in `m`. -/
theorem treeRes_fwphp_arbitrary_m_lb (m n : Nat) (t : TreeResProof (fwphpCNF m n)) :
    2 ^ n ≤ t.tree.leaves ∧ 2 ^ n ≤ t.tree.size := by
  have hf : t.tree.rootClause.falsifiedBy (emptyAssign (m * n)) = true := by
    rw [t.root_nil]; rfl
  have hd := treeResToDPLL_valid t.tree (emptyAssign (m * n)) t.valid hf
  have h1 := Nat.le_trans (dpll_fwphp_arbitrary_m_lb m n _ hd)
    (treeResToDPLL_leaves_le t.tree (emptyAssign (m * n)))
  exact ⟨h1, Nat.le_trans h1 t.tree.leaves_le_size⟩

/-- **Tree-like resolution lower bound for every pigeon count (`wphp`):** every tree-like refutation
of `wphpCNF m n` has at least `2 ^ n` leaves and size at least `2 ^ n`, uniformly in `m`. -/
theorem treeRes_wphp_arbitrary_m_lb (m n : Nat) (t : TreeResProof (wphpCNF m n)) :
    2 ^ n ≤ t.tree.leaves ∧ 2 ^ n ≤ t.tree.size :=
  treeRes_fwphp_arbitrary_m_lb m n (treeResOfSubCNF (fun _ hc => mem_fwphpCNF_of_mem_wphpCNF hc) t)


/-! ## Section 3: Clause-Level DAG Derivation Framework -/

/-- Subsumption: every literal of `d` occurs in `c`. -/
def SubClause {N : Nat} (d c : Clause N) : Prop :=
  ∀ l ∈ d, l ∈ c

/-- A validated sequence of `DAGRes` steps (no target clause required yet). -/
structure ResDeriv {N : Nat} (cnf : CNF N) where
  steps : List (DAGResStep N)
  valid : dagStepsValid cnf [] steps = true

/-- The empty derivation. -/
def ResDeriv.empty {N : Nat} (cnf : CNF N) : ResDeriv cnf :=
  ⟨[], rfl⟩

/-- Clauses derived so far. -/
def ResDeriv.lines {N : Nat} {cnf : CNF N} (D : ResDeriv cnf) : List (Clause N) :=
  D.steps.map DAGResStep.clause

/-- `D` derives some clause subsuming `c`. -/
def ResDeriv.Covers {N : Nat} {cnf : CNF N} (D : ResDeriv cnf) (c : Clause N) : Prop :=
  ∃ d ∈ D.lines, SubClause d c

/-- `D'` extends `D`: every clause covered by `D` is covered by `D'`. -/
def ResDeriv.Le {N : Nat} {cnf : CNF N} (D D' : ResDeriv cnf) : Prop :=
  ∀ c, D.Covers c → D'.Covers c

/-- Number of steps of a derivation. -/
def ResDeriv.len {N : Nat} {cnf : CNF N} (D : ResDeriv cnf) : Nat :=
  D.steps.length

/-- Extension is reflexive. -/
theorem ResDeriv.Le.refl {N : Nat} {cnf : CNF N} (D : ResDeriv cnf) : D.Le D :=
  fun _ h => h

/-- Extension is transitive. -/
theorem ResDeriv.Le.trans {N : Nat} {cnf : CNF N} {D₁ D₂ D₃ : ResDeriv cnf}
    (h₁ : D₁.Le D₂) (h₂ : D₂.Le D₃) : D₁.Le D₃ :=
  fun c h => h₂ c (h₁ c h)

/-- Covering is closed under weakening of the target. -/
theorem ResDeriv.Covers.weaken {N : Nat} {cnf : CNF N} {D : ResDeriv cnf} {A E : Clause N}
    (h : D.Covers A) (hAE : SubClause A E) : D.Covers E := by
  obtain ⟨d, hd, hsub⟩ := h
  exact ⟨d, hd, fun l hl => hAE l (hsub l hl)⟩

/-- Appending one step preserves validity. -/
theorem dagStepsValid_snoc' {N : Nat} {cnf : CNF N} (steps : List (DAGResStep N))
    (s : DAGResStep N) (hv : dagStepsValid cnf [] steps = true)
    (hs : s.isValid cnf (steps.map DAGResStep.clause) = true) :
    dagStepsValid cnf [] (steps ++ [s]) = true := by
  suffices h : ∀ (ss : List (DAGResStep N)) (prev : List (Clause N)),
      dagStepsValid cnf prev ss = true →
      s.isValid cnf (prev ++ ss.map DAGResStep.clause) = true →
      dagStepsValid cnf prev (ss ++ [s]) = true from
    h steps [] hv (by simpa using hs)
  intro ss
  induction ss with
  | nil =>
      intro prev _ hs0
      simp only [List.map_nil, List.append_nil] at hs0
      simp only [List.nil_append, dagStepsValid, hs0, Bool.and_true]
  | cons t ts ih =>
      intro prev hvt hst
      simp only [dagStepsValid, Bool.and_eq_true] at hvt
      simp only [List.cons_append, dagStepsValid, Bool.and_eq_true]
      refine ⟨hvt.1, ih (prev ++ [t.clause]) hvt.2 ?_⟩
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hst

/-- Append one valid step. -/
def ResDeriv.push {N : Nat} {cnf : CNF N} (D : ResDeriv cnf) (s : DAGResStep N)
    (hs : s.isValid cnf D.lines = true) : ResDeriv cnf :=
  ⟨D.steps ++ [s], dagStepsValid_snoc' D.steps s D.valid hs⟩

/-- Pushing a step adds exactly one line. -/
theorem ResDeriv.push_len {N : Nat} {cnf : CNF N} (D : ResDeriv cnf) (s : DAGResStep N)
    (hs : s.isValid cnf D.lines = true) : (D.push s hs).len = D.len + 1 := by
  simp [ResDeriv.push, ResDeriv.len]

/-- Pushing a step extends the derivation. -/
theorem ResDeriv.push_le {N : Nat} {cnf : CNF N} (D : ResDeriv cnf) (s : DAGResStep N)
    (hs : s.isValid cnf D.lines = true) : D.Le (D.push s hs) := by
  intro c ⟨d, hd, hsub⟩
  refine ⟨d, ?_, hsub⟩
  simp only [ResDeriv.lines, ResDeriv.push, List.map_append, List.mem_append] at hd ⊢
  exact Or.inl hd

/-- A pushed step covers its own clause. -/
theorem ResDeriv.push_covers {N : Nat} {cnf : CNF N} (D : ResDeriv cnf) (s : DAGResStep N)
    (hs : s.isValid cnf D.lines = true) : (D.push s hs).Covers s.clause := by
  refine ⟨s.clause, ?_, fun _ h => h⟩
  simp [ResDeriv.lines, ResDeriv.push]

/-- Add an axiom of `cnf`. -/
theorem ResDeriv.addAxiom {N : Nat} {cnf : CNF N} (D : ResDeriv cnf) {c : Clause N} (hc : c ∈ cnf) :
    ∃ D' : ResDeriv cnf, D.Le D' ∧ D'.len ≤ D.len + 1 ∧ D'.Covers c :=
  ⟨D.push (.axiomClause c) (decide_eq_true hc), D.push_le _ _,
    Nat.le_of_eq (D.push_len _ _), D.push_covers _ _⟩

/-- Add a resolution consequence `E` of two covered clauses `A ∋ x_v` and `B ∋ ¬x_v`. -/
theorem ResDeriv.addResolve {N : Nat} {cnf : CNF N} (D : ResDeriv cnf) (v : Fin N)
    {A B E : Clause N} (hA : D.Covers A) (hB : D.Covers B)
    (hAE : ∀ l ∈ A, l = ⟨v, true⟩ ∨ l ∈ E) (hBE : ∀ l ∈ B, l = ⟨v, false⟩ ∨ l ∈ E) :
    ∃ D' : ResDeriv cnf, D.Le D' ∧ D'.len ≤ D.len + 1 ∧ D'.Covers E := by
  obtain ⟨dA, hdA, hsA⟩ := hA
  obtain ⟨dB, hdB, hsB⟩ := hB
  by_cases hpA : (⟨v, true⟩ : Lit N) ∈ dA
  · by_cases hpB : (⟨v, false⟩ : Lit N) ∈ dB
    · obtain ⟨iA, hiA⟩ := List.mem_iff_getElem?.mp hdA
      obtain ⟨iB, hiB⟩ := List.mem_iff_getElem?.mp hdB
      have hv : (DAGResStep.resolve v iA iB E).isValid cnf D.lines = true := by
        simp only [DAGResStep.isValid, hiA, hiB, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨hpA, hpB⟩, fun l hl => ?_⟩, fun l hl => ?_⟩
        · rcases hAE l (hsA l hl) with h | h
          · exact Or.inl h
          · exact Or.inr h
        · rcases hBE l (hsB l hl) with h | h
          · exact Or.inl h
          · exact Or.inr h
      exact ⟨_, D.push_le _ hv, Nat.le_of_eq (D.push_len _ hv), D.push_covers _ hv⟩
    · refine ⟨D, ResDeriv.Le.refl D, Nat.le_succ _, dB, hdB, fun l hl => ?_⟩
      rcases hBE l (hsB l hl) with h | h
      · exact absurd (h ▸ hl) hpB
      · exact h
  · refine ⟨D, ResDeriv.Le.refl D, Nat.le_succ _, dA, hdA, fun l hl => ?_⟩
    rcases hAE l (hsA l hl) with h | h
    · exact absurd (h ▸ hl) hpA
    · exact h

/-- Run a uniform-cost procedure for every item of a list, accumulating coverage. -/
theorem ResDeriv.forEach {N : Nat} {cnf : CNF N} {α : Type} (xs : List α) (target : α → Clause N)
    (cost : Nat) (D₀ : ResDeriv cnf)
    (hstep : ∀ x ∈ xs, ∀ D : ResDeriv cnf, D₀.Le D →
      ∃ D' : ResDeriv cnf, D.Le D' ∧ D'.len ≤ D.len + cost ∧ D'.Covers (target x)) :
    ∃ D' : ResDeriv cnf, D₀.Le D' ∧ D'.len ≤ D₀.len + xs.length * cost ∧
      ∀ x ∈ xs, D'.Covers (target x) := by
  suffices h : ∀ (ys : List α), (∀ y ∈ ys, y ∈ xs) → ∀ D : ResDeriv cnf, D₀.Le D →
      ∃ D' : ResDeriv cnf, D.Le D' ∧ D'.len ≤ D.len + ys.length * cost ∧
        ∀ y ∈ ys, D'.Covers (target y) by
    exact h xs (fun _ hy => hy) D₀ (ResDeriv.Le.refl D₀)
  intro ys
  induction ys with
  | nil => intro _ D _; exact ⟨D, ResDeriv.Le.refl D, by simp, fun _ h => by cases h⟩
  | cons y ys ih =>
      intro hys D hD
      obtain ⟨D₁, hD₁, hlen₁, hcov₁⟩ := hstep y (hys y List.mem_cons_self) D hD
      obtain ⟨D₂, hD₂, hlen₂, hcov₂⟩ :=
        ih (fun z hz => hys z (List.mem_cons_of_mem _ hz)) D₁ (hD.trans hD₁)
      refine ⟨D₂, hD₁.trans hD₂, ?_, fun z hz => ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · rcases List.mem_cons.mp hz with rfl | h
        · exact hD₂ _ hcov₁
        · exact hcov₂ z h

/-- Resolve away a list of positive literals from a covered clause, each against a covered clause
carrying the matching negative literal. -/
theorem ResDeriv.resolveChain {N : Nat} {cnf : CNF N} (items : List (Fin N × Clause N)) :
    ∀ (D : ResDeriv cnf) (A E : Clause N), D.Covers A →
      (∀ it ∈ items, D.Covers it.2) →
      (∀ l ∈ A, (l.sign = true ∧ ∃ it ∈ items, it.1 = l.var) ∨ l ∈ E) →
      (∀ it ∈ items, ∀ l ∈ it.2, l = ⟨it.1, false⟩ ∨ l ∈ E) →
      ∃ D' : ResDeriv cnf, D.Le D' ∧ D'.len ≤ D.len + items.length ∧ D'.Covers E := by
  induction items with
  | nil =>
      intro D A E hA _ hAE _
      refine ⟨D, ResDeriv.Le.refl D, by simp, hA.weaken fun l hl => ?_⟩
      rcases hAE l hl with ⟨_, it, hit, _⟩ | h
      · cases hit
      · exact h
  | cons it items ih =>
      intro D A E hA hB hAE hBE
      let A' : Clause N := E ++ items.map fun u => (⟨u.1, true⟩ : Lit N)
      obtain ⟨D₁, hD₁, hlen₁, hcov₁⟩ := D.addResolve it.1 (E := A') hA (hB it List.mem_cons_self)
        (fun l hl => by
          rcases hAE l hl with ⟨hs, u, hu, hvar⟩ | h
          · rcases List.mem_cons.mp hu with rfl | hu'
            · left
              cases l; simp only at hs hvar; subst hs; subst hvar; rfl
            · right
              apply List.mem_append_right
              refine List.mem_map.mpr ⟨u, hu', ?_⟩
              cases l; simp only at hs hvar; subst hs; subst hvar; rfl
          · exact Or.inr (List.mem_append_left _ h))
        (fun l hl => by
          rcases hBE it List.mem_cons_self l hl with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_append_left _ h))
      obtain ⟨D₂, hD₂, hlen₂, hcov₂⟩ := ih D₁ A' E hcov₁
        (fun u hu => hD₁ _ (hB u (List.mem_cons_of_mem _ hu)))
        (fun l hl => by
          rcases List.mem_append.mp hl with h | h
          · exact Or.inr h
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
            exact Or.inl ⟨rfl, u, hu, rfl⟩)
        (fun u hu => hBE u (List.mem_cons_of_mem _ hu))
      refine ⟨D₂, hD₁.trans hD₂, ?_, hcov₂⟩
      simp only [List.length_cons]; omega

/-- A derivation covering the empty clause yields a `DAGResProof` with at most one extra step. -/
theorem ResDeriv.toProof {N : Nat} {cnf : CNF N} (D : ResDeriv cnf) (h : D.Covers []) :
    ∃ π : DAGResProof cnf, π.size ≤ D.len + 1 := by
  obtain ⟨d, hd, hsub⟩ := h
  have hdnil : d = [] := by
    cases d with
    | nil => rfl
    | cons l ls => exact absurd (hsub l List.mem_cons_self) (by simp)
  subst hdnil
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
  have hv : DAGResStep.isValid cnf D.lines (DAGResStep.weaken i ([] : Clause N)) = true := by
    simp [DAGResStep.isValid, hi]
  refine ⟨DAGResProof.mk (D.steps ++ [DAGResStep.weaken i []])
    (dagStepsValid_snoc' D.steps (DAGResStep.weaken i []) D.valid hv) (by simp) (by simp [DAGResStep.clause]), ?_⟩
  simp [DAGResProof.size, ResDeriv.len]

/-! ## Section 4: Buss–Pitassi Block Elimination -/

/-- Positive literal `x_{p, j}`. -/
def posVar (m n : Nat) (p : Fin m) (j : Fin n) : Lit (m * n) :=
  ⟨wphpVar m n p j, true⟩

/-- Negative literal `¬x_{p, j}`. -/
def negVar (m n : Nat) (p : Fin m) (j : Fin n) : Lit (m * n) :=
  ⟨wphpVar m n p j, false⟩

/-- Block clause `⋁_{p ∈ Ps, j ∈ Hs} x_{p, j}`: some pigeon of `Ps` sits in some hole of `Hs`. -/
def blockClause (m n : Nat) (Ps : List (Fin m)) (Hs : List (Fin n)) : Clause (m * n) :=
  Ps.flatMap fun p => Hs.map fun j => posVar m n p j

/-- Membership in a block clause. -/
theorem mem_blockClause {m n : Nat} {Ps : List (Fin m)} {Hs : List (Fin n)} {l : Lit (m * n)} :
    l ∈ blockClause m n Ps Hs ↔ ∃ p ∈ Ps, ∃ j ∈ Hs, l = posVar m n p j := by
  simp only [blockClause, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨p, hp, j, hj, rfl⟩; exact ⟨p, hp, j, hj, rfl⟩
  · rintro ⟨p, hp, j, hj, rfl⟩; exact ⟨p, hp, j, hj, rfl⟩

/-- Block clauses are monotone in both pigeons and holes. -/
theorem blockClause_mono {m n : Nat} {Ps Ps' : List (Fin m)} {Hs Hs' : List (Fin n)}
    (hP : ∀ p ∈ Ps, p ∈ Ps') (hH : ∀ j ∈ Hs, j ∈ Hs') :
    SubClause (blockClause m n Ps Hs) (blockClause m n Ps' Hs') := by
  intro l hl
  obtain ⟨p, hp, j, hj, rfl⟩ := mem_blockClause.mp hl
  exact mem_blockClause.mpr ⟨p, hP p hp, j, hH j hj, rfl⟩

/-- Block clauses with no holes are empty. -/
theorem blockClause_nil_holes {m n : Nat} (Ps : List (Fin m)) : blockClause m n Ps [] = [] := by
  simp [blockClause]

/-- The pigeon clause of `p` is the block clause of `[p]` over all holes. -/
theorem totality_sub_blockClause {m n : Nat} (p : Fin m) (Ps : List (Fin m)) (hp : p ∈ Ps)
    (Hs : List (Fin n)) (hH : ∀ j, j ∈ Hs) :
    SubClause (wphpTotalityClause m n p) (blockClause m n Ps Hs) := by
  intro l hl
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
  exact mem_blockClause.mpr ⟨p, hp, j, hH j, rfl⟩

/-- Cover an injectivity clause `¬x_{p, j} ∨ ¬x_{q, j}` (`p ≠ q`) with one axiom step. -/
theorem ResDeriv.addInj {m n : Nat} (D : ResDeriv (wphpCNF m n)) {p q : Fin m} (hpq : p ≠ q)
    (j : Fin n) : ∃ D' : ResDeriv (wphpCNF m n), D.Le D' ∧ D'.len ≤ D.len + 1 ∧
      D'.Covers [negVar m n p j, negVar m n q j] := by
  rcases Nat.lt_or_gt_of_ne (fun h => hpq (Fin.ext h)) with hlt | hgt
  · obtain ⟨D', hle, hlen, hcov⟩ := D.addAxiom (wphpInjectivityClause_mem (n := n) hlt j)
    exact ⟨D', hle, hlen, hcov.weaken fun l hl => hl⟩
  · obtain ⟨D', hle, hlen, hcov⟩ := D.addAxiom (wphpInjectivityClause_mem (n := n) hgt j)
    refine ⟨D', hle, hlen, hcov.weaken fun l hl => ?_⟩
    simp only [wphpInjectivityClause, weakPhpInjectivityClause, List.mem_cons,
      List.not_mem_nil, or_false] at hl
    simp only [negVar, List.mem_cons, List.not_mem_nil, or_false]
    rcases hl with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- Two pigeon groups share no pigeon. -/
def GroupDisj {m : Nat} (a b : List (Fin m)) : Prop :=
  ∀ p ∈ a, ∀ q ∈ b, p ≠ q

/-- In a pairwise-disjoint family, `g` is disjoint from every member of `G.erase g`. -/
theorem groupDisj_of_mem_erase {m : Nat} :
    ∀ {G : List (List (Fin m))}, G.Pairwise GroupDisj → ∀ {g g' : List (Fin m)},
      g ∈ G → g' ∈ G.erase g → GroupDisj g g' := by
  intro G
  induction G with
  | nil => intro _ _ _ hg; cases hg
  | cons a G ih =>
      intro hP g g' hg hg'
      have hrest := (List.pairwise_cons.mp hP)
      by_cases hag : a = g
      · subst hag
        rw [List.erase_cons_head] at hg'
        exact hrest.1 g' hg'
      · rw [List.erase_cons_tail (by simpa using hag)] at hg'
        have hgG : g ∈ G := by
          rcases List.mem_cons.mp hg with h | h
          · exact absurd h.symm hag
          · exact h
        rcases List.mem_cons.mp hg' with rfl | h
        · intro p hp q hq hpq
          exact hrest.1 g hgG q hq p hp hpq.symm
        · exact ih hrest.2 hgG h

/-- Sublists have shorter flattenings. -/
theorem sublist_flatten_length_le {α : Type} :
    ∀ {T G : List (List α)}, T.Sublist G → T.flatten.length ≤ G.flatten.length := by
  intro T G h
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [List.flatten_cons, List.length_append]; omega
  | cons_cons a _ ih => simp only [List.flatten_cons, List.length_append]; omega

/-- Sub-family clause: some pigeon of the groups `T` sits in a hole of `K` outside `H`. -/
def famClause (m n : Nat) (K : List (Fin n)) (T : List (List (Fin m))) (H : List (Fin n)) :
    Clause (m * n) :=
  blockClause m n T.flatten (K.filter fun j => decide (j ∉ H))

/-- Pigeon–group pairs of a family. -/
def famPairs {m : Nat} (T : List (List (Fin m))) : List (List (Fin m) × Fin m) :=
  T.flatMap fun g => g.map fun p => (g, p)

/-- There is one pigeon–group pair per pigeon of the family. -/
theorem famPairs_length {m : Nat} (T : List (List (Fin m))) :
    (famPairs T).length = T.flatten.length := by
  induction T with
  | nil => rfl
  | cons g T ih => simp [famPairs, List.flatMap_cons] at ih ⊢; try omega

/-- Membership in the pigeon–group pairs of a family. -/
theorem mem_famPairs {m : Nat} {T : List (List (Fin m))} {g : List (Fin m)} {p : Fin m} :
    (g, p) ∈ famPairs T ↔ g ∈ T ∧ p ∈ g := by
  simp only [famPairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨g', hg', p', hp', rfl, rfl⟩; exact ⟨hg', hp'⟩
  · rintro ⟨hg, hp⟩; exact ⟨g, hg, p, hp, rfl, rfl⟩

/-- One elimination round for a fixed sub-family `T`: from all clauses of the previous round,
derive `famClause K T (H ++ [j])` in at most `2 * F * F + F` steps. -/
theorem bp_round_step {m n : Nat} (G : List (List (Fin m))) (hG : G.Pairwise GroupDisj)
    (K : List (Fin n)) (F : Nat) (hF : G.flatten.length ≤ F) (H : List (Fin n)) (j : Fin n)
    (h : Nat) (D₁ : ResDeriv (wphpCNF m n))
    (hprev : ∀ T, T.Sublist G → h + 1 ≤ T.length → D₁.Covers (famClause m n K T H))
    (T : List (List (Fin m))) (hT : T.Sublist G) (hTlen : h + 2 ≤ T.length)
    (D₂ : ResDeriv (wphpCNF m n)) (hD₂ : D₁.Le D₂) :
    ∃ D' : ResDeriv (wphpCNF m n), D₂.Le D' ∧ D'.len ≤ D₂.len + (2 * F * F + F) ∧
      D'.Covers (famClause m n K T (H ++ [j])) := by
  have hTF : T.flatten.length ≤ F := Nat.le_trans (sublist_flatten_length_le hT) hF
  have hTP : T.Pairwise GroupDisj := hG.sublist hT
  let Y : List (Fin m) × Fin m → Clause (m * n) := fun gp =>
    negVar m n gp.2 j :: famClause m n K (T.erase gp.1) (H ++ [j])
  -- Phase 1: derive `Y (g, p)` for every pigeon `p` of every group `g ∈ T`.
  obtain ⟨D₃, hD₃, hlen₃, hcov₃⟩ := ResDeriv.forEach (famPairs T) Y (2 * F) D₂ (by
    intro gp hgp D hD
    obtain ⟨g, p⟩ := gp
    obtain ⟨hg, hp⟩ := mem_famPairs.mp hgp
    let qs := (T.erase g).flatten
    have hqs : qs.length ≤ F :=
      Nat.le_trans (sublist_flatten_length_le ((List.erase_sublist).trans hT)) hF
    have hne : ∀ q ∈ qs, p ≠ q := by
      intro q hq
      obtain ⟨g', hg', hq'⟩ := List.mem_flatten.mp hq
      exact groupDisj_of_mem_erase hTP hg hg' p hp q hq'
    obtain ⟨D₄, hD₄, hlen₄, hcov₄⟩ := ResDeriv.forEach qs
      (fun q => [negVar m n p j, negVar m n q j]) 1 D (by
        intro q hq D' _
        exact D'.addInj (hne q hq) j)
    have hEsub : (T.erase g).Sublist G := (List.erase_sublist).trans hT
    have hElen : h + 1 ≤ (T.erase g).length := by
      rw [List.length_erase_of_mem hg]; omega
    have hA : D₄.Covers (famClause m n K (T.erase g) H) :=
      hD₄ _ (hD _ (hD₂ _ (hprev _ hEsub hElen)))
    obtain ⟨D₅, hD₅, hlen₅, hcov₅⟩ := ResDeriv.resolveChain
      (qs.map fun q => (wphpVar m n q j, [negVar m n p j, negVar m n q j])) D₄ _ (Y (g, p)) hA
      (by
        intro it hit
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit
        exact hcov₄ q hq)
      (by
        intro l hl
        obtain ⟨q, hq, j', hj', rfl⟩ := mem_blockClause.mp hl
        obtain ⟨hj'K, hj'H⟩ := List.mem_filter.mp hj'
        by_cases hjj : j' = j
        · subst hjj
          exact Or.inl ⟨rfl, _, List.mem_map_of_mem hq, rfl⟩
        · refine Or.inr (List.mem_cons_of_mem _ (mem_blockClause.mpr ⟨q, hq, j', ?_, rfl⟩))
          refine List.mem_filter.mpr ⟨hj'K, decide_eq_true ?_⟩
          intro hmem
          rcases List.mem_append.mp hmem with h1 | h1
          · exact of_decide_eq_true hj'H h1
          · exact hjj (List.mem_singleton.mp h1))
      (by
        intro it hit l hl
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact Or.inr List.mem_cons_self
        · exact Or.inl rfl)
    refine ⟨D₅, hD₄.trans hD₅, ?_, hcov₅⟩
    simp only [List.length_map] at hlen₅
    omega)
  -- Phase 2: resolve the previous-round clause of `T` against all `Y (g, p)`.
  have hA₀ : D₃.Covers (famClause m n K T H) := hD₃ _ (hD₂ _ (hprev T hT (by omega)))
  obtain ⟨D₄, hD₄, hlen₄, hcov₄⟩ := ResDeriv.resolveChain
    ((famPairs T).map fun gp => (wphpVar m n gp.2 j, Y gp)) D₃ _ (famClause m n K T (H ++ [j])) hA₀
    (by
      intro it hit
      obtain ⟨gp, hgp, rfl⟩ := List.mem_map.mp hit
      exact hcov₃ gp hgp)
    (by
      intro l hl
      obtain ⟨q, hq, j', hj', rfl⟩ := mem_blockClause.mp hl
      obtain ⟨hj'K, hj'H⟩ := List.mem_filter.mp hj'
      by_cases hjj : j' = j
      · subst hjj
        obtain ⟨g, hg, hqg⟩ := List.mem_flatten.mp hq
        exact Or.inl ⟨rfl, _, List.mem_map_of_mem (mem_famPairs.mpr ⟨hg, hqg⟩), rfl⟩
      · refine Or.inr (mem_blockClause.mpr ⟨q, hq, j', ?_, rfl⟩)
        refine List.mem_filter.mpr ⟨hj'K, decide_eq_true ?_⟩
        intro hmem
        rcases List.mem_append.mp hmem with h1 | h1
        · exact of_decide_eq_true hj'H h1
        · exact hjj (List.mem_singleton.mp h1))
    (by
      intro it hit l hl
      obtain ⟨⟨g, p⟩, hgp, rfl⟩ := List.mem_map.mp hit
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact Or.inl rfl
      · refine Or.inr (blockClause_mono (fun q hq => ?_) (fun j' hj' => hj') l hl')
        obtain ⟨g', hg', hqg'⟩ := List.mem_flatten.mp hq
        exact List.mem_flatten.mpr ⟨g', (List.erase_sublist).subset hg', hqg'⟩)
  refine ⟨D₄, hD₃.trans hD₄, ?_, hcov₄⟩
  simp only [List.length_map, famPairs_length] at hlen₃ hlen₄
  have h1 : T.flatten.length * (2 * F) ≤ F * (2 * F) := Nat.mul_le_mul_right _ hTF
  have h2 : F * (2 * F) = 2 * F * F := by rw [Nat.mul_comm]
  omega

/-- **Sub-family elimination lemma.** If every group `g ∈ G` (pairwise disjoint) has its block
clause over `K` covered, then after `h ≤ |J|` rounds every sub-family `T` of at least `h + 1` groups
has its clause over `K` minus the first `h` holes of `J` covered. -/
theorem bp_subset_lemma {m n : Nat} (G : List (List (Fin m))) (hG : G.Pairwise GroupDisj)
    (K J : List (Fin n)) (F : Nat) (hF : G.flatten.length ≤ F)
    (D : ResDeriv (wphpCNF m n)) (hbase : ∀ g ∈ G, D.Covers (blockClause m n g K)) :
    ∀ h, h ≤ J.length → ∃ D' : ResDeriv (wphpCNF m n), D.Le D' ∧
      D'.len ≤ D.len + h * (2 ^ G.length * (2 * F * F + F)) ∧
      ∀ T, T.Sublist G → h + 1 ≤ T.length → D'.Covers (famClause m n K T (J.take h)) := by
  intro h
  induction h with
  | zero =>
      intro _
      refine ⟨D, ResDeriv.Le.refl D, by simp, fun T hT hlen => ?_⟩
      obtain ⟨g, hg⟩ : ∃ g, g ∈ T := by
        cases T with
        | nil => simp at hlen
        | cons g _ => exact ⟨g, List.mem_cons_self⟩
      refine (hbase g (hT.subset hg)).weaken (blockClause_mono (fun p hp => ?_) (fun j hj => ?_))
      · exact List.mem_flatten.mpr ⟨g, hg, hp⟩
      · exact List.mem_filter.mpr ⟨hj, by simp⟩
  | succ h ih =>
      intro hh
      obtain ⟨D₁, hD₁, hlen₁, hcov₁⟩ := ih (by omega)
      have hlt : h < J.length := by omega
      have htake : J.take (h + 1) = J.take h ++ [J[h]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
      let tasks := G.sublists.filter fun T => decide (h + 2 ≤ T.length)
      obtain ⟨D₂, hD₂, hlen₂, hcov₂⟩ := ResDeriv.forEach tasks
        (fun T => famClause m n K T (J.take h ++ [J[h]])) (2 * F * F + F) D₁ (by
          intro T hT D hD
          obtain ⟨hTs, hTl⟩ := List.mem_filter.mp hT
          exact bp_round_step G hG K F hF (J.take h) J[h] h D₁ hcov₁ T
            (List.mem_sublists.mp hTs) (of_decide_eq_true hTl) D hD)
      refine ⟨D₂, hD₁.trans hD₂, ?_, fun T hT hlen => ?_⟩
      · have htl : tasks.length ≤ 2 ^ G.length := by
          rw [← List.length_sublists]; exact List.length_filter_le _ _
        have := Nat.mul_le_mul_right (2 * F * F + F) htl
        rw [Nat.succ_mul]
        omega
      · rw [htake]
        exact hcov₂ T (List.mem_filter.mpr ⟨List.mem_sublists.mpr hT, decide_eq_true hlen⟩)


/-! ## Section 5: The Buss–Pitassi Level Construction -/

/-- Duplicate-free filters of `Fin N` landing in an interval of width `w` have length at most `w`. -/
theorem finRange_filter_length_le_of_interval (N a w : Nat) (P : Fin N → Bool)
    (hP : ∀ x, P x = true → a ≤ x.val ∧ x.val < a + w) :
    ((List.finRange N).filter P).length ≤ w := by
  have hnd : (((List.finRange N).filter P).map Fin.val).Nodup :=
    ((List.nodup_finRange N).filter P).map Fin.val_injective
  have hsub : ∀ x ∈ ((List.finRange N).filter P).map Fin.val, x ∈ List.range' a w := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hP y (List.mem_filter.mp hy).2
    exact List.mem_range'_1.mpr ⟨this.1, this.2⟩
  have := nodup_length_le_of_subset _ _ hnd hsub
  simpa using this

/-- Flattening a family of short lists. -/
theorem length_flatten_le {α : Type} (w : Nat) :
    ∀ G : List (List α), (∀ g ∈ G, g.length ≤ w) → G.flatten.length ≤ G.length * w := by
  intro G
  induction G with
  | nil => intro _; simp
  | cons g G ih =>
      intro h
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := h g List.mem_cons_self
      have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      omega

/-- Level-`ℓ` super-pigeon number `t`: the pigeons in `[t * (k + 1) ^ ℓ, (t + 1) * (k + 1) ^ ℓ)`. -/
def bpBlock (m k ℓ t : Nat) : List (Fin m) :=
  (List.finRange m).filter fun p => decide (t * (k + 1) ^ ℓ ≤ p.val ∧ p.val < (t + 1) * (k + 1) ^ ℓ)

/-- Holes still present at level `ℓ`: those with index at least `ℓ * k`. -/
def bpHolesFrom (n k ℓ : Nat) : List (Fin n) :=
  (List.finRange n).filter fun j => decide (ℓ * k ≤ j.val)

/-- Holes eliminated in round `ℓ`: those with index in `[ℓ * k, ℓ * k + k)`. -/
def bpHolesAt (n k ℓ : Nat) : List (Fin n) :=
  (List.finRange n).filter fun j => decide (ℓ * k ≤ j.val ∧ j.val < ℓ * k + k)

/-- The `k + 1` level-`ℓ` super-pigeons merged into level-`(ℓ + 1)` super-pigeon `t`. -/
def bpChildren (m k ℓ t : Nat) : List (List (Fin m)) :=
  (List.range (k + 1)).map fun c => bpBlock m k ℓ ((k + 1) * t + c)

/-- Membership in a level-`ℓ` super-pigeon. -/
theorem mem_bpBlock {m k ℓ t : Nat} {p : Fin m} :
    p ∈ bpBlock m k ℓ t ↔ t * (k + 1) ^ ℓ ≤ p.val ∧ p.val < (t + 1) * (k + 1) ^ ℓ := by
  simp [bpBlock]

/-- A level-`ℓ` super-pigeon has at most `(k + 1) ^ ℓ` pigeons. -/
theorem bpBlock_length_le (m k ℓ t : Nat) : (bpBlock m k ℓ t).length ≤ (k + 1) ^ ℓ := by
  apply finRange_filter_length_le_of_interval m (t * (k + 1) ^ ℓ)
  intro x hx
  have := of_decide_eq_true hx
  rw [Nat.succ_mul] at this
  exact this

/-- At most `k` holes are eliminated per round. -/
theorem bpHolesAt_length_le (n k ℓ : Nat) : (bpHolesAt n k ℓ).length ≤ k :=
  finRange_filter_length_le_of_interval n (ℓ * k) k _ fun _ hx => of_decide_eq_true hx

/-- Every level-`(ℓ + 1)` super-pigeon has exactly `k + 1` children. -/
theorem bpChildren_length (m k ℓ t : Nat) : (bpChildren m k ℓ t).length = k + 1 := by
  simp [bpChildren]

/-- Distinct children are disjoint. -/
theorem bpChildren_pairwise (m k ℓ t : Nat) : (bpChildren m k ℓ t).Pairwise GroupDisj := by
  unfold bpChildren
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range (n := k + 1)).imp ?_
  intro c c' hcc' p hp q hq hpq
  subst hpq
  have h1 := (mem_bpBlock.mp hp).2
  have h2 := (mem_bpBlock.mp hq).1
  have h3 : ((k + 1) * t + c + 1) * (k + 1) ^ ℓ ≤ ((k + 1) * t + c') * (k + 1) ^ ℓ :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Children pigeons lie in the parent super-pigeon. -/
theorem bpChildren_flatten_sub (m k ℓ t : Nat) :
    ∀ p ∈ (bpChildren m k ℓ t).flatten, p ∈ bpBlock m k (ℓ + 1) t := by
  intro p hp
  obtain ⟨g, hg, hpg⟩ := List.mem_flatten.mp hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
  have hc' := List.mem_range.mp hc
  obtain ⟨h1, h2⟩ := mem_bpBlock.mp hpg
  refine mem_bpBlock.mpr ⟨?_, ?_⟩
  · have : t * (k + 1) ^ (ℓ + 1) ≤ ((k + 1) * t + c) * (k + 1) ^ ℓ := by
      rw [Nat.pow_succ]
      nlinarith
    omega
  · have : ((k + 1) * t + c + 1) * (k + 1) ^ ℓ ≤ (t + 1) * (k + 1) ^ (ℓ + 1) := by
      rw [Nat.pow_succ]
      nlinarith
    omega

/-- The children of a level-`(ℓ + 1)` super-pigeon have at most `(k + 1) ^ (ℓ + 1)` pigeons. -/
theorem bpChildren_flatten_length_le (m k ℓ t : Nat) :
    (bpChildren m k ℓ t).flatten.length ≤ (k + 1) ^ (ℓ + 1) := by
  have h := length_flatten_le ((k + 1) ^ ℓ) (bpChildren m k ℓ t) (by
    intro g hg
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg
    exact bpBlock_length_le m k ℓ _)
  rw [bpChildren_length] at h
  rw [Nat.pow_succ, Nat.mul_comm]
  exact h

/-- Holes surviving round `ℓ` are the holes of level `ℓ + 1`. -/
theorem bpHoles_step (n k ℓ : Nat) :
    ∀ j ∈ (bpHolesFrom n k ℓ).filter (fun j => decide (j ∉ bpHolesAt n k ℓ)),
      j ∈ bpHolesFrom n k (ℓ + 1) := by
  intro j hj
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hj
  have h1' := of_decide_eq_true (List.mem_filter.mp h1).2
  have h2' : j ∉ bpHolesAt n k ℓ := of_decide_eq_true h2
  refine List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true ?_⟩
  by_contra hlt
  exact h2' (List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true ⟨h1', by
    rw [Nat.succ_mul] at hlt; omega⟩⟩)

/-- No hole survives `L` rounds when `n ≤ k * L`. -/
theorem bpHolesFrom_final (n k L : Nat) (hn : n ≤ k * L) : bpHolesFrom n k L = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro j _
  have := j.isLt
  have : ¬(L * k ≤ j.val) := by rw [Nat.mul_comm]; omega
  simpa using this

/-- Per-round cost bound used by the level construction. -/
def bpRoundCost (k M : Nat) : Nat :=
  k * (2 ^ (k + 1) * (2 * M * M + M))

/-- **Level invariant of the Buss–Pitassi construction.** After `ℓ ≤ L` rounds, every level-`ℓ`
super-pigeon `t < (k + 1) ^ (L - ℓ)` has its block clause over the surviving holes covered. -/
theorem bp_levels {m n k L : Nat} (hM : (k + 1) ^ L ≤ m) :
    ∀ ℓ, ℓ ≤ L → ∃ D : ResDeriv (wphpCNF m n),
      D.len ≤ (k + 1) ^ L + ℓ * ((k + 1) ^ L * bpRoundCost k ((k + 1) ^ L)) ∧
      ∀ t, t < (k + 1) ^ (L - ℓ) →
        D.Covers (blockClause m n (bpBlock m k ℓ t) (bpHolesFrom n k ℓ)) := by
  intro ℓ
  induction ℓ with
  | zero =>
      intro _
      obtain ⟨D, _, hlen, hcov⟩ := ResDeriv.forEach (List.range ((k + 1) ^ L))
        (fun t => blockClause m n (bpBlock m k 0 t) (bpHolesFrom n k 0)) 1
        (ResDeriv.empty (wphpCNF m n)) (by
          intro t ht D _
          have htm : t < m := Nat.lt_of_lt_of_le (List.mem_range.mp ht) hM
          obtain ⟨D', hle, hlen', hcov'⟩ := D.addAxiom (wphpTotalityClause_mem (n := n) ⟨t, htm⟩)
          refine ⟨D', hle, hlen', hcov'.weaken (totality_sub_blockClause _ _ ?_ _ ?_)⟩
          · exact mem_bpBlock.mpr ⟨by simp, by simp⟩
          · intro j; exact List.mem_filter.mpr ⟨List.mem_finRange j, by simp⟩)
      refine ⟨D, ?_, fun t ht => hcov t (List.mem_range.mpr (by simpa using ht))⟩
      simp only [List.length_range, Nat.mul_one, ResDeriv.empty, ResDeriv.len] at hlen
      simp only [ResDeriv.len, Nat.zero_mul, Nat.add_zero]
      simpa using hlen
  | succ ℓ ih =>
      intro hℓ
      obtain ⟨D₀, hlen₀, hcov₀⟩ := ih (by omega)
      have hLℓ : L - ℓ = (L - (ℓ + 1)) + 1 := by omega
      obtain ⟨D, hD, hlen, hcov⟩ := ResDeriv.forEach (List.range ((k + 1) ^ (L - (ℓ + 1))))
        (fun t => blockClause m n (bpBlock m k (ℓ + 1) t) (bpHolesFrom n k (ℓ + 1)))
        (bpRoundCost k ((k + 1) ^ L)) D₀ (by
          intro t ht D hD
          have ht' := List.mem_range.mp ht
          have hF : (bpChildren m k ℓ t).flatten.length ≤ (k + 1) ^ L :=
            Nat.le_trans (bpChildren_flatten_length_le m k ℓ t)
              (Nat.pow_le_pow_right (Nat.succ_pos k) hℓ)
          obtain ⟨D', hD', hlen', hcov'⟩ := bp_subset_lemma (bpChildren m k ℓ t)
            (bpChildren_pairwise m k ℓ t) (bpHolesFrom n k ℓ) (bpHolesAt n k ℓ) ((k + 1) ^ L) hF D (by
              intro g hg
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
              have hc' := List.mem_range.mp hc
              apply hD
              apply hcov₀
              rw [hLℓ, Nat.pow_succ]
              nlinarith) (bpHolesAt n k ℓ).length (Nat.le_refl _)
          refine ⟨D', hD', ?_, ?_⟩
          · have hJ := bpHolesAt_length_le n k ℓ
            rw [bpChildren_length] at hlen'
            have := Nat.mul_le_mul_right (2 ^ (k + 1) * (2 * ((k + 1) ^ L) * ((k + 1) ^ L) + ((k + 1) ^ L))) hJ
            unfold bpRoundCost
            omega
          · have hT := hcov' (bpChildren m k ℓ t) (List.Sublist.refl _) (by
              rw [bpChildren_length]; have := bpHolesAt_length_le n k ℓ; omega)
            rw [List.take_length] at hT
            exact hT.weaken (blockClause_mono (bpChildren_flatten_sub m k ℓ t) (bpHoles_step n k ℓ)))
      refine ⟨D, ?_, fun t ht => hcov t (List.mem_range.mpr ht)⟩
      rw [List.length_range] at hlen
      have hpow : (k + 1) ^ (L - (ℓ + 1)) ≤ (k + 1) ^ L := Nat.pow_le_pow_right (Nat.succ_pos k) (by omega)
      have := Nat.mul_le_mul_right (bpRoundCost k ((k + 1) ^ L)) hpow
      rw [Nat.succ_mul]
      omega

/-- **Buss–Pitassi (`1997`) `DAGRes` upper bound, explicit parameters
(`buss_pitassi_wphp_dagRes_ub_param`).** For every `k, L` with `n ≤ k * L` and every
`m ≥ M := (k + 1) ^ L`, `wphpCNF m n` has a `DAGRes` refutation with at most
`M + L * (M * k * 2 ^ (k + 1) * (2 * M * M + M)) + 1` lines. -/
theorem buss_pitassi_wphp_dagRes_ub_param (k L m n : Nat) (hn : n ≤ k * L)
    (hM : (k + 1) ^ L ≤ m) :
    ∃ π : DAGResProof (wphpCNF m n),
      π.size ≤ (k + 1) ^ L + L * ((k + 1) ^ L * bpRoundCost k ((k + 1) ^ L)) + 1 := by
  obtain ⟨D, hlen, hcov⟩ := bp_levels (n := n) hM L (Nat.le_refl L)
  have h0 := hcov 0 (by simp)
  rw [bpHolesFrom_final n k L hn, blockClause_nil_holes] at h0
  obtain ⟨π, hπ⟩ := D.toProof h0
  exact ⟨π, by omega⟩

/-- The functional version of `buss_pitassi_wphp_dagRes_ub_param`. -/
theorem buss_pitassi_fwphp_dagRes_ub_param (k L m n : Nat) (hn : n ≤ k * L)
    (hM : (k + 1) ^ L ≤ m) :
    ∃ π : DAGResProof (fwphpCNF m n),
      π.size ≤ (k + 1) ^ L + L * ((k + 1) ^ L * bpRoundCost k ((k + 1) ^ L)) + 1 := by
  obtain ⟨π, hπ⟩ := buss_pitassi_wphp_dagRes_ub_param k L m n hn hM
  obtain ⟨π', hπ'⟩ := dagRes_fwphp_of_wphp π
  exact ⟨π', hπ' ▸ hπ⟩


/-! ## Section 6: Asymptotic Buss–Pitassi Bound `2 ^ O(√(n log n))` -/

/-- Buss–Pitassi block parameter `k = ⌊√(n log₂ n)⌋ + 1`. -/
def bpK (n : Nat) : Nat :=
  Nat.sqrt (n * Nat.log2 n) + 1

/-- Number of rounds `L = ⌊n / k⌋ + 1`, so that `n ≤ k * L`. -/
def bpL (n : Nat) : Nat :=
  n / bpK n + 1

/-- Number of pigeons used by the construction: `(k + 1) ^ L`. -/
def bpPigeons (n : Nat) : Nat :=
  (bpK n + 1) ^ bpL n

/-- Arithmetic facts behind the asymptotic instantiation. -/
theorem bp_arith (n : Nat) (hn : 2 ≤ n) :
    2 ≤ bpK n ∧ n ≤ bpK n * bpL n ∧ bpL n ≤ bpK n ∧ bpK n + 1 ≤ 2 ^ (Nat.log2 n + 2) ∧
      (Nat.log2 n + 2) * bpL n ≤ 6 * bpK n := by
  have hn0 : n ≠ 0 := by omega
  set g := Nat.log2 n with hg
  have hg1 : 1 ≤ g := (Nat.le_log2 hn0).mpr (by simpa using hn)
  have hgn : g ≤ n := Nat.le_trans (Nat.lt_two_pow_self).le (Nat.log2_self_le hn0)
  have hlt := Nat.lt_log2_self (n := n)
  rw [← hg] at hlt
  set X := n * g with hX
  set s := Nat.sqrt X with hs
  have hk : bpK n = s + 1 := rfl
  have hXk : X < (s + 1) * (s + 1) := Nat.lt_succ_sqrt X
  have hnX : n ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_right n hg1
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hsn : s ≤ n := by
    have h1 : s * s ≤ n * n :=
      Nat.le_trans (Nat.sqrt_le X) (by rw [hX]; exact Nat.mul_le_mul_left n hgn)
    exact Nat.mul_self_le_mul_self_iff.mp h1
  have hdiv : (s + 1) * (n / (s + 1)) ≤ n := Nat.mul_div_le n (s + 1)
  have hq : n / (s + 1) < s + 1 :=
    Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_trans hdiv hnX) hXk)
  have hgq : g * (n / (s + 1)) < s + 1 := by
    have h1 : (s + 1) * (g * (n / (s + 1))) ≤ X := by
      calc (s + 1) * (g * (n / (s + 1))) = g * ((s + 1) * (n / (s + 1))) := by ring
        _ ≤ g * n := Nat.mul_le_mul_left g hdiv
        _ = X := by rw [hX, Nat.mul_comm]
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h1 hXk)
  have hgk : g < s + 1 := by
    have h1 : g * g < (s + 1) * (s + 1) :=
      Nat.lt_of_le_of_lt (by rw [hX, Nat.mul_comm n g]; exact Nat.mul_le_mul_left g hgn) hXk
    exact Nat.mul_self_lt_mul_self_iff.mp h1
  have hL : bpL n = n / (s + 1) + 1 := rfl
  refine ⟨by omega, ?_, by omega, ?_, ?_⟩
  · rw [hk, hL]
    have := Nat.div_add_mod n (s + 1)
    have := Nat.mod_lt n (show 0 < s + 1 by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · rw [hk, Nat.pow_succ, Nat.pow_succ]
    omega
  · rw [hk, hL]
    have : (g + 2) * (n / (s + 1) + 1) = g * (n / (s + 1)) + 2 * (n / (s + 1)) + g + 2 := by ring
    omega

/-- The construction uses at most `2 ^ (6 * k)` pigeons. -/
theorem bpPigeons_le (n : Nat) (hn : 2 ≤ n) : bpPigeons n ≤ 2 ^ (6 * bpK n) := by
  obtain ⟨_, _, _, hk2, hgL⟩ := bp_arith n hn
  calc bpPigeons n = (bpK n + 1) ^ bpL n := rfl
    _ ≤ (2 ^ (Nat.log2 n + 2)) ^ bpL n := Nat.pow_le_pow_left hk2 _
    _ = 2 ^ ((Nat.log2 n + 2) * bpL n) := by rw [← Nat.pow_mul]
    _ ≤ 2 ^ (6 * bpK n) := Nat.pow_le_pow_right (by omega) hgL

/-- **Buss–Pitassi sub-exponential `DAGRes` upper bound (`buss_pitassi_wphp_subexp_dagRes_ub`).**
For `n ≥ 2` and `k = ⌊√(n log₂ n)⌋ + 1`, whenever `m ≥ bpPigeons n` (at most `2 ^ (6 * k)` pigeons),
`wphpCNF m n` has a `DAGRes` refutation of size at most `2 ^ (24 * k) = 2 ^ O(√(n log n))`. -/
theorem buss_pitassi_wphp_subexp_dagRes_ub (m n : Nat) (hn : 2 ≤ n) (hm : bpPigeons n ≤ m) :
    ∃ π : DAGResProof (wphpCNF m n), π.size ≤ 2 ^ (24 * bpK n) := by
  obtain ⟨hk2, hnkL, hLk, _, _⟩ := bp_arith n hn
  obtain ⟨π, hπ⟩ := buss_pitassi_wphp_dagRes_ub_param (bpK n) (bpL n) m n hnkL hm
  refine ⟨π, Nat.le_trans hπ ?_⟩
  set k := bpK n
  set L := bpL n
  set M := (k + 1) ^ L
  have hM : M ≤ 2 ^ (6 * k) := bpPigeons_le n hn
  have hkpow : k ≤ 2 ^ k := (Nat.lt_two_pow_self).le
  have hLpow : L ≤ 2 ^ k := Nat.le_trans hLk hkpow
  have hMM : 2 * M * M + M ≤ 4 * (2 ^ (6 * k) * 2 ^ (6 * k)) := by
    have h1 : M * M ≤ 2 ^ (6 * k) * 2 ^ (6 * k) := Nat.mul_le_mul hM hM
    have h2 : M ≤ M * M := Nat.le_mul_self M
    nlinarith
  have hbig : L * (M * bpRoundCost k M) ≤ 2 ^ (21 * k + 3) := by
    unfold bpRoundCost
    calc L * (M * (k * (2 ^ (k + 1) * (2 * M * M + M))))
        ≤ 2 ^ k * (2 ^ (6 * k) * (2 ^ k * (2 ^ (k + 1) * (4 * (2 ^ (6 * k) * 2 ^ (6 * k)))))) := by
          apply Nat.mul_le_mul hLpow
          apply Nat.mul_le_mul hM
          apply Nat.mul_le_mul hkpow
          exact Nat.mul_le_mul_left _ hMM
      _ = 2 ^ (21 * k + 3) := by ring
  have h3 : 2 ^ (6 * k) ≤ 2 ^ (21 * k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 ^ (21 * k + 3) * 4 ≤ 2 ^ (24 * k) := by
    rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : 1 ≤ 2 ^ (21 * k + 3) := Nat.one_le_two_pow
  omega

/-- The functional version of `buss_pitassi_wphp_subexp_dagRes_ub`. -/
theorem buss_pitassi_fwphp_subexp_dagRes_ub (m n : Nat) (hn : 2 ≤ n) (hm : bpPigeons n ≤ m) :
    ∃ π : DAGResProof (fwphpCNF m n), π.size ≤ 2 ^ (24 * bpK n) := by
  obtain ⟨π, hπ⟩ := buss_pitassi_wphp_subexp_dagRes_ub m n hn hm
  obtain ⟨π', hπ'⟩ := dagRes_fwphp_of_wphp π
  exact ⟨π', hπ' ▸ hπ⟩

/-- `2304 * e < 2 ^ e` for every `e ≥ 16`. -/
theorem mul_2304_lt_two_pow (e : Nat) (he : 16 ≤ e) : 2304 * e < 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
      have h1 : 2 ^ 16 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he
      rw [Nat.pow_succ]
      omega

/-- For `n ≥ 2 ^ 16` the Buss–Pitassi exponent `24 * k` is below `n`. -/
theorem bpK_exponent_lt (n : Nat) (hn : 2 ^ 16 ≤ n) : 24 * bpK n < n := by
  have hn0 : n ≠ 0 := by omega
  set g := Nat.log2 n with hg
  have hg16 : 16 ≤ g := (Nat.le_log2 hn0).mpr hn
  have hgn : 2304 * g < n := Nat.lt_of_lt_of_le (mul_2304_lt_two_pow g hg16) (Nat.log2_self_le hn0)
  set s := Nat.sqrt (n * g) with hs
  have hss : s * s ≤ n * g := Nat.sqrt_le _
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by nlinarith)
  have h48 : (48 * s) * (48 * s) < n * n := by nlinarith
  have := Nat.mul_self_lt_mul_self_iff.mp h48
  show 24 * (s + 1) < n
  omega

end PNP.WeakPigeonholeResArbitraryM
