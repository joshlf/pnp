/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import PNP.RazborovPseudoWidthWPHPCore
import PNP.RRefExponentialLowerBound
import PNP.ExpanderOddMatchingResLB

/-!
# Positive Calculus and Functional Weak Pigeonhole Normal Form

Formalizes the normal-form preprocessing pipeline for general DAG Resolution refutations of
relativized functional weak pigeonhole formulas `fwphpOn U n`:

1. **Zero-Restriction & Reindexing (`fwphpOn_zero_restrict_to_fwphpCNF`):**
   `fwphpOn U n` restricts totality axioms to `i ∈ U` while retaining injectivity and
   functionality clauses over all `Fin m`. Assigning `x_{i, j} := false` for every `i ∉ U`
   satisfies every clause touching `i ∉ U` and reindexes `U` (`U.Nodup`) onto `Fin U.length`,
   yielding a refutation of `fwphpCNF U.length n` of size `≤ 2 * π.size` via
   `restrictRenameProof` and `dagResSubsume`.
2. **Positive Calculus (`PClause`, `PCStep`, `PCProof`, Proposition 5 `θ`):**
   Implements Razborov's (2003) positive-calculus representation (`PClause m n := Fin m → Finset
   (Fin n)`), totality axioms `T_i` (`pcTotalityAxiom`), injectivity axioms `Q_{i₁, i₂; j}`
   (`pcInjAxiom`), weakening, pigeon-wise intersection resolution, soundness (`pcProof_unsat`),
   and the exact `1`-to-`1` translation `dagResToPC` from `DAGResProof (fwphpCNF m n)` (`P.size
   = π.size`).

## References
- A. A. Razborov (2003), *Resolution lower bounds for the weak functional pigeonhole principle*,
  *Theor. Comput. Sci.* 303(1):233–243, `doi:10.1016/S0304-3975(02)00453-X`, Section 2
  (Proposition 5).
-/

set_option autoImplicit false

namespace PNP.PositiveCalculusFPHPNormalFormCore

open Finset
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.ParallelKtAndWeakProofBarrier
open PNP.WeakPigeonholeComposition
open PNP.WeakPigeonholeResArbitraryM
open PNP.RazborovPseudoWidthWPHP
open PNP.RRefExponentialLowerBound
open PNP.ExpanderOddMatchingResLB

/-! ## Section 1: Zero-Restriction and Reindexing of `fwphpOn U n` to `fwphpCNF U.length n` -/

/-- Auxiliary CNF extending `fwphpCNF m n` with swapped-order injectivity clauses so that
reindexing an unordered list `U` maps directly via `restrictRenameProof`. -/
def fwphpSwappedCNF (m n : Nat) : CNF (m * n) :=
  fwphpCNF m n ++
    ((List.finRange m).flatMap fun i₁ =>
      ((List.finRange m).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
        (List.finRange n).map fun j => wphpInjectivityClause m n i₂ i₁ j)

/-- Every clause of `fwphpSwappedCNF m n` is subsumed by a clause of `fwphpCNF m n`. -/
theorem fwphpSwappedCNF_subsumed (m n : Nat) :
    ∀ c ∈ fwphpSwappedCNF m n, ∃ d ∈ fwphpCNF m n, ∀ l ∈ d, l ∈ c := by
  intro c hc
  rcases List.mem_append.mp hc with hmem | hswap
  · exact ⟨c, hmem, fun _ hl => hl⟩
  · obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hswap
    obtain ⟨i₂, hi₂, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
    have hlt : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp hi₂).2
    refine ⟨wphpInjectivityClause m n i₁ i₂ j,
      mem_fwphpCNF_of_mem_wphpCNF (List.mem_append_right _ ?_), fun l hl => ?_⟩
    · refine List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁, ?_⟩
      refine List.mem_flatMap.mpr ⟨i₂, List.mem_filter.mpr ⟨List.mem_finRange i₂,
        decide_eq_true hlt⟩, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
    · simp only [wphpInjectivityClause, weakPhpInjectivityClause, weakPhpVar, List.mem_cons,
        List.not_mem_nil, or_false] at hl ⊢
      tauto

/-- Partial assignment setting `x_{i, j} := false` for every pigeon `i ∉ U` and leaving `i ∈ U`
unassigned. -/
def zeroOutOutside {m n : Nat} (hn : 0 < n) (U : List (Fin m)) (v : Fin (m * n)) : Option Bool :=
  if decodeWphpPigeon hn v ∈ U then none else some false

/-- Renaming projecting variables of `i ∈ U` to their index `U.idxOf i : Fin U.length`. -/
def reindexInU {m n : Nat} (hn : 0 < n) (U : List (Fin m)) (v : Fin (m * n)) :
    Option (Fin (U.length * n)) :=
  if h : decodeWphpPigeon hn v ∈ U then
    some (wphpVar U.length n ⟨U.idxOf (decodeWphpPigeon hn v), List.idxOf_lt_length_iff.mpr h⟩
      (decodeWphpHole hn v))
  else none

private theorem zeroOutOutside_none_implies_reindex_isSome {m n : Nat} (hn : 0 < n)
    (U : List (Fin m)) (v : Fin (m * n)) :
    zeroOutOutside hn U v = none → (reindexInU hn U v).isSome = true := by
  intro h
  dsimp only [zeroOutOutside, reindexInU] at h ⊢
  by_cases hv : decodeWphpPigeon hn v ∈ U
  · simp [hv]
  · simp [hv] at h

private theorem clauseSat_zeroOutOutside_of_false_outside {m n : Nat} (hn : 0 < n)
    (U : List (Fin m)) {c : Clause (m * n)} {i : Fin m} {j : Fin n}
    (hmem : ⟨wphpVar m n i j, false⟩ ∈ c) (hi : i ∉ U) :
    clauseSat (zeroOutOutside hn U) c = true := by
  simp only [clauseSat, List.any_eq_true, beq_iff_eq]
  refine ⟨⟨wphpVar m n i j, false⟩, hmem, ?_⟩
  dsimp only [zeroOutOutside]
  rw [decodeWphpPigeon_wphpVar hn i j]
  simp [hi]

private theorem restrictLit_wphpVar_inU {m n : Nat} (hn : 0 < n) (U : List (Fin m))
    {i : Fin m} (hi : i ∈ U) (j : Fin n) (b : Bool) :
    restrictLit (zeroOutOutside hn U) (reindexInU hn U) ⟨wphpVar m n i j, b⟩ =
      some ⟨wphpVar U.length n ⟨U.idxOf i, List.idxOf_lt_length_iff.mpr hi⟩ j, b⟩ := by
  simp only [restrictLit, zeroOutOutside, reindexInU, decodeWphpPigeon_wphpVar,
    decodeWphpHole_wphpVar, hi, ↓reduceDIte, ↓reduceIte]

private theorem restrictClause_totality {m n : Nat} (hn : 0 < n) (U : List (Fin m))
    {i : Fin m} (hi : i ∈ U) :
    restrictClause (zeroOutOutside hn U) (reindexInU hn U) (wphpTotalityClause m n i) =
      wphpTotalityClause U.length n ⟨U.idxOf i, List.idxOf_lt_length_iff.mpr hi⟩ := by
  dsimp only [restrictClause, wphpTotalityClause, weakPhpTotalityClause, wphpVar]
  induction (List.finRange n) with
  | nil => rfl
  | cons j js ih =>
      simp only [List.map_cons, List.filterMap_cons]
      have hlit := restrictLit_wphpVar_inU hn U hi j true
      dsimp only [wphpVar] at hlit
      rw [hlit]
      exact congrArg (List.cons _) ih

private theorem idxOf_ne_of_ne {α : Type} [DecidableEq α] {xs : List α} {a b : α}
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) : xs.idxOf a ≠ xs.idxOf b := by
  intro heq
  apply hne
  have ha_get : xs[xs.idxOf a]'(List.idxOf_lt_length_iff.mpr ha) = a :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
  have hb_get : xs[xs.idxOf b]'(List.idxOf_lt_length_iff.mpr hb) = b :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
  calc a = xs[xs.idxOf a]'(List.idxOf_lt_length_iff.mpr ha) := ha_get.symm
    _ = xs[xs.idxOf b]'(List.idxOf_lt_length_iff.mpr hb) := by simp [heq]
    _ = b := hb_get

private theorem fwphpOn_restrict_axioms {m n : Nat} (hn : 0 < n) (U : List (Fin m)) :
    ∀ c ∈ fwphpOn U n,
      clauseSat (zeroOutOutside hn U) c = true ∨
        restrictClause (zeroOutOutside hn U) (reindexInU hn U) c ∈ fwphpSwappedCNF U.length n := by
  intro c hc
  simp only [fwphpOn, List.mem_append] at hc
  rcases hc with htot | hinj | hfun
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp htot
    right
    rw [restrictClause_totality hn U hi]
    exact List.mem_append_left _ (mem_fwphpCNF_of_mem_wphpCNF (wphpTotalityClause_mem _))
  · obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hinj
    obtain ⟨i₂, hi₂, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
    have hlt12 : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp hi₂).2
    have hne12 : i₁ ≠ i₂ := fun h => Nat.ne_of_lt hlt12 (congrArg Fin.val h)
    by_cases h1U : i₁ ∈ U
    · by_cases h2U : i₂ ∈ U
      · right
        have hrc :
            restrictClause (zeroOutOutside hn U) (reindexInU hn U)
              (wphpInjectivityClause m n i₁ i₂ j) =
            wphpInjectivityClause U.length n
              ⟨U.idxOf i₁, List.idxOf_lt_length_iff.mpr h1U⟩
              ⟨U.idxOf i₂, List.idxOf_lt_length_iff.mpr h2U⟩ j := by
          dsimp only [restrictClause, wphpInjectivityClause, weakPhpInjectivityClause, wphpVar]
          simp only [List.filterMap_cons, List.filterMap_nil]
          have hl1 := restrictLit_wphpVar_inU hn U h1U j false
          have hl2 := restrictLit_wphpVar_inU hn U h2U j false
          dsimp only [wphpVar] at hl1 hl2
          rw [hl1, hl2]
        rw [hrc]
        let i₁' : Fin U.length := ⟨U.idxOf i₁, List.idxOf_lt_length_iff.mpr h1U⟩
        let i₂' : Fin U.length := ⟨U.idxOf i₂, List.idxOf_lt_length_iff.mpr h2U⟩
        have hidx_ne : i₁'.val ≠ i₂'.val := idxOf_ne_of_ne h1U h2U hne12
        rcases Nat.lt_or_gt_of_ne hidx_ne with hlt' | hgt'
        · refine List.mem_append_left _ (mem_fwphpCNF_of_mem_wphpCNF (List.mem_append_right _ ?_))
          refine List.mem_flatMap.mpr ⟨i₁', List.mem_finRange i₁', ?_⟩
          refine List.mem_flatMap.mpr ⟨i₂', List.mem_filter.mpr ⟨List.mem_finRange i₂',
            decide_eq_true hlt'⟩, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
        · refine List.mem_append_right _ ?_
          refine List.mem_flatMap.mpr ⟨i₂', List.mem_finRange i₂', ?_⟩
          refine List.mem_flatMap.mpr ⟨i₁', List.mem_filter.mpr ⟨List.mem_finRange i₁',
            decide_eq_true hgt'⟩, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
      · left
        exact clauseSat_zeroOutOutside_of_false_outside hn U (List.mem_cons_of_mem _ List.mem_cons_self) h2U
    · left
      exact clauseSat_zeroOutOutside_of_false_outside hn U List.mem_cons_self h1U
  · obtain ⟨i, _, h1⟩ := List.mem_flatMap.mp hfun
    obtain ⟨j₁, _, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨j₂, hj₂, rfl⟩ := List.mem_map.mp h2
    have hltj : j₁.val < j₂.val := of_decide_eq_true (List.mem_filter.mp hj₂).2
    by_cases hiU : i ∈ U
    · right
      have hrc :
          restrictClause (zeroOutOutside hn U) (reindexInU hn U)
            (fwphpFunctionalityClause m n i j₁ j₂) =
          fwphpFunctionalityClause U.length n
            ⟨U.idxOf i, List.idxOf_lt_length_iff.mpr hiU⟩ j₁ j₂ := by
        dsimp only [restrictClause, fwphpFunctionalityClause]
        simp only [List.filterMap_cons, List.filterMap_nil]
        rw [restrictLit_wphpVar_inU hn U hiU j₁ false, restrictLit_wphpVar_inU hn U hiU j₂ false]
      rw [hrc]
      exact List.mem_append_left _ (fwphpFunctionalityClause_mem _ hltj)
    · left
      exact clauseSat_zeroOutOutside_of_false_outside hn U List.mem_cons_self hiU

/-- **Zero-restriction and reindexing (`fwphpOn_zero_restrict_to_fwphpCNF`):**
Given `0 < n` and any `DAGResProof (fwphpOn U n)`, setting `x_{i, j} := false` for `i ∉ U` and
reindexing `U` onto `Fin U.length` produces a `DAGResProof (fwphpCNF U.length n)` of size at most
`2 * π.size`. -/
def fwphpOn_zero_restrict_to_fwphpCNF {m n : Nat} (hn : 0 < n) (U : List (Fin m))
    (π : DAGResProof (fwphpOn U n)) :
    { π' : DAGResProof (fwphpCNF U.length n) // π'.size ≤ 2 * π.size } := by
  let π0 := restrictRenameProof (zeroOutOutside hn U) (reindexInU hn U)
    (zeroOutOutside_none_implies_reindex_isSome hn U) (fwphpOn_restrict_axioms hn U) π
  let π1 := dagResSubsume (fwphpSwappedCNF_subsumed U.length n) π0.1
  exact ⟨π1, by
    have hs1 : π1.size = 2 * π0.1.size := dagResSubsume_size _ π0.1
    have hs0 : π0.1.size ≤ π.size := π0.2.1
    omega⟩

/-! ## Section 2: Positive Calculus Representation and Proposition 5 Translation `θ` -/

/-- A positive-calculus clause over `m` pigeons and `n` holes: for each pigeon `i : Fin m`, the
finset `C i : Finset (Fin n)` of positive hole literals `x_{i, j}` present in `C`. -/
abbrev PClause (m n : Nat) := Fin m → Finset (Fin n)

/-- The empty positive-calculus clause `⊥`. -/
def pClauseNil (m n : Nat) : PClause m n := fun _ => ∅

/-- Inclusion of positive-calculus clauses (`C₀ ⊆ C` componentwise). -/
def pClauseSubset {m n : Nat} (C₀ C : PClause m n) : Prop :=
  ∀ i : Fin m, C₀ i ⊆ C i

instance {m n : Nat} (C₀ C : PClause m n) : Decidable (pClauseSubset C₀ C) :=
  inferInstanceAs (Decidable (∀ i : Fin m, C₀ i ⊆ C i))

/-- Totality positive-calculus axiom `T_i` asserting `⋁_{j < n} x_{i, j}`. -/
def pcTotalityAxiom (m n : Nat) (i : Fin m) : PClause m n :=
  fun i' => if i' = i then Finset.univ else ∅

/-- Injectivity positive-calculus axiom `Q_{i₁, i₂; j}` (`⋁_{j' ≠ j} (x_{i₁, j'} ∨ x_{i₂, j'})`)
expressing `¬(x_{i₁, j} ∧ x_{i₂, j})`. -/
def pcInjAxiom (m n : Nat) (i₁ i₂ : Fin m) (j : Fin n) : PClause m n :=
  fun i' => if i' = i₁ ∨ i' = i₂ then Finset.univ.erase j else ∅

/-- Decidable predicate recognizing a valid positive-calculus axiom of `FPHP^m_n` (`T_i` or
`Q_{i₁, i₂; j}` with `i₁ ≠ i₂`). -/
def isFPHPPCAxiom (m n : Nat) (C : PClause m n) : Bool :=
  (List.finRange m).any (fun i => decide (C = pcTotalityAxiom m n i)) ||
  (List.finRange m).any (fun i₁ =>
    (List.finRange m).any (fun i₂ =>
      decide (i₁ ≠ i₂) &&
        (List.finRange n).any (fun j => decide (C = pcInjAxiom m n i₁ i₂ j))))

/-- Specification of `isFPHPPCAxiom m n C = true`. -/
theorem isFPHPPCAxiom_iff {m n : Nat} (C : PClause m n) :
    isFPHPPCAxiom m n C = true ↔
      (∃ i : Fin m, C = pcTotalityAxiom m n i) ∨
      (∃ (i₁ i₂ : Fin m) (j : Fin n), i₁ ≠ i₂ ∧ C = pcInjAxiom m n i₁ i₂ j) := by
  simp only [isFPHPPCAxiom, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i₁, i₂, hne, j, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i₁, i₂, j, hne, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i₁, i₂, j, hne, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i₁, i₂, hne, j, rfl⟩

/-- A single step in a positive-calculus derivation over `m` pigeons and `n` holes. -/
inductive PCStep (m n : Nat) where
  | axiomClause (c : PClause m n)
  | weaken (idx : Nat) (c : PClause m n)
  | resolve (i₀ : Fin m) (iL iR : Nat) (c : PClause m n)

/-- Extract the clause produced by a `PCStep`. -/
def PCStep.clause {m n : Nat} : PCStep m n → PClause m n
  | .axiomClause c => c
  | .weaken _ c => c
  | .resolve _ _ _ c => c

/-- Check validity of a positive-calculus step against base axioms `axioms` (with `FPHP` axioms) and
previously derived clauses `prev`. -/
def PCStep.isValid {m n : Nat} (axioms : PClause m n → Bool) (prev : List (PClause m n)) :
    PCStep m n → Bool
  | .axiomClause c => axioms c
  | .weaken idx c =>
      match prev[idx]? with
      | none => false
      | some c₀ => decide (pClauseSubset c₀ c)
  | .resolve i₀ iL iR c =>
      match prev[iL]?, prev[iR]? with
      | some cL, some cR =>
          decide (∀ i : Fin m, i ≠ i₀ → cL i ⊆ c i ∧ cR i ⊆ c i) &&
          decide (cL i₀ ∩ cR i₀ ⊆ c i₀)
      | _, _ => false

/-- Check validity of a sequence of positive-calculus steps. -/
def pcStepsValid {m n : Nat} (axioms : PClause m n → Bool) :
    List (PClause m n) → List (PCStep m n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid axioms prev && pcStepsValid axioms (prev ++ [s.clause]) ss

/-- Positive-calculus refutation deriving the empty clause `pClauseNil m n` from `axioms`. -/
structure PCProof (m n : Nat) (axioms : PClause m n → Bool) where
  -- Sequence of positive-calculus inference steps.
  steps : List (PCStep m n)
  -- Stepwise validity check against `axioms`.
  valid : pcStepsValid axioms [] steps = true
  -- Non-emptiness so `getLast` is well-defined.
  nonempty : steps ≠ []
  -- The final derived clause is empty (`pClauseNil m n`).
  last_nil : (steps.getLast nonempty).clause = pClauseNil m n

/-- Size (`steps.length`) of a positive-calculus refutation. -/
def PCProof.size {m n : Nat} {axioms : PClause m n → Bool} (P : PCProof m n axioms) : Nat :=
  P.steps.length

/-- Every `PCProof` has size at least `1`. -/
theorem PCProof.one_le_size {m n : Nat} {axioms : PClause m n → Bool} (P : PCProof m n axioms) :
    1 ≤ P.size :=
  List.length_pos_of_ne_nil P.nonempty

/-- Total-assignment satisfaction of a positive-calculus clause `C`: `∃ i, f i ∈ C i`. -/
def pClauseEval {m n : Nat} (C : PClause m n) (f : Fin m → Fin n) : Prop :=
  ∃ i : Fin m, f i ∈ C i

/-- Soundness of positive-calculus steps under a total function `f : Fin m → Fin n`. -/
theorem pcStepsValid_sound {m n : Nat} {axioms : PClause m n → Bool} {f : Fin m → Fin n}
    (hax : ∀ c, axioms c = true → pClauseEval c f) :
    ∀ (prev : List (PClause m n)) (steps : List (PCStep m n)),
      (∀ c ∈ prev, pClauseEval c f) →
      pcStepsValid axioms prev steps = true →
      ∀ s ∈ steps, pClauseEval s.clause f := by
  intro prev steps
  induction steps generalizing prev with
  | nil => intro _ _ _ h; cases h
  | cons s ss ih =>
      intro hprev hval x hx
      simp only [pcStepsValid, Bool.and_eq_true] at hval
      have hs_eval : pClauseEval s.clause f := by
        cases s with
        | axiomClause c => exact hax c hval.1
        | weaken idx c =>
            dsimp only [PCStep.isValid] at hval
            cases hget : prev[idx]? with
            | none => rw [hget] at hval; cases hval.1
            | some c₀ =>
                rw [hget] at hval
                have hsub : pClauseSubset c₀ c := of_decide_eq_true hval.1
                obtain ⟨i, hi⟩ := hprev c₀ (List.mem_of_getElem? hget)
                exact ⟨i, hsub i hi⟩
        | resolve i₀ iL iR c =>
            dsimp only [PCStep.isValid] at hval
            cases hL : prev[iL]? with
            | none => rw [hL] at hval; cases hval.1
            | some cL =>
                cases hR : prev[iR]? with
                | none => rw [hL, hR] at hval; cases hval.1
                | some cR =>
                    rw [hL, hR, Bool.and_eq_true] at hval
                    have hother : ∀ i : Fin m, i ≠ i₀ → cL i ⊆ c i ∧ cR i ⊆ c i :=
                      of_decide_eq_true hval.1.1
                    have hi0 : cL i₀ ∩ cR i₀ ⊆ c i₀ := of_decide_eq_true hval.1.2
                    obtain ⟨i₁, hi₁⟩ := hprev cL (List.mem_of_getElem? hL)
                    obtain ⟨i₂, hi₂⟩ := hprev cR (List.mem_of_getElem? hR)
                    by_cases h1 : i₁ = i₀
                    · by_cases h2 : i₂ = i₀
                      · rw [h1] at hi₁; rw [h2] at hi₂
                        exact ⟨i₀, hi0 (Finset.mem_inter.mpr ⟨hi₁, hi₂⟩)⟩
                      · exact ⟨i₂, (hother i₂ h2).2 hi₂⟩
                    · exact ⟨i₁, (hother i₁ h1).1 hi₁⟩
      rcases List.mem_cons.mp hx with rfl | hx2
      · exact hs_eval
      · exact ih (prev ++ [s.clause]) (fun c hc => by
          rcases List.mem_append.mp hc with h1 | h2
          · exact hprev c h1
          · rw [List.mem_singleton.mp h2]; exact hs_eval) hval.2 x hx2

/-- Unsatisfiability of `isFPHPPCAxiom m n` whenever `n + 1 ≤ m`: no `PCProof m n (isFPHPPCAxiom m n)`
can admit a total injective map `f : Fin m → Fin n`, and every `PCProof` derives `False` from
`∃ f : Fin m → Fin n, Function.Injective f`. -/
theorem pcProof_sound {m n : Nat} (P : PCProof m n (isFPHPPCAxiom m n))
    (f : Fin m → Fin n) (hf : Function.Injective f) : False := by
  have hev : pClauseEval (pClauseNil m n) f := by
    rw [← P.last_nil]
    refine pcStepsValid_sound (fun c hc => ?_) [] P.steps (fun _ h => nomatch h) P.valid
      (P.steps.getLast P.nonempty) (List.getLast_mem P.nonempty)
    rcases (isFPHPPCAxiom_iff c).mp hc with ⟨i, rfl⟩ | ⟨i₁, i₂, j, hne, rfl⟩
    · exact ⟨i, by simp [pcTotalityAxiom]⟩
    · by_cases h1 : f i₁ = j
      · have h2 : f i₂ ≠ j := fun h => hne (hf (h1.trans h.symm))
        refine ⟨i₂, ?_⟩
        simp [pcInjAxiom, h2]
      · refine ⟨i₁, ?_⟩
        simp [pcInjAxiom, h1]
  obtain ⟨i, hi⟩ := hev
  exact Finset.notMem_empty _ hi

/-- **Razborov (2003) Proposition 5 translation `θ`:** maps a Boolean clause `c : Clause (m * n)`
to the positive-calculus clause keeping every positive literal `⟨x_{i, j}, true⟩ ∈ c` and
expanding every negative literal `⟨x_{i, j'}, false⟩ ∈ c` into `{j | j ≠ j'}`. -/
def thetaClause {m n : Nat} (c : Clause (m * n)) : PClause m n :=
  fun i => Finset.univ.filter fun j : Fin n =>
    ⟨wphpVar m n i j, true⟩ ∈ c ∨ ∃ j' : Fin n, j' ≠ j ∧ ⟨wphpVar m n i j', false⟩ ∈ c

/-- Membership characterization for `thetaClause`. -/
theorem mem_thetaClause_iff {m n : Nat} (c : Clause (m * n)) (i : Fin m) (j : Fin n) :
    j ∈ thetaClause c i ↔
      ⟨wphpVar m n i j, true⟩ ∈ c ∨ ∃ j' : Fin n, j' ≠ j ∧ ⟨wphpVar m n i j', false⟩ ∈ c := by
  simp [thetaClause]

/-- `thetaClause []` is the empty positive-calculus clause `pClauseNil m n`. -/
theorem thetaClause_nil (m n : Nat) : thetaClause ([] : Clause (m * n)) = pClauseNil m n := by
  ext i j
  simp [thetaClause, pClauseNil]

/-- Subclause monotonicity of `thetaClause`. -/
theorem thetaClause_mono {m n : Nat} {c₁ c₂ : Clause (m * n)} (hsub : ∀ l ∈ c₁, l ∈ c₂) :
    pClauseSubset (thetaClause c₁) (thetaClause c₂) := by
  intro i j hj
  rw [mem_thetaClause_iff] at hj ⊢
  rcases hj with hp | ⟨j', hne, hn⟩
  · exact Or.inl (hsub _ hp)
  · exact Or.inr ⟨j', hne, hsub _ hn⟩

/-- `thetaClause` maps `wphpTotalityClause m n i` to `pcTotalityAxiom m n i`. -/
theorem thetaClause_totality (m n : Nat) (i : Fin m) :
    thetaClause (wphpTotalityClause m n i) = pcTotalityAxiom m n i := by
  ext i' j
  rw [mem_thetaClause_iff]
  dsimp only [pcTotalityAxiom]
  by_cases hi : i' = i
  · subst hi
    simp only [↓reduceIte, Finset.mem_univ, iff_true]
    left
    dsimp only [wphpTotalityClause, weakPhpTotalityClause, wphpVar]
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  · simp only [hi, ↓reduceIte, Finset.notMem_empty, iff_false]
    rintro (hp | ⟨j', _, hn⟩)
    · dsimp only [wphpTotalityClause, weakPhpTotalityClause] at hp
      obtain ⟨j₀, _, heq⟩ := List.mem_map.mp hp
      have hinj := wphpVar_inj (Lit.mk.inj heq).1
      exact hi hinj.1.symm
    · dsimp only [wphpTotalityClause, weakPhpTotalityClause] at hn
      obtain ⟨j₀, _, heq⟩ := List.mem_map.mp hn
      cases (Lit.mk.inj heq).2

/-- `thetaClause` maps `fwphpFunctionalityClause m n i j₁ j₂` (`j₁ ≠ j₂`) to `pcTotalityAxiom m n
i`. -/
theorem thetaClause_functionality (m n : Nat) (i : Fin m) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    thetaClause (fwphpFunctionalityClause m n i j₁ j₂) = pcTotalityAxiom m n i := by
  ext i' j
  rw [mem_thetaClause_iff]
  dsimp only [pcTotalityAxiom]
  by_cases hi : i' = i
  · subst hi
    simp only [↓reduceIte, Finset.mem_univ, iff_true]
    right
    by_cases hj : j₁ = j
    · refine ⟨j₂, fun h => hne (hj.trans h.symm), ?_⟩
      simp [fwphpFunctionalityClause]
    · exact ⟨j₁, hj, by simp [fwphpFunctionalityClause]⟩
  · simp only [hi, ↓reduceIte, Finset.notMem_empty, iff_false]
    rintro (hp | ⟨j', _, hn⟩)
    · simp only [fwphpFunctionalityClause, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h <;> cases (Lit.mk.inj h).2
    · simp only [fwphpFunctionalityClause, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with h | h
      · exact hi (wphpVar_inj (Lit.mk.inj h).1).1
      · exact hi (wphpVar_inj (Lit.mk.inj h).1).1

/-- `thetaClause` maps `wphpInjectivityClause m n i₁ i₂ j` to `pcInjAxiom m n i₁ i₂ j`. -/
theorem thetaClause_injectivity (m n : Nat) (i₁ i₂ : Fin m) (j : Fin n) :
    thetaClause (wphpInjectivityClause m n i₁ i₂ j) = pcInjAxiom m n i₁ i₂ j := by
  ext i' k
  rw [mem_thetaClause_iff]
  dsimp only [pcInjAxiom]
  by_cases hi : i' = i₁ ∨ i' = i₂
  · simp only [hi, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    constructor
    · rintro (hp | ⟨j', hne, hn⟩)
      · simp only [wphpInjectivityClause, weakPhpInjectivityClause, List.mem_cons,
          List.not_mem_nil, or_false] at hp
        rcases hp with h | h <;> cases (Lit.mk.inj h).2
      · simp only [wphpInjectivityClause, weakPhpInjectivityClause, List.mem_cons,
          List.not_mem_nil, or_false] at hn
        rcases hn with h | h
        · have hj' := (wphpVar_inj (Lit.mk.inj h).1).2
          exact fun hk => hne (hj'.trans hk.symm)
        · have hj' := (wphpVar_inj (Lit.mk.inj h).1).2
          exact fun hk => hne (hj'.trans hk.symm)
    · intro hkj
      right
      refine ⟨j, fun heq => hkj heq.symm, ?_⟩
      simp only [wphpInjectivityClause, weakPhpInjectivityClause, weakPhpVar, List.mem_cons,
        List.not_mem_nil, or_false]
      rcases hi with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · simp only [hi, ↓reduceIte, Finset.notMem_empty, iff_false]
    rintro (hp | ⟨j', _, hn⟩)
    · simp only [wphpInjectivityClause, weakPhpInjectivityClause, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with h | h <;> cases (Lit.mk.inj h).2
    · simp only [wphpInjectivityClause, weakPhpInjectivityClause, List.mem_cons,
        List.not_mem_nil, or_false] at hn
      rcases hn with h | h
      · exact hi (Or.inl (wphpVar_inj (Lit.mk.inj h).1).1)
      · exact hi (Or.inr (wphpVar_inj (Lit.mk.inj h).1).1)

/-- Every clause of `fwphpCNF m n` translates under `thetaClause` into an `isFPHPPCAxiom`. -/
theorem thetaClause_fwphpCNF_axiom {m n : Nat} {c : Clause (m * n)} (hc : c ∈ fwphpCNF m n) :
    isFPHPPCAxiom m n (thetaClause c) = true := by
  rw [isFPHPPCAxiom_iff]
  rcases mem_fwphpCNF_cases hc with ⟨i, rfl⟩ | ⟨i₁, i₂, j, hlt, rfl⟩ | ⟨i, j₁, j₂, hlt, rfl⟩
  · exact Or.inl ⟨i, thetaClause_totality m n i⟩
  · exact Or.inr ⟨i₁, i₂, j, fun h => Nat.ne_of_lt hlt (congrArg Fin.val h),
      thetaClause_injectivity m n i₁ i₂ j⟩
  · exact Or.inl ⟨i, thetaClause_functionality m n i (fun h =>
      Nat.ne_of_lt hlt (congrArg Fin.val h))⟩

/-- Resolution on `wphpVar m n i₀ j₀` preserves `thetaClause` under pigeon-wise intersection at
`i₀` and union outside `i₀`. -/
theorem thetaClause_resolve {m n : Nat} (hn : 0 < n) {v : Fin (m * n)}
    {cL cR c : Clause (m * n)}
    (hLall : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c)
    (hRall : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c) :
    let i₀ := decodeWphpPigeon hn v
    (∀ i : Fin m, i ≠ i₀ → thetaClause cL i ⊆ thetaClause c i ∧ thetaClause cR i ⊆ thetaClause c i) ∧
    (thetaClause cL i₀ ∩ thetaClause cR i₀ ⊆ thetaClause c i₀) := by
  intro i₀
  let j₀ := decodeWphpHole hn v
  have hv_eq : wphpVar m n i₀ j₀ = v := wphpVar_decode hn v
  refine ⟨fun i hi => ⟨fun j hj => ?_, fun j hj => ?_⟩, fun j hj => ?_⟩
  · rw [mem_thetaClause_iff] at hj ⊢
    rcases hj with hp | ⟨j', hne, hn'⟩
    · refine Or.inl ((hLall _ hp).resolve_left fun h => hi ?_)
      have hv1 : wphpVar m n i j = v := (Lit.mk.inj h).1
      rw [← hv_eq] at hv1
      exact (wphpVar_inj hv1).1
    · refine Or.inr ⟨j', hne, (hLall _ hn').resolve_left fun h => ?_⟩
      cases (Lit.mk.inj h).2
  · rw [mem_thetaClause_iff] at hj ⊢
    rcases hj with hp | ⟨j', hne, hn'⟩
    · refine Or.inl ((hRall _ hp).resolve_left fun h => ?_)
      cases (Lit.mk.inj h).2
    · refine Or.inr ⟨j', hne, (hRall _ hn').resolve_left fun h => hi ?_⟩
      have hv1 : wphpVar m n i j' = v := (Lit.mk.inj h).1
      rw [← hv_eq] at hv1
      exact (wphpVar_inj hv1).1
  · obtain ⟨hjL, hjR⟩ := Finset.mem_inter.mp hj
    rw [mem_thetaClause_iff] at hjL hjR ⊢
    by_cases hjj0 : j = j₀
    · subst hjj0
      rcases hjR with hpR | ⟨j', hne', hnR⟩
      · exact Or.inl ((hRall _ hpR).resolve_left fun h => by cases (Lit.mk.inj h).2)
      · refine Or.inr ⟨j', hne', (hRall _ hnR).resolve_left fun h => hne' ?_⟩
        have hv1 : wphpVar m n i₀ j' = v := (Lit.mk.inj h).1
        rw [← hv_eq] at hv1
        exact (wphpVar_inj hv1).2
    · rcases hjL with hpL | ⟨j', hne', hnL⟩
      · refine Or.inl ((hLall _ hpL).resolve_left fun h => hjj0 ?_)
        have hv1 : wphpVar m n i₀ j = v := (Lit.mk.inj h).1
        rw [← hv_eq] at hv1
        exact (wphpVar_inj hv1).2
      · exact Or.inr ⟨j', hne', (hLall _ hnL).resolve_left fun h => by cases (Lit.mk.inj h).2⟩

/-- Translate one `DAGResStep` into a `PCStep` via `thetaClause`. -/
def thetaStep {m n : Nat} (hn : 0 < n) : DAGResStep (m * n) → PCStep m n
  | .axiomClause c => .axiomClause (thetaClause c)
  | .weaken idx c => .weaken idx (thetaClause c)
  | .resolve v iL iR c => .resolve (decodeWphpPigeon hn v) iL iR (thetaClause c)

@[simp] private theorem thetaStep_clause {m n : Nat} (hn : 0 < n) (s : DAGResStep (m * n)) :
    (thetaStep hn s).clause = thetaClause s.clause := by
  cases s <;> rfl

private theorem dagStepsValid_to_pc {m n : Nat} (hn : 0 < n) :
    ∀ (steps : List (DAGResStep (m * n))) (prev : List (Clause (m * n))),
      dagStepsValid (fwphpCNF m n) prev steps = true →
      pcStepsValid (isFPHPPCAxiom m n) (prev.map thetaClause) (steps.map (thetaStep hn)) = true := by
  intro steps
  induction steps with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro prev hval
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      simp only [List.map_cons, pcStepsValid, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · cases s with
        | axiomClause c =>
            simp only [DAGResStep.isValid, decide_eq_true_eq] at hval
            exact thetaClause_fwphpCNF_axiom hval.1
        | weaken idx c =>
            simp only [DAGResStep.isValid] at hval
            cases hget : prev[idx]? with
            | none => rw [hget] at hval; cases hval.1
            | some c₀ =>
                rw [hget] at hval
                have hsub : ∀ l ∈ c₀, l ∈ c := fun l hl =>
                  of_decide_eq_true (List.all_eq_true.mp hval.1 l hl)
                dsimp only [thetaStep, PCStep.isValid]
                rw [List.getElem?_map, hget]
                exact decide_eq_true (thetaClause_mono hsub)
        | resolve v iL iR c =>
            simp only [DAGResStep.isValid] at hval
            cases hL : prev[iL]? with
            | none => rw [hL] at hval; cases hval.1
            | some cL =>
                cases hR : prev[iR]? with
                | none => rw [hL, hR] at hval; cases hval.1
                | some cR =>
                    rw [hL, hR] at hval
                    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                      decide_eq_true_eq] at hval
                    have hLall : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c := hval.1.1.2
                    have hRall : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c := hval.1.2
                    dsimp only [thetaStep, PCStep.isValid]
                    rw [List.getElem?_map, List.getElem?_map, hL, hR]
                    simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq]
                    exact thetaClause_resolve hn hLall hRall
      · have heq : (prev.map thetaClause) ++ [(thetaStep hn s).clause] =
            (prev ++ [s.clause]).map thetaClause := by
          rw [List.map_append, List.map_singleton, thetaStep_clause]
        rw [heq]
        exact ih (prev ++ [s.clause]) hval.2

/-- **Proposition 5 translation (`dagResToPC`):** translates any `DAGResProof (fwphpCNF m n)` (`0 < n`)
1-to-1 into a positive-calculus refutation `PCProof m n (isFPHPPCAxiom m n)` of the exact same
size. -/
def dagResToPC {m n : Nat} (hn : 0 < n) (π : DAGResProof (fwphpCNF m n)) :
    { P : PCProof m n (isFPHPPCAxiom m n) // P.size = π.size } :=
  let steps' := π.steps.map (thetaStep hn)
  have hne' : steps' ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [steps', List.length_map, List.length_nil] at this
    exact π.nonempty (List.eq_nil_of_length_eq_zero this)
  have hlast' : (steps'.getLast hne').clause = pClauseNil m n := by
    rw [List.getLast_map (f := thetaStep hn) hne', thetaStep_clause, π.last_nil, thetaClause_nil]
  ⟨{ steps := steps'
     valid := by simpa using dagStepsValid_to_pc hn π.steps [] π.valid
     nonempty := hne'
     last_nil := hlast' }, List.length_map _⟩

/-- Combined normal-form compiler (`fwphpOnToPC`): translates any `DAGResProof (fwphpOn U n)`
(`0 < n`) via zero-restriction outside `U`, reindexing onto `Fin U.length`, and Proposition 5 `θ`
into a `PCProof U.length n (isFPHPPCAxiom U.length n)` of size `≤ 2 * π.size`. -/
def fwphpOnToPC {m n : Nat} (hn : 0 < n) (U : List (Fin m)) (π : DAGResProof (fwphpOn U n)) :
    { P : PCProof U.length n (isFPHPPCAxiom U.length n) // P.size ≤ 2 * π.size } := by
  let π1 := fwphpOn_zero_restrict_to_fwphpCNF hn U π
  let pc := dagResToPC hn π1.1
  exact ⟨pc.1, by simpa [pc.2] using π1.2⟩

end PNP.PositiveCalculusFPHPNormalFormCore
