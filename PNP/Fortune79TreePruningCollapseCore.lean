/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Fortune79SparseCoNPGraphCore

/-!
# Fortune (1979) Polynomial Frontier-Width Bound and Breadth-First Tree-Pruning `SAT` Decider

Building on `PNP.Fortune79SparseCoNPGraphCore`, this module formalizes the algorithmic
engine of Steven Fortune's theorem (*SIAM J. Comput.* **8**(3):431–433, 1979,
`doi:10.1137/0208034`):

1. **Frontier Expansion (`expandFrontier`):**
   Expands an active frontier `F` of CNF subformulas into the `2 * F.length` children
   obtained by restricting variable `0` to `false` and `true`, preserving satisfiability,
   well-formedness, uniform depth, and encoding-length upper bounds.
2. **Polynomial Frontier-Width Bound & Overflow Certification:**
   Proves `fortune79_unsat_frontier_le_sparse` (every deduplicated frontier of `UNSAT`
   subformulas has size at most `p m`), `fortune79_overflow_implies_sat` (any frontier
   whose deduplicated image size exceeds `p m` certifies satisfiability unconditionally),
   and `fortune79_frontier_card_le_sparse_plus_one` (under capped deduplication
   `dedupByLabelCapped`, every tracked frontier has size at most `bound + 1`).
3. **Explicit Computable `SAT` Decider (`fortuneDecideSAT`) & Exact Step Bounds:**
   Constructs the computable breadth-first tree-pruning algorithm `fortuneDecideSAT`
   together with exact call-count instrumentation `fortuneDecideSATSteps` and full
   comparison-work accounting `fortuneDecideSATTotalWork`, proving:
   - `fortune79_sat_decider_correct`: `fortuneDecideSAT f bound φ = true ↔ IsSat φ`,
   - `fortune79_sat_decider_steps_tight`: `fortuneDecideSATSteps f bound φ ≤ 2 * φ.numVars * bound + 1`,
   - `fortune79_sat_decider_poly_steps`: `fortuneDecideSATSteps f bound φ ≤ 2 * φ.numVars * (bound + 1) + 1`,
   - `fortune79_sat_decider_total_work_le`: explicit polynomial bound on combined reduction
     evaluations, leaf evaluations, and pairwise label comparisons.
4. **Level-by-Level Frontier Trace (`fortuneTraceLevel`):**
   Exposes the surviving frontier (or overflow short-circuit) at every level `ℓ` of the
   breadth-first pruning pass for concrete execution traces.
-/

set_option autoImplicit false

namespace PNP.Fortune79

/-! ## Section 1: Breadth-First Frontier Expansion -/

/-- Expands every formula `ψ` on a frontier `F` into its two variable-`0` restrictions
`restrictVar0 ψ false` and `restrictVar0 ψ true`. -/
def expandFrontier (F : List CNFFormula) : List CNFFormula :=
  F.flatMap fun ψ => [restrictVar0 ψ false, restrictVar0 ψ true]

/-- `expandFrontier` doubles the number of formulas on the frontier. -/
theorem expandFrontier_length : ∀ F : List CNFFormula, (expandFrontier F).length = 2 * F.length
  | [] => rfl
  | ψ :: Fs => by
      have ih := expandFrontier_length Fs
      simp only [expandFrontier, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil]
      change 2 + (expandFrontier Fs).length = 2 * (Fs.length + 1)
      omega

/-- Membership characterization for `expandFrontier F`. -/
theorem mem_expandFrontier_iff (F : List CNFFormula) (ψ' : CNFFormula) :
    ψ' ∈ expandFrontier F ↔
      ∃ ψ ∈ F, ψ' = restrictVar0 ψ false ∨ ψ' = restrictVar0 ψ true := by
  simp [expandFrontier]

/-- `expandFrontier` preserves frontier satisfiability exactly. -/
theorem expandFrontier_preserves_sat (F : List CNFFormula) :
    (∃ ψ' ∈ expandFrontier F, IsSat ψ') ↔ (∃ ψ ∈ F, IsSat ψ) := by
  constructor
  · rintro ⟨ψ', hmem', hsat'⟩
    rw [mem_expandFrontier_iff] at hmem'
    rcases hmem' with ⟨ψ, hmem, rfl | rfl⟩
    · exact ⟨ψ, hmem, (sat_or_split ψ).mpr (Or.inl hsat')⟩
    · exact ⟨ψ, hmem, (sat_or_split ψ).mpr (Or.inr hsat')⟩
  · rintro ⟨ψ, hmem, hsat⟩
    rcases (sat_or_split ψ).mp hsat with h0 | h1
    · exact ⟨restrictVar0 ψ false,
        (mem_expandFrontier_iff F _).mpr ⟨ψ, hmem, Or.inl rfl⟩, h0⟩
    · exact ⟨restrictVar0 ψ true,
        (mem_expandFrontier_iff F _).mpr ⟨ψ, hmem, Or.inr rfl⟩, h1⟩

/-- `expandFrontier` preserves `WellFormedCNF` across all frontier formulas. -/
theorem expandFrontier_preserves_wellFormed {F : List CNFFormula}
    (hWF : ∀ ψ ∈ F, WellFormedCNF ψ) :
    ∀ ψ' ∈ expandFrontier F, WellFormedCNF ψ' := by
  intro ψ' hmem'
  rw [mem_expandFrontier_iff] at hmem'
  rcases hmem' with ⟨ψ, hmem, rfl | rfl⟩
  · exact wellFormedCNF_restrictVar0 (hWF ψ hmem) false
  · exact wellFormedCNF_restrictVar0 (hWF ψ hmem) true

/-- `expandFrontier` decrements `numVars` by `1` across all frontier formulas. -/
theorem expandFrontier_preserves_numVars {F : List CNFFormula} {d : Nat}
    (hNV : ∀ ψ ∈ F, ψ.numVars = d + 1) :
    ∀ ψ' ∈ expandFrontier F, ψ'.numVars = d := by
  intro ψ' hmem'
  rw [mem_expandFrontier_iff] at hmem'
  rcases hmem' with ⟨ψ, hmem, rfl | rfl⟩
  · have h := hNV ψ hmem; simp [restrictVar0, h]
  · have h := hNV ψ hmem; simp [restrictVar0, h]

/-- `expandFrontier` never increases `cnfSize` beyond an upper bound `M`. -/
theorem expandFrontier_preserves_size_le {F : List CNFFormula} {M : Nat}
    (hSz : ∀ ψ ∈ F, cnfSize ψ ≤ M) :
    ∀ ψ' ∈ expandFrontier F, cnfSize ψ' ≤ M := by
  intro ψ' hmem'
  rw [mem_expandFrontier_iff] at hmem'
  rcases hmem' with ⟨ψ, hmem, rfl | rfl⟩
  · exact Nat.le_trans (cnfSize_restrictVar0_le ψ false) (hSz ψ hmem)
  · exact Nat.le_trans (cnfSize_restrictVar0_le ψ true) (hSz ψ hmem)

/-! ## Section 2: Polynomial Frontier-Width Bound & Overflow Certification -/

/-- **UNSAT Frontier Width Bound:** If `S` is `p`-sparse, `f` reduces `UNSAT` to `S`,
and every formula `ψ ∈ F` is well-formed, unsatisfiable, and maps to a string of length `≤ m`,
then the deduplicated frontier `dedupByLabel f F` has size at most `p m`. -/
theorem fortune79_unsat_frontier_le_sparse
    {S : Word → Bool} {p : Nat → Nat} {f : CNFFormula → Word} {m : Nat}
    (hS : IsSparse S p)
    (hred : ∀ ψ : CNFFormula, WellFormedCNF ψ → (IsUnsat ψ ↔ S (f ψ) = true))
    (F : List CNFFormula)
    (hWF : ∀ ψ ∈ F, WellFormedCNF ψ)
    (hlen : ∀ ψ ∈ F, (f ψ).length ≤ m)
    (hunsat : ∀ ψ ∈ F, IsUnsat ψ) :
    (dedupByLabel f F).length ≤ p m := by
  have hnodup : ((dedupByLabel f F).map f).Nodup := dedupByLabel_map_nodup f F
  have hmem : ∀ q ∈ (dedupByLabel f F).map f, q.length ≤ m ∧ S q = true := by
    intro q hq
    rw [List.mem_map] at hq
    rcases hq with ⟨ψ, hψ_dedup, rfl⟩
    have hψ_F : ψ ∈ F := mem_of_mem_dedupByLabel f hψ_dedup
    exact ⟨hlen ψ hψ_F, (hred ψ (hWF ψ hψ_F)).mp (hunsat ψ hψ_F)⟩
  have hle := census_nodup_le hS hnodup hmem
  rwa [List.length_map] at hle

/-- **Tree-Level UNSAT Frontier Bound:** For any unsatisfiable well-formed formula `φ`,
at every depth `ℓ ≤ φ.numVars` of `satTree φ`, the deduplicated level-`ℓ` frontier has
size at most `p m`. -/
theorem fortune79_tree_unsat_frontier_le_sparse
    {S : Word → Bool} {p : Nat → Nat} {f : CNFFormula → Word} {m : Nat}
    (hS : IsSparse S p)
    (hred : ∀ ψ : CNFFormula, WellFormedCNF ψ → (IsUnsat ψ ↔ S (f ψ) = true))
    {φ : CNFFormula} (hWF : WellFormedCNF φ) (hunsat : IsUnsat φ)
    (hlen : ∀ ψ : CNFFormula, cnfSize ψ ≤ cnfSize φ → (f ψ).length ≤ m)
    {ℓ : Nat} (hle : ℓ ≤ φ.numVars) :
    (dedupByLabel f ((satTree φ).frontierAt ℓ)).length ≤ p m := by
  refine fortune79_unsat_frontier_le_sparse hS hred ((satTree φ).frontierAt ℓ) ?_ ?_ ?_
  · intro ψ hψ
    rw [satTree_frontierAt_eq hle, List.mem_map] at hψ
    rcases hψ with ⟨bs, _, rfl⟩
    exact wellFormedCNF_restrictPath hWF bs
  · intro ψ hψ
    exact hlen ψ (satTree_frontierAt_size_le hle hψ)
  · exact (satTree_unsat_iff_all_frontier_unsat hle).mp hunsat

/-- **Overflow Short-Circuit Certificate:** Whenever a deduplicated frontier `dedupByLabel f F`
has size strictly exceeding `p m`, pigeonhole against `IsSparse S p` guarantees that at least
one formula on `dedupByLabel f F` (and hence on `F`) is satisfiable — justifying immediate
termination with verdict `"SAT"`. -/
theorem fortune79_overflow_implies_sat
    {S : Word → Bool} {p : Nat → Nat} {f : CNFFormula → Word} {m : Nat}
    (hS : IsSparse S p)
    (hred : ∀ ψ : CNFFormula, WellFormedCNF ψ → (IsUnsat ψ ↔ S (f ψ) = true))
    {F : List CNFFormula}
    (hWF : ∀ ψ ∈ F, WellFormedCNF ψ)
    (hlen : ∀ ψ ∈ F, (f ψ).length ≤ m)
    (hoverflow : p m < (dedupByLabel f F).length) :
    ∃ ψ ∈ dedupByLabel f F, IsSat ψ := by
  have hnodup : ((dedupByLabel f F).map f).Nodup := dedupByLabel_map_nodup f F
  have hlen' : ∀ q ∈ (dedupByLabel f F).map f, q.length ≤ m := by
    intro q hq
    rw [List.mem_map] at hq
    rcases hq with ⟨ψ, hψ_dedup, rfl⟩
    exact hlen ψ (mem_of_mem_dedupByLabel f hψ_dedup)
  have hcard : p m < ((dedupByLabel f F).map f).length := by
    rw [List.length_map]
    exact hoverflow
  obtain ⟨q, hq_mem, hq_false⟩ := sparse_pigeonhole_exists_false hS hnodup hlen' hcard
  rw [List.mem_map] at hq_mem
  rcases hq_mem with ⟨ψ, hψ_dedup, rfl⟩
  have hWFψ : WellFormedCNF ψ := hWF ψ (mem_of_mem_dedupByLabel f hψ_dedup)
  refine ⟨ψ, hψ_dedup, ?_⟩
  rw [← isSatDec_iff hWFψ]
  cases hdec : isSatDec ψ with
  | true => rfl
  | false =>
      have hunsat : IsUnsat ψ := (isUnsat_iff_not_isSat ψ).mpr fun hs => by
        have ht := (isSatDec_iff hWFψ).mpr hs
        rw [hdec] at ht
        cases ht
      have htrue := (hred ψ hWFψ).mp hunsat
      rw [hq_false] at htrue
      cases htrue

/-- Auxiliary loop for capped deduplication: collects distinct-label representatives until
either `xs` is exhausted or `cap + 1` distinct labels have been collected. -/
def dedupByLabelCappedAux {α β : Type} [DecidableEq β] (f : α → β) (cap : Nat) :
    List β → List α → List α
  | _, [] => []
  | seen, x :: xs =>
      if seen.length > cap then
        []
      else
        let lbl := f x
        if lbl ∈ seen then
          dedupByLabelCappedAux f cap seen xs
        else
          x :: dedupByLabelCappedAux f cap (lbl :: seen) xs

/-- Capped oracle-free label deduplication: retains at most `bound + 1` distinct-label
representatives from `xs`, stopping as soon as an overflow witness of size `bound + 1`
is observed. -/
def dedupByLabelCapped {α β : Type} [DecidableEq β] (f : α → β) (bound : Nat)
    (xs : List α) : List α :=
  dedupByLabelCappedAux f bound [] xs

/-- Length invariant for `dedupByLabelCappedAux`: `seen.length + output.length ≤ cap + 1`
whenever `seen.length ≤ cap + 1`. -/
private theorem dedupByLabelCappedAux_length_le {α β : Type} [DecidableEq β]
    (f : α → β) (cap : Nat) :
    ∀ (seen : List β) (xs : List α),
      seen.length ≤ cap + 1 →
      seen.length + (dedupByLabelCappedAux f cap seen xs).length ≤ cap + 1
  | seen, [], hseen => by simp [dedupByLabelCappedAux, hseen]
  | seen, x :: xs, hseen => by
      simp only [dedupByLabelCappedAux]
      split
      · simp [hseen]
      · rename_i hle
        split
        · exact dedupByLabelCappedAux_length_le f cap seen xs hseen
        · have hsucc : (f x :: seen).length ≤ cap + 1 := by
            simp only [List.length_cons]; omega
          have ih := dedupByLabelCappedAux_length_le f cap (f x :: seen) xs hsucc
          simp only [List.length_cons] at ih ⊢
          omega

/-- **Fortune (1979) Polynomial Frontier-Width Bound (`bound + 1`):**
Under capped label deduplication `dedupByLabelCapped f bound F`, the tracked frontier
unconditionally has cardinality at most `bound + 1` (and at most `p m + 1` when
`bound = p m`). -/
theorem fortune79_frontier_card_le_sparse_plus_one {α β : Type} [DecidableEq β]
    (f : α → β) (bound : Nat) (F : List α) :
    (dedupByLabelCapped f bound F).length ≤ bound + 1 := by
  have h := dedupByLabelCappedAux_length_le f bound [] F (Nat.zero_le _)
  simpa [dedupByLabelCapped] using h

/-- Every element of `dedupByLabelCappedAux f cap seen xs` belongs to `xs`. -/
private theorem mem_of_mem_dedupByLabelCappedAux {α β : Type} [DecidableEq β]
    (f : α → β) (cap : Nat) :
    ∀ (seen : List β) (xs : List α) {y : α},
      y ∈ dedupByLabelCappedAux f cap seen xs → y ∈ xs
  | _, [], _, hy => by cases hy
  | seen, x :: xs, y, hy => by
      simp only [dedupByLabelCappedAux] at hy
      split at hy
      · cases hy
      · split at hy
        · exact List.mem_cons_of_mem x (mem_of_mem_dedupByLabelCappedAux f cap seen xs hy)
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x
              (mem_of_mem_dedupByLabelCappedAux f cap (f x :: seen) xs hy')

/-- Every element of `dedupByLabelCapped f bound F` belongs to `F`. -/
theorem mem_of_mem_dedupByLabelCapped {α β : Type} [DecidableEq β]
    (f : α → β) (bound : Nat) {F : List α} {y : α}
    (hy : y ∈ dedupByLabelCapped f bound F) : y ∈ F :=
  mem_of_mem_dedupByLabelCappedAux f bound [] F hy

/-- Exact relationship between `dedupByLabelCappedAux` and `dedupByLabelAux`:
the capped output is always a prefix of the uncapped output, and its length equals
`min (cap + 1 - seen.length) (dedupByLabelAux f seen xs).length`. -/
private theorem dedupByLabelCappedAux_length_eq {α β : Type} [DecidableEq β]
    (f : α → β) (cap : Nat) :
    ∀ (seen : List β) (xs : List α),
      (dedupByLabelCappedAux f cap seen xs).length =
      min (cap + 1 - seen.length) (dedupByLabelAux f seen xs).length
  | seen, [] => by simp [dedupByLabelCappedAux, dedupByLabelAux]
  | seen, x :: xs => by
      simp only [dedupByLabelCappedAux, dedupByLabelAux]
      split
      · rename_i hgt
        have hzero : cap + 1 - seen.length = 0 := by omega
        simp [hzero]
      · rename_i hle
        split
        · exact dedupByLabelCappedAux_length_eq f cap seen xs
        · have ih := dedupByLabelCappedAux_length_eq f cap (f x :: seen) xs
          simp only [List.length_cons] at ih ⊢
          rw [ih]
          omega

/-- Exact length formula for `dedupByLabelCapped`: equals `min (bound + 1) (dedupByLabel f F).length`. -/
theorem dedupByLabelCapped_length_eq {α β : Type} [DecidableEq β]
    (f : α → β) (bound : Nat) (F : List α) :
    (dedupByLabelCapped f bound F).length = min (bound + 1) (dedupByLabel f F).length := by
  have h := dedupByLabelCappedAux_length_eq f bound [] F
  simpa [dedupByLabelCapped, dedupByLabel] using h

/-- Capped deduplication triggers overflow (`length = bound + 1`) iff the uncapped
deduplicated frontier strictly exceeds `bound`. -/
theorem dedupByLabelCapped_overflow_iff {α β : Type} [DecidableEq β]
    (f : α → β) (bound : Nat) (F : List α) :
    (dedupByLabelCapped f bound F).length = bound + 1 ↔ bound < (dedupByLabel f F).length := by
  rw [dedupByLabelCapped_length_eq]
  omega

/-- When `seen.length + (dedupByLabelAux f seen xs).length ≤ cap + 1`, capped and uncapped
deduplication return the exact same list. -/
private theorem dedupByLabelCappedAux_eq_uncapped {α β : Type} [DecidableEq β]
    (f : α → β) (cap : Nat) :
    ∀ (seen : List β) (xs : List α),
      seen.length + (dedupByLabelAux f seen xs).length ≤ cap + 1 →
      dedupByLabelCappedAux f cap seen xs = dedupByLabelAux f seen xs
  | _, [], _ => rfl
  | seen, x :: xs, hle => by
      by_cases hgt : seen.length > cap
      · have hzero : (dedupByLabelAux f seen (x :: xs)).length = 0 := by omega
        have hnil : dedupByLabelAux f seen (x :: xs) = [] :=
          List.eq_nil_of_length_eq_zero hzero
        simp only [dedupByLabelCappedAux, hgt, ↓reduceIte, hnil]
      · simp only [dedupByLabelCappedAux, hgt, ↓reduceIte, dedupByLabelAux]
        split
        · rename_i hmem
          simp only [dedupByLabelAux, hmem, ↓reduceIte] at hle
          exact dedupByLabelCappedAux_eq_uncapped f cap seen xs hle
        · rename_i hnot
          simp only [dedupByLabelAux, hnot, ↓reduceIte, List.length_cons] at hle
          have hle' : (f x :: seen).length + (dedupByLabelAux f (f x :: seen) xs).length ≤ cap + 1 := by
            simp only [List.length_cons]; omega
          exact congrArg (x :: ·) (dedupByLabelCappedAux_eq_uncapped f cap (f x :: seen) xs hle')

/-- When no overflow occurs (`(dedupByLabel f F).length ≤ bound`), `dedupByLabelCapped`
is identically equal to `dedupByLabel`. -/
theorem dedupByLabelCapped_eq_dedupByLabel {α β : Type} [DecidableEq β]
    (f : α → β) (bound : Nat) (F : List α)
    (hle : (dedupByLabel f F).length ≤ bound) :
    dedupByLabelCapped f bound F = dedupByLabel f F := by
  refine dedupByLabelCappedAux_eq_uncapped f bound [] F ?_
  simpa [dedupByLabel] using Nat.le_succ_of_le hle

/-! ## Section 3: Explicit Computable `SAT` Decider & Exact Step Bounds -/

/-- Instrumented breadth-first tree-pruning loop of Fortune (1979).
Given reduction `f`, sparsity threshold `bound`, remaining depth `d`, and active frontier `F`,
returns `(verdict, evalCalls)` where `evalCalls` counts every reduction evaluation and leaf
evaluation performed:
- at `d = 0`, evaluates the leaf frontier directly;
- at `d = 1`, expands to leaves and evaluates them directly (no `f` call needed on leaves);
- at `d ≥ 2`, expands `F`, deduplicates by `f`-image, immediately returns `(true, ...)` if
  the deduplicated frontier exceeds `bound`, and otherwise continues to `d - 1`. -/
def fortuneLoopWithCost (f : CNFFormula → Word) (bound : Nat) :
    Nat → List CNFFormula → Bool × Nat
  | 0, F =>
      (F.any (evalCNF (fun _ => false)), F.length)
  | 1, F =>
      if F.length > bound then
        (true, 0)
      else
        let leaves := expandFrontier F
        (leaves.any (evalCNF (fun _ => false)), leaves.length)
  | d + 2, F =>
      if F.length > bound then
        (true, 0)
      else
        let children := expandFrontier F
        let nextF := dedupByLabel f children
        if nextF.length > bound then
          (true, children.length)
        else
          let res := fortuneLoopWithCost f bound (d + 1) nextF
          (res.1, children.length + res.2)

/-- Full instrumented Fortune (1979) `SAT` decider returning `(verdict, evalCalls)`. -/
def fortuneDecideSATWithCost (f : CNFFormula → Word) (bound : Nat) (φ : CNFFormula) :
    Bool × Nat :=
  fortuneLoopWithCost f bound φ.numVars [φ]

/-- Explicit computable Fortune (1979) `SAT` decider. -/
def fortuneDecideSAT (f : CNFFormula → Word) (bound : Nat) (φ : CNFFormula) : Bool :=
  (fortuneDecideSATWithCost f bound φ).1

/-- Exact count of reduction evaluations and leaf evaluations executed by `fortuneDecideSAT`. -/
def fortuneDecideSATSteps (f : CNFFormula → Word) (bound : Nat) (φ : CNFFormula) : Nat :=
  (fortuneDecideSATWithCost f bound φ).2

/-- Helper: checking `F.any (evalCNF (fun _ => false)) = true` on a well-formed 0-variable
frontier is equivalent to `∃ ψ ∈ F, IsSat ψ`. -/
private theorem any_evalCNF_zero_iff {F : List CNFFormula}
    (hWF : ∀ ψ ∈ F, WellFormedCNF ψ) (hNV : ∀ ψ ∈ F, ψ.numVars = 0) :
    F.any (evalCNF (fun _ => false)) = true ↔ ∃ ψ ∈ F, IsSat ψ := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨ψ, hmem, heval⟩
    exact ⟨ψ, hmem, (isSat_iff_eval_zero (hWF ψ hmem) (hNV ψ hmem)).mpr heval⟩
  · rintro ⟨ψ, hmem, hsat⟩
    exact ⟨ψ, hmem, (isSat_iff_eval_zero (hWF ψ hmem) (hNV ψ hmem)).mp hsat⟩

/-- Inductive soundness and completeness invariant for `fortuneLoopWithCost`. -/
private theorem fortuneLoopWithCost_correct
    {S : Word → Bool} {p : Nat → Nat} {f : CNFFormula → Word} {m bound : Nat}
    (hS : IsSparse S p)
    (hred : ∀ ψ : CNFFormula, WellFormedCNF ψ → (IsUnsat ψ ↔ S (f ψ) = true))
    (hpb : p m ≤ bound) :
    ∀ (d : Nat) (F : List CNFFormula),
      ((F.map f).Nodup) →
      (∀ ψ ∈ F, WellFormedCNF ψ) →
      (∀ ψ ∈ F, ψ.numVars = d) →
      (∀ ψ ∈ F, (f ψ).length ≤ m) →
      (∀ ψ' : CNFFormula, (∃ ψ ∈ F, cnfSize ψ' ≤ cnfSize ψ) → (f ψ').length ≤ m) →
      ((fortuneLoopWithCost f bound d F).1 = true ↔ ∃ ψ ∈ F, IsSat ψ)
  | 0, F, _, hWF, hNV, _, _ => by
      simp only [fortuneLoopWithCost]
      exact any_evalCNF_zero_iff hWF hNV
  | 1, F, hnodup, hWF, hNV, hlen, _ => by
      simp only [fortuneLoopWithCost]
      split
      · rename_i hgt
        simp only [true_iff]
        have hcard : p m < (F.map f).length := by
          rw [List.length_map]; omega
        have hlen' : ∀ q ∈ F.map f, q.length ≤ m := by
          intro q hq
          rw [List.mem_map] at hq
          rcases hq with ⟨ψ, hψ, rfl⟩
          exact hlen ψ hψ
        obtain ⟨q, hq_mem, hq_false⟩ := sparse_pigeonhole_exists_false hS hnodup hlen' hcard
        rw [List.mem_map] at hq_mem
        rcases hq_mem with ⟨ψ, hψ, rfl⟩
        refine ⟨ψ, hψ, ?_⟩
        rw [← isSatDec_iff (hWF ψ hψ)]
        cases hdec : isSatDec ψ with
        | true => rfl
        | false =>
            have hunsat : IsUnsat ψ := (isUnsat_iff_not_isSat ψ).mpr fun hs => by
              have ht := (isSatDec_iff (hWF ψ hψ)).mpr hs
              rw [hdec] at ht; cases ht
            have htrue := (hred ψ (hWF ψ hψ)).mp hunsat
            rw [hq_false] at htrue; cases htrue
      · rw [any_evalCNF_zero_iff (expandFrontier_preserves_wellFormed hWF)
            (expandFrontier_preserves_numVars hNV),
          expandFrontier_preserves_sat]
  | d + 2, F, hnodup, hWF, hNV, hlen, hlenSub => by
      simp only [fortuneLoopWithCost]
      split
      · rename_i hgt
        simp only [true_iff]
        have hcard : p m < (F.map f).length := by
          rw [List.length_map]; omega
        have hlen' : ∀ q ∈ F.map f, q.length ≤ m := by
          intro q hq
          rw [List.mem_map] at hq
          rcases hq with ⟨ψ, hψ, rfl⟩
          exact hlen ψ hψ
        obtain ⟨q, hq_mem, hq_false⟩ := sparse_pigeonhole_exists_false hS hnodup hlen' hcard
        rw [List.mem_map] at hq_mem
        rcases hq_mem with ⟨ψ, hψ, rfl⟩
        refine ⟨ψ, hψ, ?_⟩
        rw [← isSatDec_iff (hWF ψ hψ)]
        cases hdec : isSatDec ψ with
        | true => rfl
        | false =>
            have hunsat : IsUnsat ψ := (isUnsat_iff_not_isSat ψ).mpr fun hs => by
              have ht := (isSatDec_iff (hWF ψ hψ)).mpr hs
              rw [hdec] at ht; cases ht
            have htrue := (hred ψ (hWF ψ hψ)).mp hunsat
            rw [hq_false] at htrue; cases htrue
      · have hWF_ch : ∀ ψ' ∈ expandFrontier F, WellFormedCNF ψ' :=
          expandFrontier_preserves_wellFormed hWF
        have hNV_ch : ∀ ψ' ∈ expandFrontier F, ψ'.numVars = d + 1 :=
          expandFrontier_preserves_numVars hNV
        have hlen_ch : ∀ ψ' ∈ expandFrontier F, (f ψ').length ≤ m := by
          intro ψ' hψ'
          rw [mem_expandFrontier_iff] at hψ'
          rcases hψ' with ⟨ψ, hψ, rfl | rfl⟩
          · exact hlenSub _ ⟨ψ, hψ, cnfSize_restrictVar0_le ψ false⟩
          · exact hlenSub _ ⟨ψ, hψ, cnfSize_restrictVar0_le ψ true⟩
        split
        · rename_i hgtNext
          simp only [true_iff]
          have hover : p m < (dedupByLabel f (expandFrontier F)).length := by omega
          obtain ⟨ψ', hψ'_dedup, hsat'⟩ :=
            fortune79_overflow_implies_sat hS hred hWF_ch hlen_ch hover
          exact (expandFrontier_preserves_sat F).mp
            ⟨ψ', mem_of_mem_dedupByLabel f hψ'_dedup, hsat'⟩
        · have hWF_next : ∀ ψ' ∈ dedupByLabel f (expandFrontier F), WellFormedCNF ψ' :=
            fun ψ' h => hWF_ch ψ' (mem_of_mem_dedupByLabel f h)
          have hNV_next : ∀ ψ' ∈ dedupByLabel f (expandFrontier F), ψ'.numVars = d + 1 :=
            fun ψ' h => hNV_ch ψ' (mem_of_mem_dedupByLabel f h)
          have hlen_next : ∀ ψ' ∈ dedupByLabel f (expandFrontier F), (f ψ').length ≤ m :=
            fun ψ' h => hlen_ch ψ' (mem_of_mem_dedupByLabel f h)
          have hlenSub_next :
              ∀ ψ'' : CNFFormula,
                (∃ ψ' ∈ dedupByLabel f (expandFrontier F), cnfSize ψ'' ≤ cnfSize ψ') →
                (f ψ'').length ≤ m := by
            rintro ψ'' ⟨ψ', hψ'_dedup, hsz⟩
            have hψ'_ch := mem_of_mem_dedupByLabel f hψ'_dedup
            rw [mem_expandFrontier_iff] at hψ'_ch
            rcases hψ'_ch with ⟨ψ, hψ, rfl | rfl⟩
            · exact hlenSub ψ'' ⟨ψ, hψ, Nat.le_trans hsz (cnfSize_restrictVar0_le ψ false)⟩
            · exact hlenSub ψ'' ⟨ψ, hψ, Nat.le_trans hsz (cnfSize_restrictVar0_le ψ true)⟩
          have ih := fortuneLoopWithCost_correct hS hred hpb (d + 1)
            (dedupByLabel f (expandFrontier F))
            (dedupByLabel_map_nodup f (expandFrontier F))
            hWF_next hNV_next hlen_next hlenSub_next
          dsimp only
          rw [ih, fortune79_duplicate_label_pruning hred (expandFrontier F) hWF_ch,
              expandFrontier_preserves_sat]

/-- **Exact Soundness and Completeness of `fortuneDecideSAT`:**
Whenever `S` is `p`-sparse, `f` reduces `UNSAT` to `S`, every subformula of size `≤ cnfSize φ`
maps to a word of length `≤ m`, `p m ≤ bound`, and `φ` is well-formed,
`fortuneDecideSAT f bound φ = true ↔ IsSat φ`. -/
theorem fortune79_sat_decider_correct
    {S : Word → Bool} {p : Nat → Nat} {f : CNFFormula → Word} {m bound : Nat}
    (hS : IsSparse S p)
    (hred : ∀ ψ : CNFFormula, WellFormedCNF ψ → (IsUnsat ψ ↔ S (f ψ) = true))
    {φ : CNFFormula} (hWF : WellFormedCNF φ)
    (hlen : ∀ ψ : CNFFormula, cnfSize ψ ≤ cnfSize φ → (f ψ).length ≤ m)
    (hpb : p m ≤ bound) :
    fortuneDecideSAT f bound φ = true ↔ IsSat φ := by
  unfold fortuneDecideSAT fortuneDecideSATWithCost
  have hloop := fortuneLoopWithCost_correct hS hred hpb φ.numVars [φ]
    (by simp)
    (by intro ψ h; simp only [List.mem_singleton] at h; subst h; exact hWF)
    (by intro ψ h; simp only [List.mem_singleton] at h; subst h; rfl)
    (by intro ψ h; simp only [List.mem_singleton] at h; subst h; exact hlen ψ (Nat.le_refl _))
    (by
      rintro ψ' ⟨ψ, h, hsz⟩
      simp only [List.mem_singleton] at h
      subst h
      exact hlen ψ' hsz)
  simpa using hloop

/-- Inductive step bound on `fortuneLoopWithCost`: for `d ≥ 1`, total evaluation calls
never exceed `2 * d * bound`. -/
private theorem fortuneLoopWithCost_steps_le (f : CNFFormula → Word) (bound : Nat) :
    ∀ (d : Nat) (F : List CNFFormula),
      (fortuneLoopWithCost f bound (d + 1) F).2 ≤ 2 * (d + 1) * bound
  | 0, F => by
      simp only [fortuneLoopWithCost]
      split
      · exact Nat.zero_le _
      · rename_i hle
        rw [expandFrontier_length]
        omega
  | d + 1, F => by
      simp only [fortuneLoopWithCost]
      split
      · exact Nat.zero_le _
      · rename_i hle
        split
        · rw [expandFrontier_length]
          have hF : F.length ≤ bound := by omega
          have hstep : 2 * F.length ≤ 2 * bound := Nat.mul_le_mul_left 2 hF
          have hmul : 2 * bound ≤ 2 * (d + 2) * bound := by
            have h1 : 2 ≤ 2 * (d + 2) := by omega
            exact Nat.mul_le_mul_right bound h1
          exact Nat.le_trans hstep hmul
        · have ih := fortuneLoopWithCost_steps_le f bound d (dedupByLabel f (expandFrontier F))
          rw [expandFrontier_length]
          have hF : F.length ≤ bound := by omega
          have h2 : 2 * F.length ≤ 2 * bound := Nat.mul_le_mul_left 2 hF
          have hmul : 2 * bound + 2 * (d + 1) * bound = 2 * (d + 1 + 1) * bound := by
            have : 2 * (d + 1 + 1) * bound = (2 + 2 * (d + 1)) * bound := by
              congr 1; omega
            rw [this, Nat.add_mul]
          omega

/-- **Tight Evaluation-Call Bound:** `fortuneDecideSAT` makes at most
`2 * φ.numVars * bound + 1` reduction and leaf evaluations combined. -/
theorem fortune79_sat_decider_steps_tight (f : CNFFormula → Word) (bound : Nat)
    (φ : CNFFormula) :
    fortuneDecideSATSteps f bound φ ≤ 2 * φ.numVars * bound + 1 := by
  unfold fortuneDecideSATSteps fortuneDecideSATWithCost
  cases hn : φ.numVars with
  | zero =>
      simp [fortuneLoopWithCost]
  | succ d =>
      exact Nat.le_succ_of_le (fortuneLoopWithCost_steps_le f bound d [φ])

/-- **Polynomial Evaluation-Call Bound:** `fortuneDecideSAT` makes at most
`2 * φ.numVars * (bound + 1) + 1` reduction and leaf evaluations unconditionally. -/
theorem fortune79_sat_decider_poly_steps (f : CNFFormula → Word) (bound : Nat)
    (φ : CNFFormula) :
    fortuneDecideSATSteps f bound φ ≤ 2 * φ.numVars * (bound + 1) + 1 := by
  have htight := fortune79_sat_decider_steps_tight f bound φ
  have hmono : 2 * φ.numVars * bound ≤ 2 * φ.numVars * (bound + 1) :=
    Nat.mul_le_mul_left (2 * φ.numVars) (Nat.le_succ bound)
  omega

/-- Auxiliary comparison-work counter for `dedupByLabelAux`: counts every membership
check against the `seen` list plus one unit per scanned element. -/
def dedupWorkAux {α β : Type} [DecidableEq β] (f : α → β) :
    List β → List α → Nat
  | _, [] => 0
  | seen, x :: xs =>
      let lbl := f x
      let checkCost := seen.length + 1
      if lbl ∈ seen then
        checkCost + dedupWorkAux f seen xs
      else
        checkCost + dedupWorkAux f (lbl :: seen) xs

/-- Total comparison work of `dedupByLabel f xs`. -/
def dedupWork {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) : Nat :=
  dedupWorkAux f [] xs

/-- Every call to `dedupWorkAux` performs at most `xs.length * (seen.length + xs.length + 1)`
comparison steps. -/
private theorem dedupWorkAux_le {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ (seen : List β) (xs : List α),
      dedupWorkAux f seen xs ≤ xs.length * (seen.length + xs.length + 1)
  | _, [] => by simp [dedupWorkAux]
  | seen, x :: xs => by
      simp only [dedupWorkAux, List.length_cons]
      split
      · have ih := dedupWorkAux_le f seen xs
        have hstep : seen.length + 1 ≤ seen.length + (xs.length + 1) + 1 := by omega
        have hmono : xs.length * (seen.length + xs.length + 1) ≤
            xs.length * (seen.length + (xs.length + 1) + 1) :=
          Nat.mul_le_mul_left xs.length (by omega)
        have hsum :
            (seen.length + (xs.length + 1) + 1) +
              xs.length * (seen.length + (xs.length + 1) + 1) =
            (xs.length + 1) * (seen.length + (xs.length + 1) + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        omega
      · have ih := dedupWorkAux_le f (f x :: seen) xs
        simp only [List.length_cons] at ih
        have hstep : seen.length + 1 ≤ seen.length + (xs.length + 1) + 1 := by omega
        have hnorm : seen.length + 1 + xs.length + 1 = seen.length + (xs.length + 1) + 1 := by
          omega
        rw [hnorm] at ih
        have hsum :
            (seen.length + (xs.length + 1) + 1) +
              xs.length * (seen.length + (xs.length + 1) + 1) =
            (xs.length + 1) * (seen.length + (xs.length + 1) + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        omega

/-- Quadratic work bound on label deduplication: `dedupWork f xs ≤ xs.length * (xs.length + 1)`. -/
theorem dedupWork_le {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) :
    dedupWork f xs ≤ xs.length * (xs.length + 1) := by
  simpa [dedupWork] using dedupWorkAux_le f [] xs

/-- Full step counter combining reduction evaluations, leaf evaluations, and pairwise
label comparisons during `dedupByLabel`. -/
def fortuneLoopTotalWork (f : CNFFormula → Word) (bound : Nat) :
    Nat → List CNFFormula → Nat
  | 0, F => F.length
  | 1, F =>
      if F.length > bound then 0 else (expandFrontier F).length
  | d + 2, F =>
      if F.length > bound then
        0
      else
        let children := expandFrontier F
        let nextF := dedupByLabel f children
        let levelWork := children.length + dedupWork f children
        if nextF.length > bound then
          levelWork
        else
          levelWork + fortuneLoopTotalWork f bound (d + 1) nextF

/-- Total combined work (evaluations + pairwise label comparisons) of `fortuneDecideSAT`. -/
def fortuneDecideSATTotalWork (f : CNFFormula → Word) (bound : Nat) (φ : CNFFormula) : Nat :=
  fortuneLoopTotalWork f bound φ.numVars [φ]

/-- Per-level work bound for `fortuneLoopTotalWork`. -/
private theorem fortuneLoopTotalWork_le (f : CNFFormula → Word) (bound : Nat) :
    ∀ (d : Nat) (F : List CNFFormula),
      fortuneLoopTotalWork f bound (d + 1) F ≤
        (d + 1) * (2 * bound * (2 * bound + 2))
  | 0, F => by
      simp only [fortuneLoopTotalWork]
      split
      · exact Nat.zero_le _
      · rename_i hle
        rw [expandFrontier_length]
        have hF : F.length ≤ bound := by omega
        have h1 : 2 * F.length ≤ 2 * bound := Nat.mul_le_mul_left 2 hF
        have h2 : 2 * bound ≤ 2 * bound * (2 * bound + 2) :=
          Nat.le_mul_of_pos_right _ (by omega)
        simpa [Nat.one_mul] using Nat.le_trans h1 h2
  | d + 1, F => by
      simp only [fortuneLoopTotalWork]
      split
      · exact Nat.zero_le _
      · rename_i hle
        have hF : F.length ≤ bound := by omega
        have hch : (expandFrontier F).length ≤ 2 * bound := by
          rw [expandFrontier_length]; omega
        have hdw := dedupWork_le f (expandFrontier F)
        have hdw_le : dedupWork f (expandFrontier F) ≤ 2 * bound * (2 * bound + 1) :=
          Nat.le_trans hdw (Nat.mul_le_mul hch (Nat.add_le_add_right hch 1))
        have hlevel : (expandFrontier F).length + dedupWork f (expandFrontier F) ≤
            2 * bound * (2 * bound + 2) := by
          have hsplit : 2 * bound * (2 * bound + 2) =
              2 * bound + 2 * bound * (2 * bound + 1) := by
            have : 2 * bound + 2 = 1 + (2 * bound + 1) := by omega
            rw [this, Nat.mul_add, Nat.mul_one]
          omega
        split
        · exact Nat.le_trans hlevel (Nat.le_mul_of_pos_left _ (by omega))
        · have ih := fortuneLoopTotalWork_le f bound d (dedupByLabel f (expandFrontier F))
          have hsum :
              2 * bound * (2 * bound + 2) + (d + 1) * (2 * bound * (2 * bound + 2)) =
              (d + 1 + 1) * (2 * bound * (2 * bound + 2)) := by
            symm
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          omega

/-- **Full Polynomial Work Bound:** Combined reduction evaluations, leaf evaluations, and
pairwise label-deduplication comparisons performed by `fortuneDecideSAT` never exceed
`φ.numVars * (2 * bound * (2 * bound + 2)) + 1`. -/
theorem fortune79_sat_decider_total_work_le (f : CNFFormula → Word) (bound : Nat)
    (φ : CNFFormula) :
    fortuneDecideSATTotalWork f bound φ ≤
      φ.numVars * (2 * bound * (2 * bound + 2)) + 1 := by
  unfold fortuneDecideSATTotalWork
  cases hn : φ.numVars with
  | zero => simp [fortuneLoopTotalWork]
  | succ d => exact Nat.le_succ_of_le (fortuneLoopTotalWork_le f bound d [φ])

/-! ## Section 4: Explicit Level-by-Level Frontier Trace -/

/-- Performs one pruned breadth-first transition from an active frontier `F`:
expands `F`, deduplicates by `f`-image, and returns `none` on overflow (`> bound`)
or `some nextF` with `nextF.length ≤ bound`. -/
def fortuneStepFrontier (f : CNFFormula → Word) (bound : Nat)
    (F : List CNFFormula) : Option (List CNFFormula) :=
  let nextF := dedupByLabel f (expandFrontier F)
  if nextF.length > bound then none else some nextF

/-- Runs `steps` pruned breadth-first transitions starting from `[φ]`, returning `none`
iff an overflow short-circuit triggered at or before level `steps`. -/
def fortuneTraceLevel (f : CNFFormula → Word) (bound : Nat) (φ : CNFFormula) :
    Nat → Option (List CNFFormula)
  | 0 => if 1 > bound then none else some [φ]
  | k + 1 =>
      match fortuneTraceLevel f bound φ k with
      | none => none
      | some F => fortuneStepFrontier f bound F

/-- Every surviving frontier returned by `fortuneTraceLevel` has size at most `bound`. -/
theorem fortuneTraceLevel_length_le (f : CNFFormula → Word) (bound : Nat) (φ : CNFFormula) :
    ∀ (k : Nat) (F : List CNFFormula),
      fortuneTraceLevel f bound φ k = some F → F.length ≤ bound
  | 0, F, h => by
      simp only [fortuneTraceLevel] at h
      split at h
      · cases h
      · cases h; simp only [List.length_singleton]; omega
  | k + 1, F, h => by
      simp only [fortuneTraceLevel] at h
      cases ht : fortuneTraceLevel f bound φ k with
      | none => rw [ht] at h; cases h
      | some Fprev =>
          rw [ht] at h
          simp only [fortuneStepFrontier] at h
          split at h
          · cases h
          · cases h; omega

/-- If `fortuneTraceLevel f bound φ k` returns `none` (overflow short-circuit at or before
level `k`), then `φ` is guaranteed to be satisfiable! -/
theorem fortuneTraceLevel_none_implies_sat
    {S : Word → Bool} {p : Nat → Nat} {f : CNFFormula → Word} {m bound : Nat}
    (hS : IsSparse S p)
    (hred : ∀ ψ : CNFFormula, WellFormedCNF ψ → (IsUnsat ψ ↔ S (f ψ) = true))
    {φ : CNFFormula} (hWF : WellFormedCNF φ)
    (hlen : ∀ ψ : CNFFormula, cnfSize ψ ≤ cnfSize φ → (f ψ).length ≤ m)
    (hpb : p m ≤ bound) :
    ∀ (k : Nat),
      (fortuneTraceLevel f bound φ k = none → IsSat φ) ∧
      (∀ F : List CNFFormula, fortuneTraceLevel f bound φ k = some F →
        (∀ ψ ∈ F, WellFormedCNF ψ) ∧
        (∀ ψ ∈ F, cnfSize ψ ≤ cnfSize φ) ∧
        ((∃ ψ ∈ F, IsSat ψ) ↔ IsSat φ))
  | 0 => by
      simp only [fortuneTraceLevel]
      split
      · rename_i hgt
        refine ⟨fun _ => ?_, fun F h => by cases h⟩
        have hover : p m < (dedupByLabel f [φ]).length := by
          simp [dedupByLabel, dedupByLabelAux]; omega
        obtain ⟨ψ, hmem, hsat⟩ := fortune79_overflow_implies_sat hS hred
          (by intro ψ h; simp only [List.mem_singleton] at h; subst h; exact hWF)
          (by intro ψ h; simp only [List.mem_singleton] at h; subst h; exact hlen ψ (Nat.le_refl _))
          hover
        have hψ := mem_of_mem_dedupByLabel f hmem
        simp only [List.mem_singleton] at hψ
        exact hψ ▸ hsat
      · refine ⟨(fun h => by cases h), fun F h => ?_⟩
        cases h
        exact ⟨fun ψ hψ => by simp only [List.mem_singleton] at hψ; exact hψ ▸ hWF,
               fun ψ hψ => by simp only [List.mem_singleton] at hψ; exact hψ ▸ Nat.le_refl _,
               by simp⟩
  | k + 1 => by
      have ih := fortuneTraceLevel_none_implies_sat hS hred hWF hlen hpb k
      simp only [fortuneTraceLevel]
      cases ht : fortuneTraceLevel f bound φ k with
      | none =>
          exact ⟨fun _ => ih.1 ht, fun F h => by cases h⟩
      | some Fprev =>
          obtain ⟨hWFprev, hSzprev, hSatprev⟩ := ih.2 Fprev ht
          have hWFch := expandFrontier_preserves_wellFormed hWFprev
          have hSzch := expandFrontier_preserves_size_le hSzprev
          have hlench : ∀ ψ ∈ expandFrontier Fprev, (f ψ).length ≤ m :=
            fun ψ hψ => hlen ψ (hSzch ψ hψ)
          simp only [fortuneStepFrontier]
          split
          · rename_i hgt
            refine ⟨fun _ => ?_, fun F h => by cases h⟩
            have hover : p m < (dedupByLabel f (expandFrontier Fprev)).length := by omega
            obtain ⟨ψ, hmem, hsat⟩ :=
              fortune79_overflow_implies_sat hS hred hWFch hlench hover
            exact hSatprev.mp ((expandFrontier_preserves_sat Fprev).mp
              ⟨ψ, mem_of_mem_dedupByLabel f hmem, hsat⟩)
          · refine ⟨(fun h => by cases h), fun F h => ?_⟩
            cases h
            refine ⟨fun ψ hψ => hWFch ψ (mem_of_mem_dedupByLabel f hψ),
                    fun ψ hψ => hSzch ψ (mem_of_mem_dedupByLabel f hψ), ?_⟩
            rw [fortune79_duplicate_label_pruning hred (expandFrontier Fprev) hWFch,
                expandFrontier_preserves_sat, hSatprev]

end PNP.Fortune79
