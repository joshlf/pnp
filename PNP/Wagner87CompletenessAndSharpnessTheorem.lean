/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under the MIT license.

Wagner (1987) Completeness Criterion, Concrete `ODD-MAX-SAT` / `MAX-WEIGHT-ODD-SAT` Completeness,
Exact `2^k - 1` Adaptive-vs-Parallel Query Sharpness, and Kernel-Checked Concrete Witnesses.

Reference:
  Klaus W. Wagner, "More complicated questions about maxima and minima, and some closures of NP",
  Theoretical Computer Science 51(1-2):53-80 (1987), doi:10.1016/0304-3975(87)90049-1.

This module establishes:
1. Wagner's completeness criterion (`wagner_completeness_criterion`, `wagner_bhk_completeness_criterion`):
   any language admitting a polynomial-time monotone chain reduction (or arbitrary parity-count
   reduction) from an `NP`-hard language is `≤_m^p`-hard for `Θ₂^P` (and every fixed `BH_k(NP)`).
2. Concrete syntax, computable evaluators, `Val` codecs, `Θ₂^P` membership, and selector-variable
   chain reductions for `CNF-SAT`, `ODD-MAX-SAT`, and `MAX-WEIGHT-ODD-SAT`
   (`oddMaxSAT_theta2_complete`, `maxWeightOddSAT_theta2_complete`).
3. Exact `2^k - 1` query optimality sharpness:
   - Upper bound (`adaptive_k_simulates_pow2_sub_1_parallel`): `k` adaptive `NP` queries simulate
     any `2^k - 1` parallel `NP` queries via Beigel-Wagner mind-change binary search with zero extra
     final query, matching `adaptive_k_subset_parallel_pow2_sub_1` identically.
   - Lower bound (`adaptive_k_cannot_decide_pow2_parity`): unconditional pigeonhole adversary proof
     that no depth-`k` adaptive decision tree of monotone oracle queries computes the parity of `2^k`
     independent bits.
4. Kernel-checked `rfl`/`decide` witnesses exercising `parallelizeAdaptiveTree` (`k = 3`),
   `censusBinarySearch` (`m = 7`, `m = 15`), and concrete 3-clause and 4-clause `ODD-MAX-SAT`
   formulas and selector gadgets.
-/

import PNP.Wagner87BinarySearchAndLogQueriesCore
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PNP.Wagner87CompletenessAndSharpnessTheorem

open PNP.Wagner87ParallelQueryAndTheta2Core
open PNP.Wagner87BinarySearchAndLogQueriesCore

/-! ## Section 1: Wagner's Completeness Criterion for `Θ₂^P` and `BH_k(NP)` -/

/-- `NP`-hardness under concrete `PolyClocked` many-one reductions (`≤_m^p`). -/
def IsNPHard (A : Val → Bool) : Prop :=
  ∀ L : Val → Bool, InNP L → PolyReduces L A

/-- `Θ₂^P`-hardness (`P^{NP_{||}}`-hardness) under concrete `PolyClocked` many-one reductions. -/
def IsTheta2Hard (B : Val → Bool) : Prop :=
  ∀ L : Val → Bool, InPParallelNP L → PolyReduces L B

/-- `Θ₂^P`-completeness (`InPParallelNP B ∧ IsTheta2Hard B`). -/
def IsTheta2Complete (B : Val → Bool) : Prop :=
  InPParallelNP B ∧ IsTheta2Hard B

/-- `BH_k(NP)`-hardness under concrete `PolyClocked` many-one reductions. -/
def IsBHKHard (k : ℕ) (B : Val → Bool) : Prop :=
  ∀ L : Val → Bool, InBHK k L → PolyReduces L B

/-- `BH_k(NP)`-completeness (`InBHK k B ∧ IsBHKHard k B`). -/
def IsBHKComplete (k : ℕ) (B : Val → Bool) : Prop :=
  InBHK k B ∧ IsBHKHard k B

/-- Downward-monotone chain predicate for a list `xs : List Val` with respect to language `A`:
membership at position `i + 1` implies membership at position `i`. -/
def IsMonotoneChain (A : Val → Bool) (xs : List Val) : Prop :=
  ∀ i : ℕ, i + 1 < xs.length →
    A (xs.getD (i + 1) .nil) = true → A (xs.getD i .nil) = true

/-- **Wagner's Polynomial Monotone Chain Reduction (`PolyMonotoneChainReduces A B`):**
there is a `PolyClocked` transducer `f` mapping any downward-monotone chain `xs = [x_1, ..., x_m]`
for `A` to an instance `f(xs)` such that `B (f(xs)) = oddMax (fun j => A xs_{j-1}) m`. -/
def PolyMonotoneChainReduces (A B : Val → Bool) : Prop :=
  ∃ f : PolyClocked, ∀ xs : List Val, IsMonotoneChain A xs →
    B (f.eval (listToVal xs)) = oddMax (fun j => A (xs.getD (j - 1) .nil)) xs.length

/-- **Fixed-Length Monotone Chain Reduction (`PolyMonotoneChainReducesK k A B`):**
same as `PolyMonotoneChainReduces` restricted to chains of exact length `k`. -/
def PolyMonotoneChainReducesK (k : ℕ) (A B : Val → Bool) : Prop :=
  ∃ f : PolyClocked, ∀ xs : List Val, xs.length = k → IsMonotoneChain A xs →
    B (f.eval (listToVal xs)) = oddMax (fun j => A (xs.getD (j - 1) .nil)) k

/-- **Polynomial Independent Parity-Count Reduction (`PolyParityCountReduces A B`):**
a `PolyClocked` transducer `f` mapping any arbitrary list `xs = [x_1, ..., x_m]` (no monotonicity
required) to `f(xs)` such that `B (f(xs)) = true` iff an odd number of `x_i` lie in `A`. -/
def PolyParityCountReduces (A B : Val → Bool) : Prop :=
  ∃ f : PolyClocked, ∀ xs : List Val,
    B (f.eval (listToVal xs)) = decide ((xs.map A).count true % 2 = 1)

/-- Helper: on a downward-monotone chain `xs`, the number of `true` entries equals `maxTrue`. -/
theorem count_true_eq_maxTrue_of_monotoneChain {A : Val → Bool} {xs : List Val}
    (hMono : IsMonotoneChain A xs) :
    (xs.map A).count true = maxTrue (fun j => A (xs.getD (j - 1) .nil)) xs.length := by
  have hAnti : ∀ j₁ j₂ : ℕ, 1 ≤ j₁ → j₁ ≤ j₂ → j₂ ≤ xs.length →
      A (xs.getD (j₂ - 1) .nil) = true → A (xs.getD (j₁ - 1) .nil) = true := by
    intro j₁ j₂ h1 hle hlen htrue
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => simpa using htrue
    | succ d ih =>
      have hstep : A (xs.getD (j₁ + d - 1) .nil) = true := by
        have hidx : (j₁ + d - 1) + 1 < xs.length := by omega
        have heq : (j₁ + d - 1) + 1 = j₁ + (d + 1) - 1 := by omega
        exact hMono (j₁ + d - 1) hidx (heq ▸ htrue)
      exact ih (by omega) (by omega) hstep
  set c := maxTrue (fun j => A (xs.getD (j - 1) .nil)) xs.length
  have hcLe : c ≤ xs.length := maxTrue_le _ _
  have hcTrue : ∀ i : ℕ, i < c → A (xs.getD i .nil) = true := by
    intro i hi
    have hcpos : 0 < maxTrue (fun j => A (xs.getD (j - 1) .nil)) xs.length := by
      dsimp only [c] at hi; omega
    have hct : A (xs.getD (c - 1) .nil) = true := maxTrue_spec_true _ _ hcpos
    have := hAnti (i + 1) c (by omega) (by omega) hcLe hct
    simpa using this
  have hcFalse : ∀ i : ℕ, c ≤ i → i < xs.length → A (xs.getD i .nil) = false := by
    intro i hci hi
    have := maxTrue_spec_maximal (fun j => A (xs.getD (j - 1) .nil)) xs.length (i + 1)
      (by omega) (by omega)
    simpa using this
  rw [count_true_eq_card_filter]
  have hset : (Finset.range (xs.map A).length).filter
      (fun i => (xs.map A).getD i false = true) = Finset.range c := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, List.length_map]
    constructor
    · rintro ⟨hi, hAi⟩
      by_contra hge
      have hci : c ≤ i := by omega
      have hf := hcFalse i hci hi
      have hget : (xs.map A).getD i false = A (xs.getD i .nil) := by
        simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi]
      rw [hget, hf] at hAi
      exact Bool.noConfusion hAi
    · intro hic
      have hi : i < xs.length := by omega
      refine ⟨hi, ?_⟩
      have hget : (xs.map A).getD i false = A (xs.getD i .nil) := by
        simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi]
      rw [hget]
      exact hcTrue i hic
  rw [hset, Finset.card_range]

/-- Every independent parity-count reduction implies a monotone chain reduction. -/
theorem polyParityCountReduces_implies_monotoneChain {A B : Val → Bool}
    (h : PolyParityCountReduces A B) : PolyMonotoneChainReduces A B := by
  rcases h with ⟨f, hf⟩
  refine ⟨f, fun xs hMono => ?_⟩
  rw [hf xs, count_true_eq_maxTrue_of_monotoneChain hMono]
  rfl

/-- Every full monotone chain reduction restricts to fixed length `k`. -/
theorem polyMonotoneChainReduces_implies_K (k : ℕ) {A B : Val → Bool}
    (h : PolyMonotoneChainReduces A B) : PolyMonotoneChainReducesK k A B := by
  rcases h with ⟨f, hf⟩
  exact ⟨f, fun xs hlen hMono => by simpa [hlen] using hf xs hMono⟩

/-- Helper: concrete `PolyClocked` chain builder mapping `x` via `g` and `lenProg` to
`listToVal ((List.range (valToNat (lenProg.eval x))).map (fun j => g.eval (.pair x (natToVal (j + 1)))))`. -/
def buildChainProg (g lenProg : PolyClocked) : PolyClocked :=
  PolyClocked.comp
    (PolyClocked.listMap (PolyClocked.comp g
      (PolyClocked.mkPair PolyClocked.snd (PolyClocked.natSucc PolyClocked.fst))))
    (PolyClocked.mkPair (PolyClocked.comp PolyClocked.natRange lenProg) PolyClocked.id)

/-- Exact evaluation lemma for `buildChainProg`. -/
theorem buildChainProg_eval (g lenProg : PolyClocked) (x : Val) :
    (buildChainProg g lenProg).eval x =
      listToVal ((List.range (valToNat (lenProg.eval x))).map
        (fun j => g.eval (.pair x (natToVal (j + 1))))) := by
  simp only [buildChainProg, PolyClocked.comp_eval, poly_listMap_eval, PolyClocked.mkPair_eval,
    poly_natRange_eval, PolyClocked.id_eval, Val.fst_pair, Val.snd_pair, valToList_listToVal,
    List.map_map]
  rfl

/-- Helper: `maxTrue` agrees on `1..m` when two predicates agree on `1..m`. -/
theorem maxTrue_congr {P Q : ℕ → Bool} {m : ℕ} (h : ∀ k : ℕ, 1 ≤ k → k ≤ m → P k = Q k) :
    maxTrue P m = maxTrue Q m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold maxTrue
    rw [h (m + 1) (by omega) le_rfl, ih (fun k h1 h2 => h k h1 (by omega))]

/-- **Wagner's Completeness Criterion for `Θ₂^P` (`wagner_completeness_criterion`):**
if `A` is `NP`-hard and `B` admits a polynomial monotone chain reduction from `A`, then `B` is
`Θ₂^P`-hard (`IsTheta2Hard B`). -/
theorem wagner_completeness_criterion {A B : Val → Bool}
    (hHard : IsNPHard A) (hChain : PolyMonotoneChainReduces A B) :
    IsTheta2Hard B := by
  rcases hChain with ⟨f, hf⟩
  intro L hL
  obtain ⟨C, hCNP, lenProg, hCMono, hCEq⟩ := parallel_subset_polyMindChangeNP hL
  obtain ⟨g, hg⟩ := hHard C hCNP
  refine ⟨PolyClocked.comp f (buildChainProg g lenProg), fun x => ?_⟩
  let m := valToNat (lenProg.eval x)
  let xs : List Val := (List.range m).map (fun j => g.eval (.pair x (natToVal (j + 1))))
  have hxsLen : xs.length = m := by simp [xs]
  have hxsGet : ∀ i : ℕ, i < m → xs.getD i .nil = g.eval (.pair x (natToVal (i + 1))) := by
    intro i hi
    simp [xs, List.getD, hi]
  have hxsMono : IsMonotoneChain A xs := by
    intro i hi htrue
    have hi' : i + 1 < m := by simpa [hxsLen] using hi
    rw [hxsGet (i + 1) hi', ← hg] at htrue
    rw [hxsGet i (by omega), ← hg]
    exact hCMono x (i + 1) (by omega) htrue
  rw [PolyClocked.comp_eval, buildChainProg_eval]
  change L x = B (f.eval (listToVal xs))
  rw [hf xs hxsMono, hxsLen, hCEq x, altDiff_eq_oddMax]
  unfold oddMax
  congr 1; congr 1; congr 1
  apply maxTrue_congr
  intro k hk1 hkm
  have hget : xs.getD (k - 1) .nil = g.eval (.pair x (natToVal k)) := by
    have := hxsGet (k - 1) (by omega)
    simpa [Nat.sub_add_cancel hk1] using this
  rw [hget, hg]

/-- **Wagner's Completeness Criterion for Fixed Boolean-Hierarchy Levels (`wagner_bhk_completeness_criterion`):**
if `A` is `NP`-hard and `B` admits a length-`k` polynomial monotone chain reduction from `A`, then
`B` is `BH_k(NP)`-hard (`IsBHKHard k B`). -/
theorem wagner_bhk_completeness_criterion {k : ℕ} {A B : Val → Bool}
    (hHard : IsNPHard A) (hChain : PolyMonotoneChainReducesK k A B) :
    IsBHKHard k B := by
  rcases hChain with ⟨f, hf⟩
  intro L hL
  obtain ⟨C, hCNP, lenProg, hCMono, hCEq⟩ := inBHK_subset_inMindChangePolyNP hL
  -- Note `inBHK_subset_inMindChangePolyNP` produces `lenProg = const (natToVal k)`, but we can
  -- prove directly from `InBHK k L` to avoid depending on `lenProg`'s internal shape.
  rcases hL with ⟨As, hAsNP, hAsMono, hAsEq⟩
  -- Reduce each `As i` (`1 ≤ i ≤ k`) to `A` via `hHard`, then pack them into one `PolyClocked`
  -- list builder of exact length `k`.
  have hBuild : ∀ m : ℕ, m ≤ k →
      ∃ p : PolyClocked, ∀ x : Val,
        p.eval x = listToVal (valToList (p.eval x)) ∧
        (valToList (p.eval x)).length = m ∧
        ∀ j : ℕ, j < m → A ((valToList (p.eval x)).getD j .nil) = As (j + 1) x := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨PolyClocked.const .nil, fun x => ⟨rfl, rfl, fun _ h => by omega⟩⟩
    | succ m ih =>
      intro hmk
      obtain ⟨pPrev, hpPrev⟩ := ih (by omega)
      obtain ⟨gm, hgm⟩ := hHard (As (m + 1)) (hAsNP (m + 1) (by omega) hmk)
      let pNext := PolyClocked.comp PolyClocked.listAppend
        (PolyClocked.mkPair pPrev (PolyClocked.mkPair gm (PolyClocked.const .nil)))
      refine ⟨pNext, fun x => ?_⟩
      have hPrev := hpPrev x
      have hEvalEq : pNext.eval x = listToVal (valToList (pPrev.eval x) ++ [gm.eval x]) := by
        simp only [pNext, PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.const_eval]
        rw [hPrev.1]
        simpa [listToVal] using PolyClocked.listAppend_eval (valToList (pPrev.eval x)) [gm.eval x]
      have hEq : valToList (pNext.eval x) = valToList (pPrev.eval x) ++ [gm.eval x] := by
        rw [hEvalEq, valToList_listToVal]
      refine ⟨by rw [hEvalEq, valToList_listToVal], by simp [hEq, hPrev.2.1], ?_⟩
      intro j hj
      by_cases hjm : j < m
      · have hget : (valToList (pNext.eval x)).getD j .nil =
            (valToList (pPrev.eval x)).getD j .nil := by
          rw [hEq]
          simp [List.getD, hPrev.2.1, hjm, show j < m + 1 by omega, List.getElem_append_left]
        rw [hget]
        exact hPrev.2.2 j hjm
      · have hjeq : j = m := by omega
        subst hjeq
        have hget : (valToList (pNext.eval x)).getD j .nil = gm.eval x := by
          rw [hEq]
          simp [List.getD, hPrev.2.1, List.getElem_append_right]
        rw [hget, ← hgm x]
  obtain ⟨p, hp⟩ := hBuild k le_rfl
  refine ⟨PolyClocked.comp f p, fun x => ?_⟩
  have hpx := hp x
  let xs := valToList (p.eval x)
  have hxsLen : xs.length = k := hpx.2.1
  have hxsMono : IsMonotoneChain A xs := by
    intro i hi htrue
    have hi' : i + 1 < k := by simpa [hxsLen] using hi
    rw [hpx.2.2 (i + 1) hi'] at htrue
    rw [hpx.2.2 i (by omega)]
    exact hAsMono (i + 1) (by omega) (by omega) x htrue
  rw [PolyClocked.comp_eval, hpx.1, hf xs hxsLen hxsMono, hAsEq x, altDiff_eq_oddMax]
  unfold oddMax
  congr 1; congr 1; congr 1
  apply maxTrue_congr
  intro j hj1 hjk
  have hget := hpx.2.2 (j - 1) (by omega)
  simpa [xs, Nat.sub_add_cancel hj1] using hget.symm

/-! ## Section 2: Concrete `CNF-SAT`, `ODD-MAX-SAT`, and `MAX-WEIGHT-ODD-SAT` -/

/-- A propositional literal: `(true, v)` is positive `x_v`, `(false, v)` is negated `¬x_v`. -/
abbrev Lit := Bool × ℕ

/-- A disjunctive clause: a list of literals. -/
abbrev Clause := List Lit

/-- A CNF formula: a list of clauses. -/
abbrev CNF := List Clause

/-- A weighted clause `(weight, clause)`. -/
abbrev WeightedClause := ℕ × Clause

/-- A weighted CNF formula: a list of weighted clauses. -/
abbrev WeightedCNF := List WeightedClause

/-- Evaluate a literal under truth assignment `ρ : ℕ → Bool`. -/
def evalLit (ρ : ℕ → Bool) (l : Lit) : Bool :=
  if l.1 then ρ l.2 else !(ρ l.2)

/-- Evaluate a clause (disjunction of literals) under `ρ`. -/
def evalClause (ρ : ℕ → Bool) (cl : Clause) : Bool :=
  cl.any (evalLit ρ)

/-- Evaluate a CNF formula (conjunction of clauses) under `ρ`. -/
def evalCNF (ρ : ℕ → Bool) (φ : CNF) : Bool :=
  φ.all (evalClause ρ)

/-- Number of clauses of `φ` satisfied by assignment `ρ`. -/
def satClauseCount (ρ : ℕ → Bool) (φ : CNF) : ℕ :=
  (φ.map (evalClause ρ)).count true

/-- Total weight of clauses of `ψ` satisfied by assignment `ρ`. -/
def satWeight (ρ : ℕ → Bool) (ψ : WeightedCNF) : ℕ :=
  (ψ.map (fun wc => if evalClause ρ wc.2 then wc.1 else 0)).sum

/-- Total weight of all clauses in a weighted CNF formula. -/
def totalWeight (ψ : WeightedCNF) : ℕ :=
  (ψ.map Prod.fst).sum

/-- Strict upper bound on all variable indices appearing in a clause. -/
def maxVarClause : Clause → ℕ
  | [] => 0
  | (_, v) :: t => max (v + 1) (maxVarClause t)

/-- Strict upper bound on all variable indices appearing in a CNF formula. -/
def maxVarCNF : CNF → ℕ
  | [] => 0
  | cl :: t => max (maxVarClause cl) (maxVarCNF t)

/-- Strict upper bound on all variable indices appearing in a weighted CNF formula. -/
def maxVarWeightedCNF (ψ : WeightedCNF) : ℕ :=
  maxVarCNF (ψ.map Prod.snd)

/-- Truth assignment induced by a finite bit-vector `w : Word` (defaulting to `false`). -/
def wordAssign (w : Word) : ℕ → Bool :=
  fun v => w.getD v false

/-- Clause evaluation depends only on variables strictly below `maxVarClause cl`. -/
theorem evalClause_congr {ρ₁ ρ₂ : ℕ → Bool} {cl : Clause}
    (h : ∀ v : ℕ, v < maxVarClause cl → ρ₁ v = ρ₂ v) :
    evalClause ρ₁ cl = evalClause ρ₂ cl := by
  induction cl with
  | nil => rfl
  | cons l t ih =>
    rcases l with ⟨pol, v⟩
    have hv : v < maxVarClause ((pol, v) :: t) := by simp [maxVarClause]
    have h1 : evalLit ρ₁ (pol, v) = evalLit ρ₂ (pol, v) := by
      simp [evalLit, h v hv]
    have h2 : evalClause ρ₁ t = evalClause ρ₂ t :=
      ih (fun u hu => h u (lt_of_lt_of_le hu (by simp [maxVarClause])))
    simp only [evalClause, List.any_cons, h1]
    rw [← evalClause, ← evalClause, h2]

/-- `satClauseCount` depends only on variables strictly below `maxVarCNF φ`. -/
theorem satClauseCount_congr {ρ₁ ρ₂ : ℕ → Bool} {φ : CNF}
    (h : ∀ v : ℕ, v < maxVarCNF φ → ρ₁ v = ρ₂ v) :
    satClauseCount ρ₁ φ = satClauseCount ρ₂ φ := by
  induction φ with
  | nil => rfl
  | cons cl t ih =>
    have h1 : evalClause ρ₁ cl = evalClause ρ₂ cl :=
      evalClause_congr (fun v hv => h v (lt_of_lt_of_le hv (by simp [maxVarCNF])))
    have h2 : satClauseCount ρ₁ t = satClauseCount ρ₂ t :=
      ih (fun v hv => h v (lt_of_lt_of_le hv (by simp [maxVarCNF])))
    simp only [satClauseCount, List.map_cons, List.count_cons, h1] at h2 ⊢
    rw [h2]

/-- `evalCNF` depends only on variables strictly below `maxVarCNF φ`. -/
theorem evalCNF_congr {ρ₁ ρ₂ : ℕ → Bool} {φ : CNF}
    (h : ∀ v : ℕ, v < maxVarCNF φ → ρ₁ v = ρ₂ v) :
    evalCNF ρ₁ φ = evalCNF ρ₂ φ := by
  induction φ with
  | nil => rfl
  | cons cl t ih =>
    have h1 : evalClause ρ₁ cl = evalClause ρ₂ cl :=
      evalClause_congr (fun v hv => h v (lt_of_lt_of_le hv (by simp [maxVarCNF])))
    have h2 : evalCNF ρ₁ t = evalCNF ρ₂ t :=
      ih (fun v hv => h v (lt_of_lt_of_le hv (by simp [maxVarCNF])))
    simp only [evalCNF, List.all_cons, h1]
    rw [← evalCNF, ← evalCNF, h2]

/-- `satWeight` depends only on variables strictly below `maxVarWeightedCNF ψ`. -/
theorem satWeight_congr {ρ₁ ρ₂ : ℕ → Bool} {ψ : WeightedCNF}
    (h : ∀ v : ℕ, v < maxVarWeightedCNF ψ → ρ₁ v = ρ₂ v) :
    satWeight ρ₁ ψ = satWeight ρ₂ ψ := by
  induction ψ with
  | nil => rfl
  | cons wc t ih =>
    have h1 : evalClause ρ₁ wc.2 = evalClause ρ₂ wc.2 :=
      evalClause_congr (fun v hv => h v (lt_of_lt_of_le hv (by simp [maxVarWeightedCNF, maxVarCNF])))
    have h2 : satWeight ρ₁ t = satWeight ρ₂ t :=
      ih (fun v hv => h v (lt_of_lt_of_le hv (by simp [maxVarWeightedCNF, maxVarCNF])))
    simp only [satWeight, List.map_cons, List.sum_cons, h1] at h2 ⊢
    rw [h2]

/-- `evalCNF ρ φ = true` iff all `φ.length` clauses are satisfied (`satClauseCount ρ φ = φ.length`). -/
theorem evalCNF_eq_true_iff_satClauseCount (ρ : ℕ → Bool) (φ : CNF) :
    evalCNF ρ φ = true ↔ satClauseCount ρ φ = φ.length := by
  induction φ with
  | nil => simp [evalCNF, satClauseCount]
  | cons cl t ih =>
    have hle : satClauseCount ρ t ≤ t.length := by
      simpa [satClauseCount] using List.count_le_length (a := true) (l := t.map (evalClause ρ))
    cases hcl : evalClause ρ cl with
    | false =>
      simp only [evalCNF, satClauseCount, List.all_cons, List.map_cons, List.count_cons,
        List.length_cons, hcl, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      simp only [satClauseCount] at hle
      constructor
      · intro h; exact False.elim h
      · intro h; omega
    | true =>
      simp only [evalCNF, satClauseCount, List.all_cons, List.map_cons, List.count_cons,
        List.length_cons, hcl, beq_iff_eq, ↓reduceIte, Bool.true_and]
      simp only [evalCNF, satClauseCount] at ih
      rw [ih]
      omega

/-- Computable maximum of a `ℕ`-valued score over a finite list of words. -/
def listMaxNat {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: t => max (f a) (listMaxNat f t)

/-- `f a ≤ listMaxNat f l` for every `a ∈ l`. -/
theorem le_listMaxNat {α : Type} (f : α → ℕ) {l : List α} {a : α} (ha : a ∈ l) :
    f a ≤ listMaxNat f l := by
  induction l with
  | nil => simp at ha
  | cons h t ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

/-- On any nonempty list, `listMaxNat f l` is attained by some element `a ∈ l`. -/
theorem exists_mem_listMaxNat {α : Type} (f : α → ℕ) {l : List α} (hne : l ≠ []) :
    ∃ a ∈ l, f a = listMaxNat f l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons h t ih =>
    cases t with
    | nil => exact ⟨h, List.mem_cons_self .., by simp [listMaxNat]⟩
    | cons b t' =>
      obtain ⟨a, ha, hfa⟩ := ih (List.cons_ne_nil b t')
      by_cases hcmp : f h ≤ listMaxNat f (b :: t')
      · exact ⟨a, List.mem_cons_of_mem h ha, by rw [listMaxNat, Nat.max_eq_right hcmp, hfa]⟩
      · exact ⟨h, List.mem_cons_self .., by rw [listMaxNat, Nat.max_eq_left (Nat.le_of_not_le hcmp)]⟩

/-- `bitHistoriesOfLen n` is nonempty for every `n : ℕ`. -/
theorem bitHistoriesOfLen_ne_nil (n : ℕ) : bitHistoriesOfLen n ≠ [] := by
  intro h
  have hlen := bitHistoriesOfLen_length n
  rw [h] at hlen
  have : 0 < 2 ^ n := Nat.two_pow_pos n
  simp at hlen; omega

/-- Computable CNF satisfiability checker over all `2^(maxVarCNF φ)` finite assignments. -/
def isSatCNF (φ : CNF) : Bool :=
  (bitHistoriesOfLen (maxVarCNF φ)).any (fun w => evalCNF (wordAssign w) φ)

/-- Computable maximum number of simultaneously satisfiable clauses of `φ`. -/
def maxSatClauses (φ : CNF) : ℕ :=
  listMaxNat (fun w => satClauseCount (wordAssign w) φ) (bitHistoriesOfLen (maxVarCNF φ))

/-- Computable `ODD-MAX-SAT` predicate: `true` iff `maxSatClauses φ` is odd. -/
def oddMaxSatCNF (φ : CNF) : Bool :=
  decide (maxSatClauses φ % 2 = 1)

/-- Computable maximum satisfiable clause weight of a weighted CNF formula `ψ`. -/
def maxSatWeight (ψ : WeightedCNF) : ℕ :=
  listMaxNat (fun w => satWeight (wordAssign w) ψ) (bitHistoriesOfLen (maxVarWeightedCNF ψ))

/-- Computable `MAX-WEIGHT-ODD-SAT` predicate: `true` iff `maxSatWeight ψ` is odd. -/
def oddMaxWeightSatCNF (ψ : WeightedCNF) : Bool :=
  decide (maxSatWeight ψ % 2 = 1)

/-- Semantic characterization of `isSatCNF`: `isSatCNF φ = true ↔ ∃ ρ, evalCNF ρ φ = true`. -/
theorem isSatCNF_eq_true_iff (φ : CNF) :
    isSatCNF φ = true ↔ ∃ ρ : ℕ → Bool, evalCNF ρ φ = true := by
  unfold isSatCNF
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w, _, hw⟩
    exact ⟨wordAssign w, hw⟩
  · rintro ⟨ρ, hρ⟩
    let w : Word := (List.range (maxVarCNF φ)).map ρ
    have hwLen : w.length = maxVarCNF φ := by simp [w]
    have hwMem : w ∈ bitHistoriesOfLen (maxVarCNF φ) :=
      (mem_bitHistoriesOfLen (maxVarCNF φ) w).mpr hwLen
    refine ⟨w, hwMem, ?_⟩
    rw [evalCNF_congr (ρ₂ := ρ) (fun v hv => by simp [wordAssign, w, List.getD, hv])]
    exact hρ

/-- `satClauseCount ρ φ ≤ maxSatClauses φ` for every truth assignment `ρ`. -/
theorem satClauseCount_le_maxSatClauses (ρ : ℕ → Bool) (φ : CNF) :
    satClauseCount ρ φ ≤ maxSatClauses φ := by
  let w : Word := (List.range (maxVarCNF φ)).map ρ
  have hwMem : w ∈ bitHistoriesOfLen (maxVarCNF φ) :=
    (mem_bitHistoriesOfLen (maxVarCNF φ) w).mpr (by simp [w])
  have heq : satClauseCount (wordAssign w) φ = satClauseCount ρ φ :=
    satClauseCount_congr (fun v hv => by simp [wordAssign, w, List.getD, hv])
  rw [← heq]
  exact le_listMaxNat (fun w => satClauseCount (wordAssign w) φ) hwMem

/-- `maxSatClauses φ` is attained by some finite assignment word `w` of length `maxVarCNF φ`. -/
theorem exists_word_maxSatClauses (φ : CNF) :
    ∃ w : Word, w.length = maxVarCNF φ ∧ satClauseCount (wordAssign w) φ = maxSatClauses φ := by
  obtain ⟨w, hwMem, hwEq⟩ :=
    exists_mem_listMaxNat (fun w => satClauseCount (wordAssign w) φ)
      (bitHistoriesOfLen_ne_nil (maxVarCNF φ))
  exact ⟨w, (mem_bitHistoriesOfLen _ _).mp hwMem, hwEq⟩

/-- Threshold characterization of `maxSatClauses`:
`k ≤ maxSatClauses φ ↔ ∃ ρ, k ≤ satClauseCount ρ φ`. -/
theorem le_maxSatClauses_iff (φ : CNF) (k : ℕ) :
    k ≤ maxSatClauses φ ↔ ∃ ρ : ℕ → Bool, k ≤ satClauseCount ρ φ := by
  constructor
  · intro hk
    obtain ⟨w, _, hw⟩ := exists_word_maxSatClauses φ
    exact ⟨wordAssign w, by omega⟩
  · rintro ⟨ρ, hρ⟩
    exact le_trans hρ (satClauseCount_le_maxSatClauses ρ φ)

/-- Upper bound `maxSatClauses φ ≤ φ.length`. -/
theorem maxSatClauses_le_length (φ : CNF) : maxSatClauses φ ≤ φ.length := by
  obtain ⟨w, _, hw⟩ := exists_word_maxSatClauses φ
  rw [← hw]
  simpa [satClauseCount] using List.count_le_length (a := true) (l := φ.map (evalClause (wordAssign w)))

/-- `satWeight ρ ψ ≤ maxSatWeight ψ` for every truth assignment `ρ`. -/
theorem satWeight_le_maxSatWeight (ρ : ℕ → Bool) (ψ : WeightedCNF) :
    satWeight ρ ψ ≤ maxSatWeight ψ := by
  let w : Word := (List.range (maxVarWeightedCNF ψ)).map ρ
  have hwMem : w ∈ bitHistoriesOfLen (maxVarWeightedCNF ψ) :=
    (mem_bitHistoriesOfLen (maxVarWeightedCNF ψ) w).mpr (by simp [w])
  have heq : satWeight (wordAssign w) ψ = satWeight ρ ψ :=
    satWeight_congr (fun v hv => by simp [wordAssign, w, List.getD, hv])
  rw [← heq]
  exact le_listMaxNat (fun w => satWeight (wordAssign w) ψ) hwMem

/-- `maxSatWeight ψ` is attained by some finite assignment word `w` of length `maxVarWeightedCNF ψ`. -/
theorem exists_word_maxSatWeight (ψ : WeightedCNF) :
    ∃ w : Word, w.length = maxVarWeightedCNF ψ ∧ satWeight (wordAssign w) ψ = maxSatWeight ψ := by
  obtain ⟨w, hwMem, hwEq⟩ :=
    exists_mem_listMaxNat (fun w => satWeight (wordAssign w) ψ)
      (bitHistoriesOfLen_ne_nil (maxVarWeightedCNF ψ))
  exact ⟨w, (mem_bitHistoriesOfLen _ _).mp hwMem, hwEq⟩

/-- Threshold characterization of `maxSatWeight`. -/
theorem le_maxSatWeight_iff (ψ : WeightedCNF) (k : ℕ) :
    k ≤ maxSatWeight ψ ↔ ∃ ρ : ℕ → Bool, k ≤ satWeight ρ ψ := by
  constructor
  · intro hk
    obtain ⟨w, _, hw⟩ := exists_word_maxSatWeight ψ
    exact ⟨wordAssign w, by omega⟩
  · rintro ⟨ρ, hρ⟩
    exact le_trans hρ (satWeight_le_maxSatWeight ρ ψ)

/-- Upper bound `maxSatWeight ψ ≤ totalWeight ψ`. -/
theorem maxSatWeight_le_totalWeight (ψ : WeightedCNF) : maxSatWeight ψ ≤ totalWeight ψ := by
  obtain ⟨w, hwLen, hw⟩ := exists_word_maxSatWeight ψ
  rw [← hw]
  clear hwLen hw
  induction ψ with
  | nil => simp [satWeight, totalWeight]
  | cons wc t ih =>
    simp only [satWeight, totalWeight, List.map_cons, List.sum_cons] at ih ⊢
    cases evalClause (wordAssign w) wc.2 <;> simp <;> omega

/-! ### Canonical `Val` Codecs for CNF and Weighted CNF Formulas -/

/-- Encode a literal `(pol, v)` as `Val.pair (.bit pol) (natToVal v)`. -/
def litToVal (l : Lit) : Val :=
  .pair (.bit l.1) (natToVal l.2)

/-- Decode a literal from `Val`. -/
def valToLit (v : Val) : Lit :=
  (v.fst.toBool, valToNat v.snd)

/-- Round-trip identity `valToLit (litToVal l) = l`. -/
@[simp] theorem valToLit_litToVal (l : Lit) : valToLit (litToVal l) = l := by
  cases l; simp [valToLit, litToVal]

/-- Encode a clause as a `Val`-list of encoded literals. -/
def clauseToVal (cl : Clause) : Val :=
  listToVal (cl.map litToVal)

/-- Decode a clause from `Val`. -/
def valToClause (v : Val) : Clause :=
  (valToList v).map valToLit

/-- Round-trip identity `valToClause (clauseToVal cl) = cl`. -/
@[simp] theorem valToClause_clauseToVal (cl : Clause) : valToClause (clauseToVal cl) = cl := by
  simp [valToClause, clauseToVal, List.map_map, Function.comp_def]

/-- Encode a CNF formula as a `Val`-list of encoded clauses. -/
def cnfToVal (φ : CNF) : Val :=
  listToVal (φ.map clauseToVal)

/-- Decode a CNF formula from `Val`. -/
def valToCNF (v : Val) : CNF :=
  (valToList v).map valToClause

/-- Round-trip identity `valToCNF (cnfToVal φ) = φ`. -/
@[simp] theorem valToCNF_cnfToVal (φ : CNF) : valToCNF (cnfToVal φ) = φ := by
  simp [valToCNF, cnfToVal, List.map_map, Function.comp_def]

/-- Encode a weighted clause `(w, cl)` as `Val.pair (natToVal w) (clauseToVal cl)`. -/
def weightedClauseToVal (wc : WeightedClause) : Val :=
  .pair (natToVal wc.1) (clauseToVal wc.2)

/-- Decode a weighted clause from `Val`. -/
def valToWeightedClause (v : Val) : WeightedClause :=
  (valToNat v.fst, valToClause v.snd)

/-- Round-trip identity `valToWeightedClause (weightedClauseToVal wc) = wc`. -/
@[simp] theorem valToWeightedClause_weightedClauseToVal (wc : WeightedClause) :
    valToWeightedClause (weightedClauseToVal wc) = wc := by
  cases wc; simp [valToWeightedClause, weightedClauseToVal]

/-- Encode a weighted CNF formula as a `Val`-list of encoded weighted clauses. -/
def weightedCNFToVal (ψ : WeightedCNF) : Val :=
  listToVal (ψ.map weightedClauseToVal)

/-- Decode a weighted CNF formula from `Val`. -/
def valToWeightedCNF (v : Val) : WeightedCNF :=
  (valToList v).map valToWeightedClause

/-- Round-trip identity `valToWeightedCNF (weightedCNFToVal ψ) = ψ`. -/
@[simp] theorem valToWeightedCNF_weightedCNFToVal (ψ : WeightedCNF) :
    valToWeightedCNF (weightedCNFToVal ψ) = ψ := by
  simp [valToWeightedCNF, weightedCNFToVal, List.map_map, Function.comp_def]

/-- Helper: every variable in `valToClause v` is strictly smaller than `v.size`. -/
theorem maxVarClause_valToClause_le (v : Val) : maxVarClause (valToClause v) ≤ v.size := by
  induction v with
  | nil => simp [valToClause, valToList, maxVarClause, Val.size]
  | bit b => simp [valToClause, valToList, maxVarClause, Val.size]
  | pair h t ihh iht =>
    simp only [valToClause, valToList, List.map_cons, valToLit, maxVarClause, Val.size]
    have hvn : valToNat h.snd < h.snd.size := valToNat_lt_size h.snd
    have hsnd : h.snd.size ≤ h.size := h.snd_size_le
    simp only [valToClause] at iht
    omega

/-- Helper: every variable in `valToCNF v` is strictly smaller than `v.size` (so `≤ v.size`). -/
theorem maxVarCNF_valToCNF_le (v : Val) : maxVarCNF (valToCNF v) ≤ v.size := by
  induction v with
  | nil => simp [valToCNF, valToList, maxVarCNF, Val.size]
  | bit b => simp [valToCNF, valToList, maxVarCNF, Val.size]
  | pair h t ihh iht =>
    simp only [valToCNF, valToList, List.map_cons, maxVarCNF, Val.size]
    have h1 := maxVarClause_valToClause_le h
    simp only [valToCNF] at iht
    omega

/-- Helper: `maxVarWeightedCNF (valToWeightedCNF v) ≤ v.size`. -/
theorem maxVarWeightedCNF_valToWeightedCNF_le (v : Val) :
    maxVarWeightedCNF (valToWeightedCNF v) ≤ v.size := by
  induction v with
  | nil => simp [maxVarWeightedCNF, valToWeightedCNF, valToList, maxVarCNF, Val.size]
  | bit b => simp [maxVarWeightedCNF, valToWeightedCNF, valToList, maxVarCNF, Val.size]
  | pair h t ihh iht =>
    simp only [maxVarWeightedCNF, valToWeightedCNF, valToList, List.map_cons, valToWeightedClause,
      maxVarCNF, Val.size]
    have h1 := maxVarClause_valToClause_le h.snd
    have h2 := h.snd_size_le
    simp only [maxVarWeightedCNF, valToWeightedCNF] at iht
    omega

/-- Helper: `totalWeight (valToWeightedCNF v) ≤ v.size`. -/
theorem totalWeight_valToWeightedCNF_le (v : Val) :
    totalWeight (valToWeightedCNF v) ≤ v.size := by
  induction v with
  | nil => simp [totalWeight, valToWeightedCNF, valToList, Val.size]
  | bit b => simp [totalWeight, valToWeightedCNF, valToList, Val.size]
  | pair h t ihh iht =>
    simp only [totalWeight, valToWeightedCNF, valToList, List.map_cons, valToWeightedClause,
      List.sum_cons, Val.size]
    have h1 : valToNat h.fst < h.fst.size := valToNat_lt_size h.fst
    have h2 : h.fst.size ≤ h.size := h.fst_size_le
    simp only [totalWeight, valToWeightedCNF] at iht
    omega

/-- Concrete `CNF-SAT` language on `Val`. -/
def cnfSatLang (x : Val) : Bool :=
  isSatCNF (valToCNF x)

/-- Concrete `ODD-MAX-SAT` language on `Val`. -/
def oddMaxSatLang (x : Val) : Bool :=
  oddMaxSatCNF (valToCNF x)

/-- Concrete `MAX-WEIGHT-ODD-SAT` language on `Val`. -/
def maxWeightOddSatLang (x : Val) : Bool :=
  oddMaxWeightSatCNF (valToWeightedCNF x)

/-! ### `PolyClocked` CNF Evaluators and Unconditional `Θ₂^P` Membership -/

/-- `PolyClocked` literal evaluator: maps `(litVal, assignWordVal)` to
`Val.bit (evalLit (wordAssign (valToWord assignWordVal)) (valToLit litVal))`. -/
def evalLitProg : PolyClocked :=
  let pol := PolyClocked.comp PolyClocked.fst PolyClocked.fst
  let varIdx := PolyClocked.comp PolyClocked.listLenUnary
    (PolyClocked.comp PolyClocked.snd PolyClocked.fst)
  let normW := PolyClocked.comp normalizeWordProg PolyClocked.snd
  let bitVal := PolyClocked.comp PolyClocked.listNth (PolyClocked.mkPair varIdx normW)
  PolyClocked.cond pol
    (PolyClocked.cond bitVal (PolyClocked.const (.bit true)) (PolyClocked.const (.bit false)))
    (PolyClocked.notB bitVal)

/-- Exact evaluation lemma for `evalLitProg`. -/
theorem evalLitProg_eval (l w : Val) :
    evalLitProg.eval (.pair l w) =
      .bit (evalLit (wordAssign (valToWord w)) (valToLit l)) := by
  have hnth : (PolyClocked.listNth.eval
      (.pair (natToVal (valToNat l.snd)) (wordToVal (valToWord w)))).toBool =
      wordAssign (valToWord w) (valToNat l.snd) := by
    have h1 : PolyClocked.listNth.eval
        (.pair (natToVal (valToNat l.snd)) (wordToVal (valToWord w))) =
        ((valToWord w).map Val.bit).getD (valToNat l.snd) .nil :=
      PolyClocked.listNth_eval (valToNat l.snd) ((valToWord w).map Val.bit)
    rw [h1]
    simp only [wordAssign, List.getD]
    by_cases hlt : valToNat l.snd < (valToWord w).length
    · simp [List.getElem?_map, List.getElem?_eq_getElem hlt]
    · have hge : (valToWord w).length ≤ valToNat l.snd := by omega
      simp [List.getElem?_eq_none hge, Val.toBool]
  simp only [evalLitProg, PolyClocked.cond_eval, PolyClocked.comp_eval,
    PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.listLenUnary_eval,
    normalizeWordProg_eval, PolyClocked.mkPair_eval, PolyClocked.const_eval,
    PolyClocked.notB_eval, Val.fst_pair, Val.snd_pair, valToList_length, hnth]
  by_cases hp : l.fst.toBool = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
    simp only [evalLit, valToLit, hp, ↓reduceIte]
    by_cases hb : wordAssign (valToWord w) (valToNat l.snd) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), hb]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb), Bool.eq_false_iff.mpr hb]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
    simp only [evalLit, valToLit, Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]

/-- `PolyClocked` clause evaluator: maps `(clauseVal, assignWordVal)` to
`Val.bit (evalClause (wordAssign (valToWord assignWordVal)) (valToClause clauseVal))`. -/
def evalClauseProg : PolyClocked :=
  (PolyClocked.listAny evalLitProg).ofEq
    (fun p => .bit (evalClause (wordAssign (valToWord p.snd)) (valToClause p.fst))) (fun p => by
      simp only [PolyClocked.listAny, PolyClocked.ofEq_eval, evalClause, valToClause, List.any_map]
      congr 1; congr 1
      funext l
      simp [Function.comp_apply, evalLitProg_eval])

/-- Exact evaluation lemma for `evalClauseProg`. -/
@[simp] theorem evalClauseProg_eval (p : Val) :
    evalClauseProg.eval p =
      .bit (evalClause (wordAssign (valToWord p.snd)) (valToClause p.fst)) := rfl

/-- `PolyClocked` satisfied-clause counter: maps `(cnfVal, assignWordVal)` to
`natToVal (satClauseCount (wordAssign (valToWord assignWordVal)) (valToCNF cnfVal))`. -/
def satClauseCountProg : PolyClocked :=
  (PolyClocked.comp PolyClocked.natCountTrue (PolyClocked.listMap evalClauseProg)).ofEq
    (fun p => natToVal (satClauseCount (wordAssign (valToWord p.snd)) (valToCNF p.fst)))
    (fun p => by
      simp only [PolyClocked.comp_eval, poly_listMap_eval, PolyClocked.natCountTrue,
        PolyClocked.ofEq_eval, satClauseCount, valToCNF, valToWord, valToList_listToVal,
        List.map_map]
      congr 1; congr 1
      apply List.map_congr_left
      intro cl _
      simp only [Function.comp_apply, evalClauseProg_eval, Val.fst_pair, Val.snd_pair,
        Val.toBool_bit]
      rfl)

/-- Exact evaluation lemma for `satClauseCountProg`. -/
@[simp] theorem satClauseCountProg_eval (p : Val) :
    satClauseCountProg.eval p =
      natToVal (satClauseCount (wordAssign (valToWord p.snd)) (valToCNF p.fst)) := rfl

/-- `PolyClocked` satisfied-weight accumulator: maps `(wcnfVal, assignWordVal)` to
`natToVal (satWeight (wordAssign (valToWord assignWordVal)) (valToWeightedCNF wcnfVal))`. -/
def satWeightProg : PolyClocked :=
  let wHead := PolyClocked.comp PolyClocked.fst PolyClocked.fst
  let clHead := PolyClocked.comp PolyClocked.snd PolyClocked.fst
  let satBit := PolyClocked.comp evalClauseProg (PolyClocked.mkPair clHead PolyClocked.foldEnv)
  let addTerm := PolyClocked.cond satBit wHead (PolyClocked.const .nil)
  let nextAcc := PolyClocked.comp PolyClocked.natAdd (PolyClocked.mkPair PolyClocked.foldAcc addTerm)
  let raw := PolyClocked.of_fold (PolyClocked.const .nil) nextAcc 4 1 (fun inp pref hpref => by
    have hrec : ∀ (l : List Val) (acc : ℕ),
        l.foldl (fun a h => nextAcc.eval (.pair h (.pair a inp.snd))) (natToVal acc) =
          natToVal (acc + satWeight (wordAssign (valToWord inp.snd)) (l.map valToWeightedClause)) := by
      intro l; induction l with
      | nil => intro acc; simp [satWeight]
      | cons h t ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, satWeight, List.map_cons, List.sum_cons]
        have hs : nextAcc.eval (.pair h (.pair (natToVal acc) inp.snd)) =
            natToVal (acc + if evalClause (wordAssign (valToWord inp.snd)) (valToClause h.snd)
              then valToNat h.fst else 0) := by
          simp only [nextAcc, addTerm, satBit, wHead, clHead, PolyClocked.comp_eval,
            PolyClocked.natAdd, PolyClocked.ofEq_eval, PolyClocked.mkPair_eval,
            PolyClocked.foldAcc_eval, PolyClocked.foldEnv_eval, PolyClocked.cond_eval,
            PolyClocked.const_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
            evalClauseProg_eval, Val.fst_pair, Val.snd_pair, Val.toBool_bit, valToNat_natToVal]
          cases evalClause (wordAssign (valToWord inp.snd)) (valToClause h.snd) <;>
            simp [valToNat]
        rw [hs, ih]
        congr 1
        simp only [satWeight, valToWeightedClause]
        by_cases hc : evalClause (wordAssign (valToWord inp.snd)) (valToClause h.snd) = true <;>
          simp [hc, Nat.add_assoc]
    have h0 : (PolyClocked.const .nil).eval inp.snd = natToVal 0 := rfl
    rw [h0, hrec pref 0, Nat.zero_add, natToVal_size]
    have hle : satWeight (wordAssign (valToWord inp.snd)) (pref.map valToWeightedClause) ≤
        totalWeight (valToWeightedCNF inp.fst) := by
      have hsub : ∀ l : List Val,
          satWeight (wordAssign (valToWord inp.snd)) (l.map valToWeightedClause) ≤
            (l.map (fun h => valToNat h.fst)).sum := by
        intro l; induction l with
        | nil => simp [satWeight]
        | cons h t iht =>
          simp only [List.map_cons, satWeight, List.sum_cons, valToWeightedClause] at iht ⊢
          by_cases hc : evalClause (wordAssign (valToWord inp.snd)) (valToClause h.snd) = true <;>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] <;> omega
      have hprefSum : (pref.map (fun h => valToNat h.fst)).sum ≤
          ((valToList inp.fst).map (fun h => valToNat h.fst)).sum := by
        rcases hpref with ⟨suf, hsuf⟩
        rw [← hsuf, List.map_append, List.sum_append]
        omega
      have htot : ((valToList inp.fst).map (fun h => valToNat h.fst)).sum =
          totalWeight (valToWeightedCNF inp.fst) := by
        unfold totalWeight valToWeightedCNF
        rw [List.map_map]; rfl
      exact le_trans (hsub pref) (htot ▸ hprefSum)
    have htotLe := totalWeight_valToWeightedCNF_le inp.fst
    have hf1 := inp.fst_size_le
    simp only [pow_one]; omega)
  raw.ofEq (fun p => natToVal (satWeight (wordAssign (valToWord p.snd)) (valToWeightedCNF p.fst)))
    (fun p => by
      simp only [raw, PolyClocked.of_fold, PolyClocked.const_eval]
      rw [PolyClocked.foldVal_eq_foldl]
      have hrec : ∀ (l : List Val) (acc : ℕ),
          l.foldl (fun a h => nextAcc.eval (.pair h (.pair a p.snd))) (natToVal acc) =
            natToVal (acc + satWeight (wordAssign (valToWord p.snd)) (l.map valToWeightedClause)) := by
        intro l; induction l with
        | nil => intro acc; simp [satWeight]
        | cons h t ih =>
          intro acc
          simp only [List.foldl_cons, List.map_cons, satWeight, List.sum_cons]
          have hs : nextAcc.eval (.pair h (.pair (natToVal acc) p.snd)) =
              natToVal (acc + if evalClause (wordAssign (valToWord p.snd)) (valToClause h.snd)
                then valToNat h.fst else 0) := by
            simp only [nextAcc, addTerm, satBit, wHead, clHead, PolyClocked.comp_eval,
              PolyClocked.natAdd, PolyClocked.ofEq_eval, PolyClocked.mkPair_eval,
              PolyClocked.foldAcc_eval, PolyClocked.foldEnv_eval, PolyClocked.cond_eval,
              PolyClocked.const_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
              evalClauseProg_eval, Val.fst_pair, Val.snd_pair, Val.toBool_bit, valToNat_natToVal]
            cases evalClause (wordAssign (valToWord p.snd)) (valToClause h.snd) <;>
              simp [valToNat]
          rw [hs, ih]
          congr 1
          simp only [satWeight, valToWeightedClause]
          by_cases hc : evalClause (wordAssign (valToWord p.snd)) (valToClause h.snd) = true <;>
            simp [hc, Nat.add_assoc]
      change (valToList p.fst).foldl (fun a h => nextAcc.eval (.pair h (.pair a p.snd)))
        (natToVal 0) = _
      rw [hrec (valToList p.fst) 0, Nat.zero_add]
      rfl)

/-- Exact evaluation lemma for `satWeightProg`. -/
@[simp] theorem satWeightProg_eval (p : Val) :
    satWeightProg.eval p =
      natToVal (satWeight (wordAssign (valToWord p.snd)) (valToWeightedCNF p.fst)) := rfl

/-- `PolyClocked` total-weight evaluator for weighted CNF formulas. -/
def totalWeightProg : PolyClocked :=
  let nextAcc := PolyClocked.comp PolyClocked.natAdd
    (PolyClocked.mkPair PolyClocked.foldAcc (PolyClocked.comp PolyClocked.fst PolyClocked.fst))
  let raw := PolyClocked.of_fold (PolyClocked.const .nil) nextAcc 4 1 (fun inp pref hpref => by
    have hrec : ∀ (l : List Val) (acc : ℕ),
        l.foldl (fun a h => nextAcc.eval (.pair h (.pair a inp.snd))) (natToVal acc) =
          natToVal (acc + (l.map (fun h => valToNat h.fst)).sum) := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons h t ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hs : nextAcc.eval (.pair h (.pair (natToVal acc) inp.snd)) =
            natToVal (acc + valToNat h.fst) := by
          simp [nextAcc, PolyClocked.natAdd]
        rw [hs, ih]
        congr 1; omega
    have h0 : (PolyClocked.const .nil).eval inp.snd = natToVal 0 := rfl
    rw [h0, hrec pref 0, Nat.zero_add, natToVal_size]
    have hprefSum : (pref.map (fun h => valToNat h.fst)).sum ≤
        totalWeight (valToWeightedCNF inp.fst) := by
      rcases hpref with ⟨suf, hsuf⟩
      have h1 : (pref.map (fun h => valToNat h.fst)).sum ≤
          ((valToList inp.fst).map (fun h => valToNat h.fst)).sum := by
        rw [← hsuf, List.map_append, List.sum_append]; omega
      have htot : ((valToList inp.fst).map (fun h => valToNat h.fst)).sum =
          totalWeight (valToWeightedCNF inp.fst) := by
        unfold totalWeight valToWeightedCNF
        rw [List.map_map]; rfl
      rw [← htot]; exact h1
    have htotLe := totalWeight_valToWeightedCNF_le inp.fst
    have hf1 := inp.fst_size_le
    simp only [pow_one]; omega)
  (PolyClocked.comp raw (PolyClocked.mkPair PolyClocked.id (PolyClocked.const .nil))).ofEq
    (fun x => natToVal (totalWeight (valToWeightedCNF x))) (fun x => by
      simp only [PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.id_eval,
        PolyClocked.const_eval, raw, PolyClocked.of_fold, Val.fst_pair, Val.snd_pair]
      rw [PolyClocked.foldVal_eq_foldl]
      have hrec : ∀ (l : List Val) (acc : ℕ),
          l.foldl (fun a h => nextAcc.eval (.pair h (.pair a .nil))) (natToVal acc) =
            natToVal (acc + (l.map (fun h => valToNat h.fst)).sum) := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons h t ih =>
          intro acc
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          have hs : nextAcc.eval (.pair h (.pair (natToVal acc) .nil)) =
              natToVal (acc + valToNat h.fst) := by
            simp [nextAcc, PolyClocked.natAdd]
          rw [hs, ih]
          congr 1; omega
      change (valToList x).foldl (fun a h => nextAcc.eval (.pair h (.pair a .nil)))
        (natToVal 0) = _
      rw [hrec (valToList x) 0, Nat.zero_add]
      congr 1
      unfold totalWeight valToWeightedCNF
      rw [List.map_map]; rfl)

/-- Exact evaluation lemma for `totalWeightProg`. -/
@[simp] theorem totalWeightProg_eval (x : Val) :
    totalWeightProg.eval x = natToVal (totalWeight (valToWeightedCNF x)) := rfl

/-- Helper: every clause in `φ` has `maxVarClause cl ≤ maxVarCNF φ`. -/
theorem maxVarClause_le_maxVarCNF {φ : CNF} {cl : Clause} (hcl : cl ∈ φ) :
    maxVarClause cl ≤ maxVarCNF φ := by
  induction φ with
  | nil => simp at hcl
  | cons h t ih =>
    rcases List.mem_cons.mp hcl with rfl | ht
    · simp [maxVarCNF]
    · exact le_trans (ih ht) (by simp [maxVarCNF])

/-- Helper: every literal in `cl` has `l.2 < maxVarClause cl`. -/
theorem lit_var_lt_maxVarClause {cl : Clause} {l : Lit} (hl : l ∈ cl) :
    l.2 < maxVarClause cl := by
  induction cl with
  | nil => simp at hl
  | cons h t ih =>
    rcases List.mem_cons.mp hl with rfl | ht
    · rcases l with ⟨pol, v⟩; simp [maxVarClause]
    · rcases h with ⟨pol, v⟩
      exact lt_of_lt_of_le (ih ht) (by simp [maxVarClause])

/-- `CNF-SAT` lies in `InNP` with a concrete `PolyClocked` verifier. -/
theorem inNP_cnfSatLang : InNP cnfSatLang := by
  let ver := PolyClocked.listAll evalClauseProg
  refine ⟨⟨ver, 3, 1⟩, fun x => ?_⟩
  rw [cnfSatLang, isSatCNF_eq_true_iff]
  simp only [NPVerifier.accepts, ver, PolyClocked.evalBool, poly_listAll_eval, Val.fst_pair,
    Val.snd_pair, Val.toBool_bit, List.all_eq_true]
  constructor
  · rintro ⟨ρ, hρ⟩
    let w : Word := (List.range (maxVarCNF (valToCNF x))).map ρ
    refine ⟨wordToVal w, ?_, ?_⟩
    · have h1 := Wagner87ParallelQueryAndTheta2Core.wordToVal_size w
      have h2 : w.length = maxVarCNF (valToCNF x) := by simp [w]
      have h3 := maxVarCNF_valToCNF_le x
      simp only [pow_one]; omega
    · intro cl hcl
      have hmem : valToClause cl ∈ valToCNF x := List.mem_map_of_mem hcl
      have hev : evalClause ρ (valToClause cl) = true := (List.all_eq_true.mp hρ) _ hmem
      simp only [evalClauseProg_eval, Val.fst_pair, Val.snd_pair, Val.toBool_bit,
        valToWord_wordToVal]
      have hcon : evalClause (wordAssign w) (valToClause cl) = evalClause ρ (valToClause cl) := by
        apply evalClause_congr
        intro v hv
        have hvMax : v < maxVarCNF (valToCNF x) :=
          lt_of_lt_of_le hv (maxVarClause_le_maxVarCNF hmem)
        simp [wordAssign, w, List.getD, hvMax]
      rw [hcon]; exact hev
  · rintro ⟨w, _, hacc⟩
    refine ⟨wordAssign (valToWord w), ?_⟩
    rw [evalCNF, List.all_eq_true]
    intro cl hcl
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hcl
    simpa [evalClauseProg_eval] using hacc v hv

/-- `MAX-SAT` threshold oracle `(φ, k) ↦ decide (k ≤ maxSatClauses φ)` lies in `InNP`. -/
def maxSatAtLeastLang : Val → Bool
  | .pair x kVal => decide (valToNat kVal ≤ maxSatClauses (valToCNF x))
  | _ => false

/-- `maxSatAtLeastLang` lies in `InNP`. -/
theorem inNP_maxSatAtLeastLang : InNP maxSatAtLeastLang := by
  let xArg := PolyClocked.comp PolyClocked.fst PolyClocked.fst
  let kArg := PolyClocked.comp PolyClocked.snd PolyClocked.fst
  let wArg := PolyClocked.snd
  let checkPair := PolyClocked.comp PolyClocked.isPair PolyClocked.fst
  let cnt := PolyClocked.comp satClauseCountProg (PolyClocked.mkPair xArg wArg)
  let checkGe := PolyClocked.comp PolyClocked.natLe (PolyClocked.mkPair kArg cnt)
  let ver := PolyClocked.andB checkPair checkGe
  refine ⟨⟨ver, 3, 1⟩, fun inp => ?_⟩
  cases inp with
  | nil => simp [maxSatAtLeastLang, NPVerifier.accepts, ver, checkPair, PolyClocked.evalBool, Val.isPair]
  | bit b => simp [maxSatAtLeastLang, NPVerifier.accepts, ver, checkPair, PolyClocked.evalBool, Val.isPair]
  | pair x kVal =>
    simp only [maxSatAtLeastLang, decide_eq_true_eq, le_maxSatClauses_iff, NPVerifier.accepts,
      ver, checkPair, checkGe, cnt, xArg, kArg, wArg, PolyClocked.evalBool, PolyClocked.andB_eval,
      PolyClocked.comp_eval, PolyClocked.isPair_eval, PolyClocked.natLe_eval,
      PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
      satClauseCountProg_eval, Val.fst_pair, Val.snd_pair, Val.isPair, Val.toBool_bit,
      valToNat_natToVal, Bool.true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨ρ, hρ⟩
      let w : Word := (List.range (maxVarCNF (valToCNF x))).map ρ
      refine ⟨wordToVal w, ?_, ?_⟩
      · have h1 := Wagner87ParallelQueryAndTheta2Core.wordToVal_size w
        have h2 : w.length = maxVarCNF (valToCNF x) := by simp [w]
        have h3 := maxVarCNF_valToCNF_le x
        simp only [Val.size, pow_one]; omega
      · rw [valToWord_wordToVal]
        have hcon : satClauseCount (wordAssign w) (valToCNF x) = satClauseCount ρ (valToCNF x) :=
          satClauseCount_congr (fun v hv => by simp [wordAssign, w, List.getD, hv])
        omega
    · rintro ⟨w, _, hle⟩
      exact ⟨wordAssign (valToWord w), hle⟩

/-- **Unconditional Membership of `ODD-MAX-SAT` in `OddMax(NP)` (`inOddMaxNP_oddMaxSatLang`).** -/
theorem inOddMaxNP_oddMaxSatLang : InOddMaxNP oddMaxSatLang := by
  refine ⟨maxSatAtLeastLang, inNP_maxSatAtLeastLang, PolyClocked.listLenUnary, fun x => ?_⟩
  simp only [oddMaxSatLang, oddMaxSatCNF, oddMax, PolyClocked.listLenUnary_eval,
    valToNat_natToVal, maxSatAtLeastLang]
  have hlen : (valToList x).length = (valToCNF x).length := by simp [valToCNF]
  rw [hlen]
  have hmt : maxTrue (fun k => decide (k ≤ maxSatClauses (valToCNF x))) (valToCNF x).length =
      maxSatClauses (valToCNF x) := by
    apply maxTrue_eq_of_antitone (maxSatClauses_le_length (valToCNF x))
    · intro k _ hk; exact decide_eq_true hk
    · intro k hk _; exact decide_eq_false (by omega)
  rw [hmt]

/-- **Unconditional Membership of `ODD-MAX-SAT` in `Θ₂^P` (`inPParallelNP_oddMaxSatLang`).** -/
theorem inPParallelNP_oddMaxSatLang : InPParallelNP oddMaxSatLang :=
  oddMaxNP_subset_parallel inOddMaxNP_oddMaxSatLang

/-- `MAX-WEIGHT-SAT` threshold oracle `(ψ, k) ↦ decide (k ≤ maxSatWeight ψ)` lies in `InNP`. -/
def maxWeightAtLeastLang : Val → Bool
  | .pair x kVal => decide (valToNat kVal ≤ maxSatWeight (valToWeightedCNF x))
  | _ => false

/-- `maxWeightAtLeastLang` lies in `InNP`. -/
theorem inNP_maxWeightAtLeastLang : InNP maxWeightAtLeastLang := by
  let xArg := PolyClocked.comp PolyClocked.fst PolyClocked.fst
  let kArg := PolyClocked.comp PolyClocked.snd PolyClocked.fst
  let wArg := PolyClocked.snd
  let checkPair := PolyClocked.comp PolyClocked.isPair PolyClocked.fst
  let wt := PolyClocked.comp satWeightProg (PolyClocked.mkPair xArg wArg)
  let checkGe := PolyClocked.comp PolyClocked.natLe (PolyClocked.mkPair kArg wt)
  let ver := PolyClocked.andB checkPair checkGe
  refine ⟨⟨ver, 3, 1⟩, fun inp => ?_⟩
  cases inp with
  | nil => simp [maxWeightAtLeastLang, NPVerifier.accepts, ver, checkPair, PolyClocked.evalBool, Val.isPair]
  | bit b => simp [maxWeightAtLeastLang, NPVerifier.accepts, ver, checkPair, PolyClocked.evalBool, Val.isPair]
  | pair x kVal =>
    simp only [maxWeightAtLeastLang, decide_eq_true_eq, le_maxSatWeight_iff, NPVerifier.accepts,
      ver, checkPair, checkGe, wt, xArg, kArg, wArg, PolyClocked.evalBool, PolyClocked.andB_eval,
      PolyClocked.comp_eval, PolyClocked.isPair_eval, PolyClocked.natLe_eval,
      PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
      satWeightProg_eval, Val.fst_pair, Val.snd_pair, Val.isPair, Val.toBool_bit,
      valToNat_natToVal, Bool.true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨ρ, hρ⟩
      let w : Word := (List.range (maxVarWeightedCNF (valToWeightedCNF x))).map ρ
      refine ⟨wordToVal w, ?_, ?_⟩
      · have h1 := Wagner87ParallelQueryAndTheta2Core.wordToVal_size w
        have h2 : w.length = maxVarWeightedCNF (valToWeightedCNF x) := by simp [w]
        have h3 := maxVarWeightedCNF_valToWeightedCNF_le x
        simp only [Val.size, pow_one]; omega
      · rw [valToWord_wordToVal]
        have hcon : satWeight (wordAssign w) (valToWeightedCNF x) =
            satWeight ρ (valToWeightedCNF x) :=
          satWeight_congr (fun v hv => by simp [wordAssign, w, List.getD, hv])
        omega
    · rintro ⟨w, _, hle⟩
      exact ⟨wordAssign (valToWord w), hle⟩

/-- **Unconditional Membership of `MAX-WEIGHT-ODD-SAT` in `OddMax(NP)` (`inOddMaxNP_maxWeightOddSatLang`).** -/
theorem inOddMaxNP_maxWeightOddSatLang : InOddMaxNP maxWeightOddSatLang := by
  refine ⟨maxWeightAtLeastLang, inNP_maxWeightAtLeastLang, totalWeightProg, fun x => ?_⟩
  simp only [maxWeightOddSatLang, oddMaxWeightSatCNF, oddMax, totalWeightProg_eval,
    valToNat_natToVal, maxWeightAtLeastLang]
  have hmt : maxTrue (fun k => decide (k ≤ maxSatWeight (valToWeightedCNF x)))
      (totalWeight (valToWeightedCNF x)) = maxSatWeight (valToWeightedCNF x) := by
    apply maxTrue_eq_of_antitone (maxSatWeight_le_totalWeight (valToWeightedCNF x))
    · intro k _ hk; exact decide_eq_true hk
    · intro k hk _; exact decide_eq_false (by omega)
  rw [hmt]

/-- **Unconditional Membership of `MAX-WEIGHT-ODD-SAT` in `Θ₂^P` (`inPParallelNP_maxWeightOddSatLang`).** -/
theorem inPParallelNP_maxWeightOddSatLang : InPParallelNP maxWeightOddSatLang :=
  oddMaxNP_subset_parallel inOddMaxNP_maxWeightOddSatLang

/-! ### Selector-Variable Gadget and Unconditional Parity-Count Reduction from `CNF-SAT` -/

/-- Shift a literal's variable index upward by `off`. -/
def shiftLit (off : ℕ) (l : Lit) : Lit :=
  (l.1, off + l.2)

/-- Shift all variable indices in a clause upward by `off`. -/
def shiftClause (off : ℕ) (cl : Clause) : Clause :=
  cl.map (shiftLit off)

/-- Shift all variable indices in a CNF formula upward by `off`. -/
def shiftCNF (off : ℕ) (φ : CNF) : CNF :=
  φ.map (shiftClause off)

/-- Selector-variable gadget for `φ` with fresh selector variable `s`:
`[[(true, s)]] ++ φ.map (fun cl => (false, s) :: cl)`.
When `s ≥ maxVarCNF φ`, `maxSatClauses (satGadgetAt s φ) = φ.length + if isSatCNF φ then 1 else 0`. -/
def satGadgetAt (s : ℕ) (φ : CNF) : CNF :=
  [[(true, s)]] ++ φ.map (fun cl => (false, s) :: cl)

/-- Canonical selector-variable gadget using `s = maxVarCNF φ`. -/
def satGadget (φ : CNF) : CNF :=
  satGadgetAt (maxVarCNF φ) φ

/-- Helper: `satClauseCount` distributes over list append. -/
theorem satClauseCount_append (ρ : ℕ → Bool) (φ₁ φ₂ : CNF) :
    satClauseCount ρ (φ₁ ++ φ₂) = satClauseCount ρ φ₁ + satClauseCount ρ φ₂ := by
  simp [satClauseCount, List.map_append, List.count_append]

/-- Helper: `satClauseCount` of a shifted formula shifts the assignment. -/
theorem satClauseCount_shiftCNF (ρ : ℕ → Bool) (off : ℕ) (φ : CNF) :
    satClauseCount ρ (shiftCNF off φ) = satClauseCount (fun v => ρ (off + v)) φ := by
  induction φ with
  | nil => rfl
  | cons cl t ih =>
    have hcl : evalClause ρ (shiftClause off cl) = evalClause (fun v => ρ (off + v)) cl := by
      induction cl with
      | nil => rfl
      | cons l lt ihc =>
        rcases l with ⟨pol, v⟩
        simp only [evalClause, shiftClause, List.map_cons, List.any_cons, shiftLit, evalLit]
        rw [← shiftClause, ← evalClause, ← evalClause, ihc]
    simp only [shiftCNF, satClauseCount, List.map_cons, List.count_cons, hcl] at ih ⊢
    rw [ih]

/-- Helper: `maxVarCNF (shiftCNF off φ) ≤ off + maxVarCNF φ`. -/
theorem maxVarCNF_shiftCNF_le (off : ℕ) (φ : CNF) :
    maxVarCNF (shiftCNF off φ) ≤ off + maxVarCNF φ := by
  induction φ with
  | nil => simp [shiftCNF, maxVarCNF]
  | cons cl t ih =>
    have hcl : maxVarClause (shiftClause off cl) ≤ off + maxVarClause cl := by
      induction cl with
      | nil => simp [shiftClause, maxVarClause]
      | cons l lt ihc =>
        rcases l with ⟨pol, v⟩
        simp only [shiftClause, List.map_cons, shiftLit, maxVarClause] at ihc ⊢
        omega
    simp only [shiftCNF, List.map_cons, maxVarCNF] at ih ⊢
    omega

/-- **Exact Selector-Variable Gadget Identity (`maxSatClauses_satGadgetAt`):**
for any CNF formula `φ` and fresh variable `s ≥ maxVarCNF φ`,
`maxSatClauses (satGadgetAt s φ) = φ.length + if isSatCNF φ then 1 else 0`. -/
theorem maxSatClauses_satGadgetAt {s : ℕ} {φ : CNF} (hs : maxVarCNF φ ≤ s) :
    maxSatClauses (satGadgetAt s φ) = φ.length + if isSatCNF φ then 1 else 0 := by
  have heval : ∀ ρ : ℕ → Bool,
      satClauseCount ρ (satGadgetAt s φ) =
        if ρ s then 1 + satClauseCount ρ φ else φ.length := by
    intro ρ
    cases hρs : ρ s with
    | false =>
      have hrest : satClauseCount ρ (φ.map (fun cl => (false, s) :: cl)) = φ.length := by
        clear hs
        induction φ with
        | nil => rfl
        | cons cl t ih =>
          have h1 : evalClause ρ ((false, s) :: cl) = true := by
            simp [evalClause, evalLit, hρs]
          simp only [satClauseCount, List.map_cons, List.count_cons, h1, beq_self_eq_true,
            ↓reduceIte, List.length_cons]
          simp only [satClauseCount] at ih
          omega
      have hunit : satClauseCount ρ [[(true, s)]] = 0 := by
        simp [satClauseCount, evalClause, evalLit, hρs]
      rw [satGadgetAt, satClauseCount_append, hunit, hrest]
      simp
    | true =>
      have hrest : satClauseCount ρ (φ.map (fun cl => (false, s) :: cl)) = satClauseCount ρ φ := by
        clear hs
        induction φ with
        | nil => rfl
        | cons cl t ih =>
          have h1 : evalClause ρ ((false, s) :: cl) = evalClause ρ cl := by
            simp [evalClause, evalLit, hρs]
          simp only [satClauseCount, List.map_cons, List.count_cons, h1]
          simp only [satClauseCount] at ih
          rw [ih]
      have hunit : satClauseCount ρ [[(true, s)]] = 1 := by
        simp [satClauseCount, evalClause, evalLit, hρs]
      rw [satGadgetAt, satClauseCount_append, hunit, hrest]
      simp
  apply le_antisymm
  · obtain ⟨w, _, hw⟩ := exists_word_maxSatClauses (satGadgetAt s φ)
    rw [← hw, heval (wordAssign w)]
    cases hsat : isSatCNF φ with
    | true =>
      have hle : satClauseCount (wordAssign w) φ ≤ φ.length :=
        le_trans (satClauseCount_le_maxSatClauses _ φ) (maxSatClauses_le_length φ)
      cases wordAssign w s with
      | false => simp
      | true => simp; omega
    | false =>
      have hlt : satClauseCount (wordAssign w) φ < φ.length := by
        have hle : satClauseCount (wordAssign w) φ ≤ φ.length :=
          le_trans (satClauseCount_le_maxSatClauses _ φ) (maxSatClauses_le_length φ)
        by_contra hge
        have heq : satClauseCount (wordAssign w) φ = φ.length := by omega
        have hev : evalCNF (wordAssign w) φ = true :=
          (evalCNF_eq_true_iff_satClauseCount _ _).mpr heq
        have htr : isSatCNF φ = true := (isSatCNF_eq_true_iff φ).mpr ⟨wordAssign w, hev⟩
        rw [htr] at hsat; exact Bool.noConfusion hsat
      cases wordAssign w s with
      | false => simp
      | true => simp; omega
  · cases hsat : isSatCNF φ with
    | false =>
      have h0 : satClauseCount (fun _ => false) (satGadgetAt s φ) = φ.length := by
        rw [heval]; simp
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [← h0]
      exact satClauseCount_le_maxSatClauses (fun _ => false) (satGadgetAt s φ)
    | true =>
      obtain ⟨ρ₀, hρ₀⟩ := (isSatCNF_eq_true_iff φ).mp hsat
      let ρ : ℕ → Bool := fun v => if v = s then true else ρ₀ v
      have hcnt : satClauseCount ρ φ = φ.length := by
        rw [satClauseCount_congr (ρ₂ := ρ₀) (fun v hv => by simp [ρ, show v ≠ s by omega])]
        exact (evalCNF_eq_true_iff_satClauseCount ρ₀ φ).mp hρ₀
      have h1 : satClauseCount ρ (satGadgetAt s φ) = φ.length + 1 := by
        have hρs : ρ s = true := by simp [ρ]
        rw [heval, hρs, hcnt]; simp [Nat.add_comm]
      simp only [↓reduceIte]
      rw [← h1]
      exact satClauseCount_le_maxSatClauses ρ (satGadgetAt s φ)

/-- Corollary for the canonical `satGadget φ`. -/
theorem maxSatClauses_satGadget (φ : CNF) :
    maxSatClauses (satGadget φ) = φ.length + if isSatCNF φ then 1 else 0 :=
  maxSatClauses_satGadgetAt le_rfl

/-- **Disjoint-Variable Additivity of `maxSatClauses` (`maxSatClauses_append_disjoint`):**
if `maxVarCNF φ₁ ≤ N`, then `maxSatClauses (φ₁ ++ shiftCNF N φ₂) = maxSatClauses φ₁ + maxSatClauses φ₂`. -/
theorem maxSatClauses_append_disjoint {N : ℕ} {φ₁ φ₂ : CNF} (h₁ : maxVarCNF φ₁ ≤ N) :
    maxSatClauses (φ₁ ++ shiftCNF N φ₂) = maxSatClauses φ₁ + maxSatClauses φ₂ := by
  apply le_antisymm
  · obtain ⟨w, _, hw⟩ := exists_word_maxSatClauses (φ₁ ++ shiftCNF N φ₂)
    rw [← hw, satClauseCount_append, satClauseCount_shiftCNF]
    exact Nat.add_le_add (satClauseCount_le_maxSatClauses _ φ₁)
      (satClauseCount_le_maxSatClauses _ φ₂)
  · obtain ⟨w₁, _, hw₁⟩ := exists_word_maxSatClauses φ₁
    obtain ⟨w₂, _, hw₂⟩ := exists_word_maxSatClauses φ₂
    let ρ : ℕ → Bool := fun v => if v < N then wordAssign w₁ v else wordAssign w₂ (v - N)
    have h1 : satClauseCount ρ φ₁ = maxSatClauses φ₁ := by
      rw [satClauseCount_congr (ρ₂ := wordAssign w₁) (fun v hv => by
        simp [ρ, show v < N by omega])]
      exact hw₁
    have h2 : satClauseCount ρ (shiftCNF N φ₂) = maxSatClauses φ₂ := by
      rw [satClauseCount_shiftCNF]
      have heq : (fun v => ρ (N + v)) = wordAssign w₂ := by
        funext v
        have hnot : ¬(N + v < N) := by omega
        simp [ρ, hnot]
      rw [heq]; exact hw₂
    have hsum : satClauseCount ρ (φ₁ ++ shiftCNF N φ₂) = maxSatClauses φ₁ + maxSatClauses φ₂ := by
      rw [satClauseCount_append, h1, h2]
    rw [← hsum]
    exact satClauseCount_le_maxSatClauses ρ (φ₁ ++ shiftCNF N φ₂)

/-- Prepending a tautology clause `[(true, 0), (false, 0)]` increases `maxSatClauses` by exactly `1`. -/
theorem maxSatClauses_tautology_cons (φ : CNF) :
    maxSatClauses ([(true, 0), (false, 0)] :: φ) = 1 + maxSatClauses φ := by
  have htaut : ∀ ρ : ℕ → Bool,
      satClauseCount ρ ([(true, 0), (false, 0)] :: φ) = 1 + satClauseCount ρ φ := by
    intro ρ
    cases h0 : ρ 0 <;> simp [satClauseCount, evalClause, evalLit, h0, Nat.add_comm]
  apply le_antisymm
  · obtain ⟨w, _, hw⟩ := exists_word_maxSatClauses _
    rw [← hw, htaut]
    have := satClauseCount_le_maxSatClauses (wordAssign w) φ; omega
  · obtain ⟨w, _, hw⟩ := exists_word_maxSatClauses φ
    have h1 := satClauseCount_le_maxSatClauses (wordAssign w) ([(true, 0), (false, 0)] :: φ)
    rw [htaut, hw] at h1
    exact h1

/-- Uniform-stride gadget packing of a list of CNF formulas `φs` with stride `S`:
block `i` places `satGadgetAt (S - 1) φ_i` shifted by `i * S`. -/
def packGadgetsRaw (S : ℕ) : ℕ → List CNF → CNF
  | _, [] => []
  | base, φ :: rest => shiftCNF base (satGadgetAt S φ) ++ packGadgetsRaw S (base + (S + 1)) rest

/-- Exact `maxSatClauses` of `packGadgetsRaw S base φs` whenever every `φ ∈ φs` satisfies
`maxVarCNF φ ≤ S`. -/
theorem maxSatClauses_packGadgetsRaw (S : ℕ) :
    ∀ (base : ℕ) (φs : List CNF), (∀ φ ∈ φs, maxVarCNF φ ≤ S) →
      maxSatClauses (packGadgetsRaw S base φs) =
        (φs.map List.length).sum + (φs.map isSatCNF).count true := by
  -- First prove for `base = 0` and relate arbitrary `base` via `shiftCNF`.
  have hshift_raw : ∀ (base : ℕ) (φs : List CNF),
      packGadgetsRaw S base φs = shiftCNF base (packGadgetsRaw S 0 φs) := by
    intro base φs
    induction φs generalizing base with
    | nil => rfl
    | cons φ rest ih =>
      simp only [packGadgetsRaw, shiftCNF, List.map_append]
      congr 1
      · simp only [List.map_map]
        apply List.map_congr_left; intro cl _
        simp only [Function.comp_apply, shiftClause, List.map_map]
        apply List.map_congr_left; intro l _
        rcases l with ⟨pol, v⟩; simp [shiftLit]
      · rw [ih (base + (S + 1)), ih (0 + (S + 1))]
        simp only [Nat.zero_add, shiftCNF, List.map_map]
        apply List.map_congr_left; intro cl _
        simp only [Function.comp_apply, shiftClause, List.map_map]
        apply List.map_congr_left; intro l _
        rcases l with ⟨pol, v⟩
        simp only [Function.comp_apply, shiftLit, Prod.mk.injEq, true_and]
        omega
  have hshift_max : ∀ (off : ℕ) (ψ : CNF), maxSatClauses (shiftCNF off ψ) = maxSatClauses ψ := by
    intro off ψ
    apply le_antisymm
    · obtain ⟨w, _, hw⟩ := exists_word_maxSatClauses (shiftCNF off ψ)
      rw [← hw, satClauseCount_shiftCNF]
      exact satClauseCount_le_maxSatClauses _ ψ
    · obtain ⟨w, _, hw⟩ := exists_word_maxSatClauses ψ
      let ρ : ℕ → Bool := fun v => wordAssign w (v - off)
      have heq : satClauseCount ρ (shiftCNF off ψ) = maxSatClauses ψ := by
        rw [satClauseCount_shiftCNF]
        have hf : (fun v => ρ (off + v)) = wordAssign w := by
          funext v; simp [ρ]
        rw [hf]; exact hw
      rw [← heq]
      exact satClauseCount_le_maxSatClauses ρ (shiftCNF off ψ)
  have hbase0 : ∀ (φs : List CNF), (∀ φ ∈ φs, maxVarCNF φ ≤ S) →
      maxSatClauses (packGadgetsRaw S 0 φs) =
        (φs.map List.length).sum + (φs.map isSatCNF).count true := by
    intro φs
    induction φs with
    | nil =>
      intro _; simp [packGadgetsRaw, maxSatClauses, maxVarCNF, bitHistoriesOfLen, listMaxNat,
        satClauseCount]
    | cons φ rest ih =>
      intro hS
      have hφ : maxVarCNF φ ≤ S := hS φ (List.mem_cons_self ..)
      have hgadVar : maxVarCNF (satGadgetAt S φ) ≤ S + 1 := by
        have hrestVar : maxVarCNF (φ.map (fun cl => (false, S) :: cl)) ≤ S + 1 := by
          clear hS ih
          induction φ with
          | nil => simp [maxVarCNF]
          | cons cl t iht =>
            simp only [maxVarCNF] at hφ
            have h1 : maxVarClause cl ≤ S := le_trans (le_max_left _ _) hφ
            have h2 := iht (le_trans (le_max_right _ _) hφ)
            simp only [List.map_cons, maxVarCNF, maxVarClause]
            omega
        have hunitVar : maxVarCNF [[(true, S)]] = S + 1 := by
          simp [maxVarCNF, maxVarClause]
        have happ : ∀ a b : CNF, maxVarCNF (a ++ b) = max (maxVarCNF a) (maxVarCNF b) := by
          intro a b; induction a with
          | nil => simp [maxVarCNF]
          | cons c t iha => simp [maxVarCNF, iha, Nat.max_assoc]
        rw [satGadgetAt, happ, hunitVar]
        exact Nat.max_le.mpr ⟨le_rfl, hrestVar⟩
      have h0 : shiftCNF 0 (satGadgetAt S φ) = satGadgetAt S φ := by
        have hzero : ∀ ψ : CNF, shiftCNF 0 ψ = ψ := by
          intro ψ; induction ψ with
          | nil => rfl
          | cons cl t ihψ =>
            rw [shiftCNF, List.map_cons, ← shiftCNF, ihψ]
            congr 1
            induction cl with
            | nil => rfl
            | cons l lt ihc =>
              rcases l with ⟨pol, v⟩
              rw [shiftClause, List.map_cons, ← shiftClause, ihc]
              simp [shiftLit]
        exact hzero _
      simp only [packGadgetsRaw, h0, Nat.zero_add, hshift_raw (S + 1) rest]
      rw [maxSatClauses_append_disjoint hgadVar, maxSatClauses_satGadgetAt hφ,
        ih (fun ψ hψ => hS ψ (List.mem_cons_of_mem φ hψ))]
      simp only [List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq]
      cases isSatCNF φ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  intro base φs hS
  rw [hshift_raw base φs, hshift_max base, hbase0 φs hS]

/-- Parity-padded uniform-stride gadget packing: prepends a tautology clause iff the total clause
count `(φs.map List.length).sum` is odd, so `oddMaxSatCNF` equals the parity of satisfiable formulas. -/
def packGadgetsParity (S : ℕ) (φs : List CNF) : CNF :=
  let raw := packGadgetsRaw S 0 φs
  if (φs.map List.length).sum % 2 = 1 then [(true, 0), (false, 0)] :: raw else raw

/-- Exact parity theorem for `packGadgetsParity`. -/
theorem oddMaxSatCNF_packGadgetsParity {S : ℕ} {φs : List CNF}
    (hS : ∀ φ ∈ φs, maxVarCNF φ ≤ S) :
    oddMaxSatCNF (packGadgetsParity S φs) = decide ((φs.map isSatCNF).count true % 2 = 1) := by
  unfold oddMaxSatCNF packGadgetsParity
  have hraw := maxSatClauses_packGadgetsRaw S 0 φs hS
  split_ifs with hodd
  · rw [maxSatClauses_tautology_cons, hraw]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  · rw [hraw]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega

/-- `PolyClocked` literal shifter: maps `(litVal, offVal)` to
`litToVal (shiftLit (valToNat offVal) (valToLit litVal))`. -/
def shiftLitProg : PolyClocked :=
  let pol := PolyClocked.cond (PolyClocked.comp PolyClocked.fst PolyClocked.fst)
    (PolyClocked.const (.bit true)) (PolyClocked.const (.bit false))
  let vArg := PolyClocked.comp PolyClocked.snd PolyClocked.fst
  let shifted := PolyClocked.comp PolyClocked.natAdd (PolyClocked.mkPair PolyClocked.snd vArg)
  (PolyClocked.mkPair pol shifted).ofEq
    (fun p => litToVal (shiftLit (valToNat p.snd) (valToLit p.fst))) (fun p => by
      simp only [pol, vArg, shifted, PolyClocked.mkPair_eval, PolyClocked.cond_eval,
        PolyClocked.comp_eval, PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.const_eval,
        PolyClocked.natAdd, PolyClocked.ofEq_eval, Val.fst_pair, Val.snd_pair, litToVal, shiftLit,
        valToLit]
      congr 1
      by_cases hp : p.fst.fst.toBool = true <;> simp [hp])

/-- Exact evaluation lemma for `shiftLitProg`. -/
@[simp] theorem shiftLitProg_eval (p : Val) :
    shiftLitProg.eval p = litToVal (shiftLit (valToNat p.snd) (valToLit p.fst)) := rfl

/-- `PolyClocked` clause shifter: maps `(clauseVal, offVal)` to
`clauseToVal (shiftClause (valToNat offVal) (valToClause clauseVal))`. -/
def shiftClauseProg : PolyClocked :=
  (PolyClocked.listMap shiftLitProg).ofEq
    (fun p => clauseToVal (shiftClause (valToNat p.snd) (valToClause p.fst))) (fun p => by
      simp only [poly_listMap_eval, clauseToVal, shiftClause, valToClause, List.map_map]
      rfl)

/-- Exact evaluation lemma for `shiftClauseProg`. -/
@[simp] theorem shiftClauseProg_eval (p : Val) :
    shiftClauseProg.eval p = clauseToVal (shiftClause (valToNat p.snd) (valToClause p.fst)) := rfl

/-- `PolyClocked` shifted selector-variable gadget builder:
maps `(cnfVal, (baseVal, sVal))` to
`cnfToVal (shiftCNF (valToNat baseVal) (satGadgetAt (valToNat sVal) (valToCNF cnfVal)))`. -/
def shiftedGadgetProg : PolyClocked :=
  let cnfArg := PolyClocked.fst
  let baseArg := PolyClocked.comp PolyClocked.fst PolyClocked.snd
  let sArg := PolyClocked.comp PolyClocked.snd PolyClocked.snd
  let selVar := PolyClocked.comp PolyClocked.natAdd (PolyClocked.mkPair baseArg sArg)
  let posLit := PolyClocked.mkPair (PolyClocked.const (.bit true)) selVar
  let negLit := PolyClocked.mkPair (PolyClocked.const (.bit false)) selVar
  let unitClause := PolyClocked.mkPair posLit (PolyClocked.const .nil)
  -- For each clause `cl` in `cnfArg`, map to `negLit :: shiftClause base cl`.
  let mapClause := PolyClocked.mkPair (PolyClocked.comp PolyClocked.snd PolyClocked.snd)
    (PolyClocked.comp shiftClauseProg (PolyClocked.mkPair PolyClocked.fst
      (PolyClocked.comp PolyClocked.fst PolyClocked.snd)))
  let restClauses := PolyClocked.comp (PolyClocked.listMap mapClause)
    (PolyClocked.mkPair cnfArg (PolyClocked.mkPair baseArg negLit))
  (PolyClocked.mkPair unitClause restClauses).ofEq
    (fun p => cnfToVal (shiftCNF (valToNat p.snd.fst)
      (satGadgetAt (valToNat p.snd.snd) (valToCNF p.fst)))) (fun p => by
      simp only [unitClause, restClauses, mapClause, posLit, negLit, selVar, cnfArg, baseArg, sArg,
        PolyClocked.mkPair_eval, PolyClocked.comp_eval, poly_listMap_eval, PolyClocked.fst_eval,
        PolyClocked.snd_eval, PolyClocked.const_eval, PolyClocked.natAdd, PolyClocked.ofEq_eval,
        Val.fst_pair, Val.snd_pair, cnfToVal, shiftCNF, satGadgetAt, valToCNF,
        List.singleton_append, List.map_map]
      congr 1; congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro cl _
      simp [shiftClauseProg_eval, clauseToVal, shiftClause, shiftLit, litToVal, listToVal])

/-- Exact evaluation lemma for `shiftedGadgetProg`. -/
@[simp] theorem shiftedGadgetProg_eval (p : Val) :
    shiftedGadgetProg.eval p =
      cnfToVal (shiftCNF (valToNat p.snd.fst)
        (satGadgetAt (valToNat p.snd.snd) (valToCNF p.fst))) := rfl

/-- Helper: size bound for `litToVal l`. -/
theorem litToVal_size (l : Lit) : (litToVal l).size = 2 * l.2 + 3 := by
  simp [litToVal, Val.size, natToVal_size]; omega

/-- Helper: size bound for `clauseToVal cl` when every literal has variable `< V`. -/
theorem clauseToVal_size_le (cl : Clause) (V : ℕ) (hV : ∀ l ∈ cl, l.2 ≤ V) :
    (clauseToVal cl).size ≤ cl.length * (2 * V + 4) + 1 := by
  induction cl with
  | nil => simp [clauseToVal, listToVal, Val.size]
  | cons l t ih =>
    have hl : l.2 ≤ V := hV l (List.mem_cons_self ..)
    have ht := ih (fun u hu => hV u (List.mem_cons_of_mem l hu))
    simp only [clauseToVal, List.map_cons, listToVal, Val.size, litToVal_size, List.length_cons] at ht ⊢
    have hmul : (t.length + 1) * (2 * V + 4) = t.length * (2 * V + 4) + (2 * V + 4) := by ring
    omega

/-- Helper: size bound for `cnfToVal φ` when every clause has length `≤ L` and variable `≤ V`. -/
theorem cnfToVal_size_le (φ : CNF) (L V : ℕ)
    (hL : ∀ cl ∈ φ, cl.length ≤ L) (hV : ∀ cl ∈ φ, ∀ l ∈ cl, l.2 ≤ V) :
    (cnfToVal φ).size ≤ φ.length * (L * (2 * V + 4) + 2) + 1 := by
  induction φ with
  | nil => simp [cnfToVal, listToVal, Val.size]
  | cons cl t ih =>
    have hclL : cl.length ≤ L := hL cl (List.mem_cons_self ..)
    have hclSz := clauseToVal_size_le cl V (hV cl (List.mem_cons_self ..))
    have hclLe : cl.length * (2 * V + 4) ≤ L * (2 * V + 4) := Nat.mul_le_mul_right _ hclL
    have ht := ih (fun c hc => hL c (List.mem_cons_of_mem cl hc))
      (fun c hc => hV c (List.mem_cons_of_mem cl hc))
    simp only [cnfToVal, List.map_cons, listToVal, Val.size, List.length_cons] at ht ⊢
    have hmul : (t.length + 1) * (L * (2 * V + 4) + 2) =
        t.length * (L * (2 * V + 4) + 2) + (L * (2 * V + 4) + 2) := by ring
    omega

/-- Evaluation simp lemma for `PolyClocked.listRevAppend` on `listToVal` inputs. -/
@[simp] theorem poly_listRevAppend_eval (xs ys : List Val) :
    PolyClocked.listRevAppend.eval (.pair (listToVal xs) (listToVal ys)) =
      listToVal (xs.reverse ++ ys) := by
  simp only [PolyClocked.listRevAppend, PolyClocked.of_fold, PolyClocked.id_eval,
    Val.fst_pair, Val.snd_pair]
  rw [PolyClocked.foldVal_eq_foldl, valToList_listToVal]
  have hrec : ∀ (l acc : List Val),
      l.foldl (fun a h => (PolyClocked.mkPair PolyClocked.fst PolyClocked.foldAcc).eval
        (.pair h (.pair a (listToVal ys)))) (listToVal acc) = listToVal (l.reverse ++ acc) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons h t ih =>
      intro acc
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (h :: acc)
  exact hrec xs ys

/-- `PolyClocked` parity-padded gadget packer: maps `xsVal = listToVal xs` to
`cnfToVal (packGadgetsParity xsVal.size (xs.map valToCNF))`. -/
def packGadgetsParityProg : PolyClocked :=
  -- Step 1: fold over `xsVal` with env `sVal = sizeUnary xsVal` and acc `(baseVal, totalClauses, revClauses)`.
  let sEnv := PolyClocked.foldEnv
  let baseA := PolyClocked.comp PolyClocked.fst PolyClocked.foldAcc
  let restA := PolyClocked.comp PolyClocked.snd PolyClocked.foldAcc
  let totA := PolyClocked.comp PolyClocked.fst restA
  let revA := PolyClocked.comp PolyClocked.snd restA
  let gad := PolyClocked.comp shiftedGadgetProg
    (PolyClocked.mkPair PolyClocked.fst (PolyClocked.mkPair baseA sEnv))
  let nextBase := PolyClocked.comp PolyClocked.natAdd
    (PolyClocked.mkPair baseA (PolyClocked.natSucc sEnv))
  let nextTot := PolyClocked.comp PolyClocked.natAdd
    (PolyClocked.mkPair totA (PolyClocked.comp PolyClocked.listLenUnary PolyClocked.fst))
  let nextRev := PolyClocked.comp PolyClocked.listRevAppend (PolyClocked.mkPair gad revA)
  let nextAcc := PolyClocked.mkPair nextBase (PolyClocked.mkPair nextTot nextRev)
  let initVal : Val := .pair .nil (.pair .nil .nil)
  let raw := PolyClocked.of_fold (PolyClocked.const initVal) nextAcc 64 5 (fun inp pref hpref => by
    -- Size bound: `base ≤ 2 N^2`, `tot ≤ N^2`, `rev` has `≤ 2 N^2` clauses each of length `≤ N + 1`
    -- with variables `≤ 2 N^2 + N`, so total size `≤ 64 * (inp.size + 1) ^ 5`.
    let S := valToNat inp.snd
    have hrec : ∀ (l : List Val) (base tot : ℕ) (revCl : CNF),
        l.foldl (fun acc h => nextAcc.eval (.pair h (.pair acc inp.snd)))
          (.pair (natToVal base) (.pair (natToVal tot) (cnfToVal revCl))) =
          .pair (natToVal (base + l.length * (S + 1)))
            (.pair (natToVal (tot + ((l.map valToCNF).map List.length).sum))
              (cnfToVal ((packGadgetsRaw S base (l.map valToCNF)).reverse ++ revCl))) := by
      intro l; induction l with
      | nil => intro base tot revCl; simp [packGadgetsRaw]
      | cons h t ih =>
        intro base tot revCl
        simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons,
          packGadgetsRaw, List.reverse_append, List.append_assoc]
        have hs : nextAcc.eval (.pair h (.pair (.pair (natToVal base)
            (.pair (natToVal tot) (cnfToVal revCl))) inp.snd)) =
            .pair (natToVal (base + (S + 1)))
              (.pair (natToVal (tot + (valToCNF h).length))
                (cnfToVal ((shiftCNF base (satGadgetAt S (valToCNF h))).reverse ++ revCl))) := by
          simp only [nextAcc, nextBase, nextTot, nextRev, gad, baseA, restA, totA, revA, sEnv,
            PolyClocked.mkPair_eval, PolyClocked.comp_eval, PolyClocked.natAdd, PolyClocked.ofEq_eval,
            PolyClocked.natSucc_eval, PolyClocked.listLenUnary_eval, poly_listRevAppend_eval,
            PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.foldAcc_eval,
            PolyClocked.foldEnv_eval, shiftedGadgetProg_eval, Val.fst_pair, Val.snd_pair,
            valToNat_natToVal, cnfToVal, valToCNF, List.length_map,
            List.map_append, List.map_reverse, valToNat, S]
        rw [hs, ih]
        congr 1
        · congr 1; ring
        · congr 1
          · congr 1; omega
    have h0 : (PolyClocked.const initVal).eval inp.snd =
        .pair (natToVal 0) (.pair (natToVal 0) (cnfToVal [])) := rfl
    rw [h0, hrec pref 0 0 [], Nat.zero_add, Nat.zero_add, List.append_nil]
    let N := inp.size + 1
    have hN : 1 ≤ N := by omega
    have hS_le : S ≤ N := by
      have h1 : valToNat inp.snd < inp.snd.size := valToNat_lt_size inp.snd
      have h2 : inp.snd.size ≤ inp.size := inp.snd_size_le
      dsimp only [S, N]; omega
    have hprefLen : pref.length ≤ N := by
      have h1 : pref.length ≤ (valToList inp.fst).length := List.IsPrefix.length_le hpref
      have h2 : (valToList inp.fst).length < inp.fst.size := by
        rw [valToList_length]; exact valToNat_lt_size inp.fst
      have h3 : inp.fst.size ≤ inp.size := inp.fst_size_le
      dsimp only [N]; omega
    have hMemSz : ∀ u ∈ pref, u.size ≤ N := by
      intro u hu
      have hmem : u ∈ valToList inp.fst := List.IsPrefix.subset hpref hu
      have h1 := size_lt_of_mem_valToList hmem
      have h2 := inp.fst_size_le
      dsimp only [N]; omega
    have hProps : ∀ (b : ℕ) (l : List Val), (∀ u ∈ l, u.size ≤ N) →
        (packGadgetsRaw S b (l.map valToCNF)).length ≤ l.length * (N + 1) ∧
        (∀ cl ∈ packGadgetsRaw S b (l.map valToCNF), cl.length ≤ N + 1) ∧
        (∀ cl ∈ packGadgetsRaw S b (l.map valToCNF), ∀ lit ∈ cl,
          lit.2 ≤ b + l.length * (S + 1) + N) := by
      intro b l; induction l generalizing b with
      | nil => intro _; simp [packGadgetsRaw]
      | cons u t ih =>
        intro hl
        have hu : u.size ≤ N := hl u (List.mem_cons_self ..)
        have ht := ih (b + (S + 1)) (fun v hv => hl v (List.mem_cons_of_mem u hv))
        have huLen : (valToCNF u).length ≤ N := by
          have h1 : (valToList u).length < u.size := by
            rw [valToList_length]; exact valToNat_lt_size u
          simp only [valToCNF, List.length_map]; omega
        have hgadLen : (shiftCNF b (satGadgetAt S (valToCNF u))).length = (valToCNF u).length + 1 := by
          simp [shiftCNF, satGadgetAt, Nat.add_comm]
        have hgadClL : ∀ cl ∈ shiftCNF b (satGadgetAt S (valToCNF u)), cl.length ≤ N + 1 := by
          intro cl hcl
          simp only [shiftCNF, satGadgetAt, List.mem_map, List.mem_append, List.mem_singleton] at hcl
          rcases hcl with ⟨cl', rfl | ⟨cl0, hcl0, rfl⟩, rfl⟩
          · simp [shiftClause]
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hcl0
            have hvSz := size_lt_of_mem_valToList hv
            have hvLen : (valToList v).length < v.size := by
              rw [valToList_length]; exact valToNat_lt_size v
            simp only [shiftClause, List.map_cons, List.length_cons, List.length_map, valToClause]
            omega
        have hgadLit : ∀ cl ∈ shiftCNF b (satGadgetAt S (valToCNF u)), ∀ lit ∈ cl,
            lit.2 ≤ b + (t.length + 1) * (S + 1) + N := by
          intro cl hcl lit hlit
          simp only [shiftCNF, satGadgetAt, List.mem_map, List.mem_append, List.mem_singleton] at hcl
          rcases hcl with ⟨cl', rfl | ⟨cl0, hcl0, rfl⟩, rfl⟩
          · simp only [shiftClause, List.map_singleton, List.mem_singleton] at hlit
            subst hlit; simp only [shiftLit]
            have : (t.length + 1) * (S + 1) = t.length * (S + 1) + (S + 1) := by ring
            omega
          · simp only [shiftClause, List.map_cons, List.mem_cons, List.mem_map] at hlit
            rcases hlit with rfl | ⟨lit0, hlit0, rfl⟩
            · simp only [shiftLit]
              have : (t.length + 1) * (S + 1) = t.length * (S + 1) + (S + 1) := by ring
              omega
            · simp only [shiftLit]
              have hvar : lit0.2 < maxVarCNF (valToCNF u) :=
                lt_of_lt_of_le (lit_var_lt_maxVarClause hlit0) (maxVarClause_le_maxVarCNF hcl0)
              have hmaxU := maxVarCNF_valToCNF_le u
              omega
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.map_cons, packGadgetsRaw, List.length_append, hgadLen, List.length_cons]
          have hmul : (t.length + 1) * (N + 1) = t.length * (N + 1) + (N + 1) := by ring
          omega
        · intro cl hcl
          simp only [List.map_cons, packGadgetsRaw, List.mem_append] at hcl
          rcases hcl with h1 | h2
          · exact hgadClL cl h1
          · exact ht.2.1 cl h2
        · intro cl hcl lit hlit
          simp only [List.map_cons, packGadgetsRaw, List.mem_append] at hcl
          rcases hcl with h1 | h2
          · exact hgadLit cl h1 lit hlit
          · have h2le := ht.2.2 cl h2 lit hlit
            simp only [List.length_cons]
            have hmul : (t.length + 1) * (S + 1) = t.length * (S + 1) + (S + 1) := by ring
            omega
    obtain ⟨hLenB, hClL, hLitV⟩ := hProps 0 pref hMemSz
    have hBaseLe : pref.length * (S + 1) ≤ 2 * N ^ 2 := by
      have h1 : pref.length * (S + 1) ≤ N * (2 * N) :=
        Nat.mul_le_mul hprefLen (by omega)
      nlinarith
    have hTotLe : ((pref.map valToCNF).map List.length).sum ≤ N ^ 2 := by
      have h1 : ∀ l : List Val, (∀ u ∈ l, u.size ≤ N) →
          ((l.map valToCNF).map List.length).sum ≤ l.length * N := by
        intro l; induction l with
        | nil => intro _; simp
        | cons u t iht =>
          intro hl
          have hu := hl u (List.mem_cons_self ..)
          have huLen : (valToCNF u).length ≤ N := by
            have h1 : (valToList u).length < u.size := by
              rw [valToList_length]; exact valToNat_lt_size u
            simp only [valToCNF, List.length_map]; omega
          have := iht (fun v hv => hl v (List.mem_cons_of_mem u hv))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          nlinarith
      exact le_trans (h1 pref hMemSz) (by nlinarith)
    have hRevSz : (cnfToVal (packGadgetsRaw S 0 (pref.map valToCNF)).reverse).size ≤
        45 * N ^ 5 := by
      have hcnf := cnfToVal_size_le (packGadgetsRaw S 0 (pref.map valToCNF)).reverse
        (N + 1) (2 * N ^ 2 + N)
        (fun cl hcl => hClL cl (List.mem_reverse.mp hcl))
        (fun cl hcl lit hlit => by
          have := hLitV cl (List.mem_reverse.mp hcl) lit hlit
          omega)
      simp only [List.length_reverse] at hcnf
      have hL1 : (packGadgetsRaw S 0 (pref.map valToCNF)).length ≤ 2 * N ^ 2 := by
        have h1 : pref.length * (N + 1) ≤ N * (2 * N) := Nat.mul_le_mul hprefLen (by omega)
        nlinarith
      have hV1 : 2 * (2 * N ^ 2 + N) + 4 ≤ 10 * N ^ 2 := by nlinarith
      have hC1 : (N + 1) * (2 * (2 * N ^ 2 + N) + 4) + 2 ≤ 22 * N ^ 3 := by
        have h1 : (N + 1) * (2 * (2 * N ^ 2 + N) + 4) ≤ (2 * N) * (10 * N ^ 2) :=
          Nat.mul_le_mul (by omega) hV1
        have h1N3 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN
        nlinarith
      have hP1 : (packGadgetsRaw S 0 (pref.map valToCNF)).length *
          ((N + 1) * (2 * (2 * N ^ 2 + N) + 4) + 2) ≤ (2 * N ^ 2) * (22 * N ^ 3) :=
        Nat.mul_le_mul hL1 hC1
      have h1N5 : 1 ≤ N ^ 5 := Nat.one_le_pow 5 N hN
      have h44 : (2 * N ^ 2) * (22 * N ^ 3) = 44 * N ^ 5 := by ring
      omega
    have hN25 : N ^ 2 ≤ N ^ 5 := pow_le_pow_of_le hN (by omega)
    have h1N5 : 1 ≤ N ^ 5 := Nat.one_le_pow 5 N hN
    simp only [Val.size, natToVal_size]
    dsimp only [N] at hBaseLe hTotLe hRevSz hN25 h1N5
    omega)
  let res := PolyClocked.comp raw (PolyClocked.mkPair PolyClocked.id PolyClocked.sizeUnary)
  let totVal := PolyClocked.comp PolyClocked.fst (PolyClocked.comp PolyClocked.snd res)
  let rawCNF := PolyClocked.comp PolyClocked.listRev
    (PolyClocked.comp PolyClocked.snd (PolyClocked.comp PolyClocked.snd res))
  let tautClause : Val := clauseToVal [(true, 0), (false, 0)]
  (PolyClocked.cond (PolyClocked.comp PolyClocked.natOdd totVal)
    (PolyClocked.mkPair (PolyClocked.const tautClause) rawCNF) rawCNF).ofEq
    (fun xsVal => cnfToVal (packGadgetsParity xsVal.size ((valToList xsVal).map valToCNF)))
    (fun xsVal => by
      have hres : res.eval xsVal =
          .pair (natToVal ((valToList xsVal).length * (xsVal.size + 1)))
            (.pair (natToVal ((((valToList xsVal).map valToCNF).map List.length).sum))
              (cnfToVal (packGadgetsRaw xsVal.size 0 ((valToList xsVal).map valToCNF)).reverse)) := by
        simp only [res, raw, PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.id_eval,
          PolyClocked.sizeUnary_eval, PolyClocked.of_fold, PolyClocked.const_eval, Val.fst_pair,
          Val.snd_pair]
        rw [PolyClocked.foldVal_eq_foldl]
        have hrec : ∀ (l : List Val) (base tot : ℕ) (revCl : CNF),
            l.foldl (fun acc h => nextAcc.eval (.pair h (.pair acc (natToVal xsVal.size))))
              (.pair (natToVal base) (.pair (natToVal tot) (cnfToVal revCl))) =
              .pair (natToVal (base + l.length * (xsVal.size + 1)))
                (.pair (natToVal (tot + ((l.map valToCNF).map List.length).sum))
                  (cnfToVal ((packGadgetsRaw xsVal.size base (l.map valToCNF)).reverse ++ revCl))) := by
          intro l; induction l with
          | nil => intro base tot revCl; simp [packGadgetsRaw]
          | cons h t ih =>
            intro base tot revCl
            simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons,
              packGadgetsRaw, List.reverse_append, List.append_assoc]
            have hs : nextAcc.eval (.pair h (.pair (.pair (natToVal base)
                (.pair (natToVal tot) (cnfToVal revCl))) (natToVal xsVal.size))) =
                .pair (natToVal (base + (xsVal.size + 1)))
                  (.pair (natToVal (tot + (valToCNF h).length))
                    (cnfToVal ((shiftCNF base (satGadgetAt xsVal.size (valToCNF h))).reverse ++ revCl))) := by
              simp only [nextAcc, nextBase, nextTot, nextRev, gad, baseA, restA, totA, revA, sEnv,
                PolyClocked.mkPair_eval, PolyClocked.comp_eval, PolyClocked.natAdd,
                PolyClocked.ofEq_eval, PolyClocked.natSucc_eval, PolyClocked.listLenUnary_eval,
                poly_listRevAppend_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
                PolyClocked.foldAcc_eval, PolyClocked.foldEnv_eval, shiftedGadgetProg_eval,
                Val.fst_pair, Val.snd_pair, valToNat_natToVal, cnfToVal,
                valToCNF, List.length_map, List.map_append, List.map_reverse, valToNat]
            rw [hs, ih]
            congr 1
            · congr 1; ring
            · congr 1
              · congr 1; omega
        have h0 : initVal = .pair (natToVal 0) (.pair (natToVal 0) (cnfToVal [])) := rfl
        rw [h0, hrec (valToList xsVal) 0 0 [], Nat.zero_add, Nat.zero_add, List.append_nil]
      have htot : totVal.eval xsVal =
          natToVal ((((valToList xsVal).map valToCNF).map List.length).sum) := by
        simp [totVal, hres]
      have hraw : rawCNF.eval xsVal =
          cnfToVal (packGadgetsRaw xsVal.size 0 ((valToList xsVal).map valToCNF)) := by
        simp [rawCNF, hres, PolyClocked.listRev, cnfToVal, List.map_reverse]
      simp only [PolyClocked.cond_eval, PolyClocked.comp_eval, poly_natOdd_eval, htot,
        PolyClocked.mkPair_eval, PolyClocked.const_eval, hraw, Val.toBool_bit, valToNat_natToVal,
        packGadgetsParity]
      by_cases hodd : ((((valToList xsVal).map valToCNF).map List.length).sum) % 2 = 1
      · have hd : decide (((((valToList xsVal).map valToCNF).map List.length).sum) % 2 = 1) = true :=
          decide_eq_true hodd
        rw [ite_eq_left_of_eq_true _ _ (eq_true hd), ite_eq_left_of_eq_true _ _ (eq_true hodd)]
        rfl
      · have hd : decide (((((valToList xsVal).map valToCNF).map List.length).sum) % 2 = 1) ≠ true :=
          fun h => hodd (of_decide_eq_true h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hd), ite_eq_right_of_eq_false _ _ (eq_false hodd)])

/-- Exact evaluation lemma for `packGadgetsParityProg`. -/
@[simp] theorem packGadgetsParityProg_eval (xsVal : Val) :
    packGadgetsParityProg.eval xsVal =
      cnfToVal (packGadgetsParity xsVal.size ((valToList xsVal).map valToCNF)) := rfl

/-- **Unconditional Independent Parity-Count Reduction from `CNF-SAT` to `ODD-MAX-SAT`
(`oddMaxSat_parityCountReduces`):**
for any list of encoded CNF formulas `xs`, `oddMaxSatLang (packGadgetsParityProg xs) = true` iff an
odd number of formulas in `xs` are satisfiable. -/
theorem oddMaxSat_parityCountReduces : PolyParityCountReduces cnfSatLang oddMaxSatLang := by
  refine ⟨packGadgetsParityProg, fun xs => ?_⟩
  rw [oddMaxSatLang, packGadgetsParityProg_eval, valToCNF_cnfToVal, valToList_listToVal]
  have hS : ∀ φ ∈ xs.map valToCNF, maxVarCNF φ ≤ (listToVal xs).size := by
    intro φ hφ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hφ
    have h1 := maxVarCNF_valToCNF_le u
    have h2 : u.size < (listToVal xs).size := size_lt_of_mem_valToList (by simpa using hu)
    omega
  rw [oddMaxSatCNF_packGadgetsParity hS]
  rw [List.map_map]; rfl

/-- **Unconditional Monotone Chain Reduction from `CNF-SAT` to `ODD-MAX-SAT`.** -/
theorem oddMaxSat_monotoneChainReduces : PolyMonotoneChainReduces cnfSatLang oddMaxSatLang :=
  polyParityCountReduces_implies_monotoneChain oddMaxSat_parityCountReduces

/-- **Unit-Weight Reduction `ODD-MAX-SAT ≤_m^p MAX-WEIGHT-ODD-SAT` (`oddMaxSat_reduces_maxWeightOddSat`).** -/
theorem oddMaxSat_reduces_maxWeightOddSat : PolyReduces oddMaxSatLang maxWeightOddSatLang := by
  let attachOne := PolyClocked.comp
    (PolyClocked.listMap (PolyClocked.mkPair (PolyClocked.const (natToVal 1)) PolyClocked.fst))
    (PolyClocked.mkPair PolyClocked.id (PolyClocked.const .nil))
  refine ⟨attachOne, fun x => ?_⟩
  have hW : valToWeightedCNF (attachOne.eval x) = (valToCNF x).map (fun cl => (1, cl)) := by
    simp only [attachOne, valToWeightedCNF, valToCNF, PolyClocked.comp_eval, poly_listMap_eval,
      PolyClocked.mkPair_eval, PolyClocked.id_eval, PolyClocked.const_eval, Val.fst_pair,
      Val.snd_pair, valToList_listToVal, List.map_map]
    apply List.map_congr_left
    intro cl _
    simp [Function.comp_apply, valToWeightedClause, PolyClocked.fst_eval]
  have hMaxEq : maxSatWeight ((valToCNF x).map (fun cl => (1, cl))) = maxSatClauses (valToCNF x) := by
    have hsat : ∀ ρ : ℕ → Bool,
        satWeight ρ ((valToCNF x).map (fun cl => (1, cl))) = satClauseCount ρ (valToCNF x) := by
      intro ρ
      induction valToCNF x with
      | nil => rfl
      | cons cl t ih =>
        simp only [List.map_cons, satWeight, satClauseCount, List.sum_cons, List.count_cons,
          beq_iff_eq]
        simp only [satWeight, satClauseCount] at ih
        cases evalClause ρ cl <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih, Nat.add_comm]
    apply le_antisymm
    · obtain ⟨w, _, hw⟩ := exists_word_maxSatWeight ((valToCNF x).map (fun cl => (1, cl)))
      rw [← hw, hsat]
      exact satClauseCount_le_maxSatClauses _ _
    · obtain ⟨w, _, hw⟩ := exists_word_maxSatClauses (valToCNF x)
      rw [← hw, ← hsat]
      exact satWeight_le_maxSatWeight _ _
  simp only [oddMaxSatLang, maxWeightOddSatLang, oddMaxSatCNF, oddMaxWeightSatCNF, hW, hMaxEq]

/-- **Unconditional Parity-Count Reduction from `CNF-SAT` to `MAX-WEIGHT-ODD-SAT`.** -/
theorem maxWeightOddSat_parityCountReduces :
    PolyParityCountReduces cnfSatLang maxWeightOddSatLang := by
  obtain ⟨f, hf⟩ := oddMaxSat_parityCountReduces
  obtain ⟨g, hg⟩ := oddMaxSat_reduces_maxWeightOddSat
  refine ⟨PolyClocked.comp g f, fun xs => ?_⟩
  rw [PolyClocked.comp_eval, ← hg, hf xs]

/-- **Flagship Theorem 2a: `ODD-MAX-SAT` `Θ₂^P`-Completeness (`oddMaxSAT_theta2_complete`):**
1. Unconditional membership `oddMaxSatLang ∈ Θ₂^P` (`InPParallelNP` and `InOddMaxNP`);
2. Unconditional parity-count and monotone chain reductions from `CNF-SAT`;
3. Full `IsTheta2Complete oddMaxSatLang` (and `IsBHKHard k oddMaxSatLang`) from `IsNPHard cnfSatLang`
   via `wagner_completeness_criterion`. -/
theorem oddMaxSAT_theta2_complete :
    InPParallelNP oddMaxSatLang ∧
    InOddMaxNP oddMaxSatLang ∧
    PolyParityCountReduces cnfSatLang oddMaxSatLang ∧
    PolyMonotoneChainReduces cnfSatLang oddMaxSatLang ∧
    (IsNPHard cnfSatLang → IsTheta2Complete oddMaxSatLang) ∧
    (∀ k : ℕ, IsNPHard cnfSatLang → IsBHKHard k oddMaxSatLang) :=
  ⟨inPParallelNP_oddMaxSatLang,
   inOddMaxNP_oddMaxSatLang,
   oddMaxSat_parityCountReduces,
   oddMaxSat_monotoneChainReduces,
   fun hNP => ⟨inPParallelNP_oddMaxSatLang,
     wagner_completeness_criterion hNP oddMaxSat_monotoneChainReduces⟩,
   fun k hNP => wagner_bhk_completeness_criterion hNP
     (polyMonotoneChainReduces_implies_K k oddMaxSat_monotoneChainReduces)⟩

/-- **Flagship Theorem 2b: `MAX-WEIGHT-ODD-SAT` `Θ₂^P`-Completeness (`maxWeightOddSAT_theta2_complete`):**
unconditional `Θ₂^P` membership, unconditional parity-count and monotone chain reductions from
`CNF-SAT`, and full `IsTheta2Complete maxWeightOddSatLang` from `IsNPHard cnfSatLang`. -/
theorem maxWeightOddSAT_theta2_complete :
    InPParallelNP maxWeightOddSatLang ∧
    InOddMaxNP maxWeightOddSatLang ∧
    PolyParityCountReduces cnfSatLang maxWeightOddSatLang ∧
    (IsNPHard cnfSatLang → IsTheta2Complete maxWeightOddSatLang) :=
  ⟨inPParallelNP_maxWeightOddSatLang,
   inOddMaxNP_maxWeightOddSatLang,
   maxWeightOddSat_parityCountReduces,
   fun hNP => ⟨inPParallelNP_maxWeightOddSatLang,
     wagner_completeness_criterion hNP
       (polyParityCountReduces_implies_monotoneChain maxWeightOddSat_parityCountReduces)⟩⟩

/-! ## Section 3: Exact `2^k - 1` Adaptive-vs-Parallel Query Tradeoff Sharpness

1. **Sharp Upper Bound (`adaptive_k_simulates_pow2_sub_1_parallel`):**
   Every language decided by `2^k - 1` parallel `NP` queries is decided by **exactly `k`** adaptive
   `NP` queries (zero extra final query!) via Beigel–Wagner binary search on `mindChangeOracle M A`
   over `{0, ..., 2^k - 1}`, followed by `xor (M.post(x, 0^m)) (mc(x) % 2 == 1)`.
   Paired with `adaptive_k_subset_parallel_pow2_sub_1`, this yields the exact equivalence
   `P^{NP[k]} = P^{NP_{||}[2^k - 1]}` (`exact_adaptive_parallel_equivalence`).
2. **Sharp Lower Bound (`adaptive_k_cannot_decide_pow2_parity`):**
   No adaptive decision tree of depth `k` making monotone Boolean queries to `2^k` independent bits
   can compute their parity (`2^k` leaves vs `2^k + 1` Hamming-weight classes along the prefix chain).
-/

/-- Helper: binary search of depth `k` on `[0, 2^k]` with threshold oracle `t ↦ decide (t ≤ c)`
recovers `c` whenever `c ≤ 2^k - 1`. -/
theorem censusBinarySearch_exact_pow2 {k c : ℕ} (hc : c ≤ 2 ^ k - 1) :
    censusBinarySearch (fun t => decide (t ≤ c)) 0 (2 ^ k) k = c := by
  have h2pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hspec := censusBinarySearch_spec (fun t => decide (t ≤ c)) k 0 (2 ^ k)
    (by omega) (by simp) (by simp; omega) (by omega)
  have hlo := hspec.2.2.1
  have hhi := hspec.2.2.2
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hlo hhi
  omega

/-- **Flagship Theorem 3a (Sharp Upper Bound): `P^{NP_{||}[2^k - 1]} ⊆ P^{NP[k]}`
(`adaptive_k_simulates_pow2_sub_1_parallel`):**
any language decided by `2^k - 1` parallel `NP` queries is decided by **exact `k`** adaptive
queries to `mindChangeOracle M A ∈ NP` (zero extra final query!). -/
theorem adaptive_k_simulates_pow2_sub_1_parallel {k : ℕ} {L : Val → Bool}
    (hL : InPParallelNPBounded (fun _ => 2 ^ k - 1) L) :
    InPAdaptiveNP (fun _ => k) L := by
  rcases hL with ⟨A, hA, M, hBound, hM⟩
  let xArg := PolyClocked.fst
  let histArg := PolyClocked.snd
  let bsState := PolyClocked.comp binSearchStateProg
    (PolyClocked.mkPair histArg
      (PolyClocked.mkPair (PolyClocked.const .nil) (PolyClocked.const (natToVal (2 ^ k)))))
  let loArg := PolyClocked.comp PolyClocked.fst bsState
  let hiArg := PolyClocked.comp PolyClocked.snd bsState
  let midArg := PolyClocked.comp PolyClocked.natHalf
    (PolyClocked.comp PolyClocked.natAdd (PolyClocked.mkPair loArg hiArg))
  let nextQ := PolyClocked.mkPair xArg midArg
  let mArg := PolyClocked.comp PolyClocked.listLenUnary (PolyClocked.comp M.genQueries xArg)
  let zerosArg := PolyClocked.comp PolyClocked.replicateVal
    (PolyClocked.mkPair mArg (PolyClocked.const (.bit false)))
  let z0 := PolyClocked.comp M.post (PolyClocked.mkPair xArg zerosArg)
  let finishP := PolyClocked.xorB z0 (PolyClocked.comp PolyClocked.natOdd loArg)
  let AM : AdaptiveQueryMachine := ⟨PolyClocked.const (natToVal k), nextQ, finishP⟩
  refine ⟨mindChangeOracle M A, inNP_mindChangeOracle M hA, AM, ?_, ?_⟩
  · intro x
    simp [AM, AdaptiveQueryMachine.numQueries]
  · intro x
    let y := (M.queries x).map A
    let f : List Bool → Bool := fun v => M.post.evalBool (.pair x (wordToVal v))
    let r := mindChangeMax f y
    let oracle : ℕ → Bool := fun t => decide (t ≤ r)
    have hrLe : r ≤ 2 ^ k - 1 := by
      have h1 : r ≤ y.length := maxTrue_le (hasMindChange f y) y.length
      have h2 : y.length = (M.queries x).length := by simp [y]
      have h3 := hBound x
      dsimp only at h3
      omega
    have hOracleEq : ∀ t : ℕ, mindChangeOracle M A (.pair x (natToVal t)) = oracle t := by
      intro t
      simp only [mindChangeOracle, valToNat_natToVal, oracle]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro ht
        have htl : t ≤ y.length := hasMindChange_le_length ht
        by_contra hgt
        have hmax := maxTrue_spec_maximal (hasMindChange f y) y.length t
          (by dsimp only [r, mindChangeMax] at hgt; omega) htl
        rw [ht] at hmax
        exact Bool.noConfusion hmax
      · intro htr
        exact hasMindChange_antitone htr (hasMindChange_mindChangeMax f y)
    have hstep : ∀ j : ℕ, j < k →
        let p := binSearchState 0 (2 ^ k) (AM.runSteps (mindChangeOracle M A) x j)
        AM.runSteps (mindChangeOracle M A) x (j + 1) =
          AM.runSteps (mindChangeOracle M A) x j ++ [oracle ((p.1 + p.2) / 2)] := by
      intro j _
      simp only [AdaptiveQueryMachine.runSteps]
      congr 1; congr 1
      have hq : AM.nextQuery.eval (.pair x (wordToVal (AM.runSteps (mindChangeOracle M A) x j))) =
          .pair x (natToVal (((binSearchState 0 (2 ^ k)
            (AM.runSteps (mindChangeOracle M A) x j)).1 +
            (binSearchState 0 (2 ^ k)
            (AM.runSteps (mindChangeOracle M A) x j)).2) / 2)) := by
        simp only [AM, nextQ, xArg, midArg, loArg, hiArg, bsState, histArg,
          PolyClocked.mkPair_eval, PolyClocked.comp_eval, PolyClocked.fst_eval,
          PolyClocked.snd_eval, PolyClocked.natHalf_eval, PolyClocked.natAdd,
          PolyClocked.ofEq_eval, binSearchStateProg_eval, PolyClocked.const_eval,
          Val.fst_pair, Val.snd_pair, valToWord_wordToVal, valToNat, valToNat_natToVal]
      rw [hq, hOracleEq]
    have hlo : (binSearchState 0 (2 ^ k) (AM.runSteps (mindChangeOracle M A) x k)).1 = r := by
      rw [binSearchState_runSteps_eq oracle 0 (2 ^ k) k (AM.runSteps (mindChangeOracle M A) x)
        rfl hstep]
      exact censusBinarySearch_exact_pow2 hrLe
    have hnum : AM.numQueries x = k := by simp [AM, AdaptiveQueryMachine.numQueries]
    have hrep : listToVal (List.replicate (M.queries x).length (.bit false)) =
        wordToVal (List.replicate y.length false) := by
      simp [y, wordToVal, List.map_replicate]
    rw [AdaptiveQueryMachine.eval, hnum, ← hM x]
    simp only [AM, finishP, z0, zerosArg, mArg, xArg, loArg, bsState, histArg,
      PolyClocked.evalBool, PolyClocked.xorB_eval, PolyClocked.comp_eval,
      PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
      PolyClocked.listLenUnary_eval, poly_replicateVal_eval, poly_natOdd_eval,
      binSearchStateProg_eval, PolyClocked.const_eval, Val.fst_pair, Val.snd_pair,
      Val.toBool_bit, valToWord_wordToVal, valToNat, valToNat_natToVal, valToList_length, hlo]
    rw [show valToNat (M.genQueries.eval x) = (M.queries x).length from by
      rw [← valToList_length]; rfl, hrep]
    exact (post_eq_xor_mindChangeMax_odd f y).symm

/-- **Exact Adaptive-vs-Parallel Query Tradeoff Identity (`exact_adaptive_parallel_equivalence`):**
for every `k : ℕ`, `P^{NP[k]} = P^{NP_{||}[2^k - 1]}`. -/
theorem exact_adaptive_parallel_equivalence (k : ℕ) (L : Val → Bool) :
    InPAdaptiveNP (fun _ => k) L ↔ InPParallelNPBounded (fun _ => 2 ^ k - 1) L :=
  ⟨adaptive_k_subset_parallel_pow2_sub_1, adaptive_k_simulates_pow2_sub_1_parallel⟩

/-! ### Unconditional Pigeonhole Lower Bound: `k` Adaptive Monotone Queries Cannot Decide `2^k`-Bit Parity -/

/-- Monotone Boolean query on an `m`-bit oracle truth table `x : Fin m → Bool`.
Every positive oracle access (raw bit queries `fun x => x i`, census thresholds `∑ x_i ≥ t`,
and alternating mind-change queries over an `NP` oracle) is monotone in `x`. -/
def IsMonotoneBitQuery (m : ℕ) (q : (Fin m → Bool) → Bool) : Prop :=
  ∀ x y : Fin m → Bool, (∀ i : Fin m, x i = true → y i = true) → q x = true → q y = true

/-- Depth-bounded adaptive decision tree making monotone queries to an `m`-bit oracle. -/
inductive MonotoneQueryTree (m : ℕ) : ℕ → Type
  | leaf (ans : Bool) : MonotoneQueryTree m 0
  | branch {d : ℕ} (q : (Fin m → Bool) → Bool) (hmono : IsMonotoneBitQuery m q)
      (onFalse onTrue : MonotoneQueryTree m d) : MonotoneQueryTree m (d + 1)

/-- Evaluate a `MonotoneQueryTree` on oracle vector `x : Fin m → Bool`. -/
def MonotoneQueryTree.eval {m : ℕ} : {d : ℕ} → MonotoneQueryTree m d → (Fin m → Bool) → Bool
  | 0, .leaf ans, _ => ans
  | _ + 1, .branch q _ onFalse onTrue, x =>
    if q x then onTrue.eval x else onFalse.eval x

/-- Leaf index reached by `x` in a depth-`d` tree, encoded in `Fin (2 ^ d)`. -/
def MonotoneQueryTree.leafPath {m : ℕ} :
    {d : ℕ} → MonotoneQueryTree m d → (Fin m → Bool) → Fin (2 ^ d)
  | 0, .leaf _, _ => ⟨0, by simp⟩
  | d + 1, .branch q _ onFalse onTrue, x =>
    if q x then
      let p := onTrue.leafPath x
      ⟨2 ^ d + p.val, by have := p.isLt; rw [pow_succ]; omega⟩
    else
      let p := onFalse.leafPath x
      ⟨p.val, by have := p.isLt; rw [pow_succ]; omega⟩

/-- Two inputs reaching the same leaf receive the same answer. -/
theorem MonotoneQueryTree.eval_eq_of_leafPath_eq {m : ℕ} :
    ∀ {d : ℕ} (T : MonotoneQueryTree m d) {x y : Fin m → Bool},
      T.leafPath x = T.leafPath y → T.eval x = T.eval y
  | 0, .leaf _, _, _, _ => rfl
  | d + 1, .branch q _ onFalse onTrue, x, y, hpath => by
    simp only [MonotoneQueryTree.leafPath, MonotoneQueryTree.eval] at hpath ⊢
    cases hqx : q x <;> cases hqy : q y
    · simp only [hqx, hqy, Bool.false_eq_true, ↓reduceIte] at hpath ⊢
      exact onFalse.eval_eq_of_leafPath_eq (Fin.ext (by simpa using congrArg Fin.val hpath))
    · simp only [hqx, hqy, Bool.false_eq_true, ↓reduceIte] at hpath
      have hv := congrArg Fin.val hpath
      simp only at hv
      have hlt := (onFalse.leafPath x).isLt
      omega
    · simp only [hqx, hqy, Bool.false_eq_true, ↓reduceIte] at hpath
      have hv := congrArg Fin.val hpath
      simp only at hv
      have hlt := (onFalse.leafPath y).isLt
      omega
    · simp only [hqx, hqy, ↓reduceIte] at hpath ⊢
      have hv := congrArg Fin.val hpath
      simp only at hv
      exact onTrue.eval_eq_of_leafPath_eq (Fin.ext (by omega))

/-- **Monotone Leaf-Path Sandwich Lemma (`MonotoneQueryTree.leafPath_sandwich`):**
if `x ≤ z ≤ y` coordinatewise and `x, y` reach the same leaf of `T`, then `z` reaches that exact
same leaf as well. -/
theorem MonotoneQueryTree.leafPath_sandwich {m : ℕ} :
    ∀ {d : ℕ} (T : MonotoneQueryTree m d) {x z y : Fin m → Bool},
      (∀ i : Fin m, x i = true → z i = true) →
      (∀ i : Fin m, z i = true → y i = true) →
      T.leafPath x = T.leafPath y →
      T.leafPath z = T.leafPath x
  | 0, .leaf _, _, _, _, _, _, _ => rfl
  | d + 1, .branch q hmono onFalse onTrue, x, z, y, hxz, hzy, hpath => by
    simp only [MonotoneQueryTree.leafPath] at hpath ⊢
    cases hqx : q x <;> cases hqy : q y
    · have hqz : q z = false := by
        cases hq : q z with
        | false => rfl
        | true => exfalso; have := hmono z y hzy hq; rw [hqy] at this; exact Bool.noConfusion this
      simp only [hqx, hqy, hqz, Bool.false_eq_true, ↓reduceIte] at hpath ⊢
      have hv := congrArg Fin.val hpath
      simp only at hv
      have hsub := onFalse.leafPath_sandwich hxz hzy (Fin.ext hv)
      exact Fin.ext (by simp [congrArg Fin.val hsub])
    · simp only [hqx, hqy, Bool.false_eq_true, ↓reduceIte] at hpath
      have hv := congrArg Fin.val hpath
      simp only at hv
      have hlt := (onFalse.leafPath x).isLt
      omega
    · simp only [hqx, hqy, Bool.false_eq_true, ↓reduceIte] at hpath
      have hv := congrArg Fin.val hpath
      simp only at hv
      have hlt := (onFalse.leafPath y).isLt
      omega
    · have hqz : q z = true := hmono x z hxz hqx
      simp only [hqx, hqy, hqz, ↓reduceIte] at hpath ⊢
      have hv := congrArg Fin.val hpath
      simp only at hv
      have hsub := onTrue.leafPath_sandwich hxz hzy (Fin.ext (by omega))
      exact Fin.ext (by simp [congrArg Fin.val hsub])

/-- Parity of an `m`-bit oracle vector `x : Fin m → Bool` (`true` iff Hamming weight is odd). -/
def bitParity {m : ℕ} (x : Fin m → Bool) : Bool :=
  decide (((Finset.univ : Finset (Fin m)).filter (fun i => x i = true)).card % 2 = 1)

/-- Prefix truth table of Hamming weight `w ∈ {0, ..., m}`: sets the first `w` bits to `true`. -/
def prefixVec (m : ℕ) (w : Fin (m + 1)) : Fin m → Bool :=
  fun i => decide (i.val < w.val)

/-- `prefixVec` is coordinatewise monotone in the Hamming weight `w`. -/
theorem prefixVec_mono {m : ℕ} {w₁ w₂ : Fin (m + 1)} (hle : w₁.val ≤ w₂.val) :
    ∀ i : Fin m, prefixVec m w₁ i = true → prefixVec m w₂ i = true := by
  intro i hi
  simp only [prefixVec, decide_eq_true_eq] at hi ⊢
  omega

/-- Exact Hamming weight of `prefixVec m w` equals `w.val`. -/
theorem prefixVec_card (m : ℕ) (w : Fin (m + 1)) :
    ((Finset.univ : Finset (Fin m)).filter (fun i => prefixVec m w i = true)).card = w.val := by
  have hbij : ((Finset.univ : Finset (Fin m)).filter (fun i => prefixVec m w i = true)).image
      Fin.val = Finset.range w.val := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, prefixVec,
      decide_eq_true_eq, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hn
      exact ⟨⟨n, lt_of_lt_of_le hn (Nat.le_of_lt_succ w.isLt)⟩, hn, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]

/-- Exact parity of `prefixVec m w` equals `decide (w.val % 2 = 1)`. -/
theorem bitParity_prefixVec (m : ℕ) (w : Fin (m + 1)) :
    bitParity (prefixVec m w) = decide (w.val % 2 = 1) := by
  rw [bitParity, prefixVec_card]

/-- **Flagship Theorem 3b (Unconditional Adversary Lower Bound): `k` Adaptive Monotone Queries
Cannot Decide Parity of `2^k` Bits (`adaptive_k_cannot_decide_pow2_parity`):**
a depth-`k` adaptive monotone query tree has at most `2^k` leaves, whereas the prefix chain has
`2^k + 1` alternating-parity inputs; pigeonhole forces two distinct weights into the same leaf, and
monotonicity forces an adjacent opposite-parity weight into that exact same leaf. -/
theorem adaptive_k_cannot_decide_pow2_parity (k : ℕ) (T : MonotoneQueryTree (2 ^ k) k) :
    ¬ (∀ x : Fin (2 ^ k) → Bool, T.eval x = bitParity x) := by
  intro hDec
  let f : Fin (2 ^ k + 1) → Fin (2 ^ k) := fun w => T.leafPath (prefixVec (2 ^ k) w)
  have hcard : Fintype.card (Fin (2 ^ k)) < Fintype.card (Fin (2 ^ k + 1)) := by
    simp
  obtain ⟨w₁, w₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hlt_or_gt : w₁.val < w₂.val ∨ w₂.val < w₁.val := by
    have hv : w₁.val ≠ w₂.val := fun h => hne (Fin.ext h)
    omega
  have hContra : ∀ a b : Fin (2 ^ k + 1), a.val < b.val →
      T.leafPath (prefixVec (2 ^ k) a) = T.leafPath (prefixVec (2 ^ k) b) → False := by
    intro a b hab hpath
    let mid : Fin (2 ^ k + 1) := ⟨a.val + 1, by omega⟩
    have hsand := T.leafPath_sandwich
      (prefixVec_mono (w₁ := a) (w₂ := mid) (by dsimp [mid]; omega))
      (prefixVec_mono (w₁ := mid) (w₂ := b) (by dsimp [mid]; omega))
      hpath
    have hevEq : T.eval (prefixVec (2 ^ k) mid) = T.eval (prefixVec (2 ^ k) a) :=
      T.eval_eq_of_leafPath_eq hsand
    rw [hDec, hDec, bitParity_prefixVec, bitParity_prefixVec] at hevEq
    dsimp only [mid] at hevEq
    rcases Nat.mod_two_eq_zero_or_one a.val with hev | hodd
    · have : (a.val + 1) % 2 = 1 := by omega
      simp [hev, this] at hevEq
    · have : (a.val + 1) % 2 = 0 := by omega
      simp [hodd, this] at hevEq
  rcases hlt_or_gt with h1 | h2
  · exact hContra w₁ w₂ h1 hfeq
  · exact hContra w₂ w₁ h2 hfeq.symm

/-- Raw individual-bit adaptive decision tree of depth `d` over `m` bits (special case of
`MonotoneQueryTree`). -/
inductive RawBitQueryTree (m : ℕ) : ℕ → Type
  | leaf (ans : Bool) : RawBitQueryTree m 0
  | query {d : ℕ} (idx : Fin m) (onFalse onTrue : RawBitQueryTree m d) : RawBitQueryTree m (d + 1)

/-- Embed any `RawBitQueryTree` into `MonotoneQueryTree` (every coordinate projection is monotone). -/
def RawBitQueryTree.toMonotone {m : ℕ} : {d : ℕ} → RawBitQueryTree m d → MonotoneQueryTree m d
  | 0, .leaf ans => .leaf ans
  | _ + 1, .query idx onFalse onTrue =>
    .branch (fun x => x idx) (fun _ _ hxy hx => hxy idx hx) onFalse.toMonotone onTrue.toMonotone

/-- Corollary: no depth-`k` raw-bit adaptive decision tree computes parity of `2^k` bits. -/
theorem raw_adaptive_k_cannot_decide_pow2_parity (k : ℕ) (T : RawBitQueryTree (2 ^ k) k) :
    ¬ (∀ x : Fin (2 ^ k) → Bool, T.toMonotone.eval x = bitParity x) :=
  adaptive_k_cannot_decide_pow2_parity k T.toMonotone

/-! ## Section 4: Kernel-Checked `rfl` / `decide` Concrete Witnesses -/

/-- Concrete `k = 3` adaptive query function: queries node index `1 + hist.length + 2 * trueCount`. -/
def concreteAdaptiveQ3 (_ : Val) (hist : Word) : Val :=
  natToVal (1 + hist.length + 2 * hist.count true)

/-- Concrete `k = 3` Boolean oracle: `true` on odd encoded natural numbers. -/
def concreteOracleOdd (q : Val) : Bool :=
  decide (valToNat q % 2 = 1)

/-- Concrete `k = 3` adaptive run trace (exact 3 adaptive queries). -/
def concreteAdaptiveRun3 (oracle : Val → Bool) : ℕ → Word
  | 0 => []
  | j + 1 =>
    let hist := concreteAdaptiveRun3 oracle j
    hist ++ [oracle (concreteAdaptiveQ3 .nil hist)]

/-- **Kernel-Checked Witness 1 (`witness_parallelize_k3_length`):**
`parallelizeAdaptiveTreeQueries` at `k = 3` emits exactly `7 = 2^3 - 1` parallel queries (`rfl`). -/
theorem witness_parallelize_k3_length :
    (parallelizeAdaptiveTreeQueries concreteAdaptiveQ3 .nil 3).length = 7 := rfl

/-- Concrete parity post-processor for the `k = 3` parallelization witness. -/
def concreteFinishParity (_ : Val) (hist : Word) : Bool :=
  decide (hist.count true % 2 = 1)

/-- **Kernel-Checked Witness 2 (`witness_parallelize_k3_replay`):**
replaying the `7 = 2^3 - 1` parallel oracle answers at `k = 3` via `parallelizeAdaptiveTree`
agrees identically with running the 3-step adaptive machine `concreteAdaptiveRun3` by `rfl`. -/
theorem witness_parallelize_k3_replay :
    parallelizeAdaptiveTree concreteFinishParity .nil 3
        ((parallelizeAdaptiveTreeQueries concreteAdaptiveQ3 .nil 3).map concreteOracleOdd) =
      concreteFinishParity .nil (concreteAdaptiveRun3 concreteOracleOdd 3) := rfl

/-- **Kernel-Checked Witness 3 (`witness_census_m7_exact`):**
`censusBinarySearch` over `m = 7` parallel queries uses `3 = Nat.clog 2 8` adaptive queries and
recovers the exact YES count `5` (`rfl`). -/
theorem witness_census_m7_exact :
    censusBinarySearch (fun t => decide (t ≤ 5)) 0 8 3 = 5 ∧
    Nat.clog 2 (7 + 1) = 3 := ⟨rfl, by decide⟩

/-- **Kernel-Checked Witness 4 (`witness_census_m15_exact`):**
`censusBinarySearch` over `m = 15` parallel queries uses `4 = Nat.clog 2 16` adaptive queries and
recovers the exact YES count `11`, with odd parity `true` (`rfl`/`decide`). -/
theorem witness_census_m15_exact :
    censusBinarySearch (fun t => decide (t ≤ 11)) 0 16 4 = 11 ∧
    Nat.clog 2 (15 + 1) = 4 ∧
    decide (censusBinarySearch (fun t => decide (t ≤ 11)) 0 16 4 % 2 = 1) = true :=
  ⟨rfl, by decide, rfl⟩

/-- Concrete 3-clause satisfiable CNF: `(x₀) ∧ (¬x₀ ∨ x₁) ∧ (x₁)` (`maxSatClauses = 3`, odd). -/
def concreteCNF3Sat : CNF :=
  [[(true, 0)], [(false, 0), (true, 1)], [(true, 1)]]

/-- Concrete 3-clause unsatisfiable CNF: `(x₀) ∧ (¬x₀) ∧ (x₁)` (`maxSatClauses = 2`, even). -/
def concreteCNF3Unsat : CNF :=
  [[(true, 0)], [(false, 0)], [(true, 1)]]

/-- Concrete 4-clause unsatisfiable CNF: `(x₀) ∧ (¬x₀) ∧ (x₁) ∧ (x₀ ∨ x₁)` (`maxSatClauses = 3`, odd). -/
def concreteCNF4Unsat : CNF :=
  [[(true, 0)], [(false, 0)], [(true, 1)], [(true, 0), (true, 1)]]

/-- Concrete 4-clause satisfiable CNF: `(x₀) ∧ (x₁) ∧ (x₀ ∨ ¬x₁) ∧ (¬x₀ ∨ x₁)` (`maxSatClauses = 4`, even). -/
def concreteCNF4Sat : CNF :=
  [[(true, 0)], [(true, 1)], [(true, 0), (false, 1)], [(false, 0), (true, 1)]]

/-- **Kernel-Checked Witness 5 (`witness_oddMaxSat_3clause_4clause`):**
exact `maxSatClauses`, `oddMaxSatCNF`, and `satGadget` values on concrete 3-clause and 4-clause CNF
formulas, verified purely by `rfl` / `decide`. -/
theorem witness_oddMaxSat_3clause_4clause :
    maxSatClauses concreteCNF3Sat = 3 ∧
    oddMaxSatCNF concreteCNF3Sat = true ∧
    maxSatClauses concreteCNF3Unsat = 2 ∧
    oddMaxSatCNF concreteCNF3Unsat = false ∧
    maxSatClauses concreteCNF4Unsat = 3 ∧
    oddMaxSatCNF concreteCNF4Unsat = true ∧
    maxSatClauses concreteCNF4Sat = 4 ∧
    oddMaxSatCNF concreteCNF4Sat = false ∧
    maxSatClauses (satGadget concreteCNF3Sat) = 4 ∧
    maxSatClauses (satGadget concreteCNF3Unsat) = 3 := by
  decide

end PNP.Wagner87CompletenessAndSharpnessTheorem
