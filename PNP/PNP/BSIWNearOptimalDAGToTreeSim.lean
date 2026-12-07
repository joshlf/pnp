/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BSIWGraphPebblingHardDAGCore
import PNP.ResolutionDepthAndSearchTreeCore
import Mathlib.Analysis.Complex.Exponential

/-!
# Simulating DAG-Like Resolution by Tree-Like Resolution via Cuts and Delayer Scores

This module formalizes the upper-bound half of the Ben-Sasson–Impagliazzo–Wigderson comparison
of tree-like and general resolution (*Combinatorica* 24(4):585–603, 2004): a general (DAG-like)
refutation of size `S` is compiled into a tree-like refutation whose size is far below the naive
`2 ^ S` unwinding bound.

## The simulation

Fix a refutation `π` (a `DAGResProof cnf` of size `S`), a cut set `K` of step indices, and a cut
height `ht < D` that strictly increases along every premise edge whose tail is outside `K`
(`IsCutHeight` from the graph module). The search decision tree (`DPLLTree`) built here is:

1. **Evaluation phase (`phase`).** Walk through the cut clauses in index order and *evaluate*
   each one literal by literal (`evalLits`). As soon as a literal is true, the clause is
   satisfied and evaluation moves on. If every literal is false, the clause is falsified.
2. **Walk phase (`walk`).** From the first falsified cut clause (or from the empty clause at the
   end of `π`), follow the classical falsified-clause walk towards the axioms, querying the
   resolved variable at each resolution step. Earlier cut clauses are already known to be
   satisfied, so the walk never re-enters `K`, and its length is bounded by the cut height.

## Delayer scores and leaf counting

`DPLLTree.RankLE t k` says that the Delayer of the Pudlák–Impagliazzo game scores at most `k`
points against the strategy `t`: at each branch one child (the Delayer's free choice) keeps the
budget and the other child (the Prover's choice after a `*` answer) costs one point. A tree with
score budget `k` and height `H` has at most `binSum H k = ∑_{i ≤ k} (H choose i)` leaves
(`leaves_le_binSum`). Evaluating a clause costs one point (the first `*` answer satisfies it),
and each walk step costs one point, so the simulation has score budget `K.card + D`.

## Main results

- `dagRes_to_dpll_cut` / `dagRes_to_treeRes_cut`: for any cut set `K` with cut height `< D`,
  there is a tree-like refutation with at most `binSum n (K.card + D)` leaves.
- `bsiw_dagRes_to_treeRes_valiant`: combined with Valiant's depth reduction, for every
  `S ≤ 2 ^ r` and `s ≤ r` there is a tree-like refutation with at most
  `binSum n (k + 2 ^ (r - s))` leaves, where `k * (r - s + 1) ≤ 2 * s * S`.
- `binSum_le_exp_bound`: `binSum L m ≤ (e * L / m) ^ m` for `1 ≤ m ≤ L`, and
  `bsiw_dagRes_to_treeRes_real_bound`, the resulting real-valued size bound.

**Honest scope.** With `r = ⌈log₂ S⌉`, `s ≈ log₂ log₂ S` and `n ≤ S` these bounds give tree-like
size `exp(O(S (log log S)² / log S))`. This is one `log log S` factor above the BSIW bound
`exp(O(S log log S / log S))`, which BSIW obtain from the Hopcroft–Paul–Valiant
`O(S / log S)` pebbling theorem; that pebbling route (and the asymptotic arithmetic of the
displayed exponent) is not formalized here. The decision-tree height is bounded by the number
`n` of variables of the CNF, so the bounds are stated in terms of `n`.

## References

- Eli Ben-Sasson, Russell Impagliazzo, and Avi Wigderson (2004), *Near optimal separation of
  tree-like and general resolution*, Combinatorica 24(4), 585–603.
- Pavel Pudlák and Russell Impagliazzo (2000), *A lower bound for DLL algorithms for k-SAT*,
  SODA 2000, 128–136.
- Leslie G. Valiant (1977), *Graph-theoretic arguments in low-level complexity*, MFCS 1977.
-/

namespace PNP

namespace BSIWNearOptimalDAGToTreeSim

open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ResolutionDepthAndSearchTreeCore
open PNP.ExistentialPebbleConsistencyCore
open PNP.BSIWGraphPebblingHardDAGCore

/-! ## Section 1: Extensions of partial assignments and clause satisfaction -/

/-- `Ext ρ ρ'`: the partial assignment `ρ'` extends `ρ`. -/
def Ext {n : Nat} (ρ ρ' : PartialAssign n) : Prop :=
  ∀ v b, ρ v = some b → ρ' v = some b

/-- Reflexivity of `Ext`. -/
theorem Ext.refl {n : Nat} (ρ : PartialAssign n) : Ext ρ ρ := fun _ _ h => h

/-- Transitivity of `Ext`. -/
theorem Ext.trans {n : Nat} {ρ₁ ρ₂ ρ₃ : PartialAssign n} (h₁ : Ext ρ₁ ρ₂) (h₂ : Ext ρ₂ ρ₃) :
    Ext ρ₁ ρ₃ := fun v b h => h₂ v b (h₁ v b h)

/-- Setting an unassigned variable extends the partial assignment. -/
theorem Ext.assignSet {n : Nat} {ρ : PartialAssign n} {v : Fin n} (hv : ρ v = none) (b : Bool) :
    Ext ρ (assignSet ρ v b) := by
  intro u c hu
  by_cases huv : u = v
  · subst huv; rw [hv] at hu; cases hu
  · rw [assignSet_ne ρ huv]; exact hu

/-- `SatBy ρ c`: some literal of `c` is made true by `ρ`. -/
def SatBy {n : Nat} (ρ : PartialAssign n) (c : Clause n) : Prop :=
  ∃ l ∈ c, ρ l.var = some l.sign

/-- Satisfaction by a partial assignment is preserved by extension. -/
theorem SatBy.mono {n : Nat} {ρ ρ' : PartialAssign n} {c : Clause n} (h : SatBy ρ c)
    (hext : Ext ρ ρ') : SatBy ρ' c :=
  let ⟨l, hl, hv⟩ := h
  ⟨l, hl, hext _ _ hv⟩

/-- Falsification by a partial assignment is preserved by extension. -/
theorem falsified_mono {n : Nat} {ρ ρ' : PartialAssign n} {c : Clause n}
    (h : c.falsifiedBy ρ = true) (hext : Ext ρ ρ') : c.falsifiedBy ρ' = true :=
  Clause.falsifiedBy_of_sub hext h

/-- No clause is both satisfied and falsified by the same partial assignment. -/
theorem not_satBy_and_falsified {n : Nat} {ρ : PartialAssign n} {c : Clause n}
    (hs : SatBy ρ c) (hf : c.falsifiedBy ρ = true) : False := by
  obtain ⟨l, hl, hv⟩ := hs
  have := (Clause.falsifiedBy_iff ρ c).mp hf l hl
  rw [hv] at this
  cases hsg : l.sign <;> simp [hsg] at this

/-! ## Section 2: Delayer score budgets and leaf counting -/

/-- Partial binomial sum `binSum L k = ∑_{i ≤ k} (L choose i)`. -/
def binSum (L k : Nat) : Nat :=
  ∑ i ∈ Finset.range (k + 1), L.choose i

/-- `binSum 0 k = 1`. -/
theorem binSum_zero_left (k : Nat) : binSum 0 k = 1 := by
  unfold binSum
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; simp

/-- `binSum (L + 1) 0 = 1`. -/
theorem binSum_zero_right (L : Nat) : binSum L 0 = 1 := by
  simp [binSum]

/-- Pascal recurrence for partial binomial sums. -/
theorem binSum_succ_succ (L k : Nat) :
    binSum (L + 1) (k + 1) = binSum L (k + 1) + binSum L k := by
  unfold binSum
  rw [Finset.sum_range_succ' (fun i => (L + 1).choose i)]
  simp only [Nat.choose_succ_succ, Finset.sum_add_distrib, Nat.choose_zero_right]
  rw [Finset.sum_range_succ' (fun i => L.choose i) (k + 1), Nat.choose_zero_right]
  ring

/-- Partial binomial sums are monotone in the ground-set size. -/
theorem binSum_mono_left {L L' : Nat} (k : Nat) (h : L ≤ L') : binSum L k ≤ binSum L' k :=
  Finset.sum_le_sum fun i _ => Nat.choose_le_choose i h

/-- Partial binomial sums are monotone in the cut-off. -/
theorem binSum_mono_right (L : Nat) {k k' : Nat} (h : k ≤ k') : binSum L k ≤ binSum L k' :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))

/-- `binSum L k ≤ 2 ^ L`. -/
theorem binSum_le_two_pow (L k : Nat) : binSum L k ≤ 2 ^ L := by
  induction L generalizing k with
  | zero => rw [binSum_zero_left]; simp
  | succ L ih =>
      cases k with
      | zero => rw [binSum_zero_right]; exact Nat.one_le_two_pow
      | succ k => rw [binSum_succ_succ, pow_succ]; have := ih (k + 1); have := ih k; omega

/-- `DPLLTree.RankLE t k`: the Delayer scores at most `k` points against the Prover strategy `t`.
At each branch one child keeps the budget and the other costs one point. -/
def RankLE {n : Nat} : DPLLTree n → Nat → Prop
  | .falsified _, _ => True
  | .branch _ _ _, 0 => False
  | .branch _ l r, k + 1 => (RankLE l (k + 1) ∧ RankLE r k) ∨ (RankLE l k ∧ RankLE r (k + 1))

/-- Score budgets can be raised by one. -/
theorem RankLE.succ {n : Nat} : ∀ {t : DPLLTree n} {k : Nat}, RankLE t k → RankLE t (k + 1)
  | .falsified _, _, _ => trivial
  | .branch _ _ _, 0, h => absurd h id
  | .branch _ l r, k + 1, h => by
      rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact Or.inl ⟨RankLE.succ hl, RankLE.succ hr⟩
      · exact Or.inr ⟨RankLE.succ hl, RankLE.succ hr⟩

/-- Score budgets are monotone. -/
theorem RankLE.mono {n : Nat} {t : DPLLTree n} {k k' : Nat} (h : RankLE t k) (hk : k ≤ k') :
    RankLE t k' := by
  induction hk with
  | refl => exact h
  | step _ ih => exact RankLE.succ ih

/-- A branch whose two children both have budget `k` has budget `k + 1`. -/
theorem RankLE.branch_of_le {n : Nat} {v : Fin n} {l r : DPLLTree n} {k : Nat}
    (hl : RankLE l k) (hr : RankLE r k) : RankLE (.branch v l r) (k + 1) :=
  Or.inl ⟨RankLE.succ hl, hr⟩

/-- **Leaf counting for score-bounded trees.** A Prover strategy against which the Delayer scores
at most `k` points and whose height is `H` has at most `∑_{i ≤ k} (H choose i)` leaves. -/
theorem leaves_le_binSum {n : Nat} :
    ∀ (t : DPLLTree n) (k : Nat), RankLE t k → t.leaves ≤ binSum (searchDTHeight t) k
  | .falsified _, k, _ => by
      simp only [DPLLTree.leaves, searchDTHeight, binSum_zero_left, le_refl]
  | .branch _ l r, 0, h => absurd h id
  | .branch _ l r, k + 1, h => by
      simp only [DPLLTree.leaves, searchDTHeight]
      have hH : 1 + max (searchDTHeight l) (searchDTHeight r) =
          max (searchDTHeight l) (searchDTHeight r) + 1 := Nat.add_comm _ _
      rw [hH, binSum_succ_succ]
      rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · have h1 := leaves_le_binSum l (k + 1) hl
        have h2 := leaves_le_binSum r k hr
        have h3 := binSum_mono_left (k + 1) (le_max_left (searchDTHeight l) (searchDTHeight r))
        have h4 := binSum_mono_left k (le_max_right (searchDTHeight l) (searchDTHeight r))
        omega
      · have h1 := leaves_le_binSum l k hl
        have h2 := leaves_le_binSum r (k + 1) hr
        have h3 := binSum_mono_left k (le_max_left (searchDTHeight l) (searchDTHeight r))
        have h4 := binSum_mono_left (k + 1) (le_max_right (searchDTHeight l) (searchDTHeight r))
        omega

/-- A valid score-`k` refutation tree from the empty assignment has at most `binSum n k`
leaves, because its height is at most `n`. -/
theorem leaves_le_binSum_n {n : Nat} {cnf : CNF n} {t : DPLLTree n} {k : Nat}
    (hv : t.isValid cnf (emptyAssign n) = true) (hr : RankLE t k) : t.leaves ≤ binSum n k := by
  have hH := dpllTree_height_add_assignCard_le hv
  rw [assignCard_emptyAssign, Nat.add_zero] at hH
  exact le_trans (leaves_le_binSum t k hr) (binSum_mono_left k hH)

/-! ## Section 3: Index access into DAG refutations -/

/-- The `i`-th step of a refutation (a dummy axiom step out of range). -/
def stepAt {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (i : Nat) : DAGResStep n :=
  π.steps.getD i (.axiomClause [])

/-- The clause derived at step `i`. -/
def clAt {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (i : Nat) : Clause n :=
  (stepAt π i).clause

/-- Premise indices of a step. -/
def premsOf {n : Nat} : DAGResStep n → List Nat
  | .axiomClause _ => []
  | .weaken idx _ => [idx]
  | .resolve _ iL iR _ => [iL, iR]

/-- Every step has at most two premises. -/
theorem premsOf_length_le {n : Nat} (s : DAGResStep n) : (premsOf s).length ≤ 2 := by
  cases s <;> simp [premsOf]

/-- Per-index validity extracted from `dagStepsValid`. -/
theorem dagStepsValid_getD {n : Nat} {cnf : CNF n} (d : DAGResStep n) :
    ∀ (prev : List (Clause n)) (ss : List (DAGResStep n)), dagStepsValid cnf prev ss = true →
      ∀ i, i < ss.length →
        (ss.getD i d).isValid cnf (prev ++ (ss.take i).map DAGResStep.clause) = true
  | _, [], _, i, hi => absurd hi (Nat.not_lt_zero i)
  | prev, s :: ss, hv, i, hi => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      cases i with
      | zero => simpa using hv.1
      | succ i =>
          have ih := dagStepsValid_getD d (prev ++ [s.clause]) ss hv.2 i
            (by simp only [List.length_cons] at hi; omega)
          simpa [List.append_assoc] using ih

/-- Step `i < size` is valid relative to the clauses of the earlier steps. -/
theorem stepAt_valid {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) {i : Nat} (hi : i < π.size) :
    (stepAt π i).isValid cnf ((π.steps.map DAGResStep.clause).take i) = true := by
  have := dagStepsValid_getD (.axiomClause []) [] π.steps π.valid i hi
  simpa [stepAt, List.getD_eq_getElem?_getD] using this

/-- Looking up an earlier index in the prefix clause list returns `clAt`. -/
theorem prefix_getElem? {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) {i j : Nat}
    (hi : i ≤ π.size) (hj : j < i) :
    getElem? ((π.steps.map DAGResStep.clause).take i) j = some (clAt π j) := by
  have hjS : j < π.steps.length := by unfold DAGResProof.size at hi; omega
  rw [List.getElem?_take_of_lt hj, List.getElem?_map, List.getElem?_eq_getElem hjS]
  simp [clAt, stepAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjS]

/-- A lookup into the prefix clause list succeeds only for earlier indices. -/
theorem prefix_getElem?_some {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) {i j : Nat}
    (hi : i ≤ π.size) {c : Clause n}
    (h : getElem? ((π.steps.map DAGResStep.clause).take i) j = some c) :
    j < i ∧ c = clAt π j := by
  have hj : j < i := by
    by_contra hcon
    have hlen : ((π.steps.map DAGResStep.clause).take i).length ≤ j := by
      simp only [List.length_map, List.length_take]; omega
    rw [List.getElem?_eq_none hlen] at h
    cases h
  refine ⟨hj, ?_⟩
  rw [prefix_getElem? π hi hj] at h
  exact (Option.some.inj h).symm

/-- Facts about an axiom step. -/
theorem axiom_facts {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) {i : Nat} (hi : i < π.size)
    {c : Clause n} (hs : stepAt π i = .axiomClause c) : c ∈ cnf := by
  have h := stepAt_valid π hi
  rw [hs] at h
  simpa [DAGResStep.isValid] using h

/-- Facts about a weakening step. -/
theorem weaken_facts {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) {i : Nat} (hi : i < π.size)
    {idx : Nat} {c : Clause n} (hs : stepAt π i = .weaken idx c) :
    idx < i ∧ ∀ l ∈ clAt π idx, l ∈ c := by
  have h := stepAt_valid π hi
  rw [hs] at h
  simp only [DAGResStep.isValid] at h
  split at h
  · cases h
  · rename_i c₀ hget
    obtain ⟨hlt, rfl⟩ := prefix_getElem?_some π hi.le hget
    simpa [List.all_eq_true] using And.intro hlt h

/-- Facts about a resolution step. -/
theorem resolve_facts {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) {i : Nat} (hi : i < π.size)
    {v : Fin n} {iL iR : Nat} {c : Clause n} (hs : stepAt π i = .resolve v iL iR c) :
    iL < i ∧ iR < i ∧ (∀ l ∈ clAt π iL, l = ⟨v, true⟩ ∨ l ∈ c) ∧
      (∀ l ∈ clAt π iR, l = ⟨v, false⟩ ∨ l ∈ c) := by
  have h := stepAt_valid π hi
  rw [hs] at h
  simp only [DAGResStep.isValid] at h
  split at h
  · rename_i cL cR hL hR
    obtain ⟨hltL, rfl⟩ := prefix_getElem?_some π hi.le hL
    obtain ⟨hltR, rfl⟩ := prefix_getElem?_some π hi.le hR
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
    exact ⟨hltL, hltR, h.1.2, h.2⟩
  · cases h

/-- Premise indices of in-range steps point to earlier steps. -/
theorem premsOf_lt {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) {i : Nat} (hi : i < π.size) :
    ∀ u ∈ premsOf (stepAt π i), u < i := by
  intro u hu
  cases hs : stepAt π i with
  | axiomClause c => rw [hs] at hu; simp [premsOf] at hu
  | weaken idx c =>
      rw [hs] at hu
      simp only [premsOf, List.mem_singleton] at hu
      subst hu
      exact (weaken_facts π hi hs).1
  | resolve v iL iR c =>
      rw [hs] at hu
      simp only [premsOf, List.mem_cons, List.not_mem_nil, or_false] at hu
      obtain ⟨h1, h2, _⟩ := resolve_facts π hi hs
      rcases hu with rfl | rfl
      · exact h1
      · exact h2

/-- The premise DAG of a refutation, as an index DAG. -/
def proofDAG {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : IdxDAG where
  size := π.size
  preds := fun i => premsOf (stepAt π i)
  pred_lt := fun _ hi => premsOf_lt π hi

/-- The premise DAG has fan-in at most `2`. -/
theorem proofDAG_preds_length_le {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (i : Nat) :
    ((proofDAG π).preds i).length ≤ 2 :=
  premsOf_length_le _

/-- A refutation has at least one step. -/
theorem size_pos {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : 0 < π.size := by
  unfold DAGResProof.size
  exact List.length_pos_of_ne_nil π.nonempty

/-- The last step of a refutation derives the empty clause. -/
theorem clAt_last {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : clAt π (π.size - 1) = [] := by
  have hlast := π.last_nil
  rw [List.getLast_eq_getElem] at hlast
  have hlt : π.size - 1 < π.steps.length := by
    have := size_pos π; unfold DAGResProof.size at this ⊢; omega
  simp only [clAt, stepAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    Option.getD_some]
  simpa [DAGResProof.size] using hlast

/-! ## Section 4: The falsified-clause walk -/

/-- The falsified-clause walk from step `i` under `ρ`, with fuel `f`. Premises in the cut set `K`
are replaced by dummy leaves (they are unreachable under the walk invariant). -/
def walk {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (K : Finset Nat) :
    Nat → Nat → PartialAssign n → DPLLTree n
  | 0, _, _ => .falsified []
  | f + 1, i, ρ =>
      if i < π.size then
        match stepAt π i with
        | .axiomClause c => .falsified c
        | .weaken idx _ => if idx ∈ K then .falsified [] else walk π K f idx ρ
        | .resolve v iL iR _ =>
            match ρ v with
            | some false => if iL ∈ K then .falsified [] else walk π K f iL ρ
            | some true => if iR ∈ K then .falsified [] else walk π K f iR ρ
            | none =>
                .branch v
                  (if iL ∈ K then .falsified [] else walk π K f iL (assignSet ρ v false))
                  (if iR ∈ K then .falsified [] else walk π K f iR (assignSet ρ v true))
      else .falsified []

/-- Invariant of the walk at step `i`: the clause of step `i` is falsified by `ρ`, and every cut
clause with a smaller index is satisfied by `ρ`. -/
def WalkInv {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (K : Finset Nat) (i : Nat)
    (ρ : PartialAssign n) : Prop :=
  i < π.size ∧ (clAt π i).falsifiedBy ρ = true ∧ ∀ j ∈ K, j < i → SatBy ρ (clAt π j)

/-- A premise clause contained in `c ∪ {lit}` is falsified when `c` and `lit` are. -/
theorem falsified_of_sub_insert {n : Nat} {ρ : PartialAssign n} {c c' : Clause n} {v : Fin n}
    {b : Bool} (hsub : ∀ l ∈ c', l = ⟨v, b⟩ ∨ l ∈ c) (hc : c.falsifiedBy ρ = true)
    (hv : ρ v = some (!b)) : c'.falsifiedBy ρ = true := by
  refine (Clause.falsifiedBy_iff ρ c').mpr fun l hl => ?_
  rcases hsub l hl with rfl | hmem
  · exact hv
  · exact (Clause.falsifiedBy_iff ρ c).mp hc l hmem

/-- After setting an unassigned variable, a falsified clause stays falsified. -/
theorem falsified_assignSet {n : Nat} {ρ : PartialAssign n} {c : Clause n} {v : Fin n}
    (hv : ρ v = none) (b : Bool) (hc : c.falsifiedBy ρ = true) :
    c.falsifiedBy (assignSet ρ v b) = true :=
  falsified_mono hc (Ext.assignSet hv b)

/-- The walk invariant transfers to a premise clause. -/
theorem walkInv_premise {n : Nat} {cnf : CNF n} {π : DAGResProof cnf} {K : Finset Nat}
    {i j : Nat} {ρ ρ' : PartialAssign n} (hinv : WalkInv π K i ρ) (hji : j < i)
    (hext : Ext ρ ρ') (hf : (clAt π j).falsifiedBy ρ' = true) : WalkInv π K j ρ' :=
  ⟨by have := hinv.1; omega, hf, fun j' hj' hlt => (hinv.2.2 j' hj' (by omega)).mono hext⟩

/-- **Validity of the walk.** Under the walk invariant, `walk` is a valid DPLL tree. -/
theorem walk_valid {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (K : Finset Nat) :
    ∀ (f i : Nat) (ρ : PartialAssign n), i < f → WalkInv π K i ρ →
      (walk π K f i ρ).isValid cnf ρ = true := by
  intro f
  induction f with
  | zero => intro i ρ hi; omega
  | succ f ih =>
      intro i ρ hif hinv
      have hiS := hinv.1
      have hfal := hinv.2.1
      -- A cut premise would be both satisfied and falsified.
      have hcut : ∀ {j : Nat} {ρ' : PartialAssign n}, j ∈ K → j < i → Ext ρ ρ' →
          (clAt π j).falsifiedBy ρ' = true → False := fun hjK hji hext hf =>
        not_satBy_and_falsified ((hinv.2.2 _ hjK hji).mono hext) hf
      simp only [walk, hiS, ↓reduceIte]
      cases hs : stepAt π i with
      | axiomClause c =>
          have hc := axiom_facts π hiS hs
          have hfc : c.falsifiedBy ρ = true := by
            simpa [clAt, hs, DAGResStep.clause] using hfal
          simp [DPLLTree.isValid, hc, hfc]
      | weaken idx c =>
          obtain ⟨hlt, hsub⟩ := weaken_facts π hiS hs
          have hfc : c.falsifiedBy ρ = true := by
            simpa [clAt, hs, DAGResStep.clause] using hfal
          have hfi : (clAt π idx).falsifiedBy ρ = true :=
            (Clause.falsifiedBy_iff ρ _).mpr fun l hl =>
              (Clause.falsifiedBy_iff ρ c).mp hfc l (hsub l hl)
          simp only
          split
          · exact absurd (hcut (by assumption) hlt (Ext.refl ρ) hfi) id
          · exact ih idx ρ (by omega) (walkInv_premise hinv hlt (Ext.refl ρ) hfi)
      | resolve v iL iR c =>
          obtain ⟨hltL, hltR, hsubL, hsubR⟩ := resolve_facts π hiS hs
          have hfc : c.falsifiedBy ρ = true := by
            simpa [clAt, hs, DAGResStep.clause] using hfal
          simp only
          cases hv : ρ v with
          | some b =>
              cases b with
              | false =>
                  have hfL : (clAt π iL).falsifiedBy ρ = true :=
                    falsified_of_sub_insert hsubL hfc (by simpa using hv)
                  simp only
                  split
                  · exact absurd (hcut (by assumption) hltL (Ext.refl ρ) hfL) id
                  · exact ih iL ρ (by omega) (walkInv_premise hinv hltL (Ext.refl ρ) hfL)
              | true =>
                  have hfR : (clAt π iR).falsifiedBy ρ = true :=
                    falsified_of_sub_insert hsubR hfc (by simpa using hv)
                  simp only
                  split
                  · exact absurd (hcut (by assumption) hltR (Ext.refl ρ) hfR) id
                  · exact ih iR ρ (by omega) (walkInv_premise hinv hltR (Ext.refl ρ) hfR)
          | none =>
              have hfL : (clAt π iL).falsifiedBy (assignSet ρ v false) = true :=
                falsified_of_sub_insert hsubL (falsified_assignSet hv false hfc)
                  (by simp)
              have hfR : (clAt π iR).falsifiedBy (assignSet ρ v true) = true :=
                falsified_of_sub_insert hsubR (falsified_assignSet hv true hfc)
                  (by simp)
              simp only [DPLLTree.isValid, hv, Option.isNone_none, Bool.true_and,
                Bool.and_eq_true]
              constructor
              · split
                · exact absurd (hcut (by assumption) hltL (Ext.assignSet hv false) hfL) id
                · exact ih iL _ (by omega) (walkInv_premise hinv hltL (Ext.assignSet hv false) hfL)
              · split
                · exact absurd (hcut (by assumption) hltR (Ext.assignSet hv true) hfR) id
                · exact ih iR _ (by omega) (walkInv_premise hinv hltR (Ext.assignSet hv true) hfR)

/-- **Score of the walk.** If `ht` strictly increases along every premise edge whose tail is
outside `K`, the Delayer scores at most `ht i + 1` points against the walk from `i`. -/
theorem walk_rank {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (K : Finset Nat) (ht : Nat → Nat)
    (hcut : ∀ i, i < π.size → ∀ u ∈ premsOf (stepAt π i), u ∉ K → ht u < ht i) :
    ∀ (f i : Nat) (ρ : PartialAssign n), RankLE (walk π K f i ρ) (ht i + 1) := by
  intro f
  induction f with
  | zero => intro i ρ; trivial
  | succ f ih =>
      intro i ρ
      by_cases hiS : i < π.size
      · simp only [walk, hiS, ↓reduceIte]
        have hc := hcut i hiS
        cases hs : stepAt π i with
        | axiomClause c => trivial
        | weaken idx c =>
            rw [hs] at hc
            simp only
            split
            · trivial
            · rename_i hK
              exact (ih idx ρ).mono (by have := hc idx (by simp [premsOf]) hK; omega)
        | resolve v iL iR c =>
            rw [hs] at hc
            have hL : iL ∉ K → ht iL < ht i := hc iL (by simp [premsOf])
            have hR : iR ∉ K → ht iR < ht i := hc iR (by simp [premsOf])
            simp only
            -- Each child (walk or dummy leaf) has budget `ht i`.
            have childL : ∀ ρ', RankLE
                (if iL ∈ K then (.falsified [] : DPLLTree n) else walk π K f iL ρ') (ht i) := by
              intro ρ'
              split
              · trivial
              · rename_i hK; exact (ih iL ρ').mono (by have := hL hK; omega)
            have childR : ∀ ρ', RankLE
                (if iR ∈ K then (.falsified [] : DPLLTree n) else walk π K f iR ρ') (ht i) := by
              intro ρ'
              split
              · trivial
              · rename_i hK; exact (ih iR ρ').mono (by have := hR hK; omega)
            cases hv : ρ v with
            | some b =>
                cases b
                · exact (childL ρ).succ
                · exact (childR ρ).succ
            | none => exact RankLE.branch_of_le (childL _) (childR _)
      · simp only [walk, hiS, ↓reduceIte]; trivial

/-! ## Section 5: Clause evaluation and the evaluation phase -/

/-- Evaluate the literals `ls` one at a time under `ρ`: continue with `kS` as soon as a literal is
true, and with `kF` once every literal is false. -/
def evalLits {n : Nat} (kF kS : PartialAssign n → DPLLTree n) :
    List (Lit n) → PartialAssign n → DPLLTree n
  | [], ρ => kF ρ
  | l :: ls, ρ =>
      match ρ l.var with
      | some b => if b = l.sign then kS ρ else evalLits kF kS ls ρ
      | none =>
          if l.sign then
            .branch l.var (evalLits kF kS ls (assignSet ρ l.var false)) (kS (assignSet ρ l.var true))
          else
            .branch l.var (kS (assignSet ρ l.var false)) (evalLits kF kS ls (assignSet ρ l.var true))

/-- **Validity of clause evaluation.** If `kF` is valid on every extension falsifying `ls` and
`kS` is valid on every extension satisfying `ls`, then evaluating `ls` is valid. -/
theorem evalLits_valid {n : Nat} {cnf : CNF n} (kF kS : PartialAssign n → DPLLTree n) :
    ∀ (ls : List (Lit n)) (ρ : PartialAssign n),
      (∀ ρ', Ext ρ ρ' → (∀ l ∈ ls, ρ' l.var = some (!l.sign)) → (kF ρ').isValid cnf ρ' = true) →
      (∀ ρ', Ext ρ ρ' → (∃ l ∈ ls, ρ' l.var = some l.sign) → (kS ρ').isValid cnf ρ' = true) →
      (evalLits kF kS ls ρ).isValid cnf ρ = true
  | [], ρ, hF, _ => hF ρ (Ext.refl ρ) (by simp)
  | l :: ls, ρ, hF, hS => by
      simp only [evalLits]
      cases hv : ρ l.var with
      | some b =>
          simp only
          split
          · rename_i hb
            exact hS ρ (Ext.refl ρ) ⟨l, List.mem_cons_self, by rw [hv, hb]⟩
          · rename_i hb
            have hb' : b = !l.sign := by cases b <;> cases hl : l.sign <;> simp_all
            refine evalLits_valid kF kS ls ρ (fun ρ' hext hall => ?_) (fun ρ' hext hex => ?_)
            · refine hF ρ' hext fun l' hl' => ?_
              rcases List.mem_cons.mp hl' with rfl | hmem
              · rw [hext _ _ hv, hb']
              · exact hall l' hmem
            · obtain ⟨l', hl', hv'⟩ := hex
              exact hS ρ' hext ⟨l', List.mem_cons_of_mem _ hl', hv'⟩
      | none =>
          simp only
          have hext0 := Ext.assignSet hv false
          have hext1 := Ext.assignSet hv true
          split
          · rename_i hsg
            simp only [DPLLTree.isValid, hv, Option.isNone_none, Bool.true_and, Bool.and_eq_true]
            constructor
            · refine evalLits_valid kF kS ls _ (fun ρ' hext hall => ?_) (fun ρ' hext hex => ?_)
              · refine hF ρ' (hext0.trans hext) fun l' hl' => ?_
                rcases List.mem_cons.mp hl' with rfl | hmem
                · rw [hext _ _ (assignSet_self ρ _ false), hsg]; rfl
                · exact hall l' hmem
              · obtain ⟨l', hl', hv'⟩ := hex
                exact hS ρ' (hext0.trans hext) ⟨l', List.mem_cons_of_mem _ hl', hv'⟩
            · exact hS _ hext1 ⟨l, List.mem_cons_self, by rw [assignSet_self, hsg]⟩
          · rename_i hsg
            have hsg' : l.sign = false := by simpa using hsg
            simp only [DPLLTree.isValid, hv, Option.isNone_none, Bool.true_and, Bool.and_eq_true]
            constructor
            · exact hS _ hext0 ⟨l, List.mem_cons_self, by rw [assignSet_self, hsg']⟩
            · refine evalLits_valid kF kS ls _ (fun ρ' hext hall => ?_) (fun ρ' hext hex => ?_)
              · refine hF ρ' (hext1.trans hext) fun l' hl' => ?_
                rcases List.mem_cons.mp hl' with rfl | hmem
                · rw [hext _ _ (assignSet_self ρ _ true), hsg']; rfl
                · exact hall l' hmem
              · obtain ⟨l', hl', hv'⟩ := hex
                exact hS ρ' (hext1.trans hext) ⟨l', List.mem_cons_of_mem _ hl', hv'⟩

/-- **Score of clause evaluation.** Evaluating a clause costs the Delayer at most one point:
the satisfying branch has budget `k` and the continuing branch keeps budget `k + 1`. -/
theorem evalLits_rank {n : Nat} (kF kS : PartialAssign n → DPLLTree n) (k : Nat)
    (hF : ∀ ρ, RankLE (kF ρ) (k + 1)) (hS : ∀ ρ, RankLE (kS ρ) k) :
    ∀ (ls : List (Lit n)) (ρ : PartialAssign n), RankLE (evalLits kF kS ls ρ) (k + 1)
  | [], ρ => hF ρ
  | l :: ls, ρ => by
      simp only [evalLits]
      cases ρ l.var with
      | some b =>
          simp only
          split
          · exact (hS ρ).succ
          · exact evalLits_rank kF kS k hF hS ls ρ
      | none =>
          simp only
          split
          · exact Or.inl ⟨evalLits_rank kF kS k hF hS ls _, hS _⟩
          · exact Or.inr ⟨hS _, evalLits_rank kF kS k hF hS ls _⟩

/-- The evaluation phase: evaluate the cut clauses `js` in order; on the first falsified one,
start the walk there; if all are satisfied, start the walk at the final empty clause. -/
def phase {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (K : Finset Nat) :
    List Nat → PartialAssign n → DPLLTree n
  | [], ρ => walk π K π.size (π.size - 1) ρ
  | j :: js, ρ =>
      evalLits (fun ρ' => walk π K π.size j ρ') (fun ρ' => phase π K js ρ') (clAt π j) ρ

/-- Invariant of the evaluation phase: the remaining cut indices `js` are increasing and in range,
and every in-range cut clause not in `js` is already satisfied. -/
def PhaseInv {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (K : Finset Nat) (js : List Nat)
    (ρ : PartialAssign n) : Prop :=
  js.Pairwise (· < ·) ∧ (∀ j ∈ js, j < π.size) ∧
    ∀ j ∈ K, j < π.size → j ∉ js → SatBy ρ (clAt π j)

/-- **Validity of the evaluation phase.** -/
theorem phase_valid {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (K : Finset Nat) :
    ∀ (js : List Nat) (ρ : PartialAssign n), PhaseInv π K js ρ →
      (phase π K js ρ).isValid cnf ρ = true
  | [], ρ, hinv => by
      have hpos := size_pos π
      refine walk_valid π K π.size (π.size - 1) ρ (by omega) ⟨by omega, ?_, ?_⟩
      · rw [clAt_last]; rfl
      · intro j hj hlt
        exact hinv.2.2 j hj (by omega) (by simp)
  | j :: js, ρ, hinv => by
      obtain ⟨hpw, hmem, hsat⟩ := hinv
      have hjS : j < π.size := hmem j List.mem_cons_self
      have hgt : ∀ j' ∈ js, j < j' := (List.pairwise_cons.mp hpw).1
      refine evalLits_valid _ _ (clAt π j) ρ (fun ρ' hext hall => ?_) (fun ρ' hext hex => ?_)
      · refine walk_valid π K π.size j ρ' hjS ⟨hjS, (Clause.falsifiedBy_iff ρ' _).mpr hall, ?_⟩
        intro j' hj' hlt
        refine (hsat j' hj' (by omega) ?_).mono hext
        intro hin
        rcases List.mem_cons.mp hin with rfl | hin'
        · omega
        · have := hgt j' hin'; omega
      · refine phase_valid π K js ρ' ⟨(List.pairwise_cons.mp hpw).2,
          fun j' hj' => hmem j' (List.mem_cons_of_mem _ hj'), ?_⟩
        intro j' hj' hlt hnot
        by_cases hjj : j' = j
        · subst hjj; exact hex
        · refine (hsat j' hj' hlt ?_).mono hext
          intro hin
          rcases List.mem_cons.mp hin with h | h
          · exact hjj h
          · exact hnot h

/-- **Score of the evaluation phase.** If the walk has budget `D`, the phase over `js` has budget
`js.length + D`. -/
theorem phase_rank {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (K : Finset Nat) (D : Nat)
    (hwalk : ∀ i ρ, RankLE (walk π K π.size i ρ) D) :
    ∀ (js : List Nat) (ρ : PartialAssign n), RankLE (phase π K js ρ) (js.length + D)
  | [], ρ => by simp only [phase, List.length_nil, Nat.zero_add]; exact hwalk _ ρ
  | j :: js, ρ => by
      simp only [phase, List.length_cons]
      have heq : js.length + 1 + D = (js.length + D) + 1 := by omega
      rw [heq]
      exact evalLits_rank _ _ _ (fun ρ' => (hwalk j ρ').mono (by omega))
        (fun ρ' => phase_rank π K D hwalk js ρ') _ ρ

/-! ## Section 6: The cut simulation theorem -/

/-- The increasing list of in-range cut indices. -/
def cutList {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (K : Finset Nat) : List Nat :=
  (List.range π.size).filter (fun j => decide (j ∈ K))

/-- The initial phase invariant holds for `cutList`. -/
theorem cutList_phaseInv {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (K : Finset Nat)
    (ρ : PartialAssign n) : PhaseInv π K (cutList π K) ρ := by
  refine ⟨List.Pairwise.filter _ List.pairwise_lt_range, ?_, ?_⟩
  · intro j hj
    simp only [cutList, List.mem_filter, List.mem_range] at hj
    exact hj.1
  · intro j hj hlt hnot
    exfalso
    apply hnot
    simp [cutList, List.mem_filter, List.mem_range, hlt, hj]

/-- `cutList` has at most `K.card` entries. -/
theorem cutList_length_le {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (K : Finset Nat) :
    (cutList π K).length ≤ K.card := by
  have hnd : (cutList π K).Nodup := (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  apply Finset.card_le_card
  intro j hj
  simp only [cutList, List.mem_toFinset, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hj
  exact hj.2

/-- **Cut simulation (DPLL form).** For any cut set `K` and cut height bounded by `D` on the
premise DAG of `π`, the search problem of `cnf` has a decision tree with at most
`binSum n (K.card + D)` leaves. -/
theorem dagRes_to_dpll_cut {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (K : Finset Nat)
    (D : Nat) (ht : Nat → Nat) (hcut : IsCutHeight (proofDAG π) K D ht) :
    ∃ d : DPLLRefutation cnf, d.tree.leaves ≤ binSum n (K.card + D) := by
  let t := phase π K (cutList π K) (emptyAssign n)
  have hv : t.isValid cnf (emptyAssign n) = true :=
    phase_valid π K (cutList π K) _ (cutList_phaseInv π K _)
  have hwalk : ∀ i ρ, RankLE (walk π K π.size i ρ) D := fun i ρ =>
    (walk_rank π K ht (fun i hi u hu hK => hcut.2 i hi u hu hK) π.size i ρ).mono
      (by have := hcut.1 i; omega)
  have hr : RankLE t ((cutList π K).length + D) := phase_rank π K D hwalk _ _
  refine ⟨⟨t, hv⟩, le_trans (leaves_le_binSum_n hv hr) (binSum_mono_right n ?_)⟩
  have := cutList_length_le π K
  omega

/-- **Cut simulation (tree-like resolution form).** For any cut set `K` and cut height bounded by
`D` on the premise DAG of `π`, `cnf` has a tree-like refutation with at most
`binSum n (K.card + D)` leaves. -/
theorem dagRes_to_treeRes_cut {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (K : Finset Nat)
    (D : Nat) (ht : Nat → Nat) (hcut : IsCutHeight (proofDAG π) K D ht) :
    ∃ T : TreeResProof cnf, T.tree.leaves ≤ binSum n (K.card + D) := by
  obtain ⟨d, hd⟩ := dagRes_to_dpll_cut π K D ht hcut
  exact ⟨d.toTreeRes, le_trans (dpllToTreeRes_leaves_le d.tree (emptyAssign n)) hd⟩

/-- A tree-like derivation with `L` leaves has exactly `2 * L - 1` nodes. -/
theorem treeRes_size_add_one {n : Nat} (t : TreeResTree n) : t.size + 1 = 2 * t.leaves := by
  induction t with
  | leaf _ => rfl
  | resolve _ _ l r ihL ihR => simp only [TreeResTree.size, TreeResTree.leaves]; omega

/-- **Unwinding bound recovered.** With an empty cut set, the index order gives the classical
bound: every refutation of size `S` yields a tree-like refutation with at most `binSum n S`
leaves (in particular at most `2 ^ n`). -/
theorem dagRes_to_treeRes_unwind {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    ∃ T : TreeResProof cnf, T.tree.leaves ≤ binSum n π.size ∧ T.tree.leaves ≤ 2 ^ n := by
  have hcut := isCutHeight_index (proofDAG π) π.size le_rfl (size_pos π)
  obtain ⟨T, hT⟩ := dagRes_to_treeRes_cut π ∅ π.size _ hcut
  rw [Finset.card_empty, Nat.zero_add] at hT
  exact ⟨T, hT, le_trans hT (binSum_le_two_pow n _)⟩

/-- **BSIW-style simulation via Valiant depth reduction.** For every refutation `π` of size
`S ≤ 2 ^ r` and every `s ≤ r`, there is a cut size `k` with `k * (r - s + 1) ≤ 2 * s * S` and a
tree-like refutation with at most `binSum n (k + 2 ^ (r - s))` leaves. -/
theorem bsiw_dagRes_to_treeRes_valiant {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (r s : Nat)
    (hS : π.size ≤ 2 ^ r) (hs : s ≤ r) :
    ∃ (T : TreeResProof cnf) (k : Nat), k * (r - s + 1) ≤ 2 * s * π.size ∧
      T.tree.leaves ≤ binSum n (k + 2 ^ (r - s)) := by
  obtain ⟨K, ht, hcard, hcut⟩ :=
    valiant_depth_reduction_fanin2 (proofDAG π) (proofDAG_preds_length_le π) r hS s hs
  obtain ⟨T, hT⟩ := dagRes_to_treeRes_cut π K _ ht hcut
  exact ⟨T, K.card, hcard, hT⟩

/-! ## Section 7: Real-valued estimate of partial binomial sums -/

/-- **Partial binomial sum estimate.** For `1 ≤ m ≤ L`, `∑_{i ≤ m} (L choose i) ≤ (e L / m) ^ m`. -/
theorem binSum_le_exp_bound (L m : Nat) (hm : 1 ≤ m) (hmL : m ≤ L) :
    (binSum L m : ℝ) ≤ (Real.exp 1 * L / m) ^ m := by
  have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set x : ℝ := (m : ℝ) / L with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hL]; exact_mod_cast hmL
  -- `binSum · x^m ≤ ∑_{i ≤ m} C(L,i) x^i ≤ (1 + x)^L ≤ exp(m)`.
  have hstep1 : (binSum L m : ℝ) * x ^ m ≤
      ∑ i ∈ Finset.range (m + 1), (L.choose i : ℝ) * x ^ i := by
    unfold binSum
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ m := by have := Finset.mem_range.mp hi; omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0 hx1 hi') (by positivity)
  have hstep2 : ∑ i ∈ Finset.range (m + 1), (L.choose i : ℝ) * x ^ i ≤
      ∑ i ∈ Finset.range (L + 1), (L.choose i : ℝ) * x ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun i _ _ => by positivity)
  have hbinom : ∑ i ∈ Finset.range (L + 1), (L.choose i : ℝ) * x ^ i = (x + 1) ^ L := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [one_pow, mul_comm]
  have hstep3 : (x + 1) ^ L ≤ Real.exp 1 ^ m := by
    have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    calc (x + 1) ^ L ≤ Real.exp x ^ L := pow_le_pow_left₀ (by positivity) h1 L
      _ = Real.exp (L * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp 1 ^ m := by
          rw [hx, mul_div_cancel₀ _ hL.ne', ← Real.exp_nat_mul, mul_one]
  have hmain : (binSum L m : ℝ) * x ^ m ≤ Real.exp 1 ^ m := by linarith
  have hxpos : 0 < x ^ m := by positivity
  have hrw : (Real.exp 1 * L / m) ^ m = Real.exp 1 ^ m / x ^ m := by
    rw [hx, div_pow, div_pow, mul_pow]
    field_simp
  rw [hrw, le_div_iff₀ hxpos]
  exact hmain

/-- **Real-valued BSIW-style size bound.** For every refutation `π` of size `S ≤ 2 ^ r`, every
`s ≤ r`, and every `m` with `2 * s * S / (r - s + 1) + 2 ^ (r - s) ≤ m ≤ n`, there is a tree-like
refutation with at most `(e * n / m) ^ m` leaves. -/
theorem bsiw_dagRes_to_treeRes_real_bound {n : Nat} {cnf : CNF n} (π : DAGResProof cnf)
    (r s m : Nat) (hS : π.size ≤ 2 ^ r) (hs : s ≤ r)
    (hm : 2 * s * π.size / (r - s + 1) + 2 ^ (r - s) ≤ m) (hmn : m ≤ n) :
    ∃ T : TreeResProof cnf, (T.tree.leaves : ℝ) ≤ (Real.exp 1 * n / m) ^ m := by
  obtain ⟨T, k, hk, hT⟩ := bsiw_dagRes_to_treeRes_valiant π r s hS hs
  have hkdiv : k ≤ 2 * s * π.size / (r - s + 1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr hk
  have hm1 : 1 ≤ m := le_trans Nat.one_le_two_pow (le_trans (Nat.le_add_left _ _) hm)
  have hle : T.tree.leaves ≤ binSum n m := le_trans hT (binSum_mono_right n (by omega))
  refine ⟨T, le_trans (by exact_mod_cast hle) (binSum_le_exp_bound n m hm1 hmn)⟩

/-- **Bundled simulation results.** Cut simulation, the unwinding bound, the Valiant-based
BSIW-style bound, and the real-valued estimate. -/
theorem bsiw_dag_to_tree_simulation_summary :
    (∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (K : Finset Nat) (D : Nat)
      (ht : Nat → Nat), IsCutHeight (proofDAG π) K D ht →
        ∃ T : TreeResProof cnf, T.tree.leaves ≤ binSum n (K.card + D)) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf),
      ∃ T : TreeResProof cnf, T.tree.leaves ≤ binSum n π.size ∧ T.tree.leaves ≤ 2 ^ n) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (r s : Nat), π.size ≤ 2 ^ r → s ≤ r →
      ∃ (T : TreeResProof cnf) (k : Nat), k * (r - s + 1) ≤ 2 * s * π.size ∧
        T.tree.leaves ≤ binSum n (k + 2 ^ (r - s))) ∧
    (∀ L m : Nat, 1 ≤ m → m ≤ L → (binSum L m : ℝ) ≤ (Real.exp 1 * L / m) ^ m) :=
  ⟨fun π K D ht h => dagRes_to_treeRes_cut π K D ht h,
   fun π => dagRes_to_treeRes_unwind π,
   fun π r s hS hs => bsiw_dagRes_to_treeRes_valiant π r s hS hs,
   binSum_le_exp_bound⟩

end BSIWNearOptimalDAGToTreeSim

end PNP
