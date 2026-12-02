/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AtseriasDalmauWidthDuality
import PNP.BSWWidthBoundedResAutomator
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The Atserias–Lauria–Nordström Relativized Pigeonhole / Layered-Clique Formula

This module defines the CNF family used for the Atserias–Lauria–Nordström theorem that narrow
Resolution proofs may be maximally long, proves its exact satisfiability semantics, and proves
that it always has a narrow `DAGRes` refutation of width `O(k)` and size `N^{O(k)}`.

## The formula

The formula `alnCNF k m h` has `k` *slots* (layers), each slot `u` owning a block of `m`
candidate *pigeons* `(u, j)`, and `h` *holes*. It asserts that every slot selects one pigeon of
its block and that the selected pigeons can be sent to pairwise different holes. Equivalently,
it asserts that the `k`-partite graph with layers `{u} × [m] × [h]`, where `(u, j, w)` and
`(u', j', w')` are adjacent iff `u ≠ u'` and `w ≠ w'`, contains a transversal `k`-clique. That
graph has clique number `h`, so the formula is unsatisfiable exactly when `h < k`
(`alnCNF_unsat_iff`).

The variables are:

* `p u j` — slot `u` selects pigeon `j` of its block (the relativization selector);
* `y u j` — the selection of slot `u` is `≥ j` (an extension chain that splits the wide
  "some pigeon is selected" constraint into clauses of width at most `3`);
* `q u j w` — pigeon `(u, j)` is sent to hole `w`.

The clauses are:

* `[y u 0]` and `[¬y u j, p u j, y u (j+1)]` (the last chain clause omits `y u m`);
* `[¬p u j, q u j 0, …, q u j (h-1)]` (a selected pigeon has a hole);
* `[¬p u j, ¬p u' j', ¬q u j w, ¬q u' j' w]` for `u ≠ u'` (hole collisions are forbidden).

Every clause has width at most `max 4 (h + 1)`. This is the block-structured ("layered")
variant of the relativized pigeonhole principle `RPHP^{k,n}_{k-1}` of Atserias, Lauria, and
Nordström: there the `k` selected pigeons range over a common universe of `n` pigeons and
injectivity of the selection is enforced by extra clauses, while here each slot selects inside
its own block, so injectivity of the selection is automatic.

## Main results

* `mem_alnCNF` — exact clause-membership characterization.
* `alnCNF_satisfiable_iff` / `alnCNF_unsat_iff` / `alnCNF_unsat_iff_no_layeredClique` — for
  `1 ≤ m`, the formula is satisfiable iff a transversal layered clique exists iff `k ≤ h`.
* `alnCNF_no_consistency_family` — for `1 ≤ m` and `h < k`, Spoiler wins the existential
  `(2k + h + 3)`-pebble game: no `KConsistencyFamily` of that size exists.
* `alnCNF_narrow_refutation` — for `1 ≤ m` and `h < k`, there is a `DAGResProof` of
  width `≤ 2k + h + 2` (via the Atserias–Dalmau width duality).
* `alnCNF_narrow_and_short_refutation` — the same refutation can be chosen with size at most
  `(2N + 1) ^ (2k + h + 3)` where `N = alnN k m h = k * (m * (h + 2))` (via the
  width-bounded saturation search), i.e. size `N^{O(k)}`.

## References

* Albert Atserias, Massimo Lauria, and Jakob Nordström, *Narrow proofs may be maximally long*,
  ACM Transactions on Computational Logic 17(3), Article 19, 2016 (conference version in CCC
  2014).
* Albert Atserias and Víctor Dalmau, *A combinatorial characterization of resolution width*,
  Journal of Computer and System Sciences 74(3):323–334, 2008.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ALNRelativizedCliqueCNFCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.BSWWidthBoundedResAutomator

/-! ## Section 1: Variable layout -/

/-- Number of variables of `alnCNF k m h`: each of the `k * m` pigeons `(u, j)` owns one
selector variable `p u j`, one chain variable `y u j`, and `h` hole variables `q u j w`. -/
def alnN (k m h : Nat) : Nat := k * (m * (h + 2))

/-- Encode the triple `(u, j, t)` as a variable index: `t = 0` is the selector `p u j`,
`t = 1` is the chain variable `y u j`, and `t = w + 2` is the hole variable `q u j w`. -/
def vIdx {k m h : Nat} (u : Fin k) (j : Fin m) (t : Fin (h + 2)) : Fin (alnN k m h) :=
  finProdFinEquiv (u, finProdFinEquiv (j, t))

/-- Decode a variable index into its triple `(slot, pigeon, kind)`; inverse of `vIdx`. -/
def vDec {k m h : Nat} (v : Fin (alnN k m h)) : Fin k × Fin m × Fin (h + 2) :=
  ((finProdFinEquiv.symm v).1, finProdFinEquiv.symm (finProdFinEquiv.symm v).2)

/-- Decoding inverts encoding. -/
@[simp] theorem vDec_vIdx {k m h : Nat} (u : Fin k) (j : Fin m) (t : Fin (h + 2)) :
    vDec (vIdx u j t) = (u, j, t) := by
  simp [vDec, vIdx]

/-- Encoding inverts decoding. -/
theorem vIdx_vDec {k m h : Nat} (v : Fin (alnN k m h)) :
    vIdx (vDec v).1 (vDec v).2.1 (vDec v).2.2 = v := by
  simp only [vDec, vIdx]
  rw [Equiv.apply_symm_apply, Prod.mk.eta]
  exact Equiv.apply_symm_apply finProdFinEquiv v

/-- `vIdx` is injective in all three coordinates. -/
theorem vIdx_eq_iff {k m h : Nat} {u u' : Fin k} {j j' : Fin m} {t t' : Fin (h + 2)} :
    vIdx u j t = vIdx u' j' t' ↔ u = u' ∧ j = j' ∧ t = t' := by
  constructor
  · intro heq
    have := congrArg vDec heq
    simp only [vDec_vIdx, Prod.mk.injEq] at this
    exact this
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Kind index of selector variables. -/
def tP (h : Nat) : Fin (h + 2) := ⟨0, by omega⟩

/-- Kind index of chain variables. -/
def tY (h : Nat) : Fin (h + 2) := ⟨1, by omega⟩

/-- Kind index of the hole variable for hole `w`. -/
def tQ {h : Nat} (w : Fin h) : Fin (h + 2) := ⟨w.val + 2, by omega⟩

/-- Selector variable `p u j`: slot `u` selects pigeon `j` of its block. -/
def pVar {k m h : Nat} (u : Fin k) (j : Fin m) : Fin (alnN k m h) := vIdx u j (tP h)

/-- Chain variable `y u j`: the pigeon selected by slot `u` has index `≥ j`. -/
def yVar {k m h : Nat} (u : Fin k) (j : Fin m) : Fin (alnN k m h) := vIdx u j (tY h)

/-- Hole variable `q u j w`: pigeon `(u, j)` is sent to hole `w`. -/
def qVar {k m h : Nat} (u : Fin k) (j : Fin m) (w : Fin h) : Fin (alnN k m h) :=
  vIdx u j (tQ w)

/-- The kind indices `tP`, `tY`, `tQ w` are pairwise distinct. -/
theorem tP_ne_tY (h : Nat) : tP h ≠ tY h := by simp [tP, tY, Fin.ext_iff]

/-- The selector kind differs from every hole kind. -/
theorem tP_ne_tQ {h : Nat} (w : Fin h) : tP h ≠ tQ w := by simp [tP, tQ, Fin.ext_iff]

/-- The chain kind differs from every hole kind. -/
theorem tY_ne_tQ {h : Nat} (w : Fin h) : tY h ≠ tQ w := by simp [tY, tQ, Fin.ext_iff]

/-- Hole kinds are injective in the hole. -/
theorem tQ_eq_iff {h : Nat} {w w' : Fin h} : tQ w = tQ w' ↔ w = w' := by
  simp [tQ, Fin.ext_iff]

/-- Decoding a selector variable. -/
@[simp] theorem vDec_pVar {k m h : Nat} (u : Fin k) (j : Fin m) :
    vDec (pVar (h := h) u j) = (u, j, tP h) := vDec_vIdx u j _

/-- Decoding a chain variable. -/
@[simp] theorem vDec_yVar {k m h : Nat} (u : Fin k) (j : Fin m) :
    vDec (yVar (h := h) u j) = (u, j, tY h) := vDec_vIdx u j _

/-- Decoding a hole variable. -/
@[simp] theorem vDec_qVar {k m h : Nat} (u : Fin k) (j : Fin m) (w : Fin h) :
    vDec (qVar u j w) = (u, j, tQ w) := vDec_vIdx u j _

/-- Selector variables are injective. -/
theorem pVar_eq_iff {k m h : Nat} {u u' : Fin k} {j j' : Fin m} :
    pVar (h := h) u j = pVar u' j' ↔ u = u' ∧ j = j' := by
  simp [pVar, vIdx_eq_iff]

/-- Chain variables are injective. -/
theorem yVar_eq_iff {k m h : Nat} {u u' : Fin k} {j j' : Fin m} :
    yVar (h := h) u j = yVar u' j' ↔ u = u' ∧ j = j' := by
  simp [yVar, vIdx_eq_iff]

/-- Hole variables are injective. -/
theorem qVar_eq_iff {k m h : Nat} {u u' : Fin k} {j j' : Fin m} {w w' : Fin h} :
    qVar u j w = qVar u' j' w' ↔ u = u' ∧ j = j' ∧ w = w' := by
  simp [qVar, vIdx_eq_iff, tQ_eq_iff]

/-- A selector variable is never a chain variable. -/
theorem pVar_ne_yVar {k m h : Nat} (u u' : Fin k) (j j' : Fin m) :
    pVar (h := h) u j ≠ yVar u' j' := by
  simp [pVar, yVar, vIdx_eq_iff, tP_ne_tY]

/-- A selector variable is never a hole variable. -/
theorem pVar_ne_qVar {k m h : Nat} (u u' : Fin k) (j j' : Fin m) (w : Fin h) :
    pVar u j ≠ qVar u' j' w := by
  simp [pVar, qVar, vIdx_eq_iff, tP_ne_tQ]

/-- A chain variable is never a hole variable. -/
theorem yVar_ne_qVar {k m h : Nat} (u u' : Fin k) (j j' : Fin m) (w : Fin h) :
    yVar u j ≠ qVar u' j' w := by
  simp [yVar, qVar, vIdx_eq_iff, tY_ne_tQ]

/-! ## Section 2: Clauses and the formula -/

/-- Positive literal on variable `v`. -/
def posL {n : Nat} (v : Fin n) : Lit n := ⟨v, true⟩

/-- Negative literal on variable `v`. -/
def negL {n : Nat} (v : Fin n) : Lit n := ⟨v, false⟩

/-- Chain start clause `[y u j]` (used only for `j = 0`): the selection is `≥ 0`. -/
def startClause {k m h : Nat} (u : Fin k) (j : Fin m) : Clause (alnN k m h) :=
  [posL (yVar u j)]

/-- The optional chain successor literal `y u (j+1)` (empty at the end of the block). -/
def chainNext {k m h : Nat} (u : Fin k) (j : Fin m) : Clause (alnN k m h) :=
  if hj : j.val + 1 < m then [posL (yVar u ⟨j.val + 1, hj⟩)] else []

/-- Chain clause `[¬y u j, p u j, y u (j+1)]`: a selection `≥ j` is `j` or `≥ j + 1`. -/
def chainClause {k m h : Nat} (u : Fin k) (j : Fin m) : Clause (alnN k m h) :=
  negL (yVar u j) :: posL (pVar u j) :: chainNext u j

/-- Hole clause `[¬p u j, q u j 0, …, q u j (h-1)]`: a selected pigeon receives some hole. -/
def holeClause {k m h : Nat} (u : Fin k) (j : Fin m) : Clause (alnN k m h) :=
  negL (pVar u j) :: (List.finRange h).map (fun w => posL (qVar u j w))

/-- Collision clause `[¬p u j, ¬p u' j', ¬q u j w, ¬q u' j' w]`: two selected pigeons of
different slots do not share hole `w`. -/
def collClause {k m h : Nat} (u : Fin k) (j : Fin m) (u' : Fin k) (j' : Fin m) (w : Fin h) :
    Clause (alnN k m h) :=
  [negL (pVar u j), negL (pVar u' j'), negL (qVar u j w), negL (qVar u' j' w)]

/-- All clauses attached to the pigeon `(u, j)`. -/
def pigeonClauses {k m h : Nat} (u : Fin k) (j : Fin m) : CNF (alnN k m h) :=
  (if j.val = 0 then [startClause u j] else []) ++ [chainClause u j, holeClause u j] ++
    (List.finRange k).flatMap fun u' =>
      if u = u' then [] else
        (List.finRange m).flatMap fun j' => (List.finRange h).map fun w => collClause u j u' j' w

/-- **The ALN relativized pigeonhole / layered-clique formula `alnCNF k m h`.** -/
def alnCNF (k m h : Nat) : CNF (alnN k m h) :=
  (List.finRange k).flatMap fun u => (List.finRange m).flatMap fun j => pigeonClauses u j

private theorem mem_ite_singleton {α : Type} {p : Prop} [Decidable p] {x y : α} :
    x ∈ (if p then [y] else []) ↔ p ∧ x = y := by
  by_cases hp : p <;> simp [hp]

/-- **Exact clause membership of `alnCNF`.** -/
theorem mem_alnCNF {k m h : Nat} {c : Clause (alnN k m h)} :
    c ∈ alnCNF k m h ↔
      (∃ u j, j.val = 0 ∧ c = startClause u j) ∨ (∃ u j, c = chainClause u j) ∨
      (∃ u j, c = holeClause u j) ∨
      (∃ u j u' j' w, u ≠ u' ∧ c = collClause u j u' j' w) := by
  simp only [alnCNF, pigeonClauses, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, mem_ite_singleton]
  constructor
  · rintro ⟨u, j, ((⟨hj, hs⟩ | hc | hh) | ⟨u', hu'⟩)⟩
    · exact Or.inl ⟨u, j, hj, hs⟩
    · exact Or.inr (Or.inl ⟨u, j, hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨u, j, hh⟩))
    · by_cases huu : u = u'
      · simp [huu] at hu'
      · simp only [huu, ↓reduceIte, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_map] at hu'
        obtain ⟨j', w, hw⟩ := hu'
        exact Or.inr (Or.inr (Or.inr ⟨u, j, u', j', w, huu, hw.symm⟩))
  · rintro (⟨u, j, hj, rfl⟩ | ⟨u, j, rfl⟩ | ⟨u, j, rfl⟩ | ⟨u, j, u', j', w, huu, rfl⟩)
    · exact ⟨u, j, Or.inl (Or.inl ⟨hj, rfl⟩)⟩
    · exact ⟨u, j, Or.inl (Or.inr (Or.inl rfl))⟩
    · exact ⟨u, j, Or.inl (Or.inr (Or.inr rfl))⟩
    · refine ⟨u, j, Or.inr ⟨u', ?_⟩⟩
      simp only [huu, ↓reduceIte, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      exact ⟨j', w, rfl⟩

/-- Start clauses belong to the formula. -/
theorem startClause_mem {k m h : Nat} (u : Fin k) (j : Fin m) (hj : j.val = 0) :
    startClause u j ∈ alnCNF k m h :=
  mem_alnCNF.mpr (Or.inl ⟨u, j, hj, rfl⟩)

/-- Chain clauses belong to the formula. -/
theorem chainClause_mem {k m h : Nat} (u : Fin k) (j : Fin m) :
    chainClause u j ∈ alnCNF k m h :=
  mem_alnCNF.mpr (Or.inr (Or.inl ⟨u, j, rfl⟩))

/-- Hole clauses belong to the formula. -/
theorem holeClause_mem {k m h : Nat} (u : Fin k) (j : Fin m) :
    holeClause u j ∈ alnCNF k m h :=
  mem_alnCNF.mpr (Or.inr (Or.inr (Or.inl ⟨u, j, rfl⟩)))

/-- Collision clauses of distinct slots belong to the formula. -/
theorem collClause_mem {k m h : Nat} {u u' : Fin k} (huu : u ≠ u') (j j' : Fin m) (w : Fin h) :
    collClause u j u' j' w ∈ alnCNF k m h :=
  mem_alnCNF.mpr (Or.inr (Or.inr (Or.inr ⟨u, j, u', j', w, huu, rfl⟩)))

/-- Every clause of `alnCNF k m h` has at most `max 4 (h + 1)` literals. -/
theorem length_le_of_mem_alnCNF {k m h : Nat} {c : Clause (alnN k m h)}
    (hc : c ∈ alnCNF k m h) : c.length ≤ max 4 (h + 1) := by
  rcases mem_alnCNF.mp hc with ⟨u, j, _, rfl⟩ | ⟨u, j, rfl⟩ | ⟨u, j, rfl⟩ |
      ⟨u, j, u', j', w, _, rfl⟩
  · simp [startClause]
  · simp only [chainClause, chainNext]
    split <;> simp
  · simp [holeClause]
  · simp [collClause]

/-- **Initial width bound:** `cnfWidth (alnCNF k m h) ≤ max 4 (h + 1)`. -/
theorem cnfWidth_alnCNF_le (k m h : Nat) : cnfWidth (alnCNF k m h) ≤ max 4 (h + 1) :=
  cnfWidth_le_of_all fun c hc =>
    Nat.le_trans (length_dedupLits_le c) (length_le_of_mem_alnCNF hc)

/-! ## Section 3: Exact satisfiability semantics -/

/-- A transversal clique of the layered graph: one pigeon per slot (`J`) and pairwise
different holes (`W` injective). -/
def LayeredCliqueExists (k m h : Nat) : Prop :=
  ∃ (_ : Fin k → Fin m) (W : Fin k → Fin h), Function.Injective W

/-- For `1 ≤ m`, a transversal layered clique exists iff `k ≤ h`. -/
theorem layeredCliqueExists_iff {k m h : Nat} (hm : 1 ≤ m) :
    LayeredCliqueExists k m h ↔ k ≤ h := by
  constructor
  · rintro ⟨_, W, hW⟩
    simpa using Fintype.card_le_of_injective W hW
  · intro hkh
    exact ⟨fun _ => ⟨0, hm⟩, Fin.castLE hkh, Fin.castLE_injective hkh⟩

/-- The canonical satisfying assignment when `k ≤ h`: every slot selects pigeon `0`, whose
hole is the slot index. -/
def canonAssign (k m h : Nat) : Assignment (alnN k m h) := fun v =>
  if (vDec v).2.2.val = 0 then decide ((vDec v).2.1.val = 0)
  else if (vDec v).2.2.val = 1 then decide ((vDec v).2.1.val = 0)
  else decide ((vDec v).2.2.val = (vDec v).1.val + 2 ∧ (vDec v).2.1.val = 0)

/-- Value of `canonAssign` on selector variables. -/
@[simp] theorem canonAssign_pVar {k m h : Nat} (u : Fin k) (j : Fin m) :
    canonAssign k m h (pVar u j) = decide (j.val = 0) := by
  simp [canonAssign, tP]

/-- Value of `canonAssign` on chain variables. -/
@[simp] theorem canonAssign_yVar {k m h : Nat} (u : Fin k) (j : Fin m) :
    canonAssign k m h (yVar u j) = decide (j.val = 0) := by
  simp [canonAssign, tY]

/-- Value of `canonAssign` on hole variables. -/
@[simp] theorem canonAssign_qVar {k m h : Nat} (u : Fin k) (j : Fin m) (w : Fin h) :
    canonAssign k m h (qVar u j w) = decide (w.val = u.val ∧ j.val = 0) := by
  simp [canonAssign, tQ]

/-- `canonAssign` satisfies `alnCNF k m h` whenever `k ≤ h`. -/
theorem canonAssign_sat {k m h : Nat} (hkh : k ≤ h) :
    (alnCNF k m h).eval (canonAssign k m h) = true := by
  rw [CNF.eval_eq_true_iff]
  intro c hc
  rw [Clause.eval_eq_true_iff]
  rcases mem_alnCNF.mp hc with ⟨u, j, hj, rfl⟩ | ⟨u, j, rfl⟩ | ⟨u, j, rfl⟩ |
      ⟨u, j, u', j', w, huu, rfl⟩
  · exact ⟨posL (yVar u j), by simp [startClause], by simp [posL, Lit.eval, hj]⟩
  · by_cases hj : j.val = 0
    · exact ⟨posL (pVar u j), by simp [chainClause], by simp [posL, Lit.eval, hj]⟩
    · exact ⟨negL (yVar u j), by simp [chainClause], by simp [negL, Lit.eval, hj]⟩
  · by_cases hj : j.val = 0
    · refine ⟨posL (qVar u j ⟨u.val, by omega⟩), ?_, by simp [posL, Lit.eval, hj]⟩
      simp [holeClause]
    · exact ⟨negL (pVar u j), by simp [holeClause], by simp [negL, Lit.eval, hj]⟩
  · by_cases hj : j.val = 0
    · by_cases hj' : j'.val = 0
      · by_cases hw : w.val = u.val
        · refine ⟨negL (qVar u' j' w), by simp [collClause], ?_⟩
          have : ¬ w.val = u'.val := fun h' => huu (Fin.ext (hw.symm.trans h'))
          simp [negL, Lit.eval, this]
        · exact ⟨negL (qVar u j w), by simp [collClause], by simp [negL, Lit.eval, hw]⟩
      · exact ⟨negL (pVar u' j'), by simp [collClause], by simp [negL, Lit.eval, hj']⟩
    · exact ⟨negL (pVar u j), by simp [collClause], by simp [negL, Lit.eval, hj]⟩

/-- In any satisfying assignment, following the chain from `y u j` reaches a selected pigeon. -/
theorem exists_selected_of_chain {k m h : Nat} {a : Assignment (alnN k m h)}
    (ha : (alnCNF k m h).eval a = true) (u : Fin k) :
    ∀ d : Nat, ∀ j : Fin m, m = j.val + 1 + d → a (yVar u j) = true →
      ∃ j', a (pVar u j') = true := by
  have hall := (CNF.eval_eq_true_iff _ a).mp ha
  intro d
  induction d with
  | zero =>
      intro j hjm hy
      have hc := (Clause.eval_eq_true_iff _ a).mp (hall _ (chainClause_mem u j))
      have hnext : chainNext (h := h) u j = [] := by
        simp only [chainNext]; split <;> first | omega | rfl
      obtain ⟨l, hl, hev⟩ := hc
      simp only [chainClause, hnext, List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl
      · simp [negL, Lit.eval, hy] at hev
      · exact ⟨j, by simpa [posL, Lit.eval] using hev⟩
  | succ d ih =>
      intro j hjm hy
      have hj1 : j.val + 1 < m := by omega
      have hc := (Clause.eval_eq_true_iff _ a).mp (hall _ (chainClause_mem u j))
      obtain ⟨l, hl, hev⟩ := hc
      simp only [chainClause, chainNext, hj1, ↓reduceDIte, List.mem_cons, List.mem_nil_iff,
        or_false] at hl
      rcases hl with rfl | rfl | rfl
      · simp [negL, Lit.eval, hy] at hev
      · exact ⟨j, by simpa [posL, Lit.eval] using hev⟩
      · exact ih ⟨j.val + 1, hj1⟩ (by simp only; omega) (by simpa [posL, Lit.eval] using hev)

/-- **Exact semantics (`alnCNF_satisfiable_iff`):** for `1 ≤ m`, `alnCNF k m h` is satisfiable
iff a transversal layered clique exists iff `k ≤ h`. -/
theorem alnCNF_satisfiable_iff {k m h : Nat} (hm : 1 ≤ m) :
    ((∃ a, (alnCNF k m h).eval a = true) ↔ LayeredCliqueExists k m h) ∧
    ((∃ a, (alnCNF k m h).eval a = true) ↔ k ≤ h) := by
  have hmain : (∃ a, (alnCNF k m h).eval a = true) ↔ k ≤ h := by
    constructor
    · rintro ⟨a, ha⟩
      have hall := (CNF.eval_eq_true_iff _ a).mp ha
      have hsel : ∀ u : Fin k, ∃ j, a (pVar u j) = true := by
        intro u
        have hs := (Clause.eval_eq_true_iff _ a).mp (hall _ (startClause_mem u ⟨0, hm⟩ rfl))
        obtain ⟨l, hl, hev⟩ := hs
        simp only [startClause, List.mem_singleton] at hl
        subst hl
        exact exists_selected_of_chain ha u (m - 1) ⟨0, hm⟩ (by simp only; omega)
          (by simpa [posL, Lit.eval] using hev)
      choose J hJ using hsel
      have hhole : ∀ u : Fin k, ∃ w, a (qVar u (J u) w) = true := by
        intro u
        obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ a).mp (hall _ (holeClause_mem u (J u)))
        simp only [holeClause, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hl
        rcases hl with rfl | ⟨w, rfl⟩
        · simp [negL, Lit.eval, hJ u] at hev
        · exact ⟨w, by simpa [posL, Lit.eval] using hev⟩
      choose W hW using hhole
      have hinj : Function.Injective W := by
        intro u u' hWu
        by_contra huu
        obtain ⟨l, hl, hev⟩ :=
          (Clause.eval_eq_true_iff _ a).mp (hall _ (collClause_mem huu (J u) (J u') (W u)))
        simp only [collClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · simp [negL, Lit.eval, hJ u] at hev
        · simp [negL, Lit.eval, hJ u'] at hev
        · simp [negL, Lit.eval, hW u] at hev
        · simp [negL, Lit.eval, hWu, hW u'] at hev
      exact (layeredCliqueExists_iff hm).mp ⟨J, W, hinj⟩
    · intro hkh
      exact ⟨canonAssign k m h, canonAssign_sat hkh⟩
  exact ⟨hmain.trans (layeredCliqueExists_iff hm).symm, hmain⟩

/-- **Exact unsatisfiability (`alnCNF_unsat_iff`):** for `1 ≤ m`, `alnCNF k m h` is
unsatisfiable iff `h < k`, i.e. iff the layered graph has no transversal `k`-clique. -/
theorem alnCNF_unsat_iff {k m h : Nat} (hm : 1 ≤ m) :
    CNF.Unsatisfiable (alnCNF k m h) ↔ h < k := by
  have hs := (alnCNF_satisfiable_iff (k := k) (h := h) hm).2
  constructor
  · intro hu
    by_contra hlt
    obtain ⟨a, ha⟩ := hs.mpr (by omega)
    rw [hu a] at ha
    cases ha
  · intro hlt a
    cases ha : (alnCNF k m h).eval a with
    | false => rfl
    | true => exact absurd (hs.mp ⟨a, ha⟩) (by omega)

/-- **Clique reading of unsatisfiability (`alnCNF_unsat_iff_no_layeredClique`):** for `1 ≤ m`,
`alnCNF k m h` is unsatisfiable iff the layered graph has no transversal `k`-clique. -/
theorem alnCNF_unsat_iff_no_layeredClique {k m h : Nat} (hm : 1 ≤ m) :
    CNF.Unsatisfiable (alnCNF k m h) ↔ ¬ LayeredCliqueExists k m h := by
  rw [alnCNF_unsat_iff hm, layeredCliqueExists_iff hm]
  omega

/-! ## Section 4: Spoiler wins the existential pebble game -/

/-- Point updates are monotone with respect to `SubAssign`. -/
theorem subAssign_assignSet_mono {n : Nat} {ρ σ : PartialAssign n} (hsub : SubAssign ρ σ)
    (v : Fin n) (b : Bool) : SubAssign (assignSet ρ v b) (assignSet σ v b) := by
  intro u b' hu
  by_cases huv : u = v
  · subst huv
    simpa using hu
  · rw [assignSet_ne _ huv] at hu ⊢
    exact hsub u b' hu

/-- A member of a consistency family never falsifies an initial clause. -/
theorem falsified_contra {n M : Nat} {F : CNF n} (H : KConsistencyFamily F M)
    {ρ : PartialAssign n} (hρ : H.mem ρ) {c : Clause n} (hc : c ∈ F)
    (hfals : c.falsifiedBy ρ = true) : False := by
  have hlc := (locallyConsistent_iff F ρ).mp (H.locally_consistent hρ) c hc
  rw [hfals] at hlc
  cases hlc

/-- **Forced extension:** if pebbling `v ↦ !b` would falsify an initial clause, then the
forth property of a consistency family forces `v ↦ b`. -/
theorem forced_mem {n M : Nat} {F : CNF n} (H : KConsistencyFamily F M)
    {ρ : PartialAssign n} (hρ : H.mem ρ) (hcard : assignCard ρ + 1 ≤ M) (v : Fin n) (b : Bool)
    {c : Clause n} (hc : c ∈ F) (hfals : c.falsifiedBy (assignSet ρ v (!b)) = true) :
    H.mem (assignSet ρ v b) := by
  obtain ⟨b', hb'⟩ := H.forth v hρ hcard
  by_cases hbb : b' = b
  · subst hbb
    exact hb'
  · have hb : b' = !b := by cases b <;> cases b' <;> simp_all
    subst hb
    exact (falsified_contra H hb' hc hfals).elim

/-- `pVar` and `yVar` are distinct (simp form). -/
@[simp] theorem yVar_ne_pVar {k m h : Nat} (u u' : Fin k) (j j' : Fin m) :
    yVar (h := h) u j ≠ pVar u' j' := fun he => pVar_ne_yVar u' u j' j he.symm

/-- `qVar` and `pVar` are distinct (simp form). -/
@[simp] theorem qVar_ne_pVar {k m h : Nat} (u u' : Fin k) (j j' : Fin m) (w : Fin h) :
    qVar u j w ≠ pVar u' j' := fun he => pVar_ne_qVar u' u j' j w he.symm

/-- `qVar` and `yVar` are distinct (simp form). -/
@[simp] theorem qVar_ne_yVar {k m h : Nat} (u u' : Fin k) (j j' : Fin m) (w : Fin h) :
    qVar u j w ≠ yVar u' j' := fun he => yVar_ne_qVar u' u j' j w he.symm

/-- **Chain walk:** starting from a family member that pebbles `y u j ↦ true` on top of a
member `ρ` that leaves slot `u` free, Spoiler walks the chain with three extra pebbles and
reaches a member pebbling some selector `p u j' ↦ true`. -/
theorem walk_chain {k m h M : Nat} (H : KConsistencyFamily (alnCNF k m h) M)
    {ρ : PartialAssign (alnN k m h)} {u : Fin k} (hfree : ∀ j t, ρ (vIdx u j t) = none)
    (hcard : assignCard ρ + 3 ≤ M) :
    ∀ d : Nat, ∀ j : Fin m, m = j.val + 1 + d → H.mem (assignSet ρ (yVar u j) true) →
      ∃ j', H.mem (assignSet ρ (pVar u j') true) := by
  intro d
  induction d with
  | zero =>
      intro j hjm hmem
      have hc1 : assignCard (assignSet ρ (yVar u j) true) + 1 ≤ M := by
        have := assignCard_assignSet_le ρ (yVar u j) true
        omega
      obtain ⟨b, hb⟩ := H.forth (pVar u j) hmem hc1
      cases b with
      | true =>
          refine ⟨j, H.downward_closed hb (subAssign_assignSet_mono ?_ _ _)⟩
          exact subAssign_assignSet_of_none (hfree j (tY h)) true
      | false =>
          exfalso
          have hnext : chainNext (h := h) u j = [] := by
            simp only [chainNext]
            split <;> first | omega | rfl
          refine falsified_contra H hb (chainClause_mem u j) ?_
          rw [Clause.falsifiedBy_iff]
          intro l hl
          simp only [chainClause, hnext, List.mem_cons, List.mem_nil_iff, or_false] at hl
          rcases hl with rfl | rfl
          · simp [negL, assignSet_ne _ (yVar_ne_pVar u u j j)]
          · simp [posL]
  | succ d ih =>
      intro j hjm hmem
      have hj1 : j.val + 1 < m := by omega
      have hc1 : assignCard (assignSet ρ (yVar u j) true) + 1 ≤ M := by
        have := assignCard_assignSet_le ρ (yVar u j) true
        omega
      obtain ⟨b, hb⟩ := H.forth (pVar u j) hmem hc1
      cases b with
      | true =>
          refine ⟨j, H.downward_closed hb (subAssign_assignSet_mono ?_ _ _)⟩
          exact subAssign_assignSet_of_none (hfree j (tY h)) true
      | false =>
          let j1 : Fin m := ⟨j.val + 1, hj1⟩
          have hne1 : yVar (h := h) u j ≠ yVar u j1 := by
            intro he
            have := (yVar_eq_iff.mp he).2
            simp [j1, Fin.ext_iff] at this
          have hc2 : assignCard (assignSet (assignSet ρ (yVar u j) true) (pVar u j) false) + 1
              ≤ M := by
            have h1 := assignCard_assignSet_le ρ (yVar u j) true
            have h2 := assignCard_assignSet_le (assignSet ρ (yVar u j) true) (pVar u j) false
            omega
          have hforced := forced_mem H hb hc2 (yVar u j1) true (chainClause_mem u j) (by
            rw [Clause.falsifiedBy_iff]
            intro l hl
            simp only [chainClause, chainNext, hj1, ↓reduceDIte, List.mem_cons,
              List.mem_nil_iff, or_false] at hl
            rcases hl with rfl | rfl | rfl
            · simp [negL, assignSet_ne _ hne1, assignSet_ne _ (yVar_ne_pVar u u j j)]
            · simp [posL, assignSet_ne _ (pVar_ne_yVar u u j j1)]
            · simp [posL, j1])
          have hsub : SubAssign ρ (assignSet (assignSet ρ (yVar u j) true) (pVar u j) false) := by
            refine SubAssign.trans (subAssign_assignSet_of_none (hfree j (tY h)) true) ?_
            refine subAssign_assignSet_of_none ?_ false
            show assignSet ρ (yVar u j) true (pVar u j) = none
            rw [assignSet_ne _ (pVar_ne_yVar u u j j)]
            exact hfree j (tP h)
          exact ih j1 (by simp only [j1]; omega)
            (H.downward_closed hforced (subAssign_assignSet_mono hsub _ _))

/-- **Hole search:** from a member pebbling `p u j ↦ true` on top of a member `ρ` that leaves
slot `u` free, Spoiler queries the `h` hole variables of pigeon `(u, j)` and reaches a member
pebbling some `q u j w ↦ true`; otherwise the hole clause would be falsified. -/
theorem find_hole {k m h M : Nat} (H : KConsistencyFamily (alnCNF k m h) M)
    {ρ : PartialAssign (alnN k m h)} {u : Fin k} {j : Fin m}
    (hfree : ∀ j t, ρ (vIdx u j t) = none) (hcard : assignCard ρ + 1 + h ≤ M)
    (hmem : H.mem (assignSet ρ (pVar u j) true)) :
    ∃ w, H.mem (assignSet (assignSet ρ (pVar u j) true) (qVar u j w) true) := by
  by_contra hno
  simp only [not_exists] at hno
  have hσq : ∀ w, (assignSet ρ (pVar u j) true) (qVar u j w) = none := fun w => by
    rw [assignSet_ne _ (qVar_ne_pVar u u j j w)]
    exact hfree j (tQ w)
  have hcardσ : assignCard (assignSet ρ (pVar u j) true) ≤ assignCard ρ + 1 :=
    assignCard_assignSet_le _ _ _
  have key : ∀ i, i ≤ h → ∃ τ, H.mem τ ∧
      assignCard τ ≤ assignCard (assignSet ρ (pVar u j) true) + i ∧
      SubAssign (assignSet ρ (pVar u j) true) τ ∧
      (∀ w : Fin h, w.val < i → τ (qVar u j w) = some false) ∧
      (∀ w : Fin h, i ≤ w.val → τ (qVar u j w) = none) := by
    intro i
    induction i with
    | zero =>
        intro _
        exact ⟨_, hmem, by simp, SubAssign.refl _, fun w hw => absurd hw (Nat.not_lt_zero _),
          fun w _ => hσq w⟩
    | succ i ih =>
        intro hi
        obtain ⟨τ, hτ, hτc, hστ, hlt, hge⟩ := ih (by omega)
        have hi' : i < h := by omega
        let wi : Fin h := ⟨i, hi'⟩
        obtain ⟨b, hb⟩ := H.forth (qVar u j wi) hτ (by omega)
        cases b with
        | true => exact absurd (H.downward_closed hb (subAssign_assignSet_mono hστ _ _)) (hno wi)
        | false =>
            refine ⟨assignSet τ (qVar u j wi) false, hb, ?_, ?_, ?_, ?_⟩
            · have := assignCard_assignSet_le τ (qVar u j wi) false
              omega
            · exact SubAssign.trans hστ (subAssign_assignSet_of_none (hge wi (Nat.le_refl _)) false)
            · intro w hw
              by_cases hwi : w = wi
              · subst hwi
                simp
              · rw [assignSet_ne _ (fun he => hwi (qVar_eq_iff.mp he).2.2)]
                have hwv : w.val ≠ i := fun he => hwi (Fin.ext he)
                exact hlt w (by omega)
            · intro w hw
              have hwi : w ≠ wi := fun he => by
                subst he
                simp [wi] at hw
              rw [assignSet_ne _ (fun he => hwi (qVar_eq_iff.mp he).2.2)]
              exact hge w (by omega)
  obtain ⟨τ, hτ, -, hστ, hlt, -⟩ := key h (Nat.le_refl h)
  refine falsified_contra H hτ (holeClause_mem u j) ?_
  rw [Clause.falsifiedBy_iff]
  intro l hl
  simp only [holeClause, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hl
  rcases hl with rfl | ⟨w, rfl⟩
  · exact hστ _ _ (by simp [negL])
  · exact hlt w w.isLt

/-- **Spoiler wins (`alnCNF_no_consistency_family`):** for `1 ≤ m` and `h < k`, there is no
`KConsistencyFamily (alnCNF k m h) (2k + h + 3)`. Spoiler processes the slots one by one,
keeping two pebbles `p u j_u ↦ true`, `q u j_u w_u ↦ true` per processed slot (using at most
`3` extra pebbles for the chain walk and `h + 1` for the hole search); after all `k` slots two
of them share a hole, falsifying a collision clause. -/
theorem alnCNF_no_consistency_family {k m h : Nat} (hm : 1 ≤ m) (hhk : h < k) :
    IsEmpty (KConsistencyFamily (alnCNF k m h) (2 * k + h + 2 + 1)) := by
  refine ⟨fun H => ?_⟩
  have key : ∀ t, t ≤ k → ∃ ρ, H.mem ρ ∧ assignCard ρ ≤ 2 * t ∧
      (∀ u : Fin k, u.val < t → ∃ j w, ρ (pVar u j) = some true ∧
        ρ (qVar u j w) = some true) ∧
      (∀ u : Fin k, t ≤ u.val → ∀ j s, ρ (vIdx u j s) = none) := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨emptyAssign _, H.emptyAssign_mem, by simp,
          fun u hu => absurd hu (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
    | succ t ih =>
        intro ht
        obtain ⟨ρ, hρ, hρc, hdone, hfree⟩ := ih (by omega)
        let u0 : Fin k := ⟨t, by omega⟩
        have hfree0 : ∀ j s, ρ (vIdx u0 j s) = none := hfree u0 (Nat.le_refl t)
        have hy0 : H.mem (assignSet ρ (yVar u0 ⟨0, hm⟩) true) :=
          forced_mem H hρ (by omega) _ true (startClause_mem u0 ⟨0, hm⟩ rfl) (by
            rw [Clause.falsifiedBy_iff]
            intro l hl
            simp only [startClause, List.mem_singleton] at hl
            subst hl
            simp [posL])
        obtain ⟨j, hj⟩ := walk_chain H hfree0 (by omega) (m - 1) ⟨0, hm⟩ (by simp only; omega) hy0
        obtain ⟨w, hw⟩ := find_hole H hfree0 (by omega) hj
        refine ⟨_, hw, ?_, ?_, ?_⟩
        · have h1 := assignCard_assignSet_le ρ (pVar u0 j) true
          have h2 := assignCard_assignSet_le (assignSet ρ (pVar u0 j) true) (qVar u0 j w) true
          omega
        · intro u hu
          by_cases hut : u.val = t
          · have hu0 : u = u0 := Fin.ext hut
            subst hu0
            refine ⟨j, w, ?_, by simp⟩
            rw [assignSet_ne _ (pVar_ne_qVar _ _ _ _ _)]
            simp
          · obtain ⟨j', w', hp, hq⟩ := hdone u (by omega)
            have hne : u ≠ u0 := fun he => hut (congrArg Fin.val he)
            refine ⟨j', w', ?_, ?_⟩
            · rw [assignSet_ne _ (pVar_ne_qVar _ _ _ _ _),
                assignSet_ne _ (fun he => hne (pVar_eq_iff.mp he).1)]
              exact hp
            · rw [assignSet_ne _ (fun he => hne (qVar_eq_iff.mp he).1),
                assignSet_ne _ (qVar_ne_pVar _ _ _ _ _)]
              exact hq
        · intro u hu j' s
          have hne : u ≠ u0 := fun he => by
            subst he
            simp [u0] at hu
          show assignSet (assignSet ρ (vIdx u0 j (tP h)) true) (vIdx u0 j (tQ w)) true
            (vIdx u j' s) = none
          rw [assignSet_ne _ (fun he => hne (vIdx_eq_iff.mp he).1),
            assignSet_ne _ (fun he => hne (vIdx_eq_iff.mp he).1)]
          exact hfree u (by omega) j' s
  obtain ⟨ρ, hρ, -, hdone, -⟩ := key k (Nat.le_refl k)
  have hall : ∀ u : Fin k, ∃ j w, ρ (pVar u j) = some true ∧ ρ (qVar u j w) = some true :=
    fun u => hdone u u.isLt
  choose J W hJ hW using hall
  obtain ⟨x, y, hxy, hWxy⟩ := Fintype.exists_ne_map_eq_of_card_lt W (by simp; omega)
  refine falsified_contra H hρ (collClause_mem hxy (J x) (J y) (W x)) ?_
  rw [Clause.falsifiedBy_iff]
  intro l hl
  simp only [collClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact hJ x
  · exact hJ y
  · exact hW x
  · rw [hWxy]
    exact hW y

/-! ## Section 5: Narrow and `N^{O(k)}`-size refutations -/

/-- **Narrow refutation (`alnCNF_narrow_refutation`):** for `1 ≤ m` and `h < k`,
`alnCNF k m h` has a `DAGResProof` of width `≤ 2k + h + 2` (Atserias–Dalmau duality applied to
`alnCNF_no_consistency_family`). -/
theorem alnCNF_narrow_refutation {k m h : Nat} (hm : 1 ≤ m) (hhk : h < k) :
    ∃ π : DAGResProof (alnCNF k m h), π.width ≤ 2 * k + h + 2 := by
  have hw : cnfWidth (alnCNF k m h) ≤ 2 * k + h + 2 :=
    Nat.le_trans (cnfWidth_alnCNF_le k m h) (Nat.max_le.mpr ⟨by omega, by omega⟩)
  exact ((atserias_dalmau_standard_width_duality hw).2).mpr (alnCNF_no_consistency_family hm hhk)

/-- **Narrow and `N^{O(k)}`-size refutation (`alnCNF_narrow_and_short_refutation`):** for
`1 ≤ m` and `h < k`, `alnCNF k m h` has a `DAGResProof` of width `≤ 2k + h + 2` and size
`≤ (2N + 1) ^ (2k + h + 3)` where `N = alnN k m h` is the number of variables. -/
theorem alnCNF_narrow_and_short_refutation {k m h : Nat} (hm : 1 ≤ m) (hhk : h < k) :
    ∃ π : DAGResProof (alnCNF k m h), π.width ≤ 2 * k + h + 2 ∧
      π.size ≤ (2 * alnN k m h + 1) ^ (2 * k + h + 3) := by
  obtain ⟨π, hπ⟩ := alnCNF_narrow_refutation hm hhk
  obtain ⟨π', -, hw', hs'⟩ := widthBoundedResSearch_complete_of_width π hπ
  refine ⟨π', hw', Nat.le_trans hs' (Nat.pow_le_pow_right (by omega) ?_)⟩
  have := Nat.min_le_left (2 * k + h + 2) (2 * alnN k m h)
  omega

/-- **Unsatisfiability certificate:** for `1 ≤ m` and `h < k`, the narrow refutation
certifies `CNF.Unsatisfiable (alnCNF k m h)` through `dagRes_sound`. -/
theorem alnCNF_unsat_of_lt {k m h : Nat} (hm : 1 ≤ m) (hhk : h < k) :
    CNF.Unsatisfiable (alnCNF k m h) := by
  obtain ⟨π, -⟩ := alnCNF_narrow_refutation hm hhk
  exact dagRes_sound π

end PNP.ALNRelativizedCliqueCNFCore
