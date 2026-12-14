/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import PNP.RBT19AllSuffixRegularMatchCore
import PNP.RBT19MultiHeadTransducerCore
import PNP.RS59DecisionAndSeparationTheorem
import PNP.RS59FiniteAutomataCore

/-!
# Simulating Functional `1NFT`s by `mh-1DFT`s and Strict Hierarchy (Raszyk–Basin–Traytel 2019)

Formalizes Section 4 (`Lemmas 9–10`, `Theorem 11`, `Example 8`) and Section 5 (strict transducer
hierarchy) of Martin Raszyk, David Basin, and Dmitriy Traytel, *"From Nondeterministic to
Multi-Head Deterministic Finite-State Transducers"* (*ICALP 2019*, *LIPIcs* Vol. 132, Art. 127,
pp. 127:1–127:14, 2019, `doi:10.4230/LIPIcs.ICALP.2019.127`):

1. **Dependent head-index packing (`Section 1`):**
   computable equivalence `packHeadEquiv : Option ((i : Fin n) × Fin (κs i)) ≃ Fin (1 + sumFin κs)`
   combining the simulation head with `n` parallel sub-transducer head blocks.
2. **Repaired parallel `mh-1DFT` `simMH1DFT` (`Section 2`, Figure 6):**
   runs `n` parallel all-suffix regular matchers `allSuffixMH1DFT (dfas i)` using:
   - `effT2` endmarker resolution (avoiding stepping sub-transducers on `⊣` with zero head moves),
   - an explicit `unknowns = ∅` pre-check before Line 5 (needed on words of length `≥ 2` once all
     sub-transducers reach `⊣`),
   - unreachable-state guards ensuring global Definition 2 compliance across all inputs, and
   - corrected 4-tuple transition lookup `δ ⊆ Q × α × Q × β*`.
3. **Invariant `J` (`d0` and `d1..d4`), Lemmas 9–10, and Theorem 11 (`Section 3`):**
   proves `L(Ã) = L(A)` for every `Functional1NFT`, instantiated with `RS59NFA.subsetDFA` for
   `1 + |Q| · (2^{|Q|} + 1)` reading heads.
4. **Example 8 and explicit refutation of literal Figure 6 (`Section 4`):**
   constructs the 20-head transducer for Example 1 (`1 + 3 + 4 · 4 = 20`) and proves explicit
   counterexamples showing that literal Figure 6 violates Definition 2's strict-progress axiom on
   both `w = "0"` and `w = "01"`, plus a concrete witness that `unknowns = ∅` occurs before Line 5
   on `w = "01"`.
5. **Inline strict hierarchy `L(1DFT) ⊊ L(f-1NFT) ⊊ L(mh-1DFT)` (`Section 5`):**
   proves `L(1DFT) ⊆ L(1-head mh-1DFT) ⊊ L(f-1NFT)` via pigeonhole on Example 1 (`0^m` vs `0^m 1`)
   and `L(f-1NFT) ⊊ L(mh-1DFT)` via a 3-state 2-head `mh-1DFT` for `{(0^m 1^m, ε)}` combined with
   Rabin–Scott (1959) Myhill–Nerode non-regularity.
-/

set_option autoImplicit false

namespace PNP.RBT19NFTToMultiHeadDFTTheorem

open PNP.RS59FiniteAutomataCore
open PNP.RS59DecisionAndSeparationTheorem
open PNP.RBT19MultiHeadTransducerCore
open PNP.RBT19AllSuffixRegularMatchCore

/-! ## Section 1: Computable Dependent Head-Index Packing -/

/-- Recursive sum of a finite family of head counts `κs : Fin n → ℕ`. -/
def sumFin : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, κs => κs ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun i => κs i.succ)

/-- `sumFin κs` equals `∑ i : Fin n, κs i`. -/
theorem sumFin_eq_sum : ∀ {n : ℕ} (κs : Fin n → ℕ), sumFin κs = ∑ i : Fin n, κs i
  | 0, _ => rfl
  | _ + 1, κs => by
      rw [sumFin, Fin.sum_univ_succ, sumFin_eq_sum]
      rfl

/-- `sumFin` of a constant family `fun _ => c` equals `n * c`. -/
theorem sumFin_const (n c : ℕ) : sumFin (fun _ : Fin n => c) = n * c := by
  rw [sumFin_eq_sum]
  simp

/-- Total number of heads `1 + ∑ i, κs i` of the parallel simulating transducer. -/
def totalHeads {n : ℕ} (κs : Fin n → ℕ) : ℕ :=
  1 + sumFin κs

/-- Helper equivalence splitting `(i : Fin (n + 1)) × Fin (κs i)` into head `0` and tail `i.succ`. -/
def sigmaFinSuccEquiv {n : ℕ} (κs : Fin (n + 1) → ℕ) :
    ((i : Fin (n + 1)) × Fin (κs i)) ≃
      Fin (κs ⟨0, Nat.zero_lt_succ _⟩) ⊕ ((i : Fin n) × Fin (κs i.succ)) where
  toFun := fun ⟨i, h⟩ =>
    Fin.cases (motive := fun j => Fin (κs j) →
      Fin (κs ⟨0, Nat.zero_lt_succ _⟩) ⊕ ((k : Fin n) × Fin (κs k.succ)))
      (fun h0 => Sum.inl h0)
      (fun j hj => Sum.inr ⟨j, hj⟩)
      i h
  invFun := fun s =>
    match s with
    | Sum.inl h0 => ⟨⟨0, Nat.zero_lt_succ _⟩, h0⟩
    | Sum.inr ⟨j, hj⟩ => ⟨j.succ, hj⟩
  left_inv := by
    rintro ⟨i, h⟩
    refine Fin.cases ?_ ?_ i h
    · intro h0; rfl
    · intro j hj; rfl
  right_inv := by
    rintro (h0 | ⟨j, hj⟩) <;> rfl

/-- Computable equivalence packing `(i : Fin n) × Fin (κs i)` into `Fin (sumFin κs)`. -/
def sigmaFinEquiv : {n : ℕ} → (κs : Fin n → ℕ) → ((i : Fin n) × Fin (κs i)) ≃ Fin (sumFin κs)
  | 0, _ =>
      { toFun := fun ⟨i, _⟩ => Fin.elim0 i
        invFun := fun x => Fin.elim0 x
        left_inv := fun ⟨i, _⟩ => Fin.elim0 i
        right_inv := fun x => Fin.elim0 x }
  | _ + 1, κs =>
      (sigmaFinSuccEquiv κs).trans
        ((Equiv.sumCongr (Equiv.refl _) (sigmaFinEquiv (fun i => κs i.succ))).trans finSumFinEquiv)

/-- Computable equivalence packing head `0` (`none`) and all sub-transducer heads (`some ⟨i, h⟩`)
into `Fin (totalHeads κs)`. -/
def packHeadEquiv {n : ℕ} (κs : Fin n → ℕ) :
    Option ((i : Fin n) × Fin (κs i)) ≃ Fin (totalHeads κs) where
  toFun := fun o =>
    match o with
    | none => ⟨0, by unfold totalHeads; omega⟩
    | some p => ⟨1 + (sigmaFinEquiv κs p).val, by unfold totalHeads; have := (sigmaFinEquiv κs p).isLt; omega⟩
  invFun := fun x =>
    if hx : x.val = 0 then
      none
    else
      some ((sigmaFinEquiv κs).symm ⟨x.val - 1, by unfold totalHeads at x; have := x.isLt; omega⟩)
  left_inv := by
    intro o
    cases o with
    | none => simp
    | some p =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceDIte]
        congr 1
        have hfin : (⟨1 + (sigmaFinEquiv κs p).val - 1, by have := (sigmaFinEquiv κs p).isLt; omega⟩ :
            Fin (sumFin κs)) = sigmaFinEquiv κs p := Fin.ext (by simp)
        rw [hfin, Equiv.symm_apply_apply]
  right_inv := by
    intro x
    by_cases hx : x.val = 0
    · simp only [hx, ↓reduceDIte]
      exact Fin.ext hx.symm
    · simp only [hx, ↓reduceDIte, Equiv.apply_symm_apply]
      exact Fin.ext (by dsimp only; omega)

/-- The simulation head index (paper's head 1). -/
def head0 {n : ℕ} (κs : Fin n → ℕ) : Fin (totalHeads κs) :=
  packHeadEquiv κs none

/-- Head `h` of sub-transducer `i` inside the packed head index type `Fin (totalHeads κs)`. -/
def headSub {n : ℕ} (κs : Fin n → ℕ) (i : Fin n) (h : Fin (κs i)) : Fin (totalHeads κs) :=
  packHeadEquiv κs (some ⟨i, h⟩)

/-- Projects a global head-indexed vector onto sub-transducer `i`'s `κs i` heads. -/
def projSub {n : ℕ} (κs : Fin n → ℕ) {γ : Type} (v : Fin (totalHeads κs) → γ) (i : Fin n) :
    Fin (κs i) → γ :=
  fun h => v (headSub κs i h)

/-- Lifts a move vector `ms` of sub-transducer `i` into a global move vector on `totalHeads κs`. -/
def liftMove {n : ℕ} (κs : Fin n → ℕ) (i : Fin n) (ms : Fin (κs i) → Bool) :
    Fin (totalHeads κs) → Bool :=
  fun x =>
    match (packHeadEquiv κs).symm x with
    | none => false
    | some ⟨j, h⟩ => if hji : j = i then ms (hji ▸ h) else false

/-- Global move vector advancing solely the simulation head `head0 κs`. -/
def moveHead0 {n : ℕ} (κs : Fin n → ℕ) : Fin (totalHeads κs) → Bool :=
  fun x => decide (x = head0 κs)

/-- Pointwise disjunction of two head-advance vectors. -/
def orMove {m : ℕ} (m₁ m₂ : Fin m → Bool) : Fin m → Bool :=
  fun x => m₁ x || m₂ x

/-- `liftMove` never advances `head0`. -/
@[simp] theorem liftMove_head0 {n : ℕ} (κs : Fin n → ℕ) (i : Fin n) (ms : Fin (κs i) → Bool) :
    liftMove κs i ms (head0 κs) = false := by
  simp [liftMove, head0]

/-- `liftMove` reproduces `ms` on sub-transducer `i`'s heads. -/
@[simp] theorem liftMove_headSub_self {n : ℕ} (κs : Fin n → ℕ) (i : Fin n)
    (ms : Fin (κs i) → Bool) (h : Fin (κs i)) :
    liftMove κs i ms (headSub κs i h) = ms h := by
  simp [liftMove, headSub]

/-- `liftMove` for sub-transducer `i` leaves sub-transducer `j ≠ i`'s heads stationary. -/
theorem liftMove_headSub_ne {n : ℕ} (κs : Fin n → ℕ) {i j : Fin n} (hne : j ≠ i)
    (ms : Fin (κs i) → Bool) (h : Fin (κs j)) :
    liftMove κs i ms (headSub κs j h) = false := by
  simp [liftMove, headSub, hne]

/-- `moveHead0` advances `head0`. -/
@[simp] theorem moveHead0_head0 {n : ℕ} (κs : Fin n → ℕ) :
    moveHead0 κs (head0 κs) = true := by
  simp [moveHead0]

/-- `moveHead0` leaves every sub-transducer head stationary. -/
@[simp] theorem moveHead0_headSub {n : ℕ} (κs : Fin n → ℕ) (i : Fin n) (h : Fin (κs i)) :
    moveHead0 κs (headSub κs i h) = false := by
  unfold moveHead0
  rw [decide_eq_false_iff_not]
  intro heq
  have h1 := (packHeadEquiv κs).injective heq
  cases h1

/-- Advancing global positions by `liftMove i ms` advances sub-transducer `i` by `ms`. -/
theorem projSub_advPos_liftMove_self {n : ℕ} (κs : Fin n → ℕ)
    (pos : Fin (totalHeads κs) → ℕ) (i : Fin n) (ms : Fin (κs i) → Bool) :
    projSub κs (MH1DFT.advPos pos (liftMove κs i ms)) i =
      MH1DFT.advPos (projSub κs pos i) ms := by
  funext h
  simp [projSub, MH1DFT.advPos]

/-- Advancing global positions by `liftMove i ms` leaves sub-transducer `j ≠ i` unchanged. -/
theorem projSub_advPos_liftMove_ne {n : ℕ} (κs : Fin n → ℕ)
    (pos : Fin (totalHeads κs) → ℕ) {i j : Fin n} (hne : j ≠ i) (ms : Fin (κs i) → Bool) :
    projSub κs (MH1DFT.advPos pos (liftMove κs i ms)) j = projSub κs pos j := by
  funext h
  simp [projSub, MH1DFT.advPos, liftMove_headSub_ne κs hne]

/-- Advancing global positions by `liftMove i ms` leaves `head0` unchanged. -/
theorem advPos_head0_liftMove {n : ℕ} (κs : Fin n → ℕ)
    (pos : Fin (totalHeads κs) → ℕ) (i : Fin n) (ms : Fin (κs i) → Bool) :
    MH1DFT.advPos pos (liftMove κs i ms) (head0 κs) = pos (head0 κs) := by
  simp [MH1DFT.advPos]

/-- Combining `m₁` with `moveHead0` does not affect sub-transducer positions. -/
theorem projSub_advPos_orMove_head0 {n : ℕ} (κs : Fin n → ℕ)
    (pos : Fin (totalHeads κs) → ℕ) (m₁ : Fin (totalHeads κs) → Bool) (j : Fin n) :
    projSub κs (MH1DFT.advPos pos (orMove m₁ (moveHead0 κs))) j =
      projSub κs (MH1DFT.advPos pos m₁) j := by
  funext h
  simp [projSub, MH1DFT.advPos, orMove]

/-- Combining `m₁` with `moveHead0` advances `head0` by 1. -/
theorem advPos_head0_orMove_head0 {n : ℕ} (κs : Fin n → ℕ)
    (pos : Fin (totalHeads κs) → ℕ) (m₁ : Fin (totalHeads κs) → Bool) :
    MH1DFT.advPos pos (orMove m₁ (moveHead0 κs)) (head0 κs) = pos (head0 κs) + 1 := by
  simp [MH1DFT.advPos, orMove]

/-- Restricting the global tape vector onto sub-transducer `i` equals `tapeVec` on `projSub pos i`. -/
theorem projSub_tapeVec {n : ℕ} (κs : Fin n → ℕ) {α : Type} (w : List α)
    (pos : Fin (totalHeads κs) → ℕ) (i : Fin n) :
    projSub κs (MH1DFT.tapeVec w pos) i = MH1DFT.tapeVec w (projSub κs pos i) := rfl

/-! ## Section 2: Repaired Parallel `mh-1DFT` `simMH1DFT` (Figure 6) -/

/-- State space `Q̃ = (Q × ∏ᵢ (Q̃ᵢ × Option Bool × Option Bool)) ∪ {q̃_f}` of the simulating
`mh-1DFT` `Ã` (Section 4.2). -/
inductive SimState (Q : Type) {n : ℕ} (S : Fin n → Type) where
  -- Designated accepting state `q̃_f`.
  | accept
  -- Running state storing current simulated `1NFT` state `cur` and `n` sub-transducer slots.
  | running (cur : Q) (subs : (i : Fin n) → AllSuffixState (S i) × Option Bool × Option Bool)

/-- Equivalence witnessing finiteness and decidable equality of `SimState Q S`. -/
def simStateEquiv (Q : Type) {n : ℕ} (S : Fin n → Type) :
    SimState Q S ≃ Option (Q × ((i : Fin n) → AllSuffixState (S i) × Option Bool × Option Bool)) where
  toFun
    | .accept => none
    | .running cur subs => some (cur, subs)
  invFun
    | none => .accept
    | some (cur, subs) => .running cur subs
  left_inv := fun s => by cases s <;> rfl
  right_inv := fun o => by cases o <;> rfl

/-- Computable `DecidableEq` for dependent functions on `Fin n`. -/
def decidableEqFinPi {n : ℕ} {α : Fin n → Type} [∀ i, DecidableEq (α i)] :
    DecidableEq ((i : Fin n) → α i) :=
  fun f g => decidable_of_iff (∀ i : Fin n, f i = g i) funext_iff.symm

instance instDecidableEqSimState {Q : Type} {n : ℕ} {S : Fin n → Type}
    [DecidableEq Q] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] :
    DecidableEq (SimState Q S) := by
  letI : DecidableEq ((i : Fin n) → AllSuffixState (S i) × Option Bool × Option Bool) :=
    decidableEqFinPi
  exact fun a b => decidable_of_iff (simStateEquiv Q S a = simStateEquiv Q S b)
    (simStateEquiv Q S).injective.eq_iff

instance instFintypeSimState {Q : Type} {n : ℕ} {S : Fin n → Type}
    [Fintype Q] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] :
    Fintype (SimState Q S) :=
  Fintype.ofEquiv _ (simStateEquiv Q S).symm

/-- Deterministically picks an outgoing transition `(q', out) ∈ T.edges cur a` whose destination
state `q'` has next-suffix verdict `some true` (Figure 6, Lines 14–15, with corrected 4-tuple
transition arity). -/
def pickNextEdge {Q α β : Type} {n : ℕ} (T : OneWayNFT Q α β) (enum : Fin n ≃ Q)
    (cur : Q) (a : α) (t2 : Fin n → Option Bool) : Option (Q × List β) :=
  (T.edges cur a).find? (fun p => decide (t2 (enum.symm p.1) = some true))

/-- Soundness of `pickNextEdge`: any returned `(q', out)` is an edge in `T.edges cur a` with
`t2 (enum.symm q') = some true`. -/
theorem pickNextEdge_eq_some {Q α β : Type} {n : ℕ} (T : OneWayNFT Q α β) (enum : Fin n ≃ Q)
    (cur : Q) (a : α) (t2 : Fin n → Option Bool) {q' : Q} {out : List β}
    (h : pickNextEdge T enum cur a t2 = some (q', out)) :
    (q', out) ∈ T.edges cur a ∧ t2 (enum.symm q') = some true := by
  unfold pickNextEdge at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- Completeness of `pickNextEdge`: returning `none` means no edge in `T.edges cur a` leads to a
state with next-suffix verdict `some true`. -/
theorem pickNextEdge_eq_none_iff {Q α β : Type} {n : ℕ} (T : OneWayNFT Q α β) (enum : Fin n ≃ Q)
    (cur : Q) (a : α) (t2 : Fin n → Option Bool) :
    pickNextEdge T enum cur a t2 = none ↔
      ∀ p ∈ T.edges cur a, t2 (enum.symm p.1) ≠ some true := by
  unfold pickNextEdge
  rw [List.find?_eq_none]
  simp

section SimConstruction

variable {Q α β : Type} [Fintype Q] [DecidableEq Q]
variable {n : ℕ} (S : Fin n → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- Head count vector `κs i = |S i| + 1` for the `n` parallel all-suffix matchers. -/
abbrev subHeads : Fin n → ℕ :=
  fun i => Fintype.card (S i) + 1

/-- Effective next-suffix verdict `effT2`: returns cached `t_{i, 2}` when computed, or directly
resolves `ε ∈ L_i` as `(dfas i).accept (dfas i).start` when sub-transducer `i`'s last head sits
on `⊣` (`none`), avoiding any `ms^i = ~0` step of `Ã_{L_i}` on `⊣`. -/
def effT2 (dfas : (i : Fin n) → RS59DFA (S i) α)
    (subs : (i : Fin n) → AllSuffixState (S i) × Option Bool × Option Bool)
    (es : Fin (totalHeads (subHeads S)) → Option α) (i : Fin n) : Option Bool :=
  match (subs i).2.2 with
  | some b => some b
  | none =>
      if (es (headSub (subHeads S) i lastHead)).isNone then
        some ((dfas i).accept (dfas i).start)
      else
        none

/-- Predicate testing whether both `t_{i, 1}` and `effT2 i` are known for sub-transducer `i`. -/
def isKnown (dfas : (i : Fin n) → RS59DFA (S i) α)
    (subs : (i : Fin n) → AllSuffixState (S i) × Option Bool × Option Bool)
    (es : Fin (totalHeads (subHeads S)) → Option α) (i : Fin n) : Bool :=
  (subs i).2.1.isSome && (effT2 S dfas subs es i).isSome

/-- Finds the smallest index `i : Fin n` with `p i = false`, or `none` if all `p i = true`. -/
def findFirstUnknown {m : ℕ} (p : Fin m → Bool) : Option (Fin m) :=
  (List.finRange m).find? (fun i => !p i)

/-- `findFirstUnknown p = none` iff `p i = true` for all `i`. -/
theorem findFirstUnknown_eq_none_iff {m : ℕ} (p : Fin m → Bool) :
    findFirstUnknown p = none ↔ ∀ i : Fin m, p i = true := by
  unfold findFirstUnknown
  rw [List.find?_eq_none]
  constructor
  · intro h i
    have hi := h i (List.mem_finRange i)
    cases hp : p i
    · simp [hp] at hi
    · rfl
  · intro h i _
    simp [h i]

/-- If `findFirstUnknown p = some i`, then `p i = false`. -/
theorem findFirstUnknown_eq_some {m : ℕ} (p : Fin m → Bool) {i : Fin m}
    (h : findFirstUnknown p = some i) : p i = false := by
  unfold findFirstUnknown at h
  have hs := List.find?_some h
  simpa using hs

/-- Updates sub-transducer `i`'s slot with its new state `q'` and emitted output `out` (at most 1
bit; Figure 6, Lines 9–11). -/
def updateSubSlot {Sᵢ : Type} (slot : AllSuffixState Sᵢ × Option Bool × Option Bool)
    (q' : AllSuffixState Sᵢ) (out : List Bool) :
    AllSuffixState Sᵢ × Option Bool × Option Bool :=
  match out with
  | [] => (q', slot.2.1, slot.2.2)
  | b :: _ =>
      if slot.2.1.isNone then (q', some b, slot.2.2)
      else (q', slot.2.1, some b)

/-- Lines 13–19 of Figure 6: executes one simulated step of `T` on symbol `a` when all current and
next suffix verdicts are known, combining `baseMove` with advancing `head0` and shifting
`(t_{k, 1}, t_{k, 2}) ↦ (t_{k, 2}, none)`. -/
def simStepBranch (T : OneWayNFT Q α β) (enum : Fin n ≃ Q)
    (dfas : (i : Fin n) → RS59DFA (S i) α)
    (cur : Q) (subs : (i : Fin n) → AllSuffixState (S i) × Option Bool × Option Bool)
    (es : Fin (totalHeads (subHeads S)) → Option α)
    (a : α) (baseMove : Fin (totalHeads (subHeads S)) → Bool) :
    Option (SimState Q S × List β × (Fin (totalHeads (subHeads S)) → Bool)) :=
  if (subs (enum.symm cur)).2.1 = some true then
    match pickNextEdge T enum cur a (effT2 S dfas subs es) with
    | none => none
    | some (q', out) =>
        let subs' : (i : Fin n) → AllSuffixState (S i) × Option Bool × Option Bool :=
          fun i => ((subs i).1, (subs i).2.2, none)
        some (.running q' subs', out, orMove baseMove (moveHead0 (subHeads S)))
  else
    none

/-- Repaired Figure 6 transition function `δ̃` of `Ã`:
1. Lines 2–4: if `es (head0) = none`, accept iff `T.accept cur`;
2. Pre-check before Line 5: if `∀ i, isKnown i` (already resolved via `effT2`), jump directly to
   Lines 13–19 (`simStepBranch`);
3. Lines 5–11: otherwise step the first unknown sub-transducer `Ã_{L_i}` (with unreachable guards
   rejecting `.accept` or `es^i_{last} = none`);
4. Lines 12–20: if all `isKnown` now hold, execute `simStepBranch`, else return the updated state
   with move `liftMove i ms_i`. -/
def simStep (T : OneWayNFT Q α β) (enum : Fin n ≃ Q)
    (dfas : (i : Fin n) → RS59DFA (S i) α)
    (s : SimState Q S) (es : Fin (totalHeads (subHeads S)) → Option α) :
    Option (SimState Q S × List β × (Fin (totalHeads (subHeads S)) → Bool)) :=
  match s with
  | .accept => none
  | .running cur subs =>
      match es (head0 (subHeads S)) with
      | none =>
          if T.accept cur then some (.accept, [], fun _ => false)
          else none
      | some a =>
          match findFirstUnknown (isKnown S dfas subs es) with
          | none =>
              simStepBranch S T enum dfas cur subs es a (fun _ => false)
          | some i =>
              match (subs i).1 with
              | .accept => none
              | .running qbs_i q_i =>
                  if (es (headSub (subHeads S) i lastHead)).isNone then
                    none
                  else
                    match allSuffixStep (dfas i) (.running qbs_i q_i)
                        (projSub (subHeads S) es i) with
                    | none => none
                    | some (q'_i, out_i, ms_i) =>
                        let subs1 : (j : Fin n) → AllSuffixState (S j) × Option Bool × Option Bool :=
                          fun j =>
                            if hji : j = i then
                              hji ▸ updateSubSlot (subs i) q'_i out_i
                            else
                              subs j
                        let ms1 := liftMove (subHeads S) i ms_i
                        match findFirstUnknown (isKnown S dfas subs1 es) with
                        | none => simStepBranch S T enum dfas cur subs1 es a ms1
                        | some _ => some (.running cur subs1, [], ms1)

/-- Auxiliary boundary-axiom proof for `simStepBranch`. -/
theorem simStepBranch_endmarker_no_adv (T : OneWayNFT Q α β) (enum : Fin n ≃ Q)
    (dfas : (i : Fin n) → RS59DFA (S i) α)
    (cur : Q) (subs : (i : Fin n) → AllSuffixState (S i) × Option Bool × Option Bool)
    (es : Fin (totalHeads (subHeads S)) → Option α)
    (a : α) (h0 : es (head0 (subHeads S)) = some a)
    (baseMove : Fin (totalHeads (subHeads S)) → Bool)
    (hbase : ∀ x, es x = none → baseMove x = false)
    {s' : SimState Q S} {out : List β} {ms : Fin (totalHeads (subHeads S)) → Bool}
    (hst : simStepBranch S T enum dfas cur subs es a baseMove = some (s', out, ms)) :
    ∀ x, es x = none → ms x = false := by
  let _ : Fintype Q := inferInstance
  let _ : DecidableEq Q := inferInstance
  let _ : ∀ i, DecidableEq (S i) := inferInstance
  unfold simStepBranch at hst
  split_ifs at hst with ht1
  · cases hp : pickNextEdge T enum cur a (effT2 S dfas subs es) with
    | none => rw [hp] at hst; cases hst
    | some p =>
        rw [hp] at hst
        cases hst
        intro x hx
        have hne : x ≠ head0 (subHeads S) := by
          intro heq
          subst heq
          rw [h0] at hx
          cases hx
        simp [orMove, moveHead0, hbase x hx, hne]

/-- Auxiliary progress-axiom proof for `simStepBranch`: `head0` always advances. -/
theorem simStepBranch_advances_head0 (T : OneWayNFT Q α β) (enum : Fin n ≃ Q)
    (dfas : (i : Fin n) → RS59DFA (S i) α)
    (cur : Q) (subs : (i : Fin n) → AllSuffixState (S i) × Option Bool × Option Bool)
    (es : Fin (totalHeads (subHeads S)) → Option α)
    (a : α) (baseMove : Fin (totalHeads (subHeads S)) → Bool)
    {s' : SimState Q S} {out : List β} {ms : Fin (totalHeads (subHeads S)) → Bool}
    (hst : simStepBranch S T enum dfas cur subs es a baseMove = some (s', out, ms)) :
    ms (head0 (subHeads S)) = true := by
  let _ : Fintype Q := inferInstance
  let _ : DecidableEq Q := inferInstance
  let _ : ∀ i, DecidableEq (S i) := inferInstance
  unfold simStepBranch at hst
  split_ifs at hst with ht1
  · cases hp : pickNextEdge T enum cur a (effT2 S dfas subs es) with
    | none => rw [hp] at hst; cases hst
    | some p =>
        rw [hp] at hst
        cases hst
        simp [orMove]

/-- The repaired Figure 6 parallel `mh-1DFT` `Ã` simulating `T` using suffix `1DFA`s `dfas`,
with globally verified Definition 2 axioms across all inputs. -/
def simMH1DFT (T : OneWayNFT Q α β) (enum : Fin n ≃ Q)
    (dfas : (i : Fin n) → RS59DFA (S i) α) :
    MH1DFT (SimState Q S) α β (totalHeads (subHeads S)) where
  start := .running T.start (fun i => ((allSuffixMH1DFT (dfas i)).start, none, none))
  accept := fun s =>
    match s with
    | .accept => true
    | .running _ _ => false
  step := simStep S T enum dfas
  accept_no_step := by
    intro s es hs
    cases s with
    | accept => rfl
    | running _ _ => cases hs
  endmarker_no_adv := by
    intro s es s' out ms hst x hx
    cases s with
    | accept => cases hst
    | running cur subs =>
        unfold simStep at hst
        dsimp only at hst
        cases h0 : es (head0 (subHeads S)) with
        | none =>
            rw [h0] at hst
            dsimp only at hst
            split_ifs at hst with hacc
            · cases hst; rfl
        | some a =>
            rw [h0] at hst
            dsimp only at hst
            cases hf : findFirstUnknown (isKnown S dfas subs es) with
            | none =>
                rw [hf] at hst
                dsimp only at hst
                exact simStepBranch_endmarker_no_adv S T enum dfas cur subs es a h0
                  (fun _ => false) (fun _ _ => rfl) hst x hx
            | some i =>
                rw [hf] at hst
                dsimp only at hst
                cases hsub : (subs i).1 with
                | accept => rw [hsub] at hst; cases hst
                | running qbs_i q_i =>
                    rw [hsub] at hst
                    dsimp only at hst
                    cases hnone_last : (es (headSub (subHeads S) i lastHead)).isNone with
                    | true =>
                        simp only [hnone_last, ↓reduceIte] at hst
                        cases hst
                    | false =>
                        simp only [hnone_last, Bool.false_eq_true, ↓reduceIte] at hst
                        cases hast : allSuffixStep (dfas i) (.running qbs_i q_i)
                            (projSub (subHeads S) es i) with
                        | none => rw [hast] at hst; cases hst
                        | some res =>
                            rcases res with ⟨q'_i, out_i, ms_i⟩
                            rw [hast] at hst
                            dsimp only at hst
                            have hbase : ∀ y, es y = none → liftMove (subHeads S) i ms_i y = false := by
                              intro y hy
                              unfold liftMove
                              cases hdec : (packHeadEquiv (subHeads S)).symm y with
                              | none => rfl
                              | some p =>
                                  rcases p with ⟨j, h⟩
                                  by_cases hji : j = i
                                  · subst hji
                                    simp only [↓reduceDIte]
                                    have hy_eq : headSub (subHeads S) j h = y := by
                                      unfold headSub
                                      rw [← hdec, Equiv.apply_symm_apply]
                                    have hproj : projSub (subHeads S) es j h = none := by
                                      unfold projSub
                                      rw [hy_eq, hy]
                                    exact (allSuffixMH1DFT (dfas j)).endmarker_no_adv
                                      (.running qbs_i q_i) (projSub (subHeads S) es j)
                                      q'_i out_i ms_i hast h hproj
                                  · simp [hji]
                            cases hf2 : findFirstUnknown (isKnown S dfas _ es) with
                            | none =>
                                rw [hf2] at hst
                                dsimp only at hst
                                exact simStepBranch_endmarker_no_adv S T enum dfas cur _ es a h0
                                  (liftMove (subHeads S) i ms_i) hbase hst x hx
                            | some _ =>
                                rw [hf2] at hst
                                cases hst
                                exact hbase x hx
  no_adv_implies_accept := by
    intro s es s' out ms hst hall
    cases s with
    | accept => cases hst
    | running cur subs =>
        unfold simStep at hst
        dsimp only at hst
        cases h0 : es (head0 (subHeads S)) with
        | none =>
            rw [h0] at hst
            dsimp only at hst
            split_ifs at hst with hacc
            · cases hst; rfl
        | some a =>
            rw [h0] at hst
            dsimp only at hst
            cases hf : findFirstUnknown (isKnown S dfas subs es) with
            | none =>
                rw [hf] at hst
                dsimp only at hst
                have hm := simStepBranch_advances_head0 S T enum dfas cur subs es a
                  (fun _ => false) hst
                rw [hall (head0 (subHeads S))] at hm
                cases hm
            | some i =>
                rw [hf] at hst
                dsimp only at hst
                cases hsub : (subs i).1 with
                | accept => rw [hsub] at hst; cases hst
                | running qbs_i q_i =>
                    rw [hsub] at hst
                    dsimp only at hst
                    cases hnone_last : (es (headSub (subHeads S) i lastHead)).isNone with
                    | true =>
                        simp only [hnone_last, ↓reduceIte] at hst
                        cases hst
                    | false =>
                        simp only [hnone_last, Bool.false_eq_true, ↓reduceIte] at hst
                        have hlast_some : (projSub (subHeads S) es i lastHead).isSome = true := by
                          unfold projSub
                          cases hle : es (headSub (subHeads S) i lastHead) with
                          | none => simp [hle] at hnone_last
                          | some _ => rfl
                        obtain ⟨qbs'_i, q'_i, out_i, ms_i, hast, _, hmov, hmov_true⟩ :=
                          allSuffixStep_of_last_isSome (dfas i) qbs_i q_i
                            (projSub (subHeads S) es i) hlast_some
                        rw [hast] at hst
                        dsimp only at hst
                        cases hf2 : findFirstUnknown (isKnown S dfas _ es) with
                        | none =>
                            rw [hf2] at hst
                            dsimp only at hst
                            have hm := simStepBranch_advances_head0 S T enum dfas cur _ es a
                              (liftMove (subHeads S) i ms_i) hst
                            rw [hall (head0 (subHeads S))] at hm
                            cases hm
                        | some _ =>
                            rw [hf2] at hst
                            cases hst
                            have hm := hall (headSub (subHeads S) i hmov)
                            rw [liftMove_headSub_self, hmov_true] at hm
                            cases hm

/-! ## Section 3: Invariant `J` (`d0` and `d1..d4`), Lemmas 9–10, and Theorem 11 -/

/-- Converts an `Option Bool` verdict slot into a 0- or 1-element Boolean list. -/
def optBoolToList : Option Bool → List Bool
  | none => []
  | some b => [b]

/-- Invariant `J` of Raszyk–Basin–Traytel (2019), Section 4.3:
- `(d0)` on accepting state `q̃_f`: `T.accepts w c.out`;
- `(d1..d4)` on running state `(cur, subs)` with simulation head position `p0 = c.pos head0`:
  - `(d1)` `T.Run T.start (w.take p0) cur c.out`;
  - `(d2)` every sub-transducer `i` satisfies `AllSuffixInv (dfas i) w` with accumulated output
    `ts ++ t_{i,1} ++ t_{i,2}` (`|ts| = p0`), non-accepting state, and ordered cache
    (`t_{i,1} = none → t_{i,2} = none`);
  - `(d3)` at least one sub-transducer has an uncached verdict (`t_{i,1} = none ∨ t_{i,2} = none`);
  - `(d4)` once `p0 > 0`, `cur` has an accepting continuation on the remaining suffix `w.drop p0`. -/
def SimInv (T : OneWayNFT Q α β) (_enum : Fin n ≃ Q)
    (dfas : (i : Fin n) → RS59DFA (S i) α) (w : List α)
    (c : MH1DFT.Config (SimState Q S) β (totalHeads (subHeads S))) : Prop :=
  match c.state with
  | .accept => T.accepts w c.out
  | .running cur subs =>
      let p0 := c.pos (head0 (subHeads S))
      T.Run T.start (w.take p0) cur c.out ∧
      (∀ i : Fin n,
        ∃ ts : List Bool, ts.length = p0 ∧
          AllSuffixInv (dfas i) w
            ⟨ts ++ optBoolToList (subs i).2.1 ++ optBoolToList (subs i).2.2,
              (subs i).1, projSub (subHeads S) c.pos i⟩ ∧
          (subs i).1 ≠ .accept ∧
          ((subs i).2.1 = none → (subs i).2.2 = none)) ∧
      (∃ i : Fin n, (subs i).2.1 = none ∨ (subs i).2.2 = none) ∧
      (0 < p0 → ∃ qf o', T.accept qf = true ∧ T.Run cur (w.drop p0) qf o')

/-- **Lemma 9 (Initial Invariant `J`):** for every word `w`, the initial configuration of `Ã`
satisfies `SimInv` (directly from Lemma 5). -/
theorem lemma9_initial_invariant (T : OneWayNFT Q α β) (enum : Fin n ≃ Q)
    (dfas : (i : Fin n) → RS59DFA (S i) α) (w : List α) :
    SimInv S T enum dfas w (simMH1DFT S T enum dfas).initCfg := by
  unfold SimInv MH1DFT.initCfg simMH1DFT
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [OneWayNFT.Run.nil]
  · intro i
    refine ⟨[], rfl, ?_, by simp [allSuffixMH1DFT], fun _ => rfl⟩
    change AllSuffixInv (dfas i) w (allSuffixMH1DFT (dfas i)).initCfg
    exact lemma5_initial_invariant (dfas i) w
  · exact ⟨enum.symm T.start, Or.inl rfl⟩
  · intro h; omega

/-- Helper: under `(d2)` and valid positions, cached `t_{i, 1} = some b1` equals
`(dfas i).acceptsBool (w.drop p0)`, and `effT2 = some b2` (when `p0 < |w|`) equals
`(dfas i).acceptsBool (w.drop (p0 + 1))`. -/
theorem simInv_verdicts_sound (dfas : (i : Fin n) → RS59DFA (S i) α) (w : List α)
    {subs : (i : Fin n) → AllSuffixState (S i) × Option Bool × Option Bool}
    {pos : Fin (totalHeads (subHeads S)) → ℕ}
    (hv : ∀ x, pos x ≤ w.length)
    (hd2 : ∀ i : Fin n,
      ∃ ts : List Bool, ts.length = pos (head0 (subHeads S)) ∧
        AllSuffixInv (dfas i) w
          ⟨ts ++ optBoolToList (subs i).2.1 ++ optBoolToList (subs i).2.2,
            (subs i).1, projSub (subHeads S) pos i⟩ ∧
        (subs i).1 ≠ .accept ∧
        ((subs i).2.1 = none → (subs i).2.2 = none))
    (i : Fin n) :
    (∀ b1, (subs i).2.1 = some b1 →
      b1 = (dfas i).acceptsBool (w.drop (pos (head0 (subHeads S))))) ∧
    (pos (head0 (subHeads S)) < w.length →
      ∀ b1 b2, (subs i).2.1 = some b1 →
        effT2 S dfas subs (MH1DFT.tapeVec w pos) i = some b2 →
        b2 = (dfas i).acceptsBool (w.drop (pos (head0 (subHeads S)) + 1))) := by
  obtain ⟨ts, hts_len, hinv, hnotacc, _⟩ := hd2 i
  cases hst : (subs i).1 with
  | accept => exact False.elim (hnotacc hst)
  | running qbs q =>
      rw [hst] at hinv
      dsimp only [AllSuffixInv] at hinv
      rcases hinv with ⟨⟨hlen, hget⟩, _, _, _, _, _, _, _⟩
      constructor
      · intro b1 ht1
        rw [ht1] at hget
        have hlt : ts.length < (ts ++ optBoolToList (some b1) ++ optBoolToList (subs i).2.2).length := by
          simp [optBoolToList]
        have hg := hget ts.length hlt
        have helem : (ts ++ optBoolToList (some b1) ++ optBoolToList (subs i).2.2)[ts.length]'hlt = b1 := by
          simp [optBoolToList, List.append_assoc]
        rw [← helem, hg, hts_len]
      · intro hp0_lt b1 b2 ht1 heff
        unfold effT2 at heff
        cases ht2 : (subs i).2.2 with
        | some b =>
            rw [ht2] at heff
            cases heff
            rw [ht1, ht2] at hget
            dsimp only [optBoolToList] at hget
            have hlt : ts.length + 1 < (ts ++ [b1] ++ [b2]).length := by simp
            have hg := hget (ts.length + 1) hlt
            have helem : (ts ++ [b1] ++ [b2])[ts.length + 1]'hlt = b2 := by
              rw [List.getElem_append_right (by simp)]
              simp
            rw [← helem, hg, hts_len]
        | none =>
            rw [ht2] at heff
            dsimp only at heff
            split_ifs at heff with hnone
            · cases heff
              have hlast_eq : pos (headSub (subHeads S) i lastHead) = w.length := by
                have hle := hv (headSub (subHeads S) i lastHead)
                have hge : w.length ≤ pos (headSub (subHeads S) i lastHead) := by
                  unfold MH1DFT.tapeVec at hnone
                  rw [Option.isNone_iff_eq_none, List.getElem?_eq_none_iff] at hnone
                  exact hnone
                omega
              rw [ht1, ht2] at hlen
              simp only [optBoolToList, List.length_append, List.length_cons, List.length_nil,
                Nat.add_zero, hts_len, projSub, hlast_eq] at hlen
              have hdrop : w.drop (pos (head0 (subHeads S)) + 1) = [] := by
                rw [hlen, List.drop_length]
              rw [hdrop]
              rfl

/-- Helper: under `(d2)` with `pos head0 < |w|`, if `isKnown i = false`, then sub-transducer `i`'s
last head is strictly before `|w|` (so the unreachable endmarker guard never triggers on reachable
configurations). -/
theorem simInv_unknown_last_lt (dfas : (i : Fin n) → RS59DFA (S i) α) (w : List α)
    {subs : (i : Fin n) → AllSuffixState (S i) × Option Bool × Option Bool}
    {pos : Fin (totalHeads (subHeads S)) → ℕ}
    (hp0_lt : pos (head0 (subHeads S)) < w.length)
    (hd2 : ∀ i : Fin n,
      ∃ ts : List Bool, ts.length = pos (head0 (subHeads S)) ∧
        AllSuffixInv (dfas i) w
          ⟨ts ++ optBoolToList (subs i).2.1 ++ optBoolToList (subs i).2.2,
            (subs i).1, projSub (subHeads S) pos i⟩ ∧
        (subs i).1 ≠ .accept ∧
        ((subs i).2.1 = none → (subs i).2.2 = none))
    {i : Fin n} (hunk : isKnown S dfas subs (MH1DFT.tapeVec w pos) i = false) :
    pos (headSub (subHeads S) i lastHead) < w.length := by
  obtain ⟨ts, hts_len, hinv, hnotacc, hord⟩ := hd2 i
  cases hst : (subs i).1 with
  | accept => exact False.elim (hnotacc hst)
  | running qbs q =>
      rw [hst] at hinv
      dsimp only [AllSuffixInv] at hinv
      rcases hinv with ⟨⟨hlen, _⟩, _, _, _, _, _, _, _⟩
      unfold isKnown at hunk
      cases ht1 : (subs i).2.1 with
      | none =>
          have ht2 := hord ht1
          rw [ht1, ht2] at hlen
          simp only [optBoolToList, List.append_nil, hts_len, projSub] at hlen
          omega
      | some b1 =>
          simp only [ht1, Option.isSome_some, Bool.true_and] at hunk
          unfold effT2 at hunk
          cases ht2 : (subs i).2.2 with
          | some b2 => simp [ht2] at hunk
          | none =>
              rw [ht2] at hunk
              dsimp only at hunk
              by_cases hnone : (MH1DFT.tapeVec w pos (headSub (subHeads S) i lastHead)).isNone = true
              · simp [hnone] at hunk
              · unfold MH1DFT.tapeVec at hnone
                by_contra hge
                rw [List.getElem?_eq_none (by omega)] at hnone
                exact hnone rfl

/-- Helper: `simStepBranch` preserves `SimInv` whenever all `isKnown` hold and `d1, d2, d4` hold
at the pre-branch state `(cur, subs, pos)` (used by both the pre-check branch and Line 12). -/
theorem simStepBranch_preserves_inv (T : OneWayNFT Q α β) (enum : Fin n ≃ Q)
    (dfas : (i : Fin n) → RS59DFA (S i) α)
    (hdfas : ∀ i w, (dfas i).accepts w ↔ (T.underlyingNFA (enum i)).accepts w)
    (w : List α)
    {out0 : List β} {cur : Q}
    {subs : (i : Fin n) → AllSuffixState (S i) × Option Bool × Option Bool}
    {pos : Fin (totalHeads (subHeads S)) → ℕ}
    {a : α} {baseMove : Fin (totalHeads (subHeads S)) → Bool}
    {s' : SimState Q S} {out_step : List β} {ms : Fin (totalHeads (subHeads S)) → Bool}
    (h0 : MH1DFT.tapeVec w pos (head0 (subHeads S)) = some a)
    (hall_known : ∀ i, isKnown S dfas subs (MH1DFT.tapeVec w pos) i = true)
    (hd1 : T.Run T.start (w.take (pos (head0 (subHeads S)))) cur out0)
    (hd2_after : ∀ i : Fin n,
      ∃ ts : List Bool, ts.length = pos (head0 (subHeads S)) ∧
        AllSuffixInv (dfas i) w
          ⟨ts ++ optBoolToList (subs i).2.1 ++ optBoolToList (subs i).2.2,
            (subs i).1, projSub (subHeads S) (MH1DFT.advPos pos baseMove) i⟩ ∧
        (subs i).1 ≠ .accept ∧
        ((subs i).2.1 = none → (subs i).2.2 = none))
    (hd2_pre : ∀ i : Fin n,
      ∃ ts : List Bool, ts.length = pos (head0 (subHeads S)) ∧
        AllSuffixInv (dfas i) w
          ⟨ts ++ optBoolToList (subs i).2.1 ++ optBoolToList (subs i).2.2,
            (subs i).1, projSub (subHeads S) pos i⟩ ∧
        (subs i).1 ≠ .accept ∧
        ((subs i).2.1 = none → (subs i).2.2 = none))
    (hv_pre : ∀ x, pos x ≤ w.length)
    (hst : simStepBranch S T enum dfas cur subs (MH1DFT.tapeVec w pos) a baseMove =
      some (s', out_step, ms)) :
    SimInv S T enum dfas w ⟨out0 ++ out_step, s', MH1DFT.advPos pos ms⟩ := by
  let _ : Fintype Q := inferInstance
  have hp0_lt : pos (head0 (subHeads S)) < w.length := by
    unfold MH1DFT.tapeVec at h0
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at h0
    cases h0
  have ha_eq : w[pos (head0 (subHeads S))]'hp0_lt = a := by
    unfold MH1DFT.tapeVec at h0
    rw [List.getElem?_eq_getElem hp0_lt] at h0
    exact Option.some.inj h0
  unfold simStepBranch at hst
  split_ifs at hst with ht1_cur
  cases hp : pickNextEdge T enum cur a (effT2 S dfas subs (MH1DFT.tapeVec w pos)) with
  | none => rw [hp] at hst; cases hst
  | some p =>
      rcases p with ⟨q', out1⟩
      rw [hp] at hst
      cases hst
      obtain ⟨hedge, heff_q'⟩ := pickNextEdge_eq_some T enum cur a _ hp
      unfold SimInv
      dsimp only
      have hpos0 : MH1DFT.advPos pos (orMove baseMove (moveHead0 (subHeads S)))
          (head0 (subHeads S)) = pos (head0 (subHeads S)) + 1 :=
        advPos_head0_orMove_head0 (subHeads S) pos baseMove
      refine ⟨?_, ?_, ⟨enum.symm T.start, Or.inr rfl⟩, ?_⟩
      · rw [hpos0, List.take_succ_eq_append_getElem hp0_lt, ha_eq]
        exact hd1.snoc hedge
      · intro i
        obtain ⟨ts, hts_len, hinv, hnotacc, _⟩ := hd2_after i
        have hki := hall_known i
        unfold isKnown at hki
        cases ht1 : (subs i).2.1 with
        | none => simp [ht1] at hki
        | some b1 =>
            refine ⟨ts ++ [b1], by simp [hts_len, hpos0], ?_, hnotacc, fun _ => rfl⟩
            rw [projSub_advPos_orMove_head0]
            rw [ht1] at hinv
            simpa [optBoolToList, List.append_assoc] using hinv
      · intro _
        rw [hpos0]
        have hk := hall_known (enum.symm q')
        unfold isKnown at hk
        cases ht1 : (subs (enum.symm q')).2.1 with
        | none => simp [ht1] at hk
        | some b1 =>
            have hvs := (simInv_verdicts_sound S dfas w hv_pre hd2_pre (enum.symm q')).2
              hp0_lt b1 true ht1 heff_q'
            have hacc_dfa : (dfas (enum.symm q')).accepts (w.drop (pos (head0 (subHeads S)) + 1)) := by
              rw [RS59DFA.accepts_iff_acceptsBool]
              exact hvs.symm
            have hacc_nfa : (T.underlyingNFA q').accepts (w.drop (pos (head0 (subHeads S)) + 1)) := by
              have h := (hdfas (enum.symm q') _).mp hacc_dfa
              simpa using h
            exact (T.underlyingNFA_accepts_iff q' _).mp hacc_nfa

/-- **Lemma 10 (Step Preservation of Invariant `J`):** every valid step of the repaired Figure 6
transducer `Ã` preserves `SimInv`. -/
theorem lemma10_step_invariant (T : OneWayNFT Q α β) (enum : Fin n ≃ Q)
    (dfas : (i : Fin n) → RS59DFA (S i) α)
    (hdfas : ∀ i w, (dfas i).accepts w ↔ (T.underlyingNFA (enum i)).accepts w)
    (w : List α)
    (c₁ c₂ : MH1DFT.Config (SimState Q S) β (totalHeads (subHeads S)))
    (hv : MH1DFT.ValidPos w c₁) (hinv : SimInv S T enum dfas w c₁)
    (hstep : (simMH1DFT S T enum dfas).stepCfg w c₁ = some c₂) :
    SimInv S T enum dfas w c₂ := by
  rcases c₁ with ⟨out0, s, pos⟩
  cases s with
  | accept =>
      unfold MH1DFT.stepCfg at hstep
      simp [simMH1DFT, simStep] at hstep
  | running cur subs =>
      dsimp only [SimInv] at hinv
      rcases hinv with ⟨hd1, hd2, hd3, hd4⟩
      unfold MH1DFT.stepCfg at hstep
      dsimp only [simMH1DFT] at hstep
      unfold simStep at hstep
      dsimp only at hstep
      cases h0 : MH1DFT.tapeVec w pos (head0 (subHeads S)) with
      | none =>
          rw [h0] at hstep
          dsimp only at hstep
          split_ifs at hstep with hacc
          · cases hstep
            unfold SimInv
            dsimp only
            have hp0_eq : pos (head0 (subHeads S)) = w.length := by
              have hle : pos (head0 (subHeads S)) ≤ w.length := hv (head0 (subHeads S))
              have hge : w.length ≤ pos (head0 (subHeads S)) := by
                unfold MH1DFT.tapeVec at h0
                exact List.getElem?_eq_none_iff.mp h0
              omega
            rw [hp0_eq, List.take_length] at hd1
            exact ⟨cur, hacc, by simpa using hd1⟩
      | some a =>
          rw [h0] at hstep
          dsimp only at hstep
          have hp0_lt : pos (head0 (subHeads S)) < w.length := by
            unfold MH1DFT.tapeVec at h0
            by_contra hge
            rw [List.getElem?_eq_none (by omega)] at h0
            cases h0
          cases hf : findFirstUnknown (isKnown S dfas subs (MH1DFT.tapeVec w pos)) with
          | none =>
              rw [hf] at hstep
              dsimp only at hstep
              cases hbr : simStepBranch S T enum dfas cur subs (MH1DFT.tapeVec w pos) a
                  (fun _ => false) with
              | none => rw [hbr] at hstep; cases hstep
              | some res =>
                  rcases res with ⟨s', out_step, ms⟩
                  rw [hbr] at hstep
                  cases hstep
                  have hall := (findFirstUnknown_eq_none_iff _).mp hf
                  have hpos_id : MH1DFT.advPos pos (fun _ => false) = pos := by
                    funext x; rfl
                  exact simStepBranch_preserves_inv S T enum dfas hdfas w h0 hall
                    hd1 (by rw [hpos_id]; exact hd2) hd2 hv hbr
          | some i =>
              rw [hf] at hstep
              dsimp only at hstep
              have hunk := findFirstUnknown_eq_some _ hf
              have hlast_lt := simInv_unknown_last_lt S dfas w hp0_lt hd2 hunk
              obtain ⟨ts_i, hts_i_len, hinv_i, hnotacc_i, hord_i⟩ := hd2 i
              cases hsub_i : (subs i).1 with
              | accept => exact False.elim (hnotacc_i hsub_i)
              | running qbs_i q_i =>
                  rw [hsub_i] at hstep
                  dsimp only at hstep
                  have hlast_not_none :
                      (MH1DFT.tapeVec w pos (headSub (subHeads S) i lastHead)).isNone = false := by
                    unfold MH1DFT.tapeVec
                    rw [List.getElem?_eq_getElem hlast_lt]
                    rfl
                  simp only [hlast_not_none, Bool.false_eq_true, ↓reduceIte] at hstep
                  have hlast_some :
                      (projSub (subHeads S) (MH1DFT.tapeVec w pos) i lastHead).isSome = true := by
                    unfold projSub MH1DFT.tapeVec
                    rw [List.getElem?_eq_getElem hlast_lt]
                    rfl
                  obtain ⟨qbs'_i, q'_i, out_i, ms_i, hast, hout_le, _, _⟩ :=
                    allSuffixStep_of_last_isSome (dfas i) qbs_i q_i
                      (projSub (subHeads S) (MH1DFT.tapeVec w pos) i) hlast_some
                  rw [hast] at hstep
                  dsimp only at hstep
                  set subs1 : (j : Fin n) → AllSuffixState (S j) × Option Bool × Option Bool :=
                    fun j =>
                      if hji : j = i then
                        hji ▸ updateSubSlot (subs i) (.running qbs'_i q'_i) out_i
                      else
                        subs j
                  set ms1 := liftMove (subHeads S) i ms_i
                  have hstep_sub :
                      (allSuffixMH1DFT (dfas i)).stepCfg w
                        ⟨ts_i ++ optBoolToList (subs i).2.1 ++ optBoolToList (subs i).2.2,
                          .running qbs_i q_i, projSub (subHeads S) pos i⟩ =
                      some ⟨ts_i ++ optBoolToList (subs i).2.1 ++ optBoolToList (subs i).2.2 ++ out_i,
                        .running qbs'_i q'_i, MH1DFT.advPos (projSub (subHeads S) pos i) ms_i⟩ := by
                    have htp : MH1DFT.tapeVec w (projSub (subHeads S) pos i) =
                        projSub (subHeads S) (MH1DFT.tapeVec w pos) i := rfl
                    unfold MH1DFT.stepCfg
                    dsimp only [allSuffixMH1DFT]
                    rw [htp, hast]
                  have hv_sub : MH1DFT.ValidPos w
                      (MH1DFT.Config.mk
                        (ts_i ++ optBoolToList (subs i).2.1 ++ optBoolToList (subs i).2.2)
                        (AllSuffixState.running qbs_i q_i) (projSub (subHeads S) pos i)) :=
                    fun h => hv (headSub (subHeads S) i h)
                  have hinv_i' := lemma6_step_invariant (dfas i) w _ _ hv_sub
                    (by rwa [hsub_i] at hinv_i) hstep_sub
                  have hout_eq :
                      ts_i ++ optBoolToList (subs i).2.1 ++ optBoolToList (subs i).2.2 ++ out_i =
                        ts_i ++ optBoolToList (subs1 i).2.1 ++ optBoolToList (subs1 i).2.2 := by
                    have hs1i : subs1 i = updateSubSlot (subs i) (.running qbs'_i q'_i) out_i := by
                      simp [subs1]
                    rw [hs1i]
                    cases out_i with
                    | nil => simp [updateSubSlot]
                    | cons b rest =>
                        have hrest : rest = [] := by
                          cases rest with
                          | nil => rfl
                          | cons _ _ => simp at hout_le
                        subst hrest
                        unfold updateSubSlot
                        cases ht1 : (subs i).2.1 with
                        | none =>
                            have ht2 := hord_i ht1
                            simp [ht2, optBoolToList]
                        | some b1 =>
                            have ht2 : (subs i).2.2 = none := by
                              unfold isKnown at hunk
                              simp only [ht1, Option.isSome_some, Bool.true_and] at hunk
                              unfold effT2 at hunk
                              cases h2 : (subs i).2.2 with
                              | none => rfl
                              | some b2 => simp [h2] at hunk
                            simp [ht2, optBoolToList, List.append_assoc]
                  have hord_i' : (subs1 i).2.1 = none → (subs1 i).2.2 = none := by
                    have hs1i : subs1 i = updateSubSlot (subs i) (.running qbs'_i q'_i) out_i := by
                      simp [subs1]
                    rw [hs1i]
                    cases out_i with
                    | nil => simpa [updateSubSlot] using hord_i
                    | cons b rest =>
                        unfold updateSubSlot
                        cases ht1 : (subs i).2.1 with
                        | none => simp
                        | some b1 => simp
                  have hnotacc_i' : (subs1 i).1 ≠ .accept := by
                    have hs1i : subs1 i = updateSubSlot (subs i) (.running qbs'_i q'_i) out_i := by
                      simp [subs1]
                    rw [hs1i]
                    cases out_i with
                    | nil => simp [updateSubSlot]
                    | cons b rest =>
                        unfold updateSubSlot
                        split_ifs <;> simp
                  have hstate_i' : (subs1 i).1 = .running qbs'_i q'_i := by
                    have hs1i : subs1 i = updateSubSlot (subs i) (.running qbs'_i q'_i) out_i := by
                      simp [subs1]
                    rw [hs1i]
                    cases out_i with
                    | nil => rfl
                    | cons b rest =>
                        unfold updateSubSlot
                        split_ifs <;> rfl
                  have hd2_1 : ∀ k : Fin n,
                      ∃ ts : List Bool, ts.length = pos (head0 (subHeads S)) ∧
                        AllSuffixInv (dfas k) w
                          ⟨ts ++ optBoolToList (subs1 k).2.1 ++ optBoolToList (subs1 k).2.2,
                            (subs1 k).1, projSub (subHeads S) (MH1DFT.advPos pos ms1) k⟩ ∧
                        (subs1 k).1 ≠ .accept ∧
                        ((subs1 k).2.1 = none → (subs1 k).2.2 = none) := by
                    intro k
                    by_cases hki : k = i
                    · subst hki
                      refine ⟨ts_i, hts_i_len, ?_, hnotacc_i', hord_i'⟩
                      rw [← hout_eq, hstate_i', projSub_advPos_liftMove_self]
                      exact hinv_i'
                    · obtain ⟨ts_k, hts_k_len, hinv_k, hna_k, hord_k⟩ := hd2 k
                      have hs1k : subs1 k = subs k := by simp [subs1, hki]
                      refine ⟨ts_k, hts_k_len, ?_, by rwa [hs1k], by rwa [hs1k]⟩
                      rw [hs1k, projSub_advPos_liftMove_ne (subHeads S) pos hki]
                      exact hinv_k
                  have hv_ms1 : ∀ x, MH1DFT.advPos pos ms1 x ≤ w.length := by
                    intro x
                    unfold MH1DFT.advPos ms1 liftMove
                    cases hdec : (packHeadEquiv (subHeads S)).symm x with
                    | none => simpa using hv x
                    | some p =>
                        rcases p with ⟨j, h⟩
                        by_cases hji : j = i
                        · subst hji
                          simp only [↓reduceDIte]
                          have hx_eq : headSub (subHeads S) j h = x := by
                            unfold headSub
                            rw [← hdec, Equiv.apply_symm_apply]
                          have hv_step := (allSuffixMH1DFT (dfas j)).stepCfg_validPos w hv_sub hstep_sub h
                          simpa [MH1DFT.advPos, projSub, hx_eq] using hv_step
                        · simpa [hji] using hv x
                  cases hf2 : findFirstUnknown (isKnown S dfas subs1 (MH1DFT.tapeVec w pos)) with
                  | none =>
                      rw [hf2] at hstep
                      dsimp only at hstep
                      cases hbr : simStepBranch S T enum dfas cur subs1 (MH1DFT.tapeVec w pos) a ms1 with
                      | none => rw [hbr] at hstep; cases hstep
                      | some res =>
                          rcases res with ⟨s', out_step, ms⟩
                          rw [hbr] at hstep
                          cases hstep
                          have hall := (findFirstUnknown_eq_none_iff _).mp hf2
                          -- Prove `simStepBranch` uses `effT2` agreeing with `w.drop (p0 + 1)` via `hd2_1`
                          have hpre_ok : ∀ k,
                              effT2 S dfas subs1 (MH1DFT.tapeVec w pos) k =
                                effT2 S dfas subs1 (MH1DFT.tapeVec w (MH1DFT.advPos pos ms1)) k := by
                            intro k
                            by_cases hki : k = i
                            · subst hki
                              have hk_known := hall k
                              unfold isKnown at hk_known
                              cases ht1' : (subs1 k).2.1 with
                              | none => simp [ht1'] at hk_known
                              | some b1' =>
                                  simp only [ht1', Option.isSome_some, Bool.true_and] at hk_known
                                  unfold effT2 at hk_known ⊢
                                  cases ht2' : (subs1 k).2.2 with
                                  | some b2' => rfl
                                  | none =>
                                      rw [ht2'] at hk_known
                                      dsimp only at hk_known
                                      rw [hlast_not_none] at hk_known
                                      simp at hk_known
                            · unfold effT2
                              have hpos_eq :
                                  MH1DFT.advPos pos ms1 (headSub (subHeads S) k lastHead) =
                                    pos (headSub (subHeads S) k lastHead) := by
                                exact congrFun (projSub_advPos_liftMove_ne (subHeads S) pos hki ms_i) lastHead
                              simp [MH1DFT.tapeVec, hpos_eq]
                          have hbr' : simStepBranch S T enum dfas cur subs1
                              (MH1DFT.tapeVec w (MH1DFT.advPos pos ms1)) a ms1 =
                              some (s', out_step, ms) := by
                            unfold simStepBranch at hbr ⊢
                            have hfun : effT2 S dfas subs1 (MH1DFT.tapeVec w pos) =
                                effT2 S dfas subs1 (MH1DFT.tapeVec w (MH1DFT.advPos pos ms1)) :=
                              funext hpre_ok
                            rwa [← hfun]
                          have hall' : ∀ k, isKnown S dfas subs1
                              (MH1DFT.tapeVec w (MH1DFT.advPos pos ms1)) k = true := by
                            intro k
                            have hk := hall k
                            unfold isKnown at hk ⊢
                            rwa [← hpre_ok k]
                          have h0' : MH1DFT.tapeVec w (MH1DFT.advPos pos ms1) (head0 (subHeads S)) =
                              some a := by
                            unfold MH1DFT.tapeVec
                            rw [advPos_head0_liftMove]
                            exact h0
                          have hhd1' : T.Run T.start
                              (w.take (MH1DFT.advPos pos ms1 (head0 (subHeads S)))) cur out0 := by
                            rw [advPos_head0_liftMove]; exact hd1
                          have hhd2' : ∀ k : Fin n,
                              ∃ ts : List Bool, ts.length = MH1DFT.advPos pos ms1 (head0 (subHeads S)) ∧
                                AllSuffixInv (dfas k) w
                                  ⟨ts ++ optBoolToList (subs1 k).2.1 ++ optBoolToList (subs1 k).2.2,
                                    (subs1 k).1, projSub (subHeads S) (MH1DFT.advPos pos ms1) k⟩ ∧
                                (subs1 k).1 ≠ .accept ∧
                                ((subs1 k).2.1 = none → (subs1 k).2.2 = none) := by
                            rw [advPos_head0_liftMove]; exact hd2_1
                          have hpos_id : MH1DFT.advPos (MH1DFT.advPos pos ms1) (fun _ => false) =
                              MH1DFT.advPos pos ms1 := by funext x; rfl
                          have hinv_br := simStepBranch_preserves_inv S T enum dfas hdfas w
                            (s' := s') (out_step := out_step)
                            (ms := orMove (fun _ => false) (moveHead0 (subHeads S)))
                            h0' hall' hhd1'
                            (by rw [hpos_id]; exact hhd2') hhd2' hv_ms1
                            (by
                              unfold simStepBranch at hbr' ⊢
                              by_cases ht1c : (subs1 (enum.symm cur)).2.1 = some true
                              · simp only [ht1c, ↓reduceIte] at hbr' ⊢
                                cases hp : pickNextEdge T enum cur a
                                    (effT2 S dfas subs1 (MH1DFT.tapeVec w (MH1DFT.advPos pos ms1))) with
                                | none => rw [hp] at hbr'; cases hbr'
                                | some p =>
                                    rcases p with ⟨q', out'⟩
                                    rw [hp] at hbr'
                                    cases hbr'
                                    rfl
                              · simp only [ht1c, ↓reduceIte] at hbr'; cases hbr')
                          -- Relate double-advanced positions to combined `orMove ms1 moveHead0`.
                          have hms_eq : ms = orMove ms1 (moveHead0 (subHeads S)) := by
                            unfold simStepBranch at hbr
                            split_ifs at hbr with ht1c
                            cases hp : pickNextEdge T enum cur a (effT2 S dfas subs1 (MH1DFT.tapeVec w pos)) with
                            | none => rw [hp] at hbr; cases hbr
                            | some p => rw [hp] at hbr; cases hbr; rfl
                          have hpos_comb :
                              MH1DFT.advPos (MH1DFT.advPos pos ms1)
                                (orMove (fun _ => false) (moveHead0 (subHeads S))) =
                              MH1DFT.advPos pos ms := by
                            rw [hms_eq]
                            funext x
                            by_cases hx : x = head0 (subHeads S)
                            · subst hx; simp [MH1DFT.advPos, orMove, ms1]
                            · simp [MH1DFT.advPos, orMove, moveHead0, hx]
                          rwa [hpos_comb] at hinv_br
                  | some k =>
                      rw [hf2] at hstep
                      cases hstep
                      have hunk_k := findFirstUnknown_eq_some _ hf2
                      unfold SimInv
                      dsimp only
                      rw [List.append_nil, advPos_head0_liftMove]
                      refine ⟨hd1, hd2_1, ?_, hd4⟩
                      refine ⟨k, ?_⟩
                      unfold isKnown at hunk_k
                      cases ht1k : (subs1 k).2.1 with
                      | none => exact Or.inl rfl
                      | some _ =>
                          simp only [ht1k, Option.isSome_some, Bool.true_and] at hunk_k
                          unfold effT2 at hunk_k
                          cases ht2k : (subs1 k).2.2 with
                          | none => exact Or.inr rfl
                          | some _ => simp [ht2k] at hunk_k

/-- Helper: if `simStepBranch` returns `none` under valid `SimInv` with all `isKnown`, then
`p0 = 0`, `cur = T.start`, and `T` rejects `w`. -/
theorem simStepBranch_none_implies_reject (T : OneWayNFT Q α β) (enum : Fin n ≃ Q)
    (dfas : (i : Fin n) → RS59DFA (S i) α)
    (hdfas : ∀ i w, (dfas i).accepts w ↔ (T.underlyingNFA (enum i)).accepts w)
    (w : List α)
    {out0 : List β} {cur : Q}
    {subs : (i : Fin n) → AllSuffixState (S i) × Option Bool × Option Bool}
    {pos : Fin (totalHeads (subHeads S)) → ℕ}
    {a : α} {baseMove : Fin (totalHeads (subHeads S)) → Bool}
    (hv : ∀ x, pos x ≤ w.length)
    (h0 : MH1DFT.tapeVec w pos (head0 (subHeads S)) = some a)
    (hall : ∀ i, isKnown S dfas subs (MH1DFT.tapeVec w pos) i = true)
    (hd1 : T.Run T.start (w.take (pos (head0 (subHeads S)))) cur out0)
    (hd2 : ∀ i : Fin n,
      ∃ ts : List Bool, ts.length = pos (head0 (subHeads S)) ∧
        AllSuffixInv (dfas i) w
          ⟨ts ++ optBoolToList (subs i).2.1 ++ optBoolToList (subs i).2.2,
            (subs i).1, projSub (subHeads S) pos i⟩ ∧
        (subs i).1 ≠ .accept ∧
        ((subs i).2.1 = none → (subs i).2.2 = none))
    (hd4 : 0 < pos (head0 (subHeads S)) →
      ∃ qf o', T.accept qf = true ∧ T.Run cur (w.drop (pos (head0 (subHeads S)))) qf o')
    (hnone : simStepBranch S T enum dfas cur subs (MH1DFT.tapeVec w pos) a baseMove = none) :
    ∀ o, ¬ T.accepts w o := by
  let _ : Fintype Q := inferInstance
  have hp0_lt : pos (head0 (subHeads S)) < w.length := by
    unfold MH1DFT.tapeVec at h0
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at h0
    cases h0
  have ha_eq : w[pos (head0 (subHeads S))]'hp0_lt = a := by
    unfold MH1DFT.tapeVec at h0
    rw [List.getElem?_eq_getElem hp0_lt] at h0
    exact Option.some.inj h0
  have hno_cont : ¬ ∃ qf o', T.accept qf = true ∧ T.Run cur (w.drop (pos (head0 (subHeads S)))) qf o' := by
    rintro ⟨qf, o', hacc, hrun⟩
    rw [List.drop_eq_getElem_cons hp0_lt, ha_eq, OneWayNFT.Run.cons_iff] at hrun
    rcases hrun with ⟨q', o1, o2, _, hedge, hrest⟩
    have hcur_nfa : (T.underlyingNFA cur).accepts (w.drop (pos (head0 (subHeads S)))) :=
      (T.underlyingNFA_accepts_iff cur _).mpr ⟨qf, o1 ++ o2, hacc,
        by rw [List.drop_eq_getElem_cons hp0_lt, ha_eq]; exact OneWayNFT.Run.step hedge hrest⟩
    have hq'_nfa : (T.underlyingNFA q').accepts (w.drop (pos (head0 (subHeads S)) + 1)) :=
      (T.underlyingNFA_accepts_iff q' _).mpr ⟨qf, o2, hacc, hrest⟩
    have hcur_dfa : (dfas (enum.symm cur)).accepts (w.drop (pos (head0 (subHeads S)))) := by
      rw [hdfas]; simpa using hcur_nfa
    have hq'_dfa : (dfas (enum.symm q')).accepts (w.drop (pos (head0 (subHeads S)) + 1)) := by
      rw [hdfas]; simpa using hq'_nfa
    have ht1_cur : (subs (enum.symm cur)).2.1 = some true := by
      have hk := hall (enum.symm cur)
      unfold isKnown at hk
      cases ht : (subs (enum.symm cur)).2.1 with
      | none => simp [ht] at hk
      | some b =>
          have hb := (simInv_verdicts_sound S dfas w hv hd2 (enum.symm cur)).1 b ht
          rw [RS59DFA.accepts_iff_acceptsBool] at hcur_dfa
          rw [hb, hcur_dfa]
    have heff_q' : effT2 S dfas subs (MH1DFT.tapeVec w pos) (enum.symm q') = some true := by
      have hk := hall (enum.symm q')
      unfold isKnown at hk
      cases ht1 : (subs (enum.symm q')).2.1 with
      | none => simp [ht1] at hk
      | some b1 =>
          simp only [ht1, Option.isSome_some, Bool.true_and] at hk
          cases he2 : effT2 S dfas subs (MH1DFT.tapeVec w pos) (enum.symm q') with
          | none => simp [he2] at hk
          | some b2 =>
              have hb := (simInv_verdicts_sound S dfas w hv hd2 (enum.symm q')).2 hp0_lt b1 b2 ht1 he2
              rw [RS59DFA.accepts_iff_acceptsBool] at hq'_dfa
              rw [hb, hq'_dfa]
    unfold simStepBranch at hnone
    simp only [ht1_cur, ↓reduceIte] at hnone
    cases hp : pickNextEdge T enum cur a (effT2 S dfas subs (MH1DFT.tapeVec w pos)) with
    | some p => rw [hp] at hnone; cases hnone
    | none =>
        have hnp := (pickNextEdge_eq_none_iff T enum cur a _).mp hp (q', o1) hedge
        exact hnp heff_q'
  have hp0_zero : pos (head0 (subHeads S)) = 0 := by
    by_contra hne
    exact hno_cont (hd4 (Nat.pos_of_ne_zero hne))
  rw [hp0_zero, List.take_zero, OneWayNFT.Run.nil_iff] at hd1
  rcases hd1 with ⟨rfl, _⟩
  rw [hp0_zero, List.drop_zero] at hno_cont
  intro o hacc
  exact hno_cont (by rcases hacc with ⟨qf, ha, hr⟩; exact ⟨qf, o, ha, hr⟩)

/-- **Parametric Theorem 11 (`simMH1DFT_rel_eq`):** for any functional `1NFT` `T`, state enumeration
`enum`, and suffix `1DFA` family `dfas` matching `T.underlyingNFA (enum i)`, the repaired Figure 6
`mh-1DFT` `simMH1DFT` accepts the exact same transduction as `T`. -/
theorem simMH1DFT_rel_eq (T : Functional1NFT Q α β) (enum : Fin n ≃ Q)
    (dfas : (i : Fin n) → RS59DFA (S i) α)
    (hdfas : ∀ i w, (dfas i).accepts w ↔ (T.toOneWayNFT.underlyingNFA (enum i)).accepts w) :
    (simMH1DFT S T.toOneWayNFT enum dfas).rel = T.toOneWayNFT.rel := by
  ext ⟨w, o⟩
  change (simMH1DFT S T.toOneWayNFT enum dfas).accepts w o ↔ T.toOneWayNFT.accepts w o
  set M := simMH1DFT S T.toOneWayNFT enum dfas
  have hinv : SimInv S T.toOneWayNFT enum dfas w (M.run w) :=
    M.run_invariant w (SimInv S T.toOneWayNFT enum dfas w)
      (lemma9_initial_invariant S T.toOneWayNFT enum dfas w)
      (lemma10_step_invariant S T.toOneWayNFT enum dfas hdfas w)
  have hv : MH1DFT.ValidPos w (M.run w) :=
    M.runFuel_validPos w _ (M.initCfg_validPos w)
  have hh : M.stepCfg w (M.run w) = none := M.run_halted w
  cases hs : (M.run w).state with
  | accept =>
      have hacc_run : T.toOneWayNFT.accepts w (M.run w).out := by
        unfold SimInv at hinv
        rw [hs] at hinv
        exact hinv
      rw [MH1DFT.accepts_iff_eval]
      unfold MH1DFT.eval
      dsimp only
      have hma : M.accept (M.run w).state = true := by
        change (match (M.run w).state with | .accept => true | .running _ _ => false) = true
        rw [hs]
      rw [hma]
      simp only [↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl; exact hacc_run
      · intro ho; exact T.functional w _ _ hacc_run ho
  | running cur subs =>
      have hnot_M : ¬ M.accepts w o := by
        rw [MH1DFT.accepts_iff_eval]
        unfold MH1DFT.eval
        dsimp only
        have hma : M.accept (M.run w).state = false := by
          change (match (M.run w).state with | .accept => true | .running _ _ => false) = false
          rw [hs]
        rw [hma]
        simp
      have hnot_T : ¬ T.toOneWayNFT.accepts w o := by
        unfold SimInv at hinv
        rw [hs] at hinv
        rcases hinv with ⟨hd1, hd2, hd3, hd4⟩
        set pos := (M.run w).pos
        set out0 := (M.run w).out
        have hh : simStep S T.toOneWayNFT enum dfas (.running cur subs) (MH1DFT.tapeVec w pos) = none := by
          unfold MH1DFT.stepCfg at hh
          have hMstep : M.step = simStep S T.toOneWayNFT enum dfas := rfl
          rw [hMstep, hs] at hh
          cases h : simStep S T.toOneWayNFT enum dfas (.running cur subs) (MH1DFT.tapeVec w pos) with
          | none => rfl
          | some res => rcases res with ⟨_, _, _⟩; rw [h] at hh; cases hh
        unfold simStep at hh
        dsimp only at hh
        cases h0 : MH1DFT.tapeVec w pos (head0 (subHeads S)) with
        | none =>
            rw [h0] at hh
            dsimp only at hh
            by_cases hacc : T.toOneWayNFT.accept cur = true
            · simp [hacc] at hh
            · have hp0_eq : pos (head0 (subHeads S)) = w.length := by
                have hle : pos (head0 (subHeads S)) ≤ w.length := hv (head0 (subHeads S))
                have hge : w.length ≤ pos (head0 (subHeads S)) := by
                  unfold MH1DFT.tapeVec at h0
                  exact List.getElem?_eq_none_iff.mp h0
                omega
              have hp0_zero : pos (head0 (subHeads S)) = 0 := by
                by_contra hne
                obtain ⟨qf, o', hqf, hrun⟩ := hd4 (Nat.pos_of_ne_zero hne)
                rw [hp0_eq, List.drop_length, OneWayNFT.Run.nil_iff] at hrun
                rcases hrun with ⟨rfl, _⟩
                exact hacc hqf
              have hw_nil : w = [] := List.eq_nil_of_length_eq_zero (hp0_eq.symm.trans hp0_zero)
              rw [hp0_zero, List.take_zero, OneWayNFT.Run.nil_iff] at hd1
              rcases hd1 with ⟨rfl, _⟩
              intro hT
              rcases hT with ⟨qf, hqf, hrun⟩
              rw [hw_nil, OneWayNFT.Run.nil_iff] at hrun
              rcases hrun with ⟨rfl, _⟩
              exact hacc hqf
        | some a =>
            rw [h0] at hh
            dsimp only at hh
            have hp0_lt : pos (head0 (subHeads S)) < w.length := by
              unfold MH1DFT.tapeVec at h0
              by_contra hge
              rw [List.getElem?_eq_none (by omega)] at h0
              cases h0
            cases hf : findFirstUnknown (isKnown S dfas subs (MH1DFT.tapeVec w pos)) with
            | none =>
                rw [hf] at hh
                dsimp only at hh
                have hbr_none : simStepBranch S T.toOneWayNFT enum dfas cur subs
                    (MH1DFT.tapeVec w pos) a (fun _ => false) = none := by
                  cases hbr : simStepBranch S T.toOneWayNFT enum dfas cur subs
                      (MH1DFT.tapeVec w pos) a (fun _ => false) with
                  | none => rfl
                  | some _ => rw [hbr] at hh; cases hh
                exact simStepBranch_none_implies_reject S T.toOneWayNFT enum dfas hdfas w hv h0
                  ((findFirstUnknown_eq_none_iff _).mp hf) hd1 hd2 hd4 hbr_none o
            | some i =>
                rw [hf] at hh
                dsimp only at hh
                have hunk := findFirstUnknown_eq_some _ hf
                have hlast_lt := simInv_unknown_last_lt S dfas w hp0_lt hd2 hunk
                obtain ⟨ts_i, hts_i_len, hinv_i, hnotacc_i, hord_i⟩ := hd2 i
                cases hsub_i : (subs i).1 with
                | accept => exact False.elim (hnotacc_i hsub_i)
                | running qbs_i q_i =>
                    rw [hsub_i] at hh
                    dsimp only at hh
                    have hlast_not_none :
                        (MH1DFT.tapeVec w pos (headSub (subHeads S) i lastHead)).isNone = false := by
                      unfold MH1DFT.tapeVec
                      rw [List.getElem?_eq_getElem hlast_lt]
                      rfl
                    simp only [hlast_not_none, Bool.false_eq_true, ↓reduceIte] at hh
                    have hlast_some :
                        (projSub (subHeads S) (MH1DFT.tapeVec w pos) i lastHead).isSome = true := by
                      unfold projSub MH1DFT.tapeVec
                      rw [List.getElem?_eq_getElem hlast_lt]
                      rfl
                    obtain ⟨qbs'_i, q'_i, out_i, ms_i, hast, hout_le, _, _⟩ :=
                      allSuffixStep_of_last_isSome (dfas i) qbs_i q_i
                        (projSub (subHeads S) (MH1DFT.tapeVec w pos) i) hlast_some
                    rw [hast] at hh
                    dsimp only at hh
                    set subs1 : (j : Fin n) → AllSuffixState (S j) × Option Bool × Option Bool :=
                      fun j =>
                        if hji : j = i then
                          hji ▸ updateSubSlot (subs i) (.running qbs'_i q'_i) out_i
                        else
                          subs j
                    set ms1 := liftMove (subHeads S) i ms_i
                    cases hf2 : findFirstUnknown (isKnown S dfas subs1 (MH1DFT.tapeVec w pos)) with
                    | some k => rw [hf2] at hh; cases hh
                    | none =>
                        rw [hf2] at hh
                        dsimp only at hh
                        have hbr_none : simStepBranch S T.toOneWayNFT enum dfas cur subs1
                            (MH1DFT.tapeVec w pos) a ms1 = none := by
                          cases hbr : simStepBranch S T.toOneWayNFT enum dfas cur subs1
                              (MH1DFT.tapeVec w pos) a ms1 with
                          | none => rfl
                          | some _ => rw [hbr] at hh; cases hh
                        -- Reuse `hd2_1` after stepping sub-transducer `i`
                        have hstep_sub :
                            (allSuffixMH1DFT (dfas i)).stepCfg w
                              (MH1DFT.Config.mk
                                (ts_i ++ optBoolToList (subs i).2.1 ++ optBoolToList (subs i).2.2)
                                (.running qbs_i q_i) (projSub (subHeads S) pos i)) =
                            some (MH1DFT.Config.mk
                              (ts_i ++ optBoolToList (subs i).2.1 ++ optBoolToList (subs i).2.2 ++ out_i)
                              (.running qbs'_i q'_i) (MH1DFT.advPos (projSub (subHeads S) pos i) ms_i)) := by
                          have htp : MH1DFT.tapeVec w (projSub (subHeads S) pos i) =
                              projSub (subHeads S) (MH1DFT.tapeVec w pos) i := rfl
                          unfold MH1DFT.stepCfg
                          dsimp only [allSuffixMH1DFT]
                          rw [htp, hast]
                        have hv_sub : MH1DFT.ValidPos w
                            (MH1DFT.Config.mk
                              (ts_i ++ optBoolToList (subs i).2.1 ++ optBoolToList (subs i).2.2)
                              (AllSuffixState.running qbs_i q_i) (projSub (subHeads S) pos i)) :=
                          fun h => hv (headSub (subHeads S) i h)
                        have hinv_i' := lemma6_step_invariant (dfas i) w _ _ hv_sub
                          (by rwa [hsub_i] at hinv_i) hstep_sub
                        have hout_eq :
                            ts_i ++ optBoolToList (subs i).2.1 ++ optBoolToList (subs i).2.2 ++ out_i =
                              ts_i ++ optBoolToList (subs1 i).2.1 ++ optBoolToList (subs1 i).2.2 := by
                          have hs1i : subs1 i = updateSubSlot (subs i) (.running qbs'_i q'_i) out_i := by
                            simp [subs1]
                          rw [hs1i]
                          cases out_i with
                          | nil => simp [updateSubSlot]
                          | cons b rest =>
                              have hrest : rest = [] := by
                                cases rest with
                                | nil => rfl
                                | cons _ _ => simp at hout_le
                              subst hrest
                              unfold updateSubSlot
                              cases ht1 : (subs i).2.1 with
                              | none =>
                                  have ht2 := hord_i ht1
                                  simp [ht2, optBoolToList]
                              | some b1 =>
                                  have ht2 : (subs i).2.2 = none := by
                                    unfold isKnown at hunk
                                    simp only [ht1, Option.isSome_some, Bool.true_and] at hunk
                                    unfold effT2 at hunk
                                    cases h2 : (subs i).2.2 with
                                    | none => rfl
                                    | some b2 => simp [h2] at hunk
                                  simp [ht2, optBoolToList, List.append_assoc]
                        have hord_i' : (subs1 i).2.1 = none → (subs1 i).2.2 = none := by
                          have hs1i : subs1 i = updateSubSlot (subs i) (.running qbs'_i q'_i) out_i := by
                            simp [subs1]
                          rw [hs1i]
                          cases out_i with
                          | nil => simpa [updateSubSlot] using hord_i
                          | cons b rest =>
                              unfold updateSubSlot
                              cases ht1 : (subs i).2.1 with
                              | none => simp
                              | some b1 => simp
                        have hnotacc_i' : (subs1 i).1 ≠ .accept := by
                          have hs1i : subs1 i = updateSubSlot (subs i) (.running qbs'_i q'_i) out_i := by
                            simp [subs1]
                          rw [hs1i]
                          cases out_i with
                          | nil => simp [updateSubSlot]
                          | cons b rest => unfold updateSubSlot; split_ifs <;> simp
                        have hstate_i' : (subs1 i).1 = .running qbs'_i q'_i := by
                          have hs1i : subs1 i = updateSubSlot (subs i) (.running qbs'_i q'_i) out_i := by
                            simp [subs1]
                          rw [hs1i]
                          cases out_i with
                          | nil => rfl
                          | cons b rest => unfold updateSubSlot; split_ifs <;> rfl
                        have hd2_1 : ∀ k : Fin n,
                            ∃ ts : List Bool, ts.length = MH1DFT.advPos pos ms1 (head0 (subHeads S)) ∧
                              AllSuffixInv (dfas k) w
                                ⟨ts ++ optBoolToList (subs1 k).2.1 ++ optBoolToList (subs1 k).2.2,
                                  (subs1 k).1, projSub (subHeads S) (MH1DFT.advPos pos ms1) k⟩ ∧
                              (subs1 k).1 ≠ .accept ∧
                              ((subs1 k).2.1 = none → (subs1 k).2.2 = none) := by
                          rw [advPos_head0_liftMove]
                          intro k
                          by_cases hki : k = i
                          · subst hki
                            refine ⟨ts_i, hts_i_len, ?_, hnotacc_i', hord_i'⟩
                            rw [← hout_eq, hstate_i', projSub_advPos_liftMove_self]
                            exact hinv_i'
                          · obtain ⟨ts_k, hts_k_len, hinv_k, hna_k, hord_k⟩ := hd2 k
                            have hs1k : subs1 k = subs k := by simp [subs1, hki]
                            refine ⟨ts_k, hts_k_len, ?_, by rwa [hs1k], by rwa [hs1k]⟩
                            rw [hs1k, projSub_advPos_liftMove_ne (subHeads S) pos hki]
                            exact hinv_k
                        have hv_ms1 : ∀ x, MH1DFT.advPos pos ms1 x ≤ w.length := by
                          intro x
                          unfold MH1DFT.advPos ms1 liftMove
                          cases hdec : (packHeadEquiv (subHeads S)).symm x with
                          | none => simpa using hv x
                          | some p =>
                              rcases p with ⟨j, h⟩
                              by_cases hji : j = i
                              · subst hji
                                simp only [↓reduceDIte]
                                have hx_eq : headSub (subHeads S) j h = x := by
                                  unfold headSub
                                  rw [← hdec, Equiv.apply_symm_apply]
                                have hv_step := (allSuffixMH1DFT (dfas j)).stepCfg_validPos w hv_sub hstep_sub h
                                simpa [MH1DFT.advPos, projSub, hx_eq] using hv_step
                              · simpa [hji] using hv x
                        have hall := (findFirstUnknown_eq_none_iff _).mp hf2
                        have hpre_ok : ∀ k,
                            effT2 S dfas subs1 (MH1DFT.tapeVec w pos) k =
                              effT2 S dfas subs1 (MH1DFT.tapeVec w (MH1DFT.advPos pos ms1)) k := by
                          intro k
                          by_cases hki : k = i
                          · subst hki
                            have hk_known := hall k
                            unfold isKnown at hk_known
                            cases ht1' : (subs1 k).2.1 with
                            | none => simp [ht1'] at hk_known
                            | some b1' =>
                                simp only [ht1', Option.isSome_some, Bool.true_and] at hk_known
                                unfold effT2 at hk_known ⊢
                                cases ht2' : (subs1 k).2.2 with
                                | some _ => rfl
                                | none =>
                                    rw [ht2'] at hk_known
                                    dsimp only at hk_known
                                    rw [hlast_not_none] at hk_known
                                    simp at hk_known
                          · unfold effT2
                            have hpos_eq :
                                MH1DFT.advPos pos ms1 (headSub (subHeads S) k lastHead) =
                                  pos (headSub (subHeads S) k lastHead) :=
                              congrFun (projSub_advPos_liftMove_ne (subHeads S) pos hki ms_i) lastHead
                            simp [MH1DFT.tapeVec, hpos_eq]
                        have h0' : MH1DFT.tapeVec w (MH1DFT.advPos pos ms1) (head0 (subHeads S)) =
                            some a := by
                          unfold MH1DFT.tapeVec; rw [advPos_head0_liftMove]; exact h0
                        have hbr_none' : simStepBranch S T.toOneWayNFT enum dfas cur subs1
                            (MH1DFT.tapeVec w (MH1DFT.advPos pos ms1)) a ms1 = none := by
                          unfold simStepBranch at hbr_none ⊢
                          have hfun : effT2 S dfas subs1 (MH1DFT.tapeVec w pos) =
                              effT2 S dfas subs1 (MH1DFT.tapeVec w (MH1DFT.advPos pos ms1)) :=
                            funext hpre_ok
                          rwa [← hfun]
                        have hall' : ∀ k, isKnown S dfas subs1
                            (MH1DFT.tapeVec w (MH1DFT.advPos pos ms1)) k = true := by
                          intro k
                          have hk := hall k
                          unfold isKnown at hk ⊢
                          rwa [← hpre_ok k]
                        exact simStepBranch_none_implies_reject S T.toOneWayNFT enum dfas hdfas w
                          hv_ms1 h0' hall'
                          (by rw [advPos_head0_liftMove]; exact hd1) hd2_1
                          (by rw [advPos_head0_liftMove]; exact hd4) hbr_none' o
      exact iff_of_false hnot_M hnot_T

end SimConstruction

/-- Casting the head-count index of an `MH1DFT` preserves its accepted relation. -/
theorem mh1dft_cast_rel {Q α β : Type} {κ₁ κ₂ : ℕ} (h : κ₁ = κ₂) (M : MH1DFT Q α β κ₁) :
    (h ▸ M).rel = M.rel := by
  subst h
  rfl

/-- **Theorem 11 (Determinizing Functional `1NFT`s via `mh-1DFT`s):**
For every functional `1NFT` `T` over a finite state space `Q`, there exists a finite-state
`(1 + |Q| · (2^{|Q|} + 1))`-head deterministic transducer `M` (constructed via Rabin–Scott
`RS59NFA.subsetDFA` and parallel all-suffix regular matchers) accepting the exact same
transduction `M.rel = T.toOneWayNFT.rel`. -/
theorem theorem11_f1nft_to_mh1dft {Q α β : Type} [Fintype Q] [DecidableEq Q]
    (T : Functional1NFT Q α β) :
    ∃ (Q' : Type) (_ : Fintype Q') (_ : DecidableEq Q')
      (M : MH1DFT Q' α β (1 + Fintype.card Q * (2 ^ Fintype.card Q + 1))),
      M.rel = T.toOneWayNFT.rel := by
  let enum : Fin (Fintype.card Q) ≃ Q := (Fintype.equivFin Q).symm
  let S : Fin (Fintype.card Q) → Type := fun _ => Finset Q
  let dfas : (i : Fin (Fintype.card Q)) → RS59DFA (S i) α :=
    fun i => RS59NFA.subsetDFA (T.toOneWayNFT.underlyingNFA (enum i))
  have hdfas : ∀ i w, (dfas i).accepts w ↔ (T.toOneWayNFT.underlyingNFA (enum i)).accepts w :=
    fun i w => RS59NFA.subsetDFA_accepts _ w
  have hκ : totalHeads (subHeads S) = 1 + Fintype.card Q * (2 ^ Fintype.card Q + 1) := by
    unfold totalHeads subHeads
    have hcard : ∀ i : Fin (Fintype.card Q), Fintype.card (S i) + 1 = 2 ^ Fintype.card Q + 1 :=
      fun _ => by simp [S]
    simp only [hcard, sumFin_const]
  let M0 := simMH1DFT S T.toOneWayNFT enum dfas
  have hrel0 : M0.rel = T.toOneWayNFT.rel := simMH1DFT_rel_eq S T enum dfas hdfas
  refine ⟨SimState Q S, inferInstance, inferInstance, hκ ▸ M0, ?_⟩
  rw [mh1dft_cast_rel hκ M0, hrel0]

/-! ## Section 4: Example 8 (20-Head `Ã`) and Refutation of Literal Figure 6 -/

/-- Explicit computable equivalence `Fin 5 ≃ Ex1State` for Example 8. -/
def ex1EquivFin : Fin 5 ≃ Ex1State where
  toFun
    | ⟨0, _⟩ => .qs
    | ⟨1, _⟩ => .q00
    | ⟨2, _⟩ => .q01
    | ⟨3, _⟩ => .q10
    | ⟨4, _⟩ => .q11
  invFun
    | .qs => ⟨0, by decide⟩
    | .q00 => ⟨1, by decide⟩
    | .q01 => ⟨2, by decide⟩
    | .q10 => ⟨3, by decide⟩
    | .q11 => ⟨4, by decide⟩
  left_inv := fun i => by fin_cases i <;> rfl
  right_inv := fun s => by cases s <;> rfl

/-- 2-state `1DFA` accepting all nonempty binary words (`L_s` in Example 8). -/
def ex8DFANonEmpty : RS59DFA Bool Bool where
  start := false
  step := fun _ _ => true
  accept := fun q => q

/-- 3-state `1DFA` accepting words with last symbol `target` when `acceptEmpty = false`, or words
that are empty or end with `target` when `acceptEmpty = true` (`L_{0,0}, L_{0,1}, L_{1,0}, L_{1,1}`
in Example 8). -/
def ex8DFALast (target acceptEmpty : Bool) : RS59DFA (Fin 3) Bool where
  start := ⟨0, by decide⟩
  step := fun _ b => if b then ⟨2, by decide⟩ else ⟨1, by decide⟩
  accept := fun q =>
    match q.val with
    | 0 => acceptEmpty
    | 1 => !target
    | _ => target

/-- State-space family for Example 8 (`2` states for `L_s`, `3` states for each `L_{i,j}`). -/
def ex8StateFamily : Fin 5 → Type
  | ⟨0, _⟩ => Bool
  | ⟨1, _⟩ => Fin 3
  | ⟨2, _⟩ => Fin 3
  | ⟨3, _⟩ => Fin 3
  | ⟨4, _⟩ => Fin 3

instance instFintypeEx8StateFamily : (i : Fin 5) → Fintype (ex8StateFamily i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype Bool)
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 3))
  | ⟨2, _⟩ => inferInstanceAs (Fintype (Fin 3))
  | ⟨3, _⟩ => inferInstanceAs (Fintype (Fin 3))
  | ⟨4, _⟩ => inferInstanceAs (Fintype (Fin 3))

instance instDecidableEqEx8StateFamily : (i : Fin 5) → DecidableEq (ex8StateFamily i)
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq Bool)
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (Fin 3))
  | ⟨2, _⟩ => inferInstanceAs (DecidableEq (Fin 3))
  | ⟨3, _⟩ => inferInstanceAs (DecidableEq (Fin 3))
  | ⟨4, _⟩ => inferInstanceAs (DecidableEq (Fin 3))

/-- Minimal suffix `1DFA` family for Example 8:
- `i = 0` (`qs`): nonempty binary words (`2` states -> `3` heads);
- `i = 1` (`q00`): empty or ending in `0` (`3` states -> `4` heads);
- `i = 2` (`q01`): nonempty ending in `0` (`3` states -> `4` heads);
- `i = 3` (`q10`): nonempty ending in `1` (`3` states -> `4` heads);
- `i = 4` (`q11`): empty or ending in `1` (`3` states -> `4` heads). -/
def ex8DFAs : (i : Fin 5) → RS59DFA (ex8StateFamily i) Bool
  | ⟨0, _⟩ => ex8DFANonEmpty
  | ⟨1, _⟩ => ex8DFALast false true
  | ⟨2, _⟩ => ex8DFALast false false
  | ⟨3, _⟩ => ex8DFALast true false
  | ⟨4, _⟩ => ex8DFALast true true

/-- Example 8 uses exactly `1 + 3 + 4 · 4 = 20` reading heads. -/
theorem ex8_totalHeads_eq_20 : totalHeads (subHeads ex8StateFamily) = 20 := by
  decide

/-- Correctness of `ex8DFANonEmpty`. -/
theorem ex8DFANonEmpty_accepts_iff (w : List Bool) :
    ex8DFANonEmpty.accepts w ↔ w ≠ [] := by
  cases w with
  | nil => simp [RS59DFA.accepts, RS59DFA.eval, ex8DFANonEmpty]
  | cons a rest =>
      have hev : ∀ (r : List Bool), ex8DFANonEmpty.evalFrom true r = true := by
        intro r; induction r with
        | nil => rfl
        | cons _ _ ih => exact ih
      unfold RS59DFA.accepts RS59DFA.eval
      rw [RS59DFA.evalFrom_cons]
      change ex8DFANonEmpty.accept (ex8DFANonEmpty.evalFrom true rest) = true ↔ a :: rest ≠ []
      rw [hev rest]
      simp [ex8DFANonEmpty]

/-- Correctness of `ex8DFALast`. -/
theorem ex8DFALast_accepts_iff (target acceptEmpty : Bool) (w : List Bool) :
    (ex8DFALast target acceptEmpty).accepts w ↔
      (w = [] ∧ acceptEmpty = true) ∨
      ∃ hne : w ≠ [], w.getLast hne = target := by
  cases w with
  | nil =>
      simp [RS59DFA.accepts, RS59DFA.eval, ex8DFALast]
  | cons a rest =>
      have hstep : ∀ (r : List Bool) (c : Bool),
          (ex8DFALast target acceptEmpty).evalFrom (if c then ⟨2, by decide⟩ else ⟨1, by decide⟩) r =
            if (c :: r).getLast (List.cons_ne_nil c r) then ⟨2, by decide⟩ else ⟨1, by decide⟩ := by
        intro r
        induction r with
        | nil => intro c; rfl
        | cons b r ih =>
            intro c
            rw [RS59DFA.evalFrom_cons]
            have hst : (ex8DFALast target acceptEmpty).step
                (if c then ⟨2, by decide⟩ else ⟨1, by decide⟩) b =
                if b then ⟨2, by decide⟩ else ⟨1, by decide⟩ := rfl
            rw [hst, ih b, List.getLast_cons (List.cons_ne_nil b r)]
      unfold RS59DFA.accepts RS59DFA.eval
      rw [RS59DFA.evalFrom_cons]
      change (ex8DFALast target acceptEmpty).accept
          ((ex8DFALast target acceptEmpty).evalFrom
            (if a then ⟨2, by decide⟩ else ⟨1, by decide⟩) rest) = true ↔ _
      rw [hstep rest a]
      simp only [List.cons_ne_nil, false_and, false_or]
      cases hlast : (a :: rest).getLast (List.cons_ne_nil a rest) <;> cases target <;>
        simp [ex8DFALast, hlast]

/-- Each minimal Example 8 `1DFA` accepts the exact suffix language of `ex1NFT.underlyingNFA`. -/
theorem ex8DFAs_accepts_iff (i : Fin 5) (w : List Bool) :
    (ex8DFAs i).accepts w ↔ (ex1NFT.underlyingNFA (ex1EquivFin i)).accepts w := by
  rw [OneWayNFT.underlyingNFA_accepts_iff]
  match i with
  | ⟨0, _⟩ =>
      change ex8DFANonEmpty.accepts w ↔ ∃ qf o, ex1NFT.accept qf = true ∧ ex1NFT.Run .qs w qf o
      rw [ex8DFANonEmpty_accepts_iff]
      constructor
      · intro hne
        cases w with
        | nil => exact False.elim (hne rfl)
        | cons a rest =>
            have h := (ex1NFT_accepts_iff (a :: rest) _).mpr rfl
            rcases h with ⟨qf, ha, hr⟩
            exact ⟨qf, _, ha, hr⟩
      · rintro ⟨qf, o, ha, hr⟩
        have h := (ex1NFT_accepts_iff w o).mp ⟨qf, ha, hr⟩
        cases w with
        | nil => simp [ex1Target] at h
        | cons _ _ => exact List.cons_ne_nil _ _
  | ⟨1, _⟩ =>
      change (ex8DFALast false true).accepts w ↔
        ∃ qf o, ex1NFT.accept qf = true ∧ ex1NFT.Run (ex1GuessState false false) w qf o
      rw [ex8DFALast_accepts_iff]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨hne, hlast⟩)
        · exact ⟨Ex1State.q00, [], rfl, OneWayNFT.Run.nil Ex1State.q00⟩
        · refine ⟨.q00, List.replicate w.length false, rfl, ?_⟩
          rw [ex1NFT_run_guess_iff]
          have hl : (false :: w).getLast (List.cons_ne_nil false w) = false := by
            rw [List.getLast_cons hne]; exact hlast
          exact ⟨by rw [hl]; rfl, rfl⟩
      · rintro ⟨qf, o, ha, hr⟩
        rw [ex1NFT_run_guess_iff] at hr
        rcases hr with ⟨rfl, rfl⟩
        have hEq := (ex1NFT_accept_guess false _).mp ha
        cases w with
        | nil => exact Or.inl ⟨rfl, rfl⟩
        | cons a rest =>
            right
            refine ⟨List.cons_ne_nil a rest, ?_⟩
            rw [List.getLast_cons (List.cons_ne_nil a rest)] at hEq
            exact hEq.symm
  | ⟨2, _⟩ =>
      change (ex8DFALast false false).accepts w ↔
        ∃ qf o, ex1NFT.accept qf = true ∧ ex1NFT.Run (ex1GuessState false true) w qf o
      rw [ex8DFALast_accepts_iff]
      constructor
      · rintro (⟨_, hf⟩ | ⟨hne, hlast⟩)
        · cases hf
        · refine ⟨.q00, List.replicate w.length false, rfl, ?_⟩
          rw [ex1NFT_run_guess_iff]
          have hl : (true :: w).getLast (List.cons_ne_nil true w) = false := by
            rw [List.getLast_cons hne]; exact hlast
          exact ⟨by rw [hl]; rfl, rfl⟩
      · rintro ⟨qf, o, ha, hr⟩
        rw [ex1NFT_run_guess_iff] at hr
        rcases hr with ⟨rfl, rfl⟩
        have hEq := (ex1NFT_accept_guess false _).mp ha
        cases w with
        | nil => simp at hEq
        | cons a rest =>
            right
            refine ⟨List.cons_ne_nil a rest, ?_⟩
            rw [List.getLast_cons (List.cons_ne_nil a rest)] at hEq
            exact hEq.symm
  | ⟨3, _⟩ =>
      change (ex8DFALast true false).accepts w ↔
        ∃ qf o, ex1NFT.accept qf = true ∧ ex1NFT.Run (ex1GuessState true false) w qf o
      rw [ex8DFALast_accepts_iff]
      constructor
      · rintro (⟨_, hf⟩ | ⟨hne, hlast⟩)
        · cases hf
        · refine ⟨.q11, List.replicate w.length true, rfl, ?_⟩
          rw [ex1NFT_run_guess_iff]
          have hl : (false :: w).getLast (List.cons_ne_nil false w) = true := by
            rw [List.getLast_cons hne]; exact hlast
          exact ⟨by rw [hl]; rfl, rfl⟩
      · rintro ⟨qf, o, ha, hr⟩
        rw [ex1NFT_run_guess_iff] at hr
        rcases hr with ⟨rfl, rfl⟩
        have hEq := (ex1NFT_accept_guess true _).mp ha
        cases w with
        | nil => simp at hEq
        | cons a rest =>
            right
            refine ⟨List.cons_ne_nil a rest, ?_⟩
            rw [List.getLast_cons (List.cons_ne_nil a rest)] at hEq
            exact hEq.symm
  | ⟨4, _⟩ =>
      change (ex8DFALast true true).accepts w ↔
        ∃ qf o, ex1NFT.accept qf = true ∧ ex1NFT.Run (ex1GuessState true true) w qf o
      rw [ex8DFALast_accepts_iff]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨hne, hlast⟩)
        · exact ⟨Ex1State.q11, [], rfl, OneWayNFT.Run.nil Ex1State.q11⟩
        · refine ⟨.q11, List.replicate w.length true, rfl, ?_⟩
          rw [ex1NFT_run_guess_iff]
          have hl : (true :: w).getLast (List.cons_ne_nil true w) = true := by
            rw [List.getLast_cons hne]; exact hlast
          exact ⟨by rw [hl]; rfl, rfl⟩
      · rintro ⟨qf, o, ha, hr⟩
        rw [ex1NFT_run_guess_iff] at hr
        rcases hr with ⟨rfl, rfl⟩
        have hEq := (ex1NFT_accept_guess true _).mp ha
        cases w with
        | nil => exact Or.inl ⟨rfl, rfl⟩
        | cons a rest =>
            right
            refine ⟨List.cons_ne_nil a rest, ?_⟩
            rw [List.getLast_cons (List.cons_ne_nil a rest)] at hEq
            exact hEq.symm

/-- The 20-head repaired Figure 6 transducer from Example 8 simulating `ex1Functional1NFT`. -/
def ex8SimMH1DFT :
    MH1DFT (SimState Ex1State ex8StateFamily) Bool Bool (totalHeads (subHeads ex8StateFamily)) :=
  simMH1DFT ex8StateFamily ex1NFT ex1EquivFin ex8DFAs

/-- **Example 8 Exact Characterization:** `ex8SimMH1DFT` computes `ex1Target w` on all `w`. -/
theorem ex8SimMH1DFT_eval (w : List Bool) :
    ex8SimMH1DFT.eval w = ex1Target w := by
  have hrel : ex8SimMH1DFT.rel = ex1NFT.rel :=
    simMH1DFT_rel_eq ex8StateFamily ex1Functional1NFT ex1EquivFin ex8DFAs ex8DFAs_accepts_iff
  cases ht : ex1Target w with
  | none =>
      cases hev : ex8SimMH1DFT.eval w with
      | none => rfl
      | some o =>
          have ha : ex8SimMH1DFT.accepts w o := (MH1DFT.accepts_iff_eval _ _ _).mpr hev
          have h1 : ex1NFT.accepts w o := by
            have hm : (w, o) ∈ ex8SimMH1DFT.rel := ha
            rw [hrel] at hm
            exact hm
          rw [ex1NFT_accepts_iff, ht] at h1
          cases h1
  | some o =>
      have h1 : ex1NFT.accepts w o := (ex1NFT_accepts_iff w o).mpr ht
      have hm : (w, o) ∈ ex8SimMH1DFT.rel := by rw [hrel]; exact h1
      exact (MH1DFT.accepts_iff_eval _ _ _).mp hm

/-- Literal (unrepaired) Figure 6 transition function on Example 8: checks raw
`(t_{i,1}, t_{i,2}) ∈ {0, 1}²` without `effT2` endmarker resolution or the `unknowns = ∅`
pre-check, stepping sub-transducer `Ã_{L_i}` directly even when its last head is on `⊣`. -/
def literalFig6Ex8Step (s : SimState Ex1State ex8StateFamily)
    (es : Fin (totalHeads (subHeads ex8StateFamily)) → Option Bool) :
    Option (SimState Ex1State ex8StateFamily × List Bool ×
      (Fin (totalHeads (subHeads ex8StateFamily)) → Bool)) :=
  match s with
  | .accept => none
  | .running cur subs =>
      match es (head0 (subHeads ex8StateFamily)) with
      | none =>
          if ex1NFT.accept cur then some (.accept, [], fun _ => false)
          else none
      | some a =>
          let rawKnown : Fin 5 → Bool := fun i => (subs i).2.1.isSome && (subs i).2.2.isSome
          match findFirstUnknown rawKnown with
          | none => none
          | some i =>
              match allSuffixStep (ex8DFAs i) (subs i).1
                  (projSub (subHeads ex8StateFamily) es i) with
              | none => none
              | some (q'_i, out_i, ms_i) =>
                  let subs1 : (j : Fin 5) →
                      AllSuffixState (ex8StateFamily j) × Option Bool × Option Bool :=
                    fun j =>
                      if hji : j = i then
                        hji ▸ updateSubSlot (subs i) q'_i out_i
                      else
                        subs j
                  let ms1 := liftMove (subHeads ex8StateFamily) i ms_i
                  let rawKnown1 : Fin 5 → Bool :=
                    fun j => (subs1 j).2.1.isSome && (subs1 j).2.2.isSome
                  match findFirstUnknown rawKnown1 with
                  | none =>
                      if (subs1 (ex1EquivFin.symm cur)).2.1 = some true then
                        match pickNextEdge ex1NFT ex1EquivFin cur a (fun j => (subs1 j).2.2) with
                        | none => none
                        | some (q', out) =>
                            let subs2 := fun j => ((subs1 j).1, (subs1 j).2.2, none)
                            some (.running q' subs2, out,
                              orMove ms1 (moveHead0 (subHeads ex8StateFamily)))
                      else none
                  | some _ => some (.running cur subs1, [], ms1)

/-- Single raw configuration step of literal Figure 6 on Example 8. -/
def literalFig6Ex8StepCfg (w : List Bool)
    (c : MH1DFT.Config (SimState Ex1State ex8StateFamily) Bool
      (totalHeads (subHeads ex8StateFamily))) :
    Option (MH1DFT.Config (SimState Ex1State ex8StateFamily) Bool
      (totalHeads (subHeads ex8StateFamily))) :=
  match literalFig6Ex8Step c.state (MH1DFT.tapeVec w c.pos) with
  | none => none
  | some (q', o', ms) => some ⟨c.out ++ o', q', MH1DFT.advPos c.pos ms⟩

/-- Runs literal Figure 6 on Example 8 for `n` steps from `ex8SimMH1DFT.initCfg`. -/
def literalFig6Ex8Run (w : List Bool) :
    ℕ → MH1DFT.Config (SimState Ex1State ex8StateFamily) Bool
      (totalHeads (subHeads ex8StateFamily))
  | 0 => ex8SimMH1DFT.initCfg
  | n + 1 =>
      let c := literalFig6Ex8Run w n
      match literalFig6Ex8StepCfg w c with
      | none => c
      | some c' => c'

/-- Predicate checking whether literal Figure 6 violates Definition 2's strict-progress axiom
(`ms = ~0` to a non-accepting state) at step `t` on word `w`. -/
def literalFig6ViolatesAt (w : List Bool) (t : ℕ) : Bool :=
  let c := literalFig6Ex8Run w t
  match literalFig6Ex8Step c.state (MH1DFT.tapeVec w c.pos) with
  | none => false
  | some (s', _, ms) =>
      match s' with
      | .accept => false
      | .running _ _ => decide (∀ x, ms x = false)

/-- **Refutation of Literal Figure 6 on `w = "0"`:** at step `t = 2` on `w = [false]`, literal
Figure 6 steps sub-transducer `Ã_{L_s}` on `⊣`, producing a zero-move transition (`ms = ~0`) into
a non-accepting state, violating Definition 2 condition 2. -/
theorem literal_fig6_def2_violation_w0 :
    ∃ t : ℕ, ∃ (s' : SimState Ex1State ex8StateFamily) (out : List Bool)
      (ms : Fin (totalHeads (subHeads ex8StateFamily)) → Bool),
      let c := literalFig6Ex8Run [false] t
      literalFig6Ex8Step c.state (MH1DFT.tapeVec [false] c.pos) = some (s', out, ms) ∧
      s' ≠ .accept ∧ ∀ x, ms x = false := by
  have hv : ∃ t ∈ List.range 15, literalFig6ViolatesAt [false] t = true := by decide
  rcases hv with ⟨t, _, ht⟩
  refine ⟨t, ?_⟩
  unfold literalFig6ViolatesAt at ht
  dsimp only at ht
  cases hst : literalFig6Ex8Step (literalFig6Ex8Run [false] t).state
      (MH1DFT.tapeVec [false] (literalFig6Ex8Run [false] t).pos) with
  | none => rw [hst] at ht; cases ht
  | some res =>
      rcases res with ⟨s', out, ms⟩
      rw [hst] at ht
      cases s' with
      | accept => cases ht
      | running cur subs =>
          refine ⟨.running cur subs, out, ms, hst, by simp, ?_⟩
          simpa using ht

/-- **Refutation of Literal Figure 6 on `w = "01"`:** literal Figure 6 also violates Definition 2
condition 2 (`ms = ~0` to a non-accepting state) on the length-2 word `w = [false, true]`. -/
theorem literal_fig6_def2_violation_w01 :
    ∃ t : ℕ, ∃ (s' : SimState Ex1State ex8StateFamily) (out : List Bool)
      (ms : Fin (totalHeads (subHeads ex8StateFamily)) → Bool),
      let c := literalFig6Ex8Run [false, true] t
      literalFig6Ex8Step c.state (MH1DFT.tapeVec [false, true] c.pos) = some (s', out, ms) ∧
      s' ≠ .accept ∧ ∀ x, ms x = false := by
  have hv : ∃ t ∈ List.range 40, literalFig6ViolatesAt [false, true] t = true := by decide
  rcases hv with ⟨t, _, ht⟩
  refine ⟨t, ?_⟩
  unfold literalFig6ViolatesAt at ht
  dsimp only at ht
  cases hst : literalFig6Ex8Step (literalFig6Ex8Run [false, true] t).state
      (MH1DFT.tapeVec [false, true] (literalFig6Ex8Run [false, true] t).pos) with
  | none => rw [hst] at ht; cases ht
  | some res =>
      rcases res with ⟨s', out, ms⟩
      rw [hst] at ht
      cases s' with
      | accept => cases ht
      | running cur subs =>
          refine ⟨.running cur subs, out, ms, hst, by simp, ?_⟩
          simpa using ht

/-- Predicate checking whether at step `t` of repaired `ex8SimMH1DFT` on `w`, head 0 is not on `⊣`
and yet `findFirstUnknown (isKnown ...) = none` (`unknowns = ∅` before Line 5). -/
def unknownsEmptyBeforeLine5At (w : List Bool) (t : ℕ) : Bool :=
  let c := ex8SimMH1DFT.runFuel w t ex8SimMH1DFT.initCfg
  match c.state with
  | .accept => false
  | .running _ subs =>
      let es := MH1DFT.tapeVec w c.pos
      (es (head0 (subHeads ex8StateFamily))).isSome &&
      (findFirstUnknown (isKnown ex8StateFamily ex8DFAs subs es)).isNone

/-- Discrete intermediate-value helper: a sequence starting at `0` that increases by at most `1` per
step and reaches at least `m + 1` must step directly from `m` to `m + 1`. -/
theorem discrete_ivt_step (g : ℕ → ℕ) (h0 : g 0 = 0) (hstep : ∀ t, g (t + 1) ≤ g t + 1) :
    ∀ {N m : ℕ}, m + 1 ≤ g N → ∃ t, g t = m ∧ g (t + 1) = m + 1
  | 0, m, hN => by rw [h0] at hN; omega
  | N + 1, m, hN => by
      by_cases hprev : m + 1 ≤ g N
      · exact discrete_ivt_step g h0 hstep hprev
      · have hle := hstep N
        exact ⟨N, by omega, by omega⟩

/-- Any configuration of `simMH1DFT` reaching `.accept` has head 0 parked on the right endmarker
`w.length`. -/
theorem simMH1DFT_pos0_eq_len_of_accept {Q α β : Type} [Fintype Q] [DecidableEq Q]
    {n : ℕ} (S : Fin n → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (T : OneWayNFT Q α β) (enum : Fin n ≃ Q)
    (dfas : (i : Fin n) → RS59DFA (S i) α) (w : List α) :
    ∀ t, ((simMH1DFT S T enum dfas).runFuel w t (simMH1DFT S T enum dfas).initCfg).state = .accept →
      ((simMH1DFT S T enum dfas).runFuel w t (simMH1DFT S T enum dfas).initCfg).pos
        (head0 (subHeads S)) = w.length
  | 0, hacc => by cases hacc
  | t + 1, hacc => by
      set M := simMH1DFT S T enum dfas
      have hadd : M.runFuel w (t + 1) M.initCfg = M.runFuel w 1 (M.runFuel w t M.initCfg) :=
        M.runFuel_add w t 1 M.initCfg
      rw [hadd] at hacc ⊢
      set c := M.runFuel w t M.initCfg
      have hv : MH1DFT.ValidPos w c := M.runFuel_validPos w t (M.initCfg_validPos w)
      simp only [MH1DFT.runFuel] at hacc ⊢
      cases hs : M.stepCfg w c with
      | none =>
          rw [hs] at hacc
          dsimp only at hacc ⊢
          exact simMH1DFT_pos0_eq_len_of_accept S T enum dfas w t hacc
      | some c' =>
          rw [hs] at hacc
          dsimp only at hacc ⊢
          unfold MH1DFT.stepCfg at hs
          dsimp only [M, simMH1DFT] at hs
          cases hst : simStep S T enum dfas c.state (MH1DFT.tapeVec w c.pos) with
          | none => rw [hst] at hs; cases hs
          | some res =>
              rcases res with ⟨s', o', ms'⟩
              rw [hst] at hs
              cases hs
              dsimp only at hacc ⊢
              cases hcst : c.state with
              | accept => rw [hcst] at hst; cases hst
              | running cur subs =>
                  rw [hcst] at hst
                  unfold simStep at hst
                  dsimp only at hst
                  cases h0 : MH1DFT.tapeVec w c.pos (head0 (subHeads S)) with
                  | none =>
                      rw [h0] at hst
                      dsimp only at hst
                      split_ifs at hst with hta
                      cases hst
                      have hge : w.length ≤ c.pos (head0 (subHeads S)) := by
                        unfold MH1DFT.tapeVec at h0
                        exact List.getElem?_eq_none_iff.mp h0
                      have hle := hv (head0 (subHeads S))
                      simp only [MH1DFT.advPos, Bool.false_eq_true, ↓reduceIte]
                      omega
                  | some a =>
                      rw [h0] at hst
                      dsimp only at hst
                      have hne : s' ≠ .accept := by
                        have hbr : ∀ subs' bm,
                            simStepBranch S T enum dfas cur subs' (MH1DFT.tapeVec w c.pos) a bm =
                              some (s', o', ms') → s' ≠ .accept := by
                          intro subs' bm hsb
                          unfold simStepBranch at hsb
                          split_ifs at hsb
                          cases hp : pickNextEdge T enum cur a _ with
                          | none => rw [hp] at hsb; cases hsb
                          | some p => rw [hp] at hsb; cases hsb; simp
                        cases hf : findFirstUnknown (isKnown S dfas subs (MH1DFT.tapeVec w c.pos)) with
                        | none => rw [hf] at hst; exact hbr subs (fun _ => false) hst
                        | some i =>
                            rw [hf] at hst; dsimp only at hst
                            cases hsubi : (subs i).1 with
                            | accept => rw [hsubi] at hst; cases hst
                            | running qbs_i q_i =>
                                rw [hsubi] at hst; dsimp only at hst
                                split_ifs at hst
                                cases hast : allSuffixStep (dfas i) (.running qbs_i q_i)
                                    (projSub (subHeads S) (MH1DFT.tapeVec w c.pos) i) with
                                | none => rw [hast] at hst; cases hst
                                | some r =>
                                    rcases r with ⟨qi', oi', msi⟩
                                    rw [hast] at hst; dsimp only at hst
                                    cases hf2 : findFirstUnknown (isKnown S dfas _ (MH1DFT.tapeVec w c.pos)) with
                                    | none => rw [hf2] at hst; exact hbr _ _ hst
                                    | some _ => rw [hf2] at hst; cases hst; simp
                      exact False.elim (hne hacc)

/-- **Structural Necessity of the `unknowns = ∅` Pre-Check Before Line 5:** for *every* functional
`1NFT` `T` and *every* accepted word `w` of length `≥ 2`, at the step where head 0 arrives at the
last letter `|w| - 1`, every sub-transducer already has `lastHead` at `⊣` (`w.length`) and `t1`
cached, so `unknowns = ∅` holds before Line 5 while head 0 still reads `some w[|w| - 1]`. -/
theorem simMH1DFT_unknowns_empty_at_last_letter {Q α β : Type} [Fintype Q] [DecidableEq Q]
    {n : ℕ} (S : Fin n → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (T : Functional1NFT Q α β) (enum : Fin n ≃ Q)
    (dfas : (i : Fin n) → RS59DFA (S i) α)
    (hdfas : ∀ i w, (dfas i).accepts w ↔ (T.toOneWayNFT.underlyingNFA (enum i)).accepts w)
    (w : List α) (o : List β) (hacc : T.toOneWayNFT.accepts w o) (hlen : 2 ≤ w.length) :
    ∃ t : ℕ,
      let M := simMH1DFT S T.toOneWayNFT enum dfas
      let c := M.runFuel w t M.initCfg
      ∃ cur subs, c.state = .running cur subs ∧
        (MH1DFT.tapeVec w c.pos (head0 (subHeads S))).isSome = true ∧
        findFirstUnknown (isKnown S dfas subs (MH1DFT.tapeVec w c.pos)) = none := by
  set M := simMH1DFT S T.toOneWayNFT enum dfas
  have hM_acc : M.accepts w o := by
    have hrel := simMH1DFT_rel_eq S T enum dfas hdfas
    change (w, o) ∈ M.rel
    rw [hrel]
    exact hacc
  have hrun_acc : (M.run w).state = .accept := by
    have hev := (MH1DFT.accepts_iff_eval M w o).mp hM_acc
    unfold MH1DFT.eval at hev
    dsimp only at hev
    split_ifs at hev with h
    cases hst : (M.run w).state with
    | accept => rfl
    | running _ _ =>
        have hma : M.accept (M.run w).state = false := by
          change (match (M.run w).state with | .accept => true | .running _ _ => false) = false
          rw [hst]
        rw [hma] at h; cases h
  have hpos_end : (M.runFuel w (totalHeads (subHeads S) * w.length + 1) M.initCfg).pos
      (head0 (subHeads S)) = w.length :=
    simMH1DFT_pos0_eq_len_of_accept S T.toOneWayNFT enum dfas w _ hrun_acc
  have hstep_le : ∀ t,
      (M.runFuel w (t + 1) M.initCfg).pos (head0 (subHeads S)) ≤
        (M.runFuel w t M.initCfg).pos (head0 (subHeads S)) + 1 := by
    intro t
    rw [M.runFuel_add w t 1 M.initCfg]
    simp only [MH1DFT.runFuel]
    cases hs : M.stepCfg w (M.runFuel w t M.initCfg) with
    | none => dsimp only; omega
    | some c' =>
        dsimp only
        unfold MH1DFT.stepCfg at hs
        cases hst : M.step _ _ with
        | none => rw [hst] at hs; cases hs
        | some res =>
            rcases res with ⟨_, _, ms⟩
            rw [hst] at hs
            cases hs
            dsimp only [MH1DFT.advPos]
            split_ifs <;> omega
  obtain ⟨t, ht0, ht1⟩ := discrete_ivt_step
    (fun k => (M.runFuel w k M.initCfg).pos (head0 (subHeads S)))
    rfl hstep_le (N := totalHeads (subHeads S) * w.length + 1) (m := w.length - 2)
    (by rw [hpos_end]; omega)
  refine ⟨t + 1, ?_⟩
  set c0 := M.runFuel w t M.initCfg
  set c1 := M.runFuel w (t + 1) M.initCfg
  have hc1_eq : c1 = M.runFuel w 1 c0 := M.runFuel_add w t 1 M.initCfg
  have hstep_c0 : M.stepCfg w c0 = some c1 := by
    cases hs : M.stepCfg w c0 with
    | some c' =>
        have : c1 = c' := by rw [hc1_eq]; simp only [MH1DFT.runFuel, hs]
        rw [this]
    | none =>
        have : c1 = c0 := by rw [hc1_eq]; simp only [MH1DFT.runFuel, hs]
        have hpos_eq : c1.pos (head0 (subHeads S)) = c0.pos (head0 (subHeads S)) :=
          congrArg (fun c => c.pos (head0 (subHeads S))) this
        omega
  have hinv0 : SimInv S T.toOneWayNFT enum dfas w c0 :=
    M.runFuel_invariant w (SimInv S T.toOneWayNFT enum dfas w)
      (lemma10_step_invariant S T.toOneWayNFT enum dfas hdfas w) t
      (M.initCfg_validPos w)
      (lemma9_initial_invariant S T.toOneWayNFT enum dfas w)
  have hv0 : MH1DFT.ValidPos w c0 := M.runFuel_validPos w t (M.initCfg_validPos w)
  have h0_lt : c0.pos (head0 (subHeads S)) < w.length := by omega
  have h1_lt : c1.pos (head0 (subHeads S)) < w.length := by omega
  have h0_some : MH1DFT.tapeVec w c0.pos (head0 (subHeads S)) =
      some (w[c0.pos (head0 (subHeads S))]'h0_lt) := by
    unfold MH1DFT.tapeVec
    exact List.getElem?_eq_getElem h0_lt
  have h1_isSome : (MH1DFT.tapeVec w c1.pos (head0 (subHeads S))).isSome = true := by
    unfold MH1DFT.tapeVec
    rw [List.getElem?_eq_getElem h1_lt]
    rfl
  -- Shared closure helper for both `simStepBranch` exits of `simStep`.
  have hbranch :
      ∀ (cur : Q) (subs_pre : (i : Fin n) → AllSuffixState (S i) × Option Bool × Option Bool)
        (pos_pre : Fin (totalHeads (subHeads S)) → ℕ)
        (baseMove : Fin (totalHeads (subHeads S)) → Bool)
        (s' : SimState Q S) (o' : List β) (ms' : Fin (totalHeads (subHeads S)) → Bool),
        (∀ i, c0.pos (headSub (subHeads S) i lastHead) ≤ pos_pre (headSub (subHeads S) i lastHead)) →
        (∀ i, pos_pre (headSub (subHeads S) i lastHead) ≤ c1.pos (headSub (subHeads S) i lastHead)) →
        (∀ i, isKnown S dfas subs_pre (MH1DFT.tapeVec w c0.pos) i = true) →
        (∀ i, ∃ ts : List Bool, ts.length = w.length - 2 ∧
          AllSuffixInv (dfas i) w
            ⟨ts ++ optBoolToList (subs_pre i).2.1 ++ optBoolToList (subs_pre i).2.2,
              (subs_pre i).1, projSub (subHeads S) pos_pre i⟩ ∧
          (subs_pre i).1 ≠ .accept) →
        simStepBranch S T.toOneWayNFT enum dfas cur subs_pre (MH1DFT.tapeVec w c0.pos)
          (w[c0.pos (head0 (subHeads S))]'h0_lt) baseMove = some (s', o', ms') →
        c1.state = s' →
        ∃ cur' subs', c1.state = .running cur' subs' ∧
          (MH1DFT.tapeVec w c1.pos (head0 (subHeads S))).isSome = true ∧
          findFirstUnknown (isKnown S dfas subs' (MH1DFT.tapeVec w c1.pos)) = none := by
    intro cur subs_pre pos_pre baseMove s' o' ms' hle0 hle1 hall hd2 hsb hs1
    unfold simStepBranch at hsb
    split_ifs at hsb with ht1cur
    cases hp : pickNextEdge T.toOneWayNFT enum cur _ _ with
    | none => rw [hp] at hsb; cases hsb
    | some p =>
        rcases p with ⟨q', out'⟩
        rw [hp] at hsb
        cases hsb
        refine ⟨q', fun i => ((subs_pre i).1, (subs_pre i).2.2, none), hs1, h1_isSome, ?_⟩
        rw [findFirstUnknown_eq_none_iff]
        intro i
        obtain ⟨ts, hts_len, hinv_i, hnotacc⟩ := hd2 i
        have hik := hall i
        unfold isKnown at hik
        rw [Bool.and_eq_true] at hik
        rcases hik with ⟨ht1_s, ht2_s⟩
        obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.mp ht1_s
        cases hst_i : (subs_pre i).1 with
        | accept => exact False.elim (hnotacc hst_i)
        | running qbs_i q_i =>
            dsimp only [AllSuffixInv] at hinv_i
            rw [hst_i] at hinv_i
            have hlen_i := hinv_i.1.1
            have hb2_ex : ∃ b2, (subs_pre i).2.2 = some b2 := by
              cases ht2 : (subs_pre i).2.2 with
              | some b2 => exact ⟨b2, rfl⟩
              | none =>
                  rw [hb1, ht2] at hlen_i
                  simp only [optBoolToList, List.length_append, List.length_cons,
                    List.length_nil, Nat.add_zero, hts_len, projSub] at hlen_i
                  have hc0_lt : c0.pos (headSub (subHeads S) i lastHead) < w.length := by
                    have := hle0 i; omega
                  unfold effT2 at ht2_s
                  rw [ht2] at ht2_s
                  dsimp only at ht2_s
                  have hnotnone : (MH1DFT.tapeVec w c0.pos
                      (headSub (subHeads S) i lastHead)).isNone = false := by
                    unfold MH1DFT.tapeVec
                    rw [List.getElem?_eq_getElem hc0_lt]
                    rfl
                  simp [hnotnone] at ht2_s
            rcases hb2_ex with ⟨b2, hb2⟩
            rw [hb1, hb2] at hlen_i
            simp only [optBoolToList, List.length_append, List.length_cons,
              List.length_nil, hts_len, projSub] at hlen_i
            have hc1_ge : w.length ≤ c1.pos (headSub (subHeads S) i lastHead) := by
              have := hle1 i; omega
            have hnone1 : (MH1DFT.tapeVec w c1.pos
                (headSub (subHeads S) i lastHead)).isNone = true := by
              unfold MH1DFT.tapeVec
              rw [List.getElem?_eq_none hc1_ge]
              rfl
            unfold isKnown effT2
            simp [hb2, hnone1]
  unfold MH1DFT.stepCfg at hstep_c0
  dsimp only [M, simMH1DFT] at hstep_c0
  cases hst : simStep S T.toOneWayNFT enum dfas c0.state (MH1DFT.tapeVec w c0.pos) with
  | none => rw [hst] at hstep_c0; cases hstep_c0
  | some res =>
      rcases res with ⟨s', o', ms'⟩
      rw [hst] at hstep_c0
      dsimp only at hstep_c0
      have hc1_mk : MH1DFT.Config.mk (c0.out ++ o') s' (MH1DFT.advPos c0.pos ms') = c1 :=
        Option.some.inj hstep_c0
      have hs1_eq : c1.state = s' := by rw [← hc1_mk]
      have hpos1_eq : c1.pos = MH1DFT.advPos c0.pos ms' := by rw [← hc1_mk]
      cases hc0st : c0.state with
      | accept => rw [hc0st] at hst; cases hst
      | running cur subs =>
          unfold SimInv at hinv0
          rw [hc0st] at hinv0 hst
          rcases hinv0 with ⟨_, hd2_0, _, _⟩
          unfold simStep at hst
          dsimp only at hst
          rw [h0_some] at hst
          dsimp only at hst
          cases hf : findFirstUnknown (isKnown S dfas subs (MH1DFT.tapeVec w c0.pos)) with
          | none =>
              rw [hf] at hst
              exact hbranch cur subs c0.pos (fun _ => false) s' o' ms'
                (fun _ => le_refl _)
                (fun i => by rw [hpos1_eq]; unfold MH1DFT.advPos; split_ifs <;> omega)
                ((findFirstUnknown_eq_none_iff _).mp hf)
                (fun i => by
                  obtain ⟨ts, hts_len, hi_inv, hi_na, _⟩ := hd2_0 i
                  exact ⟨ts, by omega, hi_inv, hi_na⟩)
                hst hs1_eq
          | some k =>
              rw [hf] at hst
              dsimp only at hst
              cases hsubk : (subs k).1 with
              | accept => rw [hsubk] at hst; cases hst
              | running qbs_k q_k =>
                  rw [hsubk] at hst
                  dsimp only at hst
                  cases hnl : (MH1DFT.tapeVec w c0.pos
                      (headSub (subHeads S) k lastHead)).isNone with
                  | true => simp only [hnl, ↓reduceIte] at hst; cases hst
                  | false =>
                      simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hst
                      have hlast_s : (projSub (subHeads S) (MH1DFT.tapeVec w c0.pos) k
                          lastHead).isSome = true := by
                        unfold projSub
                        cases hle : MH1DFT.tapeVec w c0.pos (headSub (subHeads S) k lastHead) with
                        | none => simp [hle] at hnl
                        | some _ => rfl
                      obtain ⟨qbs'_k, q'_k, out_k, ms_k, hast, hout_le, _, _⟩ :=
                        allSuffixStep_of_last_isSome (dfas k) qbs_k q_k
                          (projSub (subHeads S) (MH1DFT.tapeVec w c0.pos) k) hlast_s
                      rw [hast] at hst
                      dsimp only at hst
                      set subs1 : (j : Fin n) → AllSuffixState (S j) × Option Bool × Option Bool :=
                        fun j =>
                          if hji : j = k then
                            hji ▸ updateSubSlot (subs k) (.running qbs'_k q'_k) out_k
                          else subs j
                      set ms1 := liftMove (subHeads S) k ms_k
                      cases hf2 : findFirstUnknown (isKnown S dfas subs1 (MH1DFT.tapeVec w c0.pos)) with
                      | some _ =>
                          rw [hf2] at hst
                          simp only [Option.some.injEq, Prod.mk.injEq] at hst
                          rcases hst with ⟨_, _, hms_eq⟩
                          have hms0 : ms' (head0 (subHeads S)) = false := by
                            rw [← hms_eq]; exact liftMove_head0 (subHeads S) k ms_k
                          have hpeq : c1.pos (head0 (subHeads S)) = c0.pos (head0 (subHeads S)) := by
                            rw [hpos1_eq]
                            simp [MH1DFT.advPos, hms0]
                          omega
                      | none =>
                          rw [hf2] at hst
                          dsimp only at hst
                          have hms'_or : ms' = orMove ms1 (moveHead0 (subHeads S)) := by
                            unfold simStepBranch at hst
                            split_ifs at hst
                            cases hp : pickNextEdge T.toOneWayNFT enum cur _ _ with
                            | none => rw [hp] at hst; cases hst
                            | some p => rw [hp] at hst; cases hst; rfl
                          obtain ⟨ts_k, hts_k, hinv_k, _, hord_k⟩ := hd2_0 k
                          have hstep_sub :
                              (allSuffixMH1DFT (dfas k)).stepCfg w
                                (MH1DFT.Config.mk
                                  (ts_k ++ optBoolToList (subs k).2.1 ++ optBoolToList (subs k).2.2)
                                  (.running qbs_k q_k) (projSub (subHeads S) c0.pos k)) =
                              some (MH1DFT.Config.mk
                                (ts_k ++ optBoolToList (subs k).2.1 ++ optBoolToList (subs k).2.2 ++ out_k)
                                (.running qbs'_k q'_k)
                                (MH1DFT.advPos (projSub (subHeads S) c0.pos k) ms_k)) := by
                            have htp : MH1DFT.tapeVec w (projSub (subHeads S) c0.pos k) =
                                projSub (subHeads S) (MH1DFT.tapeVec w c0.pos) k := rfl
                            unfold MH1DFT.stepCfg
                            dsimp only [allSuffixMH1DFT]
                            rw [htp, hast]
                          have hv_sub : MH1DFT.ValidPos w
                              (MH1DFT.Config.mk
                                (ts_k ++ optBoolToList (subs k).2.1 ++ optBoolToList (subs k).2.2)
                                (AllSuffixState.running qbs_k q_k) (projSub (subHeads S) c0.pos k)) :=
                            fun h => hv0 (headSub (subHeads S) k h)
                          have hinv_k' := lemma6_step_invariant (dfas k) w _ _ hv_sub
                            (by rwa [hsubk] at hinv_k) hstep_sub
                          have hout_eq :
                              ts_k ++ optBoolToList (subs k).2.1 ++ optBoolToList (subs k).2.2 ++ out_k =
                                ts_k ++ optBoolToList (subs1 k).2.1 ++ optBoolToList (subs1 k).2.2 := by
                            have hs1k : subs1 k = updateSubSlot (subs k) (.running qbs'_k q'_k) out_k := by
                              simp [subs1]
                            rw [hs1k]
                            cases out_k with
                            | nil => simp [updateSubSlot]
                            | cons b rest =>
                                have hrest : rest = [] := by
                                  cases rest with
                                  | nil => rfl
                                  | cons _ _ => simp at hout_le
                                subst hrest
                                unfold updateSubSlot
                                cases ht1k : (subs k).2.1 with
                                | none =>
                                    have ht2k := hord_k ht1k
                                    simp [ht2k, optBoolToList]
                                | some b1 =>
                                    have ht2k : (subs k).2.2 = none := by
                                      have hunk := findFirstUnknown_eq_some _ hf
                                      unfold isKnown effT2 at hunk
                                      cases h2 : (subs k).2.2 with
                                      | none => rfl
                                      | some b2 => simp [ht1k, h2] at hunk
                                    simp [ht2k, optBoolToList]
                          exact hbranch cur subs1 (MH1DFT.advPos c0.pos ms1) ms1 s' o' ms'
                            (fun i => by unfold MH1DFT.advPos; split_ifs <;> omega)
                            (fun i => by
                              rw [hpos1_eq, hms'_or]
                              unfold MH1DFT.advPos orMove
                              cases ms1 (headSub (subHeads S) i lastHead) <;>
                                cases moveHead0 (subHeads S) (headSub (subHeads S) i lastHead) <;>
                                simp)
                            ((findFirstUnknown_eq_none_iff _).mp hf2)
                            (fun i => by
                              by_cases hik : i = k
                              · subst hik
                                refine ⟨ts_k, by omega, ?_, ?_⟩
                                · have hp_eq : projSub (subHeads S) (MH1DFT.advPos c0.pos ms1) i =
                                      MH1DFT.advPos (projSub (subHeads S) c0.pos i) ms_k :=
                                    projSub_advPos_liftMove_self (subHeads S) c0.pos i ms_k
                                  have hs1_st : (subs1 i).1 = .running qbs'_k q'_k := by
                                    cases out_k with
                                    | nil => simp [subs1, updateSubSlot]
                                    | cons _ _ =>
                                        simp only [subs1, ↓reduceDIte, updateSubSlot]
                                        split_ifs <;> rfl
                                  rw [hp_eq, ← hout_eq, hs1_st]
                                  exact hinv_k'
                                · cases out_k with
                                  | nil => simp [subs1, updateSubSlot]
                                  | cons _ _ =>
                                      simp only [subs1, ↓reduceDIte, updateSubSlot]
                                      split_ifs <;> simp
                              · obtain ⟨ts_i, hts_i, hinv_i, hna_i, _⟩ := hd2_0 i
                                have hs1_i : subs1 i = subs i := by simp [subs1, hik]
                                have hp_eq : projSub (subHeads S) (MH1DFT.advPos c0.pos ms1) i =
                                    projSub (subHeads S) c0.pos i :=
                                  projSub_advPos_liftMove_ne (subHeads S) c0.pos hik ms_k
                                rw [hs1_i, hp_eq]
                                exact ⟨ts_i, by omega, hinv_i, hna_i⟩)
                            hst hs1_eq

/-- **Necessity of the `unknowns = ∅` Pre-Check Before Line 5:** on `w = [false, true]`, after
head 0 advances from position 0 to position 1, every sub-transducer already sits at `⊣`, so
`unknowns = ∅` holds before Line 5 while head 0 still reads `some true`. -/
theorem unknowns_empty_before_line5_witness_w01 :
    ∃ t : ℕ, unknownsEmptyBeforeLine5At [false, true] t = true := by
  have hacc : ex1Functional1NFT.toOneWayNFT.accepts [false, true] [true, true] :=
    (ex1NFT_accepts_iff [false, true] [true, true]).mpr rfl
  obtain ⟨t, cur, subs, hst, h0, hf⟩ :=
    simMH1DFT_unknowns_empty_at_last_letter ex8StateFamily ex1Functional1NFT ex1EquivFin
      ex8DFAs ex8DFAs_accepts_iff [false, true] [true, true] hacc (by decide)
  refine ⟨t, ?_⟩
  unfold unknownsEmptyBeforeLine5At
  dsimp only [ex8SimMH1DFT, ex1Functional1NFT] at hst h0 hf ⊢
  rw [hst]
  dsimp only
  rw [h0, hf]
  rfl

/-! ## Section 5: Inline Strict Transducer Hierarchy `L(1DFT) ⊊ L(f-1NFT) ⊊ L(mh-1DFT)` -/

/-- Transduction class `L(1DFT)`: word relations accepted by a finite-state `OneWayDFT`. -/
def InClass1DFT {α β : Type} (R : Set (List α × List β)) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (D : OneWayDFT Q α β),
    D.toOneWayNFT.rel = R

/-- Transduction class `L(1-head mh-1DFT)`: word relations accepted by a 1-head `MH1DFT` (with
right endmarker `⊣`, strictly generalizing `OneWayDFT`). -/
def InClass1HeadMH1DFT {α β : Type} (R : Set (List α × List β)) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (M : MH1DFT Q α β 1),
    M.rel = R

/-- Transduction class `L(f-1NFT)`: word relations accepted by a finite-state `Functional1NFT`. -/
def InClassF1NFT {α β : Type} (R : Set (List α × List β)) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (T : Functional1NFT Q α β),
    T.toOneWayNFT.rel = R

/-- Transduction class `L(mh-1DFT)`: word relations accepted by a finite-state `κ`-head `MH1DFT`. -/
def InClassMH1DFT {α β : Type} (R : Set (List α × List β)) : Prop :=
  ∃ (κ : ℕ) (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (M : MH1DFT Q α β κ),
    M.rel = R

/-- Inclusion `L(1DFT) ⊆ L(1-head mh-1DFT)`. -/
theorem class1DFT_subset_class1HeadMH1DFT {α β : Type} {R : Set (List α × List β)}
    (h : InClass1DFT R) : InClass1HeadMH1DFT R := by
  rcases h with ⟨Q, _, _, D, rfl⟩
  exact ⟨Option Q, inferInstance, inferInstance, D.toMH1DFT, D.toMH1DFT_rel⟩

/-- Inclusion `L(1DFT) ⊆ L(f-1NFT)`. -/
theorem class1DFT_subset_classF1NFT {α β : Type} {R : Set (List α × List β)}
    (h : InClass1DFT R) : InClassF1NFT R := by
  rcases h with ⟨Q, _, _, D, rfl⟩
  exact ⟨Q, inferInstance, inferInstance, D.toFunctional1NFT, rfl⟩

/-- Inclusion `L(f-1NFT) ⊆ L(mh-1DFT)` (immediate from Theorem 11). -/
theorem classF1NFT_subset_classMH1DFT {α β : Type} {R : Set (List α × List β)}
    (h : InClassF1NFT R) : InClassMH1DFT R := by
  rcases h with ⟨Q, _, _, T, rfl⟩
  obtain ⟨Q', _, _, M, hM⟩ := theorem11_f1nft_to_mh1dft T
  exact ⟨_, Q', inferInstance, inferInstance, M, hM⟩

/-- Last element of `false :: replicate r false` is `false`. -/
theorem replicate_false_getLast (r : ℕ) :
    (false :: List.replicate r false).getLast (List.cons_ne_nil _ _) = false := by
  induction r with
  | zero => rfl
  | succ s ih =>
      rw [List.replicate_succ, List.getLast_cons (List.cons_ne_nil _ _)]
      exact ih

/-- Auxiliary prefix lemma for `1`-head `MH1DFT` impossibility on Example 1: while reading the
first `k ≤ m` symbols of `0^m` (`m ≥ 1`), any `1`-head `MH1DFT` computing `ex1Target` must advance
at every step, emit empty output, and stay identical to its run on `0^m 1`. -/
theorem oneHead_ex1_prefix_invariant {Q : Type} (M : MH1DFT Q Bool Bool 1)
    (hrel : M.rel = ex1Functional1NFT.toOneWayNFT.rel) {m : ℕ} (hm : 1 ≤ m) :
    ∀ k, k ≤ m →
      let w0 := List.replicate m false
      let w1 := List.replicate m false ++ [true]
      let c := M.runFuel w0 k M.initCfg
      c.pos ⟨0, Nat.zero_lt_one⟩ = k ∧
      c.out = [] ∧
      M.runFuel w1 k M.initCfg = c := by
  intro k hk
  set w0 := List.replicate m false
  set w1 := List.replicate m false ++ [true]
  have hev0 : M.eval w0 = some (List.replicate m false) := by
    have h1 : ex1NFT.accepts w0 (List.replicate m false) := by
      rw [ex1NFT_accepts_iff]
      cases m with
      | zero => omega
      | succ m' =>
          simp only [w0, List.replicate_succ, ex1Target, List.length_replicate,
            replicate_false_getLast]
    have hM : M.accepts w0 (List.replicate m false) := by
      change (w0, List.replicate m false) ∈ M.rel
      rw [hrel]; exact h1
    exact (MH1DFT.accepts_iff_eval M w0 _).mp hM
  have hev1 : M.eval w1 = some (List.replicate (m + 1) true) := by
    have h1 : ex1NFT.accepts w1 (List.replicate (m + 1) true) := by
      rw [ex1NFT_accepts_iff]
      cases m with
      | zero => omega
      | succ m' =>
          have hlast : w1.getLast (by simp [w1]) = true := by
            simp [w1]
          have hlen : w1.length = m' + 1 + 1 := by simp [w1]
          cases hw1 : w1 with
          | nil => simp [w1] at hw1
          | cons a rest =>
              have hrest : rest.length + 1 = m' + 1 + 1 := by
                have := congrArg List.length hw1
                rw [hlen] at this
                simpa using this.symm
              have hgl : (a :: rest).getLast (List.cons_ne_nil a rest) = true := by
                simpa [hw1] using hlast
              simp [ex1Target, hrest, hgl]
    have hM : M.accepts w1 (List.replicate (m + 1) true) := by
      change (w1, List.replicate (m + 1) true) ∈ M.rel
      rw [hrel]; exact h1
    exact (MH1DFT.accepts_iff_eval M w1 _).mp hM
  have hne_out : List.replicate m false ≠ List.replicate (m + 1) true := by
    intro heq
    have := congrArg List.length heq
    simp at this
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
      obtain ⟨hpos, hout, hsame⟩ := ih (by omega)
      set ck := M.runFuel w0 k M.initCfg
      have hk_lt : k < m := by omega
      have hget0 : w0[k]? = some false := by
        rw [List.getElem?_eq_getElem (by simp [w0, hk_lt])]
        simp [w0]
      have hget1 : w1[k]? = some false := by
        rw [List.getElem?_append_left (by simp [hk_lt])]
        exact hget0
      have htape : MH1DFT.tapeVec w0 ck.pos = MH1DFT.tapeVec w1 ck.pos := by
        funext i
        have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt))
        subst hi0
        unfold MH1DFT.tapeVec
        rw [hpos, hget0, hget1]
      have hstep_eq : M.stepCfg w0 ck = M.stepCfg w1 ck := by
        unfold MH1DFT.stepCfg
        rw [htape]
      have hstep_some : ∃ c', M.stepCfg w0 ck = some c' := by
        cases hs : M.stepCfg w0 ck with
        | some c' => exact ⟨c', rfl⟩
        | none =>
            have hr0 : M.run w0 = ck :=
              (M.reaches_unique_halted w0 (M.reaches_runFuel w0 k M.initCfg) hs).symm
            have hr1 : M.run w1 = ck := by
              have hreach1 : M.Reaches w1 M.initCfg ck := by
                rw [← hsame]; exact M.reaches_runFuel w1 k M.initCfg
              exact (M.reaches_unique_halted w1 hreach1 (hstep_eq.symm.trans hs)).symm
            have hev_eq : M.eval w0 = M.eval w1 := by
              unfold MH1DFT.eval
              rw [hr0, hr1]
            rw [hev0, hev1] at hev_eq
            exact False.elim (hne_out (Option.some.inj hev_eq))
      rcases hstep_some with ⟨c', hsc⟩
      have hrun0 : M.runFuel w0 (k + 1) M.initCfg = c' := by
        rw [M.runFuel_add w0 k 1 M.initCfg]
        show M.runFuel w0 1 ck = c'
        simp only [MH1DFT.runFuel, hsc]
      have hrun1 : M.runFuel w1 (k + 1) M.initCfg = c' := by
        rw [M.runFuel_add w1 k 1 M.initCfg, hsame]
        simp only [MH1DFT.runFuel, ← hstep_eq, hsc]
      unfold MH1DFT.stepCfg at hsc
      cases hst : M.step ck.state (MH1DFT.tapeVec w0 ck.pos) with
      | none => rw [hst] at hsc; cases hsc
      | some res =>
          rcases res with ⟨q', o', ms⟩
          rw [hst] at hsc
          cases hsc
          have hms0 : ms ⟨0, Nat.zero_lt_one⟩ = true := by
            cases hm0 : ms ⟨0, Nat.zero_lt_one⟩ with
            | true => rfl
            | false =>
                have hall_f : ∀ i : Fin 1, ms i = false := fun i => by
                  have hi0 : i = ⟨0, Nat.zero_lt_one⟩ :=
                    Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt))
                  rw [hi0, hm0]
                have hacc' := M.no_adv_implies_accept _ _ _ _ _ hst hall_f
                have hstop0 : M.stepCfg w0 ⟨ck.out ++ o', q', MH1DFT.advPos ck.pos ms⟩ = none := by
                  unfold MH1DFT.stepCfg
                  rw [M.accept_no_step _ _ hacc']
                have hstop1 : M.stepCfg w1 ⟨ck.out ++ o', q', MH1DFT.advPos ck.pos ms⟩ = none := by
                  unfold MH1DFT.stepCfg
                  rw [M.accept_no_step _ _ hacc']
                have hr0 : M.run w0 = ⟨ck.out ++ o', q', MH1DFT.advPos ck.pos ms⟩ := by
                  have hreach : M.Reaches w0 M.initCfg ⟨ck.out ++ o', q', MH1DFT.advPos ck.pos ms⟩ := by
                    rw [← hrun0]; exact M.reaches_runFuel w0 (k + 1) M.initCfg
                  exact (M.reaches_unique_halted w0 hreach hstop0).symm
                have hr1 : M.run w1 = ⟨ck.out ++ o', q', MH1DFT.advPos ck.pos ms⟩ := by
                  have hreach : M.Reaches w1 M.initCfg ⟨ck.out ++ o', q', MH1DFT.advPos ck.pos ms⟩ := by
                    rw [← hrun1]; exact M.reaches_runFuel w1 (k + 1) M.initCfg
                  exact (M.reaches_unique_halted w1 hreach hstop1).symm
                have hev_eq : M.eval w0 = M.eval w1 := by
                  unfold MH1DFT.eval; rw [hr0, hr1]
                rw [hev0, hev1] at hev_eq
                exact False.elim (hne_out (Option.some.inj hev_eq))
          have ho'_nil : o' = [] := by
            have hpre0 : ∃ δ0, (M.run w0).out = o' ++ δ0 := by
              have hlen0 : k + 1 ≤ 1 * w0.length + 1 := by simp [w0]; omega
              obtain ⟨d0, hd0⟩ := Nat.exists_eq_add_of_le hlen0
              unfold MH1DFT.run
              rw [hd0, M.runFuel_add, hrun0]
              simpa [hout] using M.runFuel_out_prefix w0 d0 ⟨ck.out ++ o', q', MH1DFT.advPos ck.pos ms⟩
            have hpre1 : ∃ δ1, (M.run w1).out = o' ++ δ1 := by
              have hlen1 : k + 1 ≤ 1 * w1.length + 1 := by simp [w1]; omega
              obtain ⟨d1, hd1⟩ := Nat.exists_eq_add_of_le hlen1
              unfold MH1DFT.run
              rw [hd1, M.runFuel_add, hrun1]
              simpa [hout] using M.runFuel_out_prefix w1 d1 ⟨ck.out ++ o', q', MH1DFT.advPos ck.pos ms⟩
            have hrun0_out : (M.run w0).out = List.replicate m false := by
              unfold MH1DFT.eval at hev0
              dsimp only at hev0
              split_ifs at hev0
              exact Option.some.inj hev0
            have hrun1_out : (M.run w1).out = List.replicate (m + 1) true := by
              unfold MH1DFT.eval at hev1
              dsimp only at hev1
              split_ifs at hev1
              exact Option.some.inj hev1
            cases o' with
            | nil => rfl
            | cons b rest =>
                rcases hpre0 with ⟨δ0, h0eq⟩
                rcases hpre1 with ⟨δ1, h1eq⟩
                rw [hrun0_out] at h0eq
                rw [hrun1_out] at h1eq
                have hb0 : b ∈ List.replicate m false := by rw [h0eq]; simp
                have hb1 : b ∈ List.replicate (m + 1) true := by rw [h1eq]; simp
                rw [List.mem_replicate] at hb0 hb1
                rw [hb0.2] at hb1
                cases hb1.2
          refine ⟨?_, ?_, ?_⟩
          · rw [hrun0]
            change (if ms ⟨0, Nat.zero_lt_one⟩ = true then
              ck.pos ⟨0, Nat.zero_lt_one⟩ + 1 else ck.pos ⟨0, Nat.zero_lt_one⟩) = k + 1
            rw [hms0, hpos]
            rfl
          · rw [hrun0]; simp [hout, ho'_nil]
          · rw [hrun0, hrun1]

/-- **Strict Separation `L(1-head mh-1DFT) ⊊ L(f-1NFT)` (and hence `L(1DFT) ⊊ L(f-1NFT)`):**
no finite-state `1`-head `mh-1DFT` computes the Example 1 transduction (by pigeonhole on
`0^1, ..., 0^{|Q|+1}`). -/
theorem not_inClass1HeadMH1DFT_ex1 :
    ¬ InClass1HeadMH1DFT ex1Functional1NFT.toOneWayNFT.rel := by
  rintro ⟨Q, _, _, M, hrel⟩
  let f : Fin (Fintype.card Q + 1) → Q :=
    fun i => (M.runFuel (List.replicate (i.val + 1) false) (i.val + 1) M.initCfg).state
  have hinj : Function.Injective f := by
    intro i j hij
    have hi_inv := oneHead_ex1_prefix_invariant M hrel (m := i.val + 1) (by omega) (i.val + 1) (le_refl _)
    have hj_inv := oneHead_ex1_prefix_invariant M hrel (m := j.val + 1) (by omega) (j.val + 1) (le_refl _)
    have hrun_out : ∀ r : ℕ, 1 ≤ r →
        (M.run (List.replicate r false)).out =
          match M.step (M.runFuel (List.replicate r false) r M.initCfg).state (fun _ => none) with
          | none => []
          | some (_, o', _) => o' := by
      intro r hr
      have hinv := oneHead_ex1_prefix_invariant M hrel hr r (le_refl _)
      unfold MH1DFT.run
      have hfuel : 1 * (List.replicate r false).length + 1 = r + 1 := by simp
      rw [hfuel, M.runFuel_add]
      set cr := M.runFuel (List.replicate r false) r M.initCfg
      have htape : MH1DFT.tapeVec (List.replicate r false) cr.pos = fun _ => none := by
        funext x
        have hx0 : x = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp x.isLt))
        subst hx0
        unfold MH1DFT.tapeVec
        rw [hinv.1]
        exact List.getElem?_eq_none (by simp)
      unfold MH1DFT.runFuel MH1DFT.stepCfg
      rw [htape]
      cases hst : M.step cr.state (fun _ => none) with
      | none => exact hinv.2.1
      | some res =>
          rcases res with ⟨q', o', ms⟩
          simp only [MH1DFT.runFuel]
          have hco : cr.out = [] := hinv.2.1
          rw [hco, List.nil_append]
    have hout_eq : (M.run (List.replicate (i.val + 1) false)).out =
        (M.run (List.replicate (j.val + 1) false)).out := by
      rw [hrun_out (i.val + 1) (by omega), hrun_out (j.val + 1) (by omega)]
      change (match M.step (f i) _ with | none => [] | some (_, o', _) => o') =
        (match M.step (f j) _ with | none => [] | some (_, o', _) => o')
      rw [hij]
    have hev_rep : ∀ r : ℕ, 1 ≤ r → (M.run (List.replicate r false)).out = List.replicate r false := by
      intro r hr
      have h1 : ex1NFT.accepts (List.replicate r false) (List.replicate r false) := by
        rw [ex1NFT_accepts_iff]
        cases r with
        | zero => omega
        | succ r' =>
            simp only [List.replicate_succ, ex1Target, List.length_replicate,
              replicate_false_getLast]
      have hM : M.eval (List.replicate r false) = some (List.replicate r false) := by
        rw [← MH1DFT.accepts_iff_eval]
        change (List.replicate r false, List.replicate r false) ∈ M.rel
        rw [hrel]; exact h1
      unfold MH1DFT.eval at hM
      dsimp only at hM
      split_ifs at hM
      exact Option.some.inj hM
    rw [hev_rep (i.val + 1) (by omega), hev_rep (j.val + 1) (by omega)] at hout_eq
    have hlen := congrArg List.length hout_eq
    simp only [List.length_replicate] at hlen
    exact Fin.ext (by omega)
  have hle := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at hle
  omega

/-- Corollary: `L(1DFT) ⊊ L(f-1NFT)` witnessed by Example 1. -/
theorem not_inClass1DFT_ex1 :
    ¬ InClass1DFT ex1Functional1NFT.toOneWayNFT.rel :=
  fun h => not_inClass1HeadMH1DFT_ex1 (class1DFT_subset_class1HeadMH1DFT h)

/-- States of the 3-state 2-head `mh-1DFT` recognizing `{(0^m 1^m, ε) | m ∈ ℕ}`. -/
inductive AnBnState where
  -- Head 1 scanning past leading `0`s (`false`); head 0 stays at `0`.
  | scanB
  -- Matching remaining `0`s on head 0 against `1`s on head 1 in lockstep.
  | matchAB
  -- Designated accepting state.
  | acc
  deriving DecidableEq, Repr

instance : Fintype AnBnState where
  elems := {.scanB, .matchAB, .acc}
  complete := fun s => by cases s <;> simp

/-- Transition function of the 3-state 2-head `mh-1DFT` for `{(0^m 1^m, ε)}`. -/
def anbnStep (s : AnBnState) (e0 e1 : Option Bool) :
    Option (AnBnState × List Bool × (Fin 2 → Bool)) :=
  match s, e0, e1 with
  | .scanB, some false, some false => some (.scanB, [], move2 false true)
  | .scanB, some false, some true => some (.matchAB, [], move2 true true)
  | .scanB, none, none => some (.acc, [], move2 false false)
  | .matchAB, some false, some true => some (.matchAB, [], move2 true true)
  | .matchAB, some true, none => some (.acc, [], move2 false false)
  | _, _, _ => none

/-- The 3-state 2-head `mh-1DFT` recognizing `anbnRel = {(0^m 1^m, ε) | m ∈ ℕ}`. -/
def anbnMH1DFT : MH1DFT AnBnState Bool Bool 2 where
  start := .scanB
  accept := fun s => decide (s = .acc)
  step := fun s es => anbnStep s (es ⟨0, by decide⟩) (es ⟨1, by decide⟩)
  accept_no_step := by
    intro q es hq
    simp only [decide_eq_true_eq] at hq
    subst hq
    rfl
  endmarker_no_adv := by
    intro q es q' o ms hst i hi
    generalize he0 : es ⟨0, by decide⟩ = e0 at hst
    generalize he1 : es ⟨1, by decide⟩ = e1 at hst
    fin_cases i
    · rw [he0] at hi; subst hi
      (cases q <;> cases e1 <;> simp [anbnStep] at hst)
      rcases hst with ⟨rfl, rfl, rfl⟩; rfl
    · rw [he1] at hi; subst hi
      cases q <;> cases e0 with
      | none => simp [anbnStep] at hst <;> (rcases hst with ⟨rfl, rfl, rfl⟩; rfl)
      | some b => cases b <;> simp [anbnStep] at hst <;> (rcases hst with ⟨rfl, rfl, rfl⟩; rfl)
  no_adv_implies_accept := by
    intro q es q' o ms hst hall
    have h0 := hall ⟨0, by decide⟩
    have h1 := hall ⟨1, by decide⟩
    generalize he0 : es ⟨0, by decide⟩ = e0 at hst
    generalize he1 : es ⟨1, by decide⟩ = e1 at hst
    cases q <;> cases e0 with
    | none =>
        cases e1 <;> simp [anbnStep] at hst <;> (rcases hst with ⟨rfl, rfl, rfl⟩; rfl)
    | some b0 =>
        cases b0 <;> cases e1 with
        | none =>
            simp [anbnStep] at hst <;> (rcases hst with ⟨rfl, rfl, rfl⟩; rfl)
        | some b1 =>
            cases b1 <;> simp [anbnStep] at hst <;>
              (rcases hst with ⟨rfl, rfl, rfl⟩; simp [move2] at h0 h1)

/-- The non-regular transduction `{(false^m ++ true^m, []) | m ∈ ℕ}` over `Bool`. -/
def anbnRel : Set (List Bool × List Bool) :=
  {p | langAnBn p.1 ∧ p.2 = []}

/-- Helper reconstructing `w = false^k ++ true^k` from index predicates. -/
theorem list_eq_anbn_of_preds (w : List Bool) (k : ℕ) (hlen : w.length = k + k)
    (hpre : ∀ i, i < k → w[i]? = some false)
    (hsuf : ∀ r, r < k → w[k + r]? = some true) :
    w = List.replicate k false ++ List.replicate k true := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi₁ hi₂
    by_cases hik : i < k
    · have h1 := hpre i hik
      rw [List.getElem?_eq_getElem hi₁] at h1
      rw [List.getElem_append_left (by simp [hik]), List.getElem_replicate]
      exact Option.some.inj h1
    · have hr : i - k < k := by omega
      have h1 := hsuf (i - k) hr
      have hidx : k + (i - k) = i := by omega
      rw [hidx, List.getElem?_eq_getElem hi₁] at h1
      rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      exact Option.some.inj h1

/-- Every step of `anbnMH1DFT` emits empty output. -/
theorem anbnMH1DFT_runFuel_out (w : List Bool) :
    ∀ (n : ℕ) (c : MH1DFT.Config AnBnState Bool 2),
      c.out = [] → (anbnMH1DFT.runFuel w n c).out = []
  | 0, _, hc => hc
  | n + 1, c, hc => by
      simp only [MH1DFT.runFuel]
      cases hs : anbnMH1DFT.stepCfg w c with
      | none => exact hc
      | some c' =>
          apply anbnMH1DFT_runFuel_out w n c'
          unfold MH1DFT.stepCfg at hs
          dsimp only [anbnMH1DFT] at hs
          generalize he0 : MH1DFT.tapeVec w c.pos ⟨0, by decide⟩ = e0 at hs
          generalize he1 : MH1DFT.tapeVec w c.pos ⟨1, by decide⟩ = e1 at hs
          cases hst : anbnStep c.state e0 e1 with
          | none => rw [hst] at hs; cases hs
          | some res =>
              rcases res with ⟨q', o', ms⟩
              rw [hst] at hs
              cases hs
              have ho' : o' = [] := by
                generalize hst_c : c.state = s at hst
                cases s <;> cases e0 with
                | none =>
                    cases e1 <;> simp [anbnStep] at hst <;> (rcases hst with ⟨rfl, rfl, rfl⟩; rfl)
                | some b0 =>
                    cases b0 <;> cases e1 with
                    | none =>
                        simp [anbnStep] at hst <;> (rcases hst with ⟨rfl, rfl, rfl⟩; rfl)
                    | some b1 =>
                        cases b1 <;> simp [anbnStep] at hst <;>
                          (rcases hst with ⟨rfl, rfl, rfl⟩; rfl)
              simp [hc, ho']

/-- Direct characterization of `anbnMH1DFT` acceptance: it accepts `(w, o)` iff `w = 0^m 1^m`
and `o = []`. -/
theorem anbnMH1DFT_accepts_iff (w o : List Bool) :
    anbnMH1DFT.accepts w o ↔ langAnBn w ∧ o = [] := by
  have hmatch :
      ∀ (k : ℕ), (∀ i, i < k → w[i]? = some false) → w[k]? = some true →
      ∀ (d p : ℕ), k - p = d → p ≤ k → k + p ≤ w.length →
        anbnMH1DFT.stepCfg w (anbnMH1DFT.runFuel w (d + 1) ⟨[], .matchAB, pos2 p (k + p)⟩) = none ∧
        ((anbnMH1DFT.runFuel w (d + 1) ⟨[], .matchAB, pos2 p (k + p)⟩).state = .acc ↔
          (w.length = k + k ∧ ∀ r, p ≤ r → r < k → w[k + r]? = some true)) := by
    intro k hpre hk d
    induction d with
    | zero =>
        intro p hd hp hkp_le
        have hpeq : p = k := by omega
        rcases hpeq with rfl
        have hstep_if :
            anbnMH1DFT.stepCfg w ⟨[], .matchAB, pos2 p (p + p)⟩ =
              match w[p + p]? with
              | none => some ⟨[], .acc, pos2 p (p + p)⟩
              | some _ => none := by
          unfold MH1DFT.stepCfg MH1DFT.tapeVec
          simp only [anbnMH1DFT, anbnStep, pos2, hk]
          cases hkk : w[p + p]? with
          | none =>
              simp only [Option.some.injEq, MH1DFT.Config.mk.injEq, List.append_nil, true_and]
              funext i; fin_cases i <;> rfl
          | some b => cases b <;> rfl
        rw [Nat.zero_add, MH1DFT.runFuel, hstep_if]
        cases hkk : w[p + p]? with
        | none =>
            have hge : w.length ≤ p + p := List.getElem?_eq_none_iff.mp hkk
            refine ⟨rfl, ?_⟩
            simp only [MH1DFT.runFuel, true_iff]
            exact ⟨by omega, fun r hr1 hr2 => by omega⟩
        | some b =>
            refine ⟨by rw [hstep_if, hkk], ?_⟩
            simp only [reduceCtorEq, false_iff, not_and]
            intro hlen
            have hnone : w[p + p]? = none := List.getElem?_eq_none (by omega)
            rw [hkk] at hnone; cases hnone
    | succ d ih =>
        intro p hd hp hkp_le
        have hplt : p < k := by omega
        have hwp : w[p]? = some false := hpre p hplt
        cases hwkp : w[k + p]? with
        | none =>
            have hstop : anbnMH1DFT.stepCfg w ⟨[], .matchAB, pos2 p (k + p)⟩ = none := by
              unfold MH1DFT.stepCfg MH1DFT.tapeVec
              simp [anbnMH1DFT, anbnStep, pos2, hwp, hwkp]
            rw [show d + 1 + 1 = (d + 1) + 1 from rfl, MH1DFT.runFuel, hstop]
            refine ⟨hstop, ?_⟩
            simp only [reduceCtorEq, false_iff, not_and]
            intro _ hall
            have ht := hall p (le_refl p) hplt
            rw [hwkp] at ht; cases ht
        | some b =>
            cases b with
            | false =>
                have hstop : anbnMH1DFT.stepCfg w ⟨[], .matchAB, pos2 p (k + p)⟩ = none := by
                  unfold MH1DFT.stepCfg MH1DFT.tapeVec
                  simp [anbnMH1DFT, anbnStep, pos2, hwp, hwkp]
                rw [show d + 1 + 1 = (d + 1) + 1 from rfl, MH1DFT.runFuel, hstop]
                refine ⟨hstop, ?_⟩
                simp only [reduceCtorEq, false_iff, not_and]
                intro _ hall
                have ht := hall p (le_refl p) hplt
                rw [hwkp] at ht; cases ht
            | true =>
                have hkp_lt : k + p < w.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (by omega)] at hwkp
                  cases hwkp
                have hst :
                    anbnMH1DFT.stepCfg w ⟨[], .matchAB, pos2 p (k + p)⟩ =
                      some ⟨[], .matchAB, pos2 (p + 1) (k + (p + 1))⟩ := by
                  unfold MH1DFT.stepCfg MH1DFT.tapeVec
                  simp only [anbnMH1DFT, anbnStep, pos2, hwp, hwkp, List.append_nil]
                  congr 1
                  simp only [MH1DFT.Config.mk.injEq, true_and]
                  funext i; fin_cases i <;> simp [MH1DFT.advPos, move2, pos2, Nat.add_assoc]
                rw [show d + 1 + 1 = (d + 1) + 1 from rfl, MH1DFT.runFuel, hst]
                dsimp only
                obtain ⟨hhalted_ih, hiff_ih⟩ := ih (p + 1) (by omega) (by omega) (by omega)
                refine ⟨hhalted_ih, ?_⟩
                rw [hiff_ih]
                constructor
                · rintro ⟨hlen, hall⟩
                  refine ⟨hlen, fun r hr1 hr2 => ?_⟩
                  by_cases hrp : r = p
                  · subst hrp; exact hwkp
                  · exact hall r (by omega) hr2
                · rintro ⟨hlen, hall⟩
                  exact ⟨hlen, fun r hr1 hr2 => hall r (by omega) hr2⟩
  have hscan :
      ∀ (d k : ℕ), w.length - k = d → k ≤ w.length →
      (∀ i, i < k → w[i]? = some false) →
      ∀ t, 2 * d + k + 1 ≤ t →
        ((anbnMH1DFT.runFuel w t ⟨[], .scanB, pos2 0 k⟩).state = .acc ↔ langAnBn w) := by
    intro d
    induction d with
    | zero =>
        intro k hd hk hpre t ht
        have hkeq : k = w.length := by omega
        subst hkeq
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        cases w with
        | nil =>
            have hst : anbnMH1DFT.stepCfg [] ⟨[], .scanB, pos2 0 0⟩ = some ⟨[], .acc, pos2 0 0⟩ := by
              unfold MH1DFT.stepCfg MH1DFT.tapeVec
              simp only [anbnMH1DFT, anbnStep, pos2, List.getElem?_nil, List.append_nil]
              congr 1; simp only [MH1DFT.Config.mk.injEq, true_and]
              funext i; fin_cases i <;> rfl
            simp only [List.length_nil]
            rw [MH1DFT.runFuel, hst]
            dsimp only
            rw [anbnMH1DFT.runFuel_of_halted [] (by rfl) t']
            simp only [true_iff]
            exact ⟨0, rfl⟩
        | cons a rest =>
            have h0 : (a :: rest)[0]? = some false := hpre 0 (by simp)
            have hnone : (a :: rest)[(a :: rest).length]? = none := List.getElem?_eq_none (le_refl _)
            have hstop : anbnMH1DFT.stepCfg (a :: rest) ⟨[], .scanB, pos2 0 (a :: rest).length⟩ = none := by
              unfold MH1DFT.stepCfg MH1DFT.tapeVec
              simp only [anbnMH1DFT, anbnStep, pos2, h0, hnone]
            rw [MH1DFT.runFuel, hstop]
            simp only [reduceCtorEq, false_iff]
            rintro ⟨m, hm⟩
            cases m with
            | zero => simp at hm
            | succ m' =>
                have hlt : m' + 1 < (a :: rest).length := by rw [hm]; simp
                have h1 := hpre (m' + 1) hlt
                have h2 : (a :: rest)[m' + 1]? = some true := by
                  rw [hm, List.getElem?_eq_getElem (by simp),
                    List.getElem_append_right (by simp)]
                  simp
                rw [h1] at h2; cases h2
    | succ d ih =>
        intro k hd hk hpre t ht
        have hk_lt : k < w.length := by omega
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        cases hwk : w[k]? with
        | none =>
            have := List.getElem?_eq_none_iff.mp hwk; omega
        | some b =>
            cases b with
            | false =>
                have h0 : w[0]? = some false := by
                  by_cases hk0 : k = 0
                  · subst hk0; exact hwk
                  · exact hpre 0 (by omega)
                have hst : anbnMH1DFT.stepCfg w ⟨[], .scanB, pos2 0 k⟩ =
                    some ⟨[], .scanB, pos2 0 (k + 1)⟩ := by
                  unfold MH1DFT.stepCfg MH1DFT.tapeVec
                  simp only [anbnMH1DFT, anbnStep, pos2, h0, hwk, List.append_nil]
                  congr 1; simp only [MH1DFT.Config.mk.injEq, true_and]
                  funext i; fin_cases i <;> rfl
                have hpre' : ∀ i, i < k + 1 → w[i]? = some false := by
                  intro i hi
                  by_cases hik : i = k
                  · subst hik; exact hwk
                  · exact hpre i (by omega)
                rw [MH1DFT.runFuel, hst]
                dsimp only
                exact ih (k + 1) (by omega) (by omega) hpre' t' (by omega)
            | true =>
                by_cases hk0 : k = 0
                · subst hk0
                  have hstop : anbnMH1DFT.stepCfg w ⟨[], .scanB, pos2 0 0⟩ = none := by
                    unfold MH1DFT.stepCfg MH1DFT.tapeVec
                    simp [anbnMH1DFT, anbnStep, pos2, hwk]
                  rw [MH1DFT.runFuel, hstop]
                  simp only [reduceCtorEq, false_iff]
                  rintro ⟨m, hm⟩
                  cases m with
                  | zero => simp [hm] at hwk
                  | succ m' =>
                      rw [hm] at hwk
                      simp [List.replicate_succ] at hwk
                · have h0 : w[0]? = some false := hpre 0 (by omega)
                  have hst : anbnMH1DFT.stepCfg w ⟨[], .scanB, pos2 0 k⟩ =
                      some ⟨[], .matchAB, pos2 1 (k + 1)⟩ := by
                    unfold MH1DFT.stepCfg MH1DFT.tapeVec
                    simp only [anbnMH1DFT, anbnStep, pos2, h0, hwk, List.append_nil]
                    congr 1; simp only [MH1DFT.Config.mk.injEq, true_and]
                    funext i; fin_cases i <;> rfl
                  rw [MH1DFT.runFuel, hst]
                  dsimp only
                  obtain ⟨hhalted, hiff⟩ := hmatch k hpre hwk (k - 1) 1 rfl (by omega) (by omega)
                  have hrem : k - 1 + 1 ≤ t' := by
                    have : 2 * (d + 1) + k + 1 ≤ t' + 1 := ht
                    omega
                  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hrem
                  rw [hextra, anbnMH1DFT.runFuel_add, anbnMH1DFT.runFuel_of_halted w hhalted extra,
                    hiff]
                  constructor
                  · rintro ⟨hlen, hall⟩
                    refine ⟨k, list_eq_anbn_of_preds w k hlen hpre (fun r hr => ?_)⟩
                    by_cases hr0 : r = 0
                    · subst hr0; simpa using hwk
                    · exact hall r (by omega) hr
                  · rintro ⟨m, hw_eq⟩
                    have hkm : k = m := by
                      by_contra hne
                      rcases lt_or_gt_of_ne hne with hlt | hgt
                      · have hlt2 : k < (List.replicate m false ++ List.replicate m true).length := by
                          simp; omega
                        rw [hw_eq, List.getElem?_eq_getElem hlt2,
                          List.getElem_append_left (by simp [hlt]), List.getElem_replicate] at hwk
                        cases hwk
                      · have h1 := hpre m hgt
                        have hlen_w : w.length = m + m := by rw [hw_eq]; simp
                        have hlt2 : m < (List.replicate m false ++ List.replicate m true).length := by
                          simp; omega
                        rw [hw_eq, List.getElem?_eq_getElem hlt2,
                          List.getElem_append_right (by simp)] at h1
                        simp at h1
                    subst hkm
                    refine ⟨by rw [hw_eq]; simp, fun r _ hr => ?_⟩
                    have hlt2 : k + r < (List.replicate k false ++ List.replicate k true).length := by
                      simp; omega
                    rw [hw_eq, List.getElem?_eq_getElem hlt2,
                      List.getElem_append_right (by simp)]
                    simp
  have hinit_pos : (fun _ : Fin 2 => 0) = pos2 0 0 := by funext i; fin_cases i <;> rfl
  have hmain := hscan w.length 0 (Nat.sub_zero w.length) (Nat.zero_le _) (fun _ h => by omega)
    (2 * w.length + 1) (by omega)
  have hrun_eq : anbnMH1DFT.run w = anbnMH1DFT.runFuel w (2 * w.length + 1) ⟨[], .scanB, pos2 0 0⟩ := by
    unfold MH1DFT.run MH1DFT.initCfg
    change anbnMH1DFT.runFuel w (2 * w.length + 1) ⟨[], .scanB, fun _ => 0⟩ = _
    rw [hinit_pos]
  have hout_empty : (anbnMH1DFT.run w).out = [] :=
    anbnMH1DFT_runFuel_out w (2 * w.length + 1) anbnMH1DFT.initCfg rfl
  rw [MH1DFT.accepts_iff_eval]
  unfold MH1DFT.eval
  dsimp only
  change (if decide ((anbnMH1DFT.run w).state = .acc) = true then
      some (anbnMH1DFT.run w).out else none) = some o ↔ _
  rw [hout_empty, hrun_eq]
  by_cases hacc : (anbnMH1DFT.runFuel w (2 * w.length + 1) ⟨[], .scanB, pos2 0 0⟩).state = .acc
  · simp [hacc, hmain.mp hacc, eq_comm]
  · have hnot : ¬ langAnBn w := fun hl => hacc (hmain.mpr hl)
    simp [hacc, hnot]

/-- **Strict Separation `L(f-1NFT) ⊊ L(mh-1DFT)`:** no `OneWayNFT` (and hence no `Functional1NFT`)
accepts `anbnRel`, because every `OneWayNFT` has a regular domain (`RS59` + `EM65`). -/
theorem not_inClassF1NFT_anbn : ¬ InClassF1NFT anbnRel := by
  rintro ⟨Q, _, _, T, hrel⟩
  have hdom : RecognizedByNFA langAnBn := by
    refine ⟨Q, inferInstance, inferInstance, T.toOneWayNFT.underlyingNFA T.start, fun w => ?_⟩
    rw [OneWayNFT.underlyingNFA_accepts_iff]
    constructor
    · rintro ⟨qf, o, ha, hr⟩
      have hm : (w, o) ∈ T.toOneWayNFT.rel := ⟨qf, ha, hr⟩
      rw [hrel] at hm
      exact hm.1
    · intro hl
      have hm : (w, []) ∈ T.toOneWayNFT.rel := by rw [hrel]; exact ⟨hl, rfl⟩
      rcases hm with ⟨qf, ha, hr⟩
      exact ⟨qf, [], ha, hr⟩
  have h1dfa : RecognizedBy1DFA langAnBn :=
    (rs59_two_way_eq_one_way langAnBn).2.1.mpr hdom
  exact rs59_two_head_separation.2.2.2.2.2 h1dfa

/-- **Inline Strict Transducer Hierarchy (`L(1DFT) ⊊ L(f-1NFT) ⊊ L(mh-1DFT)`):**
bundles all inclusions and both strict separations (including the stronger `1`-head `mh-1DFT`
impossibility on Example 1 and the 2-head `anbnMH1DFT` witness). -/
theorem strict_transducer_hierarchy :
    (∀ {α β : Type} (R : Set (List α × List β)), InClass1DFT R → InClass1HeadMH1DFT R) ∧
    (∀ {α β : Type} (R : Set (List α × List β)), InClass1DFT R → InClassF1NFT R) ∧
    (∀ {α β : Type} (R : Set (List α × List β)), InClassF1NFT R → InClassMH1DFT R) ∧
    (InClassF1NFT ex1Functional1NFT.toOneWayNFT.rel ∧
      ¬ InClass1HeadMH1DFT ex1Functional1NFT.toOneWayNFT.rel ∧
      ¬ InClass1DFT ex1Functional1NFT.toOneWayNFT.rel) ∧
    (InClassMH1DFT anbnRel ∧ ¬ InClassF1NFT anbnRel) := by
  refine ⟨fun _ => class1DFT_subset_class1HeadMH1DFT,
    fun _ => class1DFT_subset_classF1NFT,
    fun _ => classF1NFT_subset_classMH1DFT,
    ⟨⟨Ex1State, inferInstance, inferInstance, ex1Functional1NFT, rfl⟩,
      not_inClass1HeadMH1DFT_ex1, not_inClass1DFT_ex1⟩,
    ⟨⟨2, AnBnState, inferInstance, inferInstance, anbnMH1DFT, ?_⟩, not_inClassF1NFT_anbn⟩⟩
  ext ⟨w, o⟩
  exact anbnMH1DFT_accepts_iff w o

end PNP.RBT19NFTToMultiHeadDFTTheorem
