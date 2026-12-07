/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.SetNotation

/-!
# Concurrent Game Structures, Coalition Strategies, and Alternating-Time Temporal Logic

This module lays the semantic foundations of Alternating-Time Temporal Logic (`ATL`) following
Rajeev Alur, Thomas A. Henzinger, and Orna Kupferman, *"Alternating-time temporal logic"*,
*Journal of the ACM* **49**(5):672–713 (September 2002, `doi:10.1145/585265.585270`; preliminary
version in FOCS 1997).

## Main Definitions and Results

1. **Concurrent Game Structures (`CGS k Q AP`):**
   - `k` agents indexed by `Fin k`, state space `Q`, atomic propositions `Π`, Boolean labeling
     `lab : Q → AP → Bool`, per-agent per-state positive move counts `moves : Fin k → Q → ℕ`
     (`moves_pos : ∀ a q, 0 < moves a q`), and simultaneous joint-move transition function
     `trans q (m : (a : Fin k) → Fin (moves a q)) : Q`.
   - Computable joint-move enumeration `enumJointMoves` (pure `List` recursion over `Fin k` without
     `Quotient`/`Multiset` overhead) with completeness `mem_enumJointMoves`.
2. **Coalitions, Histories, Strategies, and Outcome Paths:**
   - Coalitions `A : Finset (Fin k)`, coalition move profiles `CoalMove S A q`, extension
     `Extends S A q mA m`, and merging `combineMove`.
   - Nonempty finite histories `History Q := List Q × Q` (storing prior states in reverse
     chronological order together with the current state), memoryful coalition strategies
     `Strat S A`, memoryless/positional strategies `PosStrat S A`, and exact outcome path sets
     `Outcomes S q F`.
   - Strategy shifting (`shiftStrat`) and strategy gluing (`glueStrat`), together with nonemptiness
     of `Outcomes S q F` and exact one-step outcome decomposition.
3. **Alternating-Time Temporal Logic (`ATLFormula k AP` and `atlSat`):**
   - Full `ATL` syntax (`atom`, `tt`, `not`, `and`, `coopNext`, `coopBox`, `coopUntil`), derived
     connectives (`ff`, `or`, `imp`, `iff`, `coopEventually`), and exact memoryful strategy-based
     semantics `atlSat S q φ`, alongside set-parameterized memoryful (`stratNext`, `stratBox`,
     `stratUntil`) and positional (`posNext`, `posBox`, `posUntil`) temporal operators.
4. **Coalition Enforceable Predecessor Operator (`Pre S A X`):**
   - `Pre S A X`: states from which coalition `A` has a joint move guaranteeing the next state lies
     in `X` against all opponent moves.
   - Algebraic laws: set monotonicity (`pre_mono`, bundled as `PreHom S A : Set Q →o Set Q`),
     boundary laws (`pre_empty`, `pre_univ`), coalition monotonicity (`pre_coalition_mono`),
     **superadditivity** (`pre_superadditive`: `Disjoint A B → Pre S A X ∩ Pre S B Y ⊆
     Pre S (A ∪ B) (X ∩ Y)`), complementary exclusion (`pre_compl_disjoint`), and empty/grand
     coalition characterizations (`pre_empty_coalition`, `pre_univ_coalition`).

## Prior Art & Attribution

- Concurrent game structures, `ATL`, and the enforceable predecessor operator `Pre(A, X)` were
  introduced by Alur, Henzinger, and Kupferman (FOCS 1997; JACM 2002,
  `doi:10.1145/585265.585270`), generalizing `CTL` (Clarke, Emerson, and Sistla, 1986).
- Complete axiomatizations of `ATL` over concurrent game structures were established by Goranko and
  van Drimmelen (2006).
- Multi-agent game logics, modal/temporal logics, and concurrent game semantics have been
  mechanized across Coq, Isabelle/HOL, and Lean (including strategic-logic and alternating-game
  libraries); this self-contained development targets direct integration with finite-state model
  checking, `CTL` separation, and alternating-machine embeddings.
-/

namespace PNP.AHK02ConcurrentGameStructCore

/-! ## Section 1: Concurrent Game Structures and Joint Moves -/

/-- A Concurrent Game Structure (`CGS`) `S = (k, Q, Π, π, d, δ)` with `k` agents (`Fin k`), state
space `Q`, atomic propositions `Π`, Boolean proposition labeling `lab`, positive per-state move
counts `moves`, and simultaneous joint-move transition function `trans`. -/
structure CGS (k : ℕ) (Q : Type) (AP : Type) where
  -- Atomic proposition valuation `π(q)` at each state `q`.
  lab : Q → AP → Bool
  -- Number of available moves `d(a, q)` for agent `a` at state `q`.
  moves : Fin k → Q → ℕ
  -- Every agent has at least one legal move at every state (`d(a, q) ≥ 1`).
  moves_pos : ∀ a q, 0 < moves a q
  -- Simultaneous transition function `δ(q, m)` given a joint move profile `m`.
  trans : (q : Q) → ((a : Fin k) → Fin (moves a q)) → Q

/-- A complete joint move profile at state `q`, assigning each agent `a : Fin k` a legal move in
`Fin (S.moves a q)`. -/
abbrev JointMove {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (q : Q) : Type :=
  (a : Fin k) → Fin (S.moves a q)

/-- A coalition move profile for coalition `A : Finset (Fin k)` at state `q`, assigning each member
`a ∈ A` a legal move in `Fin (S.moves a q)`. -/
abbrev CoalMove {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k)) (q : Q) : Type :=
  ∀ a : Fin k, a ∈ A → Fin (S.moves a q)

/-- Canonical default move `⟨0, S.moves_pos a q⟩` for agent `a` at state `q`. -/
def CGS.defaultAgentMove {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (a : Fin k) (q : Q) :
    Fin (S.moves a q) :=
  ⟨0, S.moves_pos a q⟩

/-- Canonical default joint move profile at state `q`, playing move `0` for every agent. -/
def CGS.defaultMove {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (q : Q) : JointMove S q :=
  fun a => S.defaultAgentMove a q

/-- Canonical default coalition move profile for coalition `A` at state `q`. -/
def CGS.defaultCoalMove {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k)) (q : Q) :
    CoalMove S A q :=
  fun a _ => S.defaultAgentMove a q

/-- A full joint move `m` extends a coalition move `mA` for coalition `A` at `q` when every agent
in `A` plays its move prescribed by `mA`. -/
def Extends {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k)) (q : Q)
    (mA : CoalMove S A q) (m : JointMove S q) : Prop :=
  ∀ (a : Fin k) (ha : a ∈ A), m a = mA a ha

/-- Two full joint moves `m₁, m₂` agree on coalition `A` when every agent in `A` plays the same
move in both profiles. -/
def AgreesOn {k : ℕ} {Q AP : Type} {S : CGS k Q AP} (A : Finset (Fin k)) {q : Q}
    (m₁ m₂ : JointMove S q) : Prop :=
  ∀ a ∈ A, m₁ a = m₂ a

/-- Decidability of `AgreesOn A m₁ m₂` via finite quantification over `A`. -/
instance instDecidableAgreesOn {k : ℕ} {Q AP : Type} {S : CGS k Q AP}
    (A : Finset (Fin k)) {q : Q} (m₁ m₂ : JointMove S q) :
    Decidable (AgreesOn (S := S) A m₁ m₂) := by
  unfold AgreesOn
  infer_instance

/-- Combines a coalition move `mA` for `A` with an arbitrary opponent joint move `mO` into a single
joint move profile at `q`. -/
def combineMove {k : ℕ} {Q AP : Type} {S : CGS k Q AP} {A : Finset (Fin k)} {q : Q}
    (mA : CoalMove S A q) (mO : JointMove S q) : JointMove S q :=
  fun a => if h : a ∈ A then mA a h else mO a

/-- Restricts a full joint move `m` to coalition `A`. -/
def restrictMove {k : ℕ} {Q AP : Type} {S : CGS k Q AP} (A : Finset (Fin k)) {q : Q}
    (m : JointMove S q) : CoalMove S A q :=
  fun a _ => m a

/-- `combineMove mA mO` always extends `mA`. -/
theorem combineMove_extends {k : ℕ} {Q AP : Type} {S : CGS k Q AP} {A : Finset (Fin k)} {q : Q}
    (mA : CoalMove S A q) (mO : JointMove S q) :
    Extends S A q mA (combineMove mA mO) := by
  intro a ha
  simp [combineMove, ha]

/-- Every joint move extending `mA` agrees on `A` with `combineMove mA mO`. -/
theorem agreesOn_of_extends {k : ℕ} {Q AP : Type} {S : CGS k Q AP} {A : Finset (Fin k)} {q : Q}
    {mA : CoalMove S A q} {m₁ m₂ : JointMove S q}
    (h₁ : Extends S A q mA m₁) (h₂ : Extends S A q mA m₂) :
    AgreesOn (S := S) A m₁ m₂ := by
  intro a ha
  rw [h₁ a ha, h₂ a ha]

/-- Extending `restrictMove A m₀` is equivalent to agreeing with `m₀` on `A`. -/
theorem extends_restrictMove_iff {k : ℕ} {Q AP : Type} {S : CGS k Q AP}
    (A : Finset (Fin k)) {q : Q} (m₀ m : JointMove S q) :
    Extends S A q (restrictMove A m₀) m ↔ AgreesOn (S := S) A m₀ m := by
  constructor
  · intro h a ha
    exact (h a ha).symm
  · intro h a ha
    exact (h a ha).symm

/-- For the empty coalition, every joint move extends every coalition move. -/
theorem extends_empty {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (q : Q)
    (mA : CoalMove S ∅ q) (m : JointMove S q) :
    Extends S ∅ q mA m := by
  intro a ha
  exact absurd ha (Finset.notMem_empty a)

/-- For the grand coalition `Finset.univ`, extending `mA` uniquely determines the joint move. -/
theorem eq_of_extends_univ {k : ℕ} {Q AP : Type} {S : CGS k Q AP} {q : Q}
    {mA : CoalMove S Finset.univ q} {m₁ m₂ : JointMove S q}
    (h₁ : Extends S Finset.univ q mA m₁) (h₂ : Extends S Finset.univ q mA m₂) :
    m₁ = m₂ := by
  funext a
  rw [h₁ a (Finset.mem_univ a), h₂ a (Finset.mem_univ a)]

/-! ### Computable Joint-Move Enumeration -/

/-- Enumerates all functions `(i : Fin k) → Fin (bounds i)` as a plain computable `List`. -/
def enumPiFin : ∀ (k : ℕ) (bounds : Fin k → ℕ), List ((i : Fin k) → Fin (bounds i))
  | 0, _ => [fun i => Fin.elim0 i]
  | k + 1, bounds =>
      (List.finRange (bounds 0)).flatMap fun x =>
        (enumPiFin k (fun i => bounds i.succ)).map fun tail =>
          Fin.cases x tail

/-- Every dependent function `f : (i : Fin k) → Fin (bounds i)` appears in `enumPiFin k bounds`. -/
theorem mem_enumPiFin :
    ∀ (k : ℕ) (bounds : Fin k → ℕ) (f : (i : Fin k) → Fin (bounds i)),
      f ∈ enumPiFin k bounds
  | 0, _, f => by
      simp only [enumPiFin, List.mem_singleton]
      funext i
      exact Fin.elim0 i
  | k + 1, bounds, f => by
      simp only [enumPiFin, List.mem_flatMap, List.mem_map]
      refine ⟨f 0, List.mem_finRange (f 0), fun i => f i.succ,
        mem_enumPiFin k (fun i => bounds i.succ) (fun i => f i.succ), ?_⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl

/-- Computable complete list of all joint moves at state `q` in `S`. -/
def enumJointMoves {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (q : Q) : List (JointMove S q) :=
  enumPiFin k (fun a => S.moves a q)

/-- Every joint move at `q` appears in `enumJointMoves S q`. -/
theorem mem_enumJointMoves {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (q : Q) (m : JointMove S q) :
    m ∈ enumJointMoves S q :=
  mem_enumPiFin k (fun a => S.moves a q) m

/-! ## Section 2: Histories, Memoryful/Positional Strategies, and Outcomes -/

/-- A nonempty finite play history ending at `h.2`, with strictly preceding states stored in reverse
chronological order in `h.1` (so the most recent predecessor is at the head of `h.1`). -/
abbrev History (Q : Type) : Type := List Q × Q

/-- The initial single-state history at `q`. -/
def initHistory {Q : Type} (q : Q) : History Q := ([], q)

/-- Extends a history `(past, cur)` by transitioning to next state `q'`. -/
def extendHistory {Q : Type} (h : History Q) (q' : Q) : History Q :=
  (h.2 :: h.1, q')

/-- The list of strictly prior states of an infinite path `ρ : ℕ → Q` before time step `i`,
stored in reverse chronological order. -/
def pathPast {Q : Type} (ρ : ℕ → Q) : ℕ → List Q
  | 0 => []
  | i + 1 => ρ i :: pathPast ρ i

/-- The finite history prefix of an infinite path `ρ : ℕ → Q` at time step `i`, with
`(pathHistory ρ i).2 = ρ i` definitionally. -/
def pathHistory {Q : Type} (ρ : ℕ → Q) (i : ℕ) : History Q :=
  (pathPast ρ i, ρ i)

/-- The current state of `pathHistory ρ i` is definitionally `ρ i`. -/
@[simp] theorem pathHistory_snd {Q : Type} (ρ : ℕ → Q) (i : ℕ) : (pathHistory ρ i).2 = ρ i := rfl

/-- The number of strictly prior states in `pathPast ρ i` equals `i`. -/
@[simp] theorem pathPast_length {Q : Type} (ρ : ℕ → Q) :
    ∀ i : ℕ, (pathPast ρ i).length = i
  | 0 => rfl
  | i + 1 => by simp [pathPast, pathPast_length ρ i]

/-- The number of strictly prior states in `pathHistory ρ i` equals `i`. -/
@[simp] theorem pathHistory_fst_length {Q : Type} (ρ : ℕ → Q) (i : ℕ) :
    (pathHistory ρ i).1.length = i :=
  pathPast_length ρ i

/-- Shifting an infinite path forward by one step appends `ρ 0` at the oldest end of `pathPast`. -/
theorem pathPast_shift {Q : Type} (ρ : ℕ → Q) :
    ∀ i : ℕ, pathPast ρ (i + 1) = pathPast (fun j => ρ (j + 1)) i ++ [ρ 0]
  | 0 => rfl
  | i + 1 => by
      change ρ (i + 1) :: pathPast ρ (i + 1) =
        (ρ (i + 1) :: pathPast (fun j => ρ (j + 1)) i) ++ [ρ 0]
      rw [pathPast_shift ρ i, List.cons_append]

/-- Shifting an infinite path forward by one step appends `ρ 0` at the oldest end of `pathHistory`. -/
theorem pathHistory_shift {Q : Type} (ρ : ℕ → Q) (i : ℕ) :
    (pathHistory ρ (i + 1)).1 = (pathHistory (fun j => ρ (j + 1)) i).1 ++ [ρ 0] :=
  pathPast_shift ρ i

/-- Dropping the oldest state from `(pathHistory ρ (i + 1)).1` recovers the shifted path history. -/
theorem pathHistory_dropLast {Q : Type} (ρ : ℕ → Q) (i : ℕ) :
    (pathHistory ρ (i + 1)).1.dropLast = (pathHistory (fun j => ρ (j + 1)) i).1 := by
  rw [pathHistory_shift ρ i, List.dropLast_concat]

/-- The oldest state remaining in `pathHistory ρ i` is always `ρ 0`. -/
theorem pathHistory_getLastD {Q : Type} (ρ : ℕ → Q) :
    ∀ i : ℕ, (pathHistory ρ i).1.getLastD (ρ i) = ρ 0
  | 0 => rfl
  | i + 1 => by
      rw [pathHistory_shift ρ i]
      simp [List.getLastD_eq_getLast?]

/-- A memoryful (history-dependent) strategy for coalition `A` assigns a coalition move at the
current state of every finite nonempty history. -/
abbrev Strat {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k)) : Type :=
  (h : History Q) → CoalMove S A h.2

/-- A memoryless (positional) strategy for coalition `A` depends only on the current state `q`. -/
abbrev PosStrat {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k)) : Type :=
  (q : Q) → CoalMove S A q

/-- Coerces a positional strategy `f` into a memoryful strategy ignoring history prefixes. -/
def PosStrat.toStrat {k : ℕ} {Q AP : Type} {S : CGS k Q AP} {A : Finset (Fin k)}
    (f : PosStrat S A) : Strat S A :=
  fun h => f h.2

/-- An infinite path `ρ : ℕ → Q` is an outcome of coalition strategy `F : Strat S A` from state `q`
when `ρ 0 = q` and every step `ρ i → ρ (i + 1)` is induced by some joint move extending
`F (pathHistory ρ i)`. -/
def IsOutcome {k : ℕ} {Q AP : Type} (S : CGS k Q AP) {A : Finset (Fin k)}
    (q : Q) (F : Strat S A) (ρ : ℕ → Q) : Prop :=
  ρ 0 = q ∧ ∀ i : ℕ,
    ∃ m : JointMove S (ρ i),
      Extends S A (ρ i) (F (pathHistory ρ i)) m ∧ ρ (i + 1) = S.trans (ρ i) m

/-- The set `out(q, F_A)` of all infinite outcome paths compatible with coalition strategy `F`
starting from state `q`. -/
def Outcomes {k : ℕ} {Q AP : Type} (S : CGS k Q AP) {A : Finset (Fin k)}
    (q : Q) (F : Strat S A) : Set (ℕ → Q) :=
  { ρ | IsOutcome S q F ρ }

/-- Recursive state-and-history trajectory generated from `(past, cur)` by applying an opponent
choice oracle `opp` at each history to complete coalition strategy `F`. -/
def runHistory {k : ℕ} {Q AP : Type} (S : CGS k Q AP) {A : Finset (Fin k)}
    (F : Strat S A) (opp : (h : History Q) → JointMove S h.2) (q : Q) : ℕ → History Q
  | 0 => ([], q)
  | i + 1 =>
      let h := runHistory S F opp q i
      let m := combineMove (F h) (opp h)
      (h.2 :: h.1, S.trans h.2 m)

/-- The infinite path extracted from `runHistory S F opp q`. -/
def runPath {k : ℕ} {Q AP : Type} (S : CGS k Q AP) {A : Finset (Fin k)}
    (F : Strat S A) (opp : (h : History Q) → JointMove S h.2) (q : Q) (i : ℕ) : Q :=
  (runHistory S F opp q i).2

/-- `pathHistory` of `runPath` agrees with `runHistory` at every step. -/
theorem pathHistory_runPath {k : ℕ} {Q AP : Type} (S : CGS k Q AP) {A : Finset (Fin k)}
    (F : Strat S A) (opp : (h : History Q) → JointMove S h.2) (q : Q) :
    ∀ i : ℕ, pathHistory (runPath S F opp q) i = runHistory S F opp q i
  | 0 => rfl
  | i + 1 => by
      have ih := pathHistory_runPath S F opp q i
      have hfst : pathPast (runPath S F opp q) i = (runHistory S F opp q i).1 :=
        congrArg Prod.fst ih
      apply Prod.ext
      · change runPath S F opp q i :: pathPast (runPath S F opp q) i =
          (runHistory S F opp q i).2 :: (runHistory S F opp q i).1
        rw [hfst]
        rfl
      · rfl

/-- For every opponent response `opp`, `runPath S F opp q` is a valid outcome in `Outcomes S q F`. -/
theorem runPath_mem_outcomes {k : ℕ} {Q AP : Type} (S : CGS k Q AP) {A : Finset (Fin k)}
    (F : Strat S A) (opp : (h : History Q) → JointMove S h.2) (q : Q) :
    runPath S F opp q ∈ Outcomes S q F := by
  refine ⟨rfl, fun i => ?_⟩
  have hhist : pathHistory (runPath S F opp q) i = runHistory S F opp q i :=
    pathHistory_runPath S F opp q i
  let h := pathHistory (runPath S F opp q) i
  refine ⟨combineMove (F h) (opp h), combineMove_extends (F h) (opp h), ?_⟩
  change (runHistory S F opp q (i + 1)).2 = S.trans h.2 (combineMove (F h) (opp h))
  have hstep : (runHistory S F opp q (i + 1)).2 =
      S.trans (runHistory S F opp q i).2
        (combineMove (F (runHistory S F opp q i)) (opp (runHistory S F opp q i))) := rfl
  rw [hstep]
  change S.trans (runHistory S F opp q i).2
      (combineMove (F (runHistory S F opp q i)) (opp (runHistory S F opp q i))) =
    S.trans (pathHistory (runPath S F opp q) i).2
      (combineMove (F (pathHistory (runPath S F opp q) i))
        (opp (pathHistory (runPath S F opp q) i)))
  rw [hhist]

/-- Every coalition strategy has at least one outcome path from every state. -/
theorem outcomes_nonempty {k : ℕ} {Q AP : Type} (S : CGS k Q AP) {A : Finset (Fin k)}
    (q : Q) (F : Strat S A) :
    (Outcomes S q F).Nonempty :=
  ⟨runPath S F (fun h => S.defaultMove h.2) q, runPath_mem_outcomes S F _ q⟩

/-- Given any joint move `m₀` extending `F ([], q)`, there exists an outcome path in `Outcomes S q F`
whose first transition is `S.trans q m₀`. -/
theorem exists_outcome_with_first_move {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    {A : Finset (Fin k)} (q : Q) (F : Strat S A) (m₀ : JointMove S q)
    (hm₀ : Extends S A q (F ([], q)) m₀) :
    ∃ ρ ∈ Outcomes S q F, ρ 1 = S.trans q m₀ := by
  classical
  let opp : (h : History Q) → JointMove S h.2 := fun h =>
    match h with
    | ([], cur) =>
        if hq : cur = q then hq ▸ m₀ else S.defaultMove cur
    | (_ :: _, cur) => S.defaultMove cur
  refine ⟨runPath S F opp q, runPath_mem_outcomes S F opp q, ?_⟩
  have hcomb : combineMove (F ([], q)) (opp ([], q)) = m₀ := by
    funext a
    simp only [combineMove, opp, ↓reduceDIte]
    split_ifs with ha
    · exact (hm₀ a ha).symm
    · rfl
  change S.trans q (combineMove (F ([], q)) (opp ([], q))) = S.trans q m₀
  rw [hcomb]

/-- Shifts a memoryful strategy `F` to play after initial state `q` has already occurred. -/
def shiftStrat {k : ℕ} {Q AP : Type} {S : CGS k Q AP} {A : Finset (Fin k)}
    (F : Strat S A) (q : Q) : Strat S A :=
  fun h => F (h.1 ++ [q], h.2)

/-- Prepends initial state `q` to an infinite path `ρ'`. -/
def prependPath {Q : Type} (q : Q) (ρ' : ℕ → Q) : ℕ → Q
  | 0 => q
  | i + 1 => ρ' i

/-- If `m₀` extends `F ([], q)` to `q' = S.trans q m₀`, then prepending `q` to any outcome of
`shiftStrat F q` from `q'` yields an outcome of `F` from `q`. -/
theorem prependPath_mem_outcomes {k : ℕ} {Q AP : Type} {S : CGS k Q AP} {A : Finset (Fin k)}
    {q : Q} {F : Strat S A} {m₀ : JointMove S q}
    (hm₀ : Extends S A q (F ([], q)) m₀)
    {ρ' : ℕ → Q} (hρ' : ρ' ∈ Outcomes S (S.trans q m₀) (shiftStrat F q)) :
    prependPath q ρ' ∈ Outcomes S q F := by
  refine ⟨rfl, fun i => ?_⟩
  cases i with
  | zero =>
      refine ⟨m₀, hm₀, ?_⟩
      simpa [prependPath] using hρ'.1
  | succ i =>
      obtain ⟨m, hm, hstep⟩ := hρ'.2 i
      have h1 : pathPast (prependPath q ρ') (i + 1) = pathPast ρ' i ++ [q] :=
        pathPast_shift (prependPath q ρ') i
      refine ⟨m, ?_, hstep⟩
      change Extends S A (ρ' i) (F (pathPast (prependPath q ρ') (i + 1), ρ' i)) m
      rw [h1]
      exact hm

/-- Every outcome `ρ` of a positional strategy `f.toStrat` satisfies a state-by-state step law. -/
theorem isOutcome_posStrat_step {k : ℕ} {Q AP : Type} {S : CGS k Q AP} {A : Finset (Fin k)}
    {q : Q} {f : PosStrat S A} {ρ : ℕ → Q} (hρ : ρ ∈ Outcomes S q f.toStrat) (i : ℕ) :
    ∃ m : JointMove S (ρ i), Extends S A (ρ i) (f (ρ i)) m ∧ ρ (i + 1) = S.trans (ρ i) m := by
  obtain ⟨m, hm, hstep⟩ := hρ.2 i
  exact ⟨m, by simpa [PosStrat.toStrat, pathHistory_snd] using hm, hstep⟩

/-! ## Section 3: ATL Syntax and Strategy-Based Semantics -/

/-- Syntax of Alternating-Time Temporal Logic (`ATL`) over `k` agents and atomic propositions `Π`:
propositional connectives plus the three strategic temporal modalities `⟪A⟫○ φ` (`coopNext`),
`⟪A⟫□ φ` (`coopBox`), and `⟪A⟫(φ U ψ)` (`coopUntil`). -/
inductive ATLFormula (k : ℕ) (AP : Type) : Type
  -- Atomic proposition `p ∈ Π`.
  | atom (p : AP)
  -- Logical truth `⊤`.
  | tt
  -- Propositional negation `¬ φ`.
  | not (φ : ATLFormula k AP)
  -- Propositional conjunction `φ ∧ ψ`.
  | and (φ ψ : ATLFormula k AP)
  -- Coalition strategic next `⟪A⟫○ φ`.
  | coopNext (A : Finset (Fin k)) (φ : ATLFormula k AP)
  -- Coalition strategic invariance `⟪A⟫□ φ`.
  | coopBox (A : Finset (Fin k)) (φ : ATLFormula k AP)
  -- Coalition strategic until `⟪A⟫(φ U ψ)`.
  | coopUntil (A : Finset (Fin k)) (φ ψ : ATLFormula k AP)

/-- Logical falsity `⊥ := ¬ ⊤`. -/
def ATLFormula.ff {k : ℕ} {AP : Type} : ATLFormula k AP := .not .tt

/-- Propositional disjunction `φ ∨ ψ := ¬ (¬ φ ∧ ¬ ψ)`. -/
def ATLFormula.or {k : ℕ} {AP : Type} (φ ψ : ATLFormula k AP) : ATLFormula k AP :=
  .not (.and (.not φ) (.not ψ))

/-- Propositional implication `φ → ψ := ¬ φ ∨ ψ`. -/
def ATLFormula.imp {k : ℕ} {AP : Type} (φ ψ : ATLFormula k AP) : ATLFormula k AP :=
  .or (.not φ) ψ

/-- Propositional biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def ATLFormula.iff {k : ℕ} {AP : Type} (φ ψ : ATLFormula k AP) : ATLFormula k AP :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Coalition strategic reachability `⟪A⟫◇ φ := ⟪A⟫(⊤ U φ)`. -/
def ATLFormula.coopEventually {k : ℕ} {AP : Type} (A : Finset (Fin k)) (φ : ATLFormula k AP) :
    ATLFormula k AP :=
  .coopUntil A .tt φ

/-- Set-level memoryful strategic next: `q ∈ stratNext S A X` iff coalition `A` has a memoryful
strategy from `q` forcing `ρ 1 ∈ X` on all outcomes. -/
def stratNext {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k)) (X : Set Q) : Set Q :=
  { q | ∃ F : Strat S A, ∀ ρ ∈ Outcomes S q F, ρ 1 ∈ X }

/-- Set-level memoryful strategic box: `q ∈ stratBox S A X` iff coalition `A` has a memoryful
strategy from `q` keeping `ρ i ∈ X` at all times `i`. -/
def stratBox {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k)) (X : Set Q) : Set Q :=
  { q | ∃ F : Strat S A, ∀ ρ ∈ Outcomes S q F, ∀ i : ℕ, ρ i ∈ X }

/-- Set-level memoryful strategic until: `q ∈ stratUntil S A X Y` iff coalition `A` has a memoryful
strategy from `q` forcing every outcome to reach `Y` while remaining in `X` strictly beforehand. -/
def stratUntil {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k)) (X Y : Set Q) : Set Q :=
  { q | ∃ F : Strat S A, ∀ ρ ∈ Outcomes S q F, ∃ j : ℕ, ρ j ∈ Y ∧ ∀ i < j, ρ i ∈ X }

/-- Set-level positional (memoryless) strategic next. -/
def posNext {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k)) (X : Set Q) : Set Q :=
  { q | ∃ f : PosStrat S A, ∀ ρ ∈ Outcomes S q f.toStrat, ρ 1 ∈ X }

/-- Set-level positional (memoryless) strategic box. -/
def posBox {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k)) (X : Set Q) : Set Q :=
  { q | ∃ f : PosStrat S A, ∀ ρ ∈ Outcomes S q f.toStrat, ∀ i : ℕ, ρ i ∈ X }

/-- Set-level positional (memoryless) strategic until. -/
def posUntil {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k)) (X Y : Set Q) : Set Q :=
  { q | ∃ f : PosStrat S A, ∀ ρ ∈ Outcomes S q f.toStrat, ∃ j : ℕ, ρ j ∈ Y ∧ ∀ i < j, ρ i ∈ X }

/-- Exact memoryful strategy-based satisfaction relation `S, q ⊨ φ` for `ATL`
(Alur–Henzinger–Kupferman 2002, Section 2). -/
def atlSat {k : ℕ} {Q AP : Type} (S : CGS k Q AP) : Q → ATLFormula k AP → Prop
  | q, .atom p => S.lab q p = true
  | _, .tt => True
  | q, .not φ => ¬ atlSat S q φ
  | q, .and φ ψ => atlSat S q φ ∧ atlSat S q ψ
  | q, .coopNext A φ => ∃ F : Strat S A, ∀ ρ ∈ Outcomes S q F, atlSat S (ρ 1) φ
  | q, .coopBox A φ => ∃ F : Strat S A, ∀ ρ ∈ Outcomes S q F, ∀ i : ℕ, atlSat S (ρ i) φ
  | q, .coopUntil A φ ψ =>
      ∃ F : Strat S A, ∀ ρ ∈ Outcomes S q F,
        ∃ j : ℕ, atlSat S (ρ j) ψ ∧ ∀ i < j, atlSat S (ρ i) φ

/-- The satisfaction set `⟦φ⟧_S = { q ∈ Q | S, q ⊨ φ }` of an `ATL` formula `φ`. -/
def atlSem {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (φ : ATLFormula k AP) : Set Q :=
  { q | atlSat S q φ }

/-- Satisfaction of derived falsity `⊥`. -/
@[simp] theorem atlSat_ff {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (q : Q) :
    atlSat S q .ff ↔ False := by
  simp [ATLFormula.ff, atlSat]

/-- Satisfaction of derived disjunction `φ ∨ ψ`. -/
@[simp] theorem atlSat_or {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (q : Q)
    (φ ψ : ATLFormula k AP) :
    atlSat S q (.or φ ψ) ↔ atlSat S q φ ∨ atlSat S q ψ := by
  simp only [ATLFormula.or, atlSat]
  tauto

/-- Satisfaction of derived implication `φ → ψ`. -/
@[simp] theorem atlSat_imp {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (q : Q)
    (φ ψ : ATLFormula k AP) :
    atlSat S q (.imp φ ψ) ↔ (atlSat S q φ → atlSat S q ψ) := by
  simp only [ATLFormula.imp, atlSat_or, atlSat]
  tauto

/-- Satisfaction of derived strategic reachability `⟪A⟫◇ φ`. -/
theorem atlSat_coopEventually {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (q : Q)
    (A : Finset (Fin k)) (φ : ATLFormula k AP) :
    atlSat S q (.coopEventually A φ) ↔
      ∃ F : Strat S A, ∀ ρ ∈ Outcomes S q F, ∃ j : ℕ, atlSat S (ρ j) φ := by
  simp only [ATLFormula.coopEventually, atlSat, implies_true, and_true]

/-- Satisfaction set of `⟪A⟫○ φ` is `stratNext S A (atlSem S φ)`. -/
theorem atlSem_coopNext {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k))
    (φ : ATLFormula k AP) :
    atlSem S (.coopNext A φ) = stratNext S A (atlSem S φ) := rfl

/-- Satisfaction set of `⟪A⟫□ φ` is `stratBox S A (atlSem S φ)`. -/
theorem atlSem_coopBox {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k))
    (φ : ATLFormula k AP) :
    atlSem S (.coopBox A φ) = stratBox S A (atlSem S φ) := rfl

/-- Satisfaction set of `⟪A⟫(φ U ψ)` is `stratUntil S A (atlSem S φ) (atlSem S ψ)`. -/
theorem atlSem_coopUntil {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k))
    (φ ψ : ATLFormula k AP) :
    atlSem S (.coopUntil A φ ψ) = stratUntil S A (atlSem S φ) (atlSem S ψ) := rfl

/-- Every positional `Next` witness yields a memoryful `Next` witness. -/
theorem posNext_subset_stratNext {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (X : Set Q) :
    posNext S A X ⊆ stratNext S A X :=
  fun _ ⟨f, hf⟩ => ⟨f.toStrat, hf⟩

/-- Every positional `Box` witness yields a memoryful `Box` witness. -/
theorem posBox_subset_stratBox {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (X : Set Q) :
    posBox S A X ⊆ stratBox S A X :=
  fun _ ⟨f, hf⟩ => ⟨f.toStrat, hf⟩

/-- Every positional `Until` witness yields a memoryful `Until` witness. -/
theorem posUntil_subset_stratUntil {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (X Y : Set Q) :
    posUntil S A X Y ⊆ stratUntil S A X Y :=
  fun _ ⟨f, hf⟩ => ⟨f.toStrat, hf⟩

/-! ## Section 4: Coalition Enforceable Predecessor Operator `Pre(A, X)` & Superadditivity -/

/-- The Coalition Enforceable Predecessor operator `Pre(A, X)`: the set of states `q` from which
coalition `A` possesses a joint move guaranteeing `δ(q, m) ∈ X` against every opponent move
profile. -/
def Pre {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k)) (X : Set Q) : Set Q :=
  { q | ∃ mA : CoalMove S A q, ∀ m : JointMove S q, Extends S A q mA m → S.trans q m ∈ X }

/-- Equivalent characterization of `Pre(A, X)` using a full joint move witness `m₀` (useful for
executable evaluation). -/
theorem mem_pre_iff_jointMove {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (X : Set Q) (q : Q) :
    q ∈ Pre S A X ↔
      ∃ m₀ : JointMove S q, ∀ m : JointMove S q, AgreesOn (S := S) A m₀ m → S.trans q m ∈ X := by
  constructor
  · rintro ⟨mA, hmA⟩
    refine ⟨combineMove mA (S.defaultMove q), fun m hagree => hmA m ?_⟩
    intro a ha
    have h1 := hagree a ha
    have h2 := combineMove_extends mA (S.defaultMove q) a ha
    exact h1.symm.trans h2
  · rintro ⟨m₀, hm₀⟩
    refine ⟨restrictMove A m₀, fun m hext => hm₀ m ?_⟩
    exact (extends_restrictMove_iff A m₀ m).mp hext

/-- Set monotonicity of `Pre(A, ·)`: if `X ⊆ Y`, then `Pre(A, X) ⊆ Pre(A, Y)`. -/
theorem pre_mono {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k))
    {X Y : Set Q} (hXY : X ⊆ Y) :
    Pre S A X ⊆ Pre S A Y := by
  intro q ⟨mA, hmA⟩
  exact ⟨mA, fun m hm => hXY (hmA m hm)⟩

/-- Order-homomorphism packaging of `Pre(A, ·)` on the complete lattice `Set Q`. -/
def PreHom {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k)) : Set Q →o Set Q where
  toFun := Pre S A
  monotone' _ _ h := pre_mono S A h

/-- Bottom preservation: no coalition can force the next state into `∅`. -/
theorem pre_empty {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k)) :
    Pre S A ∅ = ∅ := by
  ext q
  simp only [Pre, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
  intro mA h
  exact h (combineMove mA (S.defaultMove q)) (combineMove_extends mA (S.defaultMove q))

/-- Top preservation: every coalition trivially forces the next state into `Set.univ`. -/
theorem pre_univ {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k)) :
    Pre S A Set.univ = Set.univ := by
  ext q
  simp only [Pre, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨S.defaultCoalMove A q, fun _ _ => trivial⟩

/-- Coalition monotonicity: enlarging a coalition can only expand its enforceable predecessor set
(`A ⊆ B → Pre(A, X) ⊆ Pre(B, X)`). -/
theorem pre_coalition_mono {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    {A B : Finset (Fin k)} (hAB : A ⊆ B) (X : Set Q) :
    Pre S A X ⊆ Pre S B X := by
  intro q ⟨mA, hmA⟩
  refine ⟨fun a _ => if ha : a ∈ A then mA a ha else S.defaultAgentMove a q, fun m hm => ?_⟩
  apply hmA m
  intro a ha
  have h1 := hm a (hAB ha)
  simpa [ha] using h1

/-- **Superadditivity of `Pre` (AHK 2002 / Goranko–van Drimmelen 2006):**
For disjoint coalitions `A` and `B`, if `A` can enforce `X` and `B` can enforce `Y` from state `q`,
then the combined coalition `A ∪ B` can simultaneously enforce `X ∩ Y` from `q`. -/
theorem pre_superadditive {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    {A B : Finset (Fin k)} (hdisj : Disjoint A B) (X Y : Set Q) :
    Pre S A X ∩ Pre S B Y ⊆ Pre S (A ∪ B) (X ∩ Y) := by
  intro q ⟨⟨mA, hmA⟩, ⟨mB, hmB⟩⟩
  refine ⟨fun a hab =>
    if ha : a ∈ A then mA a ha
    else mB a ((Finset.mem_union.mp hab).resolve_left ha), fun m hm => ?_⟩
  constructor
  · apply hmA m
    intro a ha
    have h1 := hm a (Finset.mem_union_left B ha)
    simpa [ha] using h1
  · apply hmB m
    intro a hb
    have hnotA : a ∉ A := Finset.disjoint_right.mp hdisj hb
    have h1 := hm a (Finset.mem_union_right A hb)
    simpa [hnotA] using h1

/-- Disjoint coalitions cannot simultaneously enforce complementary next-state sets. -/
theorem pre_compl_disjoint {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    {A B : Finset (Fin k)} (hdisj : Disjoint A B) (X : Set Q) (q : Q)
    (hA : q ∈ Pre S A X) : q ∉ Pre S B Xᶜ := by
  intro hB
  have hAB : q ∈ Pre S (A ∪ B) (X ∩ Xᶜ) := pre_superadditive S hdisj X Xᶜ ⟨hA, hB⟩
  rw [Set.inter_compl_self, pre_empty] at hAB
  exact hAB

/-- Empty-coalition enforceable predecessor equals universal next-state quantification over all
joint moves. -/
theorem pre_empty_coalition {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (X : Set Q) (q : Q) :
    q ∈ Pre S ∅ X ↔ ∀ m : JointMove S q, S.trans q m ∈ X := by
  constructor
  · rintro ⟨mA, hmA⟩ m
    exact hmA m (extends_empty S q mA m)
  · intro h
    exact ⟨S.defaultCoalMove ∅ q, fun m _ => h m⟩

/-- Grand-coalition enforceable predecessor equals existential next-state quantification over all
joint moves. -/
theorem pre_univ_coalition {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (X : Set Q) (q : Q) :
    q ∈ Pre S Finset.univ X ↔ ∃ m : JointMove S q, S.trans q m ∈ X := by
  constructor
  · rintro ⟨mA, hmA⟩
    exact ⟨combineMove mA (S.defaultMove q),
      hmA _ (combineMove_extends mA (S.defaultMove q))⟩
  · rintro ⟨m₀, hm₀⟩
    refine ⟨restrictMove Finset.univ m₀, fun m hext => ?_⟩
    have heq : m = m₀ := eq_of_extends_univ hext (fun a _ => rfl)
    rwa [heq]

/-- Computable Boolean evaluator for `Pre(A, X)` at state `q`, iterating directly over
`enumJointMoves S q`. -/
def preBool {k : ℕ} {Q AP : Type} (S : CGS k Q AP) (A : Finset (Fin k))
    (X : Q → Bool) (q : Q) : Bool :=
  (enumJointMoves S q).any fun m₀ =>
    (enumJointMoves S q).all fun m =>
      !(decide (AgreesOn (S := S) A m₀ m)) || X (S.trans q m)

/-- Exact correctness of the computable evaluator `preBool` relative to `Pre`. -/
theorem preBool_eq_true_iff {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (A : Finset (Fin k)) (X : Q → Bool) (q : Q) :
    preBool S A X q = true ↔ q ∈ Pre S A { s | X s = true } := by
  rw [mem_pre_iff_jointMove]
  simp only [preBool, List.any_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m₀, _, hall⟩
    refine ⟨m₀, fun m hagree => ?_⟩
    rcases hall m (mem_enumJointMoves S q m) with hnot | hX
    · exact absurd hagree hnot
    · exact hX
  · rintro ⟨m₀, hall⟩
    refine ⟨m₀, mem_enumJointMoves S q m₀, fun m _ => ?_⟩
    by_cases hagree : AgreesOn (S := S) A m₀ m
    · exact Or.inr (hall m hagree)
    · exact Or.inl hagree

end PNP.AHK02ConcurrentGameStructCore
