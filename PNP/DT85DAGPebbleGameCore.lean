/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HPV77ComputationDAGPebbleCore
import PNP.CKSAlternatingTMCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Constant-Indegree Computation DAGs and the Dymond–Tompa Two-Player Pebble Game

This module establishes the graph-theoretic and game-theoretic foundations for the formalization of
Patrick W. Dymond and Martin Tompa, *Speedups of deterministic machines by synchronous parallel
machines*, *Journal of Computer and System Sciences* **30**(2):149–161 (April 1985),
`doi:10.1016/0022-0000(85)90011-x` (preliminary version in *15th Annual ACM Symposium on Theory of
Computing (STOC '83)*, pp. 336–343, `doi:10.1145/800061.808763`).

The module is organized into four sections:

1. **Constant-Indegree Evaluated Computation DAGs (`CompDAG`, `EvalDAG`):**
   Topologically ordered finite DAGs on `Fin n` with maximum in-degree `≤ d` (reusing
   `BoundedDAG` from `PNP.HPV77ComputationDAGPebbleCore`), equipped with deterministic local
   transition functions (`EvalDAG`) and exact bottom-up semantics (`EvalDAG.eval`).
2. **Unlabeled Dymond–Tompa Two-Player Pebble Game (`PebbleGameState`, `PebblerStrategy`):**
   Challenger maintains a challenged vertex `c` while Pebbler places persistent pebbles `P`. In
   each round Pebbler places a pebble on any vertex `u` and Challenger either stays at `c` (adding
   `u` to `P`) or jumps to `u` (leaving `P` unchanged). Pebbler wins once `G.preds c ⊆ P`. We
   develop constructive strategy combinators (round weakening, pebble monotonicity, sequential
   prefix-aware list pebbling, lower/upper sub-DAG lifting with continuations) and an executable
   Boolean strategy verifier (`checkExecStrategy`) bridging `decide` witnesses to `PebblerStrategy`.
3. **Labeled Semantic Game & Exact Equivalence (`LabeledPebblerStrategy`, `pebbleGame_eval_iff_win`):**
   In the labeled game, Pebbler announces a claimed value `a : Val` alongside each pebbled vertex
   `u`; at the leaf, all predecessors of `c` must be pebbled and the local transition must reproduce
   `c`'s claimed value. We prove soundness (`labeledPebblerStrategy_sound`), completeness
   (`labeledPebblerStrategy_complete`), and the exact equivalence `pebbleGame_eval_iff_win`.
4. **Alternating Game-Tree Compilation (`pebbleGameATM`):**
   We compile the labeled Dymond–Tompa game directly into an alternating machine
   (`PNP.CKSAlternatingTMCore.ATM`) whose depth-`2 * r` minimax evaluation agrees exactly with
   `r`-round labeled Pebbler winnability (`pebbleGameATM_eval_iff`) and hence with `E.eval c`
   (`pebbleGameATM_eval_iff_dagEval`).
-/

namespace PNP.DT85DAGPebbleGameCore

open PNP.HPV77ComputationDAGPebbleCore
open PNP.CKSAlternatingTMCore

/-! ## Section 1: Constant-Indegree Evaluated Computation DAGs -/

/-- A topologically ordered finite computation DAG on `Fin n` with maximum in-degree at most `d`. -/
abbrev CompDAG (n d : ℕ) := BoundedDAG n d

/-- A computation DAG equipped with deterministic local node semantics over value type `Val`. -/
structure EvalDAG (n d : ℕ) (Val : Type) where
  -- Underlying bounded-indegree acyclic computation graph.
  dag : CompDAG n d
  -- Deterministic local transition function computing a vertex's value from its predecessors.
  localFn : (v : Fin n) → ((u : Fin n) → u ∈ dag.preds v → Val) → Val

namespace EvalDAG

variable {n d : ℕ} {Val : Type}

/-- Exact bottom-up deterministic evaluation of an `EvalDAG`. -/
def eval (E : EvalDAG n d Val) (v : Fin n) : Val :=
  dagEval E.dag E.localFn v

/-- Unfolding identity for `EvalDAG.eval`. -/
theorem eval_eq (E : EvalDAG n d Val) (v : Fin n) :
    E.eval v = E.localFn v (fun u _ => E.eval u) :=
  dagEval_eq E.dag E.localFn v

end EvalDAG

/-- Every predecessor of any vertex belongs to `G.activeSources`. -/
theorem preds_subset_activeSources {n d : ℕ} (G : CompDAG n d) (v : Fin n) :
    G.preds v ⊆ G.activeSources := by
  intro u hu
  exact (G.mem_activeSources_iff u).mpr ⟨v, hu⟩

/-- Vertex `0` in any nonempty `CompDAG` has no predecessors. -/
theorem preds_zero_eq_empty {n d : ℕ} (G : CompDAG n d) (hn : 0 < n) :
    G.preds ⟨0, hn⟩ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  have hlt := G.acyclic ⟨0, hn⟩ u hu
  simp only at hlt
  omega

/-! ## Section 2: Unlabeled Dymond–Tompa Two-Player Pebble Game -/

/-- Challenger's binary response to a Pebbler placement on vertex `u`:
`stay` concedes `u` (keeping the current challenge and pebbling `u`), while `jump` disputes `u`
(moving the challenge to `u` without adding `u` to the pebbled set). -/
inductive ChallengerChoice where
  -- Leave the challenge token on the current vertex and add `u` to the pebbled set.
  | stay
  -- Move the challenge token to the newly proposed vertex `u`, leaving the pebbled set unchanged.
  | jump
  deriving DecidableEq, Repr

/-- State of the unlabeled Dymond–Tompa two-player pebble game on `Fin n`. -/
structure PebbleGameState (n : ℕ) where
  -- Vertex currently holding Challenger's challenge token.
  challenge : Fin n
  -- Set of vertices currently carrying Pebbler's persistent pebbles.
  pebbled : Finset (Fin n)
  deriving DecidableEq

namespace PebbleGameState

/-- Pebbler has won at state `s` on `G` when every immediate predecessor of the challenged vertex
is already pebbled. -/
def isWon {n d : ℕ} (G : CompDAG n d) (s : PebbleGameState n) : Prop :=
  G.preds s.challenge ⊆ s.pebbled

/-- `isWon` is decidable. -/
instance instDecidableIsWon {n d : ℕ} (G : CompDAG n d) (s : PebbleGameState n) :
    Decidable (s.isWon G) :=
  inferInstanceAs (Decidable (G.preds s.challenge ⊆ s.pebbled))

/-- One-round state transition when Pebbler proposes `u` and Challenger replies with `ch`. -/
def step {n : ℕ} (s : PebbleGameState n) (u : Fin n) : ChallengerChoice → PebbleGameState n
  | .stay => ⟨s.challenge, insert u s.pebbled⟩
  | .jump => ⟨u, s.pebbled⟩

end PebbleGameState

/-- Constructive winning strategy for Pebbler in the unlabeled Dymond–Tompa pebble game on `G`
within at most `r` rounds from state `s`. -/
inductive PebblerStrategy {n d : ℕ} (G : CompDAG n d) : ℕ → PebbleGameState n → Type where
  -- Immediate win: all predecessors of the current challenge are already pebbled.
  | done {r : ℕ} {s : PebbleGameState n} (hwon : s.isWon G) : PebblerStrategy G r s
  -- Play a pebble on `u` and branch on Challenger's `stay` / `jump` response.
  | move {r : ℕ} {s : PebbleGameState n} (u : Fin n)
      (onStay : PebblerStrategy G r (s.step u .stay))
      (onJump : PebblerStrategy G r (s.step u .jump)) :
      PebblerStrategy G (r + 1) s

/-- Propositional existence of an `r`-round winning Pebbler strategy from state `s`. -/
def PebblerWinsFrom {n d : ℕ} (G : CompDAG n d) (r : ℕ) (s : PebbleGameState n) : Prop :=
  Nonempty (PebblerStrategy G r s)

/-- Pebbler wins `G` in `r` rounds from every initial challenge vertex with zero initial pebbles. -/
def PebblerWins {n d : ℕ} (G : CompDAG n d) (r : ℕ) : Prop :=
  ∀ c : Fin n, PebblerWinsFrom G r ⟨c, ∅⟩

namespace PebblerStrategy

variable {n d : ℕ} {G : CompDAG n d}

/-- Monotonicity in the round budget: any `r₁`-round winning strategy also wins in `r₂ ≥ r₁`
rounds. -/
def weakenRounds {r₁ r₂ : ℕ} {s : PebbleGameState n} (h : r₁ ≤ r₂) :
    PebblerStrategy G r₁ s → PebblerStrategy G r₂ s
  | .done hwon => .done hwon
  | @PebblerStrategy.move _ _ _ r' _ u onStay onJump =>
    match r₂, h with
    | _ + 1, hle =>
      .move u (weakenRounds (Nat.le_of_succ_le_succ hle) onStay)
        (weakenRounds (Nat.le_of_succ_le_succ hle) onJump)

/-- Monotonicity in the pebbled set: additional existing pebbles never hurt Pebbler. -/
def weakenPebbles {r : ℕ} {c : Fin n} {P P' : Finset (Fin n)} (hsub : P ⊆ P') :
    PebblerStrategy G r ⟨c, P⟩ → PebblerStrategy G r ⟨c, P'⟩
  | .done hwon => .done (Finset.Subset.trans hwon hsub)
  | .move u onStay onJump =>
    .move u
      (weakenPebbles (Finset.insert_subset_insert u hsub) onStay)
      (weakenPebbles hsub onJump)

/-- Transport a `PebblerStrategy` across equal pebble sets. -/
def castPebbles {r : ℕ} {c : Fin n} {P P' : Finset (Fin n)} (hEq : P = P')
    (σ : PebblerStrategy G r ⟨c, P⟩) : PebblerStrategy G r ⟨c, P'⟩ :=
  hEq ▸ σ

/-- Sequential prefix-aware list-pebbling combinator: Pebbler places pebbles on `L` in order.
If Challenger stays throughout `L`, `onStayAll` wins from `⟨c, P ∪ L.toFinset⟩` in `r₂` rounds;
if Challenger jumps at step `i` onto `L[i]`, `onJumpAt` wins from
`⟨L[i], P ∪ (L.take i).toFinset⟩` in `r₁` rounds. Total rounds: `L.length + max r₁ r₂`. -/
def pebbleListPrefix (G : CompDAG n d) (r₁ r₂ : ℕ) (c : Fin n) :
    ∀ (L : List (Fin n)) (P : Finset (Fin n)),
      PebblerStrategy G r₂ ⟨c, P ∪ L.toFinset⟩ →
      (∀ (i : ℕ) (hi : i < L.length),
        PebblerStrategy G r₁ ⟨L[i], P ∪ (L.take i).toFinset⟩) →
      PebblerStrategy G (L.length + max r₁ r₂) ⟨c, P⟩
  | [], P, onStayAll, _ =>
    have hP : P ∪ ([] : List (Fin n)).toFinset = P := by simp
    weakenRounds (by omega) (castPebbles hP onStayAll)
  | u :: us, P, onStayAll, onJumpAt =>
    have hlen : (u :: us).length + max r₁ r₂ = (us.length + max r₁ r₂) + 1 := by
      simp only [List.length_cons]; omega
    have hJump0 : P ∪ ((u :: us).take 0).toFinset = P := by simp
    have hStayEq : P ∪ (u :: us).toFinset = insert u P ∪ us.toFinset := by
      ext x; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    have hTakeEq : ∀ (i : ℕ),
        P ∪ ((u :: us).take (i + 1)).toFinset = insert u P ∪ (us.take i).toFinset := by
      intro i
      ext x
      simp only [List.take_succ_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    hlen ▸ PebblerStrategy.move u
      (pebbleListPrefix G r₁ r₂ c us (insert u P)
        (castPebbles hStayEq onStayAll)
        (fun i hi =>
          castPebbles (hTakeEq i) (onJumpAt (i + 1) (Nat.succ_lt_succ hi))))
      (weakenRounds (by omega) (castPebbles hJump0 (onJumpAt 0 (Nat.zero_lt_succ _))))

/-- Lift a winning strategy on `G.lowerSubDAG k hk` directly to `G` with zero round overhead. -/
def liftLower {k : ℕ} (G : CompDAG n d) (hk : k ≤ n) {r : ℕ} {u : Fin k} {P : Finset (Fin k)} :
    PebblerStrategy (G.lowerSubDAG k hk) r ⟨u, P⟩ →
      PebblerStrategy G r ⟨BoundedDAG.liftLower hk u, P.image (BoundedDAG.liftLower hk)⟩
  | .done hwon =>
    .done (by
      intro w hw
      have hlt : w.val < k := Nat.lt_trans (G.acyclic _ w hw) u.isLt
      let w' : Fin k := ⟨w.val, hlt⟩
      have hw' : w' ∈ (G.lowerSubDAG k hk).preds u :=
        (G.mem_lowerSubDAG_preds k hk u w').mpr hw
      exact Finset.mem_image.mpr ⟨w', hwon hw', Fin.ext rfl⟩)
  | .move x onStay onJump =>
    have hStep : insert (BoundedDAG.liftLower hk x) (P.image (BoundedDAG.liftLower hk)) =
        (insert x P).image (BoundedDAG.liftLower hk) := (Finset.image_insert _ _ _).symm
    .move (BoundedDAG.liftLower hk x)
      (castPebbles hStep.symm (liftLower G hk onStay))
      (liftLower G hk onJump)

/-- Lift a winning strategy on `G.upperSubDAG k hk` to `G` with an arbitrary base pebble set `P₀`
and leaf continuation `hLeaf` invoked whenever the upper-subgraph strategy reaches a vertex `w`
whose upper-internal predecessors are all pebbled. Total rounds: `r₂ + rLeaf`. -/
def liftUpperWithCont {k : ℕ} (G : CompDAG n d) (hk : k ≤ n) {r₂ rLeaf : ℕ}
    {v : Fin (n - k)} {P₂ : Finset (Fin (n - k))} (P₀ : Finset (Fin n))
    (σ : PebblerStrategy (G.upperSubDAG k hk) r₂ ⟨v, P₂⟩)
    (hLeaf : ∀ (w : Fin (n - k)) (Q₂ : Finset (Fin (n - k))),
      (G.upperSubDAG k hk).preds w ⊆ Q₂ →
      PebblerStrategy G rLeaf
        ⟨BoundedDAG.liftUpper hk w, P₀ ∪ Q₂.image (BoundedDAG.liftUpper hk)⟩) :
    PebblerStrategy G (r₂ + rLeaf)
      ⟨BoundedDAG.liftUpper hk v, P₀ ∪ P₂.image (BoundedDAG.liftUpper hk)⟩ :=
  match σ with
  | .done hwon =>
    weakenRounds (Nat.le_add_left rLeaf _) (hLeaf v P₂ hwon)
  | @PebblerStrategy.move _ _ _ r' _ u onStay onJump =>
    have hStep : insert (BoundedDAG.liftUpper hk u) (P₀ ∪ P₂.image (BoundedDAG.liftUpper hk)) =
        P₀ ∪ (insert u P₂).image (BoundedDAG.liftUpper hk) := by
      rw [Finset.image_insert]
      ext x
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto
    have hr : r' + 1 + rLeaf = (r' + rLeaf) + 1 := by omega
    hr ▸ .move (BoundedDAG.liftUpper hk u)
      (castPebbles hStep.symm (liftUpperWithCont G hk P₀ onStay hLeaf))
      (liftUpperWithCont G hk P₀ onJump hLeaf)

end PebblerStrategy

/-- Executable functional Pebbler strategy selecting a vertex to pebble given the remaining round
count and current `PebbleGameState`. -/
abbrev ExecPebblerStrategy (n : ℕ) := ℕ → PebbleGameState n → Fin n

/-- Exhaustive Boolean verifier checking whether an `ExecPebblerStrategy` wins on `G` within `r`
rounds against every possible sequence of Challenger `stay`/`jump` responses. -/
def checkExecStrategy {n d : ℕ} (G : CompDAG n d) (strat : ExecPebblerStrategy n) :
    ℕ → PebbleGameState n → Bool
  | 0, s => decide (s.isWon G)
  | r + 1, s =>
    if s.isWon G then true
    else
      let u := strat (r + 1) s
      checkExecStrategy G strat r (s.step u .stay) &&
        checkExecStrategy G strat r (s.step u .jump)

/-- Soundness of `checkExecStrategy`: any `true` verification result yields a constructive
`PebblerStrategy G r s`. -/
def pebblerStrategyOfCheck {n d : ℕ} (G : CompDAG n d) (strat : ExecPebblerStrategy n) :
    ∀ (r : ℕ) (s : PebbleGameState n),
      checkExecStrategy G strat r s = true → PebblerStrategy G r s
  | 0, s, h =>
    .done (by simpa [checkExecStrategy] using h)
  | r + 1, s, h =>
    if hw : s.isWon G then
      .done hw
    else
      have h' : checkExecStrategy G strat r (s.step (strat (r + 1) s) .stay) = true ∧
          checkExecStrategy G strat r (s.step (strat (r + 1) s) .jump) = true := by
        simp only [checkExecStrategy, hw, ↓reduceIte, Bool.and_eq_true] at h
        exact h
      .move (strat (r + 1) s)
        (pebblerStrategyOfCheck G strat r _ h'.1)
        (pebblerStrategyOfCheck G strat r _ h'.2)

/-- Lower bound principle (adversarial Challenger): if Challenger always plays `stay`, the pebbled
set gains at most `1` vertex per round; hence any winning strategy from `s` needs at least
`(G.preds s.challenge \ s.pebbled).card` rounds. -/
theorem rounds_ge_missing_preds {n d : ℕ} {G : CompDAG n d} :
    ∀ {r : ℕ} {s : PebbleGameState n},
      PebblerStrategy G r s → (G.preds s.challenge \ s.pebbled).card ≤ r
  | _, s, .done hwon => by
    have hemp : G.preds s.challenge \ s.pebbled = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hwon
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  | r + 1, s, .move u onStay _ => by
    have ih := rounds_ge_missing_preds onStay
    have hsub : G.preds s.challenge \ s.pebbled ⊆
        insert u (G.preds s.challenge \ insert u s.pebbled) := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
      by_cases hxu : x = u
      · exact Or.inl hxu
      · exact Or.inr ⟨hx.1, fun h => h.elim hxu hx.2⟩
    have hcard : (G.preds s.challenge \ s.pebbled).card ≤
        (G.preds s.challenge \ insert u s.pebbled).card + 1 :=
      le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    exact le_trans hcard (Nat.add_le_add_right ih 1)

/-! ## Section 3: Labeled Semantic Pebble Game and Soundness/Completeness -/

/-- State of the labeled Dymond–Tompa pebble game on an `EvalDAG n d Val`:
Challenger disputes `(challenge, claimedVal)` while `labels` stores all conceded vertex values. -/
structure LabeledGameState (n : ℕ) (Val : Type) where
  -- Currently challenged vertex.
  challenge : Fin n
  -- Pebbler's claimed value for `challenge`.
  claimedVal : Val
  -- Partial map recording conceded values for pebbled vertices.
  labels : Fin n → Option Val

namespace LabeledGameState

variable {n d : ℕ} {Val : Type}

/-- Set of vertices carrying conceded values in `s.labels`. -/
def dom (s : LabeledGameState n Val) : Finset (Fin n) :=
  Finset.univ.filter fun u => (s.labels u).isSome

/-- Membership characterization for `LabeledGameState.dom`. -/
@[simp] theorem mem_dom_iff (s : LabeledGameState n Val) (u : Fin n) :
    u ∈ s.dom ↔ (s.labels u).isSome = true := by
  simp [dom]

/-- One-round transition of the labeled game when Pebbler proposes `(u, a)`. -/
def step (s : LabeledGameState n Val) (u : Fin n) (a : Val) :
    ChallengerChoice → LabeledGameState n Val
  | .stay => ⟨s.challenge, s.claimedVal, fun w => if w = u then some a else s.labels w⟩
  | .jump => ⟨u, a, s.labels⟩

/-- Domain update under `.stay`: adds `u` to `s.dom`. -/
theorem dom_step_stay (s : LabeledGameState n Val) (u : Fin n) (a : Val) :
    (s.step u a .stay).dom = insert u s.dom := by
  ext w
  simp only [step, mem_dom_iff, Finset.mem_insert]
  by_cases hwu : w = u
  · subst hwu; simp
  · simp [hwu]

/-- Domain preservation under `.jump`: leaves `s.dom` unchanged. -/
theorem dom_step_jump (s : LabeledGameState n Val) (u : Fin n) (a : Val) :
    (s.step u a .jump).dom = s.dom := rfl

/-- Leaf local verification predicate: all predecessors of `s.challenge` are pebbled and evaluating
`E.localFn` on their conceded labels reproduces `s.claimedVal`. -/
def localCheck (E : EvalDAG n d Val) (s : LabeledGameState n Val) : Prop :=
  ∃ hsub : E.dag.preds s.challenge ⊆ s.dom,
    E.localFn s.challenge
      (fun u hu => (s.labels u).get ((s.mem_dom_iff u).mp (hsub hu))) = s.claimedVal

/-- Executable Boolean version of `localCheck`. -/
def localCheckBool [DecidableEq Val] (E : EvalDAG n d Val) (s : LabeledGameState n Val) : Bool :=
  if hsub : E.dag.preds s.challenge ⊆ s.dom then
    decide (E.localFn s.challenge
      (fun u hu => (s.labels u).get ((s.mem_dom_iff u).mp (hsub hu))) = s.claimedVal)
  else false

/-- `localCheckBool` decides `localCheck`. -/
theorem localCheckBool_eq_true_iff [DecidableEq Val] (E : EvalDAG n d Val)
    (s : LabeledGameState n Val) :
    s.localCheckBool E = true ↔ s.localCheck E := by
  unfold localCheckBool localCheck
  split_ifs with hsub
  · simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨hsub, h⟩, fun ⟨_, h⟩ => h⟩
  · simp only [false_iff]
    rintro ⟨h, _⟩
    exact hsub h

/-- Initial labeled game state: Challenger challenges `(c, y)` with zero pebbles. -/
def init (c : Fin n) (y : Val) : LabeledGameState n Val :=
  ⟨c, y, fun _ => none⟩

/-- The initial state has empty pebbled domain. -/
@[simp] theorem dom_init (c : Fin n) (y : Val) : (init c y).dom = ∅ := by
  ext u; simp [init, dom]

end LabeledGameState

/-- Constructive winning strategy for Pebbler in the labeled Dymond–Tompa game on `E` within `r`
rounds from state `s`. -/
inductive LabeledPebblerStrategy {n d : ℕ} {Val : Type} (E : EvalDAG n d Val) :
    ℕ → LabeledGameState n Val → Type where
  -- Immediate win: local transition check passes at the current challenge.
  | done {r : ℕ} {s : LabeledGameState n Val} (hok : s.localCheck E) :
      LabeledPebblerStrategy E r s
  -- Propose vertex `u` with claimed value `a`, winning against both `stay` and `jump`.
  | move {r : ℕ} {s : LabeledGameState n Val} (u : Fin n) (a : Val)
      (onStay : LabeledPebblerStrategy E r (s.step u a .stay))
      (onJump : LabeledPebblerStrategy E r (s.step u a .jump)) :
      LabeledPebblerStrategy E (r + 1) s

/-- **Soundness invariant:** Challenger maintains a false claim at `s.challenge` while every
conceded label in `s.labels` equals the true `EvalDAG.eval` value; no labeled Pebbler strategy can
win from such a state. -/
theorem labeledPebblerStrategy_sound_inv {n d : ℕ} {Val : Type} (E : EvalDAG n d Val) :
    ∀ {r : ℕ} {s : LabeledGameState n Val},
      LabeledPebblerStrategy E r s →
      (∀ w b, s.labels w = some b → b = E.eval w) →
      s.claimedVal = E.eval s.challenge
  | _, s, .done ⟨hsub, hloc⟩, htruth => by
    rw [← hloc, E.eval_eq s.challenge]
    congr 1
    funext u hu
    exact htruth u _ (Option.some_get ((s.mem_dom_iff u).mp (hsub hu))).symm
  | _, s, .move u a onStay onJump, htruth => by
    by_cases ha : a = E.eval u
    · -- Pebbler told the truth on `u`: Challenger stays and concedes `(u, a)`.
      apply labeledPebblerStrategy_sound_inv E onStay
      intro w b hw
      dsimp only [LabeledGameState.step] at hw
      split_ifs at hw with hwu
      · injection hw with hba
        rw [hwu, ← hba, ha]
      · exact htruth w b hw
    · -- Pebbler lied on `u`: Challenger jumps to `(u, a)`, exposing a contradiction.
      exact absurd (labeledPebblerStrategy_sound_inv E onJump htruth) ha

/-- **Soundness of the Labeled Dymond–Tompa Pebble Game:**
If Pebbler has a winning `r`-round labeled strategy claiming `(c, y)` from zero pebbles, then `y`
equals the exact deterministic evaluation `E.eval c`. -/
theorem labeledPebblerStrategy_sound {n d : ℕ} {Val : Type} (E : EvalDAG n d Val)
    {r : ℕ} {c : Fin n} {y : Val}
    (σ : LabeledPebblerStrategy E r (LabeledGameState.init c y)) :
    y = E.eval c :=
  labeledPebblerStrategy_sound_inv E σ (fun _ _ h => by simp [LabeledGameState.init] at h)

/-- Helper lifting an unlabeled winning strategy `σ` into a truthful `LabeledPebblerStrategy` from
any state whose conceded labels match `E.eval` and whose domain covers `P`. -/
def labeledPebblerStrategyOfUnlabeled {n d : ℕ} {Val : Type} (E : EvalDAG n d Val) :
    ∀ {r : ℕ} {c : Fin n} {P : Finset (Fin n)} (s : LabeledGameState n Val),
      s.challenge = c →
      s.claimedVal = E.eval c →
      P ⊆ s.dom →
      (∀ w b, s.labels w = some b → b = E.eval w) →
      PebblerStrategy E.dag r ⟨c, P⟩ →
      LabeledPebblerStrategy E r s
  | _, c, P, s, hc, hy, hPsub, htruth, .done hwon =>
    have hsub : E.dag.preds s.challenge ⊆ s.dom := by
      rw [hc]; exact Finset.Subset.trans hwon hPsub
    .done ⟨hsub, by
      rw [hy, ← hc, E.eval_eq s.challenge]
      congr 1
      funext u hu
      exact htruth u _ (Option.some_get ((s.mem_dom_iff u).mp (hsub hu))).symm⟩
  | _, c, P, s, hc, hy, hPsub, htruth, .move u onStay onJump =>
    .move u (E.eval u)
      (labeledPebblerStrategyOfUnlabeled E (s.step u (E.eval u) .stay) hc hy
        (by rw [LabeledGameState.dom_step_stay]; exact Finset.insert_subset_insert u hPsub)
        (fun w b hw => by
          dsimp only [LabeledGameState.step] at hw
          split_ifs at hw with hwu
          · injection hw with hba; rw [hwu, ← hba]
          · exact htruth w b hw)
        onStay)
      (labeledPebblerStrategyOfUnlabeled E (s.step u (E.eval u) .jump) rfl rfl hPsub htruth onJump)

/-- **Completeness of the Labeled Dymond–Tompa Pebble Game:**
Every unlabeled `r`-round winning Pebbler strategy on `E.dag` from `⟨c, ∅⟩` induces a labeled
winning strategy proving `E.eval c`. -/
def labeledPebblerStrategy_complete {n d : ℕ} {Val : Type} (E : EvalDAG n d Val)
    {r : ℕ} {c : Fin n} (σ : PebblerStrategy E.dag r ⟨c, ∅⟩) :
    LabeledPebblerStrategy E r (LabeledGameState.init c (E.eval c)) :=
  labeledPebblerStrategyOfUnlabeled E (LabeledGameState.init c (E.eval c)) rfl rfl
    (Finset.empty_subset _) (fun _ _ h => by simp [LabeledGameState.init] at h) σ

/-- **Exact Game-to-Evaluation Equivalence (`pebbleGame_eval_iff_win`):**
Whenever `E.dag` admits an `r`-round unlabeled Pebbler strategy from `c`, Pebbler has an `r`-round
winning labeled strategy claiming `(c, y)` if and only if `y = E.eval c`. -/
theorem pebbleGame_eval_iff_win {n d : ℕ} {Val : Type} (E : EvalDAG n d Val)
    {r : ℕ} {c : Fin n} (hwin : PebblerWinsFrom E.dag r ⟨c, ∅⟩) (y : Val) :
    Nonempty (LabeledPebblerStrategy E r (LabeledGameState.init c y)) ↔ y = E.eval c := by
  constructor
  · rintro ⟨σ⟩
    exact labeledPebblerStrategy_sound E σ
  · rintro rfl
    rcases hwin with ⟨σ⟩
    exact ⟨labeledPebblerStrategy_complete E σ⟩

/-! ## Section 4: Compilation to `CKSAlternatingTMCore.ATM` (`O(r)` Depth) -/

/-- Configuration of the round-level alternating machine playing the labeled Dymond–Tompa game. -/
inductive PebbleATMCfg (n : ℕ) (Val : Type) where
  -- Pebbler's existential turn: accept if `localCheckBool` holds, otherwise choose `(u, a)`.
  | existTurn (s : LabeledGameState n Val)
  -- Challenger's universal turn: branch over `stay` and `jump` on Pebbler's proposal `(u, a)`.
  | univTurn (s : LabeledGameState n Val) (u : Fin n) (a : Val)

/-- Round-level alternating machine (`PNP.CKSAlternatingTMCore.ATM`) executing the labeled
Dymond–Tompa two-player pebble game on `E`. Each game round corresponds to exactly `2` alternating
steps (`existTurn` followed by `univTurn`). -/
noncomputable def pebbleGameATM {n d : ℕ} {Val : Type} [Fintype Val] [DecidableEq Val]
    (E : EvalDAG n d Val) : ATM (PebbleATMCfg n Val) where
  mode
    | .existTurn s => if s.localCheckBool E then .acc else .exist
    | .univTurn _ _ _ => .univ
  next
    | .existTurn s =>
      if s.localCheckBool E then []
      else (Finset.univ : Finset (Fin n × Val)).toList.map fun p =>
        PebbleATMCfg.univTurn s p.1 p.2
    | .univTurn s u a =>
      [.existTurn (s.step u a .stay), .existTurn (s.step u a .jump)]

/-- **Exact Game-to-Alternation Equivalence:**
`pebbleGameATM E` accepts from `.existTurn s` at depth `2 * r` if and only if Pebbler has a winning
`r`-round `LabeledPebblerStrategy` from `s`. -/
theorem pebbleGameATM_eval_iff {n d : ℕ} {Val : Type} [Fintype Val] [DecidableEq Val]
    (E : EvalDAG n d Val) :
    ∀ (r : ℕ) (s : LabeledGameState n Val),
      (pebbleGameATM E).eval (2 * r) (.existTurn s) = true ↔
        Nonempty (LabeledPebblerStrategy E r s)
  | 0, s => by
    rw [Nat.mul_zero, ATM.eval_zero_iff]
    dsimp only [pebbleGameATM]
    split_ifs with hok
    · simp only [true_iff]
      exact ⟨.done ((s.localCheckBool_eq_true_iff E).mp hok)⟩
    · simp only [false_iff]
      rintro ⟨σ⟩
      cases σ with
      | done hloc => exact hok ((s.localCheckBool_eq_true_iff E).mpr hloc)
  | r + 1, s => by
    have h2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [h2]
    by_cases hok : s.localCheckBool E = true
    · have hmode : (pebbleGameATM E).mode (.existTurn s) = .acc := by simp [pebbleGameATM, hok]
      rw [ATM.eval_succ_acc _ hmode]
      simp only [true_iff]
      exact ⟨.done ((s.localCheckBool_eq_true_iff E).mp hok)⟩
    · have hokf : s.localCheckBool E = false := Bool.eq_false_iff.mpr hok
      have hmode : (pebbleGameATM E).mode (.existTurn s) = .exist := by simp [pebbleGameATM, hokf]
      rw [ATM.eval_succ_exist _ hmode]
      constructor
      · rintro ⟨cfg, hmem, hev⟩
        dsimp only [pebbleGameATM] at hmem
        simp only [hokf, Bool.false_eq_true, ↓reduceIte, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and] at hmem
        rcases hmem with ⟨⟨u, a⟩, rfl⟩
        have huniv : (pebbleGameATM E).mode (.univTurn s u a) = .univ := rfl
        rw [ATM.eval_succ_univ (2 * r) huniv] at hev
        have hstay : (pebbleGameATM E).eval (2 * r) (.existTurn (s.step u a .stay)) = true :=
          hev _ (by simp [pebbleGameATM])
        have hjump : (pebbleGameATM E).eval (2 * r) (.existTurn (s.step u a .jump)) = true :=
          hev _ (by simp [pebbleGameATM])
        obtain ⟨σStay⟩ := (pebbleGameATM_eval_iff E r (s.step u a .stay)).mp hstay
        obtain ⟨σJump⟩ := (pebbleGameATM_eval_iff E r (s.step u a .jump)).mp hjump
        exact ⟨.move u a σStay σJump⟩
      · rintro ⟨σ⟩
        cases σ with
        | done hloc => exact absurd ((s.localCheckBool_eq_true_iff E).mpr hloc) hok
        | move u a onStay onJump =>
          refine ⟨.univTurn s u a, ?_, ?_⟩
          · dsimp only [pebbleGameATM]
            simp only [hokf, Bool.false_eq_true, ↓reduceIte, List.mem_map, Finset.mem_toList,
              Finset.mem_univ, true_and]
            exact ⟨(u, a), rfl⟩
          · have huniv : (pebbleGameATM E).mode (.univTurn s u a) = .univ := rfl
            rw [ATM.eval_succ_univ (2 * r) huniv]
            intro cfg hcfg
            simp only [pebbleGameATM, List.mem_cons, List.mem_nil_iff, or_false] at hcfg
            rcases hcfg with rfl | rfl
            · exact (pebbleGameATM_eval_iff E r _).mpr ⟨onStay⟩
            · exact (pebbleGameATM_eval_iff E r _).mpr ⟨onJump⟩

/-- **Alternating Depth-`2 * r` DAG Evaluation Theorem:**
Whenever `E.dag` admits an `r`-round unlabeled Pebbler strategy from `c`, the depth-`2 * r`
alternating game-tree evaluation of `pebbleGameATM E` accepts `(c, y)` if and only if
`y = E.eval c`. -/
theorem pebbleGameATM_eval_iff_dagEval {n d : ℕ} {Val : Type} [Fintype Val] [DecidableEq Val]
    (E : EvalDAG n d Val) {r : ℕ} {c : Fin n} (hwin : PebblerWinsFrom E.dag r ⟨c, ∅⟩) (y : Val) :
    (pebbleGameATM E).eval (2 * r) (.existTurn (LabeledGameState.init c y)) = true ↔
      y = E.eval c :=
  (pebbleGameATM_eval_iff E r (LabeledGameState.init c y)).trans
    (pebbleGame_eval_iff_win E hwin y)

end PNP.DT85DAGPebbleGameCore
