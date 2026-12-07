/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BlackboardProofSpaceCore
import PNP.TreeCPCommunicationCore
import PNP.DeterministicQueryLiftingCore
import PNP.PudlakRealMonotoneCore

/-!
# Real Communication Protocols, Round/DAG Models, & Cutting Planes Space Bridge

This module develops the core communication-complexity foundations for real communication
protocols (Krajíček 1998) and their exact connection to blackboard Cutting Planes proof space
(de Rezende–Nordström–Vinyals, *FOCS 2016*, pp. 295–304; expanded ECCC TR21-006):

1. **Real Communication Protocols (`RealCommProto`):**
   - Formalizes two-party real communication protocols over `ℚ` where at each internal node Alice
     sends `a(x) : ℚ`, Bob sends `b(y) : ℚ`, and a referee branches on `a(x) ≥ b(y)`.
   - Provides exact evaluation, depth, and leaf-count bounds (`leaves_le_two_pow_depth`),
     functorial input/output maps, and an exact semantic/depth-preserving embedding from
     `PNP.TreeCPCommunicationCore.RealProtocol` (`RealProtocol.toRealCommProto`).
2. **Round-Restricted `r`-Round `s`-Parallel Real Communication (`RoundRealProto`):**
   - Formalizes multi-round parallel real communication where each round executes a list of
     real comparisons `List (RealCmp X Y)` simultaneously and branches on the resulting Boolean
     outcome vector.
   - Proves exact flattening `RoundRealProto.toRealCommProto` preserving semantics with
     `depth ≤ P.rounds * P.maxRoundWidth`.
3. **Search Problems (`SearchProb`, `falsifiedClauseSearch`) & DAG-Like Real Protocols
   (`DAGRealProto`):**
   - Formalizes total two-party search problems and DAG-like real communication protocols of size
     `S` and memory width `s`, with sound compilation from both `RealCommProto` and blackboard
     `CPSpaceProof` refutations (`cpSpace_to_dagRealProto`).
4. **Exact Connection to Cutting Planes Blackboard Space (`cpSpace_to_realComm_game`):**
   - Proves `cpProof_to_cpSpaceProof` (every `CPProof` of size `L` lifts to a `CPSpaceProof` of
     length `L`).
   - Proves via binary search over blackboard configurations that every `CPSpaceProof` `π` of
     length `L` and line space `s = cpLineSpace π` over a partitioned formula induces:
     - a `RoundRealProto` solving `falsifiedClauseSearch` in `≤ Nat.clog 2 L` rounds of at most
       `s` parallel real comparisons per round,
     - a `RealCommProto` and `TreeCPCommunicationCore.RealProtocol` of depth `≤ s * Nat.clog 2 L`.
5. **Boolean vs. Real Communication Separation (`detComm_le_realComm`,
   `realComm_strictly_stronger_than_detComm`):**
   - Embeds deterministic Boolean communication (`DetCommProtocol`) into `RealCommProto` with
     identical cost (`detComm_le_realComm`).
   - Proves Equality `eqFn n` has constant real communication depth `≤ 2`, whereas every
     `DetCommProtocol` computing `eqFn n` requires communication cost `≥ n`.

## References

- Jan Krajíček (1998), *Interpolation by a game*, Mathematical Logic Quarterly 44(4):450–458.
- Susanna F. de Rezende, Jakob Nordström, and Marc Vinyals (2016), *How limited interaction
  hinders real communication (and what it means for proof and circuit complexity)*, 57th IEEE
  FOCS, pp. 295–304, `doi:10.1109/FOCS.2016.40` (expanded ECCC TR21-006).
- Nicola Galesi, Pavel Pudlák, and Neil Thapen (2017), *The space complexity of cutting planes
  refutations*, Theory of Computing 13(19):1–27.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RealCommunicationAndDAGProtocolCore

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.BoundedDepthFregeAndInterpolation (CPLineq CPStep CPProof cpRun cpStepsValid
  clauseToCPLineq clauseToCPLineq_sound)
open PNP.BlackboardProofSpaceCore (CPSpaceStep CPSpaceProof cpSpaceRun cpSpaceTrace cpSpaceValid
  cpTraceLineSpace cpLineSpace distinctCount cpSpaceStep_sound cpSpace_sound
  cpSpaceRun_append cpSpaceValid_append cpSpaceRun_mem_trace mem_cpSpaceTrace_append)
open PNP.TreeCPCommunicationCore (RealProtocol alicePartSum bobPartSum cpLineq_lhs_split)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost HasRelCCCost
  MonoRectPartition detComm_to_rectPartition detComm_to_rectPartition_size)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)

/-! ## Section 1: Real Communication Protocols (`RealCommProto`) over `ℚ` -/

/-- A single two-party real comparison `a(x) ≥ b(y)` over `ℚ` (Krajíček 1998). -/
structure RealCmp (X Y : Type) where
  -- Alice's rational message `a(x)`.
  alice : X → ℚ
  -- Bob's rational message `b(y)`.
  bob : Y → ℚ

/-- Evaluate a single `RealCmp` on `(x, y)`, returning `true` iff `alice x ≥ bob y`. -/
def RealCmp.eval {X Y : Type} (q : RealCmp X Y) (x : X) (y : Y) : Bool :=
  decide (q.bob y ≤ q.alice x)

/-- Two-party real communication protocol tree over `ℚ` emitting outputs in `Ans`:
at each internal node Alice sends `a(x) : ℚ`, Bob sends `b(y) : ℚ`, and a referee compares
`a(x) ≥ b(y)` to branch to `tGe` (if `b(y) ≤ a(x)`) or `tLt` (otherwise). -/
inductive RealCommProto (X Y Ans : Type) where
  | leaf (out : Ans)
  | cmp (a : X → ℚ) (b : Y → ℚ) (tLt tGe : RealCommProto X Y Ans)

/-- Execute a `RealCommProto` on `(x, y)`. -/
def RealCommProto.eval {X Y Ans : Type} : RealCommProto X Y Ans → X → Y → Ans
  | .leaf out, _, _ => out
  | .cmp a b tLt tGe, x, y => if b y ≤ a x then tGe.eval x y else tLt.eval x y

/-- Worst-case comparison depth of a `RealCommProto`. -/
def RealCommProto.depth {X Y Ans : Type} : RealCommProto X Y Ans → Nat
  | .leaf _ => 0
  | .cmp _ _ tLt tGe => max tLt.depth tGe.depth + 1

/-- Total number of leaves in a `RealCommProto`. -/
def RealCommProto.leaves {X Y Ans : Type} : RealCommProto X Y Ans → Nat
  | .leaf _ => 1
  | .cmp _ _ tLt tGe => tLt.leaves + tGe.leaves

/-- Every `RealCommProto` has at least one leaf. -/
theorem RealCommProto.leaves_pos {X Y Ans : Type} :
    ∀ P : RealCommProto X Y Ans, 1 ≤ P.leaves
  | .leaf _ => Nat.le_refl 1
  | .cmp _ _ tLt _ => by
      have h := tLt.leaves_pos
      dsimp only [RealCommProto.leaves]
      omega

/-- Every `RealCommProto` of depth `d` has at most `2 ^ d` leaves. -/
theorem RealCommProto.leaves_le_two_pow_depth {X Y Ans : Type} :
    ∀ P : RealCommProto X Y Ans, P.leaves ≤ 2 ^ P.depth
  | .leaf _ => Nat.le_refl 1
  | .cmp _ _ tLt tGe => by
      have hL := tLt.leaves_le_two_pow_depth
      have hR := tGe.leaves_le_two_pow_depth
      have h1 : 2 ^ tLt.depth ≤ 2 ^ max tLt.depth tGe.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have h2 : 2 ^ tGe.depth ≤ 2 ^ max tLt.depth tGe.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      dsimp only [RealCommProto.leaves, RealCommProto.depth]
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- Predicate asserting that `P` computes two-party function `F : X → Y → Ans`. -/
def RealCommProto.ComputesFn {X Y Ans : Type} (P : RealCommProto X Y Ans)
    (F : X → Y → Ans) : Prop :=
  ∀ x y, P.eval x y = F x y

/-- Predicate asserting that `P` solves two-party search relation `R : X → Y → Ans → Prop`. -/
def RealCommProto.SolvesRel {X Y Ans : Type} (P : RealCommProto X Y Ans)
    (R : X → Y → Ans → Prop) : Prop :=
  ∀ x y, R x y (P.eval x y)

/-- Two-party function `F` admits a `RealCommProto` of depth at most `d`. -/
def HasRealCommDepth {X Y Ans : Type} (F : X → Y → Ans) (d : Nat) : Prop :=
  ∃ P : RealCommProto X Y Ans, P.depth ≤ d ∧ P.ComputesFn F

/-- Two-party search relation `R` admits a `RealCommProto` of depth at most `d`. -/
def HasRelRealCommDepth {X Y Ans : Type} (R : X → Y → Ans → Prop) (d : Nat) : Prop :=
  ∃ P : RealCommProto X Y Ans, P.depth ≤ d ∧ P.SolvesRel R

/-- Contravariant input pullback along `(fX, fY)` for a `RealCommProto`. -/
def RealCommProto.mapInputs {X X' Y Y' Ans : Type} (fX : X' → X) (fY : Y' → Y) :
    RealCommProto X Y Ans → RealCommProto X' Y' Ans
  | .leaf out => .leaf out
  | .cmp a b tLt tGe =>
      .cmp (fun x' => a (fX x')) (fun y' => b (fY y'))
        (tLt.mapInputs fX fY) (tGe.mapInputs fX fY)

/-- `mapInputs` preserves evaluation. -/
theorem RealCommProto.mapInputs_eval {X X' Y Y' Ans : Type} (fX : X' → X) (fY : Y' → Y)
    (P : RealCommProto X Y Ans) (x' : X') (y' : Y') :
    (P.mapInputs fX fY).eval x' y' = P.eval (fX x') (fY y') := by
  induction P with
  | leaf _ => rfl
  | cmp a b tLt tGe ihL ihG =>
      dsimp only [mapInputs, eval]
      by_cases h : b (fY y') ≤ a (fX x') <;> simp [h, ihL, ihG]

/-- `mapInputs` preserves depth identically. -/
theorem RealCommProto.mapInputs_depth {X X' Y Y' Ans : Type} (fX : X' → X) (fY : Y' → Y)
    (P : RealCommProto X Y Ans) :
    (P.mapInputs fX fY).depth = P.depth := by
  induction P with
  | leaf _ => rfl
  | cmp _ _ _ _ ihL ihG => simp [mapInputs, depth, ihL, ihG]

/-- Covariant output post-composition for a `RealCommProto`. -/
def RealCommProto.mapAns {X Y Ans Ans' : Type} (h : Ans → Ans') :
    RealCommProto X Y Ans → RealCommProto X Y Ans'
  | .leaf out => .leaf (h out)
  | .cmp a b tLt tGe => .cmp a b (tLt.mapAns h) (tGe.mapAns h)

/-- `mapAns` preserves evaluation. -/
theorem RealCommProto.mapAns_eval {X Y Ans Ans' : Type} (h : Ans → Ans')
    (P : RealCommProto X Y Ans) (x : X) (y : Y) :
    (P.mapAns h).eval x y = h (P.eval x y) := by
  induction P with
  | leaf _ => rfl
  | cmp a b tLt tGe ihL ihG =>
      dsimp only [mapAns, eval]
      by_cases hc : b y ≤ a x <;> simp [hc, ihL, ihG]

/-- `mapAns` preserves depth identically. -/
theorem RealCommProto.mapAns_depth {X Y Ans Ans' : Type} (h : Ans → Ans')
    (P : RealCommProto X Y Ans) :
    (P.mapAns h).depth = P.depth := by
  induction P with
  | leaf _ => rfl
  | cmp _ _ _ _ ihL ihG => simp [mapAns, depth, ihL, ihG]

/-- Embed an integer-threshold `TreeCPCommunicationCore.RealProtocol` (`f x + g y ≥ θ`) into
`RealCommProto` over `ℚ` via `a x = (f x : ℚ)` and `b y = (θ - g y : ℚ)`. -/
def realProtocolToRealCommProto {X Y Ans : Type} :
    RealProtocol X Y Ans → RealCommProto X Y Ans
  | .leaf out => .leaf out
  | .query f g θ tF tT =>
      .cmp (fun x => (f x : ℚ)) (fun y => ((θ - g y : Int) : ℚ))
        (realProtocolToRealCommProto tF) (realProtocolToRealCommProto tT)

/-- Exact semantic agreement of `realProtocolToRealCommProto`. -/
theorem realProtocolToRealCommProto_eval {X Y Ans : Type}
    (P : RealProtocol X Y Ans) (x : X) (y : Y) :
    (realProtocolToRealCommProto P).eval x y = P.eval x y := by
  induction P with
  | leaf _ => rfl
  | query f g θ tF tT ihF ihT =>
      dsimp only [realProtocolToRealCommProto, RealCommProto.eval, RealProtocol.eval]
      have hiff : (((θ - g y : Int) : ℚ) ≤ (f x : ℚ)) ↔ (f x + g y ≥ θ) := by
        rw [Int.cast_le]
        omega
      by_cases h : f x + g y ≥ θ
      · have hq : ((θ - g y : Int) : ℚ) ≤ (f x : ℚ) := hiff.mpr h
        simp only [h, hq, ↓reduceIte, ihT]
      · have hnq : ¬(((θ - g y : Int) : ℚ) ≤ (f x : ℚ)) := fun hq => h (hiff.mp hq)
        simp only [h, hnq, ↓reduceIte, ihF]

/-- `realProtocolToRealCommProto` preserves depth identically. -/
theorem realProtocolToRealCommProto_depth {X Y Ans : Type}
    (P : RealProtocol X Y Ans) :
    (realProtocolToRealCommProto P).depth = P.depth := by
  induction P with
  | leaf _ => rfl
  | query _ _ _ _ _ ihF ihT =>
      simp [realProtocolToRealCommProto, RealCommProto.depth, RealProtocol.depth, ihF, ihT]

/-- `realProtocolToRealCommProto` preserves leaf count identically. -/
theorem realProtocolToRealCommProto_leaves {X Y Ans : Type}
    (P : RealProtocol X Y Ans) :
    (realProtocolToRealCommProto P).leaves = P.leaves := by
  induction P with
  | leaf _ => rfl
  | query _ _ _ _ _ ihF ihT =>
      simp [realProtocolToRealCommProto, RealCommProto.leaves, RealProtocol.leaves, ihF, ihT]

/-! ## Section 2: Round-Restricted `r`-Round `s`-Parallel Real Communication (`RoundRealProto`) -/

/-- Complete list of all `2 ^ k` Boolean lists of length `k`. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBoolLists k).map (false :: ·) ++ (allBoolLists k).map (true :: ·)

/-- Every Boolean list of length `k` belongs to `allBoolLists k`. -/
theorem mem_allBoolLists {k : Nat} :
    ∀ bs : List Bool, bs.length = k → bs ∈ allBoolLists k := by
  induction k with
  | zero =>
      intro bs hlen
      cases bs with
      | nil => exact List.mem_cons_self
      | cons _ _ => simp at hlen
  | succ k ih =>
      intro bs hlen
      cases bs with
      | nil => simp at hlen
      | cons b rest =>
          dsimp only [allBoolLists]
          have hrest : rest ∈ allBoolLists k := ih rest (by simpa using hlen)
          cases b
          · exact List.mem_append_left _ (List.mem_map.mpr ⟨rest, hrest, rfl⟩)
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨rest, hrest, rfl⟩)

/-- Helper: `foldl max` dominates the initial accumulator. -/
private theorem init_le_foldl_max_nat {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat), init ≤ xs.foldl (fun acc x => max acc (f x)) init
  | [], init => Nat.le_refl init
  | x :: xs, init =>
      Nat.le_trans (Nat.le_max_left init (f x)) (init_le_foldl_max_nat f xs (max init (f x)))

/-- Helper: every element's value is dominated by `foldl max`. -/
private theorem mem_le_foldl_max_nat {α : Type} (f : α → Nat) :
    ∀ {xs : List α} {x : α}, x ∈ xs → ∀ init : Nat,
      f x ≤ xs.foldl (fun acc y => max acc (f y)) init
  | [], _, h, _ => by cases h
  | y :: ys, x, h, init => by
      dsimp only [List.foldl]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right init (f x))
          (init_le_foldl_max_nat f ys (max init (f x)))
      · exact mem_le_foldl_max_nat f hmem (max init (f y))

/-- Helper: if `init ≤ B` and `∀ x ∈ xs, f x ≤ B`, then `foldl max ≤ B`. -/
private theorem foldl_max_nat_le {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init B : Nat), init ≤ B → (∀ x ∈ xs, f x ≤ B) →
      xs.foldl (fun acc x => max acc (f x)) init ≤ B
  | [], _init, _, hi, _ => hi
  | x :: xs, init, B, hi, hall =>
      foldl_max_nat_le f xs (max init (f x)) B
        (Nat.max_le.mpr ⟨hi, hall x List.mem_cons_self⟩)
        (fun y hy => hall y (List.mem_cons_of_mem x hy))

/-- Round-restricted parallel real communication protocol (`RoundRealProto`):
at each internal round, Alice and Bob simultaneously perform a list `queries` of real
comparisons and branch adaptively on the resulting Boolean outcome vector. -/
inductive RoundRealProto (X Y Ans : Type) where
  | leaf (out : Ans)
  | round (queries : List (RealCmp X Y)) (next : List Bool → RoundRealProto X Y Ans)

/-- Execute a `RoundRealProto` on `(x, y)`. -/
def RoundRealProto.eval {X Y Ans : Type} : RoundRealProto X Y Ans → X → Y → Ans
  | .leaf out, _, _ => out
  | .round qs next, x, y => (next (qs.map fun q => q.eval x y)).eval x y

/-- Worst-case number of interaction rounds of a `RoundRealProto`. -/
def RoundRealProto.rounds {X Y Ans : Type} : RoundRealProto X Y Ans → Nat
  | .leaf _ => 0
  | .round qs next =>
      ((allBoolLists qs.length).foldl (fun acc bs => max acc (next bs).rounds) 0) + 1

/-- Maximum number of parallel real comparisons performed in any single round of a
`RoundRealProto`. -/
def RoundRealProto.maxRoundWidth {X Y Ans : Type} : RoundRealProto X Y Ans → Nat
  | .leaf _ => 0
  | .round qs next =>
      (allBoolLists qs.length).foldl (fun acc bs => max acc (next bs).maxRoundWidth) qs.length

/-- Predicate asserting that a `RoundRealProto` solves search relation `R`. -/
def RoundRealProto.SolvesRel {X Y Ans : Type} (P : RoundRealProto X Y Ans)
    (R : X → Y → Ans → Prop) : Prop :=
  ∀ x y, R x y (P.eval x y)

/-- Predicate asserting that a `RoundRealProto` computes function `F`. -/
def RoundRealProto.ComputesFn {X Y Ans : Type} (P : RoundRealProto X Y Ans)
    (F : X → Y → Ans) : Prop :=
  ∀ x y, P.eval x y = F x y

/-- Flatten a batch of parallel real comparisons `qs` into a sequential `RealCommProto` subtree. -/
def flattenRealBatch {X Y Ans : Type} :
    List (RealCmp X Y) → List Bool → (List Bool → RealCommProto X Y Ans) → RealCommProto X Y Ans
  | [], acc, cont => cont acc.reverse
  | q :: qs, acc, cont =>
      .cmp q.alice q.bob
        (flattenRealBatch qs (false :: acc) cont)
        (flattenRealBatch qs (true :: acc) cont)

private theorem flattenRealBatch_eval {X Y Ans : Type} :
    ∀ (qs : List (RealCmp X Y)) (acc : List Bool) (cont : List Bool → RealCommProto X Y Ans)
      (x : X) (y : Y),
      (flattenRealBatch qs acc cont).eval x y =
        (cont (acc.reverse ++ qs.map fun q => q.eval x y)).eval x y
  | [], acc, cont, x, y => by simp [flattenRealBatch]
  | q :: qs, acc, cont, x, y => by
      dsimp only [flattenRealBatch, RealCommProto.eval]
      by_cases h : q.bob y ≤ q.alice x
      · have hq : q.eval x y = true := decide_eq_true h
        simp only [h, ↓reduceIte, flattenRealBatch_eval, List.reverse_cons, List.append_assoc,
          List.singleton_append, List.map_cons, hq]
      · have hq : q.eval x y = false := decide_eq_false h
        simp only [h, ↓reduceIte, flattenRealBatch_eval, List.reverse_cons, List.append_assoc,
          List.singleton_append, List.map_cons, hq]

private theorem flattenRealBatch_depth_le {X Y Ans : Type} :
    ∀ (qs : List (RealCmp X Y)) (acc : List Bool) (cont : List Bool → RealCommProto X Y Ans)
      (B : Nat),
      (∀ bs ∈ allBoolLists qs.length, (cont (acc.reverse ++ bs)).depth ≤ B) →
      (flattenRealBatch qs acc cont).depth ≤ qs.length + B
  | [], acc, cont, B, hB => by
      have hnil := hB [] List.mem_cons_self
      simpa [flattenRealBatch] using hnil
  | q :: qs, acc, cont, B, hB => by
      dsimp only [flattenRealBatch, RealCommProto.depth]
      have hF : (flattenRealBatch qs (false :: acc) cont).depth ≤ qs.length + B := by
        apply flattenRealBatch_depth_le
        intro bs hbs
        have hmem : false :: bs ∈ allBoolLists (qs.length + 1) :=
          List.mem_append_left _ (List.mem_map.mpr ⟨bs, hbs, rfl⟩)
        simpa [List.reverse_cons, List.append_assoc] using hB (false :: bs) hmem
      have hT : (flattenRealBatch qs (true :: acc) cont).depth ≤ qs.length + B := by
        apply flattenRealBatch_depth_le
        intro bs hbs
        have hmem : true :: bs ∈ allBoolLists (qs.length + 1) :=
          List.mem_append_right _ (List.mem_map.mpr ⟨bs, hbs, rfl⟩)
        simpa [List.reverse_cons, List.append_assoc] using hB (true :: bs) hmem
      have hmax : max (flattenRealBatch qs (false :: acc) cont).depth
          (flattenRealBatch qs (true :: acc) cont).depth ≤ qs.length + B := Nat.max_le.mpr ⟨hF, hT⟩
      simp only [List.length_cons]
      omega

/-- Compile any `r`-round `s`-parallel `RoundRealProto` into a sequential `RealCommProto`. -/
def RoundRealProto.toRealCommProto {X Y Ans : Type} :
    RoundRealProto X Y Ans → RealCommProto X Y Ans
  | .leaf out => .leaf out
  | .round qs next => flattenRealBatch qs [] fun bs => (next bs).toRealCommProto

/-- Exact semantic agreement of `RoundRealProto.toRealCommProto`. -/
theorem RoundRealProto.toRealCommProto_eval {X Y Ans : Type}
    (P : RoundRealProto X Y Ans) (x : X) (y : Y) :
    P.toRealCommProto.eval x y = P.eval x y := by
  induction P with
  | leaf _ => rfl
  | round qs next ih =>
      dsimp only [toRealCommProto, eval]
      rw [flattenRealBatch_eval]
      simp only [List.reverse_nil, List.nil_append]
      exact ih (qs.map fun q => q.eval x y)

/-- Depth bound for flattening a `RoundRealProto`: `depth ≤ rounds * maxRoundWidth`. -/
theorem RoundRealProto.toRealCommProto_depth_le {X Y Ans : Type}
    (P : RoundRealProto X Y Ans) :
    P.toRealCommProto.depth ≤ P.rounds * P.maxRoundWidth := by
  induction P with
  | leaf _ => simp [toRealCommProto, RealCommProto.depth, rounds, maxRoundWidth]
  | round qs next ih =>
      dsimp only [toRealCommProto, rounds, maxRoundWidth]
      let rSub := (allBoolLists qs.length).foldl (fun acc bs => max acc (next bs).rounds) 0
      let wAll := (allBoolLists qs.length).foldl
        (fun acc bs => max acc (next bs).maxRoundWidth) qs.length
      have hqs_le : qs.length ≤ wAll :=
        init_le_foldl_max_nat (fun bs => (next bs).maxRoundWidth) (allBoolLists qs.length) qs.length
      have hsub : ∀ bs ∈ allBoolLists qs.length,
          (next bs).toRealCommProto.depth ≤ rSub * wAll := by
        intro bs hbs
        have hr : (next bs).rounds ≤ rSub :=
          mem_le_foldl_max_nat (fun bs => (next bs).rounds) hbs 0
        have hw : (next bs).maxRoundWidth ≤ wAll :=
          mem_le_foldl_max_nat (fun bs => (next bs).maxRoundWidth) hbs qs.length
        exact Nat.le_trans (ih bs) (Nat.mul_le_mul hr hw)
      have hflat := flattenRealBatch_depth_le qs [] (fun bs => (next bs).toRealCommProto)
        (rSub * wAll) (by simpa using hsub)
      have hmul : (rSub + 1) * wAll = rSub * wAll + wAll := by
        rw [Nat.add_mul, Nat.one_mul]
      change (flattenRealBatch qs [] fun bs => (next bs).toRealCommProto).depth ≤ (rSub + 1) * wAll
      omega

/-! ## Section 3: Search Problems (`SearchProb`) & DAG-Like Real Protocols (`DAGRealProto`) -/

/-- A total two-party search problem `S` over `X × Y` with solution type `Ans`. -/
structure SearchProb (X Y Ans : Type) where
  -- Validity predicate for candidate solution `a` on input pair `(x, y)`.
  Valid : X → Y → Ans → Prop
  -- Every input pair admits at least one valid solution.
  total : ∀ x y, ∃ a, Valid x y a

/-- Falsified-clause search problem `FalsifiedClause(cnf)` for an unsatisfiable `cnf : CNF n`
under any Alice/Bob variable partition `(isAlice, encA, encB)`. -/
def falsifiedClauseSearch {n : Nat} {X Y : Type} (cnf : CNF n) (hunsat : cnf.Unsatisfiable)
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n) :
    SearchProb X Y (Clause n) where
  Valid x y c :=
    c ∈ cnf ∧ c.eval (fun v => if isAlice v then encA x v else encB y v) = false
  total x y := by
    let a : Assignment n := fun v => if isAlice v then encA x v else encB y v
    have hf : cnf.eval a = false := hunsat a
    by_contra hnone
    have hall : ∀ c ∈ cnf, c.eval a = true := by
      intro c hc
      cases hev : c.eval a with
      | true => rfl
      | false => exact False.elim (hnone ⟨c, hc, hev⟩)
    have ht : cnf.eval a = true := (CNF.eval_eq_true_iff cnf a).mpr hall
    rw [ht] at hf
    cases hf

/-- A single node in a DAG-like real communication protocol (`DAGRealProto`), storing a list of
at most `width` real comparisons `cmps` defining its threshold state `violated`
(`∃ q ∈ cmps, q.eval x y = false`, i.e., falsification of a conjunction of real inequalities). -/
inductive DAGRealNode (X Y Ans : Type) where
  | leaf (cmps : List (RealCmp X Y)) (out : Ans)
  | branch (cmps : List (RealCmp X Y)) (left right : Nat)

/-- The list of real comparisons stored at a `DAGRealNode`. -/
def DAGRealNode.cmps {X Y Ans : Type} : DAGRealNode X Y Ans → List (RealCmp X Y)
  | .leaf cs _ => cs
  | .branch cs _ _ => cs

/-- State predicate of a `DAGRealNode`: active on `(x, y)` iff at least one stored real
comparison is falsified (`q.eval x y = false`). -/
def DAGRealNode.active {X Y Ans : Type} (nd : DAGRealNode X Y Ans) (x : X) (y : Y) : Prop :=
  ∃ q ∈ nd.cmps, q.eval x y = false

/-- A DAG-like real communication protocol of size `nodes.length` and memory width
`max_u |u.cmps|` for a two-party search problem. Nodes are topologically ordered (`left, right < i`). -/
structure DAGRealProto (X Y Ans : Type) where
  -- Topologically ordered DAG nodes.
  nodes : List (DAGRealNode X Y Ans)
  -- Index of the designated root node.
  root : Nat
  -- Root index lies in bounds.
  root_lt : root < nodes.length
  -- Acyclicity: every internal branch points strictly downward in index order.
  acyclic : ∀ (i : Nat) (hi : i < nodes.length),
    match nodes[i]'hi with
    | .leaf _ _ => True
    | .branch _ l r => l < i ∧ r < i

/-- Size (number of DAG nodes) of a `DAGRealProto`. -/
def DAGRealProto.size {X Y Ans : Type} (D : DAGRealProto X Y Ans) : Nat :=
  D.nodes.length

/-- Memory width (maximum number of real comparisons stored at any single DAG node). -/
def DAGRealProto.width {X Y Ans : Type} (D : DAGRealProto X Y Ans) : Nat :=
  D.nodes.foldl (fun acc nd => max acc nd.cmps.length) 0

/-- Soundness predicate for a `DAGRealProto` solving search relation `R : X → Y → Ans → Prop`:
1. The root node is active on every `(x, y)`.
2. At every `.leaf _ out`, whenever node `i` is active on `(x, y)`, `R x y out` holds.
3. At every internal `.branch _ l r`, whenever node `i` is active on `(x, y)`, at least one of
   children `l` or `r` is active on `(x, y)`. -/
def DAGRealProto.SolvesRel {X Y Ans : Type} (D : DAGRealProto X Y Ans)
    (R : X → Y → Ans → Prop) : Prop :=
  (∀ x y, (D.nodes[D.root]'D.root_lt).active x y) ∧
  (∀ (i : Nat) (hi : i < D.nodes.length) (cs : List (RealCmp X Y)) (out : Ans)
      (x : X) (y : Y),
    D.nodes[i]'hi = .leaf cs out →
    (D.nodes[i]'hi).active x y → R x y out) ∧
  (∀ (i : Nat) (hi : i < D.nodes.length) (cs : List (RealCmp X Y)) (l r : Nat)
      (hl : l < D.nodes.length) (hr : r < D.nodes.length) (x : X) (y : Y),
    D.nodes[i]'hi = .branch cs l r →
    (D.nodes[i]'hi).active x y →
    (D.nodes[l]'hl).active x y ∨ (D.nodes[r]'hr).active x y)

/-- Every sound `DAGRealProto` witnesses totality of `R` by descending its acyclic DAG. -/
theorem DAGRealProto.solves_witness {X Y Ans : Type} (D : DAGRealProto X Y Ans)
    {R : X → Y → Ans → Prop} (hsol : D.SolvesRel R) (x : X) (y : Y) :
    ∃ out : Ans, R x y out := by
  have hdesc : ∀ (i : Nat) (hi : i < D.nodes.length),
      (D.nodes[i]'hi).active x y → ∃ out : Ans, R x y out := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
        intro hi hact
        cases hnd : D.nodes[i]'hi with
        | leaf cs out =>
            exact ⟨out, hsol.2.1 i hi cs out x y hnd hact⟩
        | branch cs l r =>
            have hlr : l < i ∧ r < i := by
              have ha := D.acyclic i hi
              rw [hnd] at ha
              exact ha
            have hl : l < D.nodes.length := Nat.lt_trans hlr.1 hi
            have hr : r < D.nodes.length := Nat.lt_trans hlr.2 hi
            rcases hsol.2.2 i hi cs l r hl hr x y hnd hact with hL | hR
            · exact ih l hlr.1 hl hL
            · exact ih r hlr.2 hr hR
  exact hdesc D.root D.root_lt (hsol.1 x y)

/-- Soundness predicate for a `DAGRealProto` solving a `SearchProb`. -/
def DAGRealProto.Solves {X Y Ans : Type} (D : DAGRealProto X Y Ans)
    (S : SearchProb X Y Ans) : Prop :=
  D.SolvesRel S.Valid

/-- Helper: compile a single `CPLineq n` into a `RealCmp X Y` under partition
`(isAlice, encA, encB)`. -/
def cpLineqToRealCmp {n : Nat} {X Y : Type} (isAlice : Fin n → Bool)
    (encA : X → Assignment n) (encB : Y → Assignment n) (l : CPLineq n) : RealCmp X Y where
  alice x := (alicePartSum isAlice l (encA x) : ℚ)
  bob y := ((l.rhs - bobPartSum isAlice l (encB y) : Int) : ℚ)

/-- Exact semantic agreement between `cpLineqToRealCmp` and `CPLineq.eval` on the combined
assignment `fun v => if isAlice v then encA x v else encB y v`. -/
theorem cpLineqToRealCmp_eval {n : Nat} {X Y : Type} (isAlice : Fin n → Bool)
    (encA : X → Assignment n) (encB : Y → Assignment n) (l : CPLineq n) (x : X) (y : Y) :
    (cpLineqToRealCmp isAlice encA encB l).eval x y =
      l.eval (fun v => if isAlice v then encA x v else encB y v) := by
  dsimp only [cpLineqToRealCmp, RealCmp.eval, CPLineq.eval]
  have hsp := cpLineq_lhs_split isAlice l (encA x) (encB y)
  dsimp only at hsp
  rw [hsp]
  have hiff : (((l.rhs - bobPartSum isAlice l (encB y) : Int) : ℚ) ≤
      (alicePartSum isAlice l (encA x) : ℚ)) ↔
      (l.rhs ≤ alicePartSum isAlice l (encA x) + bobPartSum isAlice l (encB y)) := by
    rw [Int.cast_le]
    omega
  by_cases h : l.rhs ≤ alicePartSum isAlice l (encA x) + bobPartSum isAlice l (encB y)
  · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
  · rw [decide_eq_false (fun hq => h (hiff.mp hq)), decide_eq_false h]

/-! ## Section 4: Exact Connection to Cutting Planes Blackboard Space (`cpSpace_to_realComm_game`) -/

/-- Convert a single `CPStep` to a non-erasing `CPSpaceStep`. -/
def cpStepToSpaceStep {n : Nat} : CPStep n → CPSpaceStep n
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomClause c => .axiomClause c
  | .add i j => .add i j
  | .scale k i => .scale k i
  | .div d i => .div d i

private theorem cpStepToSpaceStep_next {n : Nat} (cfg : List (CPLineq n)) (s : CPStep n) :
    (cpStepToSpaceStep s).next cfg = cfg ++ [s.ineq cfg] := by
  cases s <;> rfl

private theorem cpStepToSpaceStep_valid {n : Nat} (cnf : CNF n) (cfg : List (CPLineq n))
    (s : CPStep n) :
    (cpStepToSpaceStep s).isValid cnf cfg = s.isValid cnf cfg := by
  cases s <;> rfl

private theorem cpSpaceRun_map_cpStep {n : Nat} (cfg : List (CPLineq n)) (ss : List (CPStep n)) :
    cpSpaceRun cfg (ss.map cpStepToSpaceStep) = cpRun cfg ss := by
  induction ss generalizing cfg with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.map_cons, cpSpaceRun, cpRun, cpStepToSpaceStep_next, ih]

private theorem cpSpaceValid_map_cpStep {n : Nat} (cnf : CNF n) (cfg : List (CPLineq n))
    (ss : List (CPStep n)) :
    cpSpaceValid cnf cfg (ss.map cpStepToSpaceStep) = cpStepsValid cnf cfg ss := by
  induction ss generalizing cfg with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.map_cons, cpSpaceValid, cpStepsValid, cpStepToSpaceStep_valid,
        cpStepToSpaceStep_next, ih]

/-- Compile any DAG `CPProof cnf` of size `L` into a non-erasing blackboard `CPSpaceProof cnf`
of exact step count `L` (100% choice-free `[propext, Quot.sound]`). -/
def cpProof_to_cpSpaceProof {n : Nat} {cnf : CNF n} (π : CPProof cnf) :
    { ρ : CPSpaceProof cnf // ρ.steps.length = π.size } := by
  have hlen : (cpRun [] π.steps).length = π.steps.length := by
    rw [PNP.BoundedDepthFregeAndInterpolation.cpRun_length, List.length_nil, Nat.zero_add]
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (cpRun [] π.steps).length := by omega
  refine ⟨{
    steps := π.steps.map cpStepToSpaceStep
    valid := by rw [cpSpaceValid_map_cpStep]; exact π.valid
    derives_contra := by
      rw [cpSpaceRun_map_cpStep]
      refine ⟨(cpRun [] π.steps).getD (π.steps.length - 1) (.zero n), ?_, π.last_contra⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt }, List.length_map _⟩

/-- Soundness of a single `CPSpaceStep` under a falsified-line transition: if every line in `cfg`
is true under `a`, `s` is valid, and some line in `s.next cfg` is false under `a`, then `s` MUST
be `.axiomClause c` with `c ∈ cnf` and `c.eval a = false`. -/
theorem cpSpaceStep_falsified_clause {n : Nat} {cnf : CNF n} {cfg : List (CPLineq n)}
    {s : CPSpaceStep n} (hs : s.isValid cnf cfg = true) {a : Assignment n}
    (hcfg : ∀ l ∈ cfg, l.eval a = true)
    (hbad : ∃ l ∈ s.next cfg, l.eval a = false) :
    ∃ c : Clause n, s = .axiomClause c ∧ c ∈ cnf ∧ c.eval a = false := by
  obtain ⟨l, hlmem, hlfalse⟩ := hbad
  cases s with
  | axiomNonneg v =>
      rcases List.mem_append.mp hlmem with h1 | h2
      · rw [hcfg l h1] at hlfalse; cases hlfalse
      · simp only [List.mem_singleton] at h2; subst h2
        have ht : (⟨fun w => if w == v then (1 : Int) else 0, 0⟩ : CPLineq n).eval a = true := by
          have := PNP.TreeCPCommunicationCore.axiomNonneg_eval_true v a
          simpa using this
        rw [ht] at hlfalse; cases hlfalse
  | axiomUpper v =>
      rcases List.mem_append.mp hlmem with h1 | h2
      · rw [hcfg l h1] at hlfalse; cases hlfalse
      · simp only [List.mem_singleton] at h2; subst h2
        have ht : (⟨fun w => if w == v then (-1 : Int) else 0, -1⟩ : CPLineq n).eval a = true := by
          have := PNP.TreeCPCommunicationCore.axiomUpper_eval_true v a
          simpa using this
        rw [ht] at hlfalse; cases hlfalse
  | axiomClause c =>
      have hc : c ∈ cnf := of_decide_eq_true hs
      rcases List.mem_append.mp hlmem with h1 | h2
      · rw [hcfg l h1] at hlfalse; cases hlfalse
      · simp only [List.mem_singleton] at h2; subst h2
        refine ⟨c, rfl, hc, ?_⟩
        cases hcev : c.eval a with
        | false => rfl
        | true =>
            have ht := clauseToCPLineq_sound c a hcev
            rw [ht] at hlfalse; cases hlfalse
  | add i j =>
      simp only [CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases List.mem_append.mp hlmem with h1 | h2
      · rw [hcfg l h1] at hlfalse; cases hlfalse
      · simp only [List.mem_singleton] at h2; subst h2
        have hi : (cfg.getD i (.zero n)).eval a = true := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.1, Option.getD_some]
          exact hcfg _ (List.getElem_mem hs.1)
        have hj : (cfg.getD j (.zero n)).eval a = true := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.2, Option.getD_some]
          exact hcfg _ (List.getElem_mem hs.2)
        have ht := CPLineq.add_sound hi hj
        rw [ht] at hlfalse; cases hlfalse
  | scale k i =>
      simp only [CPSpaceStep.isValid, decide_eq_true_eq] at hs
      rcases List.mem_append.mp hlmem with h1 | h2
      · rw [hcfg l h1] at hlfalse; cases hlfalse
      · simp only [List.mem_singleton] at h2; subst h2
        have hi : (cfg.getD i (.zero n)).eval a = true := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
          exact hcfg _ (List.getElem_mem hs)
        have ht := CPLineq.scale_sound k hi
        rw [ht] at hlfalse; cases hlfalse
  | div d i =>
      simp only [CPSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hs
      rcases List.mem_append.mp hlmem with h1 | h2
      · rw [hcfg l h1] at hlfalse; cases hlfalse
      · simp only [List.mem_singleton] at h2; subst h2
        have hi : (cfg.getD i (.zero n)).eval a = true := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.1.1, Option.getD_some]
          exact hcfg _ (List.getElem_mem hs.1.1)
        have ht := CPLineq.div_sound hs.1.2 hs.2 hi
        rw [ht] at hlfalse; cases hlfalse
  | erase keep =>
      simp only [CPSpaceStep.isValid, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hs
      have hmem := PNP.BlackboardProofSpaceCore.mem_map_getD_of_lt hs.2 hlmem
      rw [hcfg l hmem] at hlfalse; cases hlfalse

/-- Configuration reached after executing the first `t` steps of `ss` from `[]`. -/
def cpConfigAt {n : Nat} (ss : List (CPSpaceStep n)) (t : Nat) : List (CPLineq n) :=
  cpSpaceRun [] (ss.take t)

/-- `cpConfigAt ss 0 = []`. -/
@[simp] theorem cpConfigAt_zero {n : Nat} (ss : List (CPSpaceStep n)) :
    cpConfigAt ss 0 = [] := rfl

/-- `cpConfigAt ss ss.length = cpSpaceRun [] ss`. -/
@[simp] theorem cpConfigAt_length {n : Nat} (ss : List (CPSpaceStep n)) :
    cpConfigAt ss ss.length = cpSpaceRun [] ss := by
  simp [cpConfigAt]

/-- One-step recurrence for `cpConfigAt`: for `t < ss.length`,
`cpConfigAt ss (t + 1) = (ss[t]).next (cpConfigAt ss t)`. -/
theorem cpConfigAt_succ {n : Nat} (ss : List (CPSpaceStep n)) {t : Nat} (ht : t < ss.length) :
    cpConfigAt ss (t + 1) = (ss[t]'ht).next (cpConfigAt ss t) := by
  dsimp only [cpConfigAt]
  rw [List.take_succ_eq_append_getElem ht, cpSpaceRun_append]
  rfl

/-- Validity of step `ss[t]` at configuration `cpConfigAt ss t`. -/
theorem cpConfigAt_step_valid {n : Nat} {cnf : CNF n} {ss : List (CPSpaceStep n)}
    (hv : cpSpaceValid cnf [] ss = true) {t : Nat} (ht : t < ss.length) :
    (ss[t]'ht).isValid cnf (cpConfigAt ss t) = true := by
  have hsplit : ss = ss.take t ++ ss[t]'ht :: ss.drop (t + 1) := by
    have h1 := (List.take_append_drop t ss).symm
    have h2 : ss.drop t = ss[t]'ht :: ss.drop (t + 1) := List.drop_eq_getElem_cons ht
    rw [h2] at h1
    exact h1
  rw [hsplit, cpSpaceValid_append, Bool.and_eq_true] at hv
  have hrest := hv.2
  simp only [cpSpaceValid, Bool.and_eq_true] at hrest
  exact hrest.1

/-- Every intermediate configuration `cpConfigAt ss t` belongs to `cpSpaceTrace [] ss`. -/
theorem cpConfigAt_mem_trace {n : Nat} (ss : List (CPSpaceStep n)) (t : Nat) :
    cpConfigAt ss t ∈ cpSpaceTrace [] ss := by
  have hsplit : ss = ss.take t ++ ss.drop t := (List.take_append_drop t ss).symm
  have hmem : cpSpaceRun [] (ss.take t) ∈ cpSpaceTrace [] (ss.take t) :=
    cpSpaceRun_mem_trace [] (ss.take t)
  have hsub : ∀ (cfg : List (CPLineq n)) (s₁ s₂ : List (CPSpaceStep n)) (m : List (CPLineq n)),
      m ∈ cpSpaceTrace cfg s₁ → m ∈ cpSpaceTrace cfg (s₁ ++ s₂) := by
    intro cfg s₁ s₂ m hm
    induction s₁ generalizing cfg with
    | nil =>
        simp only [cpSpaceTrace, List.mem_cons, List.not_mem_nil, or_false] at hm
        subst hm
        cases s₂ with
        | nil => exact List.mem_cons_self
        | cons _ _ => exact List.mem_cons_self
    | cons s rest ih =>
        simp only [List.cons_append, cpSpaceTrace, List.mem_cons] at hm ⊢
        rcases hm with rfl | htl
        · exact Or.inl rfl
        · exact Or.inr (ih (s.next cfg) htl)
  have h2 := hsub [] (ss.take t) (ss.drop t) (cpConfigAt ss t) hmem
  rwa [← hsplit] at h2

/-- Every intermediate configuration `cpConfigAt π.steps t` has `distinctCount ≤ cpLineSpace π`. -/
theorem distinctCount_cpConfigAt_le {n : Nat} {cnf : CNF n} (π : CPSpaceProof cnf) (t : Nat) :
    distinctCount (cpConfigAt π.steps t) ≤ cpLineSpace π := by
  dsimp only [cpLineSpace, cpTraceLineSpace]
  exact mem_le_foldl_max_nat distinctCount (cpConfigAt_mem_trace π.steps t) 0

/-- Every `CPSpaceProof` has positive length (`1 ≤ π.steps.length`). -/
theorem cpSpaceProof_length_pos {n : Nat} {cnf : CNF n} (π : CPSpaceProof cnf) :
    1 ≤ π.steps.length := by
  by_contra h0
  have heq : π.steps = [] := List.eq_nil_of_length_eq_zero (by omega)
  obtain ⟨l, hl, _⟩ := π.derives_contra
  rw [heq] at hl
  cases hl

/-- Every `CPSpaceProof` has positive line space (`1 ≤ cpLineSpace π`). -/
theorem cpLineSpace_pos {n : Nat} {cnf : CNF n} (π : CPSpaceProof cnf) :
    1 ≤ cpLineSpace π := by
  obtain ⟨l, hl, _⟩ := π.derives_contra
  have hmem : l ∈ PNP.DAGResolutionWidthSize.dedupLits (cpConfigAt π.steps π.steps.length) := by
    rw [cpConfigAt_length]
    exact PNP.DAGResolutionWidthSize.mem_dedupLits.mpr hl
  have hpos : 1 ≤ distinctCount (cpConfigAt π.steps π.steps.length) :=
    List.length_pos_of_mem hmem
  exact Nat.le_trans hpos (distinctCount_cpConfigAt_le π π.steps.length)

/-- Extract the clause carried by an `.axiomClause` step, or `[]` otherwise. -/
private def stepClauseOrEmpty {n : Nat} : CPSpaceStep n → Clause n
  | .axiomClause c => c
  | _ => []

/-- Deduplicated list of inequalities in configuration `cpConfigAt ss t`. -/
private def dedupConfigAt {n : Nat} (ss : List (CPSpaceStep n)) (t : Nat) : List (CPLineq n) :=
  PNP.DAGResolutionWidthSize.dedupLits (cpConfigAt ss t)

private theorem dedupConfigAt_len_le {n : Nat} {cnf : CNF n} (π : CPSpaceProof cnf) (t : Nat) :
    (dedupConfigAt π.steps t).length ≤ cpLineSpace π :=
  distinctCount_cpConfigAt_le π t

private theorem dedupConfigAt_all_iff {n : Nat} (ss : List (CPSpaceStep n)) (t : Nat)
    (a : Assignment n) :
    (∀ l ∈ dedupConfigAt ss t, l.eval a = true) ↔ (∀ l ∈ cpConfigAt ss t, l.eval a = true) := by
  constructor
  · intro h l hl
    exact h l (PNP.DAGResolutionWidthSize.mem_dedupLits.mpr hl)
  · intro h l hl
    exact h l (PNP.DAGResolutionWidthSize.mem_dedupLits.mp hl)

/-- Safe binary-search `RoundRealProto` over blackboard configurations `[lo, hi]` with round fuel
`k` (`hi - lo ≤ 2 ^ k`). -/
private def cpBinSearchRound {n : Nat} {X Y : Type}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (ss : List (CPSpaceStep n)) :
    (k : Nat) → (lo hi : Nat) → RoundRealProto X Y (Clause n)
  | 0, lo, _ =>
      .leaf (match ss[lo]? with | some s => stepClauseOrEmpty s | none => [])
  | k + 1, lo, hi =>
      if hi ≤ lo + 1 then
        .leaf (match ss[lo]? with | some s => stepClauseOrEmpty s | none => [])
      else
        let mid := (lo + hi) / 2
        let qs := (dedupConfigAt ss mid).map (cpLineqToRealCmp isAlice encA encB)
        .round qs fun bs =>
          if bs.all id then
            cpBinSearchRound isAlice encA encB ss k mid hi
          else
            cpBinSearchRound isAlice encA encB ss k lo mid

private theorem cpBinSearchRound_rounds_le {n : Nat} {X Y : Type}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (ss : List (CPSpaceStep n)) :
    ∀ (k lo hi : Nat), (cpBinSearchRound isAlice encA encB ss k lo hi).rounds ≤ k
  | 0, _, _ => Nat.le_refl 0
  | k + 1, lo, hi => by
      dsimp only [cpBinSearchRound]
      split
      · exact Nat.zero_le _
      · dsimp only [RoundRealProto.rounds]
        apply Nat.succ_le_succ
        apply foldl_max_nat_le _ _ 0 k (Nat.zero_le k)
        intro bs _
        split
        · exact cpBinSearchRound_rounds_le isAlice encA encB ss k _ hi
        · exact cpBinSearchRound_rounds_le isAlice encA encB ss k lo _

private theorem cpBinSearchRound_width_le {n : Nat} {X Y : Type} {cnf : CNF n}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (π : CPSpaceProof cnf) :
    ∀ (k lo hi : Nat),
      (cpBinSearchRound isAlice encA encB π.steps k lo hi).maxRoundWidth ≤ cpLineSpace π
  | 0, _, _ => Nat.zero_le _
  | k + 1, lo, hi => by
      dsimp only [cpBinSearchRound]
      split
      · exact Nat.zero_le _
      · dsimp only [RoundRealProto.maxRoundWidth]
        have hlen : ((dedupConfigAt π.steps ((lo + hi) / 2)).map
            (cpLineqToRealCmp isAlice encA encB)).length ≤ cpLineSpace π := by
          rw [List.length_map]
          exact dedupConfigAt_len_le π _
        apply foldl_max_nat_le _ _ _ (cpLineSpace π) hlen
        intro bs _
        split
        · exact cpBinSearchRound_width_le isAlice encA encB π k _ hi
        · exact cpBinSearchRound_width_le isAlice encA encB π k lo _

private theorem cpBinSearchRound_solves {n : Nat} {X Y : Type} {cnf : CNF n}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (π : CPSpaceProof cnf) :
    ∀ (k lo hi : Nat) (x : X) (y : Y),
      let a : Assignment n := fun v => if isAlice v then encA x v else encB y v
      lo < hi → hi ≤ π.steps.length → hi - lo ≤ 2 ^ k →
      (∀ l ∈ cpConfigAt π.steps lo, l.eval a = true) →
      (∃ l ∈ cpConfigAt π.steps hi, l.eval a = false) →
      let c := (cpBinSearchRound isAlice encA encB π.steps k lo hi).eval x y
      c ∈ cnf ∧ c.eval a = false
  | 0, lo, hi, x, y, hlt, hhi, hpow, hloT, hhiF => by
      dsimp only [cpBinSearchRound, RoundRealProto.eval]
      have hhi_eq : hi = lo + 1 := by simp only [Nat.pow_zero] at hpow; omega
      have hlo_lt : lo < π.steps.length := by omega
      rw [List.getElem?_eq_getElem hlo_lt]
      rw [hhi_eq, cpConfigAt_succ π.steps hlo_lt] at hhiF
      obtain ⟨c, hseq, hcmem, hcfalse⟩ :=
        cpSpaceStep_falsified_clause (cpConfigAt_step_valid π.valid hlo_lt) hloT hhiF
      rw [hseq]
      exact ⟨hcmem, hcfalse⟩
  | k + 1, lo, hi, x, y, hlt, hhi, hpow, hloT, hhiF => by
      dsimp only [cpBinSearchRound]
      by_cases hbase : hi ≤ lo + 1
      · simp only [hbase, ↓reduceIte, RoundRealProto.eval]
        have hhi_eq : hi = lo + 1 := by omega
        have hlo_lt : lo < π.steps.length := by omega
        rw [List.getElem?_eq_getElem hlo_lt]
        rw [hhi_eq, cpConfigAt_succ π.steps hlo_lt] at hhiF
        obtain ⟨c, hseq, hcmem, hcfalse⟩ :=
          cpSpaceStep_falsified_clause (cpConfigAt_step_valid π.valid hlo_lt) hloT hhiF
        rw [hseq]
        exact ⟨hcmem, hcfalse⟩
      · simp only [hbase, ↓reduceIte, RoundRealProto.eval]
        let mid := (lo + hi) / 2
        let a : Assignment n := fun v => if isAlice v then encA x v else encB y v
        have hmid_lo : lo < mid := by omega
        have hmid_hi : mid < hi := by omega
        have hpow_split : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
        have hsub1 : mid - lo ≤ 2 ^ k := by omega
        have hsub2 : hi - mid ≤ 2 ^ k := by omega
        let bs := ((dedupConfigAt π.steps mid).map (cpLineqToRealCmp isAlice encA encB)).map
          fun q => q.eval x y
        have hbs_all : bs.all id = true ↔ ∀ l ∈ cpConfigAt π.steps mid, l.eval a = true := by
          rw [← dedupConfigAt_all_iff π.steps mid a]
          dsimp only [bs]
          rw [List.all_eq_true]
          constructor
          · intro hall l hl
            have hmem : (cpLineqToRealCmp isAlice encA encB l).eval x y ∈
                ((dedupConfigAt π.steps mid).map (cpLineqToRealCmp isAlice encA encB)).map
                  fun q => q.eval x y :=
              List.mem_map.mpr ⟨cpLineqToRealCmp isAlice encA encB l,
                List.mem_map.mpr ⟨l, hl, rfl⟩, rfl⟩
            have htrue : (cpLineqToRealCmp isAlice encA encB l).eval x y = true := hall _ hmem
            rwa [cpLineqToRealCmp_eval] at htrue
          · intro hall b hb
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
            obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
            rw [cpLineqToRealCmp_eval]
            exact hall l hl
        by_cases hmidT : bs.all id = true
        · have hite : (if bs.all id = true then
              cpBinSearchRound isAlice encA encB π.steps k mid hi
            else cpBinSearchRound isAlice encA encB π.steps k lo mid) =
              cpBinSearchRound isAlice encA encB π.steps k mid hi := by simp [hmidT]
          change (if bs.all id = true then
              cpBinSearchRound isAlice encA encB π.steps k mid hi
            else cpBinSearchRound isAlice encA encB π.steps k lo mid).eval x y ∈ cnf ∧ _
          rw [hite]
          exact cpBinSearchRound_solves isAlice encA encB π k mid hi x y
            hmid_hi hhi hsub2 (hbs_all.mp hmidT) hhiF
        · have hite : (if bs.all id = true then
              cpBinSearchRound isAlice encA encB π.steps k mid hi
            else cpBinSearchRound isAlice encA encB π.steps k lo mid) =
              cpBinSearchRound isAlice encA encB π.steps k lo mid := by simp [hmidT]
          change (if bs.all id = true then
              cpBinSearchRound isAlice encA encB π.steps k mid hi
            else cpBinSearchRound isAlice encA encB π.steps k lo mid).eval x y ∈ cnf ∧ _
          rw [hite]
          have hmidF : ∃ l ∈ cpConfigAt π.steps mid, l.eval a = false := by
            by_contra hnone
            apply hmidT
            refine hbs_all.mpr fun l hl => ?_
            cases hev : l.eval a with
            | true => rfl
            | false => exact False.elim (hnone ⟨l, hl, hev⟩)
          exact cpBinSearchRound_solves isAlice encA encB π k lo mid x y
            hmid_lo (by omega) hsub1 hloT hmidF

/-- Helper: test conjunction of a list of `CPLineq n` in `TreeCPCommunicationCore.RealProtocol`. -/
private def testIneqsRealProto {n : Nat} {X Y Ans : Type}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (tFalse tTrue : RealProtocol X Y Ans) : List (CPLineq n) → RealProtocol X Y Ans
  | [] => tTrue
  | l :: ls =>
      .query (fun x => alicePartSum isAlice l (encA x))
        (fun y => bobPartSum isAlice l (encB y)) l.rhs
        tFalse (testIneqsRealProto isAlice encA encB tFalse tTrue ls)

private theorem testIneqsRealProto_depth_le {n : Nat} {X Y Ans : Type}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (tFalse tTrue : RealProtocol X Y Ans) :
    ∀ ls : List (CPLineq n),
      (testIneqsRealProto isAlice encA encB tFalse tTrue ls).depth ≤
        ls.length + max tFalse.depth tTrue.depth
  | [] => by simp [testIneqsRealProto]
  | l :: ls => by
      dsimp only [testIneqsRealProto, RealProtocol.depth]
      have ih := testIneqsRealProto_depth_le isAlice encA encB tFalse tTrue ls
      have h1 : tFalse.depth ≤ ls.length + max tFalse.depth tTrue.depth :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ _)
      have hmax := Nat.max_le.mpr ⟨h1, ih⟩
      simp only [List.length_cons]
      omega

private theorem testIneqsRealProto_eval {n : Nat} {X Y Ans : Type}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (tFalse tTrue : RealProtocol X Y Ans) (x : X) (y : Y) :
    ∀ ls : List (CPLineq n),
      let a : Assignment n := fun v => if isAlice v then encA x v else encB y v
      (testIneqsRealProto isAlice encA encB tFalse tTrue ls).eval x y =
        if ls.all (fun l => l.eval a) then tTrue.eval x y else tFalse.eval x y
  | [] => by simp [testIneqsRealProto]
  | l :: ls => by
      dsimp only [testIneqsRealProto, RealProtocol.eval]
      have hsp := cpLineq_lhs_split isAlice l (encA x) (encB y)
      dsimp only at hsp
      have hev_iff : (alicePartSum isAlice l (encA x) + bobPartSum isAlice l (encB y) ≥ l.rhs) ↔
          l.eval (fun v => if isAlice v then encA x v else encB y v) = true := by
        dsimp only [CPLineq.eval]
        rw [hsp, decide_eq_true_eq]
      by_cases h : alicePartSum isAlice l (encA x) + bobPartSum isAlice l (encB y) ≥ l.rhs
      · have hlT : l.eval (fun v => if isAlice v then encA x v else encB y v) = true :=
          hev_iff.mp h
        simp only [h, ↓reduceIte, List.all_cons, hlT, Bool.true_and]
        exact testIneqsRealProto_eval isAlice encA encB tFalse tTrue x y ls
      · have hlF : l.eval (fun v => if isAlice v then encA x v else encB y v) = false := by
          cases hv : l.eval (fun v => if isAlice v then encA x v else encB y v) with
          | false => rfl
          | true => exact False.elim (h (hev_iff.mpr hv))
        simp only [h, ↓reduceIte, List.all_cons, hlF, Bool.false_and, Bool.false_eq_true]

/-- Direct binary-search `TreeCPCommunicationCore.RealProtocol` extraction from `CPSpaceProof`. -/
private def cpBinSearchRealProto {n : Nat} {X Y : Type}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (ss : List (CPSpaceStep n)) :
    (k : Nat) → (lo hi : Nat) → RealProtocol X Y (Clause n)
  | 0, lo, _ =>
      .leaf (match ss[lo]? with | some s => stepClauseOrEmpty s | none => [])
  | k + 1, lo, hi =>
      if hi ≤ lo + 1 then
        .leaf (match ss[lo]? with | some s => stepClauseOrEmpty s | none => [])
      else
        let mid := (lo + hi) / 2
        testIneqsRealProto isAlice encA encB
          (cpBinSearchRealProto isAlice encA encB ss k lo mid)
          (cpBinSearchRealProto isAlice encA encB ss k mid hi)
          (dedupConfigAt ss mid)

private theorem cpBinSearchRealProto_depth_le {n : Nat} {X Y : Type} {cnf : CNF n}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (π : CPSpaceProof cnf) :
    ∀ (k lo hi : Nat),
      (cpBinSearchRealProto isAlice encA encB π.steps k lo hi).depth ≤ cpLineSpace π * k
  | 0, _, _ => by simp [cpBinSearchRealProto, RealProtocol.depth]
  | k + 1, lo, hi => by
      dsimp only [cpBinSearchRealProto]
      split
      · exact Nat.zero_le _
      · have h1 := testIneqsRealProto_depth_le isAlice encA encB
          (cpBinSearchRealProto isAlice encA encB π.steps k lo ((lo + hi) / 2))
          (cpBinSearchRealProto isAlice encA encB π.steps k ((lo + hi) / 2) hi)
          (dedupConfigAt π.steps ((lo + hi) / 2))
        have hL := cpBinSearchRealProto_depth_le isAlice encA encB π k lo ((lo + hi) / 2)
        have hR := cpBinSearchRealProto_depth_le isAlice encA encB π k ((lo + hi) / 2) hi
        have hlen := dedupConfigAt_len_le π ((lo + hi) / 2)
        have hmax : max _ _ ≤ cpLineSpace π * k := Nat.max_le.mpr ⟨hL, hR⟩
        have hmul : cpLineSpace π * (k + 1) = cpLineSpace π + cpLineSpace π * k := by
          rw [Nat.mul_succ, Nat.add_comm]
        omega

private theorem cpBinSearchRealProto_solves {n : Nat} {X Y : Type} {cnf : CNF n}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (π : CPSpaceProof cnf) :
    ∀ (k lo hi : Nat) (x : X) (y : Y),
      let a : Assignment n := fun v => if isAlice v then encA x v else encB y v
      lo < hi → hi ≤ π.steps.length → hi - lo ≤ 2 ^ k →
      (∀ l ∈ cpConfigAt π.steps lo, l.eval a = true) →
      (∃ l ∈ cpConfigAt π.steps hi, l.eval a = false) →
      let c := (cpBinSearchRealProto isAlice encA encB π.steps k lo hi).eval x y
      c ∈ cnf ∧ c.eval a = false
  | 0, lo, hi, x, y, hlt, hhi, hpow, hloT, hhiF => by
      dsimp only [cpBinSearchRealProto, RealProtocol.eval]
      have hhi_eq : hi = lo + 1 := by simp only [Nat.pow_zero] at hpow; omega
      have hlo_lt : lo < π.steps.length := by omega
      rw [List.getElem?_eq_getElem hlo_lt]
      rw [hhi_eq, cpConfigAt_succ π.steps hlo_lt] at hhiF
      obtain ⟨c, hseq, hcmem, hcfalse⟩ :=
        cpSpaceStep_falsified_clause (cpConfigAt_step_valid π.valid hlo_lt) hloT hhiF
      rw [hseq]
      exact ⟨hcmem, hcfalse⟩
  | k + 1, lo, hi, x, y, hlt, hhi, hpow, hloT, hhiF => by
      dsimp only [cpBinSearchRealProto]
      by_cases hbase : hi ≤ lo + 1
      · simp only [hbase, ↓reduceIte, RealProtocol.eval]
        have hhi_eq : hi = lo + 1 := by omega
        have hlo_lt : lo < π.steps.length := by omega
        rw [List.getElem?_eq_getElem hlo_lt]
        rw [hhi_eq, cpConfigAt_succ π.steps hlo_lt] at hhiF
        obtain ⟨c, hseq, hcmem, hcfalse⟩ :=
          cpSpaceStep_falsified_clause (cpConfigAt_step_valid π.valid hlo_lt) hloT hhiF
        rw [hseq]
        exact ⟨hcmem, hcfalse⟩
      · simp only [hbase, ↓reduceIte]
        rw [testIneqsRealProto_eval]
        let mid := (lo + hi) / 2
        let a : Assignment n := fun v => if isAlice v then encA x v else encB y v
        have hmid_lo : lo < mid := by omega
        have hmid_hi : mid < hi := by omega
        have hpow_split : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
        have hsub1 : mid - lo ≤ 2 ^ k := by omega
        have hsub2 : hi - mid ≤ 2 ^ k := by omega
        by_cases hall : (dedupConfigAt π.steps mid).all (fun l => l.eval a) = true
        · have hite : (if (dedupConfigAt π.steps mid).all (fun l => l.eval a) = true then
              (cpBinSearchRealProto isAlice encA encB π.steps k mid hi).eval x y
            else (cpBinSearchRealProto isAlice encA encB π.steps k lo mid).eval x y) =
              (cpBinSearchRealProto isAlice encA encB π.steps k mid hi).eval x y := by simp [hall]
          change (if (dedupConfigAt π.steps mid).all (fun l => l.eval a) = true then
              (cpBinSearchRealProto isAlice encA encB π.steps k mid hi).eval x y
            else (cpBinSearchRealProto isAlice encA encB π.steps k lo mid).eval x y) ∈ cnf ∧ _
          rw [hite]
          have hmidT : ∀ l ∈ cpConfigAt π.steps mid, l.eval a = true :=
            (dedupConfigAt_all_iff π.steps mid a).mp (List.all_eq_true.mp hall)
          exact cpBinSearchRealProto_solves isAlice encA encB π k mid hi x y
            hmid_hi hhi hsub2 hmidT hhiF
        · have hite : (if (dedupConfigAt π.steps mid).all (fun l => l.eval a) = true then
              (cpBinSearchRealProto isAlice encA encB π.steps k mid hi).eval x y
            else (cpBinSearchRealProto isAlice encA encB π.steps k lo mid).eval x y) =
              (cpBinSearchRealProto isAlice encA encB π.steps k lo mid).eval x y := by simp [hall]
          change (if (dedupConfigAt π.steps mid).all (fun l => l.eval a) = true then
              (cpBinSearchRealProto isAlice encA encB π.steps k mid hi).eval x y
            else (cpBinSearchRealProto isAlice encA encB π.steps k lo mid).eval x y) ∈ cnf ∧ _
          rw [hite]
          have hmidF : ∃ l ∈ cpConfigAt π.steps mid, l.eval a = false := by
            by_contra hnone
            apply hall
            apply List.all_eq_true.mpr
            intro l hl
            have hl' := PNP.DAGResolutionWidthSize.mem_dedupLits.mp hl
            cases hev : l.eval a with
            | true => rfl
            | false => exact False.elim (hnone ⟨l, hl', hev⟩)
          exact cpBinSearchRealProto_solves isAlice encA encB π k lo mid x y
            hmid_lo (by omega) hsub1 hloT hmidF

/-- **Cutting Planes Blackboard Space to Real-Communication Game (`cpSpace_to_realComm_game`,
dRNV 2016 Theorem 1 / binary-search extraction, 100% choice-free `[propext, Quot.sound]`):**
Every blackboard Cutting Planes refutation `π : CPSpaceProof cnf` of length `L = π.steps.length`
and line space `s = cpLineSpace π` over any Alice/Bob variable partition `(isAlice, encA, encB)`
induces:
1. A `RoundRealProto` solving `FalsifiedClause(cnf)` in `≤ Nat.clog 2 L` rounds with at most
   `s` parallel real comparisons per round;
2. A `RealCommProto` over `ℚ` solving `FalsifiedClause(cnf)` of depth `≤ s * Nat.clog 2 L`;
3. An integer-threshold `TreeCPCommunicationCore.RealProtocol` solving `FalsifiedClause(cnf)`
   of depth `≤ s * Nat.clog 2 L`. -/
theorem cpSpace_to_realComm_game {n : Nat} {X Y : Type} {cnf : CNF n}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (π : CPSpaceProof cnf) :
    let R : X → Y → Clause n → Prop := fun x y c =>
      c ∈ cnf ∧ c.eval (fun v => if isAlice v then encA x v else encB y v) = false
    (∃ P : RoundRealProto X Y (Clause n),
      P.rounds ≤ Nat.clog 2 π.steps.length ∧
      P.maxRoundWidth ≤ cpLineSpace π ∧
      P.SolvesRel R) ∧
    (∃ Q : RealCommProto X Y (Clause n),
      Q.depth ≤ cpLineSpace π * Nat.clog 2 π.steps.length ∧
      Q.SolvesRel R) ∧
    (∃ T : RealProtocol X Y (Clause n),
      T.depth ≤ cpLineSpace π * Nat.clog 2 π.steps.length ∧
      ∀ x y, R x y (T.eval x y)) := by
  intro R
  have hLpos : 1 ≤ π.steps.length := cpSpaceProof_length_pos π
  have hpow : π.steps.length - 0 ≤ 2 ^ Nat.clog 2 π.steps.length := by
    rw [Nat.sub_zero]
    exact Nat.le_pow_clog (by decide : 1 < 2) π.steps.length
  have hcontraF : ∀ x y,
      ∃ l ∈ cpConfigAt π.steps π.steps.length,
        l.eval (fun v => if isAlice v then encA x v else encB y v) = false := by
    intro x y
    obtain ⟨l, hlmem, hlcontra⟩ := π.derives_contra
    refine ⟨l, by rwa [cpConfigAt_length], ?_⟩
    exact PNP.BoundedDepthFregeAndInterpolation.CPLineq.isContradiction_unsat hlcontra _
  let Pr := cpBinSearchRound isAlice encA encB π.steps (Nat.clog 2 π.steps.length) 0 π.steps.length
  have hPr_r : Pr.rounds ≤ Nat.clog 2 π.steps.length :=
    cpBinSearchRound_rounds_le isAlice encA encB π.steps _ 0 π.steps.length
  have hPr_w : Pr.maxRoundWidth ≤ cpLineSpace π :=
    cpBinSearchRound_width_le isAlice encA encB π _ 0 π.steps.length
  have hPr_s : Pr.SolvesRel R := fun x y =>
    cpBinSearchRound_solves isAlice encA encB π (Nat.clog 2 π.steps.length) 0 π.steps.length x y
      (by omega) (Nat.le_refl _) hpow (fun _ h => by cases h) (hcontraF x y)
  let Tr := cpBinSearchRealProto isAlice encA encB π.steps (Nat.clog 2 π.steps.length) 0
    π.steps.length
  have hTr_d : Tr.depth ≤ cpLineSpace π * Nat.clog 2 π.steps.length :=
    cpBinSearchRealProto_depth_le isAlice encA encB π _ 0 π.steps.length
  have hTr_s : ∀ x y, R x y (Tr.eval x y) := fun x y =>
    cpBinSearchRealProto_solves isAlice encA encB π (Nat.clog 2 π.steps.length) 0 π.steps.length x y
      (by omega) (Nat.le_refl _) hpow (fun _ h => by cases h) (hcontraF x y)
  refine ⟨⟨Pr, hPr_r, hPr_w, hPr_s⟩, ?_, ⟨Tr, hTr_d, hTr_s⟩⟩
  refine ⟨realProtocolToRealCommProto Tr,
    by rw [realProtocolToRealCommProto_depth]; exact hTr_d, fun x y => ?_⟩
  rw [realProtocolToRealCommProto_eval]
  exact hTr_s x y

/-- Build a linear-chain `DAGRealProto` directly from a `CPSpaceProof cnf` of length `L` and
line space `s`: each blackboard step `t` adds at most 2 nodes (an optional falsified-clause leaf
and the configuration node `𝕄_{t+1}`), giving size `2 * L + 1` and memory width `≤ s`. -/
private def buildCPDAGNodes {n : Nat} {X Y : Type}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (ss : List (CPSpaceStep n)) : Nat → List (DAGRealNode X Y (Clause n))
  | 0 => [.leaf [] []]
  | t + 1 =>
      let prev := buildCPDAGNodes isAlice encA encB ss t
      let cmps := (dedupConfigAt ss (t + 1)).map (cpLineqToRealCmp isAlice encA encB)
      let clauseLeaf : DAGRealNode X Y (Clause n) :=
        match ss[t]? with
        | some (.axiomClause c) =>
            .leaf [cpLineqToRealCmp isAlice encA encB (clauseToCPLineq c)] c
        | _ => .leaf [] []
      let cfgNode : DAGRealNode X Y (Clause n) :=
        .branch cmps (2 * t) (2 * t + 1)
      prev ++ [clauseLeaf, cfgNode]

private theorem buildCPDAGNodes_length {n : Nat} {X Y : Type}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (ss : List (CPSpaceStep n)) :
    ∀ t : Nat, (buildCPDAGNodes isAlice encA encB ss t).length = 2 * t + 1
  | 0 => rfl
  | t + 1 => by
      dsimp only [buildCPDAGNodes]
      rw [List.length_append, buildCPDAGNodes_length _ _ _ _ t]
      simp only [List.length_cons, List.length_nil]
      omega

private theorem buildCPDAGNodes_prefix {n : Nat} {X Y : Type}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (ss : List (CPSpaceStep n)) :
    ∀ (t i : Nat) (hi : i < (buildCPDAGNodes isAlice encA encB ss t).length)
      (hi' : i < (buildCPDAGNodes isAlice encA encB ss (t + 1)).length),
      (buildCPDAGNodes isAlice encA encB ss (t + 1)).get ⟨i, hi'⟩ =
        (buildCPDAGNodes isAlice encA encB ss t).get ⟨i, hi⟩ := by
  intro t i hi hi'
  dsimp only [buildCPDAGNodes, List.get]
  exact List.getElem_append_left hi

private theorem buildCPDAGNodes_get_even {n : Nat} {X Y : Type}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (ss : List (CPSpaceStep n)) :
    ∀ (T t : Nat), t ≤ T → ∀ (hi : 2 * t < (buildCPDAGNodes isAlice encA encB ss T).length),
      (buildCPDAGNodes isAlice encA encB ss T).get ⟨2 * t, hi⟩ =
        if t = 0 then .leaf [] []
        else .branch ((dedupConfigAt ss t).map (cpLineqToRealCmp isAlice encA encB))
          (2 * (t - 1)) (2 * (t - 1) + 1) := by
  intro T
  induction T with
  | zero =>
      intro t ht hi
      have ht0 : t = 0 := by omega
      subst ht0
      rfl
  | succ T ih =>
      intro t ht hi
      by_cases hlt : t ≤ T
      · have hiT : 2 * t < (buildCPDAGNodes isAlice encA encB ss T).length := by
          rw [buildCPDAGNodes_length]; omega
        rw [buildCPDAGNodes_prefix isAlice encA encB ss T (2 * t) hiT hi]
        exact ih t hlt hiT
      · have heq : t = T + 1 := by omega
        subst t
        have hlen := buildCPDAGNodes_length isAlice encA encB ss T
        have hge : (buildCPDAGNodes isAlice encA encB ss T).length ≤ 2 * (T + 1) := by omega
        have hsub : 2 * (T + 1) - (buildCPDAGNodes isAlice encA encB ss T).length = 1 := by omega
        rw [List.get_eq_getElem]
        simp only [buildCPDAGNodes, List.getElem_append_right hge, hsub]
        simp

private theorem buildCPDAGNodes_get_odd {n : Nat} {X Y : Type}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (ss : List (CPSpaceStep n)) :
    ∀ (T t : Nat), t < T → ∀ (hi : 2 * t + 1 < (buildCPDAGNodes isAlice encA encB ss T).length),
      (buildCPDAGNodes isAlice encA encB ss T).get ⟨2 * t + 1, hi⟩ =
        match ss[t]? with
        | some (.axiomClause c) =>
            .leaf [cpLineqToRealCmp isAlice encA encB (clauseToCPLineq c)] c
        | _ => .leaf [] [] := by
  intro T
  induction T with
  | zero => intro t ht; omega
  | succ T ih =>
      intro t ht hi
      by_cases hlt : t < T
      · have hiT : 2 * t + 1 < (buildCPDAGNodes isAlice encA encB ss T).length := by
          rw [buildCPDAGNodes_length]; omega
        rw [buildCPDAGNodes_prefix isAlice encA encB ss T (2 * t + 1) hiT hi]
        exact ih t hlt hiT
      · have heq : t = T := by omega
        subst t
        have hlen := buildCPDAGNodes_length isAlice encA encB ss T
        have hge : (buildCPDAGNodes isAlice encA encB ss T).length ≤ 2 * T + 1 := by omega
        have hsub : 2 * T + 1 - (buildCPDAGNodes isAlice encA encB ss T).length = 0 := by omega
        rw [List.get_eq_getElem]
        simp only [buildCPDAGNodes, List.getElem_append_right hge, hsub]
        rfl

/-- **Cutting Planes Blackboard Space to DAG-Like Real Protocol (`cpSpace_to_dagRealProto`):**
Every blackboard Cutting Planes refutation `π : CPSpaceProof cnf` of length `L = π.steps.length`
and line space `s = cpLineSpace π` compiles into a `DAGRealProto` of size `2 * L + 1` and memory
width `≤ cpLineSpace π` solving `falsifiedClauseSearch`. -/
theorem cpSpace_to_dagRealProto {n : Nat} {X Y : Type} {cnf : CNF n}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (π : CPSpaceProof cnf) :
    ∃ D : DAGRealProto X Y (Clause n),
      D.size = 2 * π.steps.length + 1 ∧
      D.width ≤ cpLineSpace π ∧
      D.Solves (falsifiedClauseSearch cnf (cpSpace_sound π) isAlice encA encB) := by
  let L := π.steps.length
  let ns := buildCPDAGNodes isAlice encA encB π.steps L
  have hns_len : ns.length = 2 * L + 1 := buildCPDAGNodes_length isAlice encA encB π.steps L
  let D : DAGRealProto X Y (Clause n) :=
    { nodes := ns
      root := 2 * L
      root_lt := by rw [hns_len]; omega
      acyclic := fun i hi => by
        by_cases heven : i % 2 = 0
        · let t := i / 2
          have hi_eq : i = 2 * t := by omega
          have ht_le : t ≤ L := by rw [hns_len] at hi; omega
          have hget := buildCPDAGNodes_get_even isAlice encA encB π.steps L t ht_le (by rw [← hi_eq]; exact hi)
          have hget' : ns[i]'hi = if t = 0 then .leaf [] []
              else .branch ((dedupConfigAt π.steps t).map (cpLineqToRealCmp isAlice encA encB))
                (2 * (t - 1)) (2 * (t - 1) + 1) := by
            simpa [ns, hi_eq] using hget
          rw [hget']
          by_cases ht0 : t = 0
          · simp [ht0]
          · simp only [ht0, ↓reduceIte]
            omega
        · let t := i / 2
          have hi_eq : i = 2 * t + 1 := by omega
          have ht_lt : t < L := by rw [hns_len] at hi; omega
          have hget := buildCPDAGNodes_get_odd isAlice encA encB π.steps L t ht_lt (by rw [← hi_eq]; exact hi)
          have hget' : ns[i]'hi = match π.steps[t]? with
              | some (.axiomClause c) =>
                  .leaf [cpLineqToRealCmp isAlice encA encB (clauseToCPLineq c)] c
              | _ => .leaf [] [] := by
            simpa [ns, hi_eq] using hget
          rw [hget']
          cases π.steps[t]? with
          | none => trivial
          | some s => cases s <;> trivial }
  refine ⟨D, hns_len, ?_, ?_⟩
  · -- Width bound: every node stores at most `cpLineSpace π` real comparisons.
    dsimp only [DAGRealProto.width]
    have hsp_pos : 1 ≤ cpLineSpace π := cpLineSpace_pos π
    apply foldl_max_nat_le _ _ 0 (cpLineSpace π) (Nat.zero_le _)
    intro nd hnd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hnd
    by_cases heven : i % 2 = 0
    · let t := i / 2
      have hi_eq : i = 2 * t := by omega
      have ht_le : t ≤ L := by rw [hns_len] at hi; omega
      have hget := buildCPDAGNodes_get_even isAlice encA encB π.steps L t ht_le (by rw [← hi_eq]; exact hi)
      have hget' : ns[i]'hi = if t = 0 then .leaf [] []
          else .branch ((dedupConfigAt π.steps t).map (cpLineqToRealCmp isAlice encA encB))
            (2 * (t - 1)) (2 * (t - 1) + 1) := by
        simpa [ns, hi_eq] using hget
      change (ns[i]'hi).cmps.length ≤ cpLineSpace π
      rw [hget']
      by_cases ht0 : t = 0
      · simp [ht0, DAGRealNode.cmps]
      · simp only [ht0, ↓reduceIte, DAGRealNode.cmps, List.length_map]
        exact dedupConfigAt_len_le π t
    · let t := i / 2
      have hi_eq : i = 2 * t + 1 := by omega
      have ht_lt : t < L := by rw [hns_len] at hi; omega
      have hget := buildCPDAGNodes_get_odd isAlice encA encB π.steps L t ht_lt (by rw [← hi_eq]; exact hi)
      have hget' : ns[i]'hi = match π.steps[t]? with
          | some (.axiomClause c) =>
              .leaf [cpLineqToRealCmp isAlice encA encB (clauseToCPLineq c)] c
          | _ => .leaf [] [] := by
        simpa [ns, hi_eq] using hget
      change (ns[i]'hi).cmps.length ≤ cpLineSpace π
      rw [hget']
      cases π.steps[t]? with
      | none => simp [DAGRealNode.cmps]
      | some s => cases s <;> simp [DAGRealNode.cmps, hsp_pos]
  · -- Soundness of `D` for `falsifiedClauseSearch`.
    have hLpos : 1 ≤ L := cpSpaceProof_length_pos π
    constructor
    · -- Root node `2 * L` is active on all `(x, y)`.
      intro x y
      have hget := buildCPDAGNodes_get_even isAlice encA encB π.steps L L (Nat.le_refl L) D.root_lt
      have hne0 : L ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at hget
      dsimp only [DAGRealNode.active]
      change ∃ q ∈ (ns.get ⟨2 * L, D.root_lt⟩).cmps, q.eval x y = false
      rw [hget]
      dsimp only [DAGRealNode.cmps]
      obtain ⟨l, hlmem, hlcontra⟩ := π.derives_contra
      refine ⟨cpLineqToRealCmp isAlice encA encB l, List.mem_map.mpr ⟨l, ?_, rfl⟩, ?_⟩
      · dsimp only [dedupConfigAt]
        rw [cpConfigAt_length]
        exact PNP.DAGResolutionWidthSize.mem_dedupLits.mpr hlmem
      · rw [cpLineqToRealCmp_eval]
        exact PNP.BoundedDepthFregeAndInterpolation.CPLineq.isContradiction_unsat hlcontra _
    · -- Local leaf and branch soundness at every node `i < 2 * L + 1`.
      refine ⟨?_, ?_⟩
      · -- Leaf soundness:
        intro i hi cs out x y hnd hact
        let a : Assignment n := fun v => if isAlice v then encA x v else encB y v
        by_cases heven : i % 2 = 0
        · let t := i / 2
          have hi_eq : i = 2 * t := by omega
          have ht_le : t ≤ L := by rw [hns_len] at hi; omega
          have hget := buildCPDAGNodes_get_even isAlice encA encB π.steps L t ht_le
            (by rw [← hi_eq]; exact hi)
          have hget' : D.nodes[i]'hi = if t = 0 then .leaf [] []
              else .branch ((dedupConfigAt π.steps t).map (cpLineqToRealCmp isAlice encA encB))
                (2 * (t - 1)) (2 * (t - 1) + 1) := by
            simpa [D, ns, hi_eq] using hget
          by_cases ht0 : t = 0
          · simp only [ht0, ↓reduceIte] at hget'
            dsimp only [DAGRealNode.active] at hact
            rw [hget'] at hact
            obtain ⟨_, hmem, _⟩ := hact
            cases hmem
          · simp only [ht0, ↓reduceIte] at hget'
            rw [hnd] at hget'; cases hget'
        · let t := i / 2
          have hi_eq : i = 2 * t + 1 := by omega
          have ht_lt : t < L := by rw [hns_len] at hi; omega
          have hget := buildCPDAGNodes_get_odd isAlice encA encB π.steps L t ht_lt
            (by rw [← hi_eq]; exact hi)
          rw [List.getElem?_eq_getElem ht_lt] at hget
          have hget' : D.nodes[i]'hi = match some (π.steps[t]'ht_lt) with
              | some (.axiomClause c) =>
                  .leaf [cpLineqToRealCmp isAlice encA encB (clauseToCPLineq c)] c
              | _ => .leaf [] [] := by
            simpa [D, ns, hi_eq] using hget
          cases hst : π.steps[t]'ht_lt with
          | axiomClause c =>
              rw [hst] at hget'
              have hvalid_c : c ∈ cnf := by
                have hv := cpConfigAt_step_valid π.valid ht_lt
                rw [hst] at hv
                exact of_decide_eq_true hv
              dsimp only [DAGRealNode.active] at hact
              rw [hget'] at hact
              obtain ⟨q, hqmem, hqfalse⟩ := hact
              rcases List.mem_singleton.mp hqmem with rfl
              rw [cpLineqToRealCmp_eval] at hqfalse
              have hcfalse : c.eval a = false := by
                cases hev : c.eval a with
                | false => rfl
                | true =>
                    have ht := clauseToCPLineq_sound c a hev
                    rw [ht] at hqfalse; cases hqfalse
              rw [hnd] at hget'
              injection hget' with _ hout
              subst hout
              exact ⟨hvalid_c, hcfalse⟩
          | axiomNonneg _ =>
              rw [hst] at hget'; dsimp only [DAGRealNode.active] at hact
              rw [hget'] at hact; obtain ⟨_, hm, _⟩ := hact; cases hm
          | axiomUpper _ =>
              rw [hst] at hget'; dsimp only [DAGRealNode.active] at hact
              rw [hget'] at hact; obtain ⟨_, hm, _⟩ := hact; cases hm
          | add _ _ =>
              rw [hst] at hget'; dsimp only [DAGRealNode.active] at hact
              rw [hget'] at hact; obtain ⟨_, hm, _⟩ := hact; cases hm
          | scale _ _ =>
              rw [hst] at hget'; dsimp only [DAGRealNode.active] at hact
              rw [hget'] at hact; obtain ⟨_, hm, _⟩ := hact; cases hm
          | div _ _ =>
              rw [hst] at hget'; dsimp only [DAGRealNode.active] at hact
              rw [hget'] at hact; obtain ⟨_, hm, _⟩ := hact; cases hm
          | erase _ =>
              rw [hst] at hget'; dsimp only [DAGRealNode.active] at hact
              rw [hget'] at hact; obtain ⟨_, hm, _⟩ := hact; cases hm
      · -- Branch soundness:
        intro i hi cs lChild rChild hlChild hrChild x y hnd hact
        let a : Assignment n := fun v => if isAlice v then encA x v else encB y v
        by_cases heven : i % 2 = 0
        · let t := i / 2
          have hi_eq : i = 2 * t := by omega
          have ht_le : t ≤ L := by rw [hns_len] at hi; omega
          have hget := buildCPDAGNodes_get_even isAlice encA encB π.steps L t ht_le
            (by rw [← hi_eq]; exact hi)
          have hget' : D.nodes[i]'hi = if t = 0 then .leaf [] []
              else .branch ((dedupConfigAt π.steps t).map (cpLineqToRealCmp isAlice encA encB))
                (2 * (t - 1)) (2 * (t - 1) + 1) := by
            simpa [D, ns, hi_eq] using hget
          by_cases ht0 : t = 0
          · simp only [ht0, ↓reduceIte] at hget'
            rw [hnd] at hget'; cases hget'
          · simp only [ht0, ↓reduceIte] at hget'
            have hidx_eq : lChild = 2 * (t - 1) ∧ rChild = 2 * (t - 1) + 1 := by
              rw [hnd] at hget'
              injection hget' with _ hlEq hrEq
              exact ⟨hlEq, hrEq⟩
            obtain ⟨hlEq, hrEq⟩ := hidx_eq
            subst hlEq; subst hrEq
            dsimp only [DAGRealNode.active] at hact
            rw [hget'] at hact
            dsimp only [DAGRealNode.cmps] at hact
            obtain ⟨q, hqmem, hqfalse⟩ := hact
            obtain ⟨l, hlmem, rfl⟩ := List.mem_map.mp hqmem
            rw [cpLineqToRealCmp_eval] at hqfalse
            have hl_cfg : l ∈ cpConfigAt π.steps t :=
              PNP.DAGResolutionWidthSize.mem_dedupLits.mp hlmem
            have ht_pred : t - 1 < L := by omega
            have ht_eq : (t - 1) + 1 = t := by omega
            have hl_next : l ∈ (π.steps[t - 1]'ht_pred).next (cpConfigAt π.steps (t - 1)) := by
              rw [← cpConfigAt_succ π.steps ht_pred, ht_eq]
              exact hl_cfg
            have hsplit : (∃ l' ∈ cpConfigAt π.steps (t - 1), l'.eval a = false) ∨
                (∀ l' ∈ cpConfigAt π.steps (t - 1), l'.eval a = true) := by
              by_cases hall : (cpConfigAt π.steps (t - 1)).all (fun l' => l'.eval a) = true
              · exact Or.inr (List.all_eq_true.mp hall)
              · left
                by_contra hnone
                apply hall
                apply List.all_eq_true.mpr
                intro l' hl'
                cases hev : l'.eval a with
                | true => rfl
                | false => exact False.elim (hnone ⟨l', hl', hev⟩)
            rcases hsplit with ⟨l', hl'mem, hl'false⟩ | hprevT
            · left
              have htp_ne : t - 1 ≠ 0 := by
                intro h0
                rw [h0, cpConfigAt_zero] at hl'mem
                cases hl'mem
              have hgetL := buildCPDAGNodes_get_even isAlice encA encB π.steps L (t - 1) (by omega)
                hlChild
              simp only [htp_ne, ↓reduceIte] at hgetL
              dsimp only [DAGRealNode.active]
              change ∃ q ∈ (ns.get ⟨2 * (t - 1), hlChild⟩).cmps, q.eval x y = false
              rw [hgetL]
              refine ⟨cpLineqToRealCmp isAlice encA encB l', List.mem_map.mpr ⟨l', ?_, rfl⟩, ?_⟩
              · exact PNP.DAGResolutionWidthSize.mem_dedupLits.mpr hl'mem
              · rw [cpLineqToRealCmp_eval]; exact hl'false
            · right
              obtain ⟨c, hseq, _, _⟩ := cpSpaceStep_falsified_clause
                (cpConfigAt_step_valid π.valid ht_pred) hprevT ⟨l, hl_next, hqfalse⟩
              have hgetR := buildCPDAGNodes_get_odd isAlice encA encB π.steps L (t - 1) ht_pred
                hrChild
              rw [List.getElem?_eq_getElem ht_pred, hseq] at hgetR
              dsimp only [DAGRealNode.active]
              change ∃ q ∈ (ns.get ⟨2 * (t - 1) + 1, hrChild⟩).cmps, q.eval x y = false
              rw [hgetR]
              refine ⟨cpLineqToRealCmp isAlice encA encB (clauseToCPLineq c), List.mem_cons_self, ?_⟩
              rw [cpLineqToRealCmp_eval]
              have hl_eq : l = clauseToCPLineq c := by
                rw [hseq] at hl_next
                rcases List.mem_append.mp hl_next with h1 | h2
                · rw [hprevT l h1] at hqfalse; cases hqfalse
                · exact List.mem_singleton.mp h2
              rw [← hl_eq]
              exact hqfalse
        · let t := i / 2
          have hi_eq : i = 2 * t + 1 := by omega
          have ht_lt : t < L := by rw [hns_len] at hi; omega
          have hget := buildCPDAGNodes_get_odd isAlice encA encB π.steps L t ht_lt
            (by rw [← hi_eq]; exact hi)
          have hget' : D.nodes[i]'hi = match π.steps[t]? with
              | some (.axiomClause c) =>
                  .leaf [cpLineqToRealCmp isAlice encA encB (clauseToCPLineq c)] c
              | _ => .leaf [] [] := by
            simpa [D, ns, hi_eq] using hget
          rw [hnd] at hget'
          cases hopt : π.steps[t]? with
          | none => rw [hopt] at hget'; cases hget'
          | some s =>
              rw [hopt] at hget'
              cases s <;> cases hget'

/-! ## Section 5: Deterministic Boolean vs. Real Communication Separation (`EQ_n`) -/

/-- Embed any deterministic binary communication protocol `DetCommProtocol` into `RealCommProto`
with identical evaluation and depth. -/
def detComm_to_realComm {X Y α : Type} : DetCommProtocol X Y α → RealCommProto X Y α
  | .leaf out => .leaf out
  | .alice f l r =>
      .cmp (fun x => if f x then (1 : ℚ) else 0) (fun _ => (1 : ℚ))
        (detComm_to_realComm l) (detComm_to_realComm r)
  | .bob g l r =>
      .cmp (fun _ => (0 : ℚ)) (fun y => if g y then (0 : ℚ) else 1)
        (detComm_to_realComm l) (detComm_to_realComm r)

/-- Exact semantic agreement of `detComm_to_realComm`. -/
theorem detComm_to_realComm_eval {X Y α : Type} (π : DetCommProtocol X Y α) (x : X) (y : Y) :
    (detComm_to_realComm π).eval x y = π.eval x y := by
  induction π with
  | leaf _ => rfl
  | alice f l r ihL ihR =>
      dsimp only [detComm_to_realComm, RealCommProto.eval, DetCommProtocol.eval]
      by_cases hf : f x = true
      · simp [hf, ihR]
      · simp [hf, ihL]
  | bob g l r ihL ihR =>
      dsimp only [detComm_to_realComm, RealCommProto.eval, DetCommProtocol.eval]
      by_cases hg : g y = true
      · simp [hg, ihR]
      · simp [hg, ihL]

/-- `detComm_to_realComm` preserves depth identically (`depth = ccCost`). -/
theorem detComm_to_realComm_depth {X Y α : Type} (π : DetCommProtocol X Y α) :
    (detComm_to_realComm π).depth = π.ccCost := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihL ihR => simp [detComm_to_realComm, RealCommProto.depth, DetCommProtocol.ccCost, ihL, ihR]
  | bob _ _ _ ihL ihR => simp [detComm_to_realComm, RealCommProto.depth, DetCommProtocol.ccCost, ihL, ihR]

/-- **Deterministic Boolean Communication Embeds into Real Communication (`detComm_le_realComm`):**
Every function (and search relation) computable in `c` deterministic Boolean bits is computable
in `c` real comparisons. -/
theorem detComm_le_realComm {X Y α : Type} {F : X → Y → α} {c : Nat}
    (h : HasCCCost F c) : HasRealCommDepth F c := by
  obtain ⟨π, hcost, hcomp⟩ := h
  refine ⟨detComm_to_realComm π, by rw [detComm_to_realComm_depth]; exact hcost, fun x y => ?_⟩
  rw [detComm_to_realComm_eval]
  exact hcomp x y

/-- Relational form of `detComm_le_realComm`. -/
theorem detComm_le_realComm_rel {X Y α : Type} {R : X → Y → α → Prop} {c : Nat}
    (h : HasRelCCCost R c) : HasRelRealCommDepth R c := by
  obtain ⟨π, hcost, hsol⟩ := h
  refine ⟨detComm_to_realComm π, by rw [detComm_to_realComm_depth]; exact hcost, fun x y => ?_⟩
  rw [detComm_to_realComm_eval]
  exact hsol x y

/-- Two-party Equality function `EQ_n : Assignment n → Assignment n → Bool`. -/
def eqFn (n : Nat) (x y : Assignment n) : Bool :=
  (List.finRange n).all fun i => x i == y i

/-- Exact specification of `eqFn n`: `eqFn n x y = true ↔ x = y`. -/
theorem eqFn_eq_true_iff {n : Nat} (x y : Assignment n) :
    eqFn n x y = true ↔ x = y := by
  dsimp only [eqFn]
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    exact eq_of_beq (h i (List.mem_finRange i))
  · intro h i _
    subst h
    exact beq_self_eq_true _

/-- Canonical binary value `∑_{i < n} (if x i then 2 ^ i else 0)` of `x : Assignment n`. -/
def binValAux {n : Nat} (x : Assignment n) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
      binValAux x k (Nat.le_of_lt hk) + if x ⟨k, hk⟩ then 2 ^ k else 0

/-- Binary integer encoding of `x : Assignment n` in `[0, 2 ^ n)`. -/
def binVal (n : Nat) (x : Assignment n) : Nat :=
  binValAux x n (Nat.le_refl n)

private theorem binValAux_lt {n : Nat} (x : Assignment n) :
    ∀ (k : Nat) (hk : k ≤ n), binValAux x k hk < 2 ^ k
  | 0, _ => by simp [binValAux]
  | k + 1, hk => by
      dsimp only [binValAux]
      have ih := binValAux_lt x k (Nat.le_of_lt hk)
      rw [Nat.pow_succ, Nat.mul_two]
      cases x ⟨k, hk⟩ <;> simp <;> omega

private theorem binValAux_inj {n : Nat} (x y : Assignment n) :
    ∀ (k : Nat) (hk : k ≤ n), binValAux x k hk = binValAux y k hk →
      ∀ (i : Fin n), i.val < k → x i = y i
  | 0, _, _, _, hi => by omega
  | k + 1, hk, heq, i, hi => by
      dsimp only [binValAux] at heq
      have hx := binValAux_lt x k (Nat.le_of_lt hk)
      have hy := binValAux_lt y k (Nat.le_of_lt hk)
      have hbit : x ⟨k, hk⟩ = y ⟨k, hk⟩ := by
        cases hxk : x ⟨k, hk⟩ <;> cases hyk : y ⟨k, hk⟩
        · rfl
        · simp [hxk, hyk] at heq; omega
        · simp [hxk, hyk] at heq; omega
        · rfl
      have hsub : binValAux x k (Nat.le_of_lt hk) = binValAux y k (Nat.le_of_lt hk) := by
        rw [hbit] at heq; omega
      by_cases hik : i.val = k
      · have hieq : i = ⟨k, hk⟩ := Fin.ext hik
        rw [hieq]; exact hbit
      · exact binValAux_inj x y k (Nat.le_of_lt hk) hsub i (by omega)

/-- Injectivity of binary encoding `binVal n`. -/
theorem binVal_inj {n : Nat} {x y : Assignment n} (h : binVal n x = binVal n y) : x = y :=
  funext fun i => binValAux_inj x y n (Nat.le_refl n) h i i.isLt

/-- Constant-depth (`2`-comparison) `RealCommProto` computing Equality `eqFn n`. -/
def eqRealCommProto (n : Nat) : RealCommProto (Assignment n) (Assignment n) Bool :=
  .cmp (fun x => (binVal n x : ℚ)) (fun y => (binVal n y : ℚ))
    (.leaf false)
    (.cmp (fun x => -((binVal n x : ℚ))) (fun y => -((binVal n y : ℚ)))
      (.leaf false) (.leaf true))

/-- `eqRealCommProto n` has exact depth `2` and computes `eqFn n` on all inputs. -/
theorem eqRealCommProto_spec (n : Nat) :
    (eqRealCommProto n).depth = 2 ∧ (eqRealCommProto n).ComputesFn (eqFn n) := by
  refine ⟨rfl, fun x y => ?_⟩
  dsimp only [eqRealCommProto, RealCommProto.eval]
  by_cases h1 : (binVal n y : ℚ) ≤ (binVal n x : ℚ)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : -((binVal n y : ℚ)) ≤ -((binVal n x : ℚ))
    · simp only [h2, ↓reduceIte]
      have hle1 : binVal n y ≤ binVal n x := Nat.cast_le.mp h1
      have hle2 : binVal n x ≤ binVal n y := Nat.cast_le.mp (neg_le_neg_iff.mp h2)
      have hxy : x = y := binVal_inj (Nat.le_antisymm hle2 hle1)
      exact ((eqFn_eq_true_iff x y).mpr hxy).symm
    · simp only [h2, ↓reduceIte]
      cases heq : eqFn n x y with
      | false => rfl
      | true =>
          have hxy := (eqFn_eq_true_iff x y).mp heq
          subst hxy
          exact False.elim (h2 (le_refl _))
  · simp only [h1, ↓reduceIte]
    cases heq : eqFn n x y with
    | false => rfl
    | true =>
        have hxy := (eqFn_eq_true_iff x y).mp heq
        subst hxy
        exact False.elim (h1 (le_refl _))

/-- Helper: complete duplicate-free list of all `2 ^ n` Boolean assignments `Assignment n`. -/
private def allAssignList : (n : Nat) → List (Assignment n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
      (allAssignList n).map (fun f => Fin.cases false f) ++
      (allAssignList n).map (fun f => Fin.cases true f)

private theorem allAssignList_length : ∀ n : Nat, (allAssignList n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      dsimp only [allAssignList]
      rw [List.length_append, List.length_map, List.length_map, allAssignList_length n,
        Nat.pow_succ, Nat.mul_two]

private theorem allAssignList_nodup : ∀ n : Nat, (allAssignList n).Nodup
  | 0 => List.nodup_singleton _
  | n + 1 => by
      dsimp only [allAssignList]
      have ih := allAssignList_nodup n
      have hinj : ∀ b : Bool,
          Function.Injective (fun f : Assignment n => (Fin.cases b f : Assignment (n + 1))) := by
        intro b f g h
        funext i
        have := congrFun h i.succ
        simpa using this
      refine List.nodup_append.mpr ⟨ih.map (hinj false), ih.map (hinj true), fun x hx y hy hxy => ?_⟩
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hy
      have h0 := congrFun hxy 0
      simp at h0

/-- Helper: injective map from a `Nodup` list into a list of buckets bounds length. -/
private theorem nodup_len_le_of_inj_mem {α β : Type} [DecidableEq β]
    {xs : List α} {ys : List β} (f : α → β)
    (hnd : xs.Nodup) (hmem : ∀ x ∈ xs, f x ∈ ys)
    (hinj : ∀ x ∈ xs, ∀ x' ∈ xs, f x = f x' → x = x') :
    xs.length ≤ ys.length := by
  have hmap_nd : (xs.map f).Nodup := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons x rest ih =>
        rcases List.nodup_cons.mp hnd with ⟨hxNot, hndR⟩
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmemF => ?_, ih hndR (fun z hz => hmem z (List.mem_cons_of_mem x hz))
          (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
        obtain ⟨z, hzR, hfz⟩ := List.mem_map.mp hmemF
        have hzx := hinj z (List.mem_cons_of_mem x hzR) x List.mem_cons_self hfz
        exact hxNot (hzx ▸ hzR)
  have hsub : ∀ b ∈ xs.map f, b ∈ ys := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact hmem x hx
  have hle := PNP.TreeCPDensityCore.list_nodup_len_le_of_sub (xs.map f) ys hmap_nd hsub
  rwa [List.length_map] at hle

private theorem list_findIdx_get_true {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (h : xs.findIdx p < xs.length), p (xs[xs.findIdx p]'h) = true
  | [], h => by simp at h
  | x :: xs, h => by
      cases hp : p x with
      | true =>
          have h0 : (x :: xs).findIdx p = 0 := by simp [List.findIdx_cons, hp]
          simp [h0, hp]
      | false =>
          have hstep : (x :: xs).findIdx p = xs.findIdx p + 1 := by
            simp [List.findIdx_cons, hp]
          have hlt : xs.findIdx p < xs.length := by
            rw [hstep, List.length_cons] at h
            omega
          have ih := list_findIdx_get_true p xs hlt
          simpa [hstep] using ih

/-- Every deterministic Boolean communication protocol computing `eqFn n` has cost `≥ n`
(classic diagonal fooling-set / monochromatic-rectangle lower bound). -/
theorem detComm_eq_lb (n : Nat)
    (π : DetCommProtocol (Assignment n) (Assignment n) Bool)
    (hcomp : π.ComputesFn (eqFn n)) :
    n ≤ π.ccCost := by
  let P := detComm_to_rectPartition π hcomp
  have hPsize : P.size ≤ 2 ^ π.ccCost := by
    rw [detComm_to_rectPartition_size]
    exact π.leafCount_le_two_pow_ccCost
  let idxOf : Assignment n → Nat := fun x =>
    P.parts.findIdx fun r => r.mem x x
  have hidx_lt : ∀ x : Assignment n, idxOf x < P.parts.length := by
    intro x
    obtain ⟨r, hrmem, hrxx⟩ := P.covers x x
    exact List.findIdx_lt_length.mpr ⟨r, hrmem, hrxx⟩
  have hidx_mem : ∀ x : Assignment n, (P.parts[idxOf x]'(hidx_lt x)).mem x x = true := by
    intro x
    exact list_findIdx_get_true (fun r => r.mem x x) P.parts (hidx_lt x)
  have hidx_inj : ∀ x y : Assignment n, idxOf x = idxOf y → x = y := by
    intro x y heq
    have hx := hidx_mem x
    have hy : (P.parts[idxOf x]'(hidx_lt x)).mem y y = true := by
      have h := hidx_mem y
      simpa [heq] using h
    let r := P.parts[idxOf x]'(hidx_lt x)
    have hrmem : r ∈ P.parts := List.getElem_mem (hidx_lt x)
    have hrx : r.A x = true := (Bool.and_eq_true _ _ |>.mp hx).1
    have hry : r.B y = true := (Bool.and_eq_true _ _ |>.mp hy).2
    have hrxy : r.mem x y = true := Bool.and_eq_true _ _ |>.mpr ⟨hrx, hry⟩
    have hmonox := P.monochromatic r hrmem x x hx
    have hmonoxy := P.monochromatic r hrmem x y hrxy
    have hxx : eqFn n x x = true := (eqFn_eq_true_iff x x).mpr rfl
    have hxy : eqFn n x y = true := by rw [hmonoxy, ← hmonox, hxx]
    exact (eqFn_eq_true_iff x y).mp hxy
  have h2n_le : 2 ^ n ≤ P.parts.length := by
    have hlen := nodup_len_le_of_inj_mem (xs := allAssignList n) (ys := List.range P.parts.length)
      idxOf (allAssignList_nodup n)
      (fun x _ => List.mem_range.mpr (hidx_lt x))
      (fun x _ y _ h => hidx_inj x y h)
    rw [allAssignList_length, List.length_range] at hlen
    exact hlen
  have hpow_le : 2 ^ n ≤ 2 ^ π.ccCost := Nat.le_trans h2n_le hPsize
  by_contra hlt
  have hgt : π.ccCost < n := by omega
  have hpow_lt : 2 ^ π.ccCost < 2 ^ n := Nat.pow_lt_pow_right (by decide) hgt
  omega

/-- **Strict Separation of Real vs. Deterministic Communication
(`realComm_strictly_stronger_than_detComm`):**
1. Deterministic communication embeds into real communication with zero overhead
   (`HasCCCost F c → HasRealCommDepth F c`).
2. For every `n`, Equality `eqFn n` has real communication depth `≤ 2`, whereas every
   deterministic Boolean communication protocol computing `eqFn n` requires cost `≥ n`. -/
theorem realComm_strictly_stronger_than_detComm :
    (∀ {X Y α : Type} {F : X → Y → α} {c : Nat}, HasCCCost F c → HasRealCommDepth F c) ∧
    (∀ n : Nat,
      HasRealCommDepth (eqFn n) 2 ∧
      ∀ π : DetCommProtocol (Assignment n) (Assignment n) Bool,
        π.ComputesFn (eqFn n) → n ≤ π.ccCost) :=
  ⟨fun h => detComm_le_realComm h,
   fun n => ⟨⟨eqRealCommProto n, Nat.le_of_eq (eqRealCommProto_spec n).1,
     (eqRealCommProto_spec n).2⟩, detComm_eq_lb n⟩⟩

end PNP.RealCommunicationAndDAGProtocolCore
