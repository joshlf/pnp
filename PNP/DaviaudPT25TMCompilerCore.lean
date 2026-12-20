/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25HeightHierarchyCore

/-!
# Concrete Turing Machines and Packed Exact-Space Multi-Tape Compiler

This module builds the concrete single-tape Turing machine models (`DetTM`, `NondetTM`),
polynomial space classes (`InPSPACE`, `InNPSPACE`), complement closure (`inPSPACE_compl`), and
the packed exact-space multi-tape step compiler (`StepMTM`) supporting the PSPACE upper bound and
hardness reductions of:
- Laure Daviaud, David Purser, and Marie Tcheng, *"The Big-O Problem for Max-Plus Automata is
  Decidable (PSPACE-Complete)"*, *Logical Methods in Computer Science* **21**(3):3:1-3:35 (2025),
  `doi:10.46298/lmcs-21(3:3)2025` (extended version `arXiv:2304.05229v4`).

## Main Components

1. **Concrete Single-Tape Turing Machines and `PSPACE` / `NPSPACE` (Section 1):**
   - `Lang`, `Move`, `TMTrans`, `TMCfg`, `DetTM`, `NondetTM`, `polyBound`, `InPSPACE`,
     `InNPSPACE`, and `inPSPACE_compl`.
2. **Packed Multi-Tape Step Compiler (Section 2):**
   - `MState`, `MTMStep`, `RawInstr`, `RawStep`, `RawExec`, `StepMTM`, and exact-space
     single-tape compilation via `Fin (2 * (2 * alpha)^k)` cell packing with `O(k * code.length)`
     states, with deterministic soundness (`StepMTM.compileDet_sound`) and exact nondeterministic
     soundness and completeness (`StepMTM.compileNondet_accepts_iff`).
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

/-! ## Section 1: Concrete Single-Tape Turing Machines, `InPSPACE`, and `InNPSPACE` -/

private theorem dite_left {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hp : p) :
    (if h' : p then a h' else b h') = a hp := by
  cases h with | isTrue _ => rfl | isFalse hnp => exact absurd hp hnp

private theorem dite_right {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hnp : Not p) :
    (if h' : p then a h' else b h') = b hnp := by
  cases h with | isTrue hp => exact absurd hp hnp | isFalse _ => rfl

private def b2n : Bool -> Nat
  | false => 0
  | true => 1

/-- A binary decision language over bit strings (`List Bool`). -/
abbrev Lang : Type := List Bool -> Prop

/-- Tape head movement direction on a one-way infinite tape. -/
inductive Move : Type where
  | left
  | stay
  | right
  deriving DecidableEq

/-- Updates a `Nat`-indexed tape head position according to `Move`, clamping at cell `0`. -/
def applyMove (p : Nat) : Move -> Nat
  | .left => p - 1
  | .stay => p
  | .right => p + 1

/-- Updates a tape function at position `p` with symbol `v`. -/
def writeTape {alpha : Nat} (tape : Nat -> Fin alpha) (p : Nat) (v : Fin alpha) : Nat -> Fin alpha :=
  fun i => if i = p then v else tape i

/-- Writes `v` at `p` and reads back `v` at `p`. -/
theorem writeTape_self {alpha : Nat} (tape : Nat -> Fin alpha) (p : Nat) (v : Fin alpha) :
    writeTape tape p v p = v := by
  dsimp only [writeTape]; exact ite_eq_left rfl

/-- Writing at `p` leaves every position `i != p` unchanged. -/
theorem writeTape_ne {alpha : Nat} (tape : Nat -> Fin alpha) {p i : Nat} (v : Fin alpha)
    (hne : Not (i = p)) : writeTape tape p v i = tape i := by
  dsimp only [writeTape]; exact ite_eq_right hne

/-- Writing the existing symbol at `p` leaves the tape unchanged. -/
theorem writeTape_same {alpha : Nat} (tape : Nat -> Fin alpha) (p : Nat) :
    writeTape tape p (tape p) = tape := by
  funext i
  by_cases hi : i = p
  . subst hi; exact writeTape_self tape i (tape i)
  . exact writeTape_ne tape (tape p) hi

/-- Initial single-tape contents for input `x : List Bool`: `1` for `false`, `2` for `true`,
    and `0` (blank) at all cells `>= x.length`. -/
def initTape (alpha : Nat) (hAlpha : 3 <= alpha) : List Bool -> Nat -> Fin alpha
  | [], _ => Fin.mk 0 (by omega)
  | b :: _, 0 => match b with
    | false => Fin.mk 1 (by omega)
    | true => Fin.mk 2 (by omega)
  | _ :: bs, i + 1 => initTape alpha hAlpha bs i

/-- Every cell at index `>= x.length` on `initTape` is blank (`0`). -/
theorem initTape_of_ge {alpha : Nat} (hAlpha : 3 <= alpha) (x : List Bool) (i : Nat)
    (hi : x.length <= i) : (initTape alpha hAlpha x i).val = 0 := by
  induction x generalizing i with
  | nil => rfl
  | cons _ bs ih =>
    cases i with
    | zero => simp only [List.length_cons] at hi; omega
    | succ j => exact ih j (by simp only [List.length_cons] at hi; omega)

/-- Every cell at index `< x.length` on `initTape` is nonzero (`1` or `2`). -/
theorem initTape_ne_zero_of_lt {alpha : Nat} (hAlpha : 3 <= alpha) (x : List Bool) (i : Nat)
    (hi : i < x.length) : Not ((initTape alpha hAlpha x i).val = 0) := by
  induction x generalizing i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> dsimp only [initTape] <;> omega
    | succ j => exact ih j (by simp only [List.length_cons] at hi; omega)

/-- Every cell value on `initTape` lies strictly below `3`. -/
theorem initTape_lt_three {alpha : Nat} (hAlpha : 3 <= alpha) (x : List Bool) (i : Nat) :
    (initTape alpha hAlpha x i).val < 3 := by
  induction x generalizing i with
  | nil => dsimp only [initTape]; omega
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> dsimp only [initTape] <;> omega
    | succ j => exact ih j

/-- The numeric cell value of `initTape` is independent of the alphabet size `alpha >= 3`. -/
theorem initTape_val_eq {a1 a2 : Nat} (h1 : 3 <= a1) (h2 : 3 <= a2) (x : List Bool) (i : Nat) :
    (initTape a1 h1 x i).val = (initTape a2 h2 x i).val := by
  induction x generalizing i with
  | nil => rfl
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> rfl
    | succ j => exact ih j

/-- Single-step Turing machine transition target `(nextState, writeSym, move)`. -/
structure TMTrans (numStates alphaSize : Nat) where
  -- Control state entered after the step.
  nextState : Fin numStates
  -- Symbol written to the current tape cell.
  writeSym : Fin alphaSize
  -- Head movement direction.
  move : Move
  deriving DecidableEq

/-- Concrete single-tape Turing machine configuration. -/
structure TMCfg (numStates alphaSize : Nat) where
  -- Current control state.
  state : Fin numStates
  -- Current head cell index.
  head : Nat
  -- Total tape contents indexed by `Nat`.
  tape : Nat -> Fin alphaSize

/-- Initial single-tape configuration at `head = 0` with input `x`. -/
def initCfg {numStates alphaSize : Nat} (hAlpha : 3 <= alphaSize)
    (start : Fin numStates) (x : List Bool) : TMCfg numStates alphaSize :=
  { state := start, head := 0, tape := initTape alphaSize hAlpha x }

/-- Concrete single-tape deterministic Turing machine with absorbing `accept`/`reject` states. -/
structure DetTM where
  -- Number of control states.
  numStates : Nat
  -- Tape alphabet size (`0` = blank, `1` = `false`, `2` = `true`).
  alphaSize : Nat
  -- Proof that the alphabet accommodates blank and both input bits.
  hAlpha : 3 <= alphaSize
  -- Start state.
  start : Fin numStates
  -- Accepting halting state.
  accept : Fin numStates
  -- Rejecting halting state.
  reject : Fin numStates
  -- Distinctness of accept and reject states.
  hAccRej : Not (accept = reject)
  -- Deterministic transition table.
  delta : Fin numStates -> Fin alphaSize -> TMTrans numStates alphaSize

/-- One deterministic step of `M` (`accept` and `reject` are absorbing). -/
def DetTM.step (M : DetTM) (c : TMCfg M.numStates M.alphaSize) : TMCfg M.numStates M.alphaSize :=
  if c.state = M.accept || c.state = M.reject then c
  else
    let t := M.delta c.state (c.tape c.head)
    { state := t.nextState, head := applyMove c.head t.move, tape := writeTape c.tape c.head t.writeSym }

/-- Iterates `DetTM.step` for `k` steps starting from `c`. -/
def DetTM.run (M : DetTM) : Nat -> TMCfg M.numStates M.alphaSize -> TMCfg M.numStates M.alphaSize
  | 0, c => c
  | k + 1, c => M.run k (M.step c)

/-- Additive composition of `DetTM.run`. -/
theorem DetTM.run_add (M : DetTM) (a b : Nat) (c : TMCfg M.numStates M.alphaSize) :
    M.run (a + b) c = M.run b (M.run a c) := by
  induction a generalizing c with
  | zero => simp only [Nat.zero_add, DetTM.run]
  | succ a ih => rw [Nat.succ_add]; exact ih (M.step c)

/-- Halted configurations (`accept` or `reject`) are fixed points of `DetTM.step`. -/
theorem DetTM.step_of_halted (M : DetTM) (c : TMCfg M.numStates M.alphaSize)
    (hh : c.state = M.accept \/ c.state = M.reject) : M.step c = c := by
  dsimp only [DetTM.step]
  cases hh with
  | inl ha => exact ite_eq_left (by simp only [ha, decide_true, Bool.true_or])
  | inr hr => exact ite_eq_left (by simp only [hr, decide_true, Bool.or_true])

/-- Non-halted configurations advance via `M.delta`. -/
theorem DetTM.step_of_not_halted (M : DetTM) (c : TMCfg M.numStates M.alphaSize)
    (hna : Not (c.state = M.accept)) (hnr : Not (c.state = M.reject)) :
    M.step c =
      let t := M.delta c.state (c.tape c.head)
      { state := t.nextState, head := applyMove c.head t.move,
        tape := writeTape c.tape c.head t.writeSym } := by
  dsimp only [DetTM.step]
  exact ite_eq_right (by simp only [hna, hnr, decide_false, Bool.or_self]; decide)

/-- Halted configurations remain fixed across arbitrarily many steps of `DetTM.run`. -/
theorem DetTM.run_of_halted (M : DetTM) (k : Nat) (c : TMCfg M.numStates M.alphaSize)
    (hh : c.state = M.accept \/ c.state = M.reject) : M.run k c = c := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [DetTM.run]; rw [M.step_of_halted c hh]; exact ih

/-- Extracts the earliest halting step `t0 <= t` from any halted run `M.run t c`. -/
theorem DetTM.firstHalt (M : DetTM) (t : Nat) (c : TMCfg M.numStates M.alphaSize)
    (hh : (M.run t c).state = M.accept \/ (M.run t c).state = M.reject) :
    exists t0 : Nat, t0 <= t /\ M.run t0 c = M.run t c /\
      forall j : Nat, j < t0 ->
        Not ((M.run j c).state = M.accept) /\ Not ((M.run j c).state = M.reject) := by
  induction t generalizing c with
  | zero =>
    exact Exists.intro 0 (And.intro (Nat.le_refl 0) (And.intro rfl (fun j hj => by omega)))
  | succ t ih =>
    by_cases hnow : c.state = M.accept \/ c.state = M.reject
    . refine Exists.intro 0 (And.intro (Nat.zero_le _) (And.intro ?_ (fun j hj => by omega)))
      rw [M.run_of_halted (t + 1) c hnow]; rfl
    . cases ih (M.step c) hh with
      | intro t0 ht0 =>
        refine Exists.intro (t0 + 1) (And.intro (Nat.succ_le_succ ht0.1) (And.intro ht0.2.1 ?_))
        intro j hj
        cases j with
        | zero => exact And.intro (fun h => hnow (Or.inl h)) (fun h => hnow (Or.inr h))
        | succ j' => exact ht0.2.2 j' (Nat.lt_of_succ_lt_succ hj)

/-- Concrete single-tape nondeterministic Turing machine with binary branching (`Bool`). -/
structure NondetTM where
  -- Number of control states.
  numStates : Nat
  -- Tape alphabet size (`0` = blank, `1` = `false`, `2` = `true`).
  alphaSize : Nat
  -- Proof that the alphabet accommodates blank and both input bits.
  hAlpha : 3 <= alphaSize
  -- Start state.
  start : Fin numStates
  -- Accepting halting state.
  accept : Fin numStates
  -- Rejecting halting state.
  reject : Fin numStates
  -- Distinctness of accept and reject states.
  hAccRej : Not (accept = reject)
  -- Nondeterministic transition table parameterized by binary choice `Bool`.
  delta : Fin numStates -> Fin alphaSize -> Bool -> TMTrans numStates alphaSize

/-- Projects a `NondetTM` onto a fixed deterministic branch `b : Bool`. -/
def NondetTM.branch (N : NondetTM) (b : Bool) : DetTM :=
  { numStates := N.numStates, alphaSize := N.alphaSize, hAlpha := N.hAlpha
    start := N.start, accept := N.accept, reject := N.reject, hAccRej := N.hAccRej
    delta := fun q a => N.delta q a b }

/-- One step of `N` under branch choice `b : Bool` (`accept` and `reject` are absorbing). -/
def NondetTM.step (N : NondetTM) (b : Bool) (c : TMCfg N.numStates N.alphaSize) :
    TMCfg N.numStates N.alphaSize :=
  (N.branch b).step c

/-- Non-halted configurations of `N` advance via `N.delta`. -/
theorem NondetTM.step_of_not_halted (N : NondetTM) (b : Bool)
    (c : TMCfg N.numStates N.alphaSize)
    (hna : Not (c.state = N.accept)) (hnr : Not (c.state = N.reject)) :
    N.step b c =
      let t := N.delta c.state (c.tape c.head) b
      { state := t.nextState, head := applyMove c.head t.move,
        tape := writeTape c.tape c.head t.writeSym } :=
  (N.branch b).step_of_not_halted c hna hnr

/-- Exact `t`-step nondeterministic reachability keeping head strictly below `S` at every step. -/
inductive NondetTM.ReachesInSteps (N : NondetTM) (S : Nat) :
    Nat -> TMCfg N.numStates N.alphaSize -> TMCfg N.numStates N.alphaSize -> Prop where
  | zero {c : TMCfg N.numStates N.alphaSize} :
      c.head < S -> NondetTM.ReachesInSteps N S 0 c c
  | succ {t : Nat} {c1 c2 : TMCfg N.numStates N.alphaSize} (b : Bool) :
      c1.head < S ->
      NondetTM.ReachesInSteps N S t (N.step b c1) c2 ->
      NondetTM.ReachesInSteps N S (t + 1) c1 c2

/-- Space-bounded nondeterministic reachability (some finite step count `t`). -/
def NondetTM.ReachesInSpace (N : NondetTM) (S : Nat)
    (c1 c2 : TMCfg N.numStates N.alphaSize) : Prop :=
  exists t : Nat, N.ReachesInSteps S t c1 c2

/-- Acceptance of input `x` by `N` within tape cells `0 .. S - 1`. -/
def NondetTM.AcceptsInSpace (N : NondetTM) (S : Nat) (x : List Bool) : Prop :=
  exists c : TMCfg N.numStates N.alphaSize,
    N.ReachesInSpace S (initCfg N.hAlpha N.start x) c /\ c.state = N.accept

/-- Endpoint head-bound invariant for `ReachesInSteps`. -/
theorem NondetTM.reachesInSteps_heads {N : NondetTM} {S t : Nat}
    {c1 c2 : TMCfg N.numStates N.alphaSize}
    (h : N.ReachesInSteps S t c1 c2) : c1.head < S /\ c2.head < S := by
  induction h with
  | zero hh => exact And.intro hh hh
  | succ _ hh _ ih => exact And.intro hh ih.2

/-- Transitivity of `ReachesInSteps`. -/
theorem NondetTM.reachesInSteps_trans {N : NondetTM} {S t1 t2 : Nat}
    {c1 c2 c3 : TMCfg N.numStates N.alphaSize}
    (h1 : N.ReachesInSteps S t1 c1 c2) (h2 : N.ReachesInSteps S t2 c2 c3) :
    N.ReachesInSteps S (t1 + t2) c1 c3 := by
  induction h1 with
  | zero _ => simpa only [Nat.zero_add] using h2
  | succ b hh _ ih => rw [Nat.succ_add]; exact NondetTM.ReachesInSteps.succ b hh (ih h2)

/-- Monotonicity of `ReachesInSteps` in the space bound `S`. -/
theorem NondetTM.reachesInSteps_mono {N : NondetTM} {S1 S2 t : Nat}
    {c1 c2 : TMCfg N.numStates N.alphaSize}
    (hle : S1 <= S2) (h : N.ReachesInSteps S1 t c1 c2) : N.ReachesInSteps S2 t c1 c2 := by
  induction h with
  | zero hh => exact NondetTM.ReachesInSteps.zero (Nat.lt_of_lt_of_le hh hle)
  | succ b hh _ ih => exact NondetTM.ReachesInSteps.succ b (Nat.lt_of_lt_of_le hh hle) ih

/-- Cells at index `>= B` (with `S <= B`) are never modified during a space-`S` run. -/
theorem NondetTM.reachesInSteps_tape_ge {N : NondetTM} {S B t : Nat}
    {c1 c2 : TMCfg N.numStates N.alphaSize}
    (hSB : S <= B) (h : N.ReachesInSteps S t c1 c2) :
    forall i, B <= i -> c2.tape i = c1.tape i := by
  induction h with
  | zero _ => intro _ _; rfl
  | @succ t0 ca cb b hh _ ih =>
    intro i hi; rw [ih i hi]; dsimp only [NondetTM.step]
    by_cases hhalt : ca.state = N.accept \/ ca.state = N.reject
    . rw [(N.branch b).step_of_halted ca hhalt]
    . rw [(N.branch b).step_of_not_halted ca (fun h => hhalt (Or.inl h)) (fun h => hhalt (Or.inr h))]
      exact writeTape_ne ca.tape _ (by omega)

/-- Polynomial space bound `polyBound c d n = c * (n + 1)^d + c`. -/
def polyBound (c d n : Nat) : Nat := c * (n + 1) ^ d + c

/-- Monotonicity of `polyBound` in the exponent `d`. -/
theorem polyBound_le_of_exp {c d1 d2 n : Nat} (hd : d1 <= d2) :
    polyBound c d1 n <= polyBound c d2 n := by
  dsimp only [polyBound]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos n) hd)) c

/-- Sum of two polynomial bounds is dominated by a single polynomial bound. -/
theorem polyBound_add_le (c1 d1 c2 d2 n : Nat) :
    polyBound c1 d1 n + polyBound c2 d2 n <= polyBound (c1 + c2) (Nat.max d1 d2) n := by
  have h1 : c1 * (n + 1) ^ d1 <= c1 * (n + 1) ^ (Nat.max d1 d2) :=
    Nat.mul_le_mul_left c1 (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left d1 d2))
  have h2 : c2 * (n + 1) ^ d2 <= c2 * (n + 1) ^ (Nat.max d1 d2) :=
    Nat.mul_le_mul_left c2 (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right d1 d2))
  dsimp only [polyBound]; rw [Nat.add_mul]; omega

/-- Quadratic blowup bound `(polyBound c d n)^2 <= polyBound (4 * c * c) (2 * d) n`. -/
theorem polyBound_sq_le (c d n : Nat) :
    polyBound c d n * polyBound c d n <= polyBound (4 * c * c) (2 * d) n := by
  dsimp only [polyBound]
  have hp1 : 1 <= (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
  have hsq : (n + 1) ^ d * (n + 1) ^ d = (n + 1) ^ (2 * d) := by rw [Nat.two_mul, Nat.pow_add]
  have hle1 : c * (n + 1) ^ d + c <= 2 * c * (n + 1) ^ d := by
    have hc : c <= c * (n + 1) ^ d := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left c hp1
    have h2 : 2 * c * (n + 1) ^ d = c * (n + 1) ^ d + c * (n + 1) ^ d := by rw [Nat.two_mul, Nat.add_mul]
    omega
  have hmul := Nat.mul_le_mul hle1 hle1
  have hrew : (2 * c * (n + 1) ^ d) * (2 * c * (n + 1) ^ d) =
      4 * c * c * ((n + 1) ^ d * (n + 1) ^ d) := by
    calc (2 * c * (n + 1) ^ d) * (2 * c * (n + 1) ^ d)
        = (2 * c) * ((n + 1) ^ d * (2 * c * (n + 1) ^ d)) := Nat.mul_assoc _ _ _
      _ = (2 * c) * ((2 * c) * ((n + 1) ^ d * (n + 1) ^ d)) := by
            congr 1; rw [Nat.mul_left_comm ((n + 1) ^ d) (2 * c) ((n + 1) ^ d)]
      _ = ((2 * c) * (2 * c)) * ((n + 1) ^ d * (n + 1) ^ d) := (Nat.mul_assoc _ _ _).symm
      _ = (4 * c * c) * ((n + 1) ^ d * (n + 1) ^ d) := by
            congr 1
            calc (2 * c) * (2 * c) = 2 * (c * (2 * c)) := Nat.mul_assoc _ _ _
              _ = 2 * (2 * (c * c)) := by congr 1; rw [Nat.mul_left_comm c 2 c]
              _ = (2 * 2) * (c * c) := (Nat.mul_assoc _ _ _).symm
              _ = 4 * c * c := (Nat.mul_assoc 4 c c).symm
  rw [hrew, hsq] at hmul
  exact Nat.le_trans hmul (Nat.le_add_right _ _)

/-- Space bound predicate: `M` keeps its head strictly below `S` through step `t`. -/
def DetTM.RunsInSpace (M : DetTM) (S : Nat) (x : List Bool) (t : Nat) : Prop :=
  forall k : Nat, k <= t -> (M.run k (initCfg M.hAlpha M.start x)).head < S

/-- `M` decides language `L` in deterministic space `S`. -/
def DetTM.DecidesInSpace (M : DetTM) (S : Nat -> Nat) (L : Lang) : Prop :=
  forall x : List Bool,
    exists t : Nat,
      M.RunsInSpace (S x.length) x t /\
      (((M.run t (initCfg M.hAlpha M.start x)).state = M.accept /\ L x) \/
       ((M.run t (initCfg M.hAlpha M.start x)).state = M.reject /\ Not (L x)))

/-- Membership of a binary language `L` in deterministic polynomial space (`PSPACE`). -/
def InPSPACE (L : Lang) : Prop :=
  exists M : DetTM, exists c d : Nat, M.DecidesInSpace (polyBound c d) L

/-- Membership of a binary language `L` in nondeterministic polynomial space (`NPSPACE`). -/
def InNPSPACE (L : Lang) : Prop :=
  exists N : NondetTM, exists c d : Nat,
    forall x : List Bool, L x <-> N.AcceptsInSpace (polyBound c d x.length) x

/-- `PSPACE` is closed under complementation (`co-PSPACE = PSPACE`). -/
theorem inPSPACE_compl {L : Lang} (hL : InPSPACE L) : InPSPACE (fun x => Not (L x)) := by
  cases hL with | intro M h1 => cases h1 with | intro c h2 => cases h2 with | intro d hDec =>
  let M' : DetTM :=
    { numStates := M.numStates, alphaSize := M.alphaSize, hAlpha := M.hAlpha
      start := M.start, accept := M.reject, reject := M.accept
      hAccRej := fun h => M.hAccRej h.symm, delta := M.delta }
  have hstep : forall cfg, M'.step cfg = M.step cfg := by
    intro cfg; dsimp only [DetTM.step, M']; rw [Bool.or_comm]
  have hrun : forall k cfg, M'.run k cfg = M.run k cfg := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro cfg; dsimp only [DetTM.run]; rw [hstep, ih]
  refine Exists.intro M' (Exists.intro c (Exists.intro d ?_))
  intro x; cases hDec x with | intro t ht =>
  refine Exists.intro t (And.intro (fun k hk => by rw [hrun]; exact ht.1 k hk) ?_)
  rw [hrun]
  cases ht.2 with
  | inl ha => exact Or.inr (And.intro ha.1 (fun hnot => hnot ha.2))
  | inr hr => exact Or.inl (And.intro hr.1 hr.2)

/-! ## Section 2: Packed Multi-Tape Step Compiler (`StepMTM` -> `DetTM` / `NondetTM`) -/

/-- Configuration of a `k`-tape machine over alphabet `Fin alpha`. -/
structure MState (k alpha : Nat) where
  -- Head positions of the `k` tapes.
  heads : Fin k -> Nat
  -- Contents of the `k` tapes.
  tapes : Fin k -> Nat -> Fin alpha

/-- Reads the symbol under head `t`. -/
def MState.read {k alpha : Nat} (st : MState k alpha) (t : Fin k) : Fin alpha :=
  st.tapes t (st.heads t)

/-- Writes `v` under head `t`. -/
def MState.write {k alpha : Nat} (st : MState k alpha) (t : Fin k) (v : Fin alpha) :
    MState k alpha :=
  { heads := st.heads
    tapes := fun t' => if t' = t then writeTape (st.tapes t) (st.heads t) v else st.tapes t' }

/-- Moves head `t` by `mv`. -/
def MState.move {k alpha : Nat} (st : MState k alpha) (t : Fin k) (mv : Move) :
    MState k alpha :=
  { heads := fun t' => if t' = t then applyMove (st.heads t) mv else st.heads t'
    tapes := st.tapes }

/-- Atomic write-then-move update on tape `t`. -/
def MState.stepTape {k alpha : Nat} (st : MState k alpha) (t : Fin k) (v : Fin alpha)
    (mv : Move) : MState k alpha :=
  (st.write t v).move t mv

/-- Space bound `S` for a `k`-tape state: all heads `< S` and all cells `>= S` blank. -/
def MState.InSpace {k alpha : Nat} (S : Nat) (st : MState k alpha) : Prop :=
  (forall t : Fin k, st.heads t < S) /\
  (forall (t : Fin k) (i : Nat), S <= i -> (st.tapes t i).val = 0)

/-- Space monotonicity for `MState.InSpace`. -/
theorem MState.inSpace_mono {k alpha S1 S2 : Nat} {st : MState k alpha}
    (hle : S1 <= S2) (h : st.InSpace S1) : st.InSpace S2 :=
  And.intro (fun t => Nat.lt_of_lt_of_le (h.1 t) hle)
    (fun t i hi => h.2 t i (Nat.le_trans hle hi))

/-- `MState.stepTape` preserves `InSpace S` whenever the moved head remains `< S`. -/
theorem MState.inSpace_stepTape {k alpha S : Nat} {st : MState k alpha} (t : Fin k)
    (v : Fin alpha) (mv : Move) (hsp : st.InSpace S) (hmv : applyMove (st.heads t) mv < S) :
    (st.stepTape t v mv).InSpace S := by
  refine And.intro ?_ ?_
  . intro t'; dsimp only [MState.stepTape, MState.move, MState.write]
    by_cases heq : t' = t
    . rw [ite_eq_left heq]; exact hmv
    . rw [ite_eq_right heq]; exact hsp.1 t'
  . intro t' i hi; dsimp only [MState.stepTape, MState.move, MState.write]
    by_cases heq : t' = t
    . rw [ite_eq_left heq, writeTape_ne _ _ (by have := hsp.1 t; omega)]; exact hsp.2 t i hi
    . rw [ite_eq_right heq]; exact hsp.2 t' i hi

/-- Initial `k`-tape state: input `x` on tape `0`, all other tapes blank, all heads at `0`. -/
def initMState {k alpha : Nat} (_hk : 1 <= k) (hAlpha : 3 <= alpha) (x : List Bool) :
    MState k alpha :=
  { heads := fun _ => 0
    tapes := fun t => if t.val = 0 then initTape alpha hAlpha x else fun _ => Fin.mk 0 (by omega) }

/-- `initMState` satisfies `InSpace S` whenever `1 <= S` and `x.length <= S`. -/
theorem initMState_inSpace {k alpha S : Nat} (hk : 1 <= k) (hAlpha : 3 <= alpha) (x : List Bool)
    (hS : 1 <= S) (hx : x.length <= S) : (initMState hk hAlpha x).InSpace S := by
  refine And.intro (fun _ => by dsimp only [initMState]; omega) ?_
  intro t i hi; dsimp only [initMState]
  by_cases ht : t.val = 0
  . rw [ite_eq_left ht]; exact initTape_of_ge hAlpha x i (Nat.le_trans hx hi)
  . rw [ite_eq_right ht]

/-- Single-tape transition result for one `StepMTM` `act` instruction. -/
structure MTMStep (alpha : Nat) where
  -- Symbol written to the active tape cell.
  writeSym : Fin alpha
  -- Head movement on the active tape.
  move : Move
  -- Target instruction index.
  nextPC : Nat
  deriving DecidableEq

/-- Relocatable instruction of a `k`-tape `StepMTM`. -/
inductive RawInstr (k alpha : Nat) : Type where
  | halt (acc : Bool)
  | act (t : Fin k) (fn : Fin alpha -> MTMStep alpha)
  | branchStart (t : Fin k) (nextZero nextPos : Nat)
  | choose (nextFalse nextTrue : Nat)

/-- Returns `true` iff a `RawInstr` has no nondeterministic `choose` branch. -/
def RawInstr.isDet {k alpha : Nat} : RawInstr k alpha -> Bool
  | .choose _ _ => false
  | _ => true

/-- Single-step semantics of `code : List (RawInstr k alpha)` within space `S`. -/
inductive RawStep {k alpha : Nat} (code : List (RawInstr k alpha)) (S : Nat) :
    Nat -> MState k alpha -> Nat -> MState k alpha -> Prop where
  | act {pc : Nat} {t : Fin k} {fn : Fin alpha -> MTMStep alpha} {st : MState k alpha} :
      code[pc]? = some (.act t fn) -> st.InSpace S ->
      applyMove (st.heads t) (fn (st.read t)).move < S ->
      RawStep code S pc st (fn (st.read t)).nextPC
        (st.stepTape t (fn (st.read t)).writeSym (fn (st.read t)).move)
  | branchStart {pc nextZero nextPos : Nat} {t : Fin k} {st : MState k alpha} :
      code[pc]? = some (.branchStart t nextZero nextPos) -> st.InSpace S ->
      RawStep code S pc st (if st.heads t = 0 then nextZero else nextPos) st
  | choose {pc nextFalse nextTrue : Nat} {st : MState k alpha} (b : Bool) :
      code[pc]? = some (.choose nextFalse nextTrue) -> st.InSpace S ->
      RawStep code S pc st (if b then nextTrue else nextFalse) st

/-- Multi-step execution of `code` taking exactly `n` steps within space `S`. -/
inductive RawExec {k alpha : Nat} (code : List (RawInstr k alpha)) (S : Nat) :
    Nat -> Nat -> MState k alpha -> Nat -> MState k alpha -> Prop where
  | zero {pc : Nat} {st : MState k alpha} : st.InSpace S -> RawExec code S 0 pc st pc st
  | succ {n pc1 pc2 pc3 : Nat} {st1 st2 st3 : MState k alpha} :
      RawStep code S pc1 st1 pc2 st2 ->
      RawExec code S n pc2 st2 pc3 st3 ->
      RawExec code S (n + 1) pc1 st1 pc3 st3

/-- Transitivity of `RawExec`. -/
theorem RawExec.trans {k alpha S n1 n2 pc1 pc2 pc3 : Nat} {code : List (RawInstr k alpha)}
    {st1 st2 st3 : MState k alpha}
    (h1 : RawExec code S n1 pc1 st1 pc2 st2) (h2 : RawExec code S n2 pc2 st2 pc3 st3) :
    RawExec code S (n1 + n2) pc1 st1 pc3 st3 := by
  induction h1 with
  | zero _ => simpa only [Nat.zero_add] using h2
  | succ hs _ ih => rw [Nat.succ_add]; exact RawExec.succ hs (ih h2)

/-- Complete `k`-tape step machine ready for single-tape compilation. -/
structure StepMTM (k alpha : Nat) where
  -- At least one tape (tape `0` holds the input).
  hk : 1 <= k
  -- Alphabet supports blank (`0`), `false` (`1`), and `true` (`2`).
  hAlpha : 3 <= alpha
  -- Flat instruction list.
  code : List (RawInstr k alpha)
  -- Entry instruction index.
  start : Nat

/-- A `StepMTM` is deterministic if every instruction in `code` is deterministic. -/
def StepMTM.IsDet {k alpha : Nat} (M : StepMTM k alpha) : Prop :=
  forall (pc : Nat) (ins : RawInstr k alpha), M.code[pc]? = some ins -> ins.isDet = true

/-! ### Packed Single-Tape Alphabet `Fin (2 * (2 * alpha)^k)` and `O(k * code.length)` States -/

/-- Packed single-tape alphabet size `2 * (2 * alpha)^k`. -/
def packAlpha (k alpha : Nat) : Nat := 2 * (2 * alpha) ^ k

private theorem packAlpha_ge_three {k alpha : Nat} (hk : 1 <= k) (hAlpha : 3 <= alpha) :
    3 <= packAlpha k alpha := by
  dsimp only [packAlpha]
  have h1 : (2 * alpha) ^ 1 <= (2 * alpha) ^ k := Nat.pow_le_pow_right (by omega) hk
  rw [Nat.pow_one] at h1; omega

private def packTracks (alpha : Nat) : (k : Nat) -> (Fin k -> Bool) -> (Fin k -> Fin alpha) -> Nat
  | 0, _, _ => 0
  | k + 1, hs, ss =>
      (ss (Fin.mk 0 (Nat.zero_lt_succ k))).val +
      b2n (hs (Fin.mk 0 (Nat.zero_lt_succ k))) * alpha +
      (2 * alpha) * packTracks alpha k (fun i => hs i.succ) (fun i => ss i.succ)

private theorem packTracks_lt (alpha : Nat) :
    forall (k : Nat) (hs : Fin k -> Bool) (ss : Fin k -> Fin alpha),
      packTracks alpha k hs ss < (2 * alpha) ^ k := by
  intro k; induction k with
  | zero => intro _ _; exact Nat.zero_lt_one
  | succ k ih =>
    intro hs ss; dsimp only [packTracks]
    have hrest := ih (fun i => hs i.succ) (fun i => ss i.succ)
    have hd : (ss (Fin.mk 0 (Nat.zero_lt_succ k))).val +
        b2n (hs (Fin.mk 0 (Nat.zero_lt_succ k))) * alpha < 2 * alpha := by
      have hs0 := (ss (Fin.mk 0 (Nat.zero_lt_succ k))).isLt
      cases hs (Fin.mk 0 (Nat.zero_lt_succ k)) <;> dsimp only [b2n] <;> omega
    have hpow : (2 * alpha) ^ (k + 1) = (2 * alpha) * (2 * alpha) ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hmul : (2 * alpha) * (packTracks alpha k (fun i => hs i.succ) (fun i => ss i.succ) + 1) <=
        (2 * alpha) * (2 * alpha) ^ k := Nat.mul_le_mul_left (2 * alpha) hrest
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega

private def unpackHead (alpha : Nat) : (k : Nat) -> Nat -> Fin k -> Bool
  | 0, _, i => Fin.elim0 i
  | k + 1, code, i =>
      if _ : i.val = 0 then decide (alpha <= code % (2 * alpha))
      else unpackHead alpha k (code / (2 * alpha)) (Fin.mk (i.val - 1) (by omega))

private def unpackSym (alpha : Nat) (hAlpha : 0 < alpha) : (k : Nat) -> Nat -> Fin k -> Fin alpha
  | 0, _, i => Fin.elim0 i
  | k + 1, code, i =>
      if _ : i.val = 0 then Fin.mk ((code % (2 * alpha)) % alpha) (Nat.mod_lt _ hAlpha)
      else unpackSym alpha hAlpha k (code / (2 * alpha)) (Fin.mk (i.val - 1) (by omega))

private theorem unpack_packTracks (alpha : Nat) (hAlpha : 0 < alpha) :
    forall (k : Nat) (hs : Fin k -> Bool) (ss : Fin k -> Fin alpha) (t : Fin k),
      unpackHead alpha k (packTracks alpha k hs ss) t = hs t /\
      unpackSym alpha hAlpha k (packTracks alpha k hs ss) t = ss t := by
  intro k; induction k with
  | zero => intro _ _ t; exact Fin.elim0 t
  | succ k ih =>
    intro hs ss t; dsimp only [packTracks]
    let d := (ss (Fin.mk 0 (Nat.zero_lt_succ k))).val +
      b2n (hs (Fin.mk 0 (Nat.zero_lt_succ k))) * alpha
    have hd : d < 2 * alpha := by
      dsimp only [d]; have hs0 := (ss (Fin.mk 0 (Nat.zero_lt_succ k))).isLt
      cases hs (Fin.mk 0 (Nat.zero_lt_succ k)) <;> dsimp only [b2n] <;> omega
    have h2a : 0 < 2 * alpha := by omega
    have hmod : (d + 2 * alpha * packTracks alpha k (fun i => hs i.succ) (fun i => ss i.succ)) %
        (2 * alpha) = d := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    have hdiv : (d + 2 * alpha * packTracks alpha k (fun i => hs i.succ) (fun i => ss i.succ)) /
        (2 * alpha) = packTracks alpha k (fun i => hs i.succ) (fun i => ss i.succ) := by
      rw [Nat.add_mul_div_left _ _ h2a, Nat.div_eq_of_lt hd, Nat.zero_add]
    by_cases ht : t.val = 0
    . have ht0 : t = Fin.mk 0 (Nat.zero_lt_succ k) := Fin.ext ht
      subst ht0; dsimp only [unpackHead, unpackSym]
      rw [dite_left rfl, dite_left rfl]
      have hs0 := (ss (Fin.mk 0 (Nat.zero_lt_succ k))).isLt
      refine And.intro ?_ ?_
      . rw [hmod]
        cases hval : hs (Fin.mk 0 (Nat.zero_lt_succ k))
        . exact decide_eq_false (by dsimp only [d]; rw [hval]; dsimp only [b2n]; omega)
        . exact decide_eq_true (by dsimp only [d]; rw [hval]; dsimp only [b2n]; omega)
      . apply Fin.ext; dsimp only []; rw [hmod]
        cases hval : hs (Fin.mk 0 (Nat.zero_lt_succ k))
        . dsimp only [d]; rw [hval]; dsimp only [b2n]; rw [Nat.zero_mul, Nat.add_zero]; exact Nat.mod_eq_of_lt hs0
        . dsimp only [d]; rw [hval]; dsimp only [b2n]; rw [Nat.one_mul, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hs0
    . dsimp only [unpackHead, unpackSym]
      rw [dite_right ht, dite_right ht, hdiv]
      have hsucc : (Fin.mk (t.val - 1) (by omega) : Fin k).succ = t := Fin.ext (by dsimp [Fin.succ]; omega)
      have hr := ih (fun i => hs i.succ) (fun i => ss i.succ) (Fin.mk (t.val - 1) (by omega))
      rw [hsucc] at hr; exact hr

private def packCell (k alpha : Nat) (isStart : Bool)
    (hs : Fin k -> Bool) (ss : Fin k -> Fin alpha) : Fin (packAlpha k alpha) :=
  Fin.mk (packTracks alpha k hs ss + b2n isStart * (2 * alpha) ^ k) (by
    dsimp only [packAlpha]; have hlt := packTracks_lt alpha k hs ss
    cases isStart <;> dsimp only [b2n] <;> omega)

private def cellIsStart {k alpha : Nat} (a : Fin (packAlpha k alpha)) : Bool :=
  decide ((2 * alpha) ^ k <= a.val)

private def cellHead {k alpha : Nat} (a : Fin (packAlpha k alpha)) (t : Fin k) : Bool :=
  unpackHead alpha k (a.val % (2 * alpha) ^ k) t

private def cellSym {k alpha : Nat} (hAlpha : 0 < alpha) (a : Fin (packAlpha k alpha)) (t : Fin k) :
    Fin alpha :=
  unpackSym alpha hAlpha k (a.val % (2 * alpha) ^ k) t

private theorem unpack_packCell {k alpha : Nat} (hAlpha : 0 < alpha)
    (isStart : Bool) (hs : Fin k -> Bool) (ss : Fin k -> Fin alpha) :
    cellIsStart (packCell k alpha isStart hs ss) = isStart /\
    (forall t, cellHead (packCell k alpha isStart hs ss) t = hs t) /\
    (forall t, cellSym hAlpha (packCell k alpha isStart hs ss) t = ss t) := by
  have hlt := packTracks_lt alpha k hs ss
  have hmod : (packCell k alpha isStart hs ss).val % (2 * alpha) ^ k = packTracks alpha k hs ss := by
    dsimp only [packCell]
    cases isStart <;> dsimp only [b2n]
    . rw [Nat.zero_mul, Nat.add_zero]; exact Nat.mod_eq_of_lt hlt
    . rw [Nat.one_mul, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hlt
  refine And.intro ?_ (And.intro ?_ ?_)
  . dsimp only [cellIsStart, packCell]
    cases isStart <;> dsimp only [b2n]
    . exact decide_eq_false (by omega)
    . exact decide_eq_true (by omega)
  . intro t; dsimp only [cellHead]; rw [hmod]; exact (unpack_packTracks alpha hAlpha k hs ss t).1
  . intro t; dsimp only [cellSym]; rw [hmod]; exact (unpack_packTracks alpha hAlpha k hs ss t).2

private theorem packCell_of_lt_alpha {k alpha : Nat} (hk : 1 <= k) (hAlpha : 0 < alpha)
    (a : Fin (packAlpha k alpha)) (hlt : a.val < alpha) :
    a = packCell k alpha false (fun _ => false)
      (fun t => if t.val = 0 then Fin.mk a.val hlt else Fin.mk 0 hAlpha) := by
  have hpt : forall m : Nat, packTracks alpha (m + 1) (fun _ => false)
      (fun t => if t.val = 0 then Fin.mk a.val hlt else Fin.mk 0 hAlpha) = a.val := by
    intro m; dsimp only [packTracks, b2n]
    rw [ite_eq_left rfl, Nat.zero_mul, Nat.add_zero]
    have hzero : forall j : Nat, packTracks alpha j (fun _ => false) (fun _ => Fin.mk 0 hAlpha) = 0 := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => dsimp only [packTracks, b2n]; rw [ih]; omega
    have hfun : (fun i : Fin m => if i.succ.val = 0 then Fin.mk a.val hlt else Fin.mk 0 hAlpha) =
        (fun _ => Fin.mk 0 hAlpha) := by funext i; exact ite_eq_right (Nat.succ_ne_zero i.val)
    rw [hfun, hzero m]; dsimp only []; omega
  apply Fin.ext; dsimp only [packCell, b2n]; rw [Nat.zero_mul, Nat.add_zero]
  cases k with | zero => omega | succ m => exact (hpt m).symm

private inductive MTMState (k numPCs : Nat) : Type where
  | init | enter (pc : Fin numPCs) | seek (pc : Fin numPCs)
  | setHead (t : Fin k) (next : Fin numPCs) | rewindTo (next : Fin numPCs) | acc | rej
  deriving DecidableEq

private def mtmNumStates (k numPCs : Nat) : Nat := 3 + 3 * numPCs + k * numPCs

private def MTMState.toFin {k numPCs : Nat} : MTMState k numPCs -> Fin (mtmNumStates k numPCs)
  | .init => Fin.mk 0 (by dsimp only [mtmNumStates]; omega)
  | .enter pc => Fin.mk (1 + pc.val) (by dsimp only [mtmNumStates]; omega)
  | .seek pc => Fin.mk (1 + numPCs + pc.val) (by dsimp only [mtmNumStates]; omega)
  | .rewindTo next => Fin.mk (1 + 2 * numPCs + next.val) (by dsimp only [mtmNumStates]; omega)
  | .setHead t next => Fin.mk (1 + 3 * numPCs + t.val * numPCs + next.val) (by
      dsimp only [mtmNumStates]
      have hmul : (t.val + 1) * numPCs <= k * numPCs := Nat.mul_le_mul_right numPCs t.isLt
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega)
  | .acc => Fin.mk (1 + 3 * numPCs + k * numPCs) (by dsimp only [mtmNumStates]; omega)
  | .rej => Fin.mk (2 + 3 * numPCs + k * numPCs) (by dsimp only [mtmNumStates]; omega)

private def MTMState.ofFin {k numPCs : Nat} (hnp : 0 < numPCs)
    (st : Fin (mtmNumStates k numPCs)) : MTMState k numPCs :=
  if st.val = 0 then .init
  else if h1 : st.val < 1 + numPCs then .enter (Fin.mk (st.val - 1) (by omega))
  else if h2 : st.val < 1 + 2 * numPCs then .seek (Fin.mk (st.val - (1 + numPCs)) (by omega))
  else if h3 : st.val < 1 + 3 * numPCs then .rewindTo (Fin.mk (st.val - (1 + 2 * numPCs)) (by omega))
  else if h4 : st.val < 1 + 3 * numPCs + k * numPCs then
    let off := st.val - (1 + 3 * numPCs)
    .setHead (Fin.mk (off / numPCs) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)))
             (Fin.mk (off % numPCs) (Nat.mod_lt _ hnp))
  else if st.val = 1 + 3 * numPCs + k * numPCs then .acc
  else .rej

private theorem MTMState.ofFin_toFin {k numPCs : Nat} (hnp : 0 < numPCs) (s : MTMState k numPCs) :
    MTMState.ofFin hnp s.toFin = s := by
  cases s with
  | init => rfl
  | enter pc =>
    dsimp only [MTMState.ofFin, MTMState.toFin]
    rw [ite_eq_right (by omega), dite_left (by omega)]; congr 1; apply Fin.ext; dsimp only []; omega
  | seek pc =>
    dsimp only [MTMState.ofFin, MTMState.toFin]
    rw [ite_eq_right (by omega), dite_right (by omega), dite_left (by omega)]
    congr 1; apply Fin.ext; dsimp only []; omega
  | rewindTo next =>
    dsimp only [MTMState.ofFin, MTMState.toFin]
    rw [ite_eq_right (by omega), dite_right (by omega), dite_right (by omega), dite_left (by omega)]
    congr 1; apply Fin.ext; dsimp only []; omega
  | setHead t next =>
    dsimp only [MTMState.ofFin, MTMState.toFin]
    have hmul : (t.val + 1) * numPCs <= k * numPCs := Nat.mul_le_mul_right numPCs t.isLt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [ite_eq_right (by omega), dite_right (by omega), dite_right (by omega),
        dite_right (by omega), dite_left (by omega)]
    have hsub : 1 + 3 * numPCs + t.val * numPCs + next.val - (1 + 3 * numPCs) =
        next.val + numPCs * t.val := by rw [Nat.mul_comm numPCs t.val]; omega
    congr 1
    . apply Fin.ext; dsimp only []; rw [hsub, Nat.add_mul_div_left _ _ hnp, Nat.div_eq_of_lt next.isLt, Nat.zero_add]
    . apply Fin.ext; dsimp only []; rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt next.isLt]
  | acc =>
    dsimp only [MTMState.ofFin, MTMState.toFin]
    rw [ite_eq_right (by omega), dite_right (by omega), dite_right (by omega),
        dite_right (by omega), dite_right (by omega), ite_eq_left rfl]
  | rej =>
    dsimp only [MTMState.ofFin, MTMState.toFin]
    rw [ite_eq_right (by omega), dite_right (by omega), dite_right (by omega),
        dite_right (by omega), dite_right (by omega), ite_eq_right (by omega)]

private theorem MTMState.toFin_ne {k numPCs : Nat} (hnp : 0 < numPCs)
    {s1 s2 : MTMState k numPCs} (hne : Not (s1 = s2)) : Not (s1.toFin = s2.toFin) :=
  fun heq => hne (by rw [<- MTMState.ofFin_toFin hnp s1, heq, MTMState.ofFin_toFin hnp])

private def clampPC (len pc : Nat) : Fin (len + 1) :=
  if h : pc < len then Fin.mk pc (Nat.lt_succ_of_lt h) else Fin.mk len (Nat.lt_succ_self len)

/-- Compiles a `k`-tape `StepMTM` into a single-tape `NondetTM` using `O(k * code.length)` states
    and preserving exact space `S`. -/
def StepMTM.compileNondet {k alpha : Nat} (M : StepMTM k alpha) : NondetTM :=
  let numPCs := M.code.length + 1
  let hnp : 0 < numPCs := Nat.zero_lt_succ M.code.length
  let hApos : 0 < alpha := by have := M.hAlpha; omega
  { numStates := mtmNumStates k numPCs
    alphaSize := packAlpha k alpha
    hAlpha := packAlpha_ge_three M.hk M.hAlpha
    start := (MTMState.init : MTMState k numPCs).toFin
    accept := (MTMState.acc : MTMState k numPCs).toFin
    reject := (MTMState.rej : MTMState k numPCs).toFin
    hAccRej := MTMState.toFin_ne hnp (fun h => by cases h)
    delta := fun st a b =>
      let isS := cellIsStart a
      let hs := cellHead a
      let ss := cellSym hApos a
      match MTMState.ofFin hnp st with
      | .init =>
        { nextState := (MTMState.enter (clampPC M.code.length M.start)).toFin
          writeSym := packCell k alpha true (fun _ => true) ss, move := .stay }
      | .enter pc =>
        match M.code[pc.val]? with
        | some (.halt true) => { nextState := MTMState.acc.toFin, writeSym := a, move := .stay }
        | some (.halt false) => { nextState := MTMState.rej.toFin, writeSym := a, move := .stay }
        | some (.choose nF nT) =>
          { nextState := (MTMState.enter (clampPC M.code.length (if b then nT else nF))).toFin
            writeSym := a, move := .stay }
        | some (.branchStart t nZ nP) =>
          { nextState := (MTMState.enter (clampPC M.code.length (if hs t then nZ else nP))).toFin
            writeSym := a, move := .stay }
        | some (.act _ _) => { nextState := (MTMState.seek pc).toFin, writeSym := a, move := .stay }
        | none => { nextState := MTMState.rej.toFin, writeSym := a, move := .stay }
      | .seek pc =>
        match M.code[pc.val]? with
        | some (.act t fn) =>
          if hs t then
            let tr := fn (ss t)
            let ss' := fun t' => if t' = t then tr.writeSym else ss t'
            let next := clampPC M.code.length tr.nextPC
            match tr.move with
            | .stay =>
              { nextState := (MTMState.rewindTo next).toFin
                writeSym := packCell k alpha isS hs ss', move := .stay }
            | .left =>
              if isS then
                { nextState := (MTMState.rewindTo next).toFin
                  writeSym := packCell k alpha isS hs ss', move := .stay }
              else
                { nextState := (MTMState.setHead t next).toFin
                  writeSym := packCell k alpha isS (fun t' => if t' = t then false else hs t') ss'
                  move := .left }
            | .right =>
              { nextState := (MTMState.setHead t next).toFin
                writeSym := packCell k alpha isS (fun t' => if t' = t then false else hs t') ss'
                move := .right }
          else
            { nextState := (MTMState.seek pc).toFin, writeSym := a, move := .right }
        | _ => { nextState := MTMState.rej.toFin, writeSym := a, move := .stay }
      | .setHead t next =>
        { nextState := (MTMState.rewindTo next).toFin
          writeSym := packCell k alpha isS (fun t' => if t' = t then true else hs t') ss
          move := .stay }
      | .rewindTo next =>
        if isS then { nextState := (MTMState.enter next).toFin, writeSym := a, move := .stay }
        else { nextState := (MTMState.rewindTo next).toFin, writeSym := a, move := .left }
      | .acc => { nextState := st, writeSym := a, move := .stay }
      | .rej => { nextState := st, writeSym := a, move := .stay } }

/-- Deterministic single-tape projection of a `StepMTM`. -/
def StepMTM.compileDet {k alpha : Nat} (M : StepMTM k alpha) : DetTM :=
  M.compileNondet.branch false

/-- Packed single-tape image of a `k`-tape `MState`. -/
def encodeMTape {k alpha : Nat} (st : MState k alpha) : Nat -> Fin (packAlpha k alpha) :=
  fun i => packCell k alpha (decide (i = 0)) (fun t => decide (st.heads t = i)) (fun t => st.tapes t i)

private def DetRunBound (M : DetTM) (S d : Nat) (c1 c2 : TMCfg M.numStates M.alphaSize) : Prop :=
  (forall j, j <= d -> (M.run j c1).head < S) /\ M.run d c1 = c2

private theorem detRunBound_step {M : DetTM} {S : Nat} {c1 c2 : TMCfg M.numStates M.alphaSize}
    (h1 : c1.head < S) (h2 : c2.head < S) (hs : M.step c1 = c2) : DetRunBound M S 1 c1 c2 :=
  And.intro (fun j hj => by
    cases j with
    | zero => exact h1
    | succ j => cases j with
      | zero => dsimp only [DetTM.run]; rw [hs]; exact h2
      | succ _ => omega)
    (by dsimp only [DetTM.run]; exact hs)

private theorem detRunBound_trans {M : DetTM} {S d1 d2 : Nat}
    {c1 c2 c3 : TMCfg M.numStates M.alphaSize}
    (h1 : DetRunBound M S d1 c1 c2) (h2 : DetRunBound M S d2 c2 c3) :
    DetRunBound M S (d1 + d2) c1 c3 :=
  And.intro
    (fun j hj => by
      by_cases hle : j <= d1
      . exact h1.1 j hle
      . have hje : j = d1 + (j - d1) := by omega
        rw [hje, M.run_add, h1.2]; exact h2.1 (j - d1) (by omega))
    (by rw [M.run_add, h1.2, h2.2])

private theorem detRunBound_to_reaches {N : NondetTM} {S d : Nat} {b : Bool}
    {c1 c2 : TMCfg N.numStates N.alphaSize} (h : DetRunBound (N.branch b) S d c1 c2) :
    N.ReachesInSteps S d c1 c2 := by
  induction d generalizing c1 with
  | zero => rw [<- h.2]; exact NondetTM.ReachesInSteps.zero (h.1 0 (Nat.le_refl 0))
  | succ d ih =>
    exact NondetTM.ReachesInSteps.succ b (h.1 0 (Nat.zero_le _))
      (ih (And.intro (fun j hj => h.1 (j + 1) (Nat.succ_le_succ hj)) h.2))

private theorem compileNondet_init_step {k alpha : Nat} (M : StepMTM k alpha) (x : List Bool) (b : Bool) :
    M.compileNondet.step b
      (initCfg M.compileNondet.hAlpha M.compileNondet.start x) =
    { state := (MTMState.enter (clampPC M.code.length M.start)).toFin
      head := 0, tape := encodeMTape (initMState M.hk M.hAlpha x) } := by
  have hnp : 0 < M.code.length + 1 := Nat.zero_lt_succ _
  have hApos : 0 < alpha := by have := M.hAlpha; omega
  have hna : Not ((initCfg M.compileNondet.hAlpha M.compileNondet.start x).state = M.compileNondet.accept) := by
    dsimp only [StepMTM.compileNondet, initCfg]; exact MTMState.toFin_ne hnp (fun h => by cases h)
  have hnr : Not ((initCfg M.compileNondet.hAlpha M.compileNondet.start x).state = M.compileNondet.reject) := by
    dsimp only [StepMTM.compileNondet, initCfg]; exact MTMState.toFin_ne hnp (fun h => by cases h)
  rw [M.compileNondet.step_of_not_halted b _ hna hnr]
  dsimp only [StepMTM.compileNondet, initCfg]
  rw [MTMState.ofFin_toFin hnp]; dsimp only [applyMove]; congr 1; funext i
  have hlta : (initTape (packAlpha k alpha) (packAlpha_ge_three M.hk M.hAlpha) x i).val < alpha :=
    Nat.lt_of_lt_of_le (initTape_lt_three _ x i) M.hAlpha
  have hpack := packCell_of_lt_alpha M.hk hApos (initTape (packAlpha k alpha) _ x i) hlta
  by_cases hi : i = 0
  . subst hi; rw [writeTape_self]; dsimp only [encodeMTape, initMState]
    congr 1; funext t; rw [hpack, (unpack_packCell hApos _ _ _).2.2]
    by_cases ht : t.val = 0
    . rw [ite_eq_left ht, ite_eq_left ht]; apply Fin.ext; exact initTape_val_eq _ _ x 0
    . rw [ite_eq_right ht, ite_eq_right ht]
  . rw [writeTape_ne _ _ hi]; dsimp only [encodeMTape, initMState]
    rw [hpack, decide_eq_false hi]
    have hf : (fun _ : Fin k => decide (0 = i)) = (fun _ : Fin k => false) := by
      funext _; exact decide_eq_false (fun h => hi h.symm)
    rw [hf]; congr 1; funext t
    by_cases ht : t.val = 0
    . rw [ite_eq_left ht, ite_eq_left ht]; apply Fin.ext; exact initTape_val_eq _ _ x i
    . rw [ite_eq_right ht, ite_eq_right ht]

private theorem compileNondet_step_indep_of_det {k alpha : Nat} (M : StepMTM k alpha)
    (hdet : M.IsDet) (c : TMCfg (mtmNumStates k (M.code.length + 1)) (packAlpha k alpha))
    (b : Bool) : M.compileNondet.step b c = M.compileDet.step c := by
  have hnp : 0 < M.code.length + 1 := Nat.zero_lt_succ _
  dsimp only [NondetTM.step, StepMTM.compileDet]
  by_cases hh : c.state = M.compileNondet.accept \/ c.state = M.compileNondet.reject
  . rw [(M.compileNondet.branch b).step_of_halted c hh,
        (M.compileNondet.branch false).step_of_halted c hh]
  . rw [(M.compileNondet.branch b).step_of_not_halted c (fun h => hh (Or.inl h)) (fun h => hh (Or.inr h)),
        (M.compileNondet.branch false).step_of_not_halted c (fun h => hh (Or.inl h)) (fun h => hh (Or.inr h))]
    dsimp only [NondetTM.branch, StepMTM.compileNondet]
    split
    . rfl
    . rename_i pc _
      split
      . rfl
      . rfl
      . rename_i nF nT hc
        have hd := hdet pc.val (.choose nF nT) hc; dsimp only [RawInstr.isDet] at hd; cases hd
      . rfl
      . rfl
      . rfl
    . rfl
    . rfl
    . rfl
    . rfl
    . rfl

private theorem compileNondet_rewind_step {k alpha : Nat} (M : StepMTM k alpha)
    (next : Fin (M.code.length + 1)) (st : MState k alpha) (p : Nat) (b : Bool) :
    M.compileNondet.step b
      { state := (MTMState.rewindTo next).toFin, head := p, tape := encodeMTape st } =
    if p = 0 then { state := (MTMState.enter next).toFin, head := 0, tape := encodeMTape st }
    else { state := (MTMState.rewindTo next).toFin, head := p - 1, tape := encodeMTape st } := by
  have hnp : 0 < M.code.length + 1 := Nat.zero_lt_succ _
  have hApos : 0 < alpha := by have := M.hAlpha; omega
  rw [M.compileNondet.step_of_not_halted b _
    (by dsimp only [StepMTM.compileNondet]; exact MTMState.toFin_ne hnp (fun h => by cases h))
    (by dsimp only [StepMTM.compileNondet]; exact MTMState.toFin_ne hnp (fun h => by cases h))]
  dsimp only [StepMTM.compileNondet]; rw [MTMState.ofFin_toFin hnp]; dsimp only []
  have his : cellIsStart (encodeMTape st p) = decide (p = 0) := (unpack_packCell hApos _ _ _).1
  rw [his]
  by_cases hp : p = 0
  . subst hp; rw [decide_eq_true rfl, ite_eq_left rfl, ite_eq_left rfl, writeTape_same]; rfl
  . rw [decide_eq_false hp, ite_eq_right (by decide), ite_eq_right hp, writeTape_same]; rfl

private theorem compileNondet_rewind_bound {k alpha S : Nat} (M : StepMTM k alpha)
    (next : Fin (M.code.length + 1)) (st : MState k alpha) (p : Nat) (hp : p < S) (b : Bool) :
    DetRunBound (M.compileNondet.branch b) S (p + 1)
      { state := (MTMState.rewindTo next).toFin, head := p, tape := encodeMTape st }
      { state := (MTMState.enter next).toFin, head := 0, tape := encodeMTape st } := by
  induction p with
  | zero =>
    exact detRunBound_step hp hp (by
      have hs := compileNondet_rewind_step M next st 0 b; rw [ite_eq_left rfl] at hs; exact hs)
  | succ p ih =>
    have hs := compileNondet_rewind_step M next st (p + 1) b
    rw [ite_eq_right (Nat.succ_ne_zero p)] at hs
    have h1 : DetRunBound (M.compileNondet.branch b) S 1
        { state := (MTMState.rewindTo next).toFin, head := p + 1, tape := encodeMTape st }
        { state := (MTMState.rewindTo next).toFin, head := p, tape := encodeMTape st } :=
      detRunBound_step hp (Nat.lt_of_succ_lt hp) hs
    simpa only [Nat.add_comm 1 (p + 1)] using detRunBound_trans h1 (ih (Nat.lt_of_succ_lt hp))

private theorem compileNondet_seek_step_lt {k alpha : Nat} (M : StepMTM k alpha)
    (pc : Fin (M.code.length + 1)) (t : Fin k) (fn : Fin alpha -> MTMStep alpha)
    (hc : M.code[pc.val]? = some (.act t fn)) (st : MState k alpha)
    (p : Nat) (hne : Not (st.heads t = p)) (b : Bool) :
    M.compileNondet.step b
      { state := (MTMState.seek pc).toFin, head := p, tape := encodeMTape st } =
    { state := (MTMState.seek pc).toFin, head := p + 1, tape := encodeMTape st } := by
  have hnp : 0 < M.code.length + 1 := Nat.zero_lt_succ _
  have hApos : 0 < alpha := by have := M.hAlpha; omega
  rw [M.compileNondet.step_of_not_halted b _
    (by dsimp only [StepMTM.compileNondet]; exact MTMState.toFin_ne hnp (fun h => by cases h))
    (by dsimp only [StepMTM.compileNondet]; exact MTMState.toFin_ne hnp (fun h => by cases h))]
  dsimp only [StepMTM.compileNondet]; rw [MTMState.ofFin_toFin hnp]; dsimp only []; rw [hc]; dsimp only []
  have hhd : cellHead (encodeMTape st p) t = false := by
    dsimp only [encodeMTape]; rw [(unpack_packCell hApos _ _ _).2.1]; exact decide_eq_false hne
  rw [hhd, ite_eq_right (by decide), writeTape_same]; rfl

private theorem compileNondet_seek_bound {k alpha S : Nat} (M : StepMTM k alpha)
    (pc : Fin (M.code.length + 1)) (t : Fin k) (fn : Fin alpha -> MTMStep alpha)
    (hc : M.code[pc.val]? = some (.act t fn)) (st : MState k alpha) (hht : st.heads t < S)
    (b : Bool) : forall d p, p + d = st.heads t ->
      DetRunBound (M.compileNondet.branch b) S d
        { state := (MTMState.seek pc).toFin, head := p, tape := encodeMTape st }
        { state := (MTMState.seek pc).toFin, head := st.heads t, tape := encodeMTape st } := by
  intro d; induction d with
  | zero =>
    intro p hp; have hpe : p = st.heads t := by omega
    subst hpe
    exact And.intro (fun j hj => by cases j with | zero => exact hht | succ _ => omega) rfl
  | succ d ih =>
    intro p hp
    have hs := compileNondet_seek_step_lt M pc t fn hc st p (by omega) b
    have h1 := detRunBound_step (S := S) (by dsimp only []; omega) (by dsimp only []; omega) hs
    have htr := detRunBound_trans h1 (ih (p + 1) (by omega))
    rw [Nat.add_comm 1 d] at htr; exact htr

private theorem encodeMTape_write {k alpha : Nat} (st : MState k alpha) (t : Fin k) (v : Fin alpha) :
    writeTape (encodeMTape st) (st.heads t)
      (packCell k alpha (decide (st.heads t = 0))
        (fun t' => decide (st.heads t' = st.heads t))
        (fun t' => if t' = t then v else st.tapes t' (st.heads t))) =
    encodeMTape (st.write t v) := by
  funext i; by_cases hi : i = st.heads t
  . subst hi; rw [writeTape_self]; dsimp only [encodeMTape, MState.write]
    congr 1; funext t'; by_cases ht : t' = t
    . subst ht; rw [ite_eq_left rfl, ite_eq_left rfl, writeTape_self]
    . rw [ite_eq_right ht, ite_eq_right ht]
  . rw [writeTape_ne _ _ hi]; dsimp only [encodeMTape, MState.write]
    congr 1; funext t'; by_cases ht : t' = t
    . subst ht; rw [ite_eq_left rfl, writeTape_ne _ _ hi]
    . rw [ite_eq_right ht]

private theorem encodeMTape_move_two {k alpha : Nat} (st : MState k alpha) (t : Fin k)
    (v : Fin alpha) (mv : Move) (hne : Not (applyMove (st.heads t) mv = st.heads t)) :
    let h0 := st.heads t
    let h1 := applyMove h0 mv
    let t1 := writeTape (encodeMTape st) h0
      (packCell k alpha (decide (h0 = 0))
        (fun t' => if t' = t then false else decide (st.heads t' = h0))
        (fun t' => if t' = t then v else st.tapes t' h0))
    writeTape t1 h1
      (packCell k alpha (decide (h1 = 0))
        (fun t' => if t' = t then true else decide (st.heads t' = h1))
        (fun t' => st.tapes t' h1)) =
    encodeMTape (st.stepTape t v mv) := by
  intro h0 h1 t1; funext i; dsimp only [encodeMTape, MState.stepTape, MState.move, MState.write]
  by_cases hi1 : i = h1
  . subst hi1; rw [writeTape_self]; congr 1
    . funext t'; by_cases ht : t' = t
      . subst ht; rw [ite_eq_left rfl]; simp only [ite_true]; exact (decide_eq_true rfl).symm
      . rw [ite_eq_right ht]; simp only [ite_eq_right ht]
    . funext t'; by_cases ht : t' = t
      . subst ht; rw [ite_eq_left rfl, writeTape_ne _ _ hne]
      . rw [ite_eq_right ht]
  . rw [writeTape_ne _ _ hi1]; dsimp only [t1]
    by_cases hi0 : i = h0
    . subst hi0; rw [writeTape_self]; congr 1
      . funext t'; by_cases ht : t' = t
        . subst ht; rw [ite_eq_left rfl]; simp only [ite_true]; exact (decide_eq_false hne).symm
        . rw [ite_eq_right ht]; simp only [ite_eq_right ht]
      . funext t'; by_cases ht : t' = t
        . subst ht; rw [ite_eq_left rfl, ite_eq_left rfl, writeTape_self]
        . rw [ite_eq_right ht, ite_eq_right ht]
    . rw [writeTape_ne _ _ hi0]; dsimp only [encodeMTape]; congr 1
      . funext t'; by_cases ht : t' = t
        . subst ht; simp only [ite_true]
          rw [decide_eq_false (fun h => hi0 h.symm), decide_eq_false (fun h => hi1 h.symm)]
        . simp only [ite_eq_right ht]
      . funext t'; by_cases ht : t' = t
        . subst ht; rw [ite_eq_left rfl, writeTape_ne _ _ hi0]
        . rw [ite_eq_right ht]

private theorem compileNondet_act_hit_step {k alpha : Nat} (M : StepMTM k alpha)
    (pc : Fin (M.code.length + 1)) (t : Fin k) (fn : Fin alpha -> MTMStep alpha)
    (hc : M.code[pc.val]? = some (.act t fn)) (st : MState k alpha) (b : Bool) :
    let tr := fn (st.read t)
    let nextF := clampPC M.code.length tr.nextPC
    let st' := st.stepTape t tr.writeSym tr.move
    let cSeek := { state := (MTMState.seek pc).toFin, head := st.heads t, tape := encodeMTape st :
      TMCfg (mtmNumStates k (M.code.length + 1)) (packAlpha k alpha) }
    (applyMove (st.heads t) tr.move = st.heads t ->
      M.compileNondet.step b cSeek =
        { state := (MTMState.rewindTo nextF).toFin, head := st.heads t, tape := encodeMTape st' }) /\
    (Not (applyMove (st.heads t) tr.move = st.heads t) ->
      exists cMid,
        cMid.head = applyMove (st.heads t) tr.move /\
        cMid.state = (MTMState.setHead t nextF).toFin /\
        (forall b0, M.compileNondet.step b0 cSeek = cMid) /\
        (forall b0, M.compileNondet.step b0 cMid =
          { state := (MTMState.rewindTo nextF).toFin, head := applyMove (st.heads t) tr.move,
            tape := encodeMTape st' })) := by
  have hnp : 0 < M.code.length + 1 := Nat.zero_lt_succ _
  have hApos : 0 < alpha := by have := M.hAlpha; omega
  intro tr nextF st' cSeek
  have hbase : forall b0, M.compileNondet.step b0 cSeek =
      let a := encodeMTape st (st.heads t)
      let isS := decide (st.heads t = 0)
      let hs := fun t' => decide (st.heads t' = st.heads t)
      let ss := fun t' => st.tapes t' (st.heads t)
      let ss' := fun t' => if t' = t then tr.writeSym else ss t'
      match tr.move with
      | .stay =>
        { state := (MTMState.rewindTo nextF).toFin, head := st.heads t
          tape := writeTape (encodeMTape st) (st.heads t) (packCell k alpha isS hs ss') }
      | .left =>
        if isS then
          { state := (MTMState.rewindTo nextF).toFin, head := st.heads t
            tape := writeTape (encodeMTape st) (st.heads t) (packCell k alpha isS hs ss') }
        else
          { state := (MTMState.setHead t nextF).toFin, head := st.heads t - 1
            tape := writeTape (encodeMTape st) (st.heads t)
              (packCell k alpha isS (fun t' => if t' = t then false else hs t') ss') }
      | .right =>
        { state := (MTMState.setHead t nextF).toFin, head := st.heads t + 1
          tape := writeTape (encodeMTape st) (st.heads t)
            (packCell k alpha isS (fun t' => if t' = t then false else hs t') ss') } := by
    intro b0
    rw [M.compileNondet.step_of_not_halted b0 cSeek
      (by dsimp only [StepMTM.compileNondet, cSeek]; exact MTMState.toFin_ne hnp (fun h => by cases h))
      (by dsimp only [StepMTM.compileNondet, cSeek]; exact MTMState.toFin_ne hnp (fun h => by cases h))]
    dsimp only [StepMTM.compileNondet, cSeek]
    rw [MTMState.ofFin_toFin hnp]; dsimp only []; rw [hc]; dsimp only []
    have hu := unpack_packCell hApos (decide (st.heads t = 0))
      (fun t' => decide (st.heads t' = st.heads t)) (fun t' => st.tapes t' (st.heads t))
    have hhs : cellHead (encodeMTape st (st.heads t)) = fun t' => decide (st.heads t' = st.heads t) := by
      funext t'; exact hu.2.1 t'
    have hss : cellSym hApos (encodeMTape st (st.heads t)) = fun t' => st.tapes t' (st.heads t) := by
      funext t'; exact hu.2.2 t'
    have his : cellIsStart (encodeMTape st (st.heads t)) = decide (st.heads t = 0) := hu.1
    rw [his, hhs, hss]
    dsimp only []
    rw [ite_eq_left (decide_eq_true rfl)]
    have htr : fn (st.tapes t (st.heads t)) = tr := rfl
    rw [htr]
    cases tr.move with
    | stay => rfl
    | right => rfl
    | left => cases decide (st.heads t = 0) <;> rfl
  refine And.intro ?_ ?_
  . intro hsame
    have hstEq : st' = st.write t tr.writeSym := by
      dsimp only [st', MState.stepTape, MState.move, MState.write]; congr 1; funext t'
      by_cases ht : t' = t
      . subst ht; rw [ite_eq_left rfl]; exact hsame
      . rw [ite_eq_right ht]
    rw [hbase b, hstEq, <- encodeMTape_write]
    cases hmv : tr.move with
    | stay => rfl
    | right => rw [hmv] at hsame; dsimp only [applyMove] at hsame; omega
    | left =>
      rw [hmv] at hsame; dsimp only [applyMove] at hsame
      have hz : st.heads t = 0 := by omega
      dsimp only []; rw [ite_eq_left (decide_eq_true hz)]; rfl
  . intro hne
    let h1 := applyMove (st.heads t) tr.move
    let t1 := writeTape (encodeMTape st) (st.heads t)
      (packCell k alpha (decide (st.heads t = 0))
        (fun t' => if t' = t then false else decide (st.heads t' = st.heads t))
        (fun t' => if t' = t then tr.writeSym else st.tapes t' (st.heads t)))
    let cMid : TMCfg (mtmNumStates k (M.code.length + 1)) (packAlpha k alpha) :=
      { state := (MTMState.setHead t nextF).toFin, head := h1, tape := t1 }
    refine Exists.intro cMid (And.intro rfl (And.intro rfl (And.intro ?_ ?_)))
    . intro b0; rw [hbase b0]
      cases hmv : tr.move with
      | stay => rw [hmv] at hne; exact absurd rfl hne
      | right => dsimp only [cMid, h1, t1]; rw [hmv]; rfl
      | left =>
        have hnz : Not (st.heads t = 0) := by
          intro hz; rw [hmv, hz] at hne; exact hne rfl
        dsimp only [cMid, h1, t1]
        rw [ite_eq_right (by rw [decide_eq_false hnz]; decide), hmv]; rfl
    . intro b0
      rw [M.compileNondet.step_of_not_halted b0 cMid
        (by dsimp only [StepMTM.compileNondet, cMid]; exact MTMState.toFin_ne hnp (fun h => by cases h))
        (by dsimp only [StepMTM.compileNondet, cMid]; exact MTMState.toFin_ne hnp (fun h => by cases h))]
      dsimp only [StepMTM.compileNondet, cMid]
      rw [MTMState.ofFin_toFin hnp]; dsimp only []
      have hread : t1 h1 = encodeMTape st h1 := writeTape_ne (encodeMTape st) _ hne
      rw [hread]
      have hu := unpack_packCell hApos (decide (h1 = 0))
        (fun t' => decide (st.heads t' = h1)) (fun t' => st.tapes t' h1)
      have hhs : cellHead (encodeMTape st h1) = fun t' => decide (st.heads t' = h1) := by
        funext t'; exact hu.2.1 t'
      have hss : cellSym hApos (encodeMTape st h1) = fun t' => st.tapes t' h1 := by
        funext t'; exact hu.2.2 t'
      have his : cellIsStart (encodeMTape st h1) = decide (h1 = 0) := hu.1
      rw [his, hhs, hss]
      have heq := encodeMTape_move_two st t tr.writeSym tr.move hne
      dsimp only [st', h1, t1] at heq |-
      rw [heq]; rfl

private theorem compileNondet_sim_rawStep {k alpha S : Nat} (M : StepMTM k alpha)
    {pc1 pc2 : Nat} {st1 st2 : MState k alpha} (hstep : RawStep M.code S pc1 st1 pc2 st2) :
    exists (b : Bool) (d : Nat), 0 < d /\
      DetRunBound (M.compileNondet.branch b) S d
        { state := (MTMState.enter (clampPC M.code.length pc1)).toFin, head := 0,
          tape := encodeMTape st1 }
        { state := (MTMState.enter (clampPC M.code.length pc2)).toFin, head := 0,
          tape := encodeMTape st2 } := by
  have hnp : 0 < M.code.length + 1 := Nat.zero_lt_succ _
  have hApos : 0 < alpha := by have := M.hAlpha; omega
  cases hstep with
  | act hc hsp hmv =>
    rename_i t fn
    have hSpos : 0 < S := Nat.lt_of_le_of_lt (Nat.zero_le _) (hsp.1 (Fin.mk 0 M.hk))
    have hpcLt : pc1 < M.code.length := by
      by_cases h : pc1 < M.code.length
      . exact h
      . rw [List.getElem?_eq_none (by omega)] at hc; cases hc
    have hc' : M.code[(clampPC M.code.length pc1).val]? = some (.act t fn) := by
      dsimp only [clampPC]; rw [dite_left hpcLt]; exact hc
    have hEnter : (M.compileNondet.branch false).step
        { state := (MTMState.enter (clampPC M.code.length pc1)).toFin, head := 0, tape := encodeMTape st1 } =
        { state := (MTMState.seek (clampPC M.code.length pc1)).toFin, head := 0, tape := encodeMTape st1 } := by
      let c0 : TMCfg M.compileNondet.numStates M.compileNondet.alphaSize :=
        { state := (MTMState.enter (clampPC M.code.length pc1)).toFin, head := 0, tape := encodeMTape st1 }
      change M.compileNondet.step false c0 = _
      rw [M.compileNondet.step_of_not_halted false c0
        (by dsimp only [StepMTM.compileNondet, c0]; exact MTMState.toFin_ne hnp (fun h => by cases h))
        (by dsimp only [StepMTM.compileNondet, c0]; exact MTMState.toFin_ne hnp (fun h => by cases h))]
      dsimp only [StepMTM.compileNondet, c0]; rw [MTMState.ofFin_toFin hnp]; dsimp only []
      rw [hc']; dsimp only []; rw [writeTape_same]; rfl
    have h1 := detRunBound_step hSpos hSpos hEnter
    have hseek := compileNondet_seek_bound M (clampPC M.code.length pc1) t fn hc' st1 (hsp.1 t)
      false (st1.heads t) 0 (Nat.zero_add _)
    have hhit := compileNondet_act_hit_step M (clampPC M.code.length pc1) t fn hc' st1 false
    by_cases hsame : applyMove (st1.heads t) (fn (st1.read t)).move = st1.heads t
    . have h2 := detRunBound_step (hsp.1 t) (hsp.1 t) (hhit.1 hsame)
      have hrew := compileNondet_rewind_bound M (clampPC M.code.length (fn (st1.read t)).nextPC)
        (st1.stepTape t (fn (st1.read t)).writeSym (fn (st1.read t)).move) (st1.heads t) (hsp.1 t) false
      exact Exists.intro false (Exists.intro _ (And.intro (by omega)
        (detRunBound_trans h1 (detRunBound_trans hseek (detRunBound_trans h2 hrew)))))
    . cases hhit.2 hsame with | intro cMid hMid =>
      have h2 := detRunBound_step (hsp.1 t) (by rw [hMid.1]; exact hmv) (hMid.2.2.1 false)
      have h3 := detRunBound_step (by rw [hMid.1]; exact hmv) hmv (hMid.2.2.2 false)
      have hrew := compileNondet_rewind_bound M (clampPC M.code.length (fn (st1.read t)).nextPC)
        (st1.stepTape t (fn (st1.read t)).writeSym (fn (st1.read t)).move)
        (applyMove (st1.heads t) (fn (st1.read t)).move) hmv false
      exact Exists.intro false (Exists.intro _ (And.intro (by omega)
        (detRunBound_trans h1 (detRunBound_trans hseek (detRunBound_trans h2 (detRunBound_trans h3 hrew))))))
  | branchStart hc hsp =>
    rename_i nZ nP t
    have hSpos : 0 < S := Nat.lt_of_le_of_lt (Nat.zero_le _) (hsp.1 (Fin.mk 0 M.hk))
    have hpcLt : pc1 < M.code.length := by
      by_cases h : pc1 < M.code.length
      . exact h
      . rw [List.getElem?_eq_none (by omega)] at hc; cases hc
    have hc' : M.code[(clampPC M.code.length pc1).val]? = some (.branchStart t nZ nP) := by
      dsimp only [clampPC]; rw [dite_left hpcLt]; exact hc
    refine Exists.intro false (Exists.intro 1 (And.intro Nat.zero_lt_one (detRunBound_step hSpos hSpos ?_)))
    let c0 : TMCfg M.compileNondet.numStates M.compileNondet.alphaSize :=
      { state := (MTMState.enter (clampPC M.code.length pc1)).toFin, head := 0, tape := encodeMTape st1 }
    change M.compileNondet.step false c0 = _
    rw [M.compileNondet.step_of_not_halted false c0
      (by dsimp only [StepMTM.compileNondet, c0]; exact MTMState.toFin_ne hnp (fun h => by cases h))
      (by dsimp only [StepMTM.compileNondet, c0]; exact MTMState.toFin_ne hnp (fun h => by cases h))]
    dsimp only [StepMTM.compileNondet, c0]; rw [MTMState.ofFin_toFin hnp]; dsimp only []
    rw [hc']; dsimp only []; rw [writeTape_same]
    have hu : cellHead (encodeMTape st1 0) t = decide (st1.heads t = 0) :=
      (unpack_packCell hApos _ _ _).2.1 t
    have hbr : (if cellHead (encodeMTape st1 0) t = true then nZ else nP) =
        (if st1.heads t = 0 then nZ else nP) := by
      rw [hu]
      by_cases hz : st1.heads t = 0
      . simp only [hz, decide_true, ite_true]
      . simp only [hz, decide_false, Bool.false_eq_true, ite_false]
    rw [hbr]; rfl
  | choose b hc hsp =>
    rename_i nF nT
    have hSpos : 0 < S := Nat.lt_of_le_of_lt (Nat.zero_le _) (hsp.1 (Fin.mk 0 M.hk))
    have hpcLt : pc1 < M.code.length := by
      by_cases h : pc1 < M.code.length
      . exact h
      . rw [List.getElem?_eq_none (by omega)] at hc; cases hc
    have hc' : M.code[(clampPC M.code.length pc1).val]? = some (.choose nF nT) := by
      dsimp only [clampPC]; rw [dite_left hpcLt]; exact hc
    refine Exists.intro b (Exists.intro 1 (And.intro Nat.zero_lt_one (detRunBound_step hSpos hSpos ?_)))
    let c0 : TMCfg M.compileNondet.numStates M.compileNondet.alphaSize :=
      { state := (MTMState.enter (clampPC M.code.length pc1)).toFin, head := 0, tape := encodeMTape st1 }
    change M.compileNondet.step b c0 = _
    rw [M.compileNondet.step_of_not_halted b c0
      (by dsimp only [StepMTM.compileNondet, c0]; exact MTMState.toFin_ne hnp (fun h => by cases h))
      (by dsimp only [StepMTM.compileNondet, c0]; exact MTMState.toFin_ne hnp (fun h => by cases h))]
    dsimp only [StepMTM.compileNondet, c0]; rw [MTMState.ofFin_toFin hnp]; dsimp only []
    rw [hc']; dsimp only []; rw [writeTape_same]; rfl

/-- Soundness of deterministic single-tape compilation `StepMTM.compileDet`. -/
theorem StepMTM.compileDet_sound {k alpha S n pc : Nat} (M : StepMTM k alpha)
    (hdet : M.IsDet) (x : List Bool) (hS : 1 <= S) (_hx : x.length <= S)
    {st : MState k alpha} {acc : Bool}
    (hexec : RawExec M.code S n M.start (initMState M.hk M.hAlpha x) pc st)
    (hhalt : M.code[pc]? = some (.halt acc)) :
    exists t : Nat,
      M.compileDet.RunsInSpace S x t /\
      (M.compileDet.run t (initCfg M.compileDet.hAlpha M.compileDet.start x)).state =
        if acc then M.compileDet.accept else M.compileDet.reject := by
  have hnp : 0 < M.code.length + 1 := Nat.zero_lt_succ _
  have hrunExec : forall {n0 pc1 pc2 : Nat} {st1 st2 : MState k alpha},
      RawExec M.code S n0 pc1 st1 pc2 st2 ->
      exists t0 : Nat, DetRunBound M.compileDet S t0
        { state := (MTMState.enter (clampPC M.code.length pc1)).toFin, head := 0, tape := encodeMTape st1 }
        { state := (MTMState.enter (clampPC M.code.length pc2)).toFin, head := 0, tape := encodeMTape st2 } := by
    intro n0 pc1 pc2 st1 st2 he; induction he with
    | zero _ => exact Exists.intro 0 (And.intro (fun j hj => by cases j with | zero => exact hS | succ _ => omega) rfl)
    | @succ _ p1 p2 _ s1 s2 _ hstep _ ih =>
      cases compileNondet_sim_rawStep M hstep with | intro b hb =>
      cases hb with | intro d hd => cases ih with | intro t1 ht1 =>
      have hrunEq : forall j c, (M.compileNondet.branch b).run j c = M.compileDet.run j c := by
        intro j; induction j with
        | zero => intro _; rfl
        | succ j ihj =>
          intro c; dsimp only [DetTM.run]
          have hs : (M.compileNondet.branch b).step c = M.compileDet.step c :=
            compileNondet_step_indep_of_det M hdet c b
          rw [hs]; exact ihj (M.compileDet.step c)
      let cStart : TMCfg M.compileDet.numStates M.compileDet.alphaSize :=
        { state := (MTMState.enter (clampPC M.code.length p1)).toFin, head := 0, tape := encodeMTape s1 }
      have hdDet : DetRunBound M.compileDet S d cStart
          { state := (MTMState.enter (clampPC M.code.length p2)).toFin, head := 0, tape := encodeMTape s2 } :=
        And.intro
          (fun j hj => by rw [<- hrunEq j cStart]; exact hd.2.1 j hj)
          ((hrunEq d cStart).symm.trans hd.2.2)
      exact Exists.intro (d + t1) (detRunBound_trans hdDet ht1)
  cases hrunExec hexec with | intro t0 ht0 =>
  have hpcLt : pc < M.code.length := by
    by_cases h : pc < M.code.length
    . exact h
    . rw [List.getElem?_eq_none (by omega)] at hhalt; cases hhalt
  have hstepHalt : M.compileDet.step
      { state := (MTMState.enter (clampPC M.code.length pc)).toFin, head := 0, tape := encodeMTape st } =
      { state := if acc then M.compileDet.accept else M.compileDet.reject, head := 0, tape := encodeMTape st } := by
    rw [M.compileDet.step_of_not_halted _
      (by dsimp only [StepMTM.compileDet, NondetTM.branch, StepMTM.compileNondet]
          exact MTMState.toFin_ne hnp (fun h => by cases h))
      (by dsimp only [StepMTM.compileDet, NondetTM.branch, StepMTM.compileNondet]
          exact MTMState.toFin_ne hnp (fun h => by cases h))]
    dsimp only [StepMTM.compileDet, NondetTM.branch, StepMTM.compileNondet]
    rw [MTMState.ofFin_toFin hnp]; dsimp only []
    have hcl : (clampPC M.code.length pc).val = pc := by dsimp only [clampPC]; rw [dite_left hpcLt]
    rw [hcl, hhalt]; cases acc <;> (dsimp only []; rw [writeTape_same]; rfl)
  have hInit := detRunBound_step hS hS (compileNondet_init_step M x false)
  have hEnd := detRunBound_step hS hS hstepHalt
  have hAll := detRunBound_trans hInit (detRunBound_trans ht0 hEnd)
  exact Exists.intro (1 + (t0 + 1)) (And.intro hAll.1 (congrArg TMCfg.state hAll.2))

private theorem reaches_det_step {N : NondetTM} {S t : Nat}
    {c1 c2 cEnd : TMCfg N.numStates N.alphaSize}
    (hreach : N.ReachesInSteps S t c1 cEnd) (hne : Not (c1.state = cEnd.state))
    (hstep : forall b : Bool, N.step b c1 = c2) :
    1 <= t /\ N.ReachesInSteps S (t - 1) c2 cEnd := by
  cases hreach with
  | zero _ => exact absurd rfl hne
  | succ b _ hrest => rw [hstep b] at hrest; exact And.intro (Nat.succ_pos _) hrest

private theorem reaches_rewind_elim {k alpha S : Nat} (M : StepMTM k alpha)
    (next : Fin (M.code.length + 1)) (st : MState k alpha)
    {cEnd : TMCfg (mtmNumStates k (M.code.length + 1)) (packAlpha k alpha)}
    (hacc : cEnd.state = M.compileNondet.accept) :
    forall p t, M.compileNondet.ReachesInSteps S t
      { state := (MTMState.rewindTo next).toFin, head := p, tape := encodeMTape st } cEnd ->
      p + 1 <= t /\ M.compileNondet.ReachesInSteps S (t - (p + 1))
        { state := (MTMState.enter next).toFin, head := 0, tape := encodeMTape st } cEnd := by
  have hnp : 0 < M.code.length + 1 := Nat.zero_lt_succ _
  intro p; induction p with
  | zero =>
    intro t hr
    have h1 := reaches_det_step hr
      (by rw [hacc]; dsimp only [StepMTM.compileNondet]; exact MTMState.toFin_ne hnp (fun h => by cases h))
      (fun b => by have hs := compileNondet_rewind_step M next st 0 b; rw [ite_eq_left rfl] at hs; exact hs)
    exact h1
  | succ p ih =>
    intro t hr
    have h1 := reaches_det_step hr
      (by rw [hacc]; dsimp only [StepMTM.compileNondet]; exact MTMState.toFin_ne hnp (fun h => by cases h))
      (fun b => by
        have hs := compileNondet_rewind_step M next st (p + 1) b
        rw [ite_eq_right (Nat.succ_ne_zero p)] at hs; exact hs)
    have h2 := ih (t - 1) h1.2
    refine And.intro (by omega) ?_
    have hsub : t - 1 - (p + 1) = t - (p + 1 + 1) := by omega
    rw [<- hsub]; exact h2.2

private theorem reaches_seek_elim {k alpha S : Nat} (M : StepMTM k alpha)
    (pc : Fin (M.code.length + 1)) (t0 : Fin k) (fn : Fin alpha -> MTMStep alpha)
    (hc : M.code[pc.val]? = some (.act t0 fn)) (st : MState k alpha)
    {cEnd : TMCfg (mtmNumStates k (M.code.length + 1)) (packAlpha k alpha)}
    (hacc : cEnd.state = M.compileNondet.accept) :
    forall d p t, p + d = st.heads t0 ->
      M.compileNondet.ReachesInSteps S t
        { state := (MTMState.seek pc).toFin, head := p, tape := encodeMTape st } cEnd ->
      d <= t /\ M.compileNondet.ReachesInSteps S (t - d)
        { state := (MTMState.seek pc).toFin, head := st.heads t0, tape := encodeMTape st } cEnd := by
  have hnp : 0 < M.code.length + 1 := Nat.zero_lt_succ _
  intro d; induction d with
  | zero =>
    intro p t hp hr; have hpe : p = st.heads t0 := by omega
    subst hpe; exact And.intro (Nat.zero_le t) hr
  | succ d ih =>
    intro p t hp hr
    have h1 := reaches_det_step hr
      (by rw [hacc]; dsimp only [StepMTM.compileNondet]; exact MTMState.toFin_ne hnp (fun h => by cases h))
      (compileNondet_seek_step_lt M pc t0 fn hc st p (by omega))
    have h2 := ih (p + 1) (t - 1) (by omega) h1.2
    refine And.intro (by omega) ?_
    have hsub : t - 1 - d = t - (d + 1) := by omega
    rw [<- hsub]; exact h2.2

private theorem reaches_reject_false {N : NondetTM} {S : Nat}
    {cEnd : TMCfg N.numStates N.alphaSize} (hacc : cEnd.state = N.accept) :
    forall t c, N.ReachesInSteps S t c cEnd -> c.state = N.reject -> False := by
  intro t; induction t with
  | zero => intro c hr hst; cases hr; rw [hst] at hacc; exact N.hAccRej hacc.symm
  | succ t ih =>
    intro c hr hst; cases hr with
    | succ b _ hnext =>
      have hfix : N.step b c = c := (N.branch b).step_of_halted c (Or.inr hst)
      rw [hfix] at hnext; exact ih c hnext hst

private theorem compileNondet_complete_aux {k alpha S : Nat} (M : StepMTM k alpha) :
    forall (t pc : Nat) (st : MState k alpha)
      (cEnd : TMCfg (mtmNumStates k (M.code.length + 1)) (packAlpha k alpha)),
      st.InSpace S ->
      M.compileNondet.ReachesInSteps S t
        { state := (MTMState.enter (clampPC M.code.length pc)).toFin, head := 0,
          tape := encodeMTape st } cEnd ->
      cEnd.state = M.compileNondet.accept ->
      exists (n pcEnd : Nat) (stEnd : MState k alpha),
        RawExec M.code S n pc st pcEnd stEnd /\ M.code[pcEnd]? = some (.halt true) := by
  have hnp : 0 < M.code.length + 1 := Nat.zero_lt_succ _
  have hApos : 0 < alpha := by have := M.hAlpha; omega
  intro t; induction t using Nat.strongRecOn with
  | ind t ih =>
    intro pc st cEnd hsp hr hacc
    cases hr with
    | zero _ =>
      dsimp only [StepMTM.compileNondet] at hacc
      exact absurd hacc (MTMState.toFin_ne hnp (fun h => by cases h))
    | @succ t' _ _ b _ hrest =>
      have hEnter : M.compileNondet.step b
          { state := (MTMState.enter (clampPC M.code.length pc)).toFin, head := 0, tape := encodeMTape st } =
          let tr := M.compileNondet.delta (MTMState.enter (clampPC M.code.length pc)).toFin (encodeMTape st 0) b
          { state := tr.nextState, head := applyMove 0 tr.move, tape := writeTape (encodeMTape st) 0 tr.writeSym } :=
        M.compileNondet.step_of_not_halted b _
          (by dsimp only [StepMTM.compileNondet]; exact MTMState.toFin_ne hnp (fun h => by cases h))
          (by dsimp only [StepMTM.compileNondet]; exact MTMState.toFin_ne hnp (fun h => by cases h))
      rw [hEnter] at hrest; dsimp only [StepMTM.compileNondet] at hrest
      rw [MTMState.ofFin_toFin hnp] at hrest; dsimp only [] at hrest
      cases Nat.lt_or_ge pc M.code.length with
      | inr hge =>
        have hcl : (clampPC M.code.length pc).val = M.code.length := by
          dsimp only [clampPC]; rw [dite_right (by omega)]
        rw [hcl, List.getElem?_eq_none (Nat.le_refl _)] at hrest
        exact False.elim (reaches_reject_false hacc t' _ hrest rfl)
      | inl hlt =>
        have hcl : (clampPC M.code.length pc).val = pc := by dsimp only [clampPC]; rw [dite_left hlt]
        rw [hcl] at hrest
        cases hc : M.code[pc]? with
        | none => rw [List.getElem?_eq_none_iff] at hc; omega
        | some ins =>
          rw [hc] at hrest
          cases ins with
          | halt flag =>
            cases flag with
            | true => exact Exists.intro 0 (Exists.intro pc (Exists.intro st (And.intro (RawExec.zero hsp) hc)))
            | false => exact False.elim (reaches_reject_false hacc t' _ hrest rfl)
          | choose nF nT =>
            rw [writeTape_same] at hrest
            cases ih t' (Nat.lt_succ_self t') (if b then nT else nF) st cEnd hsp hrest hacc with
            | intro n hn => cases hn with | intro pE hpE => cases hpE with | intro sE hsE =>
              exact Exists.intro (n + 1) (Exists.intro pE (Exists.intro sE
                (And.intro (RawExec.succ (RawStep.choose b hc hsp) hsE.1) hsE.2)))
          | branchStart t0 nZ nP =>
            rw [writeTape_same] at hrest
            have hu : cellHead (encodeMTape st 0) t0 = decide (st.heads t0 = 0) :=
              (unpack_packCell hApos _ _ _).2.1 t0
            have hbr : (if cellHead (encodeMTape st 0) t0 = true then nZ else nP) =
                (if st.heads t0 = 0 then nZ else nP) := by
              rw [hu]
              by_cases hz : st.heads t0 = 0
              . simp only [hz, decide_true, ite_true]
              . simp only [hz, decide_false, Bool.false_eq_true, ite_false]
            dsimp only [] at hrest
            rw [hbr] at hrest
            cases ih t' (Nat.lt_succ_self t') _ st cEnd hsp hrest hacc with
            | intro n hn => cases hn with | intro pE hpE => cases hpE with | intro sE hsE =>
              exact Exists.intro (n + 1) (Exists.intro pE (Exists.intro sE
                (And.intro (RawExec.succ (RawStep.branchStart hc hsp) hsE.1) hsE.2)))
          | act t0 fn =>
            rw [writeTape_same] at hrest
            have hc' : M.code[(clampPC M.code.length pc).val]? = some (.act t0 fn) := by rw [hcl]; exact hc
            have hs1 := reaches_seek_elim M (clampPC M.code.length pc) t0 fn hc' st hacc
              (st.heads t0) 0 t' (Nat.zero_add _) hrest
            have hhit := compileNondet_act_hit_step M (clampPC M.code.length pc) t0 fn hc' st
            let tr := fn (st.read t0)
            let st' := st.stepTape t0 tr.writeSym tr.move
            by_cases hsame : applyMove (st.heads t0) tr.move = st.heads t0
            . have hmv : applyMove (st.heads t0) tr.move < S := by rw [hsame]; exact hsp.1 t0
              have hs2 := reaches_det_step hs1.2
                (by rw [hacc]; dsimp only [StepMTM.compileNondet]; exact MTMState.toFin_ne hnp (fun h => by cases h))
                (fun b0 => (hhit b0).1 hsame)
              have hs3 := reaches_rewind_elim M (clampPC M.code.length tr.nextPC) st' hacc
                (st.heads t0) _ hs2.2
              have hltT : t' - st.heads t0 - 1 - (st.heads t0 + 1) < t' + 1 := by omega
              cases ih _ hltT tr.nextPC st' cEnd (st.inSpace_stepTape t0 _ _ hsp hmv) hs3.2 hacc with
              | intro n hn => cases hn with | intro pE hpE => cases hpE with | intro sE hsE =>
                exact Exists.intro (n + 1) (Exists.intro pE (Exists.intro sE
                  (And.intro (RawExec.succ (RawStep.act hc hsp hmv) hsE.1) hsE.2)))
            . cases (hhit false).2 hsame with | intro cMid hMid =>
              have hs2 := reaches_det_step hs1.2
                (by rw [hacc]; dsimp only [StepMTM.compileNondet]; exact MTMState.toFin_ne hnp (fun h => by cases h))
                hMid.2.2.1
              have hmv : applyMove (st.heads t0) tr.move < S := by
                rw [<- hMid.1]; exact (NondetTM.reachesInSteps_heads hs2.2).1
              have hs3 := reaches_det_step hs2.2
                (by rw [hMid.2.1, hacc]; dsimp only [StepMTM.compileNondet]
                    exact MTMState.toFin_ne hnp (fun h => by cases h))
                hMid.2.2.2
              have hs4 := reaches_rewind_elim M (clampPC M.code.length tr.nextPC) st' hacc
                (applyMove (st.heads t0) tr.move) _ hs3.2
              have hltT : t' - st.heads t0 - 1 - 1 - (applyMove (st.heads t0) tr.move + 1) < t' + 1 := by omega
              cases ih _ hltT tr.nextPC st' cEnd (st.inSpace_stepTape t0 _ _ hsp hmv) hs4.2 hacc with
              | intro n hn => cases hn with | intro pE hpE => cases hpE with | intro sE hsE =>
                exact Exists.intro (n + 1) (Exists.intro pE (Exists.intro sE
                  (And.intro (RawExec.succ (RawStep.act hc hsp hmv) hsE.1) hsE.2)))

/-- Exact soundness and completeness of nondeterministic compilation `StepMTM.compileNondet`. -/
theorem StepMTM.compileNondet_accepts_iff {k alpha S : Nat} (M : StepMTM k alpha)
    (x : List Bool) (hS : 1 <= S) (hx : x.length <= S) :
    M.compileNondet.AcceptsInSpace S x <->
    exists (n pcEnd : Nat) (stEnd : MState k alpha),
      RawExec M.code S n M.start (initMState M.hk M.hAlpha x) pcEnd stEnd /\
      M.code[pcEnd]? = some (.halt true) := by
  have hnp : 0 < M.code.length + 1 := Nat.zero_lt_succ _
  constructor
  . intro hacc
    cases hacc with | intro cEnd hcEnd =>
    cases hcEnd.1 with | intro t hr =>
    have h1 := reaches_det_step hr
      (by rw [hcEnd.2]; dsimp only [StepMTM.compileNondet, initCfg]; exact MTMState.toFin_ne hnp (fun h => by cases h))
      (compileNondet_init_step M x)
    exact compileNondet_complete_aux M (t - 1) M.start (initMState M.hk M.hAlpha x) cEnd
      (initMState_inSpace M.hk M.hAlpha x hS hx) h1.2 hcEnd.2
  . intro hex
    cases hex with | intro n hn => cases hn with | intro pcEnd hpE => cases hpE with | intro stEnd hsE =>
    have hreachExec : forall {n0 pc1 pc2 : Nat} {st1 st2 : MState k alpha},
        RawExec M.code S n0 pc1 st1 pc2 st2 ->
        M.compileNondet.ReachesInSpace S
          { state := (MTMState.enter (clampPC M.code.length pc1)).toFin, head := 0, tape := encodeMTape st1 }
          { state := (MTMState.enter (clampPC M.code.length pc2)).toFin, head := 0, tape := encodeMTape st2 } := by
      intro n0 pc1 pc2 st1 st2 he; induction he with
      | zero _ => exact Exists.intro 0 (NondetTM.ReachesInSteps.zero hS)
      | succ hstep _ ih =>
        cases compileNondet_sim_rawStep M hstep with | intro b hb =>
        cases hb with | intro d hd => cases ih with | intro t1 ht1 =>
        exact Exists.intro (d + t1) (NondetTM.reachesInSteps_trans (detRunBound_to_reaches hd.2) ht1)
    cases hreachExec hsE.1 with | intro t1 ht1 =>
    have hpcLt : pcEnd < M.code.length := by
      by_cases h : pcEnd < M.code.length
      . exact h
      . rw [List.getElem?_eq_none (by omega)] at hsE; cases hsE.2
    have hHaltStep : M.compileNondet.step false
        { state := (MTMState.enter (clampPC M.code.length pcEnd)).toFin, head := 0, tape := encodeMTape stEnd } =
        { state := M.compileNondet.accept, head := 0, tape := encodeMTape stEnd } := by
      rw [M.compileNondet.step_of_not_halted false _
        (by dsimp only [StepMTM.compileNondet]; exact MTMState.toFin_ne hnp (fun h => by cases h))
        (by dsimp only [StepMTM.compileNondet]; exact MTMState.toFin_ne hnp (fun h => by cases h))]
      dsimp only [StepMTM.compileNondet]; rw [MTMState.ofFin_toFin hnp]; dsimp only []
      have hcl : (clampPC M.code.length pcEnd).val = pcEnd := by dsimp only [clampPC]; rw [dite_left hpcLt]
      rw [hcl, hsE.2]; dsimp only []; rw [writeTape_same]; rfl
    have hInitR := detRunBound_to_reaches (detRunBound_step hS hS (compileNondet_init_step M x false))
    have hEndR := detRunBound_to_reaches (detRunBound_step hS hS hHaltStep)
    exact Exists.intro { state := M.compileNondet.accept, head := 0, tape := encodeMTape stEnd }
      (And.intro (Exists.intro (1 + (t1 + 1)) (NondetTM.reachesInSteps_trans hInitR
        (NondetTM.reachesInSteps_trans ht1 hEndR))) rfl)

end PNP.DaviaudPT25
