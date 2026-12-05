/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorial.Basic
import PNP.BL69InfiniteGameArenaCore
import PNP.BL69ParityAndMullerDeterminacyCore

/-!
# Büchi–Landweber Solution to Church's Synthesis Problem, Sharpness, and Kernel Witnesses

This module completes the formalization of J. Richard Büchi and Lawrence H. Landweber,
*"Solving sequential conditions by finite-state strategies"*, *Transactions of the American
Mathematical Society* **138**:295–311 (1969), `doi:10.1090/s0002-9947-1969-0280205-0`, establishing
the decidability and finite-state Mealy-transducer synthesis theorem for Church's problem together
with sharp memory-separation and kernel-verified computational witnesses.

## Main Contents

1. **Deterministic Muller Automata (`DMA`) & Church's Synthesis Problem (`ChurchProblem`):**
   - Concrete deterministic Muller automata `DMA Σ Q` over infinite `ω`-words, general causal
     operators `CausalOperator I O`, finite-state Mealy controllers `MealyController I O M`, and
     finite-state spoiling environments `MealySpoiler I O M`.
   - Exact reduction of any `ChurchProblem I O Q` to a two-player turn-based finite Muller game
     `churchMullerGame P` on vertex set `ChurchVertex I Q := Q ⊕ (Q × I)`.
   - **Flagship Theorem 3 (`bl69_church_synthesis_theorem`):** Decidability of Church
     realizability (`decideChurchSynthesis P = true ↔ IsRealizable P.spec`) and constructive
     finite-state dichotomy: either a finite-state Mealy controller realizes `P.spec` against all
     input streams, or a finite-state Mealy spoiler defeats every causal (even infinite-memory)
     system operator.
2. **Memory Necessity Separation (`Positional ⊊ FiniteMemory`):**
   - Explicit 3-vertex Muller game `alternatingVisitGame` on `Fin 3` where Player 0 must visit
     both `1` and `2` infinitely often.
   - `muller_needs_memory_separation`: proves that NO positional strategy wins from vertex `0`,
     while an explicit 2-state finite-memory strategy (`Bool`-memory) wins unconditionally.
3. **Kernel-Verified `decide` / `rfl` Witnesses:**
   - Concrete 3-vertex (`witnessParity3`) and 4-vertex (`witnessParity4`, exercising both branches
     of Zielonka's recursion across priorities `{0, 1, 2, 3}`) parity games with exact winning
     regions and strategy traces verified directly in the Lean kernel by `decide` and `rfl`.
-/

namespace PNP.BL69ChurchSynthesisAndSharpnessTheorem

open PNP.BL69InfiniteGameArenaCore
open PNP.BL69ParityAndMullerDeterminacyCore

/-! ## Section 1: Deterministic Muller Automata and Causal Operators -/

/-- A deterministic Muller automaton (`DMA α Q`) over alphabet `α` and finite state space `Q`,
accepting an `ω`-word `w : ℕ → α` iff the set of infinitely-often visited states lies in `acc`. -/
structure DMA (α Q : Type*) [Fintype Q] [DecidableEq Q] where
  -- Initial automaton state.
  start : Q
  -- Deterministic transition function.
  step : Q → α → Q
  -- Acceptance family of infinitely-often visited state sets.
  acc : Finset (Finset Q)

/-- Run of deterministic Muller automaton `A` on infinite word `w : ℕ → α`. -/
def DMA.run {α Q : Type*} [Fintype Q] [DecidableEq Q] (A : DMA α Q) (w : ℕ → α) : ℕ → Q
  | 0 => A.start
  | n + 1 => A.step (A.run w n) (w n)

/-- Acceptance predicate for a deterministic Muller automaton: `infSet (A.run w) ∈ A.acc`. -/
def DMA.Accepts {α Q : Type*} [Fintype Q] [DecidableEq Q] (A : DMA α Q) (w : ℕ → α) : Prop :=
  infSet (A.run w) ∈ A.acc

/-- A general causal (non-anticipating) system operator `I^ω → O^ω`: the output at step `n`
depends only on the past input prefix `[i_0, ..., i_{n-1}]` and current input `i_n`. -/
abbrev CausalOperator (I O : Type*) := List I → I → O

/-- Evaluation of a causal operator `f` on an infinite input stream `inp : ℕ → I`. -/
def CausalOperator.eval {I O : Type*} (f : CausalOperator I O) (inp : ℕ → I) : ℕ → O :=
  fun n => f (playPrefix inp n) (inp n)

/-- Realizability of a DMA specification `A` over `I × O`: there exists a causal operator `f`
such that for every input stream `inp`, the paired stream `(inp, f.eval inp)` is accepted by `A`. -/
def IsRealizable {I O Q : Type*} [Fintype Q] [DecidableEq Q] (A : DMA (I × O) Q) : Prop :=
  ∃ f : CausalOperator I O, ∀ inp : ℕ → I, A.Accepts (fun n => (inp n, f.eval inp n))

/-- A finite-state Mealy controller with memory type `M` implementing a causal input/output
transducer `I^ω → O^ω`. -/
structure MealyController (I O M : Type*) where
  -- Initial controller state.
  init : M
  -- Output function producing `o_n` from current state and current input `i_n`.
  out : M → I → O
  -- State transition function updating controller state on input `i_n`.
  update : M → I → M

/-- State sequence of a Mealy controller `C` on input stream `inp`. -/
def MealyController.memRun {I O M : Type*} (C : MealyController I O M) (inp : ℕ → I) : ℕ → M
  | 0 => C.init
  | n + 1 => C.update (C.memRun inp n) (inp n)

/-- Output stream produced by Mealy controller `C` on input stream `inp`. -/
def MealyController.eval {I O M : Type*} (C : MealyController I O M) (inp : ℕ → I) : ℕ → O :=
  fun n => C.out (C.memRun inp n) (inp n)

/-- Convert a Mealy controller into a general causal operator by folding `update` over the input
history. -/
def MealyController.toCausal {I O M : Type*} (C : MealyController I O M) : CausalOperator I O :=
  fun hist i => C.out (hist.foldl C.update C.init) i

/-- `C.memRun inp n` equals folding `C.update` over `playPrefix inp n`. -/
theorem MealyController.memRun_eq_foldl {I O M : Type*} (C : MealyController I O M)
    (inp : ℕ → I) (n : ℕ) :
    C.memRun inp n = (playPrefix inp n).foldl C.update C.init := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [MealyController.memRun, playPrefix_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ← ih]

/-- Evaluating `C.toCausal` coincides identically with `C.eval`. -/
theorem MealyController.toCausal_eval {I O M : Type*} (C : MealyController I O M)
    (inp : ℕ → I) :
    C.toCausal.eval inp = C.eval inp := by
  funext n
  simp [CausalOperator.eval, MealyController.toCausal, MealyController.eval,
    MealyController.memRun_eq_foldl]

/-- Mealy controller `C` realizes DMA specification `A`. -/
def MealyController.Realizes {I O Q M : Type*} [Fintype Q] [DecidableEq Q]
    (C : MealyController I O M) (A : DMA (I × O) Q) : Prop :=
  ∀ inp : ℕ → I, A.Accepts (fun n => (inp n, C.eval inp n))

/-- Any realizing Mealy controller witnesses general causal realizability. -/
theorem MealyController.Realizes.isRealizable {I O Q M : Type*} [Fintype Q] [DecidableEq Q]
    {C : MealyController I O M} {A : DMA (I × O) Q} (h : C.Realizes A) :
    IsRealizable A := by
  refine ⟨C.toCausal, fun inp => ?_⟩
  rw [C.toCausal_eval]
  exact h inp

/-- A finite-state spoiling environment (Mealy transducer for Player `I`) with state space `M`:
at each step it emits input `inp m` first, then updates its state upon observing system output
`o_n`. -/
structure MealySpoiler (I O M : Type*) where
  -- Initial spoiler state.
  init : M
  -- Input emission function (strictly causal: emits `i_n` before observing `o_n`).
  inp : M → I
  -- State update upon observing system output `o_n`.
  update : M → O → M

/-- Coupled state `(inputHistory, spoilerMemory)` obtained by running spoiler `S` against an
arbitrary causal system operator `f`. -/
def spoilerTraceState {I O M : Type*} (S : MealySpoiler I O M) (f : CausalOperator I O) :
    ℕ → List I × M
  | 0 => ([], S.init)
  | n + 1 =>
      let st := spoilerTraceState S f n
      let i := S.inp st.2
      let o := f st.1 i
      (st.1 ++ [i], S.update st.2 o)

/-- The infinite input stream generated by spoiler `S` playing against causal operator `f`. -/
def spoilerInput {I O M : Type*} (S : MealySpoiler I O M) (f : CausalOperator I O) : ℕ → I :=
  fun n => S.inp (spoilerTraceState S f n).2

/-- The history component of `spoilerTraceState S f n` equals `playPrefix (spoilerInput S f) n`. -/
theorem spoilerTraceState_fst {I O M : Type*} (S : MealySpoiler I O M) (f : CausalOperator I O)
    (n : ℕ) :
    (spoilerTraceState S f n).1 = playPrefix (spoilerInput S f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [spoilerTraceState, playPrefix_succ, spoilerInput]
      rw [ih]

/-- Step equation for the memory component of `spoilerTraceState S f`. -/
theorem spoilerTraceState_snd_succ {I O M : Type*} (S : MealySpoiler I O M)
    (f : CausalOperator I O) (n : ℕ) :
    (spoilerTraceState S f (n + 1)).2 =
      S.update (spoilerTraceState S f n).2 (f.eval (spoilerInput S f) n) := by
  simp only [spoilerTraceState, CausalOperator.eval, spoilerInput]
  rw [spoilerTraceState_fst]

/-- Mealy spoiler `S` defeats every causal system operator `f` against DMA specification `A`. -/
def MealySpoiler.Spoils {I O Q M : Type*} [Fintype Q] [DecidableEq Q]
    (S : MealySpoiler I O M) (A : DMA (I × O) Q) : Prop :=
  ∀ f : CausalOperator I O, ¬ A.Accepts (fun n => (spoilerInput S f n, f.eval (spoilerInput S f) n))

/-- A spoiling Mealy environment proves non-realizability against all causal operators. -/
theorem MealySpoiler.Spoils.not_isRealizable {I O Q M : Type*} [Fintype Q] [DecidableEq Q]
    {S : MealySpoiler I O M} {A : DMA (I × O) Q} (h : S.Spoils A) :
    ¬ IsRealizable A := by
  rintro ⟨f, hf⟩
  exact h f (hf (spoilerInput S f))

/-! ## Section 2: Reduction of Church's Synthesis Problem to a Finite Muller Game -/

/-- A concrete Church sequential synthesis problem over finite non-empty alphabets `(I, O)` with
DMA specification `spec : DMA (I × O) Q` and explicit complete alphabet enumerations. -/
structure ChurchProblem (I O Q : Type*) [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] [Fintype Q] [DecidableEq Q] where
  -- Deterministic Muller automaton specification over paired input/output streams.
  spec : DMA (I × O) Q
  -- Complete non-empty list of all input symbols.
  inputList : List I
  -- Completeness of `inputList`.
  inputList_complete : ∀ i : I, i ∈ inputList
  -- Non-emptiness of `inputList`.
  inputList_nonempty : inputList ≠ []
  -- Complete non-empty list of all output symbols.
  outputList : List O
  -- Completeness of `outputList`.
  outputList_complete : ∀ o : O, o ∈ outputList
  -- Non-emptiness of `outputList`.
  outputList_nonempty : outputList ≠ []

/-- Vertex type of the Church synthesis game arena: `Sum.inl q` is Environment's turn (choose
`i ∈ I`), and `Sum.inr (q, i)` is System's turn (choose `o ∈ O` to step to `spec.step q (i, o)`). -/
abbrev ChurchVertex (I Q : Type*) := Q ⊕ (Q × I)

/-- Project a subset of `ChurchVertex I Q` onto its `Sum.inl` automaton-state vertices. -/
def projQ {I Q : Type*} [DecidableEq I] [Fintype Q] [DecidableEq Q]
    (S : Finset (ChurchVertex I Q)) : Finset Q :=
  Finset.univ.filter (fun q => Sum.inl q ∈ S)

/-- Membership characterization of `projQ`. -/
theorem mem_projQ_iff {I Q : Type*} [DecidableEq I] [Fintype Q] [DecidableEq Q]
    (S : Finset (ChurchVertex I Q)) (q : Q) :
    q ∈ projQ S ↔ Sum.inl q ∈ S := by
  simp [projQ]

section ChurchReduction

variable {I O Q : Type*} [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] [Fintype Q] [DecidableEq Q]

/-- The finite turn-based Muller game associated with `ChurchProblem P`. -/
def churchMullerGame (P : ChurchProblem I O Q) : MullerGame (ChurchVertex I Q) where
  owner := fun v => match v with
    | Sum.inl _ => .p1
    | Sum.inr _ => .p0
  movesList := fun v => match v with
    | Sum.inl q => P.inputList.map (fun i => Sum.inr (q, i))
    | Sum.inr (q, i) => P.outputList.map (fun o => Sum.inl (P.spec.step q (i, o)))
  movesList_nonempty := fun v => by
    cases v with
    | inl q => simp [P.inputList_nonempty]
    | inr qi => simp [P.outputList_nonempty]
  acc := Finset.univ.filter (fun S => projQ S ∈ P.spec.acc)

/-- Edge characterization from an Environment vertex `Sum.inl q` in `churchMullerGame P`. -/
theorem churchMullerGame_edge_inl (P : ChurchProblem I O Q) (q : Q) (v : ChurchVertex I Q) :
    (churchMullerGame P).toGameArena.edge (Sum.inl q) v ↔ ∃ i : I, v = Sum.inr (q, i) := by
  simp only [GameArena.edge, GameArena.mem_moves_iff, churchMullerGame, List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, P.inputList_complete i, rfl⟩

/-- Edge characterization from a System vertex `Sum.inr (q, i)` in `churchMullerGame P`. -/
theorem churchMullerGame_edge_inr (P : ChurchProblem I O Q) (q : Q) (i : I)
    (v : ChurchVertex I Q) :
    (churchMullerGame P).toGameArena.edge (Sum.inr (q, i)) v ↔
      ∃ o : O, v = Sum.inl (P.spec.step q (i, o)) := by
  simp only [GameArena.edge, GameArena.mem_moves_iff, churchMullerGame, List.mem_map]
  constructor
  · rintro ⟨o, _, rfl⟩
    exact ⟨o, rfl⟩
  · rintro ⟨o, rfl⟩
    exact ⟨o, P.outputList_complete o, rfl⟩

/-- The alternating play in `churchMullerGame P` determined by a paired stream
`w : ℕ → I × O`: at step `2 * n` it stands at `Sum.inl (P.spec.run w n)`, and at step
`2 * n + 1` it stands at `Sum.inr (P.spec.run w n, (w n).1)`. -/
def churchPlayOfStream (P : ChurchProblem I O Q) (w : ℕ → I × O) : Play (ChurchVertex I Q) :=
  fun t =>
    if t % 2 = 0 then
      Sum.inl (P.spec.run w (t / 2))
    else
      Sum.inr (P.spec.run w (t / 2), (w (t / 2)).1)

/-- At even time `2 * n`, `churchPlayOfStream` is at `Sum.inl (P.spec.run w n)`. -/
@[simp] theorem churchPlayOfStream_even (P : ChurchProblem I O Q) (w : ℕ → I × O) (n : ℕ) :
    churchPlayOfStream P w (2 * n) = Sum.inl (P.spec.run w n) := by
  unfold churchPlayOfStream
  have hdiv : (2 * n) / 2 = n := by omega
  simp [hdiv]

/-- At odd time `2 * n + 1`, `churchPlayOfStream` is at `Sum.inr (P.spec.run w n, (w n).1)`. -/
@[simp] theorem churchPlayOfStream_odd (P : ChurchProblem I O Q) (w : ℕ → I × O) (n : ℕ) :
    churchPlayOfStream P w (2 * n + 1) = Sum.inr (P.spec.run w n, (w n).1) := by
  unfold churchPlayOfStream
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hdiv]

/-- `churchPlayOfStream P w` is always a valid infinite play from `Sum.inl P.spec.start`. -/
theorem churchPlayOfStream_isPlayFrom (P : ChurchProblem I O Q) (w : ℕ → I × O) :
    IsPlayFrom (churchMullerGame P).toGameArena (Sum.inl P.spec.start) (churchPlayOfStream P w) := by
  refine ⟨by simpa [DMA.run] using churchPlayOfStream_even P w 0, fun t => ?_⟩
  rcases Nat.even_or_odd t with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have h2 : n + n = 2 * n := by omega
    rw [h2, churchPlayOfStream_even, churchPlayOfStream_odd, churchMullerGame_edge_inl]
    exact ⟨(w n).1, rfl⟩
  · have h2 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rw [h2, churchPlayOfStream_odd, churchPlayOfStream_even, churchMullerGame_edge_inr]
    exact ⟨(w n).2, by simp [DMA.run]⟩

/-- Projecting `infSet (churchPlayOfStream P w)` onto `Sum.inl` recovers `infSet (P.spec.run w)`
exactly. -/
theorem projQ_infSet_churchPlayOfStream (P : ChurchProblem I O Q) (w : ℕ → I × O) :
    projQ (infSet (churchPlayOfStream P w)) = infSet (P.spec.run w) := by
  ext q
  rw [mem_projQ_iff, mem_infSet_iff, mem_infSet_iff, InfOften, InfOften]
  constructor
  · intro h N
    obtain ⟨t, ht, hEq⟩ := h (2 * N)
    rcases Nat.even_or_odd t with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have h2 : n + n = 2 * n := by omega
      rw [h2, churchPlayOfStream_even] at hEq
      exact ⟨n, by omega, Sum.inl.inj hEq⟩
    · rw [churchPlayOfStream_odd] at hEq
      cases hEq
  · intro h N
    obtain ⟨n, hn, hEq⟩ := h N
    refine ⟨2 * n, by omega, ?_⟩
    rw [churchPlayOfStream_even, hEq]

/-- Acceptance of `w` by `P.spec` coincides with Player 0 winning `churchPlayOfStream P w` in
`churchMullerGame P`. -/
theorem churchPlayOfStream_mullerWin_p0_iff (P : ChurchProblem I O Q) (w : ℕ → I × O) :
    MullerWin (churchMullerGame P) .p0 (churchPlayOfStream P w) ↔ P.spec.Accepts w := by
  simp [MullerWin, churchMullerGame, projQ_infSet_churchPlayOfStream, DMA.Accepts]

/-- Rejection of `w` by `P.spec` coincides with Player 1 winning `churchPlayOfStream P w` in
`churchMullerGame P`. -/
theorem churchPlayOfStream_mullerWin_p1_iff (P : ChurchProblem I O Q) (w : ℕ → I × O) :
    MullerWin (churchMullerGame P) .p1 (churchPlayOfStream P w) ↔ ¬ P.spec.Accepts w := by
  simp [MullerWin, churchMullerGame, projQ_infSet_churchPlayOfStream, DMA.Accepts]

/-- Helper selecting an output symbol `o ∈ P.outputList` whose transition reaches target vertex
`tgt`, defaulting to the head of `P.outputList` when none matches. -/
def churchPickOutput (P : ChurchProblem I O Q) (q : Q) (i : I) (tgt : ChurchVertex I Q) : O :=
  match P.outputList.find? (fun o => decide (Sum.inl (P.spec.step q (i, o)) = tgt)) with
  | some o => o
  | none => P.outputList.head P.outputList_nonempty

/-- Whenever `tgt` is a legal move from `Sum.inr (q, i)`, `churchPickOutput` returns an output
`o` whose transition equals `tgt`. -/
theorem churchPickOutput_spec (P : ChurchProblem I O Q) (q : Q) (i : I)
    {tgt : ChurchVertex I Q}
    (hedge : (churchMullerGame P).toGameArena.edge (Sum.inr (q, i)) tgt) :
    Sum.inl (P.spec.step q (i, churchPickOutput P q i tgt)) = tgt := by
  unfold churchPickOutput
  cases h : P.outputList.find? (fun o => decide (Sum.inl (P.spec.step q (i, o)) = tgt)) with
  | some o =>
      have hdec : decide (Sum.inl (P.spec.step q (i, o)) = tgt) = true :=
        @List.find?_some O (fun x => decide (Sum.inl (P.spec.step q (i, x)) = tgt))
          o P.outputList h
      exact of_decide_eq_true hdec
  | none =>
      obtain ⟨o, ho⟩ := (churchMullerGame_edge_inr P q i tgt).mp hedge
      have hfalse := List.find?_eq_none.mp h o (P.outputList_complete o)
      simp [ho.symm] at hfalse

/-- Synthesize a finite-state Mealy controller with memory `Q × M` from any finite-memory strategy
`fms0` for Player 0 in `churchMullerGame P`. -/
def churchSynthesizeController {M : Type*} (P : ChurchProblem I O Q)
    (fms0 : FiniteMemoryStrategy (ChurchVertex I Q) M) : MealyController I O (Q × M) where
  init := (P.spec.start, fms0.init)
  out := fun qm i =>
    let m' := fms0.update qm.2 (Sum.inl qm.1)
    let tgt := fms0.next m' (Sum.inr (qm.1, i))
    churchPickOutput P qm.1 i tgt
  update := fun qm i =>
    let m' := fms0.update qm.2 (Sum.inl qm.1)
    let tgt := fms0.next m' (Sum.inr (qm.1, i))
    let o := churchPickOutput P qm.1 i tgt
    (P.spec.step qm.1 (i, o), fms0.update m' (Sum.inr (qm.1, i)))

/-- Correctness of controller synthesis: if `fms0` wins `churchMullerGame P` for Player 0 from
`Sum.inl P.spec.start`, then `churchSynthesizeController P fms0` realizes `P.spec`. -/
theorem churchSynthesizeController_realizes {M : Type*} (P : ChurchProblem I O Q)
    {fms0 : FiniteMemoryStrategy (ChurchVertex I Q) M}
    (hwin : fms0.WinsFrom (churchMullerGame P).toGameArena .p0
      (MullerWin (churchMullerGame P) .p0) (Sum.inl P.spec.start)) :
    (churchSynthesizeController P fms0).Realizes P.spec := by
  intro inp
  let C := churchSynthesizeController P fms0
  let w : ℕ → I × O := fun n => (inp n, C.eval inp n)
  let π : Play (ChurchVertex I Q) := churchPlayOfStream P w
  have hsync : ∀ n : ℕ,
      (C.memRun inp n).1 = P.spec.run w n ∧
      (C.memRun inp n).2 = fms0.memRun π (2 * n) := by
    intro n
    induction n with
    | zero =>
        exact ⟨rfl, rfl⟩
    | succ n ih =>
        obtain ⟨hq, hm⟩ := ih
        have hstep1 : fms0.memRun π (2 * n + 1) =
            fms0.update (C.memRun inp n).2 (Sum.inl (C.memRun inp n).1) := by
          rw [FiniteMemoryStrategy.memRun, ← hm]
          simp [π, hq]
        have hstep2 : fms0.memRun π (2 * (n + 1)) =
            fms0.update (fms0.memRun π (2 * n + 1)) (Sum.inr ((C.memRun inp n).1, inp n)) := by
          have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
          rw [h2, FiniteMemoryStrategy.memRun]
          simp [π, w, hq]
        refine ⟨?_, ?_⟩
        · rw [MealyController.memRun]
          change P.spec.step (C.memRun inp n).1 (inp n, C.out (C.memRun inp n) (inp n)) =
            P.spec.step (P.spec.run w n) (inp n, C.out (C.memRun inp n) (inp n))
          rw [hq]
        · rw [MealyController.memRun, hstep2, hstep1]
          rfl
  have hconf : fms0.Conforms (churchMullerGame P).toGameArena .p0 π := by
    intro t ho
    rcases Nat.even_or_odd t with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have h2 : n + n = 2 * n := by omega
      rw [h2] at ho
      simp [π, churchMullerGame] at ho
    · have h2 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
      rw [h2]
      dsimp only [π]
      rw [churchPlayOfStream_even, churchPlayOfStream_odd]
      obtain ⟨hq, hm⟩ := hsync n
      have hmem_odd : fms0.memRun π (2 * n + 1) =
          fms0.update (C.memRun inp n).2 (Sum.inl (C.memRun inp n).1) := by
        rw [FiniteMemoryStrategy.memRun, ← hm]
        simp [π, hq]
      change Sum.inl (P.spec.run w (n + 1)) =
        fms0.next (fms0.memRun π (2 * n + 1)) (Sum.inr (P.spec.run w n, (w n).1))
      rw [hmem_odd, ← hq]
      have hleg : (churchMullerGame P).toGameArena.edge
          (Sum.inr ((C.memRun inp n).1, inp n))
          (fms0.next (fms0.update (C.memRun inp n).2 (Sum.inl (C.memRun inp n).1))
            (Sum.inr ((C.memRun inp n).1, inp n))) :=
        hwin.1 _ _ rfl
      have hpick := churchPickOutput_spec P (C.memRun inp n).1 (inp n) hleg
      change Sum.inl (P.spec.step (P.spec.run w n) (inp n, C.out (C.memRun inp n) (inp n))) = _
      rw [← hq]
      exact hpick
  have hwinπ : MullerWin (churchMullerGame P) .p0 π :=
    hwin.2 π (churchPlayOfStream_isPlayFrom P w) hconf
  exact (churchPlayOfStream_mullerWin_p0_iff P w).mp hwinπ

/-- Synthesize a finite-state spoiling environment with memory `Q × M` from any finite-memory
strategy `fms1` for Player 1 in `churchMullerGame P`. -/
def churchSynthesizeSpoiler {M : Type*} (P : ChurchProblem I O Q)
    (fms1 : FiniteMemoryStrategy (ChurchVertex I Q) M) : MealySpoiler I O (Q × M) where
  init := (P.spec.start, fms1.init)
  inp := fun qm =>
    match fms1.next qm.2 (Sum.inl qm.1) with
    | Sum.inr (_, i) => i
    | Sum.inl _ => P.inputList.head P.inputList_nonempty
  update := fun qm o =>
    let i := match fms1.next qm.2 (Sum.inl qm.1) with
      | Sum.inr (_, i) => i
      | Sum.inl _ => P.inputList.head P.inputList_nonempty
    let m' := fms1.update qm.2 (Sum.inl qm.1)
    (P.spec.step qm.1 (i, o), fms1.update m' (Sum.inr (qm.1, i)))

/-- Correctness of spoiler synthesis: if `fms1` wins `churchMullerGame P` for Player 1 from
`Sum.inl P.spec.start`, then `churchSynthesizeSpoiler P fms1` defeats every causal system
operator `f`. -/
theorem churchSynthesizeSpoiler_spoils {M : Type*} (P : ChurchProblem I O Q)
    {fms1 : FiniteMemoryStrategy (ChurchVertex I Q) M}
    (hwin : fms1.WinsFrom (churchMullerGame P).toGameArena .p1
      (MullerWin (churchMullerGame P) .p1) (Sum.inl P.spec.start)) :
    (churchSynthesizeSpoiler P fms1).Spoils P.spec := by
  intro f
  let S := churchSynthesizeSpoiler P fms1
  let inp : ℕ → I := spoilerInput S f
  let w : ℕ → I × O := fun n => (inp n, f.eval inp n)
  let π : Play (ChurchVertex I Q) := churchPlayOfStream P w
  have hinp_spec : ∀ q : Q, ∀ m : M,
      fms1.next m (Sum.inl q) = Sum.inr (q, S.inp (q, m)) := by
    intro q m
    have hleg : (churchMullerGame P).toGameArena.edge (Sum.inl q) (fms1.next m (Sum.inl q)) :=
      hwin.1 m (Sum.inl q) rfl
    obtain ⟨i, hi⟩ := (churchMullerGame_edge_inl P q _).mp hleg
    simp [S, churchSynthesizeSpoiler, hi]
  have hsync : ∀ n : ℕ,
      (spoilerTraceState S f n).2.1 = P.spec.run w n ∧
      (spoilerTraceState S f n).2.2 = fms1.memRun π (2 * n) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
        obtain ⟨hq, hm⟩ := ih
        have hstep1 : fms1.memRun π (2 * n + 1) =
            fms1.update (spoilerTraceState S f n).2.2 (Sum.inl (spoilerTraceState S f n).2.1) := by
          rw [FiniteMemoryStrategy.memRun, ← hm]
          simp [π, hq]
        have hstep2 : fms1.memRun π (2 * (n + 1)) =
            fms1.update (fms1.memRun π (2 * n + 1))
              (Sum.inr ((spoilerTraceState S f n).2.1, inp n)) := by
          have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
          rw [h2, FiniteMemoryStrategy.memRun]
          simp [π, w, hq]
        have hinp_eq : (match fms1.next (spoilerTraceState S f n).2.2
            (Sum.inl (spoilerTraceState S f n).2.1) with
            | Sum.inr (_, i) => i
            | Sum.inl _ => P.inputList.head P.inputList_nonempty) = inp n := rfl
        refine ⟨?_, ?_⟩
        · rw [spoilerTraceState_snd_succ]
          change P.spec.step (spoilerTraceState S f n).2.1
            ((match fms1.next (spoilerTraceState S f n).2.2
              (Sum.inl (spoilerTraceState S f n).2.1) with
              | Sum.inr (_, i) => i
              | Sum.inl _ => P.inputList.head P.inputList_nonempty),
             f.eval inp n) = P.spec.run w (n + 1)
          rw [hinp_eq, hq]
          rfl
        · rw [spoilerTraceState_snd_succ]
          change fms1.update (fms1.update (spoilerTraceState S f n).2.2
            (Sum.inl (spoilerTraceState S f n).2.1))
            (Sum.inr ((spoilerTraceState S f n).2.1,
              (match fms1.next (spoilerTraceState S f n).2.2
                (Sum.inl (spoilerTraceState S f n).2.1) with
                | Sum.inr (_, i) => i
                | Sum.inl _ => P.inputList.head P.inputList_nonempty))) =
            fms1.memRun π (2 * (n + 1))
          rw [hinp_eq, hstep2, hstep1]
  have hconf : fms1.Conforms (churchMullerGame P).toGameArena .p1 π := by
    intro t ho
    rcases Nat.even_or_odd t with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have h2 : n + n = 2 * n := by omega
      rw [h2]
      change churchPlayOfStream P w (2 * n + 1) =
        fms1.next (fms1.memRun π (2 * n)) (churchPlayOfStream P w (2 * n))
      rw [churchPlayOfStream_even, churchPlayOfStream_odd]
      obtain ⟨hq, hm⟩ := hsync n
      have hspec := hinp_spec (spoilerTraceState S f n).2.1 (spoilerTraceState S f n).2.2
      rw [hq, hm] at hspec
      have hinp_n : S.inp (P.spec.run w n, fms1.memRun π (2 * n)) = inp n := by
        change S.inp (P.spec.run w n, fms1.memRun π (2 * n)) = S.inp (spoilerTraceState S f n).2
        rw [← hq, ← hm]
      rw [hspec, hinp_n]
    · simp [π, churchMullerGame] at ho
  have hwinπ : MullerWin (churchMullerGame P) .p1 π :=
    hwin.2 π (churchPlayOfStream_isPlayFrom P w) hconf
  exact (churchPlayOfStream_mullerWin_p1_iff P w).mp hwinπ

/-- Computable decision procedure for Church realizability given an explicit enumeration
`e : Fin n ≃ ChurchVertex I Q`. -/
def decideChurchSynthesisWithEquiv {n : ℕ} (P : ChurchProblem I O Q)
    (e : Fin n ≃ ChurchVertex I Q) : Bool :=
  decide (Sum.inl P.spec.start ∈ (solveMullerWithEquiv (churchMullerGame P) e).W0)

/-- Computable synthesis of a Mealy controller from `solveMullerWithEquiv`. -/
def synthesizeControllerWithEquiv {n : ℕ} (P : ChurchProblem I O Q)
    (e : Fin n ≃ ChurchVertex I Q) :
    MealyController I O (Q × Equiv.Perm (ChurchVertex I Q)) :=
  churchSynthesizeController P (solveMullerWithEquiv (churchMullerGame P) e).fms0

/-- Computable synthesis of a Mealy spoiler from `solveMullerWithEquiv`. -/
def synthesizeSpoilerWithEquiv {n : ℕ} (P : ChurchProblem I O Q)
    (e : Fin n ≃ ChurchVertex I Q) :
    MealySpoiler I O (Q × Equiv.Perm (ChurchVertex I Q)) :=
  churchSynthesizeSpoiler P (solveMullerWithEquiv (churchMullerGame P) e).fms1

/-- **Computable Büchi–Landweber Church Synthesis Theorem (with explicit enumeration `e`):**
1. `decideChurchSynthesisWithEquiv P e = true ↔ IsRealizable P.spec`;
2. If `true`, `synthesizeControllerWithEquiv P e` is a realizing finite-state Mealy controller;
3. If `false`, `synthesizeSpoilerWithEquiv P e` is a finite-state Mealy spoiler defeating every
   causal system operator. -/
theorem bl69_church_synthesis_computable {n : ℕ} (P : ChurchProblem I O Q)
    (e : Fin n ≃ ChurchVertex I Q) :
    (decideChurchSynthesisWithEquiv P e = true ↔ IsRealizable P.spec) ∧
    (decideChurchSynthesisWithEquiv P e = true →
      (synthesizeControllerWithEquiv P e).Realizes P.spec) ∧
    (decideChurchSynthesisWithEquiv P e = false →
      (synthesizeSpoilerWithEquiv P e).Spoils P.spec) := by
  obtain ⟨hpart, _, _, hwin0, hwin1⟩ :=
    bl69_muller_finite_memory_determinacy_computable (churchMullerGame P) e
  have hreal : decideChurchSynthesisWithEquiv P e = true →
      (synthesizeControllerWithEquiv P e).Realizes P.spec := by
    intro ht
    have hmem0 : Sum.inl P.spec.start ∈ (solveMullerWithEquiv (churchMullerGame P) e).W0 :=
      of_decide_eq_true ht
    exact churchSynthesizeController_realizes P (hwin0 (Sum.inl P.spec.start) hmem0)
  have hspoil : decideChurchSynthesisWithEquiv P e = false →
      (synthesizeSpoilerWithEquiv P e).Spoils P.spec := by
    intro hf
    have hnot0 : Sum.inl P.spec.start ∉ (solveMullerWithEquiv (churchMullerGame P) e).W0 :=
      of_decide_eq_false hf
    have huniv : Sum.inl P.spec.start ∈
        (solveMullerWithEquiv (churchMullerGame P) e).W0 ∪
        (solveMullerWithEquiv (churchMullerGame P) e).W1 := by
      rw [hpart]; exact Finset.mem_univ _
    have hmem1 : Sum.inl P.spec.start ∈ (solveMullerWithEquiv (churchMullerGame P) e).W1 :=
      (Finset.mem_union.mp huniv).resolve_left hnot0
    exact churchSynthesizeSpoiler_spoils P (hwin1 (Sum.inl P.spec.start) hmem1)
  refine ⟨?_, hreal, hspoil⟩
  constructor
  · intro ht
    exact (hreal ht).isRealizable
  · intro hR
    cases hb : decideChurchSynthesisWithEquiv P e with
    | true => rfl
    | false => exact absurd hR (hspoil hb).not_isRealizable

/-- Decision procedure for Church's synthesis problem over arbitrary finite `(I, O, Q)`. -/
noncomputable def decideChurchSynthesis (P : ChurchProblem I O Q) : Bool :=
  decideChurchSynthesisWithEquiv P (Fintype.equivFin (ChurchVertex I Q)).symm

/-- **Flagship Theorem 3 (Büchi–Landweber Solution to Church's Synthesis Problem):**
For every Church sequential synthesis problem `P` over finite non-empty alphabets `(I, O)` with
deterministic Muller automaton specification `P.spec : DMA (I × O) Q`:
1. Realizability is decidable (`decideChurchSynthesis P = true ↔ IsRealizable P.spec`);
2. Finite-state synthesis dichotomy holds: either Player `O` (System) has a finite-state Mealy
   controller realizing `P.spec` against all `I`-streams, OR Player `I` (Environment) has a
   finite-state Mealy spoiling transducer defeating every causal (even infinite-memory) System
   operator;
3. The synthesized state space has size `|Q| * (|Q| + |Q| * |I|)!`. -/
theorem bl69_church_synthesis_theorem (P : ChurchProblem I O Q) :
    (decideChurchSynthesis P = true ↔ IsRealizable P.spec) ∧
    (Fintype.card (Q × Equiv.Perm (ChurchVertex I Q)) =
      Fintype.card Q * (Fintype.card Q + Fintype.card Q * Fintype.card I).factorial) ∧
    ((∃ C : MealyController I O (Q × Equiv.Perm (ChurchVertex I Q)), C.Realizes P.spec) ∨
     (∃ S : MealySpoiler I O (Q × Equiv.Perm (ChurchVertex I Q)), S.Spoils P.spec)) := by
  let e := (Fintype.equivFin (ChurchVertex I Q)).symm
  obtain ⟨hiff, hreal, hspoil⟩ := bl69_church_synthesis_computable P e
  refine ⟨hiff, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_sum, Fintype.card_prod]
  · cases hb : decideChurchSynthesis P with
    | true => exact Or.inl ⟨synthesizeControllerWithEquiv P e, hreal hb⟩
    | false => exact Or.inr ⟨synthesizeSpoilerWithEquiv P e, hspoil hb⟩

end ChurchReduction

/-! ## Section 3: Memory Necessity Separation (`Positional ⊊ FiniteMemory`) -/

/-- Explicit 3-vertex Muller game on `Fin 3` (`0` = hub, `1` and `2` = leaves) where Player 0
owns all vertices and must visit BOTH `1` and `2` infinitely often (`acc = {{0, 1, 2}}`). -/
def alternatingVisitGame : MullerGame (Fin 3) where
  owner := fun _ => .p0
  movesList := fun v => match v with
    | ⟨0, _⟩ => [⟨1, by omega⟩, ⟨2, by omega⟩]
    | ⟨1, _⟩ => [⟨0, by omega⟩]
    | ⟨2, _⟩ => [⟨0, by omega⟩]
  movesList_nonempty := fun v => by
    match v with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
    | ⟨2, _⟩ => simp
  acc := {({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin 3))}

/-- No positional strategy can win `alternatingVisitGame` for Player 0 from vertex `0`. -/
theorem alternatingVisitGame_no_positional_winner :
    ∀ σ : PosStrategy (Fin 3),
      ¬ σ.WinsFrom alternatingVisitGame.toGameArena .p0
        (MullerWin alternatingVisitGame .p0) 0 := by
  intro σ hwin
  have hleg0 : alternatingVisitGame.toGameArena.edge 0 (σ 0) := hwin.1 0 rfl
  have hσ0_cases : σ 0 = 1 ∨ σ 0 = 2 := by
    have hmem : σ 0 ∈ alternatingVisitGame.movesList 0 :=
      (alternatingVisitGame.toGameArena.mem_moves_iff 0 (σ 0)).mp hleg0
    simpa [alternatingVisitGame] using hmem
  let π : Play (Fin 3) := inducedPosPlay alternatingVisitGame.toGameArena σ id 0
  have hplay : IsPlayFrom alternatingVisitGame.toGameArena 0 π := by
    have h := inducedPosPlay_isPlayIn alternatingVisitGame.toGameArena
      (σ₀ := σ) (σ₁ := id)
      ((PosStrategy.isLegalOn_univ_iff _ _ _).mpr hwin.1)
      (fun v _ ho => by cases ho) (Finset.mem_univ (0 : Fin 3))
    exact h.1
  have hconf : σ.Conforms alternatingVisitGame.toGameArena .p0 π :=
    inducedPosPlay_conforms_p0 alternatingVisitGame.toGameArena σ id 0
  have hacc : infSet π ∈ alternatingVisitGame.acc := hwin.2 π hplay hconf
  have hinf_eq : infSet π = {0, 1, 2} := by
    simpa [alternatingVisitGame] using hacc
  rcases hσ0_cases with h1 | h2
  · have hleg1 : σ 1 = 0 := by
      have hmem : σ 1 ∈ alternatingVisitGame.movesList 1 :=
        (alternatingVisitGame.toGameArena.mem_moves_iff 1 (σ 1)).mp (hwin.1 1 rfl)
      simpa [alternatingVisitGame] using hmem
    have hno2 : ∀ n : ℕ, π n = 0 ∨ π n = 1 := by
      intro n
      induction n with
      | zero => left; rfl
      | succ n ih =>
          have hstep : π (n + 1) = σ (π n) := hconf n rfl
          rw [hstep]
          rcases ih with h0 | h1'
          · right; rw [h0, h1]
          · left; rw [h1', hleg1]
    have h2_mem : (2 : Fin 3) ∈ infSet π := by rw [hinf_eq]; decide
    obtain ⟨n, _, hn2⟩ := (mem_infSet_iff π 2).mp h2_mem 0
    rcases hno2 n with h0 | h1'
    · rw [h0] at hn2; exact absurd hn2 (by decide)
    · rw [h1'] at hn2; exact absurd hn2 (by decide)
  · have hleg2 : σ 2 = 0 := by
      have hmem : σ 2 ∈ alternatingVisitGame.movesList 2 :=
        (alternatingVisitGame.toGameArena.mem_moves_iff 2 (σ 2)).mp (hwin.1 2 rfl)
      simpa [alternatingVisitGame] using hmem
    have hno1 : ∀ n : ℕ, π n = 0 ∨ π n = 2 := by
      intro n
      induction n with
      | zero => left; rfl
      | succ n ih =>
          have hstep : π (n + 1) = σ (π n) := hconf n rfl
          rw [hstep]
          rcases ih with h0 | h2'
          · right; rw [h0, h2]
          · left; rw [h2', hleg2]
    have h1_mem : (1 : Fin 3) ∈ infSet π := by rw [hinf_eq]; decide
    obtain ⟨n, _, hn1⟩ := (mem_infSet_iff π 1).mp h1_mem 0
    rcases hno1 n with h0 | h2'
    · rw [h0] at hn1; exact absurd hn1 (by decide)
    · rw [h2'] at hn1; exact absurd hn1 (by decide)

/-- Explicit 2-state (`Bool`-memory) finite-memory strategy winning `alternatingVisitGame`:
toggles memory bit upon each visit to hub `0` to alternate between `1` and `2`. -/
def alternatingVisitStrategy : FiniteMemoryStrategy (Fin 3) Bool where
  init := false
  update := fun b v => if v = 0 then !b else b
  next := fun b v => if v = 0 then (if b then 2 else 1) else 0

/-- The 2-state finite-memory strategy `alternatingVisitStrategy` wins `alternatingVisitGame`
for Player 0 from vertex `0`. -/
theorem alternatingVisitGame_two_state_winner :
    alternatingVisitStrategy.WinsFrom alternatingVisitGame.toGameArena .p0
      (MullerWin alternatingVisitGame .p0) 0 := by
  refine ⟨?_, ?_⟩
  · intro b v _
    match v, b with
    | ⟨0, _⟩, false => simp [alternatingVisitGame, alternatingVisitStrategy, GameArena.edge,
        GameArena.mem_moves_iff]
    | ⟨0, _⟩, true => simp [alternatingVisitGame, alternatingVisitStrategy, GameArena.edge,
        GameArena.mem_moves_iff]
    | ⟨1, _⟩, _ => simp [alternatingVisitGame, alternatingVisitStrategy, GameArena.edge,
        GameArena.mem_moves_iff]
    | ⟨2, _⟩, _ => simp [alternatingVisitGame, alternatingVisitStrategy, GameArena.edge,
        GameArena.mem_moves_iff]
  · intro π hπ hc
    have hperiod : ∀ k : ℕ,
        π (4 * k) = 0 ∧ alternatingVisitStrategy.memRun π (4 * k) = false ∧
        π (4 * k + 1) = 1 ∧ alternatingVisitStrategy.memRun π (4 * k + 1) = true ∧
        π (4 * k + 2) = 0 ∧ alternatingVisitStrategy.memRun π (4 * k + 2) = true ∧
        π (4 * k + 3) = 2 ∧ alternatingVisitStrategy.memRun π (4 * k + 3) = false := by
      intro k
      induction k with
      | zero =>
          have h0 : π 0 = 0 := hπ.1
          have hm0 : alternatingVisitStrategy.memRun π 0 = false := rfl
          have h1 : π 1 = 1 := by
            rw [hc 0 rfl, h0, hm0]; decide
          have hm1 : alternatingVisitStrategy.memRun π 1 = true := by
            rw [FiniteMemoryStrategy.memRun, h0, hm0]; decide
          have h2 : π 2 = 0 := by
            rw [hc 1 rfl, h1, hm1]; decide
          have hm2 : alternatingVisitStrategy.memRun π 2 = true := by
            rw [FiniteMemoryStrategy.memRun, h1, hm1]; decide
          have h3 : π 3 = 2 := by
            rw [hc 2 rfl, h2, hm2]; decide
          have hm3 : alternatingVisitStrategy.memRun π 3 = false := by
            rw [FiniteMemoryStrategy.memRun, h2, hm2]; decide
          exact ⟨h0, hm0, h1, hm1, h2, hm2, h3, hm3⟩
      | succ k ih =>
          rcases ih with ⟨_, _, _, _, _, _, h3, hm3⟩
          have h4 : π (4 * (k + 1)) = 0 := by
            have hidx : 4 * (k + 1) = 4 * k + 3 + 1 := by omega
            rw [hidx, hc (4 * k + 3) rfl, h3, hm3]; decide
          have hm4 : alternatingVisitStrategy.memRun π (4 * (k + 1)) = false := by
            have hidx : 4 * (k + 1) = 4 * k + 3 + 1 := by omega
            rw [hidx, FiniteMemoryStrategy.memRun, h3, hm3]; decide
          have h5 : π (4 * (k + 1) + 1) = 1 := by
            rw [hc (4 * (k + 1)) rfl, h4, hm4]; decide
          have hm5 : alternatingVisitStrategy.memRun π (4 * (k + 1) + 1) = true := by
            rw [FiniteMemoryStrategy.memRun, h4, hm4]; decide
          have h6 : π (4 * (k + 1) + 2) = 0 := by
            rw [hc (4 * (k + 1) + 1) rfl, h5, hm5]; decide
          have hm6 : alternatingVisitStrategy.memRun π (4 * (k + 1) + 2) = true := by
            rw [FiniteMemoryStrategy.memRun, h5, hm5]; decide
          have h7 : π (4 * (k + 1) + 3) = 2 := by
            rw [hc (4 * (k + 1) + 2) rfl, h6, hm6]; decide
          have hm7 : alternatingVisitStrategy.memRun π (4 * (k + 1) + 3) = false := by
            rw [FiniteMemoryStrategy.memRun, h6, hm6]; decide
          exact ⟨h4, hm4, h5, hm5, h6, hm6, h7, hm7⟩
    have hinf : infSet π = {0, 1, 2} := by
      ext v
      simp only [mem_infSet_iff, InfOften, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro _
        match v with
        | ⟨0, _⟩ => left; rfl
        | ⟨1, _⟩ => right; left; rfl
        | ⟨2, _⟩ => right; right; rfl
      · rintro (rfl | rfl | rfl) N
        · exact ⟨4 * N, by omega, (hperiod N).1⟩
        · exact ⟨4 * N + 1, by omega, (hperiod N).2.2.1⟩
        · exact ⟨4 * N + 3, by omega, (hperiod N).2.2.2.2.2.2.1⟩
    simp [MullerWin, alternatingVisitGame, hinf]

/-- **Memory Necessity Separation (`Positional ⊊ FiniteMemory`):**
On the 3-vertex Muller game `alternatingVisitGame`, NO positional strategy wins for Player 0
from vertex `0`, whereas an explicit 2-state finite-memory strategy (`Fintype.card Bool = 2`)
wins unconditionally. -/
theorem muller_needs_memory_separation :
    (∀ σ : PosStrategy (Fin 3),
      ¬ σ.WinsFrom alternatingVisitGame.toGameArena .p0
        (MullerWin alternatingVisitGame .p0) 0) ∧
    (Fintype.card Bool = 2 ∧
      alternatingVisitStrategy.WinsFrom alternatingVisitGame.toGameArena .p0
        (MullerWin alternatingVisitGame .p0) 0) :=
  ⟨alternatingVisitGame_no_positional_winner, ⟨rfl, alternatingVisitGame_two_state_winner⟩⟩

/-! ## Section 4: Kernel-Verified `decide` / `rfl` Witnesses -/

/-- Concrete 3-vertex parity game with priorities `{1, 2}` and mixed player ownership:
- vertex `0` (Player 0, prio 2): moves `[0, 1]`;
- vertex `1` (Player 1, prio 1): moves `[0, 2]`;
- vertex `2` (Player 0, prio 1): moves `[2]`. -/
def witnessParity3 : ParityGame (Fin 3) where
  owner := fun v => match v with
    | ⟨0, _⟩ => .p0
    | ⟨1, _⟩ => .p1
    | ⟨2, _⟩ => .p0
  movesList := fun v => match v with
    | ⟨0, _⟩ => [⟨0, by omega⟩, ⟨1, by omega⟩]
    | ⟨1, _⟩ => [⟨0, by omega⟩, ⟨2, by omega⟩]
    | ⟨2, _⟩ => [⟨2, by omega⟩]
  movesList_nonempty := fun v => by
    match v with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
    | ⟨2, _⟩ => simp
  prio := fun v => match v with
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 1

/-- Kernel-verified winning region `W₀ = {0}` for `witnessParity3`. -/
theorem witnessParity3_W0 : (solveParityGame witnessParity3).W0 = {0} := by
  decide

/-- Kernel-verified winning region `W₁ = {1, 2}` for `witnessParity3`. -/
theorem witnessParity3_W1 : (solveParityGame witnessParity3).W1 = {1, 2} := by
  decide

/-- Kernel-verified 4-step trace of the synthesized positional strategies on `witnessParity3`
starting from `0` (staying at `0`) and from `1` (entering absorbing odd loop `2`). -/
theorem witnessParity3_traces :
    let sol := solveParityGame witnessParity3
    inducedPosPlay witnessParity3.toGameArena sol.σ0 sol.σ1 0 1 = 0 ∧
    inducedPosPlay witnessParity3.toGameArena sol.σ0 sol.σ1 1 1 = 2 ∧
    inducedPosPlay witnessParity3.toGameArena sol.σ0 sol.σ1 1 2 = 2 := by
  decide

/-- Concrete 4-vertex parity game with priorities `{0, 1, 2, 3}` exercising BOTH recursive
branches of Zielonka's algorithm (`W_opp1` non-empty in the top call):
- vertex `0` (Player 1, prio 0): moves `[0]`;
- vertex `1` (Player 0, prio 1): moves `[0, 2]`;
- vertex `2` (Player 1, prio 2): moves `[3]`;
- vertex `3` (Player 0, prio 3): moves `[2]`. -/
def witnessParity4 : ParityGame (Fin 4) where
  owner := fun v => match v with
    | ⟨0, _⟩ => .p1
    | ⟨1, _⟩ => .p0
    | ⟨2, _⟩ => .p1
    | ⟨3, _⟩ => .p0
  movesList := fun v => match v with
    | ⟨0, _⟩ => [⟨0, by omega⟩]
    | ⟨1, _⟩ => [⟨0, by omega⟩, ⟨2, by omega⟩]
    | ⟨2, _⟩ => [⟨3, by omega⟩]
    | ⟨3, _⟩ => [⟨2, by omega⟩]
  movesList_nonempty := fun v => by
    match v with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
    | ⟨2, _⟩ => simp
    | ⟨3, _⟩ => simp
  prio := fun v => v.val

/-- Kernel-verified winning region `W₀ = {0, 1}` for `witnessParity4`. -/
theorem witnessParity4_W0 : (solveParityGame witnessParity4).W0 = {0, 1} := by
  decide

/-- Kernel-verified winning region `W₁ = {2, 3}` for `witnessParity4`. -/
theorem witnessParity4_W1 : (solveParityGame witnessParity4).W1 = {2, 3} := by
  decide

/-- Kernel-verified play traces of the synthesized positional strategies on `witnessParity4`:
from `1`, Player 0 immediately escapes to `0` (even loop); from `2`, the play alternates
`2 → 3 → 2 → 3` (max priority 3, odd). -/
theorem witnessParity4_traces :
    let sol := solveParityGame witnessParity4
    inducedPosPlay witnessParity4.toGameArena sol.σ0 sol.σ1 1 1 = 0 ∧
    inducedPosPlay witnessParity4.toGameArena sol.σ0 sol.σ1 1 2 = 0 ∧
    inducedPosPlay witnessParity4.toGameArena sol.σ0 sol.σ1 2 1 = 3 ∧
    inducedPosPlay witnessParity4.toGameArena sol.σ0 sol.σ1 2 2 = 2 := by
  decide

/-- Concrete 3-vertex Büchi witness executing `solveBuchiGame` directly in the kernel on
`witnessParity3`'s arena with Büchi target `{0}`. -/
theorem witnessBuchi3_regions :
    (solveBuchiGame witnessParity3.toGameArena {0}).W0 = {0} ∧
    (solveBuchiGame witnessParity3.toGameArena {0}).W1 = {1, 2} := by
  decide

end PNP.BL69ChurchSynthesisAndSharpnessTheorem
