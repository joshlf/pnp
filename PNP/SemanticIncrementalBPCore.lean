/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PebblingDAGAndBWCore
import PNP.GalesiThapenGameUpperBoundsAndSearch
import PNP.BSIWGraphPebblingHardDAGCore
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

/-!
# Semantic-Incremental Branching Programs, DAG Evaluation, and Zero-Loss Pebbling Compilation

This module sets up the foundational models and graph-theoretic reductions for Dustin Wehr's
exponential lower bound on deterministic semantic-incremental `m`-way branching programs solving
`m-GEN` (*Lower bound for deterministic semantic-incremental branching programs solving GEN*,
`https://arxiv.org/abs/1101.2705`, 2011):

1. **Deterministic `k`-way Branching Programs (`Section 1`):**
   - `KWayBP Var k`: deterministic `k`-way branching programs over input variables `Var` and
     alphabet `Fin k` (encoding `1..k` via `0..(k - 1)`), with halting along every input path,
     yielding `haltTime < size` and deterministic evaluation `eval`.
2. **The `m-GEN` Problem and Semantic-Incremental Programs (`Section 2`):**
   - `GenReach`: closure of the seed element `0` (representing `1` in `1..m`) under a binary
     operation `T : Fin m × Fin m → Fin m`, and decision predicate `mGEN` testing whether `m - 1`
     (representing `m`) lies in the closure.
   - `IsSemanticIncrementalOn` / `IsSemanticIncremental`: when querying `(x, y)` at any step on the
     computation path of `T`, each coordinate `z ∈ {x, y}` is either `0` (`1`) or was output along
     an earlier edge of `T`'s computation path.
3. **DAG Evaluation (`DE_G(k)`), Thrifty Programs, Hard Inputs, and `ancSubDAG` (`Section 3`):**
   - `DEVar`, `DEInput`, `deNodeVal`, `DEProblem`, `IsThriftyOn`, `HardInputSet`, and the exact
     bijection `hardInputEquiv : {I // IsHardInput hk I} ≃ (Fin G.numVerts → Fin k)` giving
     `card = k ^ G.numVerts`.
   - `ancSubDAG G`: the backward-reachable ancestor subgraph of `G.sink`, removing isolated dummy
     sources while preserving `PebDAG` structure, exact size `≤ G.numVerts`, connectedness, unique
     sink, and `BlackPebblable (ancSubDAG G) s → BlackPebblable G s`.
4. **Zero-Loss Black Pebbling Trace Compilation (`Section 4`):**
   - Closed-form Wehr pebbling configuration `wehrPebCfg` and exact zero-loss compiler
     `wehrPebTrace_to_blackPebTrace` into `BlackPebTrace G p` (budget `s = p` without pebble loss).
-/

namespace PNP

namespace SemanticIncrementalBPCore

open PNP.GalesiThapenGameUpperBoundsAndSearch
open PNP.BSIWGraphPebblingHardDAGCore

/-! ## Section 1: Deterministic `k`-Way Branching Programs -/

/-- Execute `t` deterministic steps of a `k`-way transition system from state `s` on input `I`. -/
def bpStepFrom {Var : Type} {k S : Nat} (isSink : Fin S → Bool) (var : Fin S → Var)
    (next : Fin S → Fin k → Fin S) (I : Var → Fin k) (s : Fin S) : Nat → Fin S
  | 0 => s
  | t + 1 =>
      let cur := bpStepFrom isSink var next I s t
      if isSink cur then cur else next cur (I (var cur))

/-- A deterministic `k`-way branching program over input variables `Var` and alphabet `Fin k`
computing a Boolean output, halting on every input `I : Var → Fin k`. -/
structure KWayBP (Var : Type) (k : Nat) where
  -- Number of states in the branching program.
  size : Nat
  -- Non-emptiness of the state space (ensures a start state exists).
  size_pos : 0 < size
  -- Unique designated start state.
  start : Fin size
  -- Output-state indicator (`true` on halting sink states).
  isSink : Fin size → Bool
  -- Input variable queried at each non-output state.
  var : Fin size → Var
  -- Deterministic `k`-way transition function out of each non-output state.
  next : Fin size → Fin k → Fin size
  -- Boolean output label of each output state.
  out : Fin size → Bool
  -- Every input reaches an output state in finitely many steps.
  halts : ∀ I : Var → Fin k, ∃ t : Nat, isSink (bpStepFrom isSink var next I start t) = true

namespace KWayBP

/-- Single-step state transition of `B` on input `I` (output states are absorbing). -/
def step {Var : Type} {k : Nat} (B : KWayBP Var k) (I : Var → Fin k) (q : Fin B.size) :
    Fin B.size :=
  if B.isSink q then q else B.next q (I (B.var q))

/-- State visited by `B` on input `I` after `t` steps from `B.start`. -/
def stateAt {Var : Type} {k : Nat} (B : KWayBP Var k) (I : Var → Fin k) (t : Nat) :
    Fin B.size :=
  bpStepFrom B.isSink B.var B.next I B.start t

/-- `stateAt` at step `0` is `B.start`. -/
@[simp] theorem stateAt_zero {Var : Type} {k : Nat} (B : KWayBP Var k) (I : Var → Fin k) :
    B.stateAt I 0 = B.start := rfl

/-- `stateAt` recurrence at step `t + 1`. -/
@[simp] theorem stateAt_succ {Var : Type} {k : Nat} (B : KWayBP Var k) (I : Var → Fin k)
    (t : Nat) : B.stateAt I (t + 1) = B.step I (B.stateAt I t) := rfl

/-- Shifting `bpStepFrom` by `d` steps agrees with advancing from the intermediate state. -/
theorem bpStepFrom_add {Var : Type} {k S : Nat} (isSink : Fin S → Bool) (var : Fin S → Var)
    (next : Fin S → Fin k → Fin S) (I : Var → Fin k) (s : Fin S) (t d : Nat) :
    bpStepFrom isSink var next I s (t + d) =
      bpStepFrom isSink var next I (bpStepFrom isSink var next I s t) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [← Nat.add_assoc]
      simp only [bpStepFrom]
      rw [ih]

/-- Once `B` enters an output state, it stays at that state forever. -/
theorem stateAt_add_of_isSink {Var : Type} {k : Nat} (B : KWayBP Var k) (I : Var → Fin k)
    {t : Nat} (hs : B.isSink (B.stateAt I t) = true) (d : Nat) :
    B.stateAt I (t + d) = B.stateAt I t := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [← Nat.add_assoc, stateAt_succ, ih]
      unfold step
      rw [hs]
      rfl

/-- Minimum halting step count of `B` on input `I`. -/
noncomputable def haltTime {Var : Type} {k : Nat} (B : KWayBP Var k) (I : Var → Fin k) : Nat :=
  Nat.find (B.halts I)

/-- At `haltTime I`, `B` is at an output state. -/
theorem isSink_stateAt_haltTime {Var : Type} {k : Nat} (B : KWayBP Var k) (I : Var → Fin k) :
    B.isSink (B.stateAt I (B.haltTime I)) = true :=
  Nat.find_spec (B.halts I)

/-- Every step strictly before `haltTime I` is at a non-output state. -/
theorem isSink_stateAt_lt_haltTime {Var : Type} {k : Nat} (B : KWayBP Var k) (I : Var → Fin k)
    {t : Nat} (ht : t < B.haltTime I) : B.isSink (B.stateAt I t) = false := by
  have hne : B.isSink (B.stateAt I t) ≠ true := Nat.find_min (B.halts I) ht
  cases h : B.isSink (B.stateAt I t) with
  | false => rfl
  | true => exact absurd h hne

/-- Any state sequence repeating at `t₁ < t₂` remains periodic thereafter. -/
private theorem stateAt_periodic {Var : Type} {k : Nat} (B : KWayBP Var k) (I : Var → Fin k)
    {t₁ t₂ : Nat} (heq : B.stateAt I t₁ = B.stateAt I t₂) (d : Nat) :
    B.stateAt I (t₁ + d) = B.stateAt I (t₂ + d) := by
  induction d with
  | zero => simpa using heq
  | succ d ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc, stateAt_succ, stateAt_succ, ih]

/-- By the pigeonhole principle, every halting computation takes strictly fewer than `B.size`
steps (`haltTime I < B.size`). -/
theorem haltTime_lt_size {Var : Type} {k : Nat} (B : KWayBP Var k) (I : Var → Fin k) :
    B.haltTime I < B.size := by
  have hno_repeat : ∀ t₁ t₂ : Nat, t₁ < t₂ → t₂ ≤ B.size → B.size ≤ B.haltTime I →
      B.stateAt I t₁ = B.stateAt I t₂ → False := by
    intro t₁ t₂ hlt ht₂ hge heq
    let p := t₂ - t₁
    have hp : 0 < p := by omega
    have hrem : ∀ d, ∃ r < t₂, B.stateAt I (t₁ + d) = B.stateAt I r := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
          by_cases hd : t₁ + d < t₂
          · exact ⟨t₁ + d, hd, rfl⟩
          · have hstep : B.stateAt I (t₁ + d) = B.stateAt I (t₁ + (d - p)) := by
              have h1 : t₁ + d = t₂ + (d - p) := by omega
              rw [h1, ← stateAt_periodic B I heq (d - p)]
            obtain ⟨r, hr, hreq⟩ := ih (d - p) (by omega)
            exact ⟨r, hr, hstep.trans hreq⟩
    obtain ⟨r, hr, hreq⟩ := hrem (B.haltTime I - t₁)
    have hEqHalt : B.stateAt I (B.haltTime I) = B.stateAt I r := by
      have hsum : t₁ + (B.haltTime I - t₁) = B.haltTime I := by omega
      simpa [hsum] using hreq
    have hr_lt : r < B.haltTime I := by omega
    have hfalse := B.isSink_stateAt_lt_haltTime I hr_lt
    have htrue := B.isSink_stateAt_haltTime I
    rw [hEqHalt, hfalse] at htrue
    cases htrue
  by_contra hge
  have hle : B.size ≤ B.haltTime I := Nat.le_of_not_lt hge
  have hcard : (Finset.univ : Finset (Fin B.size)).card <
      (Finset.range (B.size + 1)).card := by
    simp
  obtain ⟨t₁, ht₁, t₂, ht₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun t => B.stateAt I t) (fun _ _ => Finset.mem_univ _)
  have ht₁' : t₁ ≤ B.size := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
  have ht₂' : t₂ ≤ B.size := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₂)
  rcases Nat.lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact hno_repeat t₁ t₂ hlt ht₂' hle heq
  · exact hne rfl
  · exact hno_repeat t₂ t₁ hgt ht₁' hle heq.symm

/-- Boolean output produced by `B` on input `I`. -/
noncomputable def eval {Var : Type} {k : Nat} (B : KWayBP Var k) (I : Var → Fin k) : Bool :=
  B.out (B.stateAt I (B.haltTime I))

/-- `B.eval I` equals the output label at step `B.size` (or any `T ≥ B.haltTime I`). -/
theorem eval_eq_out_stateAt_ge {Var : Type} {k : Nat} (B : KWayBP Var k) (I : Var → Fin k)
    {T : Nat} (hT : B.haltTime I ≤ T) :
    B.eval I = B.out (B.stateAt I T) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hT
  rw [B.stateAt_add_of_isSink I (B.isSink_stateAt_haltTime I) d]
  rfl

/-- `B.eval I` agrees with `B.out (B.stateAt I B.size)`. -/
theorem eval_eq_out_stateAt_size {Var : Type} {k : Nat} (B : KWayBP Var k) (I : Var → Fin k) :
    B.eval I = B.out (B.stateAt I B.size) :=
  B.eval_eq_out_stateAt_ge I (Nat.le_of_lt (B.haltTime_lt_size I))

/-- Two inputs agreeing on all variables queried along `I₁`'s prefix up to step `t` follow the
identical computation path through step `t`. -/
theorem stateAt_eq_of_agree_prefix {Var : Type} {k : Nat} (B : KWayBP Var k)
    (I₁ I₂ : Var → Fin k) (t : Nat)
    (hagree : ∀ t' < t, I₁ (B.var (B.stateAt I₁ t')) = I₂ (B.var (B.stateAt I₁ t'))) :
    ∀ t' ≤ t, B.stateAt I₂ t' = B.stateAt I₁ t' := by
  induction t with
  | zero =>
      intro t' ht'
      have ht0 : t' = 0 := by omega
      subst ht0; rfl
  | succ t ih =>
      have ih' := ih (fun t' ht' => hagree t' (Nat.lt_succ_of_lt ht'))
      intro t' ht'
      by_cases hle : t' ≤ t
      · exact ih' t' hle
      · have heq : t' = t + 1 := by omega
        subst heq
        simp only [stateAt_succ, step, ih' t le_rfl]
        cases hs : B.isSink (B.stateAt I₁ t) with
        | true => rfl
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hagree t (Nat.lt_succ_self t)]

/-- Predicate stating that `B` computes `g` on all inputs. -/
def Computes {Var : Type} {k : Nat} (B : KWayBP Var k) (g : (Var → Fin k) → Bool) : Prop :=
  ∀ I : Var → Fin k, B.eval I = g I

/-- Predicate stating that `B` computes `g` correctly on all inputs satisfying `S`. -/
def ComputesOn {Var : Type} {k : Nat} (B : KWayBP Var k) (S : (Var → Fin k) → Prop)
    (g : (Var → Fin k) → Bool) : Prop :=
  ∀ I : Var → Fin k, S I → B.eval I = g I

end KWayBP

/-! ## Section 2: `m-GEN` and Semantic-Incremental Branching Programs -/

/-- Inductive reachability in `m-GEN`: `GenReach hm T z` holds iff `z` lies in the closure of
`0` (representing `1` in `{1, ..., m}`) under the binary operation `T`. -/
inductive GenReach {m : Nat} (hm : 1 ≤ m) (T : Fin m × Fin m → Fin m) : Fin m → Prop where
  | base : GenReach hm T ⟨0, hm⟩
  | step {x y : Fin m} : GenReach hm T x → GenReach hm T y → GenReach hm T (T (x, y))

/-- Decision predicate `mGEN m hm T`: returns `true` iff `m - 1` (representing `m` in `{1, ..., m}`)
is generated from `0` (`1`) under `T`. -/
noncomputable def mGEN (m : Nat) (hm : 2 ≤ m) (T : Fin m × Fin m → Fin m) : Bool := by
  classical
  exact decide (GenReach (by omega : 1 ≤ m) T ⟨m - 1, by omega⟩)

/-- Characterization of `mGEN = true`. -/
theorem mGEN_eq_true_iff {m : Nat} (hm : 2 ≤ m) (T : Fin m × Fin m → Fin m) :
    mGEN m hm T = true ↔ GenReach (by omega : 1 ≤ m) T ⟨m - 1, by omega⟩ := by
  classical
  unfold mGEN
  simp

/-- A deterministic `m`-way BP solving `m-GEN` is *semantic-incremental* on a family `S` of
inputs if at every query `(x, y)` along the computation path of `T ∈ S`, both `x` and `y` are
either `0` (`1` in 1-based indexing) or appeared as an edge label earlier on `T`'s path. -/
def IsSemanticIncrementalOn {m : Nat} (B : KWayBP (Fin m × Fin m) m)
    (S : (Fin m × Fin m → Fin m) → Prop) : Prop :=
  ∀ T : Fin m × Fin m → Fin m, S T → ∀ t < B.haltTime T,
    let xy := B.var (B.stateAt T t)
    (xy.1.val = 0 ∨ ∃ t' < t, T (B.var (B.stateAt T t')) = xy.1) ∧
    (xy.2.val = 0 ∨ ∃ t' < t, T (B.var (B.stateAt T t')) = xy.2)

/-- A deterministic `m`-way BP is *semantic-incremental* if it satisfies the semantic-incremental
invariant on all inputs `T : Fin m × Fin m → Fin m`. -/
def IsSemanticIncremental {m : Nat} (B : KWayBP (Fin m × Fin m) m) : Prop :=
  IsSemanticIncrementalOn B (fun _ => True)

/-! ## Section 3: DAG Evaluation (`DE_G(k)`), Connected Rooted DAGs, and `ancSubDAG` -/

/-- `PebIsChild G u v` holds when `u` is one of the two inputs (`parents`) feeding `v` in `G`
(equivalently, `v` is a parent of `u` in Wehr's rooted-DAG orientation). -/
def PebIsChild (G : PebDAG) (u v : Fin G.numVerts) : Prop :=
  ∃ a b : Fin G.numVerts, G.parents v = some (a, b) ∧ (u = a ∨ u = b)

/-- Directed reachability `PebReach G u v` in `G : PebDAG` along edges from inputs toward `sink`. -/
inductive PebReach (G : PebDAG) : Fin G.numVerts → Fin G.numVerts → Prop where
  | refl (u : Fin G.numVerts) : PebReach G u u
  | step {u v w : Fin G.numVerts} : PebReach G u v → PebIsChild G v w → PebReach G u w

/-- Transitivity of `PebReach`. -/
theorem PebReach.trans {G : PebDAG} {u v w : Fin G.numVerts}
    (h1 : PebReach G u v) (h2 : PebReach G v w) : PebReach G u w := by
  induction h2 with
  | refl => exact h1
  | step _ hch ih => exact PebReach.step ih hch

/-- Any vertex reachable from `u` has index `≥ u.val` by `G.acyclic`. -/
theorem PebReach.val_le {G : PebDAG} {u v : Fin G.numVerts} (h : PebReach G u v) :
    u.val ≤ v.val := by
  induction h with
  | refl => exact le_rfl
  | step _ hch ih =>
      rcases hch with ⟨a, b, hp, rfl | rfl⟩
      · exact le_trans ih (le_of_lt (G.acyclic _ _ _ hp).1)
      · exact le_trans ih (le_of_lt (G.acyclic _ _ _ hp).2)

/-- A `PebDAG` is connected (a rooted DAG in Wehr's sense) if every vertex reaches `G.sink`. -/
def IsConnectedPebDAG (G : PebDAG) : Prop :=
  ∀ v : Fin G.numVerts, PebReach G v G.sink

/-- In a connected `PebDAG` with at least `2` vertices, `G.sink` is a non-leaf (`parents ≠ none`). -/
theorem IsConnectedPebDAG.sink_nonleaf {G : PebDAG} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) : ∃ v₁ v₂ : Fin G.numVerts, G.parents G.sink = some (v₁, v₂) := by
  have hex : ∃ v : Fin G.numVerts, v ≠ G.sink := by
    by_cases h0 : (⟨0, by omega⟩ : Fin G.numVerts) = G.sink
    · refine ⟨⟨1, by omega⟩, fun heq => ?_⟩
      rw [← h0] at heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
    · exact ⟨⟨0, by omega⟩, h0⟩
  obtain ⟨v, hv⟩ := hex
  have hreach := hc v
  cases hreach with
  | refl => exact absurd rfl hv
  | step _ hch =>
      rcases hch with ⟨a, b, hp, _⟩
      exact ⟨a, b, hp⟩

/-- In a connected `PebDAG`, `G.sink` is the unique vertex with no outgoing arc. -/
theorem IsConnectedPebDAG.unique_sink {G : PebDAG} (hc : IsConnectedPebDAG G)
    (v : Fin G.numVerts) (hno : ∀ w : Fin G.numVerts, ¬ PebIsChild G v w) :
    v = G.sink := by
  have hfirst : ∀ x y : Fin G.numVerts, PebReach G x y → x ≠ y →
      ∃ z : Fin G.numVerts, PebIsChild G x z := by
    intro x y hxy
    induction hxy with
    | refl => intro hne; exact absurd rfl hne
    | @step a b hab hbc ih =>
        intro hne
        by_cases heq : x = a
        · subst heq; exact ⟨b, hbc⟩
        · exact ih heq
  cases hc v with
  | refl => rfl
  | step hreach hch =>
      exfalso
      have hvne : v ≠ G.sink := by
        intro heq
        subst heq
        have hle := hreach.val_le
        rcases hch with ⟨a, b, hp, rfl | rfl⟩
        · have := (G.acyclic _ _ _ hp).1; omega
        · have := (G.acyclic _ _ _ hp).2; omega
      obtain ⟨z, hz⟩ := hfirst v G.sink (PebReach.step hreach hch) hvne
      exact hno z hz

-- Sorted, duplicate-free list of all vertices in `G` that reach `G.sink`.
private noncomputable def ancVerts (G : PebDAG) : List (Fin G.numVerts) :=
  letI := Classical.propDecidable
  (List.finRange G.numVerts).filter (fun v => decide (PebReach G v G.sink))

private theorem mem_ancVerts_iff {G : PebDAG} {v : Fin G.numVerts} :
    v ∈ ancVerts G ↔ PebReach G v G.sink := by
  classical
  unfold ancVerts
  simp [List.mem_filter, List.mem_finRange]

private theorem ancVerts_nodup (G : PebDAG) : (ancVerts G).Nodup := by
  unfold ancVerts
  exact (List.nodup_finRange G.numVerts).filter _

private theorem ancVerts_pairwise_lt (G : PebDAG) :
    (ancVerts G).Pairwise (fun a b => a.val < b.val) := by
  unfold ancVerts
  apply List.Pairwise.filter
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [hij]

private theorem ancVerts_pos (G : PebDAG) : 1 ≤ (ancVerts G).length :=
  List.length_pos_of_mem (mem_ancVerts_iff.mpr (PebReach.refl G.sink))

private theorem ancVerts_length_le (G : PebDAG) : (ancVerts G).length ≤ G.numVerts := by
  unfold ancVerts
  calc ((List.finRange G.numVerts).filter _).length
      ≤ (List.finRange G.numVerts).length := List.length_filter_le _ _
    _ = G.numVerts := List.length_finRange

private noncomputable def ancIdxOf {G : PebDAG} (v : Fin G.numVerts)
    (hv : PebReach G v G.sink) : Fin (ancVerts G).length :=
  ⟨(ancVerts G).idxOf v, List.idxOf_lt_length_of_mem (mem_ancVerts_iff.mpr hv)⟩

-- Canonical vertex injection from `ancSubDAG G` back into `G`.
private noncomputable def ancAt {G : PebDAG} (i : Fin (ancVerts G).length) : Fin G.numVerts :=
  let av := ancVerts G
  av[i.val]

private theorem ancAt_ancIdxOf {G : PebDAG} (v : Fin G.numVerts)
    (hv : PebReach G v G.sink) : ancAt (ancIdxOf v hv) = v :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_ancVerts_iff.mpr hv))

private theorem ancAt_lt {G : PebDAG} {i j : Fin (ancVerts G).length}
    (hlt : (ancAt i).val < (ancAt j).val) : i.val < j.val := by
  by_contra hge
  have hle : j.val ≤ i.val := Nat.le_of_not_lt hge
  rcases Nat.eq_or_lt_of_le hle with heq | hlt'
  · rw [Fin.ext heq] at hlt; omega
  · have hpw := List.pairwise_iff_getElem.mp (ancVerts_pairwise_lt G) j.val i.val j.isLt i.isLt hlt'
    change (ancAt j).val < (ancAt i).val at hpw
    omega

private theorem ancAt_inj {G : PebDAG} {i j : Fin (ancVerts G).length}
    (heq : ancAt i = ancAt j) : i = j := by
  have hi : i.val < j.val ∨ j.val < i.val ∨ i = j := by omega
  rcases hi with h | h | h
  · have hpw := List.pairwise_iff_getElem.mp (ancVerts_pairwise_lt G) i.val j.val i.isLt j.isLt h
    change (ancAt i).val < (ancAt j).val at hpw
    rw [heq] at hpw; omega
  · have hpw := List.pairwise_iff_getElem.mp (ancVerts_pairwise_lt G) j.val i.val j.isLt i.isLt h
    change (ancAt j).val < (ancAt i).val at hpw
    rw [heq] at hpw; omega
  · exact h

/-- **Backward-reachable ancestor subgraph `ancSubDAG G`:** restricts `G : PebDAG` to vertices that
reach `G.sink`, stripping isolated padding sources while retaining `G.sink`, all edges into
ancestors, connectedness, and exact pebbling complexity. -/
noncomputable def ancSubDAG (G : PebDAG) : PebDAG where
  numVerts := (ancVerts G).length
  hasVert := ancVerts_pos G
  sink := ancIdxOf G.sink (PebReach.refl G.sink)
  parents := fun i =>
    match hp : G.parents (ancAt i) with
    | none => none
    | some (a, b) =>
        have hi : PebReach G (ancAt i) G.sink :=
          mem_ancVerts_iff.mp (List.getElem_mem _)
        have ha : PebReach G a G.sink :=
          PebReach.trans (PebReach.step (PebReach.refl a) ⟨a, b, hp, Or.inl rfl⟩) hi
        have hb : PebReach G b G.sink :=
          PebReach.trans (PebReach.step (PebReach.refl b) ⟨a, b, hp, Or.inr rfl⟩) hi
        some (ancIdxOf a ha, ancIdxOf b hb)
  acyclic := by
    intro i u w hp
    dsimp only at hp
    split at hp
    · cases hp
    · rename_i a b hpar
      have hpair := Prod.mk.inj (Option.some.inj hp)
      rcases hpair with ⟨rfl, rfl⟩
      have hi : PebReach G (ancAt i) G.sink :=
        mem_ancVerts_iff.mp (List.getElem_mem _)
      have ha : PebReach G a G.sink :=
        PebReach.trans (PebReach.step (PebReach.refl a) ⟨a, b, hpar, Or.inl rfl⟩) hi
      have hb : PebReach G b G.sink :=
        PebReach.trans (PebReach.step (PebReach.refl b) ⟨a, b, hpar, Or.inr rfl⟩) hi
      have hac := G.acyclic (ancAt i) a b hpar
      rw [← ancAt_ancIdxOf a ha, ← ancAt_ancIdxOf b hb] at hac
      exact ⟨ancAt_lt hac.1, ancAt_lt hac.2⟩
  distinct_parents := by
    intro i u w hp
    dsimp only at hp
    split at hp
    · cases hp
    · rename_i a b hpar
      have hpair := Prod.mk.inj (Option.some.inj hp)
      rcases hpair with ⟨rfl, rfl⟩
      have hne := G.distinct_parents (ancAt i) a b hpar
      intro heq
      apply hne
      have hget := congrArg ancAt heq
      simpa [ancAt_ancIdxOf] using hget

/-- Canonical vertex injection from `ancSubDAG G` back into `G`. -/
noncomputable def ancSubDAGToVert (G : PebDAG) (i : Fin (ancSubDAG G).numVerts) :
    Fin G.numVerts :=
  ancAt i

/-- `ancSubDAGToVert G` is injective. -/
theorem ancSubDAGToVert_inj (G : PebDAG) : Function.Injective (ancSubDAGToVert G) :=
  fun _ _ heq => ancAt_inj heq

/-- `ancSubDAGToVert G` maps `(ancSubDAG G).sink` to `G.sink`. -/
theorem ancSubDAGToVert_sink (G : PebDAG) :
    ancSubDAGToVert G (ancSubDAG G).sink = G.sink :=
  ancAt_ancIdxOf G.sink (PebReach.refl G.sink)

/-- `ancSubDAGToVert G` preserves `parents`. -/
theorem ancSubDAGToVert_parents (G : PebDAG) (i u w : Fin (ancSubDAG G).numVerts)
    (hp : (ancSubDAG G).parents i = some (u, w)) :
    G.parents (ancSubDAGToVert G i) = some (ancSubDAGToVert G u, ancSubDAGToVert G w) := by
  dsimp only [ancSubDAG] at hp
  split at hp
  · cases hp
  · rename_i a b hpar
    have hpair := Prod.mk.inj (Option.some.inj hp)
    rcases hpair with ⟨rfl, rfl⟩
    simpa [ancSubDAGToVert, ancAt_ancIdxOf] using hpar

/-- Every vertex reaching `G.sink` in `G` has an `ancSubDAG` index mapping back to it. -/
theorem ancSubDAGToVert_mem_of_reach {G : PebDAG} {v : Fin G.numVerts}
    (hv : PebReach G v G.sink) :
    ∃ i : Fin (ancSubDAG G).numVerts, ancSubDAGToVert G i = v :=
  ⟨ancIdxOf v hv, ancAt_ancIdxOf v hv⟩

/-- `(ancSubDAG G).numVerts ≤ G.numVerts`. -/
theorem ancSubDAG_numVerts_le (G : PebDAG) : (ancSubDAG G).numVerts ≤ G.numVerts :=
  ancVerts_length_le G

/-- Every vertex reaching `G.sink` in `G` has an ancestor-subgraph preimage, and
`(ancSubDAG G)` is connected. -/
theorem ancSubDAG_connected (G : PebDAG) : IsConnectedPebDAG (ancSubDAG G) := by
  intro i
  have hreach : PebReach G (ancSubDAGToVert G i) G.sink :=
    mem_ancVerts_iff.mp (List.getElem_mem _)
  suffices ∀ {u v : Fin G.numVerts} (huv : PebReach G u v)
      (hu : PebReach G u G.sink) (hv : PebReach G v G.sink),
      PebReach (ancSubDAG G) (ancIdxOf u hu) (ancIdxOf v hv) by
    have h := this hreach hreach (PebReach.refl G.sink)
    have hieq : ancIdxOf (ancSubDAGToVert G i) hreach = i := by
      apply ancSubDAGToVert_inj G
      exact ancAt_ancIdxOf _ hreach
    rw [hieq] at h
    exact h
  intro u v huv
  induction huv with
  | refl =>
      intro hu hv
      have hidx : ancIdxOf u hu = ancIdxOf u hv := by rfl
      rw [hidx]
      exact PebReach.refl _
  | @step b c hub hbc ih =>
      intro hu hc
      have hb : PebReach G b G.sink := PebReach.trans (PebReach.step (PebReach.refl b) hbc) hc
      refine PebReach.step (ih hu hb) ?_
      rcases hbc with ⟨a₁, a₂, hpar, hEq⟩
      have hpar' : G.parents (ancAt (ancIdxOf c hc)) = some (a₁, a₂) := by
        simpa [ancAt_ancIdxOf] using hpar
      have ha₁ : PebReach G a₁ G.sink :=
        PebReach.trans (PebReach.step (PebReach.refl a₁) ⟨a₁, a₂, hpar, Or.inl rfl⟩) hc
      have ha₂ : PebReach G a₂ G.sink :=
        PebReach.trans (PebReach.step (PebReach.refl a₂) ⟨a₁, a₂, hpar, Or.inr rfl⟩) hc
      have hanc : (ancSubDAG G).parents (ancIdxOf c hc) = some (ancIdxOf a₁ ha₁, ancIdxOf a₂ ha₂) := by
        dsimp only [ancSubDAG]
        split
        · rename_i hnone; rw [hpar'] at hnone; cases hnone
        · rename_i x₁ x₂ hsome
          rw [hpar'] at hsome
          have hpair := Prod.mk.inj (Option.some.inj hsome)
          rcases hpair with ⟨rfl, rfl⟩
          rfl
      refine ⟨ancIdxOf a₁ ha₁, ancIdxOf a₂ ha₂, hanc, ?_⟩
      rcases hEq with rfl | rfl
      · left; apply ancAt_inj; simp [ancAt_ancIdxOf]
      · right; apply ancAt_inj; simp [ancAt_ancIdxOf]

/-- Any `s`-pebble black pebbling trace of `ancSubDAG G` lifts directly (zero pebble loss)
to an `s`-pebble black pebbling trace of `G`. -/
theorem ancSubDAG_blackPebblable {G : PebDAG} {s : Nat} (h : BlackPebblable (ancSubDAG G) s) :
    BlackPebblable G s := by
  obtain ⟨tr⟩ := h
  refine ⟨⟨tr.configs.map (List.map (ancSubDAGToVert G)), ?_, ?_, ?_, ?_⟩⟩
  · intro heq
    exact tr.nonempty (List.map_eq_nil_iff.mp heq)
  · rw [List.head_map, tr.init_nil]; rfl
  · rw [List.getLast_map, List.mem_map]
    exact ⟨(ancSubDAG G).sink, tr.sink_final, ancSubDAGToVert_sink G⟩
  · intro i hi
    rw [List.length_map] at hi
    rw [List.getElem_map, List.getElem_map]
    cases hst : tr.steps_valid i hi with
    | del hsub =>
        refine BlackPebStep.del (fun x hx => ?_)
        rw [List.mem_map] at hx ⊢
        obtain ⟨u, hu, rfl⟩ := hx
        exact ⟨u, hsub u hu, rfl⟩
    | place v hlen hsub hpars =>
        refine BlackPebStep.place (ancSubDAGToVert G v) (by simpa using hlen)
          (fun x hx => ?_) (fun u w hp => ?_)
        · rw [List.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          rcases hsub y hy with rfl | hy'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_map.mpr ⟨y, hy', rfl⟩)
        · have hanc_par : ∃ u' w', (ancSubDAG G).parents v = some (u', w') := by
            dsimp only [ancSubDAG]
            split
            · rename_i hnone
              change G.parents (ancSubDAGToVert G v) = none at hnone
              rw [hp] at hnone; cases hnone
            · exact ⟨_, _, rfl⟩
          obtain ⟨u', w', hvp⟩ := hanc_par
          have hp' := ancSubDAGToVert_parents G v u' w' hvp
          rw [hp] at hp'
          simp only [Option.some.injEq, Prod.mk.injEq] at hp'
          obtain ⟨rfl, rfl⟩ := hp'
          obtain ⟨hu', hw'⟩ := hpars u' w' hvp
          exact ⟨List.mem_map.mpr ⟨u', hu', rfl⟩, List.mem_map.mpr ⟨w', hw', rfl⟩⟩

/-- Every leaf vertex `v` (`G.parents v = none`) of a `PebDAG`. -/
structure DELeaf (G : PebDAG) where
  -- Underlying vertex index.
  node : Fin G.numVerts
  -- Witness that `node` has no parents (`in-degree 0`).
  isLeaf : G.parents node = none
  deriving DecidableEq

/-- Every non-leaf (internal) vertex `v` (`(G.parents v).isSome`) of a `PebDAG`. -/
structure DEInternal (G : PebDAG) where
  -- Underlying vertex index.
  node : Fin G.numVerts
  -- Witness that `node` has two parents (`in-degree 2`).
  isInternal : (G.parents node).isSome = true
  deriving DecidableEq

instance (G : PebDAG) : Fintype (DELeaf G) :=
  Fintype.ofEquiv { v : Fin G.numVerts // G.parents v = none }
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance (G : PebDAG) : Fintype (DEInternal G) :=
  Fintype.ofEquiv { v : Fin G.numVerts // (G.parents v).isSome = true }
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Input variables of the DAG Evaluation Problem `DE_G(k)`: leaf variables `l_u` and internal
function-table entries `f_u(a₁, a₂)`. -/
inductive DEVar (G : PebDAG) (k : Nat) : Type where
  | leaf (u : DELeaf G)
  | internal (u : DEInternal G) (a₁ a₂ : Fin k)
  deriving DecidableEq

instance (G : PebDAG) (k : Nat) : Fintype (DEVar G k) :=
  Fintype.ofEquiv (DELeaf G ⊕ (DEInternal G × Fin k × Fin k))
    { toFun := fun
        | .inl u => .leaf u
        | .inr (u, a₁, a₂) => .internal u a₁ a₂
      invFun := fun
        | .leaf u => .inl u
        | .internal u a₁ a₂ => .inr (u, a₁, a₂)
      left_inv := fun x => by rcases x with _ | ⟨_, _, _⟩ <;> rfl
      right_inv := fun x => by rcases x with _ | ⟨_, _, _⟩ <;> rfl }

/-- An input assignment to `DE_G(k)` maps each `DEVar G k` to a value in `Fin k`. -/
abbrev DEInput (G : PebDAG) (k : Nat) : Type := DEVar G k → Fin k

private def deNodeValAux {G : PebDAG} {k : Nat} (I : DEInput G k)
    (u : Nat) (hu : u < G.numVerts) : Fin k :=
  let v : Fin G.numVerts := ⟨u, hu⟩
  match hp : G.parents v with
  | none => I (.leaf ⟨v, hp⟩)
  | some (v₁, v₂) =>
      have h1 : v₁.val < u := (G.acyclic v v₁ v₂ hp).1
      have h2 : v₂.val < u := (G.acyclic v v₁ v₂ hp).2
      let a₁ := deNodeValAux I v₁.val v₁.isLt
      let a₂ := deNodeValAux I v₂.val v₂.isLt
      I (.internal ⟨v, by simp [hp]⟩ a₁ a₂)
termination_by u

/-- Value `v^I ∈ Fin k` induced by `I : DEInput G k` at vertex `v` of `G`. -/
def deNodeVal {G : PebDAG} {k : Nat} (I : DEInput G k) (v : Fin G.numVerts) : Fin k :=
  deNodeValAux I v.val v.isLt

/-- Unfolding of `deNodeVal` on a leaf vertex. -/
theorem deNodeVal_leaf {G : PebDAG} {k : Nat} (I : DEInput G k) (v : Fin G.numVerts)
    (hp : G.parents v = none) : deNodeVal I v = I (.leaf ⟨v, hp⟩) := by
  unfold deNodeVal
  rw [deNodeValAux]
  split
  · rfl
  · rename_i a b heq; rw [hp] at heq; cases heq

/-- Unfolding of `deNodeVal` on an internal vertex with parents `(v₁, v₂)`. -/
theorem deNodeVal_internal {G : PebDAG} {k : Nat} (I : DEInput G k) (v v₁ v₂ : Fin G.numVerts)
    (hp : G.parents v = some (v₁, v₂)) :
    deNodeVal I v =
      I (.internal ⟨v, by simp [hp]⟩ (deNodeVal I v₁) (deNodeVal I v₂)) := by
  unfold deNodeVal
  conv_lhs => rw [deNodeValAux]
  split
  · rename_i heq; rw [hp] at heq; cases heq
  · rename_i a b heq
    rw [hp] at heq
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rfl

/-- Decision predicate `DEProblem G k I`: returns `true` iff `deNodeVal I G.sink = 0` (`1` in
1-based indexing). -/
def DEProblem (G : PebDAG) (k : Nat) (I : DEInput G k) : Bool :=
  decide ((deNodeVal I G.sink).val = 0)

/-- A `k`-way BP solving `DE_G(k)` is *thrifty* on `S` if whenever any `I ∈ S` visits a state
querying `f_u(a₁, a₂)`, the values `(a₁, a₂)` match `(deNodeVal I v₁, deNodeVal I v₂)`. -/
def IsThriftyOn {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k)
    (S : DEInput G k → Prop) : Prop :=
  ∀ I : DEInput G k, S I → ∀ t < B.haltTime I,
    ∀ (u : DEInternal G) (a₁ a₂ : Fin k) (v₁ v₂ : Fin G.numVerts),
      B.var (B.stateAt I t) = .internal u a₁ a₂ →
      G.parents u.node = some (v₁, v₂) →
      deNodeVal I v₁ = a₁ ∧ deNodeVal I v₂ = a₂

/-- Thrifty on all inputs `I : DEInput G k`. -/
def IsThrifty {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k) : Prop :=
  IsThriftyOn B (fun _ => True)

/-- Hard-input set `D_{G, k}` (Wehr Definition 7): inputs where every non-leaf entry `(a₁, a₂)`
other than `(v₁^I, v₂^I)` takes the default value `0` (`1` in 1-based indexing). -/
def IsHardInput {G : PebDAG} {k : Nat} (I : DEInput G k) : Prop :=
  ∀ (u : DEInternal G) (a₁ a₂ : Fin k) (v₁ v₂ : Fin G.numVerts),
    G.parents u.node = some (v₁, v₂) →
    (a₁, a₂) ≠ (deNodeVal I v₁, deNodeVal I v₂) →
    (I (.internal u a₁ a₂)).val = 0

/-- Construct the unique hard input in `D_{G, k}` realizing given node values `val`. -/
def hardInputOfVals {G : PebDAG} {k : Nat} (hk : 1 ≤ k) (val : Fin G.numVerts → Fin k) :
    DEInput G k
  | .leaf u => val u.node
  | .internal u a₁ a₂ =>
      match G.parents u.node with
      | none => ⟨0, hk⟩
      | some (v₁, v₂) => if (a₁, a₂) = (val v₁, val v₂) then val u.node else ⟨0, hk⟩

/-- `deNodeVal (hardInputOfVals hk val) v = val v` for all `v`. -/
theorem deNodeVal_hardInputOfVals {G : PebDAG} {k : Nat} (hk : 1 ≤ k)
    (val : Fin G.numVerts → Fin k) (v : Fin G.numVerts) :
    deNodeVal (hardInputOfVals hk val) v = val v := by
  obtain ⟨m, hm⟩ := v
  induction m using Nat.strong_induction_on with
  | h m ih =>
      let w : Fin G.numVerts := ⟨m, hm⟩
      cases hp : G.parents w with
      | none =>
          rw [deNodeVal_leaf _ w hp]
          rfl
      | some ab =>
          rcases ab with ⟨v₁, v₂⟩
          have hac := G.acyclic w v₁ v₂ hp
          have ih1 := ih v₁.val hac.1 v₁.isLt
          have ih2 := ih v₂.val hac.2 v₂.isLt
          rw [deNodeVal_internal _ w v₁ v₂ hp, ih1, ih2]
          change (match G.parents w with
            | none => ⟨0, hk⟩
            | some (x₁, x₂) =>
                if (val v₁, val v₂) = (val x₁, val x₂) then val w else ⟨0, hk⟩) = val w
          rw [hp]
          simp

/-- `hardInputOfVals hk val` satisfies `IsHardInput`. -/
theorem isHardInput_hardInputOfVals {G : PebDAG} {k : Nat} (hk : 1 ≤ k)
    (val : Fin G.numVerts → Fin k) : IsHardInput (hardInputOfVals hk val) := by
  intro u a₁ a₂ v₁ v₂ hp hne
  rw [deNodeVal_hardInputOfVals, deNodeVal_hardInputOfVals] at hne
  change (match G.parents u.node with
    | none => (⟨0, hk⟩ : Fin k)
    | some (x₁, x₂) => if (a₁, a₂) = (val x₁, val x₂) then val u.node else ⟨0, hk⟩).val = 0
  rw [hp]
  simp [hne]

/-- Two hard inputs with identical `deNodeVal` are equal. -/
theorem hardInput_eq_of_deNodeVal_eq {G : PebDAG} {k : Nat} {I₁ I₂ : DEInput G k}
    (h1 : IsHardInput I₁) (h2 : IsHardInput I₂) (hval : deNodeVal I₁ = deNodeVal I₂) :
    I₁ = I₂ := by
  funext x
  cases x with
  | leaf u =>
      have h := congrFun hval u.node
      rw [deNodeVal_leaf I₁ u.node u.isLeaf, deNodeVal_leaf I₂ u.node u.isLeaf] at h
      exact h
  | internal u a₁ a₂ =>
      have hsome := u.isInternal
      cases hp : G.parents u.node with
      | none => rw [hp] at hsome; simp at hsome
      | some ab =>
          rcases ab with ⟨v₁, v₂⟩
          by_cases heq : (a₁, a₂) = (deNodeVal I₁ v₁, deNodeVal I₁ v₂)
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            have hv1 := congrFun hval v₁
            have hv2 := congrFun hval v₂
            have hvu := congrFun hval u.node
            rw [deNodeVal_internal I₁ u.node v₁ v₂ hp,
                deNodeVal_internal I₂ u.node v₁ v₂ hp, ← hv1, ← hv2] at hvu
            exact hvu
          · have h1z := h1 u a₁ a₂ v₁ v₂ hp heq
            have heq2 : (a₁, a₂) ≠ (deNodeVal I₂ v₁, deNodeVal I₂ v₂) := by
              simpa [hval] using heq
            have h2z := h2 u a₁ a₂ v₁ v₂ hp heq2
            exact Fin.ext (h1z.trans h2z.symm)

/-- Explicit bijection `(Fin G.numVerts → Fin k) ≃ { I : DEInput G k // IsHardInput I }`. -/
noncomputable def hardInputEquiv (G : PebDAG) {k : Nat} (hk : 1 ≤ k) :
    (Fin G.numVerts → Fin k) ≃ { I : DEInput G k // IsHardInput I } where
  toFun := fun val => ⟨hardInputOfVals hk val, isHardInput_hardInputOfVals hk val⟩
  invFun := fun I => deNodeVal I.1
  left_inv := fun val => funext (deNodeVal_hardInputOfVals hk val)
  right_inv := fun I => Subtype.ext (by
    apply hardInput_eq_of_deNodeVal_eq (isHardInput_hardInputOfVals hk (deNodeVal I.1)) I.2
    exact funext (deNodeVal_hardInputOfVals hk (deNodeVal I.1)))

/-- Finite set `HardInputSet G k` of all hard inputs in `D_{G, k}`. -/
noncomputable def HardInputSet (G : PebDAG) (k : Nat) : Finset (DEInput G k) :=
  letI := Classical.propDecidable
  Finset.univ.filter (fun I => decide (IsHardInput I))

/-- Membership characterization for `HardInputSet G k`. -/
theorem mem_HardInputSet_iff {G : PebDAG} {k : Nat} {I : DEInput G k} :
    I ∈ HardInputSet G k ↔ IsHardInput I := by
  classical
  unfold HardInputSet
  simp

/-- Exact cardinality of `HardInputSet G k`: `(HardInputSet G k).card = k ^ G.numVerts`. -/
theorem card_HardInputSet (G : PebDAG) {k : Nat} (hk : 1 ≤ k) :
    (HardInputSet G k).card = k ^ G.numVerts := by
  classical
  have heq : (HardInputSet G k).card =
      Fintype.card { I : DEInput G k // IsHardInput I } := by
    rw [Fintype.card_subtype]
    congr 1
    ext I
    simp [mem_HardInputSet_iff]
  rw [heq, ← Fintype.card_congr (hardInputEquiv G hk), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-! ## Section 4: Black Pebbling Cost and Zero-Loss Trace Compilation -/

/-- Exact black pebbling cost of `G : PebDAG`: minimum pebble budget `s` admitting `BlackPebblable G s`. -/
noncomputable def pebCost (G : PebDAG) : Nat :=
  letI := Classical.propDecidable
  Nat.find ⟨G.numVerts, blackPebblable_numVerts G⟩

/-- `G` is black-pebblable with `pebCost G` pebbles. -/
theorem blackPebblable_pebCost (G : PebDAG) : BlackPebblable G (pebCost G) := by
  classical
  unfold pebCost
  exact Nat.find_spec ⟨G.numVerts, blackPebblable_numVerts G⟩

/-- `pebCost G` is a lower bound on every valid black-pebbling budget for `G`. -/
theorem pebCost_le {G : PebDAG} {s : Nat} (h : BlackPebblable G s) : pebCost G ≤ s := by
  classical
  unfold pebCost
  exact Nat.find_min' ⟨G.numVerts, blackPebblable_numVerts G⟩ h

/-- Vertex queried by `B` at step `t` on input `I`. -/
def queriedNode {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k) (I : DEInput G k)
    (t : Nat) : Fin G.numVerts :=
  match B.var (B.stateAt I t) with
  | .leaf u => u.node
  | .internal u _ _ => u.node

/-- If step `t` queries `v` and `v` is a non-leaf with parents `(v₁, v₂)`, `B.var` at step `t`
is `.internal ⟨v, _⟩ _ _`. -/
theorem queriedNode_internal {G : PebDAG} {k : Nat} {B : KWayBP (DEVar G k) k}
    {I : DEInput G k} {t : Nat} {v v₁ v₂ : Fin G.numVerts}
    (hq : queriedNode B I t = v) (hp : G.parents v = some (v₁, v₂)) :
    ∃ (u : DEInternal G) (a₁ a₂ : Fin k),
      u.node = v ∧ B.var (B.stateAt I t) = .internal u a₁ a₂ := by
  unfold queriedNode at hq
  obtain ⟨x, hx⟩ : ∃ x, B.var (B.stateAt I t) = x := ⟨_, rfl⟩
  rw [hx] at hq
  cases x with
  | leaf u =>
      dsimp only at hq
      subst hq
      have hl := u.isLeaf
      rw [hp] at hl
      cases hl
  | internal u a₁ a₂ =>
      exact ⟨u, a₁, a₂, hq, hx⟩

/-- **Wehr's closed-form pebbling predicate:** `wehrHasPebble B I t_root t v` holds when `v ≠ G.sink`,
`v` was queried at some step `t_prev < t`, and there is a future step `t' ∈ [t, t_root]` querying
some Wehr-parent of `v` with no query to `v` strictly between `t_prev` and `t'`. -/
def wehrHasPebble {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k) (I : DEInput G k)
    (t_root t : Nat) (v : Fin G.numVerts) : Prop :=
  v ≠ G.sink ∧
  ∃ t_prev < t, queriedNode B I t_prev = v ∧
  ∃ t', t ≤ t' ∧ t' ≤ t_root ∧
    PebIsChild G v (queriedNode B I t') ∧
    ∀ t'', t_prev < t'' → t'' < t' → queriedNode B I t'' ≠ v

/-- Pebbling configuration list at step `t ≤ t_root` (or `[G.sink]` at `t_root + 1`). -/
noncomputable def wehrPebCfg {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k) (I : DEInput G k)
    (t_root t : Nat) : List (Fin G.numVerts) :=
  letI := Classical.propDecidable
  if t ≤ t_root then
    (List.finRange G.numVerts).filter (fun v => decide (wehrHasPebble B I t_root t v))
  else
    [G.sink]

/-- Membership in `wehrPebCfg` for `t ≤ t_root`. -/
theorem mem_wehrPebCfg_le {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k) (I : DEInput G k)
    {t_root t : Nat} (ht : t ≤ t_root) {v : Fin G.numVerts} :
    v ∈ wehrPebCfg B I t_root t ↔ wehrHasPebble B I t_root t v := by
  classical
  unfold wehrPebCfg
  simp [ht, List.mem_filter, List.mem_finRange]

/-- Every configuration `wehrPebCfg B I t_root t` is duplicate-free. -/
theorem wehrPebCfg_nodup {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k) (I : DEInput G k)
    (t_root t : Nat) : (wehrPebCfg B I t_root t).Nodup := by
  unfold wehrPebCfg
  split
  · exact (List.nodup_finRange G.numVerts).filter _
  · exact List.nodup_singleton _

/-- Maximum pebble count over `t ∈ [0, t_root + 1]` in `wehrPebCfg`. -/
noncomputable def wehrMaxPeb {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k) (I : DEInput G k)
    (t_root : Nat) : Nat :=
  ((List.range (t_root + 2)).map (fun t => (wehrPebCfg B I t_root t).length)).foldr max 0

/-- Every step `t ≤ t_root + 1` has configuration length `≤ wehrMaxPeb`. -/
theorem length_wehrPebCfg_le_max {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k)
    (I : DEInput G k) {t_root t : Nat} (ht : t ≤ t_root + 1) :
    (wehrPebCfg B I t_root t).length ≤ wehrMaxPeb B I t_root := by
  unfold wehrMaxPeb
  have hmem : (wehrPebCfg B I t_root t).length ∈
      (List.range (t_root + 2)).map (fun s => (wehrPebCfg B I t_root s).length) :=
    List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩
  clear ht
  generalize ((List.range (t_root + 2)).map (fun s => (wehrPebCfg B I t_root s).length)) = xs at hmem ⊢
  induction xs with
  | nil => cases hmem
  | cons a l ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact le_max_left _ _
      · exact le_trans (ih htl) (le_max_right _ _)

/-- In a connected `PebDAG`, `G.sink` is never a child of any vertex. -/
theorem IsConnectedPebDAG.not_isChild_sink {G : PebDAG} (hc : IsConnectedPebDAG G)
    (w : Fin G.numVerts) : ¬ PebIsChild G G.sink w := by
  intro hch
  have hle := (hc w).val_le
  rcases hch with ⟨a, b, hp, hEq⟩
  have hac := G.acyclic w a b hp
  rcases hEq with rfl | rfl <;> omega

/-- **Zero-loss compiler (`s = p`):** given `t_root` querying `G.sink`, connectedness of `G`, and
the child-before-parent witness on `[0, t_root]`, `wehrPebCfg` compiles directly to a
`BlackPebTrace G (wehrMaxPeb ...)` without losing even a single pebble. -/
noncomputable def wehrPebTrace_to_blackPebTrace {G : PebDAG} {k : Nat}
    (hc : IsConnectedPebDAG G) (B : KWayBP (DEVar G k) k) (I : DEInput G k) (t_root : Nat)
    (hsink : queriedNode B I t_root = G.sink)
    (hchildren : ∀ t ≤ t_root, ∀ v₁ v₂,
      G.parents (queriedNode B I t) = some (v₁, v₂) →
      (∃ s₁ < t, queriedNode B I s₁ = v₁) ∧ (∃ s₂ < t, queriedNode B I s₂ = v₂)) :
    BlackPebTrace G (wehrMaxPeb B I t_root) where
  configs := (List.range (t_root + 2)).map (wehrPebCfg B I t_root)
  nonempty := by simp
  init_nil := by
    simp only [List.range_succ_eq_map, List.map_cons, List.head_cons]
    unfold wehrPebCfg
    simp only [Nat.zero_le, ↓reduceIte, List.filter_eq_nil_iff, List.mem_finRange, true_implies]
    intro v
    simp [wehrHasPebble]
  sink_final := by
    rw [List.getLast_map, List.getLast_range]
    simp only [Nat.add_succ_sub_one]
    unfold wehrPebCfg
    simp [show ¬ (t_root + 1 ≤ t_root) by omega]
  steps_valid := by
    intro t ht
    rw [List.length_map, List.length_range] at ht
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
    have ht_le : t ≤ t_root := by omega
    refine BlackPebStep.place (queriedNode B I t)
      (length_wehrPebCfg_le_max B I (by omega)) ?_ ?_
    · intro x hx
      by_cases ht1 : t + 1 ≤ t_root
      · rw [mem_wehrPebCfg_le B I ht1] at hx
        rcases hx with ⟨hne, t_prev, ht_prev, hqp, t', hle', htr, hch, hno⟩
        by_cases hprev_eq : t_prev = t
        · subst hprev_eq
          left; exact hqp.symm
        · right
          rw [mem_wehrPebCfg_le B I ht_le]
          exact ⟨hne, t_prev, by omega, hqp, t', by omega, htr, hch, hno⟩
      · have heq : t = t_root := by omega
        rw [heq] at hx ⊢
        unfold wehrPebCfg at hx
        simp only [show ¬ (t_root + 1 ≤ t_root) by omega, ↓reduceIte, List.mem_singleton] at hx
        subst hx
        left; exact hsink.symm
    · intro u w hp
      obtain ⟨⟨s₁, hs₁, hq₁⟩, ⟨s₂, hs₂, hq₂⟩⟩ := hchildren t ht_le u w hp
      classical
      have hmax_child : ∀ {c : Fin G.numVerts},
          (∃ s < t, queriedNode B I s = c) →
          PebIsChild G c (queriedNode B I t) →
          c ∈ wehrPebCfg B I t_root t := by
        intro c hex hch
        rw [mem_wehrPebCfg_le B I ht_le]
        let S_prev := (Finset.range t).filter (fun s => queriedNode B I s = c)
        have hSne : S_prev.Nonempty := by
          obtain ⟨s, hs, hqs⟩ := hex
          exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hqs⟩⟩
        let s_max := S_prev.max' hSne
        have hmem := Finset.max'_mem S_prev hSne
        obtain ⟨hs_rng, hqs⟩ := Finset.mem_filter.mp hmem
        have hs_lt : s_max < t := Finset.mem_range.mp hs_rng
        have hc_ne : c ≠ G.sink := by
          intro heq
          subst heq
          exact hc.not_isChild_sink (queriedNode B I t) hch
        refine ⟨hc_ne, s_max, hs_lt, hqs, t, le_rfl, ht_le, hch, ?_⟩
        intro t'' ht''1 ht''2 hq''
        have hmem'' : t'' ∈ S_prev :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le ht''2 le_rfl), hq''⟩
        have hle'' : t'' ≤ s_max := Finset.le_max' S_prev t'' hmem''
        omega
      exact ⟨hmax_child ⟨s₁, hs₁, hq₁⟩ ⟨u, w, hp, Or.inl rfl⟩,
        hmax_child ⟨s₂, hs₂, hq₂⟩ ⟨u, w, hp, Or.inr rfl⟩⟩

/-- **Wehr Fact 1 (`fact_basic_peb_seq`):** if non-root vertex `u` is pebbled in `wehrPebCfg` at
step `t ≤ t_root`, then some Wehr-parent of `u` is queried at some step `t' ∈ [t, t_root]` with
no query to `u` during `[t, t')`. -/
theorem wehrHasPebble_fact1 {G : PebDAG} {k : Nat} (B : KWayBP (DEVar G k) k) (I : DEInput G k)
    {t_root t : Nat} {u : Fin G.numVerts} (hu : wehrHasPebble B I t_root t u) :
    u ≠ G.sink ∧ ∃ t', t ≤ t' ∧ t' ≤ t_root ∧
      PebIsChild G u (queriedNode B I t') ∧
      ∀ t'', t ≤ t'' → t'' < t' → queriedNode B I t'' ≠ u := by
  rcases hu with ⟨hne, t_prev, ht_prev, _, t', hle', htr, hch, hno⟩
  exact ⟨hne, t', hle', htr, hch, fun t'' ht1 ht2 => hno t'' (lt_of_lt_of_le ht_prev ht1) ht2⟩

end SemanticIncrementalBPCore

end PNP
