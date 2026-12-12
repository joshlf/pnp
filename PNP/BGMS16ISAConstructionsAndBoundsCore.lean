/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BGMS16AbstractNeciporukMetaCore
import PNP.Ajtai05BooleanBPCore
import PNP.FMP82FullBasisFormulaCore
import PNP.KarchmerWigderson93ModPBPDetCore
import PNP.KarchmerWigderson93SpanModPLCore

/-!
# Computational Models, `3 · 2^{⌈n/2⌉}` Shannon Bound, & All Six `ISA_{k,ℓ}` Constructions (BGMS '16)

This module formalizes Section 2.3 (models), Lemma 3.5 (even and odd `n`), Lemma 5.2 (building-block
gadgets), and Theorem 5.1 (all six explicit `ISA_{k,ℓ}` upper bounds) of Paul Beame, Nathan
Grosshans, Pierre McKenzie, and Luc Segoufin, *"Nondeterminism and an abstract formulation of
Nečiporuk's lower bound method"*, *ACM Transactions on Computation Theory (TOCT)* **9**(1),
Article 5 (2017, `doi:10.1145/3013516`; preprint `arXiv:1608.01932v1`,
`doi:10.48550/arXiv.1608.01932`).

## Main Components

1. **Models, Acyclic `⊕BP` Discipline, Live Anchors, & Complexity Measures (`Section 1`):**
   - Defines `VertexNBP n` (size = non-sink vertex count) with general reachability (`ComputesNBP`,
     supporting cyclic and acyclic programs) and acyclic parity path-counting (`IsAcyclic`,
     `pbpPathsNat`, `ComputesPBP`, enforcing `[BGMS16-E1]`), bridged directly to live
     `KarchmerWigderson93ModPBPDetCore.ModPBP (ZMod 2) n` (`vertexNBPToModPBP`) and
     `KarchmerWigderson93SpanModPLCore.modPBPToSP_spec`.
   - Defines `LimitedNondetBP` directly on `Ajtai05BooleanBPCore.BoolBP (n + δ)` (size =
     `nonSinkCount`) and `LimitedNondetB2Form` directly on `FMP82FullBasisFormulaCore.B2Form (n + δ)`
     (size = `leafSize`), instantiating all six `ComplexityMeasure`s (`nbpMeasure`, `pbpMeasure`,
     `lnbpMeasure δ`, `bpMeasure`, `lnbfMeasure δ`, `bfMeasure`).
   - Provides rank-certified builders `DetProg.exists_boolBP` and `NondetGraph.exists_acyclic_vertexNBP`.
2. **Repaired Lemma 3.5 (`Section 2`, `[BGMS16-E6]`):**
   - Constructs an explicit acyclic unique-accepting-path `VertexNBP n` computing any `f : BoolFn n`
     for both **even and odd** `n` in `≤ 3 * 2 ^ ((n + 1) / 2)` non-sink states, proving
     `NBP(f), ⊕BP(f) ≤ 3 * 2^{⌈n/2⌉}`.
3. **Lemma 5.2 Gadgets & Theorem 5.1 Six Explicit `ISA_{k,ℓ}` Upper Bounds (`Section 3`,
   `[BGMS16-E6]`):**
   - Formalizes all five gadgets of `Lemma 5.2` (read tree `2^k - 1`, equality BP `3k`, inverted
     ascertain tree `2^(k+1) - 2`, equality formula `4k`, selector/mux formula).
   - Proves all six `ISA_{k,ℓ}` upper bounds of **`Theorem 5.1`**.
-/

set_option autoImplicit false

namespace PNP.BGMS16ISAConstructionsAndBoundsCore

open scoped BigOperators
open PNP.BGMS16AbstractNeciporukMetaCore
open PNP.Ajtai05BooleanBPCore (BoolBP stepFrom)
open PNP.FMP82FullBasisFormulaCore (B2Form HasB2FormulaSizeLe IsMinB2FormulaSize)
open PNP.KarchmerWigderson93ModPBPDetCore (ModPBP ModPEdge)
open PNP.KarchmerWigderson93SpanModPLCore (modPBPToSP modPBPToSP_spec)
open PNP.PigeonholeTreeResolution (Lit)

/-! ## Section 1: Branching Program & Formula Models, Rank Builders, & `ModPBP` Bridge -/

/-- State space of a vertex-labeled branching program with `s` non-sink vertices and two sinks
`sink false` (`t₀`, reject) and `sink true` (`t₁`, accept). -/
inductive BPState (s : Nat) : Type
  | node (u : Fin s) : BPState s
  | sink (b : Bool) : BPState s
  deriving DecidableEq

/-- Equivalence between `BPState s` and `Fin s ⊕ Bool`. -/
def bpStateEquiv (s : Nat) : BPState s ≃ Fin s ⊕ Bool where
  toFun := fun | .node u => .inl u | .sink b => .inr b
  invFun := fun | .inl u => .node u | .inr b => .sink b
  left_inv := fun s => by cases s <;> rfl
  right_inv := fun s => by cases s <;> rfl

instance instFintypeBPState (s : Nat) : Fintype (BPState s) :=
  Fintype.ofEquiv (Fin s ⊕ Bool) (bpStateEquiv s).symm

/-- **Vertex-Labeled Nondeterministic / Parity Branching Program (`VertexNBP n`, BGMS '16 Def. 2.5):**
`size` counts the non-sink vertices `Fin size`, each querying a single input variable `var u`. -/
structure VertexNBP (n : Nat) where
  -- Number of non-sink vertices (the BGMS '16 size of the branching program).
  size : Nat
  -- Start state (a non-sink node or a sink for constant functions).
  start : BPState size
  -- Input variable queried at each non-sink vertex.
  var : Fin size → Fin n
  -- Adjacency predicate: `arc a u v = true` iff `(u, v) ∈ A_a`.
  arc : Bool → Fin size → BPState size → Bool

namespace VertexNBP

/-- Topological acyclicity invariant (`[BGMS16-E1]`): every non-sink-to-non-sink arc goes strictly
forward (`u.val < v.val`), ensuring finite path counts for `⊕BP` semantics. -/
def IsAcyclic {n : Nat} (P : VertexNBP n) : Prop :=
  ∀ (a : Bool) (u v : Fin P.size), P.arc a u (.node v) = true → u.val < v.val

/-- Single active transition step of `P` on input `x`. -/
def step {n : Nat} (P : VertexNBP n) (x : Fin n → Bool) : BPState P.size → BPState P.size → Prop
  | .node u, v => P.arc (x (P.var u)) u v = true
  | .sink _, _ => False

/-- Nondeterministic reachability in `P[x]` (works for both cyclic and acyclic `VertexNBP`). -/
def nbpReach {n : Nat} (P : VertexNBP n) (x : Fin n → Bool) :
    BPState P.size → BPState P.size → Prop :=
  Relation.ReflTransGen (P.step x)

/-- Predicate stating that `P` computes `f` under nondeterministic (`NBP`) semantics. -/
def ComputesNBP {n : Nat} (P : VertexNBP n) (f : BoolFn n) : Prop :=
  ∀ x : Fin n → Bool, P.nbpReach x P.start (.sink true) ↔ f x = true

/-- Fuel-bounded exact accepting-path counter in `ℕ` from any state `w` to `sink true`. -/
def pbpPathsAux {n : Nat} (P : VertexNBP n) (x : Fin n → Bool) : Nat → BPState P.size → Nat
  | 0, _ => 0
  | _ + 1, .sink b => if b then 1 else 0
  | fuel + 1, .node u =>
      ∑ v : BPState P.size, if P.arc (x (P.var u)) u v then P.pbpPathsAux x fuel v else 0

/-- Exact number of accepting paths from `w` to `sink true` in an acyclic `VertexNBP`. -/
def pbpPathsNat {n : Nat} (P : VertexNBP n) (x : Fin n → Bool) (w : BPState P.size) : Nat :=
  P.pbpPathsAux x (P.size + 1) w

/-- Fuel-invariance of `pbpPathsAux` on acyclic `VertexNBP`: once `fuel` exceeds the remaining
topological distance `P.size - u`, the exact path count stabilizes. -/
theorem pbpPathsAux_eq_of_ge {n : Nat} (P : VertexNBP n) (hA : P.IsAcyclic) (x : Fin n → Bool) :
    ∀ (d : Nat) (w : BPState P.size) (k₁ k₂ : Nat),
      (match w with | .sink _ => 1 ≤ k₁ ∧ 1 ≤ k₂ | .node u => P.size - u.val ≤ d ∧ d + 1 ≤ k₁ ∧ d + 1 ≤ k₂) →
      P.pbpPathsAux x k₁ w = P.pbpPathsAux x k₂ w := by
  intro d
  induction d with
  | zero =>
    intro w k₁ k₂ hk
    cases w with
    | sink b =>
      obtain ⟨k₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₁ ≠ 0)
      obtain ⟨k₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
      rfl
    | node u => have := u.isLt; omega
  | succ d ih =>
    intro w k₁ k₂ hk
    cases w with
    | sink b =>
      obtain ⟨k₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₁ ≠ 0)
      obtain ⟨k₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
      rfl
    | node u =>
      obtain ⟨k₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₁ ≠ 0)
      obtain ⟨k₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
      simp only [pbpPathsAux]
      apply Finset.sum_congr rfl
      intro v _
      by_cases harc : P.arc (x (P.var u)) u v = true
      · simp only [harc, ↓reduceIte]
        cases v with
        | sink b => exact ih (.sink b) k₁' k₂' ⟨by omega, by omega⟩
        | node v' =>
          have hlt := hA (x (P.var u)) u v' harc
          exact ih (.node v') k₁' k₂' ⟨by omega, by omega, by omega⟩
      · simp only [harc, Bool.false_eq_true, ↓reduceIte]

/-- Exact one-step recurrence for `pbpPathsNat` at any non-sink node of an acyclic `VertexNBP`. -/
theorem pbpPathsNat_node {n : Nat} (P : VertexNBP n) (hA : P.IsAcyclic) (x : Fin n → Bool)
    (u : Fin P.size) :
    P.pbpPathsNat x (.node u) =
      ∑ v : BPState P.size, if P.arc (x (P.var u)) u v then P.pbpPathsNat x v else 0 := by
  have hu := u.isLt
  unfold pbpPathsNat
  simp only [pbpPathsAux]
  apply Finset.sum_congr rfl
  intro v _
  by_cases harc : P.arc (x (P.var u)) u v = true
  · simp only [harc, ↓reduceIte]
    cases v with
    | sink b => exact pbpPathsAux_eq_of_ge P hA x 0 (.sink b) P.size (P.size + 1) ⟨by omega, by omega⟩
    | node v' =>
      have hlt := hA (x (P.var u)) u v' harc
      exact pbpPathsAux_eq_of_ge P hA x (P.size - v'.val) (.node v') P.size (P.size + 1)
        ⟨le_rfl, by omega, by omega⟩
  · simp only [harc, Bool.false_eq_true, ↓reduceIte]

/-- Exact value of `pbpPathsNat` at sink states. -/
@[simp] theorem pbpPathsNat_sink {n : Nat} (P : VertexNBP n) (x : Fin n → Bool) (b : Bool) :
    P.pbpPathsNat x (.sink b) = if b then 1 else 0 := rfl

/-- On any acyclic `VertexNBP`, nondeterministic reachability to `sink true` holds iff
`0 < pbpPathsNat`. -/
theorem nbpReach_iff_pbpPathsNat_pos {n : Nat} (P : VertexNBP n) (hA : P.IsAcyclic)
    (x : Fin n → Bool) :
    ∀ (d : Nat) (w : BPState P.size),
      (match w with | .sink _ => True | .node u => P.size - u.val ≤ d) →
      (P.nbpReach x w (.sink true) ↔ 0 < P.pbpPathsNat x w) := by
  intro d
  induction d with
  | zero =>
    intro w hw
    cases w with
    | sink b =>
      cases b
      · simp only [pbpPathsNat_sink, Bool.false_eq_true, ↓reduceIte, lt_self_iff_false, iff_false]
        intro hreach
        rcases Relation.ReflTransGen.cases_head hreach with h | ⟨_, hstep, _⟩
        · cases h
        · exact hstep
      · simp only [pbpPathsNat_sink, ↓reduceIte, Nat.zero_lt_one, iff_true]
        exact Relation.ReflTransGen.refl
    | node u => have := u.isLt; omega
  | succ d ih =>
    intro w hw
    cases w with
    | sink b => exact ih (.sink b) trivial
    | node u =>
      rw [pbpPathsNat_node P hA x u]
      constructor
      · intro hreach
        rcases Relation.ReflTransGen.cases_head hreach with h | ⟨v, hstep, hrest⟩
        · cases h
        · have harc : P.arc (x (P.var u)) u v = true := hstep
          have hv_pos : 0 < P.pbpPathsNat x v := by
            cases v with
            | sink b => exact (ih (.sink b) trivial).mp hrest
            | node v' =>
              have hlt := hA (x (P.var u)) u v' harc
              exact (ih (.node v') (by omega)).mp hrest
          have hle := Finset.single_le_sum
            (f := fun v' => if P.arc (x (P.var u)) u v' then P.pbpPathsNat x v' else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
          simp only [harc, ↓reduceIte] at hle
          omega
      · intro hpos
        have hex : ∃ v : BPState P.size,
            0 < (if P.arc (x (P.var u)) u v then P.pbpPathsNat x v else 0) := by
          by_contra hall
          push Not at hall
          have h0 : ∑ v : BPState P.size,
              (if P.arc (x (P.var u)) u v then P.pbpPathsNat x v else 0) = 0 :=
            Finset.sum_eq_zero fun v _ => Nat.eq_zero_of_le_zero (hall v)
          omega
        rcases hex with ⟨v, hv⟩
        by_cases harc : P.arc (x (P.var u)) u v = true
        · simp only [harc, ↓reduceIte] at hv
          have hstep : P.step x (.node u) v := harc
          have hrest : P.nbpReach x v (.sink true) := by
            cases v with
            | sink b => exact (ih (.sink b) trivial).mpr hv
            | node v' =>
              have hlt := hA (x (P.var u)) u v' harc
              exact (ih (.node v') (by omega)).mpr hv
          exact Relation.ReflTransGen.head hstep hrest
        · simp only [harc, Bool.false_eq_true, ↓reduceIte] at hv; omega

/-- Parity (`⊕BP`) Boolean evaluation of an acyclic `VertexNBP`. -/
def evalPBP {n : Nat} (P : VertexNBP n) (x : Fin n → Bool) : Bool :=
  decide (P.pbpPathsNat x P.start % 2 = 1)

/-- Predicate stating that acyclic `P` computes `f` under parity (`⊕BP`) semantics. -/
def ComputesPBP {n : Nat} (P : VertexNBP n) (f : BoolFn n) : Prop :=
  P.IsAcyclic ∧ ∀ x : Fin n → Bool, P.evalPBP x = f x

/-- If an acyclic `VertexNBP` has `1` accepting path when `f x = true` and `0` when `f x = false`,
then it computes `f` under BOTH `NBP` and `⊕BP` semantics. -/
theorem computesNBP_and_PBP_of_unique_path {n : Nat} {P : VertexNBP n} {f : BoolFn n}
    (hA : P.IsAcyclic) (huniq : ∀ x, P.pbpPathsNat x P.start = if f x then 1 else 0) :
    P.ComputesNBP f ∧ P.ComputesPBP f := by
  refine ⟨?_, hA, ?_⟩
  · intro x
    have hr := nbpReach_iff_pbpPathsNat_pos P hA x P.size P.start (by
      cases P.start with | sink _ => trivial | node u => omega)
    rw [hr, huniq x]
    cases f x <;> simp
  · intro x
    unfold evalPBP
    rw [huniq x]
    cases f x <;> decide

end VertexNBP

private def nbpStartEdges {n : Nat} (P : VertexNBP n) : List (ModPEdge (ZMod 2) n) :=
  match P.start with
  | .node u => [⟨0, u.val + 1, none, 1⟩]
  | .sink true => [⟨0, P.size + 1, none, 1⟩]
  | .sink false => []

private def nbpBodyEdges {n : Nat} (P : VertexNBP n) : List (ModPEdge (ZMod 2) n) :=
  (List.finRange P.size).flatMap fun u =>
    ([false, true] : List Bool).flatMap fun a =>
      ((List.finRange P.size).flatMap fun v =>
        if P.arc a u (.node v) then [⟨u.val + 1, v.val + 1, some ⟨P.var u, a⟩, 1⟩] else []) ++
      (if P.arc a u (.sink true) then [⟨u.val + 1, P.size + 1, some ⟨P.var u, a⟩, 1⟩] else [])

/-- Compile any acyclic `VertexNBP n` directly into a live `ModPBP (ZMod 2) n` with
`verts = P.size + 2` (`0` = super-source, `u + 1` = node `u`, `P.size + 1` = accept sink). -/
def vertexNBPToModPBP {n : Nat} (P : VertexNBP n) (hA : P.IsAcyclic) : ModPBP (ZMod 2) n where
  verts := P.size + 2
  hverts := by omega
  edges := nbpStartEdges P ++ nbpBodyEdges P
  hacyclic := by
    intro e he
    rcases List.mem_append.mp he with hs | hb
    · unfold nbpStartEdges at hs
      cases hst : P.start with
      | node u =>
        have hu := u.isLt
        simp only [hst, List.mem_singleton] at hs; subst hs; dsimp only; exact ⟨by omega, by omega⟩
      | sink b =>
        cases b
        · simp [hst] at hs
        · simp only [hst, List.mem_singleton] at hs; subst hs; dsimp only; exact ⟨by omega, by omega⟩
    · unfold nbpBodyEdges at hb
      rcases List.mem_flatMap.mp hb with ⟨u, _, hb1⟩
      rcases List.mem_flatMap.mp hb1 with ⟨a, _, hb2⟩
      rcases List.mem_append.mp hb2 with hnode | hsink
      · rcases List.mem_flatMap.mp hnode with ⟨v, _, hv⟩
        by_cases harc : P.arc a u (.node v) = true
        · simp only [harc, ↓reduceIte, List.mem_singleton] at hv
          subst hv
          have hlt := hA a u v harc
          have hvlt := v.isLt
          dsimp only; exact ⟨by omega, by omega⟩
        · simp [harc] at hv
      · by_cases harc : P.arc a u (.sink true) = true
        · simp only [harc, ↓reduceIte, List.mem_singleton] at hsink
          subst hsink
          have hult := u.isLt
          dsimp only; exact ⟨by omega, by omega⟩
        · simp [harc] at hsink

private theorem list_sum_map_append {F : Type} [AddCommMonoid F] {α : Type}
    (l₁ l₂ : List α) (f : α → F) :
    ((l₁ ++ l₂).map f).sum = (l₁.map f).sum + (l₂.map f).sum := by
  rw [List.map_append, List.sum_append]

private theorem list_sum_map_flatMap {F : Type} [AddCommMonoid F] {α β : Type}
    (l : List α) (g : α → List β) (f : β → F) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, list_sum_map_append, ih]

private theorem list_sum_map_eq_zero {F : Type} [AddCommMonoid F] {α : Type}
    (l : List α) (f : α → F) (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self, zero_add]
    exact ih fun b hb => h b (List.mem_cons_of_mem a hb)

private theorem list_sum_map_finRange_eq {F : Type} [AddCommMonoid F] (m : Nat) (f : Fin m → F) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  rw [← Fin.sum_univ_def]

/-- Exact semantic preservation of `vertexNBPToModPBP`: over `ZMod 2`, `ModPBP.evalVal` equals
`(P.pbpPathsNat x P.start : ZMod 2)`, so `ModPBP.Accepts ↔ P.evalPBP = true`, and composing with
`modPBPToSP_spec` compiles every acyclic `⊕BP` into a live `SpanProgram (ZMod 2) n`. -/
theorem vertexNBPToModPBP_spec {n : Nat} (P : VertexNBP n) (hA : P.IsAcyclic) (x : Fin n → Bool) :
    (vertexNBPToModPBP P hA).evalVal x = (P.pbpPathsNat x P.start : ZMod 2) ∧
    ((vertexNBPToModPBP P hA).Accepts x ↔ P.evalPBP x = true) := by
  let M := vertexNBPToModPBP P hA
  have hsink : M.verts - 1 = P.size + 1 := rfl
  have hnode_eq : ∀ (d : Nat) (u : Fin P.size) (k : Nat),
      P.size - u.val ≤ d → d ≤ k →
      M.pathCountAux x k (u.val + 1) = (P.pbpPathsNat x (.node u) : ZMod 2) := by
    intro d
    induction d with
    | zero => intro u _ h; have := u.isLt; omega
    | succ d ih =>
      intro u k hd hk
      have hult := u.isLt
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      unfold ModPBP.pathCountAux
      have hne_sink : (u.val + 1 == M.verts - 1) = false := by
        rw [hsink]; exact beq_false_of_ne (by omega)
      simp only [hne_sink, Bool.false_eq_true, ↓reduceIte]
      have hedges : M.edges = nbpStartEdges P ++ nbpBodyEdges P := rfl
      rw [hedges, list_sum_map_append]
      have hstart0 : ((nbpStartEdges P).map fun e =>
          if (e.src == u.val + 1) = true then e.evalWeight x * M.pathCountAux x k' e.dst else 0).sum = 0 := by
        apply list_sum_map_eq_zero
        intro e he
        unfold nbpStartEdges at he
        cases hst : P.start with
        | node u₀ =>
          simp only [hst, List.mem_singleton] at he; subst he
          simp [beq_false_of_ne (by omega : 0 ≠ u.val + 1)]
        | sink b =>
          cases b
          · simp [hst] at he
          · simp only [hst, List.mem_singleton] at he; subst he
            simp [beq_false_of_ne (by omega : 0 ≠ u.val + 1)]
      rw [hstart0, zero_add]
      unfold nbpBodyEdges
      rw [list_sum_map_flatMap, list_sum_map_finRange_eq]
      have houter : (∑ u' : Fin P.size,
          ((([false, true] : List Bool).flatMap fun a =>
            ((List.finRange P.size).flatMap fun v =>
              if P.arc a u' (.node v) then
                [(⟨u'.val + 1, v.val + 1, some ⟨P.var u', a⟩, (1 : ZMod 2)⟩ : ModPEdge (ZMod 2) n)]
              else []) ++
            (if P.arc a u' (.sink true) then
              [(⟨u'.val + 1, P.size + 1, some ⟨P.var u', a⟩, (1 : ZMod 2)⟩ : ModPEdge (ZMod 2) n)]
            else [])).map
            fun e => if (e.src == u.val + 1) = true then e.evalWeight x * M.pathCountAux x k' e.dst else 0).sum) =
          ((([false, true] : List Bool).flatMap fun a =>
            ((List.finRange P.size).flatMap fun v =>
              if P.arc a u (.node v) then
                [(⟨u.val + 1, v.val + 1, some ⟨P.var u, a⟩, (1 : ZMod 2)⟩ : ModPEdge (ZMod 2) n)]
              else []) ++
            (if P.arc a u (.sink true) then
              [(⟨u.val + 1, P.size + 1, some ⟨P.var u, a⟩, (1 : ZMod 2)⟩ : ModPEdge (ZMod 2) n)]
            else [])).map
            fun e => if (e.src == u.val + 1) = true then e.evalWeight x * M.pathCountAux x k' e.dst else 0).sum := by
        rw [Finset.sum_eq_single u]
        · intro u' _ hne
          apply list_sum_map_eq_zero
          intro e he
          rcases List.mem_flatMap.mp he with ⟨a, _, ha⟩
          rcases List.mem_append.mp ha with hn | hs
          · rcases List.mem_flatMap.mp hn with ⟨v, _, hv⟩
            by_cases h1 : P.arc a u' (.node v) = true
            · simp only [h1, ↓reduceIte, List.mem_singleton] at hv; subst hv
              have : u'.val + 1 ≠ u.val + 1 := fun h => hne (Fin.ext (by omega))
              simp [beq_false_of_ne this]
            · simp [h1] at hv
          · by_cases h1 : P.arc a u' (.sink true) = true
            · simp only [h1, ↓reduceIte, List.mem_singleton] at hs; subst hs
              have : u'.val + 1 ≠ u.val + 1 := fun h => hne (Fin.ext (by omega))
              simp [beq_false_of_ne this]
            · simp [h1] at hs
        · intro h; exact absurd (Finset.mem_univ u) h
      rw [houter, list_sum_map_flatMap]
      have hbit_sum : ∀ a : Bool,
          ((((List.finRange P.size).flatMap fun v =>
              if P.arc a u (.node v) then
                [(⟨u.val + 1, v.val + 1, some ⟨P.var u, a⟩, (1 : ZMod 2)⟩ : ModPEdge (ZMod 2) n)]
              else []) ++
            (if P.arc a u (.sink true) then
              [(⟨u.val + 1, P.size + 1, some ⟨P.var u, a⟩, (1 : ZMod 2)⟩ : ModPEdge (ZMod 2) n)]
            else [])).map
            fun e => if (e.src == u.val + 1) = true then e.evalWeight x * M.pathCountAux x k' e.dst else 0).sum =
          if a = x (P.var u) then
            (∑ v : Fin P.size, if P.arc a u (.node v) then (P.pbpPathsNat x (.node v) : ZMod 2) else 0) +
            (if P.arc a u (.sink true) then (1 : ZMod 2) else 0)
          else 0 := by
        intro a
        rw [list_sum_map_append, list_sum_map_flatMap, list_sum_map_finRange_eq]
        by_cases ha : a = x (P.var u)
        · subst ha
          simp only [↓reduceIte]
          congr 1
          · apply Finset.sum_congr rfl
            intro v _
            by_cases harc : P.arc (x (P.var u)) u (.node v) = true
            · simp only [harc, ↓reduceIte, List.map_singleton, List.sum_singleton, beq_self_eq_true,
                ModPEdge.evalWeight, Lit.eval, one_mul]
              have hlt := hA (x (P.var u)) u v harc
              exact ih v k' (by omega) (by omega)
            · simp [harc]
          · by_cases harc : P.arc (x (P.var u)) u (.sink true) = true
            · simp only [harc, ↓reduceIte, List.map_singleton, List.sum_singleton, beq_self_eq_true,
                ModPEdge.evalWeight, Lit.eval, one_mul]
              cases k' with
              | zero => simp [ModPBP.pathCountAux, hsink]
              | succ k'' => simp [ModPBP.pathCountAux, hsink]
            · simp [harc]
        · simp only [ha, ↓reduceIte]
          have hwt0 : ∀ (dst : Nat),
              (⟨u.val + 1, dst, some ⟨P.var u, a⟩, (1 : ZMod 2)⟩ : ModPEdge (ZMod 2) n).evalWeight x = 0 := by
            intro dst
            have hne : (x (P.var u) == a) = false := beq_false_of_ne (Ne.symm ha)
            simp [ModPEdge.evalWeight, Lit.eval, hne]
          have h1 : (∑ v : Fin P.size, ((if P.arc a u (.node v) then
              [(⟨u.val + 1, v.val + 1, some ⟨P.var u, a⟩, (1 : ZMod 2)⟩ : ModPEdge (ZMod 2) n)] else []).map fun e =>
              if (e.src == u.val + 1) = true then e.evalWeight x * M.pathCountAux x k' e.dst else 0).sum) = 0 := by
            apply Finset.sum_eq_zero; intro v _
            by_cases harc : P.arc a u (.node v) = true
            · simp [harc, hwt0]
            · simp [harc]
          have h2 : ((if P.arc a u (.sink true) then
              [(⟨u.val + 1, P.size + 1, some ⟨P.var u, a⟩, (1 : ZMod 2)⟩ : ModPEdge (ZMod 2) n)] else []).map fun e =>
              if (e.src == u.val + 1) = true then e.evalWeight x * M.pathCountAux x k' e.dst else 0).sum = 0 := by
            by_cases harc : P.arc a u (.sink true) = true
            · simp [harc, hwt0]
            · simp [harc]
          rw [h1, h2, add_zero]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hbit_sum]
      rw [P.pbpPathsNat_node hA x u, Nat.cast_sum]
      have hsplit : (∑ v : BPState P.size,
          ((if P.arc (x (P.var u)) u v then P.pbpPathsNat x v else 0 : Nat) : ZMod 2)) =
          (∑ v : Fin P.size,
            if P.arc (x (P.var u)) u (.node v) then (P.pbpPathsNat x (.node v) : ZMod 2) else 0) +
          (if P.arc (x (P.var u)) u (.sink true) then (1 : ZMod 2) else 0) := by
        rw [← Equiv.sum_comp (bpStateEquiv P.size).symm]
        rw [Fintype.sum_sum_type, Fintype.sum_bool]
        have hnode_cast : ∀ v : Fin P.size,
            ((if P.arc (x (P.var u)) u ((bpStateEquiv P.size).symm (.inl v)) then
              P.pbpPathsNat x ((bpStateEquiv P.size).symm (.inl v)) else 0 : Nat) : ZMod 2) =
            if P.arc (x (P.var u)) u (.node v) then (P.pbpPathsNat x (.node v) : ZMod 2) else 0 := by
          intro v
          change ((if P.arc (x (P.var u)) u (.node v) then P.pbpPathsNat x (.node v) else 0 : Nat) : ZMod 2) = _
          by_cases h : P.arc (x (P.var u)) u (.node v) = true <;> simp [h]
        have hf_zero : ((if P.arc (x (P.var u)) u ((bpStateEquiv P.size).symm (.inr false)) then
            P.pbpPathsNat x ((bpStateEquiv P.size).symm (.inr false)) else 0 : Nat) : ZMod 2) = 0 := by
          change ((if P.arc (x (P.var u)) u (.sink false) then P.pbpPathsNat x (.sink false) else 0 : Nat) : ZMod 2) = 0
          simp
        have ht_cast : ((if P.arc (x (P.var u)) u ((bpStateEquiv P.size).symm (.inr true)) then
            P.pbpPathsNat x ((bpStateEquiv P.size).symm (.inr true)) else 0 : Nat) : ZMod 2) =
            if P.arc (x (P.var u)) u (.sink true) then (1 : ZMod 2) else 0 := by
          change ((if P.arc (x (P.var u)) u (.sink true) then P.pbpPathsNat x (.sink true) else 0 : Nat) : ZMod 2) = _
          by_cases h : P.arc (x (P.var u)) u (.sink true) = true <;> simp [h]
        simp only [hnode_cast, hf_zero, ht_cast, add_zero]
      rw [hsplit]
      cases hxv : x (P.var u) <;> simp
  have heval : M.evalVal x = (P.pbpPathsNat x P.start : ZMod 2) := by
    unfold ModPBP.evalVal ModPBP.pathCount
    have hverts : M.verts = P.size + 2 := rfl
    rw [hverts]
    unfold ModPBP.pathCountAux
    have h0ne : (0 == M.verts - 1) = false := by rw [hsink]; exact beq_false_of_ne (by omega)
    simp only [h0ne, Bool.false_eq_true, ↓reduceIte]
    have hedges : M.edges = nbpStartEdges P ++ nbpBodyEdges P := rfl
    rw [hedges, list_sum_map_append]
    have hbody0 : ((nbpBodyEdges P).map fun e =>
        if (e.src == 0) = true then e.evalWeight x * M.pathCountAux x (P.size + 1) e.dst else 0).sum = 0 := by
      apply list_sum_map_eq_zero
      intro e he
      unfold nbpBodyEdges at he
      rcases List.mem_flatMap.mp he with ⟨u, _, h1⟩
      rcases List.mem_flatMap.mp h1 with ⟨a, _, h2⟩
      rcases List.mem_append.mp h2 with hn | hs
      · rcases List.mem_flatMap.mp hn with ⟨v, _, hv⟩
        by_cases harc : P.arc a u (.node v) = true
        · simp only [harc, ↓reduceIte, List.mem_singleton] at hv; subst hv; simp
        · simp [harc] at hv
      · by_cases harc : P.arc a u (.sink true) = true
        · simp only [harc, ↓reduceIte, List.mem_singleton] at hs; subst hs; simp
        · simp [harc] at hs
    rw [hbody0, add_zero]
    unfold nbpStartEdges
    cases hst : P.start with
    | node u₀ =>
      simp only [List.map_singleton, List.sum_singleton, beq_self_eq_true, ↓reduceIte,
        ModPEdge.evalWeight, one_mul]
      exact hnode_eq (P.size - u₀.val) u₀ (P.size + 1) le_rfl (by omega)
    | sink b =>
      cases b
      · simp
      · simp only [List.map_singleton, List.sum_singleton, beq_self_eq_true, ↓reduceIte,
          ModPEdge.evalWeight, one_mul, VertexNBP.pbpPathsNat_sink]
        unfold ModPBP.pathCountAux
        simp [hsink]
  refine ⟨heval, ?_⟩
  unfold ModPBP.Accepts VertexNBP.evalPBP
  rw [heval, decide_eq_true_eq]
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  omega

/-- Number of non-sink vertices in a deterministic `Ajtai05BooleanBPCore.BoolBP`. -/
def nonSinkCount {n : Nat} (B : BoolBP n) : Nat :=
  (Finset.univ.filter fun s : Fin B.size => B.isSink s = false).card

/-- Predicate asserting that `B : BoolBP (n + δ)` computes `f : BoolFn n` as a `δ-LNBP`. -/
def ComputesLNBP {n δ : Nat} (B : BoolBP (n + δ)) (f : BoolFn n) : Prop :=
  ∀ x : Fin n → Bool, existentialProj B.eval x = f x

/-- Predicate asserting that `φ : B2Form (n + δ)` computes `f : BoolFn n` as a `δ-LNBF`. -/
def ComputesLNBF {n δ : Nat} (φ : B2Form (n + δ)) (f : BoolFn n) : Prop :=
  ∀ x : Fin n → Bool, existentialProj φ.eval x = f x

private theorem stepFrom_shift {n S : Nat} (isSink : Fin S → Bool) (var : Fin S → Fin n)
    (next : Fin S → Bool → Fin S) (x : Fin n → Bool) (t : Nat) (st : Fin S) :
    stepFrom isSink var next x st (t + 1) =
    stepFrom isSink var next x (if isSink st then st else next st (x (var st))) t := by
  induction t generalizing st with
  | zero => rfl
  | succ t ih =>
    change (if isSink (stepFrom isSink var next x st (t + 1)) then
        stepFrom isSink var next x st (t + 1)
      else next (stepFrom isSink var next x st (t + 1)) (x (var (stepFrom isSink var next x st (t + 1))))) = _
    rw [ih st]; rfl

private theorem stepFrom_sink {n S : Nat} (isSink : Fin S → Bool) (var : Fin S → Fin n)
    (next : Fin S → Bool → Fin S) (x : Fin n → Bool) {st : Fin S}
    (hs : isSink st = true) (t : Nat) :
    stepFrom isSink var next x st t = st := by
  induction t with
  | zero => rfl
  | succ t ih => simp [stepFrom, ih, hs]

/-- Rank-certified acyclic nondeterministic DAG builder on any finite vertex type `V`, compiling
via topological sorting into an acyclic `VertexNBP n` of exact size `Fintype.card V`. -/
structure NondetGraph (n : Nat) (V : Type) [Fintype V] [DecidableEq V] where
  -- Start state (`inl v` or constant sink `inr b`).
  start : V ⊕ Bool
  -- Input variable queried at each non-sink vertex `v`.
  var : V → Fin n
  -- Adjacency predicate on bit `a ∈ Bool`.
  arc : Bool → V → V ⊕ Bool → Bool
  -- Strictly increasing topological rank along every non-sink-to-non-sink arc.
  rank : V → Nat
  -- Proof that arcs strictly increase `rank`.
  hrank : ∀ (a : Bool) (u v : V), arc a u (.inl v) = true → rank u < rank v

/-- Upper bound `maxRank` on `G.rank + 1` in a `NondetGraph`. -/
def NondetGraph.maxRank {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (G : NondetGraph n V) : Nat :=
  (Finset.univ.image G.rank).sup id + 1

/-- Fuel-bounded accepting path counter on a `NondetGraph`. -/
def NondetGraph.pathsAux {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (G : NondetGraph n V) (x : Fin n → Bool) (k : Nat) (s : V ⊕ Bool) : Nat :=
  match s, k with
  | .inr b, _ => if b then 1 else 0
  | .inl _, 0 => 0
  | .inl u, k + 1 => ∑ w : V ⊕ Bool, if G.arc (x (G.var u)) u w then G.pathsAux x k w else 0

/-- Exact accepting path count from any state `s : V ⊕ Bool` in a `NondetGraph`. -/
def NondetGraph.pathsFrom {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (G : NondetGraph n V) (x : Fin n → Bool) (s : V ⊕ Bool) : Nat :=
  G.pathsAux x G.maxRank s

/-- `NondetGraph.pathsAux` at any sink returns `1` for `true` and `0` for `false` for all fuel. -/
@[simp] theorem NondetGraph.pathsAux_inr {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (G : NondetGraph n V) (x : Fin n → Bool) (k : Nat) (b : Bool) :
    G.pathsAux x k (.inr b) = if b then 1 else 0 := by
  cases k <;> rfl

/-- Fuel-invariance of `NondetGraph.pathsAux` once fuel exceeds `G.maxRank - G.rank u`. -/
theorem NondetGraph.pathsAux_eq_of_ge {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (G : NondetGraph n V) (x : Fin n → Bool) :
    ∀ (d : Nat) (s : V ⊕ Bool) (k₁ k₂ : Nat),
      (match s with | .inr _ => True | .inl u => G.maxRank - G.rank u ≤ d ∧ d ≤ k₁ ∧ d ≤ k₂) →
      G.pathsAux x k₁ s = G.pathsAux x k₂ s := by
  intro d
  induction d with
  | zero =>
    intro s k₁ k₂ hd
    cases s with
    | inr b => simp
    | inl u =>
      have hle : G.rank u ≤ (Finset.univ.image G.rank).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
      unfold NondetGraph.maxRank at hd; omega
  | succ d ih =>
    intro s k₁ k₂ hd
    cases s with
    | inr b => simp
    | inl u =>
      obtain ⟨k₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₁ ≠ 0)
      obtain ⟨k₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
      simp only [NondetGraph.pathsAux]
      apply Finset.sum_congr rfl
      intro w _
      by_cases harc : G.arc (x (G.var u)) u w = true
      · simp only [harc, ↓reduceIte]
        cases w with
        | inr b => simp
        | inl v =>
          have hlt := G.hrank (x (G.var u)) u v harc
          exact ih (.inl v) k₁' k₂' ⟨by omega, by omega, by omega⟩
      · simp [harc]

/-- Evaluation of `NondetGraph.pathsFrom` at a sink. -/
@[simp] theorem NondetGraph.pathsFrom_inr {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (G : NondetGraph n V) (x : Fin n → Bool) (b : Bool) :
    G.pathsFrom x (.inr b) = if b then 1 else 0 := rfl

/-- Exact one-step sum equation for `NondetGraph.pathsFrom` at any non-sink node `u`. -/
theorem NondetGraph.pathsFrom_inl {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (G : NondetGraph n V) (x : Fin n → Bool) (u : V) :
    G.pathsFrom x (.inl u) =
      ∑ w : V ⊕ Bool, if G.arc (x (G.var u)) u w then G.pathsFrom x w else 0 := by
  have hle : G.rank u ≤ (Finset.univ.image G.rank).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
  unfold NondetGraph.pathsFrom NondetGraph.maxRank
  simp only [NondetGraph.pathsAux]
  apply Finset.sum_congr rfl
  intro w _
  by_cases harc : G.arc (x (G.var u)) u w = true
  · simp only [harc, ↓reduceIte]
    cases w with
    | inr b => simp
    | inl v =>
      have hlt := G.hrank (x (G.var u)) u v harc
      exact G.pathsAux_eq_of_ge x (G.maxRank - G.rank v) (.inl v)
        ((Finset.univ.image G.rank).sup id) ((Finset.univ.image G.rank).sup id + 1)
        ⟨le_rfl, by unfold NondetGraph.maxRank; omega, by unfold NondetGraph.maxRank; omega⟩
  · simp [harc]

/-- Topologically sorts `V` by `G.rank` and compiles `NondetGraph n V` into an acyclic
`VertexNBP n` of exact size `Fintype.card V` preserving all accepting path counts. -/
theorem NondetGraph.exists_acyclic_vertexNBP {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (G : NondetGraph n V) :
    ∃ P : VertexNBP n, P.size = Fintype.card V ∧ P.IsAcyclic ∧
      ∀ x : Fin n → Bool, P.pbpPathsNat x P.start = G.pathsFrom x G.start := by
  classical
  let c := Fintype.card V
  let e0 : V ≃ Fin c := Fintype.equivFin V
  let key : V → Nat := fun u => G.rank u * (c + 1) + (e0 u).val
  have hkey_inj : Function.Injective key := by
    intro u v h
    have hu : (e0 u).val < c := (e0 u).isLt
    have hv : (e0 v).val < c := (e0 v).isLt
    have hr1 : key u % (c + 1) = (e0 u).val := by
      dsimp only [key]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hr2 : key v % (c + 1) = (e0 v).val := by
      dsimp only [key]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hev : (e0 u).val = (e0 v).val := by rw [← hr1, h, hr2]
    exact e0.injective (Fin.ext hev)
  have hkey_lt : ∀ u v : V, G.rank u < G.rank v → key u < key v := by
    intro u v hlt
    dsimp only [key]
    have h1 : (G.rank u + 1) * (c + 1) ≤ G.rank v * (c + 1) :=
      Nat.mul_le_mul_right (c + 1) hlt
    have h2 : (e0 u).val < c := (e0 u).isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  let K : Finset Nat := Finset.univ.image key
  have hKcard : K.card = c := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
  let ordK : Fin c ≃o K := K.orderIsoOfFin hKcard
  let toK : V ≃ K :=
    { toFun := fun u => ⟨key u, Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩
      invFun := fun k => Classical.choose (Finset.mem_image.mp k.2)
      left_inv := fun u => hkey_inj (Classical.choose_spec (Finset.mem_image.mp
        (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩))).2
      right_inv := fun k => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp k.2)).2 }
  let e : V ≃ Fin c := toK.trans ordK.toEquiv.symm
  have he_lt : ∀ u v : V, G.rank u < G.rank v → (e u).val < (e v).val := by
    intro u v hlt
    have hk : toK u < toK v := hkey_lt u v hlt
    exact ordK.symm.strictMono hk
  let enc : V ⊕ Bool → BPState c
    | .inl u => .node (e u)
    | .inr b => .sink b
  let dec : BPState c → V ⊕ Bool
    | .node i => .inl (e.symm i)
    | .sink b => .inr b
  have hdec_enc : ∀ s, dec (enc s) = s := by
    intro s; cases s with | inl u => simp [enc, dec] | inr b => rfl
  have henc_dec : ∀ s, enc (dec s) = s := by
    intro s; cases s with | node i => simp [enc, dec] | sink b => rfl
  let P : VertexNBP n :=
    { size := c
      start := enc G.start
      var := fun i => G.var (e.symm i)
      arc := fun a i w => G.arc a (e.symm i) (dec w) }
  have hA : P.IsAcyclic := by
    intro a i j harc
    have hlt := G.hrank a (e.symm i) (e.symm j) harc
    simpa [e] using he_lt (e.symm i) (e.symm j) hlt
  have hpaths : ∀ (x : Fin n → Bool) (d : Nat) (s : V ⊕ Bool),
      (match s with | .inr _ => True | .inl u => c - (e u).val ≤ d) →
      P.pbpPathsNat x (enc s) = G.pathsFrom x s := by
    intro x d
    induction d with
    | zero =>
      intro s hs
      cases s with
      | inr b => simp [enc, VertexNBP.pbpPathsNat_sink, NondetGraph.pathsFrom_inr]
      | inl u => have := (e u).isLt; omega
    | succ d ih =>
      intro s hs
      cases s with
      | inr b => simp [enc, VertexNBP.pbpPathsNat_sink, NondetGraph.pathsFrom_inr]
      | inl u =>
        dsimp only [enc]
        rw [P.pbpPathsNat_node hA x (e u), G.pathsFrom_inl x u]
        let eqS : (V ⊕ Bool) ≃ BPState c := ⟨enc, dec, hdec_enc, henc_dec⟩
        rw [← Equiv.sum_comp eqS]
        apply Finset.sum_congr rfl
        intro w _
        have harc_eq : P.arc (x (P.var (e u))) (e u) (eqS w) = G.arc (x (G.var u)) u w := by
          simp [P, eqS, hdec_enc]
        rw [harc_eq]
        by_cases harc : G.arc (x (G.var u)) u w = true
        · simp only [harc, ↓reduceIte]
          cases w with
          | inr b => exact ih (.inr b) trivial
          | inl v =>
            have hlt := he_lt u v (G.hrank (x (G.var u)) u v harc)
            exact ih (.inl v) (by omega)
        · simp [harc]
  refine ⟨P, rfl, hA, fun x => hpaths x c G.start (by
    cases G.start with | inr _ => trivial | inl u => omega)⟩

/-- Helper: `binNat` prefix value of the first `j` coordinates of `x : Fin n → Bool`. -/
def prefixBinNat {n : Nat} (x : Fin n → Bool) : (j : Nat) → j ≤ n → Nat
  | 0, _ => 0
  | j + 1, hj => 2 * prefixBinNat x j (by omega) + if x ⟨j, hj⟩ then 1 else 0

/-- `prefixBinNat x j hj < 2 ^ j`. -/
theorem prefixBinNat_lt {n : Nat} (x : Fin n → Bool) :
    ∀ (j : Nat) (hj : j ≤ n), prefixBinNat x j hj < 2 ^ j
  | 0, _ => by simp [prefixBinNat]
  | j + 1, hj => by
    have ih := prefixBinNat_lt x j (by omega)
    have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    simp only [prefixBinNat, h2]
    cases x ⟨j, hj⟩ <;> simp <;> omega

/-- `prefixBinNat x n le_rfl = binNat x`. -/
theorem prefixBinNat_eq_binNat : ∀ {n : Nat} (x : Fin n → Bool),
    prefixBinNat x n le_rfl = binNat x := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ m ih =>
    intro x
    have hshift : ∀ (j : Nat) (hj : j ≤ m),
        prefixBinNat x (j + 1) (Nat.succ_le_succ hj) =
        (if x 0 then 2 ^ j else 0) + prefixBinNat (fun i : Fin m => x i.succ) j hj := by
      intro j
      induction j with
      | zero =>
        intro _
        simp only [prefixBinNat, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.add_zero]
        have h0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
        rw [h0]
      | succ k ihk =>
        intro hk
        conv_lhs => unfold prefixBinNat
        conv_rhs => rw [prefixBinNat]
        rw [ihk (by omega)]
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        have hidx : (⟨k + 1, Nat.succ_le_succ hk⟩ : Fin (m + 1)) = (⟨k, hk⟩ : Fin m).succ := rfl
        rw [hidx, h2]
        cases x 0 <;> cases x (⟨k, hk⟩ : Fin m).succ <;> simp <;> ring
    rw [hshift m le_rfl, ih (fun i : Fin m => x i.succ)]
    rfl

/-- Exact arithmetic identity `∑_{j < r} 2 ^ j + 1 = 2 ^ r`. -/
theorem sum_two_pow_fin (r : Nat) : ∑ j : Fin r, 2 ^ j.val + 1 = 2 ^ r := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ']
    omega

/-- Exact arithmetic identity `∑_{j < r} 2 ^ (r - j) + 2 = 2 ^ (r + 1)`. -/
theorem sum_two_pow_sub_fin (r : Nat) : ∑ j : Fin r, 2 ^ (r - j.val) + 2 = 2 ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    have h2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ']; ring
    omega

/-- Vertex type for a full binary reading tree of depth `r` (`2^r - 1` states, Lemma 5.2 (1)). -/
abbrev ReadTree (r : Nat) : Type := Σ j : Fin r, Fin (2 ^ j.val)

/-- Vertex type for a `3 * r`-state bitwise equality checker on `r` pairs (Lemma 5.2 (2)). -/
abbrev EqCheck (r : Nat) : Type := Fin r × Fin 3

/-- Vertex type for an inverted binary verification tree of depth `r` (`2^{r+1} - 2` states,
Lemma 5.2 (3)). -/
abbrev InvTree (r : Nat) : Type := Σ j : Fin r, Fin (2 ^ (r - j.val))

/-- Exact cardinality of `ReadTree r`: `2^r - 1`. -/
theorem card_readTree (r : Nat) : Fintype.card (ReadTree r) = 2 ^ r - 1 := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; have := sum_two_pow_fin r; omega

/-- Exact cardinality of `EqCheck r`: `3 * r`. -/
theorem card_eqCheck (r : Nat) : Fintype.card (EqCheck r) = 3 * r := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]

/-- Exact cardinality of `InvTree r`: `2^(r + 1) - 2`. -/
theorem card_invTree (r : Nat) : Fintype.card (InvTree r) = 2 ^ (r + 1) - 2 := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; have := sum_two_pow_sub_fin r; omega

/-- Multi-exit rank-certified deterministic DAG builder on `Fin n → Bool` with exits in `α`,
supporting compositional `map`, `bind`, `guardOpt`, and `bindOpt` and compiling directly into
`Ajtai05BooleanBPCore.BoolBP n` and acyclic `VertexNBP n`. -/
structure DetProg (n : Nat) (α : Type) where
  -- Finite vertex type.
  V : Type
  -- Finiteness instance on `V`.
  fin : Fintype V
  -- Decidable equality on `V`.
  dec : DecidableEq V
  -- Start state (internal node `inl v` or exit value `inr a`).
  start : V ⊕ α
  -- Variable queried at each internal node.
  var : V → Fin n
  -- Transition on observed Boolean bit.
  next : V → Bool → V ⊕ α
  -- Strictly decreasing termination rank.
  rank : V → Nat
  -- Proof that internal transitions strictly decrease `rank`.
  hrank : ∀ (v : V) (a : Bool) (w : V), next v a = .inl w → rank w < rank v

attribute [instance] DetProg.fin DetProg.dec

/-- Upper bound `maxRank` on `P.rank + 1` in a `DetProg`. -/
def DetProg.maxRank {n : Nat} {α : Type} (P : DetProg n α) : Nat :=
  (Finset.univ.image P.rank).sup id + 1

/-- Fuel-bounded evaluation of a `DetProg n α` (`[Inhabited α]`). -/
def DetProg.evalAux {n : Nat} {α : Type} [Inhabited α] (P : DetProg n α) (x : Fin n → Bool)
    (k : Nat) (s : P.V ⊕ α) : α :=
  match s, k with
  | .inr a, _ => a
  | .inl _, 0 => default
  | .inl v, k + 1 => P.evalAux x k (P.next v (x (P.var v)))

/-- Exact state evaluation of a `DetProg n α`. -/
def DetProg.evalFrom {n : Nat} {α : Type} [Inhabited α] (P : DetProg n α) (x : Fin n → Bool)
    (s : P.V ⊕ α) : α := P.evalAux x P.maxRank s

/-- Exact output value of a `DetProg n α` on input `x`. -/
def DetProg.eval {n : Nat} {α : Type} [Inhabited α] (P : DetProg n α) (x : Fin n → Bool) : α :=
  P.evalFrom x P.start

/-- `DetProg.evalAux` at any exit state `.inr a` returns `a` for all fuel. -/
@[simp] theorem DetProg.evalAux_inr {n : Nat} {α : Type} [Inhabited α] (P : DetProg n α)
    (x : Fin n → Bool) (k : Nat) (a : α) : P.evalAux x k (.inr a) = a := by cases k <;> rfl

/-- Fuel-invariance of `DetProg.evalAux` once fuel exceeds `P.rank v`. -/
theorem DetProg.evalAux_eq_of_ge {n : Nat} {α : Type} [Inhabited α] (P : DetProg n α)
    (x : Fin n → Bool) :
    ∀ (r : Nat) (s : P.V ⊕ α) (k₁ k₂ : Nat),
      (match s with | .inr _ => True | .inl v => P.rank v ≤ r ∧ r + 1 ≤ k₁ ∧ r + 1 ≤ k₂) →
      P.evalAux x k₁ s = P.evalAux x k₂ s := by
  intro r; induction r with
  | zero =>
    intro s k₁ k₂ hk; cases s with
    | inr a => simp
    | inl v =>
      obtain ⟨k₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₁ ≠ 0)
      obtain ⟨k₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
      simp only [DetProg.evalAux]
      cases hnx : P.next v (x (P.var v)) with
      | inr a => simp
      | inl w => have := P.hrank v (x (P.var v)) w hnx; omega
  | succ r ih =>
    intro s k₁ k₂ hk; cases s with
    | inr a => simp
    | inl v =>
      obtain ⟨k₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₁ ≠ 0)
      obtain ⟨k₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
      simp only [DetProg.evalAux]
      cases hnx : P.next v (x (P.var v)) with
      | inr a => simp
      | inl w =>
        have := P.hrank v (x (P.var v)) w hnx
        exact ih (.inl w) k₁' k₂' ⟨by omega, by omega, by omega⟩

/-- Evaluation of `DetProg` at an exit state `.inr a`. -/
@[simp] theorem DetProg.evalFrom_inr {n : Nat} {α : Type} [Inhabited α] (P : DetProg n α)
    (x : Fin n → Bool) (a : α) : P.evalFrom x (.inr a) = a := rfl

/-- One-step evaluation equation of `DetProg` at any internal vertex `v`. -/
theorem DetProg.evalFrom_inl {n : Nat} {α : Type} [Inhabited α] (P : DetProg n α)
    (x : Fin n → Bool) (v : P.V) :
    P.evalFrom x (.inl v) = P.evalFrom x (P.next v (x (P.var v))) := by
  have hvle : P.rank v ≤ (Finset.univ.image P.rank).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
  unfold DetProg.evalFrom DetProg.maxRank
  simp only [DetProg.evalAux]
  cases hnx : P.next v (x (P.var v)) with
  | inr a => simp
  | inl w =>
    have hlt := P.hrank v (x (P.var v)) w hnx
    exact P.evalAux_eq_of_ge x (P.rank w) (.inl w)
      ((Finset.univ.image P.rank).sup id) ((Finset.univ.image P.rank).sup id + 1)
      ⟨le_rfl, by omega, by omega⟩

/-- Compiles any `DetProg n Bool` (`0 < n`) into a live `Ajtai05BooleanBPCore.BoolBP n` with
exact `nonSinkCount = Fintype.card P.V` and exact evaluation equivalence. -/
theorem DetProg.exists_boolBP {n : Nat} (P : DetProg n Bool) (hn : 0 < n) :
    ∃ B : BoolBP n, nonSinkCount B = Fintype.card P.V ∧
      ∀ x : Fin n → Bool, B.eval x = P.eval x := by
  let c := Fintype.card P.V
  let e : P.V ≃ Fin c := Fintype.equivFin P.V
  let enc : P.V ⊕ Bool → Fin (c + 2)
    | .inl v => ⟨(e v).val, by have := (e v).isLt; omega⟩
    | .inr false => ⟨c, by omega⟩
    | .inr true => ⟨c + 1, by omega⟩
  let isSinkFn : Fin (c + 2) → Bool := fun s => decide (c ≤ s.val)
  let varFn : Fin (c + 2) → Fin n := fun s =>
    if h : s.val < c then P.var (e.symm ⟨s.val, h⟩) else ⟨0, hn⟩
  let nextFn : Fin (c + 2) → Bool → Fin (c + 2) := fun s a =>
    if h : s.val < c then enc (P.next (e.symm ⟨s.val, h⟩) a) else s
  let outFn : Fin (c + 2) → Bool := fun s => decide (s.val = c + 1)
  have hstep_sim : ∀ (x : Fin n → Bool) (k : Nat) (s : P.V ⊕ Bool),
      (match s with | .inr _ => 0 | .inl v => P.rank v + 1) ≤ k →
      stepFrom isSinkFn varFn nextFn x (enc s) k = enc (.inr (P.evalFrom x s)) := by
    intro x k; induction k with
    | zero =>
      intro s hs; cases s with | inr b => simp [stepFrom] | inl v => simp at hs
    | succ k ih =>
      intro s hs; cases s with
      | inr b =>
        have hsk : isSinkFn (enc (.inr b)) = true := by cases b <;> simp [isSinkFn, enc]
        rw [stepFrom_sink isSinkFn varFn nextFn x hsk (k + 1), DetProg.evalFrom_inr]
      | inl v =>
        rw [stepFrom_shift isSinkFn varFn nextFn x k (enc (.inl v))]
        have hlt : (enc (.inl v)).val < c := (e v).isLt
        have hnotS : isSinkFn (enc (.inl v)) = false := by
          simp only [isSinkFn, decide_eq_false_iff_not]; omega
        have hvar_eq : varFn (enc (.inl v)) = P.var v := by
          dsimp only [varFn]; simp only [hlt, ↓reduceDIte]
          have heq : (⟨(enc (.inl v)).val, hlt⟩ : Fin c) = e v := Fin.ext rfl
          rw [heq, e.symm_apply_apply]
        have hnext_eq : nextFn (enc (.inl v)) (x (P.var v)) = enc (P.next v (x (P.var v))) := by
          dsimp only [nextFn]; simp only [hlt, ↓reduceDIte]
          have heq : (⟨(enc (.inl v)).val, hlt⟩ : Fin c) = e v := Fin.ext rfl
          rw [heq, e.symm_apply_apply]
        simp only [hnotS, Bool.false_eq_true, ↓reduceIte, hvar_eq, hnext_eq]
        rw [P.evalFrom_inl x v]
        apply ih
        cases hnx : P.next v (x (P.var v)) with
        | inr _ => exact Nat.zero_le _
        | inl w => have := P.hrank v (x (P.var v)) w hnx; dsimp only at hs ⊢; omega
  have hbound : (match P.start with | .inr _ => 0 | .inl v => P.rank v + 1) ≤ P.maxRank := by
    cases hst : P.start with
    | inr _ => exact Nat.zero_le _
    | inl v =>
      have hle : P.rank v ≤ (Finset.univ.image P.rank).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
      dsimp only; unfold DetProg.maxRank; omega
  let B : BoolBP n :=
    { size := c + 2, size_pos := by omega, length := P.maxRank, start := enc P.start
      isSink := isSinkFn, var := varFn, next := nextFn, out := outFn
      halts := fun x => by
        rw [hstep_sim x P.maxRank P.start hbound]
        cases P.evalFrom x P.start <;> simp [isSinkFn, enc] }
  refine ⟨B, ?_, fun x => ?_⟩
  · unfold nonSinkCount; dsimp only [B, isSinkFn]; simp only [decide_eq_false_iff_not, not_le]
    let emb : Fin c ↪ Fin (c + 2) :=
      ⟨fun i => ⟨i.val, by have := i.isLt; omega⟩,
        fun a b h => Fin.ext (congrArg (fun x : Fin (c + 2) => x.val) h)⟩
    have heq : (Finset.univ.filter fun s : Fin (c + 2) => s.val < c) = Finset.univ.map emb := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      exact ⟨fun h => ⟨⟨s.val, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · change outFn (stepFrom isSinkFn varFn nextFn x (enc P.start) P.maxRank) = P.evalFrom x P.start
    rw [hstep_sim x P.maxRank P.start hbound]; cases P.evalFrom x P.start <;> simp [outFn, enc]

/-- Convert any `DetProg n Bool` directly into a `NondetGraph n P.V` with unique accepting path. -/
def DetProg.toNondetGraph {n : Nat} (P : DetProg n Bool) : NondetGraph n P.V where
  start := P.start
  var := P.var
  arc := fun a u w => decide (P.next u a = w)
  rank := fun u => (Finset.univ.image P.rank).sup id - P.rank u
  hrank := fun a u v h => by
    have hlt := P.hrank u a v (decide_eq_true_eq.mp h)
    have hle : P.rank u ≤ (Finset.univ.image P.rank).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
    omega

/-- `DetProg.toNondetGraph` has `1` accepting path when `P.evalFrom = true` and `0` otherwise. -/
theorem DetProg.toNondetGraph_pathsFrom {n : Nat} (P : DetProg n Bool) (x : Fin n → Bool) :
    ∀ (k : Nat) (s : P.V ⊕ Bool),
      (match s with | .inr _ => 0 | .inl v => P.rank v + 1) ≤ k →
      P.toNondetGraph.pathsFrom x s = if P.evalFrom x s then 1 else 0 := by
  intro k; induction k with
  | zero => intro s hs; cases s with | inr b => rfl | inl v => simp at hs
  | succ k ih =>
    intro s hs; cases s with
    | inr b => rfl
    | inl u =>
      rw [NondetGraph.pathsFrom_inl, P.evalFrom_inl x u]
      have hsingle : (∑ w : P.V ⊕ Bool,
          if P.toNondetGraph.arc (x (P.toNondetGraph.var u)) u w then
            P.toNondetGraph.pathsFrom x w else 0) =
          P.toNondetGraph.pathsFrom x (P.next u (x (P.var u))) := by
        rw [Finset.sum_eq_single (P.next u (x (P.var u)))]
        · simp [DetProg.toNondetGraph]
        · intro w _ hne; simp [DetProg.toNondetGraph, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsingle]; apply ih
      cases hnx : P.next u (x (P.var u)) with
      | inr _ => exact Nat.zero_le _
      | inl w => have := P.hrank u (x (P.var u)) w hnx; dsimp only at hs ⊢; omega

/-- Compiles any `DetProg n Bool` into an acyclic unique-accepting-path `VertexNBP n`. -/
theorem DetProg.exists_acyclic_vertexNBP {n : Nat} (P : DetProg n Bool) :
    ∃ Q : VertexNBP n, Q.size = Fintype.card P.V ∧ Q.IsAcyclic ∧
      ∀ x : Fin n → Bool, Q.pbpPathsNat x Q.start = if P.eval x then 1 else 0 := by
  obtain ⟨Q, hsz, hA, hpaths⟩ := P.toNondetGraph.exists_acyclic_vertexNBP
  refine ⟨Q, hsz, hA, fun x => (hpaths x).trans ?_⟩
  exact P.toNondetGraph_pathsFrom x P.maxRank P.start (by
    cases hst : P.start with
    | inr _ => exact Nat.zero_le _
    | inl v =>
      have hle : P.rank v ≤ (Finset.univ.image P.rank).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
      dsimp only; unfold DetProg.maxRank; omega)

/-- Zero-state constant `DetProg n α` outputting `a`. -/
def DetProg.pure {n : Nat} {α : Type} (a : α) : DetProg n α where
  V := Empty
  fin := inferInstance
  dec := inferInstance
  start := .inr a
  var := fun e => Empty.elim e
  next := fun e _ => Empty.elim e
  rank := fun e => Empty.elim e
  hrank := fun e _ _ _ => Empty.elim e

/-- Exact cardinality (`0`) of `DetProg.pure`. -/
@[simp] theorem DetProg.card_pure {n : Nat} {α : Type} (a : α) :
    Fintype.card (DetProg.pure (n := n) a).V = 0 := Fintype.card_empty

/-- Exact evaluation of `DetProg.pure`. -/
@[simp] theorem DetProg.eval_pure {n : Nat} {α : Type} [Inhabited α] (a : α) (x : Fin n → Bool) :
    (DetProg.pure (n := n) a).eval x = a := rfl

/-- Single-state `DetProg n Bool` querying variable `i`. -/
def DetProg.queryBit {n : Nat} (i : Fin n) : DetProg n Bool where
  V := Unit
  fin := inferInstance
  dec := inferInstance
  start := .inl ()
  var := fun _ => i
  next := fun _ a => .inr a
  rank := fun _ => 0
  hrank := fun _ _ _ h => by simp at h

/-- Exact cardinality (`1`) of `DetProg.queryBit`. -/
@[simp] theorem DetProg.card_queryBit {n : Nat} (i : Fin n) :
    Fintype.card (DetProg.queryBit i).V = 1 := Fintype.card_unit

/-- Exact evaluation of `DetProg.queryBit`. -/
@[simp] theorem DetProg.eval_queryBit {n : Nat} (i : Fin n) (x : Fin n → Bool) :
    (DetProg.queryBit i).eval x = x i :=
  ((DetProg.queryBit i).evalFrom_inl x ()).trans rfl

/-- Zero-cost exit relabeling `DetProg.map`. -/
def DetProg.map {n : Nat} {α β : Type} (P : DetProg n α) (f : α → β) : DetProg n β where
  V := P.V
  fin := P.fin
  dec := P.dec
  start := P.start.map id f
  var := P.var
  next := fun v a => (P.next v a).map id f
  rank := P.rank
  hrank := fun v a w hw => by
    cases hnx : P.next v a with
    | inr b => simp [hnx] at hw
    | inl w' =>
      simp only [hnx, Sum.map_inl, id_eq, Sum.inl.injEq] at hw; subst hw; exact P.hrank v a w' hnx

/-- Exact cardinality invariance of `DetProg.map`. -/
@[simp] theorem DetProg.card_map {n : Nat} {α β : Type} (P : DetProg n α) (f : α → β) :
    Fintype.card (P.map f).V = Fintype.card P.V := rfl

/-- Exact evaluation equation of `DetProg.map`. -/
@[simp] theorem DetProg.eval_map {n : Nat} {α β : Type} [Inhabited α] [Inhabited β]
    (P : DetProg n α) (f : α → β) (x : Fin n → Bool) :
    (P.map f).eval x = f (P.eval x) := by
  let Q := P.map f
  have hstep : ∀ (r : Nat) (s : P.V ⊕ α),
      (match s with | .inr _ => True | .inl v => P.rank v < r) →
      Q.evalFrom x (s.map id f) = f (P.evalFrom x s) := by
    intro r; induction r with
    | zero => intro s hs; cases s with | inr a => rfl | inl v => simp at hs
    | succ r ih =>
      intro s hs; cases s with
      | inr a => rfl
      | inl v =>
        have hstep1 := Q.evalFrom_inl x v
        change Q.evalFrom x (.inl v) = f (P.evalFrom x (.inl v))
        rw [hstep1, P.evalFrom_inl]
        change Q.evalFrom x ((P.next v (x (P.var v))).map id f) = _
        apply ih
        cases hnx : P.next v (x (P.var v)) with
        | inr _ => trivial
        | inl w => have := P.hrank v (x (P.var v)) w hnx; omega
  exact hstep P.maxRank P.start (by
    cases hst : P.start with
    | inr _ => trivial
    | inl v =>
      have : P.rank v ≤ (Finset.univ.image P.rank).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
      unfold DetProg.maxRank; omega)

/-- Sequential composition `DetProg.bind` connecting each exit `a : α` of `P` to `K a`. -/
noncomputable def DetProg.bind {n : Nat} {α β : Type} [Fintype α] [DecidableEq α]
    (P : DetProg n α) (K : α → DetProg n β) : DetProg n β :=
  letI : DecidableEq (P.V ⊕ Σ a : α, (K a).V) := Classical.decEq _
  let maxK : Nat := (Finset.univ.image fun a : α => (K a).maxRank).sup id
  { V := P.V ⊕ Σ a : α, (K a).V
    fin := inferInstance
    dec := inferInstance
    start := match P.start with
      | .inl v => .inl (.inl v)
      | .inr a => (K a).start.map (fun w => .inr ⟨a, w⟩) id
    var := fun
      | .inl v => P.var v
      | .inr ⟨a, w⟩ => (K a).var w
    next := fun s b =>
      match s with
      | .inl v => match P.next v b with
        | .inl v' => .inl (.inl v')
        | .inr a => (K a).start.map (fun w => .inr ⟨a, w⟩) id
      | .inr ⟨a, w⟩ => ((K a).next w b).map (fun w' => .inr ⟨a, w'⟩) id
    rank := fun
      | .inl v => P.rank v + maxK + 1
      | .inr ⟨a, w⟩ => (K a).rank w
    hrank := fun s b t ht => by
      cases s with
      | inl v =>
        dsimp only at ht
        cases hnx : P.next v b with
        | inl v' =>
          simp only [hnx, Sum.inl.injEq] at ht; subst ht
          have := P.hrank v b v' hnx; dsimp only; omega
        | inr a =>
          simp only [hnx] at ht
          cases hst : (K a).start with
          | inr _ => simp [hst] at ht
          | inl w =>
            simp only [hst, Sum.map_inl, Sum.inl.injEq] at ht; subst ht
            have h1 : (K a).rank w ≤ (Finset.univ.image (K a).rank).sup id :=
              Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩)
            have h2 : (K a).maxRank ≤ maxK :=
              Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
            dsimp only; unfold DetProg.maxRank at h2; omega
      | inr aw =>
        rcases aw with ⟨a, w⟩; dsimp only at ht
        cases hnx : (K a).next w b with
        | inr _ => simp [hnx] at ht
        | inl w' =>
          simp only [hnx, Sum.map_inl, Sum.inl.injEq] at ht; subst ht
          exact (K a).hrank w b w' hnx }

/-- Exact cardinality formula for `DetProg.bind`. -/
theorem DetProg.card_bind {n : Nat} {α β : Type} [Fintype α] [DecidableEq α]
    (P : DetProg n α) (K : α → DetProg n β) :
    Fintype.card (P.bind K).V = Fintype.card P.V + ∑ a : α, Fintype.card (K a).V := by
  change Fintype.card (P.V ⊕ Σ a : α, (K a).V) = _
  rw [Fintype.card_sum, Fintype.card_sigma]

/-- Exact semantic evaluation formula for `DetProg.bind`. -/
@[simp] theorem DetProg.eval_bind {n : Nat} {α β : Type} [Fintype α] [DecidableEq α]
    [Inhabited α] [Inhabited β] (P : DetProg n α) (K : α → DetProg n β) (x : Fin n → Bool) :
    (P.bind K).eval x = (K (P.eval x)).eval x := by
  let Q := P.bind K
  have hK : ∀ (a : α) (r : Nat) (s : (K a).V ⊕ β),
      (match s with | .inr _ => True | .inl w => (K a).rank w < r) →
      Q.evalFrom x (s.map (fun w => .inr ⟨a, w⟩) id) = (K a).evalFrom x s := by
    intro a r; induction r with
    | zero => intro s hs; cases s with | inr b => rfl | inl w => simp at hs
    | succ r ih =>
      intro s hs; cases s with
      | inr b => rfl
      | inl w =>
        have hstep1 := Q.evalFrom_inl x (Sum.inr ⟨a, w⟩ : Q.V)
        change Q.evalFrom x (.inl (Sum.inr ⟨a, w⟩ : Q.V)) = (K a).evalFrom x (.inl w)
        rw [hstep1, (K a).evalFrom_inl]
        change Q.evalFrom x (((K a).next w (x ((K a).var w))).map _ id) = _
        apply ih
        cases hnx : (K a).next w (x ((K a).var w)) with
        | inr _ => trivial
        | inl w' => have := (K a).hrank w (x ((K a).var w)) w' hnx; omega
  have hKstart : ∀ a : α, Q.evalFrom x ((K a).start.map (fun w => .inr ⟨a, w⟩) id) = (K a).eval x :=
    fun a => hK a (K a).maxRank (K a).start (by
      cases hst : (K a).start with
      | inr _ => trivial
      | inl w =>
        have : (K a).rank w ≤ (Finset.univ.image (K a).rank).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩)
        unfold DetProg.maxRank; omega)
  have hP : ∀ (r : Nat) (s : P.V ⊕ α),
      (match s with | .inr _ => True | .inl v => P.rank v < r) →
      Q.evalFrom x (match s with | .inl v => .inl (.inl v) | .inr a => (K a).start.map (fun w => .inr ⟨a, w⟩) id) =
        (K (P.evalFrom x s)).eval x := by
    intro r; induction r with
    | zero => intro s hs; cases s with | inr a => exact hKstart a | inl v => simp at hs
    | succ r ih =>
      intro s hs; cases s with
      | inr a => exact hKstart a
      | inl v =>
        have hstep1 := Q.evalFrom_inl x (Sum.inl v : Q.V)
        change Q.evalFrom x (.inl (Sum.inl v : Q.V)) = _
        rw [hstep1, P.evalFrom_inl]
        change Q.evalFrom x (match P.next v (x (P.var v)) with
          | .inl v' => .inl (.inl v') | .inr a => (K a).start.map (fun w => .inr ⟨a, w⟩) id) = _
        apply ih
        cases hnx : P.next v (x (P.var v)) with
        | inr _ => trivial
        | inl v' => have := P.hrank v (x (P.var v)) v' hnx; omega
  exact hP P.maxRank P.start (by
    cases hst : P.start with
    | inr _ => trivial
    | inl v =>
      have : P.rank v ≤ (Finset.univ.image P.rank).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
      unfold DetProg.maxRank; omega)

/-- Short-circuiting Boolean guard `DetProg.guardOpt`: runs `K` only when `P` outputs `true`. -/
noncomputable def DetProg.guardOpt {n : Nat} {α : Type} (P : DetProg n Bool) (K : DetProg n α) :
    DetProg n (Option α) :=
  P.bind fun b => if b then K.map some else DetProg.pure none

/-- Exact cardinality of `DetProg.guardOpt`: `card P.V + card K.V`. -/
theorem DetProg.card_guardOpt {n : Nat} {α : Type} (P : DetProg n Bool) (K : DetProg n α) :
    Fintype.card (P.guardOpt K).V = Fintype.card P.V + Fintype.card K.V := by
  unfold DetProg.guardOpt; rw [DetProg.card_bind, Fintype.sum_bool]; simp

/-- Exact evaluation of `DetProg.guardOpt`. -/
@[simp] theorem DetProg.eval_guardOpt {n : Nat} {α : Type} [Inhabited α]
    (P : DetProg n Bool) (K : DetProg n α) (x : Fin n → Bool) :
    (P.guardOpt K).eval x = if P.eval x then some (K.eval x) else none := by
  unfold DetProg.guardOpt; rw [DetProg.eval_bind]; cases P.eval x <;> simp

/-- Short-circuiting `Option` bind `DetProg.bindOpt`: `none` exits immediately at zero state cost. -/
noncomputable def DetProg.bindOpt {n : Nat} {α β : Type} [Fintype α] [DecidableEq α]
    (P : DetProg n (Option α)) (K : α → DetProg n (Option β)) : DetProg n (Option β) :=
  P.bind fun o => match o with | none => DetProg.pure none | some a => K a

/-- Exact cardinality of `DetProg.bindOpt`: `card P.V + ∑ a, card (K a).V`. -/
theorem DetProg.card_bindOpt {n : Nat} {α β : Type} [Fintype α] [DecidableEq α]
    (P : DetProg n (Option α)) (K : α → DetProg n (Option β)) :
    Fintype.card (P.bindOpt K).V = Fintype.card P.V + ∑ a : α, Fintype.card (K a).V := by
  unfold DetProg.bindOpt; rw [DetProg.card_bind, Fintype.sum_option]; simp

/-- Exact evaluation of `DetProg.bindOpt`. -/
@[simp] theorem DetProg.eval_bindOpt {n : Nat} {α β : Type} [Fintype α] [DecidableEq α]
    (P : DetProg n (Option α)) (K : α → DetProg n (Option β)) (x : Fin n → Bool) :
    (P.bindOpt K).eval x = (P.eval x).bind (fun a => (K a).eval x) := by
  unfold DetProg.bindOpt; rw [DetProg.eval_bind]; cases P.eval x <;> rfl

/-- Atomic `ReadTree` `DetProg` (`2^r - 1` states, valid for all `r : Nat` including `r = 0`). -/
noncomputable def DetProg.readTree {n : Nat} (r : Nat) (vars : Fin r → Fin n) :
    DetProg n (Fin (2 ^ r)) :=
  letI : DecidableEq (ReadTree r) := Classical.decEq _
  { V := ReadTree r
    fin := inferInstance
    dec := inferInstance
    start := if hr : 0 < r then .inl ⟨⟨0, hr⟩, ⟨0, by positivity⟩⟩ else .inr ⟨0, Nat.two_pow_pos r⟩
    var := fun s => vars s.1
    next := fun s a =>
      let nv := 2 * s.2.val + if a then 1 else 0
      if h : s.1.val + 1 < r then
        .inl ⟨⟨s.1.val + 1, h⟩, ⟨nv, by
          have hlt := s.2.isLt; have _h2 : 2 ^ (s.1.val + 1) = 2 * 2 ^ s.1.val := by rw [pow_succ']
          have ha : (if a = true then 1 else 0) ≤ 1 := by cases a <;> decide
          dsimp only [nv]; omega⟩⟩
      else .inr ⟨nv, by
        have hlt := s.2.isLt; have hj : s.1.val + 1 = r := by have := s.1.isLt; omega
        have _h2 : 2 ^ r = 2 * 2 ^ s.1.val := by
          calc 2 ^ r = 2 ^ (s.1.val + 1) := congrArg (2 ^ ·) hj.symm
            _ = 2 * 2 ^ s.1.val := by rw [pow_succ']
        have ha : (if a = true then 1 else 0) ≤ 1 := by cases a <;> decide
        dsimp only [nv]; omega⟩
    rank := fun s => r - s.1.val
    hrank := fun s a w hw => by
      dsimp only at hw
      by_cases h : s.1.val + 1 < r
      · simp only [h, ↓reduceDIte, Sum.inl.injEq] at hw; subst hw; have := s.1.isLt; simp; omega
      · simp [h] at hw }

/-- Exact cardinality (`2^r - 1`) of `DetProg.readTree`. -/
@[simp] theorem DetProg.card_readTree {n : Nat} (r : Nat) (vars : Fin r → Fin n) :
    Fintype.card (DetProg.readTree r vars).V = 2 ^ r - 1 :=
  _root_.PNP.BGMS16ISAConstructionsAndBoundsCore.card_readTree r

/-- Exact evaluation of `DetProg.readTree`. -/
@[simp] theorem DetProg.eval_readTree {n : Nat} (r : Nat) (vars : Fin r → Fin n) (x : Fin n → Bool) :
    haveI : Inhabited (Fin (2 ^ r)) := ⟨⟨0, Nat.two_pow_pos r⟩⟩
    (DetProg.readTree r vars).eval x = ⟨binNat (fun j => x (vars j)), binNat_lt _⟩ := by
  let _ : Inhabited (Fin (2 ^ r)) := ⟨⟨0, Nat.two_pow_pos r⟩⟩
  by_cases hr : 0 < r
  · let P := DetProg.readTree r vars
    let xv : Fin r → Bool := fun j => x (vars j)
    have hstep : ∀ (d : Nat) (j : Fin r), r - j.val ≤ d →
        P.evalFrom x (.inl (⟨j, ⟨prefixBinNat xv j.val (le_of_lt j.isLt), prefixBinNat_lt xv j.val _⟩⟩ : P.V)) =
          ⟨binNat xv, binNat_lt xv⟩ := by
      intro d; induction d with
      | zero => intro j hj; have := j.isLt; omega
      | succ d ih =>
        intro j hj
        have h1step := P.evalFrom_inl x
          (⟨j, ⟨prefixBinNat xv j.val (le_of_lt j.isLt), prefixBinNat_lt xv j.val _⟩⟩ : P.V)
        rw [h1step]
        dsimp only [P, DetProg.readTree]
        by_cases hlt : j.val + 1 < r
        · simp only [hlt, ↓reduceDIte]
          exact ih ⟨j.val + 1, hlt⟩ (by dsimp only; omega)
        · simp only [hlt, ↓reduceDIte]
          apply Fin.ext
          have hjr : j.val + 1 = r := by have := j.isLt; omega
          have h1 : 2 * prefixBinNat xv j.val (le_of_lt j.isLt) + (if xv j then 1 else 0) =
              prefixBinNat xv (j.val + 1) (by omega) := rfl
          change 2 * prefixBinNat xv j.val (le_of_lt j.isLt) + (if xv j then 1 else 0) = binNat xv
          rw [h1]
          have h2 : ∀ (m : Nat) (hm : m ≤ r), m = r → prefixBinNat xv m hm = prefixBinNat xv r le_rfl := by
            intro m hm heq; subst heq; rfl
          rw [h2 (j.val + 1) (by omega) hjr, prefixBinNat_eq_binNat]
    change P.evalFrom x (if hr : 0 < r then .inl (⟨⟨0, hr⟩, ⟨0, by positivity⟩⟩ : P.V) else _) = _
    simp only [hr, ↓reduceDIte]
    exact hstep r ⟨0, hr⟩ (by omega)
  · have hr0 : r = 0 := by omega
    subst hr0; apply Fin.ext; rfl

/-- Atomic `EqCheck` `DetProg` (`3 * r` states, valid for all `r : Nat` including `r = 0`). -/
def DetProg.eqCheck {n : Nat} (r : Nat) (v y : Fin r → Fin n) : DetProg n Bool where
  V := EqCheck r
  fin := inferInstance
  dec := inferInstance
  start := if hr : 0 < r then .inl (⟨0, hr⟩, 0) else .inr true
  var := fun s => if s.2.val = 0 then v s.1 else y s.1
  next := fun s a =>
    match s.2.val with
    | 0 => if a then .inl (s.1, 2) else .inl (s.1, 1)
    | 1 => if a then .inr false else
        if h : s.1.val + 1 < r then .inl (⟨s.1.val + 1, h⟩, 0) else .inr true
    | _ => if a then
        (if h : s.1.val + 1 < r then .inl (⟨s.1.val + 1, h⟩, 0) else .inr true)
        else .inr false
  rank := fun s => 2 * (r - s.1.val) + if s.2.val = 0 then 1 else 0
  hrank := fun s a w hw => by
    have hlt := s.1.isLt; rcases s with ⟨j, c⟩
    fin_cases c
    · cases a <;> simp at hw <;> subst hw <;> simp
    · cases a
      · simp only [Bool.false_eq_true, ↓reduceIte] at hw
        by_cases h : j.val + 1 < r
        · simp only [h, ↓reduceDIte, Sum.inl.injEq] at hw; subst hw; simp; omega
        · simp [h] at hw
      · simp at hw
    · cases a
      · simp at hw
      · simp only [↓reduceIte] at hw
        by_cases h : j.val + 1 < r
        · simp only [h, ↓reduceDIte, Sum.inl.injEq] at hw; subst hw; simp; omega
        · simp [h] at hw

/-- Exact cardinality (`3 * r`) of `DetProg.eqCheck`. -/
@[simp] theorem DetProg.card_eqCheck {n : Nat} (r : Nat) (v y : Fin r → Fin n) :
    Fintype.card (DetProg.eqCheck r v y).V = 3 * r :=
  _root_.PNP.BGMS16ISAConstructionsAndBoundsCore.card_eqCheck r

/-- Exact evaluation of `DetProg.eqCheck`. -/
@[simp] theorem DetProg.eval_eqCheck {n : Nat} (r : Nat) (v y : Fin r → Fin n) (x : Fin n → Bool) :
    (DetProg.eqCheck r v y).eval x = decide (∀ j : Fin r, x (v j) = x (y j)) := by
  by_cases hr : 0 < r
  · let P := DetProg.eqCheck r v y
    have hstep : ∀ (d : Nat) (j : Fin r), r - j.val ≤ d →
        P.evalFrom x (.inl ((j, 0) : P.V)) = decide (∀ t : Fin r, j.val ≤ t.val → x (v t) = x (y t)) := by
      intro d; induction d with
      | zero => intro j hj; have := j.isLt; omega
      | succ d ih =>
        intro j hj
        have hcont : x (v j) = x (y j) →
            P.evalFrom x (if h : j.val + 1 < r then .inl ((⟨j.val + 1, h⟩, 0) : P.V) else .inr true) =
              decide (∀ t : Fin r, j.val ≤ t.val → x (v t) = x (y t)) := by
          intro hb
          by_cases hlt : j.val + 1 < r
          · simp only [hlt, ↓reduceDIte]
            rw [ih ⟨j.val + 1, hlt⟩ (by dsimp only; omega)]
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            constructor
            · intro hall t ht
              by_cases heq : t.val = j.val
              · have htj : t = j := Fin.ext heq; subst htj; exact hb
              · exact hall t (by omega)
            · intro hall t ht; exact hall t (by omega)
          · simp only [hlt, ↓reduceDIte, DetProg.evalFrom_inr]
            symm; rw [decide_eq_true_eq]
            intro t ht; have htj : t = j := Fin.ext (by have := t.isLt; omega); subst htj; exact hb
        rw [P.evalFrom_inl x ((j, 0) : P.V)]
        change P.evalFrom x (if x (v j) then .inl ((j, 2) : P.V) else .inl ((j, 1) : P.V)) = _
        cases hv : x (v j)
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [P.evalFrom_inl x ((j, 1) : P.V)]
          change P.evalFrom x (if x (y j) then .inr false else
            if h : j.val + 1 < r then .inl ((⟨j.val + 1, h⟩, 0) : P.V) else .inr true) = _
          cases hy : x (y j)
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hcont (by rw [hv, hy])
          · simp only [↓reduceIte, DetProg.evalFrom_inr]; symm; rw [decide_eq_false_iff_not]
            intro hall; have h := hall j le_rfl; rw [hv, hy] at h; exact Bool.noConfusion h
        · simp only [↓reduceIte]; rw [P.evalFrom_inl x ((j, 2) : P.V)]
          change P.evalFrom x (if x (y j) then
            (if h : j.val + 1 < r then .inl ((⟨j.val + 1, h⟩, 0) : P.V) else .inr true) else .inr false) = _
          cases hy : x (y j)
          · simp only [Bool.false_eq_true, ↓reduceIte, DetProg.evalFrom_inr]; symm; rw [decide_eq_false_iff_not]
            intro hall; have h := hall j le_rfl; rw [hv, hy] at h; exact Bool.noConfusion h
          · simp only [↓reduceIte]; exact hcont (by rw [hv, hy])
    change P.evalFrom x (if hr : 0 < r then .inl ((⟨0, hr⟩, 0) : P.V) else .inr true) = _
    simp only [hr, ↓reduceDIte]
    rw [hstep r ⟨0, hr⟩ (by omega)]
    congr 1; exact propext (by simp)
  · have hr0 : r = 0 := by omega
    subst hr0; rfl

/-- Every Boolean function `f : BoolFn n` (`0 < n`) is computed by a `BoolBP n` with
`nonSinkCount ≤ 2 ^ n`. -/
theorem exists_boolBP_computing {n : Nat} (hn : 0 < n) (f : BoolFn n) :
    ∃ B : BoolBP n, B.Computes f ∧ nonSinkCount B ≤ 2 ^ n := by
  let _ : Inhabited (Fin (2 ^ n)) := ⟨⟨0, Nat.two_pow_pos n⟩⟩
  let P := (DetProg.readTree n id).map (fun d => f (natToBits n d.val))
  obtain ⟨B, hcard, hev⟩ := P.exists_boolBP hn
  refine ⟨B, fun x => (hev x).trans (by
    dsimp only [P]; rw [DetProg.eval_map, DetProg.eval_readTree, natToBits_binNat]; rfl), ?_⟩
  rw [hcard]; dsimp only [P]; rw [DetProg.card_map, DetProg.card_readTree]; exact Nat.sub_le _ _

/-- Helper: lift a `B2Form n` into `B2Form (n + 1)` by shifting variable indices via `Fin.succ`. -/
def liftB2FormSucc {n : Nat} : B2Form n → B2Form (n + 1)
  | .const b => .const b
  | .var i => .var i.succ
  | .gate op l r => .gate op (liftB2FormSucc l) (liftB2FormSucc r)

/-- Semantic evaluation of `liftB2FormSucc`. -/
@[simp] theorem eval_liftB2FormSucc {n : Nat} (φ : B2Form n) (x : Fin (n + 1) → Bool) :
    (liftB2FormSucc φ).eval x = φ.eval (fun i => x i.succ) := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | gate _ _ _ ihl ihr => simp [liftB2FormSucc, B2Form.eval, ihl, ihr]

/-- Universal Shannon-tree `B2Form n` computing any `f : BoolFn n`. -/
def fullTreeB2Form : ∀ {n : Nat}, BoolFn n → B2Form n
  | 0, f => .const (f Fin.elim0)
  | n + 1, f =>
      let f0 : BoolFn n := fun y => f (Fin.cons false y)
      let f1 : BoolFn n := fun y => f (Fin.cons true y)
      .gate (· || ·) (.gate (fun a b => !a && b) (.var 0) (liftB2FormSucc (fullTreeB2Form f0)))
        (.gate (· && ·) (.var 0) (liftB2FormSucc (fullTreeB2Form f1)))

/-- `fullTreeB2Form f` computes `f` on every input `x`. -/
theorem fullTreeB2Form_eval : ∀ {n : Nat} (f : BoolFn n) (x : Fin n → Bool),
    (fullTreeB2Form f).eval x = f x
  | 0, f, x => by
    simp only [fullTreeB2Form, B2Form.eval]
    congr 1; funext i; exact Fin.elim0 i
  | n + 1, f, x => by
    unfold fullTreeB2Form
    simp only [B2Form.eval, eval_liftB2FormSucc]
    rw [fullTreeB2Form_eval, fullTreeB2Form_eval]
    have hcons : Fin.cons (x 0) (fun i : Fin n => x i.succ) = x := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    conv_rhs => rw [← hcons]
    cases x 0 <;> simp

/-- Every `f : BoolFn n` admits a `B2Form n` computing `f`. -/
theorem exists_b2Form_computing {n : Nat} (f : BoolFn n) : ∃ φ : B2Form n, φ.eval = f :=
  ⟨fullTreeB2Form f, funext (fullTreeB2Form_eval f)⟩

/-- Every `f : BoolFn n` admits an acyclic `VertexNBP n` computing `f` under both `NBP` and `⊕BP`. -/
theorem exists_acyclic_nbp_computing {n : Nat} (f : BoolFn n) :
    ∃ P : VertexNBP n, P.ComputesNBP f ∧ P.ComputesPBP f := by
  let _ : Inhabited (Fin (2 ^ n)) := ⟨⟨0, Nat.two_pow_pos n⟩⟩
  let D := (DetProg.readTree n id).map (fun d => f (natToBits n d.val))
  obtain ⟨P, _, hA, hpaths⟩ := D.exists_acyclic_vertexNBP
  refine ⟨P, VertexNBP.computesNBP_and_PBP_of_unique_path hA fun x => (hpaths x).trans ?_⟩
  dsimp only [D]; rw [DetProg.eval_map, DetProg.eval_readTree, natToBits_binNat]; rfl

/-- **Nondeterministic Branching Program size complexity measure `NBP(f)`.** -/
noncomputable def nbpMeasure : ComplexityMeasure where
  cost := fun {n} f => sInf {s : Nat | ∃ P : VertexNBP n, P.size ≤ s ∧ P.ComputesNBP f}

/-- **Acyclic Parity Branching Program size complexity measure `⊕BP(f)` (`[BGMS16-E1]`).** -/
noncomputable def pbpMeasure : ComplexityMeasure where
  cost := fun {n} f => sInf {s : Nat | ∃ P : VertexNBP n, P.size ≤ s ∧ P.ComputesPBP f}

/-- **`δ`-Limited Nondeterministic Branching Program size complexity measure `LNBP_δ(f)`.** -/
noncomputable def lnbpMeasure (δ : Nat) : ComplexityMeasure where
  cost := fun {n} f => sInf {s : Nat | ∃ B : BoolBP (n + δ), nonSinkCount B ≤ s ∧ ComputesLNBP B f}

/-- **Deterministic Branching Program size complexity measure `BP(f)` (over `Ajtai05.BoolBP`).** -/
noncomputable def bpMeasure : ComplexityMeasure where
  cost := fun {n} f => sInf {s : Nat | ∃ B : BoolBP n, nonSinkCount B ≤ s ∧ B.Computes f}

/-- **`δ`-Limited Nondeterministic Full-Basis Formula size complexity measure `LNBF_δ(f)`.** -/
noncomputable def lnbfMeasure (δ : Nat) : ComplexityMeasure where
  cost := fun {n} f => sInf {s : Nat | ∃ φ : B2Form (n + δ), φ.leafSize ≤ s ∧ ComputesLNBF φ f}

/-- **Full-Basis Binary Formula size complexity measure `BF(f)` (over `FMP82.B2Form`).** -/
noncomputable def bfMeasure : ComplexityMeasure where
  cost := fun {n} f => sInf {s : Nat | ∃ φ : B2Form n, φ.leafSize ≤ s ∧ φ.eval = f}

/-- Upper-bound helper for `nbpMeasure`. -/
theorem nbpMeasure_le {n : Nat} {f : BoolFn n} (P : VertexNBP n) (hP : P.ComputesNBP f) :
    nbpMeasure.cost f ≤ P.size := Nat.sInf_le ⟨P, le_rfl, hP⟩

/-- Upper-bound helper for `pbpMeasure`. -/
theorem pbpMeasure_le {n : Nat} {f : BoolFn n} (P : VertexNBP n) (hP : P.ComputesPBP f) :
    pbpMeasure.cost f ≤ P.size := Nat.sInf_le ⟨P, le_rfl, hP⟩

/-- Upper-bound helper for `lnbpMeasure`. -/
theorem lnbpMeasure_le {n δ : Nat} {f : BoolFn n} (B : BoolBP (n + δ)) (hB : ComputesLNBP B f) :
    (lnbpMeasure δ).cost f ≤ nonSinkCount B := Nat.sInf_le ⟨B, le_rfl, hB⟩

/-- Upper-bound helper for `bpMeasure`. -/
theorem bpMeasure_le {n : Nat} {f : BoolFn n} (B : BoolBP n) (hB : B.Computes f) :
    bpMeasure.cost f ≤ nonSinkCount B := Nat.sInf_le ⟨B, le_rfl, hB⟩

/-- Upper-bound helper for `lnbfMeasure`. -/
theorem lnbfMeasure_le {n δ : Nat} {f : BoolFn n} (φ : B2Form (n + δ)) (hφ : ComputesLNBF φ f) :
    (lnbfMeasure δ).cost f ≤ φ.leafSize := Nat.sInf_le ⟨φ, le_rfl, hφ⟩

/-- Upper-bound helper for `bfMeasure`. -/
theorem bfMeasure_le {n : Nat} {f : BoolFn n} (φ : B2Form n) (hφ : φ.eval = f) :
    bfMeasure.cost f ≤ φ.leafSize := Nat.sInf_le ⟨φ, le_rfl, hφ⟩

/-- Existence of a minimum-size witness realizing `nbpMeasure.cost f`. -/
theorem exists_min_nbp {n : Nat} (f : BoolFn n) :
    ∃ P : VertexNBP n, P.size ≤ nbpMeasure.cost f ∧ P.ComputesNBP f := by
  obtain ⟨P₀, hP₀, _⟩ := exists_acyclic_nbp_computing f
  have hne : {s : Nat | ∃ P : VertexNBP n, P.size ≤ s ∧ P.ComputesNBP f}.Nonempty :=
    ⟨P₀.size, P₀, le_rfl, hP₀⟩
  exact Nat.sInf_mem hne

/-- Existence of a minimum-size acyclic witness realizing `pbpMeasure.cost f`. -/
theorem exists_min_pbp {n : Nat} (f : BoolFn n) :
    ∃ P : VertexNBP n, P.size ≤ pbpMeasure.cost f ∧ P.ComputesPBP f := by
  obtain ⟨P₀, _, hP₀⟩ := exists_acyclic_nbp_computing f
  have hne : {s : Nat | ∃ P : VertexNBP n, P.size ≤ s ∧ P.ComputesPBP f}.Nonempty :=
    ⟨P₀.size, P₀, le_rfl, hP₀⟩
  exact Nat.sInf_mem hne

/-- Existence of a minimum-size witness realizing `(lnbpMeasure δ).cost f` when `0 < n + δ`. -/
theorem exists_min_lnbp {n δ : Nat} (hn : 0 < n + δ) (f : BoolFn n) :
    ∃ B : BoolBP (n + δ), nonSinkCount B ≤ (lnbpMeasure δ).cost f ∧ ComputesLNBP B f := by
  let g : BoolFn (n + δ) := fun z => f (fun i => z (Fin.castAdd δ i))
  obtain ⟨B₀, hB₀, _⟩ := exists_boolBP_computing hn g
  have hcomp : ComputesLNBP B₀ f := by
    intro x
    unfold existentialProj
    have hiff : (∃ b : Fin δ → Bool, B₀.eval (appendVec x b) = true) ↔ f x = true := by
      constructor
      · rintro ⟨b, hb⟩; rw [hB₀] at hb; simpa [g] using hb
      · intro hx; refine ⟨fun _ => false, ?_⟩; rw [hB₀]; simpa [g] using hx
    cases hfx : f x
    · simp only [hfx, Bool.false_eq_true, iff_false] at hiff; simp [hiff]
    · simp only [hfx, iff_true] at hiff; simp [hiff]
  have hne : {s : Nat | ∃ B : BoolBP (n + δ), nonSinkCount B ≤ s ∧ ComputesLNBP B f}.Nonempty :=
    ⟨nonSinkCount B₀, B₀, le_rfl, hcomp⟩
  exact Nat.sInf_mem hne

/-- Existence of a minimum-size witness realizing `bpMeasure.cost f` when `0 < n`. -/
theorem exists_min_bp {n : Nat} (hn : 0 < n) (f : BoolFn n) :
    ∃ B : BoolBP n, nonSinkCount B ≤ bpMeasure.cost f ∧ B.Computes f := by
  obtain ⟨B₀, hB₀, _⟩ := exists_boolBP_computing hn f
  have hne : {s : Nat | ∃ B : BoolBP n, nonSinkCount B ≤ s ∧ B.Computes f}.Nonempty :=
    ⟨nonSinkCount B₀, B₀, le_rfl, hB₀⟩
  exact Nat.sInf_mem hne

/-- Existence of a minimum-size witness realizing `(lnbfMeasure δ).cost f`. -/
theorem exists_min_lnbf {n δ : Nat} (f : BoolFn n) :
    ∃ φ : B2Form (n + δ), φ.leafSize ≤ (lnbfMeasure δ).cost f ∧ ComputesLNBF φ f := by
  let g : BoolFn (n + δ) := fun z => f (fun i => z (Fin.castAdd δ i))
  obtain ⟨φ₀, hφ₀⟩ := exists_b2Form_computing g
  have hcomp : ComputesLNBF φ₀ f := by
    intro x
    unfold existentialProj
    have hiff : (∃ b : Fin δ → Bool, φ₀.eval (appendVec x b) = true) ↔ f x = true := by
      constructor
      · rintro ⟨b, hb⟩; rw [hφ₀] at hb; simpa [g] using hb
      · intro hx; refine ⟨fun _ => false, ?_⟩; rw [hφ₀]; simpa [g] using hx
    cases hfx : f x
    · simp only [hfx, Bool.false_eq_true, iff_false] at hiff; simp [hiff]
    · simp only [hfx, iff_true] at hiff; simp [hiff]
  have hne : {s : Nat | ∃ φ : B2Form (n + δ), φ.leafSize ≤ s ∧ ComputesLNBF φ f}.Nonempty :=
    ⟨φ₀.leafSize, φ₀, le_rfl, hcomp⟩
  exact Nat.sInf_mem hne

/-- Existence of a minimum-size witness realizing `bfMeasure.cost f`. -/
theorem exists_min_bf {n : Nat} (f : BoolFn n) :
    ∃ φ : B2Form n, φ.leafSize ≤ bfMeasure.cost f ∧ φ.eval = f := by
  obtain ⟨φ₀, hφ₀⟩ := exists_b2Form_computing f
  have hne : {s : Nat | ∃ φ : B2Form n, φ.leafSize ≤ s ∧ φ.eval = f}.Nonempty :=
    ⟨φ₀.leafSize, φ₀, le_rfl, hφ₀⟩
  exact Nat.sInf_mem hne

/-- Exact identity `LNBP_0 = BP` on every Boolean function. -/
theorem lnbpMeasure_zero_eq_bpMeasure {n : Nat} (f : BoolFn n) :
    (lnbpMeasure 0).cost f = bpMeasure.cost f := by
  have heq : ∀ B : BoolBP n, ComputesLNBP (δ := 0) B f ↔ B.Computes f := by
    intro B
    constructor
    · intro h x
      have hx := h x
      unfold existentialProj at hx
      have hiff : (∃ b : Fin 0 → Bool, B.eval (appendVec x b) = true) ↔ B.eval x = true := by
        constructor
        · rintro ⟨b, hb⟩
          have happ : appendVec x b = x := by funext i; simp [appendVec]
          rwa [happ] at hb
        · intro hx'
          refine ⟨Fin.elim0, ?_⟩
          have happ : appendVec x Fin.elim0 = x := by funext i; simp [appendVec]
          rwa [happ]
      rw [← hx]; apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]; exact hiff.symm
    · intro h x
      unfold existentialProj
      have hiff : (∃ b : Fin 0 → Bool, B.eval (appendVec x b) = true) ↔ f x = true := by
        constructor
        · rintro ⟨b, hb⟩
          have happ : appendVec x b = x := by funext i; simp [appendVec]
          rw [happ, h x] at hb; exact hb
        · intro hx'
          refine ⟨Fin.elim0, ?_⟩
          have happ : appendVec x Fin.elim0 = x := by funext i; simp [appendVec]
          rw [happ, h x]; exact hx'
      cases hfx : f x
      · simp only [hfx, Bool.false_eq_true, iff_false] at hiff; simp [hiff]
      · simp only [hfx, iff_true] at hiff; simp [hiff]
  change sInf _ = sInf _
  congr 1; funext s; exact propext (by simp [heq])

/-- Exact identity `LNBF_0 = BF` on every Boolean function. -/
theorem lnbfMeasure_zero_eq_bfMeasure {n : Nat} (f : BoolFn n) :
    (lnbfMeasure 0).cost f = bfMeasure.cost f := by
  have heq : ∀ φ : B2Form n, ComputesLNBF (δ := 0) φ f ↔ φ.eval = f := by
    intro φ
    constructor
    · intro h; funext x
      have hx := h x; unfold existentialProj at hx
      have hiff : (∃ b : Fin 0 → Bool, φ.eval (appendVec x b) = true) ↔ φ.eval x = true := by
        constructor
        · rintro ⟨b, hb⟩
          have happ : appendVec x b = x := by funext i; simp [appendVec]
          rwa [happ] at hb
        · intro hx'; refine ⟨Fin.elim0, ?_⟩
          have happ : appendVec x Fin.elim0 = x := by funext i; simp [appendVec]
          rwa [happ]
      rw [← hx]; apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]; exact hiff.symm
    · intro h x; subst h; unfold existentialProj
      have hiff : (∃ b : Fin 0 → Bool, φ.eval (appendVec x b) = true) ↔ φ.eval x = true := by
        constructor
        · rintro ⟨b, hb⟩
          have happ : appendVec x b = x := by funext i; simp [appendVec]
          rwa [happ] at hb
        · intro hx'; refine ⟨Fin.elim0, ?_⟩
          have happ : appendVec x Fin.elim0 = x := by funext i; simp [appendVec]
          rwa [happ]
      cases hfx : φ.eval x
      · simp only [hfx, Bool.false_eq_true, iff_false] at hiff; simp [hiff]
      · simp only [hfx, iff_true] at hiff; simp [hiff]
  change sInf _ = sInf _
  congr 1; funext s; exact propext (by simp [heq])

/-- Direct live bridge: `bfMeasure.cost f = s` iff `FMP82.IsMinB2FormulaSize f s`. -/
theorem bfMeasure_eq_iff_isMinB2FormulaSize {n : Nat} (f : BoolFn n) (s : Nat) :
    bfMeasure.cost f = s ↔ IsMinB2FormulaSize f s := by
  constructor
  · intro heq
    obtain ⟨φ, hle, hφ⟩ := exists_min_bf f
    rw [heq] at hle
    refine ⟨⟨φ, hφ, hle⟩, fun ψ hψ => ?_⟩
    rw [← heq]; exact bfMeasure_le ψ hψ
  · rintro ⟨⟨φ, hφ, hle⟩, hmin⟩
    apply le_antisymm
    · exact le_trans (bfMeasure_le φ hφ) hle
    · obtain ⟨ψ, hψle, hψ⟩ := exists_min_bf f
      exact le_trans (hmin ψ hψ) hψle

/-! ## Section 2: Repaired Lemma 3.5 (Universal `3 · 2^{⌈n/2⌉}` Upper Bound, Even & Odd `n`) -/

/-- Binary value of a contiguous slice `x[start .. start + len - 1]`. -/
def sliceBinNat {n : Nat} (x : Fin n → Bool) (start len : Nat) (h : start + len ≤ n) : Nat :=
  binNat (fun i : Fin len => x ⟨start + i.val, by have := i.isLt; omega⟩)

/-- `sliceBinNat x start len h < 2 ^ len`. -/
theorem sliceBinNat_lt {n : Nat} (x : Fin n → Bool) (start len : Nat) (h : start + len ≤ n) :
    sliceBinNat x start len h < 2 ^ len := binNat_lt _

/-- Recurrence splitting the leading bit of `sliceBinNat`. -/
theorem sliceBinNat_succ {n : Nat} (x : Fin n → Bool) (start len : Nat) (h : start + (len + 1) ≤ n) :
    sliceBinNat x start (len + 1) h =
      (if x ⟨start, by omega⟩ then 2 ^ len else 0) + sliceBinNat x (start + 1) len (by omega) := by
  unfold sliceBinNat
  simp only [binNat]
  congr 2; funext i; congr 1; ext; dsimp only [Fin.val_succ]; omega

/-- Splits a contiguous `sliceBinNat` of length `a + b` into its `a` high bits and `b` low bits. -/
theorem sliceBinNat_split {n : Nat} (x : Fin n → Bool) (start a b : Nat) (h : start + (a + b) ≤ n) :
    sliceBinNat x start (a + b) h =
      sliceBinNat x start a (by omega) * 2 ^ b + sliceBinNat x (start + a) b (by omega) := by
  induction a generalizing start with
  | zero =>
    have h0 : sliceBinNat x start 0 (by omega) = 0 := rfl
    have heq : ∀ (s₁ s₂ L₁ L₂ : Nat) (h₁ : s₁ + L₁ ≤ n) (h₂ : s₂ + L₂ ≤ n),
        s₁ = s₂ → L₁ = L₂ → sliceBinNat x s₁ L₁ h₁ = sliceBinNat x s₂ L₂ h₂ := by
      intro s₁ s₂ L₁ L₂ h₁ h₂ hs hL; subst hs; subst hL; rfl
    conv_rhs => rw [h0, Nat.zero_mul, Nat.zero_add]
    exact heq start (start + 0) (0 + b) b _ _ (by omega) (by omega)
  | succ a iha =>
    have hcast : ∀ (L₁ L₂ : Nat) (h₁ : start + L₁ ≤ n) (h₂ : start + L₂ ≤ n),
        L₁ = L₂ → sliceBinNat x start L₁ h₁ = sliceBinNat x start L₂ h₂ := by
      intro L₁ L₂ h₁ h₂ hL; subst hL; rfl
    rw [hcast (a + 1 + b) (a + b + 1) h (by omega) (by omega), sliceBinNat_succ,
      iha (start + 1) (by omega), sliceBinNat_succ, Nat.add_mul, pow_add]
    have hbit : (if x ⟨start, by omega⟩ then 2 ^ a else 0) * 2 ^ b =
        if x ⟨start, by omega⟩ then 2 ^ a * 2 ^ b else 0 := by cases x ⟨start, by omega⟩ <;> simp
    have htail : sliceBinNat x (start + 1 + a) b (by omega) =
        sliceBinNat x (start + (a + 1)) b (by omega) := by
      have heq : ∀ (s₁ s₂ : Nat) (h₁ : s₁ + b ≤ n) (h₂ : s₂ + b ≤ n),
          s₁ = s₂ → sliceBinNat x s₁ b h₁ = sliceBinNat x s₂ b h₂ := by
        intro s₁ s₂ h₁ h₂ hs; subst hs; rfl
      exact heq _ _ _ _ (by omega)
    rw [hbit, htail]; ring

/-- Reusable `NondetGraph` deterministic traversal lemma for any embedded `ReadTree r` (`0 < r`). -/
theorem NondetGraph.pathsFrom_readTree {n r : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (G : NondetGraph n V) (emb : ReadTree r → V) (vars : Fin r → Fin n)
    (x : Fin n → Bool) (hr : 0 < r)
    (hvar : ∀ s : ReadTree r, G.var (emb s) = vars s.1)
    (harc_lt : ∀ (j : Fin r) (p : Fin (2 ^ j.val)) (a : Bool) (h : j.val + 1 < r) (w : V ⊕ Bool),
      G.arc a (emb ⟨j, p⟩) w = decide (w = .inl (emb ⟨⟨j.val + 1, h⟩, ⟨2 * p.val + (if a then 1 else 0), by
        have hlt := p.isLt; have _h2 : 2 ^ (j.val + 1) = 2 * 2 ^ j.val := by rw [pow_succ']
        have ha : (if a = true then 1 else 0) ≤ 1 := by cases a <;> decide
        dsimp only; omega⟩⟩))) :
    let xv : Fin r → Bool := fun j => x (vars j)
    let lastJ : Fin r := ⟨r - 1, by omega⟩
    let lastP : Fin (2 ^ lastJ.val) := ⟨prefixBinNat xv lastJ.val (by omega), prefixBinNat_lt xv _ _⟩
    G.pathsFrom x (.inl (emb ⟨⟨0, hr⟩, ⟨0, by positivity⟩⟩)) =
      G.pathsFrom x (.inl (emb ⟨lastJ, lastP⟩)) := by
  intro xv lastJ lastP
  have hstep : ∀ (d : Nat) (j : Fin r), r - 1 - j.val ≤ d →
      G.pathsFrom x (.inl (emb ⟨j, ⟨prefixBinNat xv j.val (le_of_lt j.isLt), prefixBinNat_lt xv j.val _⟩⟩)) =
        G.pathsFrom x (.inl (emb ⟨lastJ, lastP⟩)) := by
    intro d; induction d with
    | zero =>
      intro j hj
      have hjeq : j = lastJ := Fin.ext (by have := j.isLt; dsimp only [lastJ]; omega)
      subst hjeq; rfl
    | succ d ih =>
      intro j hj
      by_cases hlt : j.val + 1 < r
      · rw [G.pathsFrom_inl, hvar]
        let nxt : ReadTree r := ⟨⟨j.val + 1, hlt⟩,
          ⟨prefixBinNat xv (j.val + 1) (le_of_lt hlt), prefixBinNat_lt xv (j.val + 1) _⟩⟩
        rw [Finset.sum_eq_single (.inl (emb nxt))]
        · have harc : G.arc (x (vars j)) (emb ⟨j, ⟨prefixBinNat xv j.val (le_of_lt j.isLt),
              prefixBinNat_lt xv j.val _⟩⟩) (.inl (emb nxt)) = true := by
            rw [harc_lt j _ (x (vars j)) hlt]; simp [nxt, prefixBinNat, xv]
          simp only [harc, ↓reduceIte]
          exact ih ⟨j.val + 1, hlt⟩ (by dsimp only; omega)
        · intro w _ hne
          have harc : G.arc (x (vars j)) (emb ⟨j, ⟨prefixBinNat xv j.val (le_of_lt j.isLt),
              prefixBinNat_lt xv j.val _⟩⟩) w = false := by
            rw [harc_lt j _ (x (vars j)) hlt, decide_eq_false_iff_not]; exact hne
          simp only [harc, Bool.false_eq_true, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hjeq : j = lastJ := Fin.ext (by have := j.isLt; dsimp only [lastJ]; omega)
        subst hjeq; rfl
  exact hstep (r - 1) ⟨0, hr⟩ (by omega)

/-- Reusable `NondetGraph` traversal lemma for any embedded `InvTree r` gadget (`0 < r`). -/
theorem NondetGraph.pathsFrom_invTree {n r : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (G : NondetGraph n V) (emb : InvTree r → V) (vars : Fin r → Fin n)
    (cont : V ⊕ Bool) (x : Fin n → Bool) (hr : 0 < r)
    (hvar : ∀ s : InvTree r, G.var (emb s) = vars s.1)
    (harc : ∀ (j : Fin r) (s : Fin (2 ^ (r - j.val))) (a : Bool) (w : V ⊕ Bool),
      G.arc a (emb ⟨j, s⟩) w =
        if a = decide (2 ^ (r - j.val - 1) ≤ s.val) then
          if h : j.val + 1 < r then
            decide (w = .inl (emb ⟨⟨j.val + 1, h⟩, ⟨s.val % 2 ^ (r - j.val - 1), by
              have hsub : r - (j.val + 1) = r - j.val - 1 := by omega
              rw [hsub]; exact Nat.mod_lt _ (by positivity)⟩⟩))
          else decide (w = cont)
        else false) :
    ∀ w : Fin (2 ^ r),
      G.pathsFrom x (.inl (emb ⟨⟨0, hr⟩, ⟨w.val, by simp [w.isLt]⟩⟩)) =
        if w.val = binNat (fun j => x (vars j)) then G.pathsFrom x cont else 0 := by
  let xv : Fin r → Bool := fun j => x (vars j)
  have hstep : ∀ (d : Nat) (j : Fin r) (s : Fin (2 ^ (r - j.val))), r - j.val ≤ d →
      G.pathsFrom x (.inl (emb ⟨j, s⟩)) =
        if s.val = sliceBinNat xv j.val (r - j.val) (by have := j.isLt; omega) then
          G.pathsFrom x cont else 0 := by
    intro d; induction d with
    | zero => intro j _ hj; have := j.isLt; omega
    | succ d ih =>
      intro j s hj; have hjlt := j.isLt
      rw [G.pathsFrom_inl, hvar]
      let expBit : Bool := decide (2 ^ (r - j.val - 1) ≤ s.val)
      have hsplit_s : sliceBinNat xv j.val (r - j.val) (by omega) =
          (if xv j then 2 ^ (r - j.val - 1) else 0) +
          sliceBinNat xv (j.val + 1) (r - j.val - 1) (by omega) := by
        have hcast : ∀ (L : Nat) (hL : j.val + L ≤ r), L = (r - j.val - 1) + 1 →
            sliceBinNat xv j.val L hL = sliceBinNat xv j.val ((r - j.val - 1) + 1) (by omega) := by
          intro L hL heq; subst heq; rfl
        rw [hcast (r - j.val) (by omega) (by omega), sliceBinNat_succ]
      by_cases hmatch : x (vars j) = expBit
      · by_cases hnext : j.val + 1 < r
        · let nextS : Fin (2 ^ (r - (j.val + 1))) :=
            ⟨s.val % 2 ^ (r - j.val - 1), by
              have hsub : r - (j.val + 1) = r - j.val - 1 := by omega
              rw [hsub]; exact Nat.mod_lt _ (by positivity)⟩
          rw [Finset.sum_eq_single (.inl (emb ⟨⟨j.val + 1, hnext⟩, nextS⟩))]
          · have ha1 : G.arc (x (vars j)) (emb ⟨j, s⟩) (.inl (emb ⟨⟨j.val + 1, hnext⟩, nextS⟩)) = true := by
              rw [harc]; simp [hmatch, expBit, hnext, nextS]
            simp only [ha1, ↓reduceIte]
            rw [ih ⟨j.val + 1, hnext⟩ nextS (by dsimp only; omega)]
            have hsuff : sliceBinNat xv (j.val + 1) (r - (j.val + 1)) (by omega) =
                sliceBinNat xv (j.val + 1) (r - j.val - 1) (by omega) := by
              have hgen : ∀ (L₁ L₂ : Nat) (h₁ : j.val + 1 + L₁ ≤ r) (h₂ : j.val + 1 + L₂ ≤ r),
                  L₁ = L₂ → sliceBinNat xv (j.val + 1) L₁ h₁ = sliceBinNat xv (j.val + 1) L₂ h₂ := by
                intro L₁ L₂ h₁ h₂ heq; subst heq; rfl
              exact hgen _ _ _ _ (by omega)
            rw [hsuff, hsplit_s]
            have hdiv : s.val = (if expBit then 2 ^ (r - j.val - 1) else 0) +
                s.val % 2 ^ (r - j.val - 1) := by
              have hs_lt := s.isLt
              have hpow2 : 2 ^ (r - j.val) = 2 * 2 ^ (r - j.val - 1) := by
                conv_lhs => rw [show r - j.val = (r - j.val - 1) + 1 by omega, pow_succ']
              have hd := Nat.div_add_mod s.val (2 ^ (r - j.val - 1))
              have hqlt : s.val / 2 ^ (r - j.val - 1) < 2 := by
                rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
              by_cases hge : 2 ^ (r - j.val - 1) ≤ s.val
              · have hq1 : s.val / 2 ^ (r - j.val - 1) = 1 := by
                  have : 1 ≤ s.val / 2 ^ (r - j.val - 1) :=
                    (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hge)
                  omega
                rw [hq1, Nat.mul_one] at hd; simp only [expBit, decide_eq_true hge, ↓reduceIte]; omega
              · have hq0 : s.val / 2 ^ (r - j.val - 1) = 0 := Nat.div_eq_of_lt (by omega)
                rw [hq0, Nat.mul_zero, Nat.zero_add] at hd
                simp only [expBit, decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]; omega
            have hiff : nextS.val = sliceBinNat xv (j.val + 1) (r - j.val - 1) (by omega) ↔
                s.val = (if xv j then 2 ^ (r - j.val - 1) else 0) +
                  sliceBinNat xv (j.val + 1) (r - j.val - 1) (by omega) := by
              change _ ↔ s.val = (if x (vars j) then 2 ^ (r - j.val - 1) else 0) + _
              rw [hmatch]; dsimp only [nextS]; omega
            by_cases h1 : nextS.val = sliceBinNat xv (j.val + 1) (r - j.val - 1) (by omega)
            · simp only [h1, hiff.mp h1, ↓reduceIte]
            · have h2 : ¬ (s.val = (if xv j then 2 ^ (r - j.val - 1) else 0) +
                  sliceBinNat xv (j.val + 1) (r - j.val - 1) (by omega)) := fun h => h1 (hiff.mpr h)
              simp only [h1, h2, ↓reduceIte]
          · intro w _ hne
            have ha0 : G.arc (x (vars j)) (emb ⟨j, s⟩) w = false := by
              rw [harc]; simp only [hmatch, expBit, ↓reduceIte, hnext, ↓reduceDIte,
                decide_eq_false_iff_not]; exact hne
            simp only [ha0, Bool.false_eq_true, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single cont]
          · have ha1 : G.arc (x (vars j)) (emb ⟨j, s⟩) cont = true := by
              rw [harc]; simp [hmatch, expBit, hnext]
            simp only [ha1, ↓reduceIte]
            have hjeq : r - j.val - 1 = 0 := by omega
            have hsub0 : sliceBinNat xv (j.val + 1) (r - j.val - 1) (by omega) = 0 := by
              have hgen : ∀ (L : Nat) (hL : j.val + 1 + L ≤ r), L = 0 →
                  sliceBinNat xv (j.val + 1) L hL = 0 := by intro L hL h0; subst h0; rfl
              exact hgen _ _ hjeq
            rw [hsplit_s, hsub0, hjeq, Nat.add_zero, pow_zero]
            have hslt : s.val < 2 := by
              have h1 := s.isLt
              have h2 : 2 ^ (r - j.val) = 2 := by rw [show r - j.val = 1 by omega]; norm_num
              omega
            have hseq : s.val = if xv j then 1 else 0 := by
              change s.val = if x (vars j) then 1 else 0; rw [hmatch]
              have hexp : expBit = decide (1 ≤ s.val) := by simp [expBit, hjeq]
              rw [hexp]
              by_cases hs1 : 1 ≤ s.val
              · simp only [decide_eq_true hs1, ↓reduceIte]; omega
              · simp only [decide_eq_false hs1, Bool.false_eq_true, ↓reduceIte]; omega
            simp only [hseq, ↓reduceIte]
          · intro w _ hne
            have ha0 : G.arc (x (vars j)) (emb ⟨j, s⟩) w = false := by
              rw [harc]; simp only [hmatch, expBit, ↓reduceIte, hnext, ↓reduceDIte,
                decide_eq_false_iff_not]; exact hne
            simp only [ha0, Bool.false_eq_true, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
      · have h0 : (∑ w : V ⊕ Bool, if G.arc (x (vars j)) (emb ⟨j, s⟩) w then G.pathsFrom x w else 0) = 0 := by
          apply Finset.sum_eq_zero; intro w _
          have ha0 : G.arc (x (vars j)) (emb ⟨j, s⟩) w = false := by rw [harc]; simp [hmatch, expBit]
          simp [ha0]
        rw [h0, hsplit_s]
        have htail_lt := sliceBinNat_lt xv (j.val + 1) (r - j.val - 1) (by omega)
        have hne : s.val ≠ (if xv j then 2 ^ (r - j.val - 1) else 0) +
            sliceBinNat xv (j.val + 1) (r - j.val - 1) (by omega) := by
          dsimp only [expBit] at hmatch
          change s.val ≠ (if x (vars j) then 2 ^ (r - j.val - 1) else 0) + _
          cases hx : x (vars j) <;> simp only [hx] at hmatch ⊢
          · have hge : 2 ^ (r - j.val - 1) ≤ s.val := by by_contra hlt; exact hmatch (by simp [hlt])
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
          · have hlt : ¬ (2 ^ (r - j.val - 1) ≤ s.val) := by by_contra hge; exact hmatch (by simp [hge])
            simp only [↓reduceIte]; omega
        simp only [hne, ↓reduceIte]
  intro w
  have h := hstep r ⟨0, hr⟩ ⟨w.val, by simp [w.isLt]⟩ (by omega)
  have hslice : sliceBinNat xv 0 (r - 0) (by omega) = binNat xv := by unfold sliceBinNat; simp
  rw [hslice] at h; exact h

/-- **Repaired Lemma 3.5 (`lemma3_5_shannon_nbp_pbp_ub`, `[BGMS16-E6]`):**
For **every** `n : Nat` (both even and odd) and every `f : BoolFn n`, there exists an acyclic
unique-accepting-path `VertexNBP n` of size `≤ 3 * 2 ^ ((n + 1) / 2)` computing `f`, proving
`NBP(f) ≤ 3 * 2^{⌈n/2⌉}` and `⊕BP(f) ≤ 3 * 2^{⌈n/2⌉}`. -/
theorem lemma3_5_shannon_nbp_pbp_ub (n : Nat) (f : BoolFn n) :
    nbpMeasure.cost f ≤ 3 * 2 ^ ((n + 1) / 2) ∧ pbpMeasure.cost f ≤ 3 * 2 ^ ((n + 1) / 2) := by
  by_cases hn2 : n < 2
  · let _ : Inhabited (Fin (2 ^ n)) := ⟨⟨0, Nat.two_pow_pos n⟩⟩
    let D := (DetProg.readTree n id).map (fun d => f (natToBits n d.val))
    obtain ⟨P, hsz, hA, hpaths⟩ := D.exists_acyclic_vertexNBP
    have hcomp := VertexNBP.computesNBP_and_PBP_of_unique_path hA fun x => (hpaths x).trans (by
      rw [DetProg.eval_map, DetProg.eval_readTree, natToBits_binNat])
    have hle : P.size ≤ 3 * 2 ^ ((n + 1) / 2) := by
      rw [hsz, DetProg.card_map, DetProg.card_readTree]
      interval_cases n <;> decide
    exact ⟨le_trans (nbpMeasure_le P hcomp.1) hle, le_trans (pbpMeasure_le P hcomp.2) hle⟩
  · let top : Nat := n / 2
    let bot : Nat := (n + 1) / 2
    have htb : top + bot = n := by omega
    have htop1 : 1 ≤ top := by omega
    have hbot1 : 1 ≤ bot := by omega
    have htop_le : top ≤ bot := by omega
    let varsTop : Fin top → Fin n := fun j => ⟨j.val, by have := j.isLt; omega⟩
    let varsBot : Fin bot → Fin n := fun j => ⟨top + j.val, by have := j.isLt; omega⟩
    let mkFull (pref suff : Nat) : Fin n → Bool := fun i =>
      if h : i.val < top then natToBits top pref ⟨i.val, h⟩
      else natToBits bot suff ⟨i.val - top, by have := i.isLt; omega⟩
    let G : NondetGraph n (ReadTree top ⊕ InvTree bot) :=
      { start := .inl (.inl ⟨⟨0, htop1⟩, ⟨0, by positivity⟩⟩)
        var := fun | .inl s => varsTop s.1 | .inr s => varsBot s.1
        arc := fun a u w =>
          match u with
          | .inl ⟨j, p⟩ =>
            let nv := 2 * p.val + if a then 1 else 0
            if h : j.val + 1 < top then
              decide (w = .inl (.inl ⟨⟨j.val + 1, h⟩, ⟨nv, by
                have hlt := p.isLt; have _h2 : 2 ^ (j.val + 1) = 2 * 2 ^ j.val := by rw [pow_succ']
                have ha : (if a = true then 1 else 0) ≤ 1 := by cases a <;> decide
                dsimp only [nv]; omega⟩⟩))
            else
              match w with
              | .inl (.inr ⟨j', s⟩) =>
                if j'.val = 0 then decide (f (mkFull nv s.val) = true) else false
              | _ => false
          | .inr ⟨j, s⟩ =>
            if a = decide (2 ^ (bot - j.val - 1) ≤ s.val) then
              if h : j.val + 1 < bot then
                decide (w = .inl (.inr ⟨⟨j.val + 1, h⟩, ⟨s.val % 2 ^ (bot - j.val - 1), by
                  have hsub : bot - (j.val + 1) = bot - j.val - 1 := by omega
                  rw [hsub]; exact Nat.mod_lt _ (by positivity)⟩⟩))
              else decide (w = .inr true)
            else false
        rank := fun | .inl ⟨j, _⟩ => j.val | .inr ⟨j, _⟩ => top + j.val
        hrank := fun a u v h => by
          cases u with
          | inl uj =>
            rcases uj with ⟨j, p⟩; dsimp only at h
            by_cases hlt : j.val + 1 < top
            · simp only [hlt, ↓reduceDIte, decide_eq_true_eq, Sum.inl.injEq] at h; subst h; simp
            · simp only [hlt, ↓reduceDIte] at h
              cases v with | inl _ => cases h | inr vj => have := j.isLt; dsimp only; omega
          | inr uj =>
            rcases uj with ⟨j, s⟩; dsimp only at h
            by_cases ha : a = decide (2 ^ (bot - j.val - 1) ≤ s.val)
            · simp only [ha, ↓reduceIte] at h
              by_cases hlt : j.val + 1 < bot
              · simp only [hlt, ↓reduceDIte, decide_eq_true_eq, Sum.inl.injEq] at h; subst h; simp
              · simp [hlt] at h
            · simp [ha] at h }
    obtain ⟨P, hsz, hA, hpaths⟩ := G.exists_acyclic_vertexNBP
    have hcomp := VertexNBP.computesNBP_and_PBP_of_unique_path (f := f) hA fun x => by
      rw [hpaths x]
      let xt : Fin top → Bool := fun j => x (varsTop j)
      let xb : Fin bot → Bool := fun j => x (varsBot j)
      let lastJ : Fin top := ⟨top - 1, by omega⟩
      let lastP : Fin (2 ^ lastJ.val) := ⟨prefixBinNat xt lastJ.val (by omega), prefixBinNat_lt xt _ _⟩
      have hrt : G.pathsFrom x G.start = G.pathsFrom x (.inl (.inl ⟨lastJ, lastP⟩)) :=
        G.pathsFrom_readTree Sum.inl varsTop x htop1 (fun _ => rfl) (fun j p a h w => by simp [G, h])
      have hbot : ∀ w : Fin (2 ^ bot),
          G.pathsFrom x (.inl (.inr ⟨⟨0, hbot1⟩, ⟨w.val, by simp [w.isLt]⟩⟩)) =
            if w.val = binNat xb then 1 else 0 := fun w => by
        simpa [NondetGraph.pathsFrom_inr] using
          G.pathsFrom_invTree Sum.inr varsBot (.inr true) x hbot1 (fun _ => rfl) (fun _ _ _ _ => rfl) w
      rw [hrt, G.pathsFrom_inl]
      have hnotlt : ¬ (lastJ.val + 1 < top) := by dsimp [lastJ]; omega
      have hnv : 2 * lastP.val + (if xt lastJ then 1 else 0) = binNat xt := by
        have h1 : 2 * lastP.val + (if xt lastJ then 1 else 0) =
            prefixBinNat xt (lastJ.val + 1) (by omega) := rfl
        rw [h1]
        have h2 : ∀ (m : Nat) (hm : m ≤ top), m = top →
            prefixBinNat xt m hm = prefixBinNat xt top le_rfl := by intro m hm heq; subst heq; rfl
        rw [h2 (lastJ.val + 1) (by omega) (by dsimp [lastJ]; omega), prefixBinNat_eq_binNat]
      let s0 : Fin (2 ^ bot) := ⟨binNat xb, binNat_lt xb⟩
      let target : (ReadTree top ⊕ InvTree bot) ⊕ Bool :=
        .inl (.inr ⟨⟨0, hbot1⟩, ⟨s0.val, by simp [s0.isLt]⟩⟩)
      rw [Finset.sum_eq_single target]
      · have hfull : mkFull (binNat xt) s0.val = x := by
          funext i; dsimp only [mkFull, s0]
          by_cases hi : i.val < top
          · simp only [hi, ↓reduceDIte, natToBits_binNat]; rfl
          · simp only [hi, ↓reduceDIte, natToBits_binNat]; dsimp only [xb, varsBot]
            congr 1; ext; dsimp only; omega
        have harc : G.arc (x (G.var (.inl ⟨lastJ, lastP⟩))) (.inl ⟨lastJ, lastP⟩) target = f x := by
          change (if h : lastJ.val + 1 < top then _ else
            decide (f (mkFull (2 * lastP.val + if xt lastJ then 1 else 0) s0.val) = true)) = f x
          simp only [hnotlt, ↓reduceDIte, hnv, hfull]; cases f x <;> decide
        rw [harc, hbot s0]; simp [s0]
      · intro w _ hne
        cases w with
        | inr _ => simp [G, hnotlt]
        | inl v =>
          cases v with
          | inl _ => simp [G, hnotlt]
          | inr vb =>
            rcases vb with ⟨j', s'⟩
            by_cases hj0 : j'.val = 0
            · have hj'_eq : j' = ⟨0, hbot1⟩ := Fin.ext hj0; subst hj'_eq
              have hsne : s'.val ≠ s0.val := by
                intro heq; apply hne
                congr 3; exact Fin.ext heq
              have h0 := hbot ⟨s'.val, by simp⟩
              simp only [s0] at hsne; simp only [hsne, ↓reduceIte] at h0
              change (if _ then G.pathsFrom x (.inl (.inr ⟨⟨0, hbot1⟩, s'⟩)) else 0) = 0
              rw [h0]; simp
            · simp [G, hnotlt, hj0]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcard_le : P.size ≤ 3 * 2 ^ bot := by
      rw [hsz, Fintype.card_sum, card_readTree, card_invTree]
      have h1 : 2 ^ top ≤ 2 ^ bot := Nat.pow_le_pow_right (by decide) htop_le
      have h2 : 2 ^ (bot + 1) = 2 * 2 ^ bot := by rw [pow_succ']
      omega
    exact ⟨le_trans (nbpMeasure_le P hcomp.1) hcard_le, le_trans (pbpMeasure_le P hcomp.2) hcard_le⟩

/-! ## Section 3: Lemma 5.2 Gadgets and Theorem 5.1 (`ISA_{k,ℓ}` Size Upper Bounds) -/

/-- **Lemma 5.2 (1) (`lemma5_2_readTree`):** A `2^r - 1`-state deterministic `BoolBP n` reads
`r` chosen variables `vars` and routes all `2^r` outcomes to arbitrary Boolean outputs `out`. -/
theorem lemma5_2_readTree {n r : Nat} (hn : 0 < n) (_hr : 1 ≤ r) (vars : Fin r → Fin n)
    (out : Fin (2 ^ r) → Bool) :
    ∃ B : BoolBP n, nonSinkCount B = 2 ^ r - 1 ∧
      ∀ x : Fin n → Bool, B.eval x = out ⟨binNat (fun j => x (vars j)), binNat_lt _⟩ := by
  let _ : Inhabited (Fin (2 ^ r)) := ⟨⟨0, Nat.two_pow_pos r⟩⟩
  let P := (DetProg.readTree r vars).map out
  obtain ⟨B, hc, hev⟩ := P.exists_boolBP hn
  refine ⟨B, by rw [hc, DetProg.card_map, DetProg.card_readTree], fun x => ?_⟩
  rw [hev x, DetProg.eval_map, DetProg.eval_readTree]

/-- **Lemma 5.2 (2) (`lemma5_2_eqCheck`):** A `3 * r`-state deterministic `BoolBP n` checks
whether `x (v i) = x (y i)` for all `i : Fin r`. -/
theorem lemma5_2_eqCheck {n r : Nat} (hn : 0 < n) (_hr : 1 ≤ r) (v y : Fin r → Fin n) :
    ∃ B : BoolBP n, nonSinkCount B = 3 * r ∧
      ∀ x : Fin n → Bool, B.eval x = decide (∀ j : Fin r, x (v j) = x (y j)) := by
  obtain ⟨B, hc, hev⟩ := (DetProg.eqCheck r v y).exists_boolBP hn
  refine ⟨B, by rw [hc, DetProg.card_eqCheck], fun x => (hev x).trans (DetProg.eval_eqCheck r v y x)⟩

/-- **Lemma 5.2 (3) (`lemma5_2_invTree`):** A `(2^(r+1) - 2)`-state inverted binary tree
`NondetGraph` has `2^r` distinguished entry vertices `s_w` such that starting at `s_w` yields
exactly `1` accepting path iff `binNat (fun j => x (vars j)) = w` and `0` otherwise. -/
theorem lemma5_2_invTree {n r : Nat} (hr : 1 ≤ r) (vars : Fin r → Fin n) :
    ∃ (G : NondetGraph n (InvTree r)) (entry : Fin (2 ^ r) → InvTree r),
      Fintype.card (InvTree r) = 2 ^ (r + 1) - 2 ∧
      ∀ (x : Fin n → Bool) (w : Fin (2 ^ r)),
        G.pathsFrom x (.inl (entry w)) =
          if w.val = binNat (fun j => x (vars j)) then 1 else 0 := by
  let G : NondetGraph n (InvTree r) :=
    { start := .inr false
      var := fun s => vars s.1
      arc := fun a u w =>
        if a = decide (2 ^ (r - u.1.val - 1) ≤ u.2.val) then
          if h : u.1.val + 1 < r then
            decide (w = .inl ⟨⟨u.1.val + 1, h⟩, ⟨u.2.val % 2 ^ (r - u.1.val - 1), by
              have hsub : r - (u.1.val + 1) = r - u.1.val - 1 := by omega
              rw [hsub]; exact Nat.mod_lt _ (by positivity)⟩⟩)
          else decide (w = .inr true)
        else false
      rank := fun s => s.1.val
      hrank := fun a u v h => by
        dsimp only at h
        by_cases ha : a = decide (2 ^ (r - u.1.val - 1) ≤ u.2.val)
        · simp only [ha, ↓reduceIte] at h
          by_cases hlt : u.1.val + 1 < r
          · simp only [hlt, ↓reduceDIte, decide_eq_true_eq, Sum.inl.injEq] at h
            subst h; simp
          · simp [hlt] at h
        · simp [ha] at h }
  refine ⟨G, fun w => ⟨⟨0, hr⟩, ⟨w.val, by simp [w.isLt]⟩⟩, card_invTree r, fun x w => ?_⟩
  have h := G.pathsFrom_invTree id vars (.inr true) x hr
    (fun _ => rfl) (fun _ _ _ _ => rfl) w
  simpa [NondetGraph.pathsFrom_inr] using h

/-- **Lemma 5.2 (4) formula builder (`eqCheckB2Form`):** Exact `4 * r`-leaf binary formula testing
`∀ j : Fin r, x (v j) = x (y j)` (`1 ≤ r`). -/
def eqCheckB2Form {n : Nat} : (r : Nat) → 1 ≤ r → (Fin r → Fin n) → (Fin r → Fin n) → B2Form n
  | 0, hr, _, _ => absurd hr (by decide)
  | 1, _, v, y =>
      .gate (· || ·) (.gate (· && ·) (.var (v 0)) (.var (y 0)))
        (.gate (fun a b => !a && !b) (.var (v 0)) (.var (y 0)))
  | r + 2, _, v, y =>
      .gate (· && ·)
        (.gate (· || ·) (.gate (· && ·) (.var (v 0)) (.var (y 0)))
          (.gate (fun a b => !a && !b) (.var (v 0)) (.var (y 0))))
        (eqCheckB2Form (r + 1) (by omega) (fun j => v j.succ) (fun j => y j.succ))

/-- **Lemma 5.2 (4) (`lemma5_2_eqCheckB2Form`):** `eqCheckB2Form` has exact leaf size `4 * r` and
computes bitwise equality of `v` and `y`. -/
theorem lemma5_2_eqCheckB2Form {n : Nat} :
    ∀ (r : Nat) (hr : 1 ≤ r) (v y : Fin r → Fin n),
      (eqCheckB2Form r hr v y).leafSize = 4 * r ∧
      ∀ x : Fin n → Bool,
        (eqCheckB2Form r hr v y).eval x = decide (∀ j : Fin r, x (v j) = x (y j))
  | 0, hr, _, _ => absurd hr (by decide)
  | 1, _, v, y => by
      refine ⟨rfl, fun x => ?_⟩
      unfold eqCheckB2Form
      simp only [B2Form.eval]
      have hiff : ((x (v 0) && x (y 0)) || (!x (v 0) && !x (y 0))) = true ↔
          ∀ j : Fin 1, x (v j) = x (y j) := by
        constructor
        · intro h j; fin_cases j; cases hx : x (v 0) <;> cases hy : x (y 0) <;> simp [hx, hy] at h ⊢
        · intro hall; have h0 := hall 0; cases hx : x (v 0) <;> simp [← h0, hx]
      apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]; exact hiff
  | r + 2, _, v, y => by
      have ih := lemma5_2_eqCheckB2Form (r + 1) (by omega) (fun j => v j.succ) (fun j => y j.succ)
      refine ⟨?_, fun x => ?_⟩
      · unfold eqCheckB2Form
        simp only [B2Form.leafSize, ih.1]; omega
      · unfold eqCheckB2Form
        simp only [B2Form.eval, ih.2]
        have hiff : (((x (v 0) && x (y 0)) || (!x (v 0) && !x (y 0))) &&
            decide (∀ j : Fin (r + 1), x (v j.succ) = x (y j.succ))) = true ↔
            ∀ j : Fin (r + 2), x (v j) = x (y j) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨h0, hrest⟩ j
            refine Fin.cases ?_ (fun i => hrest i) j
            cases hx : x (v 0) <;> cases hy : x (y 0) <;> simp [hx, hy] at h0 ⊢
          · intro hall
            refine ⟨?_, fun i => hall i.succ⟩
            have h0 := hall 0; cases hx : x (v 0) <;> simp [← h0, hx]
        apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]; exact hiff

/-- **Lemma 5.2 (5) formula multiplexer (`muxB2Form`):** Selects `data[binNat(sel)]` using
`2^{i+1}` copies of `sel i` and `1` copy of each `data d`. -/
def muxB2Form {n : Nat} :
    (r : Nat) → (Fin r → B2Form n) → (Fin (2 ^ r) → B2Form n) → B2Form n
  | 0, _, data => data ⟨0, by decide⟩
  | r + 1, sel, data =>
      let d0 : Fin (2 ^ r) → B2Form n := fun d => data ⟨d.val, by
        have := d.isLt; have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
        omega⟩
      let d1 : Fin (2 ^ r) → B2Form n := fun d => data ⟨2 ^ r + d.val, by
        have := d.isLt; have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
        omega⟩
      .gate (· || ·)
        (.gate (fun a b => !a && b) (sel 0) (muxB2Form r (fun i => sel i.succ) d0))
        (.gate (· && ·) (sel 0) (muxB2Form r (fun i => sel i.succ) d1))

/-- **Lemma 5.2 (5) (`lemma5_2_muxB2Form`):** Exact leaf size and semantic correctness of
`muxB2Form`. -/
theorem lemma5_2_muxB2Form {n : Nat} :
    ∀ (r : Nat) (sel : Fin r → B2Form n) (data : Fin (2 ^ r) → B2Form n),
      (muxB2Form r sel data).leafSize =
        (∑ d : Fin (2 ^ r), (data d).leafSize) + ∑ i : Fin r, 2 ^ (i.val + 1) * (sel i).leafSize ∧
      ∀ x : Fin n → Bool,
        (muxB2Form r sel data).eval x =
          (data ⟨binNat (fun i => (sel i).eval x), binNat_lt _⟩).eval x
  | 0, sel, data => by
      refine ⟨by simp [muxB2Form], fun x => ?_⟩
      simp [muxB2Form, binNat]
  | r + 1, sel, data => by
      let d0 : Fin (2 ^ r) → B2Form n := fun d => data ⟨d.val, by
        have := d.isLt; have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
        omega⟩
      let d1 : Fin (2 ^ r) → B2Form n := fun d => data ⟨2 ^ r + d.val, by
        have := d.isLt; have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
        omega⟩
      have ih0 := lemma5_2_muxB2Form r (fun i => sel i.succ) d0
      have ih1 := lemma5_2_muxB2Form r (fun i => sel i.succ) d1
      refine ⟨?_, fun x => ?_⟩
      · unfold muxB2Form
        simp only [B2Form.leafSize]
        rw [ih0.1, ih1.1]
        have hdata_split : (∑ d : Fin (2 ^ (r + 1)), (data d).leafSize) =
            (∑ d : Fin (2 ^ r), (d0 d).leafSize) + ∑ d : Fin (2 ^ r), (d1 d).leafSize := by
          have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ']; ring
          let eqF : Fin (2 ^ r + 2 ^ r) ≃ Fin (2 ^ (r + 1)) := finCongr hpow.symm
          rw [← Equiv.sum_comp eqF, Fin.sum_univ_add]
          rfl
        have hsel_split : (∑ i : Fin (r + 1), 2 ^ (i.val + 1) * (sel i).leafSize) =
            2 * (sel 0).leafSize + 2 * ∑ i : Fin r, 2 ^ (i.val + 1) * (sel i.succ).leafSize := by
          rw [Fin.sum_univ_succ, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          simp only [Fin.val_succ, pow_succ']
          ring
        rw [hdata_split, hsel_split]; ring
      · unfold muxB2Form
        simp only [B2Form.eval]
        rw [ih0.2 x, ih1.2 x]
        cases h0 : (sel 0).eval x
        · simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false, d0]
          congr 2; ext; simp [binNat, h0]
        · simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or, d1]
          congr 2; ext; simp [binNat, h0]

/-- Helper identity: `∑_{i < r} 2 ^ (i + 1) + 2 = 2 ^ (r + 1)`. -/
theorem sum_two_pow_succ_fin (r : Nat) : ∑ i : Fin r, 2 ^ (i.val + 1) + 2 = 2 ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h2 : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ']; ring
    omega

/-- **Theorem 5.1 (Part 1: `NBP`, `⊕BP`, `ModPBP (ZMod 2)`, `SpanProgram (ZMod 2)` on `ISA_{k,ℓ}`):**
For every `k, ℓ ≥ 1`, there exists an acyclic unique-accepting-path `VertexNBP` computing `ISA_{k,ℓ}`
with size satisfying `(P.size : ℝ) ≤ 3 * (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ) / 2) + (2 : ℝ) ^ ℓ`, yielding
matching upper bounds on `nbpMeasure`, `pbpMeasure`, `ModPBP (ZMod 2)`, and `SpanProgram (ZMod 2)`. -/
theorem thm5_1_isa_nbp_pbp (k ℓ : Nat) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    ((nbpMeasure.cost (isaFn k ℓ) : ℝ) ≤ 3 * (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ) / 2) + (2 : ℝ) ^ ℓ) ∧
    ((pbpMeasure.cost (isaFn k ℓ) : ℝ) ≤ 3 * (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ) / 2) + (2 : ℝ) ^ ℓ) ∧
    (∃ M : ModPBP (ZMod 2) (isaLen k ℓ),
      (∀ x, M.Accepts x ↔ isaFn k ℓ x = true) ∧
      ((M.verts - 2 : Nat) : ℝ) ≤ 3 * (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ) / 2) + (2 : ℝ) ^ ℓ) := by
  by_cases hℓ1 : ℓ = 1
  · subst hℓ1
    let _ : Inhabited (Fin (2 ^ k)) := ⟨⟨0, Nat.two_pow_pos k⟩⟩
    let D : DetProg (isaLen k 1) Bool :=
      ((DetProg.readTree k (isaPrimIdx k 1)).bind fun p =>
        DetProg.queryBit (isaSecIdx k 1 p ⟨0, by decide⟩)).bind fun b =>
          DetProg.queryBit (isaDataIdx k 1 (if b then ⟨1, by decide⟩ else ⟨0, by decide⟩))
    obtain ⟨P, hsz, hA, hpaths⟩ := D.exists_acyclic_vertexNBP
    have hcomp : P.ComputesNBP (isaFn k 1) ∧ P.ComputesPBP (isaFn k 1) :=
      VertexNBP.computesNBP_and_PBP_of_unique_path hA fun x => by
        rw [hpaths x]
        have hev : D.eval x = isaFn k 1 x := by
          dsimp only [D]
          rw [DetProg.eval_bind, DetProg.eval_bind, DetProg.eval_readTree, DetProg.eval_queryBit,
            DetProg.eval_queryBit]
          unfold isaFn; congr 2; apply Fin.ext
          change (if x (isaSecIdx k 1 (isaPrimVal x) ⟨0, by decide⟩) then (1 : Fin 2) else 0).val =
            binNat (fun j : Fin 1 => x (isaSecIdx k 1 (isaPrimVal x) j))
          simp only [binNat, pow_zero, Nat.add_zero]
          have h0 : x (isaSecIdx k 1 (isaPrimVal x) 0) = x (isaSecIdx k 1 (isaPrimVal x) ⟨0, by decide⟩) := rfl
          rw [h0]; cases x (isaSecIdx k 1 (isaPrimVal x) ⟨0, by decide⟩) <;> rfl
        rw [hev]
    have hcard : P.size ≤ 3 * 2 ^ k + 2 := by
      rw [hsz]; dsimp only [D]
      rw [DetProg.card_bind, DetProg.card_bind, DetProg.card_readTree]
      simp only [DetProg.card_queryBit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_bool, smul_eq_mul, mul_one]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
    have hreal : (P.size : ℝ) ≤ 3 * (2 : ℝ) ^ ((k : ℝ) + ((1 : Nat) : ℝ) / 2) + (2 : ℝ) ^ (1 : Nat) := by
      have hpow : (2 : ℝ) ^ (k : Nat) ≤ (2 : ℝ) ^ ((k : ℝ) + ((1 : Nat) : ℝ) / 2) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hc : (P.size : ℝ) ≤ 3 * (2 : ℝ) ^ (k : Nat) + 2 := by exact_mod_cast hcard
      norm_num at *; linarith
    refine ⟨le_trans (Nat.cast_le.mpr (nbpMeasure_le P hcomp.1)) hreal,
      le_trans (Nat.cast_le.mpr (pbpMeasure_le P hcomp.2)) hreal,
      vertexNBPToModPBP P hA, fun x => (vertexNBPToModPBP_spec P hA x).2.trans (by rw [hcomp.2.2 x]),
      by simpa [vertexNBPToModPBP] using hreal⟩
  · classical
    have hℓ2 : 2 ≤ ℓ := by omega
    let n := isaLen k ℓ
    let top := (ℓ + 1) / 2
    let bot := ℓ / 2
    have htb : top + bot = ℓ := by omega
    have htop1 : 1 ≤ top := by omega
    have hbot1 : 1 ≤ bot := by omega
    have h2l : 2 ^ top * 2 ^ bot = 2 ^ ℓ := by rw [← pow_add, htb]
    -- 5 stages: ReadTree k, Fin (2^k) × ReadTree top, Fin (2^ℓ), Fin (2^k) × InvTree bot, InvTree k
    let V := ReadTree k ⊕ (Fin (2 ^ k) × ReadTree top) ⊕ Fin (2 ^ ℓ) ⊕
      (Fin (2 ^ k) × InvTree bot) ⊕ InvTree k
    let s1a (s : ReadTree k) : V := .inl s
    let s1b (p : Fin (2 ^ k)) (s : ReadTree top) : V := .inr (.inl (p, s))
    let s2 (d : Fin (2 ^ ℓ)) : V := .inr (.inr (.inl d))
    let s3 (p : Fin (2 ^ k)) (s : InvTree bot) : V := .inr (.inr (.inr (.inl (p, s))))
    let s4 (s : InvTree k) : V := .inr (.inr (.inr (.inr s)))
    let G : NondetGraph n V :=
      { start := .inl (s1a ⟨⟨0, hk⟩, ⟨0, by positivity⟩⟩)
        var := fun
          | .inl s => isaPrimIdx k ℓ s.1
          | .inr (.inl (p, s)) => isaSecIdx k ℓ p ⟨s.1.val, by have := s.1.isLt; omega⟩
          | .inr (.inr (.inl d)) => isaDataIdx k ℓ d
          | .inr (.inr (.inr (.inl (p, s)))) => isaSecIdx k ℓ p ⟨top + s.1.val, by have := s.1.isLt; omega⟩
          | .inr (.inr (.inr (.inr s))) => isaPrimIdx k ℓ s.1
        arc := fun a u w =>
          match u with
          | .inl s =>
            let nv := 2 * s.2.val + if a then 1 else 0
            if h : s.1.val + 1 < k then
              decide (w = .inl (s1a ⟨⟨s.1.val + 1, h⟩, ⟨nv, by
                have hlt := s.2.isLt; have h2 : 2 ^ (s.1.val + 1) = 2 * 2 ^ s.1.val := by rw [pow_succ']
                have ha : (if a = true then 1 else 0) ≤ 1 := by cases a <;> decide
                dsimp only [nv]; omega⟩⟩))
            else
              decide (w = .inl (s1b ⟨nv, by
                have hlt := s.2.isLt; have hj : s.1.val + 1 = k := by have := s.1.isLt; omega
                have h2 : 2 ^ k = 2 * 2 ^ s.1.val := by
                  calc 2 ^ k = 2 ^ (s.1.val + 1) := congrArg (2 ^ ·) hj.symm
                    _ = 2 * 2 ^ s.1.val := by rw [pow_succ']
                have ha : (if a = true then 1 else 0) ≤ 1 := by cases a <;> decide
                dsimp only [nv]; omega⟩ ⟨⟨0, htop1⟩, ⟨0, by positivity⟩⟩))
          | .inr (.inl (p, s)) =>
            let nv := 2 * s.2.val + if a then 1 else 0
            if h : s.1.val + 1 < top then
              decide (w = .inl (s1b p ⟨⟨s.1.val + 1, h⟩, ⟨nv, by
                have hlt := s.2.isLt; have h2 : 2 ^ (s.1.val + 1) = 2 * 2 ^ s.1.val := by rw [pow_succ']
                have ha : (if a = true then 1 else 0) ≤ 1 := by cases a <;> decide
                dsimp only [nv]; omega⟩⟩))
            else
              match w with
              | .inl (.inr (.inr (.inl d))) => decide (d.val / 2 ^ bot = nv)
              | _ => false
          | .inr (.inr (.inl d)) =>
            if a then
              match w with
              | .inl (.inr (.inr (.inr (.inl (_, s))))) =>
                decide (s.1.val = 0 ∧ s.2.val = d.val % 2 ^ bot)
              | _ => false
            else false
          | .inr (.inr (.inr (.inl (p, s)))) =>
            if a = decide (2 ^ (bot - s.1.val - 1) ≤ s.2.val) then
              if h : s.1.val + 1 < bot then
                decide (w = .inl (s3 p ⟨⟨s.1.val + 1, h⟩, ⟨s.2.val % 2 ^ (bot - s.1.val - 1), by
                  have hsub : bot - (s.1.val + 1) = bot - s.1.val - 1 := by omega
                  rw [hsub]; exact Nat.mod_lt _ (by positivity)⟩⟩))
              else decide (w = .inl (s4 ⟨⟨0, hk⟩, ⟨p.val, by simp [p.isLt]⟩⟩))
            else false
          | .inr (.inr (.inr (.inr s))) =>
            if a = decide (2 ^ (k - s.1.val - 1) ≤ s.2.val) then
              if h : s.1.val + 1 < k then
                decide (w = .inl (s4 ⟨⟨s.1.val + 1, h⟩, ⟨s.2.val % 2 ^ (k - s.1.val - 1), by
                  have hsub : k - (s.1.val + 1) = k - s.1.val - 1 := by omega
                  rw [hsub]; exact Nat.mod_lt _ (by positivity)⟩⟩))
              else decide (w = .inr true)
            else false
        rank := fun
          | .inl s => s.1.val
          | .inr (.inl (_, s)) => k + s.1.val
          | .inr (.inr (.inl _)) => k + top
          | .inr (.inr (.inr (.inl (_, s)))) => k + top + 1 + s.1.val
          | .inr (.inr (.inr (.inr s))) => k + top + 1 + bot + s.1.val
        hrank := fun a u v h => by
          rcases u with s | (⟨p, s⟩ | (d | (⟨p, s⟩ | s)))
          · dsimp only at h
            by_cases hlt : s.1.val + 1 < k
            · simp only [hlt, ↓reduceDIte, decide_eq_true_eq, Sum.inl.injEq] at h
              subst h; dsimp only [s1a]; omega
            · simp only [hlt, ↓reduceDIte, decide_eq_true_eq, Sum.inl.injEq] at h
              subst h; have := s.1.isLt; dsimp only [s1b]; omega
          · dsimp only at h
            by_cases hlt : s.1.val + 1 < top
            · simp only [hlt, ↓reduceDIte, decide_eq_true_eq, Sum.inl.injEq] at h
              subst h; dsimp only [s1b]; omega
            · simp only [hlt, ↓reduceDIte] at h
              rcases v with _ | (_ | (d | (_ | _)))
              · cases h
              · cases h
              · have := s.1.isLt; dsimp only; omega
              · cases h
              · cases h
          · dsimp only at h
            cases a
            · simp at h
            · simp only [↓reduceIte] at h
              rcases v with _ | (_ | (_ | (⟨p', s'⟩ | _)))
              · cases h
              · cases h
              · cases h
              · dsimp only; omega
              · cases h
          · dsimp only at h
            by_cases ha : a = decide (2 ^ (bot - s.1.val - 1) ≤ s.2.val)
            · simp only [ha, ↓reduceIte] at h
              by_cases hlt : s.1.val + 1 < bot
              · simp only [hlt, ↓reduceDIte, decide_eq_true_eq, Sum.inl.injEq] at h
                subst h; dsimp only [s3]; omega
              · simp only [hlt, ↓reduceDIte, decide_eq_true_eq, Sum.inl.injEq] at h
                subst h; have := s.1.isLt; dsimp only [s4]; omega
            · simp [ha] at h
          · dsimp only at h
            by_cases ha : a = decide (2 ^ (k - s.1.val - 1) ≤ s.2.val)
            · simp only [ha, ↓reduceIte] at h
              by_cases hlt : s.1.val + 1 < k
              · simp only [hlt, ↓reduceDIte, decide_eq_true_eq, Sum.inl.injEq] at h
                subst h; dsimp only [s4]; omega
              · simp [hlt] at h
            · simp [ha] at h }
    have heval : ∀ x : Fin n → Bool, G.pathsFrom x G.start = if isaFn k ℓ x then 1 else 0 := by
      intro x
      let p0 : Fin (2 ^ k) := isaPrimVal x
      let hiSec (p : Fin (2 ^ k)) : Nat :=
        binNat (fun j : Fin top => x (isaSecIdx k ℓ p ⟨j.val, by have := j.isLt; omega⟩))
      let loSec (p : Fin (2 ^ k)) : Nat :=
        binNat (fun j : Fin bot => x (isaSecIdx k ℓ p ⟨top + j.val, by have := j.isLt; omega⟩))
      have hsec_split : ∀ p : Fin (2 ^ k), (isaSecVal x p).val = hiSec p * 2 ^ bot + loSec p := by
        intro p
        let y : Fin ℓ → Bool := fun j => x (isaSecIdx k ℓ p j)
        have h1 := sliceBinNat_split y 0 top bot (by omega)
        have hL : sliceBinNat y 0 (top + bot) (by omega) = binNat y := by
          have hgen : ∀ (L : Nat) (hL : 0 + L ≤ ℓ), L = ℓ → sliceBinNat y 0 L hL = binNat y := by
            intro L hL heq; subst heq; unfold sliceBinNat; simp
          exact hgen (top + bot) (by omega) htb
        have hhi : sliceBinNat y 0 top (by omega) = hiSec p := by unfold sliceBinNat; simp [y, hiSec]
        have hlo : sliceBinNat y (0 + top) bot (by omega) = loSec p := by unfold sliceBinNat; simp [y, loSec]
        rw [hL, hhi, hlo] at h1
        exact h1
      have hs4 : ∀ p' : Fin (2 ^ k),
          G.pathsFrom x (.inl (s4 ⟨⟨0, hk⟩, ⟨p'.val, by simp [p'.isLt]⟩⟩)) =
            if p' = p0 then 1 else 0 := by
        intro p'
        have h := G.pathsFrom_invTree s4 (isaPrimIdx k ℓ) (.inr true) x hk
          (fun _ => rfl) (fun _ _ _ _ => rfl) p'
        rw [h, NondetGraph.pathsFrom_inr]
        simp only [↓reduceIte]
        have hiff : p'.val = binNat (fun j => x (isaPrimIdx k ℓ j)) ↔ p' = p0 := by
          constructor
          · intro hv; exact Fin.ext hv
          · intro heq; subst heq; rfl
        by_cases h1 : p'.val = binNat (fun j => x (isaPrimIdx k ℓ j))
        · have h2 := hiff.mp h1; simp only [eq_true h1, eq_true h2, ↓reduceIte]
        · have h2 : p' ≠ p0 := fun h => h1 (hiff.mpr h)
          simp only [eq_false h1, eq_false h2, ↓reduceIte]
      have hs3 : ∀ (p' : Fin (2 ^ k)) (w' : Fin (2 ^ bot)),
          G.pathsFrom x (.inl (s3 p' ⟨⟨0, hbot1⟩, ⟨w'.val, by simp [w'.isLt]⟩⟩)) =
            if w'.val = loSec p' ∧ p' = p0 then 1 else 0 := by
        intro p' w'
        have h := G.pathsFrom_invTree (s3 p')
          (fun j => isaSecIdx k ℓ p' ⟨top + j.val, by have := j.isLt; omega⟩)
          (.inl (s4 ⟨⟨0, hk⟩, ⟨p'.val, by simp [p'.isLt]⟩⟩)) x hbot1
          (fun _ => rfl) (fun _ _ _ _ => rfl) w'
        rw [h, hs4 p']
        change (if w'.val = loSec p' then if p' = p0 then 1 else 0 else 0) = _
        split_ifs <;> simp_all
      have hs2 : ∀ d : Fin (2 ^ ℓ),
          G.pathsFrom x (.inl (s2 d)) =
            if x (isaDataIdx k ℓ d) = true ∧ d.val % 2 ^ bot = loSec p0 then 1 else 0 := by
        intro d
        rw [G.pathsFrom_inl]
        by_cases hbit : x (isaDataIdx k ℓ d) = true
        · let w0 : Fin (2 ^ bot) := ⟨d.val % 2 ^ bot, Nat.mod_lt _ (by positivity)⟩
          let target : V ⊕ Bool := .inl (s3 p0 ⟨⟨0, hbot1⟩, ⟨w0.val, by simp [w0.isLt]⟩⟩)
          rw [Finset.sum_eq_single target]
          · have ha1 : G.arc (x (G.var (s2 d))) (s2 d) target = true := by
              change (if x (isaDataIdx k ℓ d) = true then decide (0 = 0 ∧ w0.val = d.val % 2 ^ bot)
                else false) = true
              simp [hbit, w0]
            simp only [ha1, ↓reduceIte, target]
            rw [hs3 p0 w0]
            simp [hbit, w0]
          · intro w _ hne
            cases w with
            | inr _ => simp [G, s2]
            | inl v =>
              rcases v with _ | (_ | (_ | (⟨p', s'⟩ | _)))
              · simp [G, s2]
              · simp [G, s2]
              · simp [G, s2]
              · by_cases hcond : s'.1.val = 0 ∧ s'.2.val = d.val % 2 ^ bot
                · have hs1 : s'.1 = ⟨0, hbot1⟩ := Fin.ext hcond.1
                  have hpne : p' ≠ p0 := by
                    intro hpeq; subst hpeq
                    apply hne
                    rcases s' with ⟨j', r'⟩
                    dsimp only at hs1 hcond; subst hs1
                    change Sum.inl (s3 p0 ⟨⟨0, hbot1⟩, r'⟩) = Sum.inl (s3 p0 ⟨⟨0, hbot1⟩, ⟨w0.val, _⟩⟩)
                    congr 3; exact Fin.ext hcond.2
                  have hs3z : G.pathsFrom x (.inl (s3 p' s')) = 0 := by
                    rcases s' with ⟨j', r'⟩; dsimp only at hs1; subst hs1
                    have h := hs3 p' ⟨r'.val, by simp⟩
                    simpa [hpne] using h
                  change (if _ then G.pathsFrom x (.inl (s3 p' s')) else 0) = 0
                  rw [hs3z]; simp
                · have ha0 : G.arc (x (G.var (s2 d))) (s2 d) (.inl (s3 p' s')) = false := by
                    change (if x (isaDataIdx k ℓ d) = true then
                      decide (s'.1.val = 0 ∧ s'.2.val = d.val % 2 ^ bot) else false) = false
                    simp [hbit, hcond]
                  change (if G.arc (x (G.var (s2 d))) (s2 d) (.inl (s3 p' s')) = true then _ else 0) = 0
                  rw [ha0]; rfl
              · simp [G, s2]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have h0 : (∑ w : V ⊕ Bool, if G.arc (x (G.var (s2 d))) (s2 d) w then G.pathsFrom x w else 0) = 0 := by
            apply Finset.sum_eq_zero; intro w _
            have ha0 : G.arc (x (G.var (s2 d))) (s2 d) w = false := by
              change (if x (isaDataIdx k ℓ d) = true then _ else false) = false; simp [hbit]
            simp [ha0]
          rw [h0]; simp [hbit]
      have hs1b : G.pathsFrom x (.inl (s1b p0 ⟨⟨0, htop1⟩, ⟨0, by positivity⟩⟩)) =
          if isaFn k ℓ x then 1 else 0 := by
        let varsTop : Fin top → Fin n := fun j => isaSecIdx k ℓ p0 ⟨j.val, by have := j.isLt; omega⟩
        let lastJ : Fin top := ⟨top - 1, by omega⟩
        let xv : Fin top → Bool := fun j => x (varsTop j)
        let lastP : Fin (2 ^ lastJ.val) := ⟨prefixBinNat xv lastJ.val (by omega), prefixBinNat_lt xv _ _⟩
        have hrt : G.pathsFrom x (.inl (s1b p0 ⟨⟨0, htop1⟩, ⟨0, by positivity⟩⟩)) =
            G.pathsFrom x (.inl (s1b p0 ⟨lastJ, lastP⟩)) :=
          G.pathsFrom_readTree (s1b p0) varsTop x htop1
            (fun _ => rfl) (fun j p a h w => by simp [G, s1b, h])
        rw [hrt, G.pathsFrom_inl]
        have hnv_eq : 2 * lastP.val + (if xv lastJ then 1 else 0) = hiSec p0 := by
          have h1 : 2 * lastP.val + (if xv lastJ then 1 else 0) =
              prefixBinNat xv (lastJ.val + 1) (by omega) := rfl
          rw [h1]
          have h2 : ∀ (m : Nat) (hm : m ≤ top), m = top →
              prefixBinNat xv m hm = prefixBinNat xv top le_rfl := by
            intro m hm heq; subst heq; rfl
          rw [h2 (lastJ.val + 1) (by omega) (by dsimp [lastJ]; omega), prefixBinNat_eq_binNat]
        let d0 : Fin (2 ^ ℓ) := isaSecVal x p0
        have hd0_div : d0.val / 2 ^ bot = hiSec p0 := by
          have hs := hsec_split p0
          have hlt : loSec p0 < 2 ^ bot := binNat_lt _
          change (isaSecVal x p0).val / 2 ^ bot = hiSec p0
          rw [hs, Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt, Nat.add_zero]
        have hd0_mod : d0.val % 2 ^ bot = loSec p0 := by
          have hs := hsec_split p0
          have hlt : loSec p0 < 2 ^ bot := binNat_lt _
          change (isaSecVal x p0).val % 2 ^ bot = loSec p0
          rw [hs, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        have hnotlt : ¬ (lastJ.val + 1 < top) := by dsimp [lastJ]; omega
        rw [Finset.sum_eq_single (.inl (s2 d0))]
        · have ha1 : G.arc (x (G.var (s1b p0 ⟨lastJ, lastP⟩))) (s1b p0 ⟨lastJ, lastP⟩) (.inl (s2 d0)) = true := by
            change (if h : lastJ.val + 1 < top then _ else decide (d0.val / 2 ^ bot =
              2 * lastP.val + if xv lastJ then 1 else 0)) = true
            simp [hnotlt, hnv_eq, hd0_div]
          rw [ha1]; simp only [↓reduceIte, hs2 d0, hd0_mod, and_true]; rfl
        · intro w _ hne
          cases w with
          | inr _ => simp [G, s1b, hnotlt]
          | inl v =>
            rcases v with _ | (_ | (d | (_ | _)))
            · simp [G, s1b, hnotlt]
            · simp [G, s1b, hnotlt]
            · by_cases hdiv : d.val / 2 ^ bot = hiSec p0
              · have hmodne : d.val % 2 ^ bot ≠ loSec p0 := by
                  intro hmod; apply hne; congr 1; apply congrArg s2; apply Fin.ext
                  have hdm1 := Nat.div_add_mod d.val (2 ^ bot)
                  have hdm2 := Nat.div_add_mod d0.val (2 ^ bot)
                  rw [hdiv, hmod] at hdm1; rw [hd0_div, hd0_mod] at hdm2; omega
                change (if _ then G.pathsFrom x (.inl (s2 d)) else 0) = 0
                rw [hs2 d]; simp [hmodne]
              · have ha0 : G.arc (x (G.var (s1b p0 ⟨lastJ, lastP⟩)))
                    (s1b p0 ⟨lastJ, lastP⟩) (.inl (s2 d)) = false := by
                  change (if h : lastJ.val + 1 < top then _ else decide (d.val / 2 ^ bot =
                    2 * lastP.val + if xv lastJ then 1 else 0)) = false
                  simp [hnotlt, hnv_eq, hdiv]
                change (if G.arc (x (G.var (s1b p0 ⟨lastJ, lastP⟩))) (s1b p0 ⟨lastJ, lastP⟩)
                  (.inl (s2 d)) = true then _ else 0) = 0
                rw [ha0]; rfl
            · simp [G, s1b, hnotlt]
            · simp [G, s1b, hnotlt]
        · intro h; exact absurd (Finset.mem_univ _) h
      let lastJ : Fin k := ⟨k - 1, by omega⟩
      let xp : Fin k → Bool := fun j => x (isaPrimIdx k ℓ j)
      let lastP : Fin (2 ^ lastJ.val) := ⟨prefixBinNat xp lastJ.val (by omega), prefixBinNat_lt xp _ _⟩
      have hrt1 : G.pathsFrom x (.inl (s1a ⟨⟨0, hk⟩, ⟨0, by positivity⟩⟩)) =
          G.pathsFrom x (.inl (s1a ⟨lastJ, lastP⟩)) :=
        G.pathsFrom_readTree s1a (isaPrimIdx k ℓ) x hk
          (fun _ => rfl) (fun j p a h w => by simp [G, s1a, h])
      change G.pathsFrom x (.inl (s1a ⟨⟨0, hk⟩, ⟨0, by positivity⟩⟩)) = _
      rw [hrt1, G.pathsFrom_inl]
      have hnotlt : ¬ (lastJ.val + 1 < k) := by dsimp [lastJ]; omega
      have hnv_eq : 2 * lastP.val + (if xp lastJ then 1 else 0) = p0.val := by
        have h1 : 2 * lastP.val + (if xp lastJ then 1 else 0) =
            prefixBinNat xp (lastJ.val + 1) (by omega) := rfl
        rw [h1]
        have h2 : ∀ (m : Nat) (hm : m ≤ k), m = k → prefixBinNat xp m hm = prefixBinNat xp k le_rfl := by
          intro m hm heq; subst heq; rfl
        rw [h2 (lastJ.val + 1) (by omega) (by dsimp [lastJ]; omega), prefixBinNat_eq_binNat]
        rfl
      rw [Finset.sum_eq_single (.inl (s1b p0 ⟨⟨0, htop1⟩, ⟨0, by positivity⟩⟩))]
      · have ha1 : G.arc (x (G.var (s1a ⟨lastJ, lastP⟩))) (s1a ⟨lastJ, lastP⟩)
            (.inl (s1b p0 ⟨⟨0, htop1⟩, ⟨0, by positivity⟩⟩)) = true := by
          change (if h : lastJ.val + 1 < k then _ else
            decide ((Sum.inl (s1b p0 ⟨⟨0, htop1⟩, ⟨0, by positivity⟩⟩) : V ⊕ Bool) =
              Sum.inl (s1b ⟨2 * lastP.val + if xp lastJ then 1 else 0, _⟩
                ⟨⟨0, htop1⟩, ⟨0, by positivity⟩⟩))) = true
          simp only [hnotlt, ↓reduceDIte, decide_eq_true_eq]
          congr 2; exact Fin.ext hnv_eq.symm
        rw [ha1]; simp only [↓reduceIte]
        exact hs1b
      · intro w _ hne
        have ha0 : G.arc (x (G.var (s1a ⟨lastJ, lastP⟩))) (s1a ⟨lastJ, lastP⟩) w = false := by
          change (if h : lastJ.val + 1 < k then _ else decide (w =
            (Sum.inl (s1b ⟨2 * lastP.val + if xp lastJ then 1 else 0, _⟩
              ⟨⟨0, htop1⟩, ⟨0, by positivity⟩⟩) : V ⊕ Bool))) = false
          simp only [hnotlt, ↓reduceDIte, decide_eq_false_iff_not]
          intro hw; apply hne; rw [hw]; congr 2; exact Fin.ext hnv_eq
        rw [ha0]; rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    obtain ⟨P, hsz, hA, hpaths⟩ := G.exists_acyclic_vertexNBP
    have hcomp : P.ComputesNBP (isaFn k ℓ) ∧ P.ComputesPBP (isaFn k ℓ) :=
      VertexNBP.computesNBP_and_PBP_of_unique_path hA fun x => (hpaths x).trans (heval x)
    have hcard : P.size ≤ 2 ^ k * (2 ^ top + 2 ^ (bot + 1)) + 2 ^ ℓ := by
      rw [hsz, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
        Fintype.card_prod, Fintype.card_prod, card_readTree, card_readTree, card_invTree,
        card_invTree, Fintype.card_fin, Fintype.card_fin, Nat.mul_add]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ top := Nat.one_le_two_pow
      have h3 : 2 ≤ 2 ^ (bot + 1) := by have : 1 ≤ 2 ^ bot := Nat.one_le_two_pow; rw [pow_succ']; omega
      have h4 : 2 ≤ 2 ^ (k + 1) := by rw [pow_succ']; omega
      have h5 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      have h6 : 2 ^ k * (2 ^ top - 1) + 2 ^ k = 2 ^ k * 2 ^ top := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel h2]
      have h7 : 2 ^ k * (2 ^ (bot + 1) - 2) + 2 * 2 ^ k = 2 ^ k * 2 ^ (bot + 1) := by
        rw [Nat.mul_comm 2 (2 ^ k), ← Nat.mul_add, Nat.sub_add_cancel h3]
      omega
    have hreal : (P.size : ℝ) ≤ 3 * (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ) / 2) + (2 : ℝ) ^ ℓ := by
      have hc : (P.size : ℝ) ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ top + (2 : ℝ) ^ (bot + 1)) + (2 : ℝ) ^ ℓ := by
        exact_mod_cast hcard
      have hmid : (2 : ℝ) ^ top + (2 : ℝ) ^ (bot + 1) ≤ 3 * (2 : ℝ) ^ ((ℓ : ℝ) / 2) := by
        rcases Nat.even_or_odd ℓ with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have htop : top = t := by omega
          have hbot : bot = t := by omega
          have hdiv : ((t + t : Nat) : ℝ) / 2 = (t : ℝ) := by push_cast; ring
          rw [htop, hbot, hdiv, Real.rpow_natCast, pow_succ']; ring_nf; linarith
        · have htop : top = t + 1 := by omega
          have hbot : bot = t := by omega
          have hdiv : ((2 * t + 1 : Nat) : ℝ) / 2 = (t : ℝ) + (1 : ℝ) / 2 := by push_cast; ring
          rw [htop, hbot, hdiv, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
          have h43 : (4 : ℝ) ≤ 3 * (2 : ℝ) ^ ((1 : ℝ) / 2) := by
            have hsq : ((4 : ℝ)) ^ 2 ≤ (3 * (2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
              norm_num
            nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((1 : ℝ) / 2)]
          have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ t := by positivity
          rw [pow_succ']
          nlinarith
      have hsplit : (2 : ℝ) ^ ((k : ℝ) + (ℓ : ℝ) / 2) = (2 : ℝ) ^ k * (2 : ℝ) ^ ((ℓ : ℝ) / 2) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
      rw [hsplit]
      have hposk : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      nlinarith
    refine ⟨le_trans (Nat.cast_le.mpr (nbpMeasure_le P hcomp.1)) hreal,
      le_trans (Nat.cast_le.mpr (pbpMeasure_le P hcomp.2)) hreal,
      vertexNBPToModPBP P hA, fun x => (vertexNBPToModPBP_spec P hA x).2.trans (by rw [hcomp.2.2 x]),
      by simpa [vertexNBPToModPBP] using hreal⟩

/-- **Theorem 5.1 (Part 2: `BF` on `ISA_{k,ℓ}`):**
For all `k, ℓ ≥ 1`, `BF(ISA_{k,ℓ}) ≤ 7 * 2^k * 2^ℓ`. -/
theorem thm5_1_isa_bf (k ℓ : Nat) (_hk : 1 ≤ k) (_hℓ : 1 ≤ ℓ) :
    bfMeasure.cost (isaFn k ℓ) ≤ 7 * 2 ^ k * 2 ^ ℓ := by
  let n := isaLen k ℓ
  let F : Fin ℓ → B2Form n := fun j =>
    muxB2Form k (fun i => .var (isaPrimIdx k ℓ i)) (fun p => .var (isaSecIdx k ℓ p j))
  let D : B2Form n := muxB2Form ℓ F (fun d => .var (isaDataIdx k ℓ d))
  have hFsz : ∀ j, (F j).leafSize = 3 * 2 ^ k - 2 := by
    intro j
    have h : (F j).leafSize = _ := (lemma5_2_muxB2Form k (fun i => .var (isaPrimIdx k ℓ i))
      (fun p => .var (isaSecIdx k ℓ p j))).1
    simp only [B2Form.leafSize, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h
    have hs := sum_two_pow_succ_fin k
    have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hFeval : ∀ j x, (F j).eval x = x (isaSecIdx k ℓ (isaPrimVal x) j) := by
    intro j x
    have h := (lemma5_2_muxB2Form k (fun i => .var (isaPrimIdx k ℓ i))
      (fun p => .var (isaSecIdx k ℓ p j))).2 x
    simpa [F, B2Form.eval, isaPrimVal] using h
  have hDeval : D.eval = isaFn k ℓ := by
    funext x
    have h := (lemma5_2_muxB2Form ℓ F (fun d => .var (isaDataIdx k ℓ d))).2 x
    simpa [D, B2Form.eval, hFeval, isaFn, isaSecVal] using h
  have hDsz : D.leafSize ≤ 7 * 2 ^ k * 2 ^ ℓ := by
    have h : D.leafSize = _ := (lemma5_2_muxB2Form ℓ F (fun d => .var (isaDataIdx k ℓ d))).1
    simp only [B2Form.leafSize, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, hFsz, ← Finset.sum_mul] at h
    have hs := sum_two_pow_succ_fin ℓ
    have h2l : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ']
    have hle1 : (∑ i : Fin ℓ, 2 ^ (i.val + 1)) * (3 * 2 ^ k - 2) ≤ (2 * 2 ^ ℓ) * (3 * 2 ^ k) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ ℓ ≤ 2 ^ k * 2 ^ ℓ := Nat.le_mul_of_pos_left _ (by positivity)
    linarith
  exact le_trans (bfMeasure_le D hDeval) hDsz

/-- **Theorem 5.1 (Part 3: `δ-LNBF` on `ISA_{k,ℓ}`):**
For all `δ : Nat` and `k, ℓ ≥ 1`,
`LNBF_δ(ISA_{k,ℓ}) ≤ 12 * 2^k * max (2^(ℓ - δ)) ℓ + 3 * 2^ℓ`. -/
theorem thm5_1_isa_lnbf (δ k ℓ : Nat) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (lnbfMeasure δ).cost (isaFn k ℓ) ≤ 12 * 2 ^ k * max (2 ^ (ℓ - δ)) ℓ + 3 * 2 ^ ℓ := by
  by_cases hδ0 : δ = 0
  · subst hδ0
    rw [lnbfMeasure_zero_eq_bfMeasure]
    have hbf := thm5_1_isa_bf k ℓ hk hℓ
    have hle : 2 ^ ℓ ≤ max (2 ^ (ℓ - 0)) ℓ := by simp
    have hmul : 7 * 2 ^ k * 2 ^ ℓ ≤ 12 * 2 ^ k * max (2 ^ (ℓ - 0)) ℓ := by
      have h1 : 7 * 2 ^ k * 2 ^ ℓ ≤ 12 * 2 ^ k * 2 ^ ℓ :=
        Nat.mul_le_mul_right (2 ^ ℓ) (Nat.mul_le_mul_right (2 ^ k) (by decide))
      exact le_trans h1 (Nat.mul_le_mul_left _ hle)
    omega
  · let n := isaLen k ℓ
    let δ' := min δ ℓ
    have hδ'1 : 1 ≤ δ' := by omega
    have hδ'le : δ' ≤ δ := Nat.min_le_left δ ℓ
    have hδ'l : δ' ≤ ℓ := Nat.min_le_right δ ℓ
    let m := ℓ - δ'
    have hm_eq : m = ℓ - δ := by omega
    have hmd : m + δ' = ℓ := by omega
    let Vp : Fin (2 ^ k) → B2Form (n + δ) := fun p =>
      eqCheckB2Form δ' hδ'1
        (fun j => Fin.castAdd δ (isaSecIdx k ℓ p ⟨m + j.val, by have := j.isLt; omega⟩))
        (fun j => Fin.natAdd n ⟨j.val, by have := j.isLt; omega⟩)
    let V : B2Form (n + δ) :=
      muxB2Form k (fun i => .var (Fin.castAdd δ (isaPrimIdx k ℓ i))) Vp
    let sel : Fin ℓ → B2Form (n + δ) := fun j =>
      if h : j.val < m then
        muxB2Form k (fun i => .var (Fin.castAdd δ (isaPrimIdx k ℓ i)))
          (fun p => .var (Fin.castAdd δ (isaSecIdx k ℓ p j)))
      else
        .var (Fin.natAdd n ⟨j.val - m, by have := j.isLt; omega⟩)
    let D : B2Form (n + δ) := muxB2Form ℓ sel (fun d => .var (Fin.castAdd δ (isaDataIdx k ℓ d)))
    let φ : B2Form (n + δ) := .gate (· && ·) V D
    have hVpsz : ∀ p, (Vp p).leafSize = 4 * δ' := fun p => (lemma5_2_eqCheckB2Form _ _ _ _).1
    have hVsz : V.leafSize ≤ 6 * 2 ^ k * ℓ := by
      have h : V.leafSize = _ := (lemma5_2_muxB2Form k
        (fun i => .var (Fin.castAdd δ (isaPrimIdx k ℓ i))) Vp).1
      simp only [B2Form.leafSize, hVpsz, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at h
      have hs := sum_two_pow_succ_fin k
      have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      have h1 : 2 ^ k * (4 * δ') ≤ 2 ^ k * (4 * ℓ) := Nat.mul_le_mul_left _ (by omega)
      have h2 : 2 * 2 ^ k ≤ 2 ^ k * (2 * ℓ) := by
        calc 2 * 2 ^ k = 2 ^ k * 2 := by ring
          _ ≤ 2 ^ k * (2 * ℓ) := Nat.mul_le_mul_left _ (by omega)
      linarith
    have hselsz : ∀ j : Fin ℓ, (sel j).leafSize ≤ if j.val < m then 3 * 2 ^ k else 1 := by
      intro j
      by_cases hj : j.val < m
      · simp only [sel, hj, ↓reduceDIte, ↓reduceIte]
        have h := (lemma5_2_muxB2Form k (fun i => .var (Fin.castAdd δ (isaPrimIdx k ℓ i)))
          (fun p => .var (Fin.castAdd δ (isaSecIdx k ℓ p j)))).1
        simp only [B2Form.leafSize, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one] at h
        have hs := sum_two_pow_succ_fin k
        have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        omega
      · simp [sel, hj, B2Form.leafSize]
    have hDsz : D.leafSize ≤ 6 * 2 ^ k * 2 ^ m + 3 * 2 ^ ℓ := by
      have h : D.leafSize = _ := (lemma5_2_muxB2Form ℓ sel
        (fun d => .var (Fin.castAdd δ (isaDataIdx k ℓ d)))).1
      simp only [B2Form.leafSize, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at h
      have hsum_le : (∑ j : Fin ℓ, 2 ^ (j.val + 1) * (sel j).leafSize) ≤
          (∑ j : Fin ℓ, if j.val < m then 2 ^ (j.val + 1) * (3 * 2 ^ k) else 0) +
          (∑ j : Fin ℓ, 2 ^ (j.val + 1)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro j _
        have h1 := hselsz j
        by_cases hj : j.val < m
        · simp only [hj, ↓reduceIte] at h1 ⊢
          exact le_trans (Nat.mul_le_mul_left (2 ^ (j.val + 1)) h1) (Nat.le_add_right _ _)
        · simp only [hj, ↓reduceIte, zero_add] at h1 ⊢
          have := Nat.mul_le_mul_left (2 ^ (j.val + 1)) h1; simpa using this
      have hm_sum : (∑ j : Fin ℓ, if j.val < m then 2 ^ (j.val + 1) else 0) =
          ∑ j : Fin m, 2 ^ (j.val + 1) := by
        let emb : Fin m ↪ Fin ℓ :=
          ⟨fun j => ⟨j.val, by have := j.isLt; omega⟩,
            fun a b h => Fin.ext (congrArg (fun x : Fin ℓ => x.val) h)⟩
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun j : Fin ℓ => j.val < m) = Finset.univ.map emb := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
          constructor
          · intro hj; exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
          · rintro ⟨i, rfl⟩; exact i.isLt
        rw [hfilt, Finset.sum_map]; rfl
      have hterm1 : (∑ j : Fin ℓ, if j.val < m then 2 ^ (j.val + 1) * (3 * 2 ^ k) else 0) ≤
          6 * 2 ^ k * 2 ^ m := by
        have hfac : (∑ j : Fin ℓ, if j.val < m then 2 ^ (j.val + 1) * (3 * 2 ^ k) else 0) =
            (∑ j : Fin ℓ, if j.val < m then 2 ^ (j.val + 1) else 0) * (3 * 2 ^ k) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; by_cases hj : j.val < m <;> simp [hj]
        rw [hfac, hm_sum]
        have hs := sum_two_pow_succ_fin m
        have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
        have hle := Nat.mul_le_mul_right (3 * 2 ^ k) (by omega : ∑ j : Fin m, 2 ^ (j.val + 1) ≤ 2 * 2 ^ m)
        linarith
      have hterm2 : (∑ j : Fin ℓ, 2 ^ (j.val + 1)) ≤ 2 * 2 ^ ℓ := by
        have hs := sum_two_pow_succ_fin ℓ; have h2l : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ']
        omega
      omega
    have hcomp : ComputesLNBF φ (isaFn k ℓ) := by
      intro x
      unfold existentialProj
      have hiff : (∃ b : Fin δ → Bool, φ.eval (appendVec x b) = true) ↔ isaFn k ℓ x = true := by
        have hVeval : ∀ b : Fin δ → Bool,
            V.eval (appendVec x b) =
              decide (∀ j : Fin δ', x (isaSecIdx k ℓ (isaPrimVal x) ⟨m + j.val, by have := j.isLt; omega⟩) =
                b ⟨j.val, by have := j.isLt; omega⟩) := by
          intro b
          have h1 := (lemma5_2_muxB2Form k (fun i => .var (Fin.castAdd δ (isaPrimIdx k ℓ i))) Vp).2
            (appendVec x b)
          have hp : (⟨binNat (fun i : Fin k => (B2Form.var (Fin.castAdd δ (isaPrimIdx k ℓ i))).eval
              (appendVec x b)), binNat_lt _⟩ : Fin (2 ^ k)) = isaPrimVal x := by
            apply Fin.ext; simp [B2Form.eval, appendVec_castAdd, isaPrimVal]
          rw [h1, hp]
          have h2 := (lemma5_2_eqCheckB2Form δ' hδ'1
            (fun j => Fin.castAdd δ (isaSecIdx k ℓ (isaPrimVal x) ⟨m + j.val, by have := j.isLt; omega⟩))
            (fun j => Fin.natAdd (isaLen k ℓ) ⟨j.val, by have := j.isLt; omega⟩)).2 (appendVec x b)
          simp only [appendVec_castAdd, appendVec_natAdd] at h2
          exact h2
        have hDeval : ∀ b : Fin δ → Bool,
            (∀ j : Fin δ', x (isaSecIdx k ℓ (isaPrimVal x) ⟨m + j.val, by have := j.isLt; omega⟩) =
              b ⟨j.val, by have := j.isLt; omega⟩) →
            D.eval (appendVec x b) = isaFn k ℓ x := by
          intro b hb
          have h1 := (lemma5_2_muxB2Form ℓ sel (fun d => .var (Fin.castAdd δ (isaDataIdx k ℓ d)))).2
            (appendVec x b)
          rw [h1]
          have hbits : (fun j : Fin ℓ => (sel j).eval (appendVec x b)) =
              (fun j : Fin ℓ => x (isaSecIdx k ℓ (isaPrimVal x) j)) := by
            funext j
            by_cases hj : j.val < m
            · simp only [sel, hj, ↓reduceDIte]
              have h2 := (lemma5_2_muxB2Form k (fun i => .var (Fin.castAdd δ (isaPrimIdx k ℓ i)))
                (fun p => .var (Fin.castAdd δ (isaSecIdx k ℓ p j)))).2 (appendVec x b)
              simpa [B2Form.eval, appendVec_castAdd, isaPrimVal] using h2
            · simp only [sel, hj, ↓reduceDIte, B2Form.eval, appendVec_natAdd]
              have hjm : j.val - m < δ' := by have := j.isLt; omega
              have hbj := (hb ⟨j.val - m, hjm⟩).symm
              simpa [show m + (j.val - m) = j.val by omega] using hbj
          simp [B2Form.eval, appendVec_castAdd, hbits, isaFn, isaSecVal]
        constructor
        · rintro ⟨b, hb⟩
          simp only [φ, B2Form.eval, Bool.and_eq_true, hVeval, decide_eq_true_eq] at hb
          rw [hDeval b hb.1] at hb; exact hb.2
        · intro hfx
          let b₀ : Fin δ → Bool := fun j =>
            if h : j.val < δ' then x (isaSecIdx k ℓ (isaPrimVal x) ⟨m + j.val, by omega⟩) else false
          have hb₀ : ∀ j : Fin δ', x (isaSecIdx k ℓ (isaPrimVal x) ⟨m + j.val, by have := j.isLt; omega⟩) =
              b₀ ⟨j.val, by have := j.isLt; omega⟩ := by
            intro j; simp [b₀, j.isLt]
          refine ⟨b₀, ?_⟩
          simp only [φ, B2Form.eval, Bool.and_eq_true, hVeval, decide_eq_true_eq, hDeval b₀ hb₀]
          exact ⟨hb₀, hfx⟩
      cases hfx : isaFn k ℓ x
      · simp only [hfx, Bool.false_eq_true, iff_false] at hiff; simp [hiff]
      · simp only [hfx, iff_true] at hiff; simp [hiff]
    have hφsz : φ.leafSize ≤ 12 * 2 ^ k * max (2 ^ (ℓ - δ)) ℓ + 3 * 2 ^ ℓ := by
      have h1 : φ.leafSize = V.leafSize + D.leafSize := rfl
      have hmax1 : ℓ ≤ max (2 ^ (ℓ - δ)) ℓ := le_max_right _ _
      have hmax2 : 2 ^ m ≤ max (2 ^ (ℓ - δ)) ℓ := by rw [hm_eq]; exact le_max_left _ _
      have hm1 : 6 * 2 ^ k * ℓ ≤ 6 * 2 ^ k * max (2 ^ (ℓ - δ)) ℓ := Nat.mul_le_mul_left _ hmax1
      have hm2 : 6 * 2 ^ k * 2 ^ m ≤ 6 * 2 ^ k * max (2 ^ (ℓ - δ)) ℓ := Nat.mul_le_mul_left _ hmax2
      linarith
    exact le_trans (lnbfMeasure_le φ hcomp) hφsz

private theorem clog_linear_bound (d : Nat) (hd : 11 ≤ d) : 8 * Nat.clog 2 d ≤ 3 * d := by
  by_cases h16 : d ≤ 16
  · have hc : Nat.clog 2 d ≤ 4 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
    omega
  · by_cases h32 : d ≤ 32
    · have hc : Nat.clog 2 d ≤ 5 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
      omega
    · by_cases h64 : d ≤ 64
      · have hc : Nat.clog 2 d ≤ 6 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
        omega
      · have hstep : ∀ k : Nat, 6 ≤ k → 8 * (k + 1) ≤ 3 * 2 ^ k := by
          intro k hk
          induction k with
          | zero => omega
          | succ m ih =>
            by_cases hm6 : m < 6
            · have hm : m = 5 := by omega
              subst hm; decide
            · have ih' := ih (by omega)
              have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
              have hge : 64 ≤ 2 ^ m := by
                have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 6 ≤ m); simpa using this
              omega
        have hc7 : 7 ≤ Nat.clog 2 d := by
          by_contra hlt
          have hle : Nat.clog 2 d ≤ 6 := by omega
          have hpow := (Nat.clog_le_iff_le_pow (by decide)).mp hle
          omega
        have hlt_d : 2 ^ (Nat.clog 2 d - 1) < d := by
          by_contra hge
          have hle : d ≤ 2 ^ (Nat.clog 2 d - 1) := by omega
          have := (Nat.clog_le_iff_le_pow (by decide)).mpr hle
          omega
        have h8 := hstep (Nat.clog 2 d - 1) (by omega)
        have heq : Nat.clog 2 d - 1 + 1 = Nat.clog 2 d := by omega
        rw [heq] at h8
        omega

/-- Optimal block-width parameter bounds for BGMS '16 Theorem 5.1 (`LNBP_δ` & `BP`, `d ≥ 10`,
`[BGMS16-E6]`): `m = ⌊log₂(d - 2 ⌈log₂ d⌉)⌋` satisfies `1 ≤ m < d`, `d ≤ 8 · 2^m`, and
`d · 2^{m + 2^m} ≤ 2^d`. -/
theorem isa_optimal_m_bounds (d : Nat) (hd : 10 ≤ d) :
    let m := Nat.log 2 (d - 2 * Nat.clog 2 d)
    1 ≤ m ∧ m < d ∧ d ≤ 8 * 2 ^ m ∧ d * 2 ^ (m + 2 ^ m) ≤ 2 ^ d := by
  by_cases hd10 : d = 10
  · subst hd10; decide
  · have hd11 : 11 ≤ d := by omega
    dsimp only
    let c := Nat.clog 2 d
    let r := d - 2 * c
    let m := Nat.log 2 r
    have h8c : 8 * c ≤ 3 * d := clog_linear_bound d hd11
    have hr3 : 3 ≤ r := by omega
    have hm1 : 1 ≤ m := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ r)
    have hpow_le : 2 ^ m ≤ r := Nat.pow_log_le_self 2 (by omega)
    have hr_lt : r < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) r
    have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    have hd_le8 : d ≤ 8 * 2 ^ m := by omega
    have hd_lec : d ≤ 2 ^ c := Nat.le_pow_clog (by decide) d
    have hm_lt_c : m < c := by
      by_contra hge
      have h1 : 2 ^ c ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      have hc1 : 1 ≤ c := by
        by_contra h0; have hc0 : c = 0 := by omega
        rw [hc0] at hd_lec; omega
      omega
    have hsum_le : c + (m + 2 ^ m) ≤ d := by omega
    have hmd : m < d := by have := Nat.lt_two_pow_self (n := m); omega
    have hmul : d * 2 ^ (m + 2 ^ m) ≤ 2 ^ d := by
      calc d * 2 ^ (m + 2 ^ m)
          ≤ 2 ^ c * 2 ^ (m + 2 ^ m) := Nat.mul_le_mul_right _ hd_lec
        _ = 2 ^ (c + (m + 2 ^ m)) := (pow_add 2 c (m + 2 ^ m)).symm
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hsum_le
    exact ⟨hm1, hmd, hd_le8, hmul⟩

private theorem computesLNBP_of_detProg {n δ : Nat} (hn : 0 < n + δ) (f : BoolFn n)
    (P : DetProg (n + δ) Bool)
    (hiff : ∀ x : Fin n → Bool, (∃ b : Fin δ → Bool, P.eval (appendVec x b) = true) ↔ f x = true) :
    (lnbpMeasure δ).cost f ≤ Fintype.card P.V := by
  obtain ⟨B, hcard, hBev⟩ := P.exists_boolBP hn
  have hcomp : ComputesLNBP B f := by
    intro x; unfold existentialProj
    have h := hiff x
    simp only [← hBev] at h
    cases hfx : f x
    · simp only [hfx, Bool.false_eq_true, iff_false] at h; simp [h]
    · simp only [hfx, iff_true] at h; simp [h]
  exact hcard ▸ lnbpMeasure_le B hcomp

private theorem isaLNBP_le_case (δ k ℓ : Nat) (hk : 1 ≤ k) (_hℓ : 1 ≤ ℓ) (hle : ℓ ≤ δ) :
    (lnbpMeasure δ).cost (isaFn k ℓ) ≤ 2 ^ k * (3 * ℓ + 1) + 2 * 2 ^ ℓ := by
  let n := isaLen k ℓ
  let _ : Inhabited (Fin (2 ^ k)) := ⟨⟨0, Nat.two_pow_pos k⟩⟩
  let _ : Inhabited (Fin (2 ^ ℓ)) := ⟨⟨0, Nat.two_pow_pos ℓ⟩⟩
  let primV : Fin k → Fin (n + δ) := fun i => Fin.castAdd δ (isaPrimIdx k ℓ i)
  let bV : Fin ℓ → Fin (n + δ) := fun j => Fin.natAdd n ⟨j.val, by have := j.isLt; omega⟩
  let P₁ : DetProg (n + δ) Bool :=
    (DetProg.readTree k primV).bind fun p =>
      DetProg.eqCheck ℓ (fun j => Fin.castAdd δ (isaSecIdx k ℓ p j)) bV
  let P₂ : DetProg (n + δ) Bool :=
    (DetProg.readTree ℓ bV).bind fun d => DetProg.queryBit (Fin.castAdd δ (isaDataIdx k ℓ d))
  let P : DetProg (n + δ) Bool := (P₁.guardOpt P₂).map (fun o => o.getD false)
  have hiff : ∀ x : Fin n → Bool, (∃ b : Fin δ → Bool, P.eval (appendVec x b) = true) ↔ isaFn k ℓ x = true := by
    intro x
    have hev : ∀ b : Fin δ → Bool, P.eval (appendVec x b) =
        if (∀ j : Fin ℓ, x (isaSecIdx k ℓ (isaPrimVal x) j) = b ⟨j.val, by have := j.isLt; omega⟩) then
          x (isaDataIdx k ℓ ⟨binNat (fun j : Fin ℓ => b ⟨j.val, by have := j.isLt; omega⟩), binNat_lt _⟩)
        else false := by
      intro b
      dsimp only [P, P₁, P₂]
      rw [DetProg.eval_map, DetProg.eval_guardOpt, DetProg.eval_bind, DetProg.eval_readTree,
        DetProg.eval_eqCheck, DetProg.eval_bind, DetProg.eval_readTree, DetProg.eval_queryBit]
      have hp : (⟨binNat (fun j : Fin k => appendVec x b (primV j)), binNat_lt _⟩ : Fin (2 ^ k)) =
          isaPrimVal x := by apply Fin.ext; simp [primV, appendVec_castAdd, isaPrimVal]
      rw [hp]
      have hc1 : ∀ j : Fin ℓ, appendVec x b (Fin.castAdd δ (isaSecIdx k ℓ (isaPrimVal x) j)) =
          x (isaSecIdx k ℓ (isaPrimVal x) j) := fun j => appendVec_castAdd x b _
      have hc2 : ∀ j : Fin ℓ, appendVec x b (bV j) = b ⟨j.val, by have := j.isLt; omega⟩ :=
        fun j => appendVec_natAdd x b _
      simp only [hc1, hc2, appendVec_castAdd]
      by_cases hall : ∀ j : Fin ℓ, x (isaSecIdx k ℓ (isaPrimVal x) j) = b ⟨j.val, by have := j.isLt; omega⟩
      · simp [hall]
      · simp [hall]
    constructor
    · rintro ⟨b, hb⟩; rw [hev b] at hb
      split_ifs at hb with hall
      have hsec : (⟨binNat (fun j : Fin ℓ => b ⟨j.val, by have := j.isLt; omega⟩), binNat_lt _⟩ : Fin (2 ^ ℓ)) =
          isaSecVal x (isaPrimVal x) := by
        apply Fin.ext; change binNat _ = binNat _; congr 1; funext j; exact (hall j).symm
      rw [hsec] at hb; exact hb
    · intro hfx
      let b₀ : Fin δ → Bool := fun j =>
        if h : j.val < ℓ then x (isaSecIdx k ℓ (isaPrimVal x) ⟨j.val, h⟩) else false
      have hall : ∀ j : Fin ℓ, x (isaSecIdx k ℓ (isaPrimVal x) j) = b₀ ⟨j.val, by have := j.isLt; omega⟩ := by
        intro j; simp [b₀, j.isLt]
      refine ⟨b₀, ?_⟩
      rw [hev b₀]; simp only [eq_true hall, ↓reduceIte]
      have hsec : (⟨binNat (fun j : Fin ℓ => b₀ ⟨j.val, by have := j.isLt; omega⟩), binNat_lt _⟩ : Fin (2 ^ ℓ)) =
          isaSecVal x (isaPrimVal x) := by
        apply Fin.ext; change binNat _ = binNat _; congr 1; funext j; exact (hall j).symm
      rw [hsec]; exact hfx
  have hpos : 0 < n + δ := by dsimp [n, isaLen]; positivity
  have hle_cost := computesLNBP_of_detProg hpos (isaFn k ℓ) P hiff
  have hcard : Fintype.card P.V ≤ 2 ^ k * (3 * ℓ + 1) + 2 * 2 ^ ℓ := by
    dsimp only [P, P₁, P₂]
    rw [DetProg.card_map, DetProg.card_guardOpt, DetProg.card_bind, DetProg.card_bind]
    simp only [DetProg.card_readTree, DetProg.card_eqCheck, DetProg.card_queryBit, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow; have h2 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    rw [Nat.mul_add, Nat.mul_one]; omega
  exact le_trans hle_cost hcard

private theorem isaLNBP_small_d_case (δ k ℓ : Nat) (hk : 1 ≤ k) (hgt : δ < ℓ) :
    (lnbpMeasure δ).cost (isaFn k ℓ) ≤
      2 ^ k * (3 * δ + 2 ^ (ℓ - δ)) + 2 * 2 ^ ℓ - 2 ^ (ℓ - δ) := by
  let n := isaLen k ℓ
  let d := ℓ - δ
  have hdδ : d + δ = ℓ := by omega
  let _ : Inhabited (Fin (2 ^ k)) := ⟨⟨0, Nat.two_pow_pos k⟩⟩
  let _ : Inhabited (Fin (2 ^ d)) := ⟨⟨0, Nat.two_pow_pos d⟩⟩
  let _ : Inhabited (Fin (2 ^ δ)) := ⟨⟨0, Nat.two_pow_pos δ⟩⟩
  let primV : Fin k → Fin (n + δ) := fun i => Fin.castAdd δ (isaPrimIdx k ℓ i)
  let bV : Fin δ → Fin (n + δ) := fun j => Fin.natAdd n j
  let combineIdx (u : Fin (2 ^ d)) (v : Fin (2 ^ δ)) : Fin (2 ^ ℓ) :=
    ⟨u.val * 2 ^ δ + v.val, by
      have hu := u.isLt; have hv := v.isLt
      have hmul : (u.val + 1) * 2 ^ δ ≤ 2 ^ d * 2 ^ δ := Nat.mul_le_mul_right _ hu
      have hpow : 2 ^ d * 2 ^ δ = 2 ^ ℓ := by rw [← pow_add, hdδ]
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩
  let P₁ : DetProg (n + δ) (Option (Fin (2 ^ d))) :=
    (DetProg.readTree k primV).bind fun p =>
      (DetProg.eqCheck δ (fun j => Fin.castAdd δ (isaSecIdx k ℓ p ⟨d + j.val, by have := j.isLt; omega⟩)) bV).guardOpt
        (DetProg.readTree d (fun j => Fin.castAdd δ (isaSecIdx k ℓ p ⟨j.val, by have := j.isLt; omega⟩)))
  let P₂ : DetProg (n + δ) (Option Bool) :=
    P₁.bindOpt fun u =>
      ((DetProg.readTree δ bV).bind fun v =>
        DetProg.queryBit (Fin.castAdd δ (isaDataIdx k ℓ (combineIdx u v)))).map some
  let P : DetProg (n + δ) Bool := P₂.map (fun o => o.getD false)
  have hiff : ∀ x : Fin n → Bool, (∃ b : Fin δ → Bool, P.eval (appendVec x b) = true) ↔ isaFn k ℓ x = true := by
    intro x
    let p0 := isaPrimVal x
    let y : Fin ℓ → Bool := fun j => x (isaSecIdx k ℓ p0 j)
    have hev : ∀ b : Fin δ → Bool, P.eval (appendVec x b) =
        if (∀ j : Fin δ, x (isaSecIdx k ℓ p0 ⟨d + j.val, by have := j.isLt; omega⟩) = b j) then
          isaFn k ℓ x else false := by
      intro b
      dsimp only [P, P₂, P₁]
      rw [DetProg.eval_map, DetProg.eval_bindOpt, DetProg.eval_bind, DetProg.eval_readTree,
        DetProg.eval_guardOpt, DetProg.eval_eqCheck]
      have hp : (⟨binNat (fun j : Fin k => appendVec x b (primV j)), binNat_lt _⟩ : Fin (2 ^ k)) = p0 := by
        apply Fin.ext; simp [primV, appendVec_castAdd, p0, isaPrimVal]
      rw [hp]
      have hc1 : ∀ j : Fin δ, appendVec x b (Fin.castAdd δ (isaSecIdx k ℓ p0 ⟨d + j.val, by have := j.isLt; omega⟩)) =
          x (isaSecIdx k ℓ p0 ⟨d + j.val, by have := j.isLt; omega⟩) := fun j => appendVec_castAdd x b _
      have hc2 : ∀ j : Fin δ, appendVec x b (bV j) = b j := fun j => appendVec_natAdd x b _
      simp only [hc1, hc2]
      by_cases hall : ∀ j : Fin δ, x (isaSecIdx k ℓ p0 ⟨d + j.val, by have := j.isLt; omega⟩) = b j
      · simp only [eq_true hall, decide_true, ↓reduceIte, Option.bind_some, DetProg.eval_map,
          DetProg.eval_bind, DetProg.eval_readTree, DetProg.eval_queryBit, Option.getD_some,
          appendVec_castAdd]
        unfold isaFn; congr 2; apply Fin.ext
        have hsp := sliceBinNat_split y 0 d δ (by omega)
        have hL : sliceBinNat y 0 (d + δ) (by omega) = (isaSecVal x p0).val := by
          have hgen : ∀ (L : Nat) (hL : 0 + L ≤ ℓ), L = ℓ → sliceBinNat y 0 L hL = binNat y := by
            intro L hL heq; subst heq; unfold sliceBinNat; simp
          exact hgen (d + δ) (by omega) hdδ
        have hhi : sliceBinNat y 0 d (by omega) =
            binNat (fun j : Fin d => x (isaSecIdx k ℓ p0 ⟨j.val, by have := j.isLt; omega⟩)) := by
          unfold sliceBinNat; simp [y]
        have hlo : sliceBinNat y (0 + d) δ (by omega) = binNat (fun j : Fin δ => appendVec x b (bV j)) := by
          unfold sliceBinNat; simp only [Nat.zero_add, bV, appendVec_natAdd]
          congr 1; funext j; exact hall j
        rw [hL, hhi, hlo] at hsp; exact hsp.symm
      · simp [hall]
    constructor
    · rintro ⟨b, hb⟩; rw [hev b] at hb; split_ifs at hb with hall; exact hb
    · intro hfx
      let b₀ : Fin δ → Bool := fun j => x (isaSecIdx k ℓ p0 ⟨d + j.val, by have := j.isLt; omega⟩)
      refine ⟨b₀, ?_⟩; rw [hev b₀]; simp [b₀, hfx]
  have hpos : 0 < n + δ := by dsimp [n, isaLen]; positivity
  have hle_cost := computesLNBP_of_detProg hpos (isaFn k ℓ) P hiff
  have hcard : Fintype.card P.V ≤ 2 ^ k * (3 * δ + 2 ^ d) + 2 * 2 ^ ℓ - 2 ^ d := by
    dsimp only [P, P₂, P₁]
    rw [DetProg.card_map, DetProg.card_bindOpt, DetProg.card_bind]
    simp only [DetProg.card_guardOpt, DetProg.card_map, DetProg.card_bind, DetProg.card_readTree,
      DetProg.card_eqCheck, DetProg.card_queryBit, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow; have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h3 : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
    have h4 : 2 ^ k * (3 * δ + (2 ^ d - 1)) + 2 ^ k = 2 ^ k * (3 * δ + 2 ^ d) := by
      calc 2 ^ k * (3 * δ + (2 ^ d - 1)) + 2 ^ k
          = 2 ^ k * (3 * δ + (2 ^ d - 1) + 1) := by ring
        _ = 2 ^ k * (3 * δ + 2 ^ d) := by congr 1; omega
    have h5 : 2 ^ d * (2 ^ δ - 1 + 2 ^ δ) + 2 ^ d = 2 * 2 ^ ℓ := by
      have h2l : 2 ^ d * 2 ^ δ = 2 ^ ℓ := by rw [← pow_add, hdδ]
      calc 2 ^ d * (2 ^ δ - 1 + 2 ^ δ) + 2 ^ d
          = 2 ^ d * (2 ^ δ - 1 + 1 + 2 ^ δ) := by ring
        _ = 2 ^ d * (2 ^ δ + 2 ^ δ) := by rw [Nat.sub_add_cancel h3]
        _ = 2 * (2 ^ d * 2 ^ δ) := by ring
        _ = 2 * 2 ^ ℓ := by rw [h2l]
    omega
  exact le_trans hle_cost hcard

private theorem isaLNBP_split_m_case (δ k ℓ m : Nat) (hk : 1 ≤ k) (_hm : 1 ≤ m) (hmd : δ + m < ℓ) :
    (lnbpMeasure δ).cost (isaFn k ℓ) ≤
      2 ^ k * (3 * δ + 2 ^ (ℓ - δ - m) + 2 ^ m * 2 ^ (2 ^ m)) + 2 ^ (ℓ - m) * 2 ^ (2 ^ m) := by
  let n := isaLen k ℓ
  let d := ℓ - δ
  let dm := d - m
  let lm := ℓ - m
  let M := 2 ^ m
  have hdmδ : dm + δ = lm := by omega
  have hmlm : m + lm = ℓ := by omega
  let _ : Inhabited (Fin (2 ^ k)) := ⟨⟨0, Nat.two_pow_pos k⟩⟩
  let _ : Inhabited (Fin (2 ^ dm)) := ⟨⟨0, Nat.two_pow_pos dm⟩⟩
  let _ : Inhabited (Fin (2 ^ δ)) := ⟨⟨0, Nat.two_pow_pos δ⟩⟩
  let _ : Inhabited (Fin (2 ^ lm)) := ⟨⟨0, Nat.two_pow_pos lm⟩⟩
  let _ : Inhabited (Fin (2 ^ M)) := ⟨⟨0, Nat.two_pow_pos M⟩⟩
  let _ : Inhabited (Fin M) := ⟨⟨0, Nat.two_pow_pos m⟩⟩
  let primV : Fin k → Fin (n + δ) := fun i => Fin.castAdd δ (isaPrimIdx k ℓ i)
  let bV : Fin δ → Fin (n + δ) := fun j => Fin.natAdd n j
  let combineUV (u : Fin (2 ^ dm)) (v : Fin (2 ^ δ)) : Fin (2 ^ lm) :=
    ⟨u.val * 2 ^ δ + v.val, by
      have hu := u.isLt; have hv := v.isLt
      have hmul : (u.val + 1) * 2 ^ δ ≤ 2 ^ dm * 2 ^ δ := Nat.mul_le_mul_right _ hu
      have hpow : 2 ^ dm * 2 ^ δ = 2 ^ lm := by rw [← pow_add, hdmδ]
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩
  let dataIdxOf (uv : Fin (2 ^ lm)) (q : Fin M) : Fin (2 ^ ℓ) :=
    ⟨q.val * 2 ^ lm + uv.val, by
      have hq := q.isLt; have huv := uv.isLt
      have hmul : (q.val + 1) * 2 ^ lm ≤ M * 2 ^ lm := Nat.mul_le_mul_right _ hq
      have hpow : M * 2 ^ lm = 2 ^ ℓ := by dsimp only [M]; rw [← pow_add, hmlm]
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩
  let P₁ : DetProg (n + δ) (Option (Fin (2 ^ dm))) :=
    (DetProg.readTree k primV).bind fun p =>
      (DetProg.eqCheck δ (fun j => Fin.castAdd δ (isaSecIdx k ℓ p ⟨d + j.val, by have := j.isLt; omega⟩)) bV).guardOpt
        (DetProg.readTree dm (fun j => Fin.castAdd δ (isaSecIdx k ℓ p ⟨m + j.val, by have := j.isLt; omega⟩)))
  let P₂ : DetProg (n + δ) (Option (Fin (2 ^ lm))) :=
    P₁.bindOpt fun u => (DetProg.readTree δ bV).map fun v => some (combineUV u v)
  let P₃ : DetProg (n + δ) (Option (Fin (2 ^ M))) :=
    P₂.bindOpt fun uv =>
      (DetProg.readTree M (fun q => Fin.castAdd δ (isaDataIdx k ℓ (dataIdxOf uv q)))).map some
  let P₄ : DetProg (n + δ) (Option Bool) :=
    P₃.bindOpt fun tbl =>
      ((DetProg.readTree k primV).bind fun p =>
        (DetProg.readTree m (fun j => Fin.castAdd δ (isaSecIdx k ℓ p ⟨j.val, by have := j.isLt; omega⟩))).map
          fun q => natToBits M tbl.val q).map some
  let P : DetProg (n + δ) Bool := P₄.map (fun o => o.getD false)
  have hiff : ∀ x : Fin n → Bool, (∃ b : Fin δ → Bool, P.eval (appendVec x b) = true) ↔ isaFn k ℓ x = true := by
    intro x
    let p0 := isaPrimVal x
    let y : Fin ℓ → Bool := fun j => x (isaSecIdx k ℓ p0 j)
    have hev : ∀ b : Fin δ → Bool, P.eval (appendVec x b) =
        if (∀ j : Fin δ, x (isaSecIdx k ℓ p0 ⟨d + j.val, by have := j.isLt; omega⟩) = b j) then
          isaFn k ℓ x else false := by
      intro b
      dsimp only [P, P₄, P₃, P₂, P₁]
      rw [DetProg.eval_map, DetProg.eval_bindOpt, DetProg.eval_bindOpt, DetProg.eval_bindOpt,
        DetProg.eval_bind, DetProg.eval_readTree, DetProg.eval_guardOpt, DetProg.eval_eqCheck]
      have hp : (⟨binNat (fun j : Fin k => appendVec x b (primV j)), binNat_lt _⟩ : Fin (2 ^ k)) = p0 := by
        apply Fin.ext; simp [primV, appendVec_castAdd, p0, isaPrimVal]
      rw [hp]
      have hc1 : ∀ j : Fin δ, appendVec x b (Fin.castAdd δ (isaSecIdx k ℓ p0 ⟨d + j.val, by have := j.isLt; omega⟩)) =
          x (isaSecIdx k ℓ p0 ⟨d + j.val, by have := j.isLt; omega⟩) := fun j => appendVec_castAdd x b _
      have hc2 : ∀ j : Fin δ, appendVec x b (bV j) = b j := fun j => appendVec_natAdd x b _
      simp only [hc1, hc2]
      by_cases hall : ∀ j : Fin δ, x (isaSecIdx k ℓ p0 ⟨d + j.val, by have := j.isLt; omega⟩) = b j
      · simp only [eq_true hall, decide_true, ↓reduceIte, Option.bind_some, DetProg.eval_map,
          DetProg.eval_bind, DetProg.eval_readTree, Option.getD_some, hp]
        let u0 : Fin (2 ^ dm) := ⟨binNat (fun j : Fin dm => appendVec x b
          (Fin.castAdd δ (isaSecIdx k ℓ p0 ⟨m + j.val, by have := j.isLt; omega⟩))), binNat_lt _⟩
        let v0 : Fin (2 ^ δ) := ⟨binNat (fun j : Fin δ => appendVec x b (bV j)), binNat_lt _⟩
        let uv0 : Fin (2 ^ lm) := combineUV u0 v0
        let q0 : Fin M := ⟨binNat (fun j : Fin m => appendVec x b
          (Fin.castAdd δ (isaSecIdx k ℓ p0 ⟨j.val, by have := j.isLt; omega⟩))), binNat_lt _⟩
        change natToBits M (binNat (fun q : Fin M =>
            appendVec x b (Fin.castAdd δ (isaDataIdx k ℓ (dataIdxOf uv0 q))))) q0 =
          isaFn k ℓ x
        rw [natToBits_binNat, appendVec_castAdd]
        unfold isaFn; congr 2; apply Fin.ext
        have hsp1 := sliceBinNat_split y 0 m lm (by omega)
        have hsp2 := sliceBinNat_split y m dm δ (by omega)
        have hL1 : sliceBinNat y 0 (m + lm) (by omega) = (isaSecVal x p0).val := by
          have hgen : ∀ (L : Nat) (hL : 0 + L ≤ ℓ), L = ℓ → sliceBinNat y 0 L hL = binNat y := by
            intro L hL heq; subst heq; unfold sliceBinNat; simp
          exact hgen (m + lm) (by omega) hmlm
        have hL2 : sliceBinNat y m (dm + δ) (by omega) = sliceBinNat y m lm (by omega) := by
          have hgen : ∀ (L₁ L₂ : Nat) (h₁ : m + L₁ ≤ ℓ) (h₂ : m + L₂ ≤ ℓ),
              L₁ = L₂ → sliceBinNat y m L₁ h₁ = sliceBinNat y m L₂ h₂ := by
            intro L₁ L₂ h₁ h₂ heq; subst heq; rfl
          exact hgen _ _ _ _ hdmδ
        have hq : sliceBinNat y 0 m (by omega) = q0.val := by unfold sliceBinNat; simp [y, q0, appendVec_castAdd]
        have hu : sliceBinNat y m dm (by omega) = u0.val := by unfold sliceBinNat; simp [y, u0, appendVec_castAdd]
        have hv : sliceBinNat y (m + dm) δ (by omega) = v0.val := by
          unfold sliceBinNat; simp only [v0, bV, appendVec_natAdd]
          congr 1; funext j; dsimp only [y]
          have hidx : (⟨m + dm + j.val, by have := j.isLt; omega⟩ : Fin ℓ) =
              ⟨d + j.val, by have := j.isLt; omega⟩ := Fin.ext (by dsimp only [dm, d]; omega)
          rw [hidx]; exact hall j
        have huv : sliceBinNat y (0 + m) lm (by omega) = uv0.val := by
          simp only [Nat.zero_add]; rw [← hL2, hsp2, hu, hv]
        rw [hL1, hq, huv] at hsp1; exact hsp1.symm
      · simp [hall]
    constructor
    · rintro ⟨b, hb⟩; rw [hev b] at hb; split_ifs at hb with hall; exact hb
    · intro hfx
      let b₀ : Fin δ → Bool := fun j => x (isaSecIdx k ℓ p0 ⟨d + j.val, by have := j.isLt; omega⟩)
      refine ⟨b₀, ?_⟩; rw [hev b₀]; simp [b₀, hfx]
  have hpos : 0 < n + δ := by dsimp [n, isaLen]; positivity
  have hle_cost := computesLNBP_of_detProg hpos (isaFn k ℓ) P hiff
  have hcard : Fintype.card P.V ≤ 2 ^ k * (3 * δ + 2 ^ dm + M * 2 ^ M) + 2 ^ lm * 2 ^ M := by
    dsimp only [P, P₄, P₃, P₂, P₁]
    rw [DetProg.card_map, DetProg.card_bindOpt, DetProg.card_bindOpt, DetProg.card_bindOpt, DetProg.card_bind]
    simp only [DetProg.card_guardOpt, DetProg.card_map, DetProg.card_bind, DetProg.card_readTree,
      DetProg.card_eqCheck, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow; have h2 : 1 ≤ 2 ^ dm := Nat.one_le_two_pow
    have h3 : 1 ≤ 2 ^ δ := Nat.one_le_two_pow; have h4 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    have h5 : 1 ≤ M := Nat.one_le_two_pow
    have h6 : 2 ^ k * (3 * δ + (2 ^ dm - 1)) + 2 ^ k = 2 ^ k * (3 * δ + 2 ^ dm) := by
      calc 2 ^ k * (3 * δ + (2 ^ dm - 1)) + 2 ^ k
          = 2 ^ k * (3 * δ + (2 ^ dm - 1) + 1) := by ring
        _ = 2 ^ k * (3 * δ + 2 ^ dm) := by congr 1; omega
    have h7 : 2 ^ dm * (2 ^ δ - 1) + 2 ^ dm = 2 ^ lm := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel h3, ← pow_add, hdmδ]
    have h8 : 2 ^ lm * (2 ^ M - 1) + 2 ^ lm = 2 ^ lm * 2 ^ M := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel h4]
    have h9 : 2 ^ M * (2 ^ k - 1 + 2 ^ k * (M - 1)) + 2 ^ M = 2 ^ k * (M * 2 ^ M) := by
      calc 2 ^ M * (2 ^ k - 1 + 2 ^ k * (M - 1)) + 2 ^ M
          = 2 ^ M * (2 ^ k - 1 + 1 + 2 ^ k * (M - 1)) := by ring
        _ = 2 ^ M * (2 ^ k + 2 ^ k * (M - 1)) := by rw [Nat.sub_add_cancel h1]
        _ = 2 ^ M * (2 ^ k * (1 + (M - 1))) := by ring
        _ = 2 ^ M * (2 ^ k * M) := by congr 2; omega
        _ = 2 ^ k * (M * 2 ^ M) := by ring
    have hMeq : 2 ^ m = M := rfl
    have hdist : 2 ^ k * (3 * δ + 2 ^ dm + M * 2 ^ M) = 2 ^ k * (3 * δ + 2 ^ dm) + 2 ^ k * (M * 2 ^ M) := by
      ring
    rw [hMeq, hdist]; omega
  exact le_trans hle_cost hcard

/-- **Theorem 5.1 (Part 4: `δ-LNBP` on `ISA_{k,ℓ}`, `[BGMS16-E6]`):**
For all `δ : Nat` and `k, ℓ ≥ 1`:
- if `ℓ ≤ δ`, `LNBP_δ(ISA_{k,ℓ}) ≤ 2^k * (3 * ℓ + 1) + 2 * 2^ℓ`;
- if `δ < ℓ`, `LNBP_δ(ISA_{k,ℓ}) ≤ 12 * 2^k * max (2^(ℓ - δ) / (ℓ - δ)) ℓ + 2^(2 * ℓ - δ) / (ℓ - δ)`. -/
theorem thm5_1_isa_lnbp (δ k ℓ : Nat) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (ℓ ≤ δ → (lnbpMeasure δ).cost (isaFn k ℓ) ≤ 2 ^ k * (3 * ℓ + 1) + 2 * 2 ^ ℓ) ∧
    (δ < ℓ → (((lnbpMeasure δ).cost (isaFn k ℓ) : ℝ) ≤
      12 * (2 : ℝ) ^ k * max ((2 : ℝ) ^ (ℓ - δ) / ((ℓ - δ : Nat) : ℝ)) (ℓ : ℝ) +
      (2 : ℝ) ^ (2 * ℓ - δ) / ((ℓ - δ : Nat) : ℝ))) := by
  refine ⟨fun hle => isaLNBP_le_case δ k ℓ hk hℓ hle, fun hgt => ?_⟩
  let d := ℓ - δ
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have h2l_split : (2 : ℝ) ^ (2 * ℓ - δ) = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ d := by
    rw [← pow_add]; congr 1; omega
  by_cases hd9 : d ≤ 9
  · have hraw := isaLNBP_small_d_case δ k ℓ hk hgt
    have hnat : (lnbpMeasure δ).cost (isaFn k ℓ) ≤ 2 ^ k * (3 * δ + 2 ^ d) + 2 * 2 ^ ℓ :=
      le_trans hraw (Nat.sub_le _ _)
    have hcast : (((lnbpMeasure δ).cost (isaFn k ℓ) : ℝ)) ≤
        (2 : ℝ) ^ k * (3 * (δ : ℝ) + (2 : ℝ) ^ d) + 2 * (2 : ℝ) ^ ℓ := by exact_mod_cast hnat
    have h1 : (2 : ℝ) ^ d ≤ 9 * ((2 : ℝ) ^ d / (d : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hd_pos]
      have hd9r : (d : ℝ) ≤ 9 := by exact_mod_cast hd9
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
    have h2 : 3 * (δ : ℝ) ≤ 3 * (ℓ : ℝ) := by
      have : (δ : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_of_lt hgt
      linarith
    have h2d : 2 * d ≤ 2 ^ d := by
      have : ∀ t : Nat, 1 ≤ t → 2 * t ≤ 2 ^ t := by
        intro t ht; induction t with
        | zero => omega
        | succ m ih =>
          by_cases hm : m = 0
          · subst hm; decide
          · have ih' := ih (by omega); have h2p : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
            omega
      exact this d hd1
    have h3 : 2 * (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (2 * ℓ - δ) / (d : ℝ) := by
      rw [h2l_split, le_div_iff₀ hd_pos]
      have h2dr : 2 * (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast h2d
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ℓ]
    have hmax1 : (2 : ℝ) ^ d / (d : ℝ) ≤ max ((2 : ℝ) ^ d / (d : ℝ)) (ℓ : ℝ) := le_max_left _ _
    have hmax2 : (ℓ : ℝ) ≤ max ((2 : ℝ) ^ d / (d : ℝ)) (ℓ : ℝ) := le_max_right _ _
    have hpk : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    nlinarith
  · have hd10 : 10 ≤ d := by omega
    obtain ⟨hm1, hmd, hd8, hmul⟩ := isa_optimal_m_bounds d hd10
    let m := Nat.log 2 (d - 2 * Nat.clog 2 d)
    have hraw := isaLNBP_split_m_case δ k ℓ m hk hm1 (by omega)
    have hcast : (((lnbpMeasure δ).cost (isaFn k ℓ) : ℝ)) ≤
        (2 : ℝ) ^ k * (3 * (δ : ℝ) + (2 : ℝ) ^ (d - m) + (2 : ℝ) ^ m * (2 : ℝ) ^ (2 ^ m)) +
        (2 : ℝ) ^ (ℓ - m) * (2 : ℝ) ^ (2 ^ m) := by exact_mod_cast hraw
    have h1 : (2 : ℝ) ^ (d - m) ≤ 8 * ((2 : ℝ) ^ d / (d : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hd_pos]
      have hd8r : (d : ℝ) ≤ 8 * (2 : ℝ) ^ m := by exact_mod_cast hd8
      have hpow : (2 : ℝ) ^ (d - m) * (2 : ℝ) ^ m = (2 : ℝ) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hmd)]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (d - m)]
    have h2 : (2 : ℝ) ^ m * (2 : ℝ) ^ (2 ^ m) ≤ (2 : ℝ) ^ d / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      have hmr : (d : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (2 ^ m)) ≤ (2 : ℝ) ^ d := by
        have h' : d * (2 ^ m * 2 ^ (2 ^ m)) ≤ 2 ^ d := by simpa [pow_add] using hmul
        exact_mod_cast h'
      linarith
    have h3 : (2 : ℝ) ^ (ℓ - m) * (2 : ℝ) ^ (2 ^ m) ≤ (2 : ℝ) ^ (2 * ℓ - δ) / (d : ℝ) := by
      rw [h2l_split, le_div_iff₀ hd_pos]
      have hpow : (2 : ℝ) ^ (ℓ - m) * (2 : ℝ) ^ m = (2 : ℝ) ^ ℓ := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.one_le_two_pow (n := m)
      have h4 : (2 : ℝ) ^ (ℓ - m) ≤ (2 : ℝ) ^ ℓ := by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (ℓ - m)]
      have h5 : (d : ℝ) * (2 : ℝ) ^ (2 ^ m) ≤ (2 : ℝ) ^ d := by
        have h' : d * 2 ^ (2 ^ m) ≤ d * 2 ^ (m + 2 ^ m) :=
          Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) (by omega))
        exact_mod_cast le_trans h' hmul
      calc ((2 : ℝ) ^ (ℓ - m) * (2 : ℝ) ^ (2 ^ m)) * (d : ℝ)
          = (2 : ℝ) ^ (ℓ - m) * ((d : ℝ) * (2 : ℝ) ^ (2 ^ m)) := by ring
        _ ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ d := mul_le_mul h4 h5 (by positivity) (by positivity)
    have hδl : 3 * (δ : ℝ) ≤ 3 * (ℓ : ℝ) := by
      have : (δ : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_of_lt hgt
      linarith
    have hmax1 : (2 : ℝ) ^ d / (d : ℝ) ≤ max ((2 : ℝ) ^ d / (d : ℝ)) (ℓ : ℝ) := le_max_left _ _
    have hmax2 : (ℓ : ℝ) ≤ max ((2 : ℝ) ^ d / (d : ℝ)) (ℓ : ℝ) := le_max_right _ _
    have hpk : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    nlinarith

/-- **Theorem 5.1 (Part 5: `BP` on `ISA_{k,ℓ}`, `[BGMS16-E6]`):**
For all `k, ℓ ≥ 1`, `BP(ISA_{k,ℓ}) ≤ 9 * 2^(k + ℓ) / ℓ + 2^(2 * ℓ) / ℓ`. -/
theorem thm5_1_isa_bp (k ℓ : Nat) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (bpMeasure.cost (isaFn k ℓ) : ℝ) ≤
      9 * (2 : ℝ) ^ (k + ℓ) / (ℓ : ℝ) + (2 : ℝ) ^ (2 * ℓ) / (ℓ : ℝ) := by
  rw [← lnbpMeasure_zero_eq_bpMeasure]
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hpow_kl : (2 : ℝ) ^ (k + ℓ) = (2 : ℝ) ^ k * (2 : ℝ) ^ ℓ := by rw [pow_add]
  have hpow_2l : (2 : ℝ) ^ (2 * ℓ) = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ := by rw [← pow_add]; congr 1; omega
  by_cases hℓ9 : ℓ ≤ 9
  · have hraw := isaLNBP_small_d_case 0 k ℓ hk (by omega)
    have hnat : (lnbpMeasure 0).cost (isaFn k ℓ) ≤ 2 ^ k * 2 ^ ℓ + 2 ^ ℓ := by
      simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero] at hraw; omega
    have hcast : (((lnbpMeasure 0).cost (isaFn k ℓ) : ℝ)) ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ ℓ + (2 : ℝ) ^ ℓ := by
      exact_mod_cast hnat
    have h1 : (2 : ℝ) ^ k * (2 : ℝ) ^ ℓ ≤ 9 * (2 : ℝ) ^ (k + ℓ) / (ℓ : ℝ) := by
      rw [hpow_kl, le_div_iff₀ hℓ_pos]
      have hℓ9r : (ℓ : ℝ) ≤ 9 := by exact_mod_cast hℓ9
      calc ((2 : ℝ) ^ k * (2 : ℝ) ^ ℓ) * (ℓ : ℝ)
          ≤ ((2 : ℝ) ^ k * (2 : ℝ) ^ ℓ) * 9 := mul_le_mul_of_nonneg_left hℓ9r (by positivity)
        _ = 9 * ((2 : ℝ) ^ k * (2 : ℝ) ^ ℓ) := by ring
    have h2 : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (2 * ℓ) / (ℓ : ℝ) := by
      rw [hpow_2l, le_div_iff₀ hℓ_pos]
      have hlt : (ℓ : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ℓ]
    linarith
  · have hℓ10 : 10 ≤ ℓ := by omega
    obtain ⟨hm1, hmℓ, hℓ8, hmul⟩ := isa_optimal_m_bounds ℓ hℓ10
    let m := Nat.log 2 (ℓ - 2 * Nat.clog 2 ℓ)
    have hraw := isaLNBP_split_m_case 0 k ℓ m hk hm1 (by omega)
    have hcast : (((lnbpMeasure 0).cost (isaFn k ℓ) : ℝ)) ≤
        (2 : ℝ) ^ k * ((2 : ℝ) ^ (ℓ - m) + (2 : ℝ) ^ m * (2 : ℝ) ^ (2 ^ m)) +
        (2 : ℝ) ^ (ℓ - m) * (2 : ℝ) ^ (2 ^ m) := by
      have h' : (lnbpMeasure 0).cost (isaFn k ℓ) ≤
          2 ^ k * (2 ^ (ℓ - m) + 2 ^ m * 2 ^ (2 ^ m)) + 2 ^ (ℓ - m) * 2 ^ (2 ^ m) := by
        simpa using hraw
      exact_mod_cast h'
    have h1 : (2 : ℝ) ^ (ℓ - m) ≤ 8 * ((2 : ℝ) ^ ℓ / (ℓ : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hℓ_pos]
      have hℓ8r : (ℓ : ℝ) ≤ 8 * (2 : ℝ) ^ m := by exact_mod_cast hℓ8
      have hpow : (2 : ℝ) ^ (ℓ - m) * (2 : ℝ) ^ m = (2 : ℝ) ^ ℓ := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hmℓ)]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (ℓ - m)]
    have h2 : (2 : ℝ) ^ m * (2 : ℝ) ^ (2 ^ m) ≤ (2 : ℝ) ^ ℓ / (ℓ : ℝ) := by
      rw [le_div_iff₀ hℓ_pos]
      have hmr : (ℓ : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (2 ^ m)) ≤ (2 : ℝ) ^ ℓ := by
        have h' : ℓ * (2 ^ m * 2 ^ (2 ^ m)) ≤ 2 ^ ℓ := by simpa [pow_add] using hmul
        exact_mod_cast h'
      linarith
    have h3 : (2 : ℝ) ^ (ℓ - m) * (2 : ℝ) ^ (2 ^ m) ≤ (2 : ℝ) ^ (2 * ℓ) / (ℓ : ℝ) := by
      rw [hpow_2l, le_div_iff₀ hℓ_pos]
      have hpow : (2 : ℝ) ^ (ℓ - m) * (2 : ℝ) ^ m = (2 : ℝ) ^ ℓ := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hmℓ)]
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.one_le_two_pow (n := m)
      have h4 : (2 : ℝ) ^ (ℓ - m) ≤ (2 : ℝ) ^ ℓ := by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (ℓ - m)]
      have h5 : (ℓ : ℝ) * (2 : ℝ) ^ (2 ^ m) ≤ (2 : ℝ) ^ ℓ := by
        have h' : ℓ * 2 ^ (2 ^ m) ≤ ℓ * 2 ^ (m + 2 ^ m) :=
          Nat.mul_le_mul_left ℓ (Nat.pow_le_pow_right (by decide) (by omega))
        exact_mod_cast le_trans h' hmul
      calc ((2 : ℝ) ^ (ℓ - m) * (2 : ℝ) ^ (2 ^ m)) * (ℓ : ℝ)
          = (2 : ℝ) ^ (ℓ - m) * ((ℓ : ℝ) * (2 : ℝ) ^ (2 ^ m)) := by ring
        _ ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ := mul_le_mul h4 h5 (by positivity) (by positivity)
    have hpk : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    have hgoal : 9 * (2 : ℝ) ^ (k + ℓ) / (ℓ : ℝ) = (2 : ℝ) ^ k * (9 * ((2 : ℝ) ^ ℓ / (ℓ : ℝ))) := by
      rw [hpow_kl]; ring
    rw [hgoal]; nlinarith

end PNP.BGMS16ISAConstructionsAndBoundsCore
