/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneNCHierarchyCore
import PNP.MonotoneKWAndRazborovBarrier
import PNP.KRWMonotoneVsNonMonotoneBarrier
import PNP.TreeCPDensityCore
import PNP.PyramidPebblingAndDARTCore
import Mathlib.Data.Nat.Log

/-!
# `s-t` Connectivity, Savitch `O(log² n)` Monotone Depth Upper Bound, & KW Path–Cut Games

This module establishes the graph-theoretic definitions, Savitch upper bounds, monotone
projections, and Karchmer–Wigderson (*STOC 1988*, pp. 539–550; *SIAM J. Discrete Math.*
3(2):255–265, 1990) path–cut game duality for directed and undirected `s-t` connectivity:

1. **General Directed and Undirected `s-t` Connectivity (`stConnFn`, `undirSTConnFn`):**
   - Defines directed `s-t` connectivity `stConnFn n hn` on `n`-vertex graphs (`2 ≤ n`,
     source `s = 0`, sink `t = n - 1`) via an `n`-state monotone branching program
     `stConnBP n hn`, proving exact reachability-path equivalence and monotonicity.
   - Defines undirected `s-t` connectivity `undirSTConnFn n hn` via symmetric edge closure
     and an `O(n²)`-state monotone branching program `undirSTConnBP n hn`.
   - Packages both into uniform monotone Boolean families `stConnFamily` and
     `undirSTConnFamily`, proving `stConnFamily ∈ mNL ⊆ mNC²` and
     `undirSTConnFamily ∈ mNL ⊆ mNC²` via `inMonotoneNL_subset_mNC2`.

2. **Exact Savitch `O(log² n)` Monotone Formula Upper Bounds:**
   - Constructs a balanced `OR`-tree helper `balancedOrFormula` with exact depth
     `≤ Nat.clog 2 ws.length` and recursive monotone Boolean matrix squaring
     `savitchMonoFormula` computing `stConnFn n hn` in monotone formula depth
     `≤ Nat.clog 2 n * (Nat.clog 2 n + 1)` (`stConn_savitch_monoFormula_ub`), and
     `undirSTConnFn n hn` in monotone formula depth
     `≤ Nat.clog 2 n * (Nat.clog 2 n + 1) + 1` (`undirSTConn_savitch_monoFormula_ub`).

3. **Layered `s-t` Connectivity (`layeredSTConn L W`) & Monotone Projections:**
   - Defines layered `s-t` connectivity on `L + 1` layers (`s` at layer `0`, `L - 1`
     internal layers of width `W`, `t` at layer `L`), proves exact semantic agreement with
     direct monotone embeddings into `stConnFn N` for any `N ≥ (L - 1) * W + 2`, and builds
     Alice's path graphs (`pathToLayeredAssign`, `pathToGeneralAssign`) and Bob's `s-t` cut
     graphs (`cutToLayeredAssign`, `cutToDirGeneralAssign`, `cutToUndirGeneralAssign`).

4. **Monotone Karchmer–Wigderson Path–Cut Games (`SolvesDirPathCut`, `SolvesUndirPathCut`):**
   - Formalizes the directed (`c(v_i) = 0 ∧ c(v_{i+1}) = 1`) and undirected
     (`c(v_i) ≠ c(v_{i+1})`) path–cut communication games over `XDom (L - 1) W × YDom (L - 1) W`,
     together with the full edge-witness variant `SolvesDirPathCutEdge`.
   - Proves exact monotone formula and circuit depth duality: any `MonoFormula` or
     well-formed `MonotoneCircuit` computing `layeredSTConn L W`, `stConnFn N`, or
     `undirSTConnFn N` (`N ≥ (L - 1) * W + 2`) compiles without depth blowup into a
     deterministic `BinCommProtocol` solving `SolvesDirPathCut L W` or `SolvesUndirPathCut L W`.

## Related Mechanizations

- `cslib-community/cslib-frontier` (`Computability/Circuit/Boolean/KarchmerWigderson.lean`,
  `Computability/Circuit/Monotone/KarchmerWigderson.lean`,
  `Computability/Communication/KarchmerWigderson.lean`,
  `Computability/Circuit/Monotone/Formula.lean`) independently mechanizes general
  Karchmer–Wigderson game duality definitions.
- This module builds on our published modules `PNP.MonotoneNCHierarchyCore`,
  `PNP.MonotoneKWAndRazborovBarrier`, `PNP.TreeCPDensityCore`, and
  `PNP.PyramidPebblingAndDARTCore`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.STConnMonotoneKWGameCore

open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation (MonotoneCircuit)
open PNP.KRWMonotoneVsNonMonotoneBarrier (IsMonotone)
open PNP.MonotoneKWAndRazborovBarrier
  (MonoFormula KWProtocol kw_monotone_depth_iff monoFormulaToKW
    monoFormulaToKW_depth monoFormulaToKW_solves)
open PNP.MonotoneNCHierarchyCore
  (BoolFamily IsMonotoneFamily ComputesMonoFn circuitDepth
    circuitToMonoFormula circuitToMonoFormula_eval circuitToMonoFormula_depth_le
    InMonotoneNCLevel InMonotoneNL MonoBPLabel MonoBP inMonotoneNL_subset_mNC2)
open PNP.TreeCPDensityCore (XDom YDom)
open PNP.PyramidPebblingAndDARTCore (BinCommProtocol)

/-! ## Section 1: Directed & Undirected `s-t` Connectivity on `n`-Vertex Graphs -/

/-- Flatten a directed edge `(u, v)` on `n` vertices into a variable index in `Fin (n * n)`. -/
def stEdgeIdx (n : Nat) (u v : Fin n) : Fin (n * n) :=
  ⟨u.val * n + v.val, by
    have h1 : u.val * n + v.val < (u.val + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right n u.isLt)⟩

/-- Extract the source vertex `u = e / n` of an encoded edge index `e : Fin (n * n)`. -/
def stEdgeSrc {n : Nat} (hn : 0 < n) (e : Fin (n * n)) : Fin n :=
  ⟨e.val / n, (Nat.div_lt_iff_lt_mul hn).mpr e.isLt⟩

/-- Extract the target vertex `v = e % n` of an encoded edge index `e : Fin (n * n)`. -/
def stEdgeDst {n : Nat} (hn : 0 < n) (e : Fin (n * n)) : Fin n :=
  ⟨e.val % n, Nat.mod_lt _ hn⟩

/-- Source recovery identity `stEdgeSrc hn (stEdgeIdx n u v) = u`. -/
@[simp] theorem stEdgeSrc_stEdgeIdx {n : Nat} (hn : 0 < n) (u v : Fin n) :
    stEdgeSrc hn (stEdgeIdx n u v) = u := by
  apply Fin.ext
  dsimp only [stEdgeSrc, stEdgeIdx]
  rw [Nat.mul_comm u.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]

/-- Target recovery identity `stEdgeDst hn (stEdgeIdx n u v) = v`. -/
@[simp] theorem stEdgeDst_stEdgeIdx {n : Nat} (hn : 0 < n) (u v : Fin n) :
    stEdgeDst hn (stEdgeIdx n u v) = v := by
  apply Fin.ext
  dsimp only [stEdgeDst, stEdgeIdx]
  rw [Nat.mul_comm u.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]

/-- Round-trip identity `stEdgeIdx n (stEdgeSrc hn e) (stEdgeDst hn e) = e`. -/
@[simp] theorem stEdgeIdx_src_dst {n : Nat} (hn : 0 < n) (e : Fin (n * n)) :
    stEdgeIdx n (stEdgeSrc hn e) (stEdgeDst hn e) = e := by
  apply Fin.ext
  dsimp only [stEdgeIdx, stEdgeSrc, stEdgeDst]
  rw [Nat.mul_comm (e.val / n) n]
  exact Nat.div_add_mod e.val n

/-- Injectivity of `stEdgeIdx n`. -/
theorem stEdgeIdx_inj {n : Nat} {u₁ v₁ u₂ v₂ : Fin n}
    (h : stEdgeIdx n u₁ v₁ = stEdgeIdx n u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u₁.isLt
  have hs := congrArg (stEdgeSrc hn) h
  have hd := congrArg (stEdgeDst hn) h
  simp only [stEdgeSrc_stEdgeIdx, stEdgeDst_stEdgeIdx] at hs hd
  exact ⟨hs, hd⟩

/-- Source vertex `0 : Fin n` for `s-t` connectivity (`2 ≤ n`). -/
def stSource (n : Nat) (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩

/-- Sink vertex `n - 1 : Fin n` for `s-t` connectivity (`2 ≤ n`). -/
def stSink (n : Nat) (hn : 2 ≤ n) : Fin n := ⟨n - 1, by omega⟩

/-- Canonical `n`-state monotone branching program for directed `s-t` connectivity on `n`
vertices (`0` = source, `n - 1` = sink). -/
def stConnBP (n : Nat) (hn : 2 ≤ n) : MonoBP (n * n) where
  numStates := n
  numStates_pos := by omega
  accept := stSink n hn
  edge u v := .var (stEdgeIdx n u v)

/-- Directed `s-t` connectivity on `n`-vertex graphs (`2 ≤ n`): `true` iff vertex `n - 1` is
reachable from vertex `0` via directed edges in `z : Assignment (n * n)`. -/
def stConnFn (n : Nat) (hn : 2 ≤ n) (z : Assignment (n * n)) : Bool :=
  (stConnBP n hn).eval z

/-- Symmetrize an adjacency assignment `z : Assignment (n * n)` into an undirected graph by
including edge `(u, v)` whenever either `(u, v)` or `(v, u)` is present in `z`. -/
def symAssign (n : Nat) (z : Assignment (n * n)) : Assignment (n * n) :=
  fun e =>
    if hn : 0 < n then
      let u := stEdgeSrc hn e
      let v := stEdgeDst hn e
      z (stEdgeIdx n u v) || z (stEdgeIdx n v u)
    else false

/-- Evaluation of `symAssign` on an explicit edge index `stEdgeIdx n u v`. -/
@[simp] theorem symAssign_stEdgeIdx {n : Nat} (z : Assignment (n * n)) (u v : Fin n) :
    symAssign n z (stEdgeIdx n u v) = (z (stEdgeIdx n u v) || z (stEdgeIdx n v u)) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  dsimp only [symAssign]
  simp only [hn, ↓reduceDIte, stEdgeSrc_stEdgeIdx, stEdgeDst_stEdgeIdx]

/-- Undirected `s-t` connectivity on `n`-vertex graphs (`2 ≤ n`): `true` iff `s = 0` and
`t = n - 1` lie in the same connected component of the symmetrized graph `symAssign n z`. -/
def undirSTConnFn (n : Nat) (hn : 2 ≤ n) (z : Assignment (n * n)) : Bool :=
  stConnFn n hn (symAssign n z)

/-- Monotonicity of `MonoBP.reachWithin` in the input assignment `z`. -/
theorem monoBP_reachWithin_mono {m : Nat} (bp : MonoBP m) {x y : Assignment m}
    (hxy : ∀ i : Fin m, x i = true → y i = true) :
    ∀ (k : Nat) (u v : Fin bp.numStates),
      bp.reachWithin x k u v = true → bp.reachWithin y k u v = true := by
  intro k
  induction k with
  | zero => intro u v h; exact h
  | succ k ih =>
      intro u v h
      dsimp only [MonoBP.reachWithin] at h ⊢
      rcases Bool.or_eq_true_iff.mp h with h1 | h2
      · exact Bool.or_eq_true_iff.mpr (Or.inl (ih u v h1))
      · obtain ⟨w, hw, hpair⟩ := List.any_eq_true.mp h2
        obtain ⟨hr, he⟩ := Bool.and_eq_true_iff.mp hpair
        refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
          ⟨w, hw, Bool.and_eq_true_iff.mpr ⟨ih u w hr, ?_⟩⟩))
        cases hlbl : bp.edge w v with
        | none => rw [hlbl] at he; cases he
        | always => rfl
        | var idx => rw [hlbl] at he; exact hxy idx he

/-- Monotonicity of `MonoBP.eval` in the input assignment `z`. -/
theorem monoBP_eval_mono {m : Nat} (bp : MonoBP m) : IsMonotone bp.eval :=
  fun _ _ hxy hx => monoBP_reachWithin_mono bp hxy bp.numStates ⟨0, bp.numStates_pos⟩ bp.accept hx

/-- Directed `s-t` connectivity `stConnFn n hn` is a monotone Boolean function. -/
theorem stConnFn_monotone (n : Nat) (hn : 2 ≤ n) : IsMonotone (stConnFn n hn) :=
  monoBP_eval_mono (stConnBP n hn)

/-- Undirected `s-t` connectivity `undirSTConnFn n hn` is a monotone Boolean function. -/
theorem undirSTConnFn_monotone (n : Nat) (hn : 2 ≤ n) : IsMonotone (undirSTConnFn n hn) := by
  intro x y hxy hx
  apply stConnFn_monotone n hn (symAssign n x) (symAssign n y) _ hx
  intro e he
  have hpos : 0 < n := by omega
  dsimp only [symAssign] at he ⊢
  simp only [hpos, ↓reduceDIte] at he ⊢
  rcases Bool.or_eq_true_iff.mp he with h1 | h2
  · exact Bool.or_eq_true_iff.mpr (Or.inl (hxy _ h1))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (hxy _ h2))

/-- Inductive step soundness: if there is a directed walk of length `k` from `u` to `v` in `z`,
then `(stConnBP n hn).reachWithin z k u v = true`. -/
theorem stConnBP_reachWithin_of_walk {n : Nat} (hn : 2 ≤ n) (z : Assignment (n * n)) :
    ∀ (k : Nat) (p : Fin (k + 1) → Fin n),
      (∀ i : Fin k, z (stEdgeIdx n (p i.castSucc) (p i.succ)) = true) →
      (stConnBP n hn).reachWithin z k (p ⟨0, Nat.zero_lt_succ k⟩) (p ⟨k, Nat.lt_succ_self k⟩) =
        true := by
  intro k
  induction k with
  | zero =>
      intro p _
      simp only [MonoBP.reachWithin, decide_eq_true_eq]
      exact congrArg p (Fin.ext rfl)
  | succ k ih =>
      intro p hp
      let p' : Fin (k + 1) → Fin n := fun j => p j.castSucc
      have hp' : ∀ i : Fin k, z (stEdgeIdx n (p' i.castSucc) (p' i.succ)) = true :=
        fun i => hp i.castSucc
      have hrec := ih p' hp'
      have hlast : z (stEdgeIdx n (p' ⟨k, Nat.lt_succ_self k⟩) (p ⟨k + 1, Nat.lt_succ_self _⟩)) =
          true := hp ⟨k, Nat.lt_succ_self k⟩
      dsimp only [MonoBP.reachWithin]
      refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
        ⟨p' ⟨k, Nat.lt_succ_self k⟩, List.mem_finRange _, Bool.and_eq_true_iff.mpr ⟨hrec, ?_⟩⟩))
      exact hlast

/-- Monotonicity of `MonoBP.reachWithin` in the step bound `k`. -/
theorem monoBP_reachWithin_step_mono {m : Nat} (bp : MonoBP m) (z : Assignment m) :
    ∀ {a b : Nat}, a ≤ b → ∀ u v,
      bp.reachWithin z a u v = true → bp.reachWithin z b u v = true := by
  intro a b hab
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst this; exact fun _ _ h => h
  | succ b ih =>
      intro u v h
      by_cases ha : a ≤ b
      · exact Bool.or_eq_true_iff.mpr (Or.inl (ih ha u v h))
      · have : a = b + 1 := by omega
        subst this; exact h

/-- Cut invariant for directed `s-t` reachability: if `col : Fin n → Bool` has no directed
`false → true` edges in `z`, then every vertex reachable from `u` with `col u = false` also
satisfies `col v = false`. -/
theorem stConnBP_reachWithin_respects_dirCut {n : Nat} (hn : 2 ≤ n) (z : Assignment (n * n))
    (col : Fin n → Bool)
    (hcut : ∀ u v : Fin n, z (stEdgeIdx n u v) = true → col u = false → col v = false) :
    ∀ (k : Nat) (u v : Fin n),
      (stConnBP n hn).reachWithin z k u v = true → col u = false → col v = false := by
  intro k
  induction k with
  | zero =>
      intro u v hr hu
      dsimp only [MonoBP.reachWithin] at hr
      have heq : u = v := of_decide_eq_true hr
      subst heq; exact hu
  | succ k ih =>
      intro u v hr hu
      dsimp only [MonoBP.reachWithin] at hr
      rcases Bool.or_eq_true_iff.mp hr with h1 | h2
      · exact ih u v h1 hu
      · obtain ⟨w, _, hpair⟩ := List.any_eq_true.mp h2
        obtain ⟨hruw, hedge⟩ := Bool.and_eq_true_iff.mp hpair
        exact hcut w v hedge (ih u w hruw hu)

/-- Directed `s-t` cut soundness: if `col s = false`, `col t = true`, and no `false → true`
edge exists in `z`, then `stConnFn n hn z = false`. -/
theorem stConnFn_eq_false_of_dirCut {n : Nat} (hn : 2 ≤ n) (z : Assignment (n * n))
    (col : Fin n → Bool)
    (hs : col (stSource n hn) = false) (ht : col (stSink n hn) = true)
    (hcut : ∀ u v : Fin n, z (stEdgeIdx n u v) = true → col u = false → col v = false) :
    stConnFn n hn z = false := by
  cases hv : stConnFn n hn z with
  | false => rfl
  | true =>
      exfalso
      have hfalse := stConnBP_reachWithin_respects_dirCut hn z col hcut n
        (stSource n hn) (stSink n hn) hv hs
      rw [ht] at hfalse
      cases hfalse

/-- Undirected `s-t` cut soundness: if `col s = false`, `col t = true`, and every edge `(u, v)`
in `z` satisfies `col u = col v`, then `undirSTConnFn n hn z = false`. -/
theorem undirSTConnFn_eq_false_of_cut {n : Nat} (hn : 2 ≤ n) (z : Assignment (n * n))
    (col : Fin n → Bool)
    (hs : col (stSource n hn) = false) (ht : col (stSink n hn) = true)
    (hcut : ∀ u v : Fin n, z (stEdgeIdx n u v) = true → col u = col v) :
    undirSTConnFn n hn z = false := by
  apply stConnFn_eq_false_of_dirCut hn (symAssign n z) col hs ht
  intro u v hsym hu
  rw [symAssign_stEdgeIdx] at hsym
  rcases Bool.or_eq_true_iff.mp hsym with h1 | h2
  · rw [← hcut u v h1]; exact hu
  · rw [hcut v u h2]; exact hu

/-! ### Uniform `mNL` & `mNC²` Membership for `stConnFamily` and `undirSTConnFamily` -/

/-- Monotone branching program of `n + n * n` states computing `undirSTConnFn n hn`:
original vertices are `0 .. n - 1`, and auxiliary relay states `n + u * n + v` split each
reverse edge `(v, u)` into `u --[z(v,u)]--> relay(u,v) --[always]--> v`. -/
def undirSTConnBP (n : Nat) (hn : 2 ≤ n) : MonoBP (n * n) where
  numStates := n + n * n
  numStates_pos := by omega
  accept := ⟨n - 1, by omega⟩
  edge a b :=
    if ha : a.val < n then
      if hb : b.val < n then
        .var (stEdgeIdx n ⟨a.val, ha⟩ ⟨b.val, hb⟩)
      else
        let idx := b.val - n
        let u := idx / n
        let v := idx % n
        if huv : u = a.val ∧ v < n then
          .var (stEdgeIdx n ⟨v, huv.2⟩ ⟨a.val, ha⟩)
        else .none
    else
      if hb : b.val < n then
        let idx := a.val - n
        if idx % n = b.val then .always else .none
      else .none

private abbrev undirV {n : Nat} (u : Fin n) : Fin (n + n * n) :=
  ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right n (n * n))⟩

private theorem undirSTConnBP_step_fwd {n : Nat} (hn : 2 ≤ n) (z : Assignment (n * n))
    (u v : Fin n) (h : symAssign n z (stEdgeIdx n u v) = true) :
    (undirSTConnBP n hn).reachWithin z 2 (undirV u) (undirV v) = true := by
  rw [symAssign_stEdgeIdx] at h
  rcases Bool.or_eq_true_iff.mp h with huv | hvu
  · refine monoBP_reachWithin_step_mono (undirSTConnBP n hn) z (by omega : 1 ≤ 2) _ _ ?_
    dsimp only [MonoBP.reachWithin]
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
      ⟨undirV u, List.mem_finRange _, Bool.and_eq_true_iff.mpr ⟨by simp only [decide_eq_true_eq]; rfl, ?_⟩⟩))
    dsimp only [undirSTConnBP, undirV, MonoBPLabel.eval]
    simp only [u.isLt, v.isLt, ↓reduceDIte, Fin.eta]
    exact huv
  · let mid : Fin (n + n * n) := ⟨n + u.val * n + v.val, by
      have hlt := (stEdgeIdx n u v).isLt
      dsimp only [stEdgeIdx] at hlt; omega⟩
    have hnpos : 0 < n := by omega
    have hmid_ge : ¬ mid.val < n := by dsimp only [mid]; omega
    have hmid_div : (mid.val - n) / n = u.val := by
      dsimp only [mid]
      have hsub : n + u.val * n + v.val - n = u.val * n + v.val := by omega
      rw [hsub, Nat.mul_comm u.val n, Nat.mul_add_div hnpos, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
    have hmid_mod : (mid.val - n) % n = v.val := by
      dsimp only [mid]
      have hsub : n + u.val * n + v.val - n = u.val * n + v.val := by omega
      rw [hsub, Nat.mul_comm u.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    have h1 : (undirSTConnBP n hn).reachWithin z 1 (undirV u) mid = true := by
      dsimp only [MonoBP.reachWithin]
      refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
        ⟨undirV u, List.mem_finRange _, Bool.and_eq_true_iff.mpr ⟨by simp only [decide_eq_true_eq]; rfl, ?_⟩⟩))
      dsimp only [undirSTConnBP, undirV, MonoBPLabel.eval]
      simp only [u.isLt, hmid_ge, ↓reduceDIte, hmid_div, hmid_mod, v.isLt, and_self, Fin.eta]
      exact hvu
    have h2 : ((undirSTConnBP n hn).edge mid (undirV v)).eval z = true := by
      dsimp only [undirSTConnBP, undirV, MonoBPLabel.eval]
      simp only [hmid_ge, v.isLt, ↓reduceDIte, hmid_mod, ↓reduceIte]
    dsimp only [MonoBP.reachWithin]
    exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
      ⟨mid, List.mem_finRange _, Bool.and_eq_true_iff.mpr ⟨h1, h2⟩⟩))

private theorem monoBP_reachWithin_trans {m : Nat} (bp : MonoBP m) (z : Assignment m) :
    ∀ (a b : Nat) (u w v : Fin bp.numStates),
      bp.reachWithin z a u w = true → bp.reachWithin z b w v = true →
      bp.reachWithin z (a + b) u v = true := by
  intro a b
  induction b with
  | zero =>
      intro u w v hu hw
      dsimp only [MonoBP.reachWithin] at hw
      have heq : w = v := of_decide_eq_true hw
      subst heq; simpa using hu
  | succ b ih =>
      intro u w v hu hw
      dsimp only [MonoBP.reachWithin] at hw
      rcases Bool.or_eq_true_iff.mp hw with h1 | h2
      · exact monoBP_reachWithin_step_mono bp z (by omega : a + b ≤ a + (b + 1)) u v (ih u w v hu h1)
      · obtain ⟨mid, _, hpair⟩ := List.any_eq_true.mp h2
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hpair
        have hrec := ih u w mid hu h1
        have hstep : bp.reachWithin z ((a + b) + 1) u v = true := by
          dsimp only [MonoBP.reachWithin]
          exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
            ⟨mid, List.mem_finRange _, Bool.and_eq_true_iff.mpr ⟨hrec, h2⟩⟩))
        simpa [Nat.add_assoc] using hstep

private theorem stConnBP_reachWithin_to_undirBP {n : Nat} (hn : 2 ≤ n) (z : Assignment (n * n)) :
    ∀ (k : Nat) (u v : Fin n),
      (stConnBP n hn).reachWithin (symAssign n z) k u v = true →
      (undirSTConnBP n hn).reachWithin z (2 * k) (undirV u) (undirV v) = true := by
  intro k
  induction k with
  | zero =>
      intro u v h
      dsimp only [MonoBP.reachWithin] at h ⊢
      have heq : u = v := of_decide_eq_true h
      subst heq
      simp only [decide_eq_true_eq]
      rfl
  | succ k ih =>
      intro u v h
      dsimp only [MonoBP.reachWithin] at h
      rcases Bool.or_eq_true_iff.mp h with h1 | h2
      · exact monoBP_reachWithin_step_mono (undirSTConnBP n hn) z (by omega : 2 * k ≤ 2 * (k + 1))
          _ _ (ih u v h1)
      · obtain ⟨w, _, hpair⟩ := List.any_eq_true.mp h2
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hpair
        have hrec := ih u w h1
        have hstep := undirSTConnBP_step_fwd hn z w v h2
        have htr := monoBP_reachWithin_trans (undirSTConnBP n hn) z (2 * k) 2 _ _ _ hrec hstep
        simpa [Nat.mul_add] using htr

private theorem undirBP_reachWithin_to_stConnBP {n : Nat} (hn : 2 ≤ n) (z : Assignment (n * n)) :
    ∀ (k : Nat) (u : Fin n) (a : Fin (n + n * n)),
      (undirSTConnBP n hn).reachWithin z k (undirV u) a = true →
      if ha : a.val < n then
        (stConnBP n hn).reachWithin (symAssign n z) k u ⟨a.val, ha⟩ = true
      else
        ∃ w : Fin n,
          (stConnBP n hn).reachWithin (symAssign n z) k u w = true ∧
          symAssign n z (stEdgeIdx n w ⟨(a.val - n) % n, Nat.mod_lt _ (by omega)⟩) = true := by
  intro k
  induction k with
  | zero =>
      intro u a h
      dsimp only [MonoBP.reachWithin] at h
      have heq : undirV u = a := of_decide_eq_true h
      have hav : a.val = u.val := (congrArg Fin.val heq).symm
      have ha : a.val < n := by omega
      simp only [ha, ↓reduceDIte]
      have hfu : u = ⟨a.val, ha⟩ := Fin.ext hav.symm
      rw [hfu]
      simp only [MonoBP.reachWithin, decide_eq_true_eq]
      rfl
  | succ k ih =>
      intro u a h
      dsimp only [MonoBP.reachWithin] at h
      rcases Bool.or_eq_true_iff.mp h with h1 | h2
      · have hrec := ih u a h1
        by_cases ha : a.val < n
        · simp only [ha, ↓reduceDIte] at hrec ⊢
          exact monoBP_reachWithin_step_mono (stConnBP n hn) (symAssign n z) (Nat.le_succ k) _ _ hrec
        · simp only [ha, ↓reduceDIte] at hrec ⊢
          obtain ⟨w, hw, hsym⟩ := hrec
          exact ⟨w, monoBP_reachWithin_step_mono (stConnBP n hn) (symAssign n z)
            (Nat.le_succ k) _ _ hw, hsym⟩
      · obtain ⟨mid, _, hpair⟩ := List.any_eq_true.mp h2
        obtain ⟨hrm, hedge⟩ := Bool.and_eq_true_iff.mp hpair
        have hrec := ih u mid hrm
        by_cases hm : mid.val < n
        · simp only [hm, ↓reduceDIte] at hrec
          by_cases ha : a.val < n
          · simp only [ha, ↓reduceDIte]
            dsimp only [undirSTConnBP, MonoBPLabel.eval] at hedge
            simp only [hm, ha, ↓reduceDIte] at hedge
            dsimp only [MonoBP.reachWithin]
            refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
              ⟨⟨mid.val, hm⟩, List.mem_finRange _, Bool.and_eq_true_iff.mpr ⟨hrec, ?_⟩⟩))
            change symAssign n z (stEdgeIdx n ⟨mid.val, hm⟩ ⟨a.val, ha⟩) = true
            rw [symAssign_stEdgeIdx]
            exact Bool.or_eq_true_iff.mpr (Or.inl hedge)
          · simp only [ha, ↓reduceDIte]
            dsimp only [undirSTConnBP, MonoBPLabel.eval] at hedge
            simp only [hm, ha, ↓reduceDIte] at hedge
            split_ifs at hedge with huv
            refine ⟨⟨mid.val, hm⟩,
              monoBP_reachWithin_step_mono (stConnBP n hn) (symAssign n z)
                (Nat.le_succ k) _ _ hrec, ?_⟩
            rw [symAssign_stEdgeIdx]
            exact Bool.or_eq_true_iff.mpr (Or.inr hedge)
        · simp only [hm, ↓reduceDIte] at hrec
          obtain ⟨w, hw, hsym⟩ := hrec
          by_cases ha : a.val < n
          · simp only [ha, ↓reduceDIte]
            dsimp only [undirSTConnBP, MonoBPLabel.eval] at hedge
            simp only [hm, ha, ↓reduceDIte] at hedge
            split_ifs at hedge with hmod
            dsimp only [MonoBP.reachWithin]
            refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
              ⟨w, List.mem_finRange _, Bool.and_eq_true_iff.mpr ⟨hw, ?_⟩⟩))
            dsimp only [stConnBP, MonoBPLabel.eval]
            have hv : (⟨(mid.val - n) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨a.val, ha⟩ :=
              Fin.ext hmod
            rw [← hv]
            exact hsym
          · simp only [ha, ↓reduceDIte]
            dsimp only [undirSTConnBP, MonoBPLabel.eval] at hedge
            simp only [hm, ha, ↓reduceDIte] at hedge
            cases hedge

private theorem stConnBP_stabilizes_at_n {n : Nat} (hn : 2 ≤ n) (z : Assignment (n * n))
    (u v : Fin n) (k : Nat) (_hk : n ≤ k) :
    (stConnBP n hn).reachWithin z k u v = true → (stConnBP n hn).reachWithin z n u v = true := by
  intro hr
  have hreach_ge : ∀ m : Nat, (stConnBP n hn).reachWithin z m u v = true →
      (stConnBP n hn).reachWithin z n u v = true := by
    intro m hm
    by_cases hmn : m ≤ n
    · exact monoBP_reachWithin_step_mono (stConnBP n hn) z hmn u v hm
    · -- Use simple-path length bound `≤ n` via `MonoBP.reachPow2`? Even simpler: walk extraction!
      -- Actually, any reachability in `m` steps gives a walk of length `≤ m`, hence a simple walk
      -- of length `≤ n - 1 < n`! Let's prove simple-walk shortening directly!
      have hwalk : ∀ (t : Nat) (a b : Fin n),
          (stConnBP n hn).reachWithin z t a b = true →
          ∃ (len : Nat) (p : Fin (len + 1) → Fin n),
            p ⟨0, Nat.zero_lt_succ len⟩ = a ∧ p ⟨len, Nat.lt_succ_self len⟩ = b ∧
            ∀ i : Fin len, z (stEdgeIdx n (p i.castSucc) (p i.succ)) = true := by
        intro t
        induction t with
        | zero =>
            intro a b h0
            have heq : a = b := of_decide_eq_true h0
            subst heq
            exact ⟨0, fun _ => a, rfl, rfl, fun i => Fin.elim0 i⟩
        | succ t iht =>
            intro a b hs
            dsimp only [MonoBP.reachWithin] at hs
            rcases Bool.or_eq_true_iff.mp hs with h1 | h2
            · exact iht a b h1
            · obtain ⟨w, _, hpair⟩ := List.any_eq_true.mp h2
              obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hpair
              obtain ⟨len, p, hp0, hpl, hpe⟩ := iht a w h1
              refine ⟨len + 1, fun j => if hj : j.val ≤ len then p ⟨j.val, by omega⟩ else b,
                ?_, ?_, fun i => ?_⟩
              · dsimp only; simp only [Nat.zero_le, ↓reduceDIte]
                rw [show (⟨0, by omega⟩ : Fin (len + 1)) = ⟨0, Nat.zero_lt_succ len⟩ from rfl]
                exact hp0
              · dsimp only
                have hnot : ¬ len + 1 ≤ len := by omega
                simp only [hnot, ↓reduceDIte]
              by_cases hi : i.val + 1 ≤ len
              · have hi0 : i.val ≤ len := by omega
                simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi, ↓reduceDIte]
                exact hpe ⟨i.val, by omega⟩
              · have hieq : i.val = len := by omega
                have hi0 : i.val ≤ len := by omega
                simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi, ↓reduceDIte]
                have hpeq : p ⟨i.val, by omega⟩ = w := by
                  have : (⟨i.val, by omega⟩ : Fin (len + 1)) = ⟨len, Nat.lt_succ_self len⟩ :=
                    Fin.ext hieq
                  rw [this]; exact hpl
                rw [hpeq]; exact h2
      have hshorten : ∀ (len : Nat),
          ∀ (p : Fin (len + 1) → Fin n),
            p ⟨0, Nat.zero_lt_succ len⟩ = u → p ⟨len, Nat.lt_succ_self len⟩ = v →
            (∀ i : Fin len, z (stEdgeIdx n (p i.castSucc) (p i.succ)) = true) →
            ∃ (len' : Nat) (q : Fin (len' + 1) → Fin n),
              len' ≤ n ∧ q ⟨0, Nat.zero_lt_succ len'⟩ = u ∧
              q ⟨len', Nat.lt_succ_self len'⟩ = v ∧
              ∀ i : Fin len', z (stEdgeIdx n (q i.castSucc) (q i.succ)) = true := by
        intro len
        induction len using Nat.strongRecOn with
        | ind len ih =>
            intro p hp0 hpl hpe
            by_cases hle : len ≤ n
            · exact ⟨len, p, hle, hp0, hpl, hpe⟩
            · have hnotinj : ¬ Function.Injective p := by
                intro hinj
                have hcard := Fintype.card_le_of_injective p hinj
                simp only [Fintype.card_fin] at hcard
                omega
              have hdup : ∃ a b : Fin (len + 1), a.val < b.val ∧ p a = p b := by
                by_contra hnone
                apply hnotinj
                intro a b hab
                by_contra hne
                rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
                · exact hnone ⟨a, b, hlt, hab⟩
                · exact hnone ⟨b, a, hgt, hab.symm⟩
              obtain ⟨a, b, hab, hpab⟩ := hdup
              let len' := len - (b.val - a.val)
              have hlen'_lt : len' < len := by dsimp only [len']; omega
              let q : Fin (len' + 1) → Fin n := fun j =>
                if hj : j.val ≤ a.val then p ⟨j.val, by omega⟩
                else p ⟨j.val + (b.val - a.val), by omega⟩
              have hq0 : q ⟨0, Nat.zero_lt_succ len'⟩ = u := by
                dsimp only [q]
                simp only [Nat.zero_le, ↓reduceDIte]
                exact hp0
              have hql : q ⟨len', Nat.lt_succ_self len'⟩ = v := by
                dsimp only [q]
                by_cases hle' : len' ≤ a.val
                · have hbe : b.val = len := by dsimp only [len'] at hle'; omega
                  have hae : len' = a.val := by dsimp only [len'] at hle' ⊢; omega
                  simp only [hle', ↓reduceDIte]
                  have hpa : p ⟨len', by omega⟩ = p a := congrArg p (Fin.ext hae)
                  have hpb : p b = p ⟨len, Nat.lt_succ_self len⟩ := congrArg p (Fin.ext hbe)
                  rw [hpa, hpab, hpb, hpl]
                · simp only [hle', ↓reduceDIte]
                  have hsum : len' + (b.val - a.val) = len := by dsimp only [len']; omega
                  have heq : p ⟨len' + (b.val - a.val), by omega⟩ = p ⟨len, Nat.lt_succ_self len⟩ :=
                    congrArg p (Fin.ext hsum)
                  rw [heq, hpl]
              have hqe : ∀ i : Fin len', z (stEdgeIdx n (q i.castSucc) (q i.succ)) = true := by
                intro i
                dsimp only [q]
                by_cases hi1 : i.val + 1 ≤ a.val
                · have hi0 : i.val ≤ a.val := by omega
                  simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi1, ↓reduceDIte]
                  exact hpe ⟨i.val, by omega⟩
                · by_cases hi0 : i.val ≤ a.val
                  · have hia : i.val = a.val := by omega
                    simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi1, ↓reduceDIte]
                    have hpa : p ⟨i.val, by omega⟩ = p b := by
                      rw [← hpab]; exact congrArg p (Fin.ext hia)
                    have hpb1 : (⟨i.val + 1 + (b.val - a.val), by omega⟩ : Fin (len + 1)) =
                        (⟨b.val, by omega⟩ : Fin len).succ := by
                      apply Fin.ext; simp [Fin.val_succ]; omega
                    rw [hpa, hpb1]
                    exact hpe ⟨b.val, by omega⟩
                  · simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi1, ↓reduceDIte]
                    have heq1 : (⟨i.val + 1 + (b.val - a.val), by omega⟩ : Fin (len + 1)) =
                        (⟨i.val + (b.val - a.val), by omega⟩ : Fin len).succ := by
                      apply Fin.ext; simp [Fin.val_succ]; omega
                    rw [heq1]
                    exact hpe ⟨i.val + (b.val - a.val), by omega⟩
              exact ih len' hlen'_lt q hq0 hql hqe
      obtain ⟨len, p, hp0, hpl, hpe⟩ := hwalk m u v hm
      obtain ⟨len', q, hle', hq0, hql, hqe⟩ := hshorten len p hp0 hpl hpe
      have hreach := stConnBP_reachWithin_of_walk hn z len' q hqe
      rw [hq0, hql] at hreach
      exact monoBP_reachWithin_step_mono (stConnBP n hn) z hle' u v hreach
  exact hreach_ge k hr

/-- Exact semantic equivalence between `undirSTConnBP` and `undirSTConnFn`. -/
theorem undirSTConnBP_eval (n : Nat) (hn : 2 ≤ n) (z : Assignment (n * n)) :
    (undirSTConnBP n hn).eval z = undirSTConnFn n hn z := by
  change (undirSTConnBP n hn).reachWithin z (n + n * n)
      (undirV (stSource n hn)) (undirV (stSink n hn)) =
    (stConnBP n hn).reachWithin (symAssign n z) n (stSource n hn) (stSink n hn)
  have h2n_le : 2 * n ≤ n + n * n := by
    have : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
    omega
  cases hval : (stConnBP n hn).reachWithin (symAssign n z) n (stSource n hn) (stSink n hn) with
  | true =>
      have h2 := stConnBP_reachWithin_to_undirBP hn z n (stSource n hn) (stSink n hn) hval
      exact monoBP_reachWithin_step_mono (undirSTConnBP n hn) z h2n_le _ _ h2
  | false =>
      cases hu : (undirSTConnBP n hn).reachWithin z (n + n * n)
          (undirV (stSource n hn)) (undirV (stSink n hn)) with
      | false => rfl
      | true =>
          exfalso
          have hback := undirBP_reachWithin_to_stConnBP hn z (n + n * n) (stSource n hn)
            (undirV (stSink n hn)) hu
          have hlt : n - 1 < n := by omega
          simp only [undirV, stSink, hlt, ↓reduceDIte] at hback
          have hstab := stConnBP_stabilizes_at_n hn (symAssign n z) (stSource n hn) (stSink n hn)
            (n + n * n) (by omega) hback
          rw [hstab] at hval; cases hval

/-- Uniform length-indexed Boolean family for directed `s-t` connectivity: at input length `m`,
sets `n = Nat.sqrt m`; for `2 ≤ n` evaluates `stConnFn n` on the first `n * n ≤ m` bits, and
returns `false` for `m < 4`. -/
def stConnFamily : BoolFamily :=
  fun m z =>
    let n := Nat.sqrt m
    if hn : 2 ≤ n then
      stConnFn n hn (fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sqrt_le m)⟩)
    else false

/-- Uniform length-indexed Boolean family for undirected `s-t` connectivity. -/
def undirSTConnFamily : BoolFamily :=
  fun m z =>
    let n := Nat.sqrt m
    if hn : 2 ≤ n then
      undirSTConnFn n hn (fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sqrt_le m)⟩)
    else false

/-- At every square input length `m = n * n` (`2 ≤ n`), `stConnFamily (n * n) = stConnFn n hn`. -/
theorem stConnFamily_at_sq (n : Nat) (hn : 2 ≤ n) (z : Assignment (n * n)) :
    stConnFamily (n * n) z = stConnFn n hn z := by
  dsimp only [stConnFamily]
  have hsq : Nat.sqrt (n * n) = n := Nat.sqrt_eq n
  split_ifs with h
  · have hcast : ∀ (n' : Nat) (heq : n' = n) (h' : 2 ≤ n'),
        stConnFn n' h' (fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt (heq ▸ Nat.le_refl _)⟩) =
          stConnFn n hn z := by
      intro n' heq h'; subst heq; rfl
    exact hcast (Nat.sqrt (n * n)) hsq h
  · exact False.elim (h (hsq.symm ▸ hn))

/-- At every square input length `m = n * n` (`2 ≤ n`),
`undirSTConnFamily (n * n) = undirSTConnFn n hn`. -/
theorem undirSTConnFamily_at_sq (n : Nat) (hn : 2 ≤ n) (z : Assignment (n * n)) :
    undirSTConnFamily (n * n) z = undirSTConnFn n hn z := by
  dsimp only [undirSTConnFamily]
  have hsq : Nat.sqrt (n * n) = n := Nat.sqrt_eq n
  split_ifs with h
  · have hcast : ∀ (n' : Nat) (heq : n' = n) (h' : 2 ≤ n'),
        undirSTConnFn n' h' (fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt (heq ▸ Nat.le_refl _)⟩) =
          undirSTConnFn n hn z := by
      intro n' heq h'; subst heq; rfl
    exact hcast (Nat.sqrt (n * n)) hsq h
  · exact False.elim (h (hsq.symm ▸ hn))

/-- `stConnFamily` is a monotone Boolean family. -/
theorem isMonotone_stConnFamily : IsMonotoneFamily stConnFamily := by
  intro m x y hxy hx
  dsimp only [stConnFamily] at hx ⊢
  split_ifs at hx ⊢ with hn
  exact stConnFn_monotone _ hn _ _ (fun i => hxy _) hx

/-- `undirSTConnFamily` is a monotone Boolean family. -/
theorem isMonotone_undirSTConnFamily : IsMonotoneFamily undirSTConnFamily := by
  intro m x y hxy hx
  dsimp only [undirSTConnFamily] at hx ⊢
  split_ifs at hx ⊢ with hn
  exact undirSTConnFn_monotone _ hn _ _ (fun i => hxy _) hx

/-- Reindex a `MonoBPLabel k` into `MonoBPLabel m` along a proof `k ≤ m`. -/
private def liftBPLabel {k m : Nat} (hkm : k ≤ m) : MonoBPLabel k → MonoBPLabel m
  | .none => .none
  | .always => .always
  | .var i => .var ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkm⟩

/-- Reindex a `MonoBP k` into `MonoBP m` along `k ≤ m`. -/
private def liftBP {k m : Nat} (hkm : k ≤ m) (bp : MonoBP k) : MonoBP m where
  numStates := bp.numStates
  numStates_pos := bp.numStates_pos
  accept := bp.accept
  edge u v := liftBPLabel hkm (bp.edge u v)

private theorem liftBP_reachWithin {k m : Nat} (hkm : k ≤ m) (bp : MonoBP k) (z : Assignment m) :
    ∀ (t : Nat) (u v : Fin bp.numStates),
      (liftBP hkm bp).reachWithin z t u v =
        bp.reachWithin (fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkm⟩) t u v := by
  intro t
  induction t with
  | zero => intro u v; rfl
  | succ t ih =>
      intro u v
      dsimp only [MonoBP.reachWithin]
      rw [ih u v]
      congr 1
      apply congrArg (List.any (List.finRange bp.numStates))
      funext w
      rw [ih u w]
      congr 1
      dsimp only [liftBP]
      cases bp.edge w v <;> rfl

/-- Trivial constant-`false` 2-state monotone branching program for small lengths `m < 4`. -/
private def falseBP (m : Nat) : MonoBP m where
  numStates := 2
  numStates_pos := by decide
  accept := ⟨1, by decide⟩
  edge _ _ := .none

private theorem falseBP_eval (m : Nat) (z : Assignment m) : (falseBP m).eval z = false := by
  have hzero : ∀ (t : Nat) (v : Fin 2),
      (falseBP m).reachWithin z t ⟨0, Nat.zero_lt_two⟩ v = decide (v.val = 0) := by
    intro t
    induction t with
    | zero =>
        intro v
        dsimp only [MonoBP.reachWithin, falseBP]
        by_cases hv : v.val = 0
        · have : (⟨0, Nat.zero_lt_two⟩ : Fin 2) = v := Fin.ext hv.symm
          simp [hv, this]
        · have hne : (⟨0, Nat.zero_lt_two⟩ : Fin 2) ≠ v := fun h => hv (congrArg Fin.val h).symm
          simp only [hv, decide_false, decide_eq_false_iff_not]
          exact hne
    | succ t ih =>
        intro v
        dsimp only [MonoBP.reachWithin]
        rw [ih v]
        have hfalse : ((List.finRange (falseBP m).numStates).any fun w =>
            (falseBP m).reachWithin z t ⟨0, Nat.zero_lt_two⟩ w && ((falseBP m).edge w v).eval z) =
            false := by
          apply List.any_eq_false.mpr
          intro w _; dsimp only [falseBP, MonoBPLabel.eval]; simp
        dsimp only [falseBP] at hfalse ⊢
        rw [hfalse, Bool.or_false]
  dsimp only [MonoBP.eval, falseBP]
  exact hzero 2 ⟨1, by decide⟩

/-- Directed `s-t` connectivity belongs to `mNL` (`stConnFamily ∈ mNL`). -/
theorem stConnFamily_in_mNL : InMonotoneNL stConnFamily := by
  refine ⟨2, 1, fun m =>
    let n := Nat.sqrt m
    if hn : 2 ≤ n then liftBP (Nat.sqrt_le m) (stConnBP n hn) else falseBP m, fun m => ?_⟩
  dsimp only
  split_ifs with hn
  · refine ⟨?_, fun z => ?_⟩
    · change Nat.sqrt m ≤ 2 * (m + 2) ^ 1 + 2
      have hsq : Nat.sqrt m ≤ m := Nat.sqrt_le_self m
      rw [Nat.pow_one]; omega
    · dsimp only [MonoBP.eval, stConnFamily]
      simp only [hn, ↓reduceDIte]
      exact liftBP_reachWithin (Nat.sqrt_le m) (stConnBP (Nat.sqrt m) hn) z _ _ _
  · refine ⟨by change 2 ≤ 2 * (m + 2) ^ 1 + 2; rw [Nat.pow_one]; omega, fun z => ?_⟩
    dsimp only [stConnFamily]
    simp only [hn, ↓reduceDIte]
    exact falseBP_eval m z

/-- Undirected `s-t` connectivity belongs to `mNL` (`undirSTConnFamily ∈ mNL`). -/
theorem undirSTConnFamily_in_mNL : InMonotoneNL undirSTConnFamily := by
  refine ⟨2, 1, fun m =>
    let n := Nat.sqrt m
    if hn : 2 ≤ n then liftBP (Nat.sqrt_le m) (undirSTConnBP n hn) else falseBP m, fun m => ?_⟩
  dsimp only
  split_ifs with hn
  · refine ⟨?_, fun z => ?_⟩
    · change Nat.sqrt m + Nat.sqrt m * Nat.sqrt m ≤ 2 * (m + 2) ^ 1 + 2
      have h1 : Nat.sqrt m ≤ m := Nat.sqrt_le_self m
      have h2 : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
      rw [Nat.pow_one]; omega
    · dsimp only [MonoBP.eval, undirSTConnFamily]
      simp only [hn, ↓reduceDIte]
      exact (liftBP_reachWithin (Nat.sqrt_le m) (undirSTConnBP (Nat.sqrt m) hn) z _ _ _).trans
        (undirSTConnBP_eval (Nat.sqrt m) hn _)
  · refine ⟨by change 2 ≤ 2 * (m + 2) ^ 1 + 2; rw [Nat.pow_one]; omega, fun z => ?_⟩
    dsimp only [undirSTConnFamily]
    simp only [hn, ↓reduceDIte]
    exact falseBP_eval m z

/-- Savitch simulation places directed `s-t` connectivity in `mNC²` (`stConnFamily ∈ mNC²`). -/
theorem stConnFamily_in_mNC2 : InMonotoneNCLevel 2 stConnFamily :=
  inMonotoneNL_subset_mNC2 stConnFamily_in_mNL

/-- Savitch simulation places undirected `s-t` connectivity in `mNC²`
(`undirSTConnFamily ∈ mNC²`). -/
theorem undirSTConnFamily_in_mNC2 : InMonotoneNCLevel 2 undirSTConnFamily :=
  inMonotoneNL_subset_mNC2 undirSTConnFamily_in_mNL

/-! ## Section 2: Exact Savitch `O(log² n)` Monotone Formula Upper Bounds -/

/-- Pairwise `OR` reduction pass over a list of `MonoFormula m` terms. -/
private def pairOrFormulas {m : Nat} : List (MonoFormula m) → List (MonoFormula m)
  | [] => []
  | [φ] => [φ]
  | φ₁ :: φ₂ :: rest => .or φ₁ φ₂ :: pairOrFormulas rest

private theorem pairOrFormulas_length {m : Nat} (fs : List (MonoFormula m)) :
    (pairOrFormulas fs).length = (fs.length + 1) / 2 := by
  cases fs with
  | nil => simp [pairOrFormulas]
  | cons φ₁ rest =>
      cases rest with
      | nil => simp [pairOrFormulas]
      | cons φ₂ tail =>
          have ih := pairOrFormulas_length tail
          simp only [pairOrFormulas, List.length_cons] at ih ⊢
          omega

private theorem pairOrFormulas_eval {m : Nat} (z : Assignment m) (fs : List (MonoFormula m)) :
    ((pairOrFormulas fs).any fun φ => φ.eval z) = fs.any (fun φ => φ.eval z) := by
  cases fs with
  | nil => simp [pairOrFormulas]
  | cons φ₁ rest =>
      cases rest with
      | nil => simp [pairOrFormulas]
      | cons φ₂ tail =>
          have ih := pairOrFormulas_eval z tail
          simp only [pairOrFormulas, List.any_cons, MonoFormula.eval, ih, Bool.or_assoc]

private theorem pairOrFormulas_depth {m : Nat} (D : Nat) (fs : List (MonoFormula m))
    (hD : ∀ φ ∈ fs, φ.depth ≤ D) :
    ∀ ψ ∈ pairOrFormulas fs, ψ.depth ≤ D + 1 := by
  cases fs with
  | nil => intro ψ hψ; simp [pairOrFormulas] at hψ
  | cons φ₁ rest =>
      cases rest with
      | nil =>
          intro ψ hψ
          simp only [pairOrFormulas, List.mem_singleton] at hψ
          subst hψ
          exact Nat.le_trans (hD ψ List.mem_cons_self) (Nat.le_succ D)
      | cons φ₂ tail =>
          intro ψ hψ
          simp only [pairOrFormulas, List.mem_cons] at hψ
          rcases hψ with rfl | hrest
          · dsimp only [MonoFormula.depth]
            have h1 := hD φ₁ List.mem_cons_self
            have h2 := hD φ₂ (List.mem_cons_of_mem _ List.mem_cons_self)
            omega
          · exact pairOrFormulas_depth D tail
              (fun φ hφ => hD φ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ))) ψ hrest

/-- Fuel-bounded balanced `OR` tree over `List (MonoFormula m)`. -/
private def balancedOrAux {m : Nat} : Nat → List (MonoFormula m) → MonoFormula m
  | _, [] => .const false
  | _, [φ] => φ
  | 0, φ :: _ => φ
  | fuel + 1, fs => balancedOrAux fuel (pairOrFormulas fs)

private theorem balancedOrAux_spec {m : Nat} :
    ∀ (fuel : Nat) (fs : List (MonoFormula m)),
      fs.length ≤ 2 ^ fuel →
      (∀ z : Assignment m, (balancedOrAux fuel fs).eval z = fs.any (fun φ => φ.eval z)) ∧
      (∀ D : Nat, (∀ φ ∈ fs, φ.depth ≤ D) → (balancedOrAux fuel fs).depth ≤ D + fuel) := by
  intro fuel
  induction fuel with
  | zero =>
      intro fs hlen
      cases fs with
      | nil => exact ⟨fun _ => rfl, fun _ _ => Nat.zero_le _⟩
      | cons φ rest =>
          cases rest with
          | nil =>
              exact ⟨fun z => by simp [balancedOrAux],
                fun D hD => hD φ List.mem_cons_self⟩
          | cons _ _ =>
              simp only [List.length_cons, Nat.pow_zero] at hlen; omega
  | succ fuel ih =>
      intro fs hlen
      cases fs with
      | nil => exact ⟨fun _ => rfl, fun _ _ => Nat.zero_le _⟩
      | cons φ rest =>
          cases rest with
          | nil =>
              exact ⟨fun z => by simp [balancedOrAux],
                fun D hD => Nat.le_trans (hD φ List.mem_cons_self) (Nat.le_add_right D _)⟩
          | cons φ₂ tail =>
              have hplen : (pairOrFormulas (φ :: φ₂ :: tail)).length ≤ 2 ^ fuel := by
                rw [pairOrFormulas_length]
                have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
                omega
              obtain ⟨hev, hdep⟩ := ih (pairOrFormulas (φ :: φ₂ :: tail)) hplen
              refine ⟨fun z => ?_, fun D hD => ?_⟩
              · dsimp only [balancedOrAux]
                rw [hev z, pairOrFormulas_eval z]
              · dsimp only [balancedOrAux]
                have h1 := hdep (D + 1) (pairOrFormulas_depth D (φ :: φ₂ :: tail) hD)
                omega

/-- Balanced `OR` tree over `fs : List (MonoFormula m)` of exact depth `≤ D + Nat.clog 2 fs.length`. -/
def balancedOrFormula {m : Nat} (fs : List (MonoFormula m)) : MonoFormula m :=
  balancedOrAux (Nat.clog 2 fs.length) fs

/-- Evaluation and depth specification of `balancedOrFormula`. -/
theorem balancedOrFormula_spec {m : Nat} (fs : List (MonoFormula m)) :
    (∀ z : Assignment m, (balancedOrFormula fs).eval z = fs.any (fun φ => φ.eval z)) ∧
    (∀ D : Nat, (∀ φ ∈ fs, φ.depth ≤ D) →
      (balancedOrFormula fs).depth ≤ D + Nat.clog 2 fs.length) :=
  balancedOrAux_spec (Nat.clog 2 fs.length) fs (Nat.le_pow_clog (by decide) fs.length)

/-- Recursive monotone Boolean matrix squaring formula `savitchStepFormula n base k u v`
computing `2^k`-step reachability from `u` to `v` starting from base-step formula `base`. -/
def savitchStepFormula (n : Nat) (base : Fin n → Fin n → MonoFormula (n * n)) :
    Nat → Fin n → Fin n → MonoFormula (n * n)
  | 0, u, v => if u = v then .const true else base u v
  | k + 1, u, v =>
      balancedOrFormula ((List.finRange n).map fun w =>
        .and (savitchStepFormula n base k u w) (savitchStepFormula n base k w v))

/-- Exact depth bound for `savitchStepFormula`:
`depth ≤ d₀ + k * (Nat.clog 2 n + 1)` when every `base u v` has depth `≤ d₀`. -/
theorem savitchStepFormula_depth_le (n : Nat) (base : Fin n → Fin n → MonoFormula (n * n))
    (d₀ : Nat) (hbase : ∀ u v, (base u v).depth ≤ d₀) :
    ∀ (k : Nat) (u v : Fin n),
      (savitchStepFormula n base k u v).depth ≤ d₀ + k * (Nat.clog 2 n + 1) := by
  intro k
  induction k with
  | zero =>
      intro u v
      dsimp only [savitchStepFormula]
      split_ifs
      · exact Nat.zero_le _
      · simpa using hbase u v
  | succ k ih =>
      intro u v
      dsimp only [savitchStepFormula]
      let fs := (List.finRange n).map fun w =>
        MonoFormula.and (savitchStepFormula n base k u w) (savitchStepFormula n base k w v)
      have hlen : fs.length = n := by dsimp only [fs]; rw [List.length_map, List.length_finRange]
      have hspec := (balancedOrFormula_spec fs).2 (d₀ + k * (Nat.clog 2 n + 1) + 1) (by
        intro φ hφ
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hφ
        dsimp only [MonoFormula.depth]
        have h1 := ih u w
        have h2 := ih w v
        omega)
      rw [hlen] at hspec
      have harith : d₀ + k * (Nat.clog 2 n + 1) + 1 + Nat.clog 2 n =
          d₀ + (k + 1) * (Nat.clog 2 n + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact harith ▸ hspec

/-- Evaluation of `savitchStepFormula` matches `MonoBP.reachPow2` of `stConnBP`. -/
theorem savitchStepFormula_eval_reachPow2 {n : Nat} (hn : 2 ≤ n)
    (base : Fin n → Fin n → MonoFormula (n * n)) (f : Assignment (n * n) → Assignment (n * n))
    (hbase : ∀ z u v, (base u v).eval z = f z (stEdgeIdx n u v)) :
    ∀ (k : Nat) (z : Assignment (n * n)) (u v : Fin n),
      (savitchStepFormula n base k u v).eval z = (stConnBP n hn).reachPow2 (f z) k u v := by
  intro k
  induction k with
  | zero =>
      intro z u v
      dsimp only [savitchStepFormula, MonoBP.reachPow2, stConnBP, MonoBPLabel.eval]
      by_cases huv : u = v
      · simp [huv, MonoFormula.eval]
      · simp [huv, hbase]
  | succ k ih =>
      intro z u v
      dsimp only [savitchStepFormula, MonoBP.reachPow2]
      rw [(balancedOrFormula_spec _).1 z, List.any_map]
      apply congrArg (List.any (List.finRange n))
      funext w
      dsimp only [Function.comp_def, MonoFormula.eval]
      rw [ih z u w, ih z w v]

private theorem reachPow2_eq_stConnFn {n : Nat} (hn : 2 ≤ n) (z : Assignment (n * n)) :
    (stConnBP n hn).reachPow2 z (Nat.clog 2 n) (stSource n hn) (stSink n hn) =
      stConnFn n hn z := by
  have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have hiff : ∀ (k : Nat) (u v : Fin n),
      (stConnBP n hn).reachPow2 z k u v = true ↔
        (stConnBP n hn).reachWithin z (2 ^ k) u v = true := by
    intro k
    induction k with
    | zero =>
        intro u v
        constructor
        · intro h
          dsimp only [MonoBP.reachPow2] at h
          rcases Bool.or_eq_true_iff.mp h with heq | he
          · have huv : u = v := of_decide_eq_true heq
            subst huv
            change ((stConnBP n hn).reachWithin z 0 u u || _) = true
            exact Bool.or_eq_true_iff.mpr (Or.inl (by
              dsimp only [MonoBP.reachWithin, stConnBP]; simp))
          · change (_ || (List.finRange (stConnBP n hn).numStates).any fun w =>
                (stConnBP n hn).reachWithin z 0 u w &&
                  MonoBPLabel.eval z ((stConnBP n hn).edge w v)) = true
            exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
              ⟨u, List.mem_finRange u, Bool.and_eq_true_iff.mpr
                ⟨by dsimp only [MonoBP.reachWithin, stConnBP]; simp, he⟩⟩))
        · intro h
          change (stConnBP n hn).reachWithin z 1 u v = true at h
          dsimp only [MonoBP.reachWithin, stConnBP] at h
          rcases Bool.or_eq_true_iff.mp h with heq | hstep
          · exact Bool.or_eq_true_iff.mpr (Or.inl heq)
          · obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hstep
            obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hw
            have huw : u = w := of_decide_eq_true h1
            subst huw; exact Bool.or_eq_true_iff.mpr (Or.inr h2)
    | succ k ih =>
        intro u v
        have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
        constructor
        · intro h
          dsimp only [MonoBP.reachPow2] at h
          obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h
          obtain ⟨h1, h2'⟩ := Bool.and_eq_true_iff.mp hw
          rw [h2]
          exact monoBP_reachWithin_trans (stConnBP n hn) z (2 ^ k) (2 ^ k) u w v
            ((ih u w).mp h1) ((ih w v).mp h2')
        · intro h
          rw [h2] at h
          have hsplit : ∀ (a b : Nat) (x y : Fin n),
              (stConnBP n hn).reachWithin z (a + b) x y = true →
              ∃ w : Fin n, (stConnBP n hn).reachWithin z a x w = true ∧
                (stConnBP n hn).reachWithin z b w y = true := by
            intro a b
            induction b with
            | zero =>
                intro x y hr
                exact ⟨y, by simpa using hr, by simp only [MonoBP.reachWithin, decide_eq_true_eq]; rfl⟩
            | succ b ihb =>
                intro x y hr
                have hr' : (stConnBP n hn).reachWithin z ((a + b) + 1) x y = true := by
                  simpa [Nat.add_assoc] using hr
                dsimp only [MonoBP.reachWithin] at hr'
                rcases Bool.or_eq_true_iff.mp hr' with h1 | h2'
                · obtain ⟨w, hw1, hw2⟩ := ihb x y h1
                  exact ⟨w, hw1, monoBP_reachWithin_step_mono (stConnBP n hn) z
                    (Nat.le_succ b) w y hw2⟩
                · obtain ⟨mid, _, hpair⟩ := List.any_eq_true.mp h2'
                  obtain ⟨h1, h2''⟩ := Bool.and_eq_true_iff.mp hpair
                  obtain ⟨w, hw1, hw2⟩ := ihb x mid h1
                  refine ⟨w, hw1, ?_⟩
                  dsimp only [MonoBP.reachWithin]
                  exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
                    ⟨mid, List.mem_finRange _, Bool.and_eq_true_iff.mpr ⟨hw2, h2''⟩⟩))
          obtain ⟨w, hw1, hw2⟩ := hsplit (2 ^ k) (2 ^ k) u v h
          exact List.any_eq_true.mpr ⟨w, List.mem_finRange w,
            Bool.and_eq_true_iff.mpr ⟨(ih u w).mpr hw1, (ih w v).mpr hw2⟩⟩
  cases hval : (stConnBP n hn).reachPow2 z (Nat.clog 2 n) (stSource n hn) (stSink n hn) with
  | true =>
      symm
      exact stConnBP_stabilizes_at_n hn z (stSource n hn) (stSink n hn)
        (2 ^ Nat.clog 2 n) hpow ((hiff _ _ _).mp hval)
  | false =>
      cases hst : stConnFn n hn z with
      | false => rfl
      | true =>
          exfalso
          have h1 := monoBP_reachWithin_step_mono (stConnBP n hn) z hpow
            (stSource n hn) (stSink n hn) hst
          rw [(hiff _ _ _).mpr h1] at hval; cases hval

/-- Explicit Savitch monotone formula computing directed `s-t` connectivity on `n` vertices. -/
def savitchDirFormula (n : Nat) (hn : 2 ≤ n) : MonoFormula (n * n) :=
  savitchStepFormula n (fun u v => .var (stEdgeIdx n u v)) (Nat.clog 2 n)
    (stSource n hn) (stSink n hn)

/-- Explicit Savitch monotone formula computing undirected `s-t` connectivity on `n` vertices. -/
def savitchUndirFormula (n : Nat) (hn : 2 ≤ n) : MonoFormula (n * n) :=
  savitchStepFormula n (fun u v => .or (.var (stEdgeIdx n u v)) (.var (stEdgeIdx n v u)))
    (Nat.clog 2 n) (stSource n hn) (stSink n hn)

/-- **Savitch `O(log² n)` Monotone Formula Upper Bound (Directed `s-t` Connectivity):**
`savitchDirFormula n hn` computes `stConnFn n hn` with exact monotone formula depth
`≤ Nat.clog 2 n * (Nat.clog 2 n + 1)`. -/
theorem stConn_savitch_monoFormula_ub (n : Nat) (hn : 2 ≤ n) :
    (∀ z : Assignment (n * n), (savitchDirFormula n hn).eval z = stConnFn n hn z) ∧
    (savitchDirFormula n hn).depth ≤ Nat.clog 2 n * (Nat.clog 2 n + 1) := by
  refine ⟨fun z => ?_, ?_⟩
  · dsimp only [savitchDirFormula]
    rw [savitchStepFormula_eval_reachPow2 hn _ id (fun _ _ _ => rfl)]
    exact reachPow2_eq_stConnFn hn z
  · dsimp only [savitchDirFormula]
    have h := savitchStepFormula_depth_le n (fun u v => .var (stEdgeIdx n u v)) 0
      (fun _ _ => Nat.le_refl 0) (Nat.clog 2 n) (stSource n hn) (stSink n hn)
    simpa only [Nat.zero_add] using h

/-- **Savitch `O(log² n)` Monotone Formula Upper Bound (Undirected `s-t` Connectivity):**
`savitchUndirFormula n hn` computes `undirSTConnFn n hn` with exact monotone formula depth
`≤ Nat.clog 2 n * (Nat.clog 2 n + 1) + 1`. -/
theorem undirSTConn_savitch_monoFormula_ub (n : Nat) (hn : 2 ≤ n) :
    (∀ z : Assignment (n * n), (savitchUndirFormula n hn).eval z = undirSTConnFn n hn z) ∧
    (savitchUndirFormula n hn).depth ≤ Nat.clog 2 n * (Nat.clog 2 n + 1) + 1 := by
  refine ⟨fun z => ?_, ?_⟩
  · dsimp only [savitchUndirFormula]
    rw [savitchStepFormula_eval_reachPow2 hn _ (symAssign n) (fun z u v => by
      simp [MonoFormula.eval, symAssign_stEdgeIdx])]
    exact reachPow2_eq_stConnFn hn (symAssign n z)
  · have h := savitchStepFormula_depth_le n
      (fun u v => .or (.var (stEdgeIdx n u v)) (.var (stEdgeIdx n v u))) 1
      (fun _ _ => Nat.le_refl 1) (Nat.clog 2 n) (stSource n hn) (stSink n hn)
    dsimp only [savitchUndirFormula]; omega

/-! ## Section 3: Layered `s-t` Connectivity & Monotone Projections -/

/-- Total number of vertices in a layered graph of length `L` (`L + 1` layers: `s`, `L - 1`
internal layers of width `W`, and `t`): `layeredNumVerts L W = (L - 1) * W + 2`. -/
def layeredNumVerts (L W : Nat) : Nat :=
  (L - 1) * W + 2

/-- Vertex count is always at least `2`. -/
theorem layeredNumVerts_ge_two (L W : Nat) : 2 ≤ layeredNumVerts L W := by
  dsimp only [layeredNumVerts]; omega

/-- Embed internal vertex `(layer i, slot w)` (`i : Fin (L - 1)`, `w : Fin W`) into `Fin N`
whenever `layeredNumVerts L W ≤ N` (reserved slots: `0` = `s`, `N - 1` = `t`). -/
def layeredVert {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (i : Fin (L - 1)) (w : Fin W) : Fin N :=
  ⟨1 + i.val * W + w.val, by
    have h1 : i.val * W + w.val < (i.val + 1) * W := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (i.val + 1) * W ≤ (L - 1) * W := Nat.mul_le_mul_right W i.isLt
    dsimp only [layeredNumVerts] at hN; omega⟩

/-- Every internal layered vertex is distinct from `stSource` (`0`) and `stSink` (`N - 1`). -/
theorem layeredVert_ne_endpoints {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (i : Fin (L - 1)) (w : Fin W) :
    layeredVert hN i w ≠ stSource N (by have := layeredNumVerts_ge_two L W; omega) ∧
    layeredVert hN i w ≠ stSink N (by have := layeredNumVerts_ge_two L W; omega) := by
  have hlt : 1 + i.val * W + w.val < (L - 1) * W + 1 := by
    have h1 : i.val * W + w.val < (i.val + 1) * W := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (i.val + 1) * W ≤ (L - 1) * W := Nat.mul_le_mul_right W i.isLt
    omega
  dsimp only [layeredNumVerts] at hN
  constructor <;> intro heq <;> have hv := congrArg Fin.val heq <;>
    dsimp only [layeredVert, stSource, stSink] at hv <;> omega

/-- Injectivity of `layeredVert hN`. -/
theorem layeredVert_inj {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    {i₁ i₂ : Fin (L - 1)} {w₁ w₂ : Fin W}
    (h : layeredVert hN i₁ w₁ = layeredVert hN i₂ w₂) : i₁ = i₂ ∧ w₁ = w₂ := by
  have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le _) w₁.isLt
  have hv : i₁.val * W + w₁.val = i₂.val * W + w₂.val := by
    have := congrArg Fin.val h; dsimp only [layeredVert] at this; omega
  have hdiv : i₁.val = i₂.val := by
    have h1 : (i₁.val * W + w₁.val) / W = i₁.val := by
      rw [Nat.mul_comm i₁.val W, Nat.mul_add_div hW, Nat.div_eq_of_lt w₁.isLt, Nat.add_zero]
    have h2 : (i₂.val * W + w₂.val) / W = i₂.val := by
      rw [Nat.mul_comm i₂.val W, Nat.mul_add_div hW, Nat.div_eq_of_lt w₂.isLt, Nat.add_zero]
    rw [← h1, hv, h2]
  have hmod : w₁.val = w₂.val := by
    have h1 : (i₁.val * W + w₁.val) % W = w₁.val := by
      rw [Nat.mul_comm i₁.val W, Nat.mul_add_mod, Nat.mod_eq_of_lt w₁.isLt]
    have h2 : (i₂.val * W + w₂.val) % W = w₂.val := by
      rw [Nat.mul_comm i₂.val W, Nat.mul_add_mod, Nat.mod_eq_of_lt w₂.isLt]
    rw [← h1, hv, h2]
  exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

/-- Number of inter-layer edge variables in `layeredSTConn L W` (`2 ≤ L`):
`W` edges from `s` to layer `1`, `(L - 2) * W * W` internal edges, and `W` edges from
layer `L - 1` to `t`. -/
def layeredNumVars (L W : Nat) : Nat :=
  W + (L - 2) * (W * W) + W

/-- Positivity of `layeredNumVars L W` when `1 ≤ W`. -/
theorem layeredNumVars_pos (L W : Nat) (hW : 1 ≤ W) : 0 < layeredNumVars L W := by
  dsimp only [layeredNumVars]; omega

/-- Variable index for edge `(s, (0, w))` from source to layer `1`. -/
def layeredStartVar (L W : Nat) (w : Fin W) : Fin (layeredNumVars L W) :=
  ⟨w.val, by dsimp only [layeredNumVars]; omega⟩

/-- Variable index for inter-layer edge `((i, u), (i + 1, v))` (`i : Fin (L - 2)`). -/
def layeredMidVar (L W : Nat) (i : Fin (L - 2)) (u v : Fin W) : Fin (layeredNumVars L W) :=
  ⟨W + i.val * (W * W) + u.val * W + v.val, by
    have h1 : u.val * W + v.val < (u.val + 1) * W := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (u.val + 1) * W ≤ W * W := Nat.mul_le_mul_right W u.isLt
    have h3 : i.val * (W * W) + (u.val * W + v.val) < (i.val + 1) * (W * W) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h4 : (i.val + 1) * (W * W) ≤ (L - 2) * (W * W) := Nat.mul_le_mul_right (W * W) i.isLt
    dsimp only [layeredNumVars]; omega⟩

/-- Variable index for edge `((L - 2, w), t)` from layer `L - 1` to sink. -/
def layeredEndVar (L W : Nat) (w : Fin W) : Fin (layeredNumVars L W) :=
  ⟨W + (L - 2) * (W * W) + w.val, by dsimp only [layeredNumVars]; omega⟩

/-- Layer index `0 .. L - 1` associated to any edge variable of `layeredSTConn L W`. -/
def layeredVarLayer {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (e : Fin (layeredNumVars L W)) : Fin L :=
  if _hw : e.val < W then ⟨0, by omega⟩
  else if hmid : e.val < W + (L - 2) * (W * W) then
    ⟨1 + (e.val - W) / (W * W), by
      have hWW : 0 < W * W := Nat.mul_pos hW hW
      have hdiv : (e.val - W) / (W * W) < L - 2 :=
        (Nat.div_lt_iff_lt_mul hWW).mpr (by omega)
      omega⟩
  else ⟨L - 1, by omega⟩

/-- `layeredVarLayer` on `layeredStartVar` is `0`. -/
@[simp] theorem layeredVarLayer_start {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W) (w : Fin W) :
    layeredVarLayer hL hW (layeredStartVar L W w) = ⟨0, by omega⟩ := by
  dsimp only [layeredVarLayer, layeredStartVar]
  simp [w.isLt]

/-- `layeredVarLayer` on `layeredMidVar` is `i + 1`. -/
@[simp] theorem layeredVarLayer_mid {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (i : Fin (L - 2)) (u v : Fin W) :
    layeredVarLayer hL hW (layeredMidVar L W i u v) = ⟨1 + i.val, by omega⟩ := by
  have hWW : 0 < W * W := Nat.mul_pos hW hW
  have huv_lt : u.val * W + v.val < W * W := by
    have h1 : u.val * W + v.val < (u.val + 1) * W := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right W u.isLt)
  have hlt : W + i.val * (W * W) + u.val * W + v.val < W + (L - 2) * (W * W) := by
    have h3 : i.val * (W * W) + (u.val * W + v.val) < (i.val + 1) * (W * W) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h4 : (i.val + 1) * (W * W) ≤ (L - 2) * (W * W) := Nat.mul_le_mul_right (W * W) i.isLt
    omega
  dsimp only [layeredVarLayer, layeredMidVar]
  have hnotlt : ¬ W + i.val * (W * W) + u.val * W + v.val < W := by omega
  simp only [hnotlt, hlt, ↓reduceIte, ↓reduceDIte]
  apply Fin.ext
  dsimp only
  have hsub : W + i.val * (W * W) + u.val * W + v.val - W =
      i.val * (W * W) + (u.val * W + v.val) := by omega
  rw [hsub, Nat.mul_comm i.val (W * W), Nat.mul_add_div hWW,
    Nat.div_eq_of_lt huv_lt, Nat.add_zero]

/-- `layeredVarLayer` on `layeredEndVar` is `L - 1`. -/
@[simp] theorem layeredVarLayer_end {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W) (w : Fin W) :
    layeredVarLayer hL hW (layeredEndVar L W w) = ⟨L - 1, by omega⟩ := by
  dsimp only [layeredVarLayer, layeredEndVar]
  have h1 : ¬ W + (L - 2) * (W * W) + w.val < W := by omega
  have h2 : ¬ W + (L - 2) * (W * W) + w.val < W + (L - 2) * (W * W) := by omega
  simp [h1, h2]

/-- Reachability vector at internal layer `d` (`0 ≤ d ≤ L - 2`) of `layeredSTConn L W`. -/
def layeredReachAt {L W : Nat} (z : Assignment (layeredNumVars L W)) :
    (d : Nat) → d < L - 1 → Fin W → Bool
  | 0, _, w => z (layeredStartVar L W w)
  | d + 1, hd, v =>
      (List.finRange W).any fun u =>
        layeredReachAt z d (by omega) u && z (layeredMidVar L W ⟨d, by omega⟩ u v)

/-- Layered `s-t` connectivity `layeredSTConn L W` on `L + 1` layers (`2 ≤ L`, `1 ≤ W`):
`true` iff there exists a directed path `s → v_1 → ... → v_{L-1} → t`. -/
def layeredSTConn (L W : Nat) (hL : 2 ≤ L) (_hW : 1 ≤ W)
    (z : Assignment (layeredNumVars L W)) : Bool :=
  (List.finRange W).any fun w =>
    layeredReachAt z (L - 2) (by omega) w && z (layeredEndVar L W w)

/-- Monotonicity of `layeredReachAt` in the edge assignment `z`. -/
private theorem layeredReachAt_mono {L W : Nat} {x y : Assignment (layeredNumVars L W)}
    (hxy : ∀ e, x e = true → y e = true) :
    ∀ (d : Nat) (hd : d < L - 1) (w : Fin W),
      layeredReachAt x d hd w = true → layeredReachAt y d hd w = true := by
  intro d
  induction d with
  | zero => intro _ w h; exact hxy _ h
  | succ d ih =>
      intro hd v h
      dsimp only [layeredReachAt] at h ⊢
      obtain ⟨u, _, hpair⟩ := List.any_eq_true.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hpair
      exact List.any_eq_true.mpr ⟨u, List.mem_finRange _,
        Bool.and_eq_true_iff.mpr ⟨ih (by omega) u h1, hxy _ h2⟩⟩

/-- Layered `s-t` connectivity `layeredSTConn L W` is a monotone Boolean function. -/
theorem layeredSTConn_monotone (L W : Nat) (hL : 2 ≤ L) (hW : 1 ≤ W) :
    IsMonotone (layeredSTConn L W hL hW) := by
  intro x y hxy hx
  dsimp only [layeredSTConn] at hx ⊢
  obtain ⟨w, _, hpair⟩ := List.any_eq_true.mp hx
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hpair
  exact List.any_eq_true.mpr ⟨w, List.mem_finRange _,
    Bool.and_eq_true_iff.mpr ⟨layeredReachAt_mono hxy (L - 2) (by omega) w h1, hxy _ h2⟩⟩

/-- Vertex coloring `vertColor hN y : Fin N → Bool` induced by Bob's internal-layer coloring
`y : YDom (L - 1) W`: `s = 0` gets `false`, `t = N - 1` gets `true`, internal vertex `(i, w)`
gets `y i w`, and any padding vertices get `false`. -/
def vertColor {L W N : Nat} (_hN : layeredNumVerts L W ≤ N)
    (y : YDom (L - 1) W) (u : Fin N) : Bool :=
  if u.val = 0 then false
  else if u.val = N - 1 then true
  else if hu : u.val - 1 < (L - 1) * W then
    if hW : 0 < W then
      y ⟨(u.val - 1) / W, (Nat.div_lt_iff_lt_mul hW).mpr hu⟩ ⟨(u.val - 1) % W, Nat.mod_lt _ hW⟩
    else false
  else false

/-- `vertColor` assigns `false` to `stSource`. -/
@[simp] theorem vertColor_source {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (y : YDom (L - 1) W) :
    vertColor hN y (stSource N (by have := layeredNumVerts_ge_two L W; omega)) = false := by
  simp [vertColor, stSource]

/-- `vertColor` assigns `true` to `stSink`. -/
@[simp] theorem vertColor_sink {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (y : YDom (L - 1) W) :
    vertColor hN y (stSink N (by have := layeredNumVerts_ge_two L W; omega)) = true := by
  have hge := layeredNumVerts_ge_two L W
  have hne : N - 1 ≠ 0 := by omega
  simp [vertColor, stSink, hne]

/-- `vertColor` recovers `y i w` on every internal vertex `layeredVert hN i w`. -/
@[simp] theorem vertColor_layeredVert {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (y : YDom (L - 1) W) (i : Fin (L - 1)) (w : Fin W) :
    vertColor hN y (layeredVert hN i w) = y i w := by
  have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le _) w.isLt
  have hlt1 : i.val * W + w.val < (L - 1) * W := by
    have h1 : i.val * W + w.val < (i.val + 1) * W := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right W i.isLt)
  dsimp only [layeredNumVerts] at hN
  have hne0 : 1 + i.val * W + w.val ≠ 0 := by omega
  have hneN : 1 + i.val * W + w.val ≠ N - 1 := by omega
  have hsub : 1 + i.val * W + w.val - 1 = i.val * W + w.val := by omega
  have hdiv : (i.val * W + w.val) / W = i.val := by
    rw [Nat.mul_comm i.val W, Nat.mul_add_div hW, Nat.div_eq_of_lt w.isLt, Nat.add_zero]
  have hmod : (i.val * W + w.val) % W = w.val := by
    rw [Nat.mul_comm i.val W, Nat.mul_add_mod, Nat.mod_eq_of_lt w.isLt]
  dsimp only [vertColor, layeredVert]
  simp only [hne0, hneN, ↓reduceIte, hsub, hlt1, hW, ↓reduceDIte]
  exact congrArg₂ y (Fin.ext hdiv) (Fin.ext hmod)

/-- Path vertex at layer index `idx ≤ L` determined by Alice's path `x : XDom (L - 1) W`,
embedded into `Fin N` (`layeredNumVerts L W ≤ N`). -/
def pathVert {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (x : XDom (L - 1) W) (idx : Nat) : Fin N :=
  if idx = 0 then stSource N (by have := layeredNumVerts_ge_two L W; omega)
  else if h : idx - 1 < L - 1 then layeredVert hN ⟨idx - 1, h⟩ (x ⟨idx - 1, h⟩)
  else stSink N (by have := layeredNumVerts_ge_two L W; omega)

/-- Color of Alice's path vertex at layer `idx` under Bob's coloring `y : YDom (L - 1) W`:
layer `0` (`s`) has color `false`, internal layers `1 .. L - 1` have `y (idx - 1) (x (idx - 1))`,
and layer `L` (`t`) has color `true`. -/
def pathColorAt (L W : Nat) (x : XDom (L - 1) W) (y : YDom (L - 1) W) (idx : Nat) : Bool :=
  if idx = 0 then false
  else if h : idx - 1 < L - 1 then y ⟨idx - 1, h⟩ (x ⟨idx - 1, h⟩)
  else true

/-- `vertColor hN y (pathVert hN x idx) = pathColorAt L W x y idx`. -/
theorem vertColor_pathVert {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (x : XDom (L - 1) W) (y : YDom (L - 1) W) (idx : Nat) :
    vertColor hN y (pathVert hN x idx) = pathColorAt L W x y idx := by
  dsimp only [pathVert, pathColorAt]
  split_ifs with h0 h1
  · exact vertColor_source hN y
  · exact vertColor_layeredVert hN y _ _
  · exact vertColor_sink hN y

/-- Alice's layered edge assignment containing exactly the `L` edges of path `x : XDom (L - 1) W`. -/
def pathToLayeredAssign {L W : Nat} (hL : 2 ≤ L) (_hW : 1 ≤ W)
    (x : XDom (L - 1) W) : Assignment (layeredNumVars L W) :=
  fun e =>
    if e.val < W then
      decide (e.val = (x ⟨0, by omega⟩).val)
    else if hmid : e.val < W + (L - 2) * (W * W) then
      let off := e.val - W
      let i := off / (W * W)
      let rem := off % (W * W)
      let u := rem / W
      let v := rem % W
      if hi : i + 1 < L - 1 then
        decide (u = (x ⟨i, by omega⟩).val ∧ v = (x ⟨i + 1, hi⟩).val)
      else false
    else
      decide (e.val - (W + (L - 2) * (W * W)) = (x ⟨L - 2, by omega⟩).val)

/-- Evaluation of `pathToLayeredAssign` on `layeredStartVar`. -/
theorem pathToLayeredAssign_start {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (x : XDom (L - 1) W) (w : Fin W) :
    pathToLayeredAssign hL hW x (layeredStartVar L W w) = decide (w = x ⟨0, by omega⟩) := by
  dsimp only [pathToLayeredAssign, layeredStartVar]
  simp only [w.isLt, ↓reduceIte]
  exact decide_eq_decide.mpr ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

/-- Evaluation of `pathToLayeredAssign` on `layeredMidVar`. -/
theorem pathToLayeredAssign_mid {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (x : XDom (L - 1) W) (i : Fin (L - 2)) (u v : Fin W) :
    pathToLayeredAssign hL hW x (layeredMidVar L W i u v) =
      decide (u = x ⟨i.val, by omega⟩ ∧ v = x ⟨i.val + 1, by omega⟩) := by
  have hWW : 0 < W * W := Nat.mul_pos hW hW
  have huv_lt : u.val * W + v.val < W * W := by
    have h1 : u.val * W + v.val < (u.val + 1) * W := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right W u.isLt)
  have hlt : W + i.val * (W * W) + u.val * W + v.val < W + (L - 2) * (W * W) := by
    have h3 : i.val * (W * W) + (u.val * W + v.val) < (i.val + 1) * (W * W) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h4 : (i.val + 1) * (W * W) ≤ (L - 2) * (W * W) := Nat.mul_le_mul_right (W * W) i.isLt
    omega
  have hnotlt : ¬ W + i.val * (W * W) + u.val * W + v.val < W := by omega
  have hsub : W + i.val * (W * W) + u.val * W + v.val - W =
      i.val * (W * W) + (u.val * W + v.val) := by omega
  have hdivI : (i.val * (W * W) + (u.val * W + v.val)) / (W * W) = i.val := by
    rw [Nat.mul_comm i.val (W * W), Nat.mul_add_div hWW, Nat.div_eq_of_lt huv_lt, Nat.add_zero]
  have hmodI : (i.val * (W * W) + (u.val * W + v.val)) % (W * W) = u.val * W + v.val := by
    rw [Nat.mul_comm i.val (W * W), Nat.mul_add_mod, Nat.mod_eq_of_lt huv_lt]
  have hdivU : (u.val * W + v.val) / W = u.val := by
    rw [Nat.mul_comm u.val W, Nat.mul_add_div hW, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  have hmodV : (u.val * W + v.val) % W = v.val := by
    rw [Nat.mul_comm u.val W, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  have hi1 : i.val + 1 < L - 1 := by omega
  dsimp only [pathToLayeredAssign, layeredMidVar]
  simp only [hnotlt, hlt, ↓reduceIte, ↓reduceDIte, hsub, hdivI, hmodI, hdivU, hmodV, hi1]
  exact decide_eq_decide.mpr
    ⟨fun ⟨h1, h2⟩ => ⟨Fin.ext h1, Fin.ext h2⟩,
     fun ⟨h1, h2⟩ => ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩⟩

/-- Evaluation of `pathToLayeredAssign` on `layeredEndVar`. -/
theorem pathToLayeredAssign_end {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (x : XDom (L - 1) W) (w : Fin W) :
    pathToLayeredAssign hL hW x (layeredEndVar L W w) = decide (w = x ⟨L - 2, by omega⟩) := by
  have h1 : ¬ W + (L - 2) * (W * W) + w.val < W := by omega
  have h2 : ¬ W + (L - 2) * (W * W) + w.val < W + (L - 2) * (W * W) := by omega
  have hsub : W + (L - 2) * (W * W) + w.val - (W + (L - 2) * (W * W)) = w.val := by omega
  dsimp only [pathToLayeredAssign, layeredEndVar]
  simp only [h1, h2, ↓reduceIte, ↓reduceDIte, hsub]
  exact decide_eq_decide.mpr ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

/-- Every path `x : XDom (L - 1) W` satisfies `layeredSTConn L W (pathToLayeredAssign x) = true`. -/
theorem layeredSTConn_pathToLayeredAssign {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (x : XDom (L - 1) W) :
    layeredSTConn L W hL hW (pathToLayeredAssign hL hW x) = true := by
  have hreach : ∀ (d : Nat) (hd : d < L - 1),
      layeredReachAt (pathToLayeredAssign hL hW x) d hd (x ⟨d, hd⟩) = true := by
    intro d
    induction d with
    | zero =>
        intro hd
        dsimp only [layeredReachAt]
        rw [pathToLayeredAssign_start]
        exact decide_eq_true rfl
    | succ d ih =>
        intro hd
        dsimp only [layeredReachAt]
        refine List.any_eq_true.mpr ⟨x ⟨d, by omega⟩, List.mem_finRange _,
          Bool.and_eq_true_iff.mpr ⟨ih (by omega), ?_⟩⟩
        rw [pathToLayeredAssign_mid]
        exact decide_eq_true ⟨rfl, rfl⟩
  dsimp only [layeredSTConn]
  refine List.any_eq_true.mpr ⟨x ⟨L - 2, by omega⟩, List.mem_finRange _,
    Bool.and_eq_true_iff.mpr ⟨hreach (L - 2) (by omega), ?_⟩⟩
  rw [pathToLayeredAssign_end]
  exact decide_eq_true rfl

/-- Bob's layered cut assignment for `y : YDom (L - 1) W`: includes every inter-layer edge
EXCEPT those going from a `false`-colored vertex to a `true`-colored vertex. -/
def cutToLayeredAssign {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (y : YDom (L - 1) W) : Assignment (layeredNumVars L W) :=
  fun e =>
    if hw : e.val < W then
      !(y ⟨0, by omega⟩ ⟨e.val, hw⟩)
    else if hmid : e.val < W + (L - 2) * (W * W) then
      let off := e.val - W
      let i := off / (W * W)
      let rem := off % (W * W)
      let u := rem / W
      let v := rem % W
      if hi : i + 1 < L - 1 then
        let hu : u < W := by
          have hrem : rem < W * W := Nat.mod_lt _ (Nat.mul_pos hW hW)
          exact (Nat.div_lt_iff_lt_mul hW).mpr hrem
        y ⟨i, by omega⟩ ⟨u, hu⟩ || !(y ⟨i + 1, hi⟩ ⟨v, Nat.mod_lt _ hW⟩)
      else false
    else
      let w := e.val - (W + (L - 2) * (W * W))
      if hw' : w < W then y ⟨L - 2, by omega⟩ ⟨w, hw'⟩ else false

/-- Every `s-t` cut coloring `y : YDom (L - 1) W` satisfies
`layeredSTConn L W (cutToLayeredAssign y) = false`. -/
theorem layeredSTConn_cutToLayeredAssign {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (y : YDom (L - 1) W) :
    layeredSTConn L W hL hW (cutToLayeredAssign hL hW y) = false := by
  have hinv : ∀ (d : Nat) (hd : d < L - 1) (w : Fin W),
      layeredReachAt (cutToLayeredAssign hL hW y) d hd w = true → y ⟨d, hd⟩ w = false := by
    intro d
    induction d with
    | zero =>
        intro hd w hr
        dsimp only [layeredReachAt, cutToLayeredAssign, layeredStartVar] at hr
        simp only [w.isLt, ↓reduceDIte, Fin.eta] at hr
        cases h : y ⟨0, hd⟩ w <;> simp [h] at hr ⊢
    | succ d ih =>
        intro hd v hr
        dsimp only [layeredReachAt] at hr
        obtain ⟨u, _, hpair⟩ := List.any_eq_true.mp hr
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hpair
        have hu0 : y ⟨d, by omega⟩ u = false := ih (by omega) u h1
        have hWW : 0 < W * W := Nat.mul_pos hW hW
        have huv_lt : u.val * W + v.val < W * W := by
          have h1' : u.val * W + v.val < (u.val + 1) * W := by rw [Nat.add_mul, Nat.one_mul]; omega
          exact Nat.lt_of_lt_of_le h1' (Nat.mul_le_mul_right W u.isLt)
        have hlt : W + d * (W * W) + u.val * W + v.val < W + (L - 2) * (W * W) := by
          have h3 : d * (W * W) + (u.val * W + v.val) < (d + 1) * (W * W) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have h4 : (d + 1) * (W * W) ≤ (L - 2) * (W * W) := Nat.mul_le_mul_right (W * W) (by omega)
          omega
        have hnotlt : ¬ W + d * (W * W) + u.val * W + v.val < W := by omega
        have hsub : W + d * (W * W) + u.val * W + v.val - W =
            d * (W * W) + (u.val * W + v.val) := by omega
        have hdivI : (d * (W * W) + (u.val * W + v.val)) / (W * W) = d := by
          rw [Nat.mul_comm d (W * W), Nat.mul_add_div hWW, Nat.div_eq_of_lt huv_lt, Nat.add_zero]
        have hmodI : (d * (W * W) + (u.val * W + v.val)) % (W * W) = u.val * W + v.val := by
          rw [Nat.mul_comm d (W * W), Nat.mul_add_mod, Nat.mod_eq_of_lt huv_lt]
        have hdivU : (u.val * W + v.val) / W = u.val := by
          rw [Nat.mul_comm u.val W, Nat.mul_add_div hW, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
        have hmodV : (u.val * W + v.val) % W = v.val := by
          rw [Nat.mul_comm u.val W, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
        dsimp only [cutToLayeredAssign, layeredMidVar] at h2
        simp only [hnotlt, hlt, ↓reduceDIte, hsub, hdivI, hmodI, hdivU, hmodV, hd, Fin.eta] at h2
        rw [hu0, Bool.false_or] at h2
        cases hv : y ⟨d + 1, hd⟩ v <;> simp [hv] at h2 ⊢
  cases hval : layeredSTConn L W hL hW (cutToLayeredAssign hL hW y) with
  | false => rfl
  | true =>
      exfalso
      dsimp only [layeredSTConn] at hval
      obtain ⟨w, _, hpair⟩ := List.any_eq_true.mp hval
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hpair
      have hw0 := hinv (L - 2) (by omega) w h1
      have hnot1 : ¬ W + (L - 2) * (W * W) + w.val < W := by omega
      have hnot2 : ¬ W + (L - 2) * (W * W) + w.val < W + (L - 2) * (W * W) := by omega
      have hsub : W + (L - 2) * (W * W) + w.val - (W + (L - 2) * (W * W)) = w.val := by omega
      dsimp only [cutToLayeredAssign, layeredEndVar] at h2
      simp only [hnot1, hnot2, ↓reduceDIte, hsub, w.isLt, Fin.eta] at h2
      rw [hw0] at h2; cases h2

/-- If a layered edge variable `e` is `true` in `pathToLayeredAssign x` and `false` in
`cutToLayeredAssign y`, then `i = layeredVarLayer hL hW e` is a directed crossing edge of
`(x, y)`: `pathColorAt L W x y i = false ∧ pathColorAt L W x y (i + 1) = true`. -/
theorem layered_kw_witness_gives_dirPathCut {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (x : XDom (L - 1) W) (y : YDom (L - 1) W) (e : Fin (layeredNumVars L W))
    (hx : pathToLayeredAssign hL hW x e = true)
    (hy : cutToLayeredAssign hL hW y e = false) :
    let i := layeredVarLayer hL hW e
    pathColorAt L W x y i.val = false ∧ pathColorAt L W x y (i.val + 1) = true := by
  dsimp only [layeredVarLayer]
  by_cases hw : e.val < W
  · simp only [hw, ↓reduceIte]
    dsimp only [pathToLayeredAssign, cutToLayeredAssign] at hx hy
    simp only [hw, ↓reduceIte, ↓reduceDIte] at hx hy
    have hxeq : (⟨e.val, hw⟩ : Fin W) = x ⟨0, by omega⟩ := Fin.ext (of_decide_eq_true hx)
    have hytrue : y ⟨0, by omega⟩ (x ⟨0, by omega⟩) = true := by
      rw [← hxeq]
      cases h : y ⟨0, by omega⟩ ⟨e.val, hw⟩ <;> simp [h] at hy ⊢
    refine ⟨by simp [pathColorAt], ?_⟩
    dsimp only [pathColorAt]
    have hlt : 1 - 1 < L - 1 := by omega
    simp only [Nat.one_ne_zero, ↓reduceIte, hlt, ↓reduceDIte, Nat.sub_self]
    exact hytrue
  · by_cases hmid : e.val < W + (L - 2) * (W * W)
    · simp only [hw, hmid, ↓reduceIte, ↓reduceDIte]
      dsimp only [pathToLayeredAssign, cutToLayeredAssign] at hx hy
      simp only [hw, hmid, ↓reduceIte, ↓reduceDIte] at hx hy
      have hWW : 0 < W * W := Nat.mul_pos hW hW
      have hdiv_lt : (e.val - W) / (W * W) < L - 2 :=
        (Nat.div_lt_iff_lt_mul hWW).mpr (by omega)
      have hi_lt : (e.val - W) / (W * W) + 1 < L - 1 := by omega
      simp only [hi_lt, ↓reduceDIte] at hx hy
      have ⟨hu_eq, hv_eq⟩ := of_decide_eq_true hx
      have hrem : (e.val - W) % (W * W) < W * W := Nat.mod_lt _ hWW
      have hu_lt : (e.val - W) % (W * W) / W < W := (Nat.div_lt_iff_lt_mul hW).mpr hrem
      have hv_lt : (e.val - W) % (W * W) % W < W := Nat.mod_lt _ hW
      have hu_fin : (⟨(e.val - W) % (W * W) / W, hu_lt⟩ : Fin W) =
          x ⟨(e.val - W) / (W * W), by omega⟩ := Fin.ext hu_eq
      have hv_fin : (⟨(e.val - W) % (W * W) % W, hv_lt⟩ : Fin W) =
          x ⟨(e.val - W) / (W * W) + 1, hi_lt⟩ := Fin.ext hv_eq
      rw [hu_fin, hv_fin] at hy
      have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hy
      have h2t : y ⟨(e.val - W) / (W * W) + 1, hi_lt⟩ (x ⟨(e.val - W) / (W * W) + 1, hi_lt⟩) =
          true := by
        cases hc : y ⟨(e.val - W) / (W * W) + 1, hi_lt⟩ (x ⟨(e.val - W) / (W * W) + 1, hi_lt⟩) <;>
          simp [hc] at h2 ⊢
      refine ⟨?_, ?_⟩
      · dsimp only [pathColorAt]
        have hne : 1 + (e.val - W) / (W * W) ≠ 0 := by
          rw [Nat.add_comm]; exact Nat.succ_ne_zero _
        have hsub : 1 + (e.val - W) / (W * W) - 1 = (e.val - W) / (W * W) := by
          rw [Nat.add_comm 1 _, Nat.add_sub_cancel]
        have hlt' : 1 + (e.val - W) / (W * W) - 1 < L - 1 := by
          rw [hsub]; exact Nat.lt_of_lt_of_le hdiv_lt (Nat.sub_le_sub_right (Nat.le_of_lt (Nat.lt_succ_self _)) 1)
        simp only [hne, ↓reduceIte, hlt', ↓reduceDIte]
        have hfi : (⟨1 + (e.val - W) / (W * W) - 1, hlt'⟩ : Fin (L - 1)) =
            ⟨(e.val - W) / (W * W), by omega⟩ := Fin.ext hsub
        rw [hfi]; exact h1
      · dsimp only [pathColorAt]
        have hne : 1 + (e.val - W) / (W * W) + 1 ≠ 0 := Nat.succ_ne_zero _
        have hsub : 1 + (e.val - W) / (W * W) + 1 - 1 = (e.val - W) / (W * W) + 1 := by
          rw [Nat.add_sub_cancel, Nat.add_comm 1 _]
        have hlt' : 1 + (e.val - W) / (W * W) + 1 - 1 < L - 1 := by
          rw [hsub]; exact hi_lt
        simp only [hne, ↓reduceIte, hlt', ↓reduceDIte]
        have hfi : (⟨1 + (e.val - W) / (W * W) + 1 - 1, hlt'⟩ : Fin (L - 1)) =
            ⟨(e.val - W) / (W * W) + 1, hi_lt⟩ := Fin.ext hsub
        rw [hfi]; exact h2t
    · simp only [hw, hmid, ↓reduceIte, ↓reduceDIte]
      dsimp only [pathToLayeredAssign, cutToLayeredAssign] at hx hy
      simp only [hw, hmid, ↓reduceIte, ↓reduceDIte] at hx hy
      have hw' : e.val - (W + (L - 2) * (W * W)) < W := by
        have he := e.isLt; dsimp only [layeredNumVars] at he; omega
      simp only [hw', ↓reduceDIte] at hy
      have hxeq : (⟨e.val - (W + (L - 2) * (W * W)), hw'⟩ : Fin W) = x ⟨L - 2, by omega⟩ :=
        Fin.ext (of_decide_eq_true hx)
      rw [hxeq] at hy
      refine ⟨?_, ?_⟩
      · dsimp only [pathColorAt]
        have hne : L - 1 ≠ 0 := by omega
        have hlt' : L - 1 - 1 < L - 1 := by omega
        simp only [hne, ↓reduceIte, hlt', ↓reduceDIte]
        have hfi : (⟨L - 1 - 1, hlt'⟩ : Fin (L - 1)) = ⟨L - 2, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hfi]; exact hy
      · dsimp only [pathColorAt]
        have hne : L - 1 + 1 ≠ 0 := by omega
        have hnot : ¬ (L - 1 + 1 - 1 < L - 1) := by omega
        simp [hne, hnot]

/-! ### General `N`-Vertex Path & Cut Encodings (`N ≥ layeredNumVerts L W`) -/

/-- Alice's general `N`-vertex graph containing ONLY the `L` directed edges of path
`x : XDom (L - 1) W` (`layeredNumVerts L W ≤ N`). -/
def pathToGeneralAssign {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (x : XDom (L - 1) W) : Assignment (N * N) :=
  fun e =>
    (List.finRange L).any fun i =>
      decide (e = stEdgeIdx N (pathVert hN x i.val) (pathVert hN x (i.val + 1)))

/-- Bob's directed `N`-vertex cut graph for `y : YDom (L - 1) W`: includes edge `(u, v)` iff
NOT (`vertColor u = false ∧ vertColor v = true`). -/
def cutToDirGeneralAssign {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (y : YDom (L - 1) W) : Assignment (N * N) :=
  fun e =>
    let hpos : 0 < N := by have := layeredNumVerts_ge_two L W; omega
    vertColor hN y (stEdgeSrc hpos e) || !(vertColor hN y (stEdgeDst hpos e))

/-- Bob's undirected `N`-vertex cut graph for `y : YDom (L - 1) W`: includes edge `(u, v)` iff
`vertColor u == vertColor v`. -/
def cutToUndirGeneralAssign {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (y : YDom (L - 1) W) : Assignment (N * N) :=
  fun e =>
    let hpos : 0 < N := by have := layeredNumVerts_ge_two L W; omega
    vertColor hN y (stEdgeSrc hpos e) == vertColor hN y (stEdgeDst hpos e)

/-- Layer index `0 .. L - 1` recovered from the source vertex of a general `N`-vertex edge `e`
(`0` for `s`, `1 + (u - 1) / W` for internal vertex `u`, defaulting to `0` on unused vertices). -/
def generalEdgeLayer {L W N : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (hN : layeredNumVerts L W ≤ N) (e : Fin (N * N)) : Fin L :=
  let hpos : 0 < N := by have := layeredNumVerts_ge_two L W; omega
  let u := stEdgeSrc hpos e
  if u.val = 0 then ⟨0, by omega⟩
  else if hu : u.val - 1 < (L - 1) * W then
    ⟨1 + (u.val - 1) / W, by
      have hdiv : (u.val - 1) / W < L - 1 := (Nat.div_lt_iff_lt_mul hW).mpr hu
      omega⟩
  else ⟨0, by omega⟩

/-- `generalEdgeLayer` recovers `i` on every path edge `(pathVert x i, pathVert x (i + 1))`. -/
theorem generalEdgeLayer_pathEdge {L W N : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (hN : layeredNumVerts L W ≤ N) (x : XDom (L - 1) W) (i : Fin L) :
    generalEdgeLayer hL hW hN
      (stEdgeIdx N (pathVert hN x i.val) (pathVert hN x (i.val + 1))) = i := by
  have hpos : 0 < N := by have := layeredNumVerts_ge_two L W; omega
  dsimp only [generalEdgeLayer]
  simp only [stEdgeSrc_stEdgeIdx]
  by_cases hi0 : i.val = 0
  · have hpi : pathVert hN x i.val = stSource N (by have := layeredNumVerts_ge_two L W; omega) := by
      simp [pathVert, hi0]
    rw [hpi]
    simp only [stSource, ↓reduceIte]
    exact Fin.ext hi0.symm
  · have hi1 : i.val - 1 < L - 1 := by omega
    have hpi : pathVert hN x i.val = layeredVert hN ⟨i.val - 1, hi1⟩ (x ⟨i.val - 1, hi1⟩) := by
      simp [pathVert, hi0, hi1]
    rw [hpi]
    dsimp only [layeredVert]
    have hne0 : 1 + (i.val - 1) * W + (x ⟨i.val - 1, hi1⟩).val ≠ 0 := by omega
    have hsub : 1 + (i.val - 1) * W + (x ⟨i.val - 1, hi1⟩).val - 1 =
        (i.val - 1) * W + (x ⟨i.val - 1, hi1⟩).val := by omega
    have hlt : (i.val - 1) * W + (x ⟨i.val - 1, hi1⟩).val < (L - 1) * W := by
      have h1 : (i.val - 1) * W + (x ⟨i.val - 1, hi1⟩).val < ((i.val - 1) + 1) * W := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right W (by omega))
    have hdiv : ((i.val - 1) * W + (x ⟨i.val - 1, hi1⟩).val) / W = i.val - 1 := by
      rw [Nat.mul_comm (i.val - 1) W, Nat.mul_add_div hW,
        Nat.div_eq_of_lt (x ⟨i.val - 1, hi1⟩).isLt, Nat.add_zero]
    simp only [hne0, ↓reduceIte, hsub, hlt, ↓reduceDIte, hdiv]
    apply Fin.ext; dsimp only; omega

/-- Alice's general path graph is directed `s-t` connected (`stConnFn N = true`). -/
theorem stConnFn_pathToGeneralAssign {L W N : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (hN : layeredNumVerts L W ≤ N) (x : XDom (L - 1) W) :
    stConnFn N (by have := layeredNumVerts_ge_two L W; omega) (pathToGeneralAssign hN x) = true := by
  have hge2 : 2 ≤ N := by have := layeredNumVerts_ge_two L W; omega
  have hLN : L ≤ N := by
    have h1 : L - 1 ≤ (L - 1) * W := Nat.le_mul_of_pos_right (L - 1) hW
    dsimp only [layeredNumVerts] at hN; omega
  have hwalk := stConnBP_reachWithin_of_walk hge2 (pathToGeneralAssign hN x) L
    (fun j => pathVert hN x j.val) (fun i => by
      dsimp only [pathToGeneralAssign]
      exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true rfl⟩)
  have h0 : pathVert hN x 0 = stSource N hge2 := by simp [pathVert]
  have hL_end : pathVert hN x L = stSink N hge2 := by
    dsimp only [pathVert]
    have hne : L ≠ 0 := by omega
    have hnot : ¬ (L - 1 < L - 1) := Nat.lt_irrefl _
    simp [hne, hnot]
  rw [h0, hL_end] at hwalk
  exact monoBP_reachWithin_step_mono (stConnBP N hge2) (pathToGeneralAssign hN x) hLN _ _ hwalk

/-- Alice's general path graph is also undirected `s-t` connected (`undirSTConnFn N = true`). -/
theorem undirSTConnFn_pathToGeneralAssign {L W N : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (hN : layeredNumVerts L W ≤ N) (x : XDom (L - 1) W) :
    undirSTConnFn N (by have := layeredNumVerts_ge_two L W; omega)
      (pathToGeneralAssign hN x) = true := by
  have hge2 : 2 ≤ N := by have := layeredNumVerts_ge_two L W; omega
  apply stConnFn_monotone N hge2 (pathToGeneralAssign hN x)
    (symAssign N (pathToGeneralAssign hN x))
  · intro e he
    have hpos : 0 < N := by omega
    dsimp only [symAssign]
    simp only [hpos, ↓reduceDIte, stEdgeIdx_src_dst]
    exact Bool.or_eq_true_iff.mpr (Or.inl he)
  · exact stConnFn_pathToGeneralAssign hL hW hN x

/-- Bob's directed general cut graph is directed `s-t` disconnected (`stConnFn N = false`). -/
theorem stConnFn_cutToDirGeneralAssign {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (y : YDom (L - 1) W) :
    stConnFn N (by have := layeredNumVerts_ge_two L W; omega)
      (cutToDirGeneralAssign hN y) = false := by
  have hge2 : 2 ≤ N := by have := layeredNumVerts_ge_two L W; omega
  have hpos : 0 < N := by omega
  apply stConnFn_eq_false_of_dirCut hge2 (cutToDirGeneralAssign hN y) (vertColor hN y)
    (vertColor_source hN y) (vertColor_sink hN y)
  intro u v hedge hu
  dsimp only [cutToDirGeneralAssign] at hedge
  rw [stEdgeSrc_stEdgeIdx hpos, stEdgeDst_stEdgeIdx hpos, hu, Bool.false_or] at hedge
  cases hv : vertColor hN y v <;> simp [hv] at hedge ⊢

/-- Bob's undirected general cut graph is undirected `s-t` disconnected
(`undirSTConnFn N = false`). -/
theorem undirSTConnFn_cutToUndirGeneralAssign {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (y : YDom (L - 1) W) :
    undirSTConnFn N (by have := layeredNumVerts_ge_two L W; omega)
      (cutToUndirGeneralAssign hN y) = false := by
  have hge2 : 2 ≤ N := by have := layeredNumVerts_ge_two L W; omega
  have hpos : 0 < N := by omega
  apply undirSTConnFn_eq_false_of_cut hge2 (cutToUndirGeneralAssign hN y) (vertColor hN y)
    (vertColor_source hN y) (vertColor_sink hN y)
  intro u v hedge
  dsimp only [cutToUndirGeneralAssign] at hedge
  rw [stEdgeSrc_stEdgeIdx hpos, stEdgeDst_stEdgeIdx hpos] at hedge
  exact eq_of_beq hedge

/-! ## Section 4: Monotone KW Path–Cut Games & Formula/Circuit Depth Duality -/

/-- A deterministic binary communication protocol `P` solves the **directed** KW path–cut game
`PathCutGame L W` if on every path `x : XDom (L - 1) W` and coloring `y : YDom (L - 1) W`,
`i = P.eval x y : Fin L` satisfies `c(v_i) = false ∧ c(v_{i+1}) = true`. -/
def SolvesDirPathCut (L W : Nat)
    (P : BinCommProtocol (XDom (L - 1) W) (YDom (L - 1) W) (Fin L)) : Prop :=
  ∀ (x : XDom (L - 1) W) (y : YDom (L - 1) W),
    let i := P.eval x y
    pathColorAt L W x y i.val = false ∧ pathColorAt L W x y (i.val + 1) = true

/-- A deterministic binary communication protocol `P` solves the **undirected** (bichromatic)
KW path–cut game `UndirPathCutGame L W` if on every `(x, y)`, `i = P.eval x y : Fin L`
satisfies `c(v_i) ≠ c(v_{i+1})`. -/
def SolvesUndirPathCut (L W : Nat)
    (P : BinCommProtocol (XDom (L - 1) W) (YDom (L - 1) W) (Fin L)) : Prop :=
  ∀ (x : XDom (L - 1) W) (y : YDom (L - 1) W),
    let i := P.eval x y
    pathColorAt L W x y i.val ≠ pathColorAt L W x y (i.val + 1)

/-- Full edge-witness version of the directed KW path–cut game: outputs `(i, u, v)` witnessing
an explicit directed edge `(u, v) = (pathVert x i, pathVert x (i + 1))` crossing the cut. -/
def SolvesDirPathCutEdge {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (P : BinCommProtocol (XDom (L - 1) W) (YDom (L - 1) W) (Fin L × Fin N × Fin N)) : Prop :=
  ∀ (x : XDom (L - 1) W) (y : YDom (L - 1) W),
    let r := P.eval x y
    r.2.1 = pathVert hN x r.1.val ∧
    r.2.2 = pathVert hN x (r.1.val + 1) ∧
    vertColor hN y r.2.1 = false ∧
    vertColor hN y r.2.2 = true

/-- Every directed path–cut protocol immediately solves the undirected bichromatic path–cut game. -/
theorem solvesDirPathCut_to_undir {L W : Nat}
    {P : BinCommProtocol (XDom (L - 1) W) (YDom (L - 1) W) (Fin L)}
    (h : SolvesDirPathCut L W P) : SolvesUndirPathCut L W P := by
  intro x y
  obtain ⟨h0, h1⟩ := h x y
  dsimp only
  rw [h0, h1]
  decide

/-- Map the leaf outputs of a `BinCommProtocol` without changing depth. -/
def mapProtocolOut {X Y O₁ O₂ : Type} (f : O₁ → O₂) :
    BinCommProtocol X Y O₁ → BinCommProtocol X Y O₂
  | .leaf o => .leaf (f o)
  | .alice bit l r => .alice bit (mapProtocolOut f l) (mapProtocolOut f r)
  | .bob bit l r => .bob bit (mapProtocolOut f l) (mapProtocolOut f r)

/-- `mapProtocolOut` preserves communication depth identically. -/
@[simp] theorem mapProtocolOut_depth {X Y O₁ O₂ : Type} (f : O₁ → O₂)
    (P : BinCommProtocol X Y O₁) : (mapProtocolOut f P).depth = P.depth := by
  induction P with
  | leaf _ => rfl
  | alice _ l r ihl ihr => simp [mapProtocolOut, BinCommProtocol.depth, ihl, ihr]
  | bob _ l r ihl ihr => simp [mapProtocolOut, BinCommProtocol.depth, ihl, ihr]

/-- `mapProtocolOut` commutes with `BinCommProtocol.eval`. -/
@[simp] theorem mapProtocolOut_eval {X Y O₁ O₂ : Type} (f : O₁ → O₂)
    (P : BinCommProtocol X Y O₁) (x : X) (y : Y) :
    (mapProtocolOut f P).eval x y = f (P.eval x y) := by
  induction P with
  | leaf _ => rfl
  | alice _ l r ihl ihr =>
      dsimp only [mapProtocolOut, BinCommProtocol.eval]
      split_ifs <;> simp [ihl, ihr]
  | bob _ l r ihl ihr =>
      dsimp only [mapProtocolOut, BinCommProtocol.eval]
      split_ifs <;> simp [ihl, ihr]

/-- Dropping endpoints from a `SolvesDirPathCutEdge` protocol gives a same-depth
`SolvesDirPathCut` protocol. -/
theorem solvesDirPathCutEdge_to_layer {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    {P : BinCommProtocol (XDom (L - 1) W) (YDom (L - 1) W) (Fin L × Fin N × Fin N)}
    (h : SolvesDirPathCutEdge hN P) :
    SolvesDirPathCut L W (mapProtocolOut Prod.fst P) := by
  intro x y
  obtain ⟨hu, hv, hc0, hc1⟩ := h x y
  simp only [mapProtocolOut_eval]
  rw [← vertColor_pathVert hN x y, ← vertColor_pathVert hN x y, ← hu, ← hv]
  exact ⟨hc0, hc1⟩

/-- Generic zero-overhead compilation of a `KWProtocol n` through input embeddings
`encA : X → Assignment n`, `encB : Y → Assignment n`, and output decoder `dec : Fin n → Out`. -/
def compileKWToBinComm {n : Nat} {X Y Out : Type}
    (encA : X → Assignment n) (encB : Y → Assignment n) (dec : Fin n → Out) :
    KWProtocol n → BinCommProtocol X Y Out
  | .leaf i => .leaf (dec i)
  | .alice bit onF onT =>
      .alice (fun x => bit (encA x))
        (compileKWToBinComm encA encB dec onF)
        (compileKWToBinComm encA encB dec onT)
  | .bob bit onF onT =>
      .bob (fun y => bit (encB y))
        (compileKWToBinComm encA encB dec onF)
        (compileKWToBinComm encA encB dec onT)

/-- `compileKWToBinComm` preserves communication depth exactly. -/
@[simp] theorem compileKWToBinComm_depth {n : Nat} {X Y Out : Type}
    (encA : X → Assignment n) (encB : Y → Assignment n) (dec : Fin n → Out)
    (π : KWProtocol n) :
    (compileKWToBinComm encA encB dec π).depth = π.depth := by
  induction π with
  | leaf _ => rfl
  | alice _ onF onT ihF ihT =>
      dsimp only [compileKWToBinComm, BinCommProtocol.depth, KWProtocol.depth]
      rw [ihF, ihT]
  | bob _ onF onT ihF ihT =>
      dsimp only [compileKWToBinComm, BinCommProtocol.depth, KWProtocol.depth]
      rw [ihF, ihT]

/-- `compileKWToBinComm` evaluates identically to `dec (π.run (encA x) (encB y))`. -/
@[simp] theorem compileKWToBinComm_eval {n : Nat} {X Y Out : Type}
    (encA : X → Assignment n) (encB : Y → Assignment n) (dec : Fin n → Out)
    (π : KWProtocol n) (x : X) (y : Y) :
    (compileKWToBinComm encA encB dec π).eval x y = dec (π.run (encA x) (encB y)) := by
  induction π with
  | leaf _ => rfl
  | alice _ onF onT ihF ihT =>
      dsimp only [compileKWToBinComm, BinCommProtocol.eval, KWProtocol.run]
      split_ifs <;> simp [ihF, ihT]
  | bob _ onF onT ihF ihT =>
      dsimp only [compileKWToBinComm, BinCommProtocol.eval, KWProtocol.run]
      split_ifs <;> simp [ihF, ihT]

/-- **KW Duality for Layered `s-t` Connectivity (Formulas):**
Every `MonoFormula` computing `layeredSTConn L W` compiles into a deterministic `BinCommProtocol`
solving `SolvesDirPathCut L W` with depth `≤ φ.depth`. -/
theorem monotone_formula_depth_ge_pathCut_cc {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (φ : MonoFormula (layeredNumVars L W))
    (hcomp : ∀ z, φ.eval z = layeredSTConn L W hL hW z) :
    ∃ P : BinCommProtocol (XDom (L - 1) W) (YDom (L - 1) W) (Fin L),
      P.depth ≤ φ.depth ∧ SolvesDirPathCut L W P := by
  have hvars : 0 < layeredNumVars L W := layeredNumVars_pos L W hW
  let π := monoFormulaToKW hvars φ
  let P := compileKWToBinComm (pathToLayeredAssign hL hW) (cutToLayeredAssign hL hW)
    (layeredVarLayer hL hW) π
  refine ⟨P, ?_, ?_⟩
  · simp [P, π, monoFormulaToKW_depth]
  · intro x y
    have hsol := monoFormulaToKW_solves hvars φ
    have hx : φ.eval (pathToLayeredAssign hL hW x) = true := by
      rw [hcomp]; exact layeredSTConn_pathToLayeredAssign hL hW x
    have hy : (!φ.eval (cutToLayeredAssign hL hW y)) = true := by
      rw [hcomp, layeredSTConn_cutToLayeredAssign hL hW y]; rfl
    obtain ⟨hA, hB⟩ := hsol (pathToLayeredAssign hL hW x) (cutToLayeredAssign hL hW y) hx hy
    have hev : P.eval x y =
        layeredVarLayer hL hW (π.run (pathToLayeredAssign hL hW x) (cutToLayeredAssign hL hW y)) :=
      compileKWToBinComm_eval _ _ _ π x y
    rw [hev]
    exact layered_kw_witness_gives_dirPathCut hL hW x y _ hA hB

/-- **KW Duality for Layered `s-t` Connectivity (Monotone Circuits):**
Every well-formed `MonotoneCircuit` computing `layeredSTConn L W` yields a `BinCommProtocol`
solving `SolvesDirPathCut L W` with depth `≤ circuitDepth C`. -/
theorem monotone_circuit_depth_ge_pathCut_cc {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (C : MonotoneCircuit (layeredNumVars L W))
    (hcomp : ComputesMonoFn C (layeredSTConn L W hL hW)) :
    ∃ P : BinCommProtocol (XDom (L - 1) W) (YDom (L - 1) W) (Fin L),
      P.depth ≤ circuitDepth C ∧ SolvesDirPathCut L W P := by
  let φ := circuitToMonoFormula C hcomp.1
  obtain ⟨P, hdep, hsol⟩ := monotone_formula_depth_ge_pathCut_cc hL hW φ
    (fun z => (circuitToMonoFormula_eval C hcomp.1 z).trans (hcomp.2 z))
  exact ⟨P, Nat.le_trans hdep (circuitToMonoFormula_depth_le C hcomp.1), hsol⟩

/-- **KW Duality for General Directed `s-t` Connectivity (`N ≥ layeredNumVerts L W`):**
Every `MonoFormula (N * N)` computing `stConnFn N` yields both a full edge-witness protocol
(`SolvesDirPathCutEdge`) and a layer-index protocol (`SolvesDirPathCut`) of depth `≤ φ.depth`. -/
theorem stConn_monoFormula_to_dirPathCut {L W N : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (hN : layeredNumVerts L W ≤ N)
    (φ : MonoFormula (N * N))
    (hcomp : ∀ z, φ.eval z = stConnFn N (by have := layeredNumVerts_ge_two L W; omega) z) :
    ∃ P : BinCommProtocol (XDom (L - 1) W) (YDom (L - 1) W) (Fin L × Fin N × Fin N),
      P.depth ≤ φ.depth ∧ SolvesDirPathCutEdge hN P ∧
      SolvesDirPathCut L W (mapProtocolOut Prod.fst P) := by
  have hge2 : 2 ≤ N := by have := layeredNumVerts_ge_two L W; omega
  have hpos : 0 < N := by omega
  have hvars : 0 < N * N := Nat.mul_pos hpos hpos
  let π := monoFormulaToKW hvars φ
  let dec : Fin (N * N) → Fin L × Fin N × Fin N := fun e =>
    (generalEdgeLayer hL hW hN e, stEdgeSrc hpos e, stEdgeDst hpos e)
  let P := compileKWToBinComm (pathToGeneralAssign hN) (cutToDirGeneralAssign hN) dec π
  have hedge : SolvesDirPathCutEdge hN P := by
    intro x y
    have hsol := monoFormulaToKW_solves hvars φ
    have hx : φ.eval (pathToGeneralAssign hN x) = true := by
      rw [hcomp]; exact stConnFn_pathToGeneralAssign hL hW hN x
    have hy : (!φ.eval (cutToDirGeneralAssign hN y)) = true := by
      rw [hcomp, stConnFn_cutToDirGeneralAssign hN y]; rfl
    obtain ⟨hA, hB⟩ := hsol (pathToGeneralAssign hN x) (cutToDirGeneralAssign hN y) hx hy
    let e := π.run (pathToGeneralAssign hN x) (cutToDirGeneralAssign hN y)
    change pathToGeneralAssign hN x e = true at hA
    change cutToDirGeneralAssign hN y e = false at hB
    dsimp only [pathToGeneralAssign] at hA
    obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hA
    have heq : e = stEdgeIdx N (pathVert hN x i.val) (pathVert hN x (i.val + 1)) :=
      of_decide_eq_true hi
    have hlay : generalEdgeLayer hL hW hN e = i := by
      rw [heq]; exact generalEdgeLayer_pathEdge hL hW hN x i
    have hsrc : stEdgeSrc hpos e = pathVert hN x i.val := by
      rw [heq, stEdgeSrc_stEdgeIdx]
    have hdst : stEdgeDst hpos e = pathVert hN x (i.val + 1) := by
      rw [heq, stEdgeDst_stEdgeIdx]
    dsimp only [cutToDirGeneralAssign] at hB
    obtain ⟨hc0, hc1not⟩ := Bool.or_eq_false_iff.mp hB
    have hc1 : vertColor hN y (stEdgeDst hpos e) = true := by
      cases hc : vertColor hN y (stEdgeDst hpos e) <;> simp [hc] at hc1not ⊢
    have hPeval : P.eval x y = dec e := compileKWToBinComm_eval _ _ _ π x y
    rw [hPeval]
    dsimp only [dec]
    rw [hlay]
    exact ⟨hsrc, hdst, hc0, hc1⟩
  refine ⟨P, ?_, hedge, solvesDirPathCutEdge_to_layer hN hedge⟩
  simp [P, π, monoFormulaToKW_depth]

/-- **KW Duality for General Undirected `s-t` Connectivity (`N ≥ layeredNumVerts L W`):**
Every `MonoFormula (N * N)` computing `undirSTConnFn N` yields a deterministic `BinCommProtocol`
solving `SolvesUndirPathCut L W` with depth `≤ φ.depth`. -/
theorem undirSTConn_monoFormula_to_undirPathCut {L W N : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (hN : layeredNumVerts L W ≤ N)
    (φ : MonoFormula (N * N))
    (hcomp : ∀ z, φ.eval z = undirSTConnFn N (by have := layeredNumVerts_ge_two L W; omega) z) :
    ∃ P : BinCommProtocol (XDom (L - 1) W) (YDom (L - 1) W) (Fin L),
      P.depth ≤ φ.depth ∧ SolvesUndirPathCut L W P := by
  have hge2 : 2 ≤ N := by have := layeredNumVerts_ge_two L W; omega
  have hpos : 0 < N := by omega
  have hvars : 0 < N * N := Nat.mul_pos hpos hpos
  let π := monoFormulaToKW hvars φ
  let P := compileKWToBinComm (pathToGeneralAssign hN) (cutToUndirGeneralAssign hN)
    (generalEdgeLayer hL hW hN) π
  refine ⟨P, by simp [P, π, monoFormulaToKW_depth], ?_⟩
  intro x y
  have hsol := monoFormulaToKW_solves hvars φ
  have hx : φ.eval (pathToGeneralAssign hN x) = true := by
    rw [hcomp]; exact undirSTConnFn_pathToGeneralAssign hL hW hN x
  have hy : (!φ.eval (cutToUndirGeneralAssign hN y)) = true := by
    rw [hcomp, undirSTConnFn_cutToUndirGeneralAssign hN y]; rfl
  obtain ⟨hA, hB⟩ := hsol (pathToGeneralAssign hN x) (cutToUndirGeneralAssign hN y) hx hy
  let e := π.run (pathToGeneralAssign hN x) (cutToUndirGeneralAssign hN y)
  change pathToGeneralAssign hN x e = true at hA
  change cutToUndirGeneralAssign hN y e = false at hB
  dsimp only [pathToGeneralAssign] at hA
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hA
  have heq : e = stEdgeIdx N (pathVert hN x i.val) (pathVert hN x (i.val + 1)) :=
    of_decide_eq_true hi
  have hlay : generalEdgeLayer hL hW hN e = i := by
    rw [heq]; exact generalEdgeLayer_pathEdge hL hW hN x i
  have hPeval : P.eval x y = generalEdgeLayer hL hW hN e := compileKWToBinComm_eval _ _ _ π x y
  rw [hPeval, hlay]
  dsimp only [cutToUndirGeneralAssign] at hB
  rw [heq, stEdgeSrc_stEdgeIdx hpos, stEdgeDst_stEdgeIdx hpos,
    vertColor_pathVert hN x y i.val, vertColor_pathVert hN x y (i.val + 1)] at hB
  dsimp only
  intro hEqCol
  rw [hEqCol, beq_self_eq_true] at hB
  cases hB

/-- **KW Duality for General Directed `s-t` Connectivity (Monotone Circuits):**
Every well-formed `MonotoneCircuit (N * N)` computing `stConnFn N` yields a `BinCommProtocol`
solving `SolvesDirPathCut L W` with depth `≤ circuitDepth C`. -/
theorem stConn_monotoneCircuit_to_dirPathCut {L W N : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (hN : layeredNumVerts L W ≤ N)
    (C : MonotoneCircuit (N * N))
    (hcomp : ComputesMonoFn C (stConnFn N (by have := layeredNumVerts_ge_two L W; omega))) :
    ∃ P : BinCommProtocol (XDom (L - 1) W) (YDom (L - 1) W) (Fin L),
      P.depth ≤ circuitDepth C ∧ SolvesDirPathCut L W P := by
  let φ := circuitToMonoFormula C hcomp.1
  obtain ⟨P, hdep, _, hsol⟩ := stConn_monoFormula_to_dirPathCut hL hW hN φ
    (fun z => (circuitToMonoFormula_eval C hcomp.1 z).trans (hcomp.2 z))
  exact ⟨mapProtocolOut Prod.fst P,
    by rw [mapProtocolOut_depth]; exact Nat.le_trans hdep (circuitToMonoFormula_depth_le C hcomp.1),
    hsol⟩

/-- **KW Duality for General Undirected `s-t` Connectivity (Monotone Circuits):**
Every well-formed `MonotoneCircuit (N * N)` computing `undirSTConnFn N` yields a
`BinCommProtocol` solving `SolvesUndirPathCut L W` with depth `≤ circuitDepth C`. -/
theorem undirSTConn_monotoneCircuit_to_undirPathCut {L W N : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (hN : layeredNumVerts L W ≤ N)
    (C : MonotoneCircuit (N * N))
    (hcomp : ComputesMonoFn C (undirSTConnFn N (by have := layeredNumVerts_ge_two L W; omega))) :
    ∃ P : BinCommProtocol (XDom (L - 1) W) (YDom (L - 1) W) (Fin L),
      P.depth ≤ circuitDepth C ∧ SolvesUndirPathCut L W P := by
  let φ := circuitToMonoFormula C hcomp.1
  obtain ⟨P, hdep, hsol⟩ := undirSTConn_monoFormula_to_undirPathCut hL hW hN φ
    (fun z => (circuitToMonoFormula_eval C hcomp.1 z).trans (hcomp.2 z))
  exact ⟨P, Nat.le_trans hdep (circuitToMonoFormula_depth_le C hcomp.1), hsol⟩

end PNP.STConnMonotoneKWGameCore
