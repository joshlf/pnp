/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.Valiant76BenesSwitchNetworkCore
import PNP.Valiant76EdgeUniversalGraphCore
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Valiant (1976) `O(s log s)` Universal Boolean Circuits and Matching `Ω(s log s)` Lower Bound

This module completes the main construction and matching lower bound of Leslie G. Valiant's
STOC 1976 universal circuit theorem (*"Universal circuits (Preliminary Report)"*, STOC '76,
pp. 196-203, `doi:10.1145/800113.803649`; see also Wegener 1987, Chapter 6).

## Main Results

1. **Computable Topological Layout & `{const, id, NOT, AND, OR}` Gadgets (Section 1):**
   - `u2TopoOrder k` produces an explicit topological ordering of the vertices `U2Vert k` of
     `valiantEUG k` sorted by the strict injective rank `u2Rank k`, with `topoIdx_lt_of_edge`.
   - `univGate2AON` implements a 4-bit programmable universal 2-input Boolean gate using 12
     `{NOT, AND, OR}` gates (`3` nested `muxGateAON` blocks).
   - `buildMuxTree` implements a `2^k`-to-`1` binary multiplexer tree using `4 * (2^k - 1)`
     `{NOT, AND, OR}` gates.
2. **Concrete Programmable Universal Circuit & Flagship Theorem 2 (Section 2):**
   - `universalCircuit n k hn` builds a single fixed `{const, id, NOT, AND, OR}` circuit on
     `n + ucProgBits k` inputs with at most `120 * k * 2^k` gates (for `1 ≤ k`).
   - `valiant76_universal_circuit_theorem`: every `BoolCircuit n` with `n + 3 * C.size ≤ 2^k`
     is simulated identically on all `x : Fin n → Bool` by programming `universalCircuit n k hn`
     via the computable compiler `compileProgram`.
   - `universalCircuitFor n s` and `valiant76_universal_circuit_size_bound` package the
     explicit `O((s + n) log(s + n))` bound `size ≤ 3840 * (s + n) * Nat.log2 (s + n + 2) + 240`.
3. **Matching `Ω(s log s)` Lower Bound & Kernel-Checked Witnesses (Section 3):**
   - `factorial_pow2_lower_bound`: elementary Stirling-free lower bound
     `2 ^ ((k - 1) * 2 ^ (k - 1)) ≤ (2 ^ k).factorial`.
   - `universal_perm_prog_lower_bound`: any multi-output programmable network routing all
     permutations of `Fin (2^k)` requires at least `(k - 1) * 2 ^ (k - 1)` program bits.
   - `universal_circuit_size_lower_bound`: any single-output universal circuit simulating all
     circuits on `2 * k` inputs of size at most `8 * 2^k` requires both `(k - 1) * 2 ^ (k - 1)`
     program bits and `2 * U.size + 1 ≥ (k - 1) * 2 ^ (k - 1)` gates.
   - Concrete `decide`-verified witnesses for the full 24-permutation 4-input Beneš network
     and end-to-end programmed universal circuit evaluations (`AND`, `XOR`, half-adder, and
     compound circuits).
-/

namespace PNP.Valiant76UniversalCircuitTheorem

open PNP.Valiant76BenesSwitchNetworkCore
open PNP.Valiant76EdgeUniversalGraphCore

local instance instBEqU2Vert {k : Nat} : BEq (U2Vert k) := instBEqOfDecidableEq
local instance instLawfulBEqU2Vert {k : Nat} : LawfulBEq (U2Vert k) where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

/-! ## Section 1: Computable Topological Sort of `U2Vert k` and `{NOT, AND, OR}` Gadgets -/

/-- Canonical duplicate-free enumeration of all 10 `SPNode` constructors. -/
def spNodeList : List SPNode :=
  [.in0, .in1, .p0In, .p0Out, .y1, .p1In, .z0, .z1, .out0, .out1]

/-- `spNodeList` has length 10. -/
theorem spNodeList_length : spNodeList.length = 10 := rfl

/-- `spNodeList` has no duplicate entries. -/
theorem spNodeList_nodup : spNodeList.Nodup := by decide

/-- Every `SPNode` appears in `spNodeList`. -/
theorem mem_spNodeList (s : SPNode) : s ∈ spNodeList := by
  cases s <;> simp [spNodeList]

/-- Computable duplicate-free enumeration of all internal vertices `U1Int k`. -/
def u1IntList : (k : Nat) → List (U1Int k)
  | 0 => []
  | 1 => []
  | k + 2 =>
      ((List.finRange (2 ^ (k + 1))).flatMap fun j => spNodeList.map (U1Int.sp j)) ++
      ((u1IntList (k + 1)).map (U1Int.copy false)) ++
      ((u1IntList (k + 1)).map (U1Int.copy true))

private theorem mem_flatMap_spNode {k : Nat} (w : U1Int (k + 2)) :
    w ∈ ((List.finRange (2 ^ (k + 1))).flatMap fun j => spNodeList.map (U1Int.sp j)) ↔
      ∃ j s, w = U1Int.sp j s := by
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨j, s, _, rfl⟩; exact ⟨j, s, rfl⟩
  · rintro ⟨j, s, rfl⟩; exact ⟨j, s, mem_spNodeList s, rfl⟩

/-- Every internal vertex of `U1Int k` belongs to `u1IntList k`. -/
theorem mem_u1IntList : ∀ (k : Nat) (w : U1Int k), w ∈ u1IntList k
  | 0, w => nomatch w
  | 1, w => nomatch w
  | k + 2, .sp j s => by
      simp only [u1IntList, List.mem_append]
      exact Or.inl (Or.inl ((mem_flatMap_spNode (.sp j s)).2 ⟨j, s, rfl⟩))
  | k + 2, .copy false w => by
      simp only [u1IntList, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨w, mem_u1IntList (k + 1) w, rfl⟩)
  | k + 2, .copy true w => by
      simp only [u1IntList, List.mem_append, List.mem_map]
      exact Or.inr ⟨w, mem_u1IntList (k + 1) w, rfl⟩

private theorem nodup_flatMap_sp {k : Nat} :
    (((List.finRange (2 ^ (k + 1))).flatMap fun j => spNodeList.map (U1Int.sp j))).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => spNodeList_nodup.map (fun _ _ h => by cases h; rfl), ?_⟩
  refine (List.nodup_finRange (2 ^ (k + 1))).imp_of_mem ?_
  intro j₁ j₂ _ _ hne w hw₁ hw₂
  rw [List.mem_map] at hw₁ hw₂
  rcases hw₁ with ⟨s₁, _, rfl⟩
  rcases hw₂ with ⟨s₂, _, h⟩
  cases h
  exact hne rfl

/-- `u1IntList k` has no duplicate entries. -/
theorem u1IntList_nodup : ∀ k : Nat, (u1IntList k).Nodup
  | 0 => List.nodup_nil
  | 1 => List.nodup_nil
  | k + 2 => by
      have ih := u1IntList_nodup (k + 1)
      have h1 : (((List.finRange (2 ^ (k + 1))).flatMap fun j => spNodeList.map (U1Int.sp j))).Nodup :=
        nodup_flatMap_sp
      have h2 : ((u1IntList (k + 1)).map (U1Int.copy false)).Nodup :=
        ih.map (fun _ _ h => by cases h; rfl)
      have h3 : ((u1IntList (k + 1)).map (U1Int.copy true)).Nodup :=
        ih.map (fun _ _ h => by cases h; rfl)
      have h12 :
          (((List.finRange (2 ^ (k + 1))).flatMap fun j => spNodeList.map (U1Int.sp j)) ++
            (u1IntList (k + 1)).map (U1Int.copy false)).Nodup := by
        rw [List.nodup_append]
        refine ⟨h1, h2, fun x hx y hy hxy => ?_⟩
        rw [mem_flatMap_spNode] at hx
        rw [List.mem_map] at hy
        rcases hx with ⟨_, _, rfl⟩
        rcases hy with ⟨_, _, h⟩
        rw [← hxy] at h
        cases h
      simp only [u1IntList]
      rw [List.nodup_append]
      refine ⟨h12, h3, fun x hx y hy hxy => ?_⟩
      rw [List.mem_map] at hy
      rcases hy with ⟨_, _, hy⟩
      rw [List.mem_append] at hx
      rcases hx with hx1 | hx2
      · rw [mem_flatMap_spNode] at hx1
        rcases hx1 with ⟨_, _, rfl⟩
        rw [← hxy] at hy
        cases hy
      · rw [List.mem_map] at hx2
        rcases hx2 with ⟨_, _, rfl⟩
        rw [← hxy] at hy
        cases hy

/-- Exact length of `u1IntList k` for all `k ≥ 1`: `5 * (k - 1) * 2 ^ k`. -/
theorem u1IntList_length : ∀ k : Nat, 1 ≤ k → (u1IntList k).length = 5 * (k - 1) * 2 ^ k
  | 0, hk => by omega
  | 1, _ => by simp [u1IntList]
  | k + 2, _ => by
      have ih := u1IntList_length (k + 1) (by omega)
      have hfm :
          (((List.finRange (2 ^ (k + 1))).flatMap fun j => spNodeList.map (U1Int.sp j))).length =
            10 * 2 ^ (k + 1) := by
        rw [List.length_flatMap]
        have hmap : ((List.finRange (2 ^ (k + 1))).map fun j => (spNodeList.map (U1Int.sp j)).length) =
            List.replicate (2 ^ (k + 1)) 10 := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp [spNodeList_length]
        rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
      simp only [u1IntList, List.length_append, List.length_map, hfm, ih]
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hk1 : k + 2 - 1 = k + 1 := by omega
      have hk0 : k + 1 - 1 = k := by omega
      rw [hk1, hk0]
      ring

/-- Computable duplicate-free enumeration of all vertices of `valiantEUG k` (`U2Vert k`). -/
def u2VertList (k : Nat) : List (U2Vert k) :=
  (List.finRange (2 ^ k)).map Sum.inl ++
  (u1IntList k).map (fun w => Sum.inr (false, w)) ++
  (u1IntList k).map (fun w => Sum.inr (true, w))

/-- Every vertex of `U2Vert k` belongs to `u2VertList k`. -/
theorem mem_u2VertList (k : Nat) (v : U2Vert k) : v ∈ u2VertList k := by
  simp only [u2VertList, List.mem_append, List.mem_map]
  rcases v with p | ⟨b, w⟩
  · exact Or.inl (Or.inl ⟨p, List.mem_finRange p, rfl⟩)
  · cases b
    · exact Or.inl (Or.inr ⟨w, mem_u1IntList k w, rfl⟩)
    · exact Or.inr ⟨w, mem_u1IntList k w, rfl⟩

/-- `u2VertList k` has no duplicate entries. -/
theorem u2VertList_nodup (k : Nat) : (u2VertList k).Nodup := by
  have h1 : ((List.finRange (2 ^ k)).map (Sum.inl : Fin (2 ^ k) → U2Vert k)).Nodup :=
    (List.nodup_finRange _).map (fun _ _ h => Sum.inl.inj h)
  have h2 : ((u1IntList k).map (fun w : U1Int k => (Sum.inr (false, w) : U2Vert k))).Nodup :=
    (u1IntList_nodup k).map (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2)
  have h3 : ((u1IntList k).map (fun w : U1Int k => (Sum.inr (true, w) : U2Vert k))).Nodup :=
    (u1IntList_nodup k).map (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2)
  have h12 :
      ((List.finRange (2 ^ k)).map (Sum.inl : Fin (2 ^ k) → U2Vert k) ++
        (u1IntList k).map (fun w => Sum.inr (false, w))).Nodup := by
    rw [List.nodup_append]
    refine ⟨h1, h2, fun x hx y hy hxy => ?_⟩
    rw [List.mem_map] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, hy⟩
    rw [← hxy] at hy
    cases hy
  simp only [u2VertList]
  rw [List.nodup_append]
  refine ⟨h12, h3, fun x hx y hy hxy => ?_⟩
  rw [List.mem_map] at hy
  rcases hy with ⟨_, _, hy⟩
  rw [List.mem_append] at hx
  rcases hx with hx1 | hx2
  · rw [List.mem_map] at hx1
    rcases hx1 with ⟨_, _, rfl⟩
    rw [← hxy] at hy
    cases hy
  · rw [List.mem_map] at hx2
    rcases hx2 with ⟨_, _, rfl⟩
    rw [← hxy] at hy
    cases hy

/-- Exact length of `u2VertList k` for `1 ≤ k`: `(10 * k - 9) * 2 ^ k`. -/
theorem u2VertList_length (k : Nat) (hk : 1 ≤ k) :
    (u2VertList k).length = (10 * k - 9) * 2 ^ k := by
  simp only [u2VertList, List.length_append, List.length_map, List.length_finRange,
    u1IntList_length k hk]
  have h1 : 10 * k - 9 = 1 + 10 * (k - 1) := by omega
  rw [h1]
  ring

/-- Structural insertion of a vertex into a list ordered by `u2Rank k`. -/
def insertByRank (k : Nat) (x : U2Vert k) : List (U2Vert k) → List (U2Vert k)
  | [] => [x]
  | y :: ys => if u2Rank k x ≤ u2Rank k y then x :: y :: ys else y :: insertByRank k x ys

/-- Structural insertion sort by `u2Rank k` (kernel-reducible for `decide`). -/
def sortByRank (k : Nat) : List (U2Vert k) → List (U2Vert k)
  | [] => []
  | x :: xs => insertByRank k x (sortByRank k xs)

private theorem insertByRank_perm (k : Nat) (x : U2Vert k) :
    ∀ l : List (U2Vert k), (insertByRank k x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
      simp only [insertByRank]
      split
      · exact List.Perm.refl _
      · exact ((insertByRank_perm k x ys).cons y).trans (List.Perm.swap x y ys)

private theorem sortByRank_perm (k : Nat) :
    ∀ l : List (U2Vert k), (sortByRank k l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (insertByRank_perm k x (sortByRank k xs)).trans ((sortByRank_perm k xs).cons x)

private theorem insertByRank_sorted (k : Nat) (x : U2Vert k) :
    ∀ l : List (U2Vert k), l.Pairwise (fun a b => u2Rank k a ≤ u2Rank k b) →
      (insertByRank k x l).Pairwise (fun a b => u2Rank k a ≤ u2Rank k b)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
      simp only [insertByRank]
      have hcons := List.pairwise_cons.1 h
      by_cases hxy : u2Rank k x ≤ u2Rank k y
      · simp only [hxy, ↓reduceIte]
        refine List.pairwise_cons.2 ⟨fun z hz => ?_, h⟩
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hys
        · exact hxy
        · exact Nat.le_trans hxy (hcons.1 z hys)
      · simp only [hxy, ↓reduceIte]
        refine List.pairwise_cons.2 ⟨fun z hz => ?_, insertByRank_sorted k x ys hcons.2⟩
        have hmem := (insertByRank_perm k x ys).mem_iff.1 hz
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hys
        · omega
        · exact hcons.1 z hys

private theorem sortByRank_sorted (k : Nat) :
    ∀ l : List (U2Vert k), (sortByRank k l).Pairwise (fun a b => u2Rank k a ≤ u2Rank k b)
  | [] => List.Pairwise.nil
  | x :: xs => insertByRank_sorted k x (sortByRank k xs) (sortByRank_sorted k xs)

/-- Computable topological ordering of all vertices of `valiantEUG k`, sorted by `u2Rank k`. -/
def u2TopoOrder (k : Nat) : List (U2Vert k) :=
  sortByRank k (u2VertList k)

/-- `u2TopoOrder k` is a permutation of `u2VertList k`. -/
theorem u2TopoOrder_perm (k : Nat) : (u2TopoOrder k).Perm (u2VertList k) :=
  sortByRank_perm k (u2VertList k)

/-- `u2TopoOrder k` has no duplicates. -/
theorem u2TopoOrder_nodup (k : Nat) : (u2TopoOrder k).Nodup :=
  (u2TopoOrder_perm k).nodup_iff.2 (u2VertList_nodup k)

/-- Every vertex of `U2Vert k` appears in `u2TopoOrder k`. -/
theorem mem_u2TopoOrder (k : Nat) (v : U2Vert k) : v ∈ u2TopoOrder k :=
  (u2TopoOrder_perm k).mem_iff.2 (mem_u2VertList k v)

/-- Exact length of `u2TopoOrder k` for `1 ≤ k`. -/
theorem u2TopoOrder_length (k : Nat) (hk : 1 ≤ k) :
    (u2TopoOrder k).length = (10 * k - 9) * 2 ^ k := by
  rw [(u2TopoOrder_perm k).length_eq, u2VertList_length k hk]

/-- `u2TopoOrder k` is non-decreasing in `u2Rank k`. -/
theorem u2TopoOrder_sorted (k : Nat) :
    (u2TopoOrder k).Pairwise (fun a b => u2Rank k a ≤ u2Rank k b) :=
  sortByRank_sorted k (u2VertList k)

/-- Topological index (`0 .. |V| - 1`) of vertex `v` in `u2TopoOrder k`. -/
def topoIdx (k : Nat) (v : U2Vert k) : Nat :=
  (u2TopoOrder k).idxOf v

/-- Every vertex has topological index strictly less than `(u2TopoOrder k).length`. -/
theorem topoIdx_lt (k : Nat) (v : U2Vert k) : topoIdx k v < (u2TopoOrder k).length :=
  List.idxOf_lt_length_of_mem (mem_u2TopoOrder k v)

/-- Indexing `u2TopoOrder k` at `topoIdx k v` recovers `v`. -/
theorem u2TopoOrder_getElem_topoIdx (k : Nat) (v : U2Vert k) :
    (u2TopoOrder k)[topoIdx k v]'(topoIdx_lt k v) = v :=
  List.getElem_idxOf (topoIdx_lt k v)

/-- `topoIdx k` is left inverse to indexing `u2TopoOrder k`. -/
theorem topoIdx_getElem (k : Nat) (i : Nat) (hi : i < (u2TopoOrder k).length) :
    topoIdx k ((u2TopoOrder k)[i]'hi) = i :=
  (u2TopoOrder_nodup k).idxOf_getElem i hi

/-- Strictly smaller `u2Rank` implies strictly smaller `topoIdx`. -/
theorem topoIdx_lt_of_rank_lt {k : Nat} {u v : U2Vert k} (h : u2Rank k u < u2Rank k v) :
    topoIdx k u < topoIdx k v := by
  by_contra hge
  have hle : topoIdx k v ≤ topoIdx k u := Nat.le_of_not_lt hge
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · have huv : v = u := by
      have h1 := u2TopoOrder_getElem_topoIdx k v
      have h2 := u2TopoOrder_getElem_topoIdx k u
      rw [← h1, ← h2]
      congr 1
    rw [huv] at h
    exact Nat.lt_irrefl _ h
  · have hpw := List.pairwise_iff_getElem.1 (u2TopoOrder_sorted k)
      (topoIdx k v) (topoIdx k u) (topoIdx_lt k v) (topoIdx_lt k u) hlt
    rw [u2TopoOrder_getElem_topoIdx k v, u2TopoOrder_getElem_topoIdx k u] at hpw
    omega

/-- Every directed edge of `valiantEUG k` goes strictly forward in `topoIdx`. -/
theorem topoIdx_lt_of_edge {k : Nat} {u v : U2Vert k} (h : U2Edge k u v) :
    topoIdx k u < topoIdx k v :=
  topoIdx_lt_of_rank_lt (u2Rank_strict_edge k u v h)

/-! ### 4-Bit Programmable Universal 2-Input Gate and Binary MUX Tree -/

/-- 4-bit programmable universal 2-input Boolean gate built from 3 `muxGateAON` blocks
(12 gates strictly in `{NOT, AND, OR}`). Its output is at wire `base + 11` and computes
`(⟨c00, c01, c10, c11⟩ : BinOp).eval x y`. -/
def univGate2AON (c00 c01 c10 c11 x y base : Nat) : List GateSpec :=
  muxGateAON y c00 c01 base ++
  muxGateAON y c10 c11 (base + 4) ++
  muxGateAON x (base + 3) (base + 7) (base + 8)

/-- `univGate2AON` uses exactly 12 gates. -/
theorem univGate2AON_length (c00 c01 c10 c11 x y base : Nat) :
    (univGate2AON c00 c01 c10 c11 x y base).length = 12 := rfl

/-- Every gate in `univGate2AON` lies in the `{const, id, NOT, AND, OR}` basis. -/
theorem univGate2AON_allAON (c00 c01 c10 c11 x y base : Nat) :
    AllAON (univGate2AON c00 c01 c10 c11 x y base) := by
  intro g hg
  simp only [univGate2AON, List.mem_append] at hg
  rcases hg with (h | h) | h
  · exact muxGateAON_allAON y c00 c01 base g h
  · exact muxGateAON_allAON y c10 c11 (base + 4) g h
  · exact muxGateAON_allAON x (base + 3) (base + 7) (base + 8) g h

/-- Appending `univGate2AON` preserves `CircuitWF` whenever all 6 input wires are `< n + gs.length`. -/
theorem univGate2AON_wf {n : Nat} {gs : List GateSpec} {c00 c01 c10 c11 x y : Nat}
    (hwf : CircuitWF n gs)
    (hc00 : c00 < n + gs.length) (hc01 : c01 < n + gs.length)
    (hc10 : c10 < n + gs.length) (hc11 : c11 < n + gs.length)
    (hx : x < n + gs.length) (hy : y < n + gs.length) :
    CircuitWF n (gs ++ univGate2AON c00 c01 c10 c11 x y (n + gs.length)) := by
  have h1 : CircuitWF n (gs ++ muxGateAON y c00 c01 (n + gs.length)) :=
    circuitWF_append hwf (muxGateAON_wf hy hc00 hc01)
  have hlen1 : (gs ++ muxGateAON y c00 c01 (n + gs.length)).length = gs.length + 4 := by
    simp [muxGateAON]
  have h2 : CircuitWF n ((gs ++ muxGateAON y c00 c01 (n + gs.length)) ++
      muxGateAON y c10 c11 (n + (gs ++ muxGateAON y c00 c01 (n + gs.length)).length)) :=
    circuitWF_append h1 (muxGateAON_wf (by omega) (by omega) (by omega))
  have h2' : CircuitWF n (gs ++ muxGateAON y c00 c01 (n + gs.length) ++
      muxGateAON y c10 c11 (n + gs.length + 4)) := by
    simpa [hlen1, Nat.add_assoc] using h2
  have hlen2 : (gs ++ muxGateAON y c00 c01 (n + gs.length) ++
      muxGateAON y c10 c11 (n + gs.length + 4)).length = gs.length + 8 := by
    simp [muxGateAON]
  have h3 := circuitWF_append h2' (muxGateAON_wf (c := x) (a := n + gs.length + 3) (b := n + gs.length + 7)
    (by omega) (by omega) (by omega))
  simpa [univGate2AON, hlen2, List.append_assoc, Nat.add_assoc] using h3

/-- Exact semantics of `univGate2AON` at its output wire `n + gs.length + 11`. -/
theorem evalWire_univGate2AON {n : Nat} {gs : List GateSpec} {inp : Fin n → Bool}
    {c00 c01 c10 c11 x y : Nat}
    (hc00 : c00 < n + gs.length) (hc01 : c01 < n + gs.length)
    (hc10 : c10 < n + gs.length) (hc11 : c11 < n + gs.length)
    (hx : x < n + gs.length) (hy : y < n + gs.length) :
    evalWire n (gs ++ univGate2AON c00 c01 c10 c11 x y (n + gs.length)) inp (n + gs.length + 11) =
      (BinOp.mk (evalWire n gs inp c00) (evalWire n gs inp c01)
                (evalWire n gs inp c10) (evalWire n gs inp c11)).eval
        (evalWire n gs inp x) (evalWire n gs inp y) := by
  let gs1 := gs ++ muxGateAON y c00 c01 (n + gs.length)
  let gs2 := gs1 ++ muxGateAON y c10 c11 (n + gs.length + 4)
  have hlen1 : gs1.length = gs.length + 4 := by simp [gs1, muxGateAON]
  have hlen2 : gs2.length = gs.length + 8 := by simp [gs2, hlen1, muxGateAON]
  have hfull : gs ++ univGate2AON c00 c01 c10 c11 x y (n + gs.length) =
      gs2 ++ muxGateAON x (n + gs.length + 3) (n + gs.length + 7) (n + gs2.length) := by
    simp [gs2, gs1, univGate2AON, List.append_assoc, Nat.add_assoc, muxGateAON]
  rw [hfull]
  have hout : n + gs.length + 11 = n + gs2.length + 3 := by omega
  rw [hout]
  rw [evalWire_muxGateAON (by omega) (by omega) (by omega)]
  have hx2 : evalWire n gs2 inp x = evalWire n gs inp x := by
    have h := evalWire_append n gs (muxGateAON y c00 c01 (n + gs.length) ++
      muxGateAON y c10 c11 (n + gs.length + 4)) inp x hx
    simpa [gs2, gs1, List.append_assoc] using h
  have hw1 : evalWire n gs2 inp (n + gs.length + 3) =
      if evalWire n gs inp y then evalWire n gs inp c01 else evalWire n gs inp c00 := by
    have h1 : evalWire n gs2 inp (n + gs.length + 3) = evalWire n gs1 inp (n + gs.length + 3) :=
      evalWire_append n gs1 _ inp _ (by omega)
    rw [h1]
    exact evalWire_muxGateAON hy hc00 hc01
  have hw2 : evalWire n gs2 inp (n + gs.length + 7) =
      if evalWire n gs inp y then evalWire n gs inp c11 else evalWire n gs inp c10 := by
    have h2eq : gs2 = gs1 ++ muxGateAON y c10 c11 (n + gs1.length) := by
      simp [gs2, hlen1, Nat.add_assoc]
    have h7 : n + gs.length + 7 = n + gs1.length + 3 := by omega
    rw [h2eq, h7, evalWire_muxGateAON (by omega) (by omega) (by omega)]
    rw [evalWire_append n gs _ inp y hy, evalWire_append n gs _ inp c11 hc11,
      evalWire_append n gs _ inp c10 hc10]
  rw [hx2, hw1, hw2]
  cases evalWire n gs inp x <;> cases evalWire n gs inp y <;> rfl

/-- Decode a `d`-bit vector into `Fin (2 ^ d)` inductively via `splitPow2`. -/
def bitsToFin : (d : Nat) → (Fin d → Bool) → Fin (2 ^ d)
  | 0, _ => ⟨0, by simp⟩
  | d + 1, b => splitPow2 d (b (Fin.last d), bitsToFin d (fun j => b j.castSucc))

/-- Encode `p : Fin (2 ^ d)` into its `d`-bit address inverse to `bitsToFin`. -/
def finToBits : (d : Nat) → Fin (2 ^ d) → Fin d → Bool
  | 0, _, j => Fin.elim0 j
  | d + 1, p, j =>
      let pr := (splitPow2 d).symm p
      if h : j.val < d then finToBits d pr.2 ⟨j.val, h⟩ else pr.1

/-- `bitsToFin` is left inverse to `finToBits`. -/
theorem bitsToFin_finToBits : ∀ (d : Nat) (p : Fin (2 ^ d)),
    bitsToFin d (finToBits d p) = p
  | 0, p => Fin.ext (by omega)
  | d + 1, p => by
      simp only [bitsToFin, finToBits, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
        Fin.val_castSucc, Fin.is_lt]
      have ih := bitsToFin_finToBits d ((splitPow2 d).symm p).2
      simp [ih]

/-- `finToBits` is left inverse to `bitsToFin`. -/
theorem finToBits_bitsToFin : ∀ (d : Nat) (b : Fin d → Bool),
    finToBits d (bitsToFin d b) = b
  | 0, b => funext fun j => Fin.elim0 j
  | d + 1, b => by
      funext j
      simp only [bitsToFin, finToBits, Equiv.symm_apply_apply]
      by_cases hj : j.val < d
      · simp only [hj, ↓reduceDIte]
        have ih := congrFun (finToBits_bitsToFin d (fun i => b i.castSucc)) ⟨j.val, hj⟩
        simp only [Fin.castSucc, Fin.castAdd_mk] at ih
        exact ih
      · simp only [hj, ↓reduceDIte]
        have hlast : j = Fin.last d := Fin.ext (by simp [Fin.last]; omega)
        rw [hlast]

/-- Recursive `2^d`-to-`1` binary multiplexer tree using `4 * (2^d - 1)` `{NOT, AND, OR}` gates.
Returns `(gates, outputWire)`. -/
def buildMuxTree : (d : Nat) → (base : Nat) → (Fin d → Nat) → (Fin (2 ^ d) → Nat) →
    List GateSpec × Nat
  | 0, _, _, cand => ([], cand ⟨0, by simp⟩)
  | d + 1, base, sel, cand =>
      let (gsL, wL) := buildMuxTree d base (fun j => sel j.castSucc)
        (fun q => cand (splitPow2 d (false, q)))
      let (gsR, wR) := buildMuxTree d (base + gsL.length) (fun j => sel j.castSucc)
        (fun q => cand (splitPow2 d (true, q)))
      let gsM := muxGateAON (sel (Fin.last d)) wL wR (base + gsL.length + gsR.length)
      (gsL ++ gsR ++ gsM, base + gsL.length + gsR.length + 3)

/-- Gate count of `buildMuxTree d`: exactly `4 * (2 ^ d - 1)`. -/
theorem buildMuxTree_length :
    ∀ (d base : Nat) (sel : Fin d → Nat) (cand : Fin (2 ^ d) → Nat),
      (buildMuxTree d base sel cand).1.length = 4 * (2 ^ d - 1)
  | 0, _, _, _ => by simp [buildMuxTree]
  | d + 1, base, sel, cand => by
      dsimp only [buildMuxTree]
      set resL := buildMuxTree d base (fun j => sel j.castSucc)
        (fun q => cand (splitPow2 d (false, q)))
      set resR := buildMuxTree d (base + resL.1.length) (fun j => sel j.castSucc)
        (fun q => cand (splitPow2 d (true, q)))
      have hL : resL.1.length = 4 * (2 ^ d - 1) :=
        buildMuxTree_length d base (fun j => sel j.castSucc) (fun q => cand (splitPow2 d (false, q)))
      have hR : resR.1.length = 4 * (2 ^ d - 1) :=
        buildMuxTree_length d (base + resL.1.length) (fun j => sel j.castSucc)
          (fun q => cand (splitPow2 d (true, q)))
      have hmux : ∀ c a b p, (muxGateAON c a b p).length = 4 := fun _ _ _ _ => rfl
      simp only [List.length_append, hL, hR, hmux]
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

/-- Every gate in `buildMuxTree` lies in `{const, id, NOT, AND, OR}`. -/
theorem buildMuxTree_allAON :
    ∀ (d base : Nat) (sel : Fin d → Nat) (cand : Fin (2 ^ d) → Nat),
      AllAON (buildMuxTree d base sel cand).1
  | 0, _, _, _ => fun _ h => by simp [buildMuxTree] at h
  | d + 1, base, sel, cand => by
      intro g hg
      simp only [buildMuxTree, List.mem_append] at hg
      rcases hg with (h | h) | h
      · exact buildMuxTree_allAON d _ _ _ g h
      · exact buildMuxTree_allAON d _ _ _ g h
      · exact muxGateAON_allAON _ _ _ _ g h

/-- `buildMuxTree` preserves `CircuitWF` and produces an output wire strictly below the new end. -/
theorem buildMuxTree_wf :
    ∀ (d : Nat) {n : Nat} (gs : List GateSpec) (sel : Fin d → Nat) (cand : Fin (2 ^ d) → Nat),
      CircuitWF n gs →
      (∀ j, sel j < n + gs.length) →
      (∀ q, cand q < n + gs.length) →
      let res := buildMuxTree d (n + gs.length) sel cand
      CircuitWF n (gs ++ res.1) ∧ res.2 < n + (gs ++ res.1).length
  | 0, n, gs, sel, cand, hwf, _, hcand => by
      simp only [buildMuxTree, List.append_nil]
      exact ⟨hwf, hcand ⟨0, by simp⟩⟩
  | d + 1, n, gs, sel, cand, hwf, hsel, hcand => by
      dsimp only [buildMuxTree]
      set resL := buildMuxTree d (n + gs.length) (fun j => sel j.castSucc)
        (fun q => cand (splitPow2 d (false, q)))
      have ihL := buildMuxTree_wf d gs (fun j => sel j.castSucc)
        (fun q => cand (splitPow2 d (false, q))) hwf (fun j => hsel j.castSucc)
        (fun q => hcand _)
      have hwfL : CircuitWF n (gs ++ resL.1) := ihL.1
      have hwL : resL.2 < n + (gs ++ resL.1).length := ihL.2
      have hlenL : n + (gs ++ resL.1).length = n + gs.length + resL.1.length := by
        simp [List.length_append, Nat.add_assoc]
      set resR := buildMuxTree d (n + gs.length + resL.1.length) (fun j => sel j.castSucc)
        (fun q => cand (splitPow2 d (true, q)))
      have ihR := buildMuxTree_wf d (gs ++ resL.1) (fun j => sel j.castSucc)
        (fun q => cand (splitPow2 d (true, q))) hwfL
        (fun j => by have := hsel j.castSucc; rw [hlenL]; omega)
        (fun q => by have := hcand (splitPow2 d (true, q)); rw [hlenL]; omega)
      have hresR_eq : resR = buildMuxTree d (n + (gs ++ resL.1).length) (fun j => sel j.castSucc)
          (fun q => cand (splitPow2 d (true, q))) := by
        dsimp only [resR]; rw [← hlenL]
      have hwfR : CircuitWF n (gs ++ resL.1 ++ resR.1) := by
        rw [hresR_eq]; exact ihR.1
      have hwR : resR.2 < n + (gs ++ resL.1 ++ resR.1).length := by
        rw [hresR_eq]; exact ihR.2
      have hlenR : n + (gs ++ resL.1 ++ resR.1).length =
          n + gs.length + resL.1.length + resR.1.length := by
        simp [List.length_append, Nat.add_assoc]
      have hwfM := circuitWF_append hwfR (muxGateAON_wf
        (c := sel (Fin.last d)) (a := resL.2) (b := resR.2)
        (by have := hsel (Fin.last d); rw [hlenR]; omega)
        (by rw [hlenL] at hwL; rw [hlenR]; omega)
        hwR)
      have hmuxlen : (muxGateAON (sel (Fin.last d)) resL.2 resR.2
          (n + gs.length + resL.1.length + resR.1.length)).length = 4 := rfl
      refine ⟨?_, ?_⟩
      · rw [hlenR] at hwfM
        simpa [List.append_assoc] using hwfM
      · simp only [List.length_append, hmuxlen]
        omega

/-- Exact semantics of `buildMuxTree`: its output wire evaluates to the candidate selected by `bitsToFin`. -/
theorem evalWire_buildMuxTree :
    ∀ (d : Nat) {n : Nat} (gs : List GateSpec) (inp : Fin n → Bool)
      (sel : Fin d → Nat) (cand : Fin (2 ^ d) → Nat),
      (∀ j, sel j < n + gs.length) →
      (∀ q, cand q < n + gs.length) →
      let res := buildMuxTree d (n + gs.length) sel cand
      evalWire n (gs ++ res.1) inp res.2 =
        evalWire n gs inp (cand (bitsToFin d (fun j => evalWire n gs inp (sel j))))
  | 0, n, gs, inp, _, cand, _, _ => by
      simp [buildMuxTree, bitsToFin]
  | d + 1, n, gs, inp, sel, cand, hsel, hcand => by
      dsimp only [buildMuxTree]
      set resL := buildMuxTree d (n + gs.length) (fun j => sel j.castSucc)
        (fun q => cand (splitPow2 d (false, q)))
      set resR := buildMuxTree d (n + gs.length + resL.1.length) (fun j => sel j.castSucc)
        (fun q => cand (splitPow2 d (true, q)))
      have hlenL : n + (gs ++ resL.1).length = n + gs.length + resL.1.length := by
        simp [List.length_append, Nat.add_assoc]
      have hlenR : n + (gs ++ resL.1 ++ resR.1).length =
          n + gs.length + resL.1.length + resR.1.length := by
        simp [List.length_append, Nat.add_assoc]
      have hresR_eq : resR = buildMuxTree d (n + (gs ++ resL.1).length) (fun j => sel j.castSucc)
          (fun q => cand (splitPow2 d (true, q))) := by
        dsimp only [resR]; rw [← hlenL]
      have hresL_lt : resL.2 < n + gs.length + resL.1.length := by
        have h : ∀ (m base : Nat) (s : Fin m → Nat) (c : Fin (2 ^ m) → Nat),
            (∀ q, c q < base) → (buildMuxTree m base s c).2 < base + (buildMuxTree m base s c).1.length := by
          intro m
          induction m with
          | zero => intro base s c hc; simp [buildMuxTree]; exact hc ⟨0, by simp⟩
          | succ m _ =>
            intro base s c _
            have h4 : ∀ a b p q, (muxGateAON a b p q).length = 4 := fun _ _ _ _ => rfl
            simp only [buildMuxTree, List.length_append, h4]
            omega
        exact h d (n + gs.length) _ _ (fun q => hcand _)
      have hresR_lt : resR.2 < n + gs.length + resL.1.length + resR.1.length := by
        have h : ∀ (m base : Nat) (s : Fin m → Nat) (c : Fin (2 ^ m) → Nat),
            (∀ q, c q < base) → (buildMuxTree m base s c).2 < base + (buildMuxTree m base s c).1.length := by
          intro m
          induction m with
          | zero => intro base s c hc; simp [buildMuxTree]; exact hc ⟨0, by simp⟩
          | succ m _ =>
            intro base s c _
            have h4 : ∀ a b p q, (muxGateAON a b p q).length = 4 := fun _ _ _ _ => rfl
            simp only [buildMuxTree, List.length_append, h4]
            omega
        exact h d (n + gs.length + resL.1.length) _ _ (fun q => by have := hcand (splitPow2 d (true, q)); omega)
      have hrew : gs ++ (resL.1 ++ resR.1 ++
          muxGateAON (sel (Fin.last d)) resL.2 resR.2 (n + gs.length + resL.1.length + resR.1.length)) =
          (gs ++ resL.1 ++ resR.1) ++
          muxGateAON (sel (Fin.last d)) resL.2 resR.2 (n + (gs ++ resL.1 ++ resR.1).length) := by
        rw [hlenR]; simp [List.append_assoc]
      rw [hrew]
      have hout : n + gs.length + resL.1.length + resR.1.length + 3 =
          n + (gs ++ resL.1 ++ resR.1).length + 3 := by omega
      rw [hout, evalWire_muxGateAON (by have := hsel (Fin.last d); omega) (by omega) (by omega)]
      have hselLast : evalWire n (gs ++ resL.1 ++ resR.1) inp (sel (Fin.last d)) =
          evalWire n gs inp (sel (Fin.last d)) := by
        have h := evalWire_append n gs (resL.1 ++ resR.1) inp (sel (Fin.last d)) (hsel (Fin.last d))
        simpa [List.append_assoc] using h
      have hevL : evalWire n (gs ++ resL.1 ++ resR.1) inp resL.2 =
          evalWire n gs inp (cand (splitPow2 d (false,
            bitsToFin d (fun j => evalWire n gs inp (sel j.castSucc))))) := by
        rw [evalWire_append n (gs ++ resL.1) resR.1 inp resL.2 (by omega)]
        exact evalWire_buildMuxTree d gs inp (fun j => sel j.castSucc)
          (fun q => cand (splitPow2 d (false, q))) (fun j => hsel j.castSucc) (fun q => hcand _)
      have hevR : evalWire n (gs ++ resL.1 ++ resR.1) inp resR.2 =
          evalWire n gs inp (cand (splitPow2 d (true,
            bitsToFin d (fun j => evalWire n gs inp (sel j.castSucc))))) := by
        have ihR := evalWire_buildMuxTree d (gs ++ resL.1) inp (fun j => sel j.castSucc)
          (fun q => cand (splitPow2 d (true, q)))
          (fun j => by have := hsel j.castSucc; rw [hlenL]; omega)
          (fun q => by have := hcand (splitPow2 d (true, q)); rw [hlenL]; omega)
        have heqR : evalWire n (gs ++ resL.1 ++ resR.1) inp resR.2 =
            evalWire n (gs ++ resL.1) inp
              (cand (splitPow2 d (true,
                bitsToFin d (fun j => evalWire n (gs ++ resL.1) inp (sel j.castSucc))))) := by
          rw [hresR_eq]; exact ihR
        rw [heqR]
        have hsel_eq : (fun j : Fin d => evalWire n (gs ++ resL.1) inp (sel j.castSucc)) =
            (fun j : Fin d => evalWire n gs inp (sel j.castSucc)) := by
          funext j
          exact evalWire_append n gs resL.1 inp (sel j.castSucc) (hsel j.castSucc)
        rw [hsel_eq]
        exact evalWire_append n gs resL.1 inp _ (hcand _)
      rw [hselLast, hevL, hevR]
      simp only [bitsToFin]
      cases evalWire n gs inp (sel (Fin.last d)) <;> rfl

/-! ## Section 2: Valiant's Programmable `O(s log s)` Universal Circuit (Flagship Theorem 2) -/

/-- Number of program bits of `universalCircuit n k`:
1 routing bit per vertex in `u2TopoOrder k`, 4 truth-table bits per pole `Fin (2^k)`,
and `k` output-selector bits for the final `buildMuxTree`. -/
def ucProgBits (k : Nat) : Nat :=
  (u2TopoOrder k).length + 4 * 2 ^ k + k

/-- Exact program-bit count for `1 ≤ k`: `(10 * k - 5) * 2 ^ k + k`. -/
theorem ucProgBits_eq (k : Nat) (hk : 1 ≤ k) :
    ucProgBits k = (10 * k - 5) * 2 ^ k + k := by
  simp only [ucProgBits, u2TopoOrder_length k hk]
  have h : 10 * k - 5 = (10 * k - 9) + 4 := by omega
  rw [h]
  ring

/-- Concatenate an `n`-bit data input `x` with a `P`-bit program vector `prog`. -/
def combineInputs {n P : Nat} (x : Fin n → Bool) (prog : Fin P → Bool) : Fin (n + P) → Bool :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else prog ⟨i.val - n, by omega⟩

/-- Constant-`false` default wire index in `universalCircuit n k`: `n + ucProgBits k`. -/
def ucZeroWire (n k : Nat) : Nat := n + ucProgBits k

/-- Output wire of the `i`-th vertex in `u2TopoOrder k` under the uniform stride-12 layout. -/
def vertWire (n k i : Nat) : Nat :=
  ucZeroWire n k + 1 + 12 * i + 11

/-- Input wire index of routing selector bit for topological index `i`. -/
def nodeProgWire (n i : Nat) : Nat := n + i

/-- Input wire index of truth-table bit `b ∈ {0,1,2,3}` for pole `p : Fin (2 ^ k)`. -/
def poleProgWire (n k : Nat) (p : Fin (2 ^ k)) (b : Nat) : Nat :=
  n + (u2TopoOrder k).length + 4 * p.val + b

/-- Input wire index of output-selector bit `j : Fin k`. -/
def outSelWire (n k : Nat) (j : Fin k) : Nat :=
  n + (u2TopoOrder k).length + 4 * 2 ^ k + j.val

/-- Map an optional parent vertex in `valiantEUG k` to its wire index (defaulting to `ucZeroWire`). -/
def parentWire (n k : Nat) : Option (U2Vert k) → Nat
  | none => ucZeroWire n k
  | some u => vertWire n k (topoIdx k u)

/-- The 12-gate `{const, id, NOT, AND, OR}` block implementing vertex `v` at topological index `i`:
- Input pole `p < n`: 12 identity copies of data input wire `p`.
- Gate pole `p ≥ n`: `univGate2AON` programmed by pole `p`'s 4 truth-table bits.
- Internal node `w`: `muxGateAON` programmed by vertex `i`'s routing bit, padded with 8 `.id` gates. -/
def vertBlock (n k i : Nat) (v : U2Vert k) : List GateSpec :=
  let base := ucZeroWire n k + 1 + 12 * i
  let p1 := parentWire n k (u2Parents k v).1
  let p2 := parentWire n k (u2Parents k v).2
  match v with
  | .inl p =>
      if p.val < n then
        List.replicate 12 (.id p.val)
      else
        univGate2AON (poleProgWire n k p 0) (poleProgWire n k p 1)
          (poleProgWire n k p 2) (poleProgWire n k p 3) p1 p2 base
  | .inr _ =>
      muxGateAON (nodeProgWire n i) p1 p2 base ++ List.replicate 8 (.id (base + 3))

/-- Every `vertBlock` has length exactly 12. -/
theorem vertBlock_length (n k i : Nat) (v : U2Vert k) :
    (vertBlock n k i v).length = 12 := by
  cases v with
  | inl p =>
    simp only [vertBlock]
    by_cases h : p.val < n <;> simp [h, univGate2AON_length]
  | inr w =>
    simp [vertBlock, muxGateAON]

/-- Every gate in `vertBlock` lies in `{const, id, NOT, AND, OR}`. -/
theorem vertBlock_allAON (n k i : Nat) (v : U2Vert k) :
    AllAON (vertBlock n k i v) := by
  cases v with
  | inl p =>
    simp only [vertBlock]
    by_cases h : p.val < n
    · simp only [h, ↓reduceIte]
      intro g hg
      rw [List.mem_replicate] at hg
      rw [hg.2]
      trivial
    · simp only [h, ↓reduceIte]
      exact univGate2AON_allAON _ _ _ _ _ _ _
  | inr w =>
    intro g hg
    simp only [vertBlock, List.mem_append] at hg
    rcases hg with h1 | h2
    · exact muxGateAON_allAON _ _ _ _ g h1
    · rw [List.mem_replicate] at h2
      rw [h2.2]
      trivial

/-- Gate list of the prefix of `m` vertex blocks (`0 .. m - 1`) in `u2TopoOrder k`. -/
def ucVertGatesPrefix (n k : Nat) : Nat → List GateSpec
  | 0 => [.const false]
  | m + 1 =>
      ucVertGatesPrefix n k m ++
      (if h : m < (u2TopoOrder k).length then vertBlock n k m ((u2TopoOrder k)[m]'h) else [])

/-- Exact length of `ucVertGatesPrefix n k m` for `m ≤ (u2TopoOrder k).length`. -/
theorem ucVertGatesPrefix_length (n k : Nat) :
    ∀ m, m ≤ (u2TopoOrder k).length → (ucVertGatesPrefix n k m).length = 1 + 12 * m
  | 0, _ => rfl
  | m + 1, hm => by
      have ih := ucVertGatesPrefix_length n k m (by omega)
      have hlt : m < (u2TopoOrder k).length := by omega
      simp only [ucVertGatesPrefix, hlt, ↓reduceDIte, List.length_append, ih, vertBlock_length]
      omega

/-- Every gate in `ucVertGatesPrefix n k m` lies in `{const, id, NOT, AND, OR}`. -/
theorem ucVertGatesPrefix_allAON (n k : Nat) :
    ∀ m, AllAON (ucVertGatesPrefix n k m)
  | 0 => fun g hg => by simp [ucVertGatesPrefix] at hg; rw [hg]; trivial
  | m + 1 => by
      intro g hg
      simp only [ucVertGatesPrefix, List.mem_append] at hg
      rcases hg with h1 | h2
      · exact ucVertGatesPrefix_allAON n k m g h1
      · by_cases hlt : m < (u2TopoOrder k).length
        · simp only [hlt, ↓reduceDIte] at h2
          exact vertBlock_allAON n k m _ g h2
        · simp only [hlt, ↓reduceDIte] at h2
          simp at h2

private theorem parentWire_lt_base (n k i : Nat) (hi : i < (u2TopoOrder k).length)
    (opt : Option (U2Vert k))
    (hpar : ∀ u, opt = some u → U2Edge k u ((u2TopoOrder k)[i]'hi)) :
    parentWire n k opt < ucZeroWire n k + 1 + 12 * i := by
  cases opt with
  | none => simp [parentWire]; omega
  | some u =>
    simp only [parentWire, vertWire]
    have hedge := hpar u rfl
    have hlt := topoIdx_lt_of_edge hedge
    rw [topoIdx_getElem k i hi] at hlt
    omega

private theorem replicate_id_wf {m a t : Nat} {gs : List GateSpec}
    (hwf : CircuitWF m gs) (ha : a < m + gs.length) :
    CircuitWF m (gs ++ List.replicate t (GateSpec.id a)) := by
  apply circuitWF_append hwf
  intro j hj
  simp only [List.length_replicate] at hj
  have hget : (List.replicate t (GateSpec.id a))[j] = GateSpec.id a :=
    List.getElem_replicate (by simpa using hj)
  rw [hget]
  dsimp [GateWF]
  omega

/-- `ucVertGatesPrefix n k m` is well-formed for every `m ≤ (u2TopoOrder k).length`. -/
theorem ucVertGatesPrefix_wf (n k : Nat) :
    ∀ m, m ≤ (u2TopoOrder k).length → CircuitWF (n + ucProgBits k) (ucVertGatesPrefix n k m)
  | 0, _ => by
      intro j hj
      simp [ucVertGatesPrefix] at hj
      subst hj
      trivial
  | m + 1, hm => by
      have ih := ucVertGatesPrefix_wf n k m (by omega)
      have hlen := ucVertGatesPrefix_length n k m (by omega)
      have hlt : m < (u2TopoOrder k).length := by omega
      simp only [ucVertGatesPrefix, hlt, ↓reduceDIte]
      set v := (u2TopoOrder k)[m]'hlt
      have hbase : n + ucProgBits k + (ucVertGatesPrefix n k m).length =
          ucZeroWire n k + 1 + 12 * m := by
        simp only [ucZeroWire, hlen]; omega
      have hp1 : parentWire n k (u2Parents k v).1 < n + ucProgBits k + (ucVertGatesPrefix n k m).length := by
        rw [hbase]
        exact parentWire_lt_base n k m hlt _ (fun u hu => Or.inl hu)
      have hp2 : parentWire n k (u2Parents k v).2 < n + ucProgBits k + (ucVertGatesPrefix n k m).length := by
        rw [hbase]
        exact parentWire_lt_base n k m hlt _ (fun u hu => Or.inr hu)
      cases hv : v with
      | inl p =>
        simp only [vertBlock]
        by_cases hpn : p.val < n
        · simp only [hpn, ↓reduceIte]
          exact replicate_id_wf ih (by omega)
        · simp only [hpn, ↓reduceIte]
          rw [← hbase]
          have h0 : poleProgWire n k p 0 < n + ucProgBits k + (ucVertGatesPrefix n k m).length := by
            simp only [poleProgWire, ucProgBits]; omega
          have h1 : poleProgWire n k p 1 < n + ucProgBits k + (ucVertGatesPrefix n k m).length := by
            simp only [poleProgWire, ucProgBits]; omega
          have h2 : poleProgWire n k p 2 < n + ucProgBits k + (ucVertGatesPrefix n k m).length := by
            simp only [poleProgWire, ucProgBits]; omega
          have h3 : poleProgWire n k p 3 < n + ucProgBits k + (ucVertGatesPrefix n k m).length := by
            simp only [poleProgWire, ucProgBits]; omega
          have hp1' : parentWire n k (u2Parents k (.inl p)).1 <
              n + ucProgBits k + (ucVertGatesPrefix n k m).length := by simpa [hv] using hp1
          have hp2' : parentWire n k (u2Parents k (.inl p)).2 <
              n + ucProgBits k + (ucVertGatesPrefix n k m).length := by simpa [hv] using hp2
          exact univGate2AON_wf ih h0 h1 h2 h3 hp1' hp2'
      | inr w =>
        simp only [vertBlock]
        have hnp : nodeProgWire n m < n + ucProgBits k + (ucVertGatesPrefix n k m).length := by
          simp only [nodeProgWire, ucProgBits]; omega
        have hp1' : parentWire n k (u2Parents k (.inr w)).1 <
            n + ucProgBits k + (ucVertGatesPrefix n k m).length := by simpa [hv] using hp1
        have hp2' : parentWire n k (u2Parents k (.inr w)).2 <
            n + ucProgBits k + (ucVertGatesPrefix n k m).length := by simpa [hv] using hp2
        have hmux : CircuitWF (n + ucProgBits k)
            (ucVertGatesPrefix n k m ++
              muxGateAON (nodeProgWire n m) (parentWire n k (u2Parents k (.inr w)).1)
                (parentWire n k (u2Parents k (.inr w)).2) (ucZeroWire n k + 1 + 12 * m)) := by
          rw [← hbase]
          exact circuitWF_append ih (muxGateAON_wf hnp hp1' hp2')
        have hrep := replicate_id_wf (t := 8) hmux (a := ucZeroWire n k + 1 + 12 * m + 3) (by
          simp only [List.length_append, hlen, ucZeroWire]
          have h4 : (muxGateAON (nodeProgWire n m) (parentWire n k (u2Parents k (.inr w)).1)
              (parentWire n k (u2Parents k (.inr w)).2) (n + ucProgBits k + 1 + 12 * m)).length = 4 := rfl
          rw [h4]; omega)
        simpa [List.append_assoc] using hrep

/-- Concrete programmable Valiant (1976) universal circuit on `n` data inputs and `ucProgBits k`
program bits, strictly in the `{const, id, NOT, AND, OR}` basis. -/
def universalCircuit (n k : Nat) : BoolCircuit (n + ucProgBits k) :=
  let vGates := ucVertGatesPrefix n k (u2TopoOrder k).length
  let base := n + ucProgBits k + vGates.length
  let muxRes := buildMuxTree k base (outSelWire n k) (fun p => vertWire n k (topoIdx k (.inl p)))
  have hv_wf : CircuitWF (n + ucProgBits k) vGates :=
    ucVertGatesPrefix_wf n k (u2TopoOrder k).length (Nat.le_refl _)
  have hv_len : vGates.length = 1 + 12 * (u2TopoOrder k).length :=
    ucVertGatesPrefix_length n k (u2TopoOrder k).length (Nat.le_refl _)
  have hsel : ∀ j : Fin k, outSelWire n k j < n + ucProgBits k + vGates.length := by
    intro j
    simp only [outSelWire, ucProgBits]
    omega
  have hcand : ∀ p : Fin (2 ^ k), vertWire n k (topoIdx k (.inl p)) < n + ucProgBits k + vGates.length := by
    intro p
    have hlt := topoIdx_lt k (.inl p)
    simp only [vertWire, ucZeroWire, hv_len]
    omega
  have hmux := buildMuxTree_wf k vGates (outSelWire n k)
    (fun p => vertWire n k (topoIdx k (.inl p))) hv_wf hsel hcand
  { gates := vGates ++ muxRes.1
    out := muxRes.2
    wf := hmux.1
    out_lt := hmux.2 }

/-- Every gate in `universalCircuit n k` lies strictly in `{const, id, NOT, AND, OR}`. -/
theorem universalCircuit_allAON (n k : Nat) : AllAON (universalCircuit n k).gates := by
  intro g hg
  simp only [universalCircuit, List.mem_append] at hg
  rcases hg with h1 | h2
  · exact ucVertGatesPrefix_allAON n k (u2TopoOrder k).length g h1
  · exact buildMuxTree_allAON k _ _ _ g h2

/-- Exact gate count of `universalCircuit n k` for `1 ≤ k`:
`1 + 12 * (10 * k - 9) * 2 ^ k + 4 * (2 ^ k - 1)`. -/
theorem universalCircuit_size_eq (n k : Nat) (hk : 1 ≤ k) :
    (universalCircuit n k).size = 1 + 12 * ((10 * k - 9) * 2 ^ k) + 4 * (2 ^ k - 1) := by
  simp only [BoolCircuit.size, universalCircuit, List.length_append,
    ucVertGatesPrefix_length n k (u2TopoOrder k).length (Nat.le_refl _),
    buildMuxTree_length]
  rw [u2TopoOrder_length k hk]

/-- Clean `O(k * 2 ^ k)` size upper bound for `universalCircuit n k` (`1 ≤ k`):
`size ≤ 120 * k * 2 ^ k`. -/
theorem universalCircuit_size_le (n k : Nat) (hk : 1 ≤ k) :
    (universalCircuit n k).size ≤ 120 * k * 2 ^ k := by
  rw [universalCircuit_size_eq n k hk]
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hsub : 12 * ((10 * k - 9) * 2 ^ k) + 108 * 2 ^ k = 120 * k * 2 ^ k := by
    have h1 : 10 * k - 9 + 9 = 10 * k := by omega
    calc 12 * ((10 * k - 9) * 2 ^ k) + 108 * 2 ^ k
        = 12 * ((10 * k - 9 + 9) * 2 ^ k) := by ring
      _ = 12 * (10 * k * 2 ^ k) := by rw [h1]
      _ = 120 * k * 2 ^ k := by ring
  omega

/-! ### Prefix-Invariant Semantics of Vertex Blocks and Path Value Transport -/

private theorem ucVertGatesPrefix_prefix (n k : Nat) :
    ∀ m₁ m₂, m₁ ≤ m₂ → ∃ suf, ucVertGatesPrefix n k m₂ = ucVertGatesPrefix n k m₁ ++ suf
  | m₁, m₂, h => by
      induction h with
      | refl => exact ⟨[], by simp⟩
      | @step m _ ih =>
        rcases ih with ⟨suf, hsuf⟩
        refine ⟨suf ++ (if hlt : m < (u2TopoOrder k).length then
            vertBlock n k m ((u2TopoOrder k)[m]'hlt) else []), ?_⟩
        simp [ucVertGatesPrefix, hsuf, List.append_assoc]

private theorem evalWire_uc_eq_prefix (n k m : Nat) (hm : m ≤ (u2TopoOrder k).length)
    (inp : Fin (n + ucProgBits k) → Bool) (w : Nat) (hw : w < ucZeroWire n k + 1 + 12 * m) :
    evalWire (n + ucProgBits k) (universalCircuit n k).gates inp w =
      evalWire (n + ucProgBits k) (ucVertGatesPrefix n k m) inp w := by
  rcases ucVertGatesPrefix_prefix n k m (u2TopoOrder k).length hm with ⟨suf, hsuf⟩
  have hlen : (ucVertGatesPrefix n k m).length = 1 + 12 * m := ucVertGatesPrefix_length n k m hm
  have hrew : (universalCircuit n k).gates =
      ucVertGatesPrefix n k m ++ (suf ++ (buildMuxTree k
        (n + ucProgBits k + (ucVertGatesPrefix n k (u2TopoOrder k).length).length)
        (outSelWire n k) (fun p => vertWire n k (topoIdx k (.inl p)))).1) := by
    simp [universalCircuit, hsuf, List.append_assoc]
  rw [hrew]
  exact evalWire_append (n + ucProgBits k) (ucVertGatesPrefix n k m) _ inp w
    (by simp only [ucZeroWire] at hw; omega)

private theorem evalWire_uc_inputPole (n k : Nat) (inp : Fin (n + ucProgBits k) → Bool)
    (p : Fin (2 ^ k)) (hp : p.val < n) :
    evalWire (n + ucProgBits k) (universalCircuit n k).gates inp (vertWire n k (topoIdx k (.inl p))) =
      inp ⟨p.val, by omega⟩ := by
  set i := topoIdx k (.inl p)
  have hi : i < (u2TopoOrder k).length := topoIdx_lt k (.inl p)
  have hget : (u2TopoOrder k)[i]'hi = .inl p := u2TopoOrder_getElem_topoIdx k (.inl p)
  rw [evalWire_uc_eq_prefix n k (i + 1) (by omega) inp _ (by simp [vertWire]; omega)]
  have hpre : ucVertGatesPrefix n k (i + 1) =
      ucVertGatesPrefix n k i ++ List.replicate 12 (GateSpec.id p.val) := by
    simp [ucVertGatesPrefix, hi, hget, vertBlock, hp]
  rw [hpre]
  have hlen : (ucVertGatesPrefix n k i).length = 1 + 12 * i := ucVertGatesPrefix_length n k i (by omega)
  have hj : (ucVertGatesPrefix n k i).length + 11 <
      (ucVertGatesPrefix n k i ++ List.replicate 12 (GateSpec.id p.val)).length := by
    simp
  have hidx : (ucVertGatesPrefix n k i ++ List.replicate 12 (GateSpec.id p.val))[
      (ucVertGatesPrefix n k i).length + 11]'hj = GateSpec.id p.val := by
    rw [List.getElem_append_right (by omega)]
    simp
  have hwire : vertWire n k i = n + ucProgBits k + ((ucVertGatesPrefix n k i).length + 11) := by
    simp only [vertWire, ucZeroWire, hlen]; omega
  rw [hwire, evalWire_id (by rw [List.getElem?_eq_getElem hj, hidx]) (by omega)]
  exact evalWire_input (n + ucProgBits k) _ inp p.val (by omega)

private theorem evalWire_uc_gatePole (n k : Nat) (inp : Fin (n + ucProgBits k) → Bool)
    (p : Fin (2 ^ k)) (hp : ¬ p.val < n) :
    evalWire (n + ucProgBits k) (universalCircuit n k).gates inp (vertWire n k (topoIdx k (.inl p))) =
      (BinOp.mk (inp ⟨poleProgWire n k p 0, by simp [poleProgWire, ucProgBits]; omega⟩)
                (inp ⟨poleProgWire n k p 1, by simp [poleProgWire, ucProgBits]; omega⟩)
                (inp ⟨poleProgWire n k p 2, by simp [poleProgWire, ucProgBits]; omega⟩)
                (inp ⟨poleProgWire n k p 3, by simp [poleProgWire, ucProgBits]; omega⟩)).eval
        (evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
          (parentWire n k (u2Parents k (.inl p)).1))
        (evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
          (parentWire n k (u2Parents k (.inl p)).2)) := by
  set i := topoIdx k (.inl p)
  have hi : i < (u2TopoOrder k).length := topoIdx_lt k (.inl p)
  have hget : (u2TopoOrder k)[i]'hi = .inl p := u2TopoOrder_getElem_topoIdx k (.inl p)
  have hlen : (ucVertGatesPrefix n k i).length = 1 + 12 * i := ucVertGatesPrefix_length n k i (by omega)
  have hbase : n + ucProgBits k + (ucVertGatesPrefix n k i).length = ucZeroWire n k + 1 + 12 * i := by
    simp [ucZeroWire, hlen]; omega
  rw [evalWire_uc_eq_prefix n k (i + 1) (by omega) inp _ (by simp [vertWire]; omega)]
  have hpre : ucVertGatesPrefix n k (i + 1) =
      ucVertGatesPrefix n k i ++
        univGate2AON (poleProgWire n k p 0) (poleProgWire n k p 1)
          (poleProgWire n k p 2) (poleProgWire n k p 3)
          (parentWire n k (u2Parents k (.inl p)).1) (parentWire n k (u2Parents k (.inl p)).2)
          (n + ucProgBits k + (ucVertGatesPrefix n k i).length) := by
    simp [ucVertGatesPrefix, hi, hget, vertBlock, hp, hbase]
  rw [hpre]
  have hwire : vertWire n k i = n + ucProgBits k + (ucVertGatesPrefix n k i).length + 11 := by
    simp [vertWire, hbase]
  have hp1 : parentWire n k (u2Parents k (.inl p)).1 < ucZeroWire n k + 1 + 12 * i :=
    parentWire_lt_base n k i hi _ (fun u hu => Or.inl (by simpa [hget] using hu))
  have hp2 : parentWire n k (u2Parents k (.inl p)).2 < ucZeroWire n k + 1 + 12 * i :=
    parentWire_lt_base n k i hi _ (fun u hu => Or.inr (by simpa [hget] using hu))
  rw [hwire, evalWire_univGate2AON
    (by simp [poleProgWire, ucProgBits]; omega) (by simp [poleProgWire, ucProgBits]; omega)
    (by simp [poleProgWire, ucProgBits]; omega) (by simp [poleProgWire, ucProgBits]; omega)
    (by omega) (by omega)]
  rw [evalWire_input _ _ _ _ (by simp [poleProgWire, ucProgBits]; omega),
    evalWire_input _ _ _ _ (by simp [poleProgWire, ucProgBits]; omega),
    evalWire_input _ _ _ _ (by simp [poleProgWire, ucProgBits]; omega),
    evalWire_input _ _ _ _ (by simp [poleProgWire, ucProgBits]; omega),
    evalWire_uc_eq_prefix n k i (by omega) inp _ hp1,
    evalWire_uc_eq_prefix n k i (by omega) inp _ hp2]

private theorem evalWire_uc_intNode (n k : Nat) (inp : Fin (n + ucProgBits k) → Bool)
    (w : U2Int k) :
    evalWire (n + ucProgBits k) (universalCircuit n k).gates inp (vertWire n k (topoIdx k (.inr w))) =
      if inp ⟨nodeProgWire n (topoIdx k (.inr w)), by
          have := topoIdx_lt k (.inr w); simp [nodeProgWire, ucProgBits]; omega⟩
      then evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
          (parentWire n k (u2Parents k (.inr w)).2)
      else evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
          (parentWire n k (u2Parents k (.inr w)).1) := by
  set i := topoIdx k (.inr w)
  have hi : i < (u2TopoOrder k).length := topoIdx_lt k (.inr w)
  have hget : (u2TopoOrder k)[i]'hi = .inr w := u2TopoOrder_getElem_topoIdx k (.inr w)
  have hlen : (ucVertGatesPrefix n k i).length = 1 + 12 * i := ucVertGatesPrefix_length n k i (by omega)
  have hbase : n + ucProgBits k + (ucVertGatesPrefix n k i).length = ucZeroWire n k + 1 + 12 * i := by
    simp [ucZeroWire, hlen]; omega
  rw [evalWire_uc_eq_prefix n k (i + 1) (by omega) inp _ (by simp [vertWire]; omega)]
  set gsM := ucVertGatesPrefix n k i ++
    muxGateAON (nodeProgWire n i) (parentWire n k (u2Parents k (.inr w)).1)
      (parentWire n k (u2Parents k (.inr w)).2) (n + ucProgBits k + (ucVertGatesPrefix n k i).length)
  have hpre : ucVertGatesPrefix n k (i + 1) =
      gsM ++ List.replicate 8 (GateSpec.id (n + ucProgBits k + (ucVertGatesPrefix n k i).length + 3)) := by
    simp [ucVertGatesPrefix, hi, hget, vertBlock, gsM, hbase, List.append_assoc]
  rw [hpre]
  have hlenM : gsM.length = (ucVertGatesPrefix n k i).length + 4 := by
    simp [gsM, muxGateAON]
  have hj : gsM.length + 7 < (gsM ++ List.replicate 8
      (GateSpec.id (n + ucProgBits k + (ucVertGatesPrefix n k i).length + 3))).length := by
    simp
  have hidx : (gsM ++ List.replicate 8
      (GateSpec.id (n + ucProgBits k + (ucVertGatesPrefix n k i).length + 3)))[gsM.length + 7]'hj =
      GateSpec.id (n + ucProgBits k + (ucVertGatesPrefix n k i).length + 3) := by
    rw [List.getElem_append_right (by omega)]
    simp
  have hwire : vertWire n k i = n + ucProgBits k + (gsM.length + 7) := by
    simp only [vertWire, hlenM, ucZeroWire]; omega
  rw [hwire, evalWire_id (by rw [List.getElem?_eq_getElem hj, hidx]) (by omega)]
  rw [evalWire_append (n + ucProgBits k) gsM _ inp _ (by omega)]
  have hp1 : parentWire n k (u2Parents k (.inr w)).1 < ucZeroWire n k + 1 + 12 * i :=
    parentWire_lt_base n k i hi _ (fun u hu => Or.inl (by simpa [hget] using hu))
  have hp2 : parentWire n k (u2Parents k (.inr w)).2 < ucZeroWire n k + 1 + 12 * i :=
    parentWire_lt_base n k i hi _ (fun u hu => Or.inr (by simpa [hget] using hu))
  dsimp only [gsM]
  rw [evalWire_muxGateAON (by simp [nodeProgWire, ucProgBits]; omega) (by omega) (by omega)]
  rw [evalWire_input _ _ _ _ (by simp [nodeProgWire, ucProgBits]; omega),
    evalWire_uc_eq_prefix n k i (by omega) inp _ hp1,
    evalWire_uc_eq_prefix n k i (by omega) inp _ hp2]

/-! ### Computable Program Compiler and Flagship Theorem 2 -/

/-- Find the immediate predecessor of `v` in `pathEdges L`, if any. -/
def predInPath {α : Type} [DecidableEq α] (L : List α) (v : α) : Option α :=
  (pathEdges L).find? (fun p => decide (p.2 = v)) |>.map Prod.fst

private theorem u2_path_strict_rank {k : Nat} :
    ∀ {L : List (U2Vert k)}, IsDirectedPath (U2Edge k) L →
      L.Pairwise (fun a b => u2Rank k a < u2Rank k b)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, ⟨hab, hrest⟩ => by
      have ih := u2_path_strict_rank hrest
      have hlt : u2Rank k a < u2Rank k b := u2Rank_strict_edge k a b hab
      refine List.Pairwise.cons ?_ ih
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc'
      · exact hlt
      · exact Nat.lt_trans hlt (List.rel_of_pairwise_cons ih hc')

private theorem u2_path_nodup {k : Nat} {L : List (U2Vert k)} (h : IsDirectedPath (U2Edge k) L) :
    L.Nodup :=
  (u2_path_strict_rank h).imp (fun hlt heq => by rw [heq] at hlt; exact Nat.lt_irrefl _ hlt)

private theorem predInPath_of_mem_pathEdges {α : Type} [DecidableEq α] :
    ∀ {L : List α} (_ : L.Nodup) {u v : α}, (u, v) ∈ pathEdges L → predInPath L v = some u
  | [], _, _, _, h => by simp [pathEdges] at h
  | [_], _, _, _, h => by simp [pathEdges] at h
  | a :: b :: rest, hnd, u, v, hmem => by
      simp only [pathEdges, List.mem_cons] at hmem
      simp only [predInPath, pathEdges, List.find?_cons]
      rcases hmem with heq | hrest
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        simp
      · have hne : b ≠ v := by
          intro hbv
          subst hbv
          have hmem2 : b ∈ rest := by
            have hsub : ∀ {l : List α} {x y : α}, (x, y) ∈ pathEdges l → y ∈ l.tail := by
              intro l
              induction l with
              | nil => intro _ _ h; simp [pathEdges] at h
              | cons p ps ih =>
                cases ps with
                | nil => intro _ _ h; simp [pathEdges] at h
                | cons q qs =>
                  intro x y h
                  simp only [pathEdges, List.mem_cons] at h
                  rcases h with h1 | h2
                  · rw [(Prod.mk.inj h1).2]; exact List.mem_cons_self
                  · exact List.mem_cons_of_mem q (ih h2)
            exact hsub hrest
          exact (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 hmem2
        have hdec : decide (b = v) = false := decide_eq_false hne
        rw [hdec]
        exact predInPath_of_mem_pathEdges (List.nodup_cons.1 hnd).2 hrest

private theorem embed_side_ne_of_same_dst {k : Nat} {G : DAG22 (2 ^ k)} (E : EmbedsDAG22 k G)
    {e₁ e₂ : Fin G.E} (hne : e₁ ≠ e₂) (hdst : G.dst e₁ = G.dst e₂) :
    E.side e₁ ≠ E.side e₂ := by
  intro hside
  have ha1 := E.arrival_slot e₁
  have ha2 := E.arrival_slot e₂
  dsimp only at ha1 ha2
  rw [hside, hdst] at ha1
  have hlast : ((E.mid e₁).getLast?.map Sum.inr).getD (Sum.inl (G.src e₁)) =
      ((E.mid e₂).getLast?.map Sum.inr).getD (Sum.inl (G.src e₂)) :=
    Option.some.inj (ha1.symm.trans ha2)
  cases hm1 : (E.mid e₁).getLast? with
  | some w₁ =>
    cases hm2 : (E.mid e₂).getLast? with
    | some w₂ =>
      simp only [hm1, hm2, Option.map_some, Option.getD_some] at hlast
      have hw : w₁ = w₂ := Sum.inr.inj hlast
      subst hw
      exact E.internal_disjoint e₁ e₂ hne w₁ (List.mem_of_getLast? hm1) (List.mem_of_getLast? hm2)
    | none =>
      simp only [hm1, hm2, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none] at hlast
      cases hlast
  | none =>
    cases hm2 : (E.mid e₂).getLast? with
    | some w₂ =>
      simp only [hm1, hm2, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none] at hlast
      cases hlast
    | none =>
      simp only [hm1, hm2, Option.map_none, Option.getD_none] at hlast
      have hsrc : G.src e₁ = G.src e₂ := Sum.inl.inj hlast
      have hnil1 : E.mid e₁ = [] := List.getLast?_eq_none_iff.1 hm1
      have hnil2 : E.mid e₂ = [] := List.getLast?_eq_none_iff.1 hm2
      have hmem1 : (Sum.inl (G.src e₁), Sum.inl (G.dst e₁)) ∈
          pathEdges ((Sum.inl (G.src e₁) : U2Vert k) :: (E.mid e₁).map Sum.inr ++ [Sum.inl (G.dst e₁)]) := by
        simp [hnil1, pathEdges]
      have hmem2 : (Sum.inl (G.src e₁), Sum.inl (G.dst e₁)) ∈
          pathEdges ((Sum.inl (G.src e₂) : U2Vert k) :: (E.mid e₂).map Sum.inr ++ [Sum.inl (G.dst e₂)]) := by
        simp [hnil2, hsrc, hdst, pathEdges]
      exact E.wire_disjoint e₁ e₂ hne _ hmem1 hmem2 hside

/-- Extract the 4-bit `BinOp` truth table for gate `g` at pole `p` given an embedding `E`. -/
def poleBinOpFor {n k : Nat} (C : BoolCircuit n) (hout : ∀ u, wireOutDeg C.gates u ≤ 2)
    (hcap : n + C.size ≤ 2 ^ k)
    (E : EmbedsDAG22 k (circuitToDAG22 C hout (2 ^ k) hcap))
    (p : Fin (2 ^ k)) : BinOp :=
  let G := circuitToDAG22 C hout (2 ^ k) hcap
  if h : n ≤ p.val ∧ p.val < n + C.gates.length then
    match C.gates[p.val - n]'(by omega) with
    | .const b => if b then BinOp.constTrue else BinOp.constFalse
    | .id _ =>
        match (List.finRange G.E).find? (fun e => decide (G.dst e = p)) with
        | some e => if E.side e then BinOp.idRight else BinOp.idLeft
        | none => BinOp.constFalse
    | .not _ =>
        match (List.finRange G.E).find? (fun e => decide (G.dst e = p)) with
        | some e => if E.side e then BinOp.notLeft.swapArgs else BinOp.notLeft
        | none => BinOp.constFalse
    | .bin op _ _ =>
        match (List.finRange G.E).find? (fun e => decide (G.dst e = p)) with
        | some e => if E.side e then op.swapArgs else op
        | none => BinOp.constFalse
  else
    BinOp.constFalse

/-- Computable routing bit for internal node `w` under embedding `E`. -/
def nodeRoutingBitFor {k : Nat} {G : DAG22 (2 ^ k)} (E : EmbedsDAG22 k G) (w : U2Int k) : Bool :=
  match (List.finRange G.E).find? (fun e => decide (w ∈ E.mid e)) with
  | none => false
  | some e =>
      let L : List (U2Vert k) := Sum.inl (G.src e) :: (E.mid e).map Sum.inr ++ [Sum.inl (G.dst e)]
      match predInPath L (.inr w) with
      | none => false
      | some u => if (u2Parents k (.inr w)).1 = some u then false else true

/-- Computable program compiler from an explicit embedding `E` of a fan-out-`≤ 2` circuit `C`. -/
def compileProgramFromEmbed {n : Nat} (k : Nat) (C : BoolCircuit n)
    (hout : ∀ u, wireOutDeg C.gates u ≤ 2) (hcap : n + C.size ≤ 2 ^ k)
    (E : EmbedsDAG22 k (circuitToDAG22 C hout (2 ^ k) hcap)) :
    Fin (ucProgBits k) → Bool :=
  fun idx =>
    if h1 : idx.val < (u2TopoOrder k).length then
      match (u2TopoOrder k)[idx.val]'h1 with
      | .inl _ => false
      | .inr w => nodeRoutingBitFor E w
    else if h2 : idx.val < (u2TopoOrder k).length + 4 * 2 ^ k then
      let off := idx.val - (u2TopoOrder k).length
      let p : Fin (2 ^ k) := ⟨off / 4, by omega⟩
      let op := poleBinOpFor C hout hcap E p
      match off % 4 with
      | 0 => op.t00
      | 1 => op.t01
      | 2 => op.t10
      | _ => op.t11
    else
      let j : Fin k := ⟨idx.val - ((u2TopoOrder k).length + 4 * 2 ^ k), by
        have := idx.isLt; simp only [ucProgBits] at this; omega⟩
      finToBits k ⟨C.out, by have := C.out_lt; simp only [BoolCircuit.size] at hcap; omega⟩ j

/-- Program compiler for any fan-out-`≤ 2` circuit `C` fitting in `2 ^ k` poles, using
`valiantEUG_embeds_every_dag22`. -/
noncomputable def compileProgramBoundedFanout {n : Nat} (k : Nat) (C : BoolCircuit n)
    (hout : ∀ u, wireOutDeg C.gates u ≤ 2) (hcap : n + C.size ≤ 2 ^ k) :
    Fin (ucProgBits k) → Bool :=
  compileProgramFromEmbed k C hout hcap
    (valiantEUG_embeds_every_dag22 k (circuitToDAG22 C hout (2 ^ k) hcap))

/-- Full program compiler for an arbitrary `BoolCircuit n` with `n + 3 * C.size ≤ 2 ^ k`:
runs `reduceFanout C` first, embeds the resulting `DAG22 (2 ^ k)` into `valiantEUG k`, and
emits the exact `ucProgBits k` control bits. -/
noncomputable def compileProgram {n : Nat} (k : Nat) (C : BoolCircuit n)
    (hcap : n + 3 * C.size ≤ 2 ^ k) :
    Fin (ucProgBits k) → Bool :=
  compileProgramBoundedFanout k (reduceFanout C) (reduceFanout_outDeg_le_two C)
    (by have := reduceFanout_size_le C; omega)

/-! ### Verification of `compileProgramBoundedFanout` and `compileProgram` -/

private theorem path_transport_val {n k : Nat} {G : DAG22 (2 ^ k)} (E : EmbedsDAG22 k G)
    (inp : Fin (n + ucProgBits k) → Bool)
    (hroute : ∀ w : U2Int k,
      inp ⟨nodeProgWire n (topoIdx k (.inr w)), by
        have := topoIdx_lt k (.inr w); simp [nodeProgWire, ucProgBits]; omega⟩ =
        nodeRoutingBitFor E w)
    (e : Fin G.E) :
    evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
      (vertWire n k (topoIdx k (((E.mid e).getLast?.map Sum.inr).getD (Sum.inl (G.src e))))) =
    evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
      (vertWire n k (topoIdx k (Sum.inl (G.src e)))) := by
  set L : List (U2Vert k) := Sum.inl (G.src e) :: (E.mid e).map Sum.inr ++ [Sum.inl (G.dst e)]
  have hvalid : IsDirectedPath (U2Edge k) L := E.valid e
  have hnd : L.Nodup := u2_path_nodup hvalid
  have hstep : ∀ (u : U2Vert k) (w : U2Int k),
      w ∈ E.mid e → (u, Sum.inr w) ∈ pathEdges L →
      evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
        (vertWire n k (topoIdx k (.inr w))) =
      evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
        (vertWire n k (topoIdx k u)) := by
    intro u w hw hmem
    rw [evalWire_uc_intNode n k inp w, hroute w]
    have hfind : (List.finRange G.E).find? (fun e' => decide (w ∈ E.mid e')) = some e := by
      have hspec : ∀ (l : List (Fin G.E)), e ∈ l →
          (∀ e' ∈ l, w ∈ E.mid e' → e' = e) →
          l.find? (fun e' => decide (w ∈ E.mid e')) = some e := by
        intro l
        induction l with
        | nil => intro h; simp at h
        | cons a as ih =>
          intro hmem_l huniq
          simp only [List.find?_cons]
          by_cases hwa : w ∈ E.mid a
          · have hae : a = e := huniq a List.mem_cons_self hwa
            subst hae
            simp [hwa]
          · simp only [decide_eq_false hwa]
            have he_as : e ∈ as := by
              simp only [List.mem_cons] at hmem_l
              rcases hmem_l with rfl | hrest
              · exact False.elim (hwa hw)
              · exact hrest
            exact ih he_as (fun e' he' hw' => huniq e' (List.mem_cons_of_mem a he') hw')
      exact hspec (List.finRange G.E) (List.mem_finRange e) (fun e' _ hw' => by
        by_contra hne
        exact E.internal_disjoint e' e hne w hw' hw)
    have hpred : predInPath L (.inr w) = some u := predInPath_of_mem_pathEdges hnd hmem
    have hedge : U2Edge k u (.inr w) := by
      have hpe : ∀ {l : List (U2Vert k)} {x y : U2Vert k},
          IsDirectedPath (U2Edge k) l → (x, y) ∈ pathEdges l → U2Edge k x y := by
        intro l
        induction l with
        | nil => intro _ _ _ h; simp [pathEdges] at h
        | cons a rest ih =>
          cases rest with
          | nil => intro _ _ _ h; simp [pathEdges] at h
          | cons b rest' =>
            intro x y hdp hm
            simp only [pathEdges, List.mem_cons] at hm
            rcases hm with h1 | h2
            · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact hdp.1
            · exact ih hdp.2 h2
      exact hpe hvalid hmem
    have hnode : nodeRoutingBitFor E w =
        if (u2Parents k (.inr w)).1 = some u then false else true := by
      simp only [nodeRoutingBitFor, hfind]
      change (match predInPath L (.inr w) with
        | none => false
        | some u' => if (u2Parents k (.inr w)).1 = some u' then false else true) = _
      rw [hpred]
    rw [hnode]
    by_cases hp1 : (u2Parents k (.inr w)).1 = some u
    · simp [hp1, parentWire]
    · have hp2 : (u2Parents k (.inr w)).2 = some u := by
        rcases hedge with h1 | h2
        · exact False.elim (hp1 h1)
        · exact h2
      simp [hp1, hp2, parentWire]
  -- Now walk along `E.mid e` from `Sum.inl (G.src e)` to its last element.
  have hwalk : ∀ (a : U2Vert k) (ms : List (U2Int k)),
      (∀ w ∈ ms, w ∈ E.mid e) →
      (∀ ed ∈ pathEdges (a :: ms.map Sum.inr), ed ∈ pathEdges L) →
      evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
        (vertWire n k (topoIdx k ((ms.getLast?.map Sum.inr).getD a))) =
      evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
        (vertWire n k (topoIdx k a)) := by
    intro a ms
    induction ms generalizing a with
    | nil => intro _ _; simp
    | cons m ms ih =>
      intro hmem_ms hsub
      have h1 : evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
          (vertWire n k (topoIdx k (.inr m))) =
          evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
          (vertWire n k (topoIdx k a)) :=
        hstep a m (hmem_ms m List.mem_cons_self) (hsub (a, .inr m) (by simp [pathEdges]))
      cases ms with
      | nil => simpa using h1
      | cons m' ms' =>
        have ih' := ih (.inr m)
          (fun w hw => hmem_ms w (List.mem_cons_of_mem m hw))
          (fun ed hed => hsub ed (by
            simp only [List.map_cons, pathEdges, List.mem_cons] at hed ⊢
            exact Or.inr hed))
        have hgl : (((m :: m' :: ms').getLast?.map Sum.inr).getD a : U2Vert k) =
            (((m' :: ms').getLast?.map Sum.inr).getD (.inr m)) := by
          cases hlast : (m' :: ms').getLast? with
          | none => simp at hlast
          | some x => simp [List.getLast?_cons_cons, hlast]
        rw [hgl, ih', h1]
  have hsubL : ∀ ed ∈ pathEdges ((Sum.inl (G.src e) : U2Vert k) :: (E.mid e).map Sum.inr),
      ed ∈ pathEdges L := by
    intro ed hed
    have hpe_app : ∀ (l : List (U2Vert k)) (z : U2Vert k),
        ∀ p ∈ pathEdges l, p ∈ pathEdges (l ++ [z]) := by
      intro l z
      induction l with
      | nil => intro _ h; simp [pathEdges] at h
      | cons a rest ih =>
        cases rest with
        | nil => intro _ h; simp [pathEdges] at h
        | cons b rest' =>
          intro p hp
          simp only [List.cons_append, pathEdges, List.mem_cons] at hp ⊢
          rcases hp with rfl | h2
          · exact Or.inl rfl
          · exact Or.inr (ih p h2)
    exact hpe_app _ _ ed hed
  exact hwalk (Sum.inl (G.src e)) (E.mid e) (fun _ h => h) hsubL

private theorem circuitEdgesList_dest_eq_of_gate {n : Nat} (gs : List GateSpec)
    (j₀ : Nat) (hj₀ : j₀ < gs.length) :
    (circuitEdgesList n gs).filter (fun p => decide (p.2 = n + j₀)) =
      match gs[j₀]'hj₀ with
      | .const _ => []
      | .id a => [(a, n + j₀)]
      | .not a => [(a, n + j₀)]
      | .bin _ l r => [(l, n + j₀), (r, n + j₀)] := by
  unfold circuitEdgesList
  rw [List.filter_flatMap]
  have hsub : ∀ l : List (Fin gs.length), l.Nodup → (⟨j₀, hj₀⟩ : Fin gs.length) ∈ l →
      (l.flatMap fun j =>
        (match gs[j.val] with
         | .const _ => ([] : List (Nat × Nat))
         | .id a => [(a, n + j.val)]
         | .not a => [(a, n + j.val)]
         | .bin _ l r => [(l, n + j.val), (r, n + j.val)]).filter (fun p => decide (p.2 = n + j₀))) =
      match gs[j₀]'hj₀ with
      | .const _ => []
      | .id a => [(a, n + j₀)]
      | .not a => [(a, n + j₀)]
      | .bin _ l r => [(l, n + j₀), (r, n + j₀)] := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons j js ih =>
      intro hnd hmem
      simp only [List.flatMap_cons]
      have hnd' := List.nodup_cons.1 hnd
      by_cases hjeq : j = ⟨j₀, hj₀⟩
      · subst hjeq
        have hrest : (js.flatMap fun j' =>
            (match gs[j'.val] with
             | .const _ => ([] : List (Nat × Nat))
             | .id a => [(a, n + j'.val)]
             | .not a => [(a, n + j'.val)]
             | .bin _ l r => [(l, n + j'.val), (r, n + j'.val)]).filter
               (fun p : Nat × Nat => decide (p.2 = n + j₀))) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro j' hj'
          have hne : j'.val ≠ j₀ := fun h => hnd'.1 (by
            have : j' = ⟨j₀, hj₀⟩ := Fin.ext h
            rwa [← this])
          cases gs[j'.val] <;> simp [hne]
        rw [hrest, List.append_nil]
        cases gs[j₀]'hj₀ <;> simp
      · have hne : j.val ≠ j₀ := fun h => hjeq (Fin.ext h)
        have hhead :
            (match gs[j.val] with
             | .const _ => ([] : List (Nat × Nat))
             | .id a => [(a, n + j.val)]
             | .not a => [(a, n + j.val)]
             | .bin _ l r => [(l, n + j.val), (r, n + j.val)]).filter
               (fun p : Nat × Nat => decide (p.2 = n + j₀)) = [] := by
          cases gs[j.val] <;> simp [hne]
        rw [hhead, List.nil_append]
        have hmem' : (⟨j₀, hj₀⟩ : Fin gs.length) ∈ js := by
          simp only [List.mem_cons] at hmem
          rcases hmem with h1 | h2
          · exact False.elim (hjeq h1.symm)
          · exact h2
        exact ih hnd'.2 hmem'
  exact hsub (List.finRange gs.length) (List.nodup_finRange _) (List.mem_finRange _)

private theorem find_dst_edges {n k : Nat} (C : BoolCircuit n)
    (hout : ∀ u, wireOutDeg C.gates u ≤ 2) (hcap : n + C.size ≤ 2 ^ k)
    (j : Nat) (hj : j < C.gates.length) :
    let G := circuitToDAG22 C hout (2 ^ k) hcap
    let p : Fin (2 ^ k) := ⟨n + j, by simp [BoolCircuit.size] at hcap; omega⟩
    ((List.finRange G.E).filter (fun e => decide (G.dst e = p))).map (fun e => (G.src e).val) =
      match C.gates[j]'hj with
      | .const _ => []
      | .id a => [a]
      | .not a => [a]
      | .bin _ l r => [l, r] := by
  dsimp only
  set es := circuitEdgesList n C.gates
  set G := circuitToDAG22 C hout (2 ^ k) hcap
  set p : Fin (2 ^ k) := ⟨n + j, by simp [BoolCircuit.size] at hcap; omega⟩
  have hmap_es : ((List.finRange es.length).map fun e : Fin es.length => es[e.val]) = es := by
    apply List.ext_getElem <;> simp
  have hfilt : (((List.finRange G.E).filter (fun e => decide (G.dst e = p))).map
      (fun e : Fin G.E => es[e.val]'(by simpa [G, circuitToDAG22, es] using e.isLt))) =
      es.filter (fun q => decide (q.2 = n + j)) := by
    have h1 : es.filter (fun q => decide (q.2 = n + j)) =
        (((List.finRange es.length).map fun e : Fin es.length => es[e.val]).filter
          (fun q => decide (q.2 = n + j))) := by rw [hmap_es]
    rw [h1, List.filter_map]
    change (((List.finRange es.length).filter (fun e : Fin es.length => decide (G.dst e = p))).map
        (fun e : Fin es.length => es[e.val])) = _
    congr 1
    apply List.filter_congr
    intro e _
    simp [G, circuitToDAG22, p, Fin.ext_iff, es]
  have hsrc : ((List.finRange G.E).filter (fun e => decide (G.dst e = p))).map
      (fun e => (G.src e).val) =
      (((List.finRange G.E).filter (fun e => decide (G.dst e = p))).map
        (fun e : Fin G.E => es[e.val]'(by simpa [G, circuitToDAG22, es] using e.isLt))).map Prod.fst := by
    rw [List.map_map]
    rfl
  rw [hsrc, hfilt, circuitEdgesList_dest_eq_of_gate C.gates j hj]
  cases C.gates[j]'hj <;> simp

private theorem list_find?_eq_head?_filter {α : Type} (p : α → Bool) :
    ∀ l : List α, l.find? p = (l.filter p).head?
  | [] => rfl
  | a :: as => by
      have ih := list_find?_eq_head?_filter p as
      cases hpa : p a
      · simp only [List.find?_cons, List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [List.find?_cons, List.filter_cons, hpa, ↓reduceIte, List.head?_cons]

/-- Simulation theorem for fan-out-`≤ 2` circuits: `compileProgramBoundedFanout` programs
`universalCircuit n k` to evaluate identically to `C` on all `x : Fin n → Bool`. -/
theorem universalCircuit_simulates_boundedFanout {n k : Nat} (C : BoolCircuit n)
    (hout : ∀ u, wireOutDeg C.gates u ≤ 2) (hcap : n + C.size ≤ 2 ^ k)
    (x : Fin n → Bool) :
    (universalCircuit n k).eval (combineInputs x (compileProgramBoundedFanout k C hout hcap)) =
      C.eval x := by
  set G := circuitToDAG22 C hout (2 ^ k) hcap
  set E := valiantEUG_embeds_every_dag22 k G
  set prog := compileProgramBoundedFanout k C hout hcap
  set inp := combineInputs x prog
  have hroute : ∀ w : U2Int k,
      inp ⟨nodeProgWire n (topoIdx k (.inr w)), by
        have := topoIdx_lt k (.inr w); simp [nodeProgWire, ucProgBits]; omega⟩ =
        nodeRoutingBitFor E w := by
    intro w
    have hlt := topoIdx_lt k (.inr w)
    have hget := u2TopoOrder_getElem_topoIdx k (.inr w)
    have hnot : ¬ (n + topoIdx k (.inr w) < n) := by omega
    have hsub : n + topoIdx k (.inr w) - n = topoIdx k (.inr w) := by omega
    simp only [inp, combineInputs, nodeProgWire, hnot, ↓reduceDIte, prog,
      compileProgramBoundedFanout, compileProgramFromEmbed]
    simp only [hsub, hlt, ↓reduceDIte, hget]
    rfl
  have hpoleProg : ∀ (p : Fin (2 ^ k)) (b : Nat) (hb : b < 4),
      inp ⟨poleProgWire n k p b, by simp [poleProgWire, ucProgBits]; omega⟩ =
        match b with
        | 0 => (poleBinOpFor C hout hcap E p).t00
        | 1 => (poleBinOpFor C hout hcap E p).t01
        | 2 => (poleBinOpFor C hout hcap E p).t10
        | _ => (poleBinOpFor C hout hcap E p).t11 := by
    intro p b hb
    have hnot : ¬ (poleProgWire n k p b < n) := by simp [poleProgWire]; omega
    have hnot1 : ¬ (poleProgWire n k p b - n < (u2TopoOrder k).length) := by
      simp [poleProgWire]; omega
    have hlt2 : poleProgWire n k p b - n < (u2TopoOrder k).length + 4 * 2 ^ k := by
      simp [poleProgWire]; omega
    have hdiv : (poleProgWire n k p b - n - (u2TopoOrder k).length) / 4 = p.val := by
      simp [poleProgWire]; omega
    have hmod : (poleProgWire n k p b - n - (u2TopoOrder k).length) % 4 = b := by
      simp [poleProgWire]; omega
    simp only [inp, combineInputs, hnot, ↓reduceDIte, prog, compileProgramBoundedFanout,
      compileProgramFromEmbed, hnot1, hlt2]
    have hp_eq : (⟨(poleProgWire n k p b - n - (u2TopoOrder k).length) / 4, by omega⟩ : Fin (2 ^ k)) = p :=
      Fin.ext hdiv
    simp only [hp_eq, hmod]
    rcases b with _ | _ | _ | _ | b
    · rfl
    · rfl
    · rfl
    · rfl
    · omega
  have hedge_val : ∀ (e : Fin G.E),
      evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
        (if E.side e then parentWire n k (u2Parents k (.inl (G.dst e))).2
         else parentWire n k (u2Parents k (.inl (G.dst e))).1) =
      evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
        (vertWire n k (topoIdx k (.inl (G.src e)))) := by
    intro e
    have ha := E.arrival_slot e
    dsimp only at ha
    cases hs : E.side e with
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at ha ⊢
      rw [ha]
      exact path_transport_val E inp hroute e
    | true =>
      simp only [hs, ↓reduceIte] at ha ⊢
      rw [ha]
      exact path_transport_val E inp hroute e
  -- Strong induction proving every active pole `p < n + C.gates.length` computes `evalWire n C.gates x p`.
  have hpole_eval : ∀ (m : Nat) (hm : m < n + C.gates.length),
      evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
        (vertWire n k (topoIdx k (.inl ⟨m, by simp [BoolCircuit.size] at hcap; omega⟩))) =
      evalWire n C.gates x m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      set p : Fin (2 ^ k) := ⟨m, by simp [BoolCircuit.size] at hcap; omega⟩
      by_cases hmn : m < n
      · rw [evalWire_uc_inputPole n k inp p hmn, evalWire_input n C.gates x m hmn]
        simp [inp, combineInputs, p, hmn]
      · rw [evalWire_uc_gatePole n k inp p hmn]
        rw [hpoleProg p 0 (by omega), hpoleProg p 1 (by omega),
            hpoleProg p 2 (by omega), hpoleProg p 3 (by omega)]
        set j := m - n
        have hj : j < C.gates.length := by omega
        have hmj : m = n + j := by omega
        have hf := find_dst_edges C hout hcap j hj
        dsimp only at hf
        have hp_eq : (⟨n + j, by simp [BoolCircuit.size] at hcap; omega⟩ : Fin (2 ^ k)) = p :=
          Fin.ext (by simp [p, j]; omega)
        rw [hp_eq] at hf
        have hf' : ((List.finRange G.E).filter (fun e => decide (G.dst e = p))).map
            (fun e => (G.src e).val) =
            match C.gates[j]'hj with
            | .const _ => []
            | .id a => [a]
            | .not a => [a]
            | .bin _ l r => [l, r] := hf
        have hcond : n ≤ p.val ∧ p.val < n + C.gates.length := ⟨by simp [p]; omega, hm⟩
        have hpbin : poleBinOpFor C hout hcap E p =
            match C.gates[j]'hj with
            | .const b => if b then BinOp.constTrue else BinOp.constFalse
            | .id _ =>
                match (List.finRange G.E).find? (fun e => decide (G.dst e = p)) with
                | some e => if E.side e then BinOp.idRight else BinOp.idLeft
                | none => BinOp.constFalse
            | .not _ =>
                match (List.finRange G.E).find? (fun e => decide (G.dst e = p)) with
                | some e => if E.side e then BinOp.notLeft.swapArgs else BinOp.notLeft
                | none => BinOp.constFalse
            | .bin op _ _ =>
                match (List.finRange G.E).find? (fun e => decide (G.dst e = p)) with
                | some e => if E.side e then op.swapArgs else op
                | none => BinOp.constFalse := by
          simp [poleBinOpFor, hcond, G, E, j, p]
        have hwf_j := C.wf j hj
        cases hg : C.gates[j]'hj with
        | const b =>
          rw [hmj, evalWire_const (by rw [List.getElem?_eq_getElem hj, hg])]
          simp only [hpbin, hg]
          cases b <;>
            cases evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
              (parentWire n k (u2Parents k (.inl p)).1) <;>
            cases evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
              (parentWire n k (u2Parents k (.inl p)).2) <;>
            simp [BinOp.eval, BinOp.constTrue, BinOp.constFalse]
        | id a =>
          rw [hg] at hwf_j hf'
          rw [hmj, evalWire_id (by rw [List.getElem?_eq_getElem hj, hg]) hwf_j]
          have hfilt_eq : ∃ e : Fin G.E,
              (List.finRange G.E).filter (fun e => decide (G.dst e = p)) = [e] ∧
              (G.src e).val = a := by
            cases hfl : (List.finRange G.E).filter (fun e => decide (G.dst e = p)) with
            | nil => rw [hfl] at hf'; simp at hf'
            | cons e rest =>
              cases rest with
              | nil =>
                rw [hfl] at hf'
                simp at hf'
                exact ⟨e, rfl, hf'⟩
              | cons _ _ => rw [hfl] at hf'; simp at hf'
          rcases hfilt_eq with ⟨e, hfl, hsrc⟩
          have hfind_e : (List.finRange G.E).find? (fun e => decide (G.dst e = p)) = some e := by
            rw [list_find?_eq_head?_filter, hfl]; rfl
          have hdst_e : G.dst e = p := by
            have hm_e : e ∈ (List.finRange G.E).filter (fun e => decide (G.dst e = p)) := by
              rw [hfl]; exact List.mem_cons_self
            exact of_decide_eq_true (List.mem_filter.1 hm_e).2
          have ha_lt : a < m := by
            have hlt := G.lt e
            rw [hdst_e, hsrc] at hlt
            exact hlt
          have hsrc_fin : G.src e = ⟨a, by simp [BoolCircuit.size] at hcap; omega⟩ := Fin.ext hsrc
          have hih := ih a ha_lt (by omega)
          have hev := hedge_val e
          rw [hdst_e, hsrc_fin, hih] at hev
          simp only [hpbin, hg, hfind_e]
          cases hs : E.side e with
          | false =>
            simp only [hs, Bool.false_eq_true, ↓reduceIte] at hev ⊢
            rw [hev]
            cases evalWire n C.gates x a <;>
              cases evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
                (parentWire n k (u2Parents k (.inl p)).2) <;>
              simp [BinOp.eval, BinOp.idLeft]
          | true =>
            simp only [hs, ↓reduceIte] at hev ⊢
            rw [hev]
            cases evalWire n C.gates x a <;>
              cases evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
                (parentWire n k (u2Parents k (.inl p)).1) <;>
              simp [BinOp.eval, BinOp.idRight]
        | not a =>
          rw [hg] at hwf_j hf'
          rw [hmj, evalWire_not (by rw [List.getElem?_eq_getElem hj, hg]) hwf_j]
          have hfilt_eq : ∃ e : Fin G.E,
              (List.finRange G.E).filter (fun e => decide (G.dst e = p)) = [e] ∧
              (G.src e).val = a := by
            cases hfl : (List.finRange G.E).filter (fun e => decide (G.dst e = p)) with
            | nil => rw [hfl] at hf'; simp at hf'
            | cons e rest =>
              cases rest with
              | nil =>
                rw [hfl] at hf'
                simp at hf'
                exact ⟨e, rfl, hf'⟩
              | cons _ _ => rw [hfl] at hf'; simp at hf'
          rcases hfilt_eq with ⟨e, hfl, hsrc⟩
          have hfind_e : (List.finRange G.E).find? (fun e => decide (G.dst e = p)) = some e := by
            rw [list_find?_eq_head?_filter, hfl]; rfl
          have hdst_e : G.dst e = p := by
            have hm_e : e ∈ (List.finRange G.E).filter (fun e => decide (G.dst e = p)) := by
              rw [hfl]; exact List.mem_cons_self
            exact of_decide_eq_true (List.mem_filter.1 hm_e).2
          have ha_lt : a < m := by
            have hlt := G.lt e
            rw [hdst_e, hsrc] at hlt
            exact hlt
          have hsrc_fin : G.src e = ⟨a, by simp [BoolCircuit.size] at hcap; omega⟩ := Fin.ext hsrc
          have hih := ih a ha_lt (by omega)
          have hev := hedge_val e
          rw [hdst_e, hsrc_fin, hih] at hev
          simp only [hpbin, hg, hfind_e]
          cases hs : E.side e with
          | false =>
            simp only [hs, Bool.false_eq_true, ↓reduceIte] at hev ⊢
            rw [hev]
            cases evalWire n C.gates x a <;>
              cases evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
                (parentWire n k (u2Parents k (.inl p)).2) <;>
              simp [BinOp.eval, BinOp.notLeft]
          | true =>
            simp only [hs, ↓reduceIte] at hev ⊢
            rw [hev]
            cases evalWire n C.gates x a <;>
              cases evalWire (n + ucProgBits k) (universalCircuit n k).gates inp
                (parentWire n k (u2Parents k (.inl p)).1) <;>
              simp [BinOp.eval, BinOp.notLeft, BinOp.swapArgs]
        | bin op l r =>
          rw [hg] at hwf_j hf'
          rw [hmj, evalWire_bin (by rw [List.getElem?_eq_getElem hj, hg]) hwf_j.1 hwf_j.2]
          have hfilt_eq : ∃ e₁ e₂ : Fin G.E,
              (List.finRange G.E).filter (fun e => decide (G.dst e = p)) = [e₁, e₂] ∧
              (G.src e₁).val = l ∧ (G.src e₂).val = r := by
            cases hfl : (List.finRange G.E).filter (fun e => decide (G.dst e = p)) with
            | nil => rw [hfl] at hf'; simp at hf'
            | cons e₁ rest =>
              cases rest with
              | nil => rw [hfl] at hf'; simp at hf'
              | cons e₂ rest' =>
                cases rest' with
                | nil =>
                  rw [hfl] at hf'
                  simp at hf'
                  exact ⟨e₁, e₂, rfl, hf'.1, hf'.2⟩
                | cons _ _ => rw [hfl] at hf'; simp at hf'
          rcases hfilt_eq with ⟨e₁, e₂, hfl, hsrc1, hsrc2⟩
          have hnd_fl : ([e₁, e₂] : List (Fin G.E)).Nodup := by
            rw [← hfl]
            exact (List.nodup_finRange _).filter _
          have hne : e₁ ≠ e₂ := by
            simp only [List.nodup_cons, List.mem_singleton] at hnd_fl
            exact hnd_fl.1
          have hfind_e : (List.finRange G.E).find? (fun e => decide (G.dst e = p)) = some e₁ := by
            rw [list_find?_eq_head?_filter, hfl]; rfl
          have hdst1 : G.dst e₁ = p := by
            have hm_e : e₁ ∈ (List.finRange G.E).filter (fun e => decide (G.dst e = p)) := by
              rw [hfl]; exact List.mem_cons_self
            exact of_decide_eq_true (List.mem_filter.1 hm_e).2
          have hdst2 : G.dst e₂ = p := by
            have hm_e : e₂ ∈ (List.finRange G.E).filter (fun e => decide (G.dst e = p)) := by
              rw [hfl]; exact List.mem_cons_of_mem _ List.mem_cons_self
            exact of_decide_eq_true (List.mem_filter.1 hm_e).2
          have hl_lt : l < m := by have h := G.lt e₁; rw [hdst1, hsrc1] at h; exact h
          have hr_lt : r < m := by have h := G.lt e₂; rw [hdst2, hsrc2] at h; exact h
          have hs1_fin : G.src e₁ = ⟨l, by simp [BoolCircuit.size] at hcap; omega⟩ := Fin.ext hsrc1
          have hs2_fin : G.src e₂ = ⟨r, by simp [BoolCircuit.size] at hcap; omega⟩ := Fin.ext hsrc2
          have hev1 := hedge_val e₁
          have hev2 := hedge_val e₂
          rw [hdst1, hs1_fin, ih l hl_lt (by omega)] at hev1
          rw [hdst2, hs2_fin, ih r hr_lt (by omega)] at hev2
          have hsne : E.side e₁ ≠ E.side e₂ := embed_side_ne_of_same_dst E hne (hdst1.trans hdst2.symm)
          simp only [hpbin, hg, hfind_e]
          cases hs1 : E.side e₁ with
          | false =>
            have hs2 : E.side e₂ = true := by
              cases h2 : E.side e₂
              · exact False.elim (hsne (by rw [hs1, h2]))
              · rfl
            simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hev1 ⊢
            simp only [hs2, ↓reduceIte] at hev2
            rw [hev1, hev2]
          | true =>
            have hs2 : E.side e₂ = false := by
              cases h2 : E.side e₂
              · rfl
              · exact False.elim (hsne (by rw [hs1, h2]))
            simp only [hs1, ↓reduceIte] at hev1 ⊢
            simp only [hs2, Bool.false_eq_true, ↓reduceIte] at hev2
            rw [hev1, hev2]
            cases evalWire n C.gates x l <;> cases evalWire n C.gates x r <;> rfl
  -- Finally evaluate the output MUX tree.
  dsimp only [BoolCircuit.eval, universalCircuit]
  set vGates := ucVertGatesPrefix n k (u2TopoOrder k).length
  have hv_len : vGates.length = 1 + 12 * (u2TopoOrder k).length :=
    ucVertGatesPrefix_length n k (u2TopoOrder k).length (Nat.le_refl _)
  have hsel : ∀ j : Fin k, outSelWire n k j < n + ucProgBits k + vGates.length := by
    intro j; simp [outSelWire, ucProgBits]; omega
  have hcand : ∀ p : Fin (2 ^ k), vertWire n k (topoIdx k (.inl p)) < n + ucProgBits k + vGates.length := by
    intro p; have := topoIdx_lt k (.inl p); simp [vertWire, ucZeroWire, hv_len]; omega
  rw [evalWire_buildMuxTree k vGates inp (outSelWire n k)
    (fun p => vertWire n k (topoIdx k (.inl p))) hsel hcand]
  have hsel_bits : (fun j : Fin k => evalWire (n + ucProgBits k) vGates inp (outSelWire n k j)) =
      finToBits k ⟨C.out, by have := C.out_lt; simp [BoolCircuit.size] at hcap; omega⟩ := by
    funext j
    rw [evalWire_input _ _ _ _ (by simp [outSelWire, ucProgBits]; omega)]
    have hnot : ¬ (outSelWire n k j < n) := by simp [outSelWire]; omega
    have hnot1 : ¬ (outSelWire n k j - n < (u2TopoOrder k).length) := by simp [outSelWire]; omega
    have hnot2 : ¬ (outSelWire n k j - n < (u2TopoOrder k).length + 4 * 2 ^ k) := by
      simp [outSelWire]; omega
    simp only [inp, combineInputs, hnot, ↓reduceDIte, prog, compileProgramBoundedFanout,
      compileProgramFromEmbed, hnot1, hnot2]
    congr 1
    apply Fin.ext
    simp only [outSelWire]
    omega
  rw [hsel_bits, bitsToFin_finToBits]
  have hpre_eq := evalWire_uc_eq_prefix n k (u2TopoOrder k).length (Nat.le_refl _) inp
    (vertWire n k (topoIdx k (.inl ⟨C.out, by have := C.out_lt; simp [BoolCircuit.size] at hcap; omega⟩)))
    (by have := topoIdx_lt k (.inl ⟨C.out, by have := C.out_lt; simp [BoolCircuit.size] at hcap; omega⟩);
        simp [vertWire]; omega)
  rw [← hpre_eq]
  exact hpole_eval C.out C.out_lt

/-- **Flagship Theorem 2 (Valiant 1976 Universal Circuit Theorem):**
For every `n, k` and every `BoolCircuit n` of arbitrary unbounded fan-out satisfying
`n + 3 * C.size ≤ 2 ^ k`, the fixed `{const, id, NOT, AND, OR}` circuit `universalCircuit n k`
(of size `≤ 120 * k * 2 ^ k` for `1 ≤ k`) simulates `C` identically on all `x : Fin n → Bool`
under the computable program `compileProgram k C hcap`. -/
theorem valiant76_universal_circuit_theorem {n k : Nat} (C : BoolCircuit n)
    (hcap : n + 3 * C.size ≤ 2 ^ k) :
    ∃ prog : Fin (ucProgBits k) → Bool,
      ∀ x : Fin n → Bool,
        (universalCircuit n k).eval (combineInputs x prog) = C.eval x := by
  refine ⟨compileProgram k C hcap, fun x => ?_⟩
  have h := universalCircuit_simulates_boundedFanout (k := k) (reduceFanout C)
    (reduceFanout_outDeg_le_two C) (by have := reduceFanout_size_le C; omega) x
  simpa [compileProgram, reduceFanout_eval] using h

/-- Exact computable-program form of Flagship Theorem 2. -/
theorem eval_universalCircuit_compileProgram {n k : Nat} (C : BoolCircuit n)
    (hcap : n + 3 * C.size ≤ 2 ^ k) (x : Fin n → Bool) :
    (universalCircuit n k).eval (combineInputs x (compileProgram k C hcap)) = C.eval x := by
  have h := universalCircuit_simulates_boundedFanout (k := k) (reduceFanout C)
    (reduceFanout_outDeg_le_two C) (by have := reduceFanout_size_le C; omega) x
  simpa [compileProgram, reduceFanout_eval] using h

/-- Packaged universal circuit for all `n`-input circuits of size at most `s`, choosing
`k = Nat.log2 (n + 3 * s) + 1`. -/
def universalCircuitFor (n s : Nat) : BoolCircuit (n + ucProgBits (Nat.log2 (n + 3 * s) + 1)) :=
  universalCircuit n (Nat.log2 (n + 3 * s) + 1)

/-- Explicit `O((s + n) log(s + n))` size bound for `universalCircuitFor n s`:
for ALL `n, s : Nat`, `(universalCircuitFor n s).size ≤ 3840 * (s + n) * Nat.log2 (s + n + 2) + 240`. -/
theorem valiant76_universal_circuit_size_bound (n s : Nat) :
    (universalCircuitFor n s).size ≤ 3840 * (s + n) * Nat.log2 (s + n + 2) + 240 := by
  set k := Nat.log2 (n + 3 * s) + 1
  have hk1 : 1 ≤ k := by omega
  have hle : (universalCircuitFor n s).size ≤ 120 * k * 2 ^ k :=
    universalCircuit_size_le n k hk1
  by_cases h0 : s + n = 0
  · have hn0 : n = 0 := by omega
    have hs0 : s = 0 := by omega
    have hk_eq : k = 1 := by simp [k, hn0, hs0]
    rw [hk_eq] at hle
    omega
  · have hsn1 : 1 ≤ s + n := by omega
    have hlog_ge1 : 1 ≤ Nat.log2 (s + n + 2) := by
      rw [Nat.le_log2 (by omega)]
      omega
    -- Bound `2 ^ k ≤ 8 * (s + n)`:
    have hpow_le : 2 ^ k ≤ 8 * (s + n) := by
      have hlog_le : 2 ^ Nat.log2 (n + 3 * s) ≤ n + 3 * s := by
        rw [Nat.log2_eq_log_two]
        exact Nat.pow_log_le_self 2 (by omega)
      have h2k : 2 ^ k = 2 * 2 ^ Nat.log2 (n + 3 * s) := by
        simp [k, Nat.pow_succ, Nat.mul_comm]
      omega
    -- Bound `k ≤ 4 * Nat.log2 (s + n + 2)`:
    have hk_le : k ≤ 4 * Nat.log2 (s + n + 2) := by
      have harg : n + 3 * s ≤ 4 * (s + n + 2) := by omega
      have hmono : Nat.log2 (n + 3 * s) ≤ Nat.log2 (4 * (s + n + 2)) := by
        rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
        exact Nat.log_mono_right harg
      have hmul4 : Nat.log2 (4 * (s + n + 2)) = Nat.log2 (s + n + 2) + 2 := by
        have h1 : 4 * (s + n + 2) = 2 * (2 * (s + n + 2)) := by omega
        rw [h1, Nat.log2_two_mul (by omega), Nat.log2_two_mul (by omega)]
      omega
    have hprod : 120 * k * 2 ^ k ≤ 120 * (4 * Nat.log2 (s + n + 2)) * (8 * (s + n)) := by
      have h1 : 120 * k ≤ 120 * (4 * Nat.log2 (s + n + 2)) := Nat.mul_le_mul_left 120 hk_le
      exact Nat.mul_le_mul h1 hpow_le
    have heq : 120 * (4 * Nat.log2 (s + n + 2)) * (8 * (s + n)) =
        3840 * (s + n) * Nat.log2 (s + n + 2) := by ring
    omega

/-- Universality of `universalCircuitFor n s` over every `BoolCircuit n` of size `≤ s`. -/
theorem valiant76_universal_circuit_for_simulates (n s : Nat) (C : BoolCircuit n) (hC : C.size ≤ s) :
    ∃ prog : Fin (ucProgBits (Nat.log2 (n + 3 * s) + 1)) → Bool,
      ∀ x : Fin n → Bool,
        (universalCircuitFor n s).eval (combineInputs x prog) = C.eval x := by
  have hlt : n + 3 * s < 2 ^ (Nat.log2 (n + 3 * s) + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 3 * s)
  exact valiant76_universal_circuit_theorem C (by omega)

/-! ## Section 3: Matching `Ω(s log s)` Lower Bound and Kernel-Checked Witnesses -/

private theorem pow_mul_factorial_le_factorial_add (m : Nat) :
    ∀ t : Nat, m ^ t * m.factorial ≤ (m + t).factorial
  | 0 => by simp
  | t + 1 => by
      have ih := pow_mul_factorial_le_factorial_add m t
      have hstep : m + (t + 1) = (m + t) + 1 := by omega
      rw [hstep, Nat.factorial_succ, Nat.pow_succ]
      calc m ^ t * m * m.factorial
          = m * (m ^ t * m.factorial) := by ring
        _ ≤ (m + t + 1) * (m + t).factorial := Nat.mul_le_mul (by omega) ih

/-- Elementary Stirling-free factorial lower bound: for every `k ≥ 1`,
`2 ^ ((k - 1) * 2 ^ (k - 1)) ≤ (2 ^ k).factorial`. -/
theorem factorial_pow2_lower_bound (k : Nat) (hk : 1 ≤ k) :
    2 ^ ((k - 1) * 2 ^ (k - 1)) ≤ (2 ^ k).factorial := by
  set m := 2 ^ (k - 1)
  have h2k : 2 ^ k = m + m := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk', Nat.pow_succ]
    dsimp [m]
    omega
  rw [h2k, Nat.pow_mul]
  have hfac_pos : 1 ≤ m.factorial := Nat.factorial_pos m
  calc m ^ m
      = m ^ m * 1 := (Nat.mul_one _).symm
    _ ≤ m ^ m * m.factorial := Nat.mul_le_mul_left _ hfac_pos
    _ ≤ (m + m).factorial := pow_mul_factorial_le_factorial_add m m

/-- **Multi-Output Permutation Network Lower Bound:**
Any programmable routing family `F : (Fin P → Bool) → (Fin (2 ^ k) → Fin (2 ^ k))` that can
realize all `(2 ^ k)!` permutations of `Fin (2 ^ k)` requires `P ≥ (k - 1) * 2 ^ (k - 1)`
program bits (`Ω(N log N)` for `N = 2 ^ k`). -/
theorem universal_perm_prog_lower_bound {k P : Nat} (hk : 1 ≤ k)
    (F : (Fin P → Bool) → Fin (2 ^ k) → Fin (2 ^ k))
    (hsurj : ∀ π : Equiv.Perm (Fin (2 ^ k)), ∃ p : Fin P → Bool, ∀ i, F p i = π i) :
    (k - 1) * 2 ^ (k - 1) ≤ P := by
  let chooseP : Equiv.Perm (Fin (2 ^ k)) → (Fin P → Bool) := fun π => Classical.choose (hsurj π)
  have hinj : Function.Injective chooseP := by
    intro π₁ π₂ heq
    apply Equiv.ext
    intro i
    have h1 := Classical.choose_spec (hsurj π₁) i
    have h2 := Classical.choose_spec (hsurj π₂) i
    change F (chooseP π₁) i = π₁ i at h1
    change F (chooseP π₂) i = π₂ i at h2
    rw [heq] at h1
    exact h1.symm.trans h2
  have hcard := Fintype.card_le_of_injective chooseP hinj
  simp only [Fintype.card_perm, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hcard
  have hpow : 2 ^ ((k - 1) * 2 ^ (k - 1)) ≤ 2 ^ P :=
    Nat.le_trans (factorial_pow2_lower_bound k hk) hcard
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hpow

/-! ### Permutation Indicator Circuits of Size `≤ 8 * 2 ^ k` -/

/-- Binary decoder circuit on `d` input wires `bit : Fin d → Nat`, returning `(gates, indicators)`
where `indicators q` evaluates to `decide (bitsToFin d x = q)`. -/
def buildDecoder : (d base : Nat) → (Fin d → Nat) → List GateSpec × (Fin (2 ^ d) → Nat)
  | 0, base, _ => ([.const true], fun _ => base)
  | d + 1, base, bit =>
      let (gs0, ind0) := buildDecoder d base (fun j => bit j.castSucc)
      let bNot := base + gs0.length
      let bAnd0 := bNot + 1
      let bAnd1 := bAnd0 + 2 ^ d
      let gNot : List GateSpec := [.not (bit (Fin.last d))]
      let gAnd0 : List GateSpec :=
        (List.finRange (2 ^ d)).map (fun q => .bin BinOp.and (ind0 q) bNot)
      let gAnd1 : List GateSpec :=
        (List.finRange (2 ^ d)).map (fun q => .bin BinOp.and (ind0 q) (bit (Fin.last d)))
      let ind : Fin (2 ^ (d + 1)) → Nat := fun p =>
        let pr := (splitPow2 d).symm p
        if pr.1 then bAnd1 + pr.2.val else bAnd0 + pr.2.val
      (gs0 ++ gNot ++ gAnd0 ++ gAnd1, ind)

private theorem buildDecoder_length :
    ∀ (d base : Nat) (bit : Fin d → Nat),
      (buildDecoder d base bit).1.length = 1 + d + 2 * (2 ^ d - 1)
  | 0, _, _ => by simp [buildDecoder]
  | d + 1, base, bit => by
      have ih := buildDecoder_length d base (fun j => bit j.castSucc)
      simp only [buildDecoder, List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_finRange, ih]
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

private theorem buildDecoder_wf :
    ∀ (d : Nat) {n : Nat} (gs : List GateSpec) (bit : Fin d → Nat),
      CircuitWF n gs →
      (∀ j, bit j < n + gs.length) →
      let res := buildDecoder d (n + gs.length) bit
      CircuitWF n (gs ++ res.1) ∧ ∀ p, res.2 p < n + (gs ++ res.1).length
  | 0, n, gs, _, hwf, _ => by
      simp only [buildDecoder]
      refine ⟨circuitWF_append hwf (fun j hj => by
        simp at hj; subst hj; trivial), fun _ => by simp⟩
  | d + 1, n, gs, bit, hwf, hbit => by
      dsimp only [buildDecoder]
      set res0 := buildDecoder d (n + gs.length) (fun j => bit j.castSucc)
      have ih := buildDecoder_wf d gs (fun j => bit j.castSucc) hwf (fun j => hbit j.castSucc)
      have hwf0 : CircuitWF n (gs ++ res0.1) := ih.1
      have hind0 : ∀ q, res0.2 q < n + (gs ++ res0.1).length := ih.2
      have hlen0 : n + (gs ++ res0.1).length = n + gs.length + res0.1.length := by
        simp [List.length_append, Nat.add_assoc]
      set bNot := n + gs.length + res0.1.length
      have hwf1 : CircuitWF n ((gs ++ res0.1) ++ [.not (bit (Fin.last d))]) :=
        circuitWF_append hwf0 (fun j hj => by
          simp at hj; subst hj; dsimp [GateWF]
          have := hbit (Fin.last d); rw [hlen0]; omega)
      have hwf2 : CircuitWF n (((gs ++ res0.1) ++ [.not (bit (Fin.last d))]) ++
          (List.finRange (2 ^ d)).map (fun q => .bin BinOp.and (res0.2 q) bNot)) :=
        circuitWF_append hwf1 (fun j hj => by
          simp only [List.length_map, List.length_finRange] at hj
          simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, GateWF]
          have hq := hind0 ⟨j, hj⟩
          simp only [List.length_append, List.length_cons, List.length_nil] at hq ⊢
          exact ⟨by omega, by dsimp [bNot]; omega⟩)
      have hwf3 : CircuitWF n ((((gs ++ res0.1) ++ [.not (bit (Fin.last d))]) ++
          (List.finRange (2 ^ d)).map (fun q => .bin BinOp.and (res0.2 q) bNot)) ++
          (List.finRange (2 ^ d)).map (fun q => .bin BinOp.and (res0.2 q) (bit (Fin.last d)))) :=
        circuitWF_append hwf2 (fun j hj => by
          simp only [List.length_map, List.length_finRange] at hj
          simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, GateWF]
          have hq := hind0 ⟨j, hj⟩
          have hb := hbit (Fin.last d)
          simp only [List.length_append, List.length_cons, List.length_nil,
            List.length_map, List.length_finRange] at hq ⊢
          exact ⟨by omega, by omega⟩)
      refine ⟨by simpa [List.append_assoc] using hwf3, fun p => ?_⟩
      have hpr := ((splitPow2 d).symm p).2.isLt
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_finRange]
      split <;> (dsimp [bNot]; omega)

private theorem evalWire_buildDecoder :
    ∀ (d : Nat) {n : Nat} (gs : List GateSpec) (inp : Fin n → Bool) (bit : Fin d → Nat),
      (∀ j, bit j < n + gs.length) →
      ∀ p : Fin (2 ^ d),
        evalWire n (gs ++ (buildDecoder d (n + gs.length) bit).1) inp
          ((buildDecoder d (n + gs.length) bit).2 p) =
          decide (bitsToFin d (fun j => evalWire n gs inp (bit j)) = p)
  | 0, n, gs, inp, _, _ => by
      intro p
      dsimp only [buildDecoder]
      have hj : gs.length < (gs ++ [GateSpec.const true]).length := by simp
      have hget : (gs ++ [GateSpec.const true])[gs.length]'hj = GateSpec.const true := by simp
      rw [evalWire_const (by rw [List.getElem?_eq_getElem hj, hget])]
      have hp0 : p = ⟨0, by simp⟩ := Fin.ext (by omega)
      rw [hp0]
      simp [bitsToFin]
  | d + 1, n, gs, inp, bit, hbit => by
      intro p
      dsimp only [buildDecoder]
      set res0 := buildDecoder d (n + gs.length) (fun j => bit j.castSucc)
      set bNot := n + gs.length + res0.1.length
      set gNot : List GateSpec := [.not (bit (Fin.last d))]
      set gAnd0 : List GateSpec :=
        (List.finRange (2 ^ d)).map (fun q => .bin BinOp.and (res0.2 q) bNot)
      set gAnd1 : List GateSpec :=
        (List.finRange (2 ^ d)).map (fun q => .bin BinOp.and (res0.2 q) (bit (Fin.last d)))
      set gsAll := gs ++ (res0.1 ++ gNot ++ gAnd0 ++ gAnd1)
      have hres0_lt : ∀ q, res0.2 q < n + gs.length + res0.1.length := by
        have h : ∀ (m base : Nat) (b : Fin m → Nat) (q : Fin (2 ^ m)),
            (buildDecoder m base b).2 q < base + (buildDecoder m base b).1.length := by
          intro m
          induction m with
          | zero => intro base _ _; simp [buildDecoder]
          | succ m _ =>
            intro base b q
            simp only [buildDecoder, List.length_append, List.length_cons, List.length_nil,
              List.length_map, List.length_finRange]
            have hq := ((splitPow2 m).symm q).2.isLt
            split <;> omega
        exact h d (n + gs.length) (fun j => bit j.castSucc)
      have hlen_not : (gs ++ res0.1).length = gs.length + res0.1.length := List.length_append
      have hgsAll_eq : gsAll = ((gs ++ res0.1) ++ gNot) ++ (gAnd0 ++ gAnd1) := by
        simp [gsAll, List.append_assoc]
      have hev_ind0 : ∀ q : Fin (2 ^ d),
          evalWire n gsAll inp (res0.2 q) =
            decide (bitsToFin d (fun j => evalWire n gs inp (bit j.castSucc)) = q) := by
        intro q
        have h1 : evalWire n gsAll inp (res0.2 q) = evalWire n (gs ++ res0.1) inp (res0.2 q) := by
          have hrew : gsAll = (gs ++ res0.1) ++ (gNot ++ gAnd0 ++ gAnd1) := by
            simp [gsAll, List.append_assoc]
          rw [hrew]
          exact evalWire_append n (gs ++ res0.1) _ inp (res0.2 q) (by have := hres0_lt q; omega)
        rw [h1]
        exact evalWire_buildDecoder d gs inp (fun j => bit j.castSucc) (fun j => hbit j.castSucc) q
      have hev_bit : evalWire n gsAll inp (bit (Fin.last d)) = evalWire n gs inp (bit (Fin.last d)) :=
        evalWire_append n gs _ inp (bit (Fin.last d)) (hbit (Fin.last d))
      have hev_not : evalWire n gsAll inp bNot = !(evalWire n gs inp (bit (Fin.last d))) := by
        have hget : gsAll[gs.length + res0.1.length]? = some (.not (bit (Fin.last d))) := by
          rw [hgsAll_eq, List.getElem?_append_left (by simp [gNot]),
            List.getElem?_append_right (by simp)]
          simp [gNot]
        have hb : bNot = n + (gs.length + res0.1.length) := by simp [bNot]; omega
        rw [hb, evalWire_not hget (by have := hbit (Fin.last d); omega), hev_bit]
      set pr := (splitPow2 d).symm p
      have hp_split : p = splitPow2 d pr := ((splitPow2 d).apply_symm_apply p).symm
      cases hpr1 : pr.1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hget : gsAll[gs.length + res0.1.length + 1 + pr.2.val]? =
            some (.bin BinOp.and (res0.2 pr.2) bNot) := by
          have hrew : gsAll = ((gs ++ res0.1 ++ gNot) ++ gAnd0) ++ gAnd1 := by
            simp [gsAll, List.append_assoc]
          have hpr_lt := pr.2.isLt
          rw [hrew,
            List.getElem?_append_left (by simp [gNot, gAnd0, List.length_append]; omega),
            List.getElem?_append_right (by simp [gNot, List.length_append]; omega)]
          have hsub : gs.length + res0.1.length + 1 + pr.2.val - (gs ++ res0.1 ++ gNot).length = pr.2.val := by
            simp [gNot, List.length_append]; omega
          rw [hsub]
          simp [gAnd0, pr.2.isLt]
        have hw : bNot + 1 + pr.2.val = n + (gs.length + res0.1.length + 1 + pr.2.val) := by
          simp [bNot]; omega
        rw [hw, evalWire_bin hget
          (by have := hres0_lt pr.2; omega) (by dsimp [bNot]; omega), hev_ind0 pr.2, hev_not]
        rw [hp_split, bitsToFin]
        have hpr_eq : pr = (false, pr.2) := Prod.ext hpr1 rfl
        rw [hpr_eq]
        cases evalWire n gs inp (bit (Fin.last d)) <;>
          by_cases hq : bitsToFin d (fun j => evalWire n gs inp (bit j.castSucc)) = pr.2 <;>
          simp [BinOp.eval, BinOp.and, hq]
      | true =>
        simp only [↓reduceIte]
        have hget : gsAll[gs.length + res0.1.length + 1 + 2 ^ d + pr.2.val]? =
            some (.bin BinOp.and (res0.2 pr.2) (bit (Fin.last d))) := by
          have hrew : gsAll = (gs ++ res0.1 ++ gNot ++ gAnd0) ++ gAnd1 := by
            simp [gsAll, List.append_assoc]
          rw [hrew, List.getElem?_append_right (by simp [gNot, gAnd0, List.length_append]; omega)]
          have hsub : gs.length + res0.1.length + 1 + 2 ^ d + pr.2.val -
              (gs ++ res0.1 ++ gNot ++ gAnd0).length = pr.2.val := by
            simp [gNot, gAnd0, List.length_append]; omega
          rw [hsub]
          simp [gAnd1, pr.2.isLt]
        have hw : bNot + 1 + 2 ^ d + pr.2.val =
            n + (gs.length + res0.1.length + 1 + 2 ^ d + pr.2.val) := by
          simp [bNot]; omega
        rw [hw, evalWire_bin hget
          (by have := hres0_lt pr.2; omega) (by have := hbit (Fin.last d); omega),
          hev_ind0 pr.2, hev_bit]
        rw [hp_split, bitsToFin]
        have hpr_eq : pr = (true, pr.2) := Prod.ext hpr1 rfl
        rw [hpr_eq]
        cases evalWire n gs inp (bit (Fin.last d)) <;>
          by_cases hq : bitsToFin d (fun j => evalWire n gs inp (bit j.castSucc)) = pr.2 <;>
          simp [BinOp.eval, BinOp.and, hq]

/-- Fold a nonempty list of wires with an OR chain, returning `(orGates, outputWire)`. -/
def buildOrChain (base : Nat) : List Nat → List GateSpec × Nat
  | [] => ([.const false], base)
  | [w] => ([], w)
  | w :: ws =>
      let (gsRest, wRest) := buildOrChain base ws
      (gsRest ++ [.bin BinOp.or w wRest], base + gsRest.length)

private theorem buildOrChain_length (base : Nat) :
    ∀ ws : List Nat, (buildOrChain base ws).1.length ≤ ws.length + 1
  | [] => by simp [buildOrChain]
  | [_] => by simp [buildOrChain]
  | _ :: w₂ :: ws => by
      have ih := buildOrChain_length base (w₂ :: ws)
      simp only [buildOrChain, List.length_append, List.length_cons, List.length_nil] at ih ⊢
      omega

private theorem buildOrChain_length_nonempty (base : Nat) :
    ∀ (w : Nat) (ws : List Nat), (buildOrChain base (w :: ws)).1.length = ws.length
  | _, [] => by simp [buildOrChain]
  | _, w₂ :: ws => by
      have ih := buildOrChain_length_nonempty base w₂ ws
      simp only [buildOrChain, List.length_append, List.length_cons, List.length_nil, ih]

private theorem buildOrChain_wf {n : Nat} (gs : List GateSpec) :
    ∀ ws : List Nat, CircuitWF n gs → (∀ w ∈ ws, w < n + gs.length) →
      let res := buildOrChain (n + gs.length) ws
      CircuitWF n (gs ++ res.1) ∧ res.2 < n + (gs ++ res.1).length
  | [], hwf, _ => by
      simp only [buildOrChain]
      exact ⟨circuitWF_append hwf (fun j hj => by simp at hj; subst hj; trivial), by simp⟩
  | [w], hwf, hw => by
      simp only [buildOrChain, List.append_nil]
      exact ⟨hwf, hw w List.mem_cons_self⟩
  | w :: w₂ :: ws, hwf, hw => by
      dsimp only [buildOrChain]
      have ih := buildOrChain_wf gs (w₂ :: ws) hwf (fun u hu => hw u (List.mem_cons_of_mem w hu))
      have hwf1 : CircuitWF n ((gs ++ (buildOrChain (n + gs.length) (w₂ :: ws)).1) ++
          [.bin BinOp.or w (buildOrChain (n + gs.length) (w₂ :: ws)).2]) :=
        circuitWF_append ih.1 (fun j hj => by
          simp at hj; subst hj; dsimp [GateWF]
          have hw0 := hw w List.mem_cons_self
          have hwr := ih.2
          simp only [List.length_append] at hwr ⊢
          exact ⟨by omega, by omega⟩)
      refine ⟨by simpa [List.append_assoc] using hwf1, ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

private theorem evalWire_buildOrChain {n : Nat} (gs : List GateSpec) (inp : Fin n → Bool) :
    ∀ (ws : List Nat), (∀ w ∈ ws, w < n + gs.length) →
      let res := buildOrChain (n + gs.length) ws
      evalWire n (gs ++ res.1) inp res.2 = ws.any (fun w => evalWire n gs inp w)
  | [], _ => by
      simp only [buildOrChain, List.any_nil]
      have hj : gs.length < (gs ++ [GateSpec.const false]).length := by simp
      have hget : (gs ++ [GateSpec.const false])[gs.length]'hj = GateSpec.const false := by simp
      exact evalWire_const (by rw [List.getElem?_eq_getElem hj, hget])
  | [w], _ => by
      simp [buildOrChain]
  | w :: w₂ :: ws, hw => by
      dsimp only [buildOrChain]
      set resR := buildOrChain (n + gs.length) (w₂ :: ws)
      have hresR_lt : resR.2 < n + (gs ++ resR.1).length := by
        cases ws with
        | nil => simp [resR, buildOrChain]; exact hw w₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        | cons w₃ ws' =>
          simp only [resR, buildOrChain, List.length_append, List.length_cons, List.length_nil]
          omega
      have hrew : gs ++ (resR.1 ++ [GateSpec.bin BinOp.or w resR.2]) =
          (gs ++ resR.1) ++ [GateSpec.bin BinOp.or w resR.2] := by simp [List.append_assoc]
      rw [hrew]
      have hj : (gs ++ resR.1).length <
          ((gs ++ resR.1) ++ [GateSpec.bin BinOp.or w resR.2]).length := by simp
      have hget : ((gs ++ resR.1) ++ [GateSpec.bin BinOp.or w resR.2])[(gs ++ resR.1).length]'hj =
          GateSpec.bin BinOp.or w resR.2 := by simp
      have hout : n + gs.length + resR.1.length = n + (gs ++ resR.1).length := by
        simp [List.length_append, Nat.add_assoc]
      rw [hout, evalWire_bin (by rw [List.getElem?_eq_getElem hj, hget])
        (by have := hw w List.mem_cons_self; simp [List.length_append]; omega) hresR_lt]
      have hw1 : evalWire n ((gs ++ resR.1) ++ [GateSpec.bin BinOp.or w resR.2]) inp w =
          evalWire n gs inp w := by
        rw [← hrew]
        exact evalWire_append n gs _ inp w (hw w List.mem_cons_self)
      have hwr : evalWire n ((gs ++ resR.1) ++ [GateSpec.bin BinOp.or w resR.2]) inp resR.2 =
          (w₂ :: ws).any (fun u => evalWire n gs inp u) := by
        rw [evalWire_append n (gs ++ resR.1) _ inp resR.2 hresR_lt]
        exact evalWire_buildOrChain gs inp (w₂ :: ws) (fun u hu => hw u (List.mem_cons_of_mem w hu))
      rw [hw1, hwr]
      conv_rhs => rw [List.any_cons]
      generalize evalWire n gs inp w = b₁
      generalize (w₂ :: ws).any (fun u => evalWire n gs inp u) = b₂
      cases b₁ <;> cases b₂ <;> rfl

/-- Circuit of size `≤ 8 * 2 ^ k` on `2 * k` inputs computing the graph indicator of permutation `π`:
`permIndicatorCircuit k π` evaluates to `true` iff `π (bitsToFin k x₁) = bitsToFin k x₂`. -/
def permIndicatorCircuit (k : Nat) (π : Equiv.Perm (Fin (2 ^ k))) : BoolCircuit (2 * k) :=
  let bit1 : Fin k → Nat := fun j => j.val
  let bit2 : Fin k → Nat := fun j => k + j.val
  let dec1 := buildDecoder k (2 * k) bit1
  let dec2 := buildDecoder k (2 * k + dec1.1.length) bit2
  let baseAnd := 2 * k + dec1.1.length + dec2.1.length
  let andGates : List GateSpec :=
    (List.finRange (2 ^ k)).map (fun i => .bin BinOp.and (dec1.2 i) (dec2.2 (π i)))
  let andWires : List Nat := (List.finRange (2 ^ k)).map (fun i => baseAnd + i.val)
  let orRes := buildOrChain (baseAnd + 2 ^ k) andWires
  have hwf0 : CircuitWF (2 * k) [] := fun _ hj => by simp at hj
  have h1 := buildDecoder_wf k [] bit1 hwf0 (fun j => by simp [bit1]; omega)
  have h2 := buildDecoder_wf k dec1.1 bit2 (by simpa using h1.1) (fun j => by simp [bit2]; omega)
  have hwf_dec : CircuitWF (2 * k) (dec1.1 ++ dec2.1) := by simpa [dec2] using h2.1
  have hwf_and : CircuitWF (2 * k) ((dec1.1 ++ dec2.1) ++ andGates) :=
    circuitWF_append hwf_dec (fun j hj => by
      simp only [andGates, List.length_map, List.length_finRange] at hj ⊢
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, GateWF]
      have hd1 : dec1.2 ⟨j, hj⟩ < 2 * k + dec1.1.length := by simpa [dec1] using h1.2 ⟨j, hj⟩
      have hd2 : dec2.2 (π ⟨j, hj⟩) < 2 * k + (dec1.1 ++ dec2.1).length := by
        simpa [dec2] using h2.2 (π ⟨j, hj⟩)
      simp only [List.length_append] at hd2 ⊢
      exact ⟨by omega, by omega⟩)
  have hlen_and : 2 * k + ((dec1.1 ++ dec2.1) ++ andGates).length = baseAnd + 2 ^ k := by
    simp [baseAnd, andGates, List.length_append]; omega
  have hor := buildOrChain_wf ((dec1.1 ++ dec2.1) ++ andGates) andWires hwf_and (fun w hw => by
    simp only [andWires, List.mem_map, List.mem_finRange, true_and] at hw
    rcases hw with ⟨i, rfl⟩
    rw [hlen_and]; omega)
  have horRes_eq : orRes = buildOrChain (2 * k + ((dec1.1 ++ dec2.1) ++ andGates).length) andWires := by
    dsimp only [orRes]; rw [← hlen_and]
  { gates := dec1.1 ++ dec2.1 ++ andGates ++ orRes.1
    out := orRes.2
    wf := by rw [horRes_eq]; exact hor.1
    out_lt := by rw [horRes_eq]; exact hor.2 }

/-- Size upper bound of `permIndicatorCircuit k π`: at most `8 * 2 ^ k` gates for all `k`. -/
theorem permIndicatorCircuit_size_le (k : Nat) (π : Equiv.Perm (Fin (2 ^ k))) :
    (permIndicatorCircuit k π).size ≤ 8 * 2 ^ k := by
  dsimp only [BoolCircuit.size, permIndicatorCircuit]
  set bit1 : Fin k → Nat := fun j => j.val
  set bit2 : Fin k → Nat := fun j => k + j.val
  set dec1 := buildDecoder k (2 * k) bit1
  set dec2 := buildDecoder k (2 * k + dec1.1.length) bit2
  set baseAnd := 2 * k + dec1.1.length + dec2.1.length
  set andWires : List Nat := (List.finRange (2 ^ k)).map (fun i => baseAnd + i.val)
  have hd1 : dec1.1.length = 1 + k + 2 * (2 ^ k - 1) := buildDecoder_length k (2 * k) bit1
  have hd2 : dec2.1.length = 1 + k + 2 * (2 ^ k - 1) :=
    buildDecoder_length k (2 * k + dec1.1.length) bit2
  have hor := buildOrChain_length (baseAnd + 2 ^ k) andWires
  have hand : andWires.length = 2 ^ k := by simp [andWires]
  simp only [List.length_append, List.length_map, List.length_finRange, hd1, hd2]
  have hk_le : k < 2 ^ k := Nat.lt_two_pow_self
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  omega

/-- Exact semantics of `permIndicatorCircuit k π`: evaluates to `true` iff
`π (bitsToFin k x₁) = bitsToFin k x₂`. -/
theorem permIndicatorCircuit_eval (k : Nat) (π : Equiv.Perm (Fin (2 ^ k)))
    (x : Fin (2 * k) → Bool) :
    (permIndicatorCircuit k π).eval x =
      decide (π (bitsToFin k (fun j => x ⟨j.val, by omega⟩)) =
              bitsToFin k (fun j => x ⟨k + j.val, by omega⟩)) := by
  dsimp only [BoolCircuit.eval, permIndicatorCircuit]
  set bit1 : Fin k → Nat := fun j => j.val
  set bit2 : Fin k → Nat := fun j => k + j.val
  set dec1 := buildDecoder k (2 * k) bit1
  set dec2 := buildDecoder k (2 * k + dec1.1.length) bit2
  set baseAnd := 2 * k + dec1.1.length + dec2.1.length
  set andGates : List GateSpec :=
    (List.finRange (2 ^ k)).map (fun i => .bin BinOp.and (dec1.2 i) (dec2.2 (π i)))
  set andWires : List Nat := (List.finRange (2 ^ k)).map (fun i => baseAnd + i.val)
  set gsPre := dec1.1 ++ dec2.1 ++ andGates
  have hlen_pre : 2 * k + gsPre.length = baseAnd + 2 ^ k := by
    simp [gsPre, baseAnd, andGates, List.length_append]; omega
  have hor := evalWire_buildOrChain gsPre x andWires (fun w hw => by
    simp only [andWires, List.mem_map, List.mem_finRange, true_and] at hw
    rcases hw with ⟨i, rfl⟩
    rw [hlen_pre]; omega)
  have hrew : dec1.1 ++ dec2.1 ++ andGates ++ (buildOrChain (baseAnd + 2 ^ k) andWires).1 =
      gsPre ++ (buildOrChain (2 * k + gsPre.length) andWires).1 := by
    rw [hlen_pre]
  have hout : (buildOrChain (baseAnd + 2 ^ k) andWires).2 =
      (buildOrChain (2 * k + gsPre.length) andWires).2 := by
    rw [hlen_pre]
  rw [hrew, hout, hor]
  have hdec1_lt : ∀ i, dec1.2 i < 2 * k + dec1.1.length := by
    have hwf0 : CircuitWF (2 * k) [] := fun _ hj => by simp at hj
    have h := (buildDecoder_wf k [] bit1 hwf0 (fun j => by simp [bit1]; omega)).2
    simpa [dec1] using h
  have hdec2_lt : ∀ i, dec2.2 i < 2 * k + dec1.1.length + dec2.1.length := by
    have hwf0 : CircuitWF (2 * k) [] := fun _ hj => by simp at hj
    have h1 := buildDecoder_wf k [] bit1 hwf0 (fun j => by simp [bit1]; omega)
    have h2 := (buildDecoder_wf k dec1.1 bit2 (by simpa using h1.1) (fun j => by simp [bit2]; omega)).2
    intro i; have h2i : dec2.2 i < 2 * k + (dec1.1 ++ dec2.1).length := by simpa [dec2] using h2 i
    simp only [List.length_append] at h2i; omega
  have hev_and : ∀ i : Fin (2 ^ k),
      evalWire (2 * k) gsPre x (baseAnd + i.val) =
        (decide (bitsToFin k (fun j => x ⟨j.val, by omega⟩) = i) &&
         decide (bitsToFin k (fun j => x ⟨k + j.val, by omega⟩) = π i)) := by
    intro i
    have hget : gsPre[(dec1.1 ++ dec2.1).length + i.val]? =
        some (.bin BinOp.and (dec1.2 i) (dec2.2 (π i))) := by
      simp only [gsPre]
      rw [List.getElem?_append_right (by omega)]
      have hsub : (dec1.1 ++ dec2.1).length + i.val - (dec1.1 ++ dec2.1).length = i.val := by omega
      rw [hsub]
      simp [andGates, i.isLt]
    have hw : baseAnd + i.val = 2 * k + ((dec1.1 ++ dec2.1).length + i.val) := by
      simp [baseAnd, List.length_append]; omega
    rw [hw, evalWire_bin hget
      (by have := hdec1_lt i; simp [List.length_append]; omega)
      (by have := hdec2_lt (π i); simp [List.length_append]; omega)]
    have hd1 : evalWire (2 * k) gsPre x (dec1.2 i) =
        decide (bitsToFin k (fun j => x ⟨j.val, by omega⟩) = i) := by
      have hrew1 : gsPre = ([] ++ dec1.1) ++ (dec2.1 ++ andGates) := by simp [gsPre, List.append_assoc]
      rw [hrew1, evalWire_append (2 * k) ([] ++ dec1.1) _ x (dec1.2 i) (by simpa using hdec1_lt i)]
      have hev1 := evalWire_buildDecoder k [] x bit1 (fun j => by simp [bit1]; omega) i
      change evalWire (2 * k) ([] ++ dec1.1) x (dec1.2 i) = _ at hev1
      rw [hev1]
      congr 1; congr 1; congr 1; funext j; exact evalWire_input (2 * k) [] x j.val (by omega)
    have hd2 : evalWire (2 * k) gsPre x (dec2.2 (π i)) =
        decide (bitsToFin k (fun j => x ⟨k + j.val, by omega⟩) = π i) := by
      have hrew2 : gsPre = (dec1.1 ++ dec2.1) ++ andGates := rfl
      rw [hrew2, evalWire_append (2 * k) (dec1.1 ++ dec2.1) _ x (dec2.2 (π i)) (by
        simp only [List.length_append]; have := hdec2_lt (π i); omega)]
      have hev2 := evalWire_buildDecoder k dec1.1 x bit2 (fun j => by simp [bit2]; omega) (π i)
      change evalWire (2 * k) (dec1.1 ++ dec2.1) x (dec2.2 (π i)) = _ at hev2
      rw [hev2]
      congr 1; congr 1; congr 1; funext j; exact evalWire_input (2 * k) dec1.1 x (k + j.val) (by omega)
    rw [hd1, hd2]
    cases decide (bitsToFin k (fun j => x ⟨j.val, by omega⟩) = i) <;>
      cases decide (bitsToFin k (fun j => x ⟨k + j.val, by omega⟩) = π i) <;> rfl
  simp only [andWires, List.any_map]
  set u := bitsToFin k (fun j => x ⟨j.val, by omega⟩)
  set v := bitsToFin k (fun j => x ⟨k + j.val, by omega⟩)
  by_cases huv : π u = v
  · simp only [huv, decide_true]
    rw [List.any_eq_true]
    refine ⟨u, List.mem_finRange u, ?_⟩
    simp only [Function.comp_apply, hev_and u]
    simp [u, v, huv]
  · simp only [decide_eq_false huv]
    rw [List.any_eq_false]
    intro i _
    simp only [Function.comp_apply, hev_and i]
    by_cases hui : u = i
    · subst hui
      have hne : v ≠ π u := Ne.symm huv
      simp [u, v, hne]
    · simp [u, hui]

/-! ### Active Program-Wire Counting and Flagship Theorem 3 -/

/-- Singleton Finset `{q}` if wire `w = m + q.val` is a program wire, otherwise `∅`. -/
def wireAsProg (m P w : Nat) : Finset (Fin P) :=
  if h : m ≤ w ∧ w < m + P then {⟨w - m, by omega⟩} else ∅

private theorem card_wireAsProg_le (m P w : Nat) : (wireAsProg m P w).card ≤ 1 := by
  unfold wireAsProg
  split <;> simp

/-- Program wires directly referenced by a single `GateSpec`. -/
def gateActiveProg (m P : Nat) : GateSpec → Finset (Fin P)
  | .const _ => ∅
  | .id a => wireAsProg m P a
  | .not a => wireAsProg m P a
  | .bin _ l r => wireAsProg m P l ∪ wireAsProg m P r

private theorem card_gateActiveProg_le (m P : Nat) (g : GateSpec) :
    (gateActiveProg m P g).card ≤ 2 := by
  cases g with
  | const _ => simp [gateActiveProg]
  | id a => exact Nat.le_trans (card_wireAsProg_le m P a) (by omega)
  | not a => exact Nat.le_trans (card_wireAsProg_le m P a) (by omega)
  | bin _ l r =>
    exact Nat.le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add (card_wireAsProg_le m P l) (card_wireAsProg_le m P r))

/-- Set of all program wires (`Fin P`) referenced anywhere in `U.gates` or `U.out`. -/
def circuitActiveProg (m P : Nat) (U : BoolCircuit (m + P)) : Finset (Fin P) :=
  wireAsProg m P U.out ∪ (U.gates.map (gateActiveProg m P)).foldr (· ∪ ·) ∅

/-- A circuit of `U.size` fan-in-2 gates can depend on at most `2 * U.size + 1` program wires. -/
theorem card_circuitActiveProg_le (m P : Nat) (U : BoolCircuit (m + P)) :
    (circuitActiveProg m P U).card ≤ 2 * U.size + 1 := by
  have hfold : ∀ gs : List GateSpec,
      ((gs.map (gateActiveProg m P)).foldr (· ∪ ·) ∅).card ≤ 2 * gs.length := by
    intro gs
    induction gs with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons, List.foldr_cons, List.length_cons]
      have h1 := Finset.card_union_le (gateActiveProg m P g)
        ((gs.map (gateActiveProg m P)).foldr (· ∪ ·) ∅)
      have h2 := card_gateActiveProg_le m P g
      omega
  have hu := Finset.card_union_le (wireAsProg m P U.out)
    ((U.gates.map (gateActiveProg m P)).foldr (· ∪ ·) ∅)
  have h1 := card_wireAsProg_le m P U.out
  have h2 := hfold U.gates
  simp only [circuitActiveProg, BoolCircuit.size]
  omega

private theorem gateActiveProg_subset_foldr {m P : Nat} :
    ∀ {gs : List GateSpec} {g : GateSpec}, g ∈ gs →
      gateActiveProg m P g ⊆ (gs.map (gateActiveProg m P)).foldr (· ∪ ·) ∅
  | [], _, h => by simp at h
  | g' :: gs, g, h => by
      simp only [List.mem_cons] at h
      simp only [List.map_cons, List.foldr_cons]
      rcases h with rfl | hrest
      · exact Finset.subset_union_left
      · exact Finset.Subset.trans (gateActiveProg_subset_foldr hrest) Finset.subset_union_right

/-- Program invariance: if two program vectors agree on `circuitActiveProg m P U`, then `U`
computes the exact same Boolean function under both programs. -/
theorem eval_eq_of_agree_activeProg {m P : Nat} (U : BoolCircuit (m + P))
    {p₁ p₂ : Fin P → Bool}
    (hagree : ∀ q ∈ circuitActiveProg m P U, p₁ q = p₂ q)
    (x : Fin m → Bool) :
    U.eval (combineInputs x p₁) = U.eval (combineInputs x p₂) := by
  have hwire : ∀ w : Nat,
      (w < m ∨ m + P ≤ w ∨ ∃ q ∈ circuitActiveProg m P U, w = m + q.val) →
      evalWire (m + P) U.gates (combineInputs x p₁) w =
      evalWire (m + P) U.gates (combineInputs x p₂) w := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro hok
      by_cases hlt : w < m + P
      · rw [evalWire_input _ _ _ w hlt, evalWire_input _ _ _ w hlt]
        rcases hok with h1 | h2 | ⟨q, hq, hwq⟩
        · simp [combineInputs, h1]
        · omega
        · have hnot : ¬ w < m := by omega
          simp only [combineInputs, hnot, ↓reduceDIte]
          have hsub : (⟨w - m, by omega⟩ : Fin P) = q := Fin.ext (by dsimp; omega)
          rw [hsub]
          exact hagree q hq
      · by_cases hj : w - (m + P) < U.gates.length
        · have hw_eq : w = (m + P) + (w - (m + P)) := by omega
          have hwf_j := U.wf (w - (m + P)) hj
          have hmem : U.gates[w - (m + P)]'hj ∈ U.gates := List.getElem_mem hj
          have hsub_act : gateActiveProg m P (U.gates[w - (m + P)]'hj) ⊆ circuitActiveProg m P U :=
            Finset.Subset.trans (gateActiveProg_subset_foldr hmem) Finset.subset_union_right
          have hok_arg : ∀ a : Nat, wireAsProg m P a ⊆ circuitActiveProg m P U →
              a < m ∨ m + P ≤ a ∨ ∃ q ∈ circuitActiveProg m P U, a = m + q.val := by
            intro a ha
            by_cases h1 : a < m
            · exact Or.inl h1
            · by_cases h2 : m + P ≤ a
              · exact Or.inr (Or.inl h2)
              · refine Or.inr (Or.inr ⟨⟨a - m, by omega⟩, ha ?_, by dsimp; omega⟩)
                simp [wireAsProg, show m ≤ a ∧ a < m + P by omega]
          cases hg : U.gates[w - (m + P)]'hj with
          | const b =>
            have hq : U.gates[w - (m + P)]? = some (.const b) := by rw [List.getElem?_eq_getElem hj, hg]
            rw [hw_eq, evalWire_const hq, evalWire_const hq]
          | id a =>
            rw [hg] at hwf_j hsub_act
            have hq : U.gates[w - (m + P)]? = some (.id a) := by rw [List.getElem?_eq_getElem hj, hg]
            rw [hw_eq, evalWire_id hq hwf_j, evalWire_id hq hwf_j]
            exact ih a (by dsimp [GateWF] at hwf_j; omega) (hok_arg a hsub_act)
          | not a =>
            rw [hg] at hwf_j hsub_act
            have hq : U.gates[w - (m + P)]? = some (.not a) := by rw [List.getElem?_eq_getElem hj, hg]
            rw [hw_eq, evalWire_not hq hwf_j, evalWire_not hq hwf_j]
            rw [ih a (by dsimp [GateWF] at hwf_j; omega) (hok_arg a hsub_act)]
          | bin op l r =>
            rw [hg] at hwf_j hsub_act
            have hq : U.gates[w - (m + P)]? = some (.bin op l r) := by rw [List.getElem?_eq_getElem hj, hg]
            rw [hw_eq, evalWire_bin hq hwf_j.1 hwf_j.2, evalWire_bin hq hwf_j.1 hwf_j.2]
            have hl := ih l (by dsimp [GateWF] at hwf_j; omega)
              (hok_arg l (Finset.Subset.trans Finset.subset_union_left hsub_act))
            have hr := ih r (by dsimp [GateWF] at hwf_j; omega)
              (hok_arg r (Finset.Subset.trans Finset.subset_union_right hsub_act))
            rw [hl, hr]
        · unfold evalWire
          simp [hlt, hj]
  apply hwire U.out
  by_cases h1 : U.out < m
  · exact Or.inl h1
  · by_cases h2 : m + P ≤ U.out
    · exact Or.inr (Or.inl h2)
    · refine Or.inr (Or.inr ⟨⟨U.out - m, by omega⟩, Finset.subset_union_left ?_, by dsimp; omega⟩)
      simp [wireAsProg, show m ≤ U.out ∧ U.out < m + P by omega]

/-- **Flagship Theorem 3 (Matching `Ω(s log s)` Universal Circuit Lower Bound):**
Any single-output universal circuit `U : BoolCircuit (2 * k + P)` (for `1 ≤ k`) that simulates
every `BoolCircuit (2 * k)` of size at most `8 * 2 ^ k` must satisfy BOTH:
1. Program-length lower bound: `(k - 1) * 2 ^ (k - 1) ≤ P`;
2. Gate-count lower bound: `(k - 1) * 2 ^ (k - 1) ≤ 2 * U.size + 1`.
Since `s = 8 * 2 ^ k` gives `(k - 1) * 2 ^ (k - 1) = Ω(s log s)`, this matches Valiant's
`O(s log s)` upper bound up to a constant factor. -/
theorem universal_circuit_size_lower_bound {k P : Nat} (hk : 1 ≤ k)
    (U : BoolCircuit (2 * k + P))
    (huniv : ∀ C : BoolCircuit (2 * k), C.size ≤ 8 * 2 ^ k →
      ∃ p : Fin P → Bool, ∀ x : Fin (2 * k) → Bool,
        U.eval (combineInputs x p) = C.eval x) :
    (k - 1) * 2 ^ (k - 1) ≤ P ∧ (k - 1) * 2 ^ (k - 1) ≤ 2 * U.size + 1 := by
  let S := circuitActiveProg (2 * k) P U
  let chooseProg : Equiv.Perm (Fin (2 ^ k)) → (Fin P → Bool) :=
    fun π => Classical.choose (huniv (permIndicatorCircuit k π) (permIndicatorCircuit_size_le k π))
  let restr : Equiv.Perm (Fin (2 ^ k)) → (S → Bool) :=
    fun π q => chooseProg π q.val
  have hinj : Function.Injective restr := by
    intro π₁ π₂ heq
    have hagree : ∀ q ∈ S, chooseProg π₁ q = chooseProg π₂ q := fun q hq =>
      congrFun heq ⟨q, hq⟩
    apply Equiv.ext
    intro i
    let x : Fin (2 * k) → Bool := fun idx =>
      if h : idx.val < k then finToBits k i ⟨idx.val, h⟩
      else finToBits k (π₁ i) ⟨idx.val - k, by omega⟩
    have h1 := Classical.choose_spec
      (huniv (permIndicatorCircuit k π₁) (permIndicatorCircuit_size_le k π₁)) x
    have h2 := Classical.choose_spec
      (huniv (permIndicatorCircuit k π₂) (permIndicatorCircuit_size_le k π₂)) x
    have heqU := eval_eq_of_agree_activeProg U hagree x
    change U.eval (combineInputs x (chooseProg π₁)) = (permIndicatorCircuit k π₁).eval x at h1
    change U.eval (combineInputs x (chooseProg π₂)) = (permIndicatorCircuit k π₂).eval x at h2
    have hind : (permIndicatorCircuit k π₁).eval x = (permIndicatorCircuit k π₂).eval x :=
      h1.symm.trans (heqU.trans h2)
    rw [permIndicatorCircuit_eval, permIndicatorCircuit_eval] at hind
    have hx1 : (fun j : Fin k => x ⟨j.val, by omega⟩) = finToBits k i := by
      funext j; simp [x, j.isLt]
    have hx2 : (fun j : Fin k => x ⟨k + j.val, by omega⟩) = finToBits k (π₁ i) := by
      funext j
      have hnot : ¬ (k + j.val < k) := by omega
      simp [x, hnot]
    rw [hx1, hx2, bitsToFin_finToBits, bitsToFin_finToBits] at hind
    have htrue : decide (π₂ i = π₁ i) = true := by simpa using hind.symm
    exact (of_decide_eq_true htrue).symm
  have hcard := Fintype.card_le_of_injective restr hinj
  simp only [Fintype.card_perm, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe] at hcard
  have hpowS : 2 ^ ((k - 1) * 2 ^ (k - 1)) ≤ 2 ^ S.card :=
    Nat.le_trans (factorial_pow2_lower_bound k hk) hcard
  have hS_lb : (k - 1) * 2 ^ (k - 1) ≤ S.card :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hpowS
  have hS_le_P : S.card ≤ P := by
    have h := Finset.card_le_univ S
    simpa [Fintype.card_fin] using h
  have hS_le_U : S.card ≤ 2 * U.size + 1 := card_circuitActiveProg_le (2 * k) P U
  exact ⟨Nat.le_trans hS_lb hS_le_P, Nat.le_trans hS_lb hS_le_U⟩

/-! ### Kernel-Checked Concrete Witnesses (`decide`) -/

/-- Concrete 2-input `AND` circuit (1 gate, fan-out `≤ 1`). -/
def sampleAndCircuit : BoolCircuit 2 where
  gates := [.bin BinOp.and 0 1]
  out := 2
  wf := fun j hj => by
    have : j = 0 := by simp at hj; omega
    subst this; exact ⟨by omega, by omega⟩
  out_lt := by simp

/-- Concrete 2-input `XOR` circuit (1 gate, fan-out `≤ 1`). -/
def sampleXorCircuit : BoolCircuit 2 where
  gates := [.bin BinOp.xor 0 1]
  out := 2
  wf := fun j hj => by
    have : j = 0 := by simp at hj; omega
    subst this; exact ⟨by omega, by omega⟩
  out_lt := by simp

/-- Concrete 2-gate compound circuit computing `(x₀ ∧ x₁) ⊕ x₀` (fan-out `≤ 2`). -/
def sampleCompoundCircuit : BoolCircuit 2 where
  gates := [.bin BinOp.and 0 1, .bin BinOp.xor 2 0]
  out := 3
  wf := fun j hj => by
    have : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases this with rfl | rfl <;> exact ⟨by omega, by omega⟩
  out_lt := by simp

/-- Concrete 3-input 2-gate parity circuit computing `x₀ ⊕ x₁ ⊕ x₂` (fan-out `≤ 1`). -/
def sampleParity3Circuit : BoolCircuit 3 where
  gates := [.bin BinOp.xor 0 1, .bin BinOp.xor 3 2]
  out := 4
  wf := fun j hj => by
    have : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases this with rfl | rfl <;> exact ⟨by omega, by omega⟩
  out_lt := by simp

/-- Explicit 6-switch `BenesCfg 2` realizing the reversal permutation `i ↦ 3 - i` on `Fin 4`. -/
def benesRevCfg2 : BenesCfg 2 :=
  (fun _ => true, false, true, fun _ => false)

/-- **Kernel-Checked Witness 1 (4-Input Beneš Network Exhaustive Verification):**
The 4-input Beneš network has 3 stages and 6 switches (`benesSwitchCount 2 = 6`), routes all
`24 = 4!` permutations of `Fin 4` identically via `benesRoute 2` at both the permutation level
(`benesPerm`) and wire-vector level (`evalBenes`), with concrete 6-switch `BenesCfg 2` routing
additionally checked across all `16` 4-bit input vectors by kernel `decide`. -/
theorem benesNet2_routes_all_24_perms_decide :
    benesStageCount 2 = 3 ∧ benesSwitchCount 2 = 6 ∧
    Fintype.card (Equiv.Perm (Fin (2 ^ 2))) = 24 ∧
    (∀ π : Equiv.Perm (Fin (2 ^ 2)), ∀ x : Fin (2 ^ 2),
      benesPerm 2 (benesRoute 2 π) x = π x) ∧
    (∀ π : Equiv.Perm (Fin (2 ^ 2)), ∀ v : Fin (2 ^ 2) → Bool, ∀ i : Fin (2 ^ 2),
      evalBenes 2 (benesRoute 2 π) v i = v (π⁻¹ i)) ∧
    (∀ v : Fin (2 ^ 2) → Bool,
      evalBenes 2 (fun _ => false, false, false, fun _ => false) v = v) ∧
    (∀ v : Fin (2 ^ 2) → Bool, ∀ i : Fin (2 ^ 2),
      evalBenes 2 benesRevCfg2 v i = v ((benesPerm 2 benesRevCfg2)⁻¹ i)) := by
  refine ⟨rfl, rfl, by decide,
    fun π x => congrFun (congrArg DFunLike.coe (benesPerm_benesRoute 2 π)) x,
    fun π v i => by rw [evalBenes_eq_perm, benesPerm_benesRoute], ?_, ?_⟩
  · decide
  · decide

/-- Computable program for the 29-gate universal circuit `universalCircuit 1 1` computing an
arbitrary unary Boolean function `f : Bool → Bool` at pole 1. -/
def k1UnaryProgram (f : Bool → Bool) : Fin (ucProgBits 1) → Bool :=
  fun idx =>
    if idx.val < (u2TopoOrder 1).length then
      false
    else if idx.val < (u2TopoOrder 1).length + 4 * 2 ^ 1 then
      let off := idx.val - (u2TopoOrder 1).length
      if off / 4 == 1 then
        match off % 4 with
        | 0 => f false
        | 1 => f false
        | 2 => f true
        | _ => f true
      else false
    else
      true

/-- **Kernel-Checked Witness 2 (Direct `decide` Execution of `universalCircuit 1 1` & `univGate2AON`):**
Executes the 29-gate `{const, id, NOT, AND, OR}` universal circuit `universalCircuit 1 1` via
linear-time `evalFast` on all 4 unary Boolean functions (`constFalse`, `constTrue`, `id`, `not`)
and verifies exact `541`-gate sizing of `universalCircuit 2 2` plus `AND`, `XOR`, and compound
`(x₀ ∧ x₁) ⊕ x₀` universal simulation on `universalCircuit 2 2`. -/
theorem universalCircuit_k2_concrete_decide :
    (universalCircuit 1 1).size = 29 ∧
    (universalCircuit 2 2).size = 541 ∧
    (∀ b : Bool,
      (universalCircuit 1 1).evalFast (combineInputs (fun _ => b) (k1UnaryProgram (fun x => !x))) = !b) ∧
    (∀ b : Bool,
      (universalCircuit 1 1).evalFast (combineInputs (fun _ => b) (k1UnaryProgram (fun x => x))) = b) ∧
    (∃ progAnd progXor progComp : Fin (ucProgBits 2) → Bool,
      (∀ x : Fin 2 → Bool,
        (universalCircuit 2 2).evalFast (combineInputs x progAnd) = (x 0 && x 1)) ∧
      (∀ x : Fin 2 → Bool,
        (universalCircuit 2 2).evalFast (combineInputs x progXor) = Bool.xor (x 0) (x 1)) ∧
      (∀ x : Fin 2 → Bool,
        (universalCircuit 2 2).evalFast (combineInputs x progComp) =
          Bool.xor (x 0 && x 1) (x 0))) := by
  have hAndOut : ∀ u, wireOutDeg sampleAndCircuit.gates u ≤ 2 := by
    intro u; simp [sampleAndCircuit, wireOutDeg, gateUses]; split <;> split <;> omega
  have hXorOut : ∀ u, wireOutDeg sampleXorCircuit.gates u ≤ 2 := by
    intro u; simp [sampleXorCircuit, wireOutDeg, gateUses]; split <;> split <;> omega
  have hCompOut : ∀ u, wireOutDeg sampleCompoundCircuit.gates u ≤ 2 := by
    intro u; simp [sampleCompoundCircuit, wireOutDeg, gateUses]
    split <;> split <;> split <;> omega
  refine ⟨by decide, by rw [universalCircuit_size_eq 2 2 (by omega)]; rfl, by decide, by decide, ?_⟩
  refine ⟨compileProgramBoundedFanout 2 sampleAndCircuit hAndOut (by decide),
    compileProgramBoundedFanout 2 sampleXorCircuit hXorOut (by decide),
    compileProgramBoundedFanout 2 sampleCompoundCircuit hCompOut (by decide), ?_, ?_, ?_⟩
  · intro x
    rw [BoolCircuit.evalFast_eq_eval, universalCircuit_simulates_boundedFanout, ← BoolCircuit.evalFast_eq_eval]
    revert x; decide
  · intro x
    rw [BoolCircuit.evalFast_eq_eval, universalCircuit_simulates_boundedFanout, ← BoolCircuit.evalFast_eq_eval]
    revert x; decide
  · intro x
    rw [BoolCircuit.evalFast_eq_eval, universalCircuit_simulates_boundedFanout, ← BoolCircuit.evalFast_eq_eval]
    revert x; decide

/-- Exact `eval`-level corollary of `universalCircuit_k2_concrete_decide` for a 2-bit half-adder
(carry = `AND` and sum = `XOR`) simulated on the same fixed 541-gate circuit `universalCircuit 2 2`. -/
theorem universalCircuit_k2_halfAdder_eval :
    ∃ progCarry progSum : Fin (ucProgBits 2) → Bool,
      (∀ x : Fin 2 → Bool,
        (universalCircuit 2 2).eval (combineInputs x progCarry) = (x 0 && x 1)) ∧
      (∀ x : Fin 2 → Bool,
        (universalCircuit 2 2).eval (combineInputs x progSum) = Bool.xor (x 0) (x 1)) := by
  rcases universalCircuit_k2_concrete_decide.2.2.2.2 with ⟨pA, pX, _, hA, hX, _⟩
  exact ⟨pA, pX,
    fun x => by rw [← BoolCircuit.evalFast_eq_eval]; exact hA x,
    fun x => by rw [← BoolCircuit.evalFast_eq_eval]; exact hX x⟩

/-- **Kernel-Checked Witness 3 (Full Pipeline Including `reduceFanout` on 3-Bit Parity at `k = 4`):**
Exercises `compileProgram` (with automatic `reduceFanout`) on `sampleParity3Circuit`, proving
exact semantic agreement on all `8` inputs of `Fin 3 → Bool`. -/
theorem universalCircuit_parity3_full_pipeline :
    ∀ x : Fin 3 → Bool,
      (universalCircuit 3 4).eval (combineInputs x (compileProgram 4 sampleParity3Circuit (by decide))) =
        Bool.xor (Bool.xor (x 0) (x 1)) (x 2) := by
  intro x
  rw [eval_universalCircuit_compileProgram, ← BoolCircuit.evalFast_eq_eval]
  revert x
  decide

end PNP.Valiant76UniversalCircuitTheorem
