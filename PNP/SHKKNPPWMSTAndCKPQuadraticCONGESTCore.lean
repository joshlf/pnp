/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.CONGESTAliceBobCutSimulationCore
import PNP.IndependentSetAndVertexCoverCNFCore
import PNP.GraphKColoringCNFCore

/-!
# SHKKNPPW Low-Diameter `Ω(√n)` and `FHW` / `ACHK` / `CKP` / `ACHKP` `CONGEST` Lower Bounds

This module constructs explicit graph families in `SimpleGraphSpec` and proves unconditional
randomized `CONGEST` round lower bounds across all three canonical regimes:

1. **SHKKNPPW Low-Diameter Highway/Path-Tree Gadget (`Section 1`):**
   - Formalizes Das Sarma–Holzer–Kor–Korman–Nanongkai–Pandurangan–Peleg–Wattenhofer (*STOC 2011*,
     `doi:10.1145/1993636.1993686`; *SIAM J. Comput.* 2012, `doi:10.1137/11085178X`).
   - Constructs `shkGraph k d` on `k * 2^d + 2^(d+1) - 1` vertices (`k` paths of length `2^d`
     connected vertically to the leaves of a complete binary tree of height `d`), proves
     `GraphDiamLe (shkGraph k d) (2 * d + 2)` (`O(log n)` diameter), and proves the shrinking-cone
     Alice–Bob simulation (`≤ 2 * r * d * B + 1` bits for `r < 2^(d-1)`), yielding the
     unconditional `Ω(√n / (B log n))` round lower bound `shkknppw_congest_sqrt_lb` for `s`-`t`
     connectivity / MST verification even on `O(log n)`-diameter networks.
2. **FHW '12 & ACHK '16 Sparse Diameter `Ω(n / (B log n))` (`Section 2`):**
   - Formalizes Frischknecht–Holzer–Wattenhofer (*SODA 2012*, `doi:10.1137/1.9781611973099.91`)
     and Abboud–Censor-Hillel–Khoury (*DISC 2016*, `doi:10.1007/978-3-662-53426-7_3`).
   - Constructs the sparse bit-gadget graph `achkDiamGraph b x y` on `2 * 2^b + 4 * b + 4` vertices
     with cut capacity `2 * b + 2`, proves `GraphDiamLe (achkDiamGraph b x y) 3 ↔ disjFn (2^b) x y = true`,
     and deduces the unconditional `Ω(n / (B log n))` sparse-diameter round lower bound.
3. **CKP '17 & ACHKP '21 Quadratic `Ω(n² / (B log n))` Lower Bounds (`Section 3`):**
   - Formalizes Censor-Hillel–Khoury–Paz (*DISC 2017*, `doi:10.4230/LIPIcs.DISC.2017.10`) and
     Abboud–Censor-Hillel–Khoury–Paz (*ACM Trans. Algorithms* 2021, `doi:10.1145/3469834`).
   - Proves exact `Ω(n² / (B log n))` `CONGEST` lower bounds **strictly** for:
     * **Maximum Independent Set (`MaxIS`) & Minimum Vertex Cover (`MVC`)** via the `4 * log₂ k`-cut
       split-`C_4` clique-and-bit-gadget graph `ckpSplitGraph b x y`;
     * **`3`-Coloring / Exact `χ`-Coloring** via the `(2 * log₂ k + 4)`-cut binary-tree selector
       graph `ckp3ColorGraph b x y`;
     * **CKP '17's explicit polynomial-time (`in-P`) Weighted `8`-Cycle of Exact Target Weight**
       via the `2`-cut 8-partite graph `ckpWeighted8CycleGraph k x y` (`Ω(n² / B)`).
   - Explicitly proves the **unweighted-`C_8` scope guard**
     (`ckpWeighted8Cycle_has_unweighted_C8_even_when_disjoint`), establishing that unweighted `C_8`
     is already present on disjoint instances and therefore does not inherit the quadratic lower
     bound (just as diameter remains `Ω(n / (B log n))`, not quadratic).
4. **Choice-Free Finite `decide` Witnesses (`Section 4`):**
   - Concrete finite witnesses for `shkGraph` diameter, `achkDiamGraph` `diam ≤ 3` vs `diam ≥ 4`,
     and `ckpWeighted8CycleGraph` weighted vs unweighted `C_8` separation.
-/

namespace PNP.SHKKNPPWMSTAndCKPQuadraticCONGESTCore

open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IndependentSetAndVertexCoverCNFCore (IsIndSet HasIndSet IsVertexCover HasVertexCover
  hasVertexCover_iff_hasIndSet_sub)
open PNP.GraphKColoringCNFCore (IsKColorable)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.CommunicationComplexityClassesCore (PubRandProtocol countFin HasBPPCost negFn)
open PNP.GPWQueryToCommClassLiftingCore (disjFn intersectFn negFn_disjFn)
open PNP.RW92DisjointnessToMatchingRedCore (disjFn_eq_true_iff razborov_disj_linear)
open PNP.CONGESTAliceBobCutSimulationCore

/-! ## Section 1: Graph Distance, Indexing Utilities, & SHKKNPPW `Ω(√n / (B log n))` Gadget -/

/-- Step-bounded graph reachability: there is a walk of length at most `t` from `u` to `v` in `G`. -/
def GraphDistLe {n : Nat} (G : SimpleGraphSpec n) : Nat → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | t + 1, u, v => GraphDistLe G t u v ∨ ∃ w : Fin n, G.adj u w = true ∧ GraphDistLe G t w v

/-- Reflexivity of `GraphDistLe`: every vertex reaches itself in `t` steps. -/
theorem graphDistLe_refl {n : Nat} (G : SimpleGraphSpec n) (u : Fin n) :
    ∀ t : Nat, GraphDistLe G t u u
  | 0 => rfl
  | t + 1 => Or.inl (graphDistLe_refl G u t)

/-- Monotonicity of `GraphDistLe` in the step budget. -/
theorem graphDistLe_mono {n : Nat} (G : SimpleGraphSpec n) {t₁ t₂ : Nat} (h : t₁ ≤ t₂)
    {u v : Fin n} (hd : GraphDistLe G t₁ u v) : GraphDistLe G t₂ u v := by
  induction h with
  | refl => exact hd
  | step _ ih => exact Or.inl ih

/-- Single-edge reachability gives `GraphDistLe G 1 u v`. -/
theorem graphDistLe_one_of_adj {n : Nat} (G : SimpleGraphSpec n) {u v : Fin n}
    (hadj : G.adj u v = true) : GraphDistLe G 1 u v :=
  Or.inr ⟨v, hadj, rfl⟩

/-- Appending one edge at the right end of a walk increases step budget by `1`. -/
theorem graphDistLe_step_right {n : Nat} (G : SimpleGraphSpec n) :
    ∀ {t : Nat} {u w v : Fin n},
      GraphDistLe G t u w → G.adj w v = true → GraphDistLe G (t + 1) u v
  | 0, _, _, _, rfl, hadj => Or.inr ⟨_, hadj, rfl⟩
  | _ + 1, _, _, _, Or.inl h, hadj => Or.inl (graphDistLe_step_right G h hadj)
  | _ + 1, _, _, _, Or.inr ⟨z, huz, hzw⟩, hadj =>
      Or.inr ⟨z, huz, graphDistLe_step_right G hzw hadj⟩

/-- Symmetry of `GraphDistLe` (undirected walks reverse). -/
theorem graphDistLe_symm {n : Nat} (G : SimpleGraphSpec n) :
    ∀ {t : Nat} {u v : Fin n}, GraphDistLe G t u v → GraphDistLe G t v u
  | 0, _, _, h => h.symm
  | _ + 1, _, _, Or.inl h => Or.inl (graphDistLe_symm G h)
  | _ + 1, u, _, Or.inr ⟨w, hadj, hrest⟩ =>
      graphDistLe_step_right G (graphDistLe_symm G hrest) ((G.symm u w) ▸ hadj)

/-- Triangle inequality for `GraphDistLe`: walks of length `≤ t₁` and `≤ t₂` compose to `≤ t₁ + t₂`. -/
theorem graphDistLe_trans {n : Nat} (G : SimpleGraphSpec n) :
    ∀ {t₁ t₂ : Nat} {u v w : Fin n},
      GraphDistLe G t₁ u v → GraphDistLe G t₂ v w → GraphDistLe G (t₁ + t₂) u w
  | 0, _, _, _, _, rfl, h2 => by simpa using h2
  | t₁ + 1, t₂, _, _, _, Or.inl h1, h2 => by
      rw [Nat.succ_add]; exact Or.inl (graphDistLe_trans G h1 h2)
  | t₁ + 1, t₂, _, _, _, Or.inr ⟨z, huz, hzv⟩, h2 => by
      rw [Nat.succ_add]; exact Or.inr ⟨z, huz, graphDistLe_trans G hzv h2⟩

/-- Graph diameter bound: every pair of vertices is connected by a walk of length at most `D`. -/
def GraphDiamLe {n : Nat} (G : SimpleGraphSpec n) (D : Nat) : Prop :=
  ∀ u v : Fin n, GraphDistLe G D u v

/-- Computable Boolean decision procedure for `GraphDistLe G t u v`. -/
def graphDistLeBool {n : Nat} (G : SimpleGraphSpec n) : Nat → Fin n → Fin n → Bool
  | 0, u, v => decide (u = v)
  | t + 1, u, v =>
      graphDistLeBool G t u v ||
        (List.finRange n).any (fun w => G.adj u w && graphDistLeBool G t w v)

/-- Soundness and completeness of `graphDistLeBool`. -/
theorem graphDistLeBool_eq_true_iff {n : Nat} (G : SimpleGraphSpec n) :
    ∀ (t : Nat) (u v : Fin n), graphDistLeBool G t u v = true ↔ GraphDistLe G t u v
  | 0, u, v => by simp [graphDistLeBool, GraphDistLe]
  | t + 1, u, v => by
      dsimp only [graphDistLeBool, GraphDistLe]
      rw [Bool.or_eq_true, List.any_eq_true, graphDistLeBool_eq_true_iff G t u v]
      constructor
      · rintro (h | ⟨w, _, hw⟩)
        · exact Or.inl h
        · rw [Bool.and_eq_true, graphDistLeBool_eq_true_iff G t w v] at hw
          exact Or.inr ⟨w, hw.1, hw.2⟩
      · rintro (h | ⟨w, hadj, hw⟩)
        · exact Or.inl h
        · refine Or.inr ⟨w, List.mem_finRange w, ?_⟩
          rw [Bool.and_eq_true, graphDistLeBool_eq_true_iff G t w v]
          exact ⟨hadj, hw⟩

/-- Computable Boolean decision procedure for `GraphDiamLe G D`. -/
def graphDiamLeBool {n : Nat} (G : SimpleGraphSpec n) (D : Nat) : Bool :=
  (List.finRange n).all (fun u => (List.finRange n).all (fun v => graphDistLeBool G D u v))

/-- Soundness and completeness of `graphDiamLeBool`. -/
theorem graphDiamLeBool_eq_true_iff {n : Nat} (G : SimpleGraphSpec n) (D : Nat) :
    graphDiamLeBool G D = true ↔ GraphDiamLe G D := by
  dsimp only [graphDiamLeBool, GraphDiamLe]
  simp only [List.all_eq_true, graphDistLeBool_eq_true_iff]
  exact ⟨fun h u v => h u (List.mem_finRange u) v (List.mem_finRange v),
         fun h u _ v _ => h u v⟩

/-- Transfers a symmetric irreflexive adjacency function on a finite type `V ≃ Fin N` to a
`SimpleGraphSpec N`. -/
def graphOfEquiv {V : Type} {N : Nat} (e : V ≃ Fin N) (adj : V → V → Bool)
    (hsymm : ∀ a b, adj a b = adj b a) (hirrefl : ∀ a, adj a a = false) : SimpleGraphSpec N where
  adj u v := adj (e.symm u) (e.symm v)
  symm u v := hsymm (e.symm u) (e.symm v)
  irrefl u := hirrefl (e.symm u)

/-- Pair-to-linear bijection `(i, j) ↦ i * k + j` on `Fin k × Fin k → Fin (k * k)`. -/
def pairIdx {k : Nat} (i j : Fin k) : Fin (k * k) :=
  ⟨i.val * k + j.val, by
    calc i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * k := by rw [Nat.succ_mul]
      _ ≤ k * k := Nat.mul_le_mul_right k i.isLt⟩

/-- Row extraction from a linear `Fin (k * k)` index. -/
def unpairFst {k : Nat} (hk : 0 < k) (idx : Fin (k * k)) : Fin k :=
  ⟨idx.val / k, (Nat.div_lt_iff_lt_mul hk).mpr idx.isLt⟩

/-- Column extraction from a linear `Fin (k * k)` index. -/
def unpairSnd {k : Nat} (hk : 0 < k) (idx : Fin (k * k)) : Fin k :=
  ⟨idx.val % k, Nat.mod_lt idx.val hk⟩

/-- `pairIdx (unpairFst hk idx) (unpairSnd hk idx) = idx`. -/
theorem pairIdx_unpair {k : Nat} (hk : 0 < k) (idx : Fin (k * k)) :
    pairIdx (unpairFst hk idx) (unpairSnd hk idx) = idx := by
  apply Fin.ext
  dsimp only [pairIdx, unpairFst, unpairSnd]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod idx.val k

/-- Characterization of `intersectFn (k * k) x y = true` in terms of pair indices `(i, j)`. -/
theorem intersectFn_pair_eq_true_iff {k : Nat} (hk : 0 < k) (x y : Fin (k * k) → Bool) :
    intersectFn (k * k) x y = true ↔ ∃ i j : Fin k, x (pairIdx i j) = true ∧ y (pairIdx i j) = true := by
  have hneg : intersectFn (k * k) x y = !disjFn (k * k) x y := by
    rw [← negFn_disjFn]; rfl
  rw [hneg, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, disjFn_eq_true_iff]
  push Not
  constructor
  · rintro ⟨idx, hx, hy⟩
    refine ⟨unpairFst hk idx, unpairSnd hk idx, ?_, ?_⟩
    · rwa [pairIdx_unpair hk idx]
    · rwa [pairIdx_unpair hk idx]
  · rintro ⟨i, j, hx, hy⟩
    exact ⟨pairIdx i j, hx, hy⟩

/-- Distinct `b`-bit naturals `i ≠ j` (< `2 ^ b`) disagree on at least one bit position `r < b`. -/
theorem exists_testBit_ne {b : Nat} {i j : Fin (2 ^ b)} (hne : i ≠ j) :
    ∃ r : Fin b, i.val.testBit r.val ≠ j.val.testBit r.val := by
  by_contra hall
  push Not at hall
  apply hne
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < b
  · exact hall ⟨r, hr⟩
  · have hlt_i : i.val < 2 ^ r := Nat.lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    have hlt_j : j.val < 2 ^ r := Nat.lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt_i, Nat.testBit_lt_two_pow hlt_j]

/-! ### 1.1 SHKKNPPW Highway/Path-Tree Graph `shkGraph k d` & `O(log n)` Diameter -/

/-- Total vertex count of the SHKKNPPW highway-tree graph `G(k, d)`:
`k` horizontal paths of `2^d` vertices plus `2^(d+1) - 1` binary tree vertices. -/
abbrev shkVerts (k d : Nat) : Nat := k * 2 ^ d + (2 ^ (d + 1) - 1)

/-- Vertex index of path node `P(i, j)` (`i ∈ Fin k`, `j ∈ Fin (2^d)`). -/
def shkPathVert (k d : Nat) (i : Fin k) (j : Fin (2 ^ d)) : Fin (shkVerts k d) :=
  ⟨i.val * 2 ^ d + j.val, by
    dsimp only [shkVerts]
    have h1 : i.val * 2 ^ d + j.val < k * 2 ^ d := by
      calc i.val * 2 ^ d + j.val < i.val * 2 ^ d + 2 ^ d := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * 2 ^ d := by rw [Nat.succ_mul]
        _ ≤ k * 2 ^ d := Nat.mul_le_mul_right _ i.isLt
    omega⟩

/-- Vertex index of heap-indexed binary tree node `p` (`1 ≤ p < 2^(d+1)`). -/
def shkTreeVert (k d : Nat) (p : Nat) (hp1 : 1 ≤ p) (hplt : p < 2 ^ (d + 1)) : Fin (shkVerts k d) :=
  ⟨k * 2 ^ d + (p - 1), by dsimp only [shkVerts]; omega⟩

/-- Adjacency predicate of `shkGraph k d`:
1. Horizontal path edges `P(i, j) — P(i, j + 1)`;
2. Complete binary tree parent-child edges `p — (2 * p)` and `p — (2 * p + 1)`;
3. Vertical leaf-to-column edges `P(i, j) — leaf(j)` (`p = 2^d + j`). -/
def shkAdj (k d : Nat) (u v : Fin (shkVerts k d)) : Bool :=
  if u.val < k * 2 ^ d && v.val < k * 2 ^ d then
    decide (u.val / 2 ^ d = v.val / 2 ^ d ∧
      (u.val % 2 ^ d + 1 = v.val % 2 ^ d ∨ v.val % 2 ^ d + 1 = u.val % 2 ^ d))
  else if k * 2 ^ d ≤ u.val && k * 2 ^ d ≤ v.val then
    decide (((u.val - k * 2 ^ d + 1) < 2 ^ d ∧
              (v.val - k * 2 ^ d + 1 = 2 * (u.val - k * 2 ^ d + 1) ∨
               v.val - k * 2 ^ d + 1 = 2 * (u.val - k * 2 ^ d + 1) + 1)) ∨
            ((v.val - k * 2 ^ d + 1) < 2 ^ d ∧
              (u.val - k * 2 ^ d + 1 = 2 * (v.val - k * 2 ^ d + 1) ∨
               u.val - k * 2 ^ d + 1 = 2 * (v.val - k * 2 ^ d + 1) + 1)))
  else if u.val < k * 2 ^ d && k * 2 ^ d ≤ v.val then
    decide (v.val - k * 2 ^ d + 1 = 2 ^ d + u.val % 2 ^ d)
  else
    decide (u.val - k * 2 ^ d + 1 = 2 ^ d + v.val % 2 ^ d)

/-- The SHKKNPPW low-diameter highway/path-tree graph `G(k, d)` as a `SimpleGraphSpec`. -/
def shkGraph (k d : Nat) : SimpleGraphSpec (shkVerts k d) where
  adj := shkAdj k d
  symm u v := by
    dsimp only [shkAdj]
    by_cases hu : u.val < k * 2 ^ d <;> by_cases hv : v.val < k * 2 ^ d
    · simp only [hu, hv, decide_true, Bool.and_self, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
      constructor <;> rintro ⟨h1, h2 | h2⟩
      · exact ⟨h1.symm, Or.inr h2⟩
      · exact ⟨h1.symm, Or.inl h2⟩
      · exact ⟨h1.symm, Or.inr h2⟩
      · exact ⟨h1.symm, Or.inl h2⟩
    · have hv' : k * 2 ^ d ≤ v.val := Nat.le_of_not_lt hv
      have hu' : ¬ k * 2 ^ d ≤ u.val := Nat.not_le_of_lt hu
      simp [hu, hv, hu', hv']
    · have hu' : k * 2 ^ d ≤ u.val := Nat.le_of_not_lt hu
      have hv' : ¬ k * 2 ^ d ≤ v.val := Nat.not_le_of_lt hv
      simp [hu, hv, hu', hv']
    · have hu' : k * 2 ^ d ≤ u.val := Nat.le_of_not_lt hu
      have hv' : k * 2 ^ d ≤ v.val := Nat.le_of_not_lt hv
      simp only [hu, hv, hu', hv', decide_false, decide_true, Bool.and_self, Bool.false_eq_true,
        ↓reduceIte]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
      exact ⟨Or.symm, Or.symm⟩
  irrefl u := by
    dsimp only [shkAdj]
    by_cases hu : u.val < k * 2 ^ d
    · simp only [hu, decide_true, Bool.and_self, ↓reduceIte, decide_eq_false_iff_not]; omega
    · have hu' : k * 2 ^ d ≤ u.val := Nat.le_of_not_lt hu
      simp only [hu, hu', decide_false, decide_true, Bool.and_self, Bool.false_eq_true,
        ↓reduceIte, decide_eq_false_iff_not]
      omega

/-- Every tree node `p ∈ [1, 2^(d+1))` reaches the root `p = 1` in at most `steps` hops when
`p < 2 ^ (steps + 1)`. -/
theorem shkGraph_tree_to_root (k d : Nat) :
    ∀ (steps p : Nat) (hp1 : 1 ≤ p) (hplt : p < 2 ^ (d + 1)),
      p < 2 ^ (steps + 1) →
      GraphDistLe (shkGraph k d) steps (shkTreeVert k d p hp1 hplt)
        (shkTreeVert k d 1 (Nat.le_refl 1)
          (by have : 1 ≤ 2 ^ d := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega))
  | 0, p, _, _, hbound => by
      have hp : p = 1 := by simp at hbound; omega
      subst hp; exact graphDistLe_refl _ _ 0
  | steps + 1, p, hp1, hplt, hbound => by
      by_cases h1 : p = 1
      · subst h1; exact graphDistLe_refl _ _ _
      · have hq1 : 1 ≤ p / 2 := by omega
        have hqlt : p / 2 < 2 ^ (d + 1) := by omega
        have hqbd : p / 2 < 2 ^ (steps + 1) := by rw [Nat.pow_succ] at hbound; omega
        have hadj : (shkGraph k d).adj (shkTreeVert k d p hp1 hplt)
            (shkTreeVert k d (p / 2) hq1 hqlt) = true := by
          dsimp only [shkGraph, shkAdj, shkTreeVert]
          have hnot : ¬ (k * 2 ^ d + (p - 1) < k * 2 ^ d) := by omega
          have hle1 : k * 2 ^ d ≤ k * 2 ^ d + (p - 1) := by omega
          have hle2 : k * 2 ^ d ≤ k * 2 ^ d + (p / 2 - 1) := by omega
          simp only [hnot, hle1, hle2, decide_false, decide_true, Bool.false_and, Bool.and_self,
            Bool.false_eq_true, ↓reduceIte, decide_eq_true_iff]
          right
          have hqL : p / 2 < 2 ^ d := by rw [Nat.pow_succ] at hplt; omega
          have hdiv : p = 2 * (p / 2) ∨ p = 2 * (p / 2) + 1 := by omega
          omega
        exact Or.inr ⟨shkTreeVert k d (p / 2) hq1 hqlt, hadj,
          shkGraph_tree_to_root k d steps (p / 2) hq1 hqlt hqbd⟩

/-- **SHKKNPPW Low-Diameter Theorem (`shkGraph_diam_le`):**
`shkGraph k d` has diameter at most `2 * d + 2 = O(log n)` for every `k` and `d`. -/
theorem shkGraph_diam_le (k d : Nat) : GraphDiamLe (shkGraph k d) (2 * d + 2) := by
  have hroot_lt : 1 < 2 ^ (d + 1) := by
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
  let root := shkTreeVert k d 1 (Nat.le_refl 1) hroot_lt
  have htoRoot : ∀ u : Fin (shkVerts k d), GraphDistLe (shkGraph k d) (d + 1) u root := by
    intro u
    by_cases hu : u.val < k * 2 ^ d
    · let j := u.val % 2 ^ d
      have hj : j < 2 ^ d := Nat.mod_lt u.val (Nat.two_pow_pos d)
      have hp1 : 1 ≤ 2 ^ d + j := by have := Nat.one_le_two_pow (n := d); omega
      have hplt : 2 ^ d + j < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
      let leaf := shkTreeVert k d (2 ^ d + j) hp1 hplt
      have hadj : (shkGraph k d).adj u leaf = true := by
        dsimp only [shkGraph, shkAdj, leaf, shkTreeVert]
        have hvnot : ¬ k * 2 ^ d + (2 ^ d + j - 1) < k * 2 ^ d := by omega
        have hvle : k * 2 ^ d ≤ k * 2 ^ d + (2 ^ d + j - 1) := by omega
        have hunot : ¬ k * 2 ^ d ≤ u.val := by omega
        simp only [hu, hvnot, hvle, hunot, decide_true, decide_false, Bool.and_false,
          Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_iff]
        dsimp only [j]; have := Nat.one_le_two_pow (n := d); omega
      exact Or.inr ⟨leaf, hadj, shkGraph_tree_to_root k d d (2 ^ d + j) hp1 hplt hplt⟩
    · have hu_lt : u.val < k * 2 ^ d + (2 ^ (d + 1) - 1) := u.isLt
      have hp1 : 1 ≤ u.val - k * 2 ^ d + 1 := by omega
      have hplt : u.val - k * 2 ^ d + 1 < 2 ^ (d + 1) := by omega
      have heq : shkTreeVert k d (u.val - k * 2 ^ d + 1) hp1 hplt = u := by
        apply Fin.ext; dsimp only [shkTreeVert]; omega
      rw [← heq]
      exact graphDistLe_mono _ (Nat.le_succ d)
        (shkGraph_tree_to_root k d d (u.val - k * 2 ^ d + 1) hp1 hplt hplt)
  intro u v
  have hsum := graphDistLe_trans (shkGraph k d) (htoRoot u) (graphDistLe_symm (shkGraph k d) (htoRoot v))
  have hlen : d + 1 + (d + 1) = 2 * d + 2 := by omega
  rwa [hlen] at hsum

/-! ### 1.2 SHKKNPPW Shrinking-Cone Simulation & `Ω(√n / (B log n))` Lower Bound -/

/-- Left endpoint of the dyadic leaf interval covered by heap-indexed tree node `p` at depth `d`. -/
def shkLeft (d p : Nat) : Nat := (p - 2 ^ Nat.log 2 p) * 2 ^ (d - Nat.log 2 p)

/-- Right endpoint (exclusive) of the dyadic leaf interval covered by tree node `p` at depth `d`. -/
def shkRight (d p : Nat) : Nat := (p - 2 ^ Nat.log 2 p + 1) * 2 ^ (d - Nat.log 2 p)

/-- Leaf interval of a leaf `p = 2^d + j` (`j < 2^d`): `[j, j + 1)`. -/
theorem shkLeaf_interval (d j : Nat) (hj : j < 2 ^ d) :
    shkLeft d (2 ^ d + j) = j ∧ shkRight d (2 ^ d + j) = j + 1 := by
  have hlog : Nat.log 2 (2 ^ d + j) = d := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by have := Nat.one_le_two_pow (n := d); omega)
        (by rw [Nat.pow_succ]; omega))
    · exact Nat.le_log_of_pow_le (by decide) (by omega)
  simp [shkLeft, shkRight, hlog]

/-- Child interval relations for any internal tree node `1 ≤ p < 2^d`. -/
theorem shkChild_intervals (d p : Nat) (hp1 : 1 ≤ p) (hplt : p < 2 ^ d) :
    shkLeft d (2 * p) = shkLeft d p ∧
    shkRight d (2 * p + 1) = shkRight d p ∧
    shkRight d (2 * p) = shkLeft d (2 * p + 1) ∧
    shkLeft d p < shkLeft d (2 * p + 1) ∧
    shkRight d (2 * p) < shkRight d p := by
  have hp0 : p ≠ 0 := by omega
  have hge : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 hp0
  have hlt_s : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by decide) p
  have hlog_lt : Nat.log 2 p < d := Nat.log_lt_of_lt_pow hp0 hplt
  have hlog2p : Nat.log 2 (2 * p) = Nat.log 2 p + 1 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [Nat.pow_succ]; omega))
    · exact Nat.le_log_of_pow_le (by decide) (by rw [Nat.pow_succ]; omega)
  have hlog2p1 : Nat.log 2 (2 * p + 1) = Nat.log 2 p + 1 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [Nat.pow_succ]; omega))
    · exact Nat.le_log_of_pow_le (by decide) (by rw [Nat.pow_succ]; omega)
  have hpow_step : 2 ^ (d - Nat.log 2 p) = 2 * 2 ^ (d - (Nat.log 2 p + 1)) := by
    have : d - Nat.log 2 p = (d - (Nat.log 2 p + 1)) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < 2 ^ (d - (Nat.log 2 p + 1)) := Nat.two_pow_pos _
  dsimp only [shkLeft, shkRight]
  rw [hlog2p, hlog2p1, hpow_step]
  have hsub2p : 2 * p - 2 ^ (Nat.log 2 p + 1) = 2 * (p - 2 ^ Nat.log 2 p) := by
    rw [Nat.pow_succ]; omega
  have hsub2p1 : 2 * p + 1 - 2 ^ (Nat.log 2 p + 1) = 2 * (p - 2 ^ Nat.log 2 p) + 1 := by
    rw [Nat.pow_succ]; omega
  rw [hsub2p, hsub2p1]
  refine ⟨by ring, by ring, by ring, by nlinarith, by nlinarith⟩

/-- Alice's active-cone predicate at round `t`: path nodes with `j < 2^d - 1 - t` and tree nodes
whose leaf interval starts strictly before `2^d - 1 - t`. -/
def shkAliceActive (k d t : Nat) (v : Fin (shkVerts k d)) : Bool :=
  if v.val < k * 2 ^ d then decide (v.val % 2 ^ d < 2 ^ d - 1 - t)
  else decide (shkLeft d (v.val - k * 2 ^ d + 1) < 2 ^ d - 1 - t)

/-- Bob's active-cone predicate at round `t`: path nodes with `j ≥ t + 1` and tree nodes whose
leaf interval ends strictly after `t + 1`. -/
def shkBobActive (k d t : Nat) (v : Fin (shkVerts k d)) : Bool :=
  if v.val < k * 2 ^ d then decide (t + 1 ≤ v.val % 2 ^ d)
  else decide (t + 1 < shkRight d (v.val - k * 2 ^ d + 1))

/-- Unique level-`h` parent straddling Alice's right cone boundary `M = 2^d - 1 - t`. -/
def shkAliceBoundaryParent (d t h : Nat) : Nat :=
  2 ^ h + (2 ^ d - 1 - t - 1) / 2 ^ (d - h)

/-- Unique level-`h` parent straddling Bob's left cone boundary `m = t + 1`. -/
def shkBobBoundaryParent (d t h : Nat) : Nat :=
  2 ^ h + (t + 1) / 2 ^ (d - h)

/-- Uniqueness of Alice's level-`h` boundary parent. -/
theorem shkAliceBoundary_unique (d t p : Nat) (hp1 : 1 ≤ p) (hplt : p < 2 ^ d)
    (hM : 1 ≤ 2 ^ d - 1 - t)
    (hL : shkLeft d p < 2 ^ d - 1 - t) (hMid : 2 ^ d - 1 - t ≤ shkLeft d (2 * p + 1)) :
    p = shkAliceBoundaryParent d t (Nat.log 2 p) := by
  have hge : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by omega)
  have hci := shkChild_intervals d p hp1 hplt
  have hRgt : 2 ^ d - 1 - t < shkRight d p := by omega
  dsimp only [shkLeft, shkRight] at hL hRgt
  dsimp only [shkAliceBoundaryParent]
  set h := Nat.log 2 p
  set S := 2 ^ (d - h)
  have hS : 0 < S := Nat.two_pow_pos _
  set q := p - 2 ^ h
  have hq1 : q * S ≤ 2 ^ d - 1 - t - 1 := by omega
  have hq2 : 2 ^ d - 1 - t - 1 < (q + 1) * S := by
    have : (q + 1) * S = q * S + S := by ring
    omega
  have hdiv : (2 ^ d - 1 - t - 1) / S = q :=
    le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hS).mpr hq2))
      ((Nat.le_div_iff_mul_le hS).mpr hq1)
  omega

/-- Uniqueness of Bob's level-`h` boundary parent. -/
theorem shkBobBoundary_unique (d t p : Nat) (hp1 : 1 ≤ p) (hplt : p < 2 ^ d)
    (hMid : shkRight d (2 * p) ≤ t + 1) (hR : t + 1 < shkRight d p) :
    p = shkBobBoundaryParent d t (Nat.log 2 p) := by
  have hge : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by omega)
  have hci := shkChild_intervals d p hp1 hplt
  have hLle : shkLeft d p ≤ t + 1 := by omega
  dsimp only [shkLeft, shkRight] at hLle hR
  dsimp only [shkBobBoundaryParent]
  set h := Nat.log 2 p
  set S := 2 ^ (d - h)
  have hS : 0 < S := Nat.two_pow_pos _
  set q := p - 2 ^ h
  have hdiv : (t + 1) / S = q :=
    le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hS).mpr hR))
      ((Nat.le_div_iff_mul_le hS).mpr hLle)
  omega

/-- SHKKNPPW local input assignment encoding `x` at `P(i, 0)` and `y` at `P(i, 2^d - 1)`. -/
def shkInp (k d : Nat) (x y : Fin k → Bool) (v : Fin (shkVerts k d)) : Bool :=
  if hv : v.val < k * 2 ^ d then
    have hi : v.val / 2 ^ d < k := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr hv
    if v.val % 2 ^ d = 0 then x ⟨v.val / 2 ^ d, hi⟩
    else if v.val % 2 ^ d = 2 ^ d - 1 then y ⟨v.val / 2 ^ d, hi⟩
    else false
  else false

/-- Alice's view of `shkInp` (depends only on `x`; exact on `shkAliceActive k d 0`). -/
def shkInpA (k d : Nat) (x : Fin k → Bool) (v : Fin (shkVerts k d)) : Bool :=
  if hv : v.val < k * 2 ^ d then
    have hi : v.val / 2 ^ d < k := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr hv
    if v.val % 2 ^ d = 0 then x ⟨v.val / 2 ^ d, hi⟩ else false
  else false

/-- Bob's view of `shkInp` (depends only on `y`; exact on `shkBobActive k d 0`). -/
def shkInpB (k d : Nat) (y : Fin k → Bool) (v : Fin (shkVerts k d)) : Bool :=
  if hv : v.val < k * 2 ^ d then
    have hi : v.val / 2 ^ d < k := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr hv
    if v.val % 2 ^ d = 2 ^ d - 1 then y ⟨v.val / 2 ^ d, hi⟩ else false
  else false

/-- One round of SHKKNPPW shrinking-cone boundary messages (`d` messages each way). -/
abbrev SHKConeRound (d B : Nat) := (Fin d → CONGESTMsg B) × (Fin d → CONGESTMsg B)

/-- Alice's shrinking-cone simulated state at round `t`. -/
def shkSimA {k d B : Nat} {State : Fin (shkVerts k d) → Type}
    (P : CONGESTProtocol (shkVerts k d) B State (fun _ => Bool) (fun _ => Bool))
    (x : Fin k → Bool) :
    Nat → List (SHKConeRound d B) → (v : Fin (shkVerts k d)) → State v
  | 0, _, v => P.init v ((shkGraph k d).adj v) (shkInpA k d x v)
  | t + 1, hist, v =>
      let prev := shkSimA P x t hist
      let bVec : Fin d → CONGESTMsg B :=
        match hist[t]? with | some (_, bv) => bv | none => fun _ _ => false
      P.step t v ((shkGraph k d).adj v) (prev v) (fun u =>
        if (shkGraph k d).adj u v then
          if shkAliceActive k d t u then some (P.msg t u v (prev u))
          else
            let h := Nat.log 2 (v.val - k * 2 ^ d + 1)
            if hh : h < d then some (bVec ⟨h, hh⟩) else some (fun _ => false)
        else none)

/-- Bob's shrinking-cone simulated state at round `t`. -/
def shkSimB {k d B : Nat} {State : Fin (shkVerts k d) → Type}
    (P : CONGESTProtocol (shkVerts k d) B State (fun _ => Bool) (fun _ => Bool))
    (y : Fin k → Bool) :
    Nat → List (SHKConeRound d B) → (v : Fin (shkVerts k d)) → State v
  | 0, _, v => P.init v ((shkGraph k d).adj v) (shkInpB k d y v)
  | t + 1, hist, v =>
      let prev := shkSimB P y t hist
      let aVec : Fin d → CONGESTMsg B :=
        match hist[t]? with | some (av, _) => av | none => fun _ _ => false
      P.step t v ((shkGraph k d).adj v) (prev v) (fun u =>
        if (shkGraph k d).adj u v then
          if shkBobActive k d t u then some (P.msg t u v (prev u))
          else
            let h := Nat.log 2 (v.val - k * 2 ^ d + 1)
            if hh : h < d then some (aVec ⟨h, hh⟩) else some (fun _ => false)
        else none)

/-- Appending future cone rounds does not alter `shkSimA` at earlier rounds. -/
theorem shkSimA_append {k d B : Nat} {State : Fin (shkVerts k d) → Type}
    (P : CONGESTProtocol (shkVerts k d) B State (fun _ => Bool) (fun _ => Bool))
    (x : Fin k → Bool) :
    ∀ (t : Nat) (hist extra : List (SHKConeRound d B)),
      t ≤ hist.length → shkSimA P x t (hist ++ extra) = shkSimA P x t hist
  | 0, _, _, _ => rfl
  | t + 1, hist, extra, ht => by
      funext v; dsimp only [shkSimA]
      have hlt : t < hist.length := Nat.lt_of_succ_le ht
      rw [shkSimA_append P x t hist extra (Nat.le_of_lt hlt), List.getElem?_append_left hlt]

/-- Appending future cone rounds does not alter `shkSimB` at earlier rounds. -/
theorem shkSimB_append {k d B : Nat} {State : Fin (shkVerts k d) → Type}
    (P : CONGESTProtocol (shkVerts k d) B State (fun _ => Bool) (fun _ => Bool))
    (y : Fin k → Bool) :
    ∀ (t : Nat) (hist extra : List (SHKConeRound d B)),
      t ≤ hist.length → shkSimB P y t (hist ++ extra) = shkSimB P y t hist
  | 0, _, _, _ => rfl
  | t + 1, hist, extra, ht => by
      funext v; dsimp only [shkSimB]
      have hlt : t < hist.length := Nat.lt_of_succ_le ht
      rw [shkSimB_append P y t hist extra (Nat.le_of_lt hlt), List.getElem?_append_left hlt]

/-- Safe lookup of the `p`-th heap tree vertex in `shkGraph k d`. -/
def shkTreeVertOpt (k d p : Nat) : Option (Fin (shkVerts k d)) :=
  if hp : 1 ≤ p ∧ p < 2 ^ (d + 1) then some (shkTreeVert k d p hp.1 hp.2) else none

/-- True cone-boundary message pair emitted at round `t`. -/
def shkTrueConeRound {k d B : Nat} {State : Fin (shkVerts k d) → Type}
    (P : CONGESTProtocol (shkVerts k d) B State (fun _ => Bool) (fun _ => Bool))
    (x y : Fin k → Bool) (t : Nat) : SHKConeRound d B :=
  let st := P.runState (shkGraph k d) (shkInp k d x y) t
  (fun h =>
      let p := shkBobBoundaryParent d t h.val
      match shkTreeVertOpt k d (2 * p), shkTreeVertOpt k d p with
      | some u, some v => P.msg t u v (st u)
      | _, _ => fun _ => false,
   fun h =>
      let p := shkAliceBoundaryParent d t h.val
      match shkTreeVertOpt k d (2 * p + 1), shkTreeVertOpt k d p with
      | some u, some v => P.msg t u v (st u)
      | _, _ => fun _ => false)

/-- Chronological list of the first `t` true cone-boundary rounds. -/
def shkTrueConeHist {k d B : Nat} {State : Fin (shkVerts k d) → Type}
    (P : CONGESTProtocol (shkVerts k d) B State (fun _ => Bool) (fun _ => Bool))
    (x y : Fin k → Bool) : Nat → List (SHKConeRound d B)
  | 0 => []
  | t + 1 => shkTrueConeHist P x y t ++ [shkTrueConeRound P x y t]

/-- Length of `shkTrueConeHist` after `t` rounds is `t`. -/
@[simp] theorem shkTrueConeHist_length {k d B : Nat} {State : Fin (shkVerts k d) → Type}
    (P : CONGESTProtocol (shkVerts k d) B State (fun _ => Bool) (fun _ => Bool))
    (x y : Fin k → Bool) : ∀ t, (shkTrueConeHist P x y t).length = t
  | 0 => rfl
  | t + 1 => by simp [shkTrueConeHist, shkTrueConeHist_length P x y t]

/-- Lookup of round `j < t` in `shkTrueConeHist P x y t`. -/
theorem shkTrueConeHist_getElem? {k d B : Nat} {State : Fin (shkVerts k d) → Type}
    (P : CONGESTProtocol (shkVerts k d) B State (fun _ => Bool) (fun _ => Bool))
    (x y : Fin k → Bool) : ∀ {t j : Nat}, j < t →
      GetElem?.getElem? (shkTrueConeHist P x y t) j = some (shkTrueConeRound P x y j) := by
  intro t
  induction t with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ t ih =>
      intro j hj; dsimp only [shkTrueConeHist]
      by_cases hlt : j < t
      · rw [List.getElem?_append_left (by rw [shkTrueConeHist_length]; exact hlt)]; exact ih hlt
      · have hjeq : j = t := by omega
        subst hjeq
        rw [List.getElem?_append_right (by rw [shkTrueConeHist_length])]
        simp [shkTrueConeHist_length]

/-- Every neighbor `u ∉ A_t` of an active Alice vertex `v ∈ A_{t+1}` is the unique level-`h`
right child `2 * shkAliceBoundaryParent d t h + 1` of tree node `v`. -/
theorem shkAlice_neighbor_classified {k d t : Nat} (hd : 2 ≤ d) (ht : t + 1 < 2 ^ (d - 1))
    {u v : Fin (shkVerts k d)} (hv : shkAliceActive k d (t + 1) v = true)
    (hadj : (shkGraph k d).adj u v = true) (hu_not : shkAliceActive k d t u = false) :
    k * 2 ^ d ≤ v.val ∧ k * 2 ^ d ≤ u.val ∧
      let pv := v.val - k * 2 ^ d + 1
      let pu := u.val - k * 2 ^ d + 1
      Nat.log 2 pv < d ∧
      pv = shkAliceBoundaryParent d t (Nat.log 2 pv) ∧
      pu = 2 * pv + 1 := by
  have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
    have : d = (d - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
  have hMpos : 1 ≤ 2 ^ d - 1 - t := by omega
  dsimp only [shkGraph, shkAdj] at hadj
  by_cases hvP : v.val < k * 2 ^ d
  · dsimp only [shkAliceActive] at hv; simp only [hvP, ↓reduceIte, decide_eq_true_eq] at hv
    by_cases huP : u.val < k * 2 ^ d
    · simp only [huP, hvP, decide_true, Bool.and_self, ↓reduceIte, decide_eq_true_iff] at hadj
      dsimp only [shkAliceActive] at hu_not; simp only [huP, ↓reduceIte, decide_eq_false_iff_not] at hu_not
      omega
    · have huGe : k * 2 ^ d ≤ u.val := Nat.le_of_not_lt huP
      have hvNotGe : ¬ k * 2 ^ d ≤ v.val := Nat.not_le_of_lt hvP
      simp only [huP, hvP, huGe, hvNotGe, decide_false, decide_true, Bool.false_and,
        Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_iff] at hadj
      dsimp only [shkAliceActive] at hu_not; simp only [huP, ↓reduceIte, decide_eq_false_iff_not] at hu_not
      have hj : v.val % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
      rw [hadj, (shkLeaf_interval d (v.val % 2 ^ d) hj).1] at hu_not
      omega
  · have hvGe : k * 2 ^ d ≤ v.val := Nat.le_of_not_lt hvP
    dsimp only [shkAliceActive] at hv; simp only [hvP, ↓reduceIte, decide_eq_true_eq] at hv
    by_cases huP : u.val < k * 2 ^ d
    · have huNotGe : ¬ k * 2 ^ d ≤ u.val := Nat.not_le_of_lt huP
      simp only [huP, hvP, hvGe, huNotGe, decide_true, decide_false, Bool.and_false,
        Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_iff] at hadj
      dsimp only [shkAliceActive] at hu_not; simp only [huP, ↓reduceIte, decide_eq_false_iff_not] at hu_not
      have hj : u.val % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
      rw [hadj, (shkLeaf_interval d (u.val % 2 ^ d) hj).1] at hv
      omega
    · have huGe : k * 2 ^ d ≤ u.val := Nat.le_of_not_lt huP
      simp only [huP, hvP, huGe, hvGe, decide_false, decide_true, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte, decide_eq_true_iff] at hadj
      dsimp only [shkAliceActive] at hu_not; simp only [huP, ↓reduceIte, decide_eq_false_iff_not] at hu_not
      set pu := u.val - k * 2 ^ d + 1
      set pv := v.val - k * 2 ^ d + 1
      rcases hadj with ⟨hpu_lt, hpv_eq | hpv_eq⟩ | ⟨hpv_lt, hpu_eq | hpu_eq⟩
      · have hci := shkChild_intervals d pu (by omega) hpu_lt; rw [hpv_eq, hci.1] at hv; omega
      · have hci := shkChild_intervals d pu (by omega) hpu_lt
        rw [hpv_eq] at hv; have := hci.2.2.2.1; omega
      · have hci := shkChild_intervals d pv (by omega) hpv_lt; rw [hpu_eq, hci.1] at hu_not; omega
      · have hlog_lt : Nat.log 2 pv < d := Nat.log_lt_of_lt_pow (by omega) hpv_lt
        exact ⟨hvGe, huGe, hlog_lt,
          shkAliceBoundary_unique d t pv (by omega) hpv_lt hMpos (by omega) (by rw [← hpu_eq]; omega),
          hpu_eq⟩

/-- Symmetric neighbor classification for Bob's active cone `B_{t+1}`. -/
theorem shkBob_neighbor_classified {k d t : Nat}
    {u v : Fin (shkVerts k d)} (hv : shkBobActive k d (t + 1) v = true)
    (hadj : (shkGraph k d).adj u v = true) (hu_not : shkBobActive k d t u = false) :
    k * 2 ^ d ≤ v.val ∧ k * 2 ^ d ≤ u.val ∧
      let pv := v.val - k * 2 ^ d + 1
      let pu := u.val - k * 2 ^ d + 1
      Nat.log 2 pv < d ∧
      pv = shkBobBoundaryParent d t (Nat.log 2 pv) ∧
      pu = 2 * pv := by
  dsimp only [shkGraph, shkAdj] at hadj
  by_cases hvP : v.val < k * 2 ^ d
  · dsimp only [shkBobActive] at hv; simp only [hvP, ↓reduceIte, decide_eq_true_eq] at hv
    by_cases huP : u.val < k * 2 ^ d
    · simp only [huP, hvP, decide_true, Bool.and_self, ↓reduceIte, decide_eq_true_iff] at hadj
      dsimp only [shkBobActive] at hu_not; simp only [huP, ↓reduceIte, decide_eq_false_iff_not] at hu_not
      omega
    · have huGe : k * 2 ^ d ≤ u.val := Nat.le_of_not_lt huP
      have hvNotGe : ¬ k * 2 ^ d ≤ v.val := Nat.not_le_of_lt hvP
      simp only [huP, hvP, huGe, hvNotGe, decide_false, decide_true, Bool.false_and,
        Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_iff] at hadj
      dsimp only [shkBobActive] at hu_not; simp only [huP, ↓reduceIte, decide_eq_false_iff_not] at hu_not
      have hj : v.val % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
      rw [hadj, (shkLeaf_interval d (v.val % 2 ^ d) hj).2] at hu_not
      omega
  · have hvGe : k * 2 ^ d ≤ v.val := Nat.le_of_not_lt hvP
    dsimp only [shkBobActive] at hv; simp only [hvP, ↓reduceIte, decide_eq_true_eq] at hv
    by_cases huP : u.val < k * 2 ^ d
    · have huNotGe : ¬ k * 2 ^ d ≤ u.val := Nat.not_le_of_lt huP
      simp only [huP, hvP, hvGe, huNotGe, decide_true, decide_false, Bool.and_false,
        Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_iff] at hadj
      dsimp only [shkBobActive] at hu_not; simp only [huP, ↓reduceIte, decide_eq_false_iff_not] at hu_not
      have hj : u.val % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
      rw [hadj, (shkLeaf_interval d (u.val % 2 ^ d) hj).2] at hv
      omega
    · have huGe : k * 2 ^ d ≤ u.val := Nat.le_of_not_lt huP
      simp only [huP, hvP, huGe, hvGe, decide_false, decide_true, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte, decide_eq_true_iff] at hadj
      dsimp only [shkBobActive] at hu_not; simp only [huP, ↓reduceIte, decide_eq_false_iff_not] at hu_not
      set pu := u.val - k * 2 ^ d + 1
      set pv := v.val - k * 2 ^ d + 1
      rcases hadj with ⟨hpu_lt, hpv_eq | hpv_eq⟩ | ⟨hpv_lt, hpu_eq | hpu_eq⟩
      · have hci := shkChild_intervals d pu (by omega) hpu_lt
        rw [hpv_eq] at hv; have := hci.2.2.2.2; omega
      · have hci := shkChild_intervals d pu (by omega) hpu_lt; rw [hpv_eq, hci.2.1] at hv; omega
      · have hlog_lt : Nat.log 2 pv < d := Nat.log_lt_of_lt_pow (by omega) hpv_lt
        exact ⟨hvGe, huGe, hlog_lt,
          shkBobBoundary_unique d t pv (by omega) hpv_lt (by rw [← hpu_eq]; omega) (by omega),
          hpu_eq⟩
      · have hci := shkChild_intervals d pv (by omega) hpv_lt; rw [hpu_eq, hci.2.1] at hu_not; omega

/-- **SHKKNPPW Shrinking-Cone State Invariant:** For every `t < 2^(d-1)`, `shkSimA` matches
`P.runState` on `A_t`, and `shkSimB` matches `P.runState` on `B_t`. -/
theorem shkConeStates_eq {k d B : Nat} {State : Fin (shkVerts k d) → Type}
    (hd : 2 ≤ d)
    (P : CONGESTProtocol (shkVerts k d) B State (fun _ => Bool) (fun _ => Bool))
    (x y : Fin k → Bool) :
    ∀ t : Nat, t < 2 ^ (d - 1) →
      (∀ v, shkAliceActive k d t v = true →
        shkSimA P x t (shkTrueConeHist P x y t) v = P.runState (shkGraph k d) (shkInp k d x y) t v) ∧
      (∀ v, shkBobActive k d t v = true →
        shkSimB P y t (shkTrueConeHist P x y t) v = P.runState (shkGraph k d) (shkInp k d x y) t v)
  | 0, _ => by
      have h2d : 4 ≤ 2 ^ d := by
        have : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd; simpa using this
      constructor
      · intro v hv
        dsimp only [shkSimA, CONGESTProtocol.runState, shkInpA, shkInp, shkAliceActive] at hv ⊢
        by_cases hvP : v.val < k * 2 ^ d
        · simp only [hvP, ↓reduceIte, decide_eq_true_eq] at hv
          simp only [hvP, ↓reduceDIte]
          by_cases h0 : v.val % 2 ^ d = 0
          · simp [h0]
          · have hne : v.val % 2 ^ d ≠ 2 ^ d - 1 := by omega
            simp [h0, hne]
        · simp [hvP]
      · intro v hv
        dsimp only [shkSimB, CONGESTProtocol.runState, shkInpB, shkInp, shkBobActive] at hv ⊢
        by_cases hvP : v.val < k * 2 ^ d
        · simp only [hvP, ↓reduceIte, decide_eq_true_eq] at hv
          simp only [hvP, ↓reduceDIte]
          have hne0 : v.val % 2 ^ d ≠ 0 := by omega
          simp [hne0]
        · simp [hvP]
  | t + 1, ht => by
      obtain ⟨ihA, ihB⟩ := shkConeStates_eq hd P x y t (by omega)
      have hlen : t ≤ (shkTrueConeHist P x y t).length := by rw [shkTrueConeHist_length]
      have hA_prev := shkSimA_append P x t (shkTrueConeHist P x y t) [shkTrueConeRound P x y t] hlen
      have hB_prev := shkSimB_append P y t (shkTrueConeHist P x y t) [shkTrueConeRound P x y t] hlen
      have hget : GetElem?.getElem? (shkTrueConeHist P x y (t + 1)) t =
          some (shkTrueConeRound P x y t) := shkTrueConeHist_getElem? P x y (Nat.lt_succ_self t)
      have hA_mono : ∀ v, shkAliceActive k d (t + 1) v = true → shkAliceActive k d t v = true := by
        intro v hv; dsimp only [shkAliceActive] at hv ⊢
        by_cases h : v.val < k * 2 ^ d <;> simp only [h, ↓reduceIte, decide_eq_true_eq] at hv ⊢ <;> omega
      have hB_mono : ∀ v, shkBobActive k d (t + 1) v = true → shkBobActive k d t v = true := by
        intro v hv; dsimp only [shkBobActive] at hv ⊢
        by_cases h : v.val < k * 2 ^ d <;> simp only [h, ↓reduceIte, decide_eq_true_eq] at hv ⊢ <;> omega
      constructor
      · intro v hv
        dsimp only [shkSimA, CONGESTProtocol.runState]
        have hhist : shkTrueConeHist P x y (t + 1) =
            shkTrueConeHist P x y t ++ [shkTrueConeRound P x y t] := rfl
        rw [hget, hhist, hA_prev, ihA v (hA_mono v hv)]
        congr 1; funext u
        by_cases hadj : (shkGraph k d).adj u v = true
        · simp only [hadj, ↓reduceIte]
          cases hu : shkAliceActive k d t u with
          | true => simp only [↓reduceIte]; rw [ihA u hu]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hvGe, huGe, hlog_lt, hpv_eq, hpu_eq⟩ := shkAlice_neighbor_classified hd ht hv hadj hu
              simp only [hlog_lt, ↓reduceDIte]; dsimp only [shkTrueConeRound, shkTreeVertOpt]
              have hv_lt : v.val < k * 2 ^ d + (2 ^ (d + 1) - 1) := v.isLt
              have hu_lt : u.val < k * 2 ^ d + (2 ^ (d + 1) - 1) := u.isLt
              have hp1 : 1 ≤ shkAliceBoundaryParent d t (Nat.log 2 (v.val - k * 2 ^ d + 1)) := by rw [← hpv_eq]; omega
              have hplt : shkAliceBoundaryParent d t (Nat.log 2 (v.val - k * 2 ^ d + 1)) < 2 ^ (d + 1) := by
                rw [← hpv_eq]; omega
              have hu1 : 1 ≤ 2 * shkAliceBoundaryParent d t (Nat.log 2 (v.val - k * 2 ^ d + 1)) + 1 := by omega
              have hult : 2 * shkAliceBoundaryParent d t (Nat.log 2 (v.val - k * 2 ^ d + 1)) + 1 < 2 ^ (d + 1) := by
                rw [← hpv_eq, ← hpu_eq]; omega
              simp only [hp1, hplt, hu1, hult, and_self, ↓reduceDIte]
              rw [show shkTreeVert k d _ hu1 hult = u from
                    Fin.ext (by dsimp only [shkTreeVert]; rw [← hpv_eq, ← hpu_eq]; omega),
                show shkTreeVert k d _ hp1 hplt = v from
                    Fin.ext (by dsimp only [shkTreeVert]; rw [← hpv_eq]; omega)]
        · simp [hadj]
      · intro v hv
        dsimp only [shkSimB, CONGESTProtocol.runState]
        have hhist : shkTrueConeHist P x y (t + 1) = shkTrueConeHist P x y t ++ [shkTrueConeRound P x y t] := rfl
        rw [hget, hhist, hB_prev, ihB v (hB_mono v hv)]
        congr 1; funext u
        by_cases hadj : (shkGraph k d).adj u v = true
        · simp only [hadj, ↓reduceIte]
          cases hu : shkBobActive k d t u with
          | true => simp only [↓reduceIte]; rw [ihB u hu]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hvGe, huGe, hlog_lt, hpv_eq, hpu_eq⟩ := shkBob_neighbor_classified hv hadj hu
              simp only [hlog_lt, ↓reduceDIte]; dsimp only [shkTrueConeRound, shkTreeVertOpt]
              have hv_lt : v.val < k * 2 ^ d + (2 ^ (d + 1) - 1) := v.isLt
              have hu_lt : u.val < k * 2 ^ d + (2 ^ (d + 1) - 1) := u.isLt
              have hp1 : 1 ≤ shkBobBoundaryParent d t (Nat.log 2 (v.val - k * 2 ^ d + 1)) := by rw [← hpv_eq]; omega
              have hplt : shkBobBoundaryParent d t (Nat.log 2 (v.val - k * 2 ^ d + 1)) < 2 ^ (d + 1) := by
                rw [← hpv_eq]; omega
              have hu1 : 1 ≤ 2 * shkBobBoundaryParent d t (Nat.log 2 (v.val - k * 2 ^ d + 1)) := by omega
              have hult : 2 * shkBobBoundaryParent d t (Nat.log 2 (v.val - k * 2 ^ d + 1)) < 2 ^ (d + 1) := by
                rw [← hpv_eq, ← hpu_eq]; omega
              simp only [hp1, hplt, hu1, hult, and_self, ↓reduceDIte]
              rw [show shkTreeVert k d _ hu1 hult = u from
                    Fin.ext (by dsimp only [shkTreeVert]; rw [← hpv_eq, ← hpu_eq]; omega),
                show shkTreeVert k d _ hp1 hplt = v from
                    Fin.ext (by dsimp only [shkTreeVert]; rw [← hpv_eq]; omega)]
        · simp [hadj]

/-- Alice's cone boundary child `2 * shkBobBoundaryParent d t h` is active in `A_t`. -/
theorem shkBobBoundary_leftChild_in_A {k d t : Nat} (hd : 2 ≤ d) (ht : t + 1 < 2 ^ (d - 1))
    (h : Fin d) {u : Fin (shkVerts k d)}
    (hu : shkTreeVertOpt k d (2 * shkBobBoundaryParent d t h.val) = some u) :
    shkAliceActive k d t u = true := by
  dsimp only [shkTreeVertOpt] at hu
  split at hu
  · rename_i hok
    injection hu with hu_eq; subst hu_eq
    dsimp only [shkAliceActive, shkTreeVert]
    have hnot : ¬ (k * 2 ^ d + (2 * shkBobBoundaryParent d t h.val - 1) < k * 2 ^ d) := by omega
    simp only [hnot, ↓reduceIte, decide_eq_true_eq]
    have heq : k * 2 ^ d + (2 * shkBobBoundaryParent d t h.val - 1) - k * 2 ^ d + 1 =
        2 * shkBobBoundaryParent d t h.val := by omega
    rw [heq]
    set p := shkBobBoundaryParent d t h.val
    have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
    have hS : 0 < 2 ^ (d - h.val) := Nat.two_pow_pos _
    have hq_lt : (t + 1) / 2 ^ (d - h.val) < 2 ^ h.val := by
      rw [Nat.div_lt_iff_lt_mul hS, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt h.isLt)]; omega
    have h2h : 1 ≤ 2 ^ h.val := Nat.one_le_two_pow
    have hp_def : p = 2 ^ h.val + (t + 1) / 2 ^ (d - h.val) := rfl
    have hq_nn : 0 ≤ (t + 1) / 2 ^ (d - h.val) := Nat.zero_le _
    have hp1 : 1 ≤ p := by omega
    have hp_lt_2h1 : p < 2 ^ (h.val + 1) := by rw [Nat.pow_succ]; omega
    have hplt : p < 2 ^ d := Nat.lt_of_lt_of_le hp_lt_2h1 (Nat.pow_le_pow_right (by decide) h.isLt)
    have hlogp : Nat.log 2 p = h.val :=
      le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hp_lt_2h1))
        (Nat.le_log_of_pow_le (by decide) (by rw [hp_def]; exact Nat.le_add_right _ _))
    rw [(shkChild_intervals d p hp1 hplt).1]
    dsimp only [shkLeft]; rw [hlogp]
    have hsub : p - 2 ^ h.val = (t + 1) / 2 ^ (d - h.val) := by
      rw [hp_def]; exact Nat.add_sub_cancel_left _ _
    rw [hsub]
    have hmul : (t + 1) / 2 ^ (d - h.val) * 2 ^ (d - h.val) ≤ t + 1 := Nat.div_mul_le_self _ _
    omega
  · simp at hu

/-- Bob's cone boundary child `2 * shkAliceBoundaryParent d t h + 1` is active in `B_t`. -/
theorem shkAliceBoundary_rightChild_in_B {k d t : Nat} (hd : 2 ≤ d) (ht : t + 1 < 2 ^ (d - 1))
    (h : Fin d) {u : Fin (shkVerts k d)}
    (hu : shkTreeVertOpt k d (2 * shkAliceBoundaryParent d t h.val + 1) = some u) :
    shkBobActive k d t u = true := by
  dsimp only [shkTreeVertOpt] at hu
  split at hu
  · rename_i hok
    injection hu with hu_eq; subst hu_eq
    dsimp only [shkBobActive, shkTreeVert]
    have hnot : ¬ (k * 2 ^ d + (2 * shkAliceBoundaryParent d t h.val + 1 - 1) < k * 2 ^ d) := by omega
    simp only [hnot, ↓reduceIte, decide_eq_true_eq]
    have heq : k * 2 ^ d + (2 * shkAliceBoundaryParent d t h.val + 1 - 1) - k * 2 ^ d + 1 =
        2 * shkAliceBoundaryParent d t h.val + 1 := by omega
    rw [heq]
    set p := shkAliceBoundaryParent d t h.val
    have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
    have hS : 0 < 2 ^ (d - h.val) := Nat.two_pow_pos _
    have hq_lt : (2 ^ d - 1 - t - 1) / 2 ^ (d - h.val) < 2 ^ h.val := by
      rw [Nat.div_lt_iff_lt_mul hS, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt h.isLt)]; omega
    have h2h : 1 ≤ 2 ^ h.val := Nat.one_le_two_pow
    have hp_def : p = 2 ^ h.val + (2 ^ d - 1 - t - 1) / 2 ^ (d - h.val) := rfl
    have hq_nn : 0 ≤ (2 ^ d - 1 - t - 1) / 2 ^ (d - h.val) := Nat.zero_le _
    have hp1 : 1 ≤ p := by omega
    have hp_lt_2h1 : p < 2 ^ (h.val + 1) := by rw [Nat.pow_succ]; omega
    have hplt : p < 2 ^ d := Nat.lt_of_lt_of_le hp_lt_2h1 (Nat.pow_le_pow_right (by decide) h.isLt)
    have hlogp : Nat.log 2 p = h.val :=
      le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hp_lt_2h1))
        (Nat.le_log_of_pow_le (by decide) (by rw [hp_def]; exact Nat.le_add_right _ _))
    rw [(shkChild_intervals d p hp1 hplt).2.1]
    dsimp only [shkRight]; rw [hlogp]
    have hsub : p - 2 ^ h.val = (2 ^ d - 1 - t - 1) / 2 ^ (d - h.val) := by
      rw [hp_def]; exact Nat.add_sub_cancel_left _ _
    rw [hsub]
    have hlt_mul : 2 ^ d - 1 - t - 1 < ((2 ^ d - 1 - t - 1) / 2 ^ (d - h.val) + 1) * 2 ^ (d - h.val) := by
      have hdiv := Nat.div_add_mod (2 ^ d - 1 - t - 1) (2 ^ (d - h.val))
      have hmod := Nat.mod_lt (2 ^ d - 1 - t - 1) hS
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (d - h.val))] at *
      omega
    omega
  · simp at hu

/-- Two-party `DetCommProtocol` simulating `rem` rounds of `P` on `shkGraph k d` via the
shrinking-cone boundary (`2 * d * B` bits per round). -/
def shkConeSimLoop {k d B : Nat} {State : Fin (shkVerts k d) → Type} {α : Type}
    (P : CONGESTProtocol (shkVerts k d) B State (fun _ => Bool) (fun _ => Bool)) :
    (rem t : Nat) → List (SHKConeRound d B) →
      (List (SHKConeRound d B) → DetCommProtocol (Fin k → Bool) (Fin k → Bool) α) →
      DetCommProtocol (Fin k → Bool) (Fin k → Bool) α
  | 0, _, hist, cont => cont hist
  | rem + 1, t, hist, cont =>
      aliceSendMsgVec d B
        (fun x h =>
          let p := shkBobBoundaryParent d t h.val
          match shkTreeVertOpt k d (2 * p), shkTreeVertOpt k d p with
          | some u, some v => P.msg t u v (shkSimA P x t hist u)
          | _, _ => fun _ => false)
        (fun aVec =>
          bobSendMsgVec d B
            (fun y h =>
              let p := shkAliceBoundaryParent d t h.val
              match shkTreeVertOpt k d (2 * p + 1), shkTreeVertOpt k d p with
              | some u, some v => P.msg t u v (shkSimB P y t hist u)
              | _, _ => fun _ => false)
            (fun bVec => shkConeSimLoop P rem (t + 1) (hist ++ [(aVec, bVec)]) cont))

/-- Exact evaluation semantics of `shkConeSimLoop` for `t + rem < 2^(d-1)`. -/
theorem shkConeSimLoop_eval {k d B : Nat} {State : Fin (shkVerts k d) → Type} {α : Type}
    (hd : 2 ≤ d)
    (P : CONGESTProtocol (shkVerts k d) B State (fun _ => Bool) (fun _ => Bool)) :
    ∀ (rem t : Nat), t + rem < 2 ^ (d - 1) →
      ∀ (cont : List (SHKConeRound d B) → DetCommProtocol (Fin k → Bool) (Fin k → Bool) α)
        (x y : Fin k → Bool),
      (shkConeSimLoop P rem t (shkTrueConeHist P x y t) cont).eval x y =
        (cont (shkTrueConeHist P x y (t + rem))).eval x y
  | 0, _, _, _, _, _ => by simp [shkConeSimLoop]
  | rem + 1, t, htr, cont, x, y => by
      dsimp only [shkConeSimLoop]
      rw [aliceSendMsgVec_eval, bobSendMsgVec_eval]
      obtain ⟨hA, hB⟩ := shkConeStates_eq hd P x y t (by omega)
      have hpair :
          ((fun h : Fin d =>
              let p := shkBobBoundaryParent d t h.val
              match shkTreeVertOpt k d (2 * p), shkTreeVertOpt k d p with
              | some u, some v => P.msg t u v (shkSimA P x t (shkTrueConeHist P x y t) u)
              | _, _ => fun _ => false),
           (fun h : Fin d =>
              let p := shkAliceBoundaryParent d t h.val
              match shkTreeVertOpt k d (2 * p + 1), shkTreeVertOpt k d p with
              | some u, some v => P.msg t u v (shkSimB P y t (shkTrueConeHist P x y t) u)
              | _, _ => fun _ => false)) =
          shkTrueConeRound P x y t := by
        dsimp only [shkTrueConeRound]
        congr 1
        · funext h
          cases hu : shkTreeVertOpt k d (2 * shkBobBoundaryParent d t h.val) with
          | none => rfl
          | some u =>
              cases shkTreeVertOpt k d (shkBobBoundaryParent d t h.val) with
              | none => rfl
              | some v => dsimp only; rw [hA u (shkBobBoundary_leftChild_in_A hd (by omega) h hu)]
        · funext h
          cases hu : shkTreeVertOpt k d (2 * shkAliceBoundaryParent d t h.val + 1) with
          | none => rfl
          | some u =>
              cases shkTreeVertOpt k d (shkAliceBoundaryParent d t h.val) with
              | none => rfl
              | some v => dsimp only; rw [hB u (shkAliceBoundary_rightChild_in_B hd (by omega) h hu)]
      rw [hpair]
      have hhist : shkTrueConeHist P x y t ++ [shkTrueConeRound P x y t] =
          shkTrueConeHist P x y (t + 1) := rfl
      rw [hhist, shkConeSimLoop_eval hd P rem (t + 1) (by omega) cont x y,
        Nat.add_right_comm, Nat.add_assoc]

/-- Communication cost bound for `shkConeSimLoop`: at most `2 * rem * d * B + m` bits. -/
theorem shkConeSimLoop_ccCost_le {k d B : Nat} {State : Fin (shkVerts k d) → Type} {α : Type}
    (P : CONGESTProtocol (shkVerts k d) B State (fun _ => Bool) (fun _ => Bool)) :
    ∀ (rem t : Nat) (hist : List (SHKConeRound d B))
      (cont : List (SHKConeRound d B) → DetCommProtocol (Fin k → Bool) (Fin k → Bool) α) {m : Nat},
      (∀ h, (cont h).ccCost ≤ m) →
      (shkConeSimLoop P rem t hist cont).ccCost ≤ 2 * rem * d * B + m
  | 0, _, hist, cont, _, hm => by simpa [shkConeSimLoop] using hm hist
  | rem + 1, t, hist, cont, m, hm => by
      dsimp only [shkConeSimLoop]
      refine Nat.le_trans (aliceSendMsgVec_ccCost_le d B _ _
        (m := d * B + (2 * rem * d * B + m))
        (fun aVec => bobSendMsgVec_ccCost_le d B _ _
          (fun bVec => shkConeSimLoop_ccCost_le P rem (t + 1) (hist ++ [(aVec, bVec)]) cont hm))) ?_
      have hring : d * B + (d * B + (2 * rem * d * B + m)) = 2 * (rem + 1) * d * B + m := by ring
      omega

/-- Complete `DetCommProtocol` simulating `P` on `shkGraph k d` at `P(0, 0)` in `≤ 2 * r * d * B + 1` bits. -/
def shkConeSim {k d B : Nat} {State : Fin (shkVerts k d) → Type}
    (hk : 0 < k)
    (P : CONGESTProtocol (shkVerts k d) B State (fun _ => Bool) (fun _ => Bool)) (r : Nat) :
    DetCommProtocol (Fin k → Bool) (Fin k → Bool) Bool :=
  let v₀ := shkPathVert k d ⟨0, hk⟩ ⟨0, Nat.two_pow_pos d⟩
  shkConeSimLoop P r 0 [] (fun hist =>
    aliceSendBit (fun x => P.out v₀ (shkSimA P x r hist v₀)) (fun b => .leaf b))

/-- Exact evaluation of `shkConeSim` at `v₀ = P(0, 0)` for `r < 2^(d-1)`. -/
theorem shkConeSim_eval {k d B : Nat} {State : Fin (shkVerts k d) → Type}
    (hk : 0 < k) (hd : 2 ≤ d)
    (P : CONGESTProtocol (shkVerts k d) B State (fun _ => Bool) (fun _ => Bool))
    {r : Nat} (hr : r < 2 ^ (d - 1)) (x y : Fin k → Bool) :
    (shkConeSim hk P r).eval x y =
      P.runOut (shkGraph k d) (shkInp k d x y) r (shkPathVert k d ⟨0, hk⟩ ⟨0, Nat.two_pow_pos d⟩) := by
  dsimp only [shkConeSim]
  let v₀ := shkPathVert k d ⟨0, hk⟩ ⟨0, Nat.two_pow_pos d⟩
  have hloop := shkConeSimLoop_eval hd P r 0 (by omega)
    (fun hist => aliceSendBit (fun x => P.out v₀ (shkSimA P x r hist v₀)) (fun b => .leaf b)) x y
  simp only [shkTrueConeHist, Nat.zero_add] at hloop
  rw [hloop, aliceSendBit_eval, DetCommProtocol.eval]
  have hv₀ : shkAliceActive k d r v₀ = true := by
    dsimp only [shkAliceActive, v₀, shkPathVert]
    have hlt : 0 < k * 2 ^ d := Nat.mul_pos hk (Nat.two_pow_pos d)
    have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
    simp only [Nat.zero_mul, Nat.zero_add, hlt, ↓reduceIte, decide_eq_true_eq, Nat.zero_mod]
    omega
  rw [(shkConeStates_eq hd P x y r hr).1 v₀ hv₀]
  rfl

/-- Communication cost of `shkConeSim` is at most `2 * r * d * B + 1`. -/
theorem shkConeSim_ccCost_le {k d B : Nat} {State : Fin (shkVerts k d) → Type}
    (hk : 0 < k)
    (P : CONGESTProtocol (shkVerts k d) B State (fun _ => Bool) (fun _ => Bool)) (r : Nat) :
    (shkConeSim hk P r).ccCost ≤ 2 * r * d * B + 1 :=
  shkConeSimLoop_ccCost_le P r 0 [] _ (m := 1)
    (fun _ => aliceSendBit_ccCost_le (m := 0) _ _ (fun _ => Nat.le_refl 0))

/-- **SHKKNPPW (`STOC '11` / `SICOMP '12`) Unconditional Low-Diameter `CONGEST` Round Lower Bound
(`shkknppw_congest_sqrt_lb`):**
On `shkGraph k d` (`GraphDiamLe (shkGraph k d) (2 * d + 2)`), any `r`-round `B`-bit public-coin
`CONGEST` protocol deciding `s`-`t` connectivity / MST verification (`intersectFn k x y`) satisfies
`2^(d-1) ≤ r ∨ k ≤ 46080 * r * d * B + 24382`. -/
theorem shkknppw_congest_sqrt_lb {k d B r : Nat} {State : Fin (shkVerts k d) → Type}
    (hk : 0 < k) (hd : 2 ≤ d)
    (P : PubRandCONGESTProtocol (shkVerts k d) B r State (fun _ => Bool) (fun _ => Bool))
    (hsol : ∀ x y,
      3 * countFin (fun ω =>
        (P.prot ω).runOut (shkGraph k d) (shkInp k d x y) r
          (shkPathVert k d ⟨0, hk⟩ ⟨0, Nat.two_pow_pos d⟩) != intersectFn k x y) ≤ P.R) :
    2 ^ (d - 1) ≤ r ∨ k ≤ 46080 * r * d * B + 24382 := by
  by_cases hr : 2 ^ (d - 1) ≤ r
  · exact Or.inl hr
  · right
    have hrlt : r < 2 ^ (d - 1) := Nat.lt_of_not_ge hr
    have hbpp_neg : HasBPPCost (negFn (disjFn k)) (2 * r * d * B + 1) := by
      rw [negFn_disjFn]
      refine ⟨{
        R := P.R, hR := P.hR
        prot := fun ω => shkConeSim hk (P.prot ω) r
        cost := 2 * r * d * B + 1
        cost_le := fun ω => shkConeSim_ccCost_le hk (P.prot ω) r
      }, Nat.le_refl _, fun x y => ?_⟩
      dsimp only
      have heq : (fun ω => (shkConeSim hk (P.prot ω) r).eval x y != intersectFn k x y) =
          (fun ω => (P.prot ω).runOut (shkGraph k d) (shkInp k d x y) r
            (shkPathVert k d ⟨0, hk⟩ ⟨0, Nat.two_pow_pos d⟩) != intersectFn k x y) := by
        funext ω; rw [shkConeSim_eval hk hd (P.prot ω) hrlt x y]
      rw [heq]; exact hsol x y
    have hlin := razborov_disj_linear (hasBPPCost_neg hbpp_neg)
    have hring : 23040 * (2 * r * d * B + 1) + 1342 = 46080 * r * d * B + 24382 := by ring
    omega

/-- Square-root specialization at `k = 2^d` (`n = 4^d + 2^(d+1) - 1`, `diam ≤ 2 * d + 2`):
`2^d ≤ max (2 * r) (46080 * r * d * B + 24382)`, i.e. `r = Ω(√n / (B log n))`. -/
theorem shkknppw_balanced_sqrt_lb {d B r : Nat} {State : Fin (shkVerts (2 ^ d) d) → Type}
    (hd : 2 ≤ d)
    (P : PubRandCONGESTProtocol (shkVerts (2 ^ d) d) B r State (fun _ => Bool) (fun _ => Bool))
    (hsol : ∀ x y,
      3 * countFin (fun ω =>
        (P.prot ω).runOut (shkGraph (2 ^ d) d) (shkInp (2 ^ d) d x y) r
          (shkPathVert (2 ^ d) d ⟨0, Nat.two_pow_pos d⟩ ⟨0, Nat.two_pow_pos d⟩) !=
          intersectFn (2 ^ d) x y) ≤ P.R) :
    GraphDiamLe (shkGraph (2 ^ d) d) (2 * d + 2) ∧
      2 ^ d ≤ max (2 * r) (46080 * r * d * B + 24382) := by
  refine ⟨shkGraph_diam_le (2 ^ d) d, ?_⟩
  have h := shkknppw_congest_sqrt_lb (Nat.two_pow_pos d) hd P hsol
  have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
    have : d = (d - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
  rcases h with hr | hk
  · exact Nat.le_trans (by omega : 2 ^ d ≤ 2 * r) (Nat.le_max_left _ _)
  · exact Nat.le_trans hk (Nat.le_max_right _ _)

/-! ## Section 2: `FHW '12` & `ACHK '16` Sparse Diameter `Ω(n / (B log n))` Lower Bound -/

/-- Half-side vertex type for the `ACHK '16` sparse bit-gadget diameter graph (`A` and `B` are
isomorphic halves of `2^b + 2*b + 2` vertices). -/
inductive ACHKHalf (b : Nat) where
  | node (i : Fin (2 ^ b))
  | bit (j : Fin b) (pol : Bool)
  | gate
  | center
  deriving DecidableEq

/-- Full vertex type `Bool × ACHKHalf b` (`false` = Alice `A`, `true` = Bob `B`). -/
abbrev ACHKVert (b : Nat) := Bool × ACHKHalf b

/-- Vertices per side of `achkDiamGraph b x y`: `2^b + 2*b + 2`. -/
abbrev achkHalf (b : Nat) : Nat := 2 ^ b + 2 * b + 2

/-- Total vertex count of `achkDiamGraph b x y`: `2 * 2^b + 4 * b + 4 = Θ(2^b)`. -/
abbrev achkVerts (b : Nat) : Nat := 2 * achkHalf b

/-- Explicit encoding `ACHKHalf b → Fin (achkHalf b)`. -/
def achkHalfToFin {b : Nat} : ACHKHalf b → Fin (achkHalf b)
  | .node i => ⟨i.val, by dsimp only [achkHalf]; have := i.isLt; omega⟩
  | .bit j p => ⟨2 ^ b + 2 * j.val + (if p then 1 else 0), by
      dsimp only [achkHalf]; have := j.isLt; cases p <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩
  | .gate => ⟨2 ^ b + 2 * b, by dsimp only [achkHalf]; omega⟩
  | .center => ⟨2 ^ b + 2 * b + 1, by dsimp only [achkHalf]; omega⟩

/-- Explicit decoding `Fin (achkHalf b) → ACHKHalf b`. -/
def achkHalfOfFin {b : Nat} (v : Fin (achkHalf b)) : ACHKHalf b :=
  if h1 : v.val < 2 ^ b then .node ⟨v.val, h1⟩
  else if h2 : v.val < 2 ^ b + 2 * b then
    .bit ⟨(v.val - 2 ^ b) / 2, by omega⟩ (decide ((v.val - 2 ^ b) % 2 = 1))
  else if v.val = 2 ^ b + 2 * b then .gate
  else .center

private theorem achkHalf_right_inv (b : Nat) (v : Fin (achkHalf b)) :
    achkHalfToFin (achkHalfOfFin v) = v := by
  apply Fin.ext; dsimp only [achkHalfOfFin]; have hv : v.val < 2 ^ b + 2 * b + 2 := v.isLt
  split_ifs with h1 h2 h3
  · rfl
  · dsimp only [achkHalfToFin]
    by_cases hm : (v.val - 2 ^ b) % 2 = 1 <;>
      simp only [hm, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> omega
  · dsimp only [achkHalfToFin]; omega
  · dsimp only [achkHalfToFin]; omega

/-- Explicit bijection `ACHKHalf b ≃ Fin (achkHalf b)`. -/
def achkHalfEquiv (b : Nat) : ACHKHalf b ≃ Fin (achkHalf b) where
  toFun := achkHalfToFin
  invFun := achkHalfOfFin
  left_inv a := by
    have hinj : Function.Injective (achkHalfToFin (b := b)) := by
      intro x y h; have hv := congrArg Fin.val h
      cases x <;> cases y <;> dsimp only [achkHalfToFin] at hv <;>
        first
        | rfl
        | exact congrArg _ (Fin.ext (by omega))
        | omega
        | (split_ifs at hv <;> first | omega | exact congrArg₂ _ (Fin.ext (by omega)) (by simp_all))
    exact hinj (achkHalf_right_inv b (achkHalfToFin a))
  right_inv := achkHalf_right_inv b

/-- Explicit bijection `ACHKVert b ≃ Fin (achkVerts b)` (`false` = first half, `true` = second). -/
def achkEquiv (b : Nat) : ACHKVert b ≃ Fin (achkVerts b) where
  toFun p :=
    let k := (achkHalfEquiv b p.2).val
    if p.1 = false then ⟨k, by dsimp only [achkVerts]; have := (achkHalfEquiv b p.2).isLt; omega⟩
    else ⟨achkHalf b + k, by dsimp only [achkVerts]; have := (achkHalfEquiv b p.2).isLt; omega⟩
  invFun v :=
    if h : v.val < achkHalf b then (false, (achkHalfEquiv b).symm ⟨v.val, h⟩)
    else (true, (achkHalfEquiv b).symm ⟨v.val - achkHalf b, by
      have hv : v.val < 2 * achkHalf b := v.isLt; omega⟩)
  left_inv p := by
    rcases p with ⟨s, a⟩
    cases s
    · simp only [↓reduceIte, (achkHalfEquiv b a).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    · have hnot : ¬ (achkHalf b + (achkHalfEquiv b a).val < achkHalf b) := by omega
      simp only [Bool.true_eq_false, ↓reduceIte, hnot, ↓reduceDIte]
      congr 1
      have hsub : (⟨achkHalf b + (achkHalfEquiv b a).val - achkHalf b,
          by have := (achkHalfEquiv b a).isLt; omega⟩ : Fin (achkHalf b)) = achkHalfEquiv b a :=
        Fin.ext (by dsimp only; omega)
      rw [hsub, (achkHalfEquiv b).symm_apply_apply]
  right_inv v := by
    apply Fin.ext
    by_cases h : v.val < achkHalf b
    · simp only [h, ↓reduceDIte, ↓reduceIte, Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte, Bool.true_eq_false, ↓reduceIte, Equiv.apply_symm_apply]; omega

/-- Adjacency predicate of the `ACHK '16` sparse bit-gadget diameter graph `achkDiamGraph b x y`. -/
def achkAdj {b : Nat} (x y : Fin (2 ^ b) → Bool) : ACHKVert b → ACHKVert b → Bool
  | (false, .node i), (false, .bit j pol) | (false, .bit j pol), (false, .node i) =>
      decide (i.val.testBit j.val = pol)
  | (false, .node i), (false, .gate) | (false, .gate), (false, .node i) => !x i
  | (false, .node _), (false, .center) | (false, .center), (false, .node _) => true
  | (false, .bit _ _), (false, .center) | (false, .center), (false, .bit _ _) => true
  | (false, .gate), (false, .center) | (false, .center), (false, .gate) => true
  | (true, .node i), (true, .bit j pol) | (true, .bit j pol), (true, .node i) =>
      decide (!(i.val.testBit j.val) = pol)
  | (true, .node i), (true, .gate) | (true, .gate), (true, .node i) => !y i
  | (true, .node _), (true, .center) | (true, .center), (true, .node _) => true
  | (true, .bit _ _), (true, .center) | (true, .center), (true, .bit _ _) => true
  | (true, .gate), (true, .center) | (true, .center), (true, .gate) => true
  | (false, .bit j₁ p₁), (true, .bit j₂ p₂) | (true, .bit j₂ p₂), (false, .bit j₁ p₁) =>
      decide (j₁ = j₂ ∧ p₁ = p₂)
  | (false, .gate), (true, .center) | (true, .center), (false, .gate) => true
  | (false, .center), (true, .gate) | (true, .gate), (false, .center) => true
  | _, _ => false

/-- The `ACHK '16` sparse bit-gadget diameter graph as a `SimpleGraphSpec (achkVerts b)`. -/
def achkDiamGraph (b : Nat) (x y : Fin (2 ^ b) → Bool) : SimpleGraphSpec (achkVerts b) :=
  graphOfEquiv (achkEquiv b) (achkAdj x y)
    (fun u v => by
      rcases u with ⟨s1, a1⟩; rcases v with ⟨s2, a2⟩
      cases s1 <;> cases s2 <;> cases a1 <;> cases a2 <;> rfl)
    (fun u => by rcases u with ⟨s, a⟩; cases s <;> cases a <;> rfl)

/-- Explicit `(2 * b + 2)`-edge cut list of `achkDiamGraph b`. -/
def achkCutEdges (b : Nat) : List (Fin (achkVerts b) × Fin (achkVerts b)) :=
  ((List.finRange b).flatMap fun j =>
      [(achkEquiv b (false, .bit j false), achkEquiv b (true, .bit j false)),
       (achkEquiv b (false, .bit j true), achkEquiv b (true, .bit j true))]) ++
    [(achkEquiv b (false, .gate), achkEquiv b (true, .center)),
     (achkEquiv b (false, .center), achkEquiv b (true, .gate))]

/-- Exact cut capacity of `achkDiamGraph b` is `2 * b + 2`. -/
theorem achkCutEdges_length (b : Nat) : (achkCutEdges b).length = 2 * b + 2 := by
  dsimp only [achkCutEdges]
  rw [List.length_append, List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
    List.length_finRange, smul_eq_mul]
  omega

/-- Membership characterization for `achkCutEdges b`. -/
theorem mem_achkCutEdges_iff {b : Nat} (u v : Fin (achkVerts b)) :
    (u, v) ∈ achkCutEdges b ↔
      (∃ j : Fin b, ∃ pol : Bool,
        u = achkEquiv b (false, .bit j pol) ∧ v = achkEquiv b (true, .bit j pol)) ∨
      (u = achkEquiv b (false, .gate) ∧ v = achkEquiv b (true, .center)) ∨
      (u = achkEquiv b (false, .center) ∧ v = achkEquiv b (true, .gate)) := by
  dsimp only [achkCutEdges]
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (⟨j, h | h⟩ | h | h)
    · exact Or.inl ⟨j, false, h⟩
    · exact Or.inl ⟨j, true, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (⟨j, pol, h⟩ | h | h)
    · cases pol
      · exact Or.inl ⟨j, Or.inl h⟩
      · exact Or.inl ⟨j, Or.inr h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- `achkCutEdges b` has no duplicate edges. -/
theorem nodup_achkCutEdges (b : Nat) : (achkCutEdges b).Nodup := by
  dsimp only [achkCutEdges]
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ => ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true, Prod.mk.injEq, not_false_eq_true]
      rintro ⟨h, _⟩; cases (achkEquiv b).injective h
    · refine (List.nodup_finRange b).imp fun {j₁ j₂} hne => ?_
      intro e he1 he2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he1 he2
      rcases he1 with rfl | rfl <;> rcases he2 with h | h <;>
        · have h1 := (achkEquiv b).injective (Prod.mk.inj h).1
          injection h1 with _ h2; injection h2 with hj; exact hne hj
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, Prod.mk.injEq, not_false_eq_true]
    rintro ⟨h, _⟩; cases (achkEquiv b).injective h
  · intro a he1 b' he2 hab; subst hab
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
      or_false] at he1 he2
    rcases he1 with ⟨j, rfl | rfl⟩ <;> rcases he2 with h | h <;>
      · have h1 := (achkEquiv b).injective (Prod.mk.inj h).1; cases h1

/-- `ACHK '16` sparse diameter `CutSplitInstance` with cut capacity `2 * b + 2`. -/
def achkCutInstance (b : Nat) :
    CutSplitInstance (Fin (2 ^ b) → Bool) (Fin (2 ^ b) → Bool) (achkVerts b) (fun _ => Unit) where
  side v := ((achkEquiv b).symm v).1
  cutEdges := achkCutEdges b
  cut_side e he := by
    rw [mem_achkCutEdges_iff] at he
    rcases he with ⟨j, pol, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [h1, h2, Equiv.symm_apply_apply]
  cut_nodup := nodup_achkCutEdges b
  graph x y := achkDiamGraph b x y
  adjA x u v := (achkDiamGraph b x (fun _ => false)).adj u v
  adjB y u v := (achkDiamGraph b (fun _ => false) y).adj u v
  adj_A_eq x y u v hu hv := by
    dsimp only [achkDiamGraph, graphOfEquiv]
    rcases hu' : (achkEquiv b).symm u with ⟨su, au⟩
    rcases hv' : (achkEquiv b).symm v with ⟨sv, av⟩
    rw [hu'] at hu; rw [hv'] at hv; subst hu; subst hv
    cases au <;> cases av <;> rfl
  adj_B_eq x y u v hu hv := by
    dsimp only [achkDiamGraph, graphOfEquiv]
    rcases hu' : (achkEquiv b).symm u with ⟨su, au⟩
    rcases hv' : (achkEquiv b).symm v with ⟨sv, av⟩
    rw [hu'] at hu; rw [hv'] at hv; subst hu; subst hv
    cases au <;> cases av <;> rfl
  adj_cut_iff x y u v hu hv := by
    rw [mem_achkCutEdges_iff]
    dsimp only [achkDiamGraph, graphOfEquiv]
    have hru : u = achkEquiv b ((achkEquiv b).symm u) := ((achkEquiv b).apply_symm_apply u).symm
    have hrv : v = achkEquiv b ((achkEquiv b).symm v) := ((achkEquiv b).apply_symm_apply v).symm
    rcases hu' : (achkEquiv b).symm u with ⟨su, au⟩
    rcases hv' : (achkEquiv b).symm v with ⟨sv, av⟩
    rw [hu'] at hu hru; rw [hv'] at hv hrv; subst hu; subst hv
    conv_rhs => rw [hru, hrv]
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, true_and]
    cases au <;> cases av <;> simp [achkAdj]
  inp _ _ _ := ()
  inpA _ _ := ()
  inpB _ _ := ()
  inp_A_eq _ _ _ _ := rfl
  inp_B_eq _ _ _ _ := rfl

/-- Helper: step-1/2/3 reachability via `ACHKVert` constructors. -/
private theorem achkDist3_step1 {b : Nat} {x y : Fin (2 ^ b) → Bool} (u v : ACHKVert b)
    (h : achkAdj x y u v = true) :
    GraphDistLe (achkDiamGraph b x y) 3 (achkEquiv b u) (achkEquiv b v) :=
  graphDistLe_mono _ (by omega) (graphDistLe_one_of_adj _ (by
    dsimp only [achkDiamGraph, graphOfEquiv]
    rw [(achkEquiv b).symm_apply_apply, (achkEquiv b).symm_apply_apply]; exact h))

private theorem achkDist3_step2 {b : Nat} {x y : Fin (2 ^ b) → Bool} (u w v : ACHKVert b)
    (h1 : achkAdj x y u w = true) (h2 : achkAdj x y w v = true) :
    GraphDistLe (achkDiamGraph b x y) 3 (achkEquiv b u) (achkEquiv b v) :=
  Or.inl (Or.inr ⟨achkEquiv b w, by
      dsimp only [achkDiamGraph, graphOfEquiv]
      rw [(achkEquiv b).symm_apply_apply, (achkEquiv b).symm_apply_apply]; exact h1,
    Or.inr ⟨achkEquiv b v, by
      dsimp only [achkDiamGraph, graphOfEquiv]
      rw [(achkEquiv b).symm_apply_apply, (achkEquiv b).symm_apply_apply]; exact h2, rfl⟩⟩)

private theorem achkDist3_step3 {b : Nat} {x y : Fin (2 ^ b) → Bool} (u w₁ w₂ v : ACHKVert b)
    (h1 : achkAdj x y u w₁ = true) (h2 : achkAdj x y w₁ w₂ = true) (h3 : achkAdj x y w₂ v = true) :
    GraphDistLe (achkDiamGraph b x y) 3 (achkEquiv b u) (achkEquiv b v) :=
  Or.inr ⟨achkEquiv b w₁, by
      dsimp only [achkDiamGraph, graphOfEquiv]
      rw [(achkEquiv b).symm_apply_apply, (achkEquiv b).symm_apply_apply]; exact h1,
    Or.inr ⟨achkEquiv b w₂, by
      dsimp only [achkDiamGraph, graphOfEquiv]
      rw [(achkEquiv b).symm_apply_apply, (achkEquiv b).symm_apply_apply]; exact h2,
    Or.inr ⟨achkEquiv b v, by
      dsimp only [achkDiamGraph, graphOfEquiv]
      rw [(achkEquiv b).symm_apply_apply, (achkEquiv b).symm_apply_apply]; exact h3, rfl⟩⟩⟩

/-- **Exact `ACHK '16` Diameter Characterization (`achkDiamGraph_diamLe3_iff`):**
For every `b ≥ 1`, `achkDiamGraph b x y` has diameter `≤ 3` if and only if `disjFn (2^b) x y = true`. -/
theorem achkDiamGraph_diamLe3_iff {b : Nat} (hb : 1 ≤ b) (x y : Fin (2 ^ b) → Bool) :
    GraphDiamLe (achkDiamGraph b x y) 3 ↔ disjFn (2 ^ b) x y = true := by
  rw [disjFn_eq_true_iff]
  let j0 : Fin b := ⟨0, hb⟩
  constructor
  · intro hdiam i ⟨hx, hy⟩
    have hdist := hdiam (achkEquiv b (false, .node i)) (achkEquiv b (true, .node i))
    have hne : achkEquiv b (false, .node i) ≠ achkEquiv b (true, .node i) := by
      intro h; cases (achkEquiv b).injective h
    have hno1 : ∀ w, (achkDiamGraph b x y).adj (achkEquiv b (false, .node i)) w = true →
        w ≠ achkEquiv b (true, .node i) := by
      intro w hw heq; subst heq
      dsimp only [achkDiamGraph, graphOfEquiv] at hw
      rw [(achkEquiv b).symm_apply_apply, (achkEquiv b).symm_apply_apply] at hw; cases hw
    have hno2 : ∀ w, (achkDiamGraph b x y).adj (achkEquiv b (false, .node i)) w = true →
        (achkDiamGraph b x y).adj w (achkEquiv b (true, .node i)) = false := by
      intro w hw
      dsimp only [achkDiamGraph, graphOfEquiv] at hw ⊢
      rw [(achkEquiv b).symm_apply_apply] at hw ⊢
      rcases hw' : (achkEquiv b).symm w with ⟨sw, aw⟩
      rw [hw'] at hw
      cases sw
      · cases aw <;> rfl
      · cases aw <;> cases hw
    rcases hdist with ((h0 | ⟨w, hw, h0⟩) | ⟨w₁, hw1, h0 | ⟨w₂, hw2, h0⟩⟩) |
        ⟨w₁, hw1, ((h0 | ⟨w₂, hw2, h0⟩) | ⟨w₂, hw2, h0 | ⟨w₃, hw3, h0⟩⟩)⟩
    · exact hne h0
    · exact hno1 w hw h0
    · exact hno1 w₁ hw1 h0
    · subst h0; have := hno2 w₁ hw1; rw [hw2] at this; cases this
    · exact hno1 w₁ hw1 h0
    · subst h0; have := hno2 w₁ hw1; rw [hw2] at this; cases this
    · subst h0; have := hno2 w₁ hw1; rw [hw2] at this; cases this
    · subst h0
      dsimp only [achkDiamGraph, graphOfEquiv] at hw1 hw2 hw3
      rw [(achkEquiv b).symm_apply_apply] at hw1 hw3
      rcases hc1 : (achkEquiv b).symm w₁ with ⟨s1, a1⟩
      rcases hc2 : (achkEquiv b).symm w₂ with ⟨s2, a2⟩
      rw [hc1] at hw1 hw2; rw [hc2] at hw2 hw3
      cases s1 <;> cases a1 <;> simp [achkAdj] at hw1
      · rename_i j pol
        cases s2 <;> cases a2 <;> simp [achkAdj] at hw2
        · simp [achkAdj] at hw3
        · simp [achkAdj] at hw3
        · rcases hw2 with ⟨rfl, rfl⟩
          simp [achkAdj, hw1] at hw3
      · rw [hx] at hw1; cases hw1
      · cases s2 <;> cases a2 <;> simp [achkAdj] at hw2
        · simp [achkAdj] at hw3
        · simp [achkAdj] at hw3
        · simp [achkAdj] at hw3
        · simp [achkAdj, hy] at hw3
  · intro hdisj u v
    -- Helper: same-side distance is `≤ 2` via `.center`; cross-side distance `false → true` is `≤ 3`.
    have hsame : ∀ (s : Bool) (a₁ a₂ : ACHKHalf b),
        GraphDistLe (achkDiamGraph b x y) 3 (achkEquiv b (s, a₁)) (achkEquiv b (s, a₂)) := by
      intro s a₁ a₂
      cases s <;> cases a₁ <;> cases a₂ <;>
        first
        | exact graphDistLe_refl _ _ 3
        | exact achkDist3_step1 _ _ rfl
        | exact achkDist3_step2 _ (false, .center) _ rfl rfl
        | exact achkDist3_step2 _ (true, .center) _ rfl rfl
    have hcross : ∀ (a₁ a₂ : ACHKHalf b),
        GraphDistLe (achkDiamGraph b x y) 3 (achkEquiv b (false, a₁)) (achkEquiv b (true, a₂)) := by
      intro a₁ a₂
      cases a₁ <;> cases a₂
      · rename_i i₁ i₂
        by_cases heq : i₁ = i₂
        · subst heq
          by_cases hx : x i₁ = true
          · have hyf : y i₁ = false := by
              cases h : y i₁ with
              | false => rfl
              | true => exact absurd ⟨hx, h⟩ (hdisj i₁)
            exact achkDist3_step3 (false, .node i₁) (false, .center) (true, .gate) (true, .node i₁)
              rfl rfl (by simp [achkAdj, hyf])
          · have hxf : x i₁ = false := by cases h : x i₁ <;> simp_all
            exact achkDist3_step3 (false, .node i₁) (false, .gate) (true, .center) (true, .node i₁)
              (by simp [achkAdj, hxf]) rfl rfl
        · obtain ⟨r, hr⟩ := exists_testBit_ne heq
          have hcomp : (!(i₂.val.testBit r.val)) = i₁.val.testBit r.val := by
            cases h1 : i₁.val.testBit r.val <;> cases h2 : i₂.val.testBit r.val <;> simp_all
          exact achkDist3_step3 (false, .node i₁) (false, .bit r (i₁.val.testBit r.val))
            (true, .bit r (i₁.val.testBit r.val)) (true, .node i₂)
            (by simp [achkAdj]) (by simp [achkAdj])
            (by dsimp only [achkAdj]; cases h1 : i₁.val.testBit r.val <;>
                cases h2 : i₂.val.testBit r.val <;> simp_all)
      · rename_i i j pol
        exact achkDist3_step3 (false, .node i) (false, .center) (false, .bit j pol) (true, .bit j pol)
          rfl rfl (by simp [achkAdj])
      · exact achkDist3_step2 _ (false, .center) (true, .gate) rfl rfl
      · rename_i i
        exact achkDist3_step3 (false, .node i) (false, .bit j0 (i.val.testBit j0.val))
          (true, .bit j0 (i.val.testBit j0.val)) (true, .center)
          (by simp [achkAdj]) (by simp [achkAdj]) rfl
      · rename_i j pol i
        exact achkDist3_step3 (false, .bit j pol) (true, .bit j pol) (true, .center) (true, .node i)
          (by simp [achkAdj]) rfl rfl
      · rename_i j₁ p₁ j₂ p₂
        exact achkDist3_step3 (false, .bit j₁ p₁) (true, .bit j₁ p₁) (true, .center) (true, .bit j₂ p₂)
          (by simp [achkAdj]) rfl rfl
      · rename_i j pol
        exact achkDist3_step3 (false, .bit j pol) (true, .bit j pol) (true, .center) (true, .gate)
          (by simp [achkAdj]) rfl rfl
      · rename_i j pol
        exact achkDist3_step2 (false, .bit j pol) (true, .bit j pol) (true, .center)
          (by simp [achkAdj]) rfl
      · exact achkDist3_step2 (false, .gate) (true, .center) _ rfl rfl
      · exact achkDist3_step2 (false, .gate) (true, .center) _ rfl rfl
      · exact achkDist3_step2 (false, .gate) (true, .center) (true, .gate) rfl rfl
      · exact achkDist3_step1 (false, .gate) (true, .center) rfl
      · rename_i i
        exact achkDist3_step3 (false, .center) (false, .bit j0 (!(i.val.testBit j0.val)))
          (true, .bit j0 (!(i.val.testBit j0.val))) (true, .node i)
          rfl (by simp [achkAdj]) (by simp [achkAdj])
      · rename_i j pol
        exact achkDist3_step2 (false, .center) (false, .bit j pol) (true, .bit j pol)
          rfl (by simp [achkAdj])
      · exact achkDist3_step1 (false, .center) (true, .gate) rfl
      · exact achkDist3_step2 (false, .center) (true, .gate) (true, .center) rfl rfl
    rw [← (achkEquiv b).apply_symm_apply u, ← (achkEquiv b).apply_symm_apply v]
    rcases (achkEquiv b).symm u with ⟨su, au⟩
    rcases (achkEquiv b).symm v with ⟨sv, av⟩
    cases su <;> cases sv
    · exact hsame false au av
    · exact hcross au av
    · exact graphDistLe_symm _ (hcross av au)
    · exact hsame true au av

/-- **FHW '12 / ACHK '16 Unconditional Sparse Diameter `Ω(n / (B log n))` Lower Bound:**
Any `r`-round `B`-bit public-coin `CONGEST` protocol deciding `diam ≤ 3` vs `≥ 4` on
`achkDiamGraph b x y` (`n = 2 * 2^b + 4 * b + 4`, cut capacity `2 * b + 2`) satisfies
`2 ^ b ≤ 46080 * r * (2 * b + 2) * B + 47422`. -/
theorem achk16_sparse_diameter_congest_lb {b B r : Nat} {State : Fin (achkVerts b) → Type}
    (hb : 1 ≤ b)
    (P : PubRandCONGESTProtocol (achkVerts b) B r State (fun _ => Unit) (fun _ => Bool))
    (hsol : ∀ x y,
      3 * countFin (fun ω =>
        (P.prot ω).runAllAccept (achkDiamGraph b x y) (fun _ => ()) r !=
          graphDiamLeBool (achkDiamGraph b x y) 3) ≤ P.R) :
    2 ^ b ≤ 46080 * r * (2 * b + 2) * B + 47422 := by
  have hlb := congest_cut_disj_bpp_allAccept_lb (achkCutInstance b) P (fun x y => by
    have heq : graphDiamLeBool (achkDiamGraph b x y) 3 = disjFn (2 ^ b) x y := by
      apply Bool.eq_iff_iff.mpr
      rw [graphDiamLeBool_eq_true_iff, achkDiamGraph_diamLe3_iff hb x y]
    simpa only [achkCutInstance, heq] using hsol x y)
  dsimp only [CutSplitInstance.cutCap, achkCutInstance] at hlb
  rwa [achkCutEdges_length] at hlb

/-! ## Section 3: `CKP '17` & `ACHKP '21` Quadratic `Ω(n² / (B log n))` Lower Bounds -/

/-! ### 3.1 `4 log₂ k`-Cut Split-`C_4` Gadget for `MaxIS` and `MVC` -/

/-- Half-side vertex type for the `CKP '17` / `ACHKP '21` `4 * log₂ k`-cut split-`C_4` graph
(`A` and `B` are isomorphic halves of `2 * 2^b + 4 * b` vertices). -/
inductive CKPSplitHalf (b : Nat) where
  | c1 (i : Fin (2 ^ b))
  | c2 (j : Fin (2 ^ b))
  | f1 (r : Fin b) (pol : Bool)
  | f2 (r : Fin b) (pol : Bool)
  deriving DecidableEq

/-- Full vertex type `Bool × CKPSplitHalf b` (`false` = Alice `A`, `true` = Bob `B`). -/
abbrev CKPSplitVert (b : Nat) := Bool × CKPSplitHalf b

/-- Half-size of `ckpSplitGraph b x y`: `2 * 2^b + 4 * b`. -/
abbrev ckpSplitHalf (b : Nat) : Nat := 2 * 2 ^ b + 4 * b

/-- Total vertex count of `ckpSplitGraph b x y`: `4 * 2^b + 8 * b = Θ(2^b)`. -/
abbrev ckpSplitVerts (b : Nat) : Nat := 2 * ckpSplitHalf b

/-- Explicit encoding `CKPSplitHalf b → Fin (ckpSplitHalf b)`. -/
def ckpSplitHalfToFin {b : Nat} : CKPSplitHalf b → Fin (ckpSplitHalf b)
  | .c1 i => ⟨i.val, by dsimp only [ckpSplitHalf]; have := i.isLt; omega⟩
  | .c2 j => ⟨2 ^ b + j.val, by dsimp only [ckpSplitHalf]; have := j.isLt; omega⟩
  | .f1 r p => ⟨2 * 2 ^ b + 2 * r.val + (if p then 1 else 0), by
      dsimp only [ckpSplitHalf]; have := r.isLt; cases p <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩
  | .f2 r p => ⟨2 * 2 ^ b + 2 * b + 2 * r.val + (if p then 1 else 0), by
      dsimp only [ckpSplitHalf]; have := r.isLt; cases p <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩

/-- Explicit decoding `Fin (ckpSplitHalf b) → CKPSplitHalf b`. -/
def ckpSplitHalfOfFin {b : Nat} (v : Fin (ckpSplitHalf b)) : CKPSplitHalf b :=
  if h1 : v.val < 2 ^ b then .c1 ⟨v.val, h1⟩
  else if h2 : v.val < 2 * 2 ^ b then .c2 ⟨v.val - 2 ^ b, by omega⟩
  else if h3 : v.val < 2 * 2 ^ b + 2 * b then
    .f1 ⟨(v.val - 2 * 2 ^ b) / 2, by omega⟩ (decide ((v.val - 2 * 2 ^ b) % 2 = 1))
  else
    .f2 ⟨(v.val - (2 * 2 ^ b + 2 * b)) / 2, by
      have hv : v.val < 2 * 2 ^ b + 4 * b := v.isLt; omega⟩
      (decide ((v.val - (2 * 2 ^ b + 2 * b)) % 2 = 1))

private theorem ckpSplitHalf_right_inv (b : Nat) (v : Fin (ckpSplitHalf b)) :
    ckpSplitHalfToFin (ckpSplitHalfOfFin v) = v := by
  apply Fin.ext; dsimp only [ckpSplitHalfOfFin]
  have hv : v.val < 2 * 2 ^ b + 4 * b := v.isLt
  split_ifs with h1 h2 h3
  · rfl
  · dsimp only [ckpSplitHalfToFin]; omega
  · dsimp only [ckpSplitHalfToFin]
    by_cases hm : (v.val - 2 * 2 ^ b) % 2 = 1 <;>
      simp only [hm, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> omega
  · dsimp only [ckpSplitHalfToFin]
    by_cases hm : (v.val - (2 * 2 ^ b + 2 * b)) % 2 = 1 <;>
      simp only [hm, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- Explicit bijection `CKPSplitHalf b ≃ Fin (ckpSplitHalf b)`. -/
def ckpSplitHalfEquiv (b : Nat) : CKPSplitHalf b ≃ Fin (ckpSplitHalf b) where
  toFun := ckpSplitHalfToFin
  invFun := ckpSplitHalfOfFin
  left_inv a := by
    have hinj : Function.Injective (ckpSplitHalfToFin (b := b)) := by
      intro x y h; have hv := congrArg Fin.val h
      cases x <;> cases y <;> dsimp only [ckpSplitHalfToFin] at hv <;>
        first
        | exact congrArg _ (Fin.ext (by omega))
        | omega
        | (split_ifs at hv <;> first | omega | exact congrArg₂ _ (Fin.ext (by omega)) (by simp_all))
    exact hinj (ckpSplitHalf_right_inv b (ckpSplitHalfToFin a))
  right_inv := ckpSplitHalf_right_inv b

/-- Explicit bijection `CKPSplitVert b ≃ Fin (ckpSplitVerts b)`. -/
def ckpSplitEquiv (b : Nat) : CKPSplitVert b ≃ Fin (ckpSplitVerts b) where
  toFun p :=
    let k := (ckpSplitHalfEquiv b p.2).val
    if p.1 = false then ⟨k, by dsimp only [ckpSplitVerts]; have := (ckpSplitHalfEquiv b p.2).isLt; omega⟩
    else ⟨ckpSplitHalf b + k, by dsimp only [ckpSplitVerts]; have := (ckpSplitHalfEquiv b p.2).isLt; omega⟩
  invFun v :=
    if h : v.val < ckpSplitHalf b then (false, (ckpSplitHalfEquiv b).symm ⟨v.val, h⟩)
    else (true, (ckpSplitHalfEquiv b).symm ⟨v.val - ckpSplitHalf b, by
      have hv : v.val < 2 * ckpSplitHalf b := v.isLt; omega⟩)
  left_inv p := by
    rcases p with ⟨s, a⟩
    cases s
    · simp only [↓reduceIte, (ckpSplitHalfEquiv b a).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    · have hnot : ¬ (ckpSplitHalf b + (ckpSplitHalfEquiv b a).val < ckpSplitHalf b) := by omega
      simp only [Bool.true_eq_false, ↓reduceIte, hnot, ↓reduceDIte]
      congr 1
      have hsub : (⟨ckpSplitHalf b + (ckpSplitHalfEquiv b a).val - ckpSplitHalf b,
          by have := (ckpSplitHalfEquiv b a).isLt; omega⟩ : Fin (ckpSplitHalf b)) =
          ckpSplitHalfEquiv b a := Fin.ext (by dsimp only; omega)
      rw [hsub, (ckpSplitHalfEquiv b).symm_apply_apply]
  right_inv v := by
    apply Fin.ext
    by_cases h : v.val < ckpSplitHalf b
    · simp only [h, ↓reduceDIte, ↓reduceIte, Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte, Bool.true_eq_false, ↓reduceIte, Equiv.apply_symm_apply]; omega

/-- Adjacency of `ckpSplitGraph b x y` (`4 * b` matching cut edges between `FA` and `FB`). -/
def ckpSplitAdj {b : Nat} (x y : Fin (2 ^ b * 2 ^ b) → Bool) :
    CKPSplitVert b → CKPSplitVert b → Bool
  | (s₁, .c1 i), (s₂, .c1 i') => decide (s₁ = s₂ ∧ i ≠ i')
  | (s₁, .c2 j), (s₂, .c2 j') => decide (s₁ = s₂ ∧ j ≠ j')
  | (false, .c1 i), (false, .c2 j) | (false, .c2 j), (false, .c1 i) => !x (pairIdx i j)
  | (true, .c1 i), (true, .c2 j) | (true, .c2 j), (true, .c1 i) => !y (pairIdx i j)
  | (false, .c1 i), (false, .f1 r p) | (false, .f1 r p), (false, .c1 i) =>
      decide (i.val.testBit r.val = p)
  | (false, .c2 j), (false, .f2 r p) | (false, .f2 r p), (false, .c2 j) =>
      decide (j.val.testBit r.val = p)
  | (true, .c1 i), (true, .f1 r p) | (true, .f1 r p), (true, .c1 i) =>
      decide (!(i.val.testBit r.val) = p)
  | (true, .c2 j), (true, .f2 r p) | (true, .f2 r p), (true, .c2 j) =>
      decide (!(j.val.testBit r.val) = p)
  | (false, .f1 r₁ p₁), (true, .f1 r₂ p₂) | (true, .f1 r₂ p₂), (false, .f1 r₁ p₁) =>
      decide (r₁ = r₂ ∧ p₁ = p₂)
  | (false, .f2 r₁ p₁), (true, .f2 r₂ p₂) | (true, .f2 r₂ p₂), (false, .f2 r₁ p₁) =>
      decide (r₁ = r₂ ∧ p₁ = p₂)
  | _, _ => false

/-- The `CKP '17` / `ACHKP '21` `4 log₂ k`-cut split-`C_4` graph as a `SimpleGraphSpec`. -/
def ckpSplitGraph (b : Nat) (x y : Fin (2 ^ b * 2 ^ b) → Bool) :
    SimpleGraphSpec (ckpSplitVerts b) :=
  graphOfEquiv (ckpSplitEquiv b) (ckpSplitAdj x y)
    (fun u v => by
      rcases u with ⟨s₁, a₁⟩; rcases v with ⟨s₂, a₂⟩
      cases s₁ <;> cases s₂ <;> cases a₁ <;> cases a₂ <;>
        simp [ckpSplitAdj, ne_comm])
    (fun u => by rcases u with ⟨s, a⟩; cases s <;> cases a <;> simp [ckpSplitAdj])

/-- Explicit `4 * b`-edge cut list of `ckpSplitGraph b`. -/
def ckpSplitCutEdges (b : Nat) : List (Fin (ckpSplitVerts b) × Fin (ckpSplitVerts b)) :=
  ((List.finRange b).flatMap fun r =>
      [(ckpSplitEquiv b (false, .f1 r false), ckpSplitEquiv b (true, .f1 r false)),
       (ckpSplitEquiv b (false, .f1 r true), ckpSplitEquiv b (true, .f1 r true))]) ++
  ((List.finRange b).flatMap fun r =>
      [(ckpSplitEquiv b (false, .f2 r false), ckpSplitEquiv b (true, .f2 r false)),
       (ckpSplitEquiv b (false, .f2 r true), ckpSplitEquiv b (true, .f2 r true))])

/-- Exact cut capacity of `ckpSplitGraph b` is `4 * b = 4 * log₂ k`. -/
theorem ckpSplitCutEdges_length (b : Nat) : (ckpSplitCutEdges b).length = 4 * b := by
  dsimp only [ckpSplitCutEdges]
  rw [List.length_append, List.length_flatMap, List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
    List.length_finRange, smul_eq_mul]
  omega

/-- Membership characterization for `ckpSplitCutEdges b`. -/
theorem mem_ckpSplitCutEdges_iff {b : Nat} (u v : Fin (ckpSplitVerts b)) :
    (u, v) ∈ ckpSplitCutEdges b ↔
      (∃ r : Fin b, ∃ p : Bool,
        u = ckpSplitEquiv b (false, .f1 r p) ∧ v = ckpSplitEquiv b (true, .f1 r p)) ∨
      (∃ r : Fin b, ∃ p : Bool,
        u = ckpSplitEquiv b (false, .f2 r p) ∧ v = ckpSplitEquiv b (true, .f2 r p)) := by
  dsimp only [ckpSplitCutEdges]
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (⟨r, h | h⟩ | ⟨r, h | h⟩)
    · exact Or.inl ⟨r, false, h⟩
    · exact Or.inl ⟨r, true, h⟩
    · exact Or.inr ⟨r, false, h⟩
    · exact Or.inr ⟨r, true, h⟩
  · rintro (⟨r, p, h⟩ | ⟨r, p, h⟩) <;> cases p
    · exact Or.inl ⟨r, Or.inl h⟩
    · exact Or.inl ⟨r, Or.inr h⟩
    · exact Or.inr ⟨r, Or.inl h⟩
    · exact Or.inr ⟨r, Or.inr h⟩

/-- `ckpSplitCutEdges b` has no duplicate edges. -/
theorem nodup_ckpSplitCutEdges (b : Nat) : (ckpSplitCutEdges b).Nodup := by
  dsimp only [ckpSplitCutEdges]
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun r _ => ?_, (List.nodup_finRange b).imp fun {r₁ r₂} hne e h1 h2 => ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true, Prod.mk.injEq, not_false_eq_true]
      rintro ⟨h, _⟩; cases (ckpSplitEquiv b).injective h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        · have hi := (ckpSplitEquiv b).injective (Prod.mk.inj h).1
          injection hi with _ h2'; injection h2' with hr; exact hne hr
  · rw [List.nodup_flatMap]
    refine ⟨fun r _ => ?_, (List.nodup_finRange b).imp fun {r₁ r₂} hne e h1 h2 => ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true, Prod.mk.injEq, not_false_eq_true]
      rintro ⟨h, _⟩; cases (ckpSplitEquiv b).injective h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        · have hi := (ckpSplitEquiv b).injective (Prod.mk.inj h).1
          injection hi with _ h2'; injection h2' with hr; exact hne hr
  · intro a h1 b' h2 hab; subst hab
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
      or_false] at h1 h2
    rcases h1 with ⟨r₁, rfl | rfl⟩ <;> rcases h2 with ⟨r₂, h | h⟩ <;>
      · have hi := (ckpSplitEquiv b).injective (Prod.mk.inj h).1; cases hi

/-- `CKP '17` / `ACHKP '21` `CutSplitInstance` with cut capacity `4 * b`. -/
def ckpSplitCutInstance (b : Nat) :
    CutSplitInstance (Fin (2 ^ b * 2 ^ b) → Bool) (Fin (2 ^ b * 2 ^ b) → Bool)
      (ckpSplitVerts b) (fun _ => Unit) where
  side v := ((ckpSplitEquiv b).symm v).1
  cutEdges := ckpSplitCutEdges b
  cut_side e he := by
    rw [mem_ckpSplitCutEdges_iff] at he
    rcases he with ⟨r, p, h1, h2⟩ | ⟨r, p, h1, h2⟩ <;> simp [h1, h2, Equiv.symm_apply_apply]
  cut_nodup := nodup_ckpSplitCutEdges b
  graph x y := ckpSplitGraph b x y
  adjA x u v := (ckpSplitGraph b x (fun _ => false)).adj u v
  adjB y u v := (ckpSplitGraph b (fun _ => false) y).adj u v
  adj_A_eq x y u v hu hv := by
    dsimp only [ckpSplitGraph, graphOfEquiv]
    rcases hu' : (ckpSplitEquiv b).symm u with ⟨su, au⟩
    rcases hv' : (ckpSplitEquiv b).symm v with ⟨sv, av⟩
    rw [hu'] at hu; rw [hv'] at hv; subst hu; subst hv
    cases au <;> cases av <;> rfl
  adj_B_eq x y u v hu hv := by
    dsimp only [ckpSplitGraph, graphOfEquiv]
    rcases hu' : (ckpSplitEquiv b).symm u with ⟨su, au⟩
    rcases hv' : (ckpSplitEquiv b).symm v with ⟨sv, av⟩
    rw [hu'] at hu; rw [hv'] at hv; subst hu; subst hv
    cases au <;> cases av <;> rfl
  adj_cut_iff x y u v hu hv := by
    rw [mem_ckpSplitCutEdges_iff]
    dsimp only [ckpSplitGraph, graphOfEquiv]
    have hru : u = ckpSplitEquiv b ((ckpSplitEquiv b).symm u) := ((ckpSplitEquiv b).apply_symm_apply u).symm
    have hrv : v = ckpSplitEquiv b ((ckpSplitEquiv b).symm v) := ((ckpSplitEquiv b).apply_symm_apply v).symm
    rcases hu' : (ckpSplitEquiv b).symm u with ⟨su, au⟩
    rcases hv' : (ckpSplitEquiv b).symm v with ⟨sv, av⟩
    rw [hu'] at hu hru; rw [hv'] at hv hrv; subst hu; subst hv
    conv_rhs => rw [hru, hrv]
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, true_and]
    cases au <;> cases av <;> simp [ckpSplitAdj]
  inp _ _ _ := ()
  inpA _ _ := ()
  inpB _ _ := ()
  inp_A_eq _ _ _ _ := rfl
  inp_B_eq _ _ _ _ := rfl

/-- Helper assigning each `CKPSplitVert b` its clique index in `Fin (4 + 4 * b)`. -/
def ckpSplitCliqueIdAux {b : Nat} : CKPSplitVert b → Fin (4 + 4 * b)
  | (false, .c1 _) => ⟨0, by omega⟩
  | (false, .c2 _) => ⟨1, by omega⟩
  | (true, .c1 _) => ⟨2, by omega⟩
  | (true, .c2 _) => ⟨3, by omega⟩
  | (false, .f1 r p) => ⟨4 + 2 * r.val + (if p then 1 else 0), by
      have := r.isLt; cases p <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩
  | (true, .f1 r p) => ⟨4 + 2 * r.val + (if p then 1 else 0), by
      have := r.isLt; cases p <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩
  | (false, .f2 r p) => ⟨4 + 2 * b + 2 * r.val + (if p then 1 else 0), by
      have := r.isLt; cases p <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩
  | (true, .f2 r p) => ⟨4 + 2 * b + 2 * r.val + (if p then 1 else 0), by
      have := r.isLt; cases p <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩

/-- Partition of `ckpSplitVerts b` into `4 + 4 * b` cliques (`A₁, A₂, B₁, B₂` + `4 * b` cut edges). -/
def ckpSplitCliqueId {b : Nat} (v : Fin (ckpSplitVerts b)) : Fin (4 + 4 * b) :=
  ckpSplitCliqueIdAux ((ckpSplitEquiv b).symm v)

/-- Helper recovering `(r₁ = r₂ ∧ p₁ = p₂)` from equality of `2 * r + (if p then 1 else 0)`. -/
private theorem bitSlot_inj {b : Nat} {r₁ r₂ : Fin b} {p₁ p₂ : Bool}
    (h : 2 * r₁.val + (if p₁ then 1 else 0) = 2 * r₂.val + (if p₂ then 1 else 0)) :
    r₁ = r₂ ∧ p₁ = p₂ :=
  ⟨Fin.ext (by cases p₁ <;> cases p₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at h <;> omega),
   by cases p₁ <;> cases p₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at h <;> first | rfl | omega⟩

/-- Distinct vertices in the same `ckpSplitCliqueId` clique are adjacent in `ckpSplitGraph b x y`. -/
theorem ckpSplitCliqueId_adj {b : Nat} (x y : Fin (2 ^ b * 2 ^ b) → Bool)
    {u v : Fin (ckpSplitVerts b)} (hne : u ≠ v) (hcid : ckpSplitCliqueId u = ckpSplitCliqueId v) :
    (ckpSplitGraph b x y).adj u v = true := by
  dsimp only [ckpSplitGraph, graphOfEquiv]
  dsimp only [ckpSplitCliqueId] at hcid
  have hne' : (ckpSplitEquiv b).symm u ≠ (ckpSplitEquiv b).symm v :=
    fun h => hne ((ckpSplitEquiv b).symm.injective h)
  rcases cu : (ckpSplitEquiv b).symm u with ⟨su, au⟩
  rcases cv : (ckpSplitEquiv b).symm v with ⟨sv, av⟩
  rw [cu, cv] at hcid hne'
  have hv := congrArg Fin.val hcid
  have hbit : ∀ {r : Fin b} {p : Bool}, 2 * r.val + (if p then 1 else 0) < 2 * b := fun {r p} => by
    have := r.isLt; cases p <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  cases su <;> cases sv <;> cases au <;> cases av <;> simp only [ckpSplitCliqueIdAux] at hv
  all_goals
    first
    | omega
    | (rename_i r p; have := @hbit r p; omega)
    | (rename_i _ r p; have := @hbit r p; omega)
    | (rename_i r₁ p₁ r₂ p₂; have := @hbit r₁ p₁; have := @hbit r₂ p₂; omega)
    | (simp [ckpSplitAdj]; intro h; subst h; exact hne' rfl)
    | (rename_i r₁ p₁ r₂ p₂; obtain ⟨rfl, rfl⟩ := bitSlot_inj (r₁ := r₁) (r₂ := r₂) (p₁ := p₁) (p₂ := p₂) (by omega);
       first | exact absurd rfl hne' | simp [ckpSplitAdj])

/-- **Exact `CKP '17` / `ACHKP '21` `MaxIS` Equivalence (`ckpSplitGraph_hasIndSet_iff`):**
`ckpSplitGraph b x y` has an independent set of size `4 + 4 * b` iff `intersectFn (2^b * 2^b) x y = true`. -/
theorem ckpSplitGraph_hasIndSet_iff (b : Nat) (x y : Fin (2 ^ b * 2 ^ b) → Bool) :
    HasIndSet (ckpSplitGraph b x y) (4 + 4 * b) ↔ intersectFn (2 ^ b * 2 ^ b) x y = true := by
  rw [intersectFn_pair_eq_true_iff (Nat.two_pow_pos b)]
  constructor
  · rintro ⟨S, hcard, hind⟩
    have hinj : Set.InjOn ckpSplitCliqueId (S : Set (Fin (ckpSplitVerts b))) := by
      intro u hu v hv hcid; by_contra hne
      have := ckpSplitCliqueId_adj x y hne hcid; have hno := hind u hu v hv; rw [this] at hno; cases hno
    have himg : S.image ckpSplitCliqueId = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin])
    have hhit : ∀ c : Fin (4 + 4 * b), ∃ v ∈ S, ckpSplitCliqueId v = c := fun c =>
      Finset.mem_image.mp (himg ▸ Finset.mem_univ c)
    obtain ⟨va1, hva1, hca1⟩ := hhit ⟨0, by omega⟩
    obtain ⟨va2, hva2, hca2⟩ := hhit ⟨1, by omega⟩
    obtain ⟨vb1, hvb1, hcb1⟩ := hhit ⟨2, by omega⟩
    obtain ⟨vb2, hvb2, hcb2⟩ := hhit ⟨3, by omega⟩
    have ex_c : ∀ (v : Fin (ckpSplitVerts b)) (idx : Nat) (hidx : idx < 4 + 4 * b),
        ckpSplitCliqueId v = ⟨idx, hidx⟩ →
        (idx = 0 → ∃ i, (ckpSplitEquiv b).symm v = (false, .c1 i)) ∧
        (idx = 1 → ∃ j, (ckpSplitEquiv b).symm v = (false, .c2 j)) ∧
        (idx = 2 → ∃ i, (ckpSplitEquiv b).symm v = (true, .c1 i)) ∧
        (idx = 3 → ∃ j, (ckpSplitEquiv b).symm v = (true, .c2 j)) := by
      intro v idx _ hc
      dsimp only [ckpSplitCliqueId] at hc
      have hv := congrArg Fin.val hc
      rcases h : (ckpSplitEquiv b).symm v with ⟨s, a⟩
      rw [h] at hv
      cases s <;> cases a <;> dsimp only [ckpSplitCliqueIdAux] at hv <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
        intro heq <;> first | omega | exact ⟨_, rfl⟩
    obtain ⟨i, hi⟩ := (ex_c va1 0 _ hca1).1 rfl
    obtain ⟨j, hj⟩ := (ex_c va2 1 _ hca2).2.1 rfl
    obtain ⟨i', hi'⟩ := (ex_c vb1 2 _ hcb1).2.2.1 rfl
    obtain ⟨j', hj'⟩ := (ex_c vb2 3 _ hcb2).2.2.2 rfl
    have hbit : ∀ {r' : Fin b} {q : Bool}, 2 * r'.val + (if q then 1 else 0) < 2 * b := fun {r' q} => by
      have := r'.isLt; cases q <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    have hii' : i = i' := by
      by_contra hne
      obtain ⟨r, hr⟩ := exists_testBit_ne hne
      let p := i.val.testBit r.val
      obtain ⟨vf, hvf, hcf⟩ := hhit ⟨4 + 2 * r.val + (if p then 1 else 0), by have := @hbit r p; omega⟩
      dsimp only [ckpSplitCliqueId] at hcf; have hfv := congrArg Fin.val hcf
      rcases h : (ckpSplitEquiv b).symm vf with ⟨sf, af⟩; rw [h] at hfv
      cases sf <;> cases af <;> simp only [ckpSplitCliqueIdAux] at hfv
      all_goals
        first
        | (have := @hbit r p; omega)
        | (rename_i r' q
           obtain ⟨hr_eq, hp_eq⟩ := bitSlot_inj (r₁ := r') (r₂ := r) (p₁ := q) (p₂ := p) (by omega)
           subst hr_eq
           first
           | (have hno := hind va1 hva1 vf hvf; dsimp only [ckpSplitGraph, graphOfEquiv] at hno
              rw [hi, h] at hno; simp only [ckpSplitAdj, hp_eq, p, decide_true] at hno
              exact Bool.noConfusion hno)
           | (have hno := hind vb1 hvb1 vf hvf; dsimp only [ckpSplitGraph, graphOfEquiv] at hno
              rw [hi', h] at hno
              have hne' : i'.val.testBit r'.val ≠ p := Ne.symm hr
              simp [ckpSplitAdj, hp_eq, hne'] at hno))
    have hjj' : j = j' := by
      by_contra hne
      obtain ⟨r, hr⟩ := exists_testBit_ne hne
      let p := j.val.testBit r.val
      obtain ⟨vf, hvf, hcf⟩ := hhit ⟨4 + 2 * b + 2 * r.val + (if p then 1 else 0), by have := @hbit r p; omega⟩
      dsimp only [ckpSplitCliqueId] at hcf; have hfv := congrArg Fin.val hcf
      rcases h : (ckpSplitEquiv b).symm vf with ⟨sf, af⟩; rw [h] at hfv
      cases sf <;> cases af <;> simp only [ckpSplitCliqueIdAux] at hfv
      all_goals
        first
        | (have := @hbit r p; omega)
        | (rename_i r' q; have := @hbit r' q; omega)
        | (rename_i r' q
           obtain ⟨hr_eq, hp_eq⟩ := bitSlot_inj (r₁ := r') (r₂ := r) (p₁ := q) (p₂ := p) (by omega)
           subst hr_eq
           first
           | (have hno := hind va2 hva2 vf hvf; dsimp only [ckpSplitGraph, graphOfEquiv] at hno
              rw [hj, h] at hno; simp only [ckpSplitAdj, hp_eq, p, decide_true] at hno
              exact Bool.noConfusion hno)
           | (have hno := hind vb2 hvb2 vf hvf; dsimp only [ckpSplitGraph, graphOfEquiv] at hno
              rw [hj', h] at hno
              have hne' : j'.val.testBit r'.val ≠ p := Ne.symm hr
              simp [ckpSplitAdj, hp_eq, hne'] at hno))
    subst hii'; subst hjj'
    refine ⟨i, j, ?_, ?_⟩
    · have hno := hind va1 hva1 va2 hva2
      dsimp only [ckpSplitGraph, graphOfEquiv] at hno
      rw [hi, hj] at hno; simp [ckpSplitAdj] at hno; exact hno
    · have hno := hind vb1 hvb1 vb2 hvb2
      dsimp only [ckpSplitGraph, graphOfEquiv] at hno
      rw [hi', hj'] at hno; simp [ckpSplitAdj] at hno; exact hno
  · rintro ⟨i, j, hx, hy⟩
    let pick : Fin (4 + 4 * b) → Fin (ckpSplitVerts b) := fun c =>
      if h0 : c.val = 0 then ckpSplitEquiv b (false, .c1 i)
      else if h1 : c.val = 1 then ckpSplitEquiv b (false, .c2 j)
      else if h2 : c.val = 2 then ckpSplitEquiv b (true, .c1 i)
      else if h3 : c.val = 3 then ckpSplitEquiv b (true, .c2 j)
      else if h4 : c.val < 4 + 2 * b then
        let r : Fin b := ⟨(c.val - 4) / 2, by omega⟩
        let p : Bool := decide ((c.val - 4) % 2 = 1)
        if i.val.testBit r.val = p then ckpSplitEquiv b (true, .f1 r p)
        else ckpSplitEquiv b (false, .f1 r p)
      else
        let r : Fin b := ⟨(c.val - (4 + 2 * b)) / 2, by have := c.isLt; omega⟩
        let p : Bool := decide ((c.val - (4 + 2 * b)) % 2 = 1)
        if j.val.testBit r.val = p then ckpSplitEquiv b (true, .f2 r p)
        else ckpSplitEquiv b (false, .f2 r p)
    have hcid_pick : ∀ c : Fin (4 + 4 * b), ckpSplitCliqueId (pick c) = c := by
      intro c; apply Fin.ext; dsimp only [pick, ckpSplitCliqueId]
      split_ifs <;> rw [(ckpSplitEquiv b).symm_apply_apply] <;> dsimp only [ckpSplitCliqueIdAux]
      all_goals
        first
        | omega
        | (by_cases hm : (c.val - 4) % 2 = 1 <;>
             simp only [hm, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> omega)
        | (by_cases hm : (c.val - (4 + 2 * b)) % 2 = 1 <;>
             simp only [hm, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> omega)
    have hpinj : Function.Injective pick := fun c₁ c₂ h => by
      have := congrArg ckpSplitCliqueId h; rwa [hcid_pick c₁, hcid_pick c₂] at this
    -- Membership predicate for the `4 + 4 * b` chosen vertices in `CKPSplitVert b`.
    let inPick : CKPSplitVert b → Prop
      | (false, .c1 i') => i' = i
      | (false, .c2 j') => j' = j
      | (true, .c1 i') => i' = i
      | (true, .c2 j') => j' = j
      | (true, .f1 r p) => i.val.testBit r.val = p
      | (false, .f1 r p) => i.val.testBit r.val ≠ p
      | (true, .f2 r p) => j.val.testBit r.val = p
      | (false, .f2 r p) => j.val.testBit r.val ≠ p
    have hpick_in : ∀ c : Fin (4 + 4 * b), inPick ((ckpSplitEquiv b).symm (pick c)) := by
      intro c; dsimp only [pick]
      split_ifs with h0 h1 h2 h3 h4 ht1 ht2 <;>
        (rw [(ckpSplitEquiv b).symm_apply_apply]; try (dsimp only [inPick]; first | exact ht1 | exact ht2))
    have hshape_ind : ∀ u v : CKPSplitVert b, inPick u → inPick v → ckpSplitAdj x y u v = false := by
      rintro ⟨s₁, a₁⟩ ⟨s₂, a₂⟩ h1 h2
      dsimp only [inPick] at h1 h2
      match s₁, a₁, s₂, a₂ with
      | false, .c1 _, false, .c1 _ | true, .c1 _, true, .c1 _
      | false, .c2 _, false, .c2 _ | true, .c2 _, true, .c2 _ =>
          subst h1; subst h2; simp [ckpSplitAdj]
      | false, .c1 _, false, .c2 _ | false, .c2 _, false, .c1 _ =>
          subst h1; subst h2; simp [ckpSplitAdj, hx]
      | true, .c1 _, true, .c2 _ | true, .c2 _, true, .c1 _ =>
          subst h1; subst h2; simp [ckpSplitAdj, hy]
      | false, .c1 _, false, .f1 _ _ | false, .c2 _, false, .f2 _ _ =>
          subst h1; exact decide_eq_false h2
      | false, .f1 _ _, false, .c1 _ | false, .f2 _ _, false, .c2 _ =>
          subst h2; exact decide_eq_false h1
      | true, .c1 _, true, .f1 _ p | true, .c2 _, true, .f2 _ p =>
          subst h1; dsimp only [ckpSplitAdj]; rw [h2]; cases p <;> rfl
      | true, .f1 _ p, true, .c1 _ | true, .f2 _ p, true, .c2 _ =>
          subst h2; dsimp only [ckpSplitAdj]; rw [h1]; cases p <;> rfl
      | false, .f1 _ _, true, .f1 _ _ | false, .f2 _ _, true, .f2 _ _ =>
          exact decide_eq_false fun ⟨hr, hp⟩ => by subst hr; subst hp; exact h1 h2
      | true, .f1 _ _, false, .f1 _ _ | true, .f2 _ _, false, .f2 _ _ =>
          exact decide_eq_false fun ⟨hr, hp⟩ => by subst hr; subst hp; exact h2 h1
      | false, .c1 _, true, a | true, .c1 _, false, a | false, .c2 _, true, a | true, .c2 _, false, a =>
          cases a <;> rfl
      | false, .c1 _, false, .f2 _ _ | false, .f2 _ _, false, .c1 _
      | false, .c2 _, false, .f1 _ _ | false, .f1 _ _, false, .c2 _
      | true, .c1 _, true, .f2 _ _ | true, .f2 _ _, true, .c1 _
      | true, .c2 _, true, .f1 _ _ | true, .f1 _ _, true, .c2 _
      | false, .f1 _ _, false, .f1 _ _ | false, .f1 _ _, false, .f2 _ _
      | false, .f2 _ _, false, .f1 _ _ | false, .f2 _ _, false, .f2 _ _
      | true, .f1 _ _, true, .f1 _ _ | true, .f1 _ _, true, .f2 _ _
      | true, .f2 _ _, true, .f1 _ _ | true, .f2 _ _, true, .f2 _ _
      | false, .f1 _ _, true, .c1 _ | false, .f1 _ _, true, .c2 _ | false, .f1 _ _, true, .f2 _ _
      | false, .f2 _ _, true, .c1 _ | false, .f2 _ _, true, .c2 _ | false, .f2 _ _, true, .f1 _ _
      | true, .f1 _ _, false, .c1 _ | true, .f1 _ _, false, .c2 _ | true, .f1 _ _, false, .f2 _ _
      | true, .f2 _ _, false, .c1 _ | true, .f2 _ _, false, .c2 _ | true, .f2 _ _, false, .f1 _ _ =>
          rfl
    refine ⟨Finset.univ.image pick,
      by rw [Finset.card_image_of_injective _ hpinj, Finset.card_univ, Fintype.card_fin], ?_⟩
    intro u hu v hv
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.mp hv
    exact hshape_ind _ _ (hpick_in c₁) (hpick_in c₂)

/-- **Exact `CKP '17` / `ACHKP '21` `MVC` Equivalence (`ckpSplitGraph_hasVertexCover_iff`):**
By live Gallai complement duality (`hasVertexCover_iff_hasIndSet_sub`), `ckpSplitGraph b x y` has a
vertex cover of size `≤ 4 * (2^b - 1) + 4 * b` iff `intersectFn (2^b * 2^b) x y = true`. -/
theorem ckpSplitGraph_hasVertexCover_iff (b : Nat) (x y : Fin (2 ^ b * 2 ^ b) → Bool) :
    HasVertexCover (ckpSplitGraph b x y) (4 * (2 ^ b - 1) + 4 * b) ↔
      intersectFn (2 ^ b * 2 ^ b) x y = true := by
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hsub : ckpSplitVerts b - (4 * (2 ^ b - 1) + 4 * b) = 4 + 4 * b := by
    dsimp only [ckpSplitVerts, ckpSplitHalf]; omega
  rw [hasVertexCover_iff_hasIndSet_sub, hsub, ckpSplitGraph_hasIndSet_iff]

/-- Decidable `Bool` indicator for `HasIndSet G s`. -/
def hasIndSetBool {n : Nat} (G : SimpleGraphSpec n) (s : Nat) : Bool :=
  decide (∃ S : Finset (Fin n), S.card = s ∧ ∀ u ∈ S, ∀ v ∈ S, G.adj u v = false)

/-- `hasIndSetBool G s = true ↔ HasIndSet G s`. -/
theorem hasIndSetBool_eq_true_iff {n : Nat} (G : SimpleGraphSpec n) (s : Nat) :
    hasIndSetBool G s = true ↔ HasIndSet G s := by
  dsimp only [hasIndSetBool, HasIndSet, IsIndSet]; exact decide_eq_true_iff

/-- Decidable `Bool` indicator for `HasVertexCover G s`. -/
def hasVertexCoverBool {n : Nat} (G : SimpleGraphSpec n) (s : Nat) : Bool :=
  decide (∃ C : Finset (Fin n), C.card ≤ s ∧ ∀ u v : Fin n, G.adj u v = true → u ∈ C ∨ v ∈ C)

/-- `hasVertexCoverBool G s = true ↔ HasVertexCover G s`. -/
theorem hasVertexCoverBool_eq_true_iff {n : Nat} (G : SimpleGraphSpec n) (s : Nat) :
    hasVertexCoverBool G s = true ↔ HasVertexCover G s := by
  dsimp only [hasVertexCoverBool, HasVertexCover]; exact decide_eq_true_iff

/-- **CKP '17 / ACHKP '21 Unconditional Quadratic `MaxIS` `CONGEST` Lower Bound:**
`2 ^ b * 2 ^ b ≤ 46080 * r * (4 * b) * B + 47422` (`Ω(n² / (B log n))`). -/
theorem ckp17_maxIS_congest_quadratic_lb {b B r : Nat} {State : Fin (ckpSplitVerts b) → Type}
    (P : PubRandCONGESTProtocol (ckpSplitVerts b) B r State (fun _ => Unit) (fun _ => Bool))
    (hsol : ∀ x y,
      3 * countFin (fun ω =>
        (P.prot ω).runAllAccept (ckpSplitGraph b x y) (fun _ => ()) r !=
          hasIndSetBool (ckpSplitGraph b x y) (4 + 4 * b)) ≤ P.R) :
    2 ^ b * 2 ^ b ≤ 46080 * r * (4 * b) * B + 47422 := by
  have hlb := congest_cut_intersect_bpp_allAccept_lb (ckpSplitCutInstance b) P (fun x y => by
    have heq : hasIndSetBool (ckpSplitGraph b x y) (4 + 4 * b) =
        intersectFn (2 ^ b * 2 ^ b) x y := by
      apply Bool.eq_iff_iff.mpr; rw [hasIndSetBool_eq_true_iff, ckpSplitGraph_hasIndSet_iff]
    simpa only [ckpSplitCutInstance, heq] using hsol x y)
  dsimp only [CutSplitInstance.cutCap, ckpSplitCutInstance] at hlb
  rwa [ckpSplitCutEdges_length] at hlb

/-- **CKP '17 / ACHKP '21 Unconditional Quadratic `MVC` `CONGEST` Lower Bound:**
`2 ^ b * 2 ^ b ≤ 46080 * r * (4 * b) * B + 47422` (`Ω(n² / (B log n))`). -/
theorem ckp17_mvc_congest_quadratic_lb {b B r : Nat} {State : Fin (ckpSplitVerts b) → Type}
    (P : PubRandCONGESTProtocol (ckpSplitVerts b) B r State (fun _ => Unit) (fun _ => Bool))
    (hsol : ∀ x y,
      3 * countFin (fun ω =>
        (P.prot ω).runAllAccept (ckpSplitGraph b x y) (fun _ => ()) r !=
          hasVertexCoverBool (ckpSplitGraph b x y) (4 * (2 ^ b - 1) + 4 * b)) ≤ P.R) :
    2 ^ b * 2 ^ b ≤ 46080 * r * (4 * b) * B + 47422 := by
  have hlb := congest_cut_intersect_bpp_allAccept_lb (ckpSplitCutInstance b) P (fun x y => by
    have heq : hasVertexCoverBool (ckpSplitGraph b x y) (4 * (2 ^ b - 1) + 4 * b) =
        intersectFn (2 ^ b * 2 ^ b) x y := by
      apply Bool.eq_iff_iff.mpr; rw [hasVertexCoverBool_eq_true_iff, ckpSplitGraph_hasVertexCover_iff]
    simpa only [ckpSplitCutInstance, heq] using hsol x y)
  dsimp only [CutSplitInstance.cutCap, ckpSplitCutInstance] at hlb
  rwa [ckpSplitCutEdges_length] at hlb

/-! ### 3.2 `(2 log₂ k + 4)`-Cut Binary-Tree `3`-Coloring / `χ`-Coloring Gadget -/

/-- Heap path index starting at root `1` and branching left (`0`) or right (`1`) by `bits`. -/
def pathHeap (b : Nat) (bits : Fin b → Bool) : (h : Nat) → h ≤ b → Nat
  | 0, _ => 1
  | h + 1, hh => 2 * pathHeap b bits h (Nat.le_of_succ_le hh) + (if bits ⟨h, hh⟩ then 1 else 0)

/-- Exact range of `pathHeap b bits h`: `2 ^ h ≤ pathHeap b bits h hh < 2 ^ (h + 1)`. -/
theorem pathHeap_bounds (b : Nat) (bits : Fin b → Bool) :
    ∀ (h : Nat) (hh : h ≤ b), 2 ^ h ≤ pathHeap b bits h hh ∧ pathHeap b bits h hh < 2 ^ (h + 1)
  | 0, _ => by simp [pathHeap]
  | h + 1, hh => by
      have ih := pathHeap_bounds b bits h (Nat.le_of_succ_le hh)
      dsimp only [pathHeap]; rw [Nat.pow_succ, Nat.pow_succ]
      cases bits ⟨h, hh⟩ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

/-- Exact `Nat.log 2` of `pathHeap b bits h` is `h`. -/
theorem pathHeap_log (b : Nat) (bits : Fin b → Bool) (h : Nat) (hh : h ≤ b) :
    Nat.log 2 (pathHeap b bits h hh) = h := by
  have hb := pathHeap_bounds b bits h hh
  have hp0 : pathHeap b bits h hh ≠ 0 := by have := Nat.one_le_two_pow (n := h); omega
  exact le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hp0 hb.2))
    (Nat.le_log_of_pow_le (by decide) hb.1)

/-- Leaf index `∈ Fin (2^b)` selected by `b` Boolean bits via `pathHeap`. -/
def bitsToLeaf (b : Nat) (bits : Fin b → Bool) : Fin (2 ^ b) :=
  ⟨pathHeap b bits b (Nat.le_refl b) - 2 ^ b, by
    have hb := pathHeap_bounds b bits b (Nat.le_refl b); rw [Nat.pow_succ] at hb; omega⟩

/-- MSB-first binary expansion `Fin (2^b) → (Fin b → Bool)`. -/
def leafToBits (b : Nat) (i : Fin (2 ^ b)) : Fin b → Bool :=
  fun r => i.val.testBit (b - 1 - r.val)

/-- `pathHeap b (leafToBits b i) h = 2^h + i / 2^(b - h)` for all `h ≤ b`. -/
theorem pathHeap_leafToBits (b : Nat) (i : Fin (2 ^ b)) :
    ∀ (h : Nat) (hh : h ≤ b), pathHeap b (leafToBits b i) h hh = 2 ^ h + i.val / 2 ^ (b - h)
  | 0, _ => by dsimp only [pathHeap]; rw [Nat.sub_zero, Nat.div_eq_of_lt i.isLt]; simp
  | h + 1, hh => by
      have ih := pathHeap_leafToBits b i h (Nat.le_of_succ_le hh)
      dsimp only [pathHeap, leafToBits]; rw [ih]
      have hpow : 2 ^ (b - h) = 2 * 2 ^ (b - (h + 1)) := by
        have : b - h = (b - (h + 1)) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      have hsub : b - 1 - h = b - (h + 1) := by omega
      have htb : i.val.testBit (b - 1 - h) = decide ((i.val / 2 ^ (b - (h + 1))) % 2 = 1) := by
        rw [hsub]
        unfold Nat.testBit
        rw [Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
        have hlt2 : (i.val / 2 ^ (b - (h + 1))) % 2 < 2 := Nat.mod_lt _ (by decide)
        by_cases h1 : (i.val / 2 ^ (b - (h + 1))) % 2 = 1
        · simp [h1]
        · have h0 : (i.val / 2 ^ (b - (h + 1))) % 2 = 0 := by omega
          simp [h0]
      change 2 * (2 ^ h + i.val / 2 ^ (b - h)) +
          (if i.val.testBit (b - 1 - h) = true then 1 else 0) = _
      rw [htb]
      have hdiv2 : i.val / 2 ^ (b - (h + 1)) =
          2 * (i.val / 2 ^ (b - h)) + (i.val / 2 ^ (b - (h + 1))) % 2 := by
        rw [hpow, Nat.mul_comm 2 (2 ^ (b - (h + 1))), ← Nat.div_div_eq_div_mul]
        exact (Nat.div_add_mod _ 2).symm
      have hmod2 : (i.val / 2 ^ (b - (h + 1))) % 2 < 2 := Nat.mod_lt _ (by decide)
      rw [Nat.pow_succ]
      by_cases hm : (i.val / 2 ^ (b - (h + 1))) % 2 = 1
      · simp only [hm, decide_true, ↓reduceIte]; omega
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- Predicate checking whether heap node `p` lies on the path `pathHeap b bits`. -/
def isOnBitsPath (b : Nat) (bits : Fin b → Bool) (p : Nat) : Bool :=
  if hp : Nat.log 2 p ≤ b then decide (p = pathHeap b bits (Nat.log 2 p) hp) else false

/-- Half-side vertex type for the `CKP '17` `(2 log₂ k + 4)`-cut `3`-coloring gadget. -/
inductive CKPColorHalf (b : Nat) where
  | cF | cT | cB
  | idx1 (r : Fin b) | idx1Bar (r : Fin b)
  | idx2 (r : Fin b) | idx2Bar (r : Fin b)
  | t1 (t : Fin (2 ^ (b + 1) - 1)) | g1 (q : Fin (2 ^ b - 1)) (dir : Bool)
  | t2 (t : Fin (2 ^ (b + 1) - 1)) | g2 (q : Fin (2 ^ b - 1)) (dir : Bool)
  deriving DecidableEq

/-- Full vertex type `Bool × CKPColorHalf b` (`false` = Alice `A`, `true` = Bob `B`). -/
abbrev CKPColorVert (b : Nat) := Bool × CKPColorHalf b

/-- Half-side vertex count of `ckp3ColorGraph b x y`: `8 * 2^b + 4 * b - 3` (for `b ≥ 1`). -/
abbrev ckpColorHalfCard (b : Nat) : Nat :=
  3 + 4 * b + 2 * (2 ^ (b + 1) - 1) + 4 * (2 ^ b - 1)

/-- Total vertex count of `ckp3ColorGraph b x y`: `2 * ckpColorHalfCard b = Θ(2^b)`. -/
abbrev ckpColorVerts (b : Nat) : Nat := 2 * ckpColorHalfCard b

/-- Explicit encoding `CKPColorHalf b → Fin (ckpColorHalfCard b)`. -/
def ckpColorHalfToFin {b : Nat} : CKPColorHalf b → Fin (ckpColorHalfCard b)
  | .cF => ⟨0, by dsimp only [ckpColorHalfCard]; omega⟩
  | .cT => ⟨1, by dsimp only [ckpColorHalfCard]; omega⟩
  | .cB => ⟨2, by dsimp only [ckpColorHalfCard]; omega⟩
  | .idx1 r => ⟨3 + r.val, by dsimp only [ckpColorHalfCard]; have := r.isLt; omega⟩
  | .idx1Bar r => ⟨3 + b + r.val, by dsimp only [ckpColorHalfCard]; have := r.isLt; omega⟩
  | .idx2 r => ⟨3 + 2 * b + r.val, by dsimp only [ckpColorHalfCard]; have := r.isLt; omega⟩
  | .idx2Bar r => ⟨3 + 3 * b + r.val, by dsimp only [ckpColorHalfCard]; have := r.isLt; omega⟩
  | .t1 t => ⟨3 + 4 * b + t.val, by dsimp only [ckpColorHalfCard]; have := t.isLt; omega⟩
  | .t2 t => ⟨3 + 4 * b + (2 ^ (b + 1) - 1) + t.val, by
      dsimp only [ckpColorHalfCard]; have := t.isLt; omega⟩
  | .g1 q d => ⟨3 + 4 * b + 2 * (2 ^ (b + 1) - 1) + 2 * q.val + (if d then 1 else 0), by
      dsimp only [ckpColorHalfCard]; have := q.isLt; cases d <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩
  | .g2 q d => ⟨3 + 4 * b + 2 * (2 ^ (b + 1) - 1) + 2 * (2 ^ b - 1) + 2 * q.val +
      (if d then 1 else 0), by
      dsimp only [ckpColorHalfCard]; have := q.isLt; cases d <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩

/-- Explicit decoding `Fin (ckpColorHalfCard b) → CKPColorHalf b`. -/
def ckpColorHalfOfFin {b : Nat} (v : Fin (ckpColorHalfCard b)) : CKPColorHalf b :=
  if h00 : v.val = 0 then .cF
  else if h01 : v.val = 1 then .cT
  else if h02 : v.val = 2 then .cB
  else if h1 : v.val < 3 + b then .idx1 ⟨v.val - 3, by omega⟩
  else if h2 : v.val < 3 + 2 * b then .idx1Bar ⟨v.val - (3 + b), by omega⟩
  else if h3 : v.val < 3 + 3 * b then .idx2 ⟨v.val - (3 + 2 * b), by omega⟩
  else if h4 : v.val < 3 + 4 * b then .idx2Bar ⟨v.val - (3 + 3 * b), by omega⟩
  else if h5 : v.val < 3 + 4 * b + (2 ^ (b + 1) - 1) then
    .t1 ⟨v.val - (3 + 4 * b), by omega⟩
  else if h6 : v.val < 3 + 4 * b + 2 * (2 ^ (b + 1) - 1) then
    .t2 ⟨v.val - (3 + 4 * b + (2 ^ (b + 1) - 1)), by omega⟩
  else if h7 : v.val < 3 + 4 * b + 2 * (2 ^ (b + 1) - 1) + 2 * (2 ^ b - 1) then
    .g1 ⟨(v.val - (3 + 4 * b + 2 * (2 ^ (b + 1) - 1))) / 2, by omega⟩
      (decide ((v.val - (3 + 4 * b + 2 * (2 ^ (b + 1) - 1))) % 2 = 1))
  else
    .g2 ⟨(v.val - (3 + 4 * b + 2 * (2 ^ (b + 1) - 1) + 2 * (2 ^ b - 1))) / 2, by
      have hv : v.val < 3 + 4 * b + 2 * (2 ^ (b + 1) - 1) + 4 * (2 ^ b - 1) := v.isLt; omega⟩
      (decide ((v.val - (3 + 4 * b + 2 * (2 ^ (b + 1) - 1) + 2 * (2 ^ b - 1))) % 2 = 1))

private theorem ckpColorHalf_right_inv (b : Nat) (v : Fin (ckpColorHalfCard b)) :
    ckpColorHalfToFin (ckpColorHalfOfFin v) = v := by
  apply Fin.ext; dsimp only [ckpColorHalfOfFin]
  have hv : v.val < 3 + 4 * b + 2 * (2 ^ (b + 1) - 1) + 4 * (2 ^ b - 1) := v.isLt
  by_cases h0 : v.val = 0; · simp only [h0, ↓reduceDIte, ckpColorHalfToFin]
  simp only [h0, ↓reduceDIte]
  by_cases h1 : v.val = 1; · simp only [h1, ↓reduceDIte, ckpColorHalfToFin]
  simp only [h1, ↓reduceDIte]
  by_cases h2 : v.val = 2; · simp only [h2, ↓reduceDIte, ckpColorHalfToFin]
  simp only [h2, ↓reduceDIte]
  by_cases h3 : v.val < 3 + b; · simp only [h3, ↓reduceDIte, ckpColorHalfToFin]; omega
  simp only [h3, ↓reduceDIte]
  by_cases h4 : v.val < 3 + 2 * b; · simp only [h4, ↓reduceDIte, ckpColorHalfToFin]; omega
  simp only [h4, ↓reduceDIte]
  by_cases h5 : v.val < 3 + 3 * b; · simp only [h5, ↓reduceDIte, ckpColorHalfToFin]; omega
  simp only [h5, ↓reduceDIte]
  by_cases h6 : v.val < 3 + 4 * b; · simp only [h6, ↓reduceDIte, ckpColorHalfToFin]; omega
  simp only [h6, ↓reduceDIte]
  by_cases h7 : v.val < 3 + 4 * b + (2 ^ (b + 1) - 1)
  · simp only [h7, ↓reduceDIte, ckpColorHalfToFin]; omega
  simp only [h7, ↓reduceDIte]
  by_cases h8 : v.val < 3 + 4 * b + 2 * (2 ^ (b + 1) - 1)
  · simp only [h8, ↓reduceDIte, ckpColorHalfToFin]; omega
  simp only [h8, ↓reduceDIte]
  by_cases h9 : v.val < 3 + 4 * b + 2 * (2 ^ (b + 1) - 1) + 2 * (2 ^ b - 1)
  · simp only [h9, ↓reduceDIte, ckpColorHalfToFin]
    by_cases hm : (v.val - (3 + 4 * b + 2 * (2 ^ (b + 1) - 1))) % 2 = 1 <;>
      simp only [hm, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> omega
  · simp only [h9, ↓reduceDIte, ckpColorHalfToFin]
    by_cases hm : (v.val - (3 + 4 * b + 2 * (2 ^ (b + 1) - 1) + 2 * (2 ^ b - 1))) % 2 = 1 <;>
      simp only [hm, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> omega

private theorem ckpColorHalfToFin_inj {b : Nat} : Function.Injective (ckpColorHalfToFin (b := b)) := by
  intro a₁ a₂ h; have hv := congrArg Fin.val h
  cases a₁ <;> cases a₂ <;> dsimp only [ckpColorHalfToFin] at hv <;>
    first
    | rfl
    | exact congrArg _ (Fin.ext (by omega))
    | omega
    | (split_ifs at hv <;> first | omega | exact congrArg₂ _ (Fin.ext (by omega)) (by simp_all))

/-- Explicit bijection `CKPColorHalf b ≃ Fin (ckpColorHalfCard b)`. -/
def ckpColorHalfEquiv (b : Nat) : CKPColorHalf b ≃ Fin (ckpColorHalfCard b) where
  toFun := ckpColorHalfToFin
  invFun := ckpColorHalfOfFin
  left_inv a := ckpColorHalfToFin_inj (ckpColorHalf_right_inv b (ckpColorHalfToFin a))
  right_inv := ckpColorHalf_right_inv b

/-- Explicit bijection `CKPColorVert b ≃ Fin (ckpColorVerts b)`. -/
def ckpColorEquiv (b : Nat) : CKPColorVert b ≃ Fin (ckpColorVerts b) where
  toFun p :=
    let k := (ckpColorHalfEquiv b p.2).val
    if p.1 = false then ⟨k, by dsimp only [ckpColorVerts]; have := (ckpColorHalfEquiv b p.2).isLt; omega⟩
    else ⟨ckpColorHalfCard b + k, by dsimp only [ckpColorVerts]; have := (ckpColorHalfEquiv b p.2).isLt; omega⟩
  invFun v :=
    if h : v.val < ckpColorHalfCard b then (false, (ckpColorHalfEquiv b).symm ⟨v.val, h⟩)
    else (true, (ckpColorHalfEquiv b).symm ⟨v.val - ckpColorHalfCard b, by
      have hv : v.val < 2 * ckpColorHalfCard b := v.isLt; omega⟩)
  left_inv p := by
    rcases p with ⟨s, a⟩
    cases s
    · simp only [↓reduceIte, (ckpColorHalfEquiv b a).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    · have hnot : ¬ (ckpColorHalfCard b + (ckpColorHalfEquiv b a).val < ckpColorHalfCard b) := by omega
      simp only [Bool.true_eq_false, ↓reduceIte, hnot, ↓reduceDIte]
      congr 1
      have hsub : (⟨ckpColorHalfCard b + (ckpColorHalfEquiv b a).val - ckpColorHalfCard b,
          by have := (ckpColorHalfEquiv b a).isLt; omega⟩ : Fin (ckpColorHalfCard b)) =
          ckpColorHalfEquiv b a := Fin.ext (by dsimp only; omega)
      rw [hsub, (ckpColorHalfEquiv b).symm_apply_apply]
  right_inv v := by
    apply Fin.ext
    by_cases h : v.val < ckpColorHalfCard b
    · simp only [h, ↓reduceDIte, ↓reduceIte, Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte, Bool.true_eq_false, ↓reduceIte, Equiv.apply_symm_apply]; omega

/-- Internal half-side adjacency of `ckp3ColorGraph` given `z : Fin (2^b * 2^b) → Bool`. -/
def ckpColorHalfAdj {b : Nat} (z : Fin (2 ^ b * 2 ^ b) → Bool) :
    CKPColorHalf b → CKPColorHalf b → Bool
  | .cF, .cT | .cT, .cF | .cF, .cB | .cB, .cF | .cT, .cB | .cB, .cT => true
  | .cB, .idx1 _ | .idx1 _, .cB | .cB, .idx1Bar _ | .idx1Bar _, .cB => true
  | .idx1 r₁, .idx1Bar r₂ | .idx1Bar r₂, .idx1 r₁ => decide (r₁ = r₂)
  | .cF, .idx2 _ | .idx2 _, .cF | .cF, .idx2Bar _ | .idx2Bar _, .cF => true
  | .idx2 r₁, .idx2Bar r₂ | .idx2Bar r₂, .idx2 r₁ => decide (r₁ = r₂)
  | .cF, .t1 _ | .t1 _, .cF => true
  | .cB, .t1 t | .t1 t, .cB => decide (t.val = 0)
  | .cB, .t2 _ | .t2 _, .cB => true
  | .cF, .t2 t | .t2 t, .cF => decide (t.val = 0)
  | .g1 q d, .t1 t | .t1 t, .g1 q d =>
      decide (t.val + 1 = q.val + 1 ∨ t.val + 1 = 2 * (q.val + 1) + (if d then 1 else 0))
  | .g1 q false, .idx1 r | .idx1 r, .g1 q false => decide (Nat.log 2 (q.val + 1) = r.val)
  | .g1 q true, .idx1Bar r | .idx1Bar r, .g1 q true => decide (Nat.log 2 (q.val + 1) = r.val)
  | .g2 q d, .t2 t | .t2 t, .g2 q d =>
      decide (t.val + 1 = q.val + 1 ∨ t.val + 1 = 2 * (q.val + 1) + (if d then 1 else 0))
  | .g2 q false, .idx2 r | .idx2 r, .g2 q false => decide (Nat.log 2 (q.val + 1) = r.val)
  | .g2 q true, .idx2Bar r | .idx2Bar r, .g2 q true => decide (Nat.log 2 (q.val + 1) = r.val)
  | .t1 t₁, .t2 t₂ | .t2 t₂, .t1 t₁ =>
      if h1 : 2 ^ b ≤ t₁.val + 1 ∧ 2 ^ b ≤ t₂.val + 1 then
        let i : Fin (2 ^ b) := ⟨t₁.val + 1 - 2 ^ b, by
          have ht1 := t₁.isLt; have h2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
          omega⟩
        let j : Fin (2 ^ b) := ⟨t₂.val + 1 - 2 ^ b, by
          have ht2 := t₂.isLt; have h2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
          omega⟩
        !z (pairIdx i j)
      else false
  | _, _ => false

/-- Fixed `(2 * b + 4)`-edge crossing adjacency between Alice and Bob in `ckp3ColorGraph`. -/
def ckpColorCutAdj {b : Nat} : CKPColorHalf b → CKPColorHalf b → Bool
  | .cT, .cF | .cB, .cF | .cF, .cT | .cB, .cT => true
  | .idx1Bar r₁, .idx1 r₂ => decide (r₁ = r₂)
  | .idx2Bar r₁, .idx2 r₂ => decide (r₁ = r₂)
  | _, _ => false

/-- Full adjacency of `ckp3ColorGraph b x y`. -/
def ckpColorAdj {b : Nat} (x y : Fin (2 ^ b * 2 ^ b) → Bool) :
    CKPColorVert b → CKPColorVert b → Bool
  | (false, u), (false, v) => ckpColorHalfAdj x u v
  | (true, u), (true, v) => ckpColorHalfAdj y u v
  | (false, u), (true, v) => ckpColorCutAdj u v
  | (true, u), (false, v) => ckpColorCutAdj v u

/-- Symmetry of `ckpColorHalfAdj`. -/
theorem ckpColorHalfAdj_symm {b : Nat} (z : Fin (2 ^ b * 2 ^ b) → Bool) (u v : CKPColorHalf b) :
    ckpColorHalfAdj z u v = ckpColorHalfAdj z v u := by
  cases u <;> cases v <;> try rfl
  all_goals
    try (rename_i d; cases d <;> rfl)
    try (rename_i _ d _; cases d <;> rfl)

/-- The `CKP '17` `(2 log₂ k + 4)`-cut `3`-colorability graph as a `SimpleGraphSpec`. -/
def ckp3ColorGraph (b : Nat) (x y : Fin (2 ^ b * 2 ^ b) → Bool) :
    SimpleGraphSpec (ckpColorVerts b) :=
  graphOfEquiv (ckpColorEquiv b) (ckpColorAdj x y)
    (fun u v => by rcases u with ⟨s₁, a₁⟩; rcases v with ⟨s₂, a₂⟩; cases s₁ <;> cases s₂ <;>
      first | exact ckpColorHalfAdj_symm _ _ _ | rfl)
    (fun u => by rcases u with ⟨s, a⟩; cases s <;> cases a <;> rfl)

/-- Explicit `(2 * b + 4)`-edge cut list of `ckp3ColorGraph b`. -/
def ckp3ColorCutEdges (b : Nat) : List (Fin (ckpColorVerts b) × Fin (ckpColorVerts b)) :=
  [(ckpColorEquiv b (false, .cT), ckpColorEquiv b (true, .cF)),
   (ckpColorEquiv b (false, .cB), ckpColorEquiv b (true, .cF)),
   (ckpColorEquiv b (false, .cF), ckpColorEquiv b (true, .cT)),
   (ckpColorEquiv b (false, .cB), ckpColorEquiv b (true, .cT))] ++
  ((List.finRange b).flatMap fun r =>
    [(ckpColorEquiv b (false, .idx1Bar r), ckpColorEquiv b (true, .idx1 r)),
     (ckpColorEquiv b (false, .idx2Bar r), ckpColorEquiv b (true, .idx2 r))])

/-- Exact cut capacity of `ckp3ColorGraph b` is `2 * b + 4`. -/
theorem ckp3ColorCutEdges_length (b : Nat) : (ckp3ColorCutEdges b).length = 2 * b + 4 := by
  dsimp only [ckp3ColorCutEdges]
  rw [List.length_append, List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
    List.length_finRange, smul_eq_mul]
  omega

/-- Membership characterization for `ckp3ColorCutEdges b`. -/
theorem mem_ckp3ColorCutEdges_iff {b : Nat} (u v : Fin (ckpColorVerts b)) :
    (u, v) ∈ ckp3ColorCutEdges b ↔
      ((ckpColorEquiv b).symm u).1 = false ∧ ((ckpColorEquiv b).symm v).1 = true ∧
      ckpColorCutAdj ((ckpColorEquiv b).symm u).2 ((ckpColorEquiv b).symm v).2 = true := by
  dsimp only [ckp3ColorCutEdges]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_finRange, true_and, Prod.mk.injEq]
  constructor
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;>
      simp [Equiv.symm_apply_apply, ckpColorCutAdj]
  · rintro ⟨hu, hv, hadj⟩
    have hru : u = ckpColorEquiv b (false, ((ckpColorEquiv b).symm u).2) := by
      conv_lhs => rw [← (ckpColorEquiv b).apply_symm_apply u]
      congr 1; exact Prod.ext hu rfl
    have hrv : v = ckpColorEquiv b (true, ((ckpColorEquiv b).symm v).2) := by
      conv_lhs => rw [← (ckpColorEquiv b).apply_symm_apply v]
      congr 1; exact Prod.ext hv rfl
    cases ha : ((ckpColorEquiv b).symm u).2 <;> cases hb : ((ckpColorEquiv b).symm v).2 <;>
      simp only [ha, hb, ckpColorCutAdj] at hadj <;> try cases hadj
    · rw [hru, hrv, ha, hb]; exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · rw [hru, hrv, ha, hb]; exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · rw [hru, hrv, ha, hb]; exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rw [hru, hrv, ha, hb]; exact Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · rename_i r₁ r₂; have hr := decide_eq_true_eq.mp hadj; subst hr
      rw [hru, hrv, ha, hb]; exact Or.inr ⟨r₁, Or.inl ⟨rfl, rfl⟩⟩
    · rename_i r₁ r₂; have hr := decide_eq_true_eq.mp hadj; subst hr
      rw [hru, hrv, ha, hb]; exact Or.inr ⟨r₁, Or.inr ⟨rfl, rfl⟩⟩

/-- `ckp3ColorCutEdges b` has no duplicate edges. -/
theorem nodup_ckp3ColorCutEdges (b : Nat) : (ckp3ColorCutEdges b).Nodup := by
  dsimp only [ckp3ColorCutEdges]; rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      Prod.mk.injEq, Equiv.apply_eq_iff_eq, not_or, not_false_eq_true, and_true]
    simp
  · rw [List.nodup_flatMap]
    refine ⟨fun r _ => ?_, (List.nodup_finRange b).imp fun {r₁ r₂} hne e h1 h2 => ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        Prod.mk.injEq, not_false_eq_true, and_true]
      rintro ⟨h, _⟩; cases (ckpColorEquiv b).injective h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        · have hi := (ckpColorEquiv b).injective (Prod.mk.inj h).1
          injection hi with _ h2'; cases h2'; try exact hne rfl
  · intro a h1 b' h2 hab; subst hab
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_finRange,
      true_and] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with ⟨r, h | h⟩ <;>
      · have hi := (ckpColorEquiv b).injective (Prod.mk.inj h).1; cases hi

/-- `CKP '17` `3`-coloring `CutSplitInstance` with cut capacity `2 * b + 4`. -/
def ckp3ColorCutInstance (b : Nat) :
    CutSplitInstance (Fin (2 ^ b * 2 ^ b) → Bool) (Fin (2 ^ b * 2 ^ b) → Bool)
      (ckpColorVerts b) (fun _ => Unit) where
  side v := ((ckpColorEquiv b).symm v).1
  cutEdges := ckp3ColorCutEdges b
  cut_side e he := by have h := (mem_ckp3ColorCutEdges_iff e.1 e.2).mp he; exact ⟨h.1, h.2.1⟩
  cut_nodup := nodup_ckp3ColorCutEdges b
  graph x y := ckp3ColorGraph b x y
  adjA x u v := (ckp3ColorGraph b x (fun _ => false)).adj u v
  adjB y u v := (ckp3ColorGraph b (fun _ => false) y).adj u v
  adj_A_eq x y u v hu hv := by
    dsimp only [ckp3ColorGraph, graphOfEquiv]
    rcases hu' : (ckpColorEquiv b).symm u with ⟨su, au⟩
    rcases hv' : (ckpColorEquiv b).symm v with ⟨sv, av⟩
    rw [hu'] at hu; rw [hv'] at hv; subst hu; subst hv
    cases au <;> cases av <;> rfl
  adj_B_eq x y u v hu hv := by
    dsimp only [ckp3ColorGraph, graphOfEquiv]
    rcases hu' : (ckpColorEquiv b).symm u with ⟨su, au⟩
    rcases hv' : (ckpColorEquiv b).symm v with ⟨sv, av⟩
    rw [hu'] at hu; rw [hv'] at hv; subst hu; subst hv
    cases au <;> cases av <;> rfl
  adj_cut_iff x y u v hu hv := by
    rw [mem_ckp3ColorCutEdges_iff]; dsimp only [ckp3ColorGraph, graphOfEquiv]
    rcases hu' : (ckpColorEquiv b).symm u with ⟨su, au⟩
    rcases hv' : (ckpColorEquiv b).symm v with ⟨sv, av⟩
    rw [hu'] at hu; rw [hv'] at hv; subst hu; subst hv; simp [ckpColorAdj]
  inp _ _ _ := ()
  inpA _ _ := ()
  inpB _ _ := ()
  inp_A_eq _ _ _ _ := rfl
  inp_B_eq _ _ _ _ := rfl

private theorem fin3_exhaustive {a b d c : Fin 3} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    c = a ∨ c = b ∨ c = d := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases c <;> simp_all

/-- Abstract tree-propagation soundness lemma shared by Tree 1 and Tree 2 of `ckp3ColorGraph`. -/
private theorem ckp3Color_tree_prop {b : Nat} (c0 c1 c2 : Fin 3)
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2)
    (bits : Fin b → Bool)
    (node : Fin (2 ^ (b + 1) - 1) → Fin 3)
    (gate : Fin (2 ^ b - 1) → Bool → Fin 3)
    (hroot : node ⟨0, by have := Nat.one_le_two_pow (n := b); rw [Nat.pow_succ]; omega⟩ = c1)
    (hnot0 : ∀ t, node t ≠ c0)
    (hgp : ∀ (q : Fin (2 ^ b - 1)) (d : Bool),
      gate q d ≠ node ⟨q.val, by have := q.isLt; rw [Nat.pow_succ]; omega⟩)
    (hgc : ∀ (q : Fin (2 ^ b - 1)) (d : Bool),
      gate q d ≠ node ⟨2 * (q.val + 1) + (if d then 1 else 0) - 1, by
        have := q.isLt; rw [Nat.pow_succ]; cases d <;>
          simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩)
    (hgb : ∀ (q : Fin (2 ^ b - 1)) (h : Nat) (hh : h < b),
      Nat.log 2 (q.val + 1) = h → gate q (bits ⟨h, hh⟩) ≠ c0) :
    ∀ (h : Nat) (hh : h ≤ b),
      let p := pathHeap b bits h hh
      have hp : p - 1 < 2 ^ (b + 1) - 1 := by
        have hb := pathHeap_bounds b bits h hh
        have hpow : 2 ^ (h + 1) ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have : 1 ≤ 2 ^ h := Nat.one_le_two_pow; omega
      node ⟨p - 1, hp⟩ = c1 := by
  intro h
  induction h with
  | zero => intro _; exact hroot
  | succ h ih =>
      intro hh
      have hpar := ih (Nat.le_of_succ_le hh)
      set p := pathHeap b bits h (Nat.le_of_succ_le hh)
      have hpb := pathHeap_bounds b bits h (Nat.le_of_succ_le hh)
      have hp1 : 1 ≤ p := Nat.le_trans Nat.one_le_two_pow hpb.1
      have hplt : p < 2 ^ b := Nat.lt_of_lt_of_le hpb.2 (Nat.pow_le_pow_right (by decide) hh)
      let q : Fin (2 ^ b - 1) := ⟨p - 1, by omega⟩
      let d : Bool := bits ⟨h, hh⟩
      have hq_log : Nat.log 2 (q.val + 1) = h := by
        dsimp only [q]; rw [Nat.sub_add_cancel hp1]; exact pathHeap_log b bits h _
      have hg0 : gate q d ≠ c0 := hgb q h hh hq_log
      have hg1 : gate q d ≠ c1 := by rw [← hpar]; exact hgp q d
      have hg2 : gate q d = c2 := by
        rcases fin3_exhaustive h01 h02 h12 (c := gate q d) with h0 | h0 | h0
        · exact absurd h0 hg0
        · exact absurd h0 hg1
        · exact h0
      have hch_ne := hgc q d
      have hch_eq : 2 * (q.val + 1) + (if d then 1 else 0) = pathHeap b bits (h + 1) hh := by
        dsimp only [q, d, pathHeap]; rw [Nat.sub_add_cancel hp1]
      rcases fin3_exhaustive h01 h02 h12 (c := node ⟨pathHeap b bits (h + 1) hh - 1, _⟩) with h0 | h0 | h0
      · exact absurd h0 (hnot0 _)
      · exact h0
      · exfalso; apply hch_ne; rw [hg2]; convert h0.symm using 2; apply Fin.ext; dsimp only; omega

/-- **Exact `CKP '17` `3`-Colorability Equivalence (`ckp3ColorGraph_is3Colorable_iff`):**
For every `b ≥ 1`, `ckp3ColorGraph b x y` is `3`-colorable iff `intersectFn (2^b * 2^b) x y = true`. -/
theorem ckp3ColorGraph_is3Colorable_iff {b : Nat} (_hb : 1 ≤ b) (x y : Fin (2 ^ b * 2 ^ b) → Bool) :
    IsKColorable (ckp3ColorGraph b x y) 3 ↔ intersectFn (2 ^ b * 2 ^ b) x y = true := by
  rw [intersectFn_pair_eq_true_iff (Nat.two_pow_pos b)]
  have h2b1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  constructor
  · rintro ⟨col, hprop⟩
    let c : Bool → CKPColorHalf b → Fin 3 := fun s a => col (ckpColorEquiv b (s, a))
    have hne : ∀ s a₁ a₂, ckpColorHalfAdj (if s then y else x) a₁ a₂ = true → c s a₁ ≠ c s a₂ := by
      intro s a₁ a₂ hadj; apply hprop
      dsimp only [ckp3ColorGraph, graphOfEquiv]
      rw [(ckpColorEquiv b).symm_apply_apply, (ckpColorEquiv b).symm_apply_apply]
      cases s <;> simpa [ckpColorAdj] using hadj
    have hcut : ∀ a₁ a₂, ckpColorCutAdj a₁ a₂ = true → c false a₁ ≠ c true a₂ := by
      intro a₁ a₂ hadj; apply hprop
      dsimp only [ckp3ColorGraph, graphOfEquiv]
      rw [(ckpColorEquiv b).symm_apply_apply, (ckpColorEquiv b).symm_apply_apply]
      simpa [ckpColorAdj] using hadj
    have hFT := hne false .cF .cT rfl
    have hFB := hne false .cF .cB rfl
    have hTB := hne false .cT .cB rfl
    have hsyncF : c true .cF = c false .cF := by
      rcases fin3_exhaustive hFT hFB hTB (c := c true .cF) with h | h | h
      · exact h
      · exact absurd h.symm (hcut .cT .cF rfl)
      · exact absurd h.symm (hcut .cB .cF rfl)
    have hsyncT : c true .cT = c false .cT := by
      rcases fin3_exhaustive hFT hFB hTB (c := c true .cT) with h | h | h
      · exact absurd h.symm (hcut .cF .cT rfl)
      · exact h
      · exact absurd h.symm (hcut .cB .cT rfl)
    have hsyncB : c true .cB = c false .cB := by
      rcases fin3_exhaustive hFT hFB hTB (c := c true .cB) with h | h | h
      · exact absurd (h.trans hsyncF.symm) (hne true .cB .cF rfl)
      · exact absurd (h.trans hsyncT.symm) (hne true .cB .cT rfl)
      · exact h
    let bits1 : Fin b → Bool := fun r => decide (c false (.idx1 r) = c false .cT)
    let bits2 : Fin b → Bool := fun r => decide (c false (.idx2 r) = c false .cT)
    have hidx1_eq : ∀ r, c true (.idx1 r) = c false (.idx1 r) := by
      intro r
      have hA := fin3_exhaustive hFT hFB hTB (c := c false (.idx1 r))
      have hAb := fin3_exhaustive hFT hFB hTB (c := c false (.idx1Bar r))
      have hB := fin3_exhaustive hFT hFB hTB (c := c true (.idx1 r))
      have h1 := hne false (.idx1 r) .cB rfl; have h2 := hne false (.idx1Bar r) .cB rfl
      have h3 : c true (.idx1 r) ≠ c false .cB := by rw [← hsyncB]; exact hne true (.idx1 r) .cB rfl
      have h4 := hne false (.idx1 r) (.idx1Bar r) (by simp [ckpColorHalfAdj])
      have h5 := hcut (.idx1Bar r) (.idx1 r) (by simp [ckpColorCutAdj])
      rcases hA with ha | ha | ha
      · rcases hAb with hab | hab | hab
        · exact absurd (ha.trans hab.symm) h4
        · rcases hB with hb' | hb' | hb'
          · exact hb'.trans ha.symm
          · exact absurd (hab.trans hb'.symm) h5
          · exact absurd hb' h3
        · exact absurd hab h2
      · rcases hAb with hab | hab | hab
        · rcases hB with hb' | hb' | hb'
          · exact absurd (hab.trans hb'.symm) h5
          · exact hb'.trans ha.symm
          · exact absurd hb' h3
        · exact absurd (ha.trans hab.symm) h4
        · exact absurd hab h2
      · exact absurd ha h1
    have hidx2_eq : ∀ r, c true (.idx2 r) = c false (.idx2 r) := by
      intro r
      have hA := fin3_exhaustive hFT hFB hTB (c := c false (.idx2 r))
      have hAb := fin3_exhaustive hFT hFB hTB (c := c false (.idx2Bar r))
      have hB := fin3_exhaustive hFT hFB hTB (c := c true (.idx2 r))
      have h1 := hne false (.idx2 r) .cF rfl; have h2 := hne false (.idx2Bar r) .cF rfl
      have h3 : c true (.idx2 r) ≠ c false .cF := by rw [← hsyncF]; exact hne true (.idx2 r) .cF rfl
      have h4 := hne false (.idx2 r) (.idx2Bar r) (by simp [ckpColorHalfAdj])
      have h5 := hcut (.idx2Bar r) (.idx2 r) (by simp [ckpColorCutAdj])
      rcases hA with ha | ha | ha
      · exact absurd ha h1
      · rcases hAb with hab | hab | hab
        · exact absurd hab h2
        · exact absurd (ha.trans hab.symm) h4
        · rcases hB with hb' | hb' | hb'
          · exact absurd hb' h3
          · exact hb'.trans ha.symm
          · exact absurd (hab.trans hb'.symm) h5
      · rcases hAb with hab | hab | hab
        · exact absurd hab h2
        · rcases hB with hb' | hb' | hb'
          · exact absurd hb' h3
          · exact absurd (hab.trans hb'.symm) h5
          · exact hb'.trans ha.symm
        · exact absurd (ha.trans hab.symm) h4
    have h0_lt : 0 < 2 ^ (b + 1) - 1 := by
      have := Nat.one_le_two_pow (n := b); rw [Nat.pow_succ]; omega
    have ht1_lt : pathHeap b bits1 b (Nat.le_refl b) - 1 < 2 ^ (b + 1) - 1 := by
      have := (pathHeap_bounds b bits1 b (Nat.le_refl b)).2; omega
    have ht2_lt : pathHeap b bits2 b (Nat.le_refl b) - 1 < 2 ^ (b + 1) - 1 := by
      have := (pathHeap_bounds b bits2 b (Nat.le_refl b)).2; omega
    have hTree1 : ∀ s, c s (.t1 ⟨pathHeap b bits1 b (Nat.le_refl b) - 1, ht1_lt⟩) = c false .cT := fun s =>
      ckp3Color_tree_prop (c false .cF) (c false .cT) (c false .cB) hFT hFB hTB bits1
        (fun t => c s (.t1 t)) (fun q d => c s (.g1 q d))
        (by
          have h1 : c s (.t1 ⟨0, h0_lt⟩) ≠ c false .cF := by
            have := hne s (.t1 ⟨0, h0_lt⟩) .cF rfl; cases s; exact this; rwa [hsyncF] at this
          have h2 : c s (.t1 ⟨0, h0_lt⟩) ≠ c false .cB := by
            have := hne s (.t1 ⟨0, h0_lt⟩) .cB (by simp [ckpColorHalfAdj])
            cases s; exact this; rwa [hsyncB] at this
          rcases fin3_exhaustive hFT hFB hTB (c := c s (.t1 ⟨0, h0_lt⟩)) with h0 | h0 | h0 <;> simp_all)
        (fun t => by have := hne s (.t1 t) .cF rfl; cases s; exact this; rwa [hsyncF] at this)
        (fun q d => hne s (.g1 q d) (.t1 ⟨q.val, by have := q.isLt; rw [Nat.pow_succ]; omega⟩)
          (by simp [ckpColorHalfAdj]))
        (fun q d => hne s (.g1 q d) (.t1 ⟨2 * (q.val + 1) + (if d then 1 else 0) - 1, by
            have := q.isLt; rw [Nat.pow_succ]; cases d <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩)
          (by
            dsimp only [ckpColorHalfAdj]
            have hpos : 1 ≤ 2 * (q.val + 1) + (if d then 1 else 0) := by
              cases d <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
            rw [Nat.sub_add_cancel hpos]; simp))
        (fun q h hh hlog => by
          cases hd : bits1 ⟨h, hh⟩ with
          | false =>
              have hnotT : c false (.idx1 ⟨h, hh⟩) ≠ c false .cT := of_decide_eq_false hd
              have hF : c s (.idx1 ⟨h, hh⟩) = c false .cF := by
                have hA := fin3_exhaustive hFT hFB hTB (c := c false (.idx1 ⟨h, hh⟩))
                have hnb := hne false (.idx1 ⟨h, hh⟩) .cB rfl
                have hAF : c false (.idx1 ⟨h, hh⟩) = c false .cF := by rcases hA with h0 | h0 | h0 <;> simp_all
                cases s; exact hAF; rw [hidx1_eq, hAF]
              rw [← hF]; exact hne s (.g1 q false) (.idx1 ⟨h, hh⟩) (by simp [ckpColorHalfAdj, hlog])
          | true =>
              have hT : c s (.idx1 ⟨h, hh⟩) = c false .cT := by
                have hAT : c false (.idx1 ⟨h, hh⟩) = c false .cT := of_decide_eq_true hd
                cases s; exact hAT; rw [hidx1_eq, hAT]
              have hF : c s (.idx1Bar ⟨h, hh⟩) = c false .cF := by
                have h1 := hne s (.idx1 ⟨h, hh⟩) (.idx1Bar ⟨h, hh⟩) (by simp [ckpColorHalfAdj])
                have h2 := hne s (.idx1Bar ⟨h, hh⟩) .cB rfl
                rcases fin3_exhaustive hFT hFB hTB (c := c s (.idx1Bar ⟨h, hh⟩)) with h0 | h0 | h0
                · exact h0
                · exact absurd (hT.trans h0.symm) h1
                · cases s; exact absurd h0 h2; exact absurd (h0.trans hsyncB.symm) h2
              rw [← hF]; exact hne s (.g1 q true) (.idx1Bar ⟨h, hh⟩) (by simp [ckpColorHalfAdj, hlog]))
        b (Nat.le_refl b)
    have hTree2 : ∀ s, c s (.t2 ⟨pathHeap b bits2 b (Nat.le_refl b) - 1, ht2_lt⟩) = c false .cT := fun s =>
      ckp3Color_tree_prop (c false .cB) (c false .cT) (c false .cF) hTB.symm hFB.symm hFT.symm bits2
        (fun t => c s (.t2 t)) (fun q d => c s (.g2 q d))
        (by
          have h1 : c s (.t2 ⟨0, h0_lt⟩) ≠ c false .cF := by
            have := hne s (.t2 ⟨0, h0_lt⟩) .cF (by simp [ckpColorHalfAdj])
            cases s; exact this; rwa [hsyncF] at this
          have h2 : c s (.t2 ⟨0, h0_lt⟩) ≠ c false .cB := by
            have := hne s (.t2 ⟨0, h0_lt⟩) .cB rfl; cases s; exact this; rwa [hsyncB] at this
          rcases fin3_exhaustive hFT hFB hTB (c := c s (.t2 ⟨0, h0_lt⟩)) with h0 | h0 | h0 <;> simp_all)
        (fun t => by have := hne s (.t2 t) .cB rfl; cases s; exact this; rwa [hsyncB] at this)
        (fun q d => hne s (.g2 q d) (.t2 ⟨q.val, by have := q.isLt; rw [Nat.pow_succ]; omega⟩)
          (by simp [ckpColorHalfAdj]))
        (fun q d => hne s (.g2 q d) (.t2 ⟨2 * (q.val + 1) + (if d then 1 else 0) - 1, by
            have := q.isLt; rw [Nat.pow_succ]; cases d <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩)
          (by
            dsimp only [ckpColorHalfAdj]
            have hpos : 1 ≤ 2 * (q.val + 1) + (if d then 1 else 0) := by
              cases d <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
            rw [Nat.sub_add_cancel hpos]; simp))
        (fun q h hh hlog => by
          cases hd : bits2 ⟨h, hh⟩ with
          | false =>
              have hnotT : c false (.idx2 ⟨h, hh⟩) ≠ c false .cT := of_decide_eq_false hd
              have hB : c s (.idx2 ⟨h, hh⟩) = c false .cB := by
                have hA := fin3_exhaustive hFT hFB hTB (c := c false (.idx2 ⟨h, hh⟩))
                have hnf := hne false (.idx2 ⟨h, hh⟩) .cF rfl
                have hAB : c false (.idx2 ⟨h, hh⟩) = c false .cB := by rcases hA with h0 | h0 | h0 <;> simp_all
                cases s; exact hAB; rw [hidx2_eq, hAB]
              rw [← hB]; exact hne s (.g2 q false) (.idx2 ⟨h, hh⟩) (by simp [ckpColorHalfAdj, hlog])
          | true =>
              have hT : c s (.idx2 ⟨h, hh⟩) = c false .cT := by
                have hAT : c false (.idx2 ⟨h, hh⟩) = c false .cT := of_decide_eq_true hd
                cases s; exact hAT; rw [hidx2_eq, hAT]
              have hB : c s (.idx2Bar ⟨h, hh⟩) = c false .cB := by
                have h1 := hne s (.idx2 ⟨h, hh⟩) (.idx2Bar ⟨h, hh⟩) (by simp [ckpColorHalfAdj])
                have h2 := hne s (.idx2Bar ⟨h, hh⟩) .cF rfl
                rcases fin3_exhaustive hFT hFB hTB (c := c s (.idx2Bar ⟨h, hh⟩)) with h0 | h0 | h0
                · cases s; exact absurd h0 h2; exact absurd (h0.trans hsyncF.symm) h2
                · exact absurd (hT.trans h0.symm) h1
                · exact h0
              rw [← hB]; exact hne s (.g2 q true) (.idx2Bar ⟨h, hh⟩) (by simp [ckpColorHalfAdj, hlog]))
        b (Nat.le_refl b)
    let i := bitsToLeaf b bits1
    let j := bitsToLeaf b bits2
    have hside_ok : ∀ s : Bool, (if s = true then y else x) (pairIdx i j) = true := by
      intro s; by_contra hzf
      have hz0 : (if s = true then y else x) (pairIdx i j) = false := by
        cases h : (if s = true then y else x) (pairIdx i j) <;> simp_all
      have hcon := hne s (.t1 ⟨pathHeap b bits1 b (Nat.le_refl b) - 1, ht1_lt⟩)
        (.t2 ⟨pathHeap b bits2 b (Nat.le_refl b) - 1, ht2_lt⟩) (by
          dsimp only [ckpColorHalfAdj]
          have hb1 := pathHeap_bounds b bits1 b (Nat.le_refl b)
          have hb2 := pathHeap_bounds b bits2 b (Nat.le_refl b)
          have hcond : 2 ^ b ≤ pathHeap b bits1 b (Nat.le_refl b) - 1 + 1 ∧
              2 ^ b ≤ pathHeap b bits2 b (Nat.le_refl b) - 1 + 1 := by omega
          change (if h1 : 2 ^ b ≤ pathHeap b bits1 b (Nat.le_refl b) - 1 + 1 ∧
                2 ^ b ≤ pathHeap b bits2 b (Nat.le_refl b) - 1 + 1 then _ else false) = true
          simp only [hcond.1, hcond.2, and_self, ↓reduceDIte]
          have hi_eq : (⟨pathHeap b bits1 b (Nat.le_refl b) - 1 + 1 - 2 ^ b, by
              have h2p : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
              omega⟩ : Fin (2 ^ b)) = i :=
            Fin.ext (by dsimp only [i, bitsToLeaf]; omega)
          have hj_eq : (⟨pathHeap b bits2 b (Nat.le_refl b) - 1 + 1 - 2 ^ b, by
              have h2p : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
              omega⟩ : Fin (2 ^ b)) = j :=
            Fin.ext (by dsimp only [j, bitsToLeaf]; omega)
          rw [hi_eq, hj_eq, hz0]; rfl)
      exact hcon ((hTree1 s).trans (hTree2 s).symm)
    exact ⟨i, j, hside_ok false, hside_ok true⟩
  · rintro ⟨i, j, hx, hy⟩
    let bits1 := leafToBits b i
    let bits2 := leafToBits b j
    let halfCol : CKPColorHalf b → Fin 3
      | .cF => 0 | .cT => 1 | .cB => 2
      | .idx1 r => if bits1 r then 1 else 0
      | .idx1Bar r => if bits1 r then 0 else 1
      | .idx2 r => if bits2 r then 1 else 2
      | .idx2Bar r => if bits2 r then 2 else 1
      | .t1 t => if isOnBitsPath b bits1 (t.val + 1) then 1 else 2
      | .g1 q d =>
          if hh : Nat.log 2 (q.val + 1) < b then
            let mb := bits1 ⟨Nat.log 2 (q.val + 1), hh⟩ == d
            if isOnBitsPath b bits1 (q.val + 1) then (if mb then 2 else 0) else (if mb then 1 else 0)
          else 0
      | .t2 t => if isOnBitsPath b bits2 (t.val + 1) then 1 else 0
      | .g2 q d =>
          if hh : Nat.log 2 (q.val + 1) < b then
            let mb := bits2 ⟨Nat.log 2 (q.val + 1), hh⟩ == d
            if isOnBitsPath b bits2 (q.val + 1) then (if mb then 0 else 2) else (if mb then 1 else 2)
          else 0
    have hon_child : ∀ (bits : Fin b → Bool) (q : Fin (2 ^ b - 1)) (d : Bool),
        have hlt : Nat.log 2 (q.val + 1) < b := Nat.log_lt_of_lt_pow (by omega) (by have := q.isLt; omega)
        isOnBitsPath b bits (2 * (q.val + 1) + (if d then 1 else 0)) =
          (isOnBitsPath b bits (q.val + 1) && (bits ⟨Nat.log 2 (q.val + 1), hlt⟩ == d)) := by
      intro bits q d
      set p := q.val + 1
      have hplt : p < 2 ^ b := by have := q.isLt; omega
      have hlt : Nat.log 2 p < b := Nat.log_lt_of_lt_pow (by omega) hplt
      have hge := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
      have hlt_s := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
      have hlog_ch : Nat.log 2 (2 * p + (if d then 1 else 0)) = Nat.log 2 p + 1 := by
        apply le_antisymm
        · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow
            (by cases d <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
            (by rw [Nat.pow_succ]; cases d <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega))
        · exact Nat.le_log_of_pow_le (by decide)
            (by rw [Nat.pow_succ]; cases d <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
      have hle1 : Nat.log 2 (2 * p + (if d then 1 else 0)) ≤ b := by omega
      have hle2 : Nat.log 2 p ≤ b := Nat.le_of_lt hlt
      change isOnBitsPath b bits (2 * p + (if d then 1 else 0)) =
          (isOnBitsPath b bits p && (bits ⟨Nat.log 2 p, hlt⟩ == d))
      dsimp only [isOnBitsPath]
      simp only [hle1, hle2, ↓reduceDIte]
      have heq_path : pathHeap b bits (Nat.log 2 (2 * p + (if d then 1 else 0))) hle1 =
          2 * pathHeap b bits (Nat.log 2 p) hle2 + (if bits ⟨Nat.log 2 p, hlt⟩ then 1 else 0) := by
        have : ∀ (m : Nat) (hm : m ≤ b), m = Nat.log 2 p + 1 →
            pathHeap b bits m hm =
              2 * pathHeap b bits (Nat.log 2 p) hle2 + (if bits ⟨Nat.log 2 p, hlt⟩ then 1 else 0) := by
          intro m hm hm'; subst hm'; rfl
        exact this _ hle1 hlog_ch
      rw [heq_path]; apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      cases bits ⟨Nat.log 2 p, hlt⟩ <;> cases d <;> simp <;> omega
    have hleaf_conflict : ∀ (z : Fin (2 ^ b * 2 ^ b) → Bool), z (pairIdx i j) = true →
        ∀ (t₁ t₂ : Fin (2 ^ (b + 1) - 1)), ckpColorHalfAdj z (.t1 t₁) (.t2 t₂) = true →
          halfCol (.t1 t₁) ≠ halfCol (.t2 t₂) := by
      intro z hz t₁ t₂ hadj
      dsimp only [ckpColorHalfAdj] at hadj; split at hadj
      · rename_i hge; dsimp only [halfCol]; intro hcol
        have h1 : isOnBitsPath b bits1 (t₁.val + 1) = true := by
          cases h : isOnBitsPath b bits1 (t₁.val + 1) <;> cases h' : isOnBitsPath b bits2 (t₂.val + 1) <;> simp_all
        have h2 : isOnBitsPath b bits2 (t₂.val + 1) = true := by
          cases h : isOnBitsPath b bits1 (t₁.val + 1) <;> cases h' : isOnBitsPath b bits2 (t₂.val + 1) <;> simp_all
        have hlog1 : Nat.log 2 (t₁.val + 1) = b := le_antisymm
          (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by have := t₁.isLt; omega)))
          (Nat.le_log_of_pow_le (by decide) hge.1)
        have hlog2 : Nat.log 2 (t₂.val + 1) = b := le_antisymm
          (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by have := t₂.isLt; omega)))
          (Nat.le_log_of_pow_le (by decide) hge.2)
        dsimp only [isOnBitsPath] at h1 h2
        simp only [hlog1, hlog2, Nat.le_refl, ↓reduceDIte, decide_eq_true_eq] at h1 h2
        have h2p : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
        have hi_eq : (⟨t₁.val + 1 - 2 ^ b, by have := t₁.isLt; omega⟩ : Fin (2 ^ b)) = i :=
          Fin.ext (by dsimp only; rw [h1, pathHeap_leafToBits b i b (Nat.le_refl b)]; simp)
        have hj_eq : (⟨t₂.val + 1 - 2 ^ b, by have := t₂.isLt; omega⟩ : Fin (2 ^ b)) = j :=
          Fin.ext (by dsimp only; rw [h2, pathHeap_leafToBits b j b (Nat.le_refl b)]; simp)
        rw [hi_eq, hj_eq, hz] at hadj; cases hadj
      · cases hadj
    -- Prove `halfCol a₁ ≠ halfCol a₂` by symmetric reduction to the 10 active edge types.
    have hgate_idx1 : ∀ (q : Fin (2 ^ b - 1)) (r : Fin b), Nat.log 2 (q.val + 1) = r.val →
        halfCol (.g1 q false) ≠ halfCol (.idx1 r) ∧ halfCol (.g1 q true) ≠ halfCol (.idx1Bar r) := by
      intro q r hlog
      have hlt : Nat.log 2 (q.val + 1) < b := Nat.log_lt_of_lt_pow (by omega) (by have := q.isLt; omega)
      have hreq : (⟨Nat.log 2 (q.val + 1), hlt⟩ : Fin b) = r := Fin.ext hlog
      constructor <;>
        · dsimp only [halfCol]; simp only [hlt, ↓reduceDIte, hreq]
          cases bits1 r <;> cases isOnBitsPath b bits1 (q.val + 1) <;> decide
    have hgate_idx2 : ∀ (q : Fin (2 ^ b - 1)) (r : Fin b), Nat.log 2 (q.val + 1) = r.val →
        halfCol (.g2 q false) ≠ halfCol (.idx2 r) ∧ halfCol (.g2 q true) ≠ halfCol (.idx2Bar r) := by
      intro q r hlog
      have hlt : Nat.log 2 (q.val + 1) < b := Nat.log_lt_of_lt_pow (by omega) (by have := q.isLt; omega)
      have hreq : (⟨Nat.log 2 (q.val + 1), hlt⟩ : Fin b) = r := Fin.ext hlog
      constructor <;>
        · dsimp only [halfCol]; simp only [hlt, ↓reduceDIte, hreq]
          cases bits2 r <;> cases isOnBitsPath b bits2 (q.val + 1) <;> decide
    have hgate_t1 : ∀ (q : Fin (2 ^ b - 1)) (d : Bool) (t : Fin (2 ^ (b + 1) - 1)),
        (t.val + 1 = q.val + 1 ∨ t.val + 1 = 2 * (q.val + 1) + (if d then 1 else 0)) →
          halfCol (.g1 q d) ≠ halfCol (.t1 t) := by
      intro q d t h
      have hlt : Nat.log 2 (q.val + 1) < b := Nat.log_lt_of_lt_pow (by omega) (by have := q.isLt; omega)
      dsimp only [halfCol]; simp only [hlt, ↓reduceDIte]
      rcases h with hp | hch <;> (first | rw [hp] | rw [hch, hon_child bits1 q d]) <;>
        cases isOnBitsPath b bits1 (q.val + 1) <;> cases (bits1 ⟨Nat.log 2 (q.val + 1), hlt⟩ == d) <;> decide
    have hgate_t2 : ∀ (q : Fin (2 ^ b - 1)) (d : Bool) (t : Fin (2 ^ (b + 1) - 1)),
        (t.val + 1 = q.val + 1 ∨ t.val + 1 = 2 * (q.val + 1) + (if d then 1 else 0)) →
          halfCol (.g2 q d) ≠ halfCol (.t2 t) := by
      intro q d t h
      have hlt : Nat.log 2 (q.val + 1) < b := Nat.log_lt_of_lt_pow (by omega) (by have := q.isLt; omega)
      dsimp only [halfCol]; simp only [hlt, ↓reduceDIte]
      rcases h with hp | hch <;> (first | rw [hp] | rw [hch, hon_child bits2 q d]) <;>
        cases isOnBitsPath b bits2 (q.val + 1) <;> cases (bits2 ⟨Nat.log 2 (q.val + 1), hlt⟩ == d) <;> decide
    have hhalf_ok : ∀ (z : Fin (2 ^ b * 2 ^ b) → Bool), z (pairIdx i j) = true →
        ∀ a₁ a₂ : CKPColorHalf b, ckpColorHalfAdj z a₁ a₂ = true → halfCol a₁ ≠ halfCol a₂ := by
      intro z hz a₁ a₂ hadj
      match a₁, a₂ with
      | .cF, .cT | .cT, .cF | .cF, .cB | .cB, .cF | .cT, .cB | .cB, .cT => dsimp only [halfCol]; decide
      | .cB, .idx1 r | .idx1 r, .cB | .cB, .idx1Bar r | .idx1Bar r, .cB =>
          dsimp only [halfCol]; cases bits1 r <;> decide
      | .idx1 r₁, .idx1Bar r₂ | .idx1Bar r₂, .idx1 r₁ =>
          have hr : r₁ = r₂ := decide_eq_true_eq.mp hadj; subst hr; dsimp only [halfCol]; cases bits1 r₁ <;> decide
      | .cF, .idx2 r | .idx2 r, .cF | .cF, .idx2Bar r | .idx2Bar r, .cF =>
          dsimp only [halfCol]; cases bits2 r <;> decide
      | .idx2 r₁, .idx2Bar r₂ | .idx2Bar r₂, .idx2 r₁ =>
          have hr : r₁ = r₂ := decide_eq_true_eq.mp hadj; subst hr; dsimp only [halfCol]; cases bits2 r₁ <;> decide
      | .cF, .t1 t | .t1 t, .cF => dsimp only [halfCol]; cases isOnBitsPath b bits1 (t.val + 1) <;> decide
      | .cB, .t1 t | .t1 t, .cB =>
          have ht : t.val = 0 := decide_eq_true_eq.mp hadj; dsimp only [halfCol, isOnBitsPath]; simp [ht, pathHeap]
      | .cB, .t2 t | .t2 t, .cB => dsimp only [halfCol]; cases isOnBitsPath b bits2 (t.val + 1) <;> decide
      | .cF, .t2 t | .t2 t, .cF =>
          have ht : t.val = 0 := decide_eq_true_eq.mp hadj; dsimp only [halfCol, isOnBitsPath]; simp [ht, pathHeap]
      | .g1 q d, .t1 t => exact hgate_t1 q d t (decide_eq_true_eq.mp hadj)
      | .t1 t, .g1 q d => exact (hgate_t1 q d t (decide_eq_true_eq.mp hadj)).symm
      | .g1 q false, .idx1 r => exact (hgate_idx1 q r (decide_eq_true_eq.mp hadj)).1
      | .idx1 r, .g1 q false => exact (hgate_idx1 q r (decide_eq_true_eq.mp hadj)).1.symm
      | .g1 q true, .idx1Bar r => exact (hgate_idx1 q r (decide_eq_true_eq.mp hadj)).2
      | .idx1Bar r, .g1 q true => exact (hgate_idx1 q r (decide_eq_true_eq.mp hadj)).2.symm
      | .g2 q d, .t2 t => exact hgate_t2 q d t (decide_eq_true_eq.mp hadj)
      | .t2 t, .g2 q d => exact (hgate_t2 q d t (decide_eq_true_eq.mp hadj)).symm
      | .g2 q false, .idx2 r => exact (hgate_idx2 q r (decide_eq_true_eq.mp hadj)).1
      | .idx2 r, .g2 q false => exact (hgate_idx2 q r (decide_eq_true_eq.mp hadj)).1.symm
      | .g2 q true, .idx2Bar r => exact (hgate_idx2 q r (decide_eq_true_eq.mp hadj)).2
      | .idx2Bar r, .g2 q true => exact (hgate_idx2 q r (decide_eq_true_eq.mp hadj)).2.symm
      | .t1 t₁, .t2 t₂ => exact hleaf_conflict z hz t₁ t₂ hadj
      | .t2 t₂, .t1 t₁ => exact (hleaf_conflict z hz t₁ t₂ (by rw [ckpColorHalfAdj_symm]; exact hadj)).symm
      | .cF, .cF | .cT, .cT | .cB, .cB | .cF, .idx1 _ | .idx1 _, .cF | .cF, .idx1Bar _
      | .idx1Bar _, .cF | .cT, .idx1 _ | .idx1 _, .cT | .cT, .idx1Bar _ | .idx1Bar _, .cT
      | .cT, .idx2 _ | .idx2 _, .cT | .cT, .idx2Bar _ | .idx2Bar _, .cT | .cB, .idx2 _
      | .idx2 _, .cB | .cB, .idx2Bar _ | .idx2Bar _, .cB | .cT, .t1 _ | .t1 _, .cT
      | .cT, .t2 _ | .t2 _, .cT | .cF, .g1 _ _ | .g1 _ _, .cF | .cT, .g1 _ _ | .g1 _ _, .cT
      | .cB, .g1 _ _ | .g1 _ _, .cB | .cF, .g2 _ _ | .g2 _ _, .cF | .cT, .g2 _ _ | .g2 _ _, .cT
      | .cB, .g2 _ _ | .g2 _ _, .cB | .idx1 _, .idx1 _ | .idx1Bar _, .idx1Bar _
      | .idx2 _, .idx2 _ | .idx2Bar _, .idx2Bar _ | .idx1 _, .idx2 _ | .idx2 _, .idx1 _
      | .idx1 _, .idx2Bar _ | .idx2Bar _, .idx1 _ | .idx1Bar _, .idx2 _ | .idx2 _, .idx1Bar _
      | .idx1Bar _, .idx2Bar _ | .idx2Bar _, .idx1Bar _ | .idx1 _, .t1 _ | .t1 _, .idx1 _
      | .idx1Bar _, .t1 _ | .t1 _, .idx1Bar _ | .idx2 _, .t1 _ | .t1 _, .idx2 _
      | .idx2Bar _, .t1 _ | .t1 _, .idx2Bar _ | .idx1 _, .t2 _ | .t2 _, .idx1 _
      | .idx1Bar _, .t2 _ | .t2 _, .idx1Bar _ | .idx2 _, .t2 _ | .t2 _, .idx2 _
      | .idx2Bar _, .t2 _ | .t2 _, .idx2Bar _ | .t1 _, .t1 _ | .t2 _, .t2 _
      | .g1 _ true, .idx1 _ | .idx1 _, .g1 _ true | .g1 _ false, .idx1Bar _ | .idx1Bar _, .g1 _ false
      | .g1 _ _, .idx2 _ | .idx2 _, .g1 _ _ | .g1 _ _, .idx2Bar _ | .idx2Bar _, .g1 _ _
      | .g1 _ _, .t2 _ | .t2 _, .g1 _ _ | .g1 _ _, .g1 _ _ | .g1 _ _, .g2 _ _ | .g2 _ _, .g1 _ _
      | .g2 _ _, .idx1 _ | .idx1 _, .g2 _ _ | .g2 _ _, .idx1Bar _ | .idx1Bar _, .g2 _ _
      | .g2 _ true, .idx2 _ | .idx2 _, .g2 _ true | .g2 _ false, .idx2Bar _ | .idx2Bar _, .g2 _ false
      | .g2 _ _, .t1 _ | .t1 _, .g2 _ _ | .g2 _ _, .g2 _ _ => cases hadj
    have hcut_ok : ∀ a₁ a₂ : CKPColorHalf b, ckpColorCutAdj a₁ a₂ = true → halfCol a₁ ≠ halfCol a₂ := by
      intro a₁ a₂ hadj
      cases a₁ <;> cases a₂ <;> simp only [ckpColorCutAdj] at hadj <;> try cases hadj
      all_goals
        first
        | (dsimp only [halfCol]; decide)
        | { rename_i r₁ r₂; have hr := decide_eq_true_eq.mp hadj; subst hr
            dsimp only [halfCol]; first | (cases bits1 r₁ <;> decide) | (cases bits2 r₁ <;> decide) }
    refine ⟨fun v => halfCol ((ckpColorEquiv b).symm v).2, fun u v hadj => ?_⟩
    dsimp only [ckp3ColorGraph, graphOfEquiv] at hadj
    rcases hu : (ckpColorEquiv b).symm u with ⟨su, au⟩
    rcases hv : (ckpColorEquiv b).symm v with ⟨sv, av⟩
    rw [hu, hv] at hadj
    dsimp only; rw [hu, hv]; dsimp only
    cases su <;> cases sv <;> dsimp only [ckpColorAdj] at hadj
    · exact hhalf_ok x hx au av hadj
    · exact hcut_ok au av hadj
    · exact (hcut_ok av au hadj).symm
    · exact hhalf_ok y hy au av hadj

/-- Decidable `Bool` indicator for `IsKColorable G k`. -/
def isKColorableBool {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : Bool :=
  decide (∃ c : Fin n → Fin k, ∀ u v : Fin n, G.adj u v = true → c u ≠ c v)

/-- `isKColorableBool G k = true ↔ IsKColorable G k`. -/
theorem isKColorableBool_eq_true_iff {n : Nat} (G : SimpleGraphSpec n) (k : Nat) :
    isKColorableBool G k = true ↔ IsKColorable G k := by
  dsimp only [isKColorableBool, IsKColorable]; exact decide_eq_true_iff

/-- **CKP '17 / ACHKP '21 Unconditional Quadratic `3`-Coloring / `χ`-Coloring `CONGEST` Lower Bound:**
`2 ^ b * 2 ^ b ≤ 46080 * r * (2 * b + 4) * B + 47422` (`Ω(n² / (B log n))`). -/
theorem ckp17_coloring_congest_quadratic_lb {b B r : Nat} {State : Fin (ckpColorVerts b) → Type}
    (hb : 1 ≤ b)
    (P : PubRandCONGESTProtocol (ckpColorVerts b) B r State (fun _ => Unit) (fun _ => Bool))
    (hsol : ∀ x y,
      3 * countFin (fun ω =>
        (P.prot ω).runAllAccept (ckp3ColorGraph b x y) (fun _ => ()) r !=
          isKColorableBool (ckp3ColorGraph b x y) 3) ≤ P.R) :
    2 ^ b * 2 ^ b ≤ 46080 * r * (2 * b + 4) * B + 47422 := by
  have hlb := congest_cut_intersect_bpp_allAccept_lb (ckp3ColorCutInstance b) P (fun x y => by
    have heq : isKColorableBool (ckp3ColorGraph b x y) 3 =
        intersectFn (2 ^ b * 2 ^ b) x y := by
      apply Bool.eq_iff_iff.mpr; rw [isKColorableBool_eq_true_iff, ckp3ColorGraph_is3Colorable_iff hb x y]
    simpa only [ckp3ColorCutInstance, heq] using hsol x y)
  dsimp only [CutSplitInstance.cutCap, ckp3ColorCutInstance] at hlb
  rwa [ckp3ColorCutEdges_length] at hlb

/-! ### 3.3 `CKP '17` Explicit `in-P` Weighted `8`-Cycle Problem & Unweighted-`C_8` Scope Guard -/

/-- Vertex type for `CKP '17`'s explicit polynomial-time weighted `8`-cycle graph on `4 * k + 4`
vertices with ONLY `2` cut edges `(u1, v1)` and `(u2, v2)`. -/
inductive CKPW8Vert (k : Nat) where
  | u1 | u2 | a1 (i : Fin k) | a2 (j : Fin k)
  | v1 | v2 | b1 (i : Fin k) | b2 (j : Fin k)
  deriving DecidableEq

/-- Total vertex count of `ckpWeighted8CycleGraph k x y`: `4 * k + 4 = Θ(k)`. -/
abbrev ckpW8Verts (k : Nat) : Nat := 2 * (2 * k + 2)

private def ckpW8ToFin {k : Nat} : CKPW8Vert k → Fin (ckpW8Verts k)
  | .u1 => ⟨0, by dsimp only [ckpW8Verts]; omega⟩
  | .u2 => ⟨1, by dsimp only [ckpW8Verts]; omega⟩
  | .a1 i => ⟨2 + i.val, by dsimp only [ckpW8Verts]; have := i.isLt; omega⟩
  | .a2 j => ⟨2 + k + j.val, by dsimp only [ckpW8Verts]; have := j.isLt; omega⟩
  | .v1 => ⟨2 * k + 2, by dsimp only [ckpW8Verts]; omega⟩
  | .v2 => ⟨2 * k + 3, by dsimp only [ckpW8Verts]; omega⟩
  | .b1 i => ⟨2 * k + 4 + i.val, by dsimp only [ckpW8Verts]; have := i.isLt; omega⟩
  | .b2 j => ⟨3 * k + 4 + j.val, by dsimp only [ckpW8Verts]; have := j.isLt; omega⟩

private def ckpW8OfFin {k : Nat} (v : Fin (ckpW8Verts k)) : CKPW8Vert k :=
  if _ : v.val = 0 then .u1
  else if _ : v.val = 1 then .u2
  else if _ : v.val < 2 + k then .a1 ⟨v.val - 2, by omega⟩
  else if _ : v.val < 2 * k + 2 then .a2 ⟨v.val - (2 + k), by omega⟩
  else if _ : v.val = 2 * k + 2 then .v1
  else if _ : v.val = 2 * k + 3 then .v2
  else if _ : v.val < 3 * k + 4 then .b1 ⟨v.val - (2 * k + 4), by omega⟩
  else .b2 ⟨v.val - (3 * k + 4), by have hv : v.val < 2 * (2 * k + 2) := v.isLt; omega⟩

private theorem ckpW8_right_inv (k : Nat) (v : Fin (ckpW8Verts k)) : ckpW8ToFin (ckpW8OfFin v) = v := by
  apply Fin.ext; dsimp only [ckpW8OfFin]; have hv : v.val < 2 * (2 * k + 2) := v.isLt
  by_cases h0 : v.val = 0; · simp only [h0, ↓reduceDIte, ckpW8ToFin]
  simp only [h0, ↓reduceDIte]
  by_cases h1 : v.val = 1; · simp only [h1, ↓reduceDIte, ckpW8ToFin]
  simp only [h1, ↓reduceDIte]
  by_cases h2 : v.val < 2 + k; · simp only [h2, ↓reduceDIte, ckpW8ToFin]; omega
  simp only [h2, ↓reduceDIte]
  by_cases h3 : v.val < 2 * k + 2; · simp only [h3, ↓reduceDIte, ckpW8ToFin]; omega
  simp only [h3, ↓reduceDIte]
  by_cases h4 : v.val = 2 * k + 2; · simp only [h4, ↓reduceDIte, ckpW8ToFin]
  simp only [h4, ↓reduceDIte]
  by_cases h5 : v.val = 2 * k + 3; · simp only [h5, ↓reduceDIte, ckpW8ToFin]
  simp only [h5, ↓reduceDIte]
  by_cases h6 : v.val < 3 * k + 4; · simp only [h6, ↓reduceDIte, ckpW8ToFin]; omega
  · simp only [h6, ↓reduceDIte, ckpW8ToFin]; omega

/-- Explicit bijection `CKPW8Vert k ≃ Fin (ckpW8Verts k)`. -/
def ckpW8Equiv (k : Nat) : CKPW8Vert k ≃ Fin (ckpW8Verts k) where
  toFun := ckpW8ToFin
  invFun := ckpW8OfFin
  left_inv a := by
    have hinj : Function.Injective (ckpW8ToFin (k := k)) := by
      intro x y h; have hv := congrArg Fin.val h
      cases x <;> cases y <;> dsimp only [ckpW8ToFin] at hv <;>
        first | rfl | exact congrArg _ (Fin.ext (by omega)) | omega
    exact hinj (ckpW8_right_inv k (ckpW8ToFin a))
  right_inv := ckpW8_right_inv k

/-- Adjacency of `ckpWeighted8CycleGraph k x y` (`u1 — A1 — A2 — u2 — v2 — B2 — B1 — v1 — u1`). -/
def ckpW8Adj {k : Nat} (x y : Fin (k * k) → Bool) : CKPW8Vert k → CKPW8Vert k → Bool
  | .u1, .a1 _ | .a1 _, .u1 | .a2 _, .u2 | .u2, .a2 _ => true
  | .v1, .b1 _ | .b1 _, .v1 | .b2 _, .v2 | .v2, .b2 _ => true
  | .a1 i, .a2 j | .a2 j, .a1 i => x (pairIdx i j)
  | .b1 i, .b2 j | .b2 j, .b1 i => y (pairIdx i j)
  | .u1, .v1 | .v1, .u1 | .u2, .v2 | .v2, .u2 => true
  | _, _ => false

/-- The `CKP '17` `in-P` weighted 8-cycle graph as a `SimpleGraphSpec (ckpW8Verts k)`. -/
def ckpWeighted8CycleGraph (k : Nat) (x y : Fin (k * k) → Bool) :
    SimpleGraphSpec (ckpW8Verts k) :=
  graphOfEquiv (ckpW8Equiv k) (ckpW8Adj x y)
    (fun u v => by cases u <;> cases v <;> rfl)
    (fun u => by cases u <;> rfl)

/-- Polynomial-sized (`O(k²)`) symmetric edge-weight function on `CKPW8Vert k`. -/
def ckpW8WeightVert (k : Nat) : CKPW8Vert k → CKPW8Vert k → Nat
  | .u1, .a1 i | .a1 i, .u1 => i.val
  | .v1, .b1 i | .b1 i, .v1 => k - i.val
  | .u2, .a2 j | .a2 j, .u2 => (2 * k + 1) * j.val
  | .v2, .b2 j | .b2 j, .v2 => (2 * k + 1) * (k - j.val)
  | .u1, .v1 | .v1, .u1 | .u2, .v2 | .v2, .u2 => 6 * (2 * k + 1) * k
  | _, _ => 0

/-- Edge-weight function transferred to `Fin (ckpW8Verts k)`. -/
def ckpW8Weight (k : Nat) (u v : Fin (ckpW8Verts k)) : Nat :=
  ckpW8WeightVert k ((ckpW8Equiv k).symm u) ((ckpW8Equiv k).symm v)

/-- Target 8-cycle weight `W_target(k) = 2 * T + k + (2 * k + 1) * k` with `T = 6 * (2*k + 1) * k`. -/
def ckpW8Target (k : Nat) : Nat :=
  2 * (6 * (2 * k + 1) * k) + k + (2 * k + 1) * k

/-- Simple `8`-cycle predicate on `SimpleGraphSpec n`. -/
def IsSimple8Cycle {n : Nat} (G : SimpleGraphSpec n) (c : Fin 8 → Fin n) : Prop :=
  Function.Injective c ∧
    ∀ t : Fin 8, G.adj (c t) (c ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩) = true

/-- Total weight of an `8`-cycle `c` under edge-weight function `w`. -/
def cycle8Weight {n : Nat} (w : Fin n → Fin n → Nat) (c : Fin 8 → Fin n) : Nat :=
  (List.finRange 8).foldl
    (fun acc t => acc + w (c t) (c ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩)) 0

/-- Existence of a simple unweighted `8`-cycle (`C_8`) in `G`. -/
def HasUnweighted8Cycle {n : Nat} (G : SimpleGraphSpec n) : Prop :=
  ∃ c : Fin 8 → Fin n, IsSimple8Cycle G c

/-- Existence of a simple `8`-cycle of exact total weight `W` in `(G, w)` (explicitly in `P`). -/
def HasWeighted8Cycle {n : Nat} (G : SimpleGraphSpec n) (w : Fin n → Fin n → Nat) (W : Nat) : Prop :=
  ∃ c : Fin 8 → Fin n, IsSimple8Cycle G c ∧ cycle8Weight w c = W

private theorem ckpW8_symm_sideA {k : Nat} (w : Fin (ckpW8Verts k)) (hw : w.val < 2 * k + 2) :
    match (ckpW8Equiv k).symm w with | .v1 | .v2 | .b1 _ | .b2 _ => False | _ => True := by
  have hinv := congrArg Fin.val ((ckpW8Equiv k).apply_symm_apply w)
  cases cw : (ckpW8Equiv k).symm w <;> rw [cw] at hinv <;>
    dsimp only [ckpW8Equiv, Equiv.coe_fn_mk, ckpW8ToFin] at hinv <;> first | trivial | omega

private theorem ckpW8_symm_sideB {k : Nat} (w : Fin (ckpW8Verts k)) (hw : ¬ w.val < 2 * k + 2) :
    match (ckpW8Equiv k).symm w with | .u1 | .u2 | .a1 _ | .a2 _ => False | _ => True := by
  have hinv := congrArg Fin.val ((ckpW8Equiv k).apply_symm_apply w)
  cases cw : (ckpW8Equiv k).symm w <;> rw [cw] at hinv <;>
    dsimp only [ckpW8Equiv, Equiv.coe_fn_mk, ckpW8ToFin] at hinv
  all_goals first | trivial | ((try (rename_i i; have := i.isLt)); omega)

/-- Explicit `2`-edge cut instance for `ckpWeighted8CycleGraph k`. -/
def ckpW8CutInstance (k : Nat) :
    CutSplitInstance (Fin (k * k) → Bool) (Fin (k * k) → Bool) (ckpW8Verts k) (fun _ => Unit) where
  side v := decide (2 * k + 2 ≤ v.val)
  cutEdges := [(ckpW8Equiv k .u1, ckpW8Equiv k .v1), (ckpW8Equiv k .u2, ckpW8Equiv k .v2)]
  cut_side e he := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;>
      exact ⟨decide_eq_false (by dsimp only [ckpW8Equiv, Equiv.coe_fn_mk, ckpW8ToFin]; omega),
             decide_eq_true (by dsimp only [ckpW8Equiv, Equiv.coe_fn_mk, ckpW8ToFin]; omega)⟩
  cut_nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, Prod.mk.injEq, not_false_eq_true]
    rintro ⟨h, _⟩; cases (ckpW8Equiv k).injective h
  graph x y := ckpWeighted8CycleGraph k x y
  adjA x u v := (ckpWeighted8CycleGraph k x (fun _ => false)).adj u v
  adjB y u v := (ckpWeighted8CycleGraph k (fun _ => false) y).adj u v
  adj_A_eq x y u v hu hv := by
    have hA1 := ckpW8_symm_sideA u (by simp at hu; omega)
    have hA2 := ckpW8_symm_sideA v (by simp at hv; omega)
    dsimp only [ckpWeighted8CycleGraph, graphOfEquiv]
    cases cu : (ckpW8Equiv k).symm u <;> cases cv : (ckpW8Equiv k).symm v <;>
      simp only [cu, cv] at hA1 hA2 <;> first | contradiction | rfl
  adj_B_eq x y u v hu hv := by
    have hB1 := ckpW8_symm_sideB u (by simp at hu; omega)
    have hB2 := ckpW8_symm_sideB v (by simp at hv; omega)
    dsimp only [ckpWeighted8CycleGraph, graphOfEquiv]
    cases cu : (ckpW8Equiv k).symm u <;> cases cv : (ckpW8Equiv k).symm v <;>
      simp only [cu, cv] at hB1 hB2 <;> first | contradiction | rfl
  adj_cut_iff x y u v hu hv := by
    have hA := ckpW8_symm_sideA u (by simp at hu; omega)
    have hB := ckpW8_symm_sideB v (by simp at hv; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    dsimp only [ckpWeighted8CycleGraph, graphOfEquiv]
    have hru : u = ckpW8Equiv k ((ckpW8Equiv k).symm u) := ((ckpW8Equiv k).apply_symm_apply u).symm
    have hrv : v = ckpW8Equiv k ((ckpW8Equiv k).symm v) := ((ckpW8Equiv k).apply_symm_apply v).symm
    conv_rhs => rw [hru, hrv]
    simp only [Equiv.apply_eq_iff_eq]
    cases cu : (ckpW8Equiv k).symm u <;> cases cv : (ckpW8Equiv k).symm v <;>
      simp only [cu, cv] at hA hB <;> first | contradiction | simp [ckpW8Adj]
  inp _ _ _ := ()
  inpA _ _ := ()
  inpB _ _ := ()
  inp_A_eq _ _ _ _ := rfl
  inp_B_eq _ _ _ _ := rfl

/-- Expands `cycle8Weight w c` as the explicit sum of its 8 edge weights. -/
theorem cycle8Weight_eq {n : Nat} (w : Fin n → Fin n → Nat) (c : Fin 8 → Fin n) :
    cycle8Weight w c =
      w (c 0) (c 1) + w (c 1) (c 2) + w (c 2) (c 3) + w (c 3) (c 4) +
      w (c 4) (c 5) + w (c 5) (c 6) + w (c 6) (c 7) + w (c 7) (c 0) := by
  have hr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [cycle8Weight, hr]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]; rfl

/-- Helper: in an injective 8-cycle, any single target vertex `z` touches at most `2` cycle edges. -/
private theorem fin8_touch_card_le_two {α : Type} [DecidableEq α] {f : Fin 8 → α}
    (hinj : Function.Injective f) (z : α) :
    (Finset.univ.filter (fun t : Fin 8 =>
      decide (f t = z ∨ f ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ = z) = true)).card ≤ 2 := by
  by_cases hex : ∃ i : Fin 8, f i = z
  · obtain ⟨i, hi⟩ := hex
    let prev : Fin 8 := ⟨(i.val + 7) % 8, Nat.mod_lt _ (by decide)⟩
    have hsub : Finset.univ.filter (fun t : Fin 8 =>
        decide (f t = z ∨ f ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ = z) = true) ⊆
        ({i, prev} : Finset (Fin 8)) := by
      intro t ht
      rcases decide_eq_true_eq.mp (Finset.mem_filter.mp ht).2 with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (hinj (h1.trans hi.symm)))
      · have heq := congrArg Fin.val (hinj (h2.trans hi.symm))
        dsimp only at heq
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext (by
          dsimp only [prev]; have := t.isLt; have := i.isLt; omega)))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hemp : Finset.univ.filter (fun t : Fin 8 =>
        decide (f t = z ∨ f ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ = z) = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t _ h; rcases decide_eq_true_eq.mp h with h1 | h2
      · exact hex ⟨t, h1⟩
      · exact hex ⟨_, h2⟩
    rw [hemp, Finset.card_empty]; omega

/-- Helper: an undirected edge `{p, q}` (`p ≠ q`) appears at most once in an injective 8-cycle. -/
private theorem fin8_edge_card_le_one {α : Type} [DecidableEq α] {f : Fin 8 → α}
    (hinj : Function.Injective f) (p q : α) :
    (Finset.univ.filter (fun t : Fin 8 =>
      decide ((f t = p ∧ f ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ = q) ∨
              (f t = q ∧ f ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ = p)) = true)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun t₁ h1 t₂ h2 => ?_
  have ht1 := decide_eq_true_eq.mp (Finset.mem_filter.mp h1).2
  have ht2 := decide_eq_true_eq.mp (Finset.mem_filter.mp h2).2
  rcases ht1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases ht2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
  · exact hinj (h1a.trans h2a.symm)
  · have hA := congrArg Fin.val (hinj (h1a.trans h2b.symm))
    have hB := congrArg Fin.val (hinj (h1b.trans h2a.symm))
    dsimp only at hA hB; have := t₁.isLt; have := t₂.isLt; omega
  · have hA := congrArg Fin.val (hinj (h1b.trans h2a.symm))
    have hB := congrArg Fin.val (hinj (h1a.trans h2b.symm))
    dsimp only at hA hB; have := t₁.isLt; have := t₂.isLt; omega
  · exact hinj (h1a.trans h2a.symm)

/-- Pointwise edge-weight upper bound used when one cut edge is absent from an `8`-cycle. -/
private theorem ckpW8WeightVert_bound (k : Nat) (which : Bool) (a b : CKPW8Vert k)
    (hmiss : (if which then decide ((a = .u2 ∧ b = .v2) ∨ (a = .v2 ∧ b = .u2))
              else decide ((a = .u1 ∧ b = .v1) ∨ (a = .v1 ∧ b = .u1))) = false) :
    ckpW8WeightVert k a b ≤
      (if (if !which then decide ((a = .u2 ∧ b = .v2) ∨ (a = .v2 ∧ b = .u2))
           else decide ((a = .u1 ∧ b = .v1) ∨ (a = .v1 ∧ b = .u1))) then 6 * (2 * k + 1) * k else 0) +
      (if a = .u2 ∨ b = .u2 then (2 * k + 1) * k else 0) +
      (if a = .v2 ∨ b = .v2 then (2 * k + 1) * k else 0) + k := by
  match a, b with
  | .u1, .a1 i | .a1 i, .u1 => dsimp only [ckpW8WeightVert]; have := i.isLt; omega
  | .v1, .b1 i | .b1 i, .v1 => dsimp only [ckpW8WeightVert]; omega
  | .u2, .a2 j | .a2 j, .u2 =>
      dsimp only [ckpW8WeightVert]
      have h1 : (2 * k + 1) * j.val ≤ (2 * k + 1) * k := Nat.mul_le_mul_left _ (Nat.le_of_lt j.isLt)
      simp only [true_or, or_true, ↓reduceIte]; omega
  | .v2, .b2 j | .b2 j, .v2 =>
      dsimp only [ckpW8WeightVert]
      have h1 : (2 * k + 1) * (k - j.val) ≤ (2 * k + 1) * k := Nat.mul_le_mul_left _ (by omega)
      simp only [true_or, or_true, ↓reduceIte]; omega
  | .u1, .v1 | .v1, .u1 =>
      cases which
      · simp at hmiss
      · dsimp only [ckpW8WeightVert]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and, or_true, true_or, decide_true]
        omega
  | .u2, .v2 | .v2, .u2 =>
      cases which
      · dsimp only [ckpW8WeightVert]
        simp only [Bool.not_false, ↓reduceIte, true_and, or_true, true_or, decide_true]; omega
      · simp at hmiss
  | .u1, .u1 | .u1, .u2 | .u1, .a2 _ | .u1, .v2 | .u1, .b1 _ | .u1, .b2 _
  | .u2, .u1 | .u2, .u2 | .u2, .a1 _ | .u2, .v1 | .u2, .b1 _ | .u2, .b2 _
  | .a1 _, .u2 | .a1 _, .a1 _ | .a1 _, .a2 _ | .a1 _, .v1 | .a1 _, .v2 | .a1 _, .b1 _ | .a1 _, .b2 _
  | .a2 _, .u1 | .a2 _, .a1 _ | .a2 _, .a2 _ | .a2 _, .v1 | .a2 _, .v2 | .a2 _, .b1 _ | .a2 _, .b2 _
  | .v1, .u2 | .v1, .a1 _ | .v1, .a2 _ | .v1, .v1 | .v1, .v2 | .v1, .b2 _
  | .v2, .u1 | .v2, .a1 _ | .v2, .a2 _ | .v2, .v1 | .v2, .v2 | .v2, .b1 _
  | .b1 _, .u1 | .b1 _, .u2 | .b1 _, .a1 _ | .b1 _, .a2 _ | .b1 _, .v2 | .b1 _, .b1 _ | .b1 _, .b2 _
  | .b2 _, .u1 | .b2 _, .u2 | .b2 _, .a1 _ | .b2 _, .a2 _ | .b2 _, .v1 | .b2 _, .b1 _ | .b2 _, .b2 _ =>
      dsimp only [ckpW8WeightVert]; omega

/-- **Exact `CKP '17` `in-P` Weighted `8`-Cycle Equivalence (`ckpWeighted8Cycle_iff`):**
For every `k ≥ 1`, `ckpWeighted8CycleGraph k x y` has a simple `8`-cycle of weight `ckpW8Target k`
if and only if `intersectFn (k * k) x y = true`. -/
theorem ckpWeighted8Cycle_iff {k : Nat} (hk : 1 ≤ k) (x y : Fin (k * k) → Bool) :
    HasWeighted8Cycle (ckpWeighted8CycleGraph k x y) (ckpW8Weight k) (ckpW8Target k) ↔
      intersectFn (k * k) x y = true := by
  rw [intersectFn_pair_eq_true_iff hk]
  constructor
  · rintro ⟨c, ⟨hinj, hadj⟩, hwt⟩
    let cv : Fin 8 → CKPW8Vert k := fun t => (ckpW8Equiv k).symm (c t)
    have hcv_inj : Function.Injective cv := fun t₁ t₂ h => hinj ((ckpW8Equiv k).symm.injective h)
    have hcv_adj : ∀ t : Fin 8,
        ckpW8Adj x y (cv t) (cv ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩) = true := hadj
    let isCut : Bool → Fin 8 → Bool := fun which t =>
      let a := cv t; let b := cv ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩
      if which then decide ((a = .u2 ∧ b = .v2) ∨ (a = .v2 ∧ b = .u2))
      else decide ((a = .u1 ∧ b = .v1) ∨ (a = .v1 ∧ b = .u1))
    -- Unified proof: if either cut edge is absent from the 8-cycle, total weight `< ckpW8Target k`!
    have hhasCut : ∀ which : Bool, ∃ t : Fin 8, isCut which t = true := by
      intro which; by_contra hnone; push Not at hnone
      have hmiss : ∀ t : Fin 8, isCut which t = false := fun t => by
        cases h : isCut which t <;> simp_all
      have hterm : ∀ t : Fin 8,
          ckpW8Weight k (c t) (c ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩) ≤
            (if isCut (!which) t then 6 * (2 * k + 1) * k else 0) +
            (if cv t = .u2 ∨ cv ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ = .u2 then (2 * k + 1) * k else 0) +
            (if cv t = .v2 ∨ cv ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ = .v2 then (2 * k + 1) * k else 0) + k :=
        fun t => ckpW8WeightVert_bound k which (cv t) (cv ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩) (hmiss t)
      have hcut_le1 : (Finset.univ.filter (fun t : Fin 8 => isCut (!which) t = true)).card ≤ 1 := by
        cases which
        · exact fin8_edge_card_le_one hcv_inj .u2 .v2
        · exact fin8_edge_card_le_one hcv_inj .u1 .v1
      have hu2_le2 := fin8_touch_card_le_two hcv_inj .u2
      have hv2_le2 := fin8_touch_card_le_two hcv_inj .v2
      have hsum_fin : ∑ t : Fin 8, ckpW8Weight k (c t) (c ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩) ≤
          (Finset.univ.filter (fun t : Fin 8 => isCut (!which) t = true)).card * (6 * (2 * k + 1) * k) +
          (Finset.univ.filter (fun t : Fin 8 =>
            decide (cv t = .u2 ∨ cv ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ = .u2) = true)).card *
              ((2 * k + 1) * k) +
          (Finset.univ.filter (fun t : Fin 8 =>
            decide (cv t = .v2 ∨ cv ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ = .v2) = true)).card *
              ((2 * k + 1) * k) + 8 * k := by
        calc ∑ t : Fin 8, ckpW8Weight k (c t) (c ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩)
            ≤ ∑ t : Fin 8, ((if isCut (!which) t then 6 * (2 * k + 1) * k else 0) +
                (if cv t = .u2 ∨ cv ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ = .u2 then
                  (2 * k + 1) * k else 0) +
                (if cv t = .v2 ∨ cv ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ = .v2 then
                  (2 * k + 1) * k else 0) + k) :=
              Finset.sum_le_sum fun t _ => hterm t
          _ = _ := by
              simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
                Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin, decide_eq_true_eq]
      have hfin8_eq : ∑ t : Fin 8, ckpW8Weight k (c t) (c ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩) =
          cycle8Weight (ckpW8Weight k) c := by rw [cycle8Weight_eq]; simp [Fin.sum_univ_eight]
      rw [hfin8_eq, hwt] at hsum_fin; dsimp only [ckpW8Target] at hsum_fin
      have h1 : (Finset.univ.filter (fun t : Fin 8 => isCut (!which) t = true)).card *
          (6 * (2 * k + 1) * k) ≤ 1 * (6 * (2 * k + 1) * k) := Nat.mul_le_mul_right _ hcut_le1
      have h2 : (Finset.univ.filter (fun t : Fin 8 =>
          decide (cv t = .u2 ∨ cv ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ = .u2) = true)).card *
          ((2 * k + 1) * k) ≤ 2 * ((2 * k + 1) * k) := Nat.mul_le_mul_right _ hu2_le2
      have h3 : (Finset.univ.filter (fun t : Fin 8 =>
          decide (cv t = .v2 ∨ cv ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ = .v2) = true)).card *
          ((2 * k + 1) * k) ≤ 2 * ((2 * k + 1) * k) := Nat.mul_le_mul_right _ hv2_le2
      nlinarith
    obtain ⟨t₁, ht1⟩ := hhasCut false
    obtain ⟨t₂, ht2⟩ := hhasCut true
    have hrot : ∃ (i j i' j' : Fin k),
        x (pairIdx i j) = true ∧ y (pairIdx i' j') = true ∧
        2 * (6 * (2 * k + 1) * k) + (i.val + (k - i'.val)) + (2 * k + 1) * (j.val + (k - j'.val)) =
          ckpW8Target k := by
      have hu1_pos : ∃ s : Fin 8, cv s = .u1 := by
        simp only [isCut, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at ht1
        rcases ht1 with ⟨h, _⟩ | ⟨_, h⟩
        · exact ⟨t₁, h⟩
        · exact ⟨⟨(t₁.val + 1) % 8, Nat.mod_lt _ (by decide)⟩, h⟩
      obtain ⟨s, hs⟩ := hu1_pos
      let rotF : Fin 8 → Fin 8 := fun r => ⟨(s.val + r.val) % 8, Nat.mod_lt _ (by decide)⟩
      let rotB : Fin 8 → Fin 8 := fun r => ⟨(s.val + 8 - r.val) % 8, Nat.mod_lt _ (by decide)⟩
      have hadj_f : ∀ r : Fin 8, ckpW8Adj x y (cv (rotF r))
          (cv (rotF ⟨(r.val + 1) % 8, Nat.mod_lt _ (by decide)⟩)) = true := fun r => by
        have hmod : ((s.val + r.val) % 8 + 1) % 8 = (s.val + (r.val + 1) % 8) % 8 := by
          have := s.isLt; have := r.isLt; omega
        simpa [rotF, hmod] using hcv_adj (rotF r)
      have hadj_b : ∀ r : Fin 8, ckpW8Adj x y (cv (rotB r))
          (cv (rotB ⟨(r.val + 1) % 8, Nat.mod_lt _ (by decide)⟩)) = true := fun r => by
        have hstep := hcv_adj (rotB ⟨(r.val + 1) % 8, Nat.mod_lt _ (by decide)⟩)
        have hmod : (((s.val + 8 - (r.val + 1) % 8) % 8) + 1) % 8 = (s.val + 8 - r.val) % 8 := by
          have := s.isLt; have := r.isLt; omega
        have hsymm : ∀ a b, ckpW8Adj x y a b = ckpW8Adj x y b a := fun a b => by cases a <;> cases b <;> rfl
        rw [hsymm]; simpa [rotB, hmod] using hstep
      let stepW : Fin 8 → Nat := fun r =>
        ckpW8WeightVert k (cv r) (cv ⟨(r.val + 1) % 8, Nat.mod_lt _ (by decide)⟩)
      have hsum_cv : ∑ r : Fin 8, stepW r = ckpW8Target k := by
        rw [← hwt, cycle8Weight_eq]; dsimp only [ckpW8Weight, cv, stepW]; simp [Fin.sum_univ_eight]
      have hwt_f : ∑ r : Fin 8, ckpW8WeightVert k (cv (rotF r))
          (cv (rotF ⟨(r.val + 1) % 8, Nat.mod_lt _ (by decide)⟩)) = ckpW8Target k := by
        have hbi : Function.Bijective rotF :=
          ⟨fun a b h => Fin.ext (by
             have := congrArg Fin.val h; dsimp only [rotF] at this
             have := s.isLt; have := a.isLt; have := b.isLt; omega),
           fun b => ⟨⟨(b.val + 8 - s.val) % 8, Nat.mod_lt _ (by decide)⟩,
             Fin.ext (by dsimp only [rotF]; have := s.isLt; have := b.isLt; omega)⟩⟩
        rw [Fintype.sum_bijective rotF hbi _ stepW (fun r => by
          have hmod : ((s.val + r.val) % 8 + 1) % 8 = (s.val + (r.val + 1) % 8) % 8 := by
            have := s.isLt; have := r.isLt; omega
          dsimp only [stepW]; congr 1; exact congrArg cv (Fin.ext hmod.symm)), hsum_cv]
      have hwt_b : ∑ r : Fin 8, ckpW8WeightVert k (cv (rotB r))
          (cv (rotB ⟨(r.val + 1) % 8, Nat.mod_lt _ (by decide)⟩)) = ckpW8Target k := by
        let rotB1 : Fin 8 → Fin 8 := fun r => rotB ⟨(r.val + 1) % 8, Nat.mod_lt _ (by decide)⟩
        have hbi : Function.Bijective rotB1 :=
          ⟨fun a b h => Fin.ext (by
             have := congrArg Fin.val h; dsimp only [rotB1, rotB] at this
             have := s.isLt; have := a.isLt; have := b.isLt; omega),
           fun b => ⟨⟨(s.val + 7 - b.val) % 8, Nat.mod_lt _ (by decide)⟩,
             Fin.ext (by dsimp only [rotB1, rotB]; have := s.isLt; have := b.isLt; omega)⟩⟩
        have hwsymm : ∀ a b, ckpW8WeightVert k a b = ckpW8WeightVert k b a := fun a b => by
          cases a <;> cases b <;> rfl
        rw [Fintype.sum_bijective rotB1 hbi _ stepW (fun r => by
          rw [hwsymm]
          have hmod : (((s.val + 8 - (r.val + 1) % 8) % 8) + 1) % 8 = (s.val + 8 - r.val) % 8 := by
            have := s.isLt; have := r.isLt; omega
          dsimp only [stepW, rotB1]; congr 1; exact congrArg cv (Fin.ext hmod.symm)), hsum_cv]
      have extract_chain : ∀ (d : Fin 8 → CKPW8Vert k), Function.Injective d →
          d 0 = .u1 → d 7 = .v1 →
          (∀ r : Fin 8, ckpW8Adj x y (d r) (d ⟨(r.val + 1) % 8, Nat.mod_lt _ (by decide)⟩) = true) →
          (∃ r, d r = .u2) →
          (∑ r : Fin 8, ckpW8WeightVert k (d r) (d ⟨(r.val + 1) % 8, Nat.mod_lt _ (by decide)⟩) = ckpW8Target k) →
          ∃ (i j i' j' : Fin k), x (pairIdx i j) = true ∧ y (pairIdx i' j') = true ∧
            2 * (6 * (2 * k + 1) * k) + (i.val + (k - i'.val)) + (2 * k + 1) * (j.val + (k - j'.val)) =
              ckpW8Target k := by
        intro d hdinj hd0 hd7 hdadj hdu2 hdwt
        have h01 : ckpW8Adj x y (d 0) (d 1) = true := hdadj 0
        have h12 : ckpW8Adj x y (d 1) (d 2) = true := hdadj 1
        have h23 : ckpW8Adj x y (d 2) (d 3) = true := hdadj 2
        have h34 : ckpW8Adj x y (d 3) (d 4) = true := hdadj 3
        have h45 : ckpW8Adj x y (d 4) (d 5) = true := hdadj 4
        have h56 : ckpW8Adj x y (d 5) (d 6) = true := hdadj 5
        have h67 : ckpW8Adj x y (d 6) (d 7) = true := hdadj 6
        rw [hd0] at h01; rw [hd7] at h67
        have hd1 : ∃ i, d 1 = .a1 i := by
          cases h : d 1 <;> rw [h] at h01 <;> simp [ckpW8Adj] at h01
          · exact ⟨_, rfl⟩
          · exact absurd (hdinj (h.trans hd7.symm)) (by decide)
        have hd6 : ∃ i', d 6 = .b1 i' := by
          cases h : d 6 <;> rw [h] at h67 <;> simp [ckpW8Adj] at h67
          · exact absurd (hdinj (h.trans hd0.symm)) (by decide)
          · exact ⟨_, rfl⟩
        obtain ⟨i, hdi⟩ := hd1; obtain ⟨i', hdi'⟩ := hd6
        rw [hdi] at h12
        have hd2 : ∃ j, d 2 = .a2 j ∧ x (pairIdx i j) = true := by
          cases h : d 2 <;> rw [h] at h12 <;> simp [ckpW8Adj] at h12
          · exact absurd (hdinj (h.trans hd0.symm)) (by decide)
          · exact ⟨_, rfl, h12⟩
        rw [hdi'] at h56
        have hd5 : ∃ j', d 5 = .b2 j' ∧ y (pairIdx i' j') = true := by
          cases h : d 5 <;> rw [h] at h56 <;> simp [ckpW8Adj] at h56
          · exact absurd (hdinj (h.trans hd7.symm)) (by decide)
          · exact ⟨_, rfl, h56⟩
        obtain ⟨j, hdj, hxij⟩ := hd2; obtain ⟨j', hdj', hyij'⟩ := hd5
        obtain ⟨ru, hru⟩ := hdu2
        have hru3 : ru = 3 := by
          rw [hdj] at h23; rw [hdj'] at h45
          fin_cases ru <;> simp_all [ckpW8Adj]
        subst hru3
        rw [hru] at h34; rw [hdj'] at h45
        have hd4 : d 4 = .v2 := by
          cases h : d 4 <;> rw [h] at h34 h45 <;> simp [ckpW8Adj] at h34 h45
        refine ⟨i, j, i', j', hxij, hyij', ?_⟩
        rw [← hdwt, Fin.sum_univ_eight]
        change _ = ckpW8WeightVert k (d 0) (d 1) + ckpW8WeightVert k (d 1) (d 2) +
          ckpW8WeightVert k (d 2) (d 3) + ckpW8WeightVert k (d 3) (d 4) +
          ckpW8WeightVert k (d 4) (d 5) + ckpW8WeightVert k (d 5) (d 6) +
          ckpW8WeightVert k (d 6) (d 7) + ckpW8WeightVert k (d 7) (d 0)
        rw [hd0, hdi, hdj, hru, hd4, hdj', hdi', hd7]
        dsimp only [ckpW8WeightVert]
        ring
      have hu2_in : ∃ r : Fin 8, cv r = .u2 := by
        simp only [isCut, ↓reduceIte, decide_eq_true_eq] at ht2
        rcases ht2 with ⟨h, _⟩ | ⟨_, h⟩
        · exact ⟨t₂, h⟩
        · exact ⟨⟨(t₂.val + 1) % 8, Nat.mod_lt _ (by decide)⟩, h⟩
      obtain ⟨r2, hr2⟩ := hu2_in
      have hv1_adj : cv (rotF 1) = .v1 ∨ cv (rotF 7) = .v1 := by
        simp only [isCut, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at ht1
        rcases ht1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ht1_eq := hcv_inj (h1.trans hs.symm); subst ht1_eq; exact Or.inl h2
        · have ht1_eq := hcv_inj (h2.trans hs.symm)
          right
          have h7 : rotF 7 = t₁ := Fin.ext (by
            have := congrArg Fin.val ht1_eq; dsimp only [rotF] at this ⊢
            have := s.isLt; have := t₁.isLt; omega)
          rw [h7]; exact h1
      rcases hv1_adj with hf1 | hf7
      · refine extract_chain (fun r => cv (rotB r)) (fun a b h => Fin.ext (by
            have := congrArg Fin.val (hcv_inj h); dsimp only [rotB] at this
            have := s.isLt; have := a.isLt; have := b.isLt; omega))
          (by rw [show rotB 0 = s from Fin.ext (by dsimp only [rotB]; have := s.isLt; omega), hs])
          (by rw [show rotB 7 = rotF 1 from Fin.ext (by dsimp only [rotB, rotF]; have := s.isLt; omega), hf1])
          hadj_b
          ⟨⟨(s.val + 8 - r2.val) % 8, Nat.mod_lt _ (by decide)⟩, by
            rw [show rotB ⟨(s.val + 8 - r2.val) % 8, Nat.mod_lt _ (by decide)⟩ = r2 from
              Fin.ext (by dsimp only [rotB]; have := s.isLt; have := r2.isLt; omega), hr2]⟩
          hwt_b
      · refine extract_chain (fun r => cv (rotF r)) (fun a b h => Fin.ext (by
            have := congrArg Fin.val (hcv_inj h); dsimp only [rotF] at this
            have := s.isLt; have := a.isLt; have := b.isLt; omega))
          (by rw [show rotF 0 = s from Fin.ext (by dsimp only [rotF]; have := s.isLt; omega), hs])
          hf7 hadj_f
          ⟨⟨(r2.val + 8 - s.val) % 8, Nat.mod_lt _ (by decide)⟩, by
            rw [show rotF ⟨(r2.val + 8 - s.val) % 8, Nat.mod_lt _ (by decide)⟩ = r2 from
              Fin.ext (by dsimp only [rotF]; have := s.isLt; have := r2.isLt; omega), hr2]⟩
          hwt_f
    obtain ⟨i, j, i', j', hxij, hyij', hsum⟩ := hrot
    dsimp only [ckpW8Target] at hsum
    have hlow1 : i.val + (k - i'.val) < 2 * k + 1 := by have := i.isLt; have := i'.isLt; omega
    have hrem : i.val + (k - i'.val) = k := by
      have hmod := congrArg (fun z => z % (2 * k + 1))
        (show (i.val + (k - i'.val)) + (2 * k + 1) * (j.val + (k - j'.val)) = k + (2 * k + 1) * k by omega)
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hlow1, Nat.mod_eq_of_lt (by omega : k < 2 * k + 1)] at hmod
      exact hmod
    have hii' : i = i' := Fin.ext (by have := i.isLt; have := i'.isLt; omega)
    have hjj' : j = j' := Fin.ext (by
      have hjeq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * k + 1)
        (show (2 * k + 1) * (j.val + (k - j'.val)) = (2 * k + 1) * k by omega)
      have := j.isLt; have := j'.isLt; omega)
    subst hii'; subst hjj'; exact ⟨i, j, hxij, hyij'⟩
  · rintro ⟨i, j, hx, hy⟩
    let c : Fin 8 → Fin (ckpW8Verts k) := fun t =>
      ckpW8Equiv k (match t.val with
        | 0 => .u1 | 1 => .a1 i | 2 => .a2 j | 3 => .u2
        | 4 => .v2 | 5 => .b2 j | 6 => .b1 i | _ => .v1)
    refine ⟨c, ⟨fun a b h => by have := (ckpW8Equiv k).injective h; fin_cases a <;> fin_cases b <;> simp_all,
      fun t => by
        dsimp only [ckpWeighted8CycleGraph, graphOfEquiv, c]
        rw [(ckpW8Equiv k).symm_apply_apply, (ckpW8Equiv k).symm_apply_apply]
        fin_cases t <;> simp [ckpW8Adj, hx, hy]⟩, ?_⟩
    rw [cycle8Weight_eq]; dsimp only [ckpW8Weight, c, ckpW8Target]
    simp only [Equiv.symm_apply_apply]
    change ckpW8WeightVert k .u1 (.a1 i) + ckpW8WeightVert k (.a1 i) (.a2 j) +
      ckpW8WeightVert k (.a2 j) .u2 + ckpW8WeightVert k .u2 .v2 +
      ckpW8WeightVert k .v2 (.b2 j) + ckpW8WeightVert k (.b2 j) (.b1 i) +
      ckpW8WeightVert k (.b1 i) .v1 + ckpW8WeightVert k .v1 .u1 = _
    dsimp only [ckpW8WeightVert]
    have hi : i.val ≤ k := Nat.le_of_lt i.isLt
    have hj : j.val ≤ k := Nat.le_of_lt j.isLt
    have h2 : (2 * k + 1) * j.val + (2 * k + 1) * (k - j.val) = (2 * k + 1) * k := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hj]
    omega

/-- Decidable `Bool` indicator for `HasWeighted8Cycle G w W`. -/
def hasWeighted8CycleBool {n : Nat} (G : SimpleGraphSpec n) (w : Fin n → Fin n → Nat) (W : Nat) :
    Bool :=
  decide (∃ c : Fin 8 → Fin n,
    (∀ a b : Fin 8, c a = c b → a = b) ∧
    (∀ t : Fin 8, G.adj (c t) (c ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩) = true) ∧
    cycle8Weight w c = W)

/-- `hasWeighted8CycleBool G w W = true ↔ HasWeighted8Cycle G w W`. -/
theorem hasWeighted8CycleBool_eq_true_iff {n : Nat} (G : SimpleGraphSpec n)
    (w : Fin n → Fin n → Nat) (W : Nat) :
    hasWeighted8CycleBool G w W = true ↔ HasWeighted8Cycle G w W := by
  dsimp only [hasWeighted8CycleBool, HasWeighted8Cycle, IsSimple8Cycle, Function.Injective]
  rw [decide_eq_true_iff]
  exact ⟨fun ⟨c, h1, h2, h3⟩ => ⟨c, ⟨h1, h2⟩, h3⟩, fun ⟨c, ⟨h1, h2⟩, h3⟩ => ⟨c, h1, h2, h3⟩⟩

/-- **CKP '17 Unconditional Quadratic `in-P` `CONGEST` Lower Bound (`ckp17_inP_weighted8Cycle_congest_lb`):**
`k * k ≤ 46080 * r * 2 * B + 47422` (`Ω(n² / B)` rounds for weighted exact-target `8`-cycle in `P`). -/
theorem ckp17_inP_weighted8Cycle_congest_lb {k B r : Nat} {State : Fin (ckpW8Verts k) → Type}
    (hk : 1 ≤ k)
    (P : PubRandCONGESTProtocol (ckpW8Verts k) B r State (fun _ => Unit) (fun _ => Bool))
    (hsol : ∀ x y,
      3 * countFin (fun ω =>
        (P.prot ω).runAllAccept (ckpWeighted8CycleGraph k x y) (fun _ => ()) r !=
          hasWeighted8CycleBool (ckpWeighted8CycleGraph k x y) (ckpW8Weight k) (ckpW8Target k)) ≤ P.R) :
    k * k ≤ 46080 * r * 2 * B + 47422 := by
  have hlb := congest_cut_intersect_bpp_allAccept_lb (ckpW8CutInstance k) P (fun x y => by
    have heq : hasWeighted8CycleBool (ckpWeighted8CycleGraph k x y) (ckpW8Weight k) (ckpW8Target k) =
        intersectFn (k * k) x y := by
      apply Bool.eq_iff_iff.mpr; rw [hasWeighted8CycleBool_eq_true_iff, ckpWeighted8Cycle_iff hk x y]
    simpa only [ckpW8CutInstance, heq] using hsol x y)
  dsimp only [CutSplitInstance.cutCap, ckpW8CutInstance, List.length_cons, List.length_nil] at hlb
  exact hlb

/-- **Unweighted-`C_8` Scope Guard (`ckpWeighted8Cycle_has_unweighted_C8_even_when_disjoint`):**
For every `k ≥ 2`, on explicit disjoint inputs `x = e_{(0, 0)}` and `y = e_{(1, 1)}`
(`disjFn (k * k) x y = true`), `ckpWeighted8CycleGraph k x y` already contains an unweighted simple
`8`-cycle while containing NO target-weight `8`-cycle. Thus the quadratic `Ω(n² / (B log n))`
lower bound applies strictly to `MVC`, `MaxIS`, `χ`-coloring, and the weighted target-weight
`8`-cycle `in-P` problem, NEVER to unweighted `C_8` or diameter! -/
theorem ckpWeighted8Cycle_has_unweighted_C8_even_when_disjoint {k : Nat} (hk : 2 ≤ k) :
    let e0 : Fin (k * k) := pairIdx ⟨0, by omega⟩ ⟨0, by omega⟩
    let e1 : Fin (k * k) := pairIdx ⟨1, by omega⟩ ⟨1, by omega⟩
    let x : Fin (k * k) → Bool := fun idx => decide (idx = e0)
    let y : Fin (k * k) → Bool := fun idx => decide (idx = e1)
    disjFn (k * k) x y = true ∧
    HasUnweighted8Cycle (ckpWeighted8CycleGraph k x y) ∧
    ¬ HasWeighted8Cycle (ckpWeighted8CycleGraph k x y) (ckpW8Weight k) (ckpW8Target k) := by
  intro e0 e1 x y
  have hne : e0 ≠ e1 := fun h => by have hv := congrArg Fin.val h; dsimp only [e0, e1, pairIdx] at hv; omega
  have hdisj : disjFn (k * k) x y = true := by
    rw [disjFn_eq_true_iff]; intro idx ⟨hx, hy⟩
    dsimp only [x, y] at hx hy
    have hidx := decide_eq_true_eq.mp hx; subst hidx
    exact hne (decide_eq_true_eq.mp hy)
  refine ⟨hdisj, ?_, ?_⟩
  · let c : Fin 8 → Fin (ckpW8Verts k) := fun t =>
      ckpW8Equiv k (match t.val with
        | 0 => .u1 | 1 => .a1 ⟨0, by omega⟩ | 2 => .a2 ⟨0, by omega⟩ | 3 => .u2
        | 4 => .v2 | 5 => .b2 ⟨1, by omega⟩ | 6 => .b1 ⟨1, by omega⟩ | _ => .v1)
    refine ⟨c, fun a b h => by have := (ckpW8Equiv k).injective h; fin_cases a <;> fin_cases b <;> simp_all,
      fun t => by
        dsimp only [ckpWeighted8CycleGraph, graphOfEquiv, c]
        rw [(ckpW8Equiv k).symm_apply_apply, (ckpW8Equiv k).symm_apply_apply]
        fin_cases t <;> simp [ckpW8Adj, x, y, e0, e1]⟩
  · rw [ckpWeighted8Cycle_iff (by omega : 1 ≤ k) x y]
    have hneg : intersectFn (k * k) x y = !disjFn (k * k) x y := by rw [← negFn_disjFn]; rfl
    rw [hneg, hdisj]; decide

/-! ## Section 4: Choice-Free Concrete `decide` Witnesses -/

/-- **Choice-Free `decide` Witness 1 (`witness_shk_diam_2_2`):**
`shkGraph 2 2` (`15` vertices) has diameter `≤ 6` (`2 * 2 + 2`), verified by `decide`. -/
theorem witness_shk_diam_2_2 : graphDiamLeBool (shkGraph 2 2) 6 = true := by
  decide

/-- **Choice-Free `decide` Witness 2 (`witness_achk_diam_b2`):**
On `achkDiamGraph 2` (`20` vertices, cut `6`), disjoint `(x, y)` has `diam ≤ 3` while intersecting
`(x, y)` fails `diam ≤ 3` (verified by `decide`, zero `Classical.choice`). -/
theorem witness_achk_diam_b2 :
    graphDiamLeBool (achkDiamGraph 2 (fun i => decide (i.val = 0)) (fun i => decide (i.val = 1))) 3 = true ∧
    graphDiamLeBool (achkDiamGraph 2 (fun i => decide (i.val = 0)) (fun i => decide (i.val = 0))) 3 = false := by
  decide

/-- **Choice-Free `decide` Witness 3 (`witness_ckp_w8_target_arith`):**
On `ckpWeighted8CycleGraph 2` (`12` vertices, cut `2`), target weight is `132`, the disjoint `8`-cycle
`(0, 0)` vs `(1, 1)` has weight `126 ≠ 132`, and the matched `8`-cycle `(0, 0)` vs `(0, 0)` hits `132`. -/
theorem witness_ckp_w8_target_arith :
    ckpW8Target 2 = 132 ∧
    cycle8Weight (ckpW8Weight 2) (fun t => ckpW8Equiv 2 (match t.val with
      | 0 => .u1 | 1 => .a1 0 | 2 => .a2 0 | 3 => .u2
      | 4 => .v2 | 5 => .b2 1 | 6 => .b1 1 | _ => .v1)) = 126 ∧
    cycle8Weight (ckpW8Weight 2) (fun t => ckpW8Equiv 2 (match t.val with
      | 0 => .u1 | 1 => .a1 0 | 2 => .a2 0 | 3 => .u2
      | 4 => .v2 | 5 => .b2 0 | 6 => .b1 0 | _ => .v1)) = 132 := by
  decide

end PNP.SHKKNPPWMSTAndCKPQuadraticCONGESTCore
