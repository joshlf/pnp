/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Luks82PermutationGroupTowerCore
import PNP.Luks82BoundedDegreeColorIsoCore

/-!
# Luks (1982) Trivalent & Bounded-Valence Graph Isomorphism Theorem

This module proves the flagship theorems of Eugene M. Luks, *"Isomorphism of graphs of bounded
valence can be tested in polynomial time"* (*Journal of Computer and System Sciences* 25(1):42–65,
1982, `doi:10.1016/0022-0000(82)90009-5`; *FOCS 1980*, pp. 42–49, `doi:10.1109/sfcs.1980.24`):

1. **Edge-Stabilizer BFS Tower (`bfsBall`, `layerAut`, `restrictLayer`):**
   - For any finite graph `G : SimpleGraph (Fin n)` and distinguished edge `e = {u, v}`, defines
     nested BFS balls `bfsBall G u v r` (`G_0 ⊆ G_1 ⊆ ⋯ ⊆ G_n = G` when `G` is connected) and
     layer automorphism groups `layerAut G u v r` linked by restriction homomorphisms
     `restrictLayer : layerAut G u v (r + 1) →* layerAut G u v r`.
2. **Tutte–Luks Trivalent `2`-Group Theorem & General `Δ ≤ d` `Γ_{d-1}` Tower Theorem:**
   - Proves that every vertex in `bfsBall G u v r` already has a neighbor inside `bfsBall G u v r`
     (`exists_neighbor_in_bfsBall`), so every twin class in the shell `bfsShell G u v r` has size
     at most `d - 1` (`twinClass_card_le`).
   - Embeds `ker (restrictLayer G u v r)` injectively into the product of symmetric groups on twin
     classes (`restrictLayerKerEmbed`), proving unconditionally:
     * **`luks82_trivalent_aut_edge_is_two_group`:** For every connected graph `G` with
       `HasMaxDegree G 3` and every edge `G.Adj u v`, `edgeAut G u v` is a finite `2`-group
       (`IsPGroup 2 (edgeAut G u v)` and `∃ k, Nat.card (edgeAut G u v) = 2 ^ k`).
     * **`luks82_bounded_valence_aut_edge_in_gammaD`:** For every `d ≥ 3`, connected `G` with
       `HasMaxDegree G d`, and edge `G.Adj u v`, `edgeAut G u v` lies in Luks's class `Γ_{d-1}`
       (`InGammaD (d - 1) (edgeAut G u v)`).
3. **Two-Stage Layer Extension via `ColorIso` (`G_r → G_{r+1/2} → G_{r+1}`):**
   - Proves exact equivalences characterizing:
     * Stage A (`stageA_bipartite_extension_iff_colorAut`): `g ∈ layerAut G u v r` extends to the
       bipartite layer `bipartiteLayerAut G u v r` iff `g` preserves the parent-neighborhood
       multiplicity coloring on `Fin (n ^ d)`.
     * Stage B (`stageB_layerAut_succ_iff_colorAut`): `g ∈ bipartiteLayerAut G u v r` lies in
       `layerAut G u v (r + 1)` iff `g` preserves the intra-shell adjacency coloring on `Fin (n ^ 2)`.
4. **Luks Subdivision-Bridge Reduction & Flagship Polynomial-Call Theorems:**
   - Constructs `bridgeGraph G H u v u' v'` on `2 n + 2` vertices by subdividing `e = {u, v}` in
     `G` and `e' = {u', v'}` in `H` and joining the subdivision vertices `sG, sH`, preserving both
     `HasMaxDegree _ d` (`d ≥ 3`) and connectedness (`bridgeGraph_hasMaxDegree`,
     `bridgeGraph_connected`), and proves `G ≃g H` via `(e ↦ e')` iff `edgeAut` swaps `sG ↔ sH`
     (`bridgeGraph_swap_iff_iso_sending_edge`).
   - Proves **`luks82_trivalent_gi_reduces_to_two_group_colorIso`**,
     **`luks82_trivalent_gi_in_poly_calls`** (unconditional `O(n^8)` ColorIso leaves for connected
     trivalent `GI`), and **`luks82_bounded_valence_gi_theorem`** (general `Δ ≤ d` `Γ_{d-1}` tower
     and `O(n^{d(c+1)+2})` ColorIso leaves under `PrimitiveGammaDOrderBound (d - 1) c`).
5. **Concrete Non-Vacuity & Sharpness Witnesses:**
   - `K_4` (`|Aut_e| = 4 = 2²`, `|Aut| = 24`), `Q_3` cube (`|Aut_e| = 4 = 2²`, `|Aut| = 48`),
     `K_{3,3}` vs. triangular prism `Prism_3` (both 6-vertex 3-regular, proved non-isomorphic,
     `|Aut_e(K_{3,3})| = 8 = 2³`, `|Aut_e(Prism_3)| = 4 = 2²`), and `K_5` (`Δ = 4`,
     `|Aut_e(K_5)| = 12`, NOT a `2`-group while lying in `Γ_3`, demonstrating `Δ ≤ 3` is exact).
-/

set_option autoImplicit false

namespace PNP.Luks82BoundedValenceGIInPTheorem

open scoped Classical
open PNP.Luks82PermutationGroupTowerCore
open PNP.Luks82BoundedDegreeColorIsoCore

/-! ## Section 1: Bounded-Valence Graphs, Edge Stabilizers, and the BFS-Ball Tower -/

/-- Maximum-degree bound `Δ(G) ≤ d` on a finite simple graph `G : SimpleGraph (Fin n)`. -/
def HasMaxDegree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∀ v : Fin n, (G.neighborFinset v).card ≤ d

/-- Handshaking edge bound: a graph on `Fin n` of max degree `≤ d` has at most `d * n / 2`
undirected edges. -/
theorem edgeFinset_card_le_of_hasMaxDegree {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : HasMaxDegree G d) :
    2 * G.edgeFinset.card ≤ d * n ∧ G.edgeFinset.card ≤ d * n / 2 := by
  have hsum : ∑ v : Fin n, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hle : ∑ v : Fin n, G.degree v ≤ d * n := by
    calc
      ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, d :=
        Finset.sum_le_sum (fun v _ => hdeg v)
      _ = n * d := by simp
      _ = d * n := Nat.mul_comm n d
  rw [hsum] at hle
  exact ⟨hle, by omega⟩

/-- The full automorphism group `Aut(G) ≤ Equiv.Perm (Fin n)` of a simple graph `G`. -/
def graphAut {n : ℕ} (G : SimpleGraph (Fin n)) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g | ∀ a b : Fin n, G.Adj (g a) (g b) ↔ G.Adj a b}
  mul_mem' := fun {x y} hx hy a b => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hx (y a) (y b), hy a b]
  one_mem' := fun _ _ => Iff.rfl
  inv_mem' := fun {x} hx a b => by
    have h := hx (x⁻¹ a) (x⁻¹ b)
    simpa [Equiv.Perm.inv_def] using h.symm

/-- The undirected edge-stabilizer subgroup `Aut_e(G)` fixing the unordered pair `{u, v}`. -/
def edgeAut {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g | g ∈ graphAut G ∧ ((g u = u ∧ g v = v) ∨ (g u = v ∧ g v = u))}
  mul_mem' := fun {x y} hx hy => by
    refine ⟨(graphAut G).mul_mem hx.1 hy.1, ?_⟩
    rcases hx.2 with ⟨hxu, hxv⟩ | ⟨hxu, hxv⟩ <;> rcases hy.2 with ⟨hyu, hyv⟩ | ⟨hyu, hyv⟩
    · left; simp [Equiv.Perm.mul_apply, hyu, hyv, hxu, hxv]
    · right; simp [Equiv.Perm.mul_apply, hyu, hyv, hxu, hxv]
    · right; simp [Equiv.Perm.mul_apply, hyu, hyv, hxu, hxv]
    · left; simp [Equiv.Perm.mul_apply, hyu, hyv, hxu, hxv]
  one_mem' := ⟨(graphAut G).one_mem, Or.inl ⟨rfl, rfl⟩⟩
  inv_mem' := fun {x} hx => by
    refine ⟨(graphAut G).inv_mem hx.1, ?_⟩
    rcases hx.2 with ⟨hxu, hxv⟩ | ⟨hxu, hxv⟩
    · left
      exact ⟨by calc x⁻¹ u = x⁻¹ (x u) := by rw [hxu]
                    _ = u := x.symm_apply_apply u,
        by calc x⁻¹ v = x⁻¹ (x v) := by rw [hxv]
                _ = v := x.symm_apply_apply v⟩
    · right
      exact ⟨by calc x⁻¹ u = x⁻¹ (x v) := by rw [hxv]
                    _ = v := x.symm_apply_apply v,
        by calc x⁻¹ v = x⁻¹ (x u) := by rw [hxu]
                _ = u := x.symm_apply_apply u⟩

/-- The directed edge-stabilizer subgroup `Aut_{(u, v)}(G)` fixing both endpoints `u` and `v`. -/
def directedEdgeAut {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g | g ∈ graphAut G ∧ g u = u ∧ g v = v}
  mul_mem' := fun {x y} hx hy =>
    ⟨(graphAut G).mul_mem hx.1 hy.1, by simp [Equiv.Perm.mul_apply, hx.2.1, hx.2.2, hy.2.1, hy.2.2]⟩
  one_mem' := ⟨(graphAut G).one_mem, rfl, rfl⟩
  inv_mem' := fun {x} hx =>
    ⟨(graphAut G).inv_mem hx.1,
      by calc x⁻¹ u = x⁻¹ (x u) := by rw [hx.2.1]
              _ = u := x.symm_apply_apply u,
      by calc x⁻¹ v = x⁻¹ (x v) := by rw [hx.2.2]
              _ = v := x.symm_apply_apply v⟩

/-- Nested BFS-ball vertex sets `V(G_r)` at distance `≤ r` from the distinguished edge `{u, v}`. -/
def bfsBall {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) : ℕ → Finset (Fin n)
  | 0 => {u, v}
  | r + 1 => bfsBall G u v r ∪ (bfsBall G u v r).biUnion (fun w => G.neighborFinset w)

/-- The `r`-th BFS shell `V(G_{r+1}) \ V(G_r)`. -/
def bfsShell {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (r : ℕ) : Finset (Fin n) :=
  bfsBall G u v (r + 1) \ bfsBall G u v r

/-- One-step monotonicity `bfsBall G u v r ⊆ bfsBall G u v (r + 1)`. -/
theorem bfsBall_subset_succ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (r : ℕ) :
    bfsBall G u v r ⊆ bfsBall G u v (r + 1) :=
  Finset.subset_union_left

/-- Monotonicity `r₁ ≤ r₂ → bfsBall G u v r₁ ⊆ bfsBall G u v r₂`. -/
theorem bfsBall_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    bfsBall G u v r₁ ⊆ bfsBall G u v r₂ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih (bfsBall_subset_succ G u v _)

/-- Both edge endpoints lie in every BFS ball `bfsBall G u v r`. -/
theorem endpoints_mem_bfsBall {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (r : ℕ) :
    u ∈ bfsBall G u v r ∧ v ∈ bfsBall G u v r := by
  have h0 : bfsBall G u v 0 ⊆ bfsBall G u v r := bfsBall_mono G u v (Nat.zero_le r)
  exact ⟨h0 (by simp [bfsBall]), h0 (by simp [bfsBall])⟩

/-- If `bfsBall G u v r` stabilizes at `r`, it remains equal for all larger radii. -/
private theorem bfsBall_eq_of_stable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) {r : ℕ} (hstab : bfsBall G u v (r + 1) = bfsBall G u v r) :
    ∀ k : ℕ, bfsBall G u v (r + k) = bfsBall G u v r
  | 0 => rfl
  | k + 1 => by
      rw [← Nat.add_assoc, bfsBall, bfsBall_eq_of_stable G u v hstab k]
      exact hstab

/-- In a connected graph on `Fin n`, the `n`-th BFS ball covers every vertex. -/
theorem bfsBall_eq_univ_of_connected {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (hconn : G.Connected) :
    bfsBall G u v n = Finset.univ := by
  have hex : ∃ r ≤ n, bfsBall G u v (r + 1) = bfsBall G u v r := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ r ≤ n, r + 1 ≤ (bfsBall G u v r).card := by
      intro r
      induction r with
      | zero =>
          intro _
          exact Finset.card_pos.mpr ⟨u, (endpoints_mem_bfsBall G u v 0).1⟩
      | succ k ih =>
          intro hk
          have hsub : bfsBall G u v k ⊂ bfsBall G u v (k + 1) :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨bfsBall_subset_succ G u v k, (hno k (Nat.le_of_succ_le hk)).symm⟩
          have hlt := Finset.card_lt_card hsub
          have hk' := ih (Nat.le_of_succ_le hk)
          omega
    have hbig := hgrow n le_rfl
    have hle : (bfsBall G u v n).card ≤ n := by
      simpa using Finset.card_le_univ (bfsBall G u v n)
    omega
  obtain ⟨r, hrn, hstab⟩ := hex
  have hclosed : ∀ a ∈ bfsBall G u v r, ∀ b : Fin n, G.Adj a b → b ∈ bfsBall G u v r := by
    intro a ha b hab
    rw [← hstab]
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨a, ha, (G.mem_neighborFinset a b).mpr hab⟩
  have hwalk : ∀ {a b : Fin n} (p : G.Walk a b), a ∈ bfsBall G u v r → b ∈ bfsBall G u v r := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hclosed _ ha _ hadj)
  have huniv_r : bfsBall G u v r = Finset.univ := by
    ext w
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨p⟩ := hconn u w
    exact hwalk p (endpoints_mem_bfsBall G u v r).1
  apply Finset.Subset.antisymm (Finset.subset_univ _)
  rw [← huniv_r]
  exact bfsBall_mono G u v hrn

/-- The `r`-th layer automorphism group `Aut_e(G_r) ≤ Equiv.Perm (Fin n)`: permutations stabilizing
`{u, v}` and `bfsBall G u v r`, fixing every vertex outside `bfsBall G u v r`, and preserving
`G`-adjacency inside `bfsBall G u v r`. -/
def layerAut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (r : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g |
    ((g u = u ∧ g v = v) ∨ (g u = v ∧ g v = u)) ∧
    (∀ a ∈ bfsBall G u v r, g a ∈ bfsBall G u v r) ∧
    (∀ a ∉ bfsBall G u v r, g a = a) ∧
    (∀ a ∈ bfsBall G u v r, ∀ b ∈ bfsBall G u v r, G.Adj (g a) (g b) ↔ G.Adj a b)}
  mul_mem' := fun {x y} hx hy => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hx.1 with ⟨hxu, hxv⟩ | ⟨hxu, hxv⟩ <;> rcases hy.1 with ⟨hyu, hyv⟩ | ⟨hyu, hyv⟩
      · left; simp [Equiv.Perm.mul_apply, hyu, hyv, hxu, hxv]
      · right; simp [Equiv.Perm.mul_apply, hyu, hyv, hxu, hxv]
      · right; simp [Equiv.Perm.mul_apply, hyu, hyv, hxu, hxv]
      · left; simp [Equiv.Perm.mul_apply, hyu, hyv, hxu, hxv]
    · intro a ha
      exact hx.2.1 (y a) (hy.2.1 a ha)
    · intro a ha
      rw [Equiv.Perm.mul_apply, hy.2.2.1 a ha, hx.2.2.1 a ha]
    · intro a ha b hb
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        hx.2.2.2 (y a) (hy.2.1 a ha) (y b) (hy.2.1 b hb), hy.2.2.2 a ha b hb]
  one_mem' := ⟨Or.inl ⟨rfl, rfl⟩, fun _ h => h, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl⟩
  inv_mem' := fun {x} hx => by
    have hinv_out : ∀ a ∉ bfsBall G u v r, x⁻¹ a = a := fun a ha => by
      calc
        x⁻¹ a = x⁻¹ (x a) := by rw [hx.2.2.1 a ha]
        _ = a := x.symm_apply_apply a
    have hinv_in : ∀ a ∈ bfsBall G u v r, x⁻¹ a ∈ bfsBall G u v r := by
      intro a ha
      by_contra hnot
      have heq : x (x⁻¹ a) = x⁻¹ a := hx.2.2.1 (x⁻¹ a) hnot
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at heq
      exact hnot (heq ▸ ha)
    refine ⟨?_, hinv_in, hinv_out, ?_⟩
    · rcases hx.1 with ⟨hxu, hxv⟩ | ⟨hxu, hxv⟩
      · left
        exact ⟨by calc x⁻¹ u = x⁻¹ (x u) := by rw [hxu]
                      _ = u := x.symm_apply_apply u,
          by calc x⁻¹ v = x⁻¹ (x v) := by rw [hxv]
                  _ = v := x.symm_apply_apply v⟩
      · right
        exact ⟨by calc x⁻¹ u = x⁻¹ (x v) := by rw [hxv]
                      _ = v := x.symm_apply_apply v,
          by calc x⁻¹ v = x⁻¹ (x u) := by rw [hxu]
                  _ = u := x.symm_apply_apply u⟩
    · intro a ha b hb
      have h := hx.2.2.2 (x⁻¹ a) (hinv_in a ha) (x⁻¹ b) (hinv_in b hb)
      simpa [Equiv.Perm.inv_def] using h.symm

/-- At radius `0`, `layerAut G u v 0` embeds injectively into `Equiv.Perm (Fin 2)` (hence is a
`2`-group of order `≤ 2` and lies in `Γ_2`). -/
theorem layerAut_zero_is_two_group {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) :
    IsPGroup 2 (layerAut G u v 0) ∧ Nat.card (layerAut G u v 0) ≤ 2 := by
  let act2 : layerAut G u v 0 →* Equiv.Perm (Fin 2) := {
    toFun := fun g => if g.1 u = u then 1 else Equiv.swap 0 1
    map_one' := by simp
    map_mul' := fun a b => by
      by_cases huv : u = v
      · subst huv
        have ha : a.1 u = u := by rcases a.2.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        have hb : b.1 u = u := by rcases b.2.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        have hab : (a.1 * b.1) u = u := by rw [Equiv.Perm.mul_apply, hb, ha]
        simp [ha, hb, hab]
      · rcases a.2.1 with ⟨hau, hav⟩ | ⟨hau, hav⟩ <;>
          rcases b.2.1 with ⟨hbu, hbv⟩ | ⟨hbu, hbv⟩
        · simp [Equiv.Perm.mul_apply, hau, hbu]
        · simp [Equiv.Perm.mul_apply, hau, hav, hbu, Ne.symm huv]
        · simp [Equiv.Perm.mul_apply, hau, hbu, Ne.symm huv]
        · simp [Equiv.Perm.mul_apply, hau, hav, hbu, Ne.symm huv]
  }
  have hinj : Function.Injective act2 := by
    intro a b hab
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ bfsBall G u v 0
    · simp only [bfsBall, Finset.mem_insert, Finset.mem_singleton] at hx
      by_cases huv : u = v
      · subst huv
        have ha : a.1 u = u := by rcases a.2.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        have hb : b.1 u = u := by rcases b.2.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        rcases hx with rfl | rfl <;> exact ha.trans hb.symm
      · have hsame : a.1 u = u ↔ b.1 u = u := by
          have h0 := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) hab
          dsimp only [act2] at h0
          by_cases ha : a.1 u = u <;> by_cases hb : b.1 u = u
          · exact ⟨fun _ => hb, fun _ => ha⟩
          · simp [ha, hb] at h0
          · simp [ha, hb] at h0
          · exact ⟨fun h => absurd h ha, fun h => absurd h hb⟩
        rcases a.2.1 with ⟨hau, hav⟩ | ⟨hau, hav⟩ <;>
          rcases b.2.1 with ⟨hbu, hbv⟩ | ⟨hbu, hbv⟩
        · rcases hx with rfl | rfl
          · exact hau.trans hbu.symm
          · exact hav.trans hbv.symm
        · exfalso; exact huv (hsame.mp hau ▸ hbu)
        · exfalso; exact huv (hsame.mpr hbu ▸ hau)
        · rcases hx with rfl | rfl
          · exact hau.trans hbu.symm
          · exact hav.trans hbv.symm
    · exact (a.2.2.2.1 x hx).trans (b.2.2.2.1 x hx).symm
  have hcard : Nat.card (layerAut G u v 0) ≤ 2 := by
    have hle := Nat.card_le_card_of_injective act2 hinj
    simpa [Nat.card_eq_fintype_card, Fintype.card_perm] using hle
  have h2 : IsPGroup 2 (layerAut G u v 0) := by
    have hpos : 0 < Nat.card (layerAut G u v 0) := Nat.card_pos
    rcases (show Nat.card (layerAut G u v 0) = 1 ∨ Nat.card (layerAut G u v 0) = 2 by omega) with
      h1 | h2
    · exact IsPGroup.of_card (n := 0) (by simpa using h1)
    · exact IsPGroup.of_card (n := 1) (by simpa using h2)
  exact ⟨h2, hcard⟩

/-- In a connected graph, `layerAut G u v n` equals the full edge stabilizer `edgeAut G u v`. -/
theorem layerAut_eq_edgeAut_of_connected {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (hconn : G.Connected) :
    layerAut G u v n = edgeAut G u v := by
  have huniv := bfsBall_eq_univ_of_connected G u v hconn
  ext g
  constructor
  · intro hg
    refine ⟨fun a b => hg.2.2.2 a (huniv ▸ Finset.mem_univ a) b (huniv ▸ Finset.mem_univ b), hg.1⟩
  · intro hg
    refine ⟨hg.2, fun a _ => huniv ▸ Finset.mem_univ (g a),
      fun a ha => absurd (huniv ▸ Finset.mem_univ a) ha, fun a _ b _ => hg.1 a b⟩

/-- Every `g ∈ layerAut G u v (r + 1)` preserves every inner BFS ball `bfsBall G u v k` for
`k ≤ r + 1`. -/
theorem layerAut_preserves_inner_bfsBall {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) {r : ℕ} {g : Equiv.Perm (Fin n)} (hg : g ∈ layerAut G u v (r + 1)) :
    ∀ k : ℕ, k ≤ r + 1 → ∀ a ∈ bfsBall G u v k, g a ∈ bfsBall G u v k
  | 0, _, a, ha => by
      simp only [bfsBall, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases hg.1 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases ha with rfl | rfl <;> simp [hu, hv]
  | k + 1, hk, a, ha => by
      have ih := layerAut_preserves_inner_bfsBall G u v hg k (Nat.le_of_succ_le hk)
      simp only [bfsBall, Finset.mem_union, Finset.mem_biUnion, G.mem_neighborFinset] at ha ⊢
      rcases ha with ha_k | ⟨w, hw, hwa⟩
      · exact Or.inl (ih a ha_k)
      · right
        refine ⟨g w, ih w hw, ?_⟩
        have hw_r1 : w ∈ bfsBall G u v (r + 1) :=
          bfsBall_mono G u v (Nat.le_of_succ_le hk) hw
        have ha_r1 : a ∈ bfsBall G u v (r + 1) :=
          bfsBall_mono G u v hk (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨w, hw, (G.mem_neighborFinset w a).mpr hwa⟩))
        exact (hg.2.2.2 w hw_r1 a ha_r1).mpr hwa

/-- Restrict a permutation `g` stabilizing a finset `S` to `S`, acting as the identity outside `S`. -/
def restrictPermToFinset {n : ℕ} (S : Finset (Fin n)) (g : Equiv.Perm (Fin n))
    (hS : ∀ a ∈ S, g a ∈ S) (hSinv : ∀ a ∈ S, g⁻¹ a ∈ S) : Equiv.Perm (Fin n) where
  toFun := fun a => if a ∈ S then g a else a
  invFun := fun a => if a ∈ S then g⁻¹ a else a
  left_inv := fun a => by
    by_cases ha : a ∈ S
    · have hga : g a ∈ S := hS a ha
      simp only [ha, hga, ite_true]
      exact g.symm_apply_apply a
    · simp [ha]
  right_inv := fun a => by
    by_cases ha : a ∈ S
    · have hga : g⁻¹ a ∈ S := hSinv a ha
      simp only [ha, hga, ite_true]
      exact g.apply_symm_apply a
    · simp [ha]

/-- The restriction homomorphism `restrictLayer : layerAut G u v (r + 1) →* layerAut G u v r`. -/
def restrictLayer {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (r : ℕ) :
    layerAut G u v (r + 1) →* layerAut G u v r where
  toFun := fun g =>
    let hS : ∀ a ∈ bfsBall G u v r, g.1 a ∈ bfsBall G u v r :=
      layerAut_preserves_inner_bfsBall G u v g.2 r (Nat.le_succ r)
    let hSinv : ∀ a ∈ bfsBall G u v r, g.1⁻¹ a ∈ bfsBall G u v r :=
      layerAut_preserves_inner_bfsBall G u v ((layerAut G u v (r + 1)).inv_mem g.2) r (Nat.le_succ r)
    ⟨restrictPermToFinset (bfsBall G u v r) g.1 hS hSinv, by
      have hu : u ∈ bfsBall G u v r := (endpoints_mem_bfsBall G u v r).1
      have hv : v ∈ bfsBall G u v r := (endpoints_mem_bfsBall G u v r).2
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases g.2.1 with ⟨hgu, hgv⟩ | ⟨hgu, hgv⟩
        · left; simp [restrictPermToFinset, hu, hv, hgu, hgv]
        · right; simp [restrictPermToFinset, hu, hv, hgu, hgv]
      · intro a ha
        simp [restrictPermToFinset, ha, hS a ha]
      · intro a ha
        simp [restrictPermToFinset, ha]
      · intro a ha b hb
        simp only [restrictPermToFinset, Equiv.coe_fn_mk, ha, hb, ite_true]
        exact g.2.2.2.2 a (bfsBall_subset_succ G u v r ha) b (bfsBall_subset_succ G u v r hb)⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    by_cases ha : a ∈ bfsBall G u v r <;> simp [restrictPermToFinset]
  map_mul' := fun g₁ g₂ => by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    by_cases ha : a ∈ bfsBall G u v r
    · have ha₂ : g₂.1 a ∈ bfsBall G u v r :=
        layerAut_preserves_inner_bfsBall G u v g₂.2 r (Nat.le_succ r) a ha
      simp [restrictPermToFinset, Equiv.Perm.mul_apply, ha, ha₂]
    · simp [restrictPermToFinset, ha]

/-! ## Section 2: Tutte–Luks Trivalent `2`-Group Theorem & General `Γ_{d-1}` Tower Theorem -/

/-- Parent neighborhood of a vertex `w` inside `bfsBall G u v r`. -/
def parentNbrs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (r : ℕ) (w : Fin n) : Finset (Fin n) :=
  G.neighborFinset w ∩ bfsBall G u v r

/-- Twin class of all shell vertices in `bfsShell G u v r` sharing the exact parent neighborhood
`S` inside `bfsBall G u v r`. -/
def twinClass {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (r : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  (bfsShell G u v r).filter (fun w => parentNbrs G u v r w = S)

/-- Every vertex in `bfsShell G u v r` has a nonempty parent neighborhood in `bfsBall G u v r`. -/
theorem parentNbrs_nonempty_of_mem_shell {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (r : ℕ) {w : Fin n} (hw : w ∈ bfsShell G u v r) :
    (parentNbrs G u v r w).Nonempty := by
  obtain ⟨hw1, hw0⟩ := Finset.mem_sdiff.mp hw
  simp only [bfsBall, Finset.mem_union, Finset.mem_biUnion, G.mem_neighborFinset] at hw1
  rcases hw1 with hw_in | ⟨p, hp, hpw⟩
  · exact absurd hw_in hw0
  · exact ⟨p, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w p).mpr hpw.symm, hp⟩⟩

/-- When `G.Adj u v`, every vertex `p ∈ bfsBall G u v r` already has at least one neighbor inside
`bfsBall G u v r`. -/
theorem exists_neighbor_in_bfsBall {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : G.Adj u v) :
    ∀ (r : ℕ), ∀ p ∈ bfsBall G u v r, ∃ q ∈ bfsBall G u v r, G.Adj p q
  | 0, p, hp => by
      simp only [bfsBall, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      rcases hp with rfl | rfl
      · exact ⟨v, Or.inr rfl, huv⟩
      · exact ⟨u, Or.inl rfl, huv.symm⟩
  | r + 1, p, hp => by
      simp only [bfsBall, Finset.mem_union, Finset.mem_biUnion, G.mem_neighborFinset] at hp
      rcases hp with hp_r | ⟨q, hq, hqp⟩
      · obtain ⟨q, hq, hpq⟩ := exists_neighbor_in_bfsBall G huv r p hp_r
        exact ⟨q, bfsBall_subset_succ G u v r hq, hpq⟩
      · exact ⟨q, bfsBall_subset_succ G u v r hq, hqp.symm⟩

/-- **Twin-Class Cardinality Bound (`≤ d - 1`):**
In a graph of max degree `≤ d` with edge `G.Adj u v`, every twin class `twinClass G u v r S`
associated to a nonempty subset `S ⊆ bfsBall G u v r` has size at most `d - 1`. -/
theorem twinClass_card_le {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : G.Adj u v) (hdeg : HasMaxDegree G d) (r : ℕ)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    (twinClass G u v r S).card ≤ d - 1 := by
  by_cases htc : (twinClass G u v r S).Nonempty
  · obtain ⟨w₀, hw₀⟩ := htc
    obtain ⟨p, hpS⟩ := hS
    have hp_in_parent : p ∈ parentNbrs G u v r w₀ := by
      rw [(Finset.mem_filter.mp hw₀).2]
      exact hpS
    have hp_ball : p ∈ bfsBall G u v r := (Finset.mem_inter.mp hp_in_parent).2
    obtain ⟨q, hq_ball, hpq⟩ := exists_neighbor_in_bfsBall G huv r p hp_ball
    have hsub : insert q (twinClass G u v r S) ⊆ G.neighborFinset p := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_tc
      · exact (G.mem_neighborFinset p x).mpr hpq
      · have hx_p : p ∈ parentNbrs G u v r x := by
          rw [(Finset.mem_filter.mp hx_tc).2]
          exact hpS
        have hxp : G.Adj x p := (G.mem_neighborFinset x p).mp (Finset.mem_inter.mp hx_p).1
        exact (G.mem_neighborFinset p x).mpr hxp.symm
    have hq_not_tc : q ∉ twinClass G u v r S := by
      intro hq_tc
      have hq_shell : q ∈ bfsShell G u v r := (Finset.mem_filter.mp hq_tc).1
      exact (Finset.mem_sdiff.mp hq_shell).2 hq_ball
    have hcard_le : (twinClass G u v r S).card + 1 ≤ d := by
      calc
        (twinClass G u v r S).card + 1 = (insert q (twinClass G u v r S)).card :=
          (Finset.card_insert_of_notMem hq_not_tc).symm
        _ ≤ (G.neighborFinset p).card := Finset.card_le_card hsub
        _ ≤ d := hdeg p
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp htc]
    simp

/-- Every element of `ker (restrictLayer G u v r)` fixes `bfsBall G u v r` pointwise. -/
theorem mem_restrictLayer_ker_fixes_ball {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (r : ℕ) {g : layerAut G u v (r + 1)}
    (hg : g ∈ (restrictLayer G u v r).ker) :
    ∀ a ∈ bfsBall G u v r, g.1 a = a := by
  intro a ha
  have h1 : restrictLayer G u v r g = 1 := MonoidHom.mem_ker.mp hg
  have h2 := congrArg (fun p : layerAut G u v r => p.1 a) h1
  simpa [restrictLayer, restrictPermToFinset, ha] using h2

/-- Every element of `ker (restrictLayer G u v r)` preserves `bfsShell G u v r` and preserves
`parentNbrs G u v r` on every shell vertex. -/
theorem mem_restrictLayer_ker_preserves_twinClass {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (u v : Fin n) (r : ℕ) {g : layerAut G u v (r + 1)}
    (hg : g ∈ (restrictLayer G u v r).ker) (S : Finset (Fin n)) :
    ∀ w ∈ twinClass G u v r S, g.1 w ∈ twinClass G u v r S := by
  intro w hw
  obtain ⟨hw_shell, hw_par⟩ := Finset.mem_filter.mp hw
  obtain ⟨hw_r1, hw_not_r⟩ := Finset.mem_sdiff.mp hw_shell
  have hgw_r1 : g.1 w ∈ bfsBall G u v (r + 1) := g.2.2.1 w hw_r1
  have hgw_not_r : g.1 w ∉ bfsBall G u v r := by
    intro hmem
    have hfix := mem_restrictLayer_ker_fixes_ball G u v r hg (g.1 w) hmem
    exact hw_not_r (g.1.injective hfix ▸ hmem)
  refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hgw_r1, hgw_not_r⟩, ?_⟩
  rw [← hw_par]
  ext p
  simp only [parentNbrs, Finset.mem_inter, G.mem_neighborFinset]
  constructor
  · rintro ⟨hadj, hp_r⟩
    refine ⟨?_, hp_r⟩
    have hgp : g.1 p = p := mem_restrictLayer_ker_fixes_ball G u v r hg p hp_r
    rw [← hgp] at hadj
    exact (g.2.2.2.2 w hw_r1 p (bfsBall_subset_succ G u v r hp_r)).mp hadj
  · rintro ⟨hadj, hp_r⟩
    refine ⟨?_, hp_r⟩
    have hgp : g.1 p = p := mem_restrictLayer_ker_fixes_ball G u v r hg p hp_r
    rw [← hgp]
    exact (g.2.2.2.2 w hw_r1 p (bfsBall_subset_succ G u v r hp_r)).mpr hadj

/-- **Kernel Product Embedding (`restrictLayerKerEmbed`):**
`ker (restrictLayer G u v r)` embeds injectively into the product of symmetric groups on all
nonempty twin classes `twinClass G u v r S`. -/
def restrictLayerKerEmbed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (r : ℕ) :
    (restrictLayer G u v r).ker →*
      ∀ S : {S : Finset (Fin n) // S.Nonempty},
        Equiv.Perm {w : Fin n // w ∈ twinClass G u v r S.1} where
  toFun := fun g S =>
    { toFun := fun w => ⟨g.1.1 w.1, mem_restrictLayer_ker_preserves_twinClass G u v r g.2 S.1 w.1 w.2⟩
      invFun := fun w =>
        ⟨g.1.1⁻¹ w.1, mem_restrictLayer_ker_preserves_twinClass G u v r
          ((restrictLayer G u v r).ker.inv_mem g.2) S.1 w.1 w.2⟩
      left_inv := fun w => Subtype.ext (g.1.1.symm_apply_apply w.1)
      right_inv := fun w => Subtype.ext (g.1.1.apply_symm_apply w.1) }
  map_one' := by
    funext S
    exact Equiv.ext fun _ => rfl
  map_mul' := fun g₁ g₂ => by
    funext S
    exact Equiv.ext fun _ => rfl

/-- `restrictLayerKerEmbed` is injective. -/
theorem restrictLayerKerEmbed_injective {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (r : ℕ) :
    Function.Injective (restrictLayerKerEmbed G u v r) := by
  intro g₁ g₂ heq
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro w
  by_cases hw_r : w ∈ bfsBall G u v r
  · exact (mem_restrictLayer_ker_fixes_ball G u v r g₁.2 w hw_r).trans
      (mem_restrictLayer_ker_fixes_ball G u v r g₂.2 w hw_r).symm
  · by_cases hw_r1 : w ∈ bfsBall G u v (r + 1)
    · have hw_sh : w ∈ bfsShell G u v r := Finset.mem_sdiff.mpr ⟨hw_r1, hw_r⟩
      let S : {S : Finset (Fin n) // S.Nonempty} :=
        ⟨parentNbrs G u v r w, parentNbrs_nonempty_of_mem_shell G u v r hw_sh⟩
      have hw_tc : w ∈ twinClass G u v r S.1 := Finset.mem_filter.mpr ⟨hw_sh, rfl⟩
      have hS := congrFun heq S
      have hpt := congrArg (fun p : Equiv.Perm {x // x ∈ twinClass G u v r S.1} => (p ⟨w, hw_tc⟩).1) hS
      exact hpt
    · exact (g₁.1.2.2.2.1 w hw_r1).trans (g₂.1.2.2.2.1 w hw_r1).symm

/-- For every `d ≥ 3` and graph `G` with `HasMaxDegree G d` and `G.Adj u v`, every layer kernel
`ker (restrictLayer G u v r)` lies in `Γ_{d - 1}`. -/
theorem restrictLayer_ker_inGammaD {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : G.Adj u v) (hdeg : HasMaxDegree G d) (r : ℕ) :
    InGammaD (d - 1) (restrictLayer G u v r).ker := by
  have hfac : ∀ S : {S : Finset (Fin n) // S.Nonempty},
      InGammaD (d - 1) (Equiv.Perm {w : Fin n // w ∈ twinClass G u v r S.1}) := by
    intro S
    have hcard : Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1} ≤ d - 1 := by
      rw [Fintype.card_coe]
      exact twinClass_card_le G huv hdeg r S.2
    let e1 : {w : Fin n // w ∈ twinClass G u v r S.1} ≃
        Fin (Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1}) := Fintype.equivFin _
    let emb : Equiv.Perm {w : Fin n // w ∈ twinClass G u v r S.1} →* Equiv.Perm (Fin (d - 1)) :=
      { toFun := fun p =>
          { toFun := fun i =>
              if hi : i.val < Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1} then
                let j := e1 (p (e1.symm ⟨i.val, hi⟩))
                ⟨j.val, lt_of_lt_of_le j.isLt hcard⟩
              else i
            invFun := fun i =>
              if hi : i.val < Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1} then
                let j := e1 (p⁻¹ (e1.symm ⟨i.val, hi⟩))
                ⟨j.val, lt_of_lt_of_le j.isLt hcard⟩
              else i
            left_inv := fun i => by
              by_cases hi : i.val < Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1}
              · have hq : (e1 (p (e1.symm ⟨i.val, hi⟩))).val <
                    Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1} := (e1 _).isLt
                simp only [hi, dite_true, hq]
                apply Fin.ext
                simp [Fin.eta, Equiv.Perm.inv_def]
              · simp only [hi, dite_false]
            right_inv := fun i => by
              by_cases hi : i.val < Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1}
              · have hq : (e1 (p⁻¹ (e1.symm ⟨i.val, hi⟩))).val <
                    Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1} := (e1 _).isLt
                simp only [hi, dite_true, hq]
                apply Fin.ext
                simp [Fin.eta, Equiv.Perm.inv_def]
              · simp only [hi, dite_false] }
        map_one' := by
          apply Equiv.ext
          intro i
          by_cases hi : i.val < Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1}
          · simp only [Equiv.coe_fn_mk, hi, dite_true]
            apply Fin.ext
            simp
          · simp only [Equiv.coe_fn_mk, hi, dite_false, Equiv.Perm.one_apply]
        map_mul' := fun p q => by
          apply Equiv.ext
          intro i
          by_cases hi : i.val < Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1}
          · have hq : (e1 (q (e1.symm ⟨i.val, hi⟩))).val <
                Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1} := (e1 _).isLt
            simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, hi, dite_true, hq]
            apply Fin.ext
            simp [Fin.eta]
          · simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, hi, dite_false] }
    have hemb_inj : Function.Injective emb := by
      intro p q hpq
      apply Equiv.ext
      intro w
      let i : Fin (d - 1) := ⟨(e1 w).val, lt_of_lt_of_le (e1 w).isLt hcard⟩
      have h1 := congrArg (fun r : Equiv.Perm (Fin (d - 1)) => (r i).val) hpq
      have hi : (e1 w).val < (twinClass G u v r S.1).card := by simpa using (e1 w).isLt
      have heq : (e1 (p w)).val = (e1 (q w)).val := by
        simpa [emb, i, hi, Fin.eta] using h1
      exact e1.injective (Fin.ext heq)
    exact (inGammaD_perm (d - 1)).of_injective emb hemb_inj
  exact (InGammaD.pi hfac).of_injective (restrictLayerKerEmbed G u v r)
    (restrictLayerKerEmbed_injective G u v r)

/-- **Elementary Abelian `2`-Group Layer Kernel for Trivalent Graphs (`d ≤ 3`):**
Every element `g ∈ ker (restrictLayer G u v r)` has order dividing `2` (`g * g = 1`). -/
theorem trivalent_restrictLayer_ker_sq_eq_one {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {u v : Fin n} (huv : G.Adj u v) (hdeg : HasMaxDegree G 3) (r : ℕ)
    (g : (restrictLayer G u v r).ker) :
    g * g = 1 := by
  apply restrictLayerKerEmbed_injective G u v r
  rw [map_mul, map_one]
  funext S
  have hcard : Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1} ≤ 2 := by
    rw [Fintype.card_coe]
    exact twinClass_card_le G huv hdeg r S.2
  let p := restrictLayerKerEmbed G u v r g S
  apply Equiv.ext
  intro w
  change p (p w) = w
  by_cases hpw : p w = w
  · rw [hpw, hpw]
  · by_contra hne
    have h1 : p (p w) ≠ p w := fun h => hpw (p.injective h)
    have hsub : ({w, p w, p (p w)} : Finset {x : Fin n // x ∈ twinClass G u v r S.1}).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h1.symm]
      · simp [Ne.symm hpw, Ne.symm hne]
    have hle : ({w, p w, p (p w)} : Finset {x : Fin n // x ∈ twinClass G u v r S.1}).card ≤
        Fintype.card {x : Fin n // x ∈ twinClass G u v r S.1} := Finset.card_le_univ _
    omega

/-- **General `Δ ≤ d` Layer Tower Theorem:** For every `d ≥ 3`, every `r : ℕ`, and every graph `G`
with `HasMaxDegree G d` and `G.Adj u v`, `layerAut G u v r` lies in `Γ_{d - 1}`. -/
theorem layerAut_inGammaD {n d : ℕ} (hd : 3 ≤ d) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : G.Adj u v) (hdeg : HasMaxDegree G d) :
    ∀ r : ℕ, InGammaD (d - 1) (layerAut G u v r)
  | 0 => by
      have h2 := (inGammaD_two_iff_isTwoGroup (G := layerAut G u v 0)).mpr
        (layerAut_zero_is_two_group G u v).1
      exact h2.mono (by omega)
  | r + 1 => by
      have ih := layerAut_inGammaD hd G huv hdeg r
      have hker := restrictLayer_ker_inGammaD G huv hdeg r
      have himg : InGammaD (d - 1) (restrictLayer G u v r).range := ih.subgroup _
      have hquot : InGammaD (d - 1) (layerAut G u v (r + 1) ⧸ (restrictLayer G u v r).ker) :=
        himg.of_equiv (QuotientGroup.quotientKerEquivRange (restrictLayer G u v r))
      exact InGammaD.of_extension (restrictLayer G u v r).ker hker hquot

/-- **Luks (1982) Bounded-Valence `Γ_{d-1}` Edge-Stabilizer Theorem
(`luks82_bounded_valence_aut_edge_in_gammaD`):**
For every `d ≥ 3`, every connected graph `G : SimpleGraph (Fin n)` of maximum degree `≤ d`, and
every edge `G.Adj u v`, the edge stabilizer `edgeAut G u v` lies in `Γ_{d - 1}`. -/
theorem luks82_bounded_valence_aut_edge_in_gammaD {n d : ℕ} (hd : 3 ≤ d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {u v : Fin n}
    (hconn : G.Connected) (huv : G.Adj u v) (hdeg : HasMaxDegree G d) :
    InGammaD (d - 1) (edgeAut G u v) := by
  have h := layerAut_inGammaD hd G huv hdeg n
  rw [layerAut_eq_edgeAut_of_connected G u v hconn] at h
  exact h

/-- **Tutte–Luks (1982) Trivalent `2`-Group Edge-Stabilizer Theorem
(`luks82_trivalent_aut_edge_is_two_group`):**
For every connected graph `G : SimpleGraph (Fin n)` of maximum degree `≤ 3` and every edge
`G.Adj u v`, `edgeAut G u v` is ALWAYS a finite `2`-group (`∃ k, Nat.card (edgeAut G u v) = 2 ^ k`). -/
theorem luks82_trivalent_aut_edge_is_two_group {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {u v : Fin n} (hconn : G.Connected) (huv : G.Adj u v)
    (hdeg : HasMaxDegree G 3) :
    IsPGroup 2 (edgeAut G u v) ∧ ∃ k : ℕ, Nat.card (edgeAut G u v) = 2 ^ k := by
  have hG2 : InGammaD 2 (edgeAut G u v) :=
    luks82_bounded_valence_aut_edge_in_gammaD (d := 3) le_rfl G hconn huv hdeg
  have h2 : IsPGroup 2 (edgeAut G u v) := (inGammaD_two_iff_isTwoGroup (G := edgeAut G u v)).mp hG2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨h2, (IsPGroup.iff_card (p := 2)).mp h2⟩

/-! ## Section 3: Two-Stage Layer-Extension Reduction to `ColorIso` (`G_r → G_{r+1/2} → G_{r+1}`) -/

/-- The intermediate bipartite layer automorphism group `Aut_e(G_{r + 1/2})`: permutations fixing
outside `bfsBall G u v (r + 1)`, stabilizing `{u, v}`, `bfsBall G u v r`, and `bfsBall G u v (r + 1)`,
and preserving all edges inside `bfsBall G u v r` AND all cross-edges between `bfsBall G u v r`
and `bfsShell G u v r` (without yet restricting intra-shell edges). -/
def bipartiteLayerAut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (r : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g |
    ((g u = u ∧ g v = v) ∨ (g u = v ∧ g v = u)) ∧
    (∀ a ∈ bfsBall G u v r, g a ∈ bfsBall G u v r) ∧
    (∀ a ∈ bfsBall G u v (r + 1), g a ∈ bfsBall G u v (r + 1)) ∧
    (∀ a ∉ bfsBall G u v (r + 1), g a = a) ∧
    (∀ a ∈ bfsBall G u v r, ∀ b ∈ bfsBall G u v (r + 1), G.Adj (g a) (g b) ↔ G.Adj a b)}
  mul_mem' := fun {x y} hx hy => by
    refine ⟨?_, fun a ha => hx.2.1 (y a) (hy.2.1 a ha),
      fun a ha => hx.2.2.1 (y a) (hy.2.2.1 a ha),
      fun a ha => by rw [Equiv.Perm.mul_apply, hy.2.2.2.1 a ha, hx.2.2.2.1 a ha],
      fun a ha b hb => by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          hx.2.2.2.2 (y a) (hy.2.1 a ha) (y b) (hy.2.2.1 b hb), hy.2.2.2.2 a ha b hb]⟩
    rcases hx.1 with ⟨hxu, hxv⟩ | ⟨hxu, hxv⟩ <;> rcases hy.1 with ⟨hyu, hyv⟩ | ⟨hyu, hyv⟩
    · left; simp [Equiv.Perm.mul_apply, hyu, hyv, hxu, hxv]
    · right; simp [Equiv.Perm.mul_apply, hyu, hyv, hxu, hxv]
    · right; simp [Equiv.Perm.mul_apply, hyu, hyv, hxu, hxv]
    · left; simp [Equiv.Perm.mul_apply, hyu, hyv, hxu, hxv]
  one_mem' := ⟨Or.inl ⟨rfl, rfl⟩, fun _ h => h, fun _ h => h, fun _ _ => rfl,
    fun _ _ _ _ => Iff.rfl⟩
  inv_mem' := fun {x} hx => by
    have hinv_out : ∀ a ∉ bfsBall G u v (r + 1), x⁻¹ a = a := fun a ha => by
      calc
        x⁻¹ a = x⁻¹ (x a) := by rw [hx.2.2.2.1 a ha]
        _ = a := x.symm_apply_apply a
    have hinv_r1 : ∀ a ∈ bfsBall G u v (r + 1), x⁻¹ a ∈ bfsBall G u v (r + 1) := by
      intro a ha
      by_contra hnot
      have heq : x (x⁻¹ a) = x⁻¹ a := hx.2.2.2.1 (x⁻¹ a) hnot
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at heq
      exact hnot (heq ▸ ha)
    have hinv_r : ∀ a ∈ bfsBall G u v r, x⁻¹ a ∈ bfsBall G u v r := by
      intro a ha
      have hcard : ((bfsBall G u v r).image x).card = (bfsBall G u v r).card :=
        Finset.card_image_of_injective _ x.injective
      have hsub : (bfsBall G u v r).image x ⊆ bfsBall G u v r := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        exact hx.2.1 z hz
      have heq : (bfsBall G u v r).image x = bfsBall G u v r :=
        Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      rw [← heq] at ha
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp ha
      rw [← hzx, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      exact hz
    refine ⟨?_, hinv_r, hinv_r1, hinv_out, fun a ha b hb => ?_⟩
    · rcases hx.1 with ⟨hxu, hxv⟩ | ⟨hxu, hxv⟩
      · left
        exact ⟨by calc x⁻¹ u = x⁻¹ (x u) := by rw [hxu]
                      _ = u := x.symm_apply_apply u,
          by calc x⁻¹ v = x⁻¹ (x v) := by rw [hxv]
                  _ = v := x.symm_apply_apply v⟩
      · right
        exact ⟨by calc x⁻¹ u = x⁻¹ (x v) := by rw [hxv]
                      _ = v := x.symm_apply_apply v,
          by calc x⁻¹ v = x⁻¹ (x u) := by rw [hxu]
                  _ = u := x.symm_apply_apply u⟩
    · have h := hx.2.2.2.2 (x⁻¹ a) (hinv_r a ha) (x⁻¹ b) (hinv_r1 b hb)
      simpa [Equiv.Perm.inv_def] using h.symm

/-- `bipartiteLayerAut G u v r` also restricts into `layerAut G u v r` and lies in `Γ_{d - 1}`
(hence is a `2`-group when `d ≤ 3`). -/
def restrictBipartiteLayer {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (r : ℕ) :
    bipartiteLayerAut G u v r →* layerAut G u v r where
  toFun := fun g =>
    let hS : ∀ a ∈ bfsBall G u v r, g.1 a ∈ bfsBall G u v r := g.2.2.1
    let hSinv : ∀ a ∈ bfsBall G u v r, g.1⁻¹ a ∈ bfsBall G u v r :=
      ((bipartiteLayerAut G u v r).inv_mem g.2).2.1
    ⟨restrictPermToFinset (bfsBall G u v r) g.1 hS hSinv, by
      have hu : u ∈ bfsBall G u v r := (endpoints_mem_bfsBall G u v r).1
      have hv : v ∈ bfsBall G u v r := (endpoints_mem_bfsBall G u v r).2
      refine ⟨?_, fun a ha => by simp [restrictPermToFinset, ha, hS a ha],
        fun a ha => by simp [restrictPermToFinset, ha], fun a ha b hb => ?_⟩
      · rcases g.2.1 with ⟨hgu, hgv⟩ | ⟨hgu, hgv⟩
        · left; simp [restrictPermToFinset, hu, hv, hgu, hgv]
        · right; simp [restrictPermToFinset, hu, hv, hgu, hgv]
      · simp only [restrictPermToFinset, Equiv.coe_fn_mk, ha, hb, ite_true]
        exact g.2.2.2.2.2 a ha b (bfsBall_subset_succ G u v r hb)⟩
  map_one' := by
    apply Subtype.ext; apply Equiv.ext; intro a
    by_cases ha : a ∈ bfsBall G u v r <;> simp [restrictPermToFinset]
  map_mul' := fun g₁ g₂ => by
    apply Subtype.ext; apply Equiv.ext; intro a
    by_cases ha : a ∈ bfsBall G u v r
    · have ha₂ : g₂.1 a ∈ bfsBall G u v r := g₂.2.2.1 a ha
      simp [restrictPermToFinset, Equiv.Perm.mul_apply, ha, ha₂]
    · simp [restrictPermToFinset, ha]

/-- `bipartiteLayerAut G u v r` lies in `Γ_{d - 1}` for every `d ≥ 3` and max-degree-`d` graph `G`. -/
theorem bipartiteLayerAut_inGammaD {n d : ℕ} (hd : 3 ≤ d) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {u v : Fin n} (huv : G.Adj u v) (hdeg : HasMaxDegree G d) (r : ℕ) :
    InGammaD (d - 1) (bipartiteLayerAut G u v r) := by
  have hker_fixes : ∀ g : (restrictBipartiteLayer G u v r).ker,
      ∀ a ∈ bfsBall G u v r, g.1.1 a = a := by
    intro g a ha
    have h1 : restrictBipartiteLayer G u v r g.1 = 1 := MonoidHom.mem_ker.mp g.2
    have h2 := congrArg (fun p : layerAut G u v r => p.1 a) h1
    simpa [restrictBipartiteLayer, restrictPermToFinset, ha] using h2
  have hker_tc : ∀ g : (restrictBipartiteLayer G u v r).ker, ∀ S : Finset (Fin n),
      ∀ w ∈ twinClass G u v r S, g.1.1 w ∈ twinClass G u v r S := by
    intro g S w hw
    obtain ⟨hw_sh, hw_par⟩ := Finset.mem_filter.mp hw
    obtain ⟨hw_r1, hw_not_r⟩ := Finset.mem_sdiff.mp hw_sh
    have hgw_r1 : g.1.1 w ∈ bfsBall G u v (r + 1) := g.1.2.2.2.1 w hw_r1
    have hgw_not_r : g.1.1 w ∉ bfsBall G u v r := by
      intro hmem
      have hfix := hker_fixes g (g.1.1 w) hmem
      exact hw_not_r (g.1.1.injective hfix ▸ hmem)
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hgw_r1, hgw_not_r⟩, ?_⟩
    rw [← hw_par]
    ext p
    simp only [parentNbrs, Finset.mem_inter, G.mem_neighborFinset]
    constructor
    · rintro ⟨hadj, hp_r⟩
      refine ⟨?_, hp_r⟩
      have hgp : g.1.1 p = p := hker_fixes g p hp_r
      have h1 : G.Adj (g.1.1 p) (g.1.1 w) := by rw [hgp]; exact hadj.symm
      exact ((g.1.2.2.2.2.2 p hp_r w hw_r1).mp h1).symm
    · rintro ⟨hadj, hp_r⟩
      refine ⟨?_, hp_r⟩
      have hgp : g.1.1 p = p := hker_fixes g p hp_r
      have h1 : G.Adj (g.1.1 p) (g.1.1 w) := (g.1.2.2.2.2.2 p hp_r w hw_r1).mpr hadj.symm
      rw [hgp] at h1
      exact h1.symm
  let embProd : (restrictBipartiteLayer G u v r).ker →*
      ∀ S : {S : Finset (Fin n) // S.Nonempty},
        Equiv.Perm {w : Fin n // w ∈ twinClass G u v r S.1} := {
    toFun := fun g S =>
      { toFun := fun w => ⟨g.1.1 w.1, hker_tc g S.1 w.1 w.2⟩
        invFun := fun w => ⟨g.1.1⁻¹ w.1, hker_tc g⁻¹ S.1 w.1 w.2⟩
        left_inv := fun w => Subtype.ext (g.1.1.symm_apply_apply w.1)
        right_inv := fun w => Subtype.ext (g.1.1.apply_symm_apply w.1) }
    map_one' := by funext S; exact Equiv.ext fun _ => rfl
    map_mul' := fun _ _ => by funext S; exact Equiv.ext fun _ => rfl
  }
  have hemb_inj : Function.Injective embProd := by
    intro g₁ g₂ heq
    apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro w
    by_cases hw_r : w ∈ bfsBall G u v r
    · exact (hker_fixes g₁ w hw_r).trans (hker_fixes g₂ w hw_r).symm
    · by_cases hw_r1 : w ∈ bfsBall G u v (r + 1)
      · have hw_sh : w ∈ bfsShell G u v r := Finset.mem_sdiff.mpr ⟨hw_r1, hw_r⟩
        let S : {S : Finset (Fin n) // S.Nonempty} :=
          ⟨parentNbrs G u v r w, parentNbrs_nonempty_of_mem_shell G u v r hw_sh⟩
        have hw_tc : w ∈ twinClass G u v r S.1 := Finset.mem_filter.mpr ⟨hw_sh, rfl⟩
        exact congrArg (fun p : Equiv.Perm {x // x ∈ twinClass G u v r S.1} => (p ⟨w, hw_tc⟩).1)
          (congrFun heq S)
      · exact (g₁.1.2.2.2.2.1 w hw_r1).trans (g₂.1.2.2.2.2.1 w hw_r1).symm
  have hfac : ∀ S : {S : Finset (Fin n) // S.Nonempty},
      InGammaD (d - 1) (Equiv.Perm {w : Fin n // w ∈ twinClass G u v r S.1}) := by
    intro S
    have hcard : Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1} ≤ d - 1 := by
      rw [Fintype.card_coe]; exact twinClass_card_le G huv hdeg r S.2
    let e1 : {w : Fin n // w ∈ twinClass G u v r S.1} ≃
        Fin (Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1}) := Fintype.equivFin _
    let emb : Equiv.Perm {w : Fin n // w ∈ twinClass G u v r S.1} →* Equiv.Perm (Fin (d - 1)) := {
      toFun := fun p =>
        { toFun := fun i =>
            if hi : i.val < Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1} then
              ⟨(e1 (p (e1.symm ⟨i.val, hi⟩))).val, lt_of_lt_of_le (e1 _).isLt hcard⟩
            else i
          invFun := fun i =>
            if hi : i.val < Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1} then
              ⟨(e1 (p⁻¹ (e1.symm ⟨i.val, hi⟩))).val, lt_of_lt_of_le (e1 _).isLt hcard⟩
            else i
          left_inv := fun i => by
            by_cases hi : i.val < Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1}
            · have hq : (e1 (p (e1.symm ⟨i.val, hi⟩))).val <
                  Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1} := (e1 _).isLt
              simp only [hi, dite_true, hq]
              apply Fin.ext; simp [Fin.eta, Equiv.Perm.inv_def]
            · simp only [hi, dite_false]
          right_inv := fun i => by
            by_cases hi : i.val < Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1}
            · have hq : (e1 (p⁻¹ (e1.symm ⟨i.val, hi⟩))).val <
                  Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1} := (e1 _).isLt
              simp only [hi, dite_true, hq]
              apply Fin.ext; simp [Fin.eta, Equiv.Perm.inv_def]
            · simp only [hi, dite_false] }
      map_one' := by
        apply Equiv.ext; intro i
        by_cases hi : i.val < Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1}
        · simp only [Equiv.coe_fn_mk, hi, dite_true]; apply Fin.ext; simp
        · simp only [Equiv.coe_fn_mk, hi, dite_false, Equiv.Perm.one_apply]
      map_mul' := fun p q => by
        apply Equiv.ext; intro i
        by_cases hi : i.val < Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1}
        · have hq : (e1 (q (e1.symm ⟨i.val, hi⟩))).val <
              Fintype.card {w : Fin n // w ∈ twinClass G u v r S.1} := (e1 _).isLt
          simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, hi, dite_true, hq]
          apply Fin.ext; simp [Fin.eta]
        · simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, hi, dite_false]
    }
    have hemb_inj' : Function.Injective emb := by
      intro p q hpq; apply Equiv.ext; intro w
      let i : Fin (d - 1) := ⟨(e1 w).val, lt_of_lt_of_le (e1 w).isLt hcard⟩
      have hi : (e1 w).val < (twinClass G u v r S.1).card := by simpa using (e1 w).isLt
      have h1 := congrArg (fun r : Equiv.Perm (Fin (d - 1)) => (r i).val) hpq
      have heq : (e1 (p w)).val = (e1 (q w)).val := by simpa [emb, i, hi, Fin.eta] using h1
      exact e1.injective (Fin.ext heq)
    exact (inGammaD_perm (d - 1)).of_injective emb hemb_inj'
  have hker := (InGammaD.pi hfac).of_injective embProd hemb_inj
  have himg : InGammaD (d - 1) (restrictBipartiteLayer G u v r).range :=
    (layerAut_inGammaD hd G huv hdeg r).subgroup _
  have hquot : InGammaD (d - 1)
      (bipartiteLayerAut G u v r ⧸ (restrictBipartiteLayer G u v r).ker) :=
    himg.of_equiv (QuotientGroup.quotientKerEquivRange (restrictBipartiteLayer G u v r))
  exact InGammaD.of_extension (restrictBipartiteLayer G u v r).ker hker hquot

/-- Diagonal action of `Equiv.Perm (Fin n)` on `d`-tuples `Fin d → Fin n` transferred to
`Equiv.Perm (Fin (n ^ d))` via a canonical bijection `eTuple : (Fin d → Fin n) ≃ Fin (n ^ d)`. -/
noncomputable def tupleActionHom (n d : ℕ) :
    Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n ^ d)) :=
  let eTuple : (Fin d → Fin n) ≃ Fin (n ^ d) :=
    Fintype.equivFinOfCardEq (by simp)
  { toFun := fun g =>
      Equiv.permCongr eTuple
        { toFun := fun t j => g (t j)
          invFun := fun t j => g⁻¹ (t j)
          left_inv := fun t => funext fun j => g.symm_apply_apply (t j)
          right_inv := fun t => funext fun j => g.apply_symm_apply (t j) }
    map_one' := by
      apply Equiv.ext; intro i; simp [Equiv.permCongr_apply]
    map_mul' := fun g₁ g₂ => by
      apply Equiv.ext; intro i; simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply] }

/-- Stage-A parent-multiplicity coloring `χ_r : Fin (n ^ d) → ℕ`: maps each `d`-tuple `t` to the
size of the twin class in `bfsShell G u v r` whose parent set equals `Finset.univ.image t`. -/
noncomputable def stageAColoring {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (r d : ℕ) : Fin (n ^ d) → ℕ :=
  let eTuple : (Fin d → Fin n) ≃ Fin (n ^ d) :=
    Fintype.equivFinOfCardEq (by simp)
  fun idx => (twinClass G u v r (Finset.univ.image (eTuple.symm idx))).card

/-- **Stage-A Layer Extension Equivalence (`stageA_bipartite_extension_iff_colorAut`):**
For `d ≥ 1` and `HasMaxDegree G d`, an element `g ∈ layerAut G u v r` lies in the image of
`restrictBipartiteLayer G u v r` (i.e. extends to `G_{r + 1/2}`) **if and only if**
`tupleActionHom n d g` lies in `colorAut` of `stageAColoring G u v r d` on `Fin (n ^ d)`. -/
theorem stageA_bipartite_extension_iff_colorAut {n d : ℕ} (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {u v : Fin n}
    (hdeg : HasMaxDegree G d) (r : ℕ) (g : layerAut G u v r) :
    (∃ g' : bipartiteLayerAut G u v r, restrictBipartiteLayer G u v r g' = g) ↔
      tupleActionHom n d g.1 ∈
        colorAut ((layerAut G u v r).map (tupleActionHom n d)) Finset.univ
          (isDomainInvariant_univ _) (stageAColoring G u v r d) := by
  let eTuple : (Fin d → Fin n) ≃ Fin (n ^ d) := Fintype.equivFinOfCardEq (by simp)
  have hcol_iff :
      (tupleActionHom n d g.1 ∈
        colorAut ((layerAut G u v r).map (tupleActionHom n d)) Finset.univ
          (isDomainInvariant_univ _) (stageAColoring G u v r d)) ↔
      ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ d →
        (twinClass G u v r (S.image g.1)).card = (twinClass G u v r S).card := by
    simp only [mem_colorAut_iff, Finset.mem_univ, forall_true_left]
    constructor
    · intro ⟨_, hcol⟩ S hS1 hSd
      -- Express nonempty `S` of card `≤ d` as `Finset.univ.image t` for a `d`-tuple `t`.
      obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      let eS : Fin S.card ≃ {x : Fin n // x ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let t : Fin d → Fin n := fun j =>
        if hj : j.val < S.card then (eS ⟨j.val, hj⟩).1 else s₀
      have himg_t : Finset.univ.image t = S := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩
          dsimp only [t]
          split_ifs with hj
          · exact (eS ⟨j.val, hj⟩).2
          · exact hs₀
        · intro hx
          let k : Fin S.card := eS.symm ⟨x, hx⟩
          refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hSd⟩, ?_⟩
          dsimp only [t]
          simp [k.isLt, k]
      have himg_gt : Finset.univ.image (fun j => g.1 (t j)) = S.image g.1 := by
        rw [← himg_t]
        ext y
        simp [Finset.mem_image]
      have h := hcol (eTuple t)
      have hact : eTuple.symm (tupleActionHom n d g.1 (eTuple t)) = fun j => g.1 (t j) := by
        simp [tupleActionHom, eTuple, Equiv.permCongr_apply]
      simpa [stageAColoring, eTuple, hact, himg_t, himg_gt] using h
    · intro hcard
      refine ⟨Subgroup.mem_map_of_mem (tupleActionHom n d) g.2, fun idx => ?_⟩
      let t := eTuple.symm idx
      let S := Finset.univ.image t
      have hS1 : 1 ≤ S.card :=
        Finset.card_pos.mpr ⟨t ⟨0, hd⟩, Finset.mem_image_of_mem t (Finset.mem_univ _)⟩
      have hSd : S.card ≤ d := by
        calc
          S.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
          _ = d := by simp
      have hact : eTuple.symm (tupleActionHom n d g.1 idx) = fun j => g.1 (t j) := by
        simp [tupleActionHom, eTuple, t, Equiv.permCongr_apply]
      have himg_gt : Finset.univ.image (fun j => g.1 (t j)) = S.image g.1 := by
        ext y; simp [S, Finset.mem_image]
      simpa [stageAColoring, eTuple, t, hact, himg_gt] using hcard S hS1 hSd
  rw [hcol_iff]
  constructor
  · rintro ⟨g', hg'⟩ S _ _
    have hg'_ball : ∀ a ∈ bfsBall G u v r, g'.1 a = g.1 a := by
      intro a ha
      have h1 := congrArg (fun p : layerAut G u v r => p.1 a) hg'
      simpa [restrictBipartiteLayer, restrictPermToFinset, ha] using h1
    have hbij : (twinClass G u v r S).image g'.1 = twinClass G u v r (S.image g.1) := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨hw_sh, hw_par⟩ := Finset.mem_filter.mp hw
        obtain ⟨hw_r1, hw_not_r⟩ := Finset.mem_sdiff.mp hw_sh
        have hgw_r1 : g'.1 w ∈ bfsBall G u v (r + 1) := g'.2.2.2.1 w hw_r1
        have hgw_not_r : g'.1 w ∉ bfsBall G u v r := by
          intro hmem
          have hinv := ((bipartiteLayerAut G u v r).inv_mem g'.2).2.1 (g'.1 w) hmem
          rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hinv
          exact hw_not_r hinv
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hgw_r1, hgw_not_r⟩, ?_⟩
        rw [← hw_par]
        ext q
        simp only [parentNbrs, Finset.mem_inter, G.mem_neighborFinset, Finset.mem_image]
        constructor
        · rintro ⟨hadj, hq_r⟩
          have hinv_r : g'.1⁻¹ q ∈ bfsBall G u v r :=
            ((bipartiteLayerAut G u v r).inv_mem g'.2).2.1 q hq_r
          refine ⟨g'.1⁻¹ q, ⟨?_, hinv_r⟩, ?_⟩
          · have h1 : G.Adj (g'.1 (g'.1⁻¹ q)) (g'.1 w) := by
              simpa [Equiv.Perm.inv_def] using hadj.symm
            exact ((g'.2.2.2.2.2 (g'.1⁻¹ q) hinv_r w hw_r1).mp h1).symm
          · rw [← hg'_ball (g'.1⁻¹ q) hinv_r, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        · rintro ⟨p, ⟨hwp, hp_r⟩, rfl⟩
          refine ⟨?_, g.2.2.1 p hp_r⟩
          rw [← hg'_ball p hp_r]
          exact ((g'.2.2.2.2.2 p hp_r w hw_r1).mpr hwp.symm).symm
      · intro hy
        obtain ⟨hy_sh, hy_par⟩ := Finset.mem_filter.mp hy
        obtain ⟨hy_r1, hy_not_r⟩ := Finset.mem_sdiff.mp hy_sh
        let w := g'.1⁻¹ y
        have hw_r1 : w ∈ bfsBall G u v (r + 1) :=
          ((bipartiteLayerAut G u v r).inv_mem g'.2).2.2.1 y hy_r1
        have hw_not_r : w ∉ bfsBall G u v r := by
          intro hmem
          have h1 := g'.2.2.1 w hmem
          have hgw : g'.1 w = y := g'.1.apply_symm_apply y
          exact hy_not_r (hgw ▸ h1)
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw_r1, hw_not_r⟩, ?_⟩,
          g'.1.apply_symm_apply y⟩
        ext p
        constructor
        · intro hp
          obtain ⟨hwp, hp_r⟩ := Finset.mem_inter.mp hp
          have hgp : g.1 p ∈ parentNbrs G u v r y := by
            refine Finset.mem_inter.mpr ⟨?_, g.2.2.1 p hp_r⟩
            rw [G.mem_neighborFinset, ← hg'_ball p hp_r, ← g'.1.apply_symm_apply y]
            exact ((g'.2.2.2.2.2 p hp_r w hw_r1).mpr ((G.mem_neighborFinset w p).mp hwp).symm).symm
          rw [hy_par] at hgp
          obtain ⟨q, hqS, hqp⟩ := Finset.mem_image.mp hgp
          exact (g.1.injective hqp) ▸ hqS
        · intro hpS
          have hgp : g.1 p ∈ parentNbrs G u v r y := by
            rw [hy_par]; exact Finset.mem_image_of_mem g.1 hpS
          obtain ⟨hygp, hgp_r⟩ := Finset.mem_inter.mp hgp
          have hp_r : p ∈ bfsBall G u v r := by
            have hinv := ((layerAut G u v r).inv_mem g.2).2.1 (g.1 p) hgp_r
            simpa [Equiv.Perm.inv_def] using hinv
          refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w p).mpr ?_, hp_r⟩
          have h1 : G.Adj (g'.1 p) (g'.1 w) := by
            rw [hg'_ball p hp_r, show g'.1 w = y from g'.1.apply_symm_apply y]
            exact ((G.mem_neighborFinset y (g.1 p)).mp hygp).symm
          exact ((g'.2.2.2.2.2 p hp_r w hw_r1).mp h1).symm
    rw [← hbij, Finset.card_image_of_injective _ g'.1.injective]
  · intro hcard
    -- For every nonempty `S ⊆ bfsBall G u v r` of size `≤ d`, choose a bijection
    -- `twinClass G u v r S ≃ twinClass G u v r (S.image g.1)` and glue with `g.1` on `bfsBall r`!
    have hcard_all : ∀ S : Finset (Fin n),
        (twinClass G u v r (S.image g.1)).card = (twinClass G u v r S).card := by
      intro S
      by_cases hS1 : 1 ≤ S.card ∧ S.card ≤ d
      · exact hcard S hS1.1 hS1.2
      · have hemp1 : twinClass G u v r S = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          obtain ⟨hw_sh, hw_par⟩ := Finset.mem_filter.mp hw
          have h1 : 1 ≤ S.card := by
            rw [← hw_par]
            exact Finset.card_pos.mpr (parentNbrs_nonempty_of_mem_shell G u v r hw_sh)
          have h2 : S.card ≤ d := by
            rw [← hw_par]
            exact le_trans (Finset.card_le_card Finset.inter_subset_left) (hdeg w)
          exact hS1 ⟨h1, h2⟩
        have hemp2 : twinClass G u v r (S.image g.1) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          obtain ⟨hw_sh, hw_par⟩ := Finset.mem_filter.mp hw
          have h1 : 1 ≤ S.card := by
            have hne : (S.image g.1).Nonempty := by
              rw [← hw_par]; exact parentNbrs_nonempty_of_mem_shell G u v r hw_sh
            rw [← Finset.card_image_of_injective S g.1.injective]
            exact Finset.card_pos.mpr hne
          have h2 : S.card ≤ d := by
            rw [← Finset.card_image_of_injective S g.1.injective, ← hw_par]
            exact le_trans (Finset.card_le_card Finset.inter_subset_left) (hdeg w)
          exact hS1 ⟨h1, h2⟩
        rw [hemp1, hemp2]
    let bijS : ∀ S : Finset (Fin n),
        {w : Fin n // w ∈ twinClass G u v r S} ≃
          {w : Fin n // w ∈ twinClass G u v r (S.image g.1)} := fun S =>
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_all S])
    let toF : Fin n → Fin n := fun x =>
      if hx : x ∈ bfsShell G u v r then
        (bijS (parentNbrs G u v r x) ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩).1
      else g.1 x
    let invF : Fin n → Fin n := fun y =>
      if hy : y ∈ bfsShell G u v r then
        let S := (parentNbrs G u v r y).image (g.1⁻¹ : Equiv.Perm (Fin n))
        have himg : S.image g.1 = parentNbrs G u v r y := by
          ext z
          simp only [S, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa [Equiv.Perm.inv_def] using ha
          · intro hz; exact ⟨g.1⁻¹ z, ⟨z, hz, rfl⟩, by simp [Equiv.Perm.inv_def]⟩
        ((bijS S).symm ⟨y, Finset.mem_filter.mpr ⟨hy, himg.symm⟩⟩).1
      else g.1⁻¹ y
    have htoF_shell : ∀ x (hx : x ∈ bfsShell G u v r),
        toF x ∈ bfsShell G u v r ∧
        parentNbrs G u v r (toF x) = (parentNbrs G u v r x).image g.1 := by
      intro x hx
      have hmem := (bijS (parentNbrs G u v r x) ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩).2
      have := Finset.mem_filter.mp hmem
      simpa [toF, hx] using this
    have hinvF_shell : ∀ y (hy : y ∈ bfsShell G u v r),
        invF y ∈ bfsShell G u v r ∧
        parentNbrs G u v r (invF y) = (parentNbrs G u v r y).image (g.1⁻¹ : Equiv.Perm (Fin n)) := by
      intro y hy
      dsimp only [invF]
      simp only [hy, dite_true]
      exact Finset.mem_filter.mp ((bijS _).symm _).2
    have hleft : ∀ x : Fin n, invF (toF x) = x := by
      intro x
      by_cases hx : x ∈ bfsShell G u v r
      · obtain ⟨hy_sh, hy_par⟩ := htoF_shell x hx
        have hS_eq : (parentNbrs G u v r (toF x)).image (g.1⁻¹ : Equiv.Perm (Fin n)) =
            parentNbrs G u v r x := by
          rw [hy_par]
          ext z; simp only [Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa [Equiv.Perm.inv_def] using ha
          · intro hz; exact ⟨g.1 z, ⟨z, hz, rfl⟩, g.1.symm_apply_apply z⟩
        dsimp only [invF]
        simp only [hy_sh, dite_true]
        generalize_proofs hpf
        have hcast : ∀ (S₁ S₂ : Finset (Fin n)) (hEq : S₁ = S₂)
            (y : Fin n) (hy₁ : y ∈ twinClass G u v r (S₁.image g.1))
            (hy₂ : y ∈ twinClass G u v r (S₂.image g.1)),
            ((bijS S₁).symm ⟨y, hy₁⟩).1 = ((bijS S₂).symm ⟨y, hy₂⟩).1 := by
          rintro S₁ _ rfl y hy₁ hy₂; rfl
        have h2 := hcast ((parentNbrs G u v r (toF x)).image (g.1⁻¹ : Equiv.Perm (Fin n)))
          (parentNbrs G u v r x) hS_eq
          (toF x) hpf
          (Finset.mem_filter.mpr ⟨hy_sh, hy_par⟩)
        rw [h2]
        have hto : (⟨toF x, Finset.mem_filter.mpr ⟨hy_sh, hy_par⟩⟩ :
            {w // w ∈ twinClass G u v r ((parentNbrs G u v r x).image g.1)}) =
            bijS (parentNbrs G u v r x) ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩ := by
          apply Subtype.ext; simp [toF, hx]
        rw [hto, Equiv.symm_apply_apply]
      · have hgx_not_sh : g.1 x ∉ bfsShell G u v r := by
          intro hsh
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hsh
          by_cases hx_r : x ∈ bfsBall G u v r
          · exact h2 (g.2.2.1 x hx_r)
          · have hgx_eq : g.1 x = x := g.2.2.2.1 x hx_r
            exact hx (Finset.mem_sdiff.mpr ⟨hgx_eq ▸ h1, hx_r⟩)
        simp only [toF, hx, dite_false, invF, hgx_not_sh]
        exact g.1.symm_apply_apply x
    have hright : ∀ y : Fin n, toF (invF y) = y := by
      intro y
      by_cases hy : y ∈ bfsShell G u v r
      · obtain ⟨hx_sh, hx_par⟩ := hinvF_shell y hy
        have hS_eq : parentNbrs G u v r (invF y) =
            (parentNbrs G u v r y).image (g.1⁻¹ : Equiv.Perm (Fin n)) := hx_par
        dsimp only [toF]
        simp only [hx_sh, dite_true]
        have hcast : ∀ (S₁ S₂ : Finset (Fin n)) (hEq : S₁ = S₂)
            (x : Fin n) (hx₁ : x ∈ twinClass G u v r S₁) (hx₂ : x ∈ twinClass G u v r S₂),
            (bijS S₁ ⟨x, hx₁⟩).1 = (bijS S₂ ⟨x, hx₂⟩).1 := by
          rintro S₁ _ rfl x hx₁ hx₂; rfl
        have h2 := hcast (parentNbrs G u v r (invF y))
          ((parentNbrs G u v r y).image (g.1⁻¹ : Equiv.Perm (Fin n))) hS_eq
          (invF y) (Finset.mem_filter.mpr ⟨hx_sh, rfl⟩)
          (Finset.mem_filter.mpr ⟨hx_sh, hx_par⟩)
        rw [h2]
        have hinv_eq : (⟨invF y, Finset.mem_filter.mpr ⟨hx_sh, hx_par⟩⟩ :
            {w // w ∈ twinClass G u v r ((parentNbrs G u v r y).image (g.1⁻¹ : Equiv.Perm (Fin n)))}) =
            (bijS ((parentNbrs G u v r y).image (g.1⁻¹ : Equiv.Perm (Fin n)))).symm
              ⟨y, Finset.mem_filter.mpr ⟨hy, by
                ext z; simp only [Finset.mem_image]
                constructor
                · intro hz; exact ⟨g.1⁻¹ z, ⟨z, hz, rfl⟩, by simp [Equiv.Perm.inv_def]⟩
                · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa [Equiv.Perm.inv_def] using ha⟩⟩ := by
          apply Subtype.ext; simp [invF, hy]
        rw [hinv_eq, Equiv.apply_symm_apply]
      · have hgy_not_sh : g.1⁻¹ y ∉ bfsShell G u v r := by
          intro hsh
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hsh
          by_cases hy_r : y ∈ bfsBall G u v r
          · exact h2 (((layerAut G u v r).inv_mem g.2).2.1 y hy_r)
          · have hgy_eq : g.1⁻¹ y = y := ((layerAut G u v r).inv_mem g.2).2.2.1 y hy_r
            exact hy (Finset.mem_sdiff.mpr ⟨hgy_eq ▸ h1, hy_r⟩)
        simp only [invF, hy, dite_false, toF, hgy_not_sh]
        exact g.1.apply_symm_apply y
    let g'perm : Equiv.Perm (Fin n) := ⟨toF, invF, hleft, hright⟩
    have hg'_on_ball : ∀ a ∈ bfsBall G u v r, g'perm a = g.1 a := by
      intro a ha
      have hnot : a ∉ bfsShell G u v r := fun h => (Finset.mem_sdiff.mp h).2 ha
      simp [g'perm, toF, hnot]
    have hg'_mem : g'perm ∈ bipartiteLayerAut G u v r := by
      have hu : u ∈ bfsBall G u v r := (endpoints_mem_bfsBall G u v r).1
      have hv : v ∈ bfsBall G u v r := (endpoints_mem_bfsBall G u v r).2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rcases g.2.1 with ⟨hgu, hgv⟩ | ⟨hgu, hgv⟩
        · left; rw [hg'_on_ball u hu, hg'_on_ball v hv]; exact ⟨hgu, hgv⟩
        · right; rw [hg'_on_ball u hu, hg'_on_ball v hv]; exact ⟨hgu, hgv⟩
      · intro a ha; rw [hg'_on_ball a ha]; exact g.2.2.1 a ha
      · intro a ha
        by_cases ha_r : a ∈ bfsBall G u v r
        · rw [hg'_on_ball a ha_r]; exact bfsBall_subset_succ G u v r (g.2.2.1 a ha_r)
        · have ha_sh : a ∈ bfsShell G u v r := Finset.mem_sdiff.mpr ⟨ha, ha_r⟩
          exact (Finset.mem_sdiff.mp (htoF_shell a ha_sh).1).1
      · intro a ha
        have ha_r : a ∉ bfsBall G u v r := fun h => ha (bfsBall_subset_succ G u v r h)
        have ha_sh : a ∉ bfsShell G u v r := fun h => ha (Finset.mem_sdiff.mp h).1
        simp [g'perm, toF, ha_sh, g.2.2.2.1 a ha_r]
      · intro a ha b hb
        rw [hg'_on_ball a ha]
        by_cases hb_r : b ∈ bfsBall G u v r
        · rw [hg'_on_ball b hb_r]
          exact g.2.2.2.2 a ha b hb_r
        · have hb_sh : b ∈ bfsShell G u v r := Finset.mem_sdiff.mpr ⟨hb, hb_r⟩
          have hpar := (htoF_shell b hb_sh).2
          have hga_r : g.1 a ∈ bfsBall G u v r := g.2.2.1 a ha
          have h1 : G.Adj (g.1 a) (g'perm b) ↔ g.1 a ∈ parentNbrs G u v r (toF b) := by
            simp [g'perm, parentNbrs, hga_r, G.mem_neighborFinset, SimpleGraph.adj_comm]
          have h2 : G.Adj a b ↔ a ∈ parentNbrs G u v r b := by
            simp [parentNbrs, ha, G.mem_neighborFinset, SimpleGraph.adj_comm]
          rw [h1, h2, hpar]
          exact ⟨fun h => by
              obtain ⟨x, hx, hxq⟩ := Finset.mem_image.mp h
              exact (g.1.injective hxq) ▸ hx,
            fun h => Finset.mem_image_of_mem g.1 h⟩
    refine ⟨⟨g'perm, hg'_mem⟩, ?_⟩
    apply Subtype.ext
    apply Equiv.ext
    intro a
    by_cases ha : a ∈ bfsBall G u v r
    · simp [restrictBipartiteLayer, restrictPermToFinset, ha, hg'_on_ball a ha]
    · simp [restrictBipartiteLayer, restrictPermToFinset, ha, g.2.2.2.1 a ha]

/-- Diagonal action of `Equiv.Perm (Fin n)` on ordered pairs `Fin n × Fin n` transferred to
`Equiv.Perm (Fin (n ^ 2))`. -/
noncomputable def pairActionHom (n : ℕ) :
    Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n ^ 2)) :=
  let ePair : (Fin n × Fin n) ≃ Fin (n ^ 2) :=
    Fintype.equivFinOfCardEq (by simp [sq])
  { toFun := fun g =>
      Equiv.permCongr ePair
        { toFun := fun p => (g p.1, g p.2)
          invFun := fun p => (g⁻¹ p.1, g⁻¹ p.2)
          left_inv := fun p => Prod.ext (g.symm_apply_apply p.1) (g.symm_apply_apply p.2)
          right_inv := fun p => Prod.ext (g.apply_symm_apply p.1) (g.apply_symm_apply p.2) }
    map_one' := by apply Equiv.ext; intro i; simp [Equiv.permCongr_apply]
    map_mul' := fun g₁ g₂ => by
      apply Equiv.ext; intro i; simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply] }

/-- Stage-B intra-shell edge coloring `η_r : Fin (n ^ 2) → Bool`: marks pairs `(w₁, w₂)` in
`bfsShell G u v r` that are adjacent in `G`. -/
noncomputable def stageBColoring {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (r : ℕ) : Fin (n ^ 2) → Bool :=
  let ePair : (Fin n × Fin n) ≃ Fin (n ^ 2) :=
    Fintype.equivFinOfCardEq (by simp [sq])
  fun idx =>
    let p := ePair.symm idx
    decide (p.1 ∈ bfsShell G u v r ∧ p.2 ∈ bfsShell G u v r ∧ G.Adj p.1 p.2)

/-- **Stage-B Layer Extension Equivalence (`stageB_layerAut_succ_iff_colorAut`):**
An element `g ∈ bipartiteLayerAut G u v r` lies in `layerAut G u v (r + 1)` **if and only if**
`pairActionHom n g` lies in `colorAut` of `stageBColoring G u v r` on `Fin (n ^ 2)`. -/
theorem stageB_layerAut_succ_iff_colorAut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (r : ℕ) {g : Equiv.Perm (Fin n)} (hg : g ∈ bipartiteLayerAut G u v r) :
    g ∈ layerAut G u v (r + 1) ↔
      pairActionHom n g ∈
        colorAut ((bipartiteLayerAut G u v r).map (pairActionHom n)) Finset.univ
          (isDomainInvariant_univ _) (stageBColoring G u v r) := by
  let ePair : (Fin n × Fin n) ≃ Fin (n ^ 2) := Fintype.equivFinOfCardEq (by simp [sq])
  have hsh_iff : ∀ w : Fin n, g w ∈ bfsShell G u v r ↔ w ∈ bfsShell G u v r := by
    intro w
    have hball_r : g w ∈ bfsBall G u v r ↔ w ∈ bfsBall G u v r := by
      constructor
      · intro h
        have hinv := ((bipartiteLayerAut G u v r).inv_mem hg).2.1 (g w) h
        simpa [Equiv.Perm.inv_def] using hinv
      · exact hg.2.1 w
    have hball_r1 : g w ∈ bfsBall G u v (r + 1) ↔ w ∈ bfsBall G u v (r + 1) := by
      constructor
      · intro h
        have hinv := ((bipartiteLayerAut G u v r).inv_mem hg).2.2.1 (g w) h
        simpa [Equiv.Perm.inv_def] using hinv
      · exact hg.2.2.1 w
    simp [bfsShell, Finset.mem_sdiff, hball_r, hball_r1]
  simp only [mem_colorAut_iff, Finset.mem_univ, forall_true_left]
  constructor
  · intro hg_next
    refine ⟨Subgroup.mem_map_of_mem (pairActionHom n) hg, fun idx => ?_⟩
    let p := ePair.symm idx
    have hact : ePair.symm (pairActionHom n g idx) = (g p.1, g p.2) := by
      simp [pairActionHom, ePair, p, Equiv.permCongr_apply]
    simp only [stageBColoring, ePair, hact, decide_eq_decide]
    change (g p.1 ∈ bfsShell G u v r ∧ g p.2 ∈ bfsShell G u v r ∧ G.Adj (g p.1) (g p.2)) ↔
      (p.1 ∈ bfsShell G u v r ∧ p.2 ∈ bfsShell G u v r ∧ G.Adj p.1 p.2)
    rw [hsh_iff p.1, hsh_iff p.2]
    constructor
    · rintro ⟨h1, h2, hadj⟩
      exact ⟨h1, h2, (hg_next.2.2.2 p.1 (Finset.mem_sdiff.mp h1).1 p.2 (Finset.mem_sdiff.mp h2).1).mp hadj⟩
    · rintro ⟨h1, h2, hadj⟩
      exact ⟨h1, h2, (hg_next.2.2.2 p.1 (Finset.mem_sdiff.mp h1).1 p.2 (Finset.mem_sdiff.mp h2).1).mpr hadj⟩
  · rintro ⟨_, hcol⟩
    refine ⟨hg.1, hg.2.2.1, hg.2.2.2.1, fun a ha b hb => ?_⟩
    by_cases ha_r : a ∈ bfsBall G u v r
    · exact hg.2.2.2.2 a ha_r b hb
    · by_cases hb_r : b ∈ bfsBall G u v r
      · rw [G.adj_comm (u := g a), G.adj_comm (u := a)]
        exact hg.2.2.2.2 b hb_r a ha
      · have ha_sh : a ∈ bfsShell G u v r := Finset.mem_sdiff.mpr ⟨ha, ha_r⟩
        have hb_sh : b ∈ bfsShell G u v r := Finset.mem_sdiff.mpr ⟨hb, hb_r⟩
        have h := hcol (ePair (a, b))
        have hact : ePair.symm (pairActionHom n g (ePair (a, b))) = (g a, g b) := by
          simp [pairActionHom, ePair, Equiv.permCongr_apply]
        simp only [stageBColoring, ePair, hact, Equiv.symm_apply_apply, decide_eq_decide] at h
        rw [hsh_iff a, hsh_iff b] at h
        simpa [ha_sh, hb_sh] using h

/-! ## Section 4: Luks Subdivision-Bridge Reduction and Flagship Polynomial-Call Theorems -/

/-- Left-half vertex embedding `inlV : Fin n → Fin (2 * n + 2)` for `bridgeGraph`. -/
def inlV {n : ℕ} (a : Fin n) : Fin (2 * n + 2) := ⟨a.val, by omega⟩

/-- Right-half vertex embedding `inrV : Fin n → Fin (2 * n + 2)` for `bridgeGraph`. -/
def inrV {n : ℕ} (b : Fin n) : Fin (2 * n + 2) := ⟨n + b.val, by omega⟩

/-- Subdivision vertex `sG` replacing edge `{u, v}` in `G` inside `bridgeGraph`. -/
def bridgeSG (n : ℕ) : Fin (2 * n + 2) := ⟨2 * n, by omega⟩

/-- Subdivision vertex `sH` replacing edge `{u', v'}` in `H` inside `bridgeGraph`. -/
def bridgeSH (n : ℕ) : Fin (2 * n + 2) := ⟨2 * n + 1, by omega⟩

/-- **Luks (1982) Subdivision-Bridge Graph (`bridgeGraph G H u v u' v'`):**
Forms `G ⊔ H` on `2 n + 2` vertices, subdivides edge `{u, v}` in `G` with `sG` and edge
`{u', v'}` in `H` with `sH`, and joins `sG` to `sH` by the distinguished bridge edge `{sG, sH}`. -/
def bridgeAdj {n : ℕ} (G H : SimpleGraph (Fin n)) (u v u' v' : Fin n)
    (x y : Fin (2 * n + 2)) : Prop :=
  (∃ a b : Fin n, x = inlV a ∧ y = inlV b ∧ G.Adj a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) ∨
  (∃ a b : Fin n, x = inrV a ∧ y = inrV b ∧ H.Adj a b ∧ ¬ ((a = u' ∧ b = v') ∨ (a = v' ∧ b = u'))) ∨
  (x = bridgeSG n ∧ (y = inlV u ∨ y = inlV v ∨ y = bridgeSH n)) ∨
  (y = bridgeSG n ∧ (x = inlV u ∨ x = inlV v ∨ x = bridgeSH n)) ∨
  (x = bridgeSH n ∧ (y = inrV u' ∨ y = inrV v')) ∨
  (y = bridgeSH n ∧ (x = inrV u' ∨ x = inrV v'))

/-- `bridgeGraph G H u v u' v'` as a `SimpleGraph (Fin (2 * n + 2))`. -/
def bridgeGraph {n : ℕ} (G H : SimpleGraph (Fin n)) (u v u' v' : Fin n) :
    SimpleGraph (Fin (2 * n + 2)) where
  Adj := bridgeAdj G H u v u' v'
  symm := ⟨fun x y h => by
    rcases h with ⟨a, b, rfl, rfl, hab, hne⟩ | ⟨a, b, rfl, rfl, hab, hne⟩ |
      ⟨rfl, hy⟩ | ⟨rfl, hx⟩ | ⟨rfl, hy⟩ | ⟨rfl, hx⟩
    · exact Or.inl ⟨b, a, rfl, rfl, hab.symm, by tauto⟩
    · exact Or.inr (Or.inl ⟨b, a, rfl, rfl, hab.symm, by tauto⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hy⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hy⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩))))⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨a, b, hx1, hx2, hab, _⟩ | ⟨a, b, hx1, hx2, hab, _⟩ |
      ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · have : a = b := Fin.ext (by have := congrArg Fin.val (hx1.symm.trans hx2); simpa [inlV] using this)
      subst this; exact G.loopless.irrefl a hab
    · have : a = b := Fin.ext (by have := congrArg Fin.val (hx1.symm.trans hx2); simp [inrV] at this; omega)
      subst this; exact H.loopless.irrefl a hab
    · rcases hx2 with h | h | h <;>
        (have := congrArg Fin.val (hx1.symm.trans h); simp only [bridgeSG, bridgeSH, inlV] at this; omega)
    · rcases hx2 with h | h | h <;>
        (have := congrArg Fin.val (hx1.symm.trans h); simp only [bridgeSG, bridgeSH, inlV] at this; omega)
    · rcases hx2 with h | h <;>
        (have := congrArg Fin.val (hx1.symm.trans h); simp [bridgeSH, inrV] at this; omega)
    · rcases hx2 with h | h <;>
        (have := congrArg Fin.val (hx1.symm.trans h); simp [bridgeSH, inrV] at this; omega)⟩

/-- The bridge edge `{sG, sH}` is always present in `bridgeGraph`. -/
theorem bridgeGraph_adj_bridge {n : ℕ} (G H : SimpleGraph (Fin n)) (u v u' v' : Fin n) :
    (bridgeGraph G H u v u' v').Adj (bridgeSG n) (bridgeSH n) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩))

/-- **Degree Preservation of `bridgeGraph`:** For every `d ≥ 3`, subdividing `(e, e')` and adding
the bridge `{sG, sH}` preserves `HasMaxDegree _ d` exactly. -/
theorem bridgeGraph_hasMaxDegree {n d : ℕ} (hd : 3 ≤ d)
    (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {u v u' v' : Fin n} (huv : G.Adj u v) (huv' : H.Adj u' v')
    (hG : HasMaxDegree G d) (hH : HasMaxDegree H d) :
    HasMaxDegree (bridgeGraph G H u v u' v') d := by
  intro x
  by_cases hxn : x.val < n
  · have hx_eq : x = inlV ⟨x.val, hxn⟩ := Fin.ext rfl
    rw [hx_eq]
    generalize (⟨x.val, hxn⟩ : Fin n) = a
    by_cases hau : a = u
    · subst hau
      have hsub : (bridgeGraph G H a v u' v').neighborFinset (inlV a) ⊆
          insert (bridgeSG n) (((G.neighborFinset a).erase v).image inlV) := by
        intro y hy
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
        rcases hadj with ⟨a₁, b₁, ha1, rfl, hab, hne⟩ | ⟨a₁, _, ha1, _, _, _⟩ |
          ⟨ha1, _⟩ | ⟨rfl, _⟩ | ⟨ha1, _⟩ | ⟨_, hx⟩
        · have ha_eq : a = a₁ := Fin.ext (by simpa [inlV] using congrArg Fin.val ha1)
          subst ha_eq
          have hbv : b₁ ≠ v := fun h => hne (Or.inl ⟨rfl, h⟩)
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨b₁, Finset.mem_erase.mpr ⟨hbv, (G.mem_neighborFinset a b₁).mpr hab⟩, rfl⟩)
        · have := congrArg Fin.val ha1; simp [inlV, inrV] at this; omega
        · have := congrArg Fin.val ha1; simp [inlV, bridgeSG] at this; omega
        · exact Finset.mem_insert_self _ _
        · have := congrArg Fin.val ha1; simp [inlV, bridgeSH] at this; omega
        · rcases hx with h | h <;> (have := congrArg Fin.val h; simp [inlV, inrV] at this; omega)
      have hv_mem : v ∈ G.neighborFinset a := (G.mem_neighborFinset a v).mpr huv
      calc
        ((bridgeGraph G H a v u' v').neighborFinset (inlV a)).card
            ≤ (insert (bridgeSG n) (((G.neighborFinset a).erase v).image inlV)).card :=
          Finset.card_le_card hsub
        _ ≤ (((G.neighborFinset a).erase v).image inlV).card + 1 := Finset.card_insert_le _ _
        _ ≤ ((G.neighborFinset a).erase v).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = (G.neighborFinset a).card := Finset.card_erase_add_one hv_mem
        _ ≤ d := hG a
    · by_cases hav : a = v
      · subst hav
        have hsub : (bridgeGraph G H u a u' v').neighborFinset (inlV a) ⊆
            insert (bridgeSG n) (((G.neighborFinset a).erase u).image inlV) := by
          intro y hy
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
          rcases hadj with ⟨a₁, b₁, ha1, rfl, hab, hne⟩ | ⟨a₁, _, ha1, _, _, _⟩ |
            ⟨ha1, _⟩ | ⟨rfl, _⟩ | ⟨ha1, _⟩ | ⟨_, hx⟩
          · have ha_eq : a = a₁ := Fin.ext (by simpa [inlV] using congrArg Fin.val ha1)
            subst ha_eq
            have hbu : b₁ ≠ u := fun h => hne (Or.inr ⟨rfl, h⟩)
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨b₁, Finset.mem_erase.mpr ⟨hbu, (G.mem_neighborFinset a b₁).mpr hab⟩, rfl⟩)
          · have := congrArg Fin.val ha1; simp [inlV, inrV] at this; omega
          · have := congrArg Fin.val ha1; simp [inlV, bridgeSG] at this; omega
          · exact Finset.mem_insert_self _ _
          · have := congrArg Fin.val ha1; simp [inlV, bridgeSH] at this; omega
          · rcases hx with h | h <;> (have := congrArg Fin.val h; simp [inlV, inrV] at this; omega)
        have hu_mem : u ∈ G.neighborFinset a := (G.mem_neighborFinset a u).mpr huv.symm
        calc
          ((bridgeGraph G H u a u' v').neighborFinset (inlV a)).card
              ≤ (insert (bridgeSG n) (((G.neighborFinset a).erase u).image inlV)).card :=
            Finset.card_le_card hsub
          _ ≤ (((G.neighborFinset a).erase u).image inlV).card + 1 := Finset.card_insert_le _ _
          _ ≤ ((G.neighborFinset a).erase u).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ = (G.neighborFinset a).card := Finset.card_erase_add_one hu_mem
          _ ≤ d := hG a
      · have hsub : (bridgeGraph G H u v u' v').neighborFinset (inlV a) ⊆
            (G.neighborFinset a).image inlV := by
          intro y hy
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
          rcases hadj with ⟨a₁, b₁, ha1, rfl, hab, _⟩ | ⟨a₁, _, ha1, _, _, _⟩ |
            ⟨ha1, _⟩ | ⟨rfl, hx⟩ | ⟨ha1, _⟩ | ⟨_, hx⟩
          · have ha_eq : a = a₁ := Fin.ext (by simpa [inlV] using congrArg Fin.val ha1)
            subst ha_eq
            exact Finset.mem_image.mpr ⟨b₁, (G.mem_neighborFinset a b₁).mpr hab, rfl⟩
          · have := congrArg Fin.val ha1; simp [inlV, inrV] at this; omega
          · have := congrArg Fin.val ha1; simp [inlV, bridgeSG] at this; omega
          · rcases hx with h | h | h
            · exact absurd (Fin.ext (by simpa [inlV] using congrArg Fin.val h)) hau
            · exact absurd (Fin.ext (by simpa [inlV] using congrArg Fin.val h)) hav
            · have := congrArg Fin.val h; simp [inlV, bridgeSH] at this; omega
          · have := congrArg Fin.val ha1; simp [inlV, bridgeSH] at this; omega
          · rcases hx with h | h <;> (have := congrArg Fin.val h; simp [inlV, inrV] at this; omega)
        calc
          ((bridgeGraph G H u v u' v').neighborFinset (inlV a)).card
              ≤ ((G.neighborFinset a).image inlV).card := Finset.card_le_card hsub
          _ ≤ (G.neighborFinset a).card := Finset.card_image_le
          _ ≤ d := hG a
  · by_cases hx2n : x.val < 2 * n
    · have hx_eq : x = inrV ⟨x.val - n, by omega⟩ :=
        Fin.ext (by show x.val = n + (x.val - n); omega)
      rw [hx_eq]
      generalize (⟨x.val - n, by omega⟩ : Fin n) = a
      by_cases hau : a = u'
      · subst hau
        have hsub : (bridgeGraph G H u v a v').neighborFinset (inrV a) ⊆
            insert (bridgeSH n) (((H.neighborFinset a).erase v').image inrV) := by
          intro y hy
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
          rcases hadj with ⟨a₁, _, ha1, _, _, _⟩ | ⟨a₁, b₁, ha1, rfl, hab, hne⟩ |
            ⟨ha1, _⟩ | ⟨_, hx⟩ | ⟨ha1, _⟩ | ⟨rfl, _⟩
          · have := congrArg Fin.val ha1; simp [inlV, inrV] at this; omega
          · have ha_eq : a = a₁ := Fin.ext (by have := congrArg Fin.val ha1; simp [inrV] at this; omega)
            subst ha_eq
            have hbv : b₁ ≠ v' := fun h => hne (Or.inl ⟨rfl, h⟩)
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨b₁, Finset.mem_erase.mpr ⟨hbv, (H.mem_neighborFinset a b₁).mpr hab⟩, rfl⟩)
          · have := congrArg Fin.val ha1; simp [inrV, bridgeSG] at this; omega
          · rcases hx with h | h | h <;>
              (have := congrArg Fin.val h; simp [inlV, inrV, bridgeSH] at this; omega)
          · have := congrArg Fin.val ha1; simp [inrV, bridgeSH] at this; omega
          · exact Finset.mem_insert_self _ _
        have hv_mem : v' ∈ H.neighborFinset a := (H.mem_neighborFinset a v').mpr huv'
        calc
          ((bridgeGraph G H u v a v').neighborFinset (inrV a)).card
              ≤ (insert (bridgeSH n) (((H.neighborFinset a).erase v').image inrV)).card :=
            Finset.card_le_card hsub
          _ ≤ (((H.neighborFinset a).erase v').image inrV).card + 1 := Finset.card_insert_le _ _
          _ ≤ ((H.neighborFinset a).erase v').card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ = (H.neighborFinset a).card := Finset.card_erase_add_one hv_mem
          _ ≤ d := hH a
      · by_cases hav : a = v'
        · subst hav
          have hsub : (bridgeGraph G H u v u' a).neighborFinset (inrV a) ⊆
              insert (bridgeSH n) (((H.neighborFinset a).erase u').image inrV) := by
            intro y hy
            have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
            rcases hadj with ⟨a₁, _, ha1, _, _, _⟩ | ⟨a₁, b₁, ha1, rfl, hab, hne⟩ |
              ⟨ha1, _⟩ | ⟨_, hx⟩ | ⟨ha1, _⟩ | ⟨rfl, _⟩
            · have := congrArg Fin.val ha1; simp [inlV, inrV] at this; omega
            · have ha_eq : a = a₁ := Fin.ext (by have := congrArg Fin.val ha1; simp [inrV] at this; omega)
              subst ha_eq
              have hbu : b₁ ≠ u' := fun h => hne (Or.inr ⟨rfl, h⟩)
              exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨b₁, Finset.mem_erase.mpr ⟨hbu, (H.mem_neighborFinset a b₁).mpr hab⟩, rfl⟩)
            · have := congrArg Fin.val ha1; simp [inrV, bridgeSG] at this; omega
            · rcases hx with h | h | h <;>
                (have := congrArg Fin.val h; simp [inlV, inrV, bridgeSH] at this; omega)
            · have := congrArg Fin.val ha1; simp [inrV, bridgeSH] at this; omega
            · exact Finset.mem_insert_self _ _
          have hu_mem : u' ∈ H.neighborFinset a := (H.mem_neighborFinset a u').mpr huv'.symm
          calc
            ((bridgeGraph G H u v u' a).neighborFinset (inrV a)).card
                ≤ (insert (bridgeSH n) (((H.neighborFinset a).erase u').image inrV)).card :=
              Finset.card_le_card hsub
            _ ≤ (((H.neighborFinset a).erase u').image inrV).card + 1 := Finset.card_insert_le _ _
            _ ≤ ((H.neighborFinset a).erase u').card + 1 := Nat.add_le_add_right Finset.card_image_le 1
            _ = (H.neighborFinset a).card := Finset.card_erase_add_one hu_mem
            _ ≤ d := hH a
        · have hsub : (bridgeGraph G H u v u' v').neighborFinset (inrV a) ⊆
              (H.neighborFinset a).image inrV := by
            intro y hy
            have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
            rcases hadj with ⟨a₁, _, ha1, _, _, _⟩ | ⟨a₁, b₁, ha1, rfl, hab, _⟩ |
              ⟨ha1, _⟩ | ⟨_, hx⟩ | ⟨ha1, _⟩ | ⟨rfl, hx⟩
            · have := congrArg Fin.val ha1; simp [inlV, inrV] at this; omega
            · have ha_eq : a = a₁ := Fin.ext (by have := congrArg Fin.val ha1; simp [inrV] at this; omega)
              subst ha_eq
              exact Finset.mem_image.mpr ⟨b₁, (H.mem_neighborFinset a b₁).mpr hab, rfl⟩
            · have := congrArg Fin.val ha1; simp [inrV, bridgeSG] at this; omega
            · rcases hx with h | h | h <;>
                (have := congrArg Fin.val h; simp [inlV, inrV, bridgeSH] at this; omega)
            · have := congrArg Fin.val ha1; simp [inrV, bridgeSH] at this; omega
            · rcases hx with h | h
              · exact absurd (Fin.ext (by have := congrArg Fin.val h; simp [inrV] at this; omega)) hau
              · exact absurd (Fin.ext (by have := congrArg Fin.val h; simp [inrV] at this; omega)) hav
          calc
            ((bridgeGraph G H u v u' v').neighborFinset (inrV a)).card
                ≤ ((H.neighborFinset a).image inrV).card := Finset.card_le_card hsub
            _ ≤ (H.neighborFinset a).card := Finset.card_image_le
            _ ≤ d := hH a
    · by_cases hxG : x = bridgeSG n
      · subst hxG
        have hsub : (bridgeGraph G H u v u' v').neighborFinset (bridgeSG n) ⊆
            {inlV u, inlV v, bridgeSH n} := by
          intro y hy
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
          rcases hadj with ⟨_, _, ha1, _, _, _⟩ | ⟨_, _, ha1, _, _, _⟩ |
            ⟨_, hy'⟩ | ⟨_, hx⟩ | ⟨ha1, _⟩ | ⟨_, hx⟩
          · have := congrArg Fin.val ha1; simp [inlV, bridgeSG] at this; omega
          · have := congrArg Fin.val ha1; simp [inrV, bridgeSG] at this; omega
          · rcases hy' with rfl | rfl | rfl <;> simp
          · rcases hx with h | h | h <;>
              (have := congrArg Fin.val h; simp only [inlV, bridgeSG, bridgeSH] at this; omega)
          · have := congrArg Fin.val ha1; simp [bridgeSG, bridgeSH] at this
          · rcases hx with h | h <;> (have := congrArg Fin.val h; simp [inrV, bridgeSG] at this; omega)
        calc
          ((bridgeGraph G H u v u' v').neighborFinset (bridgeSG n)).card
              ≤ ({inlV u, inlV v, bridgeSH n} : Finset (Fin (2 * n + 2))).card :=
            Finset.card_le_card hsub
          _ ≤ 3 := by
            calc
              ({inlV u, inlV v, bridgeSH n} : Finset (Fin (2 * n + 2))).card
                  ≤ ({inlV v, bridgeSH n} : Finset (Fin (2 * n + 2))).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({bridgeSH n} : Finset (Fin (2 * n + 2))).card + 1 + 1 :=
                  Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ = 3 := by simp
          _ ≤ d := hd
      · have hxH : x = bridgeSH n := Fin.ext (by
          have hx2n_le : 2 * n ≤ x.val := Nat.le_of_not_lt hx2n
          have hne : x.val ≠ 2 * n := fun h => hxG (Fin.ext h)
          have hlt := x.isLt
          show x.val = 2 * n + 1
          omega)
        subst hxH
        have hsub : (bridgeGraph G H u v u' v').neighborFinset (bridgeSH n) ⊆
            {inrV u', inrV v', bridgeSG n} := by
          intro y hy
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
          rcases hadj with ⟨_, _, ha1, _, _, _⟩ | ⟨_, _, ha1, _, _, _⟩ |
            ⟨ha1, _⟩ | ⟨rfl, _⟩ | ⟨_, hy'⟩ | ⟨_, hx⟩
          · have := congrArg Fin.val ha1; simp [inlV, bridgeSH] at this; omega
          · have := congrArg Fin.val ha1; simp [inrV, bridgeSH] at this; omega
          · have := congrArg Fin.val ha1; simp [bridgeSG, bridgeSH] at this
          · simp
          · rcases hy' with rfl | rfl <;> simp
          · rcases hx with h | h <;> (have := congrArg Fin.val h; simp [inrV, bridgeSH] at this; omega)
        calc
          ((bridgeGraph G H u v u' v').neighborFinset (bridgeSH n)).card
              ≤ ({inrV u', inrV v', bridgeSG n} : Finset (Fin (2 * n + 2))).card :=
            Finset.card_le_card hsub
          _ ≤ 3 := by
            calc
              ({inrV u', inrV v', bridgeSG n} : Finset (Fin (2 * n + 2))).card
                  ≤ ({inrV v', bridgeSG n} : Finset (Fin (2 * n + 2))).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({bridgeSG n} : Finset (Fin (2 * n + 2))).card + 1 + 1 :=
                  Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ = 3 := by simp
          _ ≤ d := hd

/-- **Connectedness Preservation of `bridgeGraph`:** If `G` and `H` are connected, then
`bridgeGraph G H u v u' v'` is connected. -/
theorem bridgeGraph_connected {n : ℕ} (G H : SimpleGraph (Fin n)) {u v u' v' : Fin n}
    (hG : G.Connected) (hH : H.Connected) :
    (bridgeGraph G H u v u' v').Connected := by
  let B := bridgeGraph G H u v u' v'
  have hliftG : ∀ {a b : Fin n}, G.Adj a b → B.Reachable (inlV a) (inlV b) := by
    intro a b hab
    by_cases h : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 : B.Adj (inlV a) (bridgeSG n) := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
        have h2 : B.Adj (bridgeSG n) (inlV b) := Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩))
        exact h1.reachable.trans h2.reachable
      · have h1 : B.Adj (inlV a) (bridgeSG n) :=
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)))
        have h2 : B.Adj (bridgeSG n) (inlV b) := Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
        exact h1.reachable.trans h2.reachable
    · exact (show B.Adj (inlV a) (inlV b) from Or.inl ⟨a, b, rfl, rfl, hab, h⟩).reachable
  have hliftH : ∀ {a b : Fin n}, H.Adj a b → B.Reachable (inrV a) (inrV b) := by
    intro a b hab
    by_cases h : (a = u' ∧ b = v') ∨ (a = v' ∧ b = u')
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 : B.Adj (inrV a) (bridgeSH n) :=
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))))
        have h2 : B.Adj (bridgeSH n) (inrV b) :=
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))
        exact h1.reachable.trans h2.reachable
      · have h1 : B.Adj (inrV a) (bridgeSH n) :=
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))))
        have h2 : B.Adj (bridgeSH n) (inrV b) :=
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))
        exact h1.reachable.trans h2.reachable
    · exact (show B.Adj (inrV a) (inrV b) from Or.inr (Or.inl ⟨a, b, rfl, rfl, hab, h⟩)).reachable
  have hpG : ∀ {a b : Fin n}, G.Walk a b → B.Reachable (inlV a) (inlV b) := by
    intro a b p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hliftG hadj).trans ih
  have hpH : ∀ {a b : Fin n}, H.Walk a b → B.Reachable (inrV a) (inrV b) := by
    intro a b p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hliftH hadj).trans ih
  have hreach_sG : ∀ x : Fin (2 * n + 2), B.Reachable (bridgeSG n) x := by
    intro x
    by_cases hxn : x.val < n
    · let a : Fin n := ⟨x.val, hxn⟩
      have hx : x = inlV a := Fin.ext rfl
      rw [hx]
      have h1 : B.Reachable (bridgeSG n) (inlV u) :=
        (show B.Adj (bridgeSG n) (inlV u) from
          Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))).reachable
      obtain ⟨p⟩ := hG u a
      exact h1.trans (hpG p)
    · by_cases hx2n : x.val < 2 * n
      · let a : Fin n := ⟨x.val - n, by omega⟩
        have hx : x = inrV a := Fin.ext (by show x.val = n + (x.val - n); omega)
        rw [hx]
        have h1 : B.Reachable (bridgeSG n) (bridgeSH n) :=
          (bridgeGraph_adj_bridge G H u v u' v').reachable
        have h2 : B.Reachable (bridgeSH n) (inrV u') :=
          (show B.Adj (bridgeSH n) (inrV u') from
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))).reachable
        obtain ⟨p⟩ := hH u' a
        exact (h1.trans h2).trans (hpH p)
      · by_cases hxG : x = bridgeSG n
        · rw [hxG]
        · have hxH : x = bridgeSH n := Fin.ext (by
            have hx2n_le : 2 * n ≤ x.val := Nat.le_of_not_lt hx2n
            have hne : x.val ≠ 2 * n := fun h => hxG (Fin.ext h)
            have hlt := x.isLt
            show x.val = 2 * n + 1
            omega)
          rw [hxH]
          exact (bridgeGraph_adj_bridge G H u v u' v').reachable
  refine ⟨fun x y => (hreach_sG x).symm.trans (hreach_sG y)⟩

/-- **Exact Bridge-Swap ↔ Graph-Isomorphism Equivalence (`bridgeGraph_swap_iff_iso_sending_edge`):**
For connected graphs `G, H` with edges `G.Adj u v` and `H.Adj u' v'`, there exists an edge
automorphism `g ∈ edgeAut (bridgeGraph G H u v u' v') sG sH` swapping `sG ↔ sH` **if and only if**
there exists a graph isomorphism `φ : G ≃g H` mapping `{u, v}` to `{u', v'}`. -/
theorem bridgeGraph_swap_iff_iso_sending_edge {n : ℕ} (G H : SimpleGraph (Fin n))
    {u v u' v' : Fin n} (hG : G.Connected) (huv : G.Adj u v) (huv' : H.Adj u' v') :
    (∃ g ∈ edgeAut (bridgeGraph G H u v u' v') (bridgeSG n) (bridgeSH n),
        g (bridgeSG n) = bridgeSH n) ↔
      ∃ φ : G ≃g H, (φ u = u' ∧ φ v = v') ∨ (φ u = v' ∧ φ v = u') := by
  let B := bridgeGraph G H u v u' v'
  constructor
  · rintro ⟨g, hg, hg_swap⟩
    have hg_swapH : g (bridgeSH n) = bridgeSG n := by
      rcases hg.2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exfalso
        have := congrArg Fin.val (h1.symm.trans hg_swap)
        simp [bridgeSG, bridgeSH] at this
      · exact h2
    -- Every `inlV a` maps into the `H`-half (`inrV _`) because `G` is connected and deleting the
    -- bridge `{sG, sH}` separates `G`-vertices from `H`-vertices.
    have hside_adj : ∀ {x y : Fin (2 * n + 2)},
        B.Adj x y → x ≠ bridgeSH n → y ≠ bridgeSH n →
        (x.val < n ∨ x = bridgeSG n) → (y.val < n ∨ y = bridgeSG n) := by
      intro x y hxy hxH hyH hx
      rcases hxy with ⟨_, b, _, rfl, _, _⟩ | ⟨a, _, rfl, _, _, _⟩ |
        ⟨_, hy⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl b.isLt
      · exfalso
        rcases hx with h | h
        · simp [inrV] at h
        · have := congrArg Fin.val h; simp [inrV, bridgeSG] at this; omega
      · rcases hy with rfl | rfl | rfl
        · exact Or.inl u.isLt
        · exact Or.inl v.isLt
        · exact absurd rfl hyH
      · exact Or.inr rfl
      · exact absurd rfl hxH
      · exact absurd rfl hyH
    have hside_H : ∀ {x y : Fin (2 * n + 2)},
        B.Adj x y → x ≠ bridgeSG n → y ≠ bridgeSG n →
        ((n ≤ x.val ∧ x.val < 2 * n) ∨ x = bridgeSH n) →
        ((n ≤ y.val ∧ y.val < 2 * n) ∨ y = bridgeSH n) := by
      intro x y hxy hxG hyG hx
      rcases hxy with ⟨a, _, rfl, _, _, _⟩ | ⟨_, b, _, rfl, _, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hy⟩ | ⟨rfl, _⟩
      · exfalso
        rcases hx with ⟨h1, _⟩ | h
        · simp [inlV] at h1; omega
        · have := congrArg Fin.val h; simp [inlV, bridgeSH] at this; omega
      · exact Or.inl ⟨by simp [inrV], by simp [inrV]; omega⟩
      · exact absurd rfl hxG
      · exact absurd rfl hyG
      · rcases hy with rfl | rfl
        · exact Or.inl ⟨by simp [inrV], by simp [inrV]; omega⟩
        · exact Or.inl ⟨by simp [inrV], by simp [inrV]; omega⟩
      · exact Or.inr rfl
    have hmap_in_H : ∀ a : Fin n, n ≤ (g (inlV a)).val ∧ (g (inlV a)).val < 2 * n := by
      intro a
      have hgu_adj : B.Adj (bridgeSH n) (g (inlV u)) := by
        rw [← hg_swap]
        exact (hg.1 (bridgeSG n) (inlV u)).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
      have hgu_neG : g (inlV u) ≠ bridgeSG n := by
        intro h
        have : inlV u = bridgeSH n := g.injective (h.trans hg_swapH.symm)
        have := congrArg Fin.val this; simp [inlV, bridgeSH] at this; omega
      have hgu_side : (n ≤ (g (inlV u)).val ∧ (g (inlV u)).val < 2 * n) ∨
          g (inlV u) = bridgeSH n :=
        hside_H hgu_adj (by intro h; have := congrArg Fin.val h; simp [bridgeSG, bridgeSH] at this)
          hgu_neG (Or.inr rfl)
      have hstep : ∀ {c d : Fin n}, G.Adj c d →
          ((n ≤ (g (inlV c)).val ∧ (g (inlV c)).val < 2 * n) ∨ g (inlV c) = bridgeSH n) →
          ((n ≤ (g (inlV d)).val ∧ (g (inlV d)).val < 2 * n) ∨ g (inlV d) = bridgeSH n) := by
        intro c d hcd hc
        have hc_neG : g (inlV c) ≠ bridgeSG n := fun h => by
          have := congrArg Fin.val (g.injective (h.trans hg_swapH.symm))
          simp [inlV, bridgeSH] at this; omega
        have hd_neG : g (inlV d) ≠ bridgeSG n := fun h => by
          have := congrArg Fin.val (g.injective (h.trans hg_swapH.symm))
          simp [inlV, bridgeSH] at this; omega
        by_cases huv_cd : (c = u ∧ d = v) ∨ (c = v ∧ d = u)
        · have hd_adj : B.Adj (bridgeSH n) (g (inlV d)) := by
            rw [← hg_swap]
            apply (hg.1 (bridgeSG n) (inlV d)).mpr
            rcases huv_cd with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
          exact hside_H hd_adj (by intro h; have := congrArg Fin.val h; simp [bridgeSG, bridgeSH] at this)
            hd_neG (Or.inr rfl)
        · have hadj : B.Adj (g (inlV c)) (g (inlV d)) :=
            (hg.1 (inlV c) (inlV d)).mpr (Or.inl ⟨c, d, rfl, rfl, hcd, huv_cd⟩)
          exact hside_H hadj hc_neG hd_neG hc
      have hwalk : ∀ {x y : Fin n}, G.Walk x y →
          ((n ≤ (g (inlV x)).val ∧ (g (inlV x)).val < 2 * n) ∨ g (inlV x) = bridgeSH n) →
          ((n ≤ (g (inlV y)).val ∧ (g (inlV y)).val < 2 * n) ∨ g (inlV y) = bridgeSH n) := by
        intro x y p
        induction p with
        | nil => exact id
        | cons hadj _ ih => exact fun h => ih (hstep hadj h)
      obtain ⟨p⟩ := hG u a
      have ha_side : (n ≤ (g (inlV a)).val ∧ (g (inlV a)).val < 2 * n) ∨
          g (inlV a) = bridgeSH n := hwalk p hgu_side
      rcases ha_side with h | h
      · exact h
      · exfalso
        have := congrArg Fin.val (g.injective (h.trans hg_swap.symm))
        simp [inlV, bridgeSG] at this; omega
    let f : Fin n → Fin n := fun a => ⟨(g (inlV a)).val - n, by have := hmap_in_H a; omega⟩
    have hf_eq : ∀ a : Fin n, inrV (f a) = g (inlV a) := fun a => by
      apply Fin.ext
      have := hmap_in_H a
      show n + ((g (inlV a)).val - n) = (g (inlV a)).val
      omega
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h1 : g (inlV a) = g (inlV b) := (hf_eq a).symm.trans (congrArg inrV hab |>.trans (hf_eq b))
      have h2 := congrArg Fin.val (g.injective h1)
      exact Fin.ext (by simpa [inlV] using h2)
    let eF : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have h_uv_img : (f u = u' ∧ f v = v') ∨ (f u = v' ∧ f v = u') := by
      have h1 : B.Adj (bridgeSH n) (inrV (f u)) := by
        rw [hf_eq u, ← hg_swap]
        exact (hg.1 (bridgeSG n) (inlV u)).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
      have h2 : B.Adj (bridgeSH n) (inrV (f v)) := by
        rw [hf_eq v, ← hg_swap]
        exact (hg.1 (bridgeSG n) (inlV v)).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)))
      have hmem : ∀ c : Fin n, B.Adj (bridgeSH n) (inrV c) → c = u' ∨ c = v' := by
        intro c hc
        rcases hc with ⟨_, _, ha1, _, _, _⟩ | ⟨_, _, ha1, _, _, _⟩ |
          ⟨ha1, _⟩ | ⟨hb1, _⟩ | ⟨_, hy⟩ | ⟨ha1, _⟩
        · have := congrArg Fin.val ha1; simp [inlV, bridgeSH] at this; omega
        · have := congrArg Fin.val ha1; simp [inrV, bridgeSH] at this; omega
        · have := congrArg Fin.val ha1; simp [bridgeSG, bridgeSH] at this
        · have := congrArg Fin.val hb1; simp [inrV, bridgeSG] at this; omega
        · rcases hy with h | h
          · left; exact Fin.ext (by have := congrArg Fin.val h; simp [inrV] at this; omega)
          · right; exact Fin.ext (by have := congrArg Fin.val h; simp [inrV] at this; omega)
        · have := congrArg Fin.val ha1; simp [inrV, bridgeSH] at this; omega
      have hne_uv : f u ≠ f v := fun h => G.ne_of_adj huv (hf_inj h)
      rcases hmem (f u) h1 with hfu | hfu <;> rcases hmem (f v) h2 with hfv | hfv
      · exact absurd (hfu.trans hfv.symm) hne_uv
      · exact Or.inl ⟨hfu, hfv⟩
      · exact Or.inr ⟨hfu, hfv⟩
      · exact absurd (hfu.trans hfv.symm) hne_uv
    have hmap_adj : ∀ a b : Fin n, H.Adj (eF a) (eF b) ↔ G.Adj a b := by
      intro a b
      change H.Adj (f a) (f b) ↔ G.Adj a b
      by_cases hab_uv : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
      · rcases hab_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases h_uv_img with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, huv, huv', huv'.symm]
        · rcases h_uv_img with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, huv.symm, huv', huv'.symm]
      · have hfab_uv : ¬ ((f a = u' ∧ f b = v') ∨ (f a = v' ∧ f b = u')) := by
          intro h
          apply hab_uv
          rcases h_uv_img with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hf_inj (h1.trans hu1.symm), hf_inj (h2.trans hv1.symm)⟩
          · exact Or.inr ⟨hf_inj (h1.trans hv1.symm), hf_inj (h2.trans hu1.symm)⟩
          · exact Or.inr ⟨hf_inj (h1.trans hv1.symm), hf_inj (h2.trans hu1.symm)⟩
          · exact Or.inl ⟨hf_inj (h1.trans hu1.symm), hf_inj (h2.trans hv1.symm)⟩
        have hB_G : B.Adj (inlV a) (inlV b) ↔ G.Adj a b := by
          constructor
          · intro h
            rcases h with ⟨a₁, b₁, ha1, hb1, hadj, _⟩ | ⟨_, _, ha1, _, _, _⟩ |
              ⟨ha1, _⟩ | ⟨hb1, _⟩ | ⟨ha1, _⟩ | ⟨hb1, _⟩
            · have ha' : a = a₁ := Fin.ext (by simpa [inlV] using congrArg Fin.val ha1)
              have hb' : b = b₁ := Fin.ext (by simpa [inlV] using congrArg Fin.val hb1)
              rwa [ha', hb']
            · have := congrArg Fin.val ha1; simp [inlV, inrV] at this; omega
            · have := congrArg Fin.val ha1; simp [inlV, bridgeSG] at this; omega
            · have := congrArg Fin.val hb1; simp [inlV, bridgeSG] at this; omega
            · have := congrArg Fin.val ha1; simp [inlV, bridgeSH] at this; omega
            · have := congrArg Fin.val hb1; simp [inlV, bridgeSH] at this; omega
          · intro h
            exact Or.inl ⟨a, b, rfl, rfl, h, hab_uv⟩
        have hB_H : B.Adj (inrV (f a)) (inrV (f b)) ↔ H.Adj (f a) (f b) := by
          constructor
          · intro h
            rcases h with ⟨_, _, ha1, _, _, _⟩ | ⟨a₁, b₁, ha1, hb1, hadj, _⟩ |
              ⟨ha1, _⟩ | ⟨hb1, _⟩ | ⟨ha1, _⟩ | ⟨hb1, _⟩
            · have := congrArg Fin.val ha1; simp [inlV, inrV] at this; omega
            · have ha' : f a = a₁ := Fin.ext (by have := congrArg Fin.val ha1; simp [inrV] at this; omega)
              have hb' : f b = b₁ := Fin.ext (by have := congrArg Fin.val hb1; simp [inrV] at this; omega)
              rwa [ha', hb']
            · have := congrArg Fin.val ha1; simp [inrV, bridgeSG] at this; omega
            · have := congrArg Fin.val hb1; simp [inrV, bridgeSG] at this; omega
            · have := congrArg Fin.val ha1; simp [inrV, bridgeSH] at this; omega
            · have := congrArg Fin.val hb1; simp [inrV, bridgeSH] at this; omega
          · intro h
            exact Or.inr (Or.inl ⟨f a, f b, rfl, rfl, h, hfab_uv⟩)
        rw [← hB_H, hf_eq a, hf_eq b, hg.1 (inlV a) (inlV b), hB_G]
    exact ⟨{ toEquiv := eF, map_rel_iff' := fun {a b} => hmap_adj a b }, h_uv_img⟩
  · rintro ⟨φ, hφ_uv⟩
    let sw : Fin (2 * n + 2) → Fin (2 * n + 2) := fun x =>
      if hxn : x.val < n then inrV (φ ⟨x.val, hxn⟩)
      else if hx2n : x.val < 2 * n then inlV (φ.symm ⟨x.val - n, by omega⟩)
      else if x = bridgeSG n then bridgeSH n
      else bridgeSG n
    have hsw_inl : ∀ a : Fin n, sw (inlV a) = inrV (φ a) := fun a => by
      simp [sw, inlV, a.isLt]
    have hsw_inr : ∀ b : Fin n, sw (inrV b) = inlV (φ.symm b) := fun b => by
      have h1 : ¬ (n + b.val < n) := by omega
      have h2 : n + b.val < 2 * n := by omega
      simp only [sw, inrV, h1, dite_false, h2, dite_true, Nat.add_sub_cancel_left, Fin.eta]
    have hsw_sG : sw (bridgeSG n) = bridgeSH n := by
      have h1 : ¬ (2 * n < n) := by
        have := u.isLt; omega
      simp [sw, bridgeSG, h1]
    have hsw_sH : sw (bridgeSH n) = bridgeSG n := by
      have h1 : ¬ (2 * n + 1 < n) := by omega
      have h2 : ¬ (2 * n + 1 < 2 * n) := by omega
      simp [sw, bridgeSH, h1, h2]
    have hsw_inv : ∀ x : Fin (2 * n + 2), sw (sw x) = x := by
      intro x
      by_cases hxn : x.val < n
      · let a : Fin n := ⟨x.val, hxn⟩
        have hx : x = inlV a := Fin.ext rfl
        rw [hx, hsw_inl, hsw_inr, φ.symm_apply_apply]
      · by_cases hx2n : x.val < 2 * n
        · let b : Fin n := ⟨x.val - n, by omega⟩
          have hx : x = inrV b := Fin.ext (by show x.val = n + (x.val - n); omega)
          rw [hx, hsw_inr, hsw_inl, φ.apply_symm_apply]
        · by_cases hxG : x = bridgeSG n
          · rw [hxG, hsw_sG, hsw_sH]
          · have hxH : x = bridgeSH n := Fin.ext (by
              have hx2n_le : 2 * n ≤ x.val := Nat.le_of_not_lt hx2n
              have hne : x.val ≠ 2 * n := fun h => hxG (Fin.ext h)
              have hlt := x.isLt
              show x.val = 2 * n + 1
              omega)
            rw [hxH, hsw_sH, hsw_sG]
    let g : Equiv.Perm (Fin (2 * n + 2)) := ⟨sw, sw, hsw_inv, hsw_inv⟩
    have hφ_symm_uv : (φ.symm u' = u ∧ φ.symm v' = v) ∨ (φ.symm u' = v ∧ φ.symm v' = u) := by
      rcases hφ_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by rw [← h1, φ.symm_apply_apply], by rw [← h2, φ.symm_apply_apply]⟩
      · right; exact ⟨by rw [← h2, φ.symm_apply_apply], by rw [← h1, φ.symm_apply_apply]⟩
    have hg_adj_fwd : ∀ x y : Fin (2 * n + 2), B.Adj x y → B.Adj (g x) (g y) := by
      intro x y hxy
      rcases hxy with ⟨a, b, rfl, rfl, hab, hne⟩ | ⟨a, b, rfl, rfl, hab, hne⟩ |
        ⟨rfl, hy⟩ | ⟨rfl, hx⟩ | ⟨rfl, hy⟩ | ⟨rfl, hx⟩
      · refine Or.inr (Or.inl ⟨φ a, φ b, hsw_inl a, hsw_inl b, φ.map_rel_iff.mpr hab, ?_⟩)
        intro h
        apply hne
        rcases hφ_uv with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨φ.injective (h1.trans hu1.symm), φ.injective (h2.trans hv1.symm)⟩
        · exact Or.inr ⟨φ.injective (h1.trans hv1.symm), φ.injective (h2.trans hu1.symm)⟩
        · exact Or.inr ⟨φ.injective (h1.trans hv1.symm), φ.injective (h2.trans hu1.symm)⟩
        · exact Or.inl ⟨φ.injective (h1.trans hu1.symm), φ.injective (h2.trans hv1.symm)⟩
      · refine Or.inl ⟨φ.symm a, φ.symm b, hsw_inr a, hsw_inr b, φ.symm.map_rel_iff.mpr hab, ?_⟩
        intro h
        apply hne
        rcases hφ_symm_uv with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨φ.symm.injective (h1.trans hu1.symm), φ.symm.injective (h2.trans hv1.symm)⟩
        · exact Or.inr ⟨φ.symm.injective (h1.trans hv1.symm), φ.symm.injective (h2.trans hu1.symm)⟩
        · exact Or.inr ⟨φ.symm.injective (h1.trans hv1.symm), φ.symm.injective (h2.trans hu1.symm)⟩
        · exact Or.inl ⟨φ.symm.injective (h1.trans hu1.symm), φ.symm.injective (h2.trans hv1.symm)⟩
      · rcases hy with rfl | rfl | rfl
        · rw [show g (bridgeSG n) = bridgeSH n from hsw_sG, show g (inlV u) = inrV (φ u) from hsw_inl u]
          rcases hφ_uv with ⟨hu1, _⟩ | ⟨hu1, _⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by rw [hu1])⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (by rw [hu1])⟩))))
        · rw [show g (bridgeSG n) = bridgeSH n from hsw_sG, show g (inlV v) = inrV (φ v) from hsw_inl v]
          rcases hφ_uv with ⟨_, hv1⟩ | ⟨_, hv1⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (by rw [hv1])⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by rw [hv1])⟩))))
        · rw [show g (bridgeSG n) = bridgeSH n from hsw_sG, show g (bridgeSH n) = bridgeSG n from hsw_sH]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)))
      · rcases hx with rfl | rfl | rfl
        · rw [show g (bridgeSG n) = bridgeSH n from hsw_sG, show g (inlV u) = inrV (φ u) from hsw_inl u]
          rcases hφ_uv with ⟨hu1, _⟩ | ⟨hu1, _⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl (by rw [hu1])⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (by rw [hu1])⟩))))
        · rw [show g (bridgeSG n) = bridgeSH n from hsw_sG, show g (inlV v) = inrV (φ v) from hsw_inl v]
          rcases hφ_uv with ⟨_, hv1⟩ | ⟨_, hv1⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (by rw [hv1])⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl (by rw [hv1])⟩))))
        · rw [show g (bridgeSG n) = bridgeSH n from hsw_sG, show g (bridgeSH n) = bridgeSG n from hsw_sH]
          exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩))
      · rcases hy with rfl | rfl
        · rw [show g (bridgeSH n) = bridgeSG n from hsw_sH, show g (inrV u') = inlV (φ.symm u') from hsw_inr u']
          rcases hφ_symm_uv with ⟨hu1, _⟩ | ⟨hu1, _⟩
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by rw [hu1])⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl (by rw [hu1]))⟩))
        · rw [show g (bridgeSH n) = bridgeSG n from hsw_sH, show g (inrV v') = inlV (φ.symm v') from hsw_inr v']
          rcases hφ_symm_uv with ⟨_, hv1⟩ | ⟨_, hv1⟩
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl (by rw [hv1]))⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by rw [hv1])⟩))
      · rcases hx with rfl | rfl
        · rw [show g (bridgeSH n) = bridgeSG n from hsw_sH, show g (inrV u') = inlV (φ.symm u') from hsw_inr u']
          rcases hφ_symm_uv with ⟨hu1, _⟩ | ⟨hu1, _⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by rw [hu1])⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl (by rw [hu1]))⟩)))
        · rw [show g (bridgeSH n) = bridgeSG n from hsw_sH, show g (inrV v') = inlV (φ.symm v') from hsw_inr v']
          rcases hφ_symm_uv with ⟨_, hv1⟩ | ⟨_, hv1⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl (by rw [hv1]))⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by rw [hv1])⟩)))
    refine ⟨g, ⟨fun a b => ⟨fun h => ?_, hg_adj_fwd a b⟩, Or.inr ⟨hsw_sG, hsw_sH⟩⟩, hsw_sG⟩
    have hback := hg_adj_fwd (g a) (g b) h
    simpa [g, hsw_inv] using hback

/-- **Luks (1982) Reduction of Connected Trivalent `GI` to `2`-Group `ColorIso`
(`luks82_trivalent_gi_reduces_to_two_group_colorIso`):**
Given connected degree-`≤ 3` graphs `G, H` on `Fin n` and a fixed edge `G.Adj u v`,
1. `G ≃g H` iff some edge `H.Adj u' v'` yields an edge-swapping element in
   `edgeAut (bridgeGraph G H u v u' v') sG sH`;
2. For every candidate edge `H.Adj u' v'`, `edgeAut (bridgeGraph G H u v u' v') sG sH` is a finite
   `2`-group;
3. Every BFS layer extension `r → r + 1` of `bridgeGraph` reduces to two exact `2`-group `ColorIso`
   trees (Stage A on `Fin ((2 * n + 2) ^ 3)`, Stage B on `Fin ((2 * n + 2) ^ 2)`) whose combined
   leaf count is at most `(2 * n + 2) ^ 6 + (2 * n + 2) ^ 4`. -/
theorem luks82_trivalent_gi_reduces_to_two_group_colorIso {n : ℕ}
    (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {u v : Fin n} (hGconn : G.Connected) (hHconn : H.Connected)
    (huv : G.Adj u v) (hGdeg : HasMaxDegree G 3) (hHdeg : HasMaxDegree H 3) :
    (Nonempty (G ≃g H) ↔
      ∃ u' v' : Fin n, H.Adj u' v' ∧
        ∃ g ∈ edgeAut (bridgeGraph G H u v u' v') (bridgeSG n) (bridgeSH n),
          g (bridgeSG n) = bridgeSH n) ∧
    (∀ u' v' : Fin n, H.Adj u' v' →
      let B := bridgeGraph G H u v u' v'
      IsPGroup 2 (edgeAut B (bridgeSG n) (bridgeSH n)) ∧
      ∀ r : ℕ,
        (∃ tA : LuksColorIsoTree
            (stageAColoring B (bridgeSG n) (bridgeSH n) r 3)
            (stageAColoring B (bridgeSG n) (bridgeSH n) r 3)
            ((layerAut B (bridgeSG n) (bridgeSH n) r).map (tupleActionHom (2 * n + 2) 3))
            1 Finset.univ,
          cosetOfOption tA.eval =
            colorIsoOn ((layerAut B (bridgeSG n) (bridgeSH n) r).map (tupleActionHom (2 * n + 2) 3))
              Finset.univ (stageAColoring B (bridgeSG n) (bridgeSH n) r 3)
              (stageAColoring B (bridgeSG n) (bridgeSH n) r 3) ∧
          tA.leafCount ≤ (2 * n + 2) ^ 6) ∧
        (∃ tB : LuksColorIsoTree
            (stageBColoring B (bridgeSG n) (bridgeSH n) r)
            (stageBColoring B (bridgeSG n) (bridgeSH n) r)
            ((bipartiteLayerAut B (bridgeSG n) (bridgeSH n) r).map (pairActionHom (2 * n + 2)))
            1 Finset.univ,
          cosetOfOption tB.eval =
            colorIsoOn
              ((bipartiteLayerAut B (bridgeSG n) (bridgeSH n) r).map (pairActionHom (2 * n + 2)))
              Finset.univ (stageBColoring B (bridgeSG n) (bridgeSH n) r)
              (stageBColoring B (bridgeSG n) (bridgeSH n) r) ∧
          tB.leafCount ≤ (2 * n + 2) ^ 4)) := by
  constructor
  · constructor
    · rintro ⟨φ⟩
      refine ⟨φ u, φ v, φ.map_rel_iff.mpr huv, ?_⟩
      exact (bridgeGraph_swap_iff_iso_sending_edge G H hGconn huv (φ.map_rel_iff.mpr huv)).mpr
        ⟨φ, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨u', v', huv', hswap⟩
      obtain ⟨φ, _⟩ := (bridgeGraph_swap_iff_iso_sending_edge G H hGconn huv huv').mp hswap
      exact ⟨φ⟩
  · intro u' v' huv'
    let B := bridgeGraph G H u v u' v'
    have hBdeg : HasMaxDegree B 3 := bridgeGraph_hasMaxDegree le_rfl G H huv huv' hGdeg hHdeg
    have hBconn : B.Connected := bridgeGraph_connected G H hGconn hHconn
    have hBadj : B.Adj (bridgeSG n) (bridgeSH n) := bridgeGraph_adj_bridge G H u v u' v'
    refine ⟨(luks82_trivalent_aut_edge_is_two_group B hBconn hBadj hBdeg).1, fun r => ?_⟩
    have hL2 : IsPGroup 2 (layerAut B (bridgeSG n) (bridgeSH n) r) :=
      (inGammaD_two_iff_isTwoGroup (G := layerAut B (bridgeSG n) (bridgeSH n) r)).mp
        (layerAut_inGammaD (d := 3) le_rfl B hBadj hBdeg r)
    have hBip2 : IsPGroup 2 (bipartiteLayerAut B (bridgeSG n) (bridgeSH n) r) :=
      (inGammaD_two_iff_isTwoGroup (G := bipartiteLayerAut B (bridgeSG n) (bridgeSH n) r)).mp
        (bipartiteLayerAut_inGammaD (d := 3) le_rfl B hBadj hBdeg r)
    have hMapA2 : IsPGroup 2
        ((layerAut B (bridgeSG n) (bridgeSH n) r).map (tupleActionHom (2 * n + 2) 3)) := by
      let φA : layerAut B (bridgeSG n) (bridgeSH n) r →*
          (layerAut B (bridgeSG n) (bridgeSH n) r).map (tupleActionHom (2 * n + 2) 3) :=
        { toFun := fun g => ⟨tupleActionHom (2 * n + 2) 3 g.1, Subgroup.mem_map_of_mem _ g.2⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1) }
      have hsurj : Function.Surjective φA := fun y => by
        obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
      exact hL2.of_surjective φA hsurj
    have hMapB2 : IsPGroup 2
        ((bipartiteLayerAut B (bridgeSG n) (bridgeSH n) r).map (pairActionHom (2 * n + 2))) := by
      let φB : bipartiteLayerAut B (bridgeSG n) (bridgeSH n) r →*
          (bipartiteLayerAut B (bridgeSG n) (bridgeSH n) r).map (pairActionHom (2 * n + 2)) :=
        { toFun := fun g => ⟨pairActionHom (2 * n + 2) g.1, Subgroup.mem_map_of_mem _ g.2⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1) }
      have hsurj : Function.Surjective φB := fun y => by
        obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
      exact hBip2.of_surjective φB hsurj
    have hneA : (Finset.univ : Finset (Fin ((2 * n + 2) ^ 3))).Nonempty :=
      Finset.card_pos.mp (by simp)
    have hneB : (Finset.univ : Finset (Fin ((2 * n + 2) ^ 2))).Nonempty :=
      Finset.card_pos.mp (by simp)
    obtain ⟨tA, htA_ev, htA_L, _⟩ := luks82_two_group_colorIso_poly
      (stageAColoring B (bridgeSG n) (bridgeSH n) r 3)
      (stageAColoring B (bridgeSG n) (bridgeSH n) r 3)
      ((layerAut B (bridgeSG n) (bridgeSH n) r).map (tupleActionHom (2 * n + 2) 3))
      1 Finset.univ (isDomainInvariant_univ _) hneA hMapA2
    obtain ⟨tB, htB_ev, htB_L, _⟩ := luks82_two_group_colorIso_poly
      (stageBColoring B (bridgeSG n) (bridgeSH n) r)
      (stageBColoring B (bridgeSG n) (bridgeSH n) r)
      ((bipartiteLayerAut B (bridgeSG n) (bridgeSH n) r).map (pairActionHom (2 * n + 2)))
      1 Finset.univ (isDomainInvariant_univ _) hneB hMapB2
    rw [colorIsoCoset_one] at htA_ev htB_ev
    have hcardA : (Finset.univ : Finset (Fin ((2 * n + 2) ^ 3))).card ^ 2 = (2 * n + 2) ^ 6 := by
      simp only [Finset.card_univ, Fintype.card_fin]
      ring
    have hcardB : (Finset.univ : Finset (Fin ((2 * n + 2) ^ 2))).card ^ 2 = (2 * n + 2) ^ 4 := by
      simp only [Finset.card_univ, Fintype.card_fin]
      ring
    rw [hcardA] at htA_L
    rw [hcardB] at htB_L
    exact ⟨⟨tA, htA_ev, htA_L⟩, ⟨tB, htB_ev, htB_L⟩⟩

/-- **Flagship Unconditional Theorem (`luks82_trivalent_gi_in_poly_calls`):**
Connected Trivalent (`Δ ≤ 3`) Graph Isomorphism on `n`-vertex graphs is decided with exact
soundness and completeness by at most `3 * n / 2` edge-bridge instances, each running `2 * n + 2`
BFS layers of `2`-group `ColorIso`, for an explicit polynomial total leaf bound
`totalLeaves ≤ (3 * n / 2) * (2 * n + 2) * ((2 * n + 2) ^ 6 + (2 * n + 2) ^ 4)`. -/
theorem luks82_trivalent_gi_in_poly_calls {n : ℕ}
    (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {u v : Fin n} (hGconn : G.Connected) (hHconn : H.Connected)
    (huv : G.Adj u v) (hGdeg : HasMaxDegree G 3) (hHdeg : HasMaxDegree H 3) :
    H.edgeFinset.card ≤ 3 * n / 2 ∧
    (Nonempty (G ≃g H) ↔
      ∃ e' ∈ H.edgeFinset, ∃ u' v' : Fin n, e' = s(u', v') ∧
        ∃ g ∈ edgeAut (bridgeGraph G H u v u' v') (bridgeSG n) (bridgeSH n),
          g (bridgeSG n) = bridgeSH n) ∧
    (∀ e' ∈ H.edgeFinset, ∀ u' v' : Fin n, e' = s(u', v') →
      let B := bridgeGraph G H u v u' v'
      IsPGroup 2 (edgeAut B (bridgeSG n) (bridgeSH n)) ∧
      bfsBall B (bridgeSG n) (bridgeSH n) (2 * n + 2) = Finset.univ ∧
      ∃ layerLeaves : Fin (2 * n + 2) → ℕ,
        (∀ r : Fin (2 * n + 2), layerLeaves r ≤ (2 * n + 2) ^ 6 + (2 * n + 2) ^ 4) ∧
        (∑ r : Fin (2 * n + 2), layerLeaves r) ≤
          (2 * n + 2) * ((2 * n + 2) ^ 6 + (2 * n + 2) ^ 4)) := by
  have hedge := (edgeFinset_card_le_of_hasMaxDegree H hHdeg).2
  obtain ⟨hiff, hall⟩ :=
    luks82_trivalent_gi_reduces_to_two_group_colorIso G H hGconn hHconn huv hGdeg hHdeg
  refine ⟨hedge, ?_, ?_⟩
  · rw [hiff]
    constructor
    · rintro ⟨u', v', huv', hswap⟩
      exact ⟨s(u', v'), H.mem_edgeFinset.mpr huv', u', v', rfl, hswap⟩
    · rintro ⟨e', he', u', v', rfl, hswap⟩
      exact ⟨u', v', H.mem_edgeFinset.mp he', hswap⟩
  · intro e' he' u' v' heq
    have huv' : H.Adj u' v' := H.mem_edgeFinset.mp (heq ▸ he')
    let B := bridgeGraph G H u v u' v'
    obtain ⟨h2, hsteps⟩ := hall u' v' huv'
    refine ⟨h2, bfsBall_eq_univ_of_connected B (bridgeSG n) (bridgeSH n)
      (bridgeGraph_connected G H hGconn hHconn), ?_⟩
    let leafOf : Fin (2 * n + 2) → ℕ := fun r =>
      (Classical.choose (hsteps r.val).1).leafCount + (Classical.choose (hsteps r.val).2).leafCount
    have hleaf_le : ∀ r : Fin (2 * n + 2), leafOf r ≤ (2 * n + 2) ^ 6 + (2 * n + 2) ^ 4 := fun r =>
      Nat.add_le_add (Classical.choose_spec (hsteps r.val).1).2
        (Classical.choose_spec (hsteps r.val).2).2
    refine ⟨leafOf, hleaf_le, ?_⟩
    calc
      ∑ r : Fin (2 * n + 2), leafOf r
          ≤ ∑ _r : Fin (2 * n + 2), ((2 * n + 2) ^ 6 + (2 * n + 2) ^ 4) :=
        Finset.sum_le_sum (fun r _ => hleaf_le r)
      _ = (2 * n + 2) * ((2 * n + 2) ^ 6 + (2 * n + 2) ^ 4) := by simp

/-- **Flagship General Bounded-Valence Theorem (`luks82_bounded_valence_gi_theorem`):**
For EVERY degree bound `d ≥ 3` and connected graphs `G, H` with `HasMaxDegree G d`,
`HasMaxDegree H d`, and `G.Adj u v`:
1. Unconditionally: `H.edgeFinset.card ≤ d * n / 2`, `G ≃g H` reduces to edge-swapping in
   `edgeAut (bridgeGraph G H u v u' v') sG sH`, and EVERY candidate edge-bridge group lies in
   `Γ_{d - 1}` (`InGammaD (d - 1)`).
2. Under Babai–Cameron–Pálfy's primitive-group order bound `PrimitiveGammaDOrderBound (d - 1) c`
   (`c ≥ 1`, unconditionally discharged at `d = 3, c = 1` by `primitiveGammaDOrderBound_two`), every
   BFS layer extension is solved by two verified `LuksColorIsoTree` trees of leaf counts
   `≤ (2 * n + 2) ^ (d * (c + 1))` and `≤ (2 * n + 2) ^ (2 * (c + 1))`. -/
theorem luks82_bounded_valence_gi_theorem {n d c : ℕ} (hd : 3 ≤ d) (hc : 1 ≤ c)
    (hBCP : PrimitiveGammaDOrderBound (d - 1) c)
    (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {u v : Fin n} (hGconn : G.Connected) (hHconn : H.Connected)
    (huv : G.Adj u v) (hGdeg : HasMaxDegree G d) (hHdeg : HasMaxDegree H d) :
    H.edgeFinset.card ≤ d * n / 2 ∧
    (Nonempty (G ≃g H) ↔
      ∃ u' v' : Fin n, H.Adj u' v' ∧
        ∃ g ∈ edgeAut (bridgeGraph G H u v u' v') (bridgeSG n) (bridgeSH n),
          g (bridgeSG n) = bridgeSH n) ∧
    (∀ u' v' : Fin n, H.Adj u' v' →
      let B := bridgeGraph G H u v u' v'
      InGammaD (d - 1) (edgeAut B (bridgeSG n) (bridgeSH n)) ∧
      ∀ r : ℕ,
        (∃ tA : LuksColorIsoTree
            (stageAColoring B (bridgeSG n) (bridgeSH n) r d)
            (stageAColoring B (bridgeSG n) (bridgeSH n) r d)
            ((layerAut B (bridgeSG n) (bridgeSH n) r).map (tupleActionHom (2 * n + 2) d))
            1 Finset.univ,
          cosetOfOption tA.eval =
            colorIsoOn ((layerAut B (bridgeSG n) (bridgeSH n) r).map (tupleActionHom (2 * n + 2) d))
              Finset.univ (stageAColoring B (bridgeSG n) (bridgeSH n) r d)
              (stageAColoring B (bridgeSG n) (bridgeSH n) r d) ∧
          tA.leafCount ≤ (2 * n + 2) ^ (d * (c + 1))) ∧
        (∃ tB : LuksColorIsoTree
            (stageBColoring B (bridgeSG n) (bridgeSH n) r)
            (stageBColoring B (bridgeSG n) (bridgeSH n) r)
            ((bipartiteLayerAut B (bridgeSG n) (bridgeSH n) r).map (pairActionHom (2 * n + 2)))
            1 Finset.univ,
          cosetOfOption tB.eval =
            colorIsoOn
              ((bipartiteLayerAut B (bridgeSG n) (bridgeSH n) r).map (pairActionHom (2 * n + 2)))
              Finset.univ (stageBColoring B (bridgeSG n) (bridgeSH n) r)
              (stageBColoring B (bridgeSG n) (bridgeSH n) r) ∧
          tB.leafCount ≤ (2 * n + 2) ^ (2 * (c + 1)))) := by
  refine ⟨(edgeFinset_card_le_of_hasMaxDegree H hHdeg).2, ?_, ?_⟩
  · constructor
    · rintro ⟨φ⟩
      refine ⟨φ u, φ v, φ.map_rel_iff.mpr huv, ?_⟩
      exact (bridgeGraph_swap_iff_iso_sending_edge G H hGconn huv (φ.map_rel_iff.mpr huv)).mpr
        ⟨φ, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨u', v', huv', hswap⟩
      obtain ⟨φ, _⟩ := (bridgeGraph_swap_iff_iso_sending_edge G H hGconn huv huv').mp hswap
      exact ⟨φ⟩
  · intro u' v' huv'
    let B := bridgeGraph G H u v u' v'
    have hBdeg : HasMaxDegree B d := bridgeGraph_hasMaxDegree hd G H huv huv' hGdeg hHdeg
    have hBconn : B.Connected := bridgeGraph_connected G H hGconn hHconn
    have hBadj : B.Adj (bridgeSG n) (bridgeSH n) := bridgeGraph_adj_bridge G H u v u' v'
    refine ⟨luks82_bounded_valence_aut_edge_in_gammaD hd B hBconn hBadj hBdeg, fun r => ?_⟩
    have hLG : InGammaD (d - 1) (layerAut B (bridgeSG n) (bridgeSH n) r) :=
      layerAut_inGammaD hd B hBadj hBdeg r
    have hBipG : InGammaD (d - 1) (bipartiteLayerAut B (bridgeSG n) (bridgeSH n) r) :=
      bipartiteLayerAut_inGammaD hd B hBadj hBdeg r
    have hMapAG : InGammaD (d - 1)
        ((layerAut B (bridgeSG n) (bridgeSH n) r).map (tupleActionHom (2 * n + 2) d)) := by
      let φA : layerAut B (bridgeSG n) (bridgeSH n) r →*
          (layerAut B (bridgeSG n) (bridgeSH n) r).map (tupleActionHom (2 * n + 2) d) :=
        { toFun := fun g => ⟨tupleActionHom (2 * n + 2) d g.1, Subgroup.mem_map_of_mem _ g.2⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1) }
      exact hLG.of_surjective φA fun y => by
        obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    have hMapBG : InGammaD (d - 1)
        ((bipartiteLayerAut B (bridgeSG n) (bridgeSH n) r).map (pairActionHom (2 * n + 2))) := by
      let φB : bipartiteLayerAut B (bridgeSG n) (bridgeSH n) r →*
          (bipartiteLayerAut B (bridgeSG n) (bridgeSH n) r).map (pairActionHom (2 * n + 2)) :=
        { toFun := fun g => ⟨pairActionHom (2 * n + 2) g.1, Subgroup.mem_map_of_mem _ g.2⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1) }
      exact hBipG.of_surjective φB fun y => by
        obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    have hneA : (Finset.univ : Finset (Fin ((2 * n + 2) ^ d))).Nonempty :=
      Finset.card_pos.mp (by simp)
    have hneB : (Finset.univ : Finset (Fin ((2 * n + 2) ^ 2))).Nonempty :=
      Finset.card_pos.mp (by simp)
    obtain ⟨tA, htA_ev, htA_L, _⟩ := luks82_gammaD_colorIso_poly hc hBCP
      (stageAColoring B (bridgeSG n) (bridgeSH n) r d)
      (stageAColoring B (bridgeSG n) (bridgeSH n) r d)
      ((layerAut B (bridgeSG n) (bridgeSH n) r).map (tupleActionHom (2 * n + 2) d))
      1 Finset.univ (isDomainInvariant_univ _) hneA hMapAG
    obtain ⟨tB, htB_ev, htB_L, _⟩ := luks82_gammaD_colorIso_poly hc hBCP
      (stageBColoring B (bridgeSG n) (bridgeSH n) r)
      (stageBColoring B (bridgeSG n) (bridgeSH n) r)
      ((bipartiteLayerAut B (bridgeSG n) (bridgeSH n) r).map (pairActionHom (2 * n + 2)))
      1 Finset.univ (isDomainInvariant_univ _) hneB hMapBG
    rw [colorIsoCoset_one] at htA_ev htB_ev
    have hcardA : (Finset.univ : Finset (Fin ((2 * n + 2) ^ d))).card ^ (c + 1) =
        (2 * n + 2) ^ (d * (c + 1)) := by
      simp only [Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have hcardB : (Finset.univ : Finset (Fin ((2 * n + 2) ^ 2))).card ^ (c + 1) =
        (2 * n + 2) ^ (2 * (c + 1)) := by
      simp only [Finset.card_univ, Fintype.card_fin, ← pow_mul]
    rw [hcardA] at htA_L
    rw [hcardB] at htB_L
    exact ⟨⟨tA, htA_ev, htA_L⟩, ⟨tB, htB_ev, htB_L⟩⟩

/-! ## Section 5: Concrete Non-Vacuity & Sharpness Witnesses (`K_4`, `Q_3`, `K_{3,3}` vs. `Prism_3`, `K_5`) -/

/-- Exact order of `graphAut (completeGraph (Fin n))` is `n!`. -/
theorem card_graphAut_completeGraph (n : ℕ) :
    Nat.card (graphAut (SimpleGraph.completeGraph (Fin n))) = n.factorial := by
  have htop : graphAut (SimpleGraph.completeGraph (Fin n)) = ⊤ := by
    ext g
    simp [graphAut, SimpleGraph.completeGraph]
  rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-- Canonical split `Fin 2 ⊕ Fin m ≃ Fin (m + 2)` separating `{0, 1}` from the remaining `m`
vertices. -/
private def fin2SumEquiv (m : ℕ) : Fin 2 ⊕ Fin m ≃ Fin (m + 2) where
  toFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr j => ⟨j.val + 2, by omega⟩
  invFun x :=
    if h : x.val < 2 then Sum.inl ⟨x.val, h⟩ else Sum.inr ⟨x.val - 2, by omega⟩
  left_inv
    | Sum.inl i => by simp [i.isLt]
    | Sum.inr j => by
        have h : ¬ (j.val + 2 < 2) := by omega
        simp [h]
  right_inv x := by
    by_cases h : x.val < 2
    · simp [h]
    · simp only [h, dite_false]
      have h2 : 2 ≤ x.val := Nat.le_of_not_lt h
      exact Fin.ext (show x.val - 2 + 2 = x.val by omega)

/-- Exact order of `edgeAut (completeGraph (Fin (m + 2))) 0 1` is `2 * m!`. -/
theorem card_edgeAut_completeGraph (m : ℕ) :
    Nat.card (edgeAut (SimpleGraph.completeGraph (Fin (m + 2))) 0 1) = 2 * m.factorial := by
  let eSplit := fin2SumEquiv m
  let mk : Equiv.Perm (Fin 2) × Equiv.Perm (Fin m) →
      edgeAut (SimpleGraph.completeGraph (Fin (m + 2))) 0 1 := fun ⟨τ, p⟩ =>
    let g : Equiv.Perm (Fin (m + 2)) := Equiv.permCongr eSplit (Equiv.sumCongr τ p)
    have h01 : (g 0 = 0 ∧ g 1 = 1) ∨ (g 0 = 1 ∧ g 1 = 0) := by
      have h0 : g 0 = eSplit (Sum.inl (τ 0)) := by
        change eSplit (Equiv.sumCongr τ p (eSplit.symm 0)) = eSplit (Sum.inl (τ 0))
        have hs0 : eSplit.symm 0 = Sum.inl 0 := by simp [eSplit, fin2SumEquiv]
        rw [hs0]; rfl
      have h1 : g 1 = eSplit (Sum.inl (τ 1)) := by
        change eSplit (Equiv.sumCongr τ p (eSplit.symm 1)) = eSplit (Sum.inl (τ 1))
        have hs1 : eSplit.symm 1 = Sum.inl 1 := by simp [eSplit, fin2SumEquiv]
        rw [hs1]; rfl
      have hτ0 : τ 0 = 0 ∨ τ 0 = 1 := by generalize τ 0 = z; fin_cases z <;> simp
      rcases hτ0 with hτ00 | hτ01
      · have hτ1 : τ 1 = 1 := by
          have hne : τ 1 ≠ 0 := fun h => by
            have := τ.injective (h.trans hτ00.symm); exact absurd this (by decide)
          generalize τ 1 = z at hne ⊢; fin_cases z <;> simp_all
        left
        refine ⟨by rw [h0, hτ00]; exact Fin.ext rfl, by rw [h1, hτ1]; exact Fin.ext rfl⟩
      · have hτ1 : τ 1 = 0 := by
          have hne : τ 1 ≠ 1 := fun h => by
            have := τ.injective (h.trans hτ01.symm); exact absurd this (by decide)
          generalize τ 1 = z at hne ⊢; fin_cases z <;> simp_all
        right
        refine ⟨by rw [h0, hτ01]; exact Fin.ext rfl, by rw [h1, hτ1]; exact Fin.ext rfl⟩
    ⟨g, ⟨fun a b => by simp [SimpleGraph.completeGraph], h01⟩⟩
  have hinj : Function.Injective mk := by
    rintro ⟨τ₁, p₁⟩ ⟨τ₂, p₂⟩ heq
    have hval : Equiv.permCongr eSplit (Equiv.sumCongr τ₁ p₁) =
        Equiv.permCongr eSplit (Equiv.sumCongr τ₂ p₂) := congrArg Subtype.val heq
    have hsum : Equiv.sumCongr τ₁ p₁ = Equiv.sumCongr τ₂ p₂ :=
      (Equiv.permCongr eSplit).injective hval
    refine Prod.ext (Equiv.ext fun i => ?_) (Equiv.ext fun j => ?_)
    · have := congrArg (fun q : Equiv.Perm (Fin 2 ⊕ Fin m) => q (Sum.inl i)) hsum
      simpa using this
    · have := congrArg (fun q : Equiv.Perm (Fin 2 ⊕ Fin m) => q (Sum.inr j)) hsum
      simpa using this
  have hsurj : Function.Surjective mk := by
    intro g
    have hlt2 : ∀ i : Fin 2, (g.1 (eSplit (Sum.inl i))).val < 2 := fun i => by
      fin_cases i
      · rcases g.2.2 with ⟨h0, _⟩ | ⟨h0, _⟩
        · change (g.1 0).val < 2; rw [h0]; simp
        · change (g.1 0).val < 2; rw [h0]; simp
      · rcases g.2.2 with ⟨_, h1⟩ | ⟨_, h1⟩
        · change (g.1 1).val < 2; rw [h1]; simp
        · change (g.1 1).val < 2; rw [h1]; simp
    have hge2 : ∀ j : Fin m, 2 ≤ (g.1 (eSplit (Sum.inr j))).val := fun j => by
      by_contra hlt
      have h01 : g.1 (eSplit (Sum.inr j)) = 0 ∨ g.1 (eSplit (Sum.inr j)) = 1 := by
        rcases (show (g.1 (eSplit (Sum.inr j))).val = 0 ∨
          (g.1 (eSplit (Sum.inr j))).val = 1 by omega) with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      rcases g.2.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h01 with hj0 | hj1
      · have := congrArg Fin.val (g.1.injective (hj0.trans h0.symm)); simp [eSplit, fin2SumEquiv] at this
      · have := congrArg Fin.val (g.1.injective (hj1.trans h1.symm)); simp [eSplit, fin2SumEquiv] at this
      · have := congrArg Fin.val (g.1.injective (hj0.trans h1.symm)); simp [eSplit, fin2SumEquiv] at this
      · have := congrArg Fin.val (g.1.injective (hj1.trans h0.symm)); simp [eSplit, fin2SumEquiv] at this
    let τf : Fin 2 → Fin 2 := fun i => ⟨(g.1 (eSplit (Sum.inl i))).val, hlt2 i⟩
    have hτ_inj : Function.Injective τf := fun i₁ i₂ h => by
      have hv : (g.1 (eSplit (Sum.inl i₁))).val = (g.1 (eSplit (Sum.inl i₂))).val := by
        simpa [τf] using congrArg Fin.val h
      have h2 := eSplit.injective (g.1.injective (Fin.ext hv))
      exact Sum.inl.inj h2
    let τ : Equiv.Perm (Fin 2) := Equiv.ofBijective τf (Finite.injective_iff_bijective.mp hτ_inj)
    let pf : Fin m → Fin m := fun j => ⟨(g.1 (eSplit (Sum.inr j))).val - 2, by
      have := hge2 j; omega⟩
    have hp_inj : Function.Injective pf := fun j₁ j₂ h => by
      have hge₁ := hge2 j₁
      have hge₂ := hge2 j₂
      have hv : (g.1 (eSplit (Sum.inr j₁))).val = (g.1 (eSplit (Sum.inr j₂))).val := by
        have := congrArg Fin.val h; dsimp only [pf] at this; omega
      have h2 := eSplit.injective (g.1.injective (Fin.ext hv))
      exact Sum.inr.inj h2
    let p : Equiv.Perm (Fin m) := Equiv.ofBijective pf (Finite.injective_iff_bijective.mp hp_inj)
    refine ⟨(τ, p), Subtype.ext (Equiv.ext fun x => ?_)⟩
    change eSplit (Equiv.sumCongr τ p (eSplit.symm x)) = g.1 x
    rcases hx : eSplit.symm x with i | j
    · have hx' : x = eSplit (Sum.inl i) := (eSplit.symm_apply_eq.mp hx)
      rw [hx']; apply Fin.ext; rfl
    · have hx' : x = eSplit (Sum.inr j) := (eSplit.symm_apply_eq.mp hx)
      rw [hx']; apply Fin.ext
      have hge := hge2 j
      show (g.1 (eSplit (Sum.inr j))).val - 2 + 2 = (g.1 (eSplit (Sum.inr j))).val
      omega
  let eBij : Equiv.Perm (Fin 2) × Equiv.Perm (Fin m) ≃
      edgeAut (SimpleGraph.completeGraph (Fin (m + 2))) 0 1 :=
    Equiv.ofBijective mk ⟨hinj, hsurj⟩
  rw [← Nat.card_congr eBij, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  rfl

/-- **Concrete Trivalent Witness 1 (`K_4`):** `K_4` is connected and 3-regular with
`|Aut_e(K_4)| = 4 = 2²`, `|Aut(K_4)| = 24`, and `IsPGroup 2 (edgeAut K_4 0 1)`. -/
theorem witness_K4_trivalent :
    let K4 := SimpleGraph.completeGraph (Fin 4)
    HasMaxDegree K4 3 ∧ K4.Connected ∧ K4.Adj 0 1 ∧
    Nat.card (edgeAut K4 0 1) = 4 ∧
    Nat.card (graphAut K4) = 24 ∧
    IsPGroup 2 (edgeAut K4 0 1) := by
  let K4 := SimpleGraph.completeGraph (Fin 4)
  have hdeg : HasMaxDegree K4 3 := fun v => by
    simp [K4, SimpleGraph.neighborFinset_top, Finset.card_compl]
  have hconn : K4.Connected := ⟨fun a b => by
    by_cases h : a = b
    · subst h; exact SimpleGraph.Reachable.refl a
    · exact (show K4.Adj a b from h).reachable⟩
  have huv : K4.Adj 0 1 := by decide
  have hedge : Nat.card (edgeAut K4 0 1) = 4 := by
    rw [show K4 = SimpleGraph.completeGraph (Fin 4) from rfl, card_edgeAut_completeGraph 2]
    rfl
  have haut : Nat.card (graphAut K4) = 24 := by
    rw [show K4 = SimpleGraph.completeGraph (Fin 4) from rfl, card_graphAut_completeGraph 4]
    rfl
  exact ⟨hdeg, hconn, huv, hedge, haut, (luks82_trivalent_aut_edge_is_two_group K4 hconn huv hdeg).1⟩

/-- The `3`-cube graph `Q_3` on `Fin 8`, where `a` and `b` are adjacent iff `a.val ^^^ b.val ∈ {1, 2, 4}`. -/
def cubeGraphQ3 : SimpleGraph (Fin 8) where
  Adj a b := a.val ^^^ b.val = 1 ∨ a.val ^^^ b.val = 2 ∨ a.val ^^^ b.val = 4
  symm := ⟨fun _ _ h => by
    rw [Nat.xor_comm]
    exact h⟩
  loopless := ⟨fun _ h => by
    simp [Nat.xor_self] at h⟩

/-- Decidability of adjacency in `cubeGraphQ3`. -/
instance : DecidableRel cubeGraphQ3.Adj := fun a b =>
  inferInstanceAs (Decidable (a.val ^^^ b.val = 1 ∨ a.val ^^^ b.val = 2 ∨ a.val ^^^ b.val = 4))

/-- Helper: bit `k` of a vertex `v : Fin 8` in `Q_3`. -/
private def q3Bit (v : Fin 8) (k : Fin 3) : Bool :=
  (v.val >>> k.val) % 2 == 1

/-- Reconstruct a vertex `Fin 8` from its 3 bits. -/
private def q3FromBits (f : Fin 3 → Bool) : Fin 8 :=
  ⟨(if f 0 then 1 else 0) + 2 * (if f 1 then 1 else 0) + 4 * (if f 2 then 1 else 0), by
    cases f 0 <;> cases f 1 <;> cases f 2 <;> decide⟩

private theorem q3Bit_zero (j : Fin 3) : q3Bit 0 j = false := by revert j; decide

private theorem q3Bit_one (j : Fin 3) : q3Bit 1 j = decide (j = 0) := by revert j; decide

private theorem q3Bit_fromBits (f : Fin 3 → Bool) (k : Fin 3) : q3Bit (q3FromBits f) k = f k := by
  have haux : ∀ (b0 b1 b2 : Bool) (k : Fin 3),
      q3Bit (q3FromBits fun i => if i = 0 then b0 else if i = 1 then b1 else b2) k =
        (if k = 0 then b0 else if k = 1 then b1 else b2) := by decide
  have hfun : f = (fun i => if i = 0 then f 0 else if i = 1 then f 1 else f 2) := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  conv_lhs => rw [hfun]
  rw [haux]
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

private theorem q3FromBits_bit (v : Fin 8) : q3FromBits (q3Bit v) = v := by revert v; decide

private theorem q3Adj_iff_unique_bit (a b : Fin 8) :
    cubeGraphQ3.Adj a b ↔ ∃! k : Fin 3, q3Bit a k ≠ q3Bit b k := by
  have hbool : ∀ x y : Fin 8, cubeGraphQ3.Adj x y ↔
      ((q3Bit x 0 != q3Bit y 0 && q3Bit x 1 == q3Bit y 1 && q3Bit x 2 == q3Bit y 2) ||
       (q3Bit x 0 == q3Bit y 0 && q3Bit x 1 != q3Bit y 1 && q3Bit x 2 == q3Bit y 2) ||
       (q3Bit x 0 == q3Bit y 0 && q3Bit x 1 == q3Bit y 1 && q3Bit x 2 != q3Bit y 2)) = true := by
    decide
  rw [hbool a b]
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ((⟨⟨h0, h1⟩, h2⟩ | ⟨⟨h0, h1⟩, h2⟩) | ⟨⟨h0, h1⟩, h2⟩)
    · refine ⟨0, h0, fun j hj => ?_⟩
      match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => exact absurd h1 hj
      | ⟨2, _⟩ => exact absurd h2 hj
    · refine ⟨1, h1, fun j hj => ?_⟩
      match j with
      | ⟨0, _⟩ => exact absurd h0 hj
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => exact absurd h2 hj
    · refine ⟨2, h2, fun j hj => ?_⟩
      match j with
      | ⟨0, _⟩ => exact absurd h0 hj
      | ⟨1, _⟩ => exact absurd h1 hj
      | ⟨2, _⟩ => rfl
  · rintro ⟨k, hk, huniq⟩
    match k with
    | ⟨0, _⟩ =>
      left; left
      exact ⟨⟨hk, by by_contra h; exact absurd (huniq 1 h) (by decide +revert)⟩,
        by by_contra h; exact absurd (huniq 2 h) (by decide +revert)⟩
    | ⟨1, _⟩ =>
      left; right
      exact ⟨⟨by by_contra h; exact absurd (huniq 0 h) (by decide +revert), hk⟩,
        by by_contra h; exact absurd (huniq 2 h) (by decide +revert)⟩
    | ⟨2, _⟩ =>
      right
      exact ⟨⟨by by_contra h; exact absurd (huniq 0 h) (by decide +revert),
        by by_contra h; exact absurd (huniq 1 h) (by decide +revert)⟩, hk⟩

private def q3MkAut (tp : (Fin 3 → Bool) × Equiv.Perm (Fin 3)) : graphAut cubeGraphQ3 :=
  let t := tp.1
  let π := tp.2
  let p : Equiv.Perm (Fin 8) :=
    { toFun := fun v => q3FromBits (fun k => xor (t k) (q3Bit v (π⁻¹ k)))
      invFun := fun v => q3FromBits (fun k => xor (t (π k)) (q3Bit v (π k)))
      left_inv := fun v => by
        dsimp only
        conv_rhs => rw [← q3FromBits_bit v]
        congr 1; funext k
        rw [q3Bit_fromBits, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        cases t (π k) <;> cases q3Bit v k <;> rfl
      right_inv := fun v => by
        dsimp only
        conv_rhs => rw [← q3FromBits_bit v]
        congr 1; funext k
        rw [q3Bit_fromBits, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        cases t k <;> cases q3Bit v k <;> rfl }
  ⟨p, fun a b => by
    rw [q3Adj_iff_unique_bit, q3Adj_iff_unique_bit]
    have hdiff : ∀ k : Fin 3, (q3Bit (p a) k ≠ q3Bit (p b) k) ↔
        (q3Bit a (π⁻¹ k) ≠ q3Bit b (π⁻¹ k)) := fun k => by
      simp only [p, Equiv.coe_fn_mk, q3Bit_fromBits]
      cases t k <;> cases q3Bit a (π⁻¹ k) <;> cases q3Bit b (π⁻¹ k) <;> decide
    constructor
    · rintro ⟨k, hk, huniq⟩
      refine ⟨π⁻¹ k, (hdiff k).mp hk, fun j hj => ?_⟩
      have h1 : π j = k :=
        huniq (π j) ((hdiff (π j)).mpr (by simpa [Equiv.Perm.inv_def] using hj))
      rw [← h1, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    · rintro ⟨k, hk, huniq⟩
      refine ⟨π k, (hdiff (π k)).mpr (by simpa [Equiv.Perm.inv_def] using hk), fun j hj => ?_⟩
      have h1 : π⁻¹ j = k := huniq (π⁻¹ j) ((hdiff j).mp hj)
      rw [← h1, Equiv.Perm.inv_def, Equiv.apply_symm_apply]⟩

private theorem q3MkAut_bit (t : Fin 3 → Bool) (π : Equiv.Perm (Fin 3)) (v : Fin 8) (k : Fin 3) :
    q3Bit ((q3MkAut (t, π)).1 v) k = xor (t k) (q3Bit v (π⁻¹ k)) := by
  change q3Bit (q3FromBits (fun j => xor (t j) (q3Bit v (π⁻¹ j)))) k = _
  exact q3Bit_fromBits _ k

private theorem q3MkAut_injective : Function.Injective q3MkAut := by
  rintro ⟨t₁, π₁⟩ ⟨t₂, π₂⟩ heq
  have hval : (q3MkAut (t₁, π₁)).1 = (q3MkAut (t₂, π₂)).1 := congrArg Subtype.val heq
  have ht : t₁ = t₂ := by
    funext k
    have h0 := congrArg (fun p : Equiv.Perm (Fin 8) => q3Bit (p 0) k) hval
    rw [q3MkAut_bit, q3MkAut_bit, q3Bit_zero, q3Bit_zero] at h0
    simpa using h0
  subst ht
  have hπ : π₁ = π₂ := by
    apply Equiv.ext; intro j
    let ej : Fin 8 := q3FromBits (fun k => decide (k = j))
    have h1 := congrArg (fun p : Equiv.Perm (Fin 8) => q3Bit (p ej) (π₁ j)) hval
    rw [q3MkAut_bit, q3MkAut_bit] at h1
    have hLHS : q3Bit ej (π₁⁻¹ (π₁ j)) = true := by
      simp [ej, q3Bit_fromBits, Equiv.Perm.inv_def]
    have hRHS : q3Bit ej (π₂⁻¹ (π₁ j)) = decide (π₂⁻¹ (π₁ j) = j) := by
      simp [ej, q3Bit_fromBits]
    rw [hLHS, hRHS] at h1
    have htrue : decide (π₂⁻¹ (π₁ j) = j) = true := by
      generalize t₁ (π₁ j) = b at h1
      generalize decide (π₂⁻¹ (π₁ j) = j) = c at h1 ⊢
      cases b <;> cases c <;> simp_all
    have hinv := of_decide_eq_true htrue
    calc
      π₁ j = π₂ (π₂⁻¹ (π₁ j)) := (π₂.apply_symm_apply _).symm
      _ = π₂ j := by rw [hinv]
  exact Prod.ext rfl hπ

private theorem q3MkAut_surjective : Function.Surjective q3MkAut := by
  intro g
  let t : Fin 3 → Bool := q3Bit (g.1 0)
  let basisV : Fin 3 → Fin 8 := fun k => q3FromBits (fun i => decide (i = k))
  have hadj0 : ∀ k : Fin 3, cubeGraphQ3.Adj 0 (basisV k) := by decide
  have huniq_bit : ∀ k : Fin 3, ∃! j : Fin 3, q3Bit (g.1 0) j ≠ q3Bit (g.1 (basisV k)) j :=
    fun k => (q3Adj_iff_unique_bit _ _).mp ((g.2 0 (basisV k)).mpr (hadj0 k))
  let πfun : Fin 3 → Fin 3 := fun k => (huniq_bit k).choose
  have hπ_spec : ∀ k : Fin 3, q3Bit (g.1 0) (πfun k) ≠ q3Bit (g.1 (basisV k)) (πfun k) ∧
      ∀ j : Fin 3, q3Bit (g.1 0) j ≠ q3Bit (g.1 (basisV k)) j → j = πfun k :=
    fun k => (huniq_bit k).choose_spec
  have hπ_inj : Function.Injective πfun := by
    intro k₁ k₂ h12
    have hsame : g.1 (basisV k₁) = g.1 (basisV k₂) := by
      rw [← q3FromBits_bit (g.1 (basisV k₁)), ← q3FromBits_bit (g.1 (basisV k₂))]
      congr 1; funext j
      by_cases hj : j = πfun k₁
      · subst hj
        have h1 := (hπ_spec k₁).1
        have h2 : q3Bit (g.1 0) (πfun k₁) ≠ q3Bit (g.1 (basisV k₂)) (πfun k₁) := by
          rw [h12]; exact (hπ_spec k₂).1
        generalize q3Bit (g.1 0) (πfun k₁) = b0 at h1 h2
        generalize q3Bit (g.1 (basisV k₁)) (πfun k₁) = b1 at h1 ⊢
        generalize q3Bit (g.1 (basisV k₂)) (πfun k₁) = b2 at h2 ⊢
        cases b0 <;> cases b1 <;> cases b2 <;> simp_all
      · have h1 : q3Bit (g.1 0) j = q3Bit (g.1 (basisV k₁)) j := by
          by_contra hne; exact hj ((hπ_spec k₁).2 j hne)
        have h2 : q3Bit (g.1 0) j = q3Bit (g.1 (basisV k₂)) j := by
          by_contra hne; exact hj (((hπ_spec k₂).2 j hne).trans h12.symm)
        exact h1.symm.trans h2
    have hb_eq : basisV k₁ = basisV k₂ := g.1.injective hsame
    have hbit := congrArg (fun v => q3Bit v k₁) hb_eq
    simp only [basisV, q3Bit_fromBits, decide_true] at hbit
    exact of_decide_eq_true hbit.symm
  let π : Equiv.Perm (Fin 3) := Equiv.ofBijective πfun (Finite.injective_iff_bijective.mp hπ_inj)
  let hAut : graphAut cubeGraphQ3 := (q3MkAut (t, π))⁻¹ * g
  have hh0 : hAut.1 0 = 0 := by
    change (q3MkAut (t, π)).1⁻¹ (g.1 0) = 0
    apply (q3MkAut (t, π)).1.injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rw [← q3FromBits_bit (g.1 0), ← q3FromBits_bit ((q3MkAut (t, π)).1 0)]
    congr 1; funext k
    rw [q3MkAut_bit, q3Bit_zero]
    simp [t]
  have hh_basis : ∀ k : Fin 3, hAut.1 (basisV k) = basisV k := by
    intro k
    change (q3MkAut (t, π)).1⁻¹ (g.1 (basisV k)) = basisV k
    apply (q3MkAut (t, π)).1.injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rw [← q3FromBits_bit (g.1 (basisV k)), ← q3FromBits_bit ((q3MkAut (t, π)).1 (basisV k))]
    congr 1; funext j
    rw [q3MkAut_bit]
    have hbj : q3Bit (basisV k) (π⁻¹ j) = decide (π⁻¹ j = k) := q3Bit_fromBits _ _
    rw [hbj]
    by_cases hj : j = π k
    · subst hj
      have h1 : q3Bit (g.1 0) (π k) ≠ q3Bit (g.1 (basisV k)) (π k) := (hπ_spec k).1
      have h2 : π⁻¹ (π k) = k := π.symm_apply_apply k
      rw [h2, decide_eq_true rfl]
      dsimp only [t]
      generalize q3Bit (g.1 0) (π k) = b0 at h1 ⊢
      generalize q3Bit (g.1 (basisV k)) (π k) = b1 at h1 ⊢
      cases b0 <;> cases b1 <;> simp_all
    · have h1 : q3Bit (g.1 0) j = q3Bit (g.1 (basisV k)) j := by
        by_contra hne; exact hj ((hπ_spec k).2 j hne)
      have h2 : π⁻¹ j ≠ k := fun h => hj (by rw [← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply])
      rw [decide_eq_false h2]
      simpa [t] using h1.symm
  have hh_eq_one : hAut.1 = 1 := by
    have hh1 : hAut.1 1 = 1 := hh_basis 0
    have hh2 : hAut.1 2 = 2 := hh_basis 1
    have hh4 : hAut.1 4 = 4 := hh_basis 2
    have h3 : hAut.1 3 = 3 := by
      have ha1 : cubeGraphQ3.Adj 1 (hAut.1 3) := by rw [← hh1]; exact (hAut.2 1 3).mpr (by decide)
      have ha2 : cubeGraphQ3.Adj 2 (hAut.1 3) := by rw [← hh2]; exact (hAut.2 2 3).mpr (by decide)
      have hne0 : hAut.1 3 ≠ 0 := fun h => absurd (hAut.1.injective (h.trans hh0.symm)) (by decide)
      have huniq : ∀ x : Fin 8, cubeGraphQ3.Adj 1 x → cubeGraphQ3.Adj 2 x → x ≠ 0 → x = 3 := by
        decide
      exact huniq (hAut.1 3) ha1 ha2 hne0
    have h5 : hAut.1 5 = 5 := by
      have ha1 : cubeGraphQ3.Adj 1 (hAut.1 5) := by rw [← hh1]; exact (hAut.2 1 5).mpr (by decide)
      have ha4 : cubeGraphQ3.Adj 4 (hAut.1 5) := by rw [← hh4]; exact (hAut.2 4 5).mpr (by decide)
      have hne0 : hAut.1 5 ≠ 0 := fun h => absurd (hAut.1.injective (h.trans hh0.symm)) (by decide)
      have huniq : ∀ x : Fin 8, cubeGraphQ3.Adj 1 x → cubeGraphQ3.Adj 4 x → x ≠ 0 → x = 5 := by
        decide
      exact huniq (hAut.1 5) ha1 ha4 hne0
    have h6 : hAut.1 6 = 6 := by
      have ha2 : cubeGraphQ3.Adj 2 (hAut.1 6) := by rw [← hh2]; exact (hAut.2 2 6).mpr (by decide)
      have ha4 : cubeGraphQ3.Adj 4 (hAut.1 6) := by rw [← hh4]; exact (hAut.2 4 6).mpr (by decide)
      have hne0 : hAut.1 6 ≠ 0 := fun h => absurd (hAut.1.injective (h.trans hh0.symm)) (by decide)
      have huniq : ∀ x : Fin 8, cubeGraphQ3.Adj 2 x → cubeGraphQ3.Adj 4 x → x ≠ 0 → x = 6 := by
        decide
      exact huniq (hAut.1 6) ha2 ha4 hne0
    have h7 : hAut.1 7 = 7 := by
      have ha3 : cubeGraphQ3.Adj 3 (hAut.1 7) := by rw [← h3]; exact (hAut.2 3 7).mpr (by decide)
      have ha5 : cubeGraphQ3.Adj 5 (hAut.1 7) := by rw [← h5]; exact (hAut.2 5 7).mpr (by decide)
      have hne1 : hAut.1 7 ≠ 1 := fun h => absurd (hAut.1.injective (h.trans hh1.symm)) (by decide)
      have huniq : ∀ x : Fin 8, cubeGraphQ3.Adj 3 x → cubeGraphQ3.Adj 5 x → x ≠ 1 → x = 7 := by
        decide
      exact huniq (hAut.1 7) ha3 ha5 hne1
    apply Equiv.ext; intro x
    match x with
    | ⟨0, _⟩ => exact hh0
    | ⟨1, _⟩ => exact hh1
    | ⟨2, _⟩ => exact hh2
    | ⟨3, _⟩ => exact h3
    | ⟨4, _⟩ => exact hh4
    | ⟨5, _⟩ => exact h5
    | ⟨6, _⟩ => exact h6
    | ⟨7, _⟩ => exact h7
  refine ⟨(t, π), ?_⟩
  have h1 : hAut = 1 := Subtype.ext hh_eq_one
  exact inv_mul_eq_one.mp h1

private theorem card_edgeAut_cubeGraphQ3 : Nat.card (edgeAut cubeGraphQ3 0 1) = 4 := by
  let mkEdge : Bool × Bool → edgeAut cubeGraphQ3 0 1 := fun ⟨b0, bswap⟩ =>
    let t : Fin 3 → Bool := fun k => if k = 0 then b0 else false
    let π : Equiv.Perm (Fin 3) := if bswap then Equiv.swap 1 2 else 1
    ⟨(q3MkAut (t, π)).1, ⟨(q3MkAut (t, π)).2, by
      have h0_eq : (q3MkAut (t, π)).1 0 = if b0 then 1 else 0 := by
        rw [← q3FromBits_bit ((q3MkAut (t, π)).1 0)]
        have hfun : q3Bit ((q3MkAut (t, π)).1 0) = t := by
          funext k; rw [q3MkAut_bit, q3Bit_zero]; simp
        rw [hfun]
        cases b0 <;> decide
      have h1_eq : (q3MkAut (t, π)).1 1 = if b0 then 0 else 1 := by
        rw [← q3FromBits_bit ((q3MkAut (t, π)).1 1)]
        have hpi0 : π⁻¹ 0 = 0 := by
          cases bswap <;> simp [π, Equiv.swap_apply_of_ne_of_ne]
        have hpi1 : π⁻¹ 1 = if bswap then 2 else 1 := by cases bswap <;> simp [π]
        have hpi2 : π⁻¹ 2 = if bswap then 1 else 2 := by cases bswap <;> simp [π]
        have hfun : q3Bit ((q3MkAut (t, π)).1 1) = fun k => if k = 0 then !b0 else false := by
          funext k
          rw [q3MkAut_bit]
          match k with
          | ⟨0, _⟩ =>
            change xor (t 0) (q3Bit 1 (π⁻¹ 0)) = !b0
            rw [hpi0]; cases b0 <;> decide
          | ⟨1, _⟩ =>
            change xor (t 1) (q3Bit 1 (π⁻¹ 1)) = false
            rw [hpi1]; cases bswap <;> simp [t, q3Bit_one]
          | ⟨2, _⟩ =>
            change xor (t 2) (q3Bit 1 (π⁻¹ 2)) = false
            rw [hpi2]; cases bswap <;> simp [t, q3Bit_one]
        rw [hfun]
        cases b0 <;> decide
      cases b0
      · left; simpa using And.intro h0_eq h1_eq
      · right; simpa using And.intro h0_eq h1_eq⟩⟩
  have hinj : Function.Injective mkEdge := by
    rintro ⟨b0, b1⟩ ⟨c0, c1⟩ h
    have hval : (mkEdge (b0, b1)).1 = (mkEdge (c0, c1)).1 := congrArg Subtype.val h
    have hmk : q3MkAut (fun k => if k = 0 then b0 else false, if b1 then Equiv.swap 1 2 else 1) =
        q3MkAut (fun k => if k = 0 then c0 else false, if c1 then Equiv.swap 1 2 else 1) :=
      Subtype.ext hval
    have hpair := q3MkAut_injective hmk
    have hb0 : b0 = c0 := by
      have := congrArg (fun x => x.1 0) hpair; simpa using this
    have hb1 : b1 = c1 := by
      have h1 := congrArg (fun x => x.2 1) hpair
      cases b1 <;> cases c1
      · rfl
      · simp at h1
      · simp at h1
      · rfl
    exact Prod.ext hb0 hb1
  have hsurj : Function.Surjective mkEdge := by
    intro g
    obtain ⟨⟨t, π⟩, htp⟩ := q3MkAut_surjective ⟨g.1, g.2.1⟩
    have hval : (q3MkAut (t, π)).1 = g.1 := congrArg Subtype.val htp
    have ht1 : t 1 = false := by
      have h0 : g.1 0 = 0 ∨ g.1 0 = 1 := by rcases g.2.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      have hbit : q3Bit (g.1 0) 1 = false := by rcases h0 with h | h <;> rw [h] <;> decide
      have h1 := congrArg (fun p : Equiv.Perm (Fin 8) => q3Bit (p 0) 1) hval
      rw [q3MkAut_bit, q3Bit_zero, hbit] at h1
      simpa using h1
    have ht2 : t 2 = false := by
      have h0 : g.1 0 = 0 ∨ g.1 0 = 1 := by rcases g.2.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      have hbit : q3Bit (g.1 0) 2 = false := by rcases h0 with h | h <;> rw [h] <;> decide
      have h1 := congrArg (fun p : Equiv.Perm (Fin 8) => q3Bit (p 0) 2) hval
      rw [q3MkAut_bit, q3Bit_zero, hbit] at h1
      simpa using h1
    have hπ0 : π 0 = 0 := by
      have h10 : g.1 1 = 1 ∨ g.1 1 = 0 := by rcases g.2.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
      have hbit1 : q3Bit (g.1 1) 1 = false := by rcases h10 with h | h <;> rw [h] <;> decide
      have hbit2 : q3Bit (g.1 1) 2 = false := by rcases h10 with h | h <;> rw [h] <;> decide
      have h1 := congrArg (fun p : Equiv.Perm (Fin 8) => q3Bit (p 1) 1) hval
      have h2 := congrArg (fun p : Equiv.Perm (Fin 8) => q3Bit (p 1) 2) hval
      rw [q3MkAut_bit, ht1, hbit1, Bool.false_xor] at h1
      rw [q3MkAut_bit, ht2, hbit2, Bool.false_xor] at h2
      have hne1 : π⁻¹ 1 ≠ 0 := fun h => by rw [h] at h1; revert h1; decide
      have hne2 : π⁻¹ 2 ≠ 0 := fun h => by rw [h] at h2; revert h2; decide
      have hinv0 : π⁻¹ 0 = 0 := by
        by_contra h
        have h0eq : π 0 ≠ 0 := fun hp0 =>
          h (calc π⁻¹ 0 = π⁻¹ (π 0) := by rw [hp0]
            _ = 0 := π.symm_apply_apply 0)
        have hfin : ∀ z : Fin 3, z ≠ 0 → z = 1 ∨ z = 2 := by decide
        rcases hfin (π 0) h0eq with hp1 | hp2
        · exact hne1 (by rw [← hp1, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
        · exact hne2 (by rw [← hp2, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
      calc
        π 0 = π (π⁻¹ 0) := by rw [hinv0]
        _ = 0 := π.apply_symm_apply 0
    have hπ_eq : π = 1 ∨ π = Equiv.swap 1 2 := by
      by_cases h1 : π 1 = 1
      · left
        have h2 : π 2 = 2 := by
          have h20 : π 2 ≠ 0 := fun h => absurd (π.injective (h.trans hπ0.symm)) (by decide)
          have h21 : π 2 ≠ 1 := fun h => absurd (π.injective (h.trans h1.symm)) (by decide)
          have hfin : ∀ z : Fin 3, z ≠ 0 → z ≠ 1 → z = 2 := by decide
          exact hfin (π 2) h20 h21
        apply Equiv.ext; intro k
        match k with
        | ⟨0, _⟩ => exact hπ0
        | ⟨1, _⟩ => exact h1
        | ⟨2, _⟩ => exact h2
      · right
        have h12 : π 1 = 2 := by
          have h10 : π 1 ≠ 0 := fun h => absurd (π.injective (h.trans hπ0.symm)) (by decide)
          have hfin : ∀ z : Fin 3, z ≠ 0 → z ≠ 1 → z = 2 := by decide
          exact hfin (π 1) h10 h1
        have h21 : π 2 = 1 := by
          have h20 : π 2 ≠ 0 := fun h => absurd (π.injective (h.trans hπ0.symm)) (by decide)
          have h22 : π 2 ≠ 2 := fun h => absurd (π.injective (h.trans h12.symm)) (by decide)
          have hfin : ∀ z : Fin 3, z ≠ 0 → z ≠ 2 → z = 1 := by decide
          exact hfin (π 2) h20 h22
        apply Equiv.ext; intro k
        match k with
        | ⟨0, _⟩ => exact hπ0
        | ⟨1, _⟩ => exact h12
        | ⟨2, _⟩ => exact h21
    have ht_eq : t = fun k => if k = 0 then t 0 else false := by
      funext k
      match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => exact ht1
      | ⟨2, _⟩ => exact ht2
    rcases hπ_eq with hπ1 | hπs
    · refine ⟨(t 0, false), Subtype.ext ?_⟩
      change (q3MkAut (fun k => if k = 0 then t 0 else false, 1)).1 = g.1
      rw [← ht_eq, ← hπ1, hval]
    · refine ⟨(t 0, true), Subtype.ext ?_⟩
      change (q3MkAut (fun k => if k = 0 then t 0 else false, Equiv.swap 1 2)).1 = g.1
      rw [← ht_eq, ← hπs, hval]
  let eE : Bool × Bool ≃ edgeAut cubeGraphQ3 0 1 := Equiv.ofBijective mkEdge ⟨hinj, hsurj⟩
  rw [← Nat.card_congr eE, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- **Concrete Trivalent Witness 2 (`Q_3` Cube Graph):** `Q_3` is connected and 3-regular with
`|Aut_e(Q_3)| = 4 = 2²`, `|Aut(Q_3)| = 48`, and `IsPGroup 2 (edgeAut Q_3 0 1)`. -/
theorem witness_Q3_cube_trivalent :
    HasMaxDegree cubeGraphQ3 3 ∧ cubeGraphQ3.Connected ∧ cubeGraphQ3.Adj 0 1 ∧
    Nat.card (edgeAut cubeGraphQ3 0 1) = 4 ∧
    Nat.card (graphAut cubeGraphQ3) = 48 ∧
    IsPGroup 2 (edgeAut cubeGraphQ3 0 1) := by
  have hdeg : HasMaxDegree cubeGraphQ3 3 := by
    intro v
    fin_cases v <;> decide
  have hconn : cubeGraphQ3.Connected := by
    have h0 : ∀ v : Fin 8, cubeGraphQ3.Reachable 0 v := by
      intro v
      fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact (by decide : cubeGraphQ3.Adj 0 1).reachable
      · exact (by decide : cubeGraphQ3.Adj 0 2).reachable
      · exact (by decide : cubeGraphQ3.Adj 0 1).reachable.trans (by decide : cubeGraphQ3.Adj 1 3).reachable
      · exact (by decide : cubeGraphQ3.Adj 0 4).reachable
      · exact (by decide : cubeGraphQ3.Adj 0 1).reachable.trans (by decide : cubeGraphQ3.Adj 1 5).reachable
      · exact (by decide : cubeGraphQ3.Adj 0 2).reachable.trans (by decide : cubeGraphQ3.Adj 2 6).reachable
      · exact ((by decide : cubeGraphQ3.Adj 0 1).reachable.trans
          (by decide : cubeGraphQ3.Adj 1 3).reachable).trans (by decide : cubeGraphQ3.Adj 3 7).reachable
    exact ⟨fun a b => (h0 a).symm.trans (h0 b)⟩
  have huv : cubeGraphQ3.Adj 0 1 := by decide
  have haut_card : Nat.card (graphAut cubeGraphQ3) = 48 := by
    let eQ3 : (Fin 3 → Bool) × Equiv.Perm (Fin 3) ≃ graphAut cubeGraphQ3 :=
      Equiv.ofBijective q3MkAut ⟨q3MkAut_injective, q3MkAut_surjective⟩
    rw [← Nat.card_congr eQ3, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_perm, Fintype.card_fin]
    decide
  exact ⟨hdeg, hconn, huv, card_edgeAut_cubeGraphQ3, haut_card,
    (luks82_trivalent_aut_edge_is_two_group cubeGraphQ3 hconn huv hdeg).1⟩

/-- Complete bipartite graph `K_{3,3}` on `Fin 6`: vertices `{0, 1, 2}` adjacent to `{3, 4, 5}`. -/
def k33Graph : SimpleGraph (Fin 6) where
  Adj a b := (a.val < 3 ∧ 3 ≤ b.val) ∨ (3 ≤ a.val ∧ b.val < 3)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨fun _ h => by omega⟩

/-- Decidability of adjacency in `k33Graph`. -/
instance : DecidableRel k33Graph.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val < 3 ∧ 3 ≤ b.val) ∨ (3 ≤ a.val ∧ b.val < 3)))

/-- Triangular prism graph `Prism_3` on `Fin 6`: triangles `{0, 1, 2}` and `{3, 4, 5}` plus rung
matching `0-3`, `1-4`, `2-5`. -/
def triPrismGraph : SimpleGraph (Fin 6) where
  Adj a b :=
    (a ≠ b ∧ a.val < 3 ∧ b.val < 3) ∨
    (a ≠ b ∧ 3 ≤ a.val ∧ 3 ≤ b.val) ∨
    a.val + 3 = b.val ∨ b.val + 3 = a.val
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hne, h1, h2⟩ | ⟨hne, h1, h2⟩ | h | h
    · exact Or.inl ⟨hne.symm, h2, h1⟩
    · exact Or.inr (Or.inl ⟨hne.symm, h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨hne, _, _⟩ | ⟨hne, _, _⟩ | h | h
    · exact hne rfl
    · exact hne rfl
    · omega
    · omega⟩

/-- Decidability of adjacency in `triPrismGraph`. -/
instance : DecidableRel triPrismGraph.Adj := fun a b =>
  inferInstanceAs (Decidable (
    (a ≠ b ∧ a.val < 3 ∧ b.val < 3) ∨
    (a ≠ b ∧ 3 ≤ a.val ∧ 3 ≤ b.val) ∨
    a.val + 3 = b.val ∨ b.val + 3 = a.val))

/-- **Concrete Trivalent Witness 3 (`K_{3,3}` vs. `Prism_3`):** Both are 6-vertex connected
3-regular graphs with `2`-group edge stabilizers (`IsPGroup 2`), and they are non-isomorphic
(`IsEmpty (k33Graph ≃g triPrismGraph)`, separated by the triangle `{0, 1, 2}` in `Prism_3`). -/
theorem witness_K33_vs_triPrism :
    HasMaxDegree k33Graph 3 ∧ k33Graph.Connected ∧ k33Graph.Adj 0 3 ∧
    HasMaxDegree triPrismGraph 3 ∧ triPrismGraph.Connected ∧ triPrismGraph.Adj 0 3 ∧
    IsEmpty (k33Graph ≃g triPrismGraph) ∧
    IsPGroup 2 (edgeAut k33Graph 0 3) ∧
    IsPGroup 2 (edgeAut triPrismGraph 0 3) := by
  have hdeg1 : HasMaxDegree k33Graph 3 := fun v => by fin_cases v <;> decide
  have hdeg2 : HasMaxDegree triPrismGraph 3 := fun v => by fin_cases v <;> decide
  have hconn1 : k33Graph.Connected := by
    have h0 : ∀ v : Fin 6, k33Graph.Reachable 0 v := fun v => by
      fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact (by decide : k33Graph.Adj 0 3).reachable.trans (by decide : k33Graph.Adj 3 1).reachable
      · exact (by decide : k33Graph.Adj 0 3).reachable.trans (by decide : k33Graph.Adj 3 2).reachable
      · exact (by decide : k33Graph.Adj 0 3).reachable
      · exact (by decide : k33Graph.Adj 0 4).reachable
      · exact (by decide : k33Graph.Adj 0 5).reachable
    exact ⟨fun a b => (h0 a).symm.trans (h0 b)⟩
  have hconn2 : triPrismGraph.Connected := by
    have h0 : ∀ v : Fin 6, triPrismGraph.Reachable 0 v := fun v => by
      fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact (by decide : triPrismGraph.Adj 0 1).reachable
      · exact (by decide : triPrismGraph.Adj 0 2).reachable
      · exact (by decide : triPrismGraph.Adj 0 3).reachable
      · exact (by decide : triPrismGraph.Adj 0 1).reachable.trans
          (by decide : triPrismGraph.Adj 1 4).reachable
      · exact (by decide : triPrismGraph.Adj 0 2).reachable.trans
          (by decide : triPrismGraph.Adj 2 5).reachable
    exact ⟨fun a b => (h0 a).symm.trans (h0 b)⟩
  have hno_iso : IsEmpty (k33Graph ≃g triPrismGraph) := by
    refine ⟨fun φ => ?_⟩
    have h01 : k33Graph.Adj (φ.symm 0) (φ.symm 1) := φ.symm.map_rel_iff.mpr (by decide)
    have h12 : k33Graph.Adj (φ.symm 1) (φ.symm 2) := φ.symm.map_rel_iff.mpr (by decide)
    have h02 : k33Graph.Adj (φ.symm 0) (φ.symm 2) := φ.symm.map_rel_iff.mpr (by decide)
    rcases h01 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h12 with ⟨hb', hc⟩ | ⟨hb', hc⟩ <;>
      rcases h02 with ⟨ha', hc'⟩ | ⟨ha', hc'⟩ <;> omega
  have huv1 : k33Graph.Adj 0 3 := by decide
  have huv2 : triPrismGraph.Adj 0 3 := by decide
  exact ⟨hdeg1, hconn1, huv1, hdeg2, hconn2, huv2, hno_iso,
    (luks82_trivalent_aut_edge_is_two_group k33Graph hconn1 huv1 hdeg1).1,
    (luks82_trivalent_aut_edge_is_two_group triPrismGraph hconn2 huv2 hdeg2).1⟩

/-- **Degree-`≤ 3` Sharpness / `Δ = 4` Witness (`K_5`):**
`K_5` has maximum degree `4` and `|Aut_e(K_5)| = 12` (divisible by `3`), so `edgeAut K_5 0 1` is
**NOT** a `2`-group, while it **DOES** lie in `Γ_3` (`InGammaD 3`). This proves `Δ ≤ 3` is the
exact threshold for `2`-group edge stabilizers and explains why `Δ = d ≥ 4` requires `Γ_{d - 1}`. -/
theorem witness_K5_degree_four_sharpness :
    let K5 := SimpleGraph.completeGraph (Fin 5)
    HasMaxDegree K5 4 ∧ K5.Connected ∧ K5.Adj 0 1 ∧
    Nat.card (edgeAut K5 0 1) = 12 ∧
    ¬ IsPGroup 2 (edgeAut K5 0 1) ∧
    InGammaD 3 (edgeAut K5 0 1) := by
  let K5 := SimpleGraph.completeGraph (Fin 5)
  have hdeg : HasMaxDegree K5 4 := fun v => by
    simp [K5, SimpleGraph.neighborFinset_top, Finset.card_compl]
  have hconn : K5.Connected := ⟨fun a b => by
    by_cases h : a = b
    · subst h; exact SimpleGraph.Reachable.refl a
    · exact (show K5.Adj a b from h).reachable⟩
  have huv : K5.Adj 0 1 := by decide
  have hedge : Nat.card (edgeAut K5 0 1) = 12 := by
    rw [show K5 = SimpleGraph.completeGraph (Fin 5) from rfl, card_edgeAut_completeGraph 3]
    rfl
  have hnot2 : ¬ IsPGroup 2 (edgeAut K5 0 1) := by
    intro h2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := 2)).mp h2
    rw [hedge] at hk
    have h3dvd : 3 ∣ 2 ^ k := by
      rw [← hk]
      exact ⟨4, rfl⟩
    have h3dvd2 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) h3dvd
    omega
  have hG3 : InGammaD 3 (edgeAut K5 0 1) :=
    luks82_bounded_valence_aut_edge_in_gammaD (d := 4) (by omega) K5 hconn huv hdeg
  exact ⟨hdeg, hconn, huv, hedge, hnot2, hG3⟩

end PNP.Luks82BoundedValenceGIInPTheorem
