/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.KNS16ExpanderEvalDimROABPCore
import PNP.MSS15InterlacingRamanujanCore

/-!
# Direction 1: Exponential Separation of Multilinear Depth-3 Circuits from ROABPs (`KNS '16 / '20`)

This module mechanizes Direction 1 (Main Theorem 1 / Theorem 2 / STACS Theorem 7, Parts 1 and 2) of
Neeraj Kayal, Vineet Nair, and Chandan Saha (*STACS 2016*, LIPIcs Vol. 47, pp. 46:1–46:15,
`doi:10.4230/LIPIcs.STACS.2016.46`; *ACM Transactions on Computation Theory* 12(1), Article 2,
pp. 1–27, 2020, `doi:10.1145/3369928`; `ECCC TR15-154`) over an **arbitrary field `[Field F]`**:

1. **Simple `3`-Regular Bipartite Expanders & Finite Counterexample (`Section 1`):**
   - Defines `SimpleBipartite3RegularExpander n h` for arbitrary edge expansion `h > 0`, extracts
     `3` pairwise edge-disjoint perfect matchings via `bipartite_regular_matching_decomp`, and
     exhibits an explicit finite cut witness on `G_7` (and its bipartite double cover `G̃_7`) with
     edge expansion `2 / 3 < 1`, showing why the analysis is parameterized by arbitrary `h > 0`
     rather than relying on an `h > 1` expansion claim.
2. **Unconditional Simple `3`-Regular Bipartite Ramanujan Tower (`Section 2`, `h = 1 / 12`):**
   - Constructs an infinite tower of simple `3`-regular bipartite Ramanujan graphs on
     `3 * 2^k + 3 * 2^k` vertices starting from `K_{3,3}` (`completeBipartiteGraph 3`) via iterated
     bipartition-preserving unsigned `2`-lifts (`bipartTwoLift`), invoking
     `PNP.MSS15InterlacingRamanujanCore` (`mss15a_bipartite_ramanujan_twoLift_existence`,
     `twoLift_charpoly_factorization`, `cheeger_edge_expansion_of_spectral_gap`).
   - Proves the `1^⊥` spectral gap `λ₂ ≤ 2 √2 < 17 / 6` directly via `Matrix.IsHermitian`,
     yielding unconditional edge expansion `h ≥ (3 - 17/6) / 2 = 1 / 12` with zero external
     number-theoretic black boxes.
3. **Theorem 2 Part 1 (`Section 3`, Top Fan-In `3`, `≤ 2` Vars/Form, `2`-Superposition):**
   - Constructs `knsPart1Circuit` (`2n` variables, top fan-in `3`, wire count `3 + 12n`,
     `2`-set-multilinear superposition) and proves that every ROABP over any field `F` computing it
     requires width `≥ 2^T` with `h * n ≤ 30 * T` (using zero-substitution `S \ Z := 0` so every
     completely touched factor evaluates to `1 ≠ 0` in every characteristic, including `2` and `3`).
   - Instantiating on the Ramanujan tower yields unconditional width `≥ 2^(n / 360)` for
     `n = 3 * 2^(k + 1)`.
4. **Theorem 2 Part 2 (`Section 4`, Top Fan-In `2`, `≤ 3` Vars/Form, `3`-Superposition) & Sharp
   Phase Transition:**
   - Constructs `knsPart2Circuit` (`3n` variables, top fan-in `2`, wire count `2 + 10n`,
     `3`-set-multilinear superposition), proves the tightened Observation 22 inequality
     `2 |S| ≤ 3 (|C_L| + |C_R|) + 4 T`, and proves every ROABP computing it requires width `≥ 2^T`
     with `h * n ≤ (60 + 20 * h) * T` (unconditionally `2^(n / 740)` on the Ramanujan tower for
     `n = 3 * 2^k`).
   - Pairs both lower bounds with `kns16_obs3_topFanIn2_atMost2Vars_width6_roabp` to establish the
     sharp `6 → 2^{Ω(n)}` phase transition in both parameters simultaneously over all fields `F`.

## Scope & Prior Art
- Every theorem holds over an arbitrary `[Field F]` without characteristic assumptions.
- Builds directly on `PNP.KNS16ExpanderEvalDimROABPCore` and `PNP.MSS15InterlacingRamanujanCore`.
-/

set_option autoImplicit false

namespace PNP.KNS16MultilinearDepth3VsROABPTheorem

open scoped BigOperators
open Matrix Polynomial
open PNP.ROABPAndEvalDimension
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec HasMaxDeg nbrs mem_nbrs_iff nodup_nbrs)
open PNP.SlySunPhaseCoexistenceHardnessCore (completeBipartiteGraph)
open PNP.KNS16ExpanderEvalDimROABPCore
open PNP.MSS15InterlacingRamanujanCore

/-! ## Section 1: Simple `3`-Regular Bipartite Expanders & `G_7` Cut Witness -/

section BipartiteExpanderCore

/-- Undirected cut size `|E(S, Sᶜ)|` of a vertex subset `S ⊆ Fin n ⊕ Fin n` in a bipartite graph
with biadjacency predicate `adj : Fin n → Fin n → Bool`. -/
def bipartCutCard {n : Nat} (adj : Fin n → Fin n → Bool) (S : Finset (Fin n ⊕ Fin n)) : Nat :=
  (Finset.univ.filter fun p : Fin n × Fin n =>
    adj p.1 p.2 = true ∧
      ((Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∉ S) ∨ (Sum.inl p.1 ∉ S ∧ Sum.inr p.2 ∈ S))).card

/-- A simple `3`-regular bipartite graph on `Fin n ⊔ Fin n` with edge expansion at least `h > 0`:
every subset `S ⊆ Fin n ⊕ Fin n` of size `|S| ≤ n` has at least `h * |S|` crossing edges. -/
structure SimpleBipartite3RegularExpander (n : Nat) (h : ℝ) where
  h_pos : 0 < h
  adj : Fin n → Fin n → Bool
  left_deg : ∀ u : Fin n, (Finset.univ.filter fun v : Fin n => adj u v = true).card = 3
  right_deg : ∀ v : Fin n, (Finset.univ.filter fun u : Fin n => adj u v = true).card = 3
  edge_expansion : ∀ S : Finset (Fin n ⊕ Fin n), S.card ≤ n →
    h * (S.card : ℝ) ≤ (bipartCutCard adj S : ℝ)

/-- Every `SimpleBipartite3RegularExpander n h` decomposes into `3` pairwise edge-disjoint perfect
matchings `π : Fin 3 → Equiv.Perm (Fin n)` covering every edge of `E.adj` (via Lemma 10). -/
theorem SimpleBipartite3RegularExpander.matchingDecomp {n : Nat} {h : ℝ}
    (E : SimpleBipartite3RegularExpander n h) :
    ∃ π : Fin 3 → Equiv.Perm (Fin n),
      (∀ c : Fin 3, ∀ u : Fin n, E.adj u (π c u) = true) ∧
      (∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → ∀ u : Fin n, π c₁ u ≠ π c₂ u) ∧
      (∀ u v : Fin n, E.adj u v = true ↔ ∃ c : Fin 3, π c u = v) :=
  bipartite_regular_matching_decomp 3 E.adj E.left_deg E.right_deg

/-- The three `3`-regular Cayley generators `x ↦ x + 1`, `x ↦ x - 1`, `x ↦ x⁻¹` (with `0⁻¹ = 0`)
modulo `7` defining the small multigraph `G_7` on `Fin 7`. -/
def knsG7Neighbor (x : Fin 7) (c : Fin 3) : Fin 7 :=
  match c.val with
  | 0 => ⟨(x.val + 1) % 7, Nat.mod_lt _ (by omega)⟩
  | 1 => ⟨(x.val + 6) % 7, Nat.mod_lt _ (by omega)⟩
  | _ =>
      match x.val with
      | 0 => ⟨0, by omega⟩
      | 1 => ⟨1, by omega⟩
      | 2 => ⟨4, by omega⟩
      | 3 => ⟨5, by omega⟩
      | 4 => ⟨2, by omega⟩
      | 5 => ⟨3, by omega⟩
      | _ => ⟨6, by omega⟩

/-- **Explicit Finite-Graph Cut Refutation on `G_7` and Its Double Cover (`kns_g7_cut_lt_one`):**
In the `7`-vertex `3`-regular multigraph `G_7` (`x ↦ x ± 1, x⁻¹ mod 7`), the subset
`S = {0, 1, 6}` of size `3 ≤ 7 / 2` has exact outgoing multiedge cut `2`, giving expansion
`2 / 3 < 1`, and its lift `S_bi = S ⊔ S` in the bipartite double cover `G̃_7` (`|S_bi| = 6 ≤ 7`)
has exact crossing cut `4`, giving expansion `4 / 6 = 2 / 3 < 1`. This motivates parameterizing
our main lower bounds by arbitrary `h > 0` and instantiating unconditionally at `h = 1 / 12`. -/
theorem kns_g7_cut_lt_one :
    let S : Finset (Fin 7) := {0, 1, 6}
    let cutBase : Nat :=
      (Finset.univ.filter fun p : Fin 7 × Fin 3 =>
        p.1 ∈ S ∧ knsG7Neighbor p.1 p.2 ∉ S).card
    let cutDouble : Nat :=
      (Finset.univ.filter fun p : Fin 7 × Fin 3 =>
        (p.1 ∈ S ∧ knsG7Neighbor p.1 p.2 ∉ S) ∨
        (p.1 ∉ S ∧ knsG7Neighbor p.1 p.2 ∈ S)).card
    S.card = 3 ∧ cutBase = 2 ∧ cutDouble = 4 ∧
      (cutBase : ℝ) / (S.card : ℝ) = 2 / 3 ∧
      (cutDouble : ℝ) / (2 * (S.card : ℝ)) = 2 / 3 := by
  have h1 : ({0, 1, 6} : Finset (Fin 7)).card = 3 := by decide
  have h2 : (Finset.univ.filter fun p : Fin 7 × Fin 3 =>
      p.1 ∈ ({0, 1, 6} : Finset (Fin 7)) ∧
      knsG7Neighbor p.1 p.2 ∉ ({0, 1, 6} : Finset (Fin 7))).card = 2 := by decide
  have h3 : (Finset.univ.filter fun p : Fin 7 × Fin 3 =>
      (p.1 ∈ ({0, 1, 6} : Finset (Fin 7)) ∧
        knsG7Neighbor p.1 p.2 ∉ ({0, 1, 6} : Finset (Fin 7))) ∨
      (p.1 ∉ ({0, 1, 6} : Finset (Fin 7)) ∧
        knsG7Neighbor p.1 p.2 ∈ ({0, 1, 6} : Finset (Fin 7)))).card = 4 := by decide
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · rw [h1, h2]; norm_num
  · rw [h1, h3]; norm_num

end BipartiteExpanderCore

/-! ## Section 2: Unconditional Simple `3`-Regular Bipartite Ramanujan Tower (`h = 1 / 12`) -/

section UnconditionalRamanujanTower

/-- Explicit bijection `Fin (2n + 2n) ≃ Fin (n + n) ⊕ Fin (n + n)` that maps left vertices
`[0, 2n)` onto the two copies of left vertices `[0, n)` and right vertices `[2n, 4n)` onto the
two copies of right vertices `[n, 2n)`, preserving the canonical half-split bipartition. -/
def bipartTwoLiftEquiv (n : Nat) : Fin (2 * n + 2 * n) ≃ Fin (n + n) ⊕ Fin (n + n) where
  toFun i :=
    if h1 : i.val < n then Sum.inl ⟨i.val, by omega⟩
    else if h2 : i.val < 2 * n then Sum.inr ⟨i.val - n, by omega⟩
    else if h3 : i.val < 3 * n then Sum.inl ⟨n + (i.val - 2 * n), by omega⟩
    else Sum.inr ⟨n + (i.val - 3 * n), by omega⟩
  invFun s :=
    match s with
    | Sum.inl a =>
        if h : a.val < n then ⟨a.val, by omega⟩ else ⟨2 * n + (a.val - n), by omega⟩
    | Sum.inr a =>
        if h : a.val < n then ⟨n + a.val, by omega⟩ else ⟨3 * n + (a.val - n), by omega⟩
  left_inv i := by
    have hi := i.isLt
    by_cases h1 : i.val < n
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : i.val < 2 * n
      · have hlt : i.val - n < n := by omega
        simp only [h1, h2, ↓reduceDIte, hlt]; exact Fin.ext (by dsimp; omega)
      · by_cases h3 : i.val < 3 * n
        · have hge : ¬ n + (i.val - 2 * n) < n := by omega
          simp only [h1, h2, h3, ↓reduceDIte, hge]; exact Fin.ext (by dsimp; omega)
        · have hge : ¬ n + (i.val - 3 * n) < n := by omega
          simp only [h1, h2, h3, ↓reduceDIte, hge]; exact Fin.ext (by dsimp; omega)
  right_inv s := by
    cases s with
    | inl a =>
        have ha := a.isLt
        by_cases h : a.val < n
        · simp only [h, ↓reduceDIte]
        · have h1 : ¬ 2 * n + (a.val - n) < n := by omega
          have h2 : ¬ 2 * n + (a.val - n) < 2 * n := by omega
          have h3 : 2 * n + (a.val - n) < 3 * n := by omega
          simp only [h, ↓reduceDIte, h1, h2, h3]
          congr 1; exact Fin.ext (by dsimp; omega)
    | inr a =>
        have ha := a.isLt
        by_cases h : a.val < n
        · have h1 : ¬ n + a.val < n := by omega
          have h2 : n + a.val < 2 * n := by omega
          simp only [h, ↓reduceDIte, h1, h2]
          congr 1; exact Fin.ext (by dsimp; omega)
        · have h1 : ¬ 3 * n + (a.val - n) < n := by omega
          have h2 : ¬ 3 * n + (a.val - n) < 2 * n := by omega
          have h3 : ¬ 3 * n + (a.val - n) < 3 * n := by omega
          simp only [h, ↓reduceDIte, h1, h2, h3]
          congr 1; exact Fin.ext (by dsimp; omega)

/-- `bipartTwoLiftEquiv n` preserves left/right bipartition membership. -/
theorem bipartTwoLiftEquiv_side (n : Nat) (i : Fin (2 * n + 2 * n)) :
    (i.val < 2 * n) ↔
      match bipartTwoLiftEquiv n i with
      | Sum.inl a => a.val < n
      | Sum.inr a => a.val < n := by
  have hi := i.isLt
  by_cases h1 : i.val < n
  · simp [bipartTwoLiftEquiv, h1, show i.val < 2 * n by omega]
  · by_cases h2 : i.val < 2 * n
    · simp [bipartTwoLiftEquiv, h1, h2]; omega
    · by_cases h3 : i.val < 3 * n
      · simp [bipartTwoLiftEquiv, h1, h2, h3]
      · simp [bipartTwoLiftEquiv, h1, h2, h3]

/-- Adjacency predicate of the unsigned `2`-lift on `Fin (n + n) ⊕ Fin (n + n)`. -/
def twoLiftSumAdj {m : Nat} (G : SimpleGraphSpec m) (s : GraphEdge G → Bool) :
    Fin m ⊕ Fin m → Fin m ⊕ Fin m → Bool
  | Sum.inl u, Sum.inl v => if h : G.adj u v = true then s (edgeOfAdj h) else false
  | Sum.inr u, Sum.inr v => if h : G.adj u v = true then s (edgeOfAdj h) else false
  | Sum.inl u, Sum.inr v => if h : G.adj u v = true then !(s (edgeOfAdj h)) else false
  | Sum.inr u, Sum.inl v => if h : G.adj u v = true then !(s (edgeOfAdj h)) else false

private theorem twoLiftSumAdj_symm {m : Nat} (G : SimpleGraphSpec m) (s : GraphEdge G → Bool)
    (x y : Fin m ⊕ Fin m) : twoLiftSumAdj G s x y = twoLiftSumAdj G s y x := by
  cases x with
  | inl u =>
      cases y with
      | inl v =>
          unfold twoLiftSumAdj
          by_cases h : G.adj u v = true
          · have h' : G.adj v u = true := by rw [G.symm]; exact h
            simp only [h, h', ↓reduceDIte]; rw [edgeOfAdj_symm]
          · have h' : ¬ G.adj v u = true := by rw [G.symm]; exact h
            simp [h, h']
      | inr v =>
          unfold twoLiftSumAdj
          by_cases h : G.adj u v = true
          · have h' : G.adj v u = true := by rw [G.symm]; exact h
            simp only [h, h', ↓reduceDIte]; rw [edgeOfAdj_symm]
          · have h' : ¬ G.adj v u = true := by rw [G.symm]; exact h
            simp [h, h']
  | inr u =>
      cases y with
      | inl v =>
          unfold twoLiftSumAdj
          by_cases h : G.adj u v = true
          · have h' : G.adj v u = true := by rw [G.symm]; exact h
            simp only [h, h', ↓reduceDIte]; rw [edgeOfAdj_symm]
          · have h' : ¬ G.adj v u = true := by rw [G.symm]; exact h
            simp [h, h']
      | inr v =>
          unfold twoLiftSumAdj
          by_cases h : G.adj u v = true
          · have h' : G.adj v u = true := by rw [G.symm]; exact h
            simp only [h, h', ↓reduceDIte]; rw [edgeOfAdj_symm]
          · have h' : ¬ G.adj v u = true := by rw [G.symm]; exact h
            simp [h, h']

private theorem twoLiftSumAdj_irrefl {m : Nat} (G : SimpleGraphSpec m) (s : GraphEdge G → Bool)
    (x : Fin m ⊕ Fin m) : twoLiftSumAdj G s x x = false := by
  cases x with
  | inl u => simp [twoLiftSumAdj, G.irrefl]
  | inr u => simp [twoLiftSumAdj, G.irrefl]

/-- The bipartition-preserving unsigned `2`-lift `SimpleGraphSpec ((2 * n) + (2 * n))` of a
bipartite `SimpleGraphSpec (n + n)` with edge signing `s : GraphEdge G → Bool`. -/
def bipartTwoLift {n : Nat} (G : SimpleGraphSpec (n + n)) (s : GraphEdge G → Bool) :
    SimpleGraphSpec (2 * n + 2 * n) where
  adj i j := twoLiftSumAdj G s (bipartTwoLiftEquiv n i) (bipartTwoLiftEquiv n j)
  symm _ _ := twoLiftSumAdj_symm G s _ _
  irrefl _ := twoLiftSumAdj_irrefl G s _

/-- `bipartTwoLift G s` preserves the canonical half-split bipartition. -/
theorem bipartTwoLift_bipartite {n : Nat} (G : SimpleGraphSpec (n + n))
    (hbip : ∀ u v : Fin (n + n), G.adj u v = true → (u.val < n ↔ ¬ v.val < n))
    (s : GraphEdge G → Bool) :
    ∀ i j : Fin (2 * n + 2 * n), (bipartTwoLift G s).adj i j = true →
      (i.val < 2 * n ↔ ¬ j.val < 2 * n) := by
  intro i j hij
  rw [bipartTwoLiftEquiv_side n i, bipartTwoLiftEquiv_side n j]
  dsimp only [bipartTwoLift] at hij
  cases hi : bipartTwoLiftEquiv n i with
  | inl u =>
      cases hj : bipartTwoLiftEquiv n j with
      | inl v =>
          rw [hi, hj] at hij; dsimp only [twoLiftSumAdj] at hij
          split_ifs at hij with hadj
          exact hbip u v hadj
      | inr v =>
          rw [hi, hj] at hij; dsimp only [twoLiftSumAdj] at hij
          split_ifs at hij with hadj
          exact hbip u v hadj
  | inr u =>
      cases hj : bipartTwoLiftEquiv n j with
      | inl v =>
          rw [hi, hj] at hij; dsimp only [twoLiftSumAdj] at hij
          split_ifs at hij with hadj
          exact hbip u v hadj
      | inr v =>
          rw [hi, hj] at hij; dsimp only [twoLiftSumAdj] at hij
          split_ifs at hij with hadj
          exact hbip u v hadj

/-- Every vertex of `bipartTwoLift G s` has the exact same degree as its base vertex in `G`. -/
theorem bipartTwoLift_degree {n d : Nat} (G : SimpleGraphSpec (n + n))
    (hreg : ∀ u : Fin (n + n), (Finset.univ.filter fun v => G.adj u v = true).card = d)
    (s : GraphEdge G → Bool) (i : Fin (2 * n + 2 * n)) :
    (Finset.univ.filter fun j : Fin (2 * n + 2 * n) => (bipartTwoLift G s).adj i j = true).card = d := by
  let proj : Fin (n + n) ⊕ Fin (n + n) → Fin (n + n) := Sum.elim id id
  let u₀ : Fin (n + n) := proj (bipartTwoLiftEquiv n i)
  have hcard_eq :
      (Finset.univ.filter fun j : Fin (2 * n + 2 * n) => (bipartTwoLift G s).adj i j = true).card =
      (Finset.univ.filter fun v : Fin (n + n) => G.adj u₀ v = true).card := by
    refine Finset.card_bij (fun j _ => proj (bipartTwoLiftEquiv n j)) ?_ ?_ ?_
    · intro j hj
      have hadj : twoLiftSumAdj G s (bipartTwoLiftEquiv n i) (bipartTwoLiftEquiv n j) = true :=
        (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [u₀, proj]
      cases hi : bipartTwoLiftEquiv n i <;> cases hjb : bipartTwoLiftEquiv n j <;>
        (rw [hi, hjb] at hadj; dsimp only [twoLiftSumAdj] at hadj; split_ifs at hadj with h; exact h)
    · intro j₁ hj₁ j₂ hj₂ hproj
      have ha1 := (Finset.mem_filter.mp hj₁).2
      have ha2 := (Finset.mem_filter.mp hj₂).2
      apply (bipartTwoLiftEquiv n).injective
      dsimp only [bipartTwoLift] at ha1 ha2
      cases hi : bipartTwoLiftEquiv n i <;>
        cases h1 : bipartTwoLiftEquiv n j₁ <;>
        cases h2 : bipartTwoLiftEquiv n j₂ <;>
        simp only [proj, Sum.elim_inl, Sum.elim_inr, id_eq, hi, h1, h2] at hproj ha1 ha2 ⊢
      all_goals
        subst hproj
        dsimp only [twoLiftSumAdj] at ha1 ha2
        split_ifs at ha1 ha2 with h
        first
        | rfl
        | (cases hs : s (edgeOfAdj h) <;> simp [hs] at ha1 ha2)
    · intro v hv
      have huv : G.adj u₀ v = true := (Finset.mem_filter.mp hv).2
      cases hi : bipartTwoLiftEquiv n i with
      | inl a =>
          have hav : G.adj a v = true := by simpa [u₀, proj, hi] using huv
          let target : Fin (n + n) ⊕ Fin (n + n) :=
            if s (edgeOfAdj hav) then Sum.inl v else Sum.inr v
          refine ⟨(bipartTwoLiftEquiv n).symm target, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · dsimp only [bipartTwoLift]
            rw [hi, (bipartTwoLiftEquiv n).apply_symm_apply]
            cases hs : s (edgeOfAdj hav) <;> simp [target, hs, twoLiftSumAdj, hav]
          · rw [(bipartTwoLiftEquiv n).apply_symm_apply]
            dsimp only [target, proj]
            cases s (edgeOfAdj hav) <;> rfl
      | inr a =>
          have hav : G.adj a v = true := by simpa [u₀, proj, hi] using huv
          let target : Fin (n + n) ⊕ Fin (n + n) :=
            if s (edgeOfAdj hav) then Sum.inr v else Sum.inl v
          refine ⟨(bipartTwoLiftEquiv n).symm target, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · dsimp only [bipartTwoLift]
            rw [hi, (bipartTwoLiftEquiv n).apply_symm_apply]
            cases hs : s (edgeOfAdj hav) <;> simp [target, hs, twoLiftSumAdj, hav]
          · rw [(bipartTwoLiftEquiv n).apply_symm_apply]
            dsimp only [target, proj]
            cases s (edgeOfAdj hav) <;> rfl
  rw [hcard_eq, hreg u₀]

/-- `HasMaxDeg` follows from exact `d`-regularity. -/
theorem hasMaxDeg_of_regular {m d : Nat} (G : SimpleGraphSpec m)
    (hreg : ∀ u : Fin m, (Finset.univ.filter fun v : Fin m => G.adj u v = true).card = d) :
    HasMaxDeg G d := by
  intro u
  rw [← List.toFinset_card_of_nodup (nodup_nbrs G u)]
  have hto : (nbrs G u).toFinset = Finset.univ.filter fun v : Fin m => G.adj u v = true := by
    ext v; simp [mem_nbrs_iff]
  rw [hto, hreg u]

/-- The unsigned adjacency matrix of `bipartTwoLift G s` is the exact permutation-reindexing of
`twoLiftBlockAdj G s` via `bipartTwoLiftEquiv n`. -/
theorem signedAdjMatrix_bipartTwoLift {n : Nat} (G : SimpleGraphSpec (n + n))
    (s : GraphEdge G → Bool) :
    signedAdjMatrix (bipartTwoLift G s) (fun _ => true) =
      Matrix.reindex (bipartTwoLiftEquiv n).symm (bipartTwoLiftEquiv n).symm (twoLiftBlockAdj G s) := by
  ext i j
  simp only [signedAdjMatrix, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, bipartTwoLift, twoLiftBlockAdj]
  cases hi : bipartTwoLiftEquiv n i with
  | inl u =>
      cases hj : bipartTwoLiftEquiv n j with
      | inl v =>
          simp only [Matrix.fromBlocks_apply₁₁, signedPosAdj, Matrix.of_apply, twoLiftSumAdj]
          by_cases h : G.adj u v = true
          · simp only [h, ↓reduceDIte]; cases hs : s (edgeOfAdj h) <;> simp [h, hs]
          · simp [h]
      | inr v =>
          simp only [Matrix.fromBlocks_apply₁₂, signedNegAdj, Matrix.of_apply, twoLiftSumAdj]
          by_cases h : G.adj u v = true
          · simp only [h, ↓reduceDIte]; cases hs : s (edgeOfAdj h) <;> simp [h, hs]
          · simp [h]
  | inr u =>
      cases hj : bipartTwoLiftEquiv n j with
      | inl v =>
          simp only [Matrix.fromBlocks_apply₂₁, signedNegAdj, Matrix.of_apply, twoLiftSumAdj]
          by_cases h : G.adj u v = true
          · simp only [h, ↓reduceDIte]; cases hs : s (edgeOfAdj h) <;> simp [h, hs]
          · simp [h]
      | inr v =>
          simp only [Matrix.fromBlocks_apply₂₂, signedPosAdj, Matrix.of_apply, twoLiftSumAdj]
          by_cases h : G.adj u v = true
          · simp only [h, ↓reduceDIte]; cases hs : s (edgeOfAdj h) <;> simp [h, hs]
          · simp [h]

/-- Exact characteristic polynomial factorization for `bipartTwoLift G s`. -/
theorem charpoly_bipartTwoLift {n : Nat} (G : SimpleGraphSpec (n + n))
    (s : GraphEdge G → Bool) :
    (signedAdjMatrix (bipartTwoLift G s) (fun _ => true)).charpoly =
      (signedAdjMatrix G (fun _ => true)).charpoly * (signedAdjMatrix G s).charpoly := by
  rw [signedAdjMatrix_bipartTwoLift, Matrix.charpoly_reindex, twoLift_charpoly_factorization]

/-- Inductive Ramanujan spectral invariant for `3`-regular graphs: `charpoly(A_G) = (X - 3) * Q`
where `Q(x) > 0` for all `x > 2 √2`. In particular `Q(3) > 0`, so `λ = 3` is a simple eigenvalue
and every other eigenvalue satisfies `λ ≤ 2 √2`. -/
def HasRamanujan3Charpoly {m : Nat} (G : SimpleGraphSpec m) : Prop :=
  ∃ Q : Polynomial ℝ,
    (signedAdjMatrix G (fun _ => true)).charpoly = (X - C (3 : ℝ)) * Q ∧
    ∀ x : ℝ, 2 * Real.sqrt 2 < x → 0 < Q.eval x

/-- Elementary bound `2 √2 < 17 / 6` (equivalently `8 < 289 / 36`). -/
theorem two_mul_sqrt_two_lt_seventeen_sixths : 2 * Real.sqrt 2 < (17 : ℝ) / 6 := by
  have h1 : Real.sqrt 2 < (17 : ℝ) / 12 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Base case `K_{3,3}` (`completeBipartiteGraph 3`) has exact characteristic polynomial
`(X - 3) * ((X + 3) * X^4)`, hence satisfies `HasRamanujan3Charpoly`. -/
theorem k33_hasRamanujan3Charpoly : HasRamanujan3Charpoly (completeBipartiteGraph 3) := by
  let A : Matrix (Fin 6) (Fin 6) ℝ := signedAdjMatrix (completeBipartiteGraph 3) (fun _ => true)
  let AZ : Matrix (Fin 6) (Fin 6) ℤ :=
    !![0, 0, 0, 1, 1, 1;
       0, 0, 0, 1, 1, 1;
       0, 0, 0, 1, 1, 1;
       1, 1, 1, 0, 0, 0;
       1, 1, 1, 0, 0, 0;
       1, 1, 1, 0, 0, 0]
  let UZ : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1,  1,  1,  1,  0,  0;
       1,  1, -1,  0,  0,  0;
       1,  1,  0, -1,  0,  0;
       1, -1,  0,  0,  1,  1;
       1, -1,  0,  0, -1,  0;
       1, -1,  0,  0,  0, -1]
  let V6Z : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1,  1,  1,  1,  1,  1;
       1,  1,  1, -1, -1, -1;
       2, -4,  2,  0,  0,  0;
       2,  2, -4,  0,  0,  0;
       0,  0,  0,  2, -4,  2;
       0,  0,  0,  2,  2, -4]
  let dZ : Fin 6 → ℤ := ![3, -3, 0, 0, 0, 0]
  have hV6U_Z : V6Z * UZ = Matrix.diagonal (fun _ => (6 : ℤ)) := by decide
  have hUV6_Z : UZ * V6Z = Matrix.diagonal (fun _ => (6 : ℤ)) := by decide
  have hAU_Z : AZ * UZ = UZ * Matrix.diagonal dZ := by decide
  let ι : ℤ →+* ℝ := Int.castRingHom ℝ
  let U : Matrix (Fin 6) (Fin 6) ℝ := ι.mapMatrix UZ
  let V : Matrix (Fin 6) (Fin 6) ℝ := ((6 : ℝ)⁻¹) • ι.mapMatrix V6Z
  let d : Fin 6 → ℝ := ![3, -3, 0, 0, 0, 0]
  have hA_eq : A = ι.mapMatrix AZ := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [A, AZ, ι, signedAdjMatrix, completeBipartiteGraph]
  have hdiag6 : ι.mapMatrix (Matrix.diagonal (fun _ : Fin 6 => (6 : ℤ))) =
      (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
    apply Matrix.ext; intro i j
    by_cases hij : i = j <;> simp [ι, hij]
  have hVU : V * U = 1 := by
    have h6 : ι.mapMatrix V6Z * U = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
      have h := congrArg ι.mapMatrix hV6U_Z
      rw [map_mul] at h
      exact h.trans hdiag6
    rw [show V = ((6 : ℝ)⁻¹) • ι.mapMatrix V6Z from rfl, Matrix.smul_mul, h6, smul_smul]
    norm_num
  have hUV : U * V = 1 := by
    have h6 : U * ι.mapMatrix V6Z = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
      have h := congrArg ι.mapMatrix hUV6_Z
      rw [map_mul] at h
      exact h.trans hdiag6
    rw [show V = ((6 : ℝ)⁻¹) • ι.mapMatrix V6Z from rfl, Matrix.mul_smul, h6, smul_smul]
    norm_num
  have hAU : A * U = U * Matrix.diagonal d := by
    rw [hA_eq]
    have h := congrArg ι.mapMatrix hAU_Z
    rw [map_mul, map_mul] at h
    refine h.trans ?_
    congr 1
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [ι, dZ, d]
  have hVAU : V * A * U = Matrix.diagonal d := by
    rw [Matrix.mul_assoc, hAU, ← Matrix.mul_assoc, hVU, Matrix.one_mul]
  have hcp : A.charpoly = (Matrix.diagonal d).charpoly := by
    rw [← hVAU, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUV, Matrix.one_mul]
  refine ⟨(X + C (3 : ℝ)) * X ^ 4, ?_, ?_⟩
  · rw [hcp, Matrix.charpoly_diagonal, Fin.prod_univ_six]
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, sub_zero,
      map_neg, sub_neg_eq_add]
    ring
  · intro x hx
    have h0 : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
    have hxpos : 0 < x := lt_trans h0 hx
    simp only [eval_mul, eval_add, eval_X, eval_C, eval_pow]
    positivity

/-- **Pure-Matrix `1^⊥` Spectral Gap from `HasRamanujan3Charpoly`
(`spectral_gap_of_hasRamanujan3Charpoly`):**
For any `3`-regular graph `G : SimpleGraphSpec m` (`0 < m`) satisfying `HasRamanujan3Charpoly G`,
every vector `w : Fin m → ℝ` orthogonal to `1` (`∑ u, w u = 0`) satisfies the Rayleigh bound
`w · (A_G w) ≤ 2 √2 · (w · w)`. -/
theorem spectral_gap_of_hasRamanujan3Charpoly {m : Nat} (hm : 0 < m) (G : SimpleGraphSpec m)
    (hreg : ∀ u : Fin m, (Finset.univ.filter fun v : Fin m => G.adj u v = true).card = 3)
    (hram : HasRamanujan3Charpoly G) :
    ∀ w : Fin m → ℝ, (∑ u : Fin m, w u = 0) →
      dotProduct w (signedAdjMatrix G (fun _ => true) *ᵥ w) ≤ (2 * Real.sqrt 2) * dotProduct w w := by
  let A : Matrix (Fin m) (Fin m) ℝ := signedAdjMatrix G (fun _ => true)
  have hA : A.IsHermitian := isHermitian_signedAdjMatrix G (fun _ => true)
  obtain ⟨Q, hQ_fac, hQ_pos⟩ := hram
  have h3_gt : 2 * Real.sqrt 2 < (3 : ℝ) := by
    have := two_mul_sqrt_two_lt_seventeen_sixths; linarith
  have hQ3_pos : 0 < Q.eval 3 := hQ_pos 3 h3_gt
  have hQ3_ne : Q.eval 3 ≠ 0 := ne_of_gt hQ3_pos
  have hQ_ne : Q ≠ 0 := fun h0 => hQ3_ne (by simp [h0])
  -- Eigenvalue characterization from `A.charpoly = ∏ i, (X - C (μ i)) = (X - C 3) * Q`.
  let μ : Fin m → ℝ := hA.eigenvalues
  have hprod_eq : (∏ i : Fin m, (X - C (μ i))) = (X - C (3 : ℝ)) * Q := by
    simpa [μ] using hA.charpoly_eq.symm.trans hQ_fac
  have heig_bound : ∀ i : Fin m, μ i = 3 ∨ μ i ≤ 2 * Real.sqrt 2 := by
    intro i
    by_cases h3 : μ i = 3
    · exact Or.inl h3
    · right
      by_contra hgt
      have hgt' : 2 * Real.sqrt 2 < μ i := lt_of_not_ge hgt
      have hpos : 0 < Q.eval (μ i) := hQ_pos (μ i) hgt'
      have hzero : ((X - C (3 : ℝ)) * Q).eval (μ i) = 0 := by
        rw [← hprod_eq, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      simp only [eval_mul, eval_sub, eval_X, eval_C] at hzero
      rcases mul_eq_zero.mp hzero with hsub | hq0
      · exact h3 (sub_eq_zero.mp hsub)
      · exact (ne_of_gt hpos) hq0
  have heig_uniq3 : ∀ i₁ i₂ : Fin m, μ i₁ = 3 → μ i₂ = 3 → i₁ = i₂ := by
    intro i₁ i₂ h1 h2
    by_contra hne
    have hdiv : (X - C (3 : ℝ)) * (X - C (3 : ℝ)) ∣ ∏ i : Fin m, (X - C (μ i)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase (Finset.univ.erase i₁) _
          (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i₂⟩),
        h1, h2, ← mul_assoc]
      exact dvd_mul_right _ _
    rw [hprod_eq] at hdiv
    obtain ⟨R, hR⟩ := hdiv
    have hQeq : Q = (X - C (3 : ℝ)) * R := by
      have hneX : (X - C (3 : ℝ) : Polynomial ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero 3
      exact mul_left_cancel₀ hneX (by rw [← mul_assoc, ← hR])
    have h0 : Q.eval 3 = 0 := by rw [hQeq]; simp
    exact hQ3_ne h0
  -- Orthogonal diagonalization `A = U * diagonal μ * Uᵀ` over `ℝ`.
  let U : Matrix (Fin m) (Fin m) ℝ := (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  have hUtU : Uᵀ * U = 1 := by
    have hmem := hA.eigenvectorUnitary.property.1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmem
  have hUUt : U * Uᵀ = 1 := by
    have hmem := hA.eigenvectorUnitary.property.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmem
  have hspec : A = U * Matrix.diagonal μ * Uᵀ := by
    have hs := hA.spectral_theorem
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hs
  have hdot_orth : ∀ x y : Fin m → ℝ, dotProduct (Uᵀ *ᵥ x) (Uᵀ *ᵥ y) = dotProduct x y := by
    intro x y
    rw [dotProduct_mulVec, vecMul_transpose, Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
  -- All-ones vector `ones` satisfies `A *ᵥ ones = 3 • ones`.
  let ones : Fin m → ℝ := fun _ => 1
  have hA_ones : A *ᵥ ones = (3 : ℝ) • ones := by
    funext u
    simp only [Matrix.mulVec, dotProduct, ones, mul_one, Pi.smul_apply, smul_eq_mul, A,
      signedAdjMatrix, Matrix.of_apply, ↓reduceIte]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin m => G.adj u v = true)]
    have h1 : (∑ v ∈ Finset.univ.filter (fun v : Fin m => G.adj u v = true),
        if h : G.adj u v = true then (1 : ℝ) else 0) = 3 := by
      have hcongr : (∑ v ∈ Finset.univ.filter (fun v : Fin m => G.adj u v = true),
          if h : G.adj u v = true then (1 : ℝ) else 0) =
          ∑ _v ∈ Finset.univ.filter (fun v : Fin m => G.adj u v = true), (1 : ℝ) :=
        Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_filter.mp hv).2]
      rw [hcongr, Finset.sum_const, hreg u]; norm_num
    have h2 : (∑ v ∈ Finset.univ.filter (fun v : Fin m => ¬ G.adj u v = true),
        if h : G.adj u v = true then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun v hv => by simp [(Finset.mem_filter.mp hv).2]
    rw [h1, h2, add_zero]
  let c1 : Fin m → ℝ := Uᵀ *ᵥ ones
  have hc1_eig : ∀ i : Fin m, μ i ≠ 3 → c1 i = 0 := by
    have hdiag : Matrix.diagonal μ *ᵥ c1 = (3 : ℝ) • c1 := by
      have hmul : Uᵀ *ᵥ (A *ᵥ ones) = (3 : ℝ) • c1 := by
        rw [hA_ones, Matrix.mulVec_smul]
      rw [hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUtU,
        Matrix.one_mul, ← Matrix.mulVec_mulVec] at hmul
      exact hmul
    intro i hne
    have hi := congrArg (fun f : Fin m → ℝ => f i) hdiag
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi
    have hsub : (μ i - 3) * c1 i = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  have hex_i0 : ∃ i₀ : Fin m, c1 i₀ ≠ 0 ∧ μ i₀ = 3 := by
    have hnorm1 : dotProduct c1 c1 = (m : ℝ) := by
      rw [hdot_orth ones ones]; simp [dotProduct, ones]
    have hne0 : ∃ i₀ : Fin m, c1 i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : dotProduct c1 c1 = 0 := by simp [dotProduct, hall]
      rw [h0] at hnorm1
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      linarith
    obtain ⟨i₀, hi0⟩ := hne0
    refine ⟨i₀, hi0, ?_⟩
    by_contra hne3
    exact hi0 (hc1_eig i₀ hne3)
  obtain ⟨i₀, hc1_i0, hμ_i0⟩ := hex_i0
  -- Now bound `w · (A w)` for any `w` with `∑ u, w u = 0`!
  intro w hw
  let cw : Fin m → ℝ := Uᵀ *ᵥ w
  have hcw_i0 : cw i₀ = 0 := by
    have hdot0 : dotProduct c1 cw = 0 := by
      rw [hdot_orth ones w]
      simpa [dotProduct, ones] using hw
    rw [dotProduct, Finset.sum_eq_single i₀] at hdot0
    · exact (mul_eq_zero.mp hdot0).resolve_left hc1_i0
    · intro i _ hne
      have hne3 : μ i ≠ 3 := fun h => hne (heig_uniq3 i i₀ h hμ_i0)
      simp [hc1_eig i hne3]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  have hquad : dotProduct w (A *ᵥ w) = ∑ i : Fin m, μ i * (cw i * cw i) := by
    have hwt : w ᵥ* U = cw := by
      funext i; simp [cw, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    have h1 : dotProduct w (A *ᵥ w) = dotProduct cw (Matrix.diagonal μ *ᵥ cw) := by
      rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec, hwt,
        ← Matrix.mulVec_mulVec]
    rw [h1, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec_diagonal]; ring
  have hnormw : dotProduct w w = ∑ i : Fin m, cw i * cw i := by
    rw [← hdot_orth w w, dotProduct]
  rw [hquad, hnormw, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i = i₀
  · subst hi; simp [hcw_i0]
  · have hle : μ i ≤ 2 * Real.sqrt 2 :=
      (heig_bound i).resolve_left fun h3 => hi (heig_uniq3 i i₀ h3 hμ_i0)
    have hsq : 0 ≤ cw i * cw i := mul_self_nonneg (cw i)
    exact mul_le_mul_of_nonneg_right hle hsq

/-- Convert any `3`-regular canonical-bipartite `SimpleGraphSpec (n + n)` satisfying
`HasRamanujan3Charpoly` into a `SimpleBipartite3RegularExpander n (1 / 12)`. -/
def expander_of_ramanujan3Bipartite {n : Nat} (hn : 0 < n)
    (G : SimpleGraphSpec (n + n))
    (hbip : ∀ u v : Fin (n + n), G.adj u v = true → (u.val < n ↔ ¬ v.val < n))
    (hreg : ∀ u : Fin (n + n), (Finset.univ.filter fun v => G.adj u v = true).card = 3)
    (hram : HasRamanujan3Charpoly G) :
    SimpleBipartite3RegularExpander n (1 / 12) := by
  let adjBi : Fin n → Fin n → Bool := fun u v => G.adj ⟨u.val, by omega⟩ ⟨n + v.val, by omega⟩
  have hleft : ∀ u : Fin n, (Finset.univ.filter fun v : Fin n => adjBi u v = true).card = 3 := by
    intro u
    rw [← hreg ⟨u.val, by omega⟩]
    refine Finset.card_bij (fun v _ => (⟨n + v.val, by omega⟩ : Fin (n + n))) ?_ ?_ ?_
    · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    · intro v₁ _ v₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    · intro w hw
      have hadj : G.adj ⟨u.val, by omega⟩ w = true := (Finset.mem_filter.mp hw).2
      have hge : ¬ w.val < n := (hbip ⟨u.val, by omega⟩ w hadj).mp u.isLt
      have hwlt := w.isLt
      refine ⟨⟨w.val - n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Fin.ext (by dsimp; omega)⟩
      have heq : (⟨n + (w.val - n), by omega⟩ : Fin (n + n)) = w := Fin.ext (by dsimp; omega)
      simpa [adjBi, heq] using hadj
  have hright : ∀ v : Fin n, (Finset.univ.filter fun u : Fin n => adjBi u v = true).card = 3 := by
    intro v
    rw [← hreg ⟨n + v.val, by omega⟩]
    refine Finset.card_bij (fun u _ => (⟨u.val, by omega⟩ : Fin (n + n))) ?_ ?_ ?_
    · intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [G.symm]; exact (Finset.mem_filter.mp hu).2
    · intro u₁ _ u₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; simpa using this)
    · intro w hw
      have hadj : G.adj ⟨n + v.val, by omega⟩ w = true := (Finset.mem_filter.mp hw).2
      have hlt : w.val < n := by
        have hb := hbip ⟨n + v.val, by omega⟩ w hadj
        have hnot : ¬ (n + v.val < n) := by omega
        by_contra hnw; exact hnot (hb.mpr hnw)
      refine ⟨⟨w.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
      dsimp only [adjBi]; rw [G.symm]; exact hadj
  have hexp : ∀ S : Finset (Fin n ⊕ Fin n), S.card ≤ n →
      (1 / 12 : ℝ) * (S.card : ℝ) ≤ (bipartCutCard adjBi S : ℝ) := by
    intro S hScard
    let embed : Fin n ⊕ Fin n ≃ Fin (n + n) :=
      { toFun := fun s => match s with
          | Sum.inl u => ⟨u.val, by omega⟩
          | Sum.inr v => ⟨n + v.val, by omega⟩
        invFun := fun w => if h : w.val < n then Sum.inl ⟨w.val, h⟩
          else Sum.inr ⟨w.val - n, by have := w.isLt; omega⟩
        left_inv := fun s => by
          cases s with
          | inl u => simp [u.isLt]
          | inr v =>
              have hnot : ¬ n + v.val < n := by omega
              simp [hnot]
        right_inv := fun w => by
          by_cases h : w.val < n
          · simp [h]
          · simp [h]; exact Fin.ext (by dsimp; omega) }
    let S' : Finset (Fin (n + n)) := S.map embed.toEmbedding
    have hS'_card : S'.card = S.card := Finset.card_map _
    have hgap := spectral_gap_of_hasRamanujan3Charpoly (by omega : 0 < n + n) G hreg hram
    have hcheeg := cheeger_edge_expansion_of_spectral_gap G hreg hgap S'
    -- Biject ordered boundary `∂(S')` in `G` with undirected cut `bipartCutCard adjBi S`.
    have hcut_eq : (Finset.univ.filter fun p : Fin (n + n) × Fin (n + n) =>
        p.1 ∈ S' ∧ p.2 ∉ S' ∧ G.adj p.1 p.2 = true).card = bipartCutCard adjBi S := by
      unfold bipartCutCard
      refine Finset.card_bij
        (fun p _ => match embed.symm p.1, embed.symm p.2 with
          | Sum.inl u, Sum.inr v => (u, v)
          | Sum.inr v, Sum.inl u => (u, v)
          | Sum.inl u, Sum.inl v => (u, v)
          | Sum.inr u, Sum.inr v => (u, v)) ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        obtain ⟨haS, hbS, hab⟩ := (Finset.mem_filter.mp hp).2
        have ha_mem : embed.symm a ∈ S := Finset.mem_map_equiv.mp haS
        have hb_nmem : embed.symm b ∉ S := fun h => hbS (Finset.mem_map_equiv.mpr h)
        cases hae : embed.symm a with
        | inl u =>
            cases hbe : embed.symm b with
            | inl v =>
                exfalso
                have ha_lt : a.val < n := by
                  have h1 : a = embed (Sum.inl u) := by rw [← hae, embed.apply_symm_apply]
                  rw [h1]; exact u.isLt
                have hb_lt : b.val < n := by
                  have h1 : b = embed (Sum.inl v) := by rw [← hbe, embed.apply_symm_apply]
                  rw [h1]; exact v.isLt
                exact (hbip a b hab).mp ha_lt hb_lt
            | inr v =>
                have ha_eq : a = ⟨u.val, by omega⟩ := by
                  have h1 : a = embed (Sum.inl u) := by rw [← hae, embed.apply_symm_apply]
                  exact h1
                have hb_eq : b = ⟨n + v.val, by omega⟩ := by
                  have h1 : b = embed (Sum.inr v) := by rw [← hbe, embed.apply_symm_apply]
                  exact h1
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Or.inl ⟨hae ▸ ha_mem, hbe ▸ hb_nmem⟩⟩
                simpa [adjBi, ha_eq, hb_eq] using hab
        | inr v =>
            cases hbe : embed.symm b with
            | inl u =>
                have ha_eq : a = ⟨n + v.val, by omega⟩ := by
                  have h1 : a = embed (Sum.inr v) := by rw [← hae, embed.apply_symm_apply]
                  exact h1
                have hb_eq : b = ⟨u.val, by omega⟩ := by
                  have h1 : b = embed (Sum.inl u) := by rw [← hbe, embed.apply_symm_apply]
                  exact h1
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Or.inr ⟨hbe ▸ hb_nmem, hae ▸ ha_mem⟩⟩
                rw [G.symm] at hab
                simpa [adjBi, ha_eq, hb_eq] using hab
            | inr w =>
                exfalso
                have ha_ge : ¬ a.val < n := by
                  have h1 : a = embed (Sum.inr v) := by rw [← hae, embed.apply_symm_apply]
                  rw [h1]; dsimp [embed]; omega
                have hb_ge : ¬ b.val < n := by
                  have h1 : b = embed (Sum.inr w) := by rw [← hbe, embed.apply_symm_apply]
                  rw [h1]; dsimp [embed]; omega
                exact ha_ge ((hbip a b hab).mpr hb_ge)
      · intro ⟨a₁, b₁⟩ hp1 ⟨a₂, b₂⟩ hp2 hEq
        obtain ⟨ha1, hb1, hab1⟩ := (Finset.mem_filter.mp hp1).2
        obtain ⟨ha2, hb2, hab2⟩ := (Finset.mem_filter.mp hp2).2
        have ha1' : embed.symm a₁ ∈ S := Finset.mem_map_equiv.mp ha1
        have hb1' : embed.symm b₁ ∉ S := fun h => hb1 (Finset.mem_map_equiv.mpr h)
        have ha2' : embed.symm a₂ ∈ S := Finset.mem_map_equiv.mp ha2
        have hb2' : embed.symm b₂ ∉ S := fun h => hb2 (Finset.mem_map_equiv.mpr h)
        have hside : ∀ a b : Fin (n + n), G.adj a b = true →
            (∃ u v, embed.symm a = Sum.inl u ∧ embed.symm b = Sum.inr v) ∨
            (∃ v u, embed.symm a = Sum.inr v ∧ embed.symm b = Sum.inl u) := by
          intro a b hab
          cases ha : embed.symm a with
          | inl u =>
              cases hb : embed.symm b with
              | inl v =>
                  exfalso
                  have h1 : a.val < n := by
                    have h1' : a = embed (Sum.inl u) := by rw [← ha, embed.apply_symm_apply]
                    rw [h1']; exact u.isLt
                  have h2 : b.val < n := by
                    have h2' : b = embed (Sum.inl v) := by rw [← hb, embed.apply_symm_apply]
                    rw [h2']; exact v.isLt
                  exact (hbip a b hab).mp h1 h2
              | inr v => exact Or.inl ⟨u, v, rfl, rfl⟩
          | inr v =>
              cases hb : embed.symm b with
              | inl u => exact Or.inr ⟨v, u, rfl, rfl⟩
              | inr w =>
                  exfalso
                  have h1 : ¬ a.val < n := by
                    have h1' : a = embed (Sum.inr v) := by rw [← ha, embed.apply_symm_apply]
                    rw [h1']; dsimp [embed]; omega
                  have h2 : ¬ b.val < n := by
                    have h2' : b = embed (Sum.inr w) := by rw [← hb, embed.apply_symm_apply]
                    rw [h2']; dsimp [embed]; omega
                  exact h1 ((hbip a b hab).mpr h2)
        rcases hside a₁ b₁ hab1 with ⟨u₁, v₁, h1a, h1b⟩ | ⟨v₁, u₁, h1a, h1b⟩ <;>
          rcases hside a₂ b₂ hab2 with ⟨u₂, v₂, h2a, h2b⟩ | ⟨v₂, u₂, h2a, h2b⟩
        · simp only [h1a, h1b, h2a, h2b] at hEq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact Prod.ext (embed.symm.injective (h1a.trans h2a.symm))
            (embed.symm.injective (h1b.trans h2b.symm))
        · simp only [h1a, h1b, h2a, h2b] at hEq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact absurd (h1a ▸ ha1') (h2b ▸ hb2')
        · simp only [h1a, h1b, h2a, h2b] at hEq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact absurd (h2a ▸ ha2') (h1b ▸ hb1')
        · simp only [h1a, h1b, h2a, h2b] at hEq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact Prod.ext (embed.symm.injective (h1a.trans h2a.symm))
            (embed.symm.injective (h1b.trans h2b.symm))
      · intro ⟨u, v⟩ hp
        obtain ⟨hadj, hside⟩ := (Finset.mem_filter.mp hp).2
        rcases hside with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · refine ⟨(embed (Sum.inl u), embed (Sum.inr v)), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_map_equiv.mpr (by simpa using hu),
            fun h => hv (by simpa using Finset.mem_map_equiv.mp h), hadj⟩, ?_⟩
          simp
        · refine ⟨(embed (Sum.inr v), embed (Sum.inl u)), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_map_equiv.mpr (by simpa using hv),
            fun h => hu (by simpa using Finset.mem_map_equiv.mp h),
            by rw [G.symm]; exact hadj⟩, ?_⟩
          simp
    rw [hcut_eq, hS'_card] at hcheeg
    have hsqrt : 2 * Real.sqrt 2 < (17 : ℝ) / 6 := two_mul_sqrt_two_lt_seventeen_sixths
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hrem : (n : ℝ) ≤ ((n + n - S.card : Nat) : ℝ) := by exact_mod_cast (by omega : n ≤ n + n - S.card)
    have hSnonneg : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hmul : (n : ℝ) * ((1 / 6 : ℝ) * (S.card : ℝ)) ≤
        ((3 : ℝ) - 2 * Real.sqrt 2) * (S.card : ℝ) * ((n + n - S.card : Nat) : ℝ) := by
      have h1 : (1 / 6 : ℝ) ≤ (3 : ℝ) - 2 * Real.sqrt 2 := by linarith
      calc (n : ℝ) * ((1 / 6 : ℝ) * (S.card : ℝ))
          = ((1 / 6 : ℝ) * (S.card : ℝ)) * (n : ℝ) := by ring
        _ ≤ (((3 : ℝ) - 2 * Real.sqrt 2) * (S.card : ℝ)) * ((n + n - S.card : Nat) : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 hSnonneg) hrem (le_of_lt hn_pos)
              (mul_nonneg (by linarith) hSnonneg)
    have hcast2 : ((n + n : Nat) : ℝ) * (bipartCutCard adjBi S : ℝ) =
        (n : ℝ) * (2 * (bipartCutCard adjBi S : ℝ)) := by push_cast; ring
    rw [hcast2] at hcheeg
    have hcomb : (n : ℝ) * ((1 / 6 : ℝ) * (S.card : ℝ)) ≤ (n : ℝ) * (2 * (bipartCutCard adjBi S : ℝ)) :=
      hmul.trans hcheeg
    have hcancel := le_of_mul_le_mul_left hcomb hn_pos
    linarith
  exact ⟨by norm_num, adjBi, hleft, hright, hexp⟩

/-- Inductive construction of the infinite family of simple `3`-regular canonical-bipartite
Ramanujan graphs on `3 * 2^k + 3 * 2^k` vertices via iterated MSS '15 signed `2`-lifts. -/
theorem ramanujan3BipartiteGraphTower_exists (k : Nat) :
    ∃ G : SimpleGraphSpec (3 * 2 ^ k + 3 * 2 ^ k),
      (∀ u v : Fin (3 * 2 ^ k + 3 * 2 ^ k), G.adj u v = true →
        (u.val < 3 * 2 ^ k ↔ ¬ v.val < 3 * 2 ^ k)) ∧
      (∀ u : Fin (3 * 2 ^ k + 3 * 2 ^ k),
        (Finset.univ.filter fun v => G.adj u v = true).card = 3) ∧
      HasRamanujan3Charpoly G := by
  induction k with
  | zero =>
      refine ⟨completeBipartiteGraph 3, ?_, ?_, k33_hasRamanujan3Charpoly⟩
      · intro u v huv
        simp only [completeBipartiteGraph, decide_eq_true_eq] at huv
        by_cases hu : u.val < 3 <;> by_cases hv : v.val < 3 <;> simp [hu, hv] at huv ⊢
      · intro u; fin_cases u <;> decide
  | succ k ih =>
      obtain ⟨G, hbip, hreg, Q, hQ_fac, hQ_pos⟩ := ih
      have hmax : HasMaxDeg G 3 := hasMaxDeg_of_regular G hreg
      obtain ⟨s, hs_pos, _, _⟩ := mss15a_bipartite_ramanujan_twoLift_existence (by omega : 2 ≤ 3) G hmax
      have hpow : 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) := by ring
      let G' : SimpleGraphSpec (2 * (3 * 2 ^ k) + 2 * (3 * 2 ^ k)) := bipartTwoLift G s
      have hbip' := bipartTwoLift_bipartite G hbip s
      have hreg' := bipartTwoLift_degree G hreg s
      have hram' : HasRamanujan3Charpoly G' := by
        refine ⟨Q * (signedAdjMatrix G s).charpoly, ?_, ?_⟩
        · rw [charpoly_bipartTwoLift, hQ_fac, mul_assoc]
        · intro x hx
          have h1 : 0 < Q.eval x := hQ_pos x hx
          have h2 : 0 < (signedAdjMatrix G s).charpoly.eval x := by
            have hx' : 2 * Real.sqrt ((3 : ℝ) - 1) < x := by
              simpa [show ((3 : ℝ) - 1) = 2 by norm_num] using hx
            exact hs_pos x hx'
          rw [eval_mul]
          exact mul_pos h1 h2
      rw [hpow]
      exact ⟨G', hbip', hreg', hram'⟩

/-- **Unconditional Simple `3`-Regular Bipartite Ramanujan Expander Tower (`h = 1 / 12`):**
For every `k : Nat`, yields a simple `3`-regular bipartite graph on `3 * 2^k + 3 * 2^k` vertices
with provable edge expansion `h = 1 / 12`, built unconditionally from `MSS15InterlacingRamanujanCore`. -/
noncomputable def ramanujanBipartite3RegularTower (k : Nat) :
    SimpleBipartite3RegularExpander (3 * 2 ^ k) (1 / 12) := by
  classical
  have h := ramanujan3BipartiteGraphTower_exists k
  exact expander_of_ramanujan3Bipartite (by positivity)
    (Classical.choose h) (Classical.choose_spec h).1
    (Classical.choose_spec h).2.1 (Classical.choose_spec h).2.2

end UnconditionalRamanujanTower

/-! ## Section 3: Direction 1 — Main Theorem 1 Part 1 (Top Fan-In `3`, `≤ 2` Vars/Form) -/

section Direction1Part1

/-- Left variable index `x_u` inside `Fin (2 * n)` (`0 ≤ idx < n`). -/
def part1XVar {n : Nat} (u : Fin n) : Fin (2 * n) := ⟨u.val, by omega⟩

/-- Right variable index `y_v` inside `Fin (2 * n)` (`n ≤ idx < 2 * n`). -/
def part1YVar {n : Nat} (v : Fin n) : Fin (2 * n) := ⟨n + v.val, by omega⟩

/-- `part1XVar` is injective. -/
theorem part1XVar_inj {n : Nat} : Function.Injective (@part1XVar n) := fun _ _ h =>
  Fin.ext (Fin.mk.inj h)

/-- `part1YVar` is injective. -/
theorem part1YVar_inj {n : Nat} : Function.Injective (@part1YVar n) := fun _ _ h =>
  Fin.ext (by have := Fin.mk.inj h; omega)

/-- Left and right variable indices in `Fin (2 * n)` are disjoint. -/
theorem part1XVar_ne_part1YVar {n : Nat} (u v : Fin n) : part1XVar u ≠ part1YVar v := by
  intro h; have := Fin.mk.inj h; have := u.isLt; omega

/-- Product gate `P_c = ∏_{u : Fin n} (1 + x_u + y_{π_c u})` associated with matching `π_c`. -/
def knsPart1Gate (F : Type) [Zero F] [One F] {n : Nat} (π : Equiv.Perm (Fin n)) :
    List (AffLinearForm F (2 * n)) :=
  (List.finRange n).map fun u => AffLinearForm.oneAddTwoVars (part1XVar u) (part1YVar (π u))

/-- **KNS Theorem 2 Part 1 Circuit (`knsPart1Circuit`):**
`∑_{c : Fin 3} ∏_{u : Fin n} (1 + x_u + y_{π_c u})` in `2 * n` variables. -/
def knsPart1Circuit (F : Type) [Zero F] [One F] {n : Nat}
    (π : Fin 3 → Equiv.Perm (Fin n)) : Depth3SPSCircuit F (2 * n) where
  gates := [knsPart1Gate F (π 0), knsPart1Gate F (π 1), knsPart1Gate F (π 2)]

/-- `prodGatePoly (knsPart1Gate F π) = ∏ u : Fin n, (1 + X (x_u) + X (y_{π u}))`. -/
theorem prodGatePoly_knsPart1Gate (F : Type) [CommSemiring F] {n : Nat} (π : Equiv.Perm (Fin n)) :
    prodGatePoly (knsPart1Gate F π) =
      ∏ u : Fin n, (1 + MvPolynomial.X (part1XVar u) + MvPolynomial.X (part1YVar (π u))) := by
  unfold prodGatePoly knsPart1Gate
  rw [List.map_map, ← List.prod_ofFn]
  have hfn : List.ofFn (fun u : Fin n =>
      (1 + MvPolynomial.X (part1XVar u) + MvPolynomial.X (part1YVar (π u)) : MvPolynomial (Fin (2 * n)) F)) =
      (List.finRange n).map (AffLinearForm.toMvPoly ∘ fun u =>
        AffLinearForm.oneAddTwoVars (F := F) (part1XVar u) (part1YVar (π u))) := by
    rw [List.ofFn_eq_map]
    refine List.map_congr_left fun u _ => ?_
    exact (AffLinearForm.toMvPoly_oneAddTwoVars (part1XVar_ne_part1YVar u (π u))).symm
  rw [← hfn]

/-- Exact top fan-in (`3`), syntactic multilinearity, `≤ 2` vars/form, exact wire count `3 + 12n`,
and `2`-set-multilinear superposition upper bounds for `knsPart1Circuit`. -/
theorem knsPart1Circuit_upper_bounds (F : Type) [Field F] {n : Nat}
    (π : Fin 3 → Equiv.Perm (Fin n)) :
    (knsPart1Circuit F π).topFanIn = 3 ∧
    IsMultilinearSPS (knsPart1Circuit F π) ∧
    (∀ P ∈ (knsPart1Circuit F π).gates, ∀ ℓ ∈ P, ℓ.varSupport.card ≤ 2) ∧
    (knsPart1Circuit F π).wireCount = 3 + 12 * n ∧
    HasSuperpositionBaseSets (knsPart1Circuit F π) 2 := by
  have hml_gate : ∀ p : Equiv.Perm (Fin n), IsMultilinearGate (knsPart1Gate F p) := by
    intro p i j hij
    have hi : i.val < n := by simpa [knsPart1Gate] using i.isLt
    have hj : j.val < n := by simpa [knsPart1Gate] using j.isLt
    let gp := knsPart1Gate F p
    have hgi : gp[i.val] =
        AffLinearForm.oneAddTwoVars (part1XVar ⟨i.val, hi⟩) (part1YVar (p ⟨i.val, hi⟩)) := by
      simp [gp, knsPart1Gate]
    have hgj : gp[j.val] =
        AffLinearForm.oneAddTwoVars (part1XVar ⟨j.val, hj⟩) (part1YVar (p ⟨j.val, hj⟩)) := by
      simp [gp, knsPart1Gate]
    change Disjoint gp[i.val].varSupport gp[j.val].varSupport
    rw [hgi, hgj, AffLinearForm.varSupport_oneAddTwoVars, AffLinearForm.varSupport_oneAddTwoVars,
      Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
    · exact hij (Fin.ext (Fin.mk.inj h))
    · exact part1XVar_ne_part1YVar _ _ h
    · exact part1XVar_ne_part1YVar _ _ h.symm
    · have hp := p.injective (part1YVar_inj h)
      exact hij (Fin.ext (by simpa using congrArg Fin.val hp))
  have hml : IsMultilinearSPS (knsPart1Circuit F π) := by
    intro P hP
    simp only [knsPart1Circuit, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> exact hml_gate _
  have hvars : ∀ P ∈ (knsPart1Circuit F π).gates, ∀ ℓ ∈ P, ℓ.varSupport.card ≤ 2 := by
    intro P hP ℓ hℓ
    simp only [knsPart1Circuit, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;>
      (obtain ⟨u, _, rfl⟩ := List.mem_map.mp hℓ
       rw [AffLinearForm.varSupport_oneAddTwoVars]
       exact Finset.card_le_two)
  have hgate_wire : ∀ p : Equiv.Perm (Fin n),
      (knsPart1Gate F p).length + ((knsPart1Gate F p).map AffLinearForm.supportSize).sum = 4 * n := by
    intro p
    have hlen : (knsPart1Gate F p).length = n := by simp [knsPart1Gate]
    have hsum : ((knsPart1Gate F p).map AffLinearForm.supportSize).sum = 3 * n := by
      unfold knsPart1Gate
      rw [List.map_map]
      have heq : (List.finRange n).map (AffLinearForm.supportSize ∘ fun u =>
          AffLinearForm.oneAddTwoVars (F := F) (part1XVar u) (part1YVar (p u))) =
          List.replicate n 3 := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply,
            List.getElem_replicate]
          exact AffLinearForm.supportSize_oneAddTwoVars (part1XVar_ne_part1YVar _ _)
      rw [heq, List.sum_replicate, smul_eq_mul]; ring
    omega
  have hwire : (knsPart1Circuit F π).wireCount = 3 + 12 * n := by
    unfold Depth3SPSCircuit.wireCount knsPart1Circuit
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, hgate_wire]
    omega
  have hsup : HasSuperpositionBaseSets (knsPart1Circuit F π) 2 := by
    refine ⟨fun v : Fin (2 * n) => if v.val < n then 0 else 1, hml, ?_⟩
    intro P hP ℓ hℓ u v hu hv hcol
    simp only [knsPart1Circuit, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;>
      (obtain ⟨a, _, rfl⟩ := List.mem_map.mp hℓ
       rw [AffLinearForm.varSupport_oneAddTwoVars, Finset.mem_insert, Finset.mem_singleton] at hu hv
       rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
       · rfl
       · exfalso; simp [part1XVar, part1YVar, a.isLt, show ¬ n + (π _ a).val < n by omega] at hcol
       · exfalso; simp [part1XVar, part1YVar, a.isLt, show ¬ n + (π _ a).val < n by omega] at hcol
       · rfl)
  exact ⟨rfl, hml, hvars, hwire, hsup⟩

-- Lift `evalDim_partially_touched_product_lb` from an index set `I : Finset (Fin m)` embedded into `Fin n`.
private theorem evalDim_partially_touched_product_lb_emb (F : Type) [Field F] {m n : Nat}
    (emb : Fin m ↪ Fin n) (I : Finset (Fin m)) (z v : Fin m → Fin n)
    (r : Fin m → MvPolynomial (Fin n) F) (f : MvPolynomial (Fin n) F)
    (hz_inj : Set.InjOn z (I : Set (Fin m))) (hv_inj : Set.InjOn v (I : Set (Fin m)))
    (hv_notZ : ∀ i ∈ I, v i ∉ I.image z)
    (hr_avoid : ∀ i ∈ I, ∀ w ∈ (r i).vars, w ∉ I.image z ∧ w ∉ I.image v)
    (hf_avoid : ∀ w ∈ f.vars, w ∉ I.image z) (hf_ne : f ≠ 0) :
    2 ^ I.card ≤ evalDim F (I.image z)
      ((∏ i ∈ I, (1 + MvPolynomial.X (z i) + MvPolynomial.X (v i) + r i)) * f) := by
  classical
  let I' : Finset (Fin n) := I.map emb
  let z' (w : Fin n) : Fin n := if h : ∃ i, emb i = w then z (Classical.choose h) else w
  let v' (w : Fin n) : Fin n := if h : ∃ i, emb i = w then v (Classical.choose h) else w
  let r' (w : Fin n) : MvPolynomial (Fin n) F :=
    if h : ∃ i, emb i = w then r (Classical.choose h) else 0
  have hz'_eq : ∀ i : Fin m, z' (emb i) = z i := fun i => by
    have h : ∃ j, emb j = emb i := ⟨i, rfl⟩
    simp only [z', h, ↓reduceDIte]
    rw [emb.injective (Classical.choose_spec h)]
  have hv'_eq : ∀ i : Fin m, v' (emb i) = v i := fun i => by
    have h : ∃ j, emb j = emb i := ⟨i, rfl⟩
    simp only [v', h, ↓reduceDIte]
    rw [emb.injective (Classical.choose_spec h)]
  have hr'_eq : ∀ i : Fin m, r' (emb i) = r i := fun i => by
    have h : ∃ j, emb j = emb i := ⟨i, rfl⟩
    simp only [r', h, ↓reduceDIte]
    rw [emb.injective (Classical.choose_spec h)]
  have hImZ : I'.image z' = I.image z := by
    ext q; simp only [I', Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, (hz'_eq i).symm⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨emb i, ⟨i, hi, rfl⟩, hz'_eq i⟩
  have hImV : I'.image v' = I.image v := by
    ext q; simp only [I', Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, (hv'_eq i).symm⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨emb i, ⟨i, hi, rfl⟩, hv'_eq i⟩
  have hlb := evalDim_partially_touched_product_lb F I' z' v' r' f
    (by
      intro a ha b hb heq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
      rw [hz'_eq, hz'_eq] at heq
      rw [hz_inj hi hj heq])
    (by
      intro a ha b hb heq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
      rw [hv'_eq, hv'_eq] at heq
      rw [hv_inj hi hj heq])
    (by
      intro a ha; obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
      rw [hv'_eq, hImZ]; exact hv_notZ i hi)
    (by
      intro a ha w hw; obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
      rw [hr'_eq] at hw; rw [hImZ, hImV]; exact hr_avoid i hi w hw)
    (by intro w hw; rw [hImZ]; exact hf_avoid w hw)
    hf_ne
  have hcard : I'.card = I.card := Finset.card_map _
  have hprod : (∏ w ∈ I', (1 + MvPolynomial.X (z' w) + MvPolynomial.X (v' w) + r' w)) =
      ∏ i ∈ I, (1 + MvPolynomial.X (z i) + MvPolynomial.X (v i) + r i) := by
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hz'_eq, hv'_eq, hr'_eq]
  rwa [hcard, hImZ, hprod] at hlb

/-- **Parametric Evaluation-Dimension Lower Bound for Part 1 (`kns16_thm2_part1_evalDim_lb`):**
Over every field `[Field F]`, given any `SimpleBipartite3RegularExpander n h` with `6 ≤ n`,
3-matching decomposition `π`, and ANY variable subset `S : Finset (Fin (2 * n))` of exact size
`S.card = (n + 9) / 10`, there exists `T : Nat` with `h * (n : ℝ) ≤ 30 * (T : ℝ)` and
`2 ^ T ≤ evalDim F S (knsPart1Circuit F π).toMvPoly`. -/
theorem kns16_thm2_part1_evalDim_lb (F : Type) [Field F] {n : Nat} {h : ℝ} (hn : 6 ≤ n)
    (E : SimpleBipartite3RegularExpander n h)
    (π : Fin 3 → Equiv.Perm (Fin n))
    (hπ_adj : ∀ c : Fin 3, ∀ u : Fin n, E.adj u (π c u) = true)
    (hπ_disj : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → ∀ u : Fin n, π c₁ u ≠ π c₂ u)
    (hπ_iff : ∀ u v : Fin n, E.adj u v = true ↔ ∃ c : Fin 3, π c u = v)
    (S : Finset (Fin (2 * n))) (hScard : S.card = (n + 9) / 10) :
    ∃ T : Nat, h * (n : ℝ) ≤ 30 * (T : ℝ) ∧
      2 ^ T ≤ evalDim F S (knsPart1Circuit F π).toMvPoly := by
  classical
  -- Map `S` into `Fin n ⊕ Fin n` to apply the edge-expansion bound!
  let toSum : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
    { toFun := fun w => if hw : w.val < n then Sum.inl ⟨w.val, hw⟩
        else Sum.inr ⟨w.val - n, by have := w.isLt; omega⟩
      invFun := Sum.elim part1XVar part1YVar
      left_inv := fun w => by
        by_cases hw : w.val < n
        · simp [hw, part1XVar]
        · simp [hw, part1YVar]; exact Fin.ext (by dsimp; omega)
      right_inv := fun s => by
        cases s with
        | inl u => simp [part1XVar, u.isLt]
        | inr v =>
            have hnot : ¬ n + v.val < n := by omega
            simp [part1YVar, hnot] }
  let Sbi : Finset (Fin n ⊕ Fin n) := S.map toSum.toEmbedding
  have hSbi_card : Sbi.card = S.card := Finset.card_map _
  have hSbi_le : Sbi.card ≤ n := by rw [hSbi_card, hScard]; omega
  have hmem_X : ∀ u : Fin n, Sum.inl u ∈ Sbi ↔ part1XVar u ∈ S := fun u => by
    have : toSum.symm (Sum.inl u) = part1XVar u := rfl
    rw [← this]; exact Finset.mem_map_equiv
  have hmem_Y : ∀ v : Fin n, Sum.inr v ∈ Sbi ↔ part1YVar v ∈ S := fun v => by
    have : toSum.symm (Sum.inr v) = part1YVar v := rfl
    rw [← this]; exact Finset.mem_map_equiv
  -- Partially touched factors in gate `c : Fin 3`.
  let partTouch (c : Fin 3) : Finset (Fin n) :=
    Finset.univ.filter fun u : Fin n =>
      (part1XVar u ∈ S ∧ part1YVar (π c u) ∉ S) ∨ (part1XVar u ∉ S ∧ part1YVar (π c u) ∈ S)
  -- The `3` matchings partition `bipartCutCard E.adj Sbi`, so `∑ c, (partTouch c).card = cut`.
  have hcut_eq : bipartCutCard E.adj Sbi = ∑ c : Fin 3, (partTouch c).card := by
    unfold bipartCutCard
    have hbi : (Finset.univ.filter fun p : Fin n × Fin n =>
        E.adj p.1 p.2 = true ∧
          ((Sum.inl p.1 ∈ Sbi ∧ Sum.inr p.2 ∉ Sbi) ∨
            (Sum.inl p.1 ∉ Sbi ∧ Sum.inr p.2 ∈ Sbi))) =
        Finset.univ.biUnion fun c : Fin 3 => (partTouch c).image fun u => (u, π c u) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, partTouch, hmem_X, hmem_Y]
      constructor
      · rintro ⟨hadj, hside⟩
        obtain ⟨c, rfl⟩ := (hπ_iff u v).mp hadj
        exact ⟨c, u, hside, rfl⟩
      · rintro ⟨c, u', hside, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨hπ_adj c u', hside⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun c _ => ?_
      exact Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp hp2
      obtain ⟨rfl, hπeq⟩ := Prod.mk.inj heq
      exact hπ_disj c₁ c₂ hne u₂ hπeq.symm
  -- Pick `c₀ : Fin 3` maximizing `(partTouch c).card`.
  have hex_max : ∃ c₀ : Fin 3, ∀ c : Fin 3, (partTouch c).card ≤ (partTouch c₀).card := by
    let f : Fin 3 → Nat := fun c => (partTouch c).card
    have hne : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    obtain ⟨c₀, _, hmax⟩ := Finset.exists_max_image Finset.univ f hne
    exact ⟨c₀, fun c => hmax c (Finset.mem_univ c)⟩
  obtain ⟨c₀, hc₀_max⟩ := hex_max
  let T : Nat := (partTouch c₀).card
  have h3T : bipartCutCard E.adj Sbi ≤ 3 * T := by
    rw [hcut_eq, Fin.sum_univ_three]
    have h0 := hc₀_max 0; have h1 := hc₀_max 1; have h2 := hc₀_max 2; omega
  have hT_lb : h * (n : ℝ) ≤ 30 * (T : ℝ) := by
    have hexp := E.edge_expansion Sbi hSbi_le
    have h10S : (n : ℝ) ≤ 10 * (Sbi.card : ℝ) := by
      rw [hSbi_card, hScard]; exact_mod_cast (by omega : n ≤ 10 * ((n + 9) / 10))
    have h3Tr : (bipartCutCard E.adj Sbi : ℝ) ≤ 3 * (T : ℝ) := by exact_mod_cast h3T
    have hpos := E.h_pos
    nlinarith
  refine ⟨T, hT_lb, ?_⟩
  -- Pick the two remaining gate indices `c₁, c₂ : Fin 3` distinct from `c₀`.
  let c₁ : Fin 3 := ⟨(c₀.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
  let c₂ : Fin 3 := ⟨(c₀.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
  have hc_ne01 : c₀ ≠ c₁ := by intro heq; have := congrArg Fin.val heq; fin_cases c₀ <;> simp [c₁] at this
  have hc_ne02 : c₀ ≠ c₂ := by intro heq; have := congrArg Fin.val heq; fin_cases c₀ <;> simp [c₂] at this
  have hsum_gates : (knsPart1Circuit F π).toMvPoly =
      prodGatePoly (knsPart1Gate F (π c₀)) +
        prodGatePoly (knsPart1Gate F (π c₁)) +
        prodGatePoly (knsPart1Gate F (π c₂)) := by
    unfold Depth3SPSCircuit.toMvPoly knsPart1Circuit
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    fin_cases c₀ <;> simp [c₁, c₂] <;> ring
  -- Find two distinct completely untouched `X`-vertices `u₁ ≠ u₂ ∈ X₀`.
  let X₀ : Finset (Fin n) := Finset.univ.filter fun u : Fin n =>
    part1XVar u ∉ S ∧ ∀ c : Fin 3, part1YVar (π c u) ∉ S
  have hX₀_ge2 : 2 ≤ X₀.card := by
    let badX : Finset (Fin n) := Finset.univ.filter fun u => part1XVar u ∈ S
    let badY (c : Fin 3) : Finset (Fin n) := Finset.univ.filter fun u => part1YVar (π c u) ∈ S
    have hbadX_le : badX.card ≤ S.card := by
      rw [← Finset.card_image_of_injective badX part1XVar_inj]
      exact Finset.card_le_card fun w hw => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw; exact (Finset.mem_filter.mp hu).2
    have hbadY_le : ∀ c : Fin 3, (badY c).card ≤ S.card := fun c => by
      have hinj : Function.Injective (fun u : Fin n => part1YVar (π c u)) :=
        part1YVar_inj.comp (π c).injective
      rw [← Finset.card_image_of_injective (badY c) hinj]
      exact Finset.card_le_card fun w hw => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw; exact (Finset.mem_filter.mp hu).2
    have hcomp_sub : Finset.univ \ X₀ ⊆ badX ∪ badY 0 ∪ badY 1 ∪ badY 2 := by
      intro u hu
      have hnot : ¬ (part1XVar u ∉ S ∧ ∀ c : Fin 3, part1YVar (π c u) ∉ S) := by
        simpa [X₀] using (Finset.mem_sdiff.mp hu).2
      by_cases hx : part1XVar u ∈ S
      · simp [badX, hx]
      · have hex : ∃ c : Fin 3, part1YVar (π c u) ∈ S := by
          by_contra hall; push Not at hall; exact hnot ⟨hx, hall⟩
        obtain ⟨c, hc⟩ := hex
        fin_cases c
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)))
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    have hbad_le : (Finset.univ \ X₀).card ≤ 3 * S.card := by
      -- Tight bound: `badX` hits `S ∩ X`, while each `badY c` hits `S ∩ Y`, so `|badX| + 3|S_Y| ≤ 3|S|`.
      let SX := S.filter fun w => w.val < n
      let SY := S.filter fun w => ¬ w.val < n
      have hS_split : SX.card + SY.card = S.card :=
        Finset.card_filter_add_card_filter_not _
      have hX_SX : badX.card ≤ SX.card := by
        rw [← Finset.card_image_of_injective badX part1XVar_inj]
        exact Finset.card_le_card fun w hw => by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, u.isLt⟩
      have hY_SY : ∀ c : Fin 3, (badY c).card ≤ SY.card := fun c => by
        have hinj : Function.Injective (fun u : Fin n => part1YVar (π c u)) :=
          part1YVar_inj.comp (π c).injective
        rw [← Finset.card_image_of_injective (badY c) hinj]
        exact Finset.card_le_card fun w hw => by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, by simp [part1YVar]⟩
      have hU := (Finset.card_le_card hcomp_sub).trans (Finset.card_union_le _ _)
      have hU2 := Finset.card_union_le (badX ∪ badY 0) (badY 1)
      have hU3 := Finset.card_union_le badX (badY 0)
      have := hY_SY 0; have := hY_SY 1; have := hY_SY 2; omega
    have hcard_all : (Finset.univ \ X₀).card + X₀.card = n := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hu_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < X₀.card)
  have hu₁_out : part1XVar u₁ ∉ S ∧ ∀ c : Fin 3, part1YVar (π c u₁) ∉ S :=
    (Finset.mem_filter.mp hu₁).2
  have hu₂_out : part1XVar u₂ ∉ S ∧ ∀ c : Fin 3, part1YVar (π c u₂) ∉ S :=
    (Finset.mem_filter.mp hu₂).2
  -- Define the `S`-fixing substitution `φ_kill` nullifying gates `c₁` and `c₂` while keeping `c₀` alive!
  let φ_kill : MvPolynomial (Fin (2 * n)) F →ₐ[F] MvPolynomial (Fin (2 * n)) F :=
    MvPolynomial.aeval fun w =>
      if w = part1XVar u₁ then -(1 + MvPolynomial.X (part1YVar (π c₁ u₁)))
      else if w = part1XVar u₂ then -(1 + MvPolynomial.X (part1YVar (π c₂ u₂)))
      else MvPolynomial.X w
  have hφ_fixS : ∀ w ∈ S, φ_kill (MvPolynomial.X w) = MvPolynomial.X w := fun w hw => by
    have h1 : w ≠ part1XVar u₁ := fun h => hu₁_out.1 (h ▸ hw)
    have h2 : w ≠ part1XVar u₂ := fun h => hu₂_out.1 (h ▸ hw)
    simp [φ_kill, h1, h2]
  have hφ_outS : ∀ w ∉ S, ∀ u ∈ (φ_kill (MvPolynomial.X w)).vars, u ∉ S := by
    intro w hw u hu
    simp only [φ_kill, MvPolynomial.aeval_X] at hu
    split_ifs at hu with h1 h2
    · rw [MvPolynomial.vars_neg] at hu
      have hsub := MvPolynomial.vars_add_subset (1 : MvPolynomial (Fin (2 * n)) F)
        (MvPolynomial.X (part1YVar (π c₁ u₁))) hu
      simp only [MvPolynomial.vars_one, Finset.empty_union] at hsub
      exact (Finset.mem_singleton.mp (vars_X_subset _ hsub)) ▸ hu₁_out.2 c₁
    · rw [MvPolynomial.vars_neg] at hu
      have hsub := MvPolynomial.vars_add_subset (1 : MvPolynomial (Fin (2 * n)) F)
        (MvPolynomial.X (part1YVar (π c₂ u₂))) hu
      simp only [MvPolynomial.vars_one, Finset.empty_union] at hsub
      exact (Finset.mem_singleton.mp (vars_X_subset _ hsub)) ▸ hu₂_out.2 c₂
    · exact (Finset.mem_singleton.mp (vars_X_subset w hu)) ▸ hw
  have hkill_c1 : φ_kill (prodGatePoly (knsPart1Gate F (π c₁))) = 0 := by
    rw [prodGatePoly_knsPart1Gate, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ u₁) ?_
    have hne1 : part1YVar (π c₁ u₁) ≠ part1XVar u₁ := (part1XVar_ne_part1YVar _ _).symm
    have hne2 : part1YVar (π c₁ u₁) ≠ part1XVar u₂ := (part1XVar_ne_part1YVar _ _).symm
    simp only [map_add, map_one, φ_kill, MvPolynomial.aeval_X, ↓reduceIte, hne1, hne2]
    ring
  have hkill_c2 : φ_kill (prodGatePoly (knsPart1Gate F (π c₂))) = 0 := by
    rw [prodGatePoly_knsPart1Gate, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ u₂) ?_
    have hne : part1XVar u₂ ≠ part1XVar u₁ := fun h => hu_ne (part1XVar_inj h).symm
    have hne1 : part1YVar (π c₂ u₂) ≠ part1XVar u₁ := (part1XVar_ne_part1YVar _ _).symm
    have hne2 : part1YVar (π c₂ u₂) ≠ part1XVar u₂ := (part1XVar_ne_part1YVar _ _).symm
    simp only [map_add, map_one, φ_kill, MvPolynomial.aeval_X, hne, ↓reduceIte, hne1, hne2]
    ring
  have hle1 : evalDim F S (φ_kill (prodGatePoly (knsPart1Gate F (π c₀)))) ≤
      evalDim F S (knsPart1Circuit F π).toMvPoly := by
    have hkill_eq : φ_kill (knsPart1Circuit F π).toMvPoly =
        φ_kill (prodGatePoly (knsPart1Gate F (π c₀))) := by
      rw [hsum_gates, map_add, map_add, hkill_c1, hkill_c2, add_zero, add_zero]
    rw [← hkill_eq]
    exact evalDim_le_of_fixing_hom F S φ_kill hφ_fixS hφ_outS (knsPart1Circuit F π).toMvPoly
  -- Zero-substitution `S \ Z := 0` isolating the `T` partially touched factors in `I := partTouch c₀`.
  let I : Finset (Fin n) := partTouch c₀
  let zPick (u : Fin n) : Fin (2 * n) :=
    if part1XVar u ∈ S then part1XVar u else part1YVar (π c₀ u)
  let vPick (u : Fin n) : Fin (2 * n) :=
    if part1XVar u ∈ S then part1YVar (π c₀ u) else part1XVar u
  let Z : Finset (Fin (2 * n)) := I.image zPick
  have hZ_sub : Z ⊆ S := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    have hpt := (Finset.mem_filter.mp hu).2
    dsimp only [zPick]; split_ifs with hx
    · exact hx
    · exact (hpt.resolve_left fun h => hx h.1).2
  have hz_inj : Set.InjOn zPick (I : Set (Fin n)) := by
    intro a _ b _ heq
    dsimp only [zPick] at heq
    split_ifs at heq with h1 h2
    · exact part1XVar_inj heq
    · exact absurd heq (part1XVar_ne_part1YVar _ _)
    · exact absurd heq.symm (part1XVar_ne_part1YVar _ _)
    · exact (π c₀).injective (part1YVar_inj heq)
  have hv_inj : Set.InjOn vPick (I : Set (Fin n)) := by
    intro a _ b _ heq
    dsimp only [vPick] at heq
    split_ifs at heq with h1 h2
    · exact (π c₀).injective (part1YVar_inj heq)
    · exact absurd heq.symm (part1XVar_ne_part1YVar _ _)
    · exact absurd heq (part1XVar_ne_part1YVar _ _)
    · exact part1XVar_inj heq
  have hv_notS : ∀ u ∈ I, vPick u ∉ S := by
    intro u hu
    have hpt := (Finset.mem_filter.mp hu).2
    dsimp only [vPick]; split_ifs with hx
    · exact (hpt.resolve_right fun h => h.1 hx).2
    · exact hx
  have hle2 := evalDim_subset_zero_le F hZ_sub (φ_kill (prodGatePoly (knsPart1Gate F (π c₀))))
  -- Evaluate `partialEval (S \ Z) 0 (φ_kill P_{c₀})` and apply `evalDim_partially_touched_product_lb`!
  let ψ0 : MvPolynomial (Fin (2 * n)) F →ₐ[F] MvPolynomial (Fin (2 * n)) F := partialEval (S \ Z) 0
  let fRest : MvPolynomial (Fin (2 * n)) F :=
    ∏ u ∈ Finset.univ \ I,
      ψ0 (φ_kill (1 + MvPolynomial.X (part1XVar u) + MvPolynomial.X (part1YVar (π c₀ u))))
  have hsplit_prod : ψ0 (φ_kill (prodGatePoly (knsPart1Gate F (π c₀)))) =
      (∏ u ∈ I, (1 + MvPolynomial.X (zPick u) + MvPolynomial.X (vPick u) + 0)) * fRest := by
    have hsp := Finset.prod_sdiff
      (f := fun u => ψ0 (φ_kill (1 + MvPolynomial.X (part1XVar u) + MvPolynomial.X (part1YVar (π c₀ u)))))
      (Finset.subset_univ I)
    rw [prodGatePoly_knsPart1Gate, map_prod, map_prod, ← hsp]
    change fRest * _ = _
    rw [mul_comm fRest]
    congr 1
    refine Finset.prod_congr rfl fun u hu => ?_
    have hpt := (Finset.mem_filter.mp hu).2
    have hne1 : u ≠ u₁ := by
      rintro rfl; rcases hpt with ⟨h, _⟩ | ⟨_, h⟩
      · exact hu₁_out.1 h
      · exact hu₁_out.2 c₀ h
    have hne2 : u ≠ u₂ := by
      rintro rfl; rcases hpt with ⟨h, _⟩ | ⟨_, h⟩
      · exact hu₂_out.1 h
      · exact hu₂_out.2 c₀ h
    have hφ_u : φ_kill (1 + MvPolynomial.X (part1XVar u) + MvPolynomial.X (part1YVar (π c₀ u))) =
        1 + MvPolynomial.X (zPick u) + MvPolynomial.X (vPick u) := by
      have hx1 : part1XVar u ≠ part1XVar u₁ := fun h => hne1 (part1XVar_inj h)
      have hx2 : part1XVar u ≠ part1XVar u₂ := fun h => hne2 (part1XVar_inj h)
      simp only [map_add, map_one, φ_kill, MvPolynomial.aeval_X, hx1, hx2,
        ↓reduceIte, Ne.symm (part1XVar_ne_part1YVar _ _)]
      dsimp only [zPick, vPick]; split_ifs <;> ring
    rw [hφ_u, add_zero, map_add, map_add, map_one]
    have hz_not : zPick u ∉ S \ Z := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem zPick hu)
    have hv_not : vPick u ∉ S \ Z := fun h => hv_notS u hu (Finset.mem_sdiff.mp h).1
    simp [ψ0, hz_not, hv_not]
  have hfRest_ne : fRest ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
    have hnotI : u ∉ I := (Finset.mem_sdiff.mp hu).2
    by_cases hxS : part1XVar u ∈ S
    · -- Since `u ∉ I`, BOTH `x_u` and `y_{π c₀ u}` belong to `S \ Z` → evaluates to `1 + 0 + 0 = 1 ≠ 0`!
      have hyS : part1YVar (π c₀ u) ∈ S := by
        by_contra hny; exact hnotI (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl ⟨hxS, hny⟩⟩)
      have hx_notZ : part1XVar u ∉ Z := by
        intro hmem; obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hmem
        dsimp only [zPick] at heq; split_ifs at heq with h'
        · exact hnotI (part1XVar_inj heq ▸ hu')
        · exact part1XVar_ne_part1YVar _ _ heq.symm
      have hy_notZ : part1YVar (π c₀ u) ∉ Z := by
        intro hmem; obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hmem
        dsimp only [zPick] at heq; split_ifs at heq with h'
        · exact part1XVar_ne_part1YVar _ _ heq
        · exact hnotI ((π c₀).injective (part1YVar_inj heq) ▸ hu')
      have h1 : ψ0 (φ_kill (1 + MvPolynomial.X (part1XVar u) + MvPolynomial.X (part1YVar (π c₀ u)))) = 1 := by
        have hφ1 : φ_kill (1 + MvPolynomial.X (part1XVar u) + MvPolynomial.X (part1YVar (π c₀ u))) =
            1 + MvPolynomial.X (part1XVar u) + MvPolynomial.X (part1YVar (π c₀ u)) := by
          rw [map_add, map_add, map_one, hφ_fixS _ hxS, hφ_fixS _ hyS]
        rw [hφ1, map_add, map_add, map_one]
        simp [ψ0, Finset.mem_sdiff.mpr ⟨hxS, hx_notZ⟩, Finset.mem_sdiff.mpr ⟨hyS, hy_notZ⟩]
      rw [h1]; exact one_ne_zero
    · -- Neither `x_u` nor `y_{π c₀ u}` is in `S`.
      have hy_notS : part1YVar (π c₀ u) ∉ S := fun hyS =>
        hnotI (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr ⟨hxS, hyS⟩⟩)
      by_cases hu1 : u = u₁
      · rw [hu1] at hy_notS ⊢
        have heval : ψ0 (φ_kill (1 + MvPolynomial.X (part1XVar u₁) + MvPolynomial.X (part1YVar (π c₀ u₁)))) =
            MvPolynomial.X (part1YVar (π c₀ u₁)) - MvPolynomial.X (part1YVar (π c₁ u₁)) := by
          have h1 : φ_kill (1 + MvPolynomial.X (part1XVar u₁) + MvPolynomial.X (part1YVar (π c₀ u₁))) =
              MvPolynomial.X (part1YVar (π c₀ u₁)) - MvPolynomial.X (part1YVar (π c₁ u₁)) := by
            simp only [map_add, map_one, φ_kill, MvPolynomial.aeval_X, ↓reduceIte,
              Ne.symm (part1XVar_ne_part1YVar _ _)]
            ring
          rw [h1, map_sub]
          have hnot0 : part1YVar (π c₀ u₁) ∉ S \ Z := fun h => hy_notS (Finset.mem_sdiff.mp h).1
          have hnot1 : part1YVar (π c₁ u₁) ∉ S \ Z := fun h => hu₁_out.2 c₁ (Finset.mem_sdiff.mp h).1
          simp [ψ0, hnot0, hnot1]
        rw [heval]
        intro h0
        have hc := congrArg (MvPolynomial.coeffAddMonoidHom (Finsupp.single (part1YVar (π c₀ u₁)) 1)) h0
        have hne_y : part1YVar (π c₁ u₁) ≠ part1YVar (π c₀ u₁) := fun heq =>
          hπ_disj c₀ c₁ hc_ne01 u₁ (part1YVar_inj heq).symm
        simp only [map_sub, map_zero, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_X] at hc
        have hne_fs : Finsupp.single (part1YVar (π c₁ u₁)) 1 ≠
            Finsupp.single (part1YVar (π c₀ u₁)) 1 := fun heq =>
          hne_y (by
            have hval := congrArg (fun d : Fin (2 * n) →₀ Nat => d (part1YVar (π c₁ u₁))) heq
            by_contra h'; simp [h'] at hval)
        simp [hne_fs] at hc
      · by_cases hu2 : u = u₂
        · rw [hu2] at hy_notS ⊢
          have hne12 : part1XVar u₂ ≠ part1XVar u₁ := fun h => hu_ne (part1XVar_inj h).symm
          have heval : ψ0 (φ_kill (1 + MvPolynomial.X (part1XVar u₂) + MvPolynomial.X (part1YVar (π c₀ u₂)))) =
              MvPolynomial.X (part1YVar (π c₀ u₂)) - MvPolynomial.X (part1YVar (π c₂ u₂)) := by
            have h1 : φ_kill (1 + MvPolynomial.X (part1XVar u₂) + MvPolynomial.X (part1YVar (π c₀ u₂))) =
                MvPolynomial.X (part1YVar (π c₀ u₂)) - MvPolynomial.X (part1YVar (π c₂ u₂)) := by
              simp only [map_add, map_one, φ_kill, MvPolynomial.aeval_X, hne12, ↓reduceIte,
                Ne.symm (part1XVar_ne_part1YVar _ _)]
              ring
            rw [h1, map_sub]
            have hnot0 : part1YVar (π c₀ u₂) ∉ S \ Z := fun h => hy_notS (Finset.mem_sdiff.mp h).1
            have hnot2 : part1YVar (π c₂ u₂) ∉ S \ Z := fun h => hu₂_out.2 c₂ (Finset.mem_sdiff.mp h).1
            simp [ψ0, hnot0, hnot2]
          rw [heval]
          intro h0
          have hc := congrArg (MvPolynomial.coeffAddMonoidHom (Finsupp.single (part1YVar (π c₀ u₂)) 1)) h0
          have hne_y : part1YVar (π c₂ u₂) ≠ part1YVar (π c₀ u₂) := fun heq =>
            hπ_disj c₀ c₂ hc_ne02 u₂ (part1YVar_inj heq).symm
          simp only [map_sub, map_zero, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_X] at hc
          have hne_fs : Finsupp.single (part1YVar (π c₂ u₂)) 1 ≠
              Finsupp.single (part1YVar (π c₀ u₂)) 1 := fun heq =>
            hne_y (by
              have hval := congrArg (fun d : Fin (2 * n) →₀ Nat => d (part1YVar (π c₂ u₂))) heq
              by_contra h'; simp [h'] at hval)
          simp [hne_fs] at hc
        · -- Generic untouched factor: constant term is `1 ≠ 0`.
          have hx1 : part1XVar u ≠ part1XVar u₁ := fun h => hu1 (part1XVar_inj h)
          have hx2 : part1XVar u ≠ part1XVar u₂ := fun h => hu2 (part1XVar_inj h)
          have hnotx : part1XVar u ∉ S \ Z := fun h => hxS (Finset.mem_sdiff.mp h).1
          have hnoty : part1YVar (π c₀ u) ∉ S \ Z := fun h => hy_notS (Finset.mem_sdiff.mp h).1
          have heval : ψ0 (φ_kill (1 + MvPolynomial.X (part1XVar u) + MvPolynomial.X (part1YVar (π c₀ u)))) =
              1 + MvPolynomial.X (part1XVar u) + MvPolynomial.X (part1YVar (π c₀ u)) := by
            have hφ1 : φ_kill (1 + MvPolynomial.X (part1XVar u) + MvPolynomial.X (part1YVar (π c₀ u))) =
                1 + MvPolynomial.X (part1XVar u) + MvPolynomial.X (part1YVar (π c₀ u)) := by
              simp only [map_add, map_one, φ_kill, MvPolynomial.aeval_X, hx1, hx2, ↓reduceIte,
                Ne.symm (part1XVar_ne_part1YVar _ _)]
            rw [hφ1, map_add, map_add, map_one]
            simp [ψ0, hnotx, hnoty]
          rw [heval]
          intro h0
          have hc := congrArg (MvPolynomial.eval (fun _ => (0 : F))) h0
          simp at hc
  have hfRest_avoid : ∀ w ∈ fRest.vars, w ∉ Z := by
    intro w hw hwZ
    obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (vars_prod_subset_biUnion _ _ hw)
    have hnotI : u ∉ I := (Finset.mem_sdiff.mp hu).2
    have hwS : w ∈ S := hZ_sub hwZ
    by_cases hxS : part1XVar u ∈ S
    · have hyS : part1YVar (π c₀ u) ∈ S := by
        by_contra hny; exact hnotI (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl ⟨hxS, hny⟩⟩)
      have hx_notZ : part1XVar u ∉ Z := by
        intro hmem; obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hmem
        dsimp only [zPick] at heq; split_ifs at heq with h'
        · exact hnotI (part1XVar_inj heq ▸ hu')
        · exact part1XVar_ne_part1YVar _ _ heq.symm
      have hy_notZ : part1YVar (π c₀ u) ∉ Z := by
        intro hmem; obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hmem
        dsimp only [zPick] at heq; split_ifs at heq with h'
        · exact part1XVar_ne_part1YVar _ _ heq
        · exact hnotI ((π c₀).injective (part1YVar_inj heq) ▸ hu')
      have h1 : ψ0 (φ_kill (1 + MvPolynomial.X (part1XVar u) + MvPolynomial.X (part1YVar (π c₀ u)))) = 1 := by
        have hφ1 : φ_kill (1 + MvPolynomial.X (part1XVar u) + MvPolynomial.X (part1YVar (π c₀ u))) =
            1 + MvPolynomial.X (part1XVar u) + MvPolynomial.X (part1YVar (π c₀ u)) := by
          rw [map_add, map_add, map_one, hφ_fixS _ hxS, hφ_fixS _ hyS]
        rw [hφ1, map_add, map_add, map_one]
        simp [ψ0, Finset.mem_sdiff.mpr ⟨hxS, hx_notZ⟩, Finset.mem_sdiff.mpr ⟨hyS, hy_notZ⟩]
      rw [h1] at hwu; simp at hwu
    · have hy_notS : part1YVar (π c₀ u) ∉ S := fun hyS =>
        hnotI (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr ⟨hxS, hyS⟩⟩)
      -- Neither `x_u` nor `y_{π c₀ u}` is in `S`, so `φ_kill` produces only `Sᶜ`-variables.
      simp only [map_add, map_one] at hwu
      have hv_sum := MvPolynomial.vars_add_subset _ _ hwu
      rcases Finset.mem_union.mp hv_sum with h12 | h3
      · rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h12) with h1 | h2
        · simp at h1
        · have hvars_x : ∀ q ∈ (φ_kill (MvPolynomial.X (part1XVar u))).vars, q ∉ S :=
            hφ_outS _ hxS
          have hpsi_fix : ψ0 (φ_kill (MvPolynomial.X (part1XVar u))) = φ_kill (MvPolynomial.X (part1XVar u)) :=
            partialEval_eq_self_of_disjoint 0 fun q hq hmem => hvars_x q hq (Finset.mem_sdiff.mp hmem).1
          rw [hpsi_fix] at h2
          exact hvars_x w h2 hwS
      · have hvars_y : ∀ q ∈ (φ_kill (MvPolynomial.X (part1YVar (π c₀ u)))).vars, q ∉ S :=
          hφ_outS _ hy_notS
        have hpsi_fix : ψ0 (φ_kill (MvPolynomial.X (part1YVar (π c₀ u)))) =
            φ_kill (MvPolynomial.X (part1YVar (π c₀ u))) :=
          partialEval_eq_self_of_disjoint 0 fun q hq hmem => hvars_y q hq (Finset.mem_sdiff.mp hmem).1
        rw [hpsi_fix] at h3
        exact hvars_y w h3 hwS
  have hlb := evalDim_partially_touched_product_lb_emb F ⟨part1XVar, part1XVar_inj⟩ I zPick vPick
    (fun _ => 0) fRest hz_inj hv_inj (fun u hu hmem => hv_notS u hu (hZ_sub hmem))
    (fun _ _ _ hw => by simp at hw) hfRest_avoid hfRest_ne
  rw [← hsplit_prod] at hlb
  exact hlb.trans (hle2.trans hle1)

/-- **KNS Theorem 2 / STACS Theorem 7 Part 1 (Parametric ROABP Width Lower Bound):**
Over any field `[Field F]`, any `ROABP F (2 * n) w` computing `knsPart1Circuit F π` (for any
`SimpleBipartite3RegularExpander n h` with `6 ≤ n`) has width `w ≥ 2 ^ T` with
`h * (n : ℝ) ≤ 30 * (T : ℝ)`. -/
theorem kns16_thm2_part1_roabp_lb_parametric (F : Type) [Field F] {n w : Nat} {h : ℝ} (hn : 6 ≤ n)
    (E : SimpleBipartite3RegularExpander n h)
    (π : Fin 3 → Equiv.Perm (Fin n))
    (hπ_adj : ∀ c : Fin 3, ∀ u : Fin n, E.adj u (π c u) = true)
    (hπ_disj : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → ∀ u : Fin n, π c₁ u ≠ π c₂ u)
    (hπ_iff : ∀ u v : Fin n, E.adj u v = true ↔ ∃ c : Fin 3, π c u = v)
    (B : ROABP F (2 * n) w) (hB : B.toMvPoly = (knsPart1Circuit F π).toMvPoly) :
    ∃ T : Nat, h * (n : ℝ) ≤ 30 * (T : ℝ) ∧ 2 ^ T ≤ w := by
  let m : Nat := (n + 9) / 10
  have hm_le : m ≤ 2 * n := by dsimp [m]; omega
  let S : Finset (Fin (2 * n)) := roabpPrefixSet B.order m
  have hScard : S.card = m := roabpPrefixSet_card B.order hm_le
  obtain ⟨T, hT_lb, hED⟩ :=
    kns16_thm2_part1_evalDim_lb F hn E π hπ_adj hπ_disj hπ_iff S hScard
  refine ⟨T, hT_lb, hED.trans ?_⟩
  rw [← hB]
  exact (kns16_lemma12_roabp_evalDim_le B m hm_le).2

/-- **KNS Theorem 2 / STACS Theorem 7 Part 1 — Unconditional Over ALL Fields `F`
(`kns16_thm2_part1_unconditional`):**
For every field `[Field F]` and every `k : Nat`, setting `n = 3 * 2 ^ (k + 1) ≥ 6` (`2 * n`
variables), there exists an explicit syntactic multilinear `ΣΠΣ` circuit `C` of top fan-in `3`,
at most `2` variables per linear form, exact wire count `3 + 12 * n`, and `2`-set-multilinear
superposition, such that **every** `ROABP F (2 * n) w` computing `C.toMvPoly` has width
`2 ^ (n / 360) ≤ w` (and in fact `∃ T, n ≤ 360 * T ∧ 2 ^ T ≤ w`). -/
theorem kns16_thm2_part1_unconditional (F : Type) [Field F] (k : Nat) :
    let n := 3 * 2 ^ (k + 1)
    ∃ C : Depth3SPSCircuit F (2 * n),
      C.topFanIn = 3 ∧
      IsMultilinearSPS C ∧
      (∀ P ∈ C.gates, ∀ ℓ ∈ P, ℓ.varSupport.card ≤ 2) ∧
      C.wireCount = 3 + 12 * n ∧
      HasSuperpositionBaseSets C 2 ∧
      ∀ (w : Nat) (B : ROABP F (2 * n) w), B.toMvPoly = C.toMvPoly →
        2 ^ (n / 360) ≤ w ∧ ∃ T : Nat, n ≤ 360 * T ∧ 2 ^ T ≤ w := by
  intro n
  let E := ramanujanBipartite3RegularTower (k + 1)
  obtain ⟨π, hπ_adj, hπ_disj, hπ_iff⟩ := E.matchingDecomp
  have hn6 : 6 ≤ n := by
    have h2 : 2 ≤ 2 ^ (k + 1) := by
      rw [pow_succ]; have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega); omega
    dsimp [n]; omega
  obtain ⟨hfan, hml, hvars, hwire, hsup⟩ := knsPart1Circuit_upper_bounds F π
  refine ⟨knsPart1Circuit F π, hfan, hml, hvars, hwire, hsup, fun w B hB => ?_⟩
  obtain ⟨T, hT_real, h2T⟩ :=
    kns16_thm2_part1_roabp_lb_parametric F hn6 E π hπ_adj hπ_disj hπ_iff B hB
  have h360 : n ≤ 360 * T := by
    have hr : (n : ℝ) ≤ 360 * (T : ℝ) := by linarith
    exact_mod_cast hr
  have hdiv : n / 360 ≤ T := by omega
  exact ⟨(Nat.pow_le_pow_right (by omega) hdiv).trans h2T, T, h360, h2T⟩

end Direction1Part1

/-! ## Section 4: Direction 1 — Main Theorem 1 Part 2 (Top Fan-In `2`, `≤ 3` Vars/Form) & Sharp Threshold -/

section Direction1Part2

/-- Variable index for matching `0` (`x_u`, `0 ≤ idx < n`) inside `Fin (3 * n)`. -/
def part2XVar {n : Nat} (u : Fin n) : Fin (3 * n) := ⟨u.val, by omega⟩

/-- Variable index for matching `1` (`y_u`, `n ≤ idx < 2 * n`) inside `Fin (3 * n)`. -/
def part2YVar {n : Nat} (u : Fin n) : Fin (3 * n) := ⟨n + u.val, by omega⟩

/-- Variable index for matching `2` (`z_u`, `2 * n ≤ idx < 3 * n`) inside `Fin (3 * n)`. -/
def part2ZVar {n : Nat} (u : Fin n) : Fin (3 * n) := ⟨2 * n + u.val, by omega⟩

/-- `part2XVar` is injective. -/
theorem part2XVar_inj {n : Nat} : Function.Injective (@part2XVar n) := fun _ _ h => Fin.ext (Fin.mk.inj h)
/-- `part2YVar` is injective. -/
theorem part2YVar_inj {n : Nat} : Function.Injective (@part2YVar n) := fun _ _ h =>
  Fin.ext (by have := Fin.mk.inj h; omega)
/-- `part2ZVar` is injective. -/
theorem part2ZVar_inj {n : Nat} : Function.Injective (@part2ZVar n) := fun _ _ h =>
  Fin.ext (by have := Fin.mk.inj h; omega)

/-- `X`- and `Y`-variable ranges in `Fin (3 * n)` are disjoint. -/
theorem part2X_ne_Y {n : Nat} (a b : Fin n) : part2XVar a ≠ part2YVar b := by
  intro h; have := Fin.mk.inj h; have := a.isLt; omega
/-- `X`- and `Z`-variable ranges in `Fin (3 * n)` are disjoint. -/
theorem part2X_ne_Z {n : Nat} (a b : Fin n) : part2XVar a ≠ part2ZVar b := by
  intro h; have := Fin.mk.inj h; have := a.isLt; omega
/-- `Y`- and `Z`-variable ranges in `Fin (3 * n)` are disjoint. -/
theorem part2Y_ne_Z {n : Nat} (a b : Fin n) : part2YVar a ≠ part2ZVar b := by
  intro h; have := Fin.mk.inj h; have := a.isLt; omega

/-- Left-vertex product gate `P_L = ∏_{u : Fin n} (1 + x_u + y_u + z_u)` in `Fin (3 * n)`. -/
def knsPart2LeftGate (F : Type) [Zero F] [One F] (n : Nat) : List (AffLinearForm F (3 * n)) :=
  (List.finRange n).map fun u =>
    AffLinearForm.oneAddThreeVars (part2XVar u) (part2YVar u) (part2ZVar u)

/-- Right-vertex product gate `P_R = ∏_{v : Fin n} (1 + x_{π_0⁻¹ v} + y_{π_1⁻¹ v} + z_{π_2⁻¹ v})`. -/
def knsPart2RightGate (F : Type) [Zero F] [One F] {n : Nat}
    (π : Fin 3 → Equiv.Perm (Fin n)) : List (AffLinearForm F (3 * n)) :=
  (List.finRange n).map fun v =>
    AffLinearForm.oneAddThreeVars
      (part2XVar ((π 0).symm v)) (part2YVar ((π 1).symm v)) (part2ZVar ((π 2).symm v))

/-- **KNS Theorem 2 Part 2 Circuit (`knsPart2Circuit`):**
`P_L + P_R` in `3 * n` variables (top fan-in `2`, `≤ 3` variables per linear form). -/
def knsPart2Circuit (F : Type) [Zero F] [One F] {n : Nat}
    (π : Fin 3 → Equiv.Perm (Fin n)) : Depth3SPSCircuit F (3 * n) where
  gates := [knsPart2LeftGate F n, knsPart2RightGate F π]

/-- Product-gate polynomial formulas for `knsPart2LeftGate` and `knsPart2RightGate`. -/
theorem prodGatePoly_knsPart2LeftGate (F : Type) [CommSemiring F] (n : Nat) :
    prodGatePoly (knsPart2LeftGate F n) =
      ∏ u : Fin n,
        (1 + MvPolynomial.X (part2XVar u) + MvPolynomial.X (part2YVar u) + MvPolynomial.X (part2ZVar u)) := by
  unfold prodGatePoly knsPart2LeftGate
  rw [List.map_map, ← List.prod_ofFn]
  have hfn : List.ofFn (fun u : Fin n =>
      (1 + MvPolynomial.X (part2XVar u) + MvPolynomial.X (part2YVar u) +
        MvPolynomial.X (part2ZVar u) : MvPolynomial (Fin (3 * n)) F)) =
      (List.finRange n).map (AffLinearForm.toMvPoly ∘ fun u =>
        AffLinearForm.oneAddThreeVars (F := F) (part2XVar u) (part2YVar u) (part2ZVar u)) := by
    rw [List.ofFn_eq_map]
    refine List.map_congr_left fun u _ => ?_
    exact (AffLinearForm.toMvPoly_oneAddThreeVars (part2X_ne_Y u u) (part2X_ne_Z u u) (part2Y_ne_Z u u)).symm
  rw [← hfn]

/-- Product-gate polynomial formula for `knsPart2RightGate`. -/
theorem prodGatePoly_knsPart2RightGate (F : Type) [CommSemiring F] {n : Nat}
    (π : Fin 3 → Equiv.Perm (Fin n)) :
    prodGatePoly (knsPart2RightGate F π) =
      ∏ v : Fin n,
        (1 + MvPolynomial.X (part2XVar ((π 0).symm v)) +
          MvPolynomial.X (part2YVar ((π 1).symm v)) +
          MvPolynomial.X (part2ZVar ((π 2).symm v))) := by
  unfold prodGatePoly knsPart2RightGate
  rw [List.map_map, ← List.prod_ofFn]
  have hfn : List.ofFn (fun v : Fin n =>
      (1 + MvPolynomial.X (part2XVar ((π 0).symm v)) +
        MvPolynomial.X (part2YVar ((π 1).symm v)) +
        MvPolynomial.X (part2ZVar ((π 2).symm v)) : MvPolynomial (Fin (3 * n)) F)) =
      (List.finRange n).map (AffLinearForm.toMvPoly ∘ fun v =>
        AffLinearForm.oneAddThreeVars (F := F)
          (part2XVar ((π 0).symm v)) (part2YVar ((π 1).symm v)) (part2ZVar ((π 2).symm v))) := by
    rw [List.ofFn_eq_map]
    refine List.map_congr_left fun v _ => ?_
    exact (AffLinearForm.toMvPoly_oneAddThreeVars
      (part2X_ne_Y _ _) (part2X_ne_Z _ _) (part2Y_ne_Z _ _)).symm
  rw [← hfn]

/-- Exact top fan-in (`2`), syntactic multilinearity, `≤ 3` vars/form, exact wire count `2 + 10n`,
and `3`-set-multilinear superposition upper bounds for `knsPart2Circuit`. -/
theorem knsPart2Circuit_upper_bounds (F : Type) [Field F] {n : Nat}
    (π : Fin 3 → Equiv.Perm (Fin n)) :
    (knsPart2Circuit F π).topFanIn = 2 ∧
    IsMultilinearSPS (knsPart2Circuit F π) ∧
    (∀ P ∈ (knsPart2Circuit F π).gates, ∀ ℓ ∈ P, ℓ.varSupport.card ≤ 3) ∧
    (knsPart2Circuit F π).wireCount = 2 + 10 * n ∧
    HasSuperpositionBaseSets (knsPart2Circuit F π) 3 := by
  have hml_gen : ∀ (σ₀ σ₁ σ₂ : Equiv.Perm (Fin n)),
      IsMultilinearGate ((List.finRange n).map fun u =>
        AffLinearForm.oneAddThreeVars (F := F) (part2XVar (σ₀ u)) (part2YVar (σ₁ u)) (part2ZVar (σ₂ u))) := by
    intro σ₀ σ₁ σ₂ i j hij
    have hi : i.val < n := by simpa using i.isLt
    have hj : j.val < n := by simpa using j.isLt
    simp only [List.getElem_map, List.getElem_finRange, AffLinearForm.varSupport_oneAddThreeVars]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h | h
    · exact hij (Fin.ext (by simpa using congrArg Fin.val (σ₀.injective (part2XVar_inj h))))
    · exact part2X_ne_Y _ _ h
    · exact part2X_ne_Z _ _ h
    · exact part2X_ne_Y _ _ h.symm
    · exact hij (Fin.ext (by simpa using congrArg Fin.val (σ₁.injective (part2YVar_inj h))))
    · exact part2Y_ne_Z _ _ h
    · exact part2X_ne_Z _ _ h.symm
    · exact part2Y_ne_Z _ _ h.symm
    · exact hij (Fin.ext (by simpa using congrArg Fin.val (σ₂.injective (part2ZVar_inj h))))
  have hml : IsMultilinearSPS (knsPart2Circuit F π) := by
    intro P hP
    simp only [knsPart2Circuit, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact hml_gen (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    · exact hml_gen (π 0).symm (π 1).symm (π 2).symm
  have hvars : ∀ P ∈ (knsPart2Circuit F π).gates, ∀ ℓ ∈ P, ℓ.varSupport.card ≤ 3 := by
    intro P hP ℓ hℓ
    simp only [knsPart2Circuit, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hℓ
      rw [AffLinearForm.varSupport_oneAddThreeVars]
      have h2 := Finset.card_le_two (a := part2YVar u) (b := part2ZVar u)
      exact (Finset.card_insert_le _ _).trans (by omega)
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hℓ
      rw [AffLinearForm.varSupport_oneAddThreeVars]
      have h2 := Finset.card_le_two (a := part2YVar ((π 1).symm v)) (b := part2ZVar ((π 2).symm v))
      exact (Finset.card_insert_le _ _).trans (by omega)
  have hgate_w : ∀ (σ₀ σ₁ σ₂ : Equiv.Perm (Fin n)),
      let P : List (AffLinearForm F (3 * n)) := (List.finRange n).map fun u =>
        AffLinearForm.oneAddThreeVars (part2XVar (σ₀ u)) (part2YVar (σ₁ u)) (part2ZVar (σ₂ u))
      P.length + (P.map AffLinearForm.supportSize).sum = 5 * n := by
    intro σ₀ σ₁ σ₂ P
    have hlen : P.length = n := by simp [P]
    have hsum : (P.map AffLinearForm.supportSize).sum = 4 * n := by
      dsimp only [P]; rw [List.map_map]
      have heq : (List.finRange n).map (AffLinearForm.supportSize ∘ fun u =>
          AffLinearForm.oneAddThreeVars (F := F) (part2XVar (σ₀ u)) (part2YVar (σ₁ u)) (part2ZVar (σ₂ u))) =
          List.replicate n 4 := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply,
            List.getElem_replicate]
          exact AffLinearForm.supportSize_oneAddThreeVars
            (part2X_ne_Y _ _) (part2X_ne_Z _ _) (part2Y_ne_Z _ _)
      rw [heq, List.sum_replicate, smul_eq_mul]; ring
    omega
  have hwire : (knsPart2Circuit F π).wireCount = 2 + 10 * n := by
    unfold Depth3SPSCircuit.wireCount knsPart2Circuit
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    have h1 := hgate_w (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    have h2 := hgate_w (π 0).symm (π 1).symm (π 2).symm
    change 2 + ((knsPart2LeftGate F n).length + ((knsPart2LeftGate F n).map AffLinearForm.supportSize).sum +
      ((knsPart2RightGate F π).length + ((knsPart2RightGate F π).map AffLinearForm.supportSize).sum)) = _
    have h1' : (knsPart2LeftGate F n).length +
        ((knsPart2LeftGate F n).map AffLinearForm.supportSize).sum = 5 * n := h1
    have h2' : (knsPart2RightGate F π).length +
        ((knsPart2RightGate F π).map AffLinearForm.supportSize).sum = 5 * n := h2
    omega
  have hsup : HasSuperpositionBaseSets (knsPart2Circuit F π) 3 := by
    let col : Fin (3 * n) → Fin 3 := fun w => if w.val < n then 0 else if w.val < 2 * n then 1 else 2
    have hcolX : ∀ u : Fin n, col (part2XVar u) = 0 := fun u => by simp [col, part2XVar, u.isLt]
    have hcolY : ∀ u : Fin n, col (part2YVar u) = 1 := fun u => by
      simp [col, part2YVar, show ¬ n + u.val < n by omega, show n + u.val < 2 * n by omega]
    have hcolZ : ∀ u : Fin n, col (part2ZVar u) = 2 := fun u => by
      simp [col, part2ZVar, show ¬ 2 * n + u.val < n by omega, show ¬ 2 * n + u.val < 2 * n by omega]
    refine ⟨col, hml, ?_⟩
    intro P hP ℓ hℓ u v hu hv hcol
    simp only [knsPart2Circuit, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;>
      (obtain ⟨a, _, rfl⟩ := List.mem_map.mp hℓ
       rw [AffLinearForm.varSupport_oneAddThreeVars, Finset.mem_insert, Finset.mem_insert,
         Finset.mem_singleton] at hu hv
       rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
         simp [hcolX, hcolY, hcolZ] at hcol ⊢)
  exact ⟨rfl, hml, hvars, hwire, hsup⟩

/-- Shared Part-2 side evaluation-dimension lower bound: if the left gate `P_L` has `T` partially
touched linear forms under a subset `S` with `2 * S.card < n`, then substituting one untouched
`x`-variable to nullify `P_R` and setting `S \ Z := 0` yields `2 ^ T ≤ evalDim F S (P_L + P_R)`. -/
private theorem part2_left_side_evalDim_lb (F : Type) [Field F] {n : Nat}
    (π : Fin 3 → Equiv.Perm (Fin n))
    (hπ_disj : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → ∀ u : Fin n, π c₁ u ≠ π c₂ u)
    (S : Finset (Fin (3 * n))) (h2S : 2 * S.card < n) :
    let B_L : Finset (Fin n) := Finset.univ.filter fun u : Fin n =>
      (part2XVar u ∈ S ∨ part2YVar u ∈ S ∨ part2ZVar u ∈ S) ∧
      (part2XVar u ∉ S ∨ part2YVar u ∉ S ∨ part2ZVar u ∉ S)
    2 ^ B_L.card ≤ evalDim F S (knsPart2Circuit F π).toMvPoly := by
  classical
  intro B_L
  -- Find an untouched right vertex `v₀ ∈ R` whose `π 0`-neighbor `u₀ = (π 0).symm v₀` is also untouched!
  let badR : Finset (Fin n) := Finset.univ.filter fun v : Fin n =>
    part2XVar ((π 0).symm v) ∈ S ∨ part2YVar ((π 1).symm v) ∈ S ∨ part2ZVar ((π 2).symm v) ∈ S
  let badL : Finset (Fin n) := Finset.univ.filter fun u : Fin n =>
    part2XVar u ∈ S ∨ part2YVar u ∈ S ∨ part2ZVar u ∈ S
  have hbadL_le : badL.card ≤ S.card := by
    let pickL (u : Fin n) : Fin (3 * n) :=
      if part2XVar u ∈ S then part2XVar u else if part2YVar u ∈ S then part2YVar u else part2ZVar u
    have hinj : Set.InjOn pickL (badL : Set (Fin n)) := by
      intro a _ b _ heq; dsimp only [pickL] at heq
      split_ifs at heq with h1 h2 h3 h4
      · exact part2XVar_inj heq
      · exact absurd heq (part2X_ne_Y _ _)
      · exact absurd heq (part2X_ne_Z _ _)
      · exact absurd heq.symm (part2X_ne_Y _ _)
      · exact part2YVar_inj heq
      · exact absurd heq (part2Y_ne_Z _ _)
      · exact absurd heq.symm (part2X_ne_Z _ _)
      · exact absurd heq.symm (part2Y_ne_Z _ _)
      · exact part2ZVar_inj heq
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card fun w hw => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    have hor := (Finset.mem_filter.mp hu).2
    dsimp only [pickL]; split_ifs with h1 h2
    · exact h1
    · exact h2
    · rcases hor with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact h
  have hbadR_le : badR.card ≤ S.card := by
    let pickR (v : Fin n) : Fin (3 * n) :=
      if part2XVar ((π 0).symm v) ∈ S then part2XVar ((π 0).symm v)
      else if part2YVar ((π 1).symm v) ∈ S then part2YVar ((π 1).symm v)
      else part2ZVar ((π 2).symm v)
    have hinj : Set.InjOn pickR (badR : Set (Fin n)) := by
      intro a _ b _ heq; dsimp only [pickR] at heq
      split_ifs at heq with h1 h2 h3 h4
      · exact (π 0).symm.injective (part2XVar_inj heq)
      · exact absurd heq (part2X_ne_Y _ _)
      · exact absurd heq (part2X_ne_Z _ _)
      · exact absurd heq.symm (part2X_ne_Y _ _)
      · exact (π 1).symm.injective (part2YVar_inj heq)
      · exact absurd heq (part2Y_ne_Z _ _)
      · exact absurd heq.symm (part2X_ne_Z _ _)
      · exact absurd heq.symm (part2Y_ne_Z _ _)
      · exact (π 2).symm.injective (part2ZVar_inj heq)
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card fun w hw => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    have hor := (Finset.mem_filter.mp hv).2
    dsimp only [pickR]; split_ifs with h1 h2
    · exact h1
    · exact h2
    · rcases hor with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact h
  let badBoth : Finset (Fin n) := badR ∪ badL.image (π 0)
  have hbadBoth_lt : badBoth.card < n := by
    have h1 : badBoth.card ≤ badR.card + (badL.image (π 0)).card := Finset.card_union_le _ _
    have h2 : (badL.image (π 0)).card = badL.card := Finset.card_image_of_injective _ (π 0).injective
    omega
  have hex_good : ∃ v₀ : Fin n, v₀ ∉ badBoth := by
    by_contra hall; push Not at hall
    have heq : badBoth = Finset.univ := Finset.eq_univ_of_forall hall
    rw [heq, Finset.card_univ, Fintype.card_fin] at hbadBoth_lt
    omega
  obtain ⟨v₀, hv₀_not⟩ := hex_good
  let u₀ : Fin n := (π 0).symm v₀
  let u₁ : Fin n := (π 1).symm v₀
  let u₂ : Fin n := (π 2).symm v₀
  have hv₀_unt : part2XVar u₀ ∉ S ∧ part2YVar u₁ ∉ S ∧ part2ZVar u₂ ∉ S := by
    have hnotR : v₀ ∉ badR := fun h => hv₀_not (Finset.mem_union_left _ h)
    simpa [badR, u₀, u₁, u₂, not_or] using hnotR
  have hu₀_unt : part2XVar u₀ ∉ S ∧ part2YVar u₀ ∉ S ∧ part2ZVar u₀ ∉ S := by
    have hnotL : u₀ ∉ badL := fun h =>
      hv₀_not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u₀, h, (π 0).apply_symm_apply v₀⟩))
    simpa [badL, not_or] using hnotL
  have hu₀_ne1 : u₀ ≠ u₁ := fun heq => by
    have h1 : π 0 u₀ = v₀ := (π 0).apply_symm_apply v₀
    have h2 : π 1 u₁ = v₀ := (π 1).apply_symm_apply v₀
    exact hπ_disj 0 1 (by decide) u₀ (h1.trans (h2.symm.trans (congrArg (π 1) heq.symm)))
  -- `S`-fixing substitution killing `P_R` via `x_{u₀} := -(1 + y_{u₁} + z_{u₂})`.
  let φ_kill : MvPolynomial (Fin (3 * n)) F →ₐ[F] MvPolynomial (Fin (3 * n)) F :=
    MvPolynomial.aeval fun w =>
      if w = part2XVar u₀ then -(1 + MvPolynomial.X (part2YVar u₁) + MvPolynomial.X (part2ZVar u₂))
      else MvPolynomial.X w
  have hφ_fixS : ∀ w ∈ S, φ_kill (MvPolynomial.X w) = MvPolynomial.X w := fun w hw => by
    have hne : w ≠ part2XVar u₀ := fun h => hv₀_unt.1 (h ▸ hw)
    simp [φ_kill, hne]
  have hφ_outS : ∀ w ∉ S, ∀ q ∈ (φ_kill (MvPolynomial.X w)).vars, q ∉ S := by
    intro w hw q hq
    simp only [φ_kill, MvPolynomial.aeval_X] at hq
    split_ifs at hq with h0
    · rw [MvPolynomial.vars_neg] at hq
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hq) with h12 | h3
      · rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h12) with h1 | h2
        · simp at h1
        · exact (Finset.mem_singleton.mp (vars_X_subset _ h2)) ▸ hv₀_unt.2.1
      · exact (Finset.mem_singleton.mp (vars_X_subset _ h3)) ▸ hv₀_unt.2.2
    · exact (Finset.mem_singleton.mp (vars_X_subset w hq)) ▸ hw
  have hkill_R : φ_kill (prodGatePoly (knsPart2RightGate F π)) = 0 := by
    rw [prodGatePoly_knsPart2RightGate, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
    simp only [map_add, map_one, φ_kill, MvPolynomial.aeval_X, show (π 0).symm v₀ = u₀ from rfl,
      ↓reduceIte, Ne.symm (part2X_ne_Y _ _), Ne.symm (part2X_ne_Z _ _),
      show (π 1).symm v₀ = u₁ from rfl, show (π 2).symm v₀ = u₂ from rfl]
    ring
  have hle1 : evalDim F S (φ_kill (prodGatePoly (knsPart2LeftGate F n))) ≤
      evalDim F S (knsPart2Circuit F π).toMvPoly := by
    have hsum : (knsPart2Circuit F π).toMvPoly =
        prodGatePoly (knsPart2LeftGate F n) + prodGatePoly (knsPart2RightGate F π) := by
      simp [Depth3SPSCircuit.toMvPoly, knsPart2Circuit]
    have hkill_eq : φ_kill (knsPart2Circuit F π).toMvPoly =
        φ_kill (prodGatePoly (knsPart2LeftGate F n)) := by
      rw [hsum, map_add, hkill_R, add_zero]
    rw [← hkill_eq]
    exact evalDim_le_of_fixing_hom F S φ_kill hφ_fixS hφ_outS (knsPart2Circuit F π).toMvPoly
  -- For each `u ∈ B_L`, pick one var in `S` (`zPick`), one var outside `S` (`vPick`), and the third (`wRem`).
  let zPick (u : Fin n) : Fin (3 * n) :=
    if part2XVar u ∈ S then part2XVar u else if part2YVar u ∈ S then part2YVar u else part2ZVar u
  let vPick (u : Fin n) : Fin (3 * n) :=
    if part2XVar u ∉ S then part2XVar u else if part2YVar u ∉ S then part2YVar u else part2ZVar u
  let wRem (u : Fin n) : Fin (3 * n) :=
    if part2XVar u ∈ S then
      if part2YVar u ∉ S then part2ZVar u else part2YVar u
    else if part2YVar u ∈ S then part2ZVar u else part2YVar u
  let Z : Finset (Fin (3 * n)) := B_L.image zPick
  have hZ_sub : Z ⊆ S := by
    intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    have hor := (Finset.mem_filter.mp hu).2.1
    dsimp only [zPick]; split_ifs with h1 h2
    · exact h1
    · exact h2
    · rcases hor with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact h
  have hv_notS : ∀ u ∈ B_L, vPick u ∉ S := by
    intro u hu
    have hor := (Finset.mem_filter.mp hu).2.2
    dsimp only [vPick]
    by_cases h1 : part2XVar u ∉ S
    · simp [h1]
    · by_cases h2 : part2YVar u ∉ S
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte]
        rcases hor with h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact h
  have htriple_sum : ∀ u ∈ B_L,
      (MvPolynomial.X (part2XVar u) + MvPolynomial.X (part2YVar u) + MvPolynomial.X (part2ZVar u) :
        MvPolynomial (Fin (3 * n)) F) =
      MvPolynomial.X (zPick u) + MvPolynomial.X (vPick u) + MvPolynomial.X (wRem u) := by
    intro u hu
    obtain ⟨h_in, h_out⟩ := (Finset.mem_filter.mp hu).2
    dsimp only [zPick, vPick, wRem]
    by_cases hx : part2XVar u ∈ S <;> by_cases hy : part2YVar u ∈ S <;> by_cases hz : part2ZVar u ∈ S
    · exfalso; rcases h_out with h | h | h <;> [exact h hx; exact h hy; exact h hz]
    · simp only [hx, hy, ↓reduceIte, not_true_eq_false]; ring
    · simp only [hx, hy, ↓reduceIte, not_true_eq_false, not_false_eq_true]
    · simp only [hx, hy, ↓reduceIte, not_true_eq_false, not_false_eq_true]
    · simp only [hx, hy, ↓reduceIte, not_false_eq_true]; ring
    · simp only [hx, hy, ↓reduceIte, not_false_eq_true]; ring
    · simp only [hx, hy, ↓reduceIte, not_false_eq_true]; ring
    · exfalso; rcases h_in with h | h | h <;> [exact hx h; exact hy h; exact hz h]
  have hvar_idx_eq : ∀ u : Fin n, ∀ q ∈ ({part2XVar u, part2YVar u, part2ZVar u} : Finset (Fin (3 * n))),
      q.val % n = u.val := by
    intro u q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact Nat.mod_eq_of_lt u.isLt
    · simp [part2YVar, Nat.add_mod_left, Nat.mod_eq_of_lt u.isLt]
    · simp [part2ZVar, show 2 * n + u.val = u.val + n * 2 by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt u.isLt]
  have hz_mem3 : ∀ u : Fin n, zPick u ∈ ({part2XVar u, part2YVar u, part2ZVar u} : Finset (Fin (3 * n))) := by
    intro u; dsimp only [zPick]; split_ifs <;> simp
  have hv_mem3 : ∀ u : Fin n, vPick u ∈ ({part2XVar u, part2YVar u, part2ZVar u} : Finset (Fin (3 * n))) := by
    intro u; dsimp only [vPick]; split_ifs <;> simp
  have hw_mem3 : ∀ u : Fin n, wRem u ∈ ({part2XVar u, part2YVar u, part2ZVar u} : Finset (Fin (3 * n))) := by
    intro u; dsimp only [wRem]; split_ifs <;> simp
  have hz_inj : Set.InjOn zPick (B_L : Set (Fin n)) := fun a _ b _ heq =>
    Fin.ext (by rw [← hvar_idx_eq a _ (hz_mem3 a), heq, hvar_idx_eq b _ (hz_mem3 b)])
  have hv_inj : Set.InjOn vPick (B_L : Set (Fin n)) := fun a _ b _ heq =>
    Fin.ext (by rw [← hvar_idx_eq a _ (hv_mem3 a), heq, hvar_idx_eq b _ (hv_mem3 b)])
  have hw_ne_zv : ∀ u ∈ B_L, wRem u ≠ zPick u ∧ wRem u ≠ vPick u := by
    intro u hu
    obtain ⟨h_in, h_out⟩ := (Finset.mem_filter.mp hu).2
    dsimp only [zPick, vPick, wRem]
    by_cases hx : part2XVar u ∈ S <;> by_cases hy : part2YVar u ∈ S <;> by_cases hz : part2ZVar u ∈ S
    · exfalso; rcases h_out with h | h | h <;> [exact h hx; exact h hy; exact h hz]
    · simp [hx, hy, Ne.symm (part2X_ne_Y u u), part2Y_ne_Z]
    · simp [hx, hy, Ne.symm (part2X_ne_Z u u), Ne.symm (part2Y_ne_Z u u)]
    · simp [hx, hy, Ne.symm (part2X_ne_Z u u), Ne.symm (part2Y_ne_Z u u)]
    · simp [hx, hy, Ne.symm (part2Y_ne_Z u u), Ne.symm (part2X_ne_Z u u)]
    · simp [hx, hy, Ne.symm (part2Y_ne_Z u u), Ne.symm (part2X_ne_Z u u)]
    · simp [hx, hy, part2Y_ne_Z, Ne.symm (part2X_ne_Y u u)]
    · exfalso; rcases h_in with h | h | h <;> [exact hx h; exact hy h; exact hz h]
  have hle2 := evalDim_subset_zero_le F hZ_sub (φ_kill (prodGatePoly (knsPart2LeftGate F n)))
  let ψ0 : MvPolynomial (Fin (3 * n)) F →ₐ[F] MvPolynomial (Fin (3 * n)) F := partialEval (S \ Z) 0
  let rRem (u : Fin n) : MvPolynomial (Fin (3 * n)) F :=
    if wRem u ∈ S then 0 else MvPolynomial.X (wRem u)
  let fRest : MvPolynomial (Fin (3 * n)) F :=
    ∏ u ∈ Finset.univ \ B_L,
      ψ0 (φ_kill (1 + MvPolynomial.X (part2XVar u) + MvPolynomial.X (part2YVar u) + MvPolynomial.X (part2ZVar u)))
  have hsplit_prod : ψ0 (φ_kill (prodGatePoly (knsPart2LeftGate F n))) =
      (∏ u ∈ B_L, (1 + MvPolynomial.X (zPick u) + MvPolynomial.X (vPick u) + rRem u)) * fRest := by
    have hsp := Finset.prod_sdiff
      (f := fun u => ψ0 (φ_kill (1 + MvPolynomial.X (part2XVar u) + MvPolynomial.X (part2YVar u) +
        MvPolynomial.X (part2ZVar u)))) (Finset.subset_univ B_L)
    rw [prodGatePoly_knsPart2LeftGate, map_prod, map_prod, ← hsp]
    change fRest * _ = _
    rw [mul_comm fRest]
    congr 1
    refine Finset.prod_congr rfl fun u hu => ?_
    have hne0 : u ≠ u₀ := by
      rintro rfl
      rcases (Finset.mem_filter.mp hu).2.1 with h | h | h
      · exact hu₀_unt.1 h
      · exact hu₀_unt.2.1 h
      · exact hu₀_unt.2.2 h
    have hx_ne : part2XVar u ≠ part2XVar u₀ := fun h => hne0 (part2XVar_inj h)
    have hφ_u : φ_kill (1 + MvPolynomial.X (part2XVar u) + MvPolynomial.X (part2YVar u) +
        MvPolynomial.X (part2ZVar u)) =
        1 + MvPolynomial.X (zPick u) + MvPolynomial.X (vPick u) + MvPolynomial.X (wRem u) := by
      simp only [map_add, map_one, φ_kill, MvPolynomial.aeval_X, hx_ne, ↓reduceIte,
        Ne.symm (part2X_ne_Y _ _), Ne.symm (part2X_ne_Z _ _)]
      have ht := htriple_sum u hu
      linear_combination ht
    rw [hφ_u, map_add, map_add, map_add, map_one]
    have hz_not : zPick u ∉ S \ Z := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem zPick hu)
    have hv_not : vPick u ∉ S \ Z := fun h => hv_notS u hu (Finset.mem_sdiff.mp h).1
    have hw_notZ : wRem u ∉ Z := by
      intro hmem; obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hmem
      have hu_eq : u' = u := Fin.ext (by rw [← hvar_idx_eq u' _ (hz_mem3 u'), heq, hvar_idx_eq u _ (hw_mem3 u)])
      rw [hu_eq] at heq
      exact (hw_ne_zv u hu).1 heq.symm
    dsimp only [rRem]
    by_cases hwS : wRem u ∈ S
    · simp [ψ0, hz_not, hv_not, Finset.mem_sdiff.mpr ⟨hwS, hw_notZ⟩, hwS]
    · have hwn : wRem u ∉ S \ Z := fun h => hwS (Finset.mem_sdiff.mp h).1
      simp [ψ0, hz_not, hv_not, hwn, hwS]
  have hr_avoid : ∀ u ∈ B_L, ∀ q ∈ (rRem u).vars, q ∉ Z ∧ q ∉ B_L.image vPick := by
    intro u hu q hq
    dsimp only [rRem] at hq
    split_ifs at hq with hwS
    · simp at hq
    · have hqw : q = wRem u := Finset.mem_singleton.mp (vars_X_subset _ hq)
      subst hqw
      constructor
      · intro hmem; obtain ⟨u', _, heq⟩ := Finset.mem_image.mp hmem
        have hu_eq : u' = u := Fin.ext (by rw [← hvar_idx_eq u' _ (hz_mem3 u'), heq, hvar_idx_eq u _ (hw_mem3 u)])
        exact (hw_ne_zv u hu).1 (hu_eq ▸ heq.symm)
      · intro hmem; obtain ⟨u', _, heq⟩ := Finset.mem_image.mp hmem
        have hu_eq : u' = u := Fin.ext (by rw [← hvar_idx_eq u' _ (hv_mem3 u'), heq, hvar_idx_eq u _ (hw_mem3 u)])
        exact (hw_ne_zv u hu).2 (hu_eq ▸ heq.symm)
  have hfRest_ne : fRest ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
    have hnotB : u ∉ B_L := (Finset.mem_sdiff.mp hu).2
    have hnotZ3 : ∀ q ∈ ({part2XVar u, part2YVar u, part2ZVar u} : Finset (Fin (3 * n))), q ∉ Z := by
      intro q hq hmem; obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hmem
      have hu_eq : u' = u := Fin.ext (by rw [← hvar_idx_eq u' _ (hz_mem3 u'), heq, hvar_idx_eq u q hq])
      exact hnotB (hu_eq ▸ hu')
    by_cases hcomp : part2XVar u ∈ S ∧ part2YVar u ∈ S ∧ part2ZVar u ∈ S
    · have h1 : ψ0 (φ_kill (1 + MvPolynomial.X (part2XVar u) + MvPolynomial.X (part2YVar u) +
          MvPolynomial.X (part2ZVar u))) = 1 := by
        have hφ1 : φ_kill (1 + MvPolynomial.X (part2XVar u) + MvPolynomial.X (part2YVar u) +
            MvPolynomial.X (part2ZVar u)) =
            1 + MvPolynomial.X (part2XVar u) + MvPolynomial.X (part2YVar u) +
            MvPolynomial.X (part2ZVar u) := by
          rw [map_add, map_add, map_add, map_one, hφ_fixS _ hcomp.1, hφ_fixS _ hcomp.2.1,
            hφ_fixS _ hcomp.2.2]
        rw [hφ1, map_add, map_add, map_add, map_one]
        simp [ψ0, Finset.mem_sdiff.mpr ⟨hcomp.1, hnotZ3 _ (by simp)⟩,
          Finset.mem_sdiff.mpr ⟨hcomp.2.1, hnotZ3 _ (by simp)⟩,
          Finset.mem_sdiff.mpr ⟨hcomp.2.2, hnotZ3 _ (by simp)⟩]
      rw [h1]; exact one_ne_zero
    · -- Completely untouched: none of `x_u, y_u, z_u` is in `S`.
      have hunt : part2XVar u ∉ S ∧ part2YVar u ∉ S ∧ part2ZVar u ∉ S := by
        by_cases hx : part2XVar u ∈ S <;> by_cases hy : part2YVar u ∈ S <;> by_cases hz : part2ZVar u ∈ S
        · exact absurd ⟨hx, hy, hz⟩ hcomp
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl hx, Or.inr (Or.inr hz)⟩) hnotB
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl hx, Or.inr (Or.inl hy)⟩) hnotB
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl hx, Or.inr (Or.inl hy)⟩) hnotB
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr (Or.inl hy), Or.inl hx⟩) hnotB
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr (Or.inl hy), Or.inl hx⟩) hnotB
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr (Or.inr hz), Or.inl hx⟩) hnotB
        · exact ⟨hx, hy, hz⟩
      by_cases hu0 : u = u₀
      · subst hu0
        have heval : ψ0 (φ_kill (1 + MvPolynomial.X (part2XVar u₀) + MvPolynomial.X (part2YVar u₀) +
            MvPolynomial.X (part2ZVar u₀))) =
            MvPolynomial.X (part2YVar u₀) - MvPolynomial.X (part2YVar u₁) +
              MvPolynomial.X (part2ZVar u₀) - MvPolynomial.X (part2ZVar u₂) := by
          have h1 : φ_kill (1 + MvPolynomial.X (part2XVar u₀) + MvPolynomial.X (part2YVar u₀) +
              MvPolynomial.X (part2ZVar u₀)) =
              MvPolynomial.X (part2YVar u₀) - MvPolynomial.X (part2YVar u₁) +
                MvPolynomial.X (part2ZVar u₀) - MvPolynomial.X (part2ZVar u₂) := by
            simp only [map_add, map_one, φ_kill, MvPolynomial.aeval_X, ↓reduceIte,
              Ne.symm (part2X_ne_Y _ _), Ne.symm (part2X_ne_Z _ _)]
            ring
          rw [h1, map_sub, map_add, map_sub]
          have hny0 : part2YVar u₀ ∉ S \ Z := fun h => hu₀_unt.2.1 (Finset.mem_sdiff.mp h).1
          have hny1 : part2YVar u₁ ∉ S \ Z := fun h => hv₀_unt.2.1 (Finset.mem_sdiff.mp h).1
          have hnz0 : part2ZVar u₀ ∉ S \ Z := fun h => hu₀_unt.2.2 (Finset.mem_sdiff.mp h).1
          have hnz2 : part2ZVar u₂ ∉ S \ Z := fun h => hv₀_unt.2.2 (Finset.mem_sdiff.mp h).1
          simp [ψ0, hny0, hny1, hnz0, hnz2]
        rw [heval]
        intro h0
        have hc := congrArg (MvPolynomial.coeffAddMonoidHom (Finsupp.single (part2YVar u₀) 1)) h0
        simp only [map_sub, map_add, map_zero, MvPolynomial.coeffAddMonoidHom_apply,
          MvPolynomial.coeff_X] at hc
        have hfs_ne : ∀ q : Fin (3 * n), q ≠ part2YVar u₀ →
            Finsupp.single q 1 ≠ Finsupp.single (part2YVar u₀) 1 := fun q hq heq =>
          hq (by
            have hval := congrArg (fun d : Fin (3 * n) →₀ Nat => d q) heq
            by_contra h'; simp [h'] at hval)
        have h1 := hfs_ne (part2YVar u₁) (fun h => hu₀_ne1 (part2YVar_inj h).symm)
        have h2 := hfs_ne (part2ZVar u₀) (Ne.symm (part2Y_ne_Z _ _))
        have h3 := hfs_ne (part2ZVar u₂) (Ne.symm (part2Y_ne_Z _ _))
        simp [h1, h2, h3] at hc
      · have hx_ne : part2XVar u ≠ part2XVar u₀ := fun h => hu0 (part2XVar_inj h)
        have hnx : part2XVar u ∉ S \ Z := fun h => hunt.1 (Finset.mem_sdiff.mp h).1
        have hny : part2YVar u ∉ S \ Z := fun h => hunt.2.1 (Finset.mem_sdiff.mp h).1
        have hnz : part2ZVar u ∉ S \ Z := fun h => hunt.2.2 (Finset.mem_sdiff.mp h).1
        have heval : ψ0 (φ_kill (1 + MvPolynomial.X (part2XVar u) + MvPolynomial.X (part2YVar u) +
            MvPolynomial.X (part2ZVar u))) =
            1 + MvPolynomial.X (part2XVar u) + MvPolynomial.X (part2YVar u) + MvPolynomial.X (part2ZVar u) := by
          have hφ1 : φ_kill (1 + MvPolynomial.X (part2XVar u) + MvPolynomial.X (part2YVar u) +
              MvPolynomial.X (part2ZVar u)) =
              1 + MvPolynomial.X (part2XVar u) + MvPolynomial.X (part2YVar u) + MvPolynomial.X (part2ZVar u) := by
            simp only [map_add, map_one, φ_kill, MvPolynomial.aeval_X, hx_ne, ↓reduceIte,
              Ne.symm (part2X_ne_Y _ _), Ne.symm (part2X_ne_Z _ _)]
          rw [hφ1]
          simp [ψ0, hnx, hny, hnz]
        rw [heval]
        intro h0
        have hc := congrArg (MvPolynomial.eval (fun _ => (0 : F))) h0
        simp at hc
  have hfRest_avoid : ∀ w ∈ fRest.vars, w ∉ Z := by
    intro w hw hwZ
    obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (vars_prod_subset_biUnion _ _ hw)
    have hnotB : u ∉ B_L := (Finset.mem_sdiff.mp hu).2
    have hwS : w ∈ S := hZ_sub hwZ
    have hnotZ3 : ∀ q ∈ ({part2XVar u, part2YVar u, part2ZVar u} : Finset (Fin (3 * n))), q ∉ Z := by
      intro q hq hmem; obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hmem
      have hu_eq : u' = u := Fin.ext (by rw [← hvar_idx_eq u' _ (hz_mem3 u'), heq, hvar_idx_eq u q hq])
      exact hnotB (hu_eq ▸ hu')
    by_cases hcomp : part2XVar u ∈ S ∧ part2YVar u ∈ S ∧ part2ZVar u ∈ S
    · have h1 : ψ0 (φ_kill (1 + MvPolynomial.X (part2XVar u) + MvPolynomial.X (part2YVar u) +
          MvPolynomial.X (part2ZVar u))) = 1 := by
        have hφ1 : φ_kill (1 + MvPolynomial.X (part2XVar u) + MvPolynomial.X (part2YVar u) +
            MvPolynomial.X (part2ZVar u)) =
            1 + MvPolynomial.X (part2XVar u) + MvPolynomial.X (part2YVar u) + MvPolynomial.X (part2ZVar u) := by
          simp only [map_add, map_one, hφ_fixS _ hcomp.1, hφ_fixS _ hcomp.2.1, hφ_fixS _ hcomp.2.2]
        rw [hφ1]
        simp [ψ0, Finset.mem_sdiff.mpr ⟨hcomp.1, hnotZ3 _ (by simp)⟩,
          Finset.mem_sdiff.mpr ⟨hcomp.2.1, hnotZ3 _ (by simp)⟩,
          Finset.mem_sdiff.mpr ⟨hcomp.2.2, hnotZ3 _ (by simp)⟩]
      rw [h1] at hwu; simp at hwu
    · have hunt : part2XVar u ∉ S ∧ part2YVar u ∉ S ∧ part2ZVar u ∉ S := by
        have hout : part2XVar u ∉ S ∨ part2YVar u ∉ S ∨ part2ZVar u ∉ S := by
          by_cases h1 : part2XVar u ∈ S
          · by_cases h2 : part2YVar u ∈ S
            · exact Or.inr (Or.inr fun h3 => hcomp ⟨h1, h2, h3⟩)
            · exact Or.inr (Or.inl h2)
          · exact Or.inl h1
        have hnor : ¬(part2XVar u ∈ S ∨ part2YVar u ∈ S ∨ part2ZVar u ∈ S) := fun hor =>
          hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hor, hout⟩)
        exact ⟨fun h => hnor (Or.inl h), fun h => hnor (Or.inr (Or.inl h)),
          fun h => hnor (Or.inr (Or.inr h))⟩
      simp only [map_add, map_one] at hwu
      have hvars_out : ∀ q : Fin (3 * n), q ∉ S →
          ∀ t ∈ (ψ0 (φ_kill (MvPolynomial.X q))).vars, t ∉ S := by
        intro q hq t ht
        have hfix : ψ0 (φ_kill (MvPolynomial.X q)) = φ_kill (MvPolynomial.X q) :=
          partialEval_eq_self_of_disjoint 0 fun r hr hm => hφ_outS q hq r hr (Finset.mem_sdiff.mp hm).1
        rw [hfix] at ht
        exact hφ_outS q hq t ht
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hwu) with h123 | h4
      · rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h123) with h12 | h3
        · rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h12) with h1 | h2
          · simp at h1
          · exact hvars_out _ hunt.1 w h2 hwS
        · exact hvars_out _ hunt.2.1 w h3 hwS
      · exact hvars_out _ hunt.2.2 w h4 hwS
  have hlb := evalDim_partially_touched_product_lb_emb F ⟨part2XVar, part2XVar_inj⟩ B_L zPick vPick
    rRem fRest hz_inj hv_inj (fun u hu hmem => hv_notS u hu (hZ_sub hmem))
    hr_avoid hfRest_avoid hfRest_ne
  rw [← hsplit_prod] at hlb
  exact hlb.trans (hle2.trans hle1)

/-- Symmetry lemma: renaming `(x_u, y_u, z_u) ↦ (x_{π_0 u}, y_{π_1 u}, z_{π_2 u})` swaps
`knsPart2LeftGate` and `knsPart2RightGate`, transporting `part2_left_side_evalDim_lb` cleanly to
the right side `B_R` with zero proof duplication. -/
private theorem part2_right_side_evalDim_lb (F : Type) [Field F] {n : Nat}
    (π : Fin 3 → Equiv.Perm (Fin n))
    (hπ_disj : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → ∀ u : Fin n, π c₁ u ≠ π c₂ u)
    (S : Finset (Fin (3 * n))) (h2S : 2 * S.card < n) :
    let B_R : Finset (Fin n) := Finset.univ.filter fun v : Fin n =>
      (part2XVar ((π 0).symm v) ∈ S ∨ part2YVar ((π 1).symm v) ∈ S ∨ part2ZVar ((π 2).symm v) ∈ S) ∧
      (part2XVar ((π 0).symm v) ∉ S ∨ part2YVar ((π 1).symm v) ∉ S ∨ part2ZVar ((π 2).symm v) ∉ S)
    2 ^ B_R.card ≤ evalDim F S (knsPart2Circuit F π).toMvPoly := by
  classical
  intro B_R
  let π' : Fin 3 → Equiv.Perm (Fin n) := fun c => (π c).symm
  have hπ'_disj : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → ∀ v : Fin n, π' c₁ v ≠ π' c₂ v := by
    intro c₁ c₂ hne v heq
    have h1 := (π c₁).apply_symm_apply v
    have h2 := (π c₂).apply_symm_apply v
    exact hπ_disj c₁ c₂ hne ((π c₁).symm v) (h1.trans (h2.symm.trans (by rw [← heq])))
  -- Coordinate permutation `σ : Fin (3 * n) ≃ Fin (3 * n)` sending `(x_u, y_u, z_u) ↦ (x_{π₀ u}, y_{π₁ u}, z_{π₂ u})`.
  let σ : Fin (3 * n) ≃ Fin (3 * n) :=
    { toFun := fun w =>
        if h1 : w.val < n then part2XVar (π 0 ⟨w.val, h1⟩)
        else if h2 : w.val < 2 * n then part2YVar (π 1 ⟨w.val - n, by omega⟩)
        else part2ZVar (π 2 ⟨w.val - 2 * n, by have := w.isLt; omega⟩)
      invFun := fun w =>
        if h1 : w.val < n then part2XVar ((π 0).symm ⟨w.val, h1⟩)
        else if h2 : w.val < 2 * n then part2YVar ((π 1).symm ⟨w.val - n, by omega⟩)
        else part2ZVar ((π 2).symm ⟨w.val - 2 * n, by have := w.isLt; omega⟩)
      left_inv := fun w => by
        have hw := w.isLt
        by_cases h1 : w.val < n
        · simp [h1, part2XVar]
        · by_cases h2 : w.val < 2 * n
          · have hlt1 : ¬ n + (π 1 ⟨w.val - n, by omega⟩).val < n := by omega
            have hlt2 : n + (π 1 ⟨w.val - n, by omega⟩).val < 2 * n := by
              have := (π 1 ⟨w.val - n, by omega⟩).isLt; omega
            simp only [h1, h2, ↓reduceDIte, part2YVar, hlt1, hlt2, Nat.add_sub_cancel_left]
            apply Fin.ext
            have heq : (⟨(π 1 ⟨w.val - n, by omega⟩).val, by omega⟩ : Fin n) =
                π 1 ⟨w.val - n, by omega⟩ := rfl
            change n + ((π 1).symm ⟨(π 1 ⟨w.val - n, by omega⟩).val, _⟩).val = w.val
            rw [heq, Equiv.symm_apply_apply]; dsimp only; omega
          · have hlt1 : ¬ 2 * n + (π 2 ⟨w.val - 2 * n, by omega⟩).val < n := by omega
            have hlt2 : ¬ 2 * n + (π 2 ⟨w.val - 2 * n, by omega⟩).val < 2 * n := by omega
            simp only [h1, h2, ↓reduceDIte, part2ZVar, hlt1, hlt2, Nat.add_sub_cancel_left]
            apply Fin.ext
            have heq : (⟨(π 2 ⟨w.val - 2 * n, by omega⟩).val, by omega⟩ : Fin n) =
                π 2 ⟨w.val - 2 * n, by omega⟩ := rfl
            change 2 * n + ((π 2).symm ⟨(π 2 ⟨w.val - 2 * n, by omega⟩).val, _⟩).val = w.val
            rw [heq, Equiv.symm_apply_apply]; dsimp only; omega
      right_inv := fun w => by
        have hw := w.isLt
        by_cases h1 : w.val < n
        · simp [h1, part2XVar]
        · by_cases h2 : w.val < 2 * n
          · have hlt1 : ¬ n + ((π 1).symm ⟨w.val - n, by omega⟩).val < n := by omega
            have hlt2 : n + ((π 1).symm ⟨w.val - n, by omega⟩).val < 2 * n := by
              have := ((π 1).symm ⟨w.val - n, by omega⟩).isLt; omega
            simp only [h1, h2, ↓reduceDIte, part2YVar, hlt1, hlt2, Nat.add_sub_cancel_left]
            apply Fin.ext
            have heq : (⟨((π 1).symm ⟨w.val - n, by omega⟩).val, by omega⟩ : Fin n) =
                (π 1).symm ⟨w.val - n, by omega⟩ := rfl
            change n + (π 1 ⟨((π 1).symm ⟨w.val - n, by omega⟩).val, _⟩).val = w.val
            rw [heq, Equiv.apply_symm_apply]; dsimp only; omega
          · have hlt1 : ¬ 2 * n + ((π 2).symm ⟨w.val - 2 * n, by omega⟩).val < n := by omega
            have hlt2 : ¬ 2 * n + ((π 2).symm ⟨w.val - 2 * n, by omega⟩).val < 2 * n := by omega
            simp only [h1, h2, ↓reduceDIte, part2ZVar, hlt1, hlt2, Nat.add_sub_cancel_left]
            apply Fin.ext
            have heq : (⟨((π 2).symm ⟨w.val - 2 * n, by omega⟩).val, by omega⟩ : Fin n) =
                (π 2).symm ⟨w.val - 2 * n, by omega⟩ := rfl
            change 2 * n + (π 2 ⟨((π 2).symm ⟨w.val - 2 * n, by omega⟩).val, _⟩).val = w.val
            rw [heq, Equiv.apply_symm_apply]; dsimp only; omega }
  have hσX : ∀ u : Fin n, σ (part2XVar u) = part2XVar (π 0 u) := fun u => by simp [σ, part2XVar, u.isLt]
  have hσY : ∀ u : Fin n, σ (part2YVar u) = part2YVar (π 1 u) := fun u => by
    simp [σ, part2YVar, show ¬ n + u.val < n by omega, show n + u.val < 2 * n by omega]
  have hσZ : ∀ u : Fin n, σ (part2ZVar u) = part2ZVar (π 2 u) := fun u => by
    simp [σ, part2ZVar, show ¬ 2 * n + u.val < n by omega, show ¬ 2 * n + u.val < 2 * n by omega]
  let S' : Finset (Fin (3 * n)) := S.map σ.toEmbedding
  have hS'_card : S'.card = S.card := Finset.card_map _
  have hB_eq : B_R = Finset.univ.filter fun v : Fin n =>
      (part2XVar v ∈ S' ∨ part2YVar v ∈ S' ∨ part2ZVar v ∈ S') ∧
      (part2XVar v ∉ S' ∨ part2YVar v ∉ S' ∨ part2ZVar v ∉ S') := by
    ext v
    have hX : part2XVar v ∈ S' ↔ part2XVar ((π 0).symm v) ∈ S := by
      rw [show part2XVar v = σ (part2XVar ((π 0).symm v)) by rw [hσX, (π 0).apply_symm_apply]]
      exact Finset.mem_map_equiv.trans (by simp)
    have hY : part2YVar v ∈ S' ↔ part2YVar ((π 1).symm v) ∈ S := by
      rw [show part2YVar v = σ (part2YVar ((π 1).symm v)) by rw [hσY, (π 1).apply_symm_apply]]
      exact Finset.mem_map_equiv.trans (by simp)
    have hZ : part2ZVar v ∈ S' ↔ part2ZVar ((π 2).symm v) ∈ S := by
      rw [show part2ZVar v = σ (part2ZVar ((π 2).symm v)) by rw [hσZ, (π 2).apply_symm_apply]]
      exact Finset.mem_map_equiv.trans (by simp)
    simp [B_R, hX, hY, hZ]
  have hlb' := part2_left_side_evalDim_lb F π' hπ'_disj S' (hS'_card ▸ h2S)
  rw [← hB_eq] at hlb'
  -- Show `MvPolynomial.rename σ (knsPart2Circuit F π).toMvPoly = (knsPart2Circuit F π').toMvPoly`,
  -- and that `rename σ` induces a linear isomorphism `evalSubspace F S g ≃ evalSubspace F S' (rename σ g)`!
  have hren_eq : MvPolynomial.rename σ (knsPart2Circuit F π).toMvPoly = (knsPart2Circuit F π').toMvPoly := by
    simp only [Depth3SPSCircuit.toMvPoly, knsPart2Circuit, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, prodGatePoly_knsPart2LeftGate,
      prodGatePoly_knsPart2RightGate, map_add, map_prod, map_one, MvPolynomial.rename_X,
      hσX, hσY, hσZ, Equiv.apply_symm_apply, π', Equiv.symm_symm]
    rw [add_comm]
  have hdim_eq : evalDim F S' (MvPolynomial.rename σ (knsPart2Circuit F π).toMvPoly) ≤
      evalDim F S (knsPart2Circuit F π).toMvPoly := by
    let e : MvPolynomial (Fin (3 * n)) F →ₗ[F] MvPolynomial (Fin (3 * n)) F :=
      (MvPolynomial.rename σ).toLinearMap
    have hsub : evalSubspace F S' (MvPolynomial.rename σ (knsPart2Circuit F π).toMvPoly) ≤
        Submodule.map e (evalSubspace F S (knsPart2Circuit F π).toMvPoly) := by
      rw [evalSubspace, Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      dsimp only
      refine ⟨partialEval S (α ∘ σ) (knsPart2Circuit F π).toMvPoly,
        Submodule.subset_span ⟨α ∘ σ, rfl⟩, ?_⟩
      have hcomm : (MvPolynomial.rename σ).comp (partialEval S (α ∘ σ)) =
          (partialEval S' α).comp (MvPolynomial.rename σ) := by
        apply MvPolynomial.algHom_ext; intro w
        simp only [AlgHom.comp_apply, partialEval, MvPolynomial.aeval_X, MvPolynomial.rename_X]
        by_cases hw : w ∈ S
        · have hw' : σ w ∈ S' := Finset.mem_map_equiv.mpr (by simpa using hw)
          simp [hw, hw']
        · have hw' : σ w ∉ S' := fun h => hw (by simpa using Finset.mem_map_equiv.mp h)
          simp [hw, hw']
      exact congrArg (fun f => f (knsPart2Circuit F π).toMvPoly) hcomm
    exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le e _)
  rw [← hren_eq] at hlb'
  exact hlb'.trans hdim_eq

/-- **Parametric Evaluation-Dimension Lower Bound for Part 2 (`kns16_thm2_part2_evalDim_lb`):**
Over every field `[Field F]`, given any `SimpleBipartite3RegularExpander n h` with `3 ≤ n`,
3-matching decomposition `π`, and ANY variable subset `S : Finset (Fin (3 * n))` of exact size
`S.card = (n + 9) / 10`, there exists `T : Nat` with `h * (n : ℝ) ≤ (60 + 20 * h) * (T : ℝ)`
(via the tightened Observation 22 inequality `2 |S| ≤ 3 (|C_L| + |C_R|) + 4 T`) and
`2 ^ T ≤ evalDim F S (knsPart2Circuit F π).toMvPoly`. -/
theorem kns16_thm2_part2_evalDim_lb (F : Type) [Field F] {n : Nat} {h : ℝ} (hn : 3 ≤ n)
    (E : SimpleBipartite3RegularExpander n h)
    (π : Fin 3 → Equiv.Perm (Fin n))
    (_hπ_adj : ∀ c : Fin 3, ∀ u : Fin n, E.adj u (π c u) = true)
    (hπ_disj : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → ∀ u : Fin n, π c₁ u ≠ π c₂ u)
    (hπ_iff : ∀ u v : Fin n, E.adj u v = true ↔ ∃ c : Fin 3, π c u = v)
    (S : Finset (Fin (3 * n))) (hScard : S.card = (n + 9) / 10) :
    ∃ T : Nat, h * (n : ℝ) ≤ (60 + 20 * h) * (T : ℝ) ∧
      2 ^ T ≤ evalDim F S (knsPart2Circuit F π).toMvPoly := by
  classical
  let edgeVar (c : Fin 3) (u : Fin n) : Fin (3 * n) :=
    match c.val with
    | 0 => part2XVar u
    | 1 => part2YVar u
    | _ => part2ZVar u
  have hedgeVar_bij : ∀ w : Fin (3 * n), ∃! p : Fin 3 × Fin n, edgeVar p.1 p.2 = w := by
    intro w
    have hw := w.isLt
    by_cases h1 : w.val < n
    · refine ⟨(0, ⟨w.val, h1⟩), Fin.ext rfl, ?_⟩
      rintro ⟨c, u⟩ heq
      fin_cases c <;> simp [edgeVar, part2XVar, part2YVar, part2ZVar] at heq
      · exact Prod.ext rfl (Fin.ext (Fin.mk.inj heq))
      · have := Fin.mk.inj heq; omega
      · have := Fin.mk.inj heq; omega
    · by_cases h2 : w.val < 2 * n
      · refine ⟨(1, ⟨w.val - n, by omega⟩), Fin.ext (by simp [edgeVar, part2YVar]; omega), ?_⟩
        rintro ⟨c, u⟩ heq
        fin_cases c <;> simp [edgeVar, part2XVar, part2YVar, part2ZVar] at heq
        · have := Fin.mk.inj heq; have := u.isLt; omega
        · exact Prod.ext rfl (Fin.ext (by have := Fin.mk.inj heq; dsimp; omega))
        · have := Fin.mk.inj heq; omega
      · refine ⟨(2, ⟨w.val - 2 * n, by omega⟩), Fin.ext (by simp [edgeVar, part2ZVar]; omega), ?_⟩
        rintro ⟨c, u⟩ heq
        fin_cases c <;> simp [edgeVar, part2XVar, part2YVar, part2ZVar] at heq
        · have := Fin.mk.inj heq; have := u.isLt; omega
        · have := Fin.mk.inj heq; have := u.isLt; omega
        · exact Prod.ext rfl (Fin.ext (by have := Fin.mk.inj heq; dsimp; omega))
  -- Completely touched (`C_L, C_R`) and partially touched (`B_L, B_R`) vertices on each side.
  let C_L : Finset (Fin n) := Finset.univ.filter fun u =>
    part2XVar u ∈ S ∧ part2YVar u ∈ S ∧ part2ZVar u ∈ S
  let B_L : Finset (Fin n) := Finset.univ.filter fun u =>
    (part2XVar u ∈ S ∨ part2YVar u ∈ S ∨ part2ZVar u ∈ S) ∧
    (part2XVar u ∉ S ∨ part2YVar u ∉ S ∨ part2ZVar u ∉ S)
  let C_R : Finset (Fin n) := Finset.univ.filter fun v =>
    part2XVar ((π 0).symm v) ∈ S ∧ part2YVar ((π 1).symm v) ∈ S ∧ part2ZVar ((π 2).symm v) ∈ S
  let B_R : Finset (Fin n) := Finset.univ.filter fun v =>
    (part2XVar ((π 0).symm v) ∈ S ∨ part2YVar ((π 1).symm v) ∈ S ∨ part2ZVar ((π 2).symm v) ∈ S) ∧
    (part2XVar ((π 0).symm v) ∉ S ∨ part2YVar ((π 1).symm v) ∉ S ∨ part2ZVar ((π 2).symm v) ∉ S)
  let T : Nat := max B_L.card B_R.card
  -- Helper: counting `S` by left-endpoint degrees (`3` for `C_L`, `≤ 2` for `B_L`, `0` otherwise).
  have hS_side : ∀ (σ₀ σ₁ σ₂ : Equiv.Perm (Fin n)),
      let C := Finset.univ.filter fun u : Fin n =>
        part2XVar (σ₀ u) ∈ S ∧ part2YVar (σ₁ u) ∈ S ∧ part2ZVar (σ₂ u) ∈ S
      let B := Finset.univ.filter fun u : Fin n =>
        (part2XVar (σ₀ u) ∈ S ∨ part2YVar (σ₁ u) ∈ S ∨ part2ZVar (σ₂ u) ∈ S) ∧
        (part2XVar (σ₀ u) ∉ S ∨ part2YVar (σ₁ u) ∉ S ∨ part2ZVar (σ₂ u) ∉ S)
      3 * C.card ≤ S.card ∧ S.card ≤ 3 * C.card + 2 * B.card := by
    intro σ₀ σ₁ σ₂ C B
    let degS (u : Fin n) : Nat :=
      (if part2XVar (σ₀ u) ∈ S then 1 else 0) +
      (if part2YVar (σ₁ u) ∈ S then 1 else 0) +
      (if part2ZVar (σ₂ u) ∈ S then 1 else 0)
    have hsum_S : ∑ u : Fin n, degS u = S.card := by
      have h1 : (∑ u : Fin n, if part2XVar (σ₀ u) ∈ S then (1 : Nat) else 0) =
          (S.filter fun w => w.val < n).card := by
        rw [Finset.sum_boole, Nat.cast_id]
        refine Finset.card_bij (fun u _ => part2XVar (σ₀ u))
          (fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, (σ₀ u).isLt⟩)
          (fun _ _ _ _ heq => σ₀.injective (part2XVar_inj heq)) ?_
        intro w hw
        have hlt := (Finset.mem_filter.mp hw).2
        refine ⟨σ₀.symm ⟨w.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have : part2XVar (σ₀ (σ₀.symm ⟨w.val, hlt⟩)) = w := by simp [part2XVar]
          rw [this]; exact (Finset.mem_filter.mp hw).1
        · simp [part2XVar]
      have h2 : (∑ u : Fin n, if part2YVar (σ₁ u) ∈ S then (1 : Nat) else 0) =
          (S.filter fun w => ¬ w.val < n ∧ w.val < 2 * n).card := by
        rw [Finset.sum_boole, Nat.cast_id]
        refine Finset.card_bij (fun u _ => part2YVar (σ₁ u))
          (fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2,
            by simp [part2YVar], by have := (σ₁ u).isLt; dsimp [part2YVar]; omega⟩)
          (fun _ _ _ _ heq => σ₁.injective (part2YVar_inj heq)) ?_
        intro w hw
        have ⟨hge, hlt⟩ := (Finset.mem_filter.mp hw).2
        refine ⟨σ₁.symm ⟨w.val - n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have : part2YVar (σ₁ (σ₁.symm ⟨w.val - n, by omega⟩)) = w :=
            Fin.ext (by simp [part2YVar]; omega)
          rw [this]; exact (Finset.mem_filter.mp hw).1
        · exact Fin.ext (by simp [part2YVar]; omega)
      have h3 : (∑ u : Fin n, if part2ZVar (σ₂ u) ∈ S then (1 : Nat) else 0) =
          (S.filter fun w => ¬ w.val < 2 * n).card := by
        rw [Finset.sum_boole, Nat.cast_id]
        refine Finset.card_bij (fun u _ => part2ZVar (σ₂ u))
          (fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, by simp [part2ZVar]⟩)
          (fun _ _ _ _ heq => σ₂.injective (part2ZVar_inj heq)) ?_
        intro w hw
        have hge := (Finset.mem_filter.mp hw).2
        have hwlt := w.isLt
        refine ⟨σ₂.symm ⟨w.val - 2 * n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have : part2ZVar (σ₂ (σ₂.symm ⟨w.val - 2 * n, by omega⟩)) = w :=
            Fin.ext (by simp [part2ZVar]; omega)
          rw [this]; exact (Finset.mem_filter.mp hw).1
        · exact Fin.ext (by simp [part2ZVar]; omega)
      simp only [degS, Finset.sum_add_distrib, h1, h2, h3]
      have hpart1 := Finset.card_filter_add_card_filter_not (s := S) (p := fun w => w.val < 2 * n)
      have hpart2 := Finset.card_filter_add_card_filter_not
        (s := S.filter fun w => w.val < 2 * n) (p := fun w => w.val < n)
      have hf1 : (S.filter fun w => w.val < 2 * n).filter (fun w => w.val < n) =
          S.filter (fun w => w.val < n) := by ext w; simp; omega
      have hf2 : (S.filter fun w => w.val < 2 * n).filter (fun w => ¬ w.val < n) =
          S.filter (fun w => ¬ w.val < n ∧ w.val < 2 * n) := by ext w; simp; tauto
      rw [hf1, hf2] at hpart2; omega
    constructor
    · rw [← hsum_S]
      have hsub : ∑ u ∈ C, degS u ≤ ∑ u : Fin n, degS u :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hC3 : ∑ u ∈ C, degS u = 3 * C.card := by
        have hcongr : ∑ u ∈ C, degS u = ∑ _u ∈ C, (3 : Nat) := Finset.sum_congr rfl fun u hu => by
          have hc := (Finset.mem_filter.mp hu).2
          simp [degS, hc.1, hc.2.1, hc.2.2]
        rw [hcongr, Finset.sum_const, smul_eq_mul]; ring
      omega
    · rw [← hsum_S]
      have hle_each : ∀ u : Fin n, degS u ≤ (if u ∈ C then 3 else 0) + (if u ∈ B then 2 else 0) := by
        intro u
        by_cases hx : part2XVar (σ₀ u) ∈ S <;> by_cases hy : part2YVar (σ₁ u) ∈ S <;>
          by_cases hz : part2ZVar (σ₂ u) ∈ S <;> simp [degS, C, B, hx, hy, hz]
      calc ∑ u : Fin n, degS u
          ≤ ∑ u : Fin n, ((if u ∈ C then 3 else 0) + (if u ∈ B then 2 else 0)) :=
            Finset.sum_le_sum fun u _ => hle_each u
        _ = 3 * C.card + 2 * B.card := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
              Finset.sum_const, smul_eq_mul]; ring
  have hSL : 3 * C_L.card ≤ S.card ∧ S.card ≤ 3 * C_L.card + 2 * B_L.card :=
    hS_side (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  have hSR : 3 * C_R.card ≤ S.card ∧ S.card ≤ 3 * C_R.card + 2 * B_R.card :=
    hS_side (π 0).symm (π 1).symm (π 2).symm
  -- Form `C_bi = C_L ⊔ C_R ⊆ Fin n ⊕ Fin n`: `|C_bi| ≤ n` and tightened Obs 22 `2|S| ≤ 3|C_bi| + 4T`.
  let C_bi : Finset (Fin n ⊕ Fin n) :=
    C_L.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ C_R.map ⟨Sum.inr, Sum.inr_injective⟩
  have hCbi_card : C_bi.card = C_L.card + C_R.card := by
    rw [Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_left]; intro s hs1 hs2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hs1
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hs2; cases heq
  have hCbi_le : C_bi.card ≤ n := by
    have hL1 := hSL.1; have hR1 := hSR.1; rw [hCbi_card]; omega
  -- Every edge in `E(C_bi, C_biᶜ)` hits a partially touched vertex in `B_L ⊔ B_R`, at most `2` per vertex!
  have hcut_le : bipartCutCard E.adj C_bi ≤ 2 * (B_L.card + B_R.card) := by
    let cutL : Finset (Fin n × Fin n) := Finset.univ.filter fun p =>
      E.adj p.1 p.2 = true ∧ Sum.inl p.1 ∈ C_bi ∧ Sum.inr p.2 ∉ C_bi
    let cutR : Finset (Fin n × Fin n) := Finset.univ.filter fun p =>
      E.adj p.1 p.2 = true ∧ Sum.inl p.1 ∉ C_bi ∧ Sum.inr p.2 ∈ C_bi
    have hsplit_cut : bipartCutCard E.adj C_bi ≤ cutL.card + cutR.card := by
      unfold bipartCutCard
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le cutL cutR)
      intro p hp
      obtain ⟨hadj, hside⟩ := (Finset.mem_filter.mp hp).2
      rcases hside with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, h2⟩)
    have hmem_CL : ∀ u : Fin n, Sum.inl u ∈ C_bi ↔ u ∈ C_L := fun u => by simp [C_bi]
    have hmem_CR : ∀ v : Fin n, Sum.inr v ∈ C_bi ↔ v ∈ C_R := fun v => by simp [C_bi]
    have hcutL_le : cutL.card ≤ 2 * B_R.card := by
      -- Every `(u, v) ∈ cutL` has `u ∈ C_L` and `v ∈ B_R`, and each `v ∈ B_R` has `≤ 2` incident `S`-edges!
      have hsub : cutL ⊆ B_R.biUnion fun v =>
          (Finset.univ.filter fun c : Fin 3 => edgeVar c ((π c).symm v) ∈ S).image
            fun c => ((π c).symm v, v) := by
        intro ⟨u, v⟩ hp
        obtain ⟨hadj, huC, hvNC⟩ := (Finset.mem_filter.mp hp).2
        rw [hmem_CL] at huC; rw [hmem_CR] at hvNC
        obtain ⟨c, hπc⟩ := (hπ_iff u v).mp hadj
        have hu_eq : (π c).symm v = u := by rw [← hπc, (π c).symm_apply_apply]
        have huS : part2XVar u ∈ S ∧ part2YVar u ∈ S ∧ part2ZVar u ∈ S := (Finset.mem_filter.mp huC).2
        have hvcS : edgeVar c ((π c).symm v) ∈ S := by
          rw [hu_eq]; fin_cases c <;> simp [edgeVar, huS]
        have hvBR : v ∈ B_R := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_, ?_⟩
          · fin_cases c <;> simp [edgeVar] at hvcS <;> tauto
          · have hnot : ¬ (part2XVar ((π 0).symm v) ∈ S ∧ part2YVar ((π 1).symm v) ∈ S ∧
                part2ZVar ((π 2).symm v) ∈ S) := by simpa [C_R] using hvNC
            tauto
        exact Finset.mem_biUnion.mpr ⟨v, hvBR, Finset.mem_image.mpr
          ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hvcS⟩, Prod.ext hu_eq rfl⟩⟩
      calc cutL.card
          ≤ (B_R.biUnion fun v =>
              (Finset.univ.filter fun c : Fin 3 => edgeVar c ((π c).symm v) ∈ S).image
                fun c => ((π c).symm v, v)).card := Finset.card_le_card hsub
        _ ≤ ∑ v ∈ B_R, ((Finset.univ.filter fun c : Fin 3 => edgeVar c ((π c).symm v) ∈ S).image
              fun c => ((π c).symm v, v)).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ B_R, 2 := by
            refine Finset.sum_le_sum fun v hv => ?_
            refine (Finset.card_image_le).trans ?_
            have hout := (Finset.mem_filter.mp hv).2.2
            have hex_not : ∃ c : Fin 3, edgeVar c ((π c).symm v) ∉ S := by
              rcases hout with h | h | h
              · exact ⟨0, h⟩
              · exact ⟨1, h⟩
              · exact ⟨2, h⟩
            obtain ⟨c, hc⟩ := hex_not
            have hss : (Finset.univ.filter fun c' : Fin 3 => edgeVar c' ((π c').symm v) ∈ S) ⊆
                Finset.univ.erase c := fun c' hc' =>
              Finset.mem_erase.mpr ⟨fun heq => hc (heq ▸ (Finset.mem_filter.mp hc').2), Finset.mem_univ _⟩
            exact (Finset.card_le_card hss).trans (by simp)
        _ = 2 * B_R.card := by rw [Finset.sum_const, smul_eq_mul]; ring
    have hcutR_le : cutR.card ≤ 2 * B_L.card := by
      have hsub : cutR ⊆ B_L.biUnion fun u =>
          (Finset.univ.filter fun c : Fin 3 => edgeVar c u ∈ S).image fun c => (u, π c u) := by
        intro ⟨u, v⟩ hp
        obtain ⟨hadj, huNC, hvC⟩ := (Finset.mem_filter.mp hp).2
        rw [hmem_CL] at huNC; rw [hmem_CR] at hvC
        obtain ⟨c, hπc⟩ := (hπ_iff u v).mp hadj
        have hvS := (Finset.mem_filter.mp hvC).2
        have hucS : edgeVar c u ∈ S := by
          have hu_eq : u = (π c).symm v := by rw [← hπc, (π c).symm_apply_apply]
          rw [hu_eq]; fin_cases c <;> simp [edgeVar, hvS]
        have huBL : u ∈ B_L := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_, ?_⟩
          · fin_cases c <;> simp [edgeVar] at hucS <;> tauto
          · have hnot : ¬ (part2XVar u ∈ S ∧ part2YVar u ∈ S ∧ part2ZVar u ∈ S) := by
              simpa [C_L] using huNC
            tauto
        exact Finset.mem_biUnion.mpr ⟨u, huBL, Finset.mem_image.mpr
          ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hucS⟩, Prod.ext rfl hπc⟩⟩
      calc cutR.card
          ≤ (B_L.biUnion fun u =>
              (Finset.univ.filter fun c : Fin 3 => edgeVar c u ∈ S).image
                fun c => (u, π c u)).card := Finset.card_le_card hsub
        _ ≤ ∑ u ∈ B_L, ((Finset.univ.filter fun c : Fin 3 => edgeVar c u ∈ S).image
              fun c => (u, π c u)).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ B_L, 2 := by
            refine Finset.sum_le_sum fun u hu => ?_
            refine (Finset.card_image_le).trans ?_
            have hout := (Finset.mem_filter.mp hu).2.2
            have hex_not : ∃ c : Fin 3, edgeVar c u ∉ S := by
              rcases hout with h | h | h
              · exact ⟨0, h⟩
              · exact ⟨1, h⟩
              · exact ⟨2, h⟩
            obtain ⟨c, hc⟩ := hex_not
            have hss : (Finset.univ.filter fun c' : Fin 3 => edgeVar c' u ∈ S) ⊆
                Finset.univ.erase c := fun c' hc' =>
              Finset.mem_erase.mpr ⟨fun heq => hc (heq ▸ (Finset.mem_filter.mp hc').2), Finset.mem_univ _⟩
            exact (Finset.card_le_card hss).trans (by simp)
        _ = 2 * B_L.card := by rw [Finset.sum_const, smul_eq_mul]; ring
    omega
  -- Combine expansion `h * |C_bi| ≤ 4T` with tightened Obs 22 `2|S| ≤ 3|C_bi| + 4T`!
  have hT_lb : h * (n : ℝ) ≤ (60 + 20 * h) * (T : ℝ) := by
    have hexp := E.edge_expansion C_bi hCbi_le
    have h4T : (bipartCutCard E.adj C_bi : ℝ) ≤ 4 * (T : ℝ) := by
      have : bipartCutCard E.adj C_bi ≤ 4 * T := by dsimp [T]; omega
      exact_mod_cast this
    have hobs22 : 2 * (S.card : ℝ) ≤ 3 * (C_bi.card : ℝ) + 4 * (T : ℝ) := by
      have hL2 := hSL.2; have hR2 := hSR.2
      have : 2 * S.card ≤ 3 * C_bi.card + 4 * T := by rw [hCbi_card]; dsimp [T]; omega
      exact_mod_cast this
    have h10S : (n : ℝ) ≤ 10 * (S.card : ℝ) := by
      rw [hScard]; exact_mod_cast (by omega : n ≤ 10 * ((n + 9) / 10))
    have hpos := E.h_pos
    nlinarith
  have h2S : 2 * S.card < n := by rw [hScard]; omega
  refine ⟨T, hT_lb, ?_⟩
  by_cases hLR : B_R.card ≤ B_L.card
  · have hT_eq : T = B_L.card := max_eq_left hLR
    rw [hT_eq]
    exact part2_left_side_evalDim_lb F π hπ_disj S h2S
  · have hT_eq : T = B_R.card := max_eq_right (le_of_not_ge hLR)
    rw [hT_eq]
    exact part2_right_side_evalDim_lb F π hπ_disj S h2S

/-- **KNS Theorem 2 / STACS Theorem 7 Part 2 (Parametric ROABP Width Lower Bound):**
Over any field `[Field F]`, any `ROABP F (3 * n) w` computing `knsPart2Circuit F π` (for any
`SimpleBipartite3RegularExpander n h` with `3 ≤ n`) has width `w ≥ 2 ^ T` with
`h * (n : ℝ) ≤ (60 + 20 * h) * (T : ℝ)`. -/
theorem kns16_thm2_part2_roabp_lb_parametric (F : Type) [Field F] {n w : Nat} {h : ℝ} (hn : 3 ≤ n)
    (E : SimpleBipartite3RegularExpander n h)
    (π : Fin 3 → Equiv.Perm (Fin n))
    (hπ_adj : ∀ c : Fin 3, ∀ u : Fin n, E.adj u (π c u) = true)
    (hπ_disj : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → ∀ u : Fin n, π c₁ u ≠ π c₂ u)
    (hπ_iff : ∀ u v : Fin n, E.adj u v = true ↔ ∃ c : Fin 3, π c u = v)
    (B : ROABP F (3 * n) w) (hB : B.toMvPoly = (knsPart2Circuit F π).toMvPoly) :
    ∃ T : Nat, h * (n : ℝ) ≤ (60 + 20 * h) * (T : ℝ) ∧ 2 ^ T ≤ w := by
  let m : Nat := (n + 9) / 10
  have hm_le : m ≤ 3 * n := by dsimp [m]; omega
  let S : Finset (Fin (3 * n)) := roabpPrefixSet B.order m
  have hScard : S.card = m := roabpPrefixSet_card B.order hm_le
  obtain ⟨T, hT_lb, hED⟩ :=
    kns16_thm2_part2_evalDim_lb F hn E π hπ_adj hπ_disj hπ_iff S hScard
  refine ⟨T, hT_lb, hED.trans ?_⟩
  rw [← hB]
  exact (kns16_lemma12_roabp_evalDim_le B m hm_le).2

/-- **KNS Theorem 2 / STACS Theorem 7 Part 2 — Unconditional Over ALL Fields `F`
(`kns16_thm2_part2_unconditional`):**
For every field `[Field F]` and every `k : Nat`, setting `n = 3 * 2 ^ k ≥ 3` (`3 * n` variables),
there exists an explicit syntactic multilinear `ΣΠΣ` circuit `C` of top fan-in `2`, at most `3`
variables per linear form, exact wire count `2 + 10 * n`, and `3`-set-multilinear superposition,
such that **every** `ROABP F (3 * n) w` computing `C.toMvPoly` has width `2 ^ (n / 740) ≤ w`
(and in fact `∃ T, n ≤ 740 * T ∧ 2 ^ T ≤ w`). -/
theorem kns16_thm2_part2_unconditional (F : Type) [Field F] (k : Nat) :
    let n := 3 * 2 ^ k
    ∃ C : Depth3SPSCircuit F (3 * n),
      C.topFanIn = 2 ∧
      IsMultilinearSPS C ∧
      (∀ P ∈ C.gates, ∀ ℓ ∈ P, ℓ.varSupport.card ≤ 3) ∧
      C.wireCount = 2 + 10 * n ∧
      HasSuperpositionBaseSets C 3 ∧
      ∀ (w : Nat) (B : ROABP F (3 * n) w), B.toMvPoly = C.toMvPoly →
        2 ^ (n / 740) ≤ w ∧ ∃ T : Nat, n ≤ 740 * T ∧ 2 ^ T ≤ w := by
  intro n
  let E := ramanujanBipartite3RegularTower k
  obtain ⟨π, hπ_adj, hπ_disj, hπ_iff⟩ := E.matchingDecomp
  have hn3 : 3 ≤ n := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    dsimp [n]; omega
  obtain ⟨hfan, hml, hvars, hwire, hsup⟩ := knsPart2Circuit_upper_bounds F π
  refine ⟨knsPart2Circuit F π, hfan, hml, hvars, hwire, hsup, fun w B hB => ?_⟩
  obtain ⟨T, hT_real, h2T⟩ :=
    kns16_thm2_part2_roabp_lb_parametric F hn3 E π hπ_adj hπ_disj hπ_iff B hB
  have h740 : n ≤ 740 * T := by
    have hr : (n : ℝ) ≤ 740 * (T : ℝ) := by linarith
    exact_mod_cast hr
  have hdiv : n / 740 ≤ T := by omega
  exact ⟨(Nat.pow_le_pow_right (by omega) hdiv).trans h2T, T, h740, h2T⟩

/-- **Sharp `6 → 2^{Ω(n)}` Phase Transition for Multilinear `ΣΠΣ` vs. `ROABP` Over ALL Fields `F`
(`kns16_direction1_sharp_phase_transition`):**
Unifies all three sides of Direction 1 over an arbitrary field `[Field F]`:
1. **Threshold Upper Bound (`Observation 3 / 8`):** Every multilinear `ΣΠΣ` circuit with top fan-in
   `≤ 2` and `≤ 2` variables per linear form has an exact width-`6` ROABP.
2. **Sharp Top-Fan-In Jump (`2 → 3`, `Theorem 2 Part 1`):** Allowing top fan-in `3` (with `≤ 2`
   variables per linear form and `2`-superposition) forces width `≥ 2 ^ (n / 360)`.
3. **Sharp Arity Jump (`2 → 3` vars/form, `Theorem 2 Part 2`):** Allowing `3` variables per linear
   form (with top fan-in `2` and `3`-superposition) forces width `≥ 2 ^ (n / 740)`. -/
theorem kns16_direction1_sharp_phase_transition (F : Type) [Field F] :
    (∀ (n : Nat) (C : Depth3SPSCircuit F n),
      IsMultilinearSPS C → C.topFanIn ≤ 2 →
      (∀ P ∈ C.gates, ∀ ℓ ∈ P, ℓ.varSupport.card ≤ 2) →
      ∃ B : ROABP F n 6, B.toMvPoly = C.toMvPoly) ∧
    (∀ k : Nat,
      let n := 3 * 2 ^ (k + 1)
      ∃ C : Depth3SPSCircuit F (2 * n),
        C.topFanIn = 3 ∧ IsMultilinearSPS C ∧
        (∀ P ∈ C.gates, ∀ ℓ ∈ P, ℓ.varSupport.card ≤ 2) ∧
        C.wireCount = 3 + 12 * n ∧ HasSuperpositionBaseSets C 2 ∧
        ∀ (w : Nat) (B : ROABP F (2 * n) w), B.toMvPoly = C.toMvPoly → 2 ^ (n / 360) ≤ w) ∧
    (∀ k : Nat,
      let n := 3 * 2 ^ k
      ∃ C : Depth3SPSCircuit F (3 * n),
        C.topFanIn = 2 ∧ IsMultilinearSPS C ∧
        (∀ P ∈ C.gates, ∀ ℓ ∈ P, ℓ.varSupport.card ≤ 3) ∧
        C.wireCount = 2 + 10 * n ∧ HasSuperpositionBaseSets C 3 ∧
        ∀ (w : Nat) (B : ROABP F (3 * n) w), B.toMvPoly = C.toMvPoly → 2 ^ (n / 740) ≤ w) := by
  refine ⟨fun _ C hml hfan hvars => kns16_obs3_topFanIn2_atMost2Vars_width6_roabp C hml hfan hvars,
    fun k => ?_, fun k => ?_⟩
  · obtain ⟨C, h1, h2, h3, h4, h5, h6⟩ := kns16_thm2_part1_unconditional F k
    exact ⟨C, h1, h2, h3, h4, h5, fun w B hB => (h6 w B hB).1⟩
  · obtain ⟨C, h1, h2, h3, h4, h5, h6⟩ := kns16_thm2_part2_unconditional F k
    exact ⟨C, h1, h2, h3, h4, h5, fun w B hB => (h6 w B hB).1⟩

end Direction1Part2

end PNP.KNS16MultilinearDepth3VsROABPTheorem
