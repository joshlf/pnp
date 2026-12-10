/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.BMRS02BipartiteExpanderStorageCore
import PNP.GUV09UnbalancedExpanderCore

/-!
# COSS '24 Tanner Vertex-Expander Codes, Proposition 7, & Active-`U` Differential `EasyFlip`

This module formalizes the combinatorial foundations, inline distance lower bound, and active-`U`
differential `EasyFlip` building block (`Algorithm 2`, `Proposition 7`, `Claims 15–17`, and
`Lemmas 13–14`) from Kuan Cheng, Minghui Ouyang, Chong Shangguan, and Yuanting Shen, *When Can an
Expander Code Correct `Ω(n)` Errors in `O(n)` Time?*, *APPROX/RANDOM 2024*, LIPIcs Vol. 317,
pp. 61:1–61:23 (`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2024.61`; full version
`arXiv:2312.16087v2`, `https://doi.org/10.48550/arXiv.2312.16087`; *IEEE Trans. Inf. Theory*,
Oct 2025, `https://doi.org/10.1109/tit.2025.3586842`):

1. **Simple `(c, d)`-Regular Bipartite Expanders & `Proposition 7` (`Section 1`):**
   - Defines `RegBipartiteGraph` (explicitly simple `(c, d)`-regular bipartite graphs with injective
     variable/check port maps) and `RegBipartiteExpander`, bridged directly to
     `BMRS02BipartiteExpanderStorageCore.IsVertexExpander` and
     `GUV09UnbalancedExpanderCore.IsVertexExpander`.
   - Proves exact double counting (`sum_degIn_eq_c_mul_card`, `reg_edge_count`) and
     **`Proposition 7`** (`card_nbrsLe_ge`: `|N_{≤ t}(S)| ≥ ((δ (t + 1) - 1) / t) c |S|`).
2. **Linear Inner Codes, Tanner Codes, & Unconditional Distance Bound (`Section 2`):**
   - Defines computable binary linear inner codes `LinearInnerCode d d0` over `ZMod 2`, Tanner
     codes `TannerCode G C0`, computable bounded-distance inner decoding `innerDecode`, and proves
     the 4-line unconditional distance theorem **`tannerCode_minDist_gt_alpha_n`**: for every
     `δ d0 > 1`, every nonzero codeword `z ∈ T(G, C0)` satisfies `wt(z) > α n` (even when
     `⌊α n⌋ = 0`).
3. **Active-`U` Differential `EasyFlip` (`Algorithm 2`), Cleared-Denominator `Claims 15–17`, &
   `Lemmas 13–14` (`Sections 3–4`):**
   - Implements single-vote bucketed flipping `easyFlipActive` over differential state `(x, U)`
     inspecting ONLY unsatisfied checks `u ∈ U(x)` (since `A ∪ B ⊆ U(x) ⊆ N(F)`), proving
     bit-for-bit equivalence with full-scan `EasyFlip`, `ValidState` preservation, and
     `easyFlipStepOps ≤ (3 + c) |U|` (`0` operations on codewords).
   - Proves cleared-denominator, division-by-zero-free **`Claims 15 & 16`**, expansion-free
     **`Claim 17`** (`|F'| ≤ (1 + c / (d0 - t)) |F|` even on bad branches), **`Lemma 13`**
     (including `F = ∅`), and **`Lemma 14`**.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.COSS24ExpanderCodeEasyDeepFlipCore

open scoped BigOperators
open Finset

/-! ## Section 1: Binary Vectors, Hamming Metric, & Simple `(c, d)`-Regular Bipartite Expanders -/

section HammingMetric

/-- Binary vector of length `k` over `𝔽₂ = ZMod 2`. -/
abbrev BinVec (k : Nat) : Type := Fin k → ZMod 2

/-- Every element of `ZMod 2` equals `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- Addition in `ZMod 2` is self-inverse (`a + a = 0`). -/
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

/-- Adding `1` flips a bit in `ZMod 2` (`a + 1 ≠ a`). -/
theorem zmod2_add_one_ne (a : ZMod 2) : a + 1 ≠ a := by
  revert a; decide

/-- Two bits in `ZMod 2` differ iff one equals the other plus `1`. -/
theorem zmod2_ne_iff_eq_add_one (a b : ZMod 2) : a ≠ b ↔ a = b + 1 := by
  revert a b; decide

/-- Two bits in `ZMod 2` are equal iff their sum is `0`. -/
theorem zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

/-- Support of a binary vector `x : BinVec k`. -/
def vecSupp {k : Nat} (x : BinVec k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => x i ≠ 0)

/-- Hamming weight `wt(x)` of a binary vector `x : BinVec k`. -/
def hammingWeight {k : Nat} (x : BinVec k) : Nat :=
  (vecSupp x).card

/-- Set of corrupted coordinates where `x` and `y` differ. -/
def corruptSet {k : Nat} (x y : BinVec k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => x i ≠ y i)

/-- Hamming distance `d_H(x, y)` between binary vectors `x, y : BinVec k`. -/
def hammingDist {k : Nat} (x y : BinVec k) : Nat :=
  (corruptSet x y).card

/-- `corruptSet x y` coincides with `vecSupp (x + y)` over `ZMod 2`. -/
theorem corruptSet_eq_vecSupp_add {k : Nat} (x y : BinVec k) :
    corruptSet x y = vecSupp (x + y) := by
  ext i
  simp only [corruptSet, vecSupp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
  exact not_congr (zmod2_add_eq_zero_iff (x i) (y i)).symm

/-- `hammingDist x y = hammingWeight (x + y)` over `ZMod 2`. -/
theorem hammingDist_eq_hammingWeight_add {k : Nat} (x y : BinVec k) :
    hammingDist x y = hammingWeight (x + y) := by
  unfold hammingDist hammingWeight
  rw [corruptSet_eq_vecSupp_add]

/-- Hamming distance is symmetric. -/
theorem hammingDist_comm {k : Nat} (x y : BinVec k) :
    hammingDist x y = hammingDist y x := by
  unfold hammingDist corruptSet
  congr 1
  ext i
  simp [ne_comm]

/-- Hamming distance from a vector to itself is `0`. -/
theorem hammingDist_self {k : Nat} (x : BinVec k) : hammingDist x x = 0 := by
  unfold hammingDist corruptSet
  simp

/-- Hamming distance is `0` iff the two vectors are equal. -/
theorem hammingDist_eq_zero_iff {k : Nat} (x y : BinVec k) :
    hammingDist x y = 0 ↔ x = y := by
  unfold hammingDist corruptSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    have hi := h (Finset.mem_univ i)
    exact not_not.mp hi
  · rintro rfl i _
    exact not_not.mpr rfl

/-- Hamming weight is `0` iff the vector is identically `0`. -/
theorem hammingWeight_eq_zero_iff {k : Nat} (x : BinVec k) :
    hammingWeight x = 0 ↔ x = 0 := by
  have h : hammingWeight x = hammingDist x 0 := by
    rw [hammingDist_eq_hammingWeight_add, add_zero]
  rw [h, hammingDist_eq_zero_iff]

/-- Triangle inequality for Hamming distance. -/
theorem hammingDist_triangle {k : Nat} (x y z : BinVec k) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  unfold hammingDist
  have hsub : corruptSet x z ⊆ corruptSet x y ∪ corruptSet y z := by
    intro i hi
    simp only [corruptSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_union, corruptSet, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxy : x i = y i
    · right
      rw [← hxy]
      exact hi
    · left
      exact hxy
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Flipping all bits in a subset `S : Finset (Fin k)` of coordinates. -/
def flipBits {k : Nat} (x : BinVec k) (S : Finset (Fin k)) : BinVec k :=
  fun i => if i ∈ S then x i + 1 else x i

/-- Flipping the empty subset leaves `x` unchanged. -/
theorem flipBits_empty {k : Nat} (x : BinVec k) : flipBits x ∅ = x := by
  funext i
  simp [flipBits]

/-- Flipping the same subset twice is an involution. -/
theorem flipBits_flipBits {k : Nat} (x : BinVec k) (S : Finset (Fin k)) :
    flipBits (flipBits x S) S = x := by
  funext i
  by_cases hi : i ∈ S
  · simp [flipBits, hi, add_assoc, zmod2_add_self]
  · simp [flipBits, hi]

/-- Exact characterization of the corrupted set after flipping `S` (`Equation (10)`):
`F' = (F \ S) ∪ (S \ F)`. -/
theorem corruptSet_flipBits {k : Nat} (x y : BinVec k) (S : Finset (Fin k)) :
    corruptSet (flipBits x S) y = (corruptSet x y \ S) ∪ (S \ corruptSet x y) := by
  ext i
  simp only [corruptSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_sdiff]
  unfold flipBits
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, not_true_eq_false, and_false, false_or, true_and]
    constructor
    · intro h hne
      have hx : x i = y i + 1 := (zmod2_ne_iff_eq_add_one (x i) (y i)).mp hne
      rw [hx, add_assoc, zmod2_add_self, add_zero] at h
      exact h rfl
    · intro h
      have hxy : x i = y i := not_not.mp h
      rw [hxy]
      exact zmod2_add_one_ne (y i)
  · simp [hi]

/-- Cardinality identity for flipping `S` (`Equation (10)`):
`|F'| + |S ∩ F| = |F| + |S \ F|` and `|F'| + 2 |S ∩ F| = |F| + |S|`. -/
theorem card_corruptSet_flipBits_add {k : Nat} (x y : BinVec k) (S : Finset (Fin k)) :
    (corruptSet (flipBits x S) y).card + 2 * (S ∩ corruptSet x y).card =
      (corruptSet x y).card + S.card := by
  rw [corruptSet_flipBits]
  have hdisj : Disjoint (corruptSet x y \ S) (S \ corruptSet x y) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_sdiff.mp hi1).2 (Finset.mem_sdiff.mp hi2).1
  rw [Finset.card_union_of_disjoint hdisj]
  have h1 : (corruptSet x y \ S).card + (S ∩ corruptSet x y).card = (corruptSet x y).card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter (corruptSet x y) S
  have h2 : (S \ corruptSet x y).card + (S ∩ corruptSet x y).card = S.card :=
    Finset.card_sdiff_add_card_inter S (corruptSet x y)
  omega

end HammingMetric

section BipartiteExpander

/-- A simple `(c, d)`-regular bipartite graph `G = (L ∪ R, E)` with `L = Fin n` (variables) and
`R = Fin m` (constraints), represented by mutually consistent injective port maps `varNbr` and
`checkNbr`. -/
structure RegBipartiteGraph (n m c d : Nat) where
  -- Ordered `c` distinct constraint neighbors of each variable `v ∈ L`.
  varNbr : Fin n → Fin c → Fin m
  -- Distinctness of the `c` incident constraints of each variable (simplicity).
  varNbr_inj : ∀ v : Fin n, Function.Injective (varNbr v)
  -- Ordered `d` distinct variable neighbors of each constraint `u ∈ R`.
  checkNbr : Fin m → Fin d → Fin n
  -- Distinctness of the `d` incident variables of each constraint (simplicity).
  checkNbr_inj : ∀ u : Fin m, Function.Injective (checkNbr u)
  -- Exact incidence symmetry between variable ports and constraint ports.
  adj_iff : ∀ (v : Fin n) (u : Fin m),
    (∃ j : Fin d, checkNbr u j = v) ↔ (∃ i : Fin c, varNbr v i = u)

/-- Right neighborhood `N(S) ⊆ R` of a variable subset `S ⊆ L` (definitionally identical to
`BMRS02BipartiteExpanderStorageCore.nbrs G.varNbr S`). -/
def RegBipartiteGraph.nbrs {n m c d : Nat} (G : RegBipartiteGraph n m c d)
    (S : Finset (Fin n)) : Finset (Fin m) :=
  PNP.BMRS02BipartiteExpanderStorageCore.nbrs G.varNbr S

/-- Definitional bridge to `GUV09UnbalancedExpanderCore.neighborSet`. -/
theorem RegBipartiteGraph.nbrs_eq_guv {n m c d : Nat} (G : RegBipartiteGraph n m c d)
    (S : Finset (Fin n)) :
    G.nbrs S = PNP.GUV09UnbalancedExpanderCore.neighborSet G.varNbr S :=
  rfl

/-- Variable neighborhood `N(u) ⊆ L` of a single constraint `u ∈ R`. -/
def RegBipartiteGraph.checkNbrs {n m c d : Nat} (G : RegBipartiteGraph n m c d)
    (u : Fin m) : Finset (Fin n) :=
  Finset.univ.image (G.checkNbr u)

/-- Constraint neighborhood `N(v) ⊆ R` of a single variable `v ∈ L`. -/
def RegBipartiteGraph.varNbrs {n m c d : Nat} (G : RegBipartiteGraph n m c d)
    (v : Fin n) : Finset (Fin m) :=
  Finset.univ.image (G.varNbr v)

/-- Number of neighbors `|N(u) ∩ S|` of a constraint `u ∈ R` inside `S ⊆ L`. -/
def RegBipartiteGraph.degIn {n m c d : Nat} (G : RegBipartiteGraph n m c d)
    (S : Finset (Fin n)) (u : Fin m) : Nat :=
  (Finset.univ.filter (fun j : Fin d => G.checkNbr u j ∈ S)).card

/-- Membership in `G.nbrs S` in terms of `checkNbr`. -/
theorem RegBipartiteGraph.mem_nbrs_iff {n m c d : Nat} (G : RegBipartiteGraph n m c d)
    (S : Finset (Fin n)) (u : Fin m) :
    u ∈ G.nbrs S ↔ ∃ j : Fin d, G.checkNbr u j ∈ S := by
  unfold RegBipartiteGraph.nbrs PNP.BMRS02BipartiteExpanderStorageCore.nbrs
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, i, hi⟩
    obtain ⟨j, hj⟩ := (G.adj_iff v u).mpr ⟨i, hi⟩
    exact ⟨j, hj ▸ hv⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := (G.adj_iff (G.checkNbr u j) u).mp ⟨j, rfl⟩
    exact ⟨G.checkNbr u j, hj, i, hi⟩

/-- `u ∈ G.nbrs S` iff `1 ≤ G.degIn S u`. -/
theorem RegBipartiteGraph.mem_nbrs_iff_degIn_pos {n m c d : Nat}
    (G : RegBipartiteGraph n m c d) (S : Finset (Fin n)) (u : Fin m) :
    u ∈ G.nbrs S ↔ 0 < G.degIn S u := by
  rw [G.mem_nbrs_iff]
  unfold RegBipartiteGraph.degIn
  rw [Finset.card_pos]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩

/-- `G.degIn S u` equals `|N(u) ∩ S|`. -/
theorem RegBipartiteGraph.degIn_eq_card_inter {n m c d : Nat}
    (G : RegBipartiteGraph n m c d) (S : Finset (Fin n)) (u : Fin m) :
    G.degIn S u = (G.checkNbrs u ∩ S).card := by
  unfold RegBipartiteGraph.degIn RegBipartiteGraph.checkNbrs
  have hEq :
      (Finset.univ.filter (fun j : Fin d => G.checkNbr u j ∈ S)).image (G.checkNbr u) =
        Finset.univ.image (G.checkNbr u) ∩ S := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, hj⟩
    · rintro ⟨⟨j, rfl⟩, hv⟩
      exact ⟨j, hv, rfl⟩
  rw [← hEq, Finset.card_image_of_injective _ (G.checkNbr_inj u)]

/-- `G.degIn S u ≤ d` for every `u ∈ R`. -/
theorem RegBipartiteGraph.degIn_le_d {n m c d : Nat}
    (G : RegBipartiteGraph n m c d) (S : Finset (Fin n)) (u : Fin m) :
    G.degIn S u ≤ d := by
  unfold RegBipartiteGraph.degIn
  calc
    (Finset.univ.filter (fun j : Fin d => G.checkNbr u j ∈ S)).card
      ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
    _ = d := by simp

/-- Every constraint `u ∈ R` has exact degree `d`. -/
theorem RegBipartiteGraph.card_checkNbrs {n m c d : Nat}
    (G : RegBipartiteGraph n m c d) (u : Fin m) :
    (G.checkNbrs u).card = d := by
  unfold RegBipartiteGraph.checkNbrs
  rw [Finset.card_image_of_injective _ (G.checkNbr_inj u)]
  simp

/-- Every variable `v ∈ L` has exact degree `c`. -/
theorem RegBipartiteGraph.card_varNbrs {n m c d : Nat}
    (G : RegBipartiteGraph n m c d) (v : Fin n) :
    (G.varNbrs v).card = c := by
  unfold RegBipartiteGraph.varNbrs
  rw [Finset.card_image_of_injective _ (G.varNbr_inj v)]
  simp

/-- Exact edge double-counting across `S ⊆ L` and `R`: `∑ u : Fin m, degIn G S u = c * |S|`. -/
theorem RegBipartiteGraph.sum_degIn_eq_c_mul_card {n m c d : Nat}
    (G : RegBipartiteGraph n m c d) (S : Finset (Fin n)) :
    ∑ u : Fin m, G.degIn S u = c * S.card := by
  have hLeft :
      (∑ u : Fin m, G.degIn S u) =
        ((Finset.univ : Finset (Fin m × Fin d)).filter
          (fun p => G.checkNbr p.1 p.2 ∈ S)).card := by
    rw [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold RegBipartiteGraph.degIn
    rw [Finset.card_filter]
  have hRight :
      c * S.card = (S ×ˢ (Finset.univ : Finset (Fin c))).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  rw [hLeft, hRight]
  refine Finset.card_bij
    (fun p _hp =>
      (G.checkNbr p.1 p.2,
        ((Finset.univ.filter (fun i : Fin c => G.varNbr (G.checkNbr p.1 p.2) i = p.1)).min'
          (by
            have hmem : ∃ i : Fin c, G.varNbr (G.checkNbr p.1 p.2) i = p.1 :=
              (G.adj_iff (G.checkNbr p.1 p.2) p.1).mp ⟨p.2, rfl⟩
            rcases hmem with ⟨i, hi⟩
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩))))
    ?_ ?_ ?_
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    exact Finset.mem_product.mpr ⟨hp', Finset.mem_univ _⟩
  · intro p₁ _hp₁ p₂ _hp₂ heq
    have hv : G.checkNbr p₁.1 p₁.2 = G.checkNbr p₂.1 p₂.2 := congrArg Prod.fst heq
    have hi := congrArg Prod.snd heq
    have hne1 : (Finset.univ.filter (fun i : Fin c => G.varNbr (G.checkNbr p₁.1 p₁.2) i = p₁.1)).Nonempty := by
      obtain ⟨i, hi1⟩ := (G.adj_iff (G.checkNbr p₁.1 p₁.2) p₁.1).mp ⟨p₁.2, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1⟩⟩
    have hne2 : (Finset.univ.filter (fun i : Fin c => G.varNbr (G.checkNbr p₂.1 p₂.2) i = p₂.1)).Nonempty := by
      obtain ⟨i, hi2⟩ := (G.adj_iff (G.checkNbr p₂.1 p₂.2) p₂.1).mp ⟨p₂.2, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi2⟩⟩
    set i₁ : Fin c := (Finset.univ.filter (fun i : Fin c => G.varNbr (G.checkNbr p₁.1 p₁.2) i = p₁.1)).min' hne1
    set i₂ : Fin c := (Finset.univ.filter (fun i : Fin c => G.varNbr (G.checkNbr p₂.1 p₂.2) i = p₂.1)).min' hne2
    have h1 : G.varNbr (G.checkNbr p₁.1 p₁.2) i₁ = p₁.1 :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hne1)).2
    have h2 : G.varNbr (G.checkNbr p₂.1 p₂.2) i₂ = p₂.1 :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hne2)).2
    have hi' : i₁ = i₂ := hi
    have hu : p₁.1 = p₂.1 := by
      rw [← h1, ← h2, hv, hi']
    have hj : p₁.2 = p₂.2 := by
      apply G.checkNbr_inj p₁.1
      rw [hv, hu]
    exact Prod.ext hu hj
  · intro q hq
    rcases Finset.mem_product.mp hq with ⟨hvS, _⟩
    obtain ⟨j, hj⟩ := (G.adj_iff q.1 (G.varNbr q.1 q.2)).mpr ⟨q.2, rfl⟩
    have hmemS : G.checkNbr (G.varNbr q.1 q.2) j ∈ S := by rw [hj]; exact hvS
    refine ⟨(G.varNbr q.1 q.2, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemS⟩, ?_⟩
    apply Prod.ext
    · exact hj
    · have hne : (Finset.univ.filter (fun i : Fin c =>
          G.varNbr (G.checkNbr (G.varNbr q.1 q.2) j) i = G.varNbr q.1 q.2)).Nonempty := by
        exact ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hj]⟩⟩
      set i₀ : Fin c := (Finset.univ.filter (fun i : Fin c =>
        G.varNbr (G.checkNbr (G.varNbr q.1 q.2) j) i = G.varNbr q.1 q.2)).min' hne
      have hmin : G.varNbr (G.checkNbr (G.varNbr q.1 q.2) j) i₀ = G.varNbr q.1 q.2 :=
        (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      rw [hj] at hmin
      exact G.varNbr_inj q.1 hmin

/-- Double counting restricted to `G.nbrs S`: `∑ u ∈ G.nbrs S, degIn G S u = c * |S|`. -/
theorem RegBipartiteGraph.sum_degIn_nbrs {n m c d : Nat}
    (G : RegBipartiteGraph n m c d) (S : Finset (Fin n)) :
    ∑ u ∈ G.nbrs S, G.degIn S u = c * S.card := by
  rw [← G.sum_degIn_eq_c_mul_card S]
  refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
  by_contra hne
  have hpos : 0 < G.degIn S u := Nat.pos_of_ne_zero hne
  exact hu ((G.mem_nbrs_iff_degIn_pos S u).mpr hpos)

/-- Exact regularity edge count: `c * n = d * m`. -/
theorem RegBipartiteGraph.reg_edge_count {n m c d : Nat}
    (G : RegBipartiteGraph n m c d) :
    c * n = d * m := by
  have h := G.sum_degIn_eq_c_mul_card Finset.univ
  have hdeg : ∀ u : Fin m, G.degIn Finset.univ u = d := fun u => by
    unfold RegBipartiteGraph.degIn
    simp
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  linarith

/-- Upper bound `|N(S)| ≤ c * |S|`. -/
theorem RegBipartiteGraph.card_nbrs_le {n m c d : Nat}
    (G : RegBipartiteGraph n m c d) (S : Finset (Fin n)) :
    (G.nbrs S).card ≤ c * S.card := by
  rw [mul_comm]
  exact PNP.BMRS02BipartiteExpanderStorageCore.card_nbrs_le G.varNbr S

/-- Constraints with exact intersection size `k` with `S`: `N_k(S) = {u ∈ R : |N(u) ∩ S| = k}`. -/
def RegBipartiteGraph.nbrsEq {n m c d : Nat} (G : RegBipartiteGraph n m c d)
    (k : Nat) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun u => G.degIn S u = k)

/-- Constraints with `1 ≤ |N(u) ∩ S| ≤ t`: `N_{≤ t}(S)`. -/
def RegBipartiteGraph.nbrsLe {n m c d : Nat} (G : RegBipartiteGraph n m c d)
    (t : Nat) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun u => 1 ≤ G.degIn S u ∧ G.degIn S u ≤ t)

/-- Constraints with `|N(u) ∩ S| ≥ t`: `N_{≥ t}(S)`. -/
def RegBipartiteGraph.nbrsGe {n m c d : Nat} (G : RegBipartiteGraph n m c d)
    (t : Nat) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun u => t ≤ G.degIn S u)

/-- `N_{≤ t}(S) ⊆ N(S)`. -/
theorem RegBipartiteGraph.nbrsLe_subset_nbrs {n m c d : Nat}
    (G : RegBipartiteGraph n m c d) (t : Nat) (S : Finset (Fin n)) :
    G.nbrsLe t S ⊆ G.nbrs S := by
  intro u hu
  have h1 := (Finset.mem_filter.mp hu).2.1
  exact (G.mem_nbrs_iff_degIn_pos S u).mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)

/-- Partition of `|N(S)|` by intersection degree: `∑_{k=1}^d |N_k(S)| = |N(S)|`. -/
theorem RegBipartiteGraph.sum_card_nbrsEq {n m c d : Nat}
    (G : RegBipartiteGraph n m c d) (S : Finset (Fin n)) :
    ∑ k ∈ Finset.Icc 1 d, (G.nbrsEq k S).card = (G.nbrs S).card := by
  have hmap :
      ∀ k ∈ Finset.Icc 1 d,
        G.nbrsEq k S = (G.nbrs S).filter (fun u => G.degIn S u = k) := by
    intro k hk
    ext u
    simp only [RegBipartiteGraph.nbrsEq, Finset.mem_filter, Finset.mem_univ, true_and,
      G.mem_nbrs_iff_degIn_pos]
    constructor
    · intro h
      refine ⟨?_, h⟩
      have hk1 := (Finset.mem_Icc.mp hk).1
      omega
    · exact fun h => h.2
  rw [Finset.sum_congr rfl fun k hk => congrArg Finset.card (hmap k hk)]
  rw [← Finset.card_biUnion]
  · congr 1
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨k, _, hu, _⟩
      exact hu
    · intro hu
      have hpos := (G.mem_nbrs_iff_degIn_pos S u).mp hu
      have hle := G.degIn_le_d S u
      exact ⟨G.degIn S u, ⟨hpos, hle⟩, hu, rfl⟩
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)

/-- Weighted degree sum over `N_k(S)`: `∑_{k=1}^d k * |N_k(S)| = c * |S|`. -/
theorem RegBipartiteGraph.sum_k_mul_card_nbrsEq {n m c d : Nat}
    (G : RegBipartiteGraph n m c d) (S : Finset (Fin n)) :
    ∑ k ∈ Finset.Icc 1 d, k * (G.nbrsEq k S).card = c * S.card := by
  rw [← G.sum_degIn_nbrs S]
  have hpart :
      ∑ u ∈ G.nbrs S, G.degIn S u =
        ∑ k ∈ Finset.Icc 1 d, ∑ u ∈ (G.nbrs S).filter (fun u => G.degIn S u = k), G.degIn S u := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · intro hu
        exact ⟨G.degIn S u, ⟨(G.mem_nbrs_iff_degIn_pos S u).mp hu, G.degIn_le_d S u⟩, hu, rfl⟩
      · rintro ⟨k, _, hu, _⟩
        exact hu
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
  rw [hpart]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hEq : (G.nbrs S).filter (fun u => G.degIn S u = k) = G.nbrsEq k S := by
    ext u
    simp only [RegBipartiteGraph.nbrsEq, Finset.mem_filter, Finset.mem_univ, true_and,
      G.mem_nbrs_iff_degIn_pos]
    have hk1 := (Finset.mem_Icc.mp hk).1
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by omega, h⟩
  rw [hEq]
  symm
  calc
    ∑ u ∈ G.nbrsEq k S, G.degIn S u = ∑ _u ∈ G.nbrsEq k S, k := by
      refine Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
    _ = k * (G.nbrsEq k S).card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Decomposition of `|N_{≤ t}(S)|` into `∑_{k=1}^t |N_k(S)|` when `t ≤ d`. -/
theorem RegBipartiteGraph.sum_card_nbrsEq_le {n m c d : Nat}
    (G : RegBipartiteGraph n m c d) (S : Finset (Fin n)) (t : Nat) :
    ∑ k ∈ Finset.Icc 1 t, (G.nbrsEq k S).card = (G.nbrsLe t S).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_Icc, RegBipartiteGraph.nbrsEq,
      RegBipartiteGraph.nbrsLe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨G.degIn S u, ⟨h1, h2⟩, rfl⟩
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)

/-- Decomposition of `|N_{≥ r}(S)|` into `∑_{k=r}^d |N_k(S)|` when `1 ≤ r`. -/
theorem RegBipartiteGraph.sum_card_nbrsEq_ge {n m c d : Nat}
    (G : RegBipartiteGraph n m c d) (S : Finset (Fin n)) {r : Nat} (_hr : 1 ≤ r) :
    ∑ k ∈ Finset.Icc r d, (G.nbrsEq k S).card = (G.nbrsGe r S).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_Icc, RegBipartiteGraph.nbrsEq,
      RegBipartiteGraph.nbrsGe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, ⟨h1, _⟩, rfl⟩
      exact h1
    · intro h1
      exact ⟨G.degIn S u, ⟨h1, G.degIn_le_d S u⟩, rfl⟩
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)

/-- A simple `(c, d, α, δ)`-bipartite vertex expander (`COSS '24` Section 1):
every left subset `S ⊆ L` of size `|S| ≤ α n` satisfies `|N(S)| ≥ δ c |S|`. -/
structure RegBipartiteExpander (n m c d : Nat) (α δ : ℚ) extends RegBipartiteGraph n m c d where
  -- Left degree is positive.
  hc : 0 < c
  -- Right degree is positive.
  hd : 0 < d
  -- Expansion size threshold `α > 0`.
  hα_pos : 0 < α
  -- Expansion size threshold `α ≤ 1`.
  hα_le : α ≤ 1
  -- Vertex expansion ratio `δ > 0`.
  hδ_pos : 0 < δ
  -- Vertex expansion ratio `δ ≤ 1`.
  hδ_le : δ ≤ 1
  -- Vertex expansion inequality for all `|S| ≤ α n`.
  expands : ∀ S : Finset (Fin n), (S.card : ℚ) ≤ α * (n : ℚ) →
    δ * (c : ℚ) * (S.card : ℚ) ≤ ((toRegBipartiteGraph.nbrs S).card : ℚ)

/-- Direct bridge to `BMRS02BipartiteExpanderStorageCore.IsVertexExpander`: every
`(c, d, α, δ)`-bipartite expander is a BMRS `(⌊α n⌋, 1 - δ)`-vertex expander. -/
theorem RegBipartiteExpander.toBMRS02_isVertexExpander {n m c d : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) :
    PNP.BMRS02BipartiteExpanderStorageCore.IsVertexExpander
      G.varNbr (Nat.floor (α * (n : ℚ))) (1 - δ) := by
  intro S hS
  have hSq : (S.card : ℚ) ≤ α * (n : ℚ) := by
    have hfl : ((Nat.floor (α * (n : ℚ)) : Nat) : ℚ) ≤ α * (n : ℚ) :=
      Nat.floor_le (mul_nonneg (le_of_lt G.hα_pos) (Nat.cast_nonneg n))
    exact le_trans (Nat.cast_le.mpr hS) hfl
  have hexp := G.expands S hSq
  have hsub : (1 : ℚ) - (1 - δ) = δ := by ring
  rw [hsub]
  exact hexp

/-- Direct bridge to `GUV09UnbalancedExpanderCore.IsVertexExpander`: every
`(c, d, α, δ)`-bipartite expander is a GUV `(⌊α n⌋, δ c)`-vertex expander. -/
theorem RegBipartiteExpander.toGUV09_isVertexExpander {n m c d : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) :
    PNP.GUV09UnbalancedExpanderCore.IsVertexExpander
      G.varNbr (Nat.floor (α * (n : ℚ))) (δ * (c : ℚ)) := by
  intro S hS
  have hSq : (S.card : ℚ) ≤ α * (n : ℚ) := by
    have hfl : ((Nat.floor (α * (n : ℚ)) : Nat) : ℚ) ≤ α * (n : ℚ) :=
      Nat.floor_le (mul_nonneg (le_of_lt G.hα_pos) (Nat.cast_nonneg n))
    exact le_trans (Nat.cast_le.mpr hS) hfl
  exact G.expands S hSq

/-- Cleared-denominator integer-level double counting for `Proposition 7` (independent of `expands`):
for every `S ⊆ L` and `t : Nat`, `(t + 1) |N(S)| ≤ c |S| + t |N_{≤ t}(S)|`. -/
theorem RegBipartiteGraph.card_nbrs_le_c_mul_add_nbrsLe {n m c d : Nat}
    (G : RegBipartiteGraph n m c d) (S : Finset (Fin n)) (t : Nat) :
    (t + 1) * (G.nbrs S).card ≤ c * S.card + t * (G.nbrsLe t S).card := by
  have hsub : G.nbrsLe t S ⊆ G.nbrs S := G.nbrsLe_subset_nbrs t S
  have hsplit :
      (G.nbrs S \ G.nbrsLe t S).card + (G.nbrsLe t S).card = (G.nbrs S).card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hsum :
      (G.nbrsLe t S).card + (t + 1) * (G.nbrs S \ G.nbrsLe t S).card ≤
        ∑ u ∈ G.nbrs S, G.degIn S u := by
    rw [← Finset.sum_sdiff hsub]
    rw [add_comm ((G.nbrsLe t S).card)]
    refine Nat.add_le_add ?_ ?_
    · calc
        (t + 1) * (G.nbrs S \ G.nbrsLe t S).card =
            ∑ _u ∈ G.nbrs S \ G.nbrsLe t S, (t + 1) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ G.nbrs S \ G.nbrsLe t S, G.degIn S u := by
          refine Finset.sum_le_sum fun u hu => ?_
          rcases Finset.mem_sdiff.mp hu with ⟨huN, huNot⟩
          have hpos : 1 ≤ G.degIn S u := (G.mem_nbrs_iff_degIn_pos S u).mp huN
          simp only [RegBipartiteGraph.nbrsLe, Finset.mem_filter, Finset.mem_univ, true_and,
            not_and, not_le] at huNot
          exact huNot hpos
    · calc
        (G.nbrsLe t S).card = ∑ _u ∈ G.nbrsLe t S, 1 := by simp
        _ ≤ ∑ u ∈ G.nbrsLe t S, G.degIn S u :=
          Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2.1
  rw [G.sum_degIn_nbrs S] at hsum
  have hEq :
      (t + 1) * (G.nbrs S).card =
        (G.nbrsLe t S).card + (t + 1) * (G.nbrs S \ G.nbrsLe t S).card +
          t * (G.nbrsLe t S).card := by
    rw [← hsplit]
    ring
  omega

/-- **`Proposition 7` (Cleared-Denominator Form, `COSS '24` Section 2):**
For every `(c, d, α, δ)`-bipartite expander `G`, every `S ⊆ L` with `|S| ≤ α n`, and every `t : Nat`,
`(δ (t + 1) - 1) c |S| ≤ t |N_{≤ t}(S)|`. -/
theorem RegBipartiteExpander.card_nbrsLe_mul_ge {n m c d : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (S : Finset (Fin n))
    (hS : (S.card : ℚ) ≤ α * (n : ℚ)) (t : Nat) :
    (δ * ((t + 1 : Nat) : ℚ) - 1) * (c : ℚ) * (S.card : ℚ) ≤
      (t : ℚ) * ((G.toRegBipartiteGraph.nbrsLe t S).card : ℚ) := by
  have h1 : (((t + 1) * (G.toRegBipartiteGraph.nbrs S).card : Nat) : ℚ) ≤
      ((c * S.card + t * (G.toRegBipartiteGraph.nbrsLe t S).card : Nat) : ℚ) :=
    Nat.cast_le.mpr (G.toRegBipartiteGraph.card_nbrs_le_c_mul_add_nbrsLe S t)
  push_cast at h1
  have hexp := G.expands S hS
  have ht1 : (0 : ℚ) ≤ ((t + 1 : Nat) : ℚ) := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hexp ht1
  push_cast at h2 ⊢
  linarith

/-- **`Proposition 7` (`card_nbrs_le_t_ge`, `COSS '24` Section 2):**
For every `(c, d, α, δ)`-bipartite expander `G`, every `S ⊆ L` with `|S| ≤ α n`, and every `t ≥ 1`,
`|N_{≤ t}(S)| ≥ ((δ (t + 1) - 1) / t) * c * |S|`. -/
theorem RegBipartiteExpander.card_nbrs_le_t_ge {n m c d : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (S : Finset (Fin n))
    (hS : (S.card : ℚ) ≤ α * (n : ℚ)) {t : Nat} (ht : 0 < t) :
    ((δ * ((t + 1 : Nat) : ℚ) - 1) / (t : ℚ)) * (c : ℚ) * (S.card : ℚ) ≤
      ((G.toRegBipartiteGraph.nbrsLe t S).card : ℚ) := by
  have htq : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr ht
  have hmul := G.card_nbrsLe_mul_ge S hS t
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ htq]
  linarith

end BipartiteExpander

/-! ## Section 2: Binary Linear Inner Codes, Tanner Codes, & Unconditional Distance Lower Bound -/

section TannerCode

/-- A binary `[d, k₀, d₀]`-linear inner code `C₀ ⊆ 𝔽₂^d` with computable membership `mem` and
minimum distance at least `d0` (`d0 ≥ 1`). -/
structure LinearInnerCode (d d0 : Nat) where
  -- Computable membership test in `C₀`.
  mem : BinVec d → Bool
  -- The zero codeword belongs to `C₀`.
  zero_mem : mem 0 = true
  -- Closure under binary vector addition (hence `𝔽₂`-linearity).
  add_mem : ∀ x y : BinVec d, mem x = true → mem y = true → mem (x + y) = true
  -- Positive minimum distance parameter `d0 ≥ 1`.
  hd0_pos : 0 < d0
  -- Every nonzero codeword has Hamming weight at least `d0`.
  min_dist : ∀ x : BinVec d, mem x = true → x ≠ 0 → d0 ≤ hammingWeight x

/-- Distinct codewords of `C0` have Hamming distance at least `d0`. -/
theorem LinearInnerCode.dist_ge_of_ne {d d0 : Nat} (C0 : LinearInnerCode d d0)
    {x y : BinVec d} (hx : C0.mem x = true) (hy : C0.mem y = true) (hne : x ≠ y) :
    d0 ≤ hammingDist x y := by
  rw [hammingDist_eq_hammingWeight_add]
  apply C0.min_dist (x + y) (C0.add_mem x y hx hy)
  intro h0
  apply hne
  funext i
  exact (zmod2_add_eq_zero_iff (x i) (y i)).mp (congrFun h0 i)

/-- Restriction `x_{N(u)} : BinVec d` of `x : BinVec n` to the `d` ordered ports of constraint `u`. -/
def restrictCheck {n m c d : Nat} (G : RegBipartiteGraph n m c d)
    (x : BinVec n) (u : Fin m) : BinVec d :=
  fun j => x (G.checkNbr u j)

/-- Restricting the zero vector yields `0`. -/
theorem restrictCheck_zero {n m c d : Nat} (G : RegBipartiteGraph n m c d) (u : Fin m) :
    restrictCheck G 0 u = 0 :=
  rfl

/-- Restriction distributes over binary vector addition. -/
theorem restrictCheck_add {n m c d : Nat} (G : RegBipartiteGraph n m c d)
    (x y : BinVec n) (u : Fin m) :
    restrictCheck G (x + y) u = restrictCheck G x u + restrictCheck G y u :=
  rfl

/-- Local Hamming distance on constraint `u` equals `degIn G (corruptSet x y) u`. -/
theorem hammingDist_restrictCheck_eq_degIn {n m c d : Nat} (G : RegBipartiteGraph n m c d)
    (x y : BinVec n) (u : Fin m) :
    hammingDist (restrictCheck G x u) (restrictCheck G y u) =
      G.degIn (corruptSet x y) u := by
  unfold hammingDist corruptSet RegBipartiteGraph.degIn restrictCheck
  congr 1
  ext j
  simp

/-- Local Hamming weight on constraint `u` equals `degIn G (vecSupp x) u`. -/
theorem hammingWeight_restrictCheck_eq_degIn {n m c d : Nat} (G : RegBipartiteGraph n m c d)
    (x : BinVec n) (u : Fin m) :
    hammingWeight (restrictCheck G x u) = G.degIn (vecSupp x) u := by
  have h := hammingDist_restrictCheck_eq_degIn G x 0 u
  rw [restrictCheck_zero, hammingDist_eq_hammingWeight_add, add_zero,
    corruptSet_eq_vecSupp_add, add_zero] at h
  exact h

/-- Membership predicate for the Tanner code `T(G, C₀) = {x ∈ 𝔽₂^n : ∀ u ∈ R, x_{N(u)} ∈ C₀}`. -/
def TannerCode {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (x : BinVec n) : Prop :=
  ∀ u : Fin m, C0.mem (restrictCheck G x u) = true

/-- The zero vector lies in `T(G, C₀)`. -/
theorem tannerCode_zero {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) : TannerCode G C0 0 :=
  fun _ => C0.zero_mem

/-- `T(G, C₀)` is closed under binary addition (hence linear over `𝔽₂`). -/
theorem tannerCode_add {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {x y : BinVec n}
    (hx : TannerCode G C0 x) (hy : TannerCode G C0 y) :
    TannerCode G C0 (x + y) :=
  fun u => C0.add_mem _ _ (hx u) (hy u)

/-- Unsatisfied constraints `U(x) = {u ∈ R : x_{N(u)} ∉ C₀}`. -/
def unsatChecks {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (x : BinVec n) : Finset (Fin m) :=
  Finset.univ.filter (fun u => C0.mem (restrictCheck G x u) = false)

/-- `x ∈ T(G, C₀)` iff `U(x) = ∅`. -/
theorem unsatChecks_eq_empty_iff {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (x : BinVec n) :
    unsatChecks G C0 x = ∅ ↔ TannerCode G C0 x := by
  unfold unsatChecks TannerCode
  rw [Finset.filter_eq_empty_iff]
  constructor
  · intro h u
    have hu := h (Finset.mem_univ u)
    cases hc : C0.mem (restrictCheck G x u)
    · exact absurd hc hu
    · rfl
  · intro h u _ hc
    rw [h u] at hc
    exact Bool.false_ne_true hc.symm

/-- Exact sandwich (`Equation (17)`): for any codeword `y ∈ T(G, C₀)` and corrupted vector `x` with
`F = corruptSet x y`, `N_{≤ d0 - 1}(F) ⊆ U(x) ⊆ N(F)`. -/
theorem nbrsLe_subset_unsatChecks {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {x y : BinVec n} (hy : TannerCode G C0 y) :
    G.nbrsLe (d0 - 1) (corruptSet x y) ⊆ unsatChecks G C0 x := by
  intro u hu
  rcases (Finset.mem_filter.mp hu).2 with ⟨hge, hle⟩
  rw [← hammingDist_restrictCheck_eq_degIn G x y u] at hge hle
  simp only [unsatChecks, Finset.mem_filter, Finset.mem_univ, true_and]
  cases hc : C0.mem (restrictCheck G x u)
  · rfl
  · exfalso
    have hne : restrictCheck G x u ≠ restrictCheck G y u := by
      intro heq
      rw [heq, hammingDist_self] at hge
      omega
    have hd := C0.dist_ge_of_ne hc (hy u) hne
    omega

/-- Upper inclusion of `Equation (17)`: `U(x) ⊆ N(F)`. -/
theorem unsatChecks_subset_nbrs {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {x y : BinVec n} (hy : TannerCode G C0 y) :
    unsatChecks G C0 x ⊆ G.nbrs (corruptSet x y) := by
  intro u hu
  have hfalse := (Finset.mem_filter.mp hu).2
  rw [G.mem_nbrs_iff_degIn_pos, ← hammingDist_restrictCheck_eq_degIn G x y u]
  by_contra h0
  have hzero : hammingDist (restrictCheck G x u) (restrictCheck G y u) = 0 := by omega
  have heq := (hammingDist_eq_zero_iff _ _).mp hzero
  rw [heq, hy u] at hfalse
  exact Bool.false_ne_true hfalse.symm

/-- Upper bound `|U(x)| ≤ c |F|` from `U(x) ⊆ N(F)`. -/
theorem card_unsatChecks_le {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {x y : BinVec n} (hy : TannerCode G C0 y) :
    (unsatChecks G C0 x).card ≤ c * (corruptSet x y).card :=
  le_trans (Finset.card_le_card (unsatChecks_subset_nbrs G C0 hy))
    (G.card_nbrs_le (corruptSet x y))

/-- **Unconditional Inline Minimum-Distance Lower Bound (`tannerCode_minDist_gt_alpha_n`,
repaired `[COSS24-E2]`):**
Whenever `G` is a `(c, d, α, δ)`-bipartite expander and `δ * d0 > 1`, every nonzero codeword
`z ∈ T(G, C₀)` satisfies `α * n < wt(z)` (unconditionally, even when `⌊α n⌋ = 0`). -/
theorem tannerCode_minDist_gt_alpha_n {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 1 < δ * (d0 : ℚ)) {z : BinVec n} (hz : TannerCode G.toRegBipartiteGraph C0 z)
    (hne : z ≠ 0) :
    α * (n : ℚ) < (hammingWeight z : ℚ) := by
  by_contra hle
  push Not at hle
  have hpos_wt : 0 < hammingWeight z := Nat.pos_of_ne_zero (fun h0 =>
    hne ((hammingWeight_eq_zero_iff z).mp h0))
  have hprop7 := G.card_nbrsLe_mul_ge (vecSupp z) hle (d0 - 1)
  have hd0_ge : 1 ≤ d0 := C0.hd0_pos
  have hsub : G.toRegBipartiteGraph.nbrsLe (d0 - 1) (vecSupp z) ⊆
      unsatChecks G.toRegBipartiteGraph C0 z := by
    have h0 := nbrsLe_subset_unsatChecks G.toRegBipartiteGraph C0 (x := z) (y := 0)
      (tannerCode_zero _ _)
    rwa [corruptSet_eq_vecSupp_add, add_zero] at h0
  have hempty : unsatChecks G.toRegBipartiteGraph C0 z = ∅ :=
    (unsatChecks_eq_empty_iff _ _ _).mpr hz
  rw [hempty] at hsub
  have hcard0 : (G.toRegBipartiteGraph.nbrsLe (d0 - 1) (vecSupp z)).card = 0 := by
    rw [Finset.subset_empty.mp hsub, Finset.card_empty]
  rw [hcard0, Nat.cast_zero, mul_zero] at hprop7
  have hsucc : (d0 - 1 + 1 : Nat) = d0 := Nat.sub_add_cancel hd0_ge
  rw [hsucc] at hprop7
  have hc_pos : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr G.hc
  have hwt_pos : (0 : ℚ) < ((vecSupp z).card : ℚ) := Nat.cast_pos.mpr hpos_wt
  have hprod_pos : (0 : ℚ) < (δ * (d0 : ℚ) - 1) * (c : ℚ) * ((vecSupp z).card : ℚ) :=
    mul_pos (mul_pos (sub_pos.mpr hδd0) hc_pos) hwt_pos
  linarith

/-- Corollary of `tannerCode_minDist_gt_alpha_n`: any two codewords in `T(G, C₀)` at Hamming
distance `≤ α n` are equal. -/
theorem tannerCode_eq_of_dist_le_alpha {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 1 < δ * (d0 : ℚ)) {x y : BinVec n}
    (hx : TannerCode G.toRegBipartiteGraph C0 x) (hy : TannerCode G.toRegBipartiteGraph C0 y)
    (hdist : (hammingDist x y : ℚ) ≤ α * (n : ℚ)) :
    x = y := by
  by_contra hne
  have hz_mem : TannerCode G.toRegBipartiteGraph C0 (x + y) := tannerCode_add _ _ hx hy
  have hz_ne : x + y ≠ 0 := by
    intro h0
    apply hne
    funext i
    exact (zmod2_add_eq_zero_iff (x i) (y i)).mp (congrFun h0 i)
  have hgt := tannerCode_minDist_gt_alpha_n G C0 hδd0 hz_mem hz_ne
  rw [← hammingDist_eq_hammingWeight_add] at hgt
  linarith

/-- Lower bound on `|U(x)|` via `Proposition 7` when `|F| ≤ α n` and `d0 ≥ 2`. -/
theorem card_unsatChecks_ge {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hd0_ge : 2 ≤ d0) {x y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y)
    (hF : ((corruptSet x y).card : ℚ) ≤ α * (n : ℚ)) :
    ((δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ)) * (c : ℚ) * ((corruptSet x y).card : ℚ) ≤
      ((unsatChecks G.toRegBipartiteGraph C0 x).card : ℚ) := by
  have ht_pos : 0 < d0 - 1 := by omega
  have hprop := G.card_nbrs_le_t_ge (corruptSet x y) hF ht_pos
  have hsucc : (d0 - 1 + 1 : Nat) = d0 := by omega
  rw [hsucc] at hprop
  have hsub := nbrsLe_subset_unsatChecks G.toRegBipartiteGraph C0 (x := x) hy
  exact le_trans hprop (Nat.cast_le.mpr (Finset.card_le_card hsub))

end TannerCode

/-! ## Section 3: Computable Inner Decoding, Single-Vote Buckets, & Active-`U` Differential `EasyFlip` -/

section ActiveEasyFlip

/-- Computable enumeration of all `2^k` binary vectors `BinVec k`. -/
def allBinVecs : (k : Nat) → List (BinVec k)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 =>
      (allBinVecs k).map (fun v => Fin.cons 0 v) ++
        (allBinVecs k).map (fun v => Fin.cons 1 v)

/-- Every binary vector `v : BinVec k` occurs in `allBinVecs k`. -/
theorem mem_allBinVecs : ∀ {k : Nat} (v : BinVec k), v ∈ allBinVecs k
  | 0, v => by
      simp only [allBinVecs, List.mem_singleton]
      funext i
      exact Fin.elim0 i
  | k + 1, v => by
      simp only [allBinVecs, List.mem_append, List.mem_map]
      have htail : Fin.tail v ∈ allBinVecs k := mem_allBinVecs (Fin.tail v)
      rcases zmod2_eq_zero_or_one (v 0) with h0 | h1
      · left
        refine ⟨Fin.tail v, htail, ?_⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [h0]
        · intro j; simp [Fin.tail]
      · right
        refine ⟨Fin.tail v, htail, ?_⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [h1]
        · intro j; simp [Fin.tail]

/-- Computable bounded-distance inner decoder `Decode_r(v)` returning a codeword `ω ∈ C₀` with
`d_H(ω, v) ≤ r` if one exists, and `none` otherwise. -/
def innerDecode {d d0 : Nat} (C0 : LinearInnerCode d d0) (r : Nat) (v : BinVec d) :
    Option (BinVec d) :=
  (allBinVecs d).find? (fun w => C0.mem w && decide (hammingDist w v ≤ r))

/-- Soundness of `innerDecode`: any returned `some w` lies in `C₀` within Hamming distance `r`. -/
theorem innerDecode_spec {d d0 : Nat} (C0 : LinearInnerCode d d0) (r : Nat)
    {v w : BinVec d} (h : innerDecode C0 r v = some w) :
    C0.mem w = true ∧ hammingDist w v ≤ r := by
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact hp

/-- Exact uniqueness and completeness of `innerDecode` whenever `2 * r < d0`: if `y ∈ C₀` and
`d_H(y, v) ≤ r`, then `innerDecode C0 r v = some y`. -/
theorem innerDecode_eq_some_of_dist_le {d d0 : Nat} (C0 : LinearInnerCode d d0) {r : Nat}
    (hr : 2 * r < d0) {v y : BinVec d} (hy : C0.mem y = true) (hdist : hammingDist y v ≤ r) :
    innerDecode C0 r v = some y := by
  have hex : ∃ w, innerDecode C0 r v = some w := by
    unfold innerDecode
    cases hf : (allBinVecs d).find? (fun w => C0.mem w && decide (hammingDist w v ≤ r)) with
    | some w => exact ⟨w, rfl⟩
    | none =>
        exfalso
        have hfalse := List.find?_eq_none.mp hf y (mem_allBinVecs y)
        simp [hy, hdist] at hfalse
  rcases hex with ⟨w, hw⟩
  rcases innerDecode_spec C0 r hw with ⟨hwC, hwD⟩
  have heq : w = y := by
    by_contra hne
    have hmin := C0.dist_ge_of_ne hwC hy hne
    have htri := hammingDist_triangle w v y
    rw [hammingDist_comm v y] at htri
    omega
  rw [hw, heq]

/-- If `v ∈ C₀` and `2 * r < d0`, then `innerDecode C0 r v = some v`. -/
theorem innerDecode_of_mem {d d0 : Nat} (C0 : LinearInnerCode d d0) {r : Nat}
    (hr : 2 * r < d0) {v : BinVec d} (hv : C0.mem v = true) :
    innerDecode C0 r v = some v :=
  innerDecode_eq_some_of_dist_le C0 hr hv (by rw [hammingDist_self]; exact Nat.zero_le r)

/-- Single-vote flip emission from constraint `u ∈ R`: runs `innerDecode C0 t (x_{N(u)})`; if it
finds `ω` with `1 ≤ d_H(ω, x_{N(u)}) ≤ t`, votes for the smallest port `j : Fin d` where
`ω j ≠ x_{N(u), j}` (returning `some (G.checkNbr u j)`), and returns `none` otherwise. -/
def checkFlipVote {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x : BinVec n) (u : Fin m) : Option (Fin n) :=
  match innerDecode C0 t (restrictCheck G x u) with
  | none => none
  | some w =>
      match (List.finRange d).find? (fun j => decide (w j ≠ x (G.checkNbr u j))) with
      | none => none
      | some j => some (G.checkNbr u j)

/-- A satisfied check (`x_{N(u)} ∈ C₀`) sends NO flip vote whenever `2 * t < d0`. -/
theorem checkFlipVote_eq_none_of_sat {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {t : Nat} (ht : 2 * t < d0) (x : BinVec n) (u : Fin m)
    (hsat : C0.mem (restrictCheck G x u) = true) :
    checkFlipVote G C0 t x u = none := by
  unfold checkFlipVote
  rw [innerDecode_of_mem C0 ht hsat]
  dsimp only
  have hnone :
      (List.finRange d).find? (fun j => decide (restrictCheck G x u j ≠ x (G.checkNbr u j))) =
        none := by
    rw [List.find?_eq_none]
    intro j _
    simp [restrictCheck]
  rw [hnone]

/-- Characterization of when `checkFlipVote G C0 t x u = some v`: `innerDecode` returns some `w`
with `1 ≤ d_H(w, x_{N(u)}) ≤ t` and `v = G.checkNbr u j` with `w j ≠ x v`. -/
theorem checkFlipVote_eq_some_iff {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x : BinVec n) (u : Fin m) (v : Fin n) :
    checkFlipVote G C0 t x u = some v →
      ∃ (w : BinVec d) (j : Fin d),
        innerDecode C0 t (restrictCheck G x u) = some w ∧
        C0.mem w = true ∧
        1 ≤ hammingDist w (restrictCheck G x u) ∧
        hammingDist w (restrictCheck G x u) ≤ t ∧
        G.checkNbr u j = v ∧
        w j ≠ x v := by
  intro hv
  unfold checkFlipVote at hv
  cases hd : innerDecode C0 t (restrictCheck G x u) with
  | none => rw [hd] at hv; cases hv
  | some w =>
      rw [hd] at hv
      dsimp only at hv
      cases hj : (List.finRange d).find? (fun j => decide (w j ≠ x (G.checkNbr u j))) with
      | none => rw [hj] at hv; cases hv
      | some j =>
          rw [hj] at hv
          dsimp only at hv
          injection hv with hv'
          have hspec := innerDecode_spec C0 t hd
          have hne : w j ≠ x (G.checkNbr u j) := by
            have := List.find?_some hj
            simpa using this
          have hpos : 1 ≤ hammingDist w (restrictCheck G x u) := by
            unfold hammingDist corruptSet
            exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩⟩
          exact ⟨w, j, rfl, hspec.1, hpos, hspec.2, hv', hv' ▸ hne⟩

/-- Conversely, whenever `innerDecode C0 t (x_{N(u)}) = some w` with `w ≠ x_{N(u)}`, `checkFlipVote`
returns `some v` for some neighbor `v ∈ N(u)`. -/
theorem checkFlipVote_isSome_of_innerDecode_ne {n m c d d0 : Nat}
    (G : RegBipartiteGraph n m c d) (C0 : LinearInnerCode d d0) (t : Nat)
    (x : BinVec n) (u : Fin m) {w : BinVec d}
    (hd : innerDecode C0 t (restrictCheck G x u) = some w)
    (hne : w ≠ restrictCheck G x u) :
    ∃ v : Fin n, checkFlipVote G C0 t x u = some v := by
  unfold checkFlipVote
  rw [hd]
  dsimp only
  have hex : ∃ j : Fin d, w j ≠ x (G.checkNbr u j) := by
    by_contra hall
    push Not at hall
    apply hne
    funext j
    exact hall j
  rcases hex with ⟨j₀, hj₀⟩
  cases hf : (List.finRange d).find? (fun j => decide (w j ≠ x (G.checkNbr u j))) with
  | none =>
      exfalso
      have hfalse := List.find?_eq_none.mp hf j₀ (List.mem_finRange j₀)
      simp [hj₀] at hfalse
  | some j =>
      exact ⟨G.checkNbr u j, rfl⟩

/-- Differential active-`U` decoder state `(x, U)` tracking the current word `x` together with the
exact set `U ⊆ R` of unsatisfied constraints. -/
abbrev DecodeState (n m : Nat) : Type := BinVec n × Finset (Fin m)

/-- Invariant asserting that a differential state `(x, U)` stores the exact unsatisfied-check set
`U = unsatChecks G C0 x`. -/
def ValidState {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (st : DecodeState n m) : Prop :=
  st.2 = unsatChecks G C0 st.1

/-- Construct the initial valid differential state `(x, unsatChecks G C0 x)`. -/
def initDecodeState {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (x : BinVec n) : DecodeState n m :=
  (x, unsatChecks G C0 x)

/-- `initDecodeState` satisfies `ValidState`. -/
theorem initDecodeState_valid {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (x : BinVec n) :
    ValidState G C0 (initDecodeState G C0 x) :=
  rfl

/-- Sparse set of variables touched by at least one flip vote emitted from active set `U`. -/
def touchedVars {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x : BinVec n) (U : Finset (Fin m)) :
    Finset (Fin n) :=
  U.biUnion (fun u => match checkFlipVote G C0 t x u with | some v => {v} | none => ∅)

/-- `|touchedVars| ≤ |U|` since each check sends at most one vote. -/
theorem card_touchedVars_le {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x : BinVec n) (U : Finset (Fin m)) :
    (touchedVars G C0 t x U).card ≤ U.card := by
  unfold touchedVars
  calc
    (U.biUnion (fun u =>
        match checkFlipVote G C0 t x u with | some v => ({v} : Finset (Fin n)) | none => ∅)).card
      ≤ ∑ u ∈ U, (match checkFlipVote G C0 t x u with
          | some v => ({v} : Finset (Fin n)) | none => ∅).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ U, 1 := by
        refine Finset.sum_le_sum fun u _ => ?_
        cases checkFlipVote G C0 t x u <;> simp
    _ = U.card := by simp

/-- Active-`U` vote tally `τ_v` counting flip votes sent to `v` from checks `u ∈ U`. -/
def activeVoteCount {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x : BinVec n) (U : Finset (Fin m)) (v : Fin n) : Nat :=
  (U.filter (fun u => checkFlipVote G C0 t x u = some v)).card

/-- Full-scan vote tally counting flip votes sent to `v` across all checks `u ∈ R`. -/
def fullVoteCount {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x : BinVec n) (v : Fin n) : Nat :=
  (Finset.univ.filter (fun u => checkFlipVote G C0 t x u = some v)).card

/-- Active-`U` and full-scan vote counts agree identically whenever `U = unsatChecks G C0 x`
and `2 * t < d0`. -/
theorem activeVoteCount_eq_full {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {t : Nat} (ht : 2 * t < d0) (x : BinVec n)
    (v : Fin n) :
    activeVoteCount G C0 t x (unsatChecks G C0 x) v = fullVoteCount G C0 t x v := by
  unfold activeVoteCount fullVoteCount
  congr 1
  ext u
  simp only [unsatChecks, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro hv
    refine ⟨?_, hv⟩
    cases hc : C0.mem (restrictCheck G x u)
    · rfl
    · exfalso
      have hnone := checkFlipVote_eq_none_of_sat G C0 ht x u hc
      rw [hnone] at hv
      cases hv

/-- Every variable receives at most `c` flip votes (`τ_v ≤ c`). -/
theorem fullVoteCount_le_c {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x : BinVec n) (v : Fin n) :
    fullVoteCount G C0 t x v ≤ c := by
  have hsub :
      Finset.univ.filter (fun u : Fin m => checkFlipVote G C0 t x u = some v) ⊆ G.varNbrs v := by
    intro u hu
    have hv := (Finset.mem_filter.mp hu).2
    obtain ⟨_, j, _, _, _, _, hj, _⟩ := checkFlipVote_eq_some_iff G C0 t x u v hv
    obtain ⟨i, hi⟩ := (G.adj_iff v u).mp ⟨j, hj⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  calc
    fullVoteCount G C0 t x v ≤ (G.varNbrs v).card := Finset.card_le_card hsub
    _ = c := G.card_varNbrs v

/-- Active-`U` bucket `S_m = {v ∈ touchedVars : τ_v = m}` (`m ≥ 1`). -/
def activeFlipBucket {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x : BinVec n) (U : Finset (Fin m)) (mVal : Nat) :
    Finset (Fin n) :=
  (touchedVars G C0 t x U).filter (fun v => activeVoteCount G C0 t x U v = mVal)

/-- Full-scan bucket `S_m = {v ∈ L : τ_v = m}`. -/
def fullFlipBucket {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x : BinVec n) (mVal : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun v => fullVoteCount G C0 t x v = mVal)

/-- Membership in `touchedVars` iff `activeVoteCount ≥ 1`. -/
theorem mem_touchedVars_iff {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x : BinVec n) (U : Finset (Fin m)) (v : Fin n) :
    v ∈ touchedVars G C0 t x U ↔ 1 ≤ activeVoteCount G C0 t x U v := by
  unfold touchedVars activeVoteCount
  rw [Finset.mem_biUnion, Finset.one_le_card]
  constructor
  · rintro ⟨u, hu, hv⟩
    cases hcv : checkFlipVote G C0 t x u with
    | none => simp [hcv] at hv
    | some v' =>
        simp only [hcv, Finset.mem_singleton] at hv
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, hv ▸ hcv⟩⟩
  · rintro ⟨u, hu⟩
    rcases Finset.mem_filter.mp hu with ⟨huU, hcv⟩
    exact ⟨u, huU, by simp [hcv]⟩

/-- Active-`U` flip bucket coincides bit-for-bit with full-scan flip bucket for every `mVal ≥ 1`
when `U = unsatChecks G C0 x` and `2 * t < d0`. -/
theorem activeFlipBucket_eq_full {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {t : Nat} (ht : 2 * t < d0) (x : BinVec n)
    {mVal : Nat} (hm : 1 ≤ mVal) :
    activeFlipBucket G C0 t x (unsatChecks G C0 x) mVal = fullFlipBucket G C0 t x mVal := by
  ext v
  unfold activeFlipBucket fullFlipBucket
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_touchedVars_iff,
    activeVoteCount_eq_full G C0 ht]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨h ▸ hm, h⟩

/-- Incremental update of the unsatisfied-check set after flipping variable subset `S`:
re-checks ONLY dirty neighbors `u ∈ N(S)`. -/
def updateUnsatChecks {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (x : BinVec n) (U : Finset (Fin m)) (S : Finset (Fin n)) :
    Finset (Fin m) :=
  let x' := flipBits x S
  let dirty := G.nbrs S
  (U \ dirty) ∪ (dirty.filter (fun u => C0.mem (restrictCheck G x' u) = false))

/-- Exact correctness of incremental `updateUnsatChecks`: preserves `ValidState`! -/
theorem updateUnsatChecks_eq_unsatChecks {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (x : BinVec n) (S : Finset (Fin n)) :
    updateUnsatChecks G C0 x (unsatChecks G C0 x) S = unsatChecks G C0 (flipBits x S) := by
  ext u
  unfold updateUnsatChecks unsatChecks
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hu : u ∈ G.nbrs S
  · simp [hu]
  · simp only [hu, not_false_eq_true, and_true, false_and, or_false]
    have hEq : restrictCheck G (flipBits x S) u = restrictCheck G x u := by
      funext j
      unfold restrictCheck flipBits
      have hnot : G.checkNbr u j ∉ S := fun hmem =>
        hu ((G.mem_nbrs_iff S u).mpr ⟨j, hmem⟩)
      simp [hnot]
    rw [hEq]

/-- **`Algorithm 2` (`easyFlipActive` — Active-`U` Differential `EasyFlip`):**
Given differential state `(x, U)` and bucket index `mVal`, inspects only `u ∈ U`, extracts `S_m`,
flips `S_m`, and updates `U` incrementally on `N(S_m)`, returning `(x', U')`. -/
def easyFlipActive {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (st : DecodeState n m) (mVal : Nat) :
    DecodeState n m :=
  let S := activeFlipBucket G C0 t st.1 st.2 mVal
  (flipBits st.1 S, updateUnsatChecks G C0 st.1 st.2 S)

/-- Full-scan `EasyFlip` (`Algorithm 2`) returning the updated vector `x'`. -/
def easyFlipFull {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x : BinVec n) (mVal : Nat) : BinVec n :=
  flipBits x (fullFlipBucket G C0 t x mVal)

/-- Active-`U` `easyFlipActive` agrees bit-for-bit with full-scan `easyFlipFull` on valid states
whenever `1 ≤ mVal` and `2 * t < d0`. -/
theorem easyFlipActive_fst_eq_full {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {t : Nat} (ht : 2 * t < d0)
    {st : DecodeState n m} (hst : ValidState G C0 st) {mVal : Nat} (hm : 1 ≤ mVal) :
    (easyFlipActive G C0 t st mVal).1 = easyFlipFull G C0 t st.1 mVal := by
  unfold easyFlipActive easyFlipFull
  rw [hst, activeFlipBucket_eq_full G C0 ht st.1 hm]

/-- Active-`U` `easyFlipActive` preserves `ValidState`. -/
theorem easyFlipActive_valid {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat)
    {st : DecodeState n m} (hst : ValidState G C0 st) (mVal : Nat) :
    ValidState G C0 (easyFlipActive G C0 t st mVal) := by
  unfold ValidState easyFlipActive
  dsimp only
  rw [hst]
  exact updateUnsatChecks_eq_unsatChecks G C0 st.1 _

/-- Explicit differential operation count of one `easyFlipActive` call:
`|U|` local decodes + `|touchedVars|` sparse bucket scans + `|S_m|` bit flips +
`|N(S_m)|` dirty-check re-evaluations. -/
def easyFlipStepOps {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (st : DecodeState n m) (mVal : Nat) : Nat :=
  let S := activeFlipBucket G C0 t st.1 st.2 mVal
  st.2.card + (touchedVars G C0 t st.1 st.2).card + S.card + (G.nbrs S).card

/-- Differential operation bound: `easyFlipStepOps ≤ (3 + c) * |U|`. -/
theorem easyFlipStepOps_le {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (st : DecodeState n m) (mVal : Nat) :
    easyFlipStepOps G C0 t st mVal ≤ (3 + c) * st.2.card := by
  unfold easyFlipStepOps
  dsimp only
  set S := activeFlipBucket G C0 t st.1 st.2 mVal
  have h1 : (touchedVars G C0 t st.1 st.2).card ≤ st.2.card :=
    card_touchedVars_le G C0 t st.1 st.2
  have h2 : S.card ≤ (touchedVars G C0 t st.1 st.2).card := Finset.card_filter_le _ _
  have h3 : (G.nbrs S).card ≤ c * S.card := G.card_nbrs_le S
  have h4 : c * S.card ≤ c * st.2.card := Nat.mul_le_mul_left c (le_trans h2 h1)
  have h5 : (3 + c) * st.2.card = 3 * st.2.card + c * st.2.card := Nat.add_mul 3 c st.2.card
  omega

/-- Zero-error base case (`[COSS24-E1]`): on a valid codeword state `x ∈ T(G, C₀)`, `easyFlipActive`
is the identity and executes `0` operations. -/
theorem easyFlipActive_of_codeword {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) {st : DecodeState n m}
    (hst : ValidState G C0 st) (hx : TannerCode G C0 st.1) (mVal : Nat) :
    easyFlipActive G C0 t st mVal = st ∧ easyFlipStepOps G C0 t st mVal = 0 := by
  have hU : st.2 = ∅ := hst.trans ((unsatChecks_eq_empty_iff G C0 st.1).mpr hx)
  have hS : activeFlipBucket G C0 t st.1 st.2 mVal = ∅ := by
    simp [activeFlipBucket, touchedVars, hU]
  have hN : G.nbrs ∅ = ∅ := by
    simp [RegBipartiteGraph.nbrs, PNP.BMRS02BipartiteExpanderStorageCore.nbrs]
  constructor
  · unfold easyFlipActive
    dsimp only
    rw [hS, flipBits_empty]
    refine Prod.ext rfl ?_
    unfold updateUnsatChecks
    dsimp only
    rw [hU, hN]
    simp
  · unfold easyFlipStepOps
    dsimp only
    rw [hS, hU, hN]
    simp [touchedVars]

end ActiveEasyFlip

/-! ## Section 4: Explicit Parameters (`δ d0 > 3`), Cleared-Denominator `Claims 15–17`, & `Lemmas 13–14` -/

section EasyFlipAnalysis

/-- Threshold `t = ⌊1 / δ⌋` (`COSS '24` Section 3). -/
def cossT (δ : ℚ) : Nat := Nat.floor (1 / δ)

/-- Explicit positive slack `ε₀ = min(1/2, (t + 1) - 1/δ)` satisfying `⌊1/δ + ε₀⌋ = t` and
`d0 > 3/δ - 1 + 2 ε₀` whenever `δ d0 > 3`. -/
def cossEps0 (δ : ℚ) : ℚ :=
  min (1 / 2) (((cossT δ + 1 : Nat) : ℚ) - 1 / δ)

/-- Explicit parameter `ε₁ = ε₀ δ² / 200 < ε₀ δ² / 100`. -/
def cossEps1 (δ : ℚ) : ℚ :=
  cossEps0 δ * δ ^ 2 / 200

/-- Explicit parameter `ε₂ = (ε₁ / (c + 1)) * ((δ (t + 1) - 1) / t)`. -/
def cossEps2 (c : Nat) (δ : ℚ) : ℚ :=
  (cossEps1 δ / ((c + 1 : Nat) : ℚ)) *
    ((δ * ((cossT δ + 1 : Nat) : ℚ) - 1) / (cossT δ : ℚ))

/-- Explicit per-step contraction parameter `ε₃ = ε₂ * (2 (1 - ε₁) (1/2 + ε₀ δ² / 2) - 1)`. -/
def cossEps3 (c : Nat) (δ : ℚ) : ℚ :=
  cossEps2 c δ * (2 * (1 - cossEps1 δ) * (1 / 2 + cossEps0 δ * δ ^ 2 / 2) - 1)

/-- Explicit unsatisfied-check contraction target `ε₄ = ((δ d0 - 1) / (d0 - 1)) * (1 - ε₃)`. -/
def cossEps4 (c d0 : Nat) (δ : ℚ) : ℚ :=
  ((δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ)) * (1 - cossEps3 c δ)

/-- Deterministic decoding radius `γ = 2 α / (d0 (1 + c δ / 2))` (`Theorem 3` / `Theorem 9`). -/
def cossGamma (c d0 : Nat) (α δ : ℚ) : ℚ :=
  2 * α / ((d0 : ℚ) * (1 + (c : ℚ) * δ / 2))

/-- Basic bounds on `t = ⌊1 / δ⌋`: `1 ≤ t`, `δ * t ≤ 1`, `1 < δ * (t + 1)`. -/
theorem cossT_bounds {δ : ℚ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    1 ≤ cossT δ ∧ δ * (cossT δ : ℚ) ≤ 1 ∧ 1 < δ * ((cossT δ + 1 : Nat) : ℚ) := by
  have hinv_ge : (1 : ℚ) ≤ 1 / δ := (one_le_div hδ_pos).mpr hδ_le
  have hinv_nonneg : (0 : ℚ) ≤ 1 / δ := by positivity
  have h1 : 1 ≤ cossT δ := Nat.le_floor hinv_ge
  have hfl : (cossT δ : ℚ) ≤ 1 / δ := Nat.floor_le hinv_nonneg
  have hlt : 1 / δ < ((cossT δ + 1 : Nat) : ℚ) := by
    unfold cossT
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / δ)
  refine ⟨h1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hfl (le_of_lt hδ_pos)
    rwa [mul_one_div_cancel (ne_of_gt hδ_pos)] at this
  · have := mul_lt_mul_of_pos_left hlt hδ_pos
    rwa [mul_one_div_cancel (ne_of_gt hδ_pos)] at this

/-- When `δ d0 > 3` and `0 < δ ≤ 1`, we have `3 * t < d0`, `2 * t < d0`, `4 ≤ d0`,
and `t + 1 ≤ d0 - t`. -/
theorem cossT_lt_d0 {d0 : Nat} {δ : ℚ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hδd0 : 3 < δ * (d0 : ℚ)) :
    3 * cossT δ < d0 ∧ 2 * cossT δ < d0 ∧ 4 ≤ d0 ∧ cossT δ + 1 ≤ d0 - cossT δ := by
  rcases cossT_bounds hδ_pos hδ_le with ⟨ht1, hδt, _⟩
  have h3t : (3 * cossT δ : ℚ) < (d0 : ℚ) := by
    have hmul : (3 : ℚ) * (cossT δ : ℚ) < δ * (d0 : ℚ) * (cossT δ : ℚ) :=
      mul_lt_mul_of_pos_right hδd0 (Nat.cast_pos.mpr ht1)
    have hle : δ * (d0 : ℚ) * (cossT δ : ℚ) ≤ (d0 : ℚ) := by
      have : δ * (d0 : ℚ) * (cossT δ : ℚ) = (δ * (cossT δ : ℚ)) * (d0 : ℚ) := by ring
      rw [this]
      exact mul_le_of_le_one_left (Nat.cast_nonneg d0) hδt
    linarith
  have h3t_nat : 3 * cossT δ < d0 := by exact_mod_cast h3t
  refine ⟨h3t_nat, by omega, by omega, by omega⟩

/-- Bounds on `ε₀`: `0 < ε₀ ≤ 1/2` and `1/δ + ε₀ ≤ t + 1`. -/
theorem cossEps0_bounds {δ : ℚ} (_hδ_pos : 0 < δ) (_hδ_le : δ ≤ 1) :
    0 < cossEps0 δ ∧ cossEps0 δ ≤ 1 / 2 ∧
      1 / δ + cossEps0 δ ≤ ((cossT δ + 1 : Nat) : ℚ) := by
  have hlt : 1 / δ < ((cossT δ + 1 : Nat) : ℚ) := by
    unfold cossT
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / δ)
  unfold cossEps0
  refine ⟨lt_min (by norm_num) (sub_pos.mpr hlt), min_le_left _ _, ?_⟩
  have hm := min_le_right (1 / 2 : ℚ) (((cossT δ + 1 : Nat) : ℚ) - 1 / δ)
  linarith

/-- Positivity and upper bounds for `ε₁, ε₂, ε₃, ε₄`. -/
theorem coss_params_bounds {c d0 : Nat} {δ : ℚ}
    (hc : 0 < c) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hδd0 : 3 < δ * (d0 : ℚ)) :
    (0 < cossEps1 δ ∧ cossEps1 δ ≤ 1 / 400) ∧
    (0 < cossEps2 c δ ∧ cossEps2 c δ < 1) ∧
    (0 < cossEps3 c δ ∧ cossEps3 c δ < 1) ∧
    (0 < cossEps4 c d0 δ ∧ cossEps4 c d0 δ < 1) := by
  rcases cossT_bounds hδ_pos hδ_le with ⟨ht1, hδt, hδt1⟩
  rcases cossT_lt_d0 hδ_pos hδ_le hδd0 with ⟨_, _, hd0_4, _⟩
  rcases cossEps0_bounds hδ_pos hδ_le with ⟨he0_pos, he0_le, _⟩
  have hδ2_pos : 0 < δ ^ 2 := by positivity
  have hδ2_le : δ ^ 2 ≤ 1 := by nlinarith
  have he1_pos : 0 < cossEps1 δ := by unfold cossEps1; positivity
  have he1_le : cossEps1 δ ≤ 1 / 400 := by
    unfold cossEps1
    have : cossEps0 δ * δ ^ 2 ≤ 1 / 2 := by nlinarith
    linarith
  have hfrac_pos : 0 < (δ * ((cossT δ + 1 : Nat) : ℚ) - 1) / (cossT δ : ℚ) :=
    div_pos (sub_pos.mpr hδt1) (Nat.cast_pos.mpr ht1)
  have hfrac_le : (δ * ((cossT δ + 1 : Nat) : ℚ) - 1) / (cossT δ : ℚ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr ht1)]
    push_cast
    have ht1q : (1 : ℚ) ≤ (cossT δ : ℚ) := Nat.one_le_cast.mpr ht1
    nlinarith
  have hc1_pos : (0 : ℚ) < ((c + 1 : Nat) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos c)
  have hc1_ge : (2 : ℚ) ≤ ((c + 1 : Nat) : ℚ) := by
    exact_mod_cast (show 2 ≤ c + 1 by omega)
  have he2_pos : 0 < cossEps2 c δ := by
    unfold cossEps2
    exact mul_pos (div_pos he1_pos hc1_pos) hfrac_pos
  have he2_lt : cossEps2 c δ < 1 := by
    unfold cossEps2
    have h1 : cossEps1 δ / ((c + 1 : Nat) : ℚ) ≤ 1 / 800 := by
      rw [div_le_iff₀ hc1_pos]
      nlinarith
    nlinarith
  have hgain_pos : 0 < 2 * (1 - cossEps1 δ) * (1 / 2 + cossEps0 δ * δ ^ 2 / 2) - 1 := by
    have hrewrite :
        2 * (1 - cossEps1 δ) * (1 / 2 + cossEps0 δ * δ ^ 2 / 2) - 1 =
          cossEps0 δ * δ ^ 2 * (1 - 1 / 200 - cossEps0 δ * δ ^ 2 / 200) := by
      unfold cossEps1; ring
    rw [hrewrite]
    have h1 : cossEps0 δ * δ ^ 2 ≤ 1 / 2 := by nlinarith
    have h2 : 0 < 1 - 1 / 200 - cossEps0 δ * δ ^ 2 / 200 := by linarith
    exact mul_pos (mul_pos he0_pos hδ2_pos) h2
  have hgain_lt : 2 * (1 - cossEps1 δ) * (1 / 2 + cossEps0 δ * δ ^ 2 / 2) - 1 < 1 := by
    have h1 : cossEps0 δ * δ ^ 2 ≤ 1 / 2 := by nlinarith
    nlinarith
  have he3_pos : 0 < cossEps3 c δ := by
    unfold cossEps3
    exact mul_pos he2_pos hgain_pos
  have he3_lt : cossEps3 c δ < 1 := by
    unfold cossEps3
    nlinarith
  have hd01_pos : (0 : ℚ) < ((d0 - 1 : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hrat_pos : 0 < (δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ) :=
    div_pos (by linarith) hd01_pos
  have hrat_le : (δ * (d0 : ℚ) - 1) / ((d0 - 1 : Nat) : ℚ) ≤ 1 := by
    rw [div_le_one hd01_pos]
    have hcast : ((d0 - 1 : Nat) : ℚ) = (d0 : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    nlinarith
  have he4_pos : 0 < cossEps4 c d0 δ := by
    unfold cossEps4
    exact mul_pos hrat_pos (sub_pos.mpr he3_lt)
  have he4_lt : cossEps4 c d0 δ < 1 := by
    unfold cossEps4
    nlinarith
  exact ⟨⟨he1_pos, he1_le⟩, ⟨he2_pos, he2_lt⟩, ⟨he3_pos, he3_lt⟩, ⟨he4_pos, he4_lt⟩⟩

/-- Key radius inequalities for `γ = 2 α / (d0 (1 + c δ / 2))`:
`0 < γ < α`, `((d0 - 1) / (δ d0 - 1)) * γ < (d0 / 2) * γ ≤ α / (1 + c / (d0 - t))`, and
`γ ≤ α / (1 + c / (d0 - t))`. -/
theorem cossGamma_bounds {c d0 : Nat} {α δ : ℚ}
    (hc : 0 < c) (hα_pos : 0 < α) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hδd0 : 3 < δ * (d0 : ℚ)) :
    0 < cossGamma c d0 α δ ∧
    cossGamma c d0 α δ < α ∧
    ((d0 - 1 : Nat) : ℚ) / (δ * (d0 : ℚ) - 1) * cossGamma c d0 α δ ≤
      α / (1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ)) ∧
    cossGamma c d0 α δ ≤ α / (1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ)) := by
  rcases cossT_bounds hδ_pos hδ_le with ⟨ht1, hδt, _⟩
  rcases cossT_lt_d0 hδ_pos hδ_le hδd0 with ⟨h3t, _, hd0_4, _⟩
  have hc_pos : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr hc
  have hd0_pos : (0 : ℚ) < (d0 : ℚ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℚ) < (d0 : ℚ) * (1 + (c : ℚ) * δ / 2) := by positivity
  have hγ_pos : 0 < cossGamma c d0 α δ := by
    unfold cossGamma
    exact div_pos (by linarith) hden_pos
  have hγ_lt_α : cossGamma c d0 α δ < α := by
    unfold cossGamma
    rw [div_lt_iff₀ hden_pos]
    have hd0_ge4 : (4 : ℚ) ≤ (d0 : ℚ) := by exact_mod_cast hd0_4
    have hcd_pos : (0 : ℚ) < (c : ℚ) * δ / 2 := by positivity
    have hden_gt2 : (2 : ℚ) < (d0 : ℚ) * (1 + (c : ℚ) * δ / 2) := by nlinarith
    nlinarith
  have hd0t_pos : (0 : ℚ) < ((d0 - cossT δ : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hd0t_cast : ((d0 - cossT δ : Nat) : ℚ) = (d0 : ℚ) - (cossT δ : ℚ) := by
    rw [Nat.cast_sub (by omega)]
  have h2_le : (2 : ℚ) ≤ δ * ((d0 - cossT δ : Nat) : ℚ) := by
    rw [hd0t_cast]
    nlinarith
  have hinv_le : (1 : ℚ) / ((d0 - cossT δ : Nat) : ℚ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hd0t_pos (by norm_num)]
    linarith
  have hdenom_le : 1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ) ≤ 1 + (c : ℚ) * δ / 2 := by
    have : (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ) =
        (c : ℚ) * (1 / ((d0 - cossT δ : Nat) : ℚ)) := by ring
    rw [this]
    have hmul := mul_le_mul_of_nonneg_left hinv_le (le_of_lt hc_pos)
    linarith
  have hhalf : ((d0 : ℚ) / 2) * cossGamma c d0 α δ ≤
      α / (1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ)) := by
    have hEq : ((d0 : ℚ) / 2) * cossGamma c d0 α δ = α / (1 + (c : ℚ) * δ / 2) := by
      unfold cossGamma
      field_simp [ne_of_gt hd0_pos]
    rw [hEq]
    exact div_le_div_of_nonneg_left (le_of_lt hα_pos) (by positivity) hdenom_le
  have hrat_le_half : ((d0 - 1 : Nat) : ℚ) / (δ * (d0 : ℚ) - 1) ≤ (d0 : ℚ) / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have hcast : ((d0 - 1 : Nat) : ℚ) = (d0 : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    nlinarith
  have h1_le_half : (1 : ℚ) ≤ (d0 : ℚ) / 2 := by
    have hd0_ge4 : (4 : ℚ) ≤ (d0 : ℚ) := by exact_mod_cast hd0_4
    linarith
  refine ⟨hγ_pos, hγ_lt_α, ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right hrat_le_half (le_of_lt hγ_pos)) hhalf
  · calc
      cossGamma c d0 α δ = 1 * cossGamma c d0 α δ := (one_mul _).symm
      _ ≤ ((d0 : ℚ) / 2) * cossGamma c d0 α δ :=
          mul_le_mul_of_nonneg_right h1_le_half (le_of_lt hγ_pos)
      _ ≤ α / (1 + (c : ℚ) / ((d0 - cossT δ : Nat) : ℚ)) := hhalf

/-- Good checks `A`: constraints that emit a flip vote after decoding to the true local codeword
`y_{N(u)}`. -/
def goodChecks {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x y : BinVec n) : Finset (Fin m) :=
  Finset.univ.filter (fun u =>
    (checkFlipVote G C0 t x u).isSome &&
      decide (innerDecode C0 t (restrictCheck G x u) = some (restrictCheck G y u)))

/-- Bad checks `B`: constraints that emit a flip vote after decoding to an incorrect codeword
`ω ≠ y_{N(u)}`. -/
def badChecks {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x y : BinVec n) : Finset (Fin m) :=
  Finset.univ.filter (fun u =>
    (checkFlipVote G C0 t x u).isSome &&
      decide (innerDecode C0 t (restrictCheck G x u) ≠ some (restrictCheck G y u)))

/-- `A` and `B` are disjoint. -/
theorem goodChecks_disjoint_badChecks {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x y : BinVec n) :
    Disjoint (goodChecks G C0 t x y) (badChecks G C0 t x y) := by
  rw [Finset.disjoint_left]
  intro u huA huB
  have h1 := (Finset.mem_filter.mp huA).2
  have h2 := (Finset.mem_filter.mp huB).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  exact h2.2 h1.2

/-- `A ∪ B` is exactly the set of all checks emitting a flip vote. -/
theorem goodChecks_union_badChecks {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x y : BinVec n) :
    goodChecks G C0 t x y ∪ badChecks G C0 t x y =
      Finset.univ.filter (fun u => (checkFlipVote G C0 t x u).isSome = true) := by
  ext u
  simp only [Finset.mem_union, goodChecks, badChecks, Finset.mem_filter, Finset.mem_univ,
    true_and, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : innerDecode C0 t (restrictCheck G x u) = some (restrictCheck G y u)
  · simp [h]
  · simp [h]

/-- `Equation (3)`: `A = N_{≤ t}(F)` whenever `2 * t < d0` and `y ∈ T(G, C₀)`. -/
theorem goodChecks_eq_nbrsLe {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {t : Nat} (ht : 2 * t < d0)
    {x y : BinVec n} (hy : TannerCode G C0 y) :
    goodChecks G C0 t x y = G.nbrsLe t (corruptSet x y) := by
  ext u
  simp only [goodChecks, RegBipartiteGraph.nbrsLe, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.and_eq_true, decide_eq_true_eq, ← hammingDist_restrictCheck_eq_degIn G x y u]
  constructor
  · rintro ⟨hsome, hdec⟩
    rw [Option.isSome_iff_exists] at hsome
    rcases hsome with ⟨v, hv⟩
    obtain ⟨w, _, hd, _, hpos, hle, _, _⟩ := checkFlipVote_eq_some_iff G C0 t x u v hv
    rw [hdec, Option.some.injEq] at hd
    rw [hd, hammingDist_comm]
    exact ⟨hpos, hle⟩
  · rintro ⟨hpos, hle⟩
    have hdec : innerDecode C0 t (restrictCheck G x u) = some (restrictCheck G y u) :=
      innerDecode_eq_some_of_dist_le C0 ht (hy u) (by rw [hammingDist_comm]; exact hle)
    have hne : restrictCheck G y u ≠ restrictCheck G x u := by
      intro heq
      rw [heq, hammingDist_self] at hpos
      omega
    obtain ⟨v, hv⟩ := checkFlipVote_isSome_of_innerDecode_ne G C0 t x u hdec hne
    exact ⟨by simp [hv], hdec⟩

/-- `Equation (5)`: `B ⊆ N_{≥ d0 - t}(F)` whenever `y ∈ T(G, C₀)`. -/
theorem badChecks_subset_nbrsGe {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) {x y : BinVec n} (hy : TannerCode G C0 y) :
    badChecks G C0 t x y ⊆ G.nbrsGe (d0 - t) (corruptSet x y) := by
  intro u hu
  have hmem := (Finset.mem_filter.mp hu).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
  rcases hmem with ⟨hsome, hne_dec⟩
  rw [Option.isSome_iff_exists] at hsome
  rcases hsome with ⟨v, hv⟩
  obtain ⟨w, _, hd, hwC, _, hwDist, _, _⟩ := checkFlipVote_eq_some_iff G C0 t x u v hv
  have hw_ne : w ≠ restrictCheck G y u := fun heq => hne_dec (heq ▸ hd)
  have hmin := C0.dist_ge_of_ne hwC (hy u) hw_ne
  have htri := hammingDist_triangle w (restrictCheck G x u) (restrictCheck G y u)
  simp only [RegBipartiteGraph.nbrsGe, Finset.mem_filter, Finset.mem_univ, true_and,
    ← hammingDist_restrictCheck_eq_degIn G x y u]
  omega

/-- `Equation (15)`: `A ∪ B ⊆ U(x) ⊆ N(F)` whenever `2 * t < d0` and `y ∈ T(G, C₀)`. -/
theorem good_union_bad_subset_unsat {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {t : Nat} (ht : 2 * t < d0)
    {x y : BinVec n} :
    goodChecks G C0 t x y ∪ badChecks G C0 t x y ⊆ unsatChecks G C0 x := by
  rw [goodChecks_union_badChecks]
  intro u hu
  have hsome := (Finset.mem_filter.mp hu).2
  simp only [unsatChecks, Finset.mem_filter, Finset.mem_univ, true_and]
  cases hc : C0.mem (restrictCheck G x u)
  · rfl
  · exfalso
    have hnone := checkFlipVote_eq_none_of_sat G C0 ht x u hc
    rw [hnone] at hsome
    simp at hsome

/-- `Equation (8)`: `|A| + |B| ≤ |U(x)| ≤ c * |F|`. -/
theorem card_good_add_bad_le {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {t : Nat} (ht : 2 * t < d0)
    {x y : BinVec n} (hy : TannerCode G C0 y) :
    (goodChecks G C0 t x y).card + (badChecks G C0 t x y).card ≤
      (unsatChecks G C0 x).card ∧
    (unsatChecks G C0 x).card ≤ c * (corruptSet x y).card := by
  have h1 :
      (goodChecks G C0 t x y).card + (badChecks G C0 t x y).card =
        (goodChecks G C0 t x y ∪ badChecks G C0 t x y).card :=
    (Finset.card_union_of_disjoint (goodChecks_disjoint_badChecks G C0 t x y)).symm
  exact ⟨h1 ▸ Finset.card_le_card (good_union_bad_subset_unsat G C0 ht),
    card_unsatChecks_le G C0 hy⟩

/-- Expansion-free `Equation (6)`: `(d0 - t) * |B| ≤ c * |F|` for arbitrary `x` and `y ∈ T(G, C₀)`. -/
theorem card_badChecks_mul_le {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) {x y : BinVec n} (hy : TannerCode G C0 y) :
    (d0 - t) * (badChecks G C0 t x y).card ≤ c * (corruptSet x y).card := by
  calc
    (d0 - t) * (badChecks G C0 t x y).card
      = ∑ _u ∈ badChecks G C0 t x y, (d0 - t) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ badChecks G C0 t x y, G.degIn (corruptSet x y) u := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hge := badChecks_subset_nbrsGe G C0 t hy hu
          exact (Finset.mem_filter.mp hge).2
    _ ≤ ∑ u : Fin m, G.degIn (corruptSet x y) u :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = c * (corruptSet x y).card := G.sum_degIn_eq_c_mul_card _

/-- Every vote emitted by a good check `u ∈ A` targets a genuinely corrupted variable `v ∈ F`. -/
theorem vote_of_goodCheck_mem_corrupt {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x y : BinVec n) {u : Fin m} {v : Fin n}
    (hu : u ∈ goodChecks G C0 t x y) (hv : checkFlipVote G C0 t x u = some v) :
    v ∈ corruptSet x y := by
  have hdec : innerDecode C0 t (restrictCheck G x u) = some (restrictCheck G y u) := by
    have hm := (Finset.mem_filter.mp hu).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.2
  obtain ⟨w, j, hd, _, _, _, hj, hne⟩ := checkFlipVote_eq_some_iff G C0 t x u v hv
  rw [hdec, Option.some.injEq] at hd
  rw [← hd] at hne
  simp only [corruptSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hyj : restrictCheck G y u j = y v := by simp [restrictCheck, hj]
  rw [hyj] at hne
  exact hne.symm

/-- Helper lower bound for `Equation (7)`:
`e0 * δ * c * |F| ≤ ∑_{k=1}^d (1/δ + e0 - k) |N_k(F)|`. -/
private theorem weighted_nbrsEq_sum_lb {n m c d : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (F : Finset (Fin n))
    (hF : (F.card : ℚ) ≤ α * (n : ℚ)) {e0 : ℚ} (he0_pos : 0 < e0) :
    e0 * δ * (c : ℚ) * (F.card : ℚ) ≤
      ∑ k ∈ Finset.Icc 1 d,
        (1 / δ + e0 - (k : ℚ)) * ((G.toRegBipartiteGraph.nbrsEq k F).card : ℚ) := by
  have hsum_card :
      ∑ k ∈ Finset.Icc 1 d, ((G.toRegBipartiteGraph.nbrsEq k F).card : ℚ) =
        ((G.toRegBipartiteGraph.nbrs F).card : ℚ) := by
    exact_mod_cast G.toRegBipartiteGraph.sum_card_nbrsEq F
  have hsum_deg :
      ∑ k ∈ Finset.Icc 1 d, (k : ℚ) * ((G.toRegBipartiteGraph.nbrsEq k F).card : ℚ) =
        (c : ℚ) * (F.card : ℚ) := by
    exact_mod_cast G.toRegBipartiteGraph.sum_k_mul_card_nbrsEq F
  have hexpand :
      ∑ k ∈ Finset.Icc 1 d,
          (1 / δ + e0 - (k : ℚ)) * ((G.toRegBipartiteGraph.nbrsEq k F).card : ℚ) =
        (1 / δ + e0) * ((G.toRegBipartiteGraph.nbrs F).card : ℚ) - (c : ℚ) * (F.card : ℚ) := by
    calc
      ∑ k ∈ Finset.Icc 1 d,
          (1 / δ + e0 - (k : ℚ)) * ((G.toRegBipartiteGraph.nbrsEq k F).card : ℚ)
        = ∑ k ∈ Finset.Icc 1 d,
            ((1 / δ + e0) * ((G.toRegBipartiteGraph.nbrsEq k F).card : ℚ) -
              (k : ℚ) * ((G.toRegBipartiteGraph.nbrsEq k F).card : ℚ)) := by
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = (1 / δ + e0) * ∑ k ∈ Finset.Icc 1 d, ((G.toRegBipartiteGraph.nbrsEq k F).card : ℚ) -
            ∑ k ∈ Finset.Icc 1 d, (k : ℚ) * ((G.toRegBipartiteGraph.nbrsEq k F).card : ℚ) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (1 / δ + e0) * ((G.toRegBipartiteGraph.nbrs F).card : ℚ) - (c : ℚ) * (F.card : ℚ) := by
            rw [hsum_card, hsum_deg]
  rw [hexpand]
  have hexp := G.expands F hF
  have hpos_coef : (0 : ℚ) ≤ 1 / δ + e0 :=
    add_nonneg (div_nonneg zero_le_one (le_of_lt G.hδ_pos)) (le_of_lt he0_pos)
  have hmul := mul_le_mul_of_nonneg_left hexp hpos_coef
  have hcancel : (1 / δ + e0) * (δ * (c : ℚ) * (F.card : ℚ)) =
      (c : ℚ) * (F.card : ℚ) + e0 * δ * (c : ℚ) * (F.card : ℚ) := by
    have hδne : δ ≠ 0 := ne_of_gt G.hδ_pos
    field_simp [hδne]
  linarith

/-- Helper upper bound for `Equation (7)`: splits `∑_{k=1}^d (1/δ + e0 - k) |N_k(F)|` at `t`
and `d0 - t`. -/
private theorem weighted_nbrsEq_sum_ub {n m c d : Nat} (G : RegBipartiteGraph n m c d)
    (F : Finset (Fin n)) {δ e0 : ℚ} {t d0 : Nat}
    (ht1_le : t + 1 ≤ d0 - t) (he0_t1 : 1 / δ + e0 ≤ ((t + 1 : Nat) : ℚ)) :
    ∑ k ∈ Finset.Icc 1 d, (1 / δ + e0 - (k : ℚ)) * ((G.nbrsEq k F).card : ℚ) ≤
      (1 / δ + e0 - 1) * ((G.nbrsLe t F).card : ℚ) -
        (((d0 - t : Nat) : ℚ) - 1 / δ - e0) * ((G.nbrsGe (d0 - t) F).card : ℚ) := by
  have hterm_ub :
      ∀ k ∈ Finset.Icc 1 d,
        (1 / δ + e0 - (k : ℚ)) * ((G.nbrsEq k F).card : ℚ) ≤
          (if k ≤ t then (1 / δ + e0 - 1) * ((G.nbrsEq k F).card : ℚ) else 0) -
          (if d0 - t ≤ k then (((d0 - t : Nat) : ℚ) - 1 / δ - e0) * ((G.nbrsEq k F).card : ℚ)
           else 0) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hnn : (0 : ℚ) ≤ ((G.nbrsEq k F).card : ℚ) := Nat.cast_nonneg _
    by_cases hkt : k ≤ t
    · have hnotd : ¬(d0 - t ≤ k) := by omega
      simp only [hkt, hnotd, ↓reduceIte, sub_zero]
      have hk1q : (1 : ℚ) ≤ (k : ℚ) := Nat.one_le_cast.mpr hk1
      exact mul_le_mul_of_nonneg_right (by linarith) hnn
    · have hgt : t + 1 ≤ k := by omega
      have hgtq : ((t + 1 : Nat) : ℚ) ≤ (k : ℚ) := Nat.cast_le.mpr hgt
      by_cases hkd : d0 - t ≤ k
      · simp only [hkt, hkd, ↓reduceIte, zero_sub]
        have hkdq : ((d0 - t : Nat) : ℚ) ≤ (k : ℚ) := Nat.cast_le.mpr hkd
        have hdiff : 1 / δ + e0 - (k : ℚ) ≤ -(((d0 - t : Nat) : ℚ) - 1 / δ - e0) := by linarith
        have hm := mul_le_mul_of_nonneg_right hdiff hnn
        linarith
      · simp only [hkt, hkd, ↓reduceIte, sub_self]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hnn
  have hsum_ub := Finset.sum_le_sum hterm_ub
  rw [Finset.sum_sub_distrib] at hsum_ub
  have hpos_sum :
      (∑ k ∈ Finset.Icc 1 d,
          if k ≤ t then (1 / δ + e0 - 1) * ((G.nbrsEq k F).card : ℚ) else 0) =
        (1 / δ + e0 - 1) * ((G.nbrsLe t F).card : ℚ) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    have hEq : (Finset.Icc 1 d).filter (fun k => k ≤ t) = Finset.Icc 1 (min d t) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]; tauto
    rw [hEq]
    have hcast :
        ∑ k ∈ Finset.Icc 1 (min d t), ((G.nbrsEq k F).card : ℚ) =
          ∑ k ∈ Finset.Icc 1 t, ((G.nbrsEq k F).card : ℚ) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right d t)) fun k hk hnot => ?_
      have hgt_d : d < k := by
        simp only [Finset.mem_Icc, le_min_iff, not_and] at hk hnot
        have := hnot hk.1
        omega
      have hempty : G.nbrsEq k F = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        have hle := G.degIn_le_d F u
        have heq := (Finset.mem_filter.mp hu).2
        omega
      simp [hempty]
    rw [hcast]
    exact_mod_cast G.sum_card_nbrsEq_le F t
  have hneg_sum :
      (∑ k ∈ Finset.Icc 1 d,
          if d0 - t ≤ k then (((d0 - t : Nat) : ℚ) - 1 / δ - e0) * ((G.nbrsEq k F).card : ℚ)
          else 0) =
        (((d0 - t : Nat) : ℚ) - 1 / δ - e0) * ((G.nbrsGe (d0 - t) F).card : ℚ) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    have hd0t_pos : 1 ≤ d0 - t := by omega
    have hEq : (Finset.Icc 1 d).filter (fun k => d0 - t ≤ k) = Finset.Icc (d0 - t) d := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hEq]
    exact_mod_cast G.sum_card_nbrsEq_ge F hd0t_pos
  rw [hpos_sum, hneg_sum] at hsum_ub
  exact hsum_ub

/-- `Equation (7)` (`COSS '24` Section 3.2.1): when `δ d0 > 3` and `|F| ≤ α n`,
`|A| - |B| ≥ ε₀ * δ² * c * |F|`. -/
theorem card_good_sub_bad_ge {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 3 < δ * (d0 : ℚ)) {x y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y)
    (hF : ((corruptSet x y).card : ℚ) ≤ α * (n : ℚ)) :
    cossEps0 δ * δ ^ 2 * (c : ℚ) * ((corruptSet x y).card : ℚ) ≤
      ((goodChecks G.toRegBipartiteGraph C0 (cossT δ) x y).card : ℚ) -
        ((badChecks G.toRegBipartiteGraph C0 (cossT δ) x y).card : ℚ) := by
  set F := corruptSet x y
  set t := cossT δ
  set e0 := cossEps0 δ
  rcases cossT_bounds G.hδ_pos G.hδ_le with ⟨ht1, hδt, _⟩
  rcases cossT_lt_d0 G.hδ_pos G.hδ_le hδd0 with ⟨h3t, h2t, hd0_4, ht1_le⟩
  rcases cossEps0_bounds G.hδ_pos G.hδ_le with ⟨he0_pos, he0_le, he0_t1⟩
  have hA_eq := goodChecks_eq_nbrsLe G.toRegBipartiteGraph C0 h2t (x := x) hy
  have hB_sub := badChecks_subset_nbrsGe G.toRegBipartiteGraph C0 t (x := x) hy
  have hcomb_lb := weighted_nbrsEq_sum_lb G F hF he0_pos
  have hsum_ub := weighted_nbrsEq_sum_ub G.toRegBipartiteGraph F ht1_le he0_t1
  have he0_pos' : 0 < e0 := he0_pos
  have he0_le' : e0 ≤ 1 / 2 := he0_le
  have hδ_pos := G.hδ_pos
  have hinv_nn : (0 : ℚ) ≤ 1 / δ := div_nonneg zero_le_one (le_of_lt hδ_pos)
  have ht_le : (t : ℚ) ≤ 1 / δ := Nat.floor_le hinv_nn
  have hd0_gt : 3 * (1 / δ) < (d0 : ℚ) := by
    have h1 : 3 / δ < (d0 : ℚ) := by rw [div_lt_iff₀ hδ_pos]; linarith
    linarith [show 3 / δ = 3 * (1 / δ) by ring]
  have hinv_ge : (1 : ℚ) ≤ 1 / δ := (one_le_div hδ_pos).mpr G.hδ_le
  have hmid :
      e0 * δ * (c : ℚ) * (F.card : ℚ) ≤
        (1 / δ + e0 - 1) * ((goodChecks G.toRegBipartiteGraph C0 t x y).card : ℚ) -
          (((d0 - t : Nat) : ℚ) - 1 / δ - e0) *
            ((badChecks G.toRegBipartiteGraph C0 t x y).card : ℚ) := by
    have hcoeff_pos : (0 : ℚ) ≤ ((d0 - t : Nat) : ℚ) - 1 / δ - e0 := by
      have hd0t_cast : ((d0 - t : Nat) : ℚ) = (d0 : ℚ) - (t : ℚ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hd0t_cast]
      linarith
    have hB_le :
        ((badChecks G.toRegBipartiteGraph C0 t x y).card : ℚ) ≤
          ((G.toRegBipartiteGraph.nbrsGe (d0 - t) F).card : ℚ) :=
      Nat.cast_le.mpr (Finset.card_le_card hB_sub)
    have hmulB := mul_le_mul_of_nonneg_left hB_le hcoeff_pos
    rw [hA_eq]
    linarith
  -- Compare coefficients: (d0 - t - 1/δ - e0) ≥ (1/δ + e0 - 1) and (1/δ + e0 - 1) ≤ 1/δ
  have hcoef_cmp : 1 / δ + e0 - 1 ≤ ((d0 - t : Nat) : ℚ) - 1 / δ - e0 := by
    have hd0t_cast : ((d0 - t : Nat) : ℚ) = (d0 : ℚ) - (t : ℚ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hd0t_cast]
    linarith
  have hcoef_pos1 : (0 : ℚ) < 1 / δ + e0 - 1 := by linarith
  have hcoef_le_inv : 1 / δ + e0 - 1 ≤ 1 / δ := by linarith
  have hAB_diff_nonneg :
      (0 : ℚ) ≤ ((goodChecks G.toRegBipartiteGraph C0 t x y).card : ℚ) -
        ((badChecks G.toRegBipartiteGraph C0 t x y).card : ℚ) := by
    have h1 :
        e0 * δ * (c : ℚ) * (F.card : ℚ) ≤
          (1 / δ + e0 - 1) *
            (((goodChecks G.toRegBipartiteGraph C0 t x y).card : ℚ) -
              ((badChecks G.toRegBipartiteGraph C0 t x y).card : ℚ)) := by
      have hB_nn : (0 : ℚ) ≤ ((badChecks G.toRegBipartiteGraph C0 t x y).card : ℚ) :=
        Nat.cast_nonneg _
      nlinarith
    have h0_le : (0 : ℚ) ≤ e0 * δ * (c : ℚ) * (F.card : ℚ) := by
      have hc_nn : (0 : ℚ) ≤ (c : ℚ) := Nat.cast_nonneg _
      have hF_nn : (0 : ℚ) ≤ (F.card : ℚ) := Nat.cast_nonneg _
      positivity
    nlinarith
  have hfinal_inv :
      e0 * δ * (c : ℚ) * (F.card : ℚ) ≤
        (1 / δ) *
          (((goodChecks G.toRegBipartiteGraph C0 t x y).card : ℚ) -
            ((badChecks G.toRegBipartiteGraph C0 t x y).card : ℚ)) := by
    have hB_nn : (0 : ℚ) ≤ ((badChecks G.toRegBipartiteGraph C0 t x y).card : ℚ) :=
      Nat.cast_nonneg _
    have h1 :
        e0 * δ * (c : ℚ) * (F.card : ℚ) ≤
          (1 / δ + e0 - 1) *
            (((goodChecks G.toRegBipartiteGraph C0 t x y).card : ℚ) -
              ((badChecks G.toRegBipartiteGraph C0 t x y).card : ℚ)) := by
      nlinarith
    have h2 :
        (1 / δ + e0 - 1) *
            (((goodChecks G.toRegBipartiteGraph C0 t x y).card : ℚ) -
              ((badChecks G.toRegBipartiteGraph C0 t x y).card : ℚ)) ≤
          (1 / δ) *
            (((goodChecks G.toRegBipartiteGraph C0 t x y).card : ℚ) -
              ((badChecks G.toRegBipartiteGraph C0 t x y).card : ℚ)) :=
      mul_le_mul_of_nonneg_right hcoef_le_inv hAB_diff_nonneg
    linarith
  have hmulδ := mul_le_mul_of_nonneg_left hfinal_inv (le_of_lt G.hδ_pos)
  have hδne : δ ≠ 0 := ne_of_gt G.hδ_pos
  have hrhs : δ * ((1 / δ) *
      (((goodChecks G.toRegBipartiteGraph C0 t x y).card : ℚ) -
        ((badChecks G.toRegBipartiteGraph C0 t x y).card : ℚ))) =
      ((goodChecks G.toRegBipartiteGraph C0 t x y).card : ℚ) -
        ((badChecks G.toRegBipartiteGraph C0 t x y).card : ℚ) := by
    field_simp [hδne]
  rw [hrhs] at hmulδ
  nlinarith

/-- Number of flip votes sent from good checks `A` to variables in a subset `S ⊆ L`. -/
def goodVotesTo {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x y : BinVec n) (S : Finset (Fin n)) : Nat :=
  ((goodChecks G C0 t x y).filter
    (fun u => (match checkFlipVote G C0 t x u with | some v => decide (v ∈ S) | none => false) = true)).card

/-- Total votes from `A ∪ B` equals `∑_{m=1}^c m * |S_m|` (`Equation (9)`). -/
theorem sum_m_mul_bucket_eq {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x y : BinVec n) :
    ∑ k ∈ Finset.Icc 1 c, k * (fullFlipBucket G C0 t x k).card =
      (goodChecks G C0 t x y).card + (badChecks G C0 t x y).card := by
  have hAB :
      (goodChecks G C0 t x y).card + (badChecks G C0 t x y).card =
        (Finset.univ.filter (fun u : Fin m => (checkFlipVote G C0 t x u).isSome = true)).card := by
    rw [← Finset.card_union_of_disjoint (goodChecks_disjoint_badChecks G C0 t x y),
      goodChecks_union_badChecks]
  rw [hAB]
  have hsum_v :
      ∑ v : Fin n, fullVoteCount G C0 t x v =
        (Finset.univ.filter (fun u : Fin m => (checkFlipVote G C0 t x u).isSome = true)).card := by
    unfold fullVoteCount
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      rw [Option.isSome_iff_exists]
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h1 := (Finset.mem_filter.mp hu1).2
      have h2 := (Finset.mem_filter.mp hu2).2
      rw [h1, Option.some.injEq] at h2
      exact hne h2
  rw [← hsum_v]
  have hpart :
      ∑ v : Fin n, fullVoteCount G C0 t x v =
        ∑ k ∈ Finset.Icc 0 c, ∑ v ∈ fullFlipBucket G C0 t x k, fullVoteCount G C0 t x v := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_Icc, fullFlipBucket, Finset.mem_filter,
        Finset.mem_univ, true_and, true_iff]
      exact ⟨fullVoteCount G C0 t x v, ⟨Nat.zero_le _, fullVoteCount_le_c G C0 t x v⟩, rfl⟩
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  rw [hpart]
  have h0 :
      Finset.Icc 0 c = insert 0 (Finset.Icc 1 c) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h0, Finset.sum_insert (by simp)]
  have hzero : ∑ v ∈ fullFlipBucket G C0 t x 0, fullVoteCount G C0 t x v = 0 := by
    refine Finset.sum_eq_zero fun v hv => (Finset.mem_filter.mp hv).2
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    k * (fullFlipBucket G C0 t x k).card = ∑ _v ∈ fullFlipBucket G C0 t x k, k := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ v ∈ fullFlipBucket G C0 t x k, fullVoteCount G C0 t x v :=
      Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2.symm

/-- Partition of `|A|` across buckets `S_1, …, S_c`: `∑_{k=1}^c goodVotesTo S_k = |A|`. -/
theorem sum_goodVotesTo_buckets_eq {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x y : BinVec n) :
    ∑ k ∈ Finset.Icc 1 c, goodVotesTo G C0 t x y (fullFlipBucket G C0 t x k) =
      (goodChecks G C0 t x y).card := by
  unfold goodVotesTo
  rw [← Finset.card_biUnion]
  · congr 1
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, huA, _⟩; exact huA
    · intro huA
      have hsome : (checkFlipVote G C0 t x u).isSome = true :=
        (Bool.and_eq_true _ _ ▸ (Finset.mem_filter.mp huA).2).1
      rw [Option.isSome_iff_exists] at hsome
      rcases hsome with ⟨v, hv⟩
      have hpos : 1 ≤ fullVoteCount G C0 t x v :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hv⟩⟩
      have hle := fullVoteCount_le_c G C0 t x v
      refine ⟨fullVoteCount G C0 t x v, ⟨hpos, hle⟩, huA, ?_⟩
      simp [hv, fullFlipBucket]
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have h1 := (Finset.mem_filter.mp hu1).2
    have h2 := (Finset.mem_filter.mp hu2).2
    cases hv : checkFlipVote G C0 t x u with
    | none => simp [hv] at h1
    | some v =>
        simp only [hv, decide_eq_true_eq] at h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- `Equation (16)`: `k * |S_k| ≤ |A| + |B| ≤ c * |F|` for every `k ∈ [1, c]`. -/
theorem card_bucket_mul_le {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {t : Nat} (ht : 2 * t < d0)
    {x y : BinVec n} (hy : TannerCode G C0 y) {k : Nat} (hk : k ∈ Finset.Icc 1 c) :
    k * (fullFlipBucket G C0 t x k).card ≤ c * (corruptSet x y).card := by
  have hterm :
      k * (fullFlipBucket G C0 t x k).card ≤
        ∑ j ∈ Finset.Icc 1 c, j * (fullFlipBucket G C0 t x j).card :=
    Finset.single_le_sum (f := fun j => j * (fullFlipBucket G C0 t x j).card)
      (fun _ _ => Nat.zero_le _) hk
  rw [sum_m_mul_bucket_eq G C0 t x y] at hterm
  have hAB := card_good_add_bad_le G C0 ht (x := x) hy
  omega

/-- **`Claim 15` (Cleared-Denominator `0/0`-Free Integer Form, `[COSS24-E1]`):**
For every `k ∈ [1, c]`, `goodVotesTo G C0 t x y (S_k) ≤ k * |S_k ∩ F|`.
(When `S_k ≠ ∅`, dividing by `k * |S_k|` recovers `β_k ≤ α_k` verbatim.) -/
theorem claim15_cleared_denom {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) (x y : BinVec n) (k : Nat) :
    goodVotesTo G C0 t x y (fullFlipBucket G C0 t x k) ≤
      k * (fullFlipBucket G C0 t x k ∩ corruptSet x y).card := by
  unfold goodVotesTo
  have hsub :
      (goodChecks G C0 t x y).filter
          (fun u => (match checkFlipVote G C0 t x u with
            | some v => decide (v ∈ fullFlipBucket G C0 t x k)
            | none => false) = true) ⊆
        (fullFlipBucket G C0 t x k ∩ corruptSet x y).biUnion
          (fun v => Finset.univ.filter (fun u => checkFlipVote G C0 t x u = some v)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huA, hmatch⟩
    cases hv : checkFlipVote G C0 t x u with
    | none => simp [hv] at hmatch
    | some v =>
        simp only [hv, decide_eq_true_eq] at hmatch
        have hvF : v ∈ corruptSet x y := vote_of_goodCheck_mem_corrupt G C0 t x y huA hv
        exact Finset.mem_biUnion.mpr
          ⟨v, Finset.mem_inter.mpr ⟨hmatch, hvF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hv⟩⟩
  calc
    ((goodChecks G C0 t x y).filter _).card
      ≤ ((fullFlipBucket G C0 t x k ∩ corruptSet x y).biUnion
          (fun v => Finset.univ.filter (fun u => checkFlipVote G C0 t x u = some v))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ fullFlipBucket G C0 t x k ∩ corruptSet x y,
          (Finset.univ.filter (fun u => checkFlipVote G C0 t x u = some v)).card :=
        Finset.card_biUnion_le
    _ = ∑ _v ∈ fullFlipBucket G C0 t x k ∩ corruptSet x y, k := by
        refine Finset.sum_congr rfl fun v hv => ?_
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
    _ = k * (fullFlipBucket G C0 t x k ∩ corruptSet x y).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **`Claim 16` (Cleared-Denominator `0/0`-Free Form, `[COSS24-E1]`):**
Whenever `δ d0 > 3` and `1 ≤ |F| ≤ α n`, there exists `k ∈ [1, c]` such that:
1. `(1 - ε₁) * |A| * |S_k| ≤ (|A| + |B|) * |S_k ∩ F|`, and
2. `ε₂ * |F| ≤ |S_k|`. -/
theorem claim16_cleared_denom {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 3 < δ * (d0 : ℚ)) {x y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y)
    (hF_pos : 1 ≤ (corruptSet x y).card)
    (hF : ((corruptSet x y).card : ℚ) ≤ α * (n : ℚ)) :
    ∃ k ∈ Finset.Icc 1 c,
      (1 - cossEps1 δ) * ((goodChecks G.toRegBipartiteGraph C0 (cossT δ) x y).card : ℚ) *
          ((fullFlipBucket G.toRegBipartiteGraph C0 (cossT δ) x k).card : ℚ) ≤
        (((goodChecks G.toRegBipartiteGraph C0 (cossT δ) x y).card +
          (badChecks G.toRegBipartiteGraph C0 (cossT δ) x y).card : Nat) : ℚ) *
          ((fullFlipBucket G.toRegBipartiteGraph C0 (cossT δ) x k ∩ corruptSet x y).card : ℚ) ∧
      cossEps2 c δ * ((corruptSet x y).card : ℚ) ≤
        ((fullFlipBucket G.toRegBipartiteGraph C0 (cossT δ) x k).card : ℚ) := by
  set t := cossT δ
  set F := corruptSet x y
  set A := goodChecks G.toRegBipartiteGraph C0 t x y
  set B := badChecks G.toRegBipartiteGraph C0 t x y
  rcases cossT_bounds G.hδ_pos G.hδ_le with ⟨ht1, _, hδt1⟩
  rcases cossT_lt_d0 G.hδ_pos G.hδ_le hδd0 with ⟨_, h2t, _, _⟩
  rcases coss_params_bounds G.hc G.hδ_pos G.hδ_le hδd0 with ⟨⟨he1_pos, _⟩, ⟨he2_pos, _⟩, _, _⟩
  have hA_lb : ((δ * ((t + 1 : Nat) : ℚ) - 1) / (t : ℚ)) * (c : ℚ) * (F.card : ℚ) ≤ (A.card : ℚ) := by
    have hA_eq := goodChecks_eq_nbrsLe G.toRegBipartiteGraph C0 h2t (x := x) hy
    have hprop := G.card_nbrs_le_t_ge F hF ht1
    rwa [← hA_eq] at hprop
  have hA_pos : (0 : ℚ) < (A.card : ℚ) := by
    have h1 : (0 : ℚ) < (δ * ((t + 1 : Nat) : ℚ) - 1) / (t : ℚ) :=
      div_pos (sub_pos.mpr hδt1) (Nat.cast_pos.mpr ht1)
    have h2 : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr G.hc
    have h3 : (0 : ℚ) < (F.card : ℚ) := Nat.cast_pos.mpr hF_pos
    have h4 : (0 : ℚ) < ((δ * ((t + 1 : Nat) : ℚ) - 1) / (t : ℚ)) * (c : ℚ) * (F.card : ℚ) :=
      mul_pos (mul_pos h1 h2) h3
    linarith
  have hAB_pos : (0 : ℚ) < ((A.card + B.card : Nat) : ℚ) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℚ) B.card]
  by_contra hall
  push Not at hall
  -- For every k ∈ Icc 1 c, we show k * |S_k ∩ F| < (1 - ε₁) * (|A| / (|A| + |B|)) * k * |S_k| + k * ε₂ * |F|
  have hterm :
      ∀ k ∈ Finset.Icc 1 c,
        ((k : ℚ) * ((fullFlipBucket G.toRegBipartiteGraph C0 t x k ∩ F).card : ℚ)) ≤
          (1 - cossEps1 δ) * ((A.card : ℚ) / ((A.card + B.card : Nat) : ℚ)) *
            ((k : ℚ) * ((fullFlipBucket G.toRegBipartiteGraph C0 t x k).card : ℚ)) +
          (k : ℚ) * cossEps2 c δ * (F.card : ℚ) := by
    intro k hk
    have hk_nn : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    by_cases hcond :
        (1 - cossEps1 δ) * (A.card : ℚ) *
            ((fullFlipBucket G.toRegBipartiteGraph C0 t x k).card : ℚ) ≤
          ((A.card + B.card : Nat) : ℚ) *
            ((fullFlipBucket G.toRegBipartiteGraph C0 t x k ∩ F).card : ℚ)
    · have hlt := hall k hk hcond
      have hinter :
          ((fullFlipBucket G.toRegBipartiteGraph C0 t x k ∩ F).card : ℚ) ≤
            ((fullFlipBucket G.toRegBipartiteGraph C0 t x k).card : ℚ) :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
      have hterm1_nn :
          (0 : ℚ) ≤ (1 - cossEps1 δ) * ((A.card : ℚ) / ((A.card + B.card : Nat) : ℚ)) *
            ((k : ℚ) * ((fullFlipBucket G.toRegBipartiteGraph C0 t x k).card : ℚ)) := by
        have : 0 ≤ 1 - cossEps1 δ := by
          rcases coss_params_bounds G.hc G.hδ_pos G.hδ_le hδd0 with ⟨⟨_, hle⟩, _, _, _⟩
          linarith
        positivity
      nlinarith
    · push Not at hcond
      have hdiv :
          ((fullFlipBucket G.toRegBipartiteGraph C0 t x k ∩ F).card : ℚ) ≤
            (1 - cossEps1 δ) * ((A.card : ℚ) / ((A.card + B.card : Nat) : ℚ)) *
              ((fullFlipBucket G.toRegBipartiteGraph C0 t x k).card : ℚ) := by
        have hEq :
            (1 - cossEps1 δ) * ((A.card : ℚ) / ((A.card + B.card : Nat) : ℚ)) *
                ((fullFlipBucket G.toRegBipartiteGraph C0 t x k).card : ℚ) =
              ((1 - cossEps1 δ) * (A.card : ℚ) *
                ((fullFlipBucket G.toRegBipartiteGraph C0 t x k).card : ℚ)) /
                ((A.card + B.card : Nat) : ℚ) := by ring
        rw [hEq, le_div_iff₀ hAB_pos]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiv hk_nn
      have hterm2_nn : (0 : ℚ) ≤ (k : ℚ) * cossEps2 c δ * (F.card : ℚ) := by positivity
      linarith
  -- In fact the sum over k ∈ Icc 1 c is strictly less if we get strict inequality on at least one k,
  -- OR even simpler: ε₂ * c * (c + 1) / 2 = ε₁ * c / 2 * ((δ(t+1)-1)/t) ≤ ε₁ * |A| / 2 < ε₁ * |A|!
  have hsum_k :
      (∑ k ∈ Finset.Icc 1 c, (k : ℚ)) = (c : ℚ) * ((c + 1 : Nat) : ℚ) / 2 := by
    have hnat : ∀ N : Nat, 2 * ∑ k ∈ Finset.Icc 1 N, k = N * (N + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ m ih =>
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), Nat.mul_add, ih]
          ring
    have hq : ((2 * ∑ k ∈ Finset.Icc 1 c, k : Nat) : ℚ) = ((c * (c + 1) : Nat) : ℚ) :=
      congrArg (Nat.cast (R := ℚ)) (hnat c)
    push_cast at hq ⊢
    linarith
  have hA_le :
      (A.card : ℚ) ≤
        (1 - cossEps1 δ) * (A.card : ℚ) +
          ((c : ℚ) * ((c + 1 : Nat) : ℚ) / 2) * cossEps2 c δ * (F.card : ℚ) := by
    have h1 :
        (A.card : ℚ) =
          ∑ k ∈ Finset.Icc 1 c,
            (goodVotesTo G.toRegBipartiteGraph C0 t x y
              (fullFlipBucket G.toRegBipartiteGraph C0 t x k) : ℚ) := by
      exact_mod_cast (sum_goodVotesTo_buckets_eq G.toRegBipartiteGraph C0 t x y).symm
    have h2 :
        ∑ k ∈ Finset.Icc 1 c,
            (goodVotesTo G.toRegBipartiteGraph C0 t x y
              (fullFlipBucket G.toRegBipartiteGraph C0 t x k) : ℚ) ≤
          ∑ k ∈ Finset.Icc 1 c,
            (k : ℚ) * ((fullFlipBucket G.toRegBipartiteGraph C0 t x k ∩ F).card : ℚ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact_mod_cast claim15_cleared_denom G.toRegBipartiteGraph C0 t x y k
    have h3 :
        ∑ k ∈ Finset.Icc 1 c,
            (k : ℚ) * ((fullFlipBucket G.toRegBipartiteGraph C0 t x k ∩ F).card : ℚ) ≤
          ∑ k ∈ Finset.Icc 1 c,
            ((1 - cossEps1 δ) * ((A.card : ℚ) / ((A.card + B.card : Nat) : ℚ)) *
                ((k : ℚ) * ((fullFlipBucket G.toRegBipartiteGraph C0 t x k).card : ℚ)) +
              (k : ℚ) * cossEps2 c δ * (F.card : ℚ)) :=
      Finset.sum_le_sum hterm
    have h4 :
        ∑ k ∈ Finset.Icc 1 c,
            ((1 - cossEps1 δ) * ((A.card : ℚ) / ((A.card + B.card : Nat) : ℚ)) *
                ((k : ℚ) * ((fullFlipBucket G.toRegBipartiteGraph C0 t x k).card : ℚ)) +
              (k : ℚ) * cossEps2 c δ * (F.card : ℚ)) =
          (1 - cossEps1 δ) * (A.card : ℚ) +
            ((c : ℚ) * ((c + 1 : Nat) : ℚ) / 2) * cossEps2 c δ * (F.card : ℚ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum_m :
          ∑ k ∈ Finset.Icc 1 c,
              (k : ℚ) * ((fullFlipBucket G.toRegBipartiteGraph C0 t x k).card : ℚ) =
            ((A.card + B.card : Nat) : ℚ) := by
        exact_mod_cast sum_m_mul_bucket_eq G.toRegBipartiteGraph C0 t x y
      rw [hsum_m]
      have hcancel :
          (1 - cossEps1 δ) * ((A.card : ℚ) / ((A.card + B.card : Nat) : ℚ)) *
              ((A.card + B.card : Nat) : ℚ) =
            (1 - cossEps1 δ) * (A.card : ℚ) := by
        field_simp [ne_of_gt hAB_pos]
      rw [hcancel]
      congr 1
      calc
        ∑ k ∈ Finset.Icc 1 c, (k : ℚ) * cossEps2 c δ * (F.card : ℚ)
          = (∑ k ∈ Finset.Icc 1 c, (k : ℚ)) * (cossEps2 c δ * (F.card : ℚ)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ((c : ℚ) * ((c + 1 : Nat) : ℚ) / 2) * cossEps2 c δ * (F.card : ℚ) := by
              rw [hsum_k]; ring
    linarith
  -- Contradiction: ε₁ * |A| ≤ (ε₁ / 2) * ((δ(t+1)-1)/t) * c * |F| ≤ (ε₁ / 2) * |A|
  have hhalf_eq :
      ((c : ℚ) * ((c + 1 : Nat) : ℚ) / 2) * cossEps2 c δ * (F.card : ℚ) =
        (cossEps1 δ / 2) * (((δ * ((t + 1 : Nat) : ℚ) - 1) / (t : ℚ)) * (c : ℚ) * (F.card : ℚ)) := by
    unfold cossEps2
    change ((c : ℚ) * ((c + 1 : Nat) : ℚ) / 2) *
        ((cossEps1 δ / ((c + 1 : Nat) : ℚ)) * ((δ * ((t + 1 : Nat) : ℚ) - 1) / (t : ℚ))) *
        (F.card : ℚ) = _
    have hc1_ne : ((c + 1 : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero c)
    have ht_ne : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ht1)
    field_simp [hc1_ne, ht_ne]
  rw [hhalf_eq] at hA_le
  have hbound :
      (cossEps1 δ / 2) * (((δ * ((t + 1 : Nat) : ℚ) - 1) / (t : ℚ)) * (c : ℚ) * (F.card : ℚ)) ≤
        (cossEps1 δ / 2) * (A.card : ℚ) :=
    mul_le_mul_of_nonneg_left hA_lb (by linarith)
  have hcontra : cossEps1 δ * (A.card : ℚ) ≤ (cossEps1 δ / 2) * (A.card : ℚ) := by linarith
  have hpos_prod : (0 : ℚ) < (cossEps1 δ / 2) * (A.card : ℚ) := by positivity
  linarith

/-- **`Claim 17` (Expansion-Free Bad-Branch Bound, `COSS '24` Section 3.2.1):**
For ANY `x ∈ 𝔽₂^n` (with **zero** expansion hypothesis on `|F|`), any `y ∈ T(G, C₀)`, any `t < d0`,
and any bucket `mVal ≥ 1`, flipping `S_{mVal}` produces `x' = easyFlipFull G C0 t x mVal` with
`((d0 - t : Nat) : ℚ) * |F'| ≤ ((d0 - t + c : Nat) : ℚ) * |F|`, i.e.,
`|F'| ≤ (1 + c / (d0 - t)) * |F|`. -/
theorem claim17_bad_branch_bound {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) {t : Nat} (ht : t < d0) {x y : BinVec n}
    (hy : TannerCode G C0 y) {mVal : Nat} (hm : 1 ≤ mVal) :
    ((corruptSet (easyFlipFull G C0 t x mVal) y).card : ℚ) ≤
      (1 + (c : ℚ) / ((d0 - t : Nat) : ℚ)) * ((corruptSet x y).card : ℚ) := by
  set S := fullFlipBucket G C0 t x mVal
  set F := corruptSet x y
  set F' := corruptSet (easyFlipFull G C0 t x mVal) y
  -- Every wrongly flipped variable v ∈ S \ F receives mVal ≥ 1 votes, all of which must come from B
  have hwrong : (S \ F).card ≤ (badChecks G C0 t x y).card := by
    have hinj :
        ∀ v ∈ S \ F, ∃ u ∈ badChecks G C0 t x y, checkFlipVote G C0 t x u = some v := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvNotF⟩
      have hcnt : fullVoteCount G C0 t x v = mVal := (Finset.mem_filter.mp hvS).2
      have hpos : 0 < (Finset.univ.filter (fun u => checkFlipVote G C0 t x u = some v)).card := by
        unfold fullVoteCount at hcnt; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      have hcv : checkFlipVote G C0 t x u = some v := (Finset.mem_filter.mp hu).2
      have huNotA : u ∉ goodChecks G C0 t x y := fun huA =>
        hvNotF (vote_of_goodCheck_mem_corrupt G C0 t x y huA hcv)
      have huAB : u ∈ goodChecks G C0 t x y ∪ badChecks G C0 t x y := by
        rw [goodChecks_union_badChecks]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simp [hcv]⟩
      rcases Finset.mem_union.mp huAB with huA | huB
      · exact absurd huA huNotA
      · exact ⟨u, huB, hcv⟩
    -- Map each v ∈ S \ F to a check u ∈ B voting for v; disjoint since each check sends ≤ 1 vote
    have hcard_le :
        (S \ F).card ≤
          ((badChecks G C0 t x y).filter (fun u => (checkFlipVote G C0 t x u).isSome)).card := by
      have hsub :
          S \ F ⊆ (badChecks G C0 t x y).biUnion
            (fun u => match checkFlipVote G C0 t x u with | some v => {v} | none => ∅) := by
        intro v hv
        obtain ⟨u, huB, hcv⟩ := hinj v hv
        exact Finset.mem_biUnion.mpr ⟨u, huB, by simp [hcv]⟩
      calc
        (S \ F).card
          ≤ ((badChecks G C0 t x y).biUnion
              (fun u => match checkFlipVote G C0 t x u with | some v => {v} | none => ∅)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ u ∈ badChecks G C0 t x y,
              (match checkFlipVote G C0 t x u with | some v => ({v} : Finset (Fin n)) | none => ∅).card :=
            Finset.card_biUnion_le
        _ = ∑ u ∈ badChecks G C0 t x y, (if (checkFlipVote G C0 t x u).isSome then 1 else 0) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            cases checkFlipVote G C0 t x u <;> simp
        _ = ((badChecks G C0 t x y).filter (fun u => (checkFlipVote G C0 t x u).isSome)).card := by
            rw [Finset.card_filter]
    exact le_trans hcard_le (Finset.card_filter_le _ _)
  -- |F'| ≤ |F| + |S \ F| ≤ |F| + |B|
  have hF'_le : F'.card ≤ F.card + (badChecks G C0 t x y).card := by
    have hEq := card_corruptSet_flipBits_add x y S
    have hsplit : (S \ F).card + (S ∩ F).card = S.card := Finset.card_sdiff_add_card_inter S F
    change F'.card + 2 * (S ∩ F).card = F.card + S.card at hEq
    omega
  -- Combine with (d0 - t) * |B| ≤ c * |F| (Equation (6))
  have hB_mul := card_badChecks_mul_le G C0 t (x := x) hy
  have hd0t_pos : (0 : ℚ) < ((d0 - t : Nat) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hB_q : ((badChecks G C0 t x y).card : ℚ) ≤
      ((c : ℚ) / ((d0 - t : Nat) : ℚ)) * (F.card : ℚ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd0t_pos, mul_comm]
    exact_mod_cast hB_mul
  have hF'_q : (F'.card : ℚ) ≤ (F.card : ℚ) + ((badChecks G C0 t x y).card : ℚ) := by
    exact_mod_cast hF'_le
  linarith

/-- **`Lemma 13` (`COSS '24` Section 3.2, `[COSS24-E1]` Repaired for All `|F| ≤ α n` Including
`F = ∅`):**
If `δ d0 > 3` and `|F| ≤ α n`, there exists `k ∈ [1, c]` such that flipping `S_k` reduces
corruptions to `|F'| ≤ (1 - ε₃) * |F|`. -/
theorem lemma13_easyFlip_contraction {n m c d d0 : Nat} {α δ : ℚ}
    (G : RegBipartiteExpander n m c d α δ) (C0 : LinearInnerCode d d0)
    (hδd0 : 3 < δ * (d0 : ℚ)) {x y : BinVec n} (hy : TannerCode G.toRegBipartiteGraph C0 y)
    (hF : ((corruptSet x y).card : ℚ) ≤ α * (n : ℚ)) :
    ∃ k ∈ Finset.Icc 1 c,
      ((corruptSet (easyFlipFull G.toRegBipartiteGraph C0 (cossT δ) x k) y).card : ℚ) ≤
        (1 - cossEps3 c δ) * ((corruptSet x y).card : ℚ) := by
  set t := cossT δ
  set F := corruptSet x y
  rcases cossT_lt_d0 G.hδ_pos G.hδ_le hδd0 with ⟨_, h2t, _, _⟩
  rcases coss_params_bounds G.hc G.hδ_pos G.hδ_le hδd0 with ⟨⟨he1_pos, he1_le⟩, ⟨he2_pos, _⟩, ⟨he3_pos, _⟩, _⟩
  -- Handle F = ∅ cleanly without 0/0 division ([COSS24-E1])
  by_cases hF0 : F.card = 0
  · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, G.hc⟩, ?_⟩
    have hxy : x = y := (hammingDist_eq_zero_iff x y).mp hF0
    have hst := easyFlipActive_of_codeword G.toRegBipartiteGraph C0 t
      (initDecodeState_valid G.toRegBipartiteGraph C0 x) (hxy ▸ hy) 1
    have hfull := easyFlipActive_fst_eq_full G.toRegBipartiteGraph C0 h2t
      (initDecodeState_valid G.toRegBipartiteGraph C0 x) le_rfl
    have heq : easyFlipFull G.toRegBipartiteGraph C0 t x 1 = x := by
      change easyFlipFull G.toRegBipartiteGraph C0 (cossT δ)
        (initDecodeState G.toRegBipartiteGraph C0 x).1 1 = x
      rw [← hfull, hst.1]
      rfl
    rw [heq]
    change (F.card : ℚ) ≤ (1 - cossEps3 c δ) * (F.card : ℚ)
    simp [hF0]
  · have hF_pos : 1 ≤ F.card := Nat.pos_of_ne_zero hF0
    obtain ⟨k, hk, hα_mul, hSk_lb⟩ := claim16_cleared_denom G C0 hδd0 hy hF_pos hF
    refine ⟨k, hk, ?_⟩
    set A := goodChecks G.toRegBipartiteGraph C0 t x y
    set B := badChecks G.toRegBipartiteGraph C0 t x y
    set Sk := fullFlipBucket G.toRegBipartiteGraph C0 t x k
    have hdiff := card_good_sub_bad_ge G C0 hδd0 hy hF
    have hsum_le := card_good_add_bad_le G.toRegBipartiteGraph C0 h2t (x := x) hy
    have hAB_le : ((A.card + B.card : Nat) : ℚ) ≤ (c : ℚ) * (F.card : ℚ) := by
      exact_mod_cast le_trans hsum_le.1 hsum_le.2
    -- Equation (13) cleared-denominator: (1/2 + ε₀ δ² / 2) * (|A| + |B|) ≤ |A|
    have hEq13 :
        (1 / 2 + cossEps0 δ * δ ^ 2 / 2) * ((A.card + B.card : Nat) : ℚ) ≤ (A.card : ℚ) := by
      have h1 : cossEps0 δ * δ ^ 2 * ((A.card + B.card : Nat) : ℚ) ≤
          cossEps0 δ * δ ^ 2 * ((c : ℚ) * (F.card : ℚ)) :=
        mul_le_mul_of_nonneg_left hAB_le (by
          have := (cossEps0_bounds G.hδ_pos G.hδ_le).1
          positivity)
      push_cast at h1 ⊢
      linarith
    have hAB_pos : (0 : ℚ) < ((A.card + B.card : Nat) : ℚ) := by
      have hdiff_pos : (0 : ℚ) < cossEps0 δ * δ ^ 2 * (c : ℚ) * (F.card : ℚ) := by
        have hδ_pos := G.hδ_pos
        have := (cossEps0_bounds G.hδ_pos G.hδ_le).1
        have := Nat.cast_pos (α := ℚ).mpr G.hc
        have := Nat.cast_pos (α := ℚ).mpr hF_pos
        positivity
      push_cast
      linarith [Nat.cast_nonneg (α := ℚ) B.card]
    -- Equation (14) cleared-denominator: (1 - ε₁) * (1/2 + ε₀ δ² / 2) * |S_k| ≤ |S_k ∩ F|
    have hEq14 :
        (1 - cossEps1 δ) * (1 / 2 + cossEps0 δ * δ ^ 2 / 2) * (Sk.card : ℚ) ≤
          ((Sk ∩ F).card : ℚ) := by
      have h1 :
          (1 - cossEps1 δ) * (1 / 2 + cossEps0 δ * δ ^ 2 / 2) *
              ((A.card + B.card : Nat) : ℚ) * (Sk.card : ℚ) ≤
            (1 - cossEps1 δ) * (A.card : ℚ) * (Sk.card : ℚ) := by
        have hfac_nn : (0 : ℚ) ≤ (1 - cossEps1 δ) * (Sk.card : ℚ) :=
          mul_nonneg (by linarith) (Nat.cast_nonneg _)
        have hmul := mul_le_mul_of_nonneg_left hEq13 hfac_nn
        linarith
      have h2 :
          (1 - cossEps1 δ) * (1 / 2 + cossEps0 δ * δ ^ 2 / 2) *
              ((A.card + B.card : Nat) : ℚ) * (Sk.card : ℚ) ≤
            ((A.card + B.card : Nat) : ℚ) * ((Sk ∩ F).card : ℚ) := le_trans h1 hα_mul
      nlinarith
    -- Combine with Equation (10): |F'| = |F| + |S_k| - 2 |S_k ∩ F|
    have hcard_eq :
        ((corruptSet (easyFlipFull G.toRegBipartiteGraph C0 t x k) y).card : ℚ) +
          2 * ((Sk ∩ F).card : ℚ) = (F.card : ℚ) + (Sk.card : ℚ) := by
      exact_mod_cast card_corruptSet_flipBits_add x y Sk
    have hgain_nn : 0 ≤ 2 * (1 - cossEps1 δ) * (1 / 2 + cossEps0 δ * δ ^ 2 / 2) - 1 := by
      have he3_eq : cossEps3 c δ =
          cossEps2 c δ * (2 * (1 - cossEps1 δ) * (1 / 2 + cossEps0 δ * δ ^ 2 / 2) - 1) := rfl
      nlinarith
    have hmul_Sk :
        (2 * (1 - cossEps1 δ) * (1 / 2 + cossEps0 δ * δ ^ 2 / 2) - 1) *
            (cossEps2 c δ * (F.card : ℚ)) ≤
          (2 * (1 - cossEps1 δ) * (1 / 2 + cossEps0 δ * δ ^ 2 / 2) - 1) * (Sk.card : ℚ) :=
      mul_le_mul_of_nonneg_left hSk_lb hgain_nn
    have hε3 :
        cossEps3 c δ * (F.card : ℚ) =
          (2 * (1 - cossEps1 δ) * (1 / 2 + cossEps0 δ * δ ^ 2 / 2) - 1) *
            (cossEps2 c δ * (F.card : ℚ)) := by
      unfold cossEps3; ring
    linarith

/-- **`Lemma 14` (Active-`U` Incremental Operation Bound, `COSS '24` Section 3.2.2):**
From any valid differential state `(x, U)`, `easyFlipActive` executes at most
`(3 + c) * |U| ≤ (3 + c) * c * |F|` incremental operations (so including the one-time `m`-check
initialization `U₀`, total operations are `≤ m + (3 + c) * c * |F| = O_{c,d}(n + |F|)`). -/
theorem lemma14_easyFlip_ops {n m c d d0 : Nat} (G : RegBipartiteGraph n m c d)
    (C0 : LinearInnerCode d d0) (t : Nat) {st : DecodeState n m}
    (hst : ValidState G C0 st) {y : BinVec n} (hy : TannerCode G C0 y) (mVal : Nat) :
    easyFlipStepOps G C0 t st mVal ≤ (3 + c) * st.2.card ∧
      (3 + c) * st.2.card ≤ (3 + c) * c * (corruptSet st.1 y).card := by
  refine ⟨easyFlipStepOps_le G C0 t st mVal, ?_⟩
  rw [hst, Nat.mul_assoc]
  exact Nat.mul_le_mul_left (3 + c) (card_unsatChecks_le G C0 hy)

end EasyFlipAnalysis

end PNP.COSS24ExpanderCodeEasyDeepFlipCore
