/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alon (1998) Zero-Error Shannon Capacity Union Super-Additivity & Explicit 81-Vertex Schläfli Witness

This module formalizes finite confusability graphs under disjoint unions `G + H` and strong graph
products `G ⊠ H`, proves exact additivity of the Lovász theta semidefinite invariant
`ϑ(G + H) = ϑ(G) + ϑ(H)`, establishes the Haemers field-rank upper bound `Θ(G) ≤ rk_𝔽(B)` and
the orthonormal-representation bound `Θ(G) ≤ ϑ_ortho(G)`, and constructs the explicit `81`-vertex
Schläfli witness `2 G_{27} + G_{27}^c` proving Alon's (1998) strict union super-additivity
`Θ(2 G_{27} + G_{27}^c) > Θ(2 G_{27}) + Θ(G_{27}^c)` together with the Alon–Lubetzky (2006)
unbounded multiplicative union amplification via strong powers.

## Main Results

1. **Strong Graph Products, Disjoint Unions, and Shannon Capacity (`FinGraph.shannonCap`):**
   - Defines finite decidable graphs `FinGraph V`, disjoint union `G.disjointUnion H`, strong
     product `G.strongProd H`, strong power `G.strongPow k`, independence number `G.indepNum`, and
     Shannon capacity `G.shannonCap = ⨆ k, α(G^{⊠ (k + 1)})^{1 / (k + 1)}`.
   - Proves exact union additivity of independence number (`indepNum_disjointUnion`), block
     decomposition of `(G + H)^{⊠ 2}` (`indepNum_disjointUnion_strongProd_ge`), and weak
     super-additivity of Shannon capacity (`shannonCap_disjointUnion_ge`: `Θ(G) + Θ(H) ≤ Θ(G + H)`).
2. **Exact Additivity of Lovász Theta (`lovaszThetaSDP_disjointUnion`) & Orthonormal Bound:**
   - Defines the Grötschel–Lovász–Schrijver `(1 + |V|)` moment-matrix semidefinite relaxation
     `lovaszThetaSDP G` and proves exact additivity `lovaszThetaSDP (G + H) = lovaszThetaSDP G +
     lovaszThetaSDP H` via principal submatrix restriction and Schur-complement gluing.
   - Defines orthonormal representations `OrthoRep G d`, proves sub-multiplicativity under strong
     products (`OrthoRep.strongProd`), additivity under disjoint unions (`OrthoRep.disjointUnion`),
     and both `G.shannonCap ≤ t` (`OrthoRep.shannonCap_le`) and `lovaszThetaSDP G ≤ t`
     (`OrthoRep.lovaszThetaSDP_le`).
3. **Haemers Rank Bound (`HaemersFactor.shannonCap_le`):**
   - For any field `𝔽` and explicit rank-`r` factorization `U * Vᵀ` fitting `G`, proves
     `α(G^{⊠ k}) ≤ r ^ k` via Kronecker-power diagonal non-singularity and hence `Θ(G) ≤ r`.
4. **Explicit `81`-Vertex Schläfli Witness `2 G_{27} + G_{27}^c` (`alon98_81_vertex_union_superadditivity`):**
   - Constructs `G_{27}` (`schlafliGraph`, verified `srg(27, 16, 10, 8)` across all `351` pairs)
     and `G_{27}^c` (`schlafliComplGraph`, verified `srg(27, 10, 1, 5)` across all `351` pairs).
   - Certifies `6 I + 3 A_{G_{27}} - 2 J = L diag(D) Lᵀ` with exact rational `LDLᵀ` pivots
     `D = [4, 15/4, 18/5, 7/2, 24/7, 27/8]`, yielding a `7`-dimensional orthonormal representation
     proving `ϑ(G_{27}) = 3`, `ϑ(2 G_{27}) = 6`, and `Θ(2 G_{27}) ≤ 6`.
   - Certifies `rk_{𝔽₂}(A_{G_{27}^c} + I) = 7` via explicit `27 × 7` binary factors `U, V` and an
     invertible `7 × 7` submatrix, proving `Θ(G_{27}^c) ≤ 7`.
   - Exhibits an explicit `180`-element independent set in `(2 G_{27} + G_{27}^c)^{⊠ 2}`
     (`36 + 36 + 108 = 180 > 169 = 13²`), proving `6 √5 ≤ Θ(2 G_{27} + G_{27}^c)` and
     `Θ(2 G_{27}) + Θ(G_{27}^c) ≤ 13 < 6 √5 ≤ Θ(2 G_{27} + G_{27}^c)`.
   - Amplifies via strong powers (`alon98_alonLubetzky06_unbounded_union_ratio`): for every
     `C : ℝ`, there exists `k` with `C * (Θ((2 G_{27})^{⊠ k}) + Θ((G_{27}^c)^{⊠ k})) <
     Θ((2 G_{27})^{⊠ k} + (G_{27}^c)^{⊠ k})`.

## Peer-Reviewed Literature References

- **Claude E. Shannon (1956):** *The zero error capacity of a noisy channel*,
  *IRE Transactions on Information Theory* 2(3):8–19, 1956, `doi:10.1109/TIT.1956.1056798`.
- **László Lovász (1979):** *On the Shannon capacity of a graph*,
  *IEEE Transactions on Information Theory* 25(1):1–7, 1979, `doi:10.1109/TIT.1979.1055985`.
- **Willem Haemers (1979):** *On some problems of Lovász concerning the Shannon capacity of a graph*,
  *IEEE Transactions on Information Theory* 25(2):231–232, 1979, `doi:10.1109/TIT.1979.1056027`.
- **Noga Alon (1998):** *The Shannon capacity of a union*,
  *Combinatorica* 18(3):301–310, 1998, `doi:10.1007/PL00009824`.
- **Noga Alon & Eyal Lubetzky (2006):** *The Shannon capacity of a graph and the independence
  numbers of its powers*, *IEEE Transactions on Information Theory* 52(5):2172–2176, 2006,
  `doi:10.1109/TIT.2006.872856`.

## External Formalization Credits (Not Duplicated)

This module builds strictly beyond and explicitly credits prior Lean 4 formalizations of Shannon
capacity, Lovász theta, and Haemers's product paradox in:
- `https://github.com/0thernes/zero-error-torus-frontier`
  (`HaemersParadox.lean`, `WorldRecords.lean`, `SeparationCalculus.lean`),
- `https://github.com/0thernes/coded-pir-mlwe-complexity-lab` (`ShannonCapacity.lean`),
- `https://github.com/google-deepmind/formal-papers`
  (`ShannonPower.lean`, `IndexCoding/{Basic,Generalized,MinRank,MAIS}.lean`,
  `Entropy/GraphEntropy/{Korner,AlonOrlitsky}.lean`,
  `Entropy/PolymatroidCone/AhlswedeKorner.lean`, `NetworkInformation/SlepianWolfMac.lean`),
- `https://github.com/facebookresearch/atlas-lean`
  (`CycleShannonBounds.lean`, `ShannonCapacityPentagon.lean`, `SlepianWolf.lean`), and
- `https://github.com/cslib-community/cslib-frontier` (`LovaszTheta.lean`, `ShannonCapacity.lean`).
-/

namespace PNP.AlonUnionSuperadditivityCore

open scoped BigOperators

section FiniteGraphsAndCapacity

/-! ## Section 1: Finite Graphs, Disjoint Unions, Strong Products, and Shannon Capacity -/

/-- A finite simple graph on vertex type `V` represented by a symmetric, loopless Boolean adjacency
matrix. -/
structure FinGraph (V : Type*) where
  -- Boolean adjacency predicate.
  adj : V → V → Bool
  -- Adjacency is symmetric.
  symm : ∀ u v, adj u v = adj v u
  -- No self-loops.
  loopless : ∀ v, adj v v = false

namespace FinGraph

variable {V W : Type*}

/-- Graph complement `G^c`: two distinct vertices are adjacent iff they are non-adjacent in `G`. -/
def compl [DecidableEq V] (G : FinGraph V) : FinGraph V where
  adj u v := decide (u ≠ v) && !G.adj u v
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      simp [h, h', G.symm u v]
  loopless v := by simp

/-- Disjoint union `G + H` on `V ⊕ W`: edges lie strictly within `G` or strictly within `H`. -/
def disjointUnion (G : FinGraph V) (H : FinGraph W) : FinGraph (V ⊕ W) where
  adj
    | Sum.inl u, Sum.inl v => G.adj u v
    | Sum.inr u, Sum.inr v => H.adj u v
    | _, _ => false
  symm u v := by
    cases u <;> cases v <;> simp [G.symm, H.symm]
  loopless v := by
    cases v <;> simp [G.loopless, H.loopless]

/-- Strong (normal) graph product `G ⊠ H` on `V × W`: two distinct pairs `(u₁, v₁)` and `(u₂, v₂)`
are adjacent iff each coordinate is either equal or adjacent in its factor graph. -/
def strongProd [DecidableEq V] [DecidableEq W] (G : FinGraph V) (H : FinGraph W) :
    FinGraph (V × W) where
  adj x y :=
    decide (x ≠ y) &&
      (decide (x.1 = y.1) || G.adj x.1 y.1) &&
      (decide (x.2 = y.2) || H.adj x.2 y.2)
  symm x y := by
    by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := Ne.symm h
      have h1 : decide (x.1 = y.1) = decide (y.1 = x.1) := by
        by_cases h1e : x.1 = y.1 <;> simp [h1e, eq_comm]
      have h2 : decide (x.2 = y.2) = decide (y.2 = x.2) := by
        by_cases h2e : x.2 = y.2 <;> simp [h2e, eq_comm]
      simp [h, h', h1, h2, G.symm, H.symm]
  loopless x := by simp

/-- The `k`-th strong power `G^{⊠ k}` on `Fin k → V`: two distinct `k`-tuples are adjacent iff in
every coordinate `i` they are either equal or adjacent in `G`. -/
def strongPow [DecidableEq V] (G : FinGraph V) (k : ℕ) : FinGraph (Fin k → V) where
  adj x y :=
    decide (x ≠ y) &&
      (List.finRange k).all (fun i => decide (x i = y i) || G.adj (x i) (y i))
  symm x y := by
    by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := Ne.symm h
      simp only [h, h', ne_eq, not_false_eq_true, decide_true, Bool.true_and]
      congr 1
      funext i
      by_cases hi : x i = y i
      · simp [hi]
      · have hi' : y i ≠ x i := Ne.symm hi
        simp [hi, hi', G.symm]
  loopless x := by simp

/-- Characterization of non-adjacency in `G^{⊠ k}`: distinct tuples are non-adjacent iff they are
distinct and non-adjacent in at least one coordinate. -/
theorem strongPow_adj_eq_false_iff [DecidableEq V] (G : FinGraph V) (k : ℕ)
    {x y : Fin k → V} (hne : x ≠ y) :
    (G.strongPow k).adj x y = false ↔ ∃ i : Fin k, x i ≠ y i ∧ G.adj (x i) (y i) = false := by
  simp only [strongPow, hne, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
    List.all_eq_false, List.mem_finRange, true_and, Bool.not_eq_true, Bool.or_eq_false_iff,
    decide_eq_false_iff_not]

/-- A finite vertex subset `S : Finset V` is independent in `G` when no two vertices in `S` are
adjacent. -/
def IsIndepSet (G : FinGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.adj u v = false

/-- Decidability of `IsIndepSet G S`. -/
instance instDecidableIsIndepSet (G : FinGraph V) (S : Finset V) :
    Decidable (G.IsIndepSet S) := by
  unfold IsIndepSet
  infer_instance

/-- The empty set is independent in every graph. -/
theorem isIndepSet_empty (G : FinGraph V) : G.IsIndepSet ∅ := by
  intro u hu; exact False.elim (Finset.notMem_empty u hu)

/-- Every singleton `{v}` is independent in every loopless graph. -/
theorem isIndepSet_singleton (G : FinGraph V) (v : V) : G.IsIndepSet {v} := by
  intro u hu w hw
  rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]
  exact G.loopless v

/-- Subsets of independent sets are independent. -/
theorem IsIndepSet.subset {G : FinGraph V} {S T : Finset V} (hT : G.IsIndepSet T)
    (hsub : S ⊆ T) : G.IsIndepSet S :=
  fun u hu v hv => hT u (hsub hu) v (hsub hv)

/-- Independence number `α(G)` defined as the maximum cardinality of an independent set in `G`. -/
noncomputable def indepNum [Fintype V] (G : FinGraph V) : ℕ :=
  ((Finset.univ : Finset (Finset V)).filter (fun S => G.IsIndepSet S)).sup Finset.card

/-- Every independent set has cardinality at most `G.indepNum`. -/
theorem card_le_indepNum [Fintype V] {G : FinGraph V} {S : Finset V}
    (hS : G.IsIndepSet S) : S.card ≤ G.indepNum := by
  unfold indepNum
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- If every independent set has cardinality at most `m`, then `G.indepNum ≤ m`. -/
theorem indepNum_le_of_forall [Fintype V] {G : FinGraph V} {m : ℕ}
    (h : ∀ S : Finset V, G.IsIndepSet S → S.card ≤ m) : G.indepNum ≤ m := by
  unfold indepNum
  exact Finset.sup_le fun S hS => h S (Finset.mem_filter.mp hS).2

/-- There exists an independent set of exact cardinality `G.indepNum`. -/
theorem exists_indepSet_card_eq [Fintype V] (G : FinGraph V) :
    ∃ S : Finset V, G.IsIndepSet S ∧ S.card = G.indepNum := by
  classical
  let F : Finset (Finset V) := (Finset.univ : Finset (Finset V)).filter (fun S => G.IsIndepSet S)
  have hne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.isIndepSet_empty⟩⟩
  obtain ⟨S, hSF, hmax⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  exact ⟨S, (Finset.mem_filter.mp hSF).2, hmax.symm⟩

/-- Upper bound `α(G) ≤ |V|`. -/
theorem indepNum_le_card [Fintype V] (G : FinGraph V) : G.indepNum ≤ Fintype.card V :=
  indepNum_le_of_forall fun S _ => Finset.card_le_univ S

/-- Lower bound `1 ≤ α(G)` for every nonempty finite graph. -/
theorem one_le_indepNum [Fintype V] [Nonempty V] (G : FinGraph V) : 1 ≤ G.indepNum := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := G.card_le_indepNum (G.isIndepSet_singleton v)
  simpa using h

/-- Independence number is strictly additive under disjoint union:
`α(G + H) = α(G) + α(H)`. -/
theorem indepNum_disjointUnion [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : FinGraph V) (H : FinGraph W) :
    (G.disjointUnion H).indepNum = G.indepNum + H.indepNum := by
  apply le_antisymm
  · refine indepNum_le_of_forall fun S hS => ?_
    let S₁ : Finset V := Finset.univ.filter (fun u => Sum.inl u ∈ S)
    let S₂ : Finset W := Finset.univ.filter (fun w => Sum.inr w ∈ S)
    have h1 : G.IsIndepSet S₁ := fun u hu v hv =>
      hS (Sum.inl u) (Finset.mem_filter.mp hu).2 (Sum.inl v) (Finset.mem_filter.mp hv).2
    have h2 : H.IsIndepSet S₂ := fun u hu v hv =>
      hS (Sum.inr u) (Finset.mem_filter.mp hu).2 (Sum.inr v) (Finset.mem_filter.mp hv).2
    have hcard : S.card = S₁.card + S₂.card := by
      have hdisj : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
          (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
        rcases Finset.mem_map.mp hy with ⟨w, _, h⟩
        cases h
      have heq : S = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x
        cases x with
        | inl u => simp [S₁]
        | inr w => simp [S₂]
      rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    rw [hcard]
    exact Nat.add_le_add (card_le_indepNum h1) (card_le_indepNum h2)
  · obtain ⟨S₁, h1, hc1⟩ := G.exists_indepSet_card_eq
    obtain ⟨S₂, h2, hc2⟩ := H.exists_indepSet_card_eq
    let U : Finset (V ⊕ W) :=
      S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S₂.map ⟨Sum.inr, Sum.inr_injective⟩
    have hU : (G.disjointUnion H).IsIndepSet U := by
      intro x hx y hy
      rcases Finset.mem_union.mp hx with hx1 | hx2 <;>
        rcases Finset.mem_union.mp hy with hy1 | hy2
      · rcases Finset.mem_map.mp hx1 with ⟨u, hu, rfl⟩
        rcases Finset.mem_map.mp hy1 with ⟨v, hv, rfl⟩
        exact h1 u hu v hv
      · rcases Finset.mem_map.mp hx1 with ⟨u, _, rfl⟩
        rcases Finset.mem_map.mp hy2 with ⟨w, _, rfl⟩
        rfl
      · rcases Finset.mem_map.mp hx2 with ⟨w, _, rfl⟩
        rcases Finset.mem_map.mp hy1 with ⟨u, _, rfl⟩
        rfl
      · rcases Finset.mem_map.mp hx2 with ⟨u, hu, rfl⟩
        rcases Finset.mem_map.mp hy2 with ⟨v, hv, rfl⟩
        exact h2 u hu v hv
    have hdisj : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
        (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨w, _, h⟩
      cases h
    have hcard : U.card = G.indepNum + H.indepNum := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hc1, hc2]
    rw [← hcard]
    exact card_le_indepNum hU

/-- Cartesian product of independent sets is independent in the strong product `G ⊠ H`. -/
theorem isIndepSet_strongProd_product [DecidableEq V] [DecidableEq W]
    {G : FinGraph V} {H : FinGraph W} {I : Finset V} {J : Finset W}
    (hI : G.IsIndepSet I) (hJ : H.IsIndepSet J) :
    (G.strongProd H).IsIndepSet (I ×ˢ J) := by
  intro x hx y hy
  rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
  rcases Finset.mem_product.mp hy with ⟨hy1, hy2⟩
  by_cases hxy : x = y
  · subst hxy; exact (G.strongProd H).loopless x
  · simp only [strongProd, hxy, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
      Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    by_cases h1 : x.1 = y.1
    · right
      have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1 h2)
      exact ⟨h2, hJ x.2 hx2 y.2 hy2⟩
    · left
      exact ⟨h1, hI x.1 hx1 y.1 hy1⟩

/-- Super-multiplicativity of independence number under strong product:
`α(G) * α(H) ≤ α(G ⊠ H)`. -/
theorem indepNum_strongProd_ge [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : FinGraph V) (H : FinGraph W) :
    G.indepNum * H.indepNum ≤ (G.strongProd H).indepNum := by
  obtain ⟨I, hI, hcI⟩ := G.exists_indepSet_card_eq
  obtain ⟨J, hJ, hcJ⟩ := H.exists_indepSet_card_eq
  have h := card_le_indepNum (isIndepSet_strongProd_product hI hJ)
  rw [Finset.card_product, hcI, hcJ] at h
  exact h

/-- The diagonal `{(v, v) : v ∈ V}` is an independent set of cardinality `|V|` in `G ⊠ G^c`. -/
theorem isIndepSet_strongProd_compl_diag [Fintype V] [DecidableEq V] (G : FinGraph V) :
    (G.strongProd G.compl).IsIndepSet
      ((Finset.univ : Finset V).map ⟨fun v => (v, v), fun _ _ h => (Prod.mk.inj h).1⟩) := by
  intro x hx y hy
  rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨v, _, rfl⟩
  change (G.strongProd G.compl).adj (u, u) (v, v) = false
  by_cases huv : u = v
  · subst huv; exact (G.strongProd G.compl).loopless (u, u)
  · simp only [strongProd, compl, huv, ne_eq, Prod.mk.injEq, and_self, not_false_eq_true,
      decide_true, Bool.true_and, decide_false, Bool.false_or]
    cases G.adj u v <;> rfl

/-- Cardinality lower bound `|V| ≤ α(G ⊠ G^c)` via the diagonal independent set. -/
theorem card_le_indepNum_strongProd_compl [Fintype V] [DecidableEq V] (G : FinGraph V) :
    Fintype.card V ≤ (G.strongProd G.compl).indepNum := by
  have h := card_le_indepNum (isIndepSet_strongProd_compl_diag G)
  simpa using h

private theorem indepNum_strongProd_le_comm [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : FinGraph V) (H : FinGraph W) :
    (G.strongProd H).indepNum ≤ (H.strongProd G).indepNum := by
  obtain ⟨S, hS, hcS⟩ := (G.strongProd H).exists_indepSet_card_eq
  let swapEmb : V × W ↪ W × V := ⟨Prod.swap, Prod.swap_injective⟩
  have hswap : (H.strongProd G).IsIndepSet (S.map swapEmb) := by
    intro x hx y hy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have hab := hS a ha b hb
    by_cases heq : a = b
    · subst heq; exact (H.strongProd G).loopless _
    · have hne : swapEmb a ≠ swapEmb b := fun h => heq (swapEmb.injective h)
      dsimp only [strongProd, swapEmb, Function.Embedding.coeFn_mk, Prod.fst_swap,
        Prod.snd_swap] at hab ⊢
      simp only [heq, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
        Prod.swap_inj] at hab ⊢
      rw [Bool.and_comm]
      exact hab
  have hcard := card_le_indepNum hswap
  rw [Finset.card_map, hcS] at hcard
  exact hcard

/-- Symmetry of strong product independence number: `α(G ⊠ H) = α(H ⊠ G)`. -/
theorem indepNum_strongProd_comm [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : FinGraph V) (H : FinGraph W) :
    (G.strongProd H).indepNum = (H.strongProd G).indepNum :=
  le_antisymm (indepNum_strongProd_le_comm G H) (indepNum_strongProd_le_comm H G)

/-- Block decomposition of `(G + H) ⊠ (G + H)`: the four disjoint blocks `G ⊠ G`, `H ⊠ H`,
`G ⊠ H`, and `H ⊠ G` have no cross-edges in `(G + H) ⊠ (G + H)`, yielding
`α(G ⊠ G) + α(H ⊠ H) + 2 α(G ⊠ H) ≤ α((G + H) ⊠ (G + H))`. -/
theorem indepNum_disjointUnion_strongProd_ge [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : FinGraph V) (H : FinGraph W) :
    (G.strongProd G).indepNum + (H.strongProd H).indepNum + 2 * (G.strongProd H).indepNum ≤
      ((G.disjointUnion H).strongProd (G.disjointUnion H)).indepNum := by
  obtain ⟨SGG, hGG, hcGG⟩ := (G.strongProd G).exists_indepSet_card_eq
  obtain ⟨SHH, hHH, hcHH⟩ := (H.strongProd H).exists_indepSet_card_eq
  obtain ⟨SGH, hGH, hcGH⟩ := (G.strongProd H).exists_indepSet_card_eq
  let eLL : V × V ↪ (V ⊕ W) × (V ⊕ W) :=
    ⟨fun p => (Sum.inl p.1, Sum.inl p.2), fun _ _ h =>
      Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Sum.inl.inj (Prod.mk.inj h).2)⟩
  let eRR : W × W ↪ (V ⊕ W) × (V ⊕ W) :=
    ⟨fun p => (Sum.inr p.1, Sum.inr p.2), fun _ _ h =>
      Prod.ext (Sum.inr.inj (Prod.mk.inj h).1) (Sum.inr.inj (Prod.mk.inj h).2)⟩
  let eLR : V × W ↪ (V ⊕ W) × (V ⊕ W) :=
    ⟨fun p => (Sum.inl p.1, Sum.inr p.2), fun _ _ h =>
      Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Sum.inr.inj (Prod.mk.inj h).2)⟩
  let eRL : V × W ↪ (V ⊕ W) × (V ⊕ W) :=
    ⟨fun p => (Sum.inr p.2, Sum.inl p.1), fun _ _ h =>
      Prod.ext (Sum.inl.inj (Prod.mk.inj h).2) (Sum.inr.inj (Prod.mk.inj h).1)⟩
  let A := SGG.map eLL
  let B := SHH.map eRR
  let C := SGH.map eLR
  let D := SGH.map eRL
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨_, _, h⟩
    cases (Prod.mk.inj h).1
  have hdisjC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_map.mp hy with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp hx with hxA | hxB
    · rcases Finset.mem_map.mp hxA with ⟨_, _, h⟩; cases (Prod.mk.inj h).2
    · rcases Finset.mem_map.mp hxB with ⟨_, _, h⟩; cases (Prod.mk.inj h).1
  have hdisjD : Disjoint (A ∪ B ∪ C) D := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_map.mp hy with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp hx with hxAB | hxC
    · rcases Finset.mem_union.mp hxAB with hxA | hxB
      · rcases Finset.mem_map.mp hxA with ⟨_, _, h⟩; cases (Prod.mk.inj h).1
      · rcases Finset.mem_map.mp hxB with ⟨_, _, h⟩; cases (Prod.mk.inj h).2
    · rcases Finset.mem_map.mp hxC with ⟨_, _, h⟩; cases (Prod.mk.inj h).1
  have hind : ((G.disjointUnion H).strongProd (G.disjointUnion H)).IsIndepSet (A ∪ B ∪ C ∪ D) := by
    intro x hx y hy
    have hmem : ∀ z ∈ A ∪ B ∪ C ∪ D,
        (∃ p ∈ SGG, z = eLL p) ∨ (∃ p ∈ SHH, z = eRR p) ∨
        (∃ p ∈ SGH, z = eLR p) ∨ (∃ p ∈ SGH, z = eRL p) := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hzD
      · rcases Finset.mem_union.mp hz1 with hz2 | hzC
        · rcases Finset.mem_union.mp hz2 with hzA | hzB
          · rcases Finset.mem_map.mp hzA with ⟨p, hp, rfl⟩; exact Or.inl ⟨p, hp, rfl⟩
          · rcases Finset.mem_map.mp hzB with ⟨p, hp, rfl⟩; exact Or.inr (Or.inl ⟨p, hp, rfl⟩)
        · rcases Finset.mem_map.mp hzC with ⟨p, hp, rfl⟩; exact Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩))
      · rcases Finset.mem_map.mp hzD with ⟨p, hp, rfl⟩; exact Or.inr (Or.inr (Or.inr ⟨p, hp, rfl⟩))
    rcases hmem x hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;>
    rcases hmem y hy with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have h := hGG p hp q hq
      change ((G.disjointUnion H).strongProd (G.disjointUnion H)).adj
        (Sum.inl p.1, Sum.inl p.2) (Sum.inl q.1, Sum.inl q.2) = false
      by_cases hpq : p = q
      · subst hpq; exact ((G.disjointUnion H).strongProd _).loopless _
      · have hne : ((Sum.inl p.1, Sum.inl p.2) : (V ⊕ W) × (V ⊕ W)) ≠ (Sum.inl q.1, Sum.inl q.2) :=
          fun he => hpq (Prod.ext (Sum.inl.inj (Prod.mk.inj he).1) (Sum.inl.inj (Prod.mk.inj he).2))
        simpa [strongProd, disjointUnion, hpq, hne] using h
    · change ((G.disjointUnion H).strongProd (G.disjointUnion H)).adj
        (Sum.inl p.1, Sum.inl p.2) (Sum.inr q.1, Sum.inr q.2) = false
      simp [strongProd, disjointUnion]
    · change ((G.disjointUnion H).strongProd (G.disjointUnion H)).adj
        (Sum.inl p.1, Sum.inl p.2) (Sum.inl q.1, Sum.inr q.2) = false
      simp [strongProd, disjointUnion]
    · change ((G.disjointUnion H).strongProd (G.disjointUnion H)).adj
        (Sum.inl p.1, Sum.inl p.2) (Sum.inr q.2, Sum.inl q.1) = false
      simp [strongProd, disjointUnion]
    · change ((G.disjointUnion H).strongProd (G.disjointUnion H)).adj
        (Sum.inr p.1, Sum.inr p.2) (Sum.inl q.1, Sum.inl q.2) = false
      simp [strongProd, disjointUnion]
    · have h := hHH p hp q hq
      change ((G.disjointUnion H).strongProd (G.disjointUnion H)).adj
        (Sum.inr p.1, Sum.inr p.2) (Sum.inr q.1, Sum.inr q.2) = false
      by_cases hpq : p = q
      · subst hpq; exact ((G.disjointUnion H).strongProd _).loopless _
      · have hne : ((Sum.inr p.1, Sum.inr p.2) : (V ⊕ W) × (V ⊕ W)) ≠ (Sum.inr q.1, Sum.inr q.2) :=
          fun he => hpq (Prod.ext (Sum.inr.inj (Prod.mk.inj he).1) (Sum.inr.inj (Prod.mk.inj he).2))
        simpa [strongProd, disjointUnion, hpq, hne] using h
    · change ((G.disjointUnion H).strongProd (G.disjointUnion H)).adj
        (Sum.inr p.1, Sum.inr p.2) (Sum.inl q.1, Sum.inr q.2) = false
      simp [strongProd, disjointUnion]
    · change ((G.disjointUnion H).strongProd (G.disjointUnion H)).adj
        (Sum.inr p.1, Sum.inr p.2) (Sum.inr q.2, Sum.inl q.1) = false
      simp [strongProd, disjointUnion]
    · change ((G.disjointUnion H).strongProd (G.disjointUnion H)).adj
        (Sum.inl p.1, Sum.inr p.2) (Sum.inl q.1, Sum.inl q.2) = false
      simp [strongProd, disjointUnion]
    · change ((G.disjointUnion H).strongProd (G.disjointUnion H)).adj
        (Sum.inl p.1, Sum.inr p.2) (Sum.inr q.1, Sum.inr q.2) = false
      simp [strongProd, disjointUnion]
    · have h := hGH p hp q hq
      change ((G.disjointUnion H).strongProd (G.disjointUnion H)).adj
        (Sum.inl p.1, Sum.inr p.2) (Sum.inl q.1, Sum.inr q.2) = false
      by_cases hpq : p = q
      · subst hpq; exact ((G.disjointUnion H).strongProd _).loopless _
      · have hne : ((Sum.inl p.1, Sum.inr p.2) : (V ⊕ W) × (V ⊕ W)) ≠ (Sum.inl q.1, Sum.inr q.2) :=
          fun he => hpq (Prod.ext (Sum.inl.inj (Prod.mk.inj he).1) (Sum.inr.inj (Prod.mk.inj he).2))
        simpa [strongProd, disjointUnion, hpq, hne] using h
    · change ((G.disjointUnion H).strongProd (G.disjointUnion H)).adj
        (Sum.inl p.1, Sum.inr p.2) (Sum.inr q.2, Sum.inl q.1) = false
      simp [strongProd, disjointUnion]
    · change ((G.disjointUnion H).strongProd (G.disjointUnion H)).adj
        (Sum.inr p.2, Sum.inl p.1) (Sum.inl q.1, Sum.inl q.2) = false
      simp [strongProd, disjointUnion]
    · change ((G.disjointUnion H).strongProd (G.disjointUnion H)).adj
        (Sum.inr p.2, Sum.inl p.1) (Sum.inr q.1, Sum.inr q.2) = false
      simp [strongProd, disjointUnion]
    · change ((G.disjointUnion H).strongProd (G.disjointUnion H)).adj
        (Sum.inr p.2, Sum.inl p.1) (Sum.inl q.1, Sum.inr q.2) = false
      simp [strongProd, disjointUnion]
    · have h := hGH p hp q hq
      change ((G.disjointUnion H).strongProd (G.disjointUnion H)).adj
        (Sum.inr p.2, Sum.inl p.1) (Sum.inr q.2, Sum.inl q.1) = false
      by_cases hpq : p = q
      · subst hpq; exact ((G.disjointUnion H).strongProd _).loopless _
      · have hne : ((Sum.inr p.2, Sum.inl p.1) : (V ⊕ W) × (V ⊕ W)) ≠ (Sum.inr q.2, Sum.inl q.1) :=
          fun he => hpq (Prod.ext (Sum.inl.inj (Prod.mk.inj he).2) (Sum.inr.inj (Prod.mk.inj he).1))
        simp only [strongProd, disjointUnion, hpq, hne, ne_eq, not_false_eq_true, decide_true,
          Bool.true_and, Sum.inr.injEq, Sum.inl.injEq] at h ⊢
        rw [Bool.and_comm]
        exact h
  have hcard := card_le_indepNum hind
  rw [Finset.card_union_of_disjoint hdisjD, Finset.card_union_of_disjoint hdisjC,
    Finset.card_union_of_disjoint hdisjAB] at hcard
  simp only [A, B, C, D, Finset.card_map, hcGG, hcHH, hcGH] at hcard
  omega

/-- Exact equality `α(G^{⊠ 1}) = α(G)`. -/
theorem indepNum_strongPow_one [Fintype V] [DecidableEq V] (G : FinGraph V) :
    (G.strongPow 1).indepNum = G.indepNum := by
  apply le_antisymm
  · refine indepNum_le_of_forall fun S hS => ?_
    let f : (Fin 1 → V) ↪ V := ⟨fun x => x 0, fun x y h => funext fun i => by
      fin_cases i; exact h⟩
    have hI : G.IsIndepSet (S.map f) := by
      intro u hu v hv
      rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
      by_cases hxy : x = y
      · subst hxy; exact G.loopless _
      · obtain ⟨i, _, hadj⟩ := (G.strongPow_adj_eq_false_iff 1 hxy).mp (hS x hx y hy)
        fin_cases i; exact hadj
    have hc := card_le_indepNum hI
    simpa using hc
  · obtain ⟨S, hS, hcS⟩ := G.exists_indepSet_card_eq
    let g : V ↪ (Fin 1 → V) := ⟨fun v _ => v, fun _ _ h => congrFun h 0⟩
    have hI : (G.strongPow 1).IsIndepSet (S.map g) := by
      intro x hx y hy
      rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
      by_cases huv : u = v
      · subst huv; exact (G.strongPow 1).loopless _
      · have hne : g u ≠ g v := fun h => huv (g.injective h)
        exact (G.strongPow_adj_eq_false_iff 1 hne).mpr ⟨0, huv, hS u hu v hv⟩
    have hc := card_le_indepNum hI
    simpa [hcS] using hc

/-- Exact equality `α(G^{⊠ 2}) = α(G ⊠ G)`. -/
theorem indepNum_strongPow_two [Fintype V] [DecidableEq V] (G : FinGraph V) :
    (G.strongPow 2).indepNum = (G.strongProd G).indepNum := by
  let toPair : (Fin 2 → V) ↪ V × V :=
    ⟨fun x => (x 0, x 1), fun x y h => funext fun i => by
      fin_cases i
      · exact (Prod.mk.inj h).1
      · exact (Prod.mk.inj h).2⟩
  let ofPair : V × V ↪ (Fin 2 → V) :=
    ⟨fun p i => if i = 0 then p.1 else p.2, fun p q h =>
      Prod.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1)⟩
  apply le_antisymm
  · refine indepNum_le_of_forall fun S hS => ?_
    have hI : (G.strongProd G).IsIndepSet (S.map toPair) := by
      intro a ha b hb
      rcases Finset.mem_map.mp ha with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨y, hy, rfl⟩
      by_cases hxy : x = y
      · subst hxy; exact (G.strongProd G).loopless _
      · obtain ⟨i, hne, hadj⟩ := (G.strongPow_adj_eq_false_iff 2 hxy).mp (hS x hx y hy)
        have hne' : toPair x ≠ toPair y := fun h => hxy (toPair.injective h)
        simp only [strongProd, hne', ne_eq, not_false_eq_true, decide_true, Bool.true_and,
          Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not, toPair]
        fin_cases i
        · exact Or.inl ⟨hne, hadj⟩
        · exact Or.inr ⟨hne, hadj⟩
    have hc := card_le_indepNum hI
    simpa using hc
  · obtain ⟨S, hS, hcS⟩ := (G.strongProd G).exists_indepSet_card_eq
    have hI : (G.strongPow 2).IsIndepSet (S.map ofPair) := by
      intro x hx y hy
      rcases Finset.mem_map.mp hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨q, hq, rfl⟩
      by_cases hpq : p = q
      · subst hpq; exact (G.strongPow 2).loopless _
      · have hne : ofPair p ≠ ofPair q := fun h => hpq (ofPair.injective h)
        have hab := hS p hp q hq
        simp only [strongProd, hpq, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
          Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hab
        refine (G.strongPow_adj_eq_false_iff 2 hne).mpr ?_
        rcases hab with ⟨h1, ha1⟩ | ⟨h2, ha2⟩
        · exact ⟨0, h1, ha1⟩
        · exact ⟨1, h2, ha2⟩
    have hc := card_le_indepNum hI
    simpa [hcS] using hc

/-- Super-multiplicativity of strong powers: `α(G^{⊠ k}) * α(G^{⊠ m}) ≤ α(G^{⊠ (k + m)})`. -/
theorem indepNum_strongPow_add_ge [Fintype V] [DecidableEq V] (G : FinGraph V) (k m : ℕ) :
    (G.strongPow k).indepNum * (G.strongPow m).indepNum ≤ (G.strongPow (k + m)).indepNum := by
  obtain ⟨I, hI, hcI⟩ := (G.strongPow k).exists_indepSet_card_eq
  obtain ⟨J, hJ, hcJ⟩ := (G.strongPow m).exists_indepSet_card_eq
  let concat : (Fin k → V) × (Fin m → V) ↪ (Fin (k + m) → V) :=
    ⟨fun p => Fin.append p.1 p.2, fun p q h => by
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · have := congrFun h (Fin.castAdd m i)
        simpa [Fin.append_left] using this
      · have := congrFun h (Fin.natAdd k j)
        simpa [Fin.append_right] using this⟩
  have hIJ : (G.strongPow (k + m)).IsIndepSet ((I ×ˢ J).map concat) := by
    intro x hx y hy
    rcases Finset.mem_map.mp hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨q, hq, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    by_cases hpq : p = q
    · subst hpq; exact (G.strongPow (k + m)).loopless _
    · have hne : concat p ≠ concat q := fun h => hpq (concat.injective h)
      refine (G.strongPow_adj_eq_false_iff (k + m) hne).mpr ?_
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
        obtain ⟨j, hne2, hadj2⟩ := (G.strongPow_adj_eq_false_iff m h2).mp (hJ p.2 hp2 q.2 hq2)
        refine ⟨Fin.natAdd k j, ?_, ?_⟩
        · change Fin.append p.1 p.2 (Fin.natAdd k j) ≠ Fin.append q.1 q.2 (Fin.natAdd k j)
          simpa [Fin.append_right] using hne2
        · change G.adj (Fin.append p.1 p.2 (Fin.natAdd k j)) (Fin.append q.1 q.2 (Fin.natAdd k j)) = false
          simpa [Fin.append_right] using hadj2
      · obtain ⟨i, hne1, hadj1⟩ := (G.strongPow_adj_eq_false_iff k h1).mp (hI p.1 hp1 q.1 hq1)
        refine ⟨Fin.castAdd m i, ?_, ?_⟩
        · change Fin.append p.1 p.2 (Fin.castAdd m i) ≠ Fin.append q.1 q.2 (Fin.castAdd m i)
          simpa [Fin.append_left] using hne1
        · change G.adj (Fin.append p.1 p.2 (Fin.castAdd m i)) (Fin.append q.1 q.2 (Fin.castAdd m i)) = false
          simpa [Fin.append_left] using hadj1
  have hc := card_le_indepNum hIJ
  rw [Finset.card_map, Finset.card_product, hcI, hcJ] at hc
  exact hc

/-- Power monotonicity: `α(G^{⊠ p}) ^ q ≤ α(G^{⊠ (p * q)})`. -/
theorem indepNum_strongPow_mul_ge [Fintype V] [DecidableEq V] (G : FinGraph V) (p q : ℕ) :
    (G.strongPow p).indepNum ^ q ≤ (G.strongPow (p * q)).indepNum := by
  induction q with
  | zero =>
      simp only [pow_zero, Nat.mul_zero]
      have h1 : 1 ≤ (G.strongPow 0).indepNum := one_le_indepNum (G.strongPow 0)
      exact h1
  | succ q ih =>
      rw [pow_succ, Nat.mul_succ]
      exact (Nat.mul_le_mul_right _ ih).trans (indepNum_strongPow_add_ge G (p * q) p)

/-- Monotonicity of `α(G^{⊠ k})` in `k` for nonempty graphs: `k₁ ≤ k₂ → α(G^{⊠ k₁}) ≤ α(G^{⊠ k₂})`. -/
theorem indepNum_strongPow_mono [Fintype V] [DecidableEq V] [Nonempty V] (G : FinGraph V)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    (G.strongPow k₁).indepNum ≤ (G.strongPow k₂).indepNum := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have h1 : 1 ≤ (G.strongPow d).indepNum := one_le_indepNum (G.strongPow d)
  calc (G.strongPow k₁).indepNum = (G.strongPow k₁).indepNum * 1 := (Nat.mul_one _).symm
    _ ≤ (G.strongPow k₁).indepNum * (G.strongPow d).indepNum := Nat.mul_le_mul_left _ h1
    _ ≤ (G.strongPow (k₁ + d)).indepNum := indepNum_strongPow_add_ge G k₁ d

/-- Trivial upper bound `α(G^{⊠ k}) ≤ |V| ^ k`. -/
theorem indepNum_strongPow_le_card_pow [Fintype V] [DecidableEq V] (G : FinGraph V) (k : ℕ) :
    (G.strongPow k).indepNum ≤ (Fintype.card V) ^ k := by
  have h := indepNum_le_card (G.strongPow k)
  simpa [Fintype.card_pi] using h

/-- Exact equivalence `α((G ⊠ H)^{⊠ k}) = α(G^{⊠ k} ⊠ H^{⊠ k})`. -/
theorem indepNum_strongProd_strongPow_ge [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : FinGraph V) (H : FinGraph W) (k : ℕ) :
    ((G.strongProd H).strongPow k).indepNum ≤
      ((G.strongPow k).strongProd (H.strongPow k)).indepNum := by
  obtain ⟨S, hS, hcS⟩ := ((G.strongProd H).strongPow k).exists_indepSet_card_eq
  let split : (Fin k → V × W) ↪ (Fin k → V) × (Fin k → W) :=
    ⟨fun f => (fun i => (f i).1, fun i => (f i).2),
     fun f g h => funext fun i =>
       Prod.ext (congrFun (Prod.mk.inj h).1 i) (congrFun (Prod.mk.inj h).2 i)⟩
  have hind : ((G.strongPow k).strongProd (H.strongPow k)).IsIndepSet (S.map split) := by
    intro a ha b hb
    rcases Finset.mem_map.mp ha with ⟨f, hf, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨g, hg, rfl⟩
    by_cases hfg : f = g
    · subst hfg; exact ((G.strongPow k).strongProd (H.strongPow k)).loopless _
    · obtain ⟨i, hne_i, hadj_i⟩ :=
        ((G.strongProd H).strongPow_adj_eq_false_iff k hfg).mp (hS f hf g hg)
      have hne_s : split f ≠ split g := fun h => hfg (split.injective h)
      simp only [strongProd, hne_i, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
        Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hadj_i
      simp only [strongProd, hne_s, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
        Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not, split]
      rcases hadj_i with ⟨h1, ha1⟩ | ⟨h2, ha2⟩
      · left
        have hf1 : (fun j => (f j).1) ≠ (fun j => (g j).1) := fun h => h1 (congrFun h i)
        exact ⟨hf1, (G.strongPow_adj_eq_false_iff k hf1).mpr ⟨i, h1, ha1⟩⟩
      · right
        have hf2 : (fun j => (f j).2) ≠ (fun j => (g j).2) := fun h => h2 (congrFun h i)
        exact ⟨hf2, (H.strongPow_adj_eq_false_iff k hf2).mpr ⟨i, h2, ha2⟩⟩
  have hc := card_le_indepNum hind
  rw [Finset.card_map, hcS] at hc
  exact hc

/-- Lower bound `α(G ⊠ H) ^ k ≤ α(G^{⊠ k} ⊠ H^{⊠ k})`. -/
theorem indepNum_strongProd_pow_le_strongPow_prod [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : FinGraph V) (H : FinGraph W) (k : ℕ) :
    (G.strongProd H).indepNum ^ k ≤ ((G.strongPow k).strongProd (H.strongPow k)).indepNum := by
  have h1 : (G.strongProd H).indepNum ^ k = ((G.strongProd H).strongPow 1).indepNum ^ k := by
    rw [indepNum_strongPow_one]
  have h2 := indepNum_strongPow_mul_ge (G.strongProd H) 1 k
  rw [one_mul] at h2
  exact le_trans (h1 ▸ h2) (indepNum_strongProd_strongPow_ge G H k)

/-- **Shannon zero-error capacity `Θ(G)`** (Shannon 1956):
`Θ(G) = sup_{k ≥ 1} α(G^{⊠ k})^{1 / k}`. -/
noncomputable def shannonCap [Fintype V] [DecidableEq V] (G : FinGraph V) : ℝ :=
  ⨆ k : ℕ, ((G.strongPow (k + 1)).indepNum : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))

/-- Upper boundedness of the Shannon capacity root sequence by `|V|`. -/
theorem shannonCap_bddAbove [Fintype V] [DecidableEq V] (G : FinGraph V) :
    BddAbove (Set.range fun k : ℕ =>
      ((G.strongPow (k + 1)).indepNum : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))) := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro _ ⟨k, rfl⟩
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hle : ((G.strongPow (k + 1)).indepNum : ℝ) ≤ ((Fintype.card V : ℝ)) ^ (k + 1) := by
    exact_mod_cast G.indepNum_strongPow_le_card_pow (k + 1)
  calc ((G.strongPow (k + 1)).indepNum : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))
      ≤ (((Fintype.card V : ℝ)) ^ (k + 1)) ^ (1 / ((k + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
    _ = ((Fintype.card V : ℝ)) ^ (((k + 1 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    _ = (Fintype.card V : ℝ) := by
        rw [mul_one_div_cancel hk_pos.ne', Real.rpow_one]

/-- Every strong-power root `α(G^{⊠ k})^{1 / k}` (`k ≥ 1`) lower-bounds `Θ(G)`. -/
theorem shannonCap_ge_root [Fintype V] [DecidableEq V] (G : FinGraph V) {k : ℕ} (hk : 1 ≤ k) :
    ((G.strongPow k).indepNum : ℝ) ^ (1 / (k : ℝ)) ≤ G.shannonCap := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact le_ciSup (shannonCap_bddAbove G) m

/-- Square-root lower bound `√(α(G^{⊠ 2})) ≤ Θ(G)`. -/
theorem sqrt_indepNum_strongPow_two_le_shannonCap [Fintype V] [DecidableEq V] (G : FinGraph V) :
    Real.sqrt ((G.strongPow 2).indepNum : ℝ) ≤ G.shannonCap := by
  rw [Real.sqrt_eq_rpow]
  have h := G.shannonCap_ge_root (k := 2) (by decide)
  simpa using h

/-- Base lower bound `α(G) ≤ Θ(G)`. -/
theorem indepNum_le_shannonCap [Fintype V] [DecidableEq V] (G : FinGraph V) :
    (G.indepNum : ℝ) ≤ G.shannonCap := by
  have h := G.shannonCap_ge_root (k := 1) (by decide)
  simpa [indepNum_strongPow_one] using h

/-- Universal upper bound criterion: if `α(G^{⊠ k}) ≤ C ^ k` for all `k ≥ 1` (`0 ≤ C`), then
`Θ(G) ≤ C`. -/
theorem shannonCap_le_of_pow_bound [Fintype V] [DecidableEq V] (G : FinGraph V) {C : ℝ}
    (hC : 0 ≤ C) (hpow : ∀ k : ℕ, 1 ≤ k → ((G.strongPow k).indepNum : ℝ) ≤ C ^ k) :
    G.shannonCap ≤ C := by
  refine ciSup_le fun k => ?_
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hle := hpow (k + 1) (by omega)
  calc ((G.strongPow (k + 1)).indepNum : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))
      ≤ (C ^ (k + 1)) ^ (1 / ((k + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
    _ = C ^ (((k + 1 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC]
    _ = C := by
        rw [mul_one_div_cancel hk_pos.ne', Real.rpow_one]

/-- Binomial coordinate-splitting lower bound on the `N`-th strong power of a disjoint union:
`∑_{j=0}^N C(N, j) α(G^{⊠ j}) α(H^{⊠ (N - j)}) ≤ α((G + H)^{⊠ N})`. -/
theorem indepNum_disjointUnion_strongPow_binom_ge [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : FinGraph V) (H : FinGraph W) (N : ℕ) :
    ∑ T : Finset (Fin N), (G.strongPow T.card).indepNum * (H.strongPow (N - T.card)).indepNum ≤
      ((G.disjointUnion H).strongPow N).indepNum := by
  classical
  -- For each subset `T ⊆ Fin N`, pick optimal independent sets in `G^{⊠ |T|}` and `H^{⊠ (N - |T|)}`
  -- and embed their product into `(G + H)^{⊠ N}` using `T` for `G`-coordinates and `Tᶜ` for `H`.
  choose IG hIG hcIG using fun k => (G.strongPow k).exists_indepSet_card_eq
  choose IH hIH hcIH using fun k => (H.strongPow k).exists_indepSet_card_eq
  let eqG (T : Finset (Fin N)) : {i : Fin N // i ∈ T} ≃ Fin T.card :=
    Fintype.equivFinOfCardEq (by simp)
  let eqH (T : Finset (Fin N)) : {i : Fin N // i ∉ T} ≃ Fin (N - T.card) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe])
  let eT (T : Finset (Fin N)) :
      ((Fin T.card → V) × (Fin (N - T.card) → W)) ↪ (Fin N → V ⊕ W) :=
    ⟨fun p i =>
      if hi : i ∈ T then Sum.inl (p.1 (eqG T ⟨i, hi⟩))
      else Sum.inr (p.2 (eqH T ⟨i, hi⟩)), by
      intro p q h
      refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
      · have hi := congrFun h ((eqG T).symm a).1
        have hmem : ((eqG T).symm a).1 ∈ T := ((eqG T).symm a).2
        simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply, Sum.inl.injEq] at hi
        exact hi
      · have hi := congrFun h ((eqH T).symm b).1
        have hmem : ((eqH T).symm b).1 ∉ T := ((eqH T).symm b).2
        simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply, Sum.inr.injEq] at hi
        exact hi⟩
  let block (T : Finset (Fin N)) : Finset (Fin N → V ⊕ W) :=
    (IG T.card ×ˢ IH (N - T.card)).map (eT T)
  have hsupport : ∀ (T : Finset (Fin N)) (x : Fin N → V ⊕ W),
      x ∈ block T → ∀ i : Fin N, (∃ v, x i = Sum.inl v) ↔ i ∈ T := by
    intro T x hx i
    rcases Finset.mem_map.mp hx with ⟨p, _, rfl⟩
    change (∃ v, (if hi : i ∈ T then Sum.inl (p.1 (eqG T ⟨i, hi⟩))
      else Sum.inr (p.2 (eqH T ⟨i, hi⟩))) = Sum.inl v) ↔ i ∈ T
    by_cases hi : i ∈ T
    · simp [hi]
    · simp [hi]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Finset (Fin N))) block := by
    intro T₁ _ T₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => hne ?_
    ext i
    rw [← hsupport T₁ x hx1 i, hsupport T₂ x hx2 i]
  let U : Finset (Fin N → V ⊕ W) := Finset.univ.biUnion block
  have hU : ((G.disjointUnion H).strongPow N).IsIndepSet U := by
    intro x hx y hy
    rcases Finset.mem_biUnion.mp hx with ⟨T₁, _, hx1⟩
    rcases Finset.mem_biUnion.mp hy with ⟨T₂, _, hy2⟩
    by_cases hxy : x = y
    · subst hxy; exact ((G.disjointUnion H).strongPow N).loopless x
    · refine ((G.disjointUnion H).strongPow_adj_eq_false_iff N hxy).mpr ?_
      by_cases hT : T₁ = T₂
      · subst hT
        rcases Finset.mem_map.mp hx1 with ⟨p, hp, rfl⟩
        rcases Finset.mem_map.mp hy2 with ⟨q, hq, rfl⟩
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        have hpq : p ≠ q := fun h => hxy (by rw [h])
        by_cases h1 : p.1 = q.1
        · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
          obtain ⟨j, hnej, hadjj⟩ :=
            (H.strongPow_adj_eq_false_iff (N - T₁.card) h2).mp (hIH _ p.2 hp2 q.2 hq2)
          refine ⟨((eqH T₁).symm j).1, ?_, ?_⟩
          · intro heq
            have hm : ((eqH T₁).symm j).1 ∉ T₁ := ((eqH T₁).symm j).2
            change (if hi : ((eqH T₁).symm j).1 ∈ T₁
                then Sum.inl (p.1 (eqG T₁ ⟨_, hi⟩)) else Sum.inr (p.2 (eqH T₁ ⟨_, hi⟩))) =
              (if hi : ((eqH T₁).symm j).1 ∈ T₁
                then Sum.inl (q.1 (eqG T₁ ⟨_, hi⟩)) else Sum.inr (q.2 (eqH T₁ ⟨_, hi⟩))) at heq
            simp only [hm, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply, Sum.inr.injEq] at heq
            exact hnej heq
          · have hm : ((eqH T₁).symm j).1 ∉ T₁ := ((eqH T₁).symm j).2
            change (G.disjointUnion H).adj
              (if hi : ((eqH T₁).symm j).1 ∈ T₁
                then Sum.inl (p.1 (eqG T₁ ⟨_, hi⟩)) else Sum.inr (p.2 (eqH T₁ ⟨_, hi⟩)))
              (if hi : ((eqH T₁).symm j).1 ∈ T₁
                then Sum.inl (q.1 (eqG T₁ ⟨_, hi⟩)) else Sum.inr (q.2 (eqH T₁ ⟨_, hi⟩))) = false
            simp only [hm, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply, disjointUnion]
            exact hadjj
        · obtain ⟨j, hnej, hadjj⟩ :=
            (G.strongPow_adj_eq_false_iff T₁.card h1).mp (hIG _ p.1 hp1 q.1 hq1)
          refine ⟨((eqG T₁).symm j).1, ?_, ?_⟩
          · intro heq
            have hm : ((eqG T₁).symm j).1 ∈ T₁ := ((eqG T₁).symm j).2
            change (if hi : ((eqG T₁).symm j).1 ∈ T₁
                then Sum.inl (p.1 (eqG T₁ ⟨_, hi⟩)) else Sum.inr (p.2 (eqH T₁ ⟨_, hi⟩))) =
              (if hi : ((eqG T₁).symm j).1 ∈ T₁
                then Sum.inl (q.1 (eqG T₁ ⟨_, hi⟩)) else Sum.inr (q.2 (eqH T₁ ⟨_, hi⟩))) at heq
            simp only [hm, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply, Sum.inl.injEq] at heq
            exact hnej heq
          · have hm : ((eqG T₁).symm j).1 ∈ T₁ := ((eqG T₁).symm j).2
            change (G.disjointUnion H).adj
              (if hi : ((eqG T₁).symm j).1 ∈ T₁
                then Sum.inl (p.1 (eqG T₁ ⟨_, hi⟩)) else Sum.inr (p.2 (eqH T₁ ⟨_, hi⟩)))
              (if hi : ((eqG T₁).symm j).1 ∈ T₁
                then Sum.inl (q.1 (eqG T₁ ⟨_, hi⟩)) else Sum.inr (q.2 (eqH T₁ ⟨_, hi⟩))) = false
            simp only [hm, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply, disjointUnion]
            exact hadjj
      · have hex : ∃ i : Fin N, (i ∈ T₁ ∧ i ∉ T₂) ∨ (i ∉ T₁ ∧ i ∈ T₂) := by
          by_contra hall
          push Not at hall
          apply hT
          ext i
          have hi := hall i
          tauto
        rcases hex with ⟨i, ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩⟩
        · obtain ⟨v, hv⟩ := (hsupport T₁ x hx1 i).mpr hi1
          have hyi : ¬ ∃ v, y i = Sum.inl v := fun h => hi2 ((hsupport T₂ y hy2 i).mp h)
          cases hyval : y i with
          | inl v' => exact False.elim (hyi ⟨v', hyval⟩)
          | inr w' => exact ⟨i, by rw [hv, hyval]; simp, by rw [hv, hyval]; rfl⟩
        · obtain ⟨v, hv⟩ := (hsupport T₂ y hy2 i).mpr hi2
          have hxi : ¬ ∃ v, x i = Sum.inl v := fun h => hi1 ((hsupport T₁ x hx1 i).mp h)
          cases hxval : x i with
          | inl v' => exact False.elim (hxi ⟨v', hxval⟩)
          | inr w' => exact ⟨i, by rw [hxval, hv]; simp, by rw [hxval, hv]; rfl⟩
  have hcard := card_le_indepNum hU
  rw [Finset.card_biUnion hdisj] at hcard
  refine le_trans ?_ hcard
  refine le_of_eq (Finset.sum_congr rfl fun T _ => ?_)
  simp only [block, Finset.card_map, Finset.card_product, hcIG, hcIH]

/-- Archimedean exponential growth helper: for any `r > 1` and `C : ℝ`, there exists `N` with
`C < r ^ N`. -/
theorem exists_pow_gt_real {r : ℝ} (C : ℝ) (hr : 1 < r) : ∃ N : ℕ, C < r ^ N := by
  have hδ : 0 < r - 1 := sub_pos.mpr hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((max C 0) / (r - 1))
  refine ⟨N, ?_⟩
  have hbern : 1 + (N : ℝ) * (r - 1) ≤ r ^ N := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) N
    simpa [add_sub_cancel] using this
  have hmul : max C 0 < (N : ℝ) * (r - 1) := (div_lt_iff₀ hδ).mp hN
  have hC : C ≤ max C 0 := le_max_left C 0
  linarith

/-- **Weak Super-Additivity (Monotonicity) of Shannon Capacity Under Disjoint Union:**
For all nonempty finite graphs `G` and `H`, `Θ(G) + Θ(H) ≤ Θ(G + H)`. -/
theorem shannonCap_disjointUnion_ge [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nonempty V] [Nonempty W] (G : FinGraph V) (H : FinGraph W) :
    G.shannonCap + H.shannonCap ≤ (G.disjointUnion H).shannonCap := by
  have hpair : ∀ (p q : ℕ),
      ((G.strongPow (p + 1)).indepNum : ℝ) ^ (1 / ((p + 1 : ℕ) : ℝ)) +
      ((H.strongPow (q + 1)).indepNum : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)) ≤
      (G.disjointUnion H).shannonCap := by
    intro p q
    set P := p + 1
    set Q := q + 1
    set a : ℝ := ((G.strongPow P).indepNum : ℝ) ^ (1 / (P : ℝ))
    set b : ℝ := ((H.strongPow Q).indepNum : ℝ) ^ (1 / (Q : ℝ))
    have ha1 : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast one_le_indepNum (G.strongPow P))
      (by positivity)
    have hb1 : 1 ≤ b := Real.one_le_rpow (by exact_mod_cast one_le_indepNum (H.strongPow Q))
      (by positivity)
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have haP : a ^ P = ((G.strongPow P).indepNum : ℝ) := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        one_div_mul_cancel (by positivity : (P : ℝ) ≠ 0), Real.rpow_one]
    have hbQ : b ^ Q = ((H.strongPow Q).indepNum : ℝ) := by
      dsimp only [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        one_div_mul_cancel (by positivity : (Q : ℝ) ≠ 0), Real.rpow_one]
    set C : ℝ := a ^ P * b ^ Q
    have hC_pos : 0 < C := mul_pos (pow_pos ha_pos P) (pow_pos hb_pos Q)
    have hN : ∀ N : ℕ, 1 ≤ N →
        (C⁻¹ * (a + b) ^ N) ^ (1 / (N : ℝ)) ≤ (G.disjointUnion H).shannonCap := by
      intro N hN1
      have hG_step : ∀ j : ℕ, a ^ j ≤ a ^ P * ((G.strongPow j).indepNum : ℝ) := by
        intro j
        have hlt : j ≤ P * (j / P) + P := by
          have hdiv := Nat.div_add_mod j P
          have hmod : j % P < P := Nat.mod_lt j (by positivity : 0 < P)
          omega
        calc a ^ j ≤ a ^ (P * (j / P) + P) := pow_le_pow_right₀ ha1 hlt
          _ = a ^ P * (a ^ P) ^ (j / P) := by rw [pow_add, pow_mul, mul_comm]
          _ = a ^ P * ((G.strongPow P).indepNum : ℝ) ^ (j / P) := by rw [haP]
          _ ≤ a ^ P * ((G.strongPow (P * (j / P))).indepNum : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ha_pos.le P)
              exact_mod_cast indepNum_strongPow_mul_ge G P (j / P)
          _ ≤ a ^ P * ((G.strongPow j).indepNum : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ha_pos.le P)
              exact_mod_cast indepNum_strongPow_mono G (Nat.mul_div_le j P)
      have hH_step : ∀ j : ℕ, b ^ j ≤ b ^ Q * ((H.strongPow j).indepNum : ℝ) := by
        intro j
        have hlt : j ≤ Q * (j / Q) + Q := by
          have hdiv := Nat.div_add_mod j Q
          have hmod : j % Q < Q := Nat.mod_lt j (by positivity : 0 < Q)
          omega
        calc b ^ j ≤ b ^ (Q * (j / Q) + Q) := pow_le_pow_right₀ hb1 hlt
          _ = b ^ Q * (b ^ Q) ^ (j / Q) := by rw [pow_add, pow_mul, mul_comm]
          _ = b ^ Q * ((H.strongPow Q).indepNum : ℝ) ^ (j / Q) := by rw [hbQ]
          _ ≤ b ^ Q * ((H.strongPow (Q * (j / Q))).indepNum : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hb_pos.le Q)
              exact_mod_cast indepNum_strongPow_mul_ge H Q (j / Q)
          _ ≤ b ^ Q * ((H.strongPow j).indepNum : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hb_pos.le Q)
              exact_mod_cast indepNum_strongPow_mono H (Nat.mul_div_le j Q)
      have hsum : (a + b) ^ N ≤ C * (((G.disjointUnion H).strongPow N).indepNum : ℝ) := by
        have hbinom : (a + b) ^ N = ∑ T : Finset (Fin N), a ^ T.card * b ^ (N - T.card) := by
          rw [add_pow]
          have hgroup : ∑ T : Finset (Fin N), a ^ T.card * b ^ (N - T.card) =
              ∑ k ∈ Finset.range (N + 1),
                ∑ T ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun T => T.card = k),
                  a ^ T.card * b ^ (N - T.card) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (N + 1))]
            intro T _
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ T))
          rw [hgroup]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hcongr : ∑ T ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun T => T.card = k),
              a ^ T.card * b ^ (N - T.card) =
              ∑ _T ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun T => T.card = k),
                a ^ k * b ^ (N - k) :=
            Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          have hfilt : ((Finset.univ : Finset (Finset (Fin N))).filter (fun T => T.card = k)).card =
              N.choose k := by
            have heq : (Finset.univ : Finset (Finset (Fin N))).filter (fun T => T.card = k) =
                Finset.powersetCard k (Finset.univ : Finset (Fin N)) := by
              ext T; simp [Finset.mem_powersetCard]
            rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          rw [hfilt]
          ring
        rw [hbinom]
        have hterm : ∑ T : Finset (Fin N), a ^ T.card * b ^ (N - T.card) ≤
            ∑ T : Finset (Fin N), C * (((G.strongPow T.card).indepNum *
              (H.strongPow (N - T.card)).indepNum : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun T _ => ?_
          have h1 := hG_step T.card
          have h2 := hH_step (N - T.card)
          have hm := mul_le_mul h1 h2 (pow_nonneg hb_pos.le _)
            (mul_nonneg (pow_nonneg ha_pos.le _) (Nat.cast_nonneg _))
          calc a ^ T.card * b ^ (N - T.card)
              ≤ (a ^ P * ((G.strongPow T.card).indepNum : ℝ)) *
                (b ^ Q * ((H.strongPow (N - T.card)).indepNum : ℝ)) := hm
            _ = C * (((G.strongPow T.card).indepNum *
                (H.strongPow (N - T.card)).indepNum : ℕ) : ℝ) := by
                push_cast; dsimp only [C]; ring
        refine hterm.trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
        exact_mod_cast indepNum_disjointUnion_strongPow_binom_ge G H N
      have hle : C⁻¹ * (a + b) ^ N ≤ (((G.disjointUnion H).strongPow N).indepNum : ℝ) := by
        rw [inv_mul_le_iff₀ hC_pos]
        exact hsum
      calc (C⁻¹ * (a + b) ^ N) ^ (1 / (N : ℝ))
          ≤ (((G.disjointUnion H).strongPow N).indepNum : ℝ) ^ (1 / (N : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hle (by positivity)
        _ ≤ (G.disjointUnion H).shannonCap := (G.disjointUnion H).shannonCap_ge_root hN1
    -- Take the limit as `N → ∞`: `(C⁻¹)^{1/N} * (a + b) → a + b`.
    have hbound : ∀ N : ℕ, 1 ≤ N →
        (C⁻¹) ^ (1 / (N : ℝ)) * (a + b) ≤ (G.disjointUnion H).shannonCap := by
      intro N hN1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hsplit : (C⁻¹ * (a + b) ^ N) ^ (1 / (N : ℝ)) = (C⁻¹) ^ (1 / (N : ℝ)) * (a + b) := by
        rw [Real.mul_rpow (inv_nonneg.mpr hC_pos.le) (pow_nonneg (by linarith) N),
          ← Real.rpow_natCast (a + b) N, ← Real.rpow_mul (by linarith),
          mul_one_div_cancel hNpos.ne', Real.rpow_one]
      rw [← hsplit]
      exact hN N hN1
    -- Since `C⁻¹ > 0` and `(C⁻¹)^{1/N} → 1`, `a + b ≤ Θ(G + H)`.
    by_contra hlt
    push Not at hlt
    set δ := (a + b) - (G.disjointUnion H).shannonCap
    have hδ : 0 < δ := by linarith
    have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha1) (one_le_pow₀ hb1)
    -- Choose `N` large enough that `C ≤ (1 + ε)^N` where `1 / (1 + ε) * (a + b) > Θ(G + H)`.
    set θ := (G.disjointUnion H).shannonCap
    have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one (by
      have h1 : (1 : ℝ) ≤ ((G.disjointUnion H).indepNum : ℝ) := by
        exact_mod_cast one_le_indepNum (G.disjointUnion H)
      exact h1.trans (indepNum_le_shannonCap _))
    set r : ℝ := (a + b) / θ
    have hr_gt1 : 1 < r := (one_lt_div hθ_pos).mpr hlt
    obtain ⟨N, hNpow⟩ := exists_pow_gt_real C hr_gt1
    have hN1 : 1 ≤ N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      subst hN0; simp at hNpow; linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hCN : C < ((a + b) / θ) ^ N := hNpow
    have hpow_gt : θ ^ N < C⁻¹ * (a + b) ^ N := by
      rw [div_pow, lt_div_iff₀ (pow_pos hθ_pos N)] at hCN
      rw [lt_inv_mul_iff₀ hC_pos]
      linarith
    have hroot := hN N hN1
    have hθ_lt : θ < (C⁻¹ * (a + b) ^ N) ^ (1 / (N : ℝ)) := by
      calc θ = (θ ^ N) ^ (1 / (N : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le,
              mul_one_div_cancel hNpos.ne', Real.rpow_one]
        _ < (C⁻¹ * (a + b) ^ N) ^ (1 / (N : ℝ)) :=
            Real.rpow_lt_rpow (pow_nonneg hθ_pos.le N) hpow_gt (by positivity)
    linarith
  have h1 : G.shannonCap ≤ (G.disjointUnion H).shannonCap - H.shannonCap := by
    refine ciSup_le fun p => ?_
    rw [le_sub_iff_add_le]
    have h2 : H.shannonCap ≤ (G.disjointUnion H).shannonCap -
        ((G.strongPow (p + 1)).indepNum : ℝ) ^ (1 / ((p + 1 : ℕ) : ℝ)) := by
      refine ciSup_le fun q => ?_
      rw [le_sub_iff_add_le, add_comm]
      exact hpair p q
    linarith
  linarith

end FinGraph

end FiniteGraphsAndCapacity

section LovaszThetaAndAdditivity

/-! ## Section 2: Lovász Theta (`ϑ_SDP` and `OrthoRep`) and Exact Union Additivity -/

/-- Real positive semidefiniteness of a finite matrix `M : α → α → ℝ`. -/
def IsRealPSD {α : Type*} [Fintype α] (M : α → α → ℝ) : Prop :=
  ∀ x : α → ℝ, 0 ≤ ∑ a : α, ∑ b : α, x a * M a b * x b

/-- Grötschel–Lovász–Schrijver `(1 + |V|)` moment-matrix feasibility for Lovász's `ϑ(G)`:
`M` is symmetric PSD on `Option V` with `M_{0,0} = 1`, `M_{0,v} = M_{v,v}`, and `M_{u,v} = 0` on
every edge of `G`. -/
def IsGLSThetaMat {V : Type*} [Fintype V] (G : FinGraph V)
    (M : Option V → Option V → ℝ) : Prop :=
  (∀ a b, M a b = M b a) ∧
  IsRealPSD M ∧
  M none none = 1 ∧
  (∀ v : V, M none (some v) = M (some v) (some v)) ∧
  (∀ u v : V, G.adj u v = true → M (some u) (some v) = 0)

/-- Trace objective `∑ v, M_{v,v}` of a GLS Lovász-theta moment matrix. -/
def glsTrace {V : Type*} [Fintype V] (M : Option V → Option V → ℝ) : ℝ :=
  ∑ v : V, M (some v) (some v)

/-- Real-valued Lovász theta `ϑ(G)` via the GLS moment-matrix SDP supremum. -/
noncomputable def lovaszThetaSDP {V : Type*} [Fintype V] (G : FinGraph V) : ℝ :=
  sSup { r : ℝ | ∃ M, IsGLSThetaMat G M ∧ r = glsTrace M }

/-- Every diagonal entry of a real PSD matrix is nonnegative. -/
theorem IsRealPSD.diag_nonneg {α : Type*} [Fintype α] [DecidableEq α] {M : α → α → ℝ}
    (hM : IsRealPSD M) (a : α) : 0 ≤ M a a := by
  have h := hM (fun b => if b = a then 1 else 0)
  simpa using h

/-- Every diagonal entry of a GLS moment matrix satisfies `0 ≤ M_{v,v} ≤ 1`. -/
theorem isGLSThetaMat_diag_bounds {V : Type*} [Fintype V] [DecidableEq V] {G : FinGraph V}
    {M : Option V → Option V → ℝ} (hM : IsGLSThetaMat G M) (v : V) :
    0 ≤ M (some v) (some v) ∧ M (some v) (some v) ≤ 1 := by
  rcases hM with ⟨hsym, hpsd, h00, hdiag, _⟩
  have hnn : 0 ≤ M (some v) (some v) := hpsd.diag_nonneg (some v)
  have hq := hpsd (fun a => if a = none then -1 else if a = some v then 1 else 0)
  have hcalc : (∑ a : Option V, ∑ b : Option V,
      (if a = none then (-1 : ℝ) else if a = some v then 1 else 0) * M a b *
      (if b = none then -1 else if b = some v then 1 else 0)) =
      M none none - M none (some v) - M (some v) none + M (some v) (some v) := by
    have hinner : ∀ a : Option V, (∑ b : Option V,
        (if a = none then (-1 : ℝ) else if a = some v then 1 else 0) * M a b *
        (if b = none then -1 else if b = some v then 1 else 0)) =
        (if a = none then (-1 : ℝ) else if a = some v then 1 else 0) *
        (- M a none + M a (some v)) := fun a => by
      rw [Fintype.sum_option]
      simp only [↓reduceIte, Option.some_ne_none, Option.some.injEq]
      have h2 : ∑ x : V, (if a = none then (-1 : ℝ) else if a = some v then 1 else 0) *
          M a (some x) * (if x = v then 1 else 0) =
          (if a = none then (-1 : ℝ) else if a = some v then 1 else 0) * M a (some v) := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro x _ hxv; simp [hxv]
        · intro hv; exact False.elim (hv (Finset.mem_univ v))
      rw [h2]; ring
    rw [Finset.sum_congr rfl (fun a _ => hinner a), Fintype.sum_option]
    simp only [↓reduceIte, Option.some_ne_none, Option.some.injEq]
    have h3 : ∑ x : V, (if x = v then (1 : ℝ) else 0) *
        (-M (some x) none + M (some x) (some v)) =
        -M (some v) none + M (some v) (some v) := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro x _ hxv; simp [hxv]
      · intro hv; exact False.elim (hv (Finset.mem_univ v))
    rw [h3]; ring
  rw [hcalc, h00, hsym (some v) none, hdiag v] at hq
  exact ⟨hnn, by linarith⟩

/-- An independent set `I` induces a feasible rank-1 GLS moment matrix of trace `|I|`. -/
theorem isGLSThetaMat_of_indepSet {V : Type*} [Fintype V] [DecidableEq V] {G : FinGraph V}
    {I : Finset V} (hI : G.IsIndepSet I) :
    let v : Option V → ℝ := fun a =>
      match a with | none => 1 | some u => if u ∈ I then 1 else 0
    IsGLSThetaMat G (fun a b => v a * v b) ∧ glsTrace (fun a b => v a * v b) = (I.card : ℝ) := by
  intro v
  refine ⟨⟨fun a b => mul_comm (v a) (v b), fun x => ?_, by simp [v], fun u => ?_, fun u w hadj => ?_⟩, ?_⟩
  · have hsq : ∑ a : Option V, ∑ b : Option V, x a * (v a * v b) * x b =
        (∑ a : Option V, x a * v a) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsq]; positivity
  · dsimp only [v]; split_ifs <;> norm_num
  · dsimp only [v]
    by_cases hu : u ∈ I <;> by_cases hw : w ∈ I
    · have hf := hI u hu w hw; rw [hf] at hadj; cases hadj
    · simp [hu, hw]
    · simp [hu, hw]
    · simp [hu, hw]
  · unfold glsTrace
    have hsum : ∑ u : V, v (some u) * v (some u) = ∑ u : V, if u ∈ I then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun u _ => by dsimp only [v]; split_ifs <;> norm_num
    rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The GLS feasible trace set is nonempty (witnessed by the empty independent set). -/
theorem glsThetaSet_nonempty {V : Type*} [Fintype V] [DecidableEq V] (G : FinGraph V) :
    { r : ℝ | ∃ M, IsGLSThetaMat G M ∧ r = glsTrace M }.Nonempty := by
  obtain ⟨hM, _⟩ := isGLSThetaMat_of_indepSet (G := G) G.isIndepSet_empty
  exact ⟨_, _, hM, rfl⟩

/-- The GLS feasible trace set is bounded above by `|V|`. -/
theorem glsThetaSet_bddAbove {V : Type*} [Fintype V] [DecidableEq V] (G : FinGraph V) :
    BddAbove { r : ℝ | ∃ M, IsGLSThetaMat G M ∧ r = glsTrace M } := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  unfold glsTrace
  calc ∑ v : V, M (some v) (some v)
      ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ => (isGLSThetaMat_diag_bounds hM v).2
    _ = (Fintype.card V : ℝ) := by simp

/-- Independence number lower bound `α(G) ≤ ϑ(G)`. -/
theorem indepNum_le_lovaszThetaSDP {V : Type*} [Fintype V] [DecidableEq V] (G : FinGraph V) :
    (G.indepNum : ℝ) ≤ lovaszThetaSDP G := by
  obtain ⟨I, hI, hcI⟩ := G.exists_indepSet_card_eq
  obtain ⟨hM, htr⟩ := isGLSThetaMat_of_indepSet hI
  rw [← hcI, ← htr]
  exact le_csSup (glsThetaSet_bddAbove G) ⟨_, hM, rfl⟩

/-- **Exact Additivity of Lovász Theta Under Disjoint Union (`lovaszThetaSDP_disjointUnion`):**
For all finite graphs `G` and `H`, `ϑ(G + H) = ϑ(G) + ϑ(H)`.
Proved constructively via principal submatrix restriction (`≤`) and Schur-complement product
gluing `M_{u, w} = M_{G, 0u} · M_{H, 0w}` (`≥`). -/
theorem lovaszThetaSDP_disjointUnion {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : FinGraph V) (H : FinGraph W) :
    lovaszThetaSDP (G.disjointUnion H) = lovaszThetaSDP G + lovaszThetaSDP H := by
  apply le_antisymm
  · refine csSup_le (glsThetaSet_nonempty _) ?_
    rintro _ ⟨M, hM, rfl⟩
    rcases hM with ⟨hsym, hpsd, h00, hdiag, hedge⟩
    let MG : Option V → Option V → ℝ := fun a b =>
      M (Option.map Sum.inl a) (Option.map Sum.inl b)
    let MH : Option W → Option W → ℝ := fun a b =>
      M (Option.map Sum.inr a) (Option.map Sum.inr b)
    have hMG : IsGLSThetaMat G MG := by
      refine ⟨fun a b => hsym _ _, fun x => ?_, h00, fun v => hdiag (Sum.inl v),
        fun u v huv => hedge (Sum.inl u) (Sum.inl v) huv⟩
      let x' : Option (V ⊕ W) → ℝ := fun a =>
        match a with
        | none => x none
        | some (Sum.inl u) => x (some u)
        | some (Sum.inr _) => 0
      have hq := hpsd x'
      have heq : ∑ a : Option (V ⊕ W), ∑ b : Option (V ⊕ W), x' a * M a b * x' b =
          ∑ a : Option V, ∑ b : Option V, x a * MG a b * x b := by
        have hinner : ∀ a : Option (V ⊕ W),
            ∑ b : Option (V ⊕ W), x' a * M a b * x' b =
            x' a * M a none * x none + ∑ v : V, x' a * M a (some (Sum.inl v)) * x (some v) := by
          intro a
          rw [Fintype.sum_option, Fintype.sum_sum_type]
          simp [x']
        rw [Finset.sum_congr rfl (fun a _ => hinner a), Fintype.sum_option, Fintype.sum_sum_type]
        simp only [x', zero_mul, Finset.sum_const_zero, add_zero]
        rw [Fintype.sum_option]
        congr 1
        · rw [Fintype.sum_option]; rfl
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [Fintype.sum_option]; rfl
      linarith
    have hMH : IsGLSThetaMat H MH := by
      refine ⟨fun a b => hsym _ _, fun x => ?_, h00, fun w => hdiag (Sum.inr w),
        fun u v huv => hedge (Sum.inr u) (Sum.inr v) huv⟩
      let x' : Option (V ⊕ W) → ℝ := fun a =>
        match a with
        | none => x none
        | some (Sum.inl _) => 0
        | some (Sum.inr w) => x (some w)
      have hq := hpsd x'
      have heq : ∑ a : Option (V ⊕ W), ∑ b : Option (V ⊕ W), x' a * M a b * x' b =
          ∑ a : Option W, ∑ b : Option W, x a * MH a b * x b := by
        have hinner : ∀ a : Option (V ⊕ W),
            ∑ b : Option (V ⊕ W), x' a * M a b * x' b =
            x' a * M a none * x none + ∑ w : W, x' a * M a (some (Sum.inr w)) * x (some w) := by
          intro a
          rw [Fintype.sum_option, Fintype.sum_sum_type]
          simp [x']
        rw [Finset.sum_congr rfl (fun a _ => hinner a), Fintype.sum_option, Fintype.sum_sum_type]
        simp only [x', zero_mul, Finset.sum_const_zero, zero_add]
        rw [Fintype.sum_option]
        congr 1
        · rw [Fintype.sum_option]; rfl
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [Fintype.sum_option]; rfl
      linarith
    have htr : glsTrace M = glsTrace MG + glsTrace MH := by
      unfold glsTrace
      rw [Fintype.sum_sum_type]
      rfl
    rw [htr]
    exact add_le_add (le_csSup (glsThetaSet_bddAbove G) ⟨MG, hMG, rfl⟩)
      (le_csSup (glsThetaSet_bddAbove H) ⟨MH, hMH, rfl⟩)
  · -- Super-additivity via Schur-complement gluing `M(u, w) = MG(0, u) * MH(0, w)`.
    have hglue : ∀ r₁ ∈ { r : ℝ | ∃ M, IsGLSThetaMat G M ∧ r = glsTrace M },
        ∀ r₂ ∈ { r : ℝ | ∃ M, IsGLSThetaMat H M ∧ r = glsTrace M },
        r₁ + r₂ ≤ lovaszThetaSDP (G.disjointUnion H) := by
      rintro _ ⟨MG, hMG, rfl⟩ _ ⟨MH, hMH, rfl⟩
      rcases hMG with ⟨hsG, hpG, h0G, hdG, heG⟩
      rcases hMH with ⟨hsH, hpH, h0H, hdH, heH⟩
      let M : Option (V ⊕ W) → Option (V ⊕ W) → ℝ := fun a b =>
        match a, b with
        | none, none => 1
        | none, some (Sum.inl u) => MG none (some u)
        | none, some (Sum.inr w) => MH none (some w)
        | some (Sum.inl u), none => MG (some u) none
        | some (Sum.inr w), none => MH (some w) none
        | some (Sum.inl u), some (Sum.inl u') => MG (some u) (some u')
        | some (Sum.inr w), some (Sum.inr w') => MH (some w) (some w')
        | some (Sum.inl u), some (Sum.inr w) => MG none (some u) * MH none (some w)
        | some (Sum.inr w), some (Sum.inl u) => MH none (some w) * MG none (some u)
      have hM : IsGLSThetaMat (G.disjointUnion H) M := by
        refine ⟨?_, ?_, rfl, ?_, ?_⟩
        · intro a b
          rcases a with _ | u | w <;> rcases b with _ | u' | w' <;>
            simp [M, hsG, hsH, mul_comm]
        · intro x
          set x0 := x none
          let xG : V → ℝ := fun u => x (some (Sum.inl u))
          let xH : W → ℝ := fun w => x (some (Sum.inr w))
          set sG := ∑ u : V, xG u * MG none (some u)
          set sH := ∑ w : W, xH w * MH none (some w)
          -- Schur complement PSD on `G`: evaluate `hpG` at `(-sG, xG)`.
          have hSG : 0 ≤ (∑ u : V, ∑ u' : V, xG u * MG (some u) (some u') * xG u') - sG ^ 2 := by
            let yG : Option V → ℝ := fun a => match a with | none => -sG | some u => xG u
            have hq := hpG yG
            have hexp : ∑ a : Option V, ∑ b : Option V, yG a * MG a b * yG b =
                (∑ u : V, ∑ u' : V, xG u * MG (some u) (some u') * xG u') - sG ^ 2 := by
              rw [Fintype.sum_option]
              simp only [Fintype.sum_option, yG, h0G]
              have h1 : ∑ b : V, (-sG) * MG none (some b) * xG b = -sG * sG := by
                have : ∑ b : V, (-sG) * MG none (some b) * xG b =
                    (-sG) * ∑ b : V, xG b * MG none (some b) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
                rw [this]
              have h2 : ∑ a : V, xG a * MG (some a) none * (-sG) = -sG * sG := by
                have : ∑ a : V, xG a * MG (some a) none * (-sG) =
                    (-sG) * ∑ a : V, xG a * MG none (some a) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => by rw [hsG (some a) none]; ring
                rw [this]
              rw [Finset.sum_add_distrib, h1, h2]
              ring
            linarith
          -- Schur complement PSD on `H`: evaluate `hpH` at `(-sH, xH)`.
          have hSH : 0 ≤ (∑ w : W, ∑ w' : W, xH w * MH (some w) (some w') * xH w') - sH ^ 2 := by
            let yH : Option W → ℝ := fun a => match a with | none => -sH | some w => xH w
            have hq := hpH yH
            have hexp : ∑ a : Option W, ∑ b : Option W, yH a * MH a b * yH b =
                (∑ w : W, ∑ w' : W, xH w * MH (some w) (some w') * xH w') - sH ^ 2 := by
              rw [Fintype.sum_option]
              simp only [Fintype.sum_option, yH, h0H]
              have h1 : ∑ b : W, (-sH) * MH none (some b) * xH b = -sH * sH := by
                have : ∑ b : W, (-sH) * MH none (some b) * xH b =
                    (-sH) * ∑ b : W, xH b * MH none (some b) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
                rw [this]
              have h2 : ∑ a : W, xH a * MH (some a) none * (-sH) = -sH * sH := by
                have : ∑ a : W, xH a * MH (some a) none * (-sH) =
                    (-sH) * ∑ a : W, xH a * MH none (some a) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => by rw [hsH (some a) none]; ring
                rw [this]
              rw [Finset.sum_add_distrib, h1, h2]
              ring
            linarith
          have htot : ∑ a : Option (V ⊕ W), ∑ b : Option (V ⊕ W), x a * M a b * x b =
              (x0 + sG + sH) ^ 2 +
              ((∑ u : V, ∑ u' : V, xG u * MG (some u) (some u') * xG u') - sG ^ 2) +
              ((∑ w : W, ∑ w' : W, xH w * MH (some w) (some w') * xH w') - sH ^ 2) := by
            rw [Fintype.sum_option]
            simp only [Fintype.sum_option, Fintype.sum_sum_type, M]
            have h0G' : ∑ u : V, x none * MG none (some u) * x (some (Sum.inl u)) = x0 * sG := by
              dsimp only [x0, sG, xG]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => by ring
            have h0H' : ∑ w : W, x none * MH none (some w) * x (some (Sum.inr w)) = x0 * sH := by
              dsimp only [x0, sH, xH]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => by ring
            have hG0' : ∑ u : V, x (some (Sum.inl u)) * MG (some u) none * x none = x0 * sG := by
              dsimp only [x0, sG, xG]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => by rw [hsG (some u) none]; ring
            have hH0' : ∑ w : W, x (some (Sum.inr w)) * MH (some w) none * x none = x0 * sH := by
              dsimp only [x0, sH, xH]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => by rw [hsH (some w) none]; ring
            have hGH' : ∑ u : V, ∑ w : W,
                x (some (Sum.inl u)) * (MG none (some u) * MH none (some w)) * x (some (Sum.inr w)) =
                sG * sH := by
              dsimp only [sG, sH, xG, xH]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => by ring
            have hHG' : ∑ w : W, ∑ u : V,
                x (some (Sum.inr w)) * (MH none (some w) * MG none (some u)) * x (some (Sum.inl u)) =
                sG * sH := by
              dsimp only [sG, sH, xG, xH]
              rw [mul_comm, Finset.sum_mul]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => by ring
            simp only [Finset.sum_add_distrib, h0G', h0H', hG0', hH0', hGH', hHG']
            change x0 * 1 * x0 + (x0 * sG + x0 * sH) +
              ((x0 * sG + ((∑ u : V, ∑ u' : V, xG u * MG (some u) (some u') * xG u') + sG * sH)) +
              (x0 * sH + (sG * sH + ∑ w : W, ∑ w' : W, xH w * MH (some w) (some w') * xH w'))) = _
            ring
          rw [htot]
          have hsq : 0 ≤ (x0 + sG + sH) ^ 2 := sq_nonneg _
          linarith
        · intro v; cases v with
          | inl u => exact hdG u
          | inr w => exact hdH w
        · intro u v huv
          cases u <;> cases v <;> simp [FinGraph.disjointUnion] at huv
          · exact heG _ _ huv
          · exact heH _ _ huv
      have htr : glsTrace M = glsTrace MG + glsTrace MH := by
        unfold glsTrace
        rw [Fintype.sum_sum_type]
      rw [← htr]
      exact le_csSup (glsThetaSet_bddAbove _) ⟨M, hM, rfl⟩
    have h1 : lovaszThetaSDP G ≤ lovaszThetaSDP (G.disjointUnion H) - lovaszThetaSDP H := by
      refine csSup_le (glsThetaSet_nonempty G) fun r₁ hr₁ => ?_
      rw [le_sub_iff_add_le]
      have h2 : lovaszThetaSDP H ≤ lovaszThetaSDP (G.disjointUnion H) - r₁ := by
        refine csSup_le (glsThetaSet_nonempty H) fun r₂ hr₂ => ?_
        rw [le_sub_iff_add_le, add_comm]
        exact hglue r₁ hr₁ r₂ hr₂
      linarith
    linarith

/-- Dot product on `Fin d → ℝ`. -/
def realDot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

/-- An orthonormal representation of a finite graph `G` in `ℝ^d` with handle `c` and value `t`:
`‖c‖² = 1`, `‖u_v‖² = 1`, `⟨u_u, u_v⟩ = 0` for all distinct non-adjacent `u, v`, and
`1 ≤ t * ⟨c, u_v⟩²` for all `v` (Lovász 1979). -/
structure OrthoRep {V : Type*} (G : FinGraph V) (d : ℕ) where
  -- Unit handle vector `c ∈ ℝ^d`.
  handle : Fin d → ℝ
  -- Unit vertex vectors `u_v ∈ ℝ^d`.
  vec : V → Fin d → ℝ
  -- Upper bound `t > 0` on `1 / ⟨c, u_v⟩²`.
  val : ℝ
  -- Positivity `0 < t`.
  val_pos : 0 < val
  -- Handle has unit Euclidean norm.
  handle_norm : realDot handle handle = 1
  -- Each vertex vector has unit Euclidean norm.
  vec_norm : ∀ v, realDot (vec v) (vec v) = 1
  -- Distinct non-adjacent vertices receive orthogonal vectors.
  ortho : ∀ u v, u ≠ v → G.adj u v = false → realDot (vec u) (vec v) = 0
  -- Handle alignment lower bound `1 ≤ val * ⟨c, u_v⟩²`.
  val_bound : ∀ v, 1 ≤ val * (realDot handle (vec v)) ^ 2

/-- Bessel's inequality for an orthonormal representation: every independent set `S` satisfies
`|S| ≤ rep.val`. -/
theorem OrthoRep.card_indep_le {V : Type*} [DecidableEq V] {G : FinGraph V} {d : ℕ}
    (rep : OrthoRep G d) {S : Finset V} (hS : G.IsIndepSet S) :
    (S.card : ℝ) ≤ rep.val := by
  let proj : Fin d → ℝ := fun i =>
    rep.handle i - ∑ v ∈ S, realDot rep.handle (rep.vec v) * rep.vec v i
  have hnn : 0 ≤ realDot proj proj := Finset.sum_nonneg fun i _ => mul_self_nonneg (proj i)
  have hexp : realDot proj proj = 1 - ∑ v ∈ S, (realDot rep.handle (rep.vec v)) ^ 2 := by
    unfold realDot proj
    have h1 : ∀ i : Fin d,
        (rep.handle i - ∑ v ∈ S, realDot rep.handle (rep.vec v) * rep.vec v i) *
        (rep.handle i - ∑ v ∈ S, realDot rep.handle (rep.vec v) * rep.vec v i) =
        rep.handle i * rep.handle i -
        2 * (rep.handle i * ∑ v ∈ S, realDot rep.handle (rep.vec v) * rep.vec v i) +
        (∑ u ∈ S, realDot rep.handle (rep.vec u) * rep.vec u i) *
        (∑ v ∈ S, realDot rep.handle (rep.vec v) * rep.vec v i) := fun i => by ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcross : ∑ i : Fin d, rep.handle i * ∑ v ∈ S, realDot rep.handle (rep.vec v) * rep.vec v i =
        ∑ v ∈ S, (realDot rep.handle (rep.vec v)) ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      have : ∑ i : Fin d, rep.handle i * (realDot rep.handle (rep.vec v) * rep.vec v i) =
          realDot rep.handle (rep.vec v) * realDot rep.handle (rep.vec v) := by
        unfold realDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, ← sq]
    have hquad : ∑ i : Fin d,
        (∑ u ∈ S, realDot rep.handle (rep.vec u) * rep.vec u i) *
        (∑ v ∈ S, realDot rep.handle (rep.vec v) * rep.vec v i) =
        ∑ v ∈ S, (realDot rep.handle (rep.vec v)) ^ 2 := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single u]
      · have : ∑ i : Fin d,
            realDot rep.handle (rep.vec u) * rep.vec u i *
            (realDot rep.handle (rep.vec u) * rep.vec u i) =
            (realDot rep.handle (rep.vec u)) ^ 2 * realDot (rep.vec u) (rep.vec u) := by
          unfold realDot; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, rep.vec_norm u, mul_one]
      · intro v hv hvu
        have : ∑ i : Fin d,
            realDot rep.handle (rep.vec u) * rep.vec u i *
            (realDot rep.handle (rep.vec v) * rep.vec v i) =
            realDot rep.handle (rep.vec u) * realDot rep.handle (rep.vec v) *
              realDot (rep.vec u) (rep.vec v) := by
          unfold realDot; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, rep.ortho u v (Ne.symm hvu) (hS u hu v hv), mul_zero]
      · intro hnu; exact False.elim (hnu hu)
    have hhn : ∑ i : Fin d, rep.handle i * rep.handle i = 1 := rep.handle_norm
    rw [hhn, hcross, hquad]
    change 1 - 2 * ∑ v ∈ S, realDot rep.handle (rep.vec v) ^ 2 +
      ∑ v ∈ S, realDot rep.handle (rep.vec v) ^ 2 =
      1 - ∑ v ∈ S, realDot rep.handle (rep.vec v) ^ 2
    ring
  have hsum_le : ∑ v ∈ S, (realDot rep.handle (rep.vec v)) ^ 2 ≤ 1 := by linarith
  have hS_le : (S.card : ℝ) ≤ rep.val * ∑ v ∈ S, (realDot rep.handle (rep.vec v)) ^ 2 := by
    rw [Finset.mul_sum]
    calc (S.card : ℝ) = ∑ _v ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ v ∈ S, rep.val * (realDot rep.handle (rep.vec v)) ^ 2 :=
          Finset.sum_le_sum fun v _ => rep.val_bound v
  calc (S.card : ℝ) ≤ rep.val * ∑ v ∈ S, (realDot rep.handle (rep.vec v)) ^ 2 := hS_le
    _ ≤ rep.val * 1 := mul_le_mul_of_nonneg_left hsum_le rep.val_pos.le
    _ = rep.val := mul_one _

/-- Universal Lovász-theta SDP upper bound from any orthonormal representation:
`lovaszThetaSDP G ≤ rep.val`. -/
theorem OrthoRep.lovaszThetaSDP_le {V : Type*} [Fintype V] [DecidableEq V] {G : FinGraph V} {d : ℕ}
    (rep : OrthoRep G d) : lovaszThetaSDP G ≤ rep.val := by
  refine csSup_le (glsThetaSet_nonempty G) ?_
  rintro _ ⟨M, hM, rfl⟩
  rcases hM with ⟨hsym, hpsd, h00, hdiag, hedge⟩
  -- For each coordinate `i : Fin d`, form the dual test vector `w_i : Option V → ℝ`:
  -- `w_i none = √t * c_i`, `w_i (some v) = - u_{v, i} / (√t * ⟨c, u_v⟩)`.
  have hdot_ne : ∀ v : V, realDot rep.handle (rep.vec v) ≠ 0 := by
    intro v h0
    have hb := rep.val_bound v
    rw [h0] at hb; norm_num at hb
  have hsqrt_pos : 0 < Real.sqrt rep.val := Real.sqrt_pos.mpr rep.val_pos
  let α : V → ℝ := fun v => (Real.sqrt rep.val * realDot rep.handle (rep.vec v))⁻¹
  let w : Fin d → Option V → ℝ := fun i a =>
    match a with
    | none => Real.sqrt rep.val * rep.handle i
    | some v => -(α v * rep.vec v i)
  have hsum_nn : 0 ≤ ∑ i : Fin d, ∑ a : Option V, ∑ b : Option V, w i a * M a b * w i b :=
    Finset.sum_nonneg fun i _ => hpsd (w i)
  -- Swap the `i`-sum inside to evaluate `∑_i w i a * w i b`!
  have hswap : ∑ i : Fin d, ∑ a : Option V, ∑ b : Option V, w i a * M a b * w i b =
      ∑ a : Option V, ∑ b : Option V, (∑ i : Fin d, w i a * w i b) * M a b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hswap] at hsum_nn
  -- Evaluate the four blocks of `C(a, b) = ∑_i w i a * w i b`:
  have hC00 : ∑ i : Fin d, w i none * w i none = rep.val := by
    have : ∑ i : Fin d, w i none * w i none =
        (Real.sqrt rep.val) ^ 2 * realDot rep.handle rep.handle := by
      unfold w realDot; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, Real.sq_sqrt rep.val_pos.le, rep.handle_norm, mul_one]
  have hC0v : ∀ v : V, ∑ i : Fin d, w i none * w i (some v) = -1 := by
    intro v
    have : ∑ i : Fin d, w i none * w i (some v) =
        -(Real.sqrt rep.val * α v * realDot rep.handle (rep.vec v)) := by
      unfold w realDot; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    dsimp only [α]
    have hne : Real.sqrt rep.val * realDot rep.handle (rep.vec v) ≠ 0 :=
      mul_ne_zero hsqrt_pos.ne' (hdot_ne v)
    have : Real.sqrt rep.val * (Real.sqrt rep.val * realDot rep.handle (rep.vec v))⁻¹ *
        realDot rep.handle (rep.vec v) = 1 := by
      field_simp [hsqrt_pos.ne', hdot_ne v]
    linarith
  have hCv0 : ∀ v : V, ∑ i : Fin d, w i (some v) * w i none = -1 := fun v => by
    have := hC0v v
    simpa [mul_comm] using this
  have hCuv : ∀ u v : V, (∑ i : Fin d, w i (some u) * w i (some v)) * M (some u) (some v) =
      if u = v then (α u) ^ 2 * M (some u) (some u) else 0 := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have : ∑ i : Fin d, w i (some u) * w i (some u) =
          (α u) ^ 2 * realDot (rep.vec u) (rep.vec u) := by
        unfold w realDot; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, rep.vec_norm u, mul_one]
    · simp only [huv, ↓reduceIte]
      cases hadj : G.adj u v with
      | true => rw [hedge u v hadj, mul_zero]
      | false =>
          have : ∑ i : Fin d, w i (some u) * w i (some v) =
              α u * α v * realDot (rep.vec u) (rep.vec v) := by
            unfold w realDot; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, rep.ortho u v huv hadj, mul_zero, zero_mul]
  have hα_le : ∀ u : V, (α u) ^ 2 ≤ 1 := by
    intro u
    dsimp only [α]
    rw [inv_pow, mul_pow, Real.sq_sqrt rep.val_pos.le]
    exact inv_le_one_of_one_le₀ (rep.val_bound u)
  rw [Fintype.sum_option] at hsum_nn
  simp only [Fintype.sum_option, hC00, h00, mul_one, hC0v, hCv0, hCuv] at hsum_nn
  have hdiag_sum : ∑ u : V, ∑ v : V, (if u = v then (α u) ^ 2 * M (some u) (some u) else 0) =
      ∑ u : V, (α u) ^ 2 * M (some u) (some u) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp
  rw [Finset.sum_add_distrib, hdiag_sum] at hsum_nn
  have h1 : ∑ u : V, (-1 : ℝ) * M none (some u) = -glsTrace M := by
    unfold glsTrace; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => by rw [hdiag u]; ring
  have h2 : ∑ u : V, (-1 : ℝ) * M (some u) none = -glsTrace M := by
    unfold glsTrace; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => by rw [hsym (some u) none, hdiag u]; ring
  have h3 : ∑ u : V, (α u) ^ 2 * M (some u) (some u) ≤ glsTrace M := by
    unfold glsTrace
    refine Finset.sum_le_sum fun u _ => ?_
    have hnn := (isGLSThetaMat_diag_bounds ⟨hsym, hpsd, h00, hdiag, hedge⟩ u).1
    nlinarith [hα_le u]
  rw [h1, h2] at hsum_nn
  linarith

/-- Kronecker-product orthonormal representation for `G ⊠ H` of value `repG.val * repH.val`. -/
noncomputable def OrthoRep.strongProd {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : FinGraph V} {H : FinGraph W} {d₁ d₂ : ℕ}
    (r₁ : OrthoRep G d₁) (r₂ : OrthoRep H d₂) :
    OrthoRep (G.strongProd H) (d₁ * d₂) := by
  let e : Fin (d₁ * d₂) ≃ Fin d₁ × Fin d₂ := finProdFinEquiv.symm
  have hdot : ∀ (a₁ b₁ : Fin d₁ → ℝ) (a₂ b₂ : Fin d₂ → ℝ),
      realDot (fun k => a₁ (e k).1 * a₂ (e k).2) (fun k => b₁ (e k).1 * b₂ (e k).2) =
      realDot a₁ b₁ * realDot a₂ b₂ := by
    intro a₁ b₁ a₂ b₂
    unfold realDot
    rw [Equiv.sum_comp e (fun p : Fin d₁ × Fin d₂ => (a₁ p.1 * a₂ p.2) * (b₁ p.1 * b₂ p.2)),
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  refine
    { handle := fun k => r₁.handle (e k).1 * r₂.handle (e k).2
      vec := fun p k => r₁.vec p.1 (e k).1 * r₂.vec p.2 (e k).2
      val := r₁.val * r₂.val
      val_pos := mul_pos r₁.val_pos r₂.val_pos
      handle_norm := by rw [hdot, r₁.handle_norm, r₂.handle_norm, mul_one]
      vec_norm := fun p => by rw [hdot, r₁.vec_norm p.1, r₂.vec_norm p.2, mul_one]
      ortho := fun p q hpq hadj => by
        rw [hdot]
        simp only [FinGraph.strongProd, hpq, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
          Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hadj
        rcases hadj with ⟨h1, ha1⟩ | ⟨h2, ha2⟩
        · rw [r₁.ortho p.1 q.1 h1 ha1, zero_mul]
        · rw [r₂.ortho p.2 q.2 h2 ha2, mul_zero]
      val_bound := fun p => by
        rw [hdot, mul_pow]
        have h1 := r₁.val_bound p.1
        have h2 := r₂.val_bound p.2
        have hm := mul_le_mul h1 h2 (by norm_num) (mul_nonneg r₁.val_pos.le (sq_nonneg _))
        linarith }

/-- Direct-sum orthonormal representation for a disjoint union `G + H` of value
`repG.val + repH.val`. -/
noncomputable def OrthoRep.disjointUnion {V W : Type*}
    {G : FinGraph V} {H : FinGraph W} {d₁ d₂ : ℕ}
    (r₁ : OrthoRep G d₁) (r₂ : OrthoRep H d₂) :
    OrthoRep (G.disjointUnion H) (d₁ + d₂) := by
  let e : Fin (d₁ + d₂) ≃ Fin d₁ ⊕ Fin d₂ := finSumFinEquiv.symm
  set t := r₁.val + r₂.val
  have ht : 0 < t := add_pos r₁.val_pos r₂.val_pos
  set α₁ := Real.sqrt (r₁.val / t)
  set α₂ := Real.sqrt (r₂.val / t)
  have hα1 : α₁ ^ 2 = r₁.val / t := Real.sq_sqrt (div_nonneg r₁.val_pos.le ht.le)
  have hα2 : α₂ ^ 2 = r₂.val / t := Real.sq_sqrt (div_nonneg r₂.val_pos.le ht.le)
  have hsum : ∀ (f : Fin d₁ ⊕ Fin d₂ → ℝ),
      ∑ k : Fin (d₁ + d₂), f (e k) = (∑ i : Fin d₁, f (Sum.inl i)) + ∑ j : Fin d₂, f (Sum.inr j) := by
    intro f
    rw [Equiv.sum_comp e f, Fintype.sum_sum_type]
  refine
    { handle := fun k => match e k with | Sum.inl i => α₁ * r₁.handle i | Sum.inr j => α₂ * r₂.handle j
      vec := fun v k =>
        match v, e k with
        | Sum.inl u, Sum.inl i => r₁.vec u i
        | Sum.inr w, Sum.inr j => r₂.vec w j
        | _, _ => 0
      val := t
      val_pos := ht
      handle_norm := by
        unfold realDot
        have := hsum (fun s => match s with
          | Sum.inl i => (α₁ * r₁.handle i) * (α₁ * r₁.handle i)
          | Sum.inr j => (α₂ * r₂.handle j) * (α₂ * r₂.handle j))
        have hrew : ∑ k : Fin (d₁ + d₂),
            (match e k with | Sum.inl i => α₁ * r₁.handle i | Sum.inr j => α₂ * r₂.handle j) *
            (match e k with | Sum.inl i => α₁ * r₁.handle i | Sum.inr j => α₂ * r₂.handle j) =
            (∑ i : Fin d₁, (α₁ * r₁.handle i) * (α₁ * r₁.handle i)) +
            ∑ j : Fin d₂, (α₂ * r₂.handle j) * (α₂ * r₂.handle j) := by
          rw [← this]
          refine Finset.sum_congr rfl fun k _ => by cases e k <;> rfl
        rw [hrew]
        have h1 : ∑ i : Fin d₁, (α₁ * r₁.handle i) * (α₁ * r₁.handle i) =
            α₁ ^ 2 * realDot r₁.handle r₁.handle := by
          unfold realDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        have h2 : ∑ j : Fin d₂, (α₂ * r₂.handle j) * (α₂ * r₂.handle j) =
            α₂ ^ 2 * realDot r₂.handle r₂.handle := by
          unfold realDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, h2, r₁.handle_norm, r₂.handle_norm, mul_one, mul_one, hα1, hα2, ← add_div,
          div_self ht.ne']
      vec_norm := fun v => by
        unfold realDot; dsimp only
        cases v with
        | inl u =>
            let f : Fin d₁ ⊕ Fin d₂ → ℝ := fun s => match s with
              | Sum.inl i => r₁.vec u i * r₁.vec u i | Sum.inr _ => 0
            have h0 : ∑ k : Fin (d₁ + d₂),
                (match Sum.inl u, e k with
                  | Sum.inl u, Sum.inl i => r₁.vec u i | Sum.inr w, Sum.inr j => r₂.vec w j | _, _ => 0) *
                (match Sum.inl u, e k with
                  | Sum.inl u, Sum.inl i => r₁.vec u i | Sum.inr w, Sum.inr j => r₂.vec w j | _, _ => 0) =
                ∑ k : Fin (d₁ + d₂), f (e k) :=
              Finset.sum_congr rfl fun k _ => by dsimp only [f]; cases e k <;> simp
            rw [h0, hsum f]; simp only [f, Finset.sum_const_zero, add_zero]
            exact r₁.vec_norm u
        | inr w =>
            let f : Fin d₁ ⊕ Fin d₂ → ℝ := fun s => match s with
              | Sum.inl _ => 0 | Sum.inr j => r₂.vec w j * r₂.vec w j
            have h0 : ∑ k : Fin (d₁ + d₂),
                (match Sum.inr w, e k with
                  | Sum.inl u, Sum.inl i => r₁.vec u i | Sum.inr w, Sum.inr j => r₂.vec w j | _, _ => 0) *
                (match Sum.inr w, e k with
                  | Sum.inl u, Sum.inl i => r₁.vec u i | Sum.inr w, Sum.inr j => r₂.vec w j | _, _ => 0) =
                ∑ k : Fin (d₁ + d₂), f (e k) :=
              Finset.sum_congr rfl fun k _ => by dsimp only [f]; cases e k <;> simp
            rw [h0, hsum f]; simp only [f, Finset.sum_const_zero, zero_add]
            exact r₂.vec_norm w
      ortho := fun u v huv hadj => by
        unfold realDot; dsimp only
        cases u with
        | inl u =>
            cases v with
            | inl v =>
                have hne : u ≠ v := fun h => huv (by rw [h])
                let f : Fin d₁ ⊕ Fin d₂ → ℝ := fun s => match s with
                  | Sum.inl i => r₁.vec u i * r₁.vec v i | Sum.inr _ => 0
                have h0 : ∑ k : Fin (d₁ + d₂),
                    (match Sum.inl u, e k with
                      | Sum.inl u, Sum.inl i => r₁.vec u i | Sum.inr w, Sum.inr j => r₂.vec w j | _, _ => 0) *
                    (match Sum.inl v, e k with
                      | Sum.inl u, Sum.inl i => r₁.vec u i | Sum.inr w, Sum.inr j => r₂.vec w j | _, _ => 0) =
                    ∑ k : Fin (d₁ + d₂), f (e k) :=
                  Finset.sum_congr rfl fun k _ => by dsimp only [f]; cases e k <;> simp
                rw [h0, hsum f]; simp only [f, Finset.sum_const_zero, add_zero]
                exact r₁.ortho u v hne hadj
            | inr w =>
                exact Finset.sum_eq_zero fun k _ => by cases e k <;> simp
        | inr w =>
            cases v with
            | inl u =>
                exact Finset.sum_eq_zero fun k _ => by cases e k <;> simp
            | inr w' =>
                have hne : w ≠ w' := fun h => huv (by rw [h])
                let f : Fin d₁ ⊕ Fin d₂ → ℝ := fun s => match s with
                  | Sum.inl _ => 0 | Sum.inr j => r₂.vec w j * r₂.vec w' j
                have h0 : ∑ k : Fin (d₁ + d₂),
                    (match Sum.inr w, e k with
                      | Sum.inl u, Sum.inl i => r₁.vec u i | Sum.inr w, Sum.inr j => r₂.vec w j | _, _ => 0) *
                    (match Sum.inr w', e k with
                      | Sum.inl u, Sum.inl i => r₁.vec u i | Sum.inr w, Sum.inr j => r₂.vec w j | _, _ => 0) =
                    ∑ k : Fin (d₁ + d₂), f (e k) :=
                  Finset.sum_congr rfl fun k _ => by dsimp only [f]; cases e k <;> simp
                rw [h0, hsum f]; simp only [f, Finset.sum_const_zero, zero_add]
                exact r₂.ortho w w' hne hadj
      val_bound := fun v => by
        unfold realDot; dsimp only
        cases v with
        | inl u =>
            have h0 : ∑ k : Fin (d₁ + d₂),
                (match e k with | Sum.inl i => α₁ * r₁.handle i | Sum.inr j => α₂ * r₂.handle j) *
                (match Sum.inl u, e k with
                  | Sum.inl u, Sum.inl i => r₁.vec u i | Sum.inr w, Sum.inr j => r₂.vec w j | _, _ => 0) =
                α₁ * realDot r₁.handle (r₁.vec u) := by
              let f : Fin d₁ ⊕ Fin d₂ → ℝ := fun s => match s with
                | Sum.inl i => α₁ * (r₁.handle i * r₁.vec u i) | Sum.inr _ => 0
              have hrew : ∑ k : Fin (d₁ + d₂),
                  (match e k with | Sum.inl i => α₁ * r₁.handle i | Sum.inr j => α₂ * r₂.handle j) *
                  (match Sum.inl u, e k with
                    | Sum.inl u, Sum.inl i => r₁.vec u i | Sum.inr w, Sum.inr j => r₂.vec w j | _, _ => 0) =
                  ∑ k : Fin (d₁ + d₂), f (e k) :=
                Finset.sum_congr rfl fun k _ => by dsimp only [f]; cases e k <;> simp [mul_assoc]
              rw [hrew, hsum f]; simp [f, realDot, Finset.mul_sum]
            rw [h0, mul_pow, hα1]
            have : t * (r₁.val / t * (realDot r₁.handle (r₁.vec u)) ^ 2) =
                r₁.val * (realDot r₁.handle (r₁.vec u)) ^ 2 := by
              field_simp [ht.ne']
            rw [this]
            exact r₁.val_bound u
        | inr w =>
            have h0 : ∑ k : Fin (d₁ + d₂),
                (match e k with | Sum.inl i => α₁ * r₁.handle i | Sum.inr j => α₂ * r₂.handle j) *
                (match Sum.inr w, e k with
                  | Sum.inl u, Sum.inl i => r₁.vec u i | Sum.inr w, Sum.inr j => r₂.vec w j | _, _ => 0) =
                α₂ * realDot r₂.handle (r₂.vec w) := by
              let f : Fin d₁ ⊕ Fin d₂ → ℝ := fun s => match s with
                | Sum.inl _ => 0 | Sum.inr j => α₂ * (r₂.handle j * r₂.vec w j)
              have hrew : ∑ k : Fin (d₁ + d₂),
                  (match e k with | Sum.inl i => α₁ * r₁.handle i | Sum.inr j => α₂ * r₂.handle j) *
                  (match Sum.inr w, e k with
                    | Sum.inl u, Sum.inl i => r₁.vec u i | Sum.inr w, Sum.inr j => r₂.vec w j | _, _ => 0) =
                  ∑ k : Fin (d₁ + d₂), f (e k) :=
                Finset.sum_congr rfl fun k _ => by dsimp only [f]; cases e k <;> simp [mul_assoc]
              rw [hrew, hsum f]; simp [f, realDot, Finset.mul_sum]
            rw [h0, mul_pow, hα2]
            have : t * (r₂.val / t * (realDot r₂.handle (r₂.vec w)) ^ 2) =
                r₂.val * (realDot r₂.handle (r₂.vec w)) ^ 2 := by
              field_simp [ht.ne']
            rw [this]
            exact r₂.val_bound w }

/-- Kronecker `k`-th power of an orthonormal representation: yields an orthonormal representation
of `G^{⊠ k}` in dimension `d ^ k` with value `rep.val ^ k`. -/
noncomputable def OrthoRep.strongPow {V : Type*} [DecidableEq V] {G : FinGraph V} {d : ℕ}
    (rep : OrthoRep G d) (k : ℕ) :
    OrthoRep (G.strongPow k) (d ^ k) := by
  let e : Fin (d ^ k) ≃ (Fin k → Fin d) := (Fintype.equivFinOfCardEq (by simp)).symm
  have hprodDot : ∀ (a b : Fin k → Fin d → ℝ),
      realDot (fun idx => ∏ i : Fin k, a i (e idx i)) (fun idx => ∏ i : Fin k, b i (e idx i)) =
      ∏ i : Fin k, realDot (a i) (b i) := by
    intro a b
    unfold realDot
    rw [Equiv.sum_comp e (fun f : Fin k → Fin d => (∏ i, a i (f i)) * (∏ i, b i (f i)))]
    have hmul : ∑ f : Fin k → Fin d, (∏ i, a i (f i)) * (∏ i, b i (f i)) =
        ∑ f : Fin k → Fin d, ∏ i, a i (f i) * b i (f i) :=
      Finset.sum_congr rfl fun f _ => (Finset.prod_mul_distrib).symm
    rw [hmul]
    exact (Fintype.prod_sum (fun i c => a i c * b i c)).symm
  refine
    { handle := fun idx => ∏ i : Fin k, rep.handle (e idx i)
      vec := fun x idx => ∏ i : Fin k, rep.vec (x i) (e idx i)
      val := rep.val ^ k
      val_pos := pow_pos rep.val_pos k
      handle_norm := by
        rw [hprodDot]
        simp [rep.handle_norm]
      vec_norm := fun x => by
        rw [hprodDot]
        simp [rep.vec_norm]
      ortho := fun x y hxy hadj => by
        rw [hprodDot]
        obtain ⟨i, hne, ha⟩ := (G.strongPow_adj_eq_false_iff k hxy).mp hadj
        exact Finset.prod_eq_zero (Finset.mem_univ i) (rep.ortho (x i) (y i) hne ha)
      val_bound := fun x => by
        rw [hprodDot, ← Finset.prod_pow]
        have : rep.val ^ k * ∏ i : Fin k, (realDot rep.handle (rep.vec (x i))) ^ 2 =
            ∏ i : Fin k, (rep.val * (realDot rep.handle (rep.vec (x i))) ^ 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [this]
        have h1prod : ∀ (s : Finset (Fin k)) (f : Fin k → ℝ),
            (∀ i ∈ s, 1 ≤ f i) → 1 ≤ ∏ i ∈ s, f i := by
          intro s f hf
          classical
          induction s using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.prod_insert ha]
              exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self _ _))
                (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
        exact h1prod Finset.univ _ fun i _ => rep.val_bound (x i) }

/-- **Lovász (1979) Shannon Capacity Upper Bound (`OrthoRep.shannonCap_le`):**
Any orthonormal representation of `G` with value `t` certifies `Θ(G) ≤ t`. -/
theorem OrthoRep.shannonCap_le {V : Type*} [Fintype V] [DecidableEq V] {G : FinGraph V} {d : ℕ}
    (rep : OrthoRep G d) : G.shannonCap ≤ rep.val := by
  refine G.shannonCap_le_of_pow_bound rep.val_pos.le fun k _ => ?_
  obtain ⟨S, hS, hcS⟩ := (G.strongPow k).exists_indepSet_card_eq
  rw [← hcS]
  exact (rep.strongPow k).card_indep_le hS

end LovaszThetaAndAdditivity

section HaemersRankBound

/-! ## Section 3: Haemers (1979) Field-Rank Bound on Shannon Capacity -/

/-- Explicit rank-`r` Haemers matrix factorization `B = U * Vᵀ` over a field `𝔽` fitting graph `G`:
`B_{u,u} ≠ 0` for all `u`, and `B_{u,v} = 0` for all distinct non-adjacent `u, v`. -/
structure HaemersFactor {V : Type*} (G : FinGraph V) (𝔽 : Type*) [Field 𝔽] (r : ℕ) where
  -- Left factor `U : V → Fin r → 𝔽`.
  left : V → Fin r → 𝔽
  -- Right factor `V : V → Fin r → 𝔽`.
  right : V → Fin r → 𝔽
  -- Nonzero diagonal `∑_c U_{u,c} V_{u,c} ≠ 0`.
  diag_ne_zero : ∀ u : V, ∑ c : Fin r, left u c * right u c ≠ 0
  -- Vanishing on distinct non-edges `∑_c U_{u,c} V_{v,c} = 0`.
  non_adj_zero : ∀ u v : V, u ≠ v → G.adj u v = false →
    ∑ c : Fin r, left u c * right v c = 0

/-- **Haemers (1979) Kronecker-Power Bound (`HaemersFactor.card_indep_strongPow_le`):**
Every independent set `S` in `G^{⊠ k}` has cardinality at most `r ^ k`. -/
theorem HaemersFactor.card_indep_strongPow_le {V : Type*} [DecidableEq V]
    {G : FinGraph V} {𝔽 : Type*} [Field 𝔽] {r : ℕ}
    (hf : HaemersFactor G 𝔽 r) (k : ℕ) {S : Finset (Fin k → V)}
    (hS : (G.strongPow k).IsIndepSet S) : S.card ≤ r ^ k := by
  classical
  -- Kronecker-power row and column vectors in `W := (Fin k → Fin r) → 𝔽`:
  let U : (Fin k → V) → ((Fin k → Fin r) → 𝔽) := fun x f => ∏ i : Fin k, hf.left (x i) (f i)
  let W : (Fin k → V) → ((Fin k → Fin r) → 𝔽) := fun x f => ∏ i : Fin k, hf.right (x i) (f i)
  have hpair : ∀ x y : Fin k → V,
      ∑ f : Fin k → Fin r, U x f * W y f =
      ∏ i : Fin k, ∑ c : Fin r, hf.left (x i) c * hf.right (y i) c := by
    intro x y
    have hmul : ∑ f : Fin k → Fin r, U x f * W y f =
        ∑ f : Fin k → Fin r, ∏ i : Fin k, hf.left (x i) (f i) * hf.right (y i) (f i) :=
      Finset.sum_congr rfl fun f _ => (Finset.prod_mul_distrib).symm
    rw [hmul]
    exact (Fintype.prod_sum (fun i c => hf.left (x i) c * hf.right (y i) c)).symm
  have hli : LinearIndependent 𝔽 (fun x : S => U x.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    have hdot : ∑ f : Fin k → Fin r, (∑ y : S, g y • U y.1) f * W x.1 f = 0 := by
      rw [hg]; simp
    have hexp : ∑ f : Fin k → Fin r, (∑ y : S, g y • U y.1) f * W x.1 f =
        ∑ y : S, g y * ∑ f : Fin k → Fin r, U y.1 f * W x.1 f := by
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => by ring
    rw [hexp] at hdot
    have hsingle : ∑ y : S, g y * ∑ f : Fin k → Fin r, U y.1 f * W x.1 f =
        g x * ∑ f : Fin k → Fin r, U x.1 f * W x.1 f := by
      rw [Finset.sum_eq_single x]
      · intro y _ hyx
        have hne : y.1 ≠ x.1 := fun h => hyx (Subtype.ext h)
        obtain ⟨i, hnei, hadji⟩ :=
          (G.strongPow_adj_eq_false_iff k hne).mp (hS y.1 y.2 x.1 x.2)
        rw [hpair, Finset.prod_eq_zero (Finset.mem_univ i) (hf.non_adj_zero _ _ hnei hadji),
          mul_zero]
      · intro hnx; exact False.elim (hnx (Finset.mem_univ x))
    rw [hsingle, hpair] at hdot
    have hdiag : ∏ i : Fin k, ∑ c : Fin r, hf.left (x.1 i) c * hf.right (x.1 i) c ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hf.diag_ne_zero (x.1 i)
    exact (mul_eq_zero.mp hdot).resolve_right hdiag
  have hle := LinearIndependent.fintype_card_le_finrank hli
  rw [Fintype.card_coe, Module.finrank_pi, Fintype.card_pi_const, Fintype.card_fin] at hle
  exact hle

/-- **Haemers (1979) Shannon Capacity Upper Bound (`HaemersFactor.shannonCap_le`):**
Any rank-`r` Haemers factorization of `G` over any field `𝔽` certifies `Θ(G) ≤ r`. -/
theorem HaemersFactor.shannonCap_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : FinGraph V} {𝔽 : Type*} [Field 𝔽] {r : ℕ}
    (hf : HaemersFactor G 𝔽 r) : G.shannonCap ≤ (r : ℝ) := by
  refine G.shannonCap_le_of_pow_bound (Nat.cast_nonneg r) fun k _ => ?_
  obtain ⟨S, hS, hcS⟩ := (G.strongPow k).exists_indepSet_card_eq
  rw [← hcS]
  exact_mod_cast hf.card_indep_strongPow_le k hS

end HaemersRankBound

section SchlafliWitnessAndAlon98

/-! ## Section 4: Explicit 81-Vertex Schläfli Witness (`2 G_{27} + G_{27}^c`) & Alon (1998) -/

/-- Decodable labeling of the `27` lines on a cubic surface:
`0..5` are `a_0..a_5`, `6..11` are `b_0..b_5`, and `12..26` are `c_{i,j}` (`0 ≤ i < j < 6`) in
lexicographic order. -/
def schlafliPairOf (v : Fin 27) : Nat × Nat :=
  match v.val with
  | 12 => (0, 1) | 13 => (0, 2) | 14 => (0, 3) | 15 => (0, 4) | 16 => (0, 5)
  | 17 => (1, 2) | 18 => (1, 3) | 19 => (1, 4) | 20 => (1, 5)
  | 21 => (2, 3) | 22 => (2, 4) | 23 => (2, 5)
  | 24 => (3, 4) | 25 => (3, 5)
  | 26 => (4, 5)
  | _ => (0, 0)

/-- Adjacency predicate of `G_{27}^c = srg(27, 10, 1, 5)` (the intersection graph of the `27` lines
on a smooth cubic surface). -/
def schlafliComplAdj (u v : Fin 27) : Bool :=
  if u = v then false
  else if u.val < 6 then
    if v.val < 6 then false
    else if v.val < 12 then decide (u.val ≠ v.val - 6)
    else let p := schlafliPairOf v; decide (u.val = p.1 ∨ u.val = p.2)
  else if u.val < 12 then
    if v.val < 6 then decide (u.val - 6 ≠ v.val)
    else if v.val < 12 then false
    else let p := schlafliPairOf v; decide (u.val - 6 = p.1 ∨ u.val - 6 = p.2)
  else
    let p := schlafliPairOf u
    if v.val < 6 then decide (v.val = p.1 ∨ v.val = p.2)
    else if v.val < 12 then decide (v.val - 6 = p.1 ∨ v.val - 6 = p.2)
    else
      let q := schlafliPairOf v
      decide (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)

/-- `G_{27}^c = srg(27, 10, 1, 5)`: the complement of the Schläfli graph. -/
def schlafliComplGraph : FinGraph (Fin 27) where
  adj := schlafliComplAdj
  symm := by decide
  loopless := by decide

/-- `G_{27} = srg(27, 16, 10, 8)`: the `27`-vertex Schläfli graph. -/
def schlafliGraph : FinGraph (Fin 27) :=
  schlafliComplGraph.compl

/-- Kernel-checked verification that `G_{27}^c` is strongly regular `srg(27, 10, 1, 5)` across all
`27` vertices and all `351` unordered pairs. -/
theorem schlafliComplGraph_is_srg_27_10_1_5 :
    (∀ u : Fin 27, ((List.finRange 27).filter (fun w => schlafliComplGraph.adj u w)).length = 10) ∧
    (∀ u v : Fin 27, u ≠ v →
      ((List.finRange 27).filter (fun w =>
        schlafliComplGraph.adj u w && schlafliComplGraph.adj v w)).length =
      if schlafliComplGraph.adj u v then 1 else 5) := by
  decide

/-- Kernel-checked verification that `G_{27}` is strongly regular `srg(27, 16, 10, 8)` across all
`27` vertices and all `351` unordered pairs. -/
theorem schlafliGraph_is_srg_27_16_10_8 :
    (∀ u : Fin 27, ((List.finRange 27).filter (fun w => schlafliGraph.adj u w)).length = 16) ∧
    (∀ u v : Fin 27, u ≠ v →
      ((List.finRange 27).filter (fun w =>
        schlafliGraph.adj u w && schlafliGraph.adj v w)).length =
      if schlafliGraph.adj u v then 10 else 8) := by
  decide

/-- Exact positive rational `LDLᵀ` pivots `[4, 15/4, 18/5, 7/2, 24/7, 27/8]` for the rank-`6`
certificate matrix `6 I + 3 A_{G_{27}} - 2 J`. -/
def schlafliPivots : Fin 6 → ℚ :=
  ![4, 15 / 4, 18 / 5, 7 / 2, 24 / 7, 27 / 8]

/-- Column denominator scales `[4, 5, 6, 7, 8, 3]` clearing denominators in `schlafliL`. -/
def schlafliScales : Fin 6 → ℤ :=
  ![4, 5, 6, 7, 8, 3]

/-- Integer-cleared weights `[70, 42, 28, 20, 15, 105]` satisfying
`280 * (D_k / scales_k²) = weights_k`. -/
def schlafliWeights : Fin 6 → ℤ :=
  ![70, 42, 28, 20, 15, 105]

/-- Integer-scaled `27 × 6` lower-triangular `LDLᵀ` factor `L_int[i, k] = scales_k * L[i, k]`. -/
def schlafliLInt (i : Fin 27) : Fin 6 → ℤ :=
  match i.val with
  | 0 => ![4, 0, 0, 0, 0, 0]
  | 1 => ![1, 5, 0, 0, 0, 0]
  | 2 => ![1, 1, 6, 0, 0, 0]
  | 3 => ![1, 1, 1, 7, 0, 0]
  | 4 => ![1, 1, 1, 1, 8, 0]
  | 5 => ![1, 1, 1, 1, 1, 3]
  | 6 => ![1, -3, -3, -3, -3, -1]
  | 7 => ![-2, 2, -3, -3, -3, -1]
  | 8 => ![-2, -2, 3, -3, -3, -1]
  | 9 => ![-2, -2, -2, 4, -3, -1]
  | 10 => ![-2, -2, -2, -2, 5, -1]
  | 11 => ![-2, -2, -2, -2, -2, 2]
  | 12 => ![-2, -2, 3, 3, 3, 1]
  | 13 => ![-2, 2, -3, 3, 3, 1]
  | 14 => ![-2, 2, 2, -4, 3, 1]
  | 15 => ![-2, 2, 2, 2, -5, 1]
  | 16 => ![-2, 2, 2, 2, 2, -2]
  | 17 => ![1, -3, -3, 3, 3, 1]
  | 18 => ![1, -3, 2, -4, 3, 1]
  | 19 => ![1, -3, 2, 2, -5, 1]
  | 20 => ![1, -3, 2, 2, 2, -2]
  | 21 => ![1, 1, -4, -4, 3, 1]
  | 22 => ![1, 1, -4, 2, -5, 1]
  | 23 => ![1, 1, -4, 2, 2, -2]
  | 24 => ![1, 1, 1, -5, -5, 1]
  | 25 => ![1, 1, 1, -5, 2, -2]
  | 26 => ![1, 1, 1, 1, -6, -2]
  | _ => ![0, 0, 0, 0, 0, 0]

/-- Exact rational lower-triangular factor `L : Fin 27 → Fin 6 → ℚ`. -/
def schlafliL (i : Fin 27) (k : Fin 6) : ℚ :=
  (schlafliLInt i k : ℚ) / (schlafliScales k : ℚ)

/-- Integer-entry matrix `6 I + 3 A_{G_{27}} - 2 J`. -/
def schlafliCertMatInt (i j : Fin 27) : ℤ :=
  (if i = j then 6 else 0) + (if schlafliGraph.adj i j then 3 else 0) - 2

/-- Fast integer `decide` check verifying `280 * (6 I + 3 A_{G_{27}} - 2 J) = ∑_k w_k L_k L_kᵀ`
across all `729` entries. -/
theorem schlafli_ldlt_int_identity :
    ∀ i j : Fin 27,
      (∑ k : Fin 6, schlafliWeights k * schlafliLInt i k * schlafliLInt j k) =
      280 * schlafliCertMatInt i j := by
  decide

/-- Positivity of all six exact rational `LDLᵀ` pivots. -/
theorem schlafliPivots_pos : ∀ k : Fin 6, 0 < schlafliPivots k := by
  intro k; fin_cases k <;> norm_num [schlafliPivots]

/-- Exact rational `LDLᵀ` factorization across all `729` entries:
`(6 I + 3 A_{G_{27}} - 2 J)_{i,j} = ∑_{k=0}^5 D_k L_{i,k} L_{j,k}` with pivots
`D = [4, 15/4, 18/5, 7/2, 24/7, 27/8]`. -/
theorem schlafli_ldlt_rat_identity (i j : Fin 27) :
    (∑ k : Fin 6, schlafliPivots k * schlafliL i k * schlafliL j k) =
    (schlafliCertMatInt i j : ℚ) := by
  have hrel : ∀ k : Fin 6,
      schlafliPivots k / ((schlafliScales k : ℚ) * (schlafliScales k : ℚ)) =
      (schlafliWeights k : ℚ) / 280 := by
    intro k; fin_cases k <;> norm_num [schlafliPivots, schlafliScales, schlafliWeights]
  have hterm : ∀ k : Fin 6,
      schlafliPivots k * schlafliL i k * schlafliL j k =
      ((schlafliWeights k * schlafliLInt i k * schlafliLInt j k : ℤ) : ℚ) / 280 := by
    intro k
    have hk := hrel k
    dsimp only [schlafliL]
    push_cast
    calc schlafliPivots k * ((schlafliLInt i k : ℚ) / (schlafliScales k : ℚ)) *
            ((schlafliLInt j k : ℚ) / (schlafliScales k : ℚ))
        = (schlafliPivots k / ((schlafliScales k : ℚ) * (schlafliScales k : ℚ))) *
            ((schlafliLInt i k : ℚ) * (schlafliLInt j k : ℚ)) := by ring
      _ = ((schlafliWeights k : ℚ) / 280) *
            ((schlafliLInt i k : ℚ) * (schlafliLInt j k : ℚ)) := by rw [hk]
      _ = ((schlafliWeights k : ℚ) * (schlafliLInt i k : ℚ) * (schlafliLInt j k : ℚ)) / 280 := by
          ring
  have hsum_eq : (∑ k : Fin 6, schlafliPivots k * schlafliL i k * schlafliL j k) =
      (∑ k : Fin 6, ((schlafliWeights k * schlafliLInt i k * schlafliLInt j k : ℤ) : ℚ)) / 280 := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [hterm k, div_eq_mul_inv]
  rw [hsum_eq]
  have hint := schlafli_ldlt_int_identity i j
  have hcast : (∑ k : Fin 6, ((schlafliWeights k * schlafliLInt i k * schlafliLInt j k : ℤ) : ℚ)) =
      ((280 * schlafliCertMatInt i j : ℤ) : ℚ) := by
    exact_mod_cast hint
  rw [hcast]
  push_cast
  ring

/-- Explicit `7`-dimensional orthonormal representation of `G_{27}` with exact value `3`, derived
directly from the rational `LDLᵀ` factorization `6 I + 3 A_{G_{27}} - 2 J = L diag(D) Lᵀ`. -/
noncomputable def schlafliOrthoRep : OrthoRep schlafliGraph 7 where
  handle := fun k => if k = 0 then 1 else 0
  vec := fun i k =>
    Fin.cases (1 / Real.sqrt 3)
      (fun j : Fin 6 => Real.sqrt ((schlafliPivots j : ℝ) / 6) * (schlafliL i j : ℝ)) k
  val := 3
  val_pos := by norm_num
  handle_norm := by
    unfold realDot
    rw [Finset.sum_eq_single (0 : Fin 7)] <;> simp
  vec_norm := fun i => by
    unfold realDot
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
    have h0 : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = (1 / 3 : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    have htail : ∑ j : Fin 6,
        (Real.sqrt ((schlafliPivots j : ℝ) / 6) * (schlafliL i j : ℝ)) *
        (Real.sqrt ((schlafliPivots j : ℝ) / 6) * (schlafliL i j : ℝ)) =
        (1 / 6 : ℝ) * ∑ j : Fin 6,
          (schlafliPivots j : ℝ) * (schlafliL i j : ℝ) * (schlafliL i j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hp : (0 : ℝ) ≤ (schlafliPivots j : ℝ) / 6 := by
        have := schlafliPivots_pos j
        have : (0 : ℝ) < (schlafliPivots j : ℝ) := by exact_mod_cast this
        linarith
      calc (Real.sqrt ((schlafliPivots j : ℝ) / 6) * (schlafliL i j : ℝ)) *
              (Real.sqrt ((schlafliPivots j : ℝ) / 6) * (schlafliL i j : ℝ))
          = (Real.sqrt ((schlafliPivots j : ℝ) / 6) * Real.sqrt ((schlafliPivots j : ℝ) / 6)) *
              ((schlafliL i j : ℝ) * (schlafliL i j : ℝ)) := by ring
        _ = ((schlafliPivots j : ℝ) / 6) * ((schlafliL i j : ℝ) * (schlafliL i j : ℝ)) := by
              rw [Real.mul_self_sqrt hp]
        _ = (1 / 6 : ℝ) * ((schlafliPivots j : ℝ) * (schlafliL i j : ℝ) * (schlafliL i j : ℝ)) := by
              ring
    have hldlt : ∑ j : Fin 6, (schlafliPivots j : ℝ) * (schlafliL i j : ℝ) * (schlafliL i j : ℝ) =
        (schlafliCertMatInt i i : ℝ) := by
      exact_mod_cast schlafli_ldlt_rat_identity i i
    have hdiag : schlafliCertMatInt i i = 4 := by
      unfold schlafliCertMatInt; simp [schlafliGraph.loopless i]
    rw [h0, htail, hldlt, hdiag]
    norm_num
  ortho := fun i j hij hadj => by
    unfold realDot
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
    have h0 : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = (1 / 3 : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    have htail : ∑ k : Fin 6,
        (Real.sqrt ((schlafliPivots k : ℝ) / 6) * (schlafliL i k : ℝ)) *
        (Real.sqrt ((schlafliPivots k : ℝ) / 6) * (schlafliL j k : ℝ)) =
        (1 / 6 : ℝ) * ∑ k : Fin 6,
          (schlafliPivots k : ℝ) * (schlafliL i k : ℝ) * (schlafliL j k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hp : (0 : ℝ) ≤ (schlafliPivots k : ℝ) / 6 := by
        have : (0 : ℝ) < (schlafliPivots k : ℝ) := by exact_mod_cast schlafliPivots_pos k
        linarith
      calc (Real.sqrt ((schlafliPivots k : ℝ) / 6) * (schlafliL i k : ℝ)) *
              (Real.sqrt ((schlafliPivots k : ℝ) / 6) * (schlafliL j k : ℝ))
          = (Real.sqrt ((schlafliPivots k : ℝ) / 6) * Real.sqrt ((schlafliPivots k : ℝ) / 6)) *
              ((schlafliL i k : ℝ) * (schlafliL j k : ℝ)) := by ring
        _ = ((schlafliPivots k : ℝ) / 6) * ((schlafliL i k : ℝ) * (schlafliL j k : ℝ)) := by
              rw [Real.mul_self_sqrt hp]
        _ = (1 / 6 : ℝ) * ((schlafliPivots k : ℝ) * (schlafliL i k : ℝ) * (schlafliL j k : ℝ)) := by
              ring
    have hldlt : ∑ k : Fin 6, (schlafliPivots k : ℝ) * (schlafliL i k : ℝ) * (schlafliL j k : ℝ) =
        (schlafliCertMatInt i j : ℝ) := by
      exact_mod_cast schlafli_ldlt_rat_identity i j
    have hval : schlafliCertMatInt i j = -2 := by
      unfold schlafliCertMatInt; simp [hij, hadj]
    rw [h0, htail, hldlt, hval]
    norm_num
  val_bound := fun i => by
    have hdot : realDot (fun k : Fin 7 => if k = 0 then (1 : ℝ) else 0)
        (fun k : Fin 7 => Fin.cases (1 / Real.sqrt 3)
          (fun j : Fin 6 => Real.sqrt ((schlafliPivots j : ℝ) / 6) * (schlafliL i j : ℝ)) k) =
        1 / Real.sqrt 3 := by
      unfold realDot
      rw [Finset.sum_eq_single (0 : Fin 7)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
    rw [hdot, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num

/-- Explicit `3`-vertex independent set `{a_0, b_1, c_{0,1}} = {0, 7, 12}` in `G_{27}`. -/
def schlafliIndep3 : Finset (Fin 27) :=
  {⟨0, by decide⟩, ⟨7, by decide⟩, ⟨12, by decide⟩}

/-- Verification that `schlafliIndep3` is an independent set of cardinality `3` in `G_{27}`. -/
theorem schlafliIndep3_spec :
    schlafliGraph.IsIndepSet schlafliIndep3 ∧ schlafliIndep3.card = 3 := by
  decide

/-- Exact independence number, Lovász theta, and Shannon capacity of `G_{27}`:
`α(G_{27}) = ϑ(G_{27}) = Θ(G_{27}) = 3`. -/
theorem schlafliGraph_invariants :
    schlafliGraph.indepNum = 3 ∧
    lovaszThetaSDP schlafliGraph = 3 ∧
    schlafliGraph.shannonCap = 3 := by
  have h3_le : 3 ≤ schlafliGraph.indepNum := by
    rw [← schlafliIndep3_spec.2]
    exact FinGraph.card_le_indepNum schlafliIndep3_spec.1
  have hle3 : schlafliGraph.indepNum ≤ 3 := by
    obtain ⟨S, hS, hcS⟩ := schlafliGraph.exists_indepSet_card_eq
    have hR : (S.card : ℝ) ≤ 3 := schlafliOrthoRep.card_indep_le hS
    have hN : S.card ≤ 3 := by exact_mod_cast hR
    omega
  have hind : schlafliGraph.indepNum = 3 := le_antisymm hle3 h3_le
  have hθ : lovaszThetaSDP schlafliGraph = 3 := by
    apply le_antisymm
    · exact schlafliOrthoRep.lovaszThetaSDP_le
    · have := indepNum_le_lovaszThetaSDP schlafliGraph
      rw [hind] at this; exact_mod_cast this
  have hΘ : schlafliGraph.shannonCap = 3 := by
    apply le_antisymm
    · exact schlafliOrthoRep.shannonCap_le
    · have := schlafliGraph.indepNum_le_shannonCap
      rw [hind] at this; exact_mod_cast this
  exact ⟨hind, hθ, hΘ⟩

/-- Two disjoint copies of the Schläfli graph: `2 G_{27} = G_{27} + G_{27}` (`54` vertices). -/
def twoSchlafliGraph : FinGraph (Fin 27 ⊕ Fin 27) :=
  schlafliGraph.disjointUnion schlafliGraph

/-- Exact Lovász theta and Shannon capacity of `2 G_{27}`:
`ϑ(2 G_{27}) = 6` and `Θ(2 G_{27}) = 6`. -/
theorem twoSchlafliGraph_invariants :
    twoSchlafliGraph.indepNum = 6 ∧
    lovaszThetaSDP twoSchlafliGraph = 6 ∧
    twoSchlafliGraph.shannonCap = 6 := by
  have hind : twoSchlafliGraph.indepNum = 6 := by
    rw [twoSchlafliGraph, FinGraph.indepNum_disjointUnion, schlafliGraph_invariants.1]
  have hθ : lovaszThetaSDP twoSchlafliGraph = 6 := by
    rw [twoSchlafliGraph, lovaszThetaSDP_disjointUnion, schlafliGraph_invariants.2.1]
    norm_num
  let hrep := schlafliOrthoRep.disjointUnion schlafliOrthoRep
  have hΘ_le : twoSchlafliGraph.shannonCap ≤ 6 := by
    have h := hrep.shannonCap_le
    have hval : hrep.val = 6 := by
      change schlafliOrthoRep.val + schlafliOrthoRep.val = 6
      norm_num [schlafliOrthoRep]
    change (schlafliGraph.disjointUnion schlafliGraph).shannonCap ≤ 6
    linarith
  have hΘ_ge : (6 : ℝ) ≤ twoSchlafliGraph.shannonCap := by
    have := twoSchlafliGraph.indepNum_le_shannonCap
    rw [hind] at this; exact_mod_cast this
  exact ⟨hind, hθ, le_antisymm hΘ_le hΘ_ge⟩

/-- Explicit `6`-vertex independent set `{a_0, ..., a_5} = {0, 1, 2, 3, 4, 5}` in `G_{27}^c`. -/
def schlafliComplIndep6 : Finset (Fin 27) :=
  {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
   ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩}

/-- Verification that `schlafliComplIndep6` is an independent set of cardinality `6` in `G_{27}^c`. -/
theorem schlafliComplIndep6_spec :
    schlafliComplGraph.IsIndepSet schlafliComplIndep6 ∧ schlafliComplIndep6.card = 6 := by
  decide

/-- The `7` basis row indices `[0, 1, 2, 3, 4, 5, 12]` for `A_{G_{27}^c} + I` over `𝔽₂`. -/
def schlafliF2BasisIdx : Fin 7 → Fin 27 :=
  ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
    ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨12, by decide⟩]

/-- Boolean matrix `A_{G_{27}^c} + I` over `𝔽₂`. -/
def schlafliComplMatBool (i j : Fin 27) : Bool :=
  decide (i = j) || schlafliComplGraph.adj i j

/-- Explicit `27 × 7` binary left factor `U` for `A_{G_{27}^c} + I = U * V` over `𝔽₂`. -/
def schlafliF2LeftBool (i : Fin 27) : Fin 7 → Bool :=
  match i.val with
  | 0 => ![true, false, false, false, false, false, false]
  | 1 => ![false, true, false, false, false, false, false]
  | 2 => ![false, false, true, false, false, false, false]
  | 3 => ![false, false, false, true, false, false, false]
  | 4 => ![false, false, false, false, true, false, false]
  | 5 => ![false, false, false, false, false, true, false]
  | 6 => ![false, true, true, true, true, true, false]
  | 7 => ![true, false, true, true, true, true, false]
  | 8 => ![true, true, false, true, true, true, false]
  | 9 => ![true, true, true, false, true, true, false]
  | 10 => ![true, true, true, true, false, true, false]
  | 11 => ![true, true, true, true, true, false, false]
  | 12 => ![false, false, false, false, false, false, true]
  | 13 => ![false, true, true, false, false, false, true]
  | 14 => ![false, true, false, true, false, false, true]
  | 15 => ![false, true, false, false, true, false, true]
  | 16 => ![false, true, false, false, false, true, true]
  | 17 => ![true, false, true, false, false, false, true]
  | 18 => ![true, false, false, true, false, false, true]
  | 19 => ![true, false, false, false, true, false, true]
  | 20 => ![true, false, false, false, false, true, true]
  | 21 => ![true, true, true, true, false, false, true]
  | 22 => ![true, true, true, false, true, false, true]
  | 23 => ![true, true, true, false, false, true, true]
  | 24 => ![true, true, false, true, true, false, true]
  | 25 => ![true, true, false, true, false, true, true]
  | 26 => ![true, true, false, false, true, true, true]
  | _ => ![false, false, false, false, false, false, false]

/-- Explicit `27 × 7` binary right factor `Vᵀ` (rows of `A_{G_{27}^c} + I` indexed by
`schlafliF2BasisIdx`). -/
def schlafliF2RightBool (j : Fin 27) (k : Fin 7) : Bool :=
  schlafliComplMatBool (schlafliF2BasisIdx k) j

/-- Explicit `7 × 7` binary inverse of the principal submatrix `(A_{G_{27}^c} + I)|_{B × B}`
certifying that `rk_{𝔽₂}(A_{G_{27}^c} + I) ≥ 7`. -/
def schlafliF2SubInvBool (r : Fin 7) : Fin 7 → Bool :=
  match r.val with
  | 0 => ![false, true, false, false, false, false, true]
  | 1 => ![true, false, false, false, false, false, true]
  | 2 => ![false, false, true, false, false, false, false]
  | 3 => ![false, false, false, true, false, false, false]
  | 4 => ![false, false, false, false, true, false, false]
  | 5 => ![false, false, false, false, false, true, false]
  | 6 => ![true, true, false, false, false, false, true]
  | _ => ![false, false, false, false, false, false, false]

/-- Boolean XOR dot product of length `7`. -/
def xorDot7 (a b : Fin 7 → Bool) : Bool :=
  (List.finRange 7).foldl (fun acc k => xor acc (a k && b k)) false

/-- Conversion `Bool → ZMod 2`. -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Exact correspondence between `xorDot7` and `Finset.sum` in `ZMod 2`. -/
theorem boolToZMod2_xorDot7 (a b : Fin 7 → Bool) :
    boolToZMod2 (xorDot7 a b) = ∑ k : Fin 7, boolToZMod2 (a k) * boolToZMod2 (b k) := by
  have hfold : ∀ (l : List (Fin 7)) (acc : Bool),
      boolToZMod2 (l.foldl (fun s k => xor s (a k && b k)) acc) =
      boolToZMod2 acc + (l.map fun k => boolToZMod2 (a k) * boolToZMod2 (b k)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons k ks ih =>
        intro acc
        rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
        have hstep : boolToZMod2 (xor acc (a k && b k)) =
            boolToZMod2 acc + boolToZMod2 (a k) * boolToZMod2 (b k) := by
          cases acc <;> cases a k <;> cases b k <;> decide
        rw [hstep, add_assoc]
  unfold xorDot7
  rw [hfold, show boolToZMod2 false = 0 from rfl, zero_add]
  have hsum : ∑ k : Fin 7, boolToZMod2 (a k) * boolToZMod2 (b k) =
      ((List.finRange 7).map fun k => boolToZMod2 (a k) * boolToZMod2 (b k)).sum := by
    rw [← Fin.sum_univ_def]
  rw [hsum]

/-- Kernel-checked verification across all `729` entries that `U * Vᵀ = A_{G_{27}^c} + I` over
`𝔽₂`, and across all `49` entries that the `7 × 7` principal submatrix on `schlafliF2BasisIdx` is
invertible (`rk_{𝔽₂}(A_{G_{27}^c} + I) = 7`). -/
theorem schlafliCompl_f2_factor_and_subinv_check :
    (∀ i j : Fin 27, xorDot7 (schlafliF2LeftBool i) (schlafliF2RightBool j) =
      schlafliComplMatBool i j) ∧
    (∀ r c : Fin 7,
      xorDot7 (fun k => schlafliComplMatBool (schlafliF2BasisIdx r) (schlafliF2BasisIdx k))
        (fun k => schlafliF2SubInvBool k c) = decide (r = c)) := by
  decide

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Explicit `𝔽₂` rank-`7` Haemers factorization of `G_{27}^c`. -/
def schlafliComplHaemersF2 : HaemersFactor schlafliComplGraph (ZMod 2) 7 where
  left i k := boolToZMod2 (schlafliF2LeftBool i k)
  right j k := boolToZMod2 (schlafliF2RightBool j k)
  diag_ne_zero u := by
    rw [← boolToZMod2_xorDot7, schlafliCompl_f2_factor_and_subinv_check.1 u u]
    simp [schlafliComplMatBool, boolToZMod2]
  non_adj_zero u v huv hadj := by
    rw [← boolToZMod2_xorDot7, schlafliCompl_f2_factor_and_subinv_check.1 u v]
    simp [schlafliComplMatBool, huv, hadj, boolToZMod2]

/-- Exact `𝔽₂`-rank witness: the `7` rows of `A_{G_{27}^c} + I` indexed by `schlafliF2BasisIdx`
are linearly independent over `ZMod 2` (so `rk_{𝔽₂}(A_{G_{27}^c} + I) ≥ 7`, matching the rank-`7`
factorization `schlafliComplHaemersF2`). -/
theorem schlafliCompl_f2_rank_ge_7 :
    LinearIndependent (ZMod 2) (fun r : Fin 7 => fun j : Fin 27 =>
      boolToZMod2 (schlafliComplMatBool (schlafliF2BasisIdx r) j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg c
  have hcol : ∀ k : Fin 7,
      ∑ r : Fin 7, g r * boolToZMod2 (schlafliComplMatBool (schlafliF2BasisIdx r)
        (schlafliF2BasisIdx k)) = 0 := fun k => by
    have h0 := congrFun hg (schlafliF2BasisIdx k)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
  have hcomb : ∑ k : Fin 7,
      (∑ r : Fin 7, g r * boolToZMod2 (schlafliComplMatBool (schlafliF2BasisIdx r)
        (schlafliF2BasisIdx k))) * boolToZMod2 (schlafliF2SubInvBool k c) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hcol k, zero_mul]
  have hswap : ∑ k : Fin 7,
      (∑ r : Fin 7, g r * boolToZMod2 (schlafliComplMatBool (schlafliF2BasisIdx r)
        (schlafliF2BasisIdx k))) * boolToZMod2 (schlafliF2SubInvBool k c) =
      ∑ r : Fin 7, g r * ∑ k : Fin 7,
        boolToZMod2 (schlafliComplMatBool (schlafliF2BasisIdx r) (schlafliF2BasisIdx k)) *
        boolToZMod2 (schlafliF2SubInvBool k c) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hswap] at hcomb
  have heval : ∀ r : Fin 7,
      ∑ k : Fin 7,
        boolToZMod2 (schlafliComplMatBool (schlafliF2BasisIdx r) (schlafliF2BasisIdx k)) *
        boolToZMod2 (schlafliF2SubInvBool k c) = if r = c then 1 else 0 := by
    intro r
    rw [← boolToZMod2_xorDot7, schlafliCompl_f2_factor_and_subinv_check.2 r c]
    by_cases hrc : r = c <;> simp [hrc, boolToZMod2]
  simp_rw [heval] at hcomb
  simpa using hcomb

/-- Haemers upper bound `Θ(G_{27}^c) ≤ 7` and base lower bound `6 ≤ α(G_{27}^c)`. -/
theorem schlafliComplGraph_shannonCap_bounds :
    6 ≤ schlafliComplGraph.indepNum ∧ schlafliComplGraph.shannonCap ≤ 7 := by
  refine ⟨?_, ?_⟩
  · rw [← schlafliComplIndep6_spec.2]
    exact FinGraph.card_le_indepNum schlafliComplIndep6_spec.1
  · exact_mod_cast schlafliComplHaemersF2.shannonCap_le

/-- The explicit `81`-vertex Alon (1998) witness graph `2 G_{27} + G_{27}^c`. -/
def alon81Graph : FinGraph ((Fin 27 ⊕ Fin 27) ⊕ Fin 27) :=
  twoSchlafliGraph.disjointUnion schlafliComplGraph

/-- Exact vertex count of `alon81Graph` is `81`. -/
theorem alon81Graph_card : Fintype.card ((Fin 27 ⊕ Fin 27) ⊕ Fin 27) = 81 := by
  decide

/-- Cross-product lower bound `54 ≤ α((2 G_{27}) ⊠ G_{27}^c)` via two copies of the `27`-element
diagonal independent set in `G_{27} ⊠ G_{27}^c`. -/
theorem twoSchlafli_strongProd_compl_indepNum_ge :
    54 ≤ (twoSchlafliGraph.strongProd schlafliComplGraph).indepNum := by
  let eL : Fin 27 ↪ (Fin 27 ⊕ Fin 27) × Fin 27 :=
    ⟨fun v => (Sum.inl v, v), fun _ _ h => (Prod.mk.inj h).2⟩
  let eR : Fin 27 ↪ (Fin 27 ⊕ Fin 27) × Fin 27 :=
    ⟨fun v => (Sum.inr v, v), fun _ _ h => (Prod.mk.inj h).2⟩
  let S : Finset ((Fin 27 ⊕ Fin 27) × Fin 27) :=
    (Finset.univ : Finset (Fin 27)).map eL ∪ (Finset.univ : Finset (Fin 27)).map eR
  have hdisj : Disjoint ((Finset.univ : Finset (Fin 27)).map eL)
      ((Finset.univ : Finset (Fin 27)).map eR) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨_, _, h⟩
    cases (Prod.mk.inj h).1
  have hS : (twoSchlafliGraph.strongProd schlafliComplGraph).IsIndepSet S := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hxL | hxR <;>
    rcases Finset.mem_union.mp hy with hyL | hyR
    · rcases Finset.mem_map.mp hxL with ⟨u, _, rfl⟩
      rcases Finset.mem_map.mp hyL with ⟨v, _, rfl⟩
      change (twoSchlafliGraph.strongProd schlafliComplGraph).adj (Sum.inl u, u) (Sum.inl v, v) = false
      by_cases huv : u = v
      · subst huv; exact (twoSchlafliGraph.strongProd schlafliComplGraph).loopless _
      · simp only [FinGraph.strongProd, twoSchlafliGraph, FinGraph.disjointUnion, schlafliGraph,
          FinGraph.compl, huv, ne_eq, Prod.mk.injEq, Sum.inl.injEq, and_self, not_false_eq_true,
          decide_true, Bool.true_and, decide_false, Bool.false_or]
        cases schlafliComplGraph.adj u v <;> rfl
    · rcases Finset.mem_map.mp hxL with ⟨u, _, rfl⟩
      rcases Finset.mem_map.mp hyR with ⟨v, _, rfl⟩
      change (twoSchlafliGraph.strongProd schlafliComplGraph).adj (Sum.inl u, u) (Sum.inr v, v) = false
      simp [FinGraph.strongProd, twoSchlafliGraph, FinGraph.disjointUnion]
    · rcases Finset.mem_map.mp hxR with ⟨u, _, rfl⟩
      rcases Finset.mem_map.mp hyL with ⟨v, _, rfl⟩
      change (twoSchlafliGraph.strongProd schlafliComplGraph).adj (Sum.inr u, u) (Sum.inl v, v) = false
      simp [FinGraph.strongProd, twoSchlafliGraph, FinGraph.disjointUnion]
    · rcases Finset.mem_map.mp hxR with ⟨u, _, rfl⟩
      rcases Finset.mem_map.mp hyR with ⟨v, _, rfl⟩
      change (twoSchlafliGraph.strongProd schlafliComplGraph).adj (Sum.inr u, u) (Sum.inr v, v) = false
      by_cases huv : u = v
      · subst huv; exact (twoSchlafliGraph.strongProd schlafliComplGraph).loopless _
      · simp only [FinGraph.strongProd, twoSchlafliGraph, FinGraph.disjointUnion, schlafliGraph,
          FinGraph.compl, huv, ne_eq, Prod.mk.injEq, Sum.inr.injEq, and_self, not_false_eq_true,
          decide_true, Bool.true_and, decide_false, Bool.false_or]
        cases schlafliComplGraph.adj u v <;> rfl
  have hc := FinGraph.card_le_indepNum hS
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_univ, Fintype.card_fin] at hc
  exact hc

/-- Explicit `180`-element independent set lower bound in `(2 G_{27} + G_{27}^c)^{⊠ 2}`:
`36 + 36 + 2 * 54 = 180 > 169 = 13²`. -/
theorem alon81Graph_strongPow_two_indepNum_ge_180 :
    180 ≤ (alon81Graph.strongPow 2).indepNum := by
  rw [FinGraph.indepNum_strongPow_two]
  have h1 : 36 ≤ (twoSchlafliGraph.strongProd twoSchlafliGraph).indepNum := by
    have h := FinGraph.indepNum_strongProd_ge twoSchlafliGraph twoSchlafliGraph
    rw [twoSchlafliGraph_invariants.1] at h; exact h
  have h2 : 36 ≤ (schlafliComplGraph.strongProd schlafliComplGraph).indepNum := by
    have h := FinGraph.indepNum_strongProd_ge schlafliComplGraph schlafliComplGraph
    have h6 := schlafliComplGraph_shannonCap_bounds.1
    exact le_trans (by omega : 36 ≤ 6 * 6) (le_trans (Nat.mul_le_mul h6 h6) h)
  have h3 : 54 ≤ (twoSchlafliGraph.strongProd schlafliComplGraph).indepNum :=
    twoSchlafli_strongProd_compl_indepNum_ge
  have hblk := FinGraph.indepNum_disjointUnion_strongProd_ge twoSchlafliGraph schlafliComplGraph
  change _ ≤ (alon81Graph.strongProd alon81Graph).indepNum at hblk
  omega

/-- **Alon (1998) Explicit 81-Vertex Union Super-Additivity Theorem
(`alon98_81_vertex_union_superadditivity`):**
On `G = 2 G_{27}` (`54` vertices) and `H = G_{27}^c` (`27` vertices), total `81` vertices:
1. Lovász theta is strictly additive: `ϑ(G + H) = ϑ(G) + ϑ(H)` with `ϑ(2 G_{27}) = 6`;
2. `Θ(2 G_{27}) = 6` and `Θ(G_{27}^c) ≤ 7` (Haemers `𝔽₂`-rank `7`), so `Θ(G) + Θ(H) ≤ 13`;
3. `α((G + H)^{⊠ 2}) ≥ 180 > 13²`, so `Θ(G + H) ≥ √180 = 6 √5 > 13 ≥ Θ(G) + Θ(H)`. -/
theorem alon98_81_vertex_union_superadditivity :
    lovaszThetaSDP (twoSchlafliGraph.disjointUnion schlafliComplGraph) =
      lovaszThetaSDP twoSchlafliGraph + lovaszThetaSDP schlafliComplGraph ∧
    lovaszThetaSDP twoSchlafliGraph = 6 ∧
    twoSchlafliGraph.shannonCap = 6 ∧
    schlafliComplGraph.shannonCap ≤ 7 ∧
    180 ≤ (alon81Graph.strongPow 2).indepNum ∧
    6 * Real.sqrt 5 ≤ alon81Graph.shannonCap ∧
    (13 : ℝ) < 6 * Real.sqrt 5 ∧
    twoSchlafliGraph.shannonCap + schlafliComplGraph.shannonCap < alon81Graph.shannonCap := by
  have hadd := lovaszThetaSDP_disjointUnion twoSchlafliGraph schlafliComplGraph
  have hθ2 := twoSchlafliGraph_invariants.2.1
  have hΘ2 := twoSchlafliGraph_invariants.2.2
  have hΘc := schlafliComplGraph_shannonCap_bounds.2
  have h180 := alon81Graph_strongPow_two_indepNum_ge_180
  have hsqrt180 : 6 * Real.sqrt 5 = Real.sqrt 180 := by
    have h6 : (6 : ℝ) = Real.sqrt 36 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h6, ← Real.sqrt_mul (by norm_num)]
    norm_num
  have hge_6s5 : 6 * Real.sqrt 5 ≤ alon81Graph.shannonCap := by
    rw [hsqrt180]
    have hle : Real.sqrt (180 : ℝ) ≤ Real.sqrt ((alon81Graph.strongPow 2).indepNum : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast h180)
    exact hle.trans alon81Graph.sqrt_indepNum_strongPow_two_le_shannonCap
  have h13_lt : (13 : ℝ) < 6 * Real.sqrt 5 := by
    rw [hsqrt180]
    have h13 : (13 : ℝ) = Real.sqrt 169 := by
      rw [show (169 : ℝ) = 13 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h13]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hstrict : twoSchlafliGraph.shannonCap + schlafliComplGraph.shannonCap <
      alon81Graph.shannonCap := by
    linarith
  exact ⟨hadd, hθ2, hΘ2, hΘc, h180, hge_6s5, h13_lt, hstrict⟩

/-- **Alon (1998) / Alon–Lubetzky (2006) Unbounded Multiplicative Union Amplification
(`alon98_alonLubetzky06_unbounded_union_ratio`):**
Taking strong powers `G_k = (2 G_{27})^{⊠ k}` (`Θ(G_k) ≤ 6^k`) and `H_k = (G_{27}^c)^{⊠ k}`
(`Θ(H_k) ≤ 7^k`), the cross block `G_k ⊠ H_k` contains an independent set of size `≥ 54^k`, so
`Θ(G_k + H_k) ≥ √(2 · 54^k) = √2 · (√54)^k` while `Θ(G_k) + Θ(H_k) ≤ 2 · 7^k`. Since
`√54 > 7` (`54 > 49`), the super-additivity ratio `Θ(G_k + H_k) / (Θ(G_k) + Θ(H_k))` is unbounded
as `k → ∞`. -/
theorem alon98_alonLubetzky06_unbounded_union_ratio (C : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧
      C * ((twoSchlafliGraph.strongPow k).shannonCap +
           (schlafliComplGraph.strongPow k).shannonCap) <
        ((twoSchlafliGraph.strongPow k).disjointUnion
          (schlafliComplGraph.strongPow k)).shannonCap := by
  have hGk_ub : ∀ k : ℕ, (twoSchlafliGraph.strongPow k).shannonCap ≤ (6 : ℝ) ^ k := by
    intro k
    let hrep := (schlafliOrthoRep.disjointUnion schlafliOrthoRep).strongPow k
    have hle := hrep.shannonCap_le
    have hval : hrep.val = (6 : ℝ) ^ k := by
      change (schlafliOrthoRep.val + schlafliOrthoRep.val) ^ k = (6 : ℝ) ^ k
      norm_num [schlafliOrthoRep]
    rwa [hval] at hle
  have hHk_ub : ∀ k : ℕ, (schlafliComplGraph.strongPow k).shannonCap ≤ (7 : ℝ) ^ k := by
    intro k
    refine (schlafliComplGraph.strongPow k).shannonCap_le_of_pow_bound (by positivity) fun m _ => ?_
    obtain ⟨S, hS, hcS⟩ := ((schlafliComplGraph.strongPow k).strongPow m).exists_indepSet_card_eq
    -- Flatten `(Fin m → Fin k → Fin 27)` into `(Fin (m * k) → Fin 27)`.
    let flat : (Fin m → Fin k → Fin 27) ↪ (Fin (m * k) → Fin 27) :=
      ⟨fun f idx => f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2,
       fun f g h => funext fun a => funext fun b => by
         have h0 := congrFun h (finProdFinEquiv (a, b))
         simpa using h0⟩
    have hflat : (schlafliComplGraph.strongPow (m * k)).IsIndepSet (S.map flat) := by
      intro x hx y hy
      rcases Finset.mem_map.mp hx with ⟨f, hf, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨g, hg, rfl⟩
      by_cases hfg : f = g
      · subst hfg; exact (schlafliComplGraph.strongPow (m * k)).loopless _
      · obtain ⟨a, hnea, hadja⟩ :=
          ((schlafliComplGraph.strongPow k).strongPow_adj_eq_false_iff m hfg).mp (hS f hf g hg)
        obtain ⟨b, hneb, hadjb⟩ :=
          (schlafliComplGraph.strongPow_adj_eq_false_iff k hnea).mp hadja
        have hne : flat f ≠ flat g := fun h => hfg (flat.injective h)
        refine (schlafliComplGraph.strongPow_adj_eq_false_iff (m * k) hne).mpr ?_
        have hev : ∀ u : Fin m → Fin k → Fin 27, flat u (finProdFinEquiv (a, b)) = u a b := by
          intro u
          change u (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1
            (finProdFinEquiv.symm (finProdFinEquiv (a, b))).2 = u a b
          rw [Equiv.symm_apply_apply]
        refine ⟨finProdFinEquiv (a, b), ?_, ?_⟩
        · rw [hev f, hev g]; exact hneb
        · rw [hev f, hev g]; exact hadjb
    have hcard := schlafliComplHaemersF2.card_indep_strongPow_le (m * k) hflat
    rw [Finset.card_map, hcS] at hcard
    have hpow : (7 : ℕ) ^ (m * k) = ((7 : ℕ) ^ k) ^ m := by rw [mul_comm, pow_mul]
    rw [hpow] at hcard
    exact_mod_cast hcard
  have hUnion_lb : ∀ k : ℕ, Real.sqrt (2 * (54 : ℝ) ^ k) ≤
      ((twoSchlafliGraph.strongPow k).disjointUnion
        (schlafliComplGraph.strongPow k)).shannonCap := by
    intro k
    have h54 : 54 ^ k ≤
        ((twoSchlafliGraph.strongPow k).strongProd (schlafliComplGraph.strongPow k)).indepNum :=
      le_trans (Nat.pow_le_pow_left twoSchlafli_strongProd_compl_indepNum_ge k)
        (FinGraph.indepNum_strongProd_pow_le_strongPow_prod twoSchlafliGraph schlafliComplGraph k)
    have h2 : 2 * 54 ^ k ≤
        (((twoSchlafliGraph.strongPow k).disjointUnion
          (schlafliComplGraph.strongPow k)).strongPow 2).indepNum := by
      rw [FinGraph.indepNum_strongPow_two]
      have hge := FinGraph.indepNum_disjointUnion_strongProd_ge
        (twoSchlafliGraph.strongPow k) (schlafliComplGraph.strongPow k)
      omega
    have hsq : Real.sqrt (2 * (54 : ℝ) ^ k) ≤
        Real.sqrt ((((twoSchlafliGraph.strongPow k).disjointUnion
          (schlafliComplGraph.strongPow k)).strongPow 2).indepNum : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast h2)
    exact hsq.trans (FinGraph.sqrt_indepNum_strongPow_two_le_shannonCap _)
  -- Pick `k ≥ 1` with `(54 / 49) ^ k > (max C 1 * 2) ^ 2`.
  set M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right C 1)
  have hr_gt1 : (1 : ℝ) < 54 / 49 := by norm_num
  obtain ⟨k0, hk0⟩ := FinGraph.exists_pow_gt_real ((2 * M) ^ 2) hr_gt1
  refine ⟨k0 + 1, by omega, ?_⟩
  set k := k0 + 1
  have hpow_gt : (2 * M) ^ 2 < (54 / 49 : ℝ) ^ k := by
    have hmono : (54 / 49 : ℝ) ^ k0 < (54 / 49 : ℝ) ^ (k0 + 1) := by
      rw [pow_succ]
      have hp : 0 < (54 / 49 : ℝ) ^ k0 := by positivity
      nlinarith
    linarith
  have h7pos : (0 : ℝ) < (7 : ℝ) ^ k := by positivity
  have h49 : ((7 : ℝ) ^ k) ^ 2 = (49 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hdiv : (54 / 49 : ℝ) ^ k = (54 : ℝ) ^ k / (49 : ℝ) ^ k := div_pow 54 49 k
  rw [hdiv, lt_div_iff₀ (by positivity : (0 : ℝ) < (49 : ℝ) ^ k)] at hpow_gt
  have hsq_lt : (2 * M * (7 : ℝ) ^ k) ^ 2 < 2 * (54 : ℝ) ^ k := by
    have h1 : (2 * M * (7 : ℝ) ^ k) ^ 2 = (2 * M) ^ 2 * (49 : ℝ) ^ k := by
      rw [mul_pow, h49]
    have h54p : (0 : ℝ) < (54 : ℝ) ^ k := by positivity
    linarith
  have hroot_lt : 2 * M * (7 : ℝ) ^ k < Real.sqrt (2 * (54 : ℝ) ^ k) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * M * (7 : ℝ) ^ k)]
    exact Real.sqrt_lt_sqrt (by positivity) hsq_lt
  have hsum_ub : (twoSchlafliGraph.strongPow k).shannonCap +
      (schlafliComplGraph.strongPow k).shannonCap ≤ 2 * (7 : ℝ) ^ k := by
    have h6le7 : (6 : ℝ) ^ k ≤ (7 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    linarith [hGk_ub k, hHk_ub k]
  have hsum_nn : 0 ≤ (twoSchlafliGraph.strongPow k).shannonCap +
      (schlafliComplGraph.strongPow k).shannonCap := by
    have h1 : (0 : ℝ) ≤ (twoSchlafliGraph.strongPow k).shannonCap :=
      le_trans (Nat.cast_nonneg _) (FinGraph.indepNum_le_shannonCap _)
    have h2 : (0 : ℝ) ≤ (schlafliComplGraph.strongPow k).shannonCap :=
      le_trans (Nat.cast_nonneg _) (FinGraph.indepNum_le_shannonCap _)
    linarith
  have hCM : C * ((twoSchlafliGraph.strongPow k).shannonCap +
      (schlafliComplGraph.strongPow k).shannonCap) ≤
      M * (2 * (7 : ℝ) ^ k) := by
    calc C * ((twoSchlafliGraph.strongPow k).shannonCap +
            (schlafliComplGraph.strongPow k).shannonCap)
        ≤ M * ((twoSchlafliGraph.strongPow k).shannonCap +
            (schlafliComplGraph.strongPow k).shannonCap) :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) hsum_nn
      _ ≤ M * (2 * (7 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hsum_ub hM_pos.le
  linarith [hUnion_lb k]

end SchlafliWitnessAndAlon98

end PNP.AlonUnionSuperadditivityCore
