/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PY84DPClassAndReductionCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Canonical `D^P`-Complete Problems and the PY84 Blow-Up Join Reduction

This module builds on `PNP.PY84DPClassAndReductionCore` to establish the canonical `D^P`-complete
decision problems of Christos H. Papadimitriou and Mihalis Yannakakis, *"The Complexity of Facets
(and Some Facets of Complexity)"*, *Journal of Computer and System Sciences* **28**(2):244–259
(1984), `doi:10.1016/0022-0000(84)90068-0` (*STOC '82*, `doi:10.1145/800070.802199`).

## Contents

1. **Bitmask–Finset Bridges and Exact Graph Algebra (`Section 1`):**
   Exact correspondences between `Word` bitmasks and `Finset (Fin G.n)` subsets (`maskToFinset` /
   `finsetToMask`), complement duality (`α(Ḡ) = ω(G)` and `τ(G) = n - α(G)`), complete graphs
   `K_m`, clique blow-ups `G[K_m]`, disjoint unions `G₁ ⊔ G₂`, and graph joins `G₁ ∨ G₂`.
2. **`SAT_UNSAT` Membership and `D^P`-Completeness (`Section 2`):**
   Unconditional `SAT ∈ NP`, `UNSAT ∈ co-NP`, `SAT_UNSAT ∈ D^P`, and `D^P`-completeness of
   `SAT_UNSAT` under `NP`-hardness of `SAT` (Papadimitriou–Yannakakis 1984, Theorem 1).
3. **Karp `CNF → CLIQUE` and the Exact PY84 Blow-Up Join Reduction (`Section 3`):**
   Exact clique-number characterization of Karp's graph `karpGraph φ`, followed by the unambiguous
   blow-up join construction `H := (karpGraph φ')[K_{k₂+1}] ∨ ((karpGraph ψ') ⊔ K_{k₂-1})`
   proving `ω(H) = (k₂ + 1) * k₁ + (k₂ - 1) ↔ (φ ∈ SAT ∧ ψ ∉ SAT)`, giving the concrete
   polynomial-time many-one reduction `SAT_UNSAT ≤_m^p EXACT_CLIQUE` and `D^P`-completeness of
   `EXACT_CLIQUE`.
4. **`EXACT_INDSET`, `EXACT_VERTEX_COVER`, `UNIQUE_SAT`, `MIN_UNSAT`, `CRITICAL_CLIQUE`, and
   `MAX_CLIQUE_INEQ_FACET` (`Section 4`):**
   Concrete polynomial-time reductions `EXACT_CLIQUE ≤_m^p EXACT_INDSET ≤_m^p EXACT_VERTEX_COVER`
   and `UNSAT ≤_m^p UNIQUE_SAT`, unconditional memberships `EXACT_INDSET ∈ D^P`,
   `EXACT_VERTEX_COVER ∈ D^P`, `AT_MOST_ONE_SAT ∈ co-NP`, `UNIQUE_SAT ∈ D^P`, `MIN_UNSAT ∈ D^P`,
   `CRITICAL_CLIQUE ∈ D^P`, and `MAX_CLIQUE_INEQ_FACET ∈ P`.
-/

set_option autoImplicit false

namespace PNP.PY84ExactCliqueJoinCore

open scoped BigOperators
open PNP.PY84DPClassAndReductionCore

/-! ## Section 1: Bitmask–Finset Bridges and Exact Graph Algebra -/

/-- Monotonicity of `hasClique`: any clique of size `k'` yields a clique of any size `k ≤ k'`. -/
theorem FinGraph.hasClique_of_le {G : FinGraph} {k k' : ℕ} (hle : k ≤ k')
    (h : G.hasClique k') : G.hasClique k := by
  obtain ⟨S, hS, hcard⟩ := h
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hcard ▸ hle)
  exact ⟨T, fun u hu v hv huv => hS u (hTS hu) v (hTS hv) huv, hTcard⟩

/-- Monotonicity of `hasIndSet`: any independent set of size `k'` yields one of any size `k ≤ k'`. -/
theorem FinGraph.hasIndSet_of_le {G : FinGraph} {k k' : ℕ} (hle : k ≤ k')
    (h : G.hasIndSet k') : G.hasIndSet k := by
  obtain ⟨S, hS, hcard⟩ := h
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hcard ▸ hle)
  exact ⟨T, fun u hu v hv => hS u (hTS hu) v (hTS hv), hTcard⟩

/-- Complement duality between vertex covers and independent sets. -/
theorem FinGraph.isVertexCover_iff_isIndSet_compl (G : FinGraph) (S : Finset (Fin G.n)) :
    G.isVertexCover S ↔ G.isIndSet Sᶜ := by
  constructor
  · intro hvc u hu v hv
    cases hc : G.hasEdge u.val v.val with
    | false => rfl
    | true =>
        rcases hvc u v hc with hm | hm
        · exact absurd hm (Finset.mem_compl.mp hu)
        · exact absurd hm (Finset.mem_compl.mp hv)
  · intro his u v hedge
    by_contra hnot; push Not at hnot
    have := his u (Finset.mem_compl.mpr hnot.1) v (Finset.mem_compl.mpr hnot.2)
    rw [hedge] at this; exact Bool.noConfusion this

/-- Exact vertex-cover to independent-set equivalence when `k ≤ G.n`. -/
theorem FinGraph.hasVertexCover_iff_hasIndSet_sub (G : FinGraph) {k : ℕ} (hk : k ≤ G.n) :
    G.hasVertexCover (G.n - k) ↔ G.hasIndSet k := by
  constructor
  · rintro ⟨S, hS, hcard⟩
    refine ⟨Sᶜ, (FinGraph.isVertexCover_iff_isIndSet_compl G S).mp hS, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hcard]; omega
  · rintro ⟨T, hT, hcard⟩
    refine ⟨Tᶜ, (FinGraph.isVertexCover_iff_isIndSet_compl G Tᶜ).mpr (by simpa using hT), ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hcard]

/-- Exact minimum vertex cover size equals `G.n - k` iff exact independence number equals `k`. -/
theorem FinGraph.exactVertexCover_iff_exactIndSet (G : FinGraph) {k : ℕ} (hk : k ≤ G.n) :
    G.exactVertexCover (G.n - k) ↔ G.exactIndSet k := by
  unfold FinGraph.exactVertexCover FinGraph.exactIndSet
  rw [FinGraph.hasVertexCover_iff_hasIndSet_sub G hk]
  apply and_congr_right; intro _
  constructor
  · intro hno ⟨T, hT, hTcard⟩
    have hk1 : k + 1 ≤ G.n := by have := T.card_le_univ; rw [Fintype.card_fin] at this; omega
    exact hno (G.n - (k + 1)) (by omega)
      ((FinGraph.hasVertexCover_iff_hasIndSet_sub G hk1).mpr ⟨T, hT, hTcard⟩)
  · intro hno m hm ⟨S, hS, hScard⟩
    have hmle : m ≤ G.n := by have := S.card_le_univ; rw [Fintype.card_fin] at this; omega
    have his : G.hasIndSet (G.n - m) :=
      ⟨Sᶜ, (FinGraph.isVertexCover_iff_isIndSet_compl G S).mp hS,
        by rw [Finset.card_compl, Fintype.card_fin, hScard]⟩
    exact hno (FinGraph.hasIndSet_of_le (by omega) his)

/-- Converts a bitmask word `mask` into the vertex subset `{u : Fin n | mask[u] = true}`. -/
def maskToFinset (n : ℕ) (mask : Word) : Finset (Fin n) :=
  Finset.univ.filter (fun u : Fin n => mask.getD u.val false = true)

/-- Converts a subset `S : Finset (Fin n)` into its indicator bitmask word of length `n`. -/
def finsetToMask (n : ℕ) (S : Finset (Fin n)) : Word :=
  (List.range n).map (fun i => if h : i < n then decide (⟨i, h⟩ ∈ S) else false)

/-- Length of `finsetToMask n S` is `n`. -/
@[simp] theorem finsetToMask_length (n : ℕ) (S : Finset (Fin n)) :
    (finsetToMask n S).length = n := by simp [finsetToMask]

/-- `getD` of `finsetToMask n S` at `u : Fin n` recovers membership in `S`. -/
@[simp] theorem finsetToMask_getD (n : ℕ) (S : Finset (Fin n)) (u : Fin n) :
    (finsetToMask n S).getD u.val false = decide (u ∈ S) := by
  unfold finsetToMask
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range u.isLt]
  simp [u.isLt]

/-- `maskToFinset` is a left inverse to `finsetToMask`. -/
@[simp] theorem maskToFinset_finsetToMask (n : ℕ) (S : Finset (Fin n)) :
    maskToFinset n (finsetToMask n S) = S := by
  ext u
  simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, finsetToMask_getD,
    decide_eq_true_eq]

/-- Cardinality of `maskToFinset n mask` equals `mask.count true` when `mask.length = n`. -/
theorem maskToFinset_card {n : ℕ} {mask : Word} (hlen : mask.length = n) :
    (maskToFinset n mask).card = mask.count true := by
  subst hlen
  have haux : ∀ (L : List Bool),
      (Finset.univ.filter (fun u : Fin L.length => L.getD u.val false = true)).card =
        L.count true := by
    intro L
    induction L with
    | nil => simp
    | cons b bs ih =>
        rw [Finset.card_filter]
        change (∑ i : Fin (bs.length + 1), if (b :: bs).getD i.val false = true then 1 else 0) =
          List.count true (b :: bs)
        rw [Fin.sum_univ_succ, ← Finset.card_filter]
        have hsucc : (Finset.univ.filter (fun u : Fin bs.length =>
            (b :: bs).getD u.succ.val false = true)) =
            Finset.univ.filter (fun u : Fin bs.length => bs.getD u.val false = true) := rfl
        rw [hsucc, ih]
        cases b <;> simp [Nat.add_comm]
  exact haux mask

/-- `isCliqueMask` characterizes `FinGraph.isClique` on bitmasks of length `G.n`. -/
theorem FinGraph.isCliqueMask_eq_true_iff (G : FinGraph) (mask : Word) :
    G.isCliqueMask mask = true ↔ mask.length = G.n ∧ G.isClique (maskToFinset G.n mask) := by
  unfold FinGraph.isCliqueMask FinGraph.isClique maskToFinset
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun u hu v hv huv => ?_⟩
    rcases hall u.val u.isLt v.val v.isLt with ((hu' | hv') | heq) | hedge
    · rw [hu] at hu'; cases hu'
    · rw [hv] at hv'; cases hv'
    · exact absurd (Fin.ext heq) huv
    · exact hedge
  · rintro ⟨hlen, hcl⟩
    refine ⟨hlen, fun u hu v hv => ?_⟩
    cases hmu : mask.getD u false
    · exact Or.inl (Or.inl (Or.inl rfl))
    · cases hmv : mask.getD v false
      · exact Or.inl (Or.inl (Or.inr rfl))
      · by_cases huv : u = v
        · exact Or.inl (Or.inr huv)
        · exact Or.inr (hcl ⟨u, hu⟩ hmu ⟨v, hv⟩ hmv (fun h => huv (congrArg Fin.val h)))

/-- `isIndSetMask` characterizes `FinGraph.isIndSet` on bitmasks of length `G.n`. -/
theorem FinGraph.isIndSetMask_eq_true_iff (G : FinGraph) (mask : Word) :
    G.isIndSetMask mask = true ↔ mask.length = G.n ∧ G.isIndSet (maskToFinset G.n mask) := by
  unfold FinGraph.isIndSetMask FinGraph.isIndSet maskToFinset
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun u hu v hv => ?_⟩
    rcases hall u.val u.isLt v.val v.isLt with (hu' | hv') | hne
    · rw [hu] at hu'; cases hu'
    · rw [hv] at hv'; cases hv'
    · exact hne
  · rintro ⟨hlen, his⟩
    refine ⟨hlen, fun u hu v hv => ?_⟩
    cases hmu : mask.getD u false
    · exact Or.inl (Or.inl rfl)
    · cases hmv : mask.getD v false
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (his ⟨u, hu⟩ hmu ⟨v, hv⟩ hmv)

/-- `isVertexCoverMask` characterizes `FinGraph.isVertexCover` on bitmasks of length `G.n`. -/
theorem FinGraph.isVertexCoverMask_eq_true_iff (G : FinGraph) (mask : Word) :
    G.isVertexCoverMask mask = true ↔
      mask.length = G.n ∧ G.isVertexCover (maskToFinset G.n mask) := by
  unfold FinGraph.isVertexCoverMask FinGraph.isVertexCover maskToFinset
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun u v hedge => ?_⟩
    rcases hall u.val u.isLt v.val v.isLt with (hno | hu) | hv
    · rw [hedge] at hno; cases hno
    · exact Or.inl hu
    · exact Or.inr hv
  · rintro ⟨hlen, hvc⟩
    refine ⟨hlen, fun u hu v hv => ?_⟩
    cases he : G.hasEdge u v
    · exact Or.inl (Or.inl rfl)
    · rcases hvc ⟨u, hu⟩ ⟨v, hv⟩ he with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2

/-- `G.hasCliqueBool k = true` iff `G.hasClique k`. -/
theorem FinGraph.hasCliqueBool_eq_true_iff (G : FinGraph) (k : ℕ) :
    G.hasCliqueBool k = true ↔ G.hasClique k := by
  unfold FinGraph.hasCliqueBool FinGraph.hasClique
  simp only [List.any_eq_true, mem_allBitvecs_iff, Bool.and_eq_true,
    FinGraph.isCliqueMask_eq_true_iff, beq_iff_eq]
  constructor
  · rintro ⟨m, hlen, ⟨_, hcl⟩, hcnt⟩
    exact ⟨maskToFinset G.n m, hcl, by rw [maskToFinset_card hlen, hcnt]⟩
  · rintro ⟨S, hcl, hcard⟩
    refine ⟨finsetToMask G.n S, finsetToMask_length G.n S,
      ⟨finsetToMask_length G.n S, by simpa using hcl⟩, ?_⟩
    rw [← maskToFinset_card (finsetToMask_length G.n S), maskToFinset_finsetToMask, hcard]

/-- `G.hasIndSetBool k = true` iff `G.hasIndSet k`. -/
theorem FinGraph.hasIndSetBool_eq_true_iff (G : FinGraph) (k : ℕ) :
    G.hasIndSetBool k = true ↔ G.hasIndSet k := by
  unfold FinGraph.hasIndSetBool FinGraph.hasIndSet
  simp only [List.any_eq_true, mem_allBitvecs_iff, Bool.and_eq_true,
    FinGraph.isIndSetMask_eq_true_iff, beq_iff_eq]
  constructor
  · rintro ⟨m, hlen, ⟨_, his⟩, hcnt⟩
    exact ⟨maskToFinset G.n m, his, by rw [maskToFinset_card hlen, hcnt]⟩
  · rintro ⟨S, his, hcard⟩
    refine ⟨finsetToMask G.n S, finsetToMask_length G.n S,
      ⟨finsetToMask_length G.n S, by simpa using his⟩, ?_⟩
    rw [← maskToFinset_card (finsetToMask_length G.n S), maskToFinset_finsetToMask, hcard]

/-- `G.hasVertexCoverBool k = true` iff `G.hasVertexCover k`. -/
theorem FinGraph.hasVertexCoverBool_eq_true_iff (G : FinGraph) (k : ℕ) :
    G.hasVertexCoverBool k = true ↔ G.hasVertexCover k := by
  unfold FinGraph.hasVertexCoverBool FinGraph.hasVertexCover
  simp only [List.any_eq_true, mem_allBitvecs_iff, Bool.and_eq_true,
    FinGraph.isVertexCoverMask_eq_true_iff, beq_iff_eq]
  constructor
  · rintro ⟨m, hlen, ⟨_, hvc⟩, hcnt⟩
    exact ⟨maskToFinset G.n m, hvc, by rw [maskToFinset_card hlen, hcnt]⟩
  · rintro ⟨S, hvc, hcard⟩
    refine ⟨finsetToMask G.n S, finsetToMask_length G.n S,
      ⟨finsetToMask_length G.n S, by simpa using hvc⟩, ?_⟩
    rw [← maskToFinset_card (finsetToMask_length G.n S), maskToFinset_finsetToMask, hcard]

/-- `G.exactCliqueBool k = true` iff `G.exactClique k`. -/
theorem FinGraph.exactCliqueBool_eq_true_iff (G : FinGraph) (k : ℕ) :
    G.exactCliqueBool k = true ↔ G.exactClique k := by
  simp [FinGraph.exactCliqueBool, FinGraph.exactClique, Bool.eq_false_iff,
    FinGraph.hasCliqueBool_eq_true_iff]

/-- `G.exactIndSetBool k = true` iff `G.exactIndSet k`. -/
theorem FinGraph.exactIndSetBool_eq_true_iff (G : FinGraph) (k : ℕ) :
    G.exactIndSetBool k = true ↔ G.exactIndSet k := by
  simp [FinGraph.exactIndSetBool, FinGraph.exactIndSet, Bool.eq_false_iff,
    FinGraph.hasIndSetBool_eq_true_iff]

/-- `G.exactVertexCoverBool k = true` iff `G.exactVertexCover k`. -/
theorem FinGraph.exactVertexCoverBool_eq_true_iff (G : FinGraph) (k : ℕ) :
    G.exactVertexCoverBool k = true ↔ G.exactVertexCover k := by
  simp [FinGraph.exactVertexCoverBool, FinGraph.exactVertexCover, Bool.eq_false_iff,
    FinGraph.hasVertexCoverBool_eq_true_iff, List.mem_range]

/-- `G.isMaximalCliqueMask mask = true` iff `mask` encodes a length-`G.n` maximal clique of `G`. -/
theorem FinGraph.isMaximalCliqueMask_eq_true_iff (G : FinGraph) (mask : Word) :
    G.isMaximalCliqueMask mask = true ↔
      mask.length = G.n ∧ G.isMaximalClique (maskToFinset G.n mask) := by
  unfold FinGraph.isMaximalCliqueMask FinGraph.isMaximalClique
  rw [Bool.and_eq_true, FinGraph.isCliqueMask_eq_true_iff]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', maskToFinset, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨hlen, hcl⟩, hmax⟩
    refine ⟨hlen, hcl, fun u hu => ?_⟩
    rcases hmax u.val u.isLt with hm | ⟨c, hc, hcm, hno⟩
    · exact absurd hm hu
    · exact ⟨⟨c, hc⟩, hcm, hno⟩
  · rintro ⟨hlen, hcl, hmax⟩
    refine ⟨⟨hlen, hcl⟩, fun u hu => ?_⟩
    by_cases hm : mask.getD u false = true
    · exact Or.inl hm
    · obtain ⟨c, hc, hno⟩ := hmax ⟨u, hu⟩ hm
      exact Or.inr ⟨c.val, c.isLt, hc, hno⟩

/-- `G.isCriticalCliqueBool k = true` iff `G.isCriticalClique k`. -/
theorem FinGraph.isCriticalCliqueBool_eq_true_iff (G : FinGraph) (k : ℕ) :
    G.isCriticalCliqueBool k = true ↔ G.isCriticalClique k := by
  unfold FinGraph.isCriticalCliqueBool FinGraph.isCriticalClique
  rw [Bool.and_eq_true, FinGraph.exactCliqueBool_eq_true_iff]
  apply and_congr_right; intro _
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    FinGraph.hasCliqueBool_eq_true_iff]
  constructor
  · intro hall u v huv hno
    rcases hall u.val u.isLt v.val v.isLt with (heq | hedge) | hcl
    · exact absurd (Fin.ext heq) huv
    · rw [hno] at hedge; cases hedge
    · exact hcl
  · intro hcrit u hu v hv
    by_cases heq : u = v
    · exact Or.inl (Or.inl heq)
    · cases he : G.hasEdge u v
      · exact Or.inr (hcrit ⟨u, hu⟩ ⟨v, hv⟩ (fun h => heq (congrArg Fin.val h)) he)
      · exact Or.inl (Or.inr rfl)

/-- Edge characterization of `G.complement`. -/
theorem FinGraph.hasEdge_complement (G : FinGraph) (u v : ℕ) :
    G.complement.hasEdge u v =
      ((u != v) && decide (u < G.n) && decide (v < G.n) && !G.hasEdge u v) := by
  unfold FinGraph.complement
  rw [FinGraph.hasEdge_ofEdge, G.hasEdge_symm v u, Bool.or_self]

/-- Independent sets of `Ḡ` coincide with cliques of `G`. -/
theorem FinGraph.isIndSet_complement_iff (G : FinGraph) (S : Finset (Fin G.n)) :
    G.complement.isIndSet S ↔ G.isClique S := by
  unfold FinGraph.isIndSet FinGraph.isClique
  constructor
  · intro his u hu v hv huv
    have h := his u hu v hv
    rw [FinGraph.hasEdge_complement] at h
    simp [bne_iff_ne.mpr (fun heq => huv (Fin.ext heq)), u.isLt, v.isLt] at h
    exact h
  · intro hcl u hu v hv
    rw [FinGraph.hasEdge_complement]
    by_cases huv : u = v
    · subst huv; simp
    · simp [bne_iff_ne.mpr (fun heq => huv (Fin.ext heq)), hcl u hu v hv huv]

/-- `Ḡ` has a `k`-independent-set iff `G` has a `k`-clique. -/
theorem FinGraph.hasIndSet_complement_iff (G : FinGraph) (k : ℕ) :
    G.complement.hasIndSet k ↔ G.hasClique k := by
  unfold FinGraph.hasIndSet FinGraph.hasClique
  change (∃ S : Finset (Fin G.n), G.complement.isIndSet S ∧ S.card = k) ↔ _
  simp [FinGraph.isIndSet_complement_iff]

/-- Exact independence number of `Ḡ` equals exact clique number of `G` (`α(Ḡ) = ω(G)`). -/
theorem FinGraph.exactIndSet_complement_iff (G : FinGraph) (k : ℕ) :
    G.complement.exactIndSet k ↔ G.exactClique k := by
  simp [FinGraph.exactIndSet, FinGraph.exactClique, FinGraph.hasIndSet_complement_iff]

/-- `K_m` has a `k`-clique iff `k ≤ m`. -/
theorem FinGraph.hasClique_completeGraph_iff (m k : ℕ) :
    (FinGraph.completeGraph m).hasClique k ↔ k ≤ m := by
  constructor
  · rintro ⟨S, _, hcard⟩
    have hle := S.card_le_univ; rw [Fintype.card_fin] at hle; change S.card ≤ m at hle; omega
  · intro hle
    obtain ⟨S, _, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m)))
      (by simpa using hle)
    refine ⟨S, fun u _ v _ huv => ?_, hcard⟩
    unfold FinGraph.completeGraph; rw [FinGraph.hasEdge_ofEdge]
    have hu : u.val < m := u.isLt
    have hv : v.val < m := v.isLt
    simp [bne_iff_ne.mpr (fun h => huv (Fin.ext h)), hu, hv]

/-- Edge characterization of `G.blowup m` for `m > 0`. -/
theorem FinGraph.hasEdge_blowup (G : FinGraph) {m : ℕ} (hm : 0 < m) (x y : ℕ)
    (hx : x < G.n * m) (hy : y < G.n * m) :
    (G.blowup m).hasEdge x y =
      ((x != y) && ((x / m == y / m) || G.hasEdge (x / m) (y / m))) := by
  unfold FinGraph.blowup; rw [FinGraph.hasEdge_ofEdge]
  have hm0 : m ≠ 0 := by omega
  simp only [hx, hy, decide_true, Bool.and_true, hm0, ↓reduceIte]
  rw [G.hasEdge_symm (y / m) (x / m)]
  by_cases hxy : x / m = y / m
  · simp [hxy]
  · simp [beq_false_of_ne hxy, beq_false_of_ne (Ne.symm hxy)]

/-- Every `k`-clique of `G` lifts to an `(m * k)`-clique of `G[K_m]`. -/
theorem FinGraph.hasClique_blowup_of_hasClique (G : FinGraph) {m k : ℕ} (hm : 0 < m)
    (h : G.hasClique k) : (G.blowup m).hasClique (m * k) := by
  obtain ⟨S, hS, hcard⟩ := h
  let f : Fin G.n × Fin m → Fin (G.blowup m).n := fun p =>
    ⟨p.1.val * m + p.2.val, by
      change p.1.val * m + p.2.val < G.n * m
      have := Nat.mul_le_mul_right m p.1.isLt; nlinarith [p.2.isLt]⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ heq
    have hv : u₁.val * m + a₁.val = u₂.val * m + a₂.val := congrArg Fin.val heq
    have hd : u₁.val = u₂.val := by
      have h1 := congrArg (· / m) hv
      rw [Nat.mul_comm u₁.val m, Nat.mul_comm u₂.val m, Nat.mul_add_div hm, Nat.mul_add_div hm,
        Nat.div_eq_of_lt a₁.isLt, Nat.div_eq_of_lt a₂.isLt] at h1; omega
    have hmod : a₁.val = a₂.val := by
      have h1 := congrArg (· % m) hv
      rw [Nat.mul_comm u₁.val m, Nat.mul_comm u₂.val m, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt a₁.isLt, Nat.mod_eq_of_lt a₂.isLt] at h1; exact h1
    exact Prod.ext (Fin.ext hd) (Fin.ext hmod)
  refine ⟨(S ×ˢ (Finset.univ : Finset (Fin m))).image f, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨⟨u, a⟩, hua, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨⟨v, b⟩, hvb, rfl⟩
    rw [FinGraph.hasEdge_blowup G hm _ _ (f (u, a)).isLt (f (v, b)).isLt]
    have hdu : (f (u, a)).val / m = u.val := by
      dsimp [f]; rw [Nat.mul_comm u.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt a.isLt]; omega
    have hdv : (f (v, b)).val / m = v.val := by
      dsimp [f]; rw [Nat.mul_comm v.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt b.isLt]; omega
    rw [bne_iff_ne.mpr (fun heq => hxy (Fin.ext heq)), Bool.true_and, hdu, hdv]
    by_cases huv : u = v
    · subst huv; simp
    · simp [hS u (Finset.mem_product.mp hua).1 v (Finset.mem_product.mp hvb).1 huv]
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_product, hcard, Finset.card_univ,
      Fintype.card_fin, Nat.mul_comm]

/-- Every clique `C` of `G[K_m]` projects to a clique `C'` of `G` with `|C| ≤ m * |C'|`. -/
theorem FinGraph.blowup_clique_project (G : FinGraph) {m : ℕ} (hm : 0 < m)
    {C : Finset (Fin (G.blowup m).n)} (hC : (G.blowup m).isClique C) :
    ∃ C' : Finset (Fin G.n), G.isClique C' ∧ C.card ≤ m * C'.card := by
  let proj : Fin (G.blowup m).n → Fin G.n := fun x =>
    ⟨x.val / m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact x.isLt)⟩
  refine ⟨C.image proj, ?_, ?_⟩
  · intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x, hxC, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hyC, rfl⟩
    have hedge := hC x hxC y hyC (fun heq => huv (congrArg proj heq))
    rw [FinGraph.hasEdge_blowup G hm x.val y.val x.isLt y.isLt] at hedge
    have hne : (x.val / m == y.val / m) = false := beq_false_of_ne (fun heq => huv (Fin.ext heq))
    simp only [Bool.and_eq_true, hne, Bool.false_or] at hedge
    exact hedge.2
  · rw [Finset.card_eq_sum_card_image proj C]
    have hfib : ∀ u ∈ C.image proj, (C.filter (fun x => proj x = u)).card ≤ m := by
      intro u _
      let g : Fin (G.blowup m).n → Fin m := fun x => ⟨x.val % m, Nat.mod_lt x.val hm⟩
      have hginj : Set.InjOn g (C.filter (fun x => proj x = u) : Set (Fin (G.blowup m).n)) := by
        intro x hx y hy hxy
        have hpx : x.val / m = u.val := congrArg Fin.val (Finset.mem_filter.mp hx).2
        have hpy : y.val / m = u.val := congrArg Fin.val (Finset.mem_filter.mp hy).2
        have hmod : x.val % m = y.val % m := congrArg Fin.val hxy
        apply Fin.ext
        have hdx := Nat.div_add_mod x.val m
        have hdy := Nat.div_add_mod y.val m
        rw [hpx] at hdx; rw [hpy] at hdy; omega
      calc (C.filter (fun x => proj x = u)).card
          = ((C.filter (fun x => proj x = u)).image g).card :=
              (Finset.card_image_of_injOn hginj).symm
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
        _ = m := by simp
    calc ∑ u ∈ C.image proj, (C.filter (fun x => proj x = u)).card
        ≤ ∑ _u ∈ C.image proj, m := Finset.sum_le_sum hfib
      _ = m * (C.image proj).card := by simp [Nat.mul_comm]

private theorem left_clique_of_sub {G₁ : FinGraph} {H : FinGraph}
    (hH : ∀ a b : Fin H.n, a.val < G₁.n → b.val < G₁.n →
      H.hasEdge a.val b.val = G₁.hasEdge a.val b.val)
    {C : Finset (Fin H.n)} (hC : H.isClique C) (hsub : ∀ x ∈ C, x.val < G₁.n) :
    G₁.hasClique C.card := by
  by_cases hne : C.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hpos : 0 < G₁.n := Nat.lt_of_le_of_lt (Nat.zero_le _) (hsub x₀ hx₀)
    let f : Fin H.n → Fin G₁.n := fun x => if h : x.val < G₁.n then ⟨x.val, h⟩ else ⟨0, hpos⟩
    have hinj : Set.InjOn f (C : Set (Fin H.n)) := fun a ha b hb hab => by
      simp only [f, hsub a ha, hsub b hb, ↓reduceDIte, Fin.mk.injEq] at hab
      exact Fin.ext hab
    refine ⟨C.image f, ?_, Finset.card_image_of_injOn hinj⟩
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
    have he := hC a ha b hb (fun h => huv (congrArg f h))
    rw [hH a b (hsub a ha) (hsub b hb)] at he
    simpa [f, hsub a ha, hsub b hb] using he
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact ⟨∅, by simp [FinGraph.isClique], rfl⟩

private theorem right_clique_of_sub {G₁ G₂ : FinGraph} {H : FinGraph} (hHn : H.n = G₁.n + G₂.n)
    (hH : ∀ a b : Fin H.n, G₁.n ≤ a.val → G₁.n ≤ b.val →
      H.hasEdge a.val b.val = G₂.hasEdge (a.val - G₁.n) (b.val - G₁.n))
    {C : Finset (Fin H.n)} (hC : H.isClique C) (hsub : ∀ x ∈ C, G₁.n ≤ x.val) :
    G₂.hasClique C.card := by
  by_cases hne : C.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hpos : 0 < G₂.n := by have := x₀.isLt; have := hsub x₀ hx₀; omega
    let f : Fin H.n → Fin G₂.n := fun x =>
      if h : G₁.n ≤ x.val then ⟨x.val - G₁.n, by have := x.isLt; omega⟩ else ⟨0, hpos⟩
    have hinj : Set.InjOn f (C : Set (Fin H.n)) := fun a ha b hb hab => by
      have ha' := hsub a ha; have hb' := hsub b hb
      simp only [f, ha', hb', ↓reduceDIte, Fin.mk.injEq] at hab
      exact Fin.ext (by omega)
    refine ⟨C.image f, ?_, Finset.card_image_of_injOn hinj⟩
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
    have he := hC a ha b hb (fun h => huv (congrArg f h))
    rw [hH a b (hsub a ha) (hsub b hb)] at he
    simpa [f, hsub a ha, hsub b hb] using he
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact ⟨∅, by simp [FinGraph.isClique], rfl⟩

/-- For `k ≥ 1`, `G₁ ⊔ G₂` has a `k`-clique iff `G₁` or `G₂` has a `k`-clique. -/
theorem FinGraph.hasClique_disjUnion_iff (G₁ G₂ : FinGraph) {k : ℕ} (hk : 1 ≤ k) :
    (G₁.disjUnion G₂).hasClique k ↔ G₁.hasClique k ∨ G₂.hasClique k := by
  have hL : ∀ a b : Fin (G₁.disjUnion G₂).n, a.val < G₁.n → b.val < G₁.n →
      (G₁.disjUnion G₂).hasEdge a.val b.val = G₁.hasEdge a.val b.val := by
    intro a b ha hb
    have ha' : a.val < G₁.n + G₂.n := a.isLt
    have hb' : b.val < G₁.n + G₂.n := b.isLt
    unfold FinGraph.disjUnion; rw [FinGraph.hasEdge_ofEdge]
    simp only [ha, hb, ha', hb', and_self, ↓reduceIte, decide_true, Bool.and_true,
      G₁.hasEdge_symm b.val a.val, Bool.or_self]
    by_cases h : a.val = b.val
    · rw [h]; simp
    · simp [bne_iff_ne.mpr h]
  have hR : ∀ a b : Fin (G₁.disjUnion G₂).n, G₁.n ≤ a.val → G₁.n ≤ b.val →
      (G₁.disjUnion G₂).hasEdge a.val b.val = G₂.hasEdge (a.val - G₁.n) (b.val - G₁.n) := by
    intro a b ha hb
    have ha' : a.val < G₁.n + G₂.n := a.isLt
    have hb' : b.val < G₁.n + G₂.n := b.isLt
    unfold FinGraph.disjUnion; rw [FinGraph.hasEdge_ofEdge]
    have hna : ¬(a.val < G₁.n) := by omega
    simp only [hna, false_and, ↓reduceIte, ha, hb, ha', hb', and_self, decide_true, Bool.and_true,
      G₂.hasEdge_symm (b.val - G₁.n) (a.val - G₁.n)]
    by_cases h : a.val = b.val
    · rw [h]; simp
    · simp [bne_iff_ne.mpr h]
  constructor
  · rintro ⟨C, hC, hcard⟩
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    by_cases hleft : x₀.val < G₁.n
    · left
      have hall : ∀ x ∈ C, x.val < G₁.n := fun x hx => by
        by_cases heq : x = x₀
        · subst heq; exact hleft
        · have he := hC x hx x₀ hx₀ heq
          unfold FinGraph.disjUnion at he; rw [FinGraph.hasEdge_ofEdge] at he
          by_contra hge
          have hge' : G₁.n ≤ x.val := by omega
          simp [hleft, hge', Nat.not_lt.mpr hge', Nat.not_le.mpr hleft] at he
      exact hcard ▸ left_clique_of_sub hL hC hall
    · right
      have hge₀ : G₁.n ≤ x₀.val := by omega
      have hall : ∀ x ∈ C, G₁.n ≤ x.val := fun x hx => by
        by_cases heq : x = x₀
        · subst heq; exact hge₀
        · have he := hC x hx x₀ hx₀ heq
          unfold FinGraph.disjUnion at he; rw [FinGraph.hasEdge_ofEdge] at he
          by_contra hlt
          have hlt' : x.val < G₁.n := by omega
          simp [hge₀, hlt', Nat.not_lt.mpr hge₀, Nat.not_le.mpr hlt'] at he
      exact hcard ▸ right_clique_of_sub rfl hR hC hall
  · rintro (⟨S, hS, hcard⟩ | ⟨S, hS, hcard⟩)
    · let f : Fin G₁.n → Fin (G₁.disjUnion G₂).n :=
        fun u => ⟨u.val, by change u.val < G₁.n + G₂.n; omega⟩
      have hinj : Function.Injective f := fun a b h => Fin.ext (by
        have hv : (f a).val = (f b).val := congrArg Fin.val h; exact hv)
      refine ⟨S.image f, ?_, by rw [Finset.card_image_of_injective _ hinj, hcard]⟩
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      rw [hL _ _ a.isLt b.isLt]; exact hS a ha b hb (fun h => hxy (congrArg f h))
    · let f : Fin G₂.n → Fin (G₁.disjUnion G₂).n :=
        fun u => ⟨G₁.n + u.val, by change G₁.n + u.val < G₁.n + G₂.n; omega⟩
      have hinj : Function.Injective f :=
        fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
      refine ⟨S.image f, ?_, by rw [Finset.card_image_of_injective _ hinj, hcard]⟩
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      rw [hR _ _ (by simp [f]) (by simp [f])]
      simpa [f] using hS a ha b hb (fun h => hxy (congrArg f h))

/-- Exact clique-sum characterization of the graph join `G₁ ∨ G₂`. -/
theorem FinGraph.hasClique_join_iff (G₁ G₂ : FinGraph) (k : ℕ) :
    (G₁.join G₂).hasClique k ↔
      ∃ k₁ k₂ : ℕ, k₁ + k₂ = k ∧ G₁.hasClique k₁ ∧ G₂.hasClique k₂ := by
  have hL : ∀ a b : Fin (G₁.join G₂).n, a.val < G₁.n → b.val < G₁.n →
      (G₁.join G₂).hasEdge a.val b.val = G₁.hasEdge a.val b.val := by
    intro a b ha hb
    have ha' : a.val < G₁.n + G₂.n := a.isLt
    have hb' : b.val < G₁.n + G₂.n := b.isLt
    unfold FinGraph.join; rw [FinGraph.hasEdge_ofEdge]
    simp only [ha, hb, ha', hb', and_self, ↓reduceIte, decide_true, Bool.and_true,
      G₁.hasEdge_symm b.val a.val, Bool.or_self]
    by_cases h : a.val = b.val
    · rw [h]; simp
    · simp [bne_iff_ne.mpr h]
  have hR : ∀ a b : Fin (G₁.join G₂).n, G₁.n ≤ a.val → G₁.n ≤ b.val →
      (G₁.join G₂).hasEdge a.val b.val = G₂.hasEdge (a.val - G₁.n) (b.val - G₁.n) := by
    intro a b ha hb
    have ha' : a.val < G₁.n + G₂.n := a.isLt
    have hb' : b.val < G₁.n + G₂.n := b.isLt
    unfold FinGraph.join; rw [FinGraph.hasEdge_ofEdge]
    have hna : ¬(a.val < G₁.n) := by omega
    simp only [hna, false_and, ↓reduceIte, ha, hb, ha', hb', and_self, decide_true, Bool.and_true,
      G₂.hasEdge_symm (b.val - G₁.n) (a.val - G₁.n)]
    by_cases h : a.val = b.val
    · rw [h]; simp
    · simp [bne_iff_ne.mpr h]
  constructor
  · rintro ⟨C, hC, hcard⟩
    let C₁ := C.filter (fun x => x.val < G₁.n)
    let C₂ := C.filter (fun x => ¬(x.val < G₁.n))
    have hdisj : Disjoint C₁ C₂ :=
      Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
    have hsum : C₁.card + C₂.card = k := by
      rw [← Finset.card_union_of_disjoint hdisj, Finset.filter_union_filter_not_eq, hcard]
    refine ⟨C₁.card, C₂.card, hsum, ?_, ?_⟩
    · exact left_clique_of_sub hL
        (fun a ha b hb hab => hC a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab)
        (fun x hx => (Finset.mem_filter.mp hx).2)
    · exact right_clique_of_sub rfl hR
        (fun a ha b hb hab => hC a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab)
        (fun x hx => Nat.le_of_not_lt (Finset.mem_filter.mp hx).2)
  · rintro ⟨k₁, k₂, hk, ⟨S₁, hS₁, hc₁⟩, ⟨S₂, hS₂, hc₂⟩⟩
    let f₁ : Fin G₁.n → Fin (G₁.join G₂).n :=
      fun u => ⟨u.val, by change u.val < G₁.n + G₂.n; omega⟩
    let f₂ : Fin G₂.n → Fin (G₁.join G₂).n :=
      fun u => ⟨G₁.n + u.val, by change G₁.n + u.val < G₁.n + G₂.n; omega⟩
    have hf₁ : Function.Injective f₁ := fun a b h => Fin.ext (by
      have hv : (f₁ a).val = (f₁ b).val := congrArg Fin.val h; exact hv)
    have hf₂ : Function.Injective f₂ :=
      fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [f₂] at this; omega)
    have hdisj : Disjoint (S₁.image f₁) (S₂.image f₂) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, _, heq⟩
      have := congrArg Fin.val heq; dsimp [f₁, f₂] at this; omega
    refine ⟨S₁.image f₁ ∪ S₂.image f₂, ?_, by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf₁,
        Finset.card_image_of_injective _ hf₂, hc₁, hc₂, hk]⟩
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
    · rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy1 with ⟨b, hb, rfl⟩
      rw [hL _ _ a.isLt b.isLt]; exact hS₁ a ha b hb (fun h => hxy (congrArg f₁ h))
    · rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨b, _, rfl⟩
      unfold FinGraph.join; rw [FinGraph.hasEdge_ofEdge]
      have hnb : ¬(G₁.n + b.val < G₁.n) := by omega
      have hna : ¬(G₁.n ≤ a.val) := by omega
      simp [f₁, f₂, bne_iff_ne.mpr (fun h => hxy (Fin.ext h)), a.isLt, b.isLt, hnb, hna,
        Nat.lt_add_right G₂.n a.isLt]
    · rcases Finset.mem_image.mp hx2 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hy1 with ⟨b, _, rfl⟩
      unfold FinGraph.join; rw [FinGraph.hasEdge_ofEdge]
      have hna : ¬(G₁.n + a.val < G₁.n) := by omega
      have hnb : ¬(G₁.n ≤ b.val) := by omega
      simp [f₁, f₂, bne_iff_ne.mpr (fun h => hxy (Fin.ext h)), a.isLt, b.isLt, hna, hnb,
        Nat.lt_add_right G₂.n b.isLt]
    · rcases Finset.mem_image.mp hx2 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨b, hb, rfl⟩
      rw [hR _ _ (by simp [f₂]) (by simp [f₂])]
      simpa [f₂] using hS₂ a ha b hb (fun h => hxy (congrArg f₂ h))

/-! ## Section 2: `SAT_UNSAT` Membership and `D^P`-Completeness -/

/-- Unconditional membership `SAT ∈ NP`. -/
theorem satLang_inNP : InNP satLang := by
  refine ⟨verifyCNFSatCert, inP_of_wordProg (.prim .checkCNFSat) (fun _ => rfl), 1, 1, fun x => ?_⟩
  unfold satLang verifyCNFSatCert; simp only [unpairWord_pairWord]
  cases hd : decodeCNF x with
  | none => simp
  | some φ =>
      have ⟨_, hbd⟩ := decodeCNF_bounds hd
      rw [CNF.satBool_eq_true_iff]; unfold CNF.isSat; constructor
      · rintro ⟨w, hlen, hev⟩
        exact ⟨w, by simp only [pow_one, one_mul]; omega, by simp [hlen, hev]⟩
      · rintro ⟨w, _, h⟩; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨w, h.1, h.2⟩

/-- Unconditional membership `UNSAT ∈ co-NP`. -/
theorem unsatLang_inCoNP : InCoNP unsatLang := by
  unfold InCoNP unsatLang; have heq : (fun x => !!satLang x) = satLang := by funext x; simp
  rw [heq]; exact satLang_inNP

/-- Unconditional membership `SAT_UNSAT ∈ D^P`. -/
theorem satUnsatLang_inDP : InDP satUnsatLang := by
  let decSecond : Word → Bool := fun w =>
    match unpairWord w with
    | some (_, w₂) => match decodeCNF w₂ with | some _ => true | none => false
    | none => false
  let L₁ : Word → Bool := fun w => satLang (PrimOp.fst.eval w) && decSecond w
  let L₂ : Word → Bool := fun w => !satLang (PrimOp.snd.eval w)
  have hDecP : InP decSecond := by
    let pCheck : WordProg :=
      .comp (.pair (.prim .snd) (.prim (.const [])))
        (.comp (.prim .checkTwoSatWitness) (.prim .notBit))
    refine inP_of_wordProg pCheck (fun w => ?_)
    simp only [pCheck, decSecond, WordProg.eval, PrimOp.eval, unpairWord_pairWord,
      List.headD_cons, verifyNotAtMostOneSatCert]
    cases hu : unpairWord w with
    | none => simp [decodeCNF, decodeNatUnary]
    | some p =>
        rcases p with ⟨w₁, w₂⟩; dsimp only
        cases hd : decodeCNF w₂ with
        | none => simp
        | some _ => simp [unpairWord, decodePrefixed]
  have hL₁ : InNP L₁ := inNP_inter
    (inNP_closed_under_polyManyOneRed
      ⟨PrimOp.fst.eval, polyTimeFn_of_wordProg (.prim .fst) (fun _ => rfl), fun _ => rfl⟩
      satLang_inNP)
    (inP_subset_inNP hDecP)
  have hL₂ : InCoNP L₂ := by
    unfold InCoNP L₂
    have heq : (fun w => !!satLang (PrimOp.snd.eval w)) = fun w => satLang (PrimOp.snd.eval w) := by
      funext w; simp
    rw [heq]
    exact inNP_closed_under_polyManyOneRed
      ⟨PrimOp.snd.eval, polyTimeFn_of_wordProg (.prim .snd) (fun _ => rfl), fun _ => rfl⟩
      satLang_inNP
  refine ⟨L₁, L₂, hL₁, hL₂, fun w => ?_⟩
  simp only [satUnsatLang, L₁, L₂, decSecond, PrimOp.eval]
  cases hu : unpairWord w with
  | none => simp [satLang, decodeCNF, decodeNatUnary]
  | some p =>
      rcases p with ⟨w₁, w₂⟩; dsimp only
      cases h1 : decodeCNF w₁ <;> cases h2 : decodeCNF w₂ <;> simp [satLang, h1, h2]

/-- Canonical `D^P`-completeness of `SAT_UNSAT` under `NP`-hardness of `SAT`
(Papadimitriou–Yannakakis 1984, Theorem 1). -/
theorem satUnsatLang_dpComplete_of_sat_npHard (hSatHard : IsNPHard satLang) :
    IsDPComplete satUnsatLang := by
  refine ⟨satUnsatLang_inDP, fun A hA => ?_⟩
  rcases hA with ⟨L₁, L₂, hL₁, hL₂, hEq⟩
  obtain ⟨f₁, ⟨pf₁, _, _, _, hpf₁⟩, hred₁⟩ := hSatHard L₁ hL₁
  obtain ⟨f₂, ⟨pf₂, _, _, _, hpf₂⟩, hred₂⟩ := hSatHard (fun x => !L₂ x) hL₂
  let unsatConst : Word := encodeCNF ⟨1, [[⟨0, false⟩], [⟨0, true⟩]]⟩
  have hUnsatDec : decodeCNF unsatConst = some ⟨1, [[⟨0, false⟩], [⟨0, true⟩]]⟩ :=
    decodeCNF_encodeCNF (fun c hc l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; simp))
  have hUnsatFalse : (⟨1, [[⟨0, false⟩], [⟨0, true⟩]]⟩ : CNF).satBool = false := by decide
  let isValidF2 : WordProg :=
    .comp (.pair pf₂ (.prim (.const []))) (.comp (.prim .checkTwoSatWitness) (.prim .notBit))
  let prog : WordProg := .pair pf₁ (.ite isValidF2 pf₂ (.prim (.const unsatConst)))
  refine ⟨prog.eval, polyTimeFn_of_wordProg prog (fun _ => rfl), fun x => ?_⟩
  have hL2 : L₂ x = !satLang (f₂ x) := by have := congrArg (! ·) (hred₂ x); simpa using this
  rw [hEq x, hred₁ x, hL2]
  simp only [prog, isValidF2, satUnsatLang, WordProg.eval, PrimOp.eval, unpairWord_pairWord,
    List.headD_cons, hpf₁, hpf₂, verifyNotAtMostOneSatCert]
  cases hd1 : decodeCNF (f₁ x) with
  | none =>
      cases hd2 : decodeCNF (f₂ x) with
      | none => simp [satLang, hd1]
      | some ψ => simp [satLang, hd1]
  | some φ =>
      cases hd2 : decodeCNF (f₂ x) with
      | none => simp [satLang, hd1, hd2, hUnsatDec, hUnsatFalse]
      | some ψ => simp [satLang, hd1, hd2, unpairWord, decodePrefixed]

/-! ## Section 3: Karp `CNF → CLIQUE` and the Exact PY84 Blow-Up Join Reduction -/

/-- `addTautClause φ` is well-formed whenever `φ` is well-formed. -/
theorem addTautClause_wellFormed {φ : CNF} (hwf : φ.wellFormed) :
    (addTautClause φ).wellFormed := by
  intro c hc l hl
  simp only [addTautClause, List.mem_cons] at hc
  rcases hc with rfl | hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp [addTautClause]
  · exact Nat.lt_of_lt_of_le (hwf c hm l hl) (Nat.le_max_left _ _)

/-- `addTautClause φ` preserves satisfiability identically. -/
theorem addTautClause_isSat_iff {φ : CNF} (hwf : φ.wellFormed) :
    (addTautClause φ).isSat ↔ φ.isSat := by
  have htaut : ∀ w : Word, Clause.evalWord [⟨0, false⟩, ⟨0, true⟩] w = true := fun w => by
    simp only [Clause.evalWord, Literal.evalWord, List.any_cons, List.any_nil, Bool.or_false]
    cases w.getD 0 false <;> rfl
  constructor
  · rintro ⟨w, hlen, hev⟩
    simp only [addTautClause, CNF.evalWord, List.all_cons, List.all_eq_true,
      Bool.and_eq_true] at hev
    refine ⟨w.take φ.numVars,
      by rw [List.length_take, hlen]; exact Nat.min_eq_left (Nat.le_max_left _ _), ?_⟩
    simp only [CNF.evalWord, List.all_eq_true]
    intro c hc
    obtain ⟨l, hl, hlev⟩ := List.any_eq_true.mp (hev.2 c hc)
    refine List.any_eq_true.mpr ⟨l, hl, ?_⟩
    have hget : (w.take φ.numVars).getD l.var false = w.getD l.var false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (hwf c hc l hl)]
    unfold Literal.evalWord at hlev ⊢
    rwa [hget]
  · rintro ⟨w, hlen, hev⟩
    let w' := w ++ List.replicate (max φ.numVars 1 - φ.numVars) false
    refine ⟨w',
      by simp only [w', List.length_append, List.length_replicate, hlen, addTautClause]; omega, ?_⟩
    simp only [addTautClause, CNF.evalWord, List.all_cons, List.all_eq_true, Bool.and_eq_true]
    refine ⟨htaut w', fun c hc => ?_⟩
    obtain ⟨l, hl, hlev⟩ := List.any_eq_true.mp (List.all_eq_true.mp hev c hc)
    refine List.any_eq_true.mpr ⟨l, hl, ?_⟩
    have hget : w'.getD l.var false = w.getD l.var false := by
      simp [w', List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hwf c hc l hl)]
    unfold Literal.evalWord at hlev ⊢
    rwa [hget]

/-- Exactness of Karp's `CNF → CLIQUE` graph:
1. Every clique in `karpGraph φ` has size at most `φ.clauses.length`;
2. `karpGraph φ` has a `φ.clauses.length`-clique iff `φ.isSat`. -/
theorem karpGraph_clique_iff {φ : CNF} (hwf : φ.wellFormed) :
    (∀ r : ℕ, (karpGraph φ).hasClique r → r ≤ φ.clauses.length) ∧
    ((karpGraph φ).hasClique φ.clauses.length ↔ φ.isSat) := by
  set occs := cnfOccurrences φ
  have hocc_clause : ∀ p : Fin occs.length, (occs[p.val]).1 < φ.clauses.length := fun p => by
    have hmem : occs[p.val] ∈ occs := List.getElem_mem p.isLt
    unfold occs cnfOccurrences at hmem
    rcases List.mem_flatMap.mp hmem with ⟨⟨c, i⟩, hci, hcl⟩
    rcases List.mem_map.mp hcl with ⟨l, _, heq⟩
    have hi := List.mem_zipIdx hci
    have hfst : (occs[p.val]).1 = i := congrArg Prod.fst heq.symm
    rw [hfst]; simp only [Nat.zero_add] at hi; exact hi.2.1
  have hocc_lit : ∀ p : Fin occs.length,
      ∃ c ∈ φ.clauses, φ.clauses[(occs[p.val]).1]'(hocc_clause p) = c ∧ (occs[p.val]).2 ∈ c := by
    intro p
    have hmem : occs[p.val] ∈ occs := List.getElem_mem p.isLt
    unfold occs cnfOccurrences at hmem
    rcases List.mem_flatMap.mp hmem with ⟨⟨c, i⟩, hci, hcl⟩
    rcases List.mem_map.mp hcl with ⟨l, hl, heq⟩
    have hi := List.mem_zipIdx hci; simp only [Nat.zero_add] at hi
    have hfst : (occs[p.val]).1 = i := congrArg Prod.fst heq.symm
    have hsnd : (occs[p.val]).2 = l := congrArg Prod.snd heq.symm
    refine ⟨c, hi.2.2 ▸ List.getElem_mem hi.2.1, ?_, hsnd ▸ hl⟩
    simpa [hfst] using hi.2.2.symm
  let clsOf : Fin (karpGraph φ).n → Fin φ.clauses.length := fun p =>
    ⟨(occs[p.val]'p.isLt).1, hocc_clause ⟨p.val, p.isLt⟩⟩
  have hclsInj : ∀ {C : Finset (Fin (karpGraph φ).n)}, (karpGraph φ).isClique C →
      Set.InjOn clsOf (C : Set (Fin (karpGraph φ).n)) := by
    intro C hC p hp q hq heq
    by_contra hne
    have hedge := hC p hp q hq hne
    unfold karpGraph at hedge; rw [FinGraph.hasEdge_ofEdge] at hedge
    have hci : (occs[p.val]'p.isLt).1 = (occs[q.val]'q.isLt).1 := congrArg Fin.val heq
    simp [occs, List.getElem?_eq_getElem p.isLt, List.getElem?_eq_getElem q.isLt, hci] at hedge
  refine ⟨fun r ⟨C, hC, hcard⟩ => ?_, ?_⟩
  · calc r = (C.image clsOf).card := by rw [Finset.card_image_of_injOn (hclsInj hC), hcard]
      _ ≤ (Finset.univ : Finset (Fin φ.clauses.length)).card := Finset.card_le_univ _
      _ = φ.clauses.length := by simp
  constructor
  · rintro ⟨C, hC, hcard⟩
    have himg : C.image clsOf = Finset.univ := Finset.eq_univ_of_card _
      (by rw [Finset.card_image_of_injOn (hclsInj hC), hcard, Fintype.card_fin])
    let w : Word := (List.range φ.numVars).map (fun v =>
      decide (∃ p ∈ C, (occs[p.val]'p.isLt).2.var = v ∧ (occs[p.val]'p.isLt).2.neg = false))
    refine ⟨w, by simp [w], List.all_eq_true.mpr (fun c hc => ?_)⟩
    obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hc
    have hmem_img : (⟨idx, hidx_lt⟩ : Fin φ.clauses.length) ∈ C.image clsOf := by
      rw [himg]; exact Finset.mem_univ _
    rcases Finset.mem_image.mp hmem_img with ⟨p, hpC, hpcls⟩
    obtain ⟨c', _, hc'eq, hlit_in⟩ := hocc_lit ⟨p.val, p.isLt⟩
    have hidx_eq : (occs[p.val]'p.isLt).1 = idx := congrArg Fin.val hpcls
    have hc_eq : φ.clauses[idx]'hidx_lt = c' := by
      have h1 : φ.clauses[(occs[p.val]'p.isLt).1]'(hocc_clause ⟨p.val, p.isLt⟩) =
          φ.clauses[idx]'hidx_lt := by simp [hidx_eq]
      exact h1.symm.trans hc'eq
    have hlit_mem : (occs[p.val]'p.isLt).2 ∈ φ.clauses[idx]'hidx_lt := hc_eq ▸ hlit_in
    refine List.any_eq_true.mpr ⟨(occs[p.val]'p.isLt).2, hlit_mem, ?_⟩
    set l := (occs[p.val]'p.isLt).2
    have hwget : w.getD l.var false =
        decide (∃ q ∈ C, (occs[q.val]'q.isLt).2.var = l.var ∧ (occs[q.val]'q.isLt).2.neg = false) := by
      unfold w
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (hwf _ (List.getElem_mem hidx_lt) l hlit_mem)]
      simp
    unfold Literal.evalWord; rw [hwget]
    cases hneg : l.neg with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        exact ⟨p, hpC, rfl, hneg⟩
    | true =>
        simp only [↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
        rintro ⟨q, hqC, hqvar, hqneg⟩
        have hpq : p ≠ q := fun heq => by subst heq; rw [hneg] at hqneg; cases hqneg
        have hedge := hC p hpC q hqC hpq
        unfold karpGraph at hedge; rw [FinGraph.hasEdge_ofEdge] at hedge
        simp [occs, List.getElem?_eq_getElem p.isLt, List.getElem?_eq_getElem q.isLt, l,
          hqvar, hneg, hqneg] at hedge
  · rintro ⟨w, _, hev⟩
    have hex : ∀ i : Fin φ.clauses.length,
        ∃ p : Fin (karpGraph φ).n, (occs[p.val]'p.isLt).1 = i.val ∧
          (occs[p.val]'p.isLt).2.evalWord w = true := fun i => by
      obtain ⟨l, hl, hlev⟩ :=
        List.any_eq_true.mp (List.all_eq_true.mp hev _ (List.getElem_mem i.isLt))
      have hmem : (i.val, l) ∈ occs := List.mem_flatMap.mpr
        ⟨(φ.clauses[i.val]'i.isLt, i.val),
          List.mem_iff_getElem.mpr ⟨i.val, by simp [i.isLt], by simp⟩,
          List.mem_map.mpr ⟨l, hl, rfl⟩⟩
      obtain ⟨idx, hlt, heq⟩ := List.getElem_of_mem hmem
      have hfst : (occs[idx]'hlt).1 = i.val := congrArg Prod.fst heq
      have hsnd : (occs[idx]'hlt).2 = l := congrArg Prod.snd heq
      exact ⟨⟨idx, hlt⟩, hfst, hsnd ▸ hlev⟩
    choose f hf_cls hf_eval using hex
    have hfinj : Function.Injective f := fun i j hij =>
      Fin.ext (by rw [← hf_cls i, ← hf_cls j, hij])
    refine ⟨Finset.univ.image f, ?_, by rw [Finset.card_image_of_injective _ hfinj]; simp⟩
    intro p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h => hpq (congrArg f h)
    unfold karpGraph; rw [FinGraph.hasEdge_ofEdge]
    have hfi : (f i).val < occs.length := (f i).isLt
    have hfj : (f j).val < occs.length := (f j).isLt
    have hne_cls : ((occs[(f i).val]'hfi).1 != (occs[(f j).val]'hfj).1) = true := by
      have hi_cls := hf_cls i; have hj_cls := hf_cls j
      change ((occs[(f i).val]'hfi).1 != (occs[(f j).val]'hfj).1) = true
      rw [bne_iff_ne]; intro heq; exact hij (Fin.ext (hi_cls.symm.trans (heq.trans hj_cls)))
    have hnot_comp :
        (((occs[(f i).val]'hfi).2.var == (occs[(f j).val]'hfj).2.var) &&
          ((occs[(f i).val]'hfi).2.neg != (occs[(f j).val]'hfj).2.neg)) = false := by
      apply Bool.eq_false_iff.mpr
      intro ht'
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ht'
      set li : Literal := (occs[(f i).val]'hfi).2
      set lj : Literal := (occs[(f j).val]'hfj).2
      have he1 : li.evalWord w = true := hf_eval i
      have he2 : lj.evalWord w = true := hf_eval j
      unfold Literal.evalWord at he1 he2; rw [ht'.1] at he1
      cases hn1 : li.neg <;> cases hn2 : lj.neg <;> simp_all
    simp [occs, bne_iff_ne.mpr (fun h => hpq (Fin.ext h)), hfi, hfj, hne_cls, hnot_comp]

/-- **Exact PY84 Blow-Up Join Theorem:**
For all well-formed `CNF` formulas `φ, ψ`, letting `(H, K) := py84BlowupJoin φ ψ`:
`ω(H) = K ↔ (φ ∈ SAT ∧ ψ ∉ SAT)` with zero ambiguity across all four truth combinations. -/
theorem py84BlowupJoin_exactClique_iff {φ ψ : CNF} (hwf₁ : φ.wellFormed) (hwf₂ : ψ.wellFormed) :
    (py84BlowupJoin φ ψ).1.exactClique (py84BlowupJoin φ ψ).2 ↔ (φ.isSat ∧ ¬ψ.isSat) := by
  set φ' := addTautClause φ; set ψ' := addTautClause ψ
  have hwf₁' := addTautClause_wellFormed hwf₁; have hwf₂' := addTautClause_wellFormed hwf₂
  set k₁ := φ'.clauses.length; set k₂ := ψ'.clauses.length; set m := k₂ + 1
  have hk₁ : 1 ≤ k₁ := by simp [k₁, φ', addTautClause]
  have hk₂ : 1 ≤ k₂ := by simp [k₂, ψ', addTautClause]
  have hm : 0 < m := by omega
  set G₁ := (karpGraph φ').blowup m
  set G₂' := (karpGraph ψ').disjUnion (FinGraph.completeGraph (k₂ - 1))
  obtain ⟨hbd₁, hiff₁⟩ := karpGraph_clique_iff hwf₁'
  obtain ⟨hbd₂, hiff₂⟩ := karpGraph_clique_iff hwf₂'
  have hG₂'_sub : G₂'.hasClique (k₂ - 1) := by
    by_cases h0 : k₂ - 1 = 0
    · rw [h0]; exact ⟨∅, by simp [FinGraph.isClique], rfl⟩
    · rw [FinGraph.hasClique_disjUnion_iff _ _ (by omega)]
      exact Or.inr ((FinGraph.hasClique_completeGraph_iff _ _).mpr le_rfl)
  have hG₂'_le : ∀ r, G₂'.hasClique r → r ≤ k₂ := fun r hr => by
    by_cases h0 : r = 0
    · omega
    · rw [FinGraph.hasClique_disjUnion_iff _ _ (by omega)] at hr
      rcases hr with h | h
      · exact hbd₂ r h
      · have := (FinGraph.hasClique_completeGraph_iff (k₂ - 1) r).mp h; omega
  have hG₂'_k2 : G₂'.hasClique k₂ ↔ ψ'.isSat := by
    rw [FinGraph.hasClique_disjUnion_iff _ _ hk₂, hiff₂, FinGraph.hasClique_completeGraph_iff]
    exact ⟨fun h => h.elim id (fun h => by omega), Or.inl⟩
  change (G₁.join G₂').exactClique (m * k₁ + (k₂ - 1)) ↔ φ.isSat ∧ ¬ψ.isSat
  rw [← addTautClause_isSat_iff hwf₁, ← addTautClause_isSat_iff hwf₂]
  unfold FinGraph.exactClique; constructor
  · rintro ⟨hHas, hNoSucc⟩
    obtain ⟨r₁, r₂, hsum, ⟨C₁, hC₁, hC₁c⟩, hr₂⟩ := (FinGraph.hasClique_join_iff _ _ _).mp hHas
    have hr₂_le := hG₂'_le r₂ hr₂
    obtain ⟨C₁', hC₁', hproj⟩ := FinGraph.blowup_clique_project (karpGraph φ') hm hC₁
    have hC₁'_le := hbd₁ C₁'.card ⟨C₁', hC₁', rfl⟩
    have hφ' : φ'.isSat := by
      have hge : k₁ ≤ C₁'.card := by
        by_contra hlt
        have hmul : m * C₁'.card ≤ m * (k₁ - 1) := Nat.mul_le_mul_left m (by omega)
        have hsub : m * (k₁ - 1) = m * k₁ - m := by
          simpa [Nat.mul_one] using Nat.mul_sub_left_distrib m k₁ 1
        have hmk : m ≤ m * k₁ := Nat.le_mul_of_pos_right m hk₁
        omega
      exact hiff₁.mp ⟨C₁', hC₁', le_antisymm hC₁'_le hge⟩
    refine ⟨hφ', fun hψ' => hNoSucc ((FinGraph.hasClique_join_iff _ _ _).mpr
      ⟨m * k₁, k₂, by omega,
        FinGraph.hasClique_blowup_of_hasClique (karpGraph φ') hm (hiff₁.mpr hφ'),
        hG₂'_k2.mpr hψ'⟩)⟩
  · rintro ⟨hφ', hψ'⟩
    refine ⟨(FinGraph.hasClique_join_iff _ _ _).mpr
      ⟨m * k₁, k₂ - 1, rfl,
        FinGraph.hasClique_blowup_of_hasClique (karpGraph φ') hm (hiff₁.mpr hφ'),
        hG₂'_sub⟩,
      fun hSucc => ?_⟩
    obtain ⟨r₁, r₂, hsum, ⟨C₁, hC₁, hC₁c⟩, hr₂⟩ := (FinGraph.hasClique_join_iff _ _ _).mp hSucc
    have hr₂_le : r₂ ≤ k₂ - 1 := by
      have := hG₂'_le r₂ hr₂; by_contra hgt
      have heq : r₂ = k₂ := by omega
      exact hψ' (hG₂'_k2.mp (heq ▸ hr₂))
    obtain ⟨C₁', hC₁', hproj⟩ := FinGraph.blowup_clique_project (karpGraph φ') hm hC₁
    have hC₁'_le : C₁'.card ≤ k₁ := hbd₁ C₁'.card ⟨C₁', hC₁', rfl⟩
    have hmul : m * C₁'.card ≤ m * k₁ := Nat.mul_le_mul_left m hC₁'_le
    omega

/-- Concrete polynomial-time many-one reduction `SAT_UNSAT ≤_m^p EXACT_CLIQUE`. -/
theorem satUnsat_red_exactClique : PolyManyOneRed satUnsatLang exactCliqueLang := by
  refine ⟨py84SatUnsatToExactCliqueFn,
    polyTimeFn_of_wordProg (.prim .redSatUnsatToExactClique) (fun _ => rfl), fun x => ?_⟩
  unfold satUnsatLang py84SatUnsatToExactCliqueFn exactCliqueLang
  cases hu : unpairWord x with
  | none => simp [unpairWord, decodePrefixed]
  | some p =>
      rcases p with ⟨w₁, w₂⟩; dsimp only
      cases h1 : decodeCNF w₁ with
      | none => simp [unpairWord, decodePrefixed]
      | some φ =>
          cases h2 : decodeCNF w₂ with
          | none => simp [unpairWord, decodePrefixed]
          | some ψ =>
              dsimp only
              simp only [unpairWord_pairWord, decodeGraph_encodeGraph]
              have hdu : decodeNatUnary (encodeNatUnary (py84BlowupJoin φ ψ).2) =
                  some ((py84BlowupJoin φ ψ).2, []) := by
                simpa using decodeNatUnary_encodeNatUnary (py84BlowupJoin φ ψ).2 []
              rw [hdu]; dsimp only; apply Bool.eq_iff_iff.mpr
              rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
                CNF.satBool_eq_true_iff, ne_eq, CNF.satBool_eq_true_iff, FinGraph.exactCliqueBool_eq_true_iff]
              have hnorm :
                  (FinGraph.ofEdge (py84BlowupJoin φ ψ).1.n
                    (py84BlowupJoin φ ψ).1.hasEdge).exactClique (py84BlowupJoin φ ψ).2 ↔
                  (py84BlowupJoin φ ψ).1.exactClique (py84BlowupJoin φ ψ).2 := by
                simp only [FinGraph.exactClique, FinGraph.hasClique, FinGraph.isClique,
                  FinGraph.ofEdge_n, FinGraph.hasEdge_normalize]; rfl
              rw [hnorm]
              exact (py84BlowupJoin_exactClique_iff (decodeCNF_bounds h1).1 (decodeCNF_bounds h2).1).symm

/-! ## Section 4: `EXACT_CLIQUE`, `EXACT_INDSET`, `EXACT_VERTEX_COVER`, `UNIQUE_SAT`, `MIN_UNSAT`,
and `CRITICAL_CLIQUE` -/

private theorem inNP_graphMask {op : PrimOp} {pred : FinGraph → ℕ → Word → Bool}
    {prop : FinGraph → ℕ → Bool}
    (hop : ∀ xw, op.eval xw = [verifyGraphMaskCert pred xw])
    (hlen : ∀ G k m, pred G k m = true → m.length = G.n)
    (hiff : ∀ G k, prop G k = true ↔ ∃ m : Word, pred G k m = true) :
    InNP (fun x => match unpairWord x with
      | some (wG, wK) => match decodeGraph wG, decodeNatUnary wK with
          | some G, some (k, []) => prop G k | _, _ => false
      | none => false) := by
  refine ⟨verifyGraphMaskCert pred, inP_of_wordProg (.prim op) (fun xw => by simp [WordProg.eval, hop]),
    1, 1, fun x => ?_⟩
  unfold verifyGraphMaskCert; simp only [unpairWord_pairWord]
  cases hu : unpairWord x with
  | none => simp
  | some p =>
      rcases p with ⟨wG, wK⟩; dsimp only
      have hpx := decodePrefixed_length_eq x hu
      cases hG : decodeGraph wG with
      | none => simp
      | some G =>
          have hlG := decodeGraph_length_eq hG
          cases hK : decodeNatUnary wK with
          | none => simp
          | some q =>
              rcases q with ⟨k, qrest⟩
              cases qrest with
              | cons _ _ => simp
              | nil =>
                  dsimp only; rw [hiff G k]; constructor
                  · rintro ⟨m, hm⟩
                    have hml := hlen G k m hm
                    exact ⟨m, by simp only [pow_one, one_mul]; omega, hm⟩
                  · rintro ⟨m, _, hm⟩; exact ⟨m, hm⟩

private theorem inCoNP_graphMask {op : PrimOp} {pred : FinGraph → ℕ → Word → Bool}
    {prop : FinGraph → ℕ → Bool}
    (hop : ∀ xw, op.eval xw = [verifyGraphMaskCert pred xw])
    (hlen : ∀ G k m, pred G k m = true → m.length = G.n)
    (hiff : ∀ G k, prop G k = true ↔ ∃ m : Word, pred G k m = true) :
    InCoNP (fun x => match unpairWord x with
      | some (wG, wK) => match decodeGraph wG, decodeNatUnary wK with
          | some G, some (k, []) => !prop G k | _, _ => true
      | none => true) := by
  unfold InCoNP
  have heq : (fun x => !(match unpairWord x with
      | some (wG, wK) => match decodeGraph wG, decodeNatUnary wK with
          | some G, some (k, []) => !prop G k | _, _ => true
      | none => true)) =
      (fun x => match unpairWord x with
      | some (wG, wK) => match decodeGraph wG, decodeNatUnary wK with
          | some G, some (k, []) => prop G k | _, _ => false
      | none => false) := by
    funext x
    cases hu : unpairWord x with
    | none => simp
    | some p =>
        rcases p with ⟨wG, wK⟩; dsimp only
        cases hG : decodeGraph wG <;> cases hK : decodeNatUnary wK with
        | none => simp
        | some q => rcases q with ⟨k, qrest⟩; cases qrest <;> simp
  rw [heq]; exact inNP_graphMask hop hlen hiff

/-- Unconditional membership `EXACT_CLIQUE ∈ D^P`. -/
theorem exactCliqueLang_inDP : InDP exactCliqueLang := by
  have h1 := inNP_graphMask (op := .checkCliqueWitness)
    (pred := fun G k m => G.isCliqueMask m && (m.count true == k))
    (prop := fun G k => G.hasCliqueBool k) (fun _ => rfl)
    (fun G _ m hm => ((FinGraph.isCliqueMask_eq_true_iff G m).mp ((Bool.and_eq_true _ _).mp hm).1).1)
    (fun G k => by
      simp only [FinGraph.hasCliqueBool, List.any_eq_true, mem_allBitvecs_iff, Bool.and_eq_true,
        FinGraph.isCliqueMask_eq_true_iff, beq_iff_eq]
      exact ⟨fun ⟨m, _, hcl, hc⟩ => ⟨m, hcl, hc⟩, fun ⟨m, hcl, hc⟩ => ⟨m, hcl.1, hcl, hc⟩⟩)
  have h2 := inCoNP_graphMask (op := .checkCliqueSuccWitness)
    (pred := fun G k m => G.isCliqueMask m && (m.count true == k + 1))
    (prop := fun G k => G.hasCliqueBool (k + 1)) (fun _ => rfl)
    (fun G _ m hm => ((FinGraph.isCliqueMask_eq_true_iff G m).mp ((Bool.and_eq_true _ _).mp hm).1).1)
    (fun G k => by
      simp only [FinGraph.hasCliqueBool, List.any_eq_true, mem_allBitvecs_iff, Bool.and_eq_true,
        FinGraph.isCliqueMask_eq_true_iff, beq_iff_eq]
      exact ⟨fun ⟨m, _, hcl, hc⟩ => ⟨m, hcl, hc⟩, fun ⟨m, hcl, hc⟩ => ⟨m, hcl.1, hcl, hc⟩⟩)
  refine ⟨_, _, h1, h2, fun x => ?_⟩
  unfold exactCliqueLang
  cases hu : unpairWord x with
  | none => simp
  | some p =>
      rcases p with ⟨wG, wK⟩; dsimp only
      cases hG : decodeGraph wG with
      | none => simp
      | some G => cases hK : decodeNatUnary wK with
          | none => simp
          | some q => rcases q with ⟨k, qrest⟩; cases qrest <;> simp [FinGraph.exactCliqueBool]

/-- `EXACT_CLIQUE` is `D^P`-complete under `NP`-hardness of `SAT`. -/
theorem exactCliqueLang_dpComplete_of_sat_npHard (hSatHard : IsNPHard satLang) :
    IsDPComplete exactCliqueLang :=
  ⟨exactCliqueLang_inDP,
    isDPHard_of_polyManyOneRed (satUnsatLang_dpComplete_of_sat_npHard hSatHard).2
      satUnsat_red_exactClique⟩

/-- Concrete polynomial-time many-one reduction `EXACT_CLIQUE ≤_m^p EXACT_INDSET`. -/
theorem exactClique_red_exactIndSet : PolyManyOneRed exactCliqueLang exactIndSetLang := by
  refine ⟨exactCliqueToExactIndSetFn,
    polyTimeFn_of_wordProg (.prim .redExactCliqueToExactIndSet) (fun _ => rfl), fun x => ?_⟩
  unfold exactCliqueLang exactCliqueToExactIndSetFn exactIndSetLang
  cases hu : unpairWord x with
  | none => simp [unpairWord, decodePrefixed]
  | some p =>
      rcases p with ⟨wG, wK⟩; dsimp only
      cases hG : decodeGraph wG with
      | none => simp [unpairWord, decodePrefixed]
      | some G =>
          cases hK : decodeNatUnary wK with
          | none => simp [unpairWord, decodePrefixed]
          | some q =>
              rcases q with ⟨k, qrest⟩
              cases qrest with
              | cons _ _ => simp [unpairWord, decodePrefixed]
              | nil =>
                  dsimp only; simp only [unpairWord_pairWord, decodeGraph_encodeGraph]
                  have hdu : decodeNatUnary (encodeNatUnary k) = some (k, []) := by
                    simpa using decodeNatUnary_encodeNatUnary k []
                  rw [hdu]; dsimp only; apply Bool.eq_iff_iff.mpr
                  rw [FinGraph.exactCliqueBool_eq_true_iff, FinGraph.exactIndSetBool_eq_true_iff]
                  have hnorm :
                      (FinGraph.ofEdge G.complement.n G.complement.hasEdge).exactIndSet k ↔
                        G.complement.exactIndSet k := by
                    simp only [FinGraph.exactIndSet, FinGraph.hasIndSet, FinGraph.isIndSet,
                      FinGraph.ofEdge_n, FinGraph.hasEdge_normalize]; rfl
                  rw [hnorm, FinGraph.exactIndSet_complement_iff]

/-- Unconditional membership `EXACT_INDSET ∈ D^P`. -/
theorem exactIndSetLang_inDP : InDP exactIndSetLang := by
  have h1 := inNP_graphMask (op := .checkIndSetWitness)
    (pred := fun G k m => G.isIndSetMask m && (m.count true == k))
    (prop := fun G k => G.hasIndSetBool k) (fun _ => rfl)
    (fun G _ m hm => ((FinGraph.isIndSetMask_eq_true_iff G m).mp ((Bool.and_eq_true _ _).mp hm).1).1)
    (fun G k => by
      simp only [FinGraph.hasIndSetBool, List.any_eq_true, mem_allBitvecs_iff, Bool.and_eq_true,
        FinGraph.isIndSetMask_eq_true_iff, beq_iff_eq]
      exact ⟨fun ⟨m, _, his, hc⟩ => ⟨m, his, hc⟩, fun ⟨m, his, hc⟩ => ⟨m, his.1, his, hc⟩⟩)
  have h2 := inCoNP_graphMask (op := .checkIndSetSuccWitness)
    (pred := fun G k m => G.isIndSetMask m && (m.count true == k + 1))
    (prop := fun G k => G.hasIndSetBool (k + 1)) (fun _ => rfl)
    (fun G _ m hm => ((FinGraph.isIndSetMask_eq_true_iff G m).mp ((Bool.and_eq_true _ _).mp hm).1).1)
    (fun G k => by
      simp only [FinGraph.hasIndSetBool, List.any_eq_true, mem_allBitvecs_iff, Bool.and_eq_true,
        FinGraph.isIndSetMask_eq_true_iff, beq_iff_eq]
      exact ⟨fun ⟨m, _, his, hc⟩ => ⟨m, his, hc⟩, fun ⟨m, his, hc⟩ => ⟨m, his.1, his, hc⟩⟩)
  refine ⟨_, _, h1, h2, fun x => ?_⟩
  unfold exactIndSetLang
  cases hu : unpairWord x with
  | none => simp
  | some p =>
      rcases p with ⟨wG, wK⟩; dsimp only
      cases hG : decodeGraph wG with
      | none => simp
      | some G => cases hK : decodeNatUnary wK with
          | none => simp
          | some q => rcases q with ⟨k, qrest⟩; cases qrest <;> simp [FinGraph.exactIndSetBool]

/-- `EXACT_INDSET` is `D^P`-complete under `NP`-hardness of `SAT`. -/
theorem exactIndSetLang_dpComplete_of_sat_npHard (hSatHard : IsNPHard satLang) :
    IsDPComplete exactIndSetLang :=
  ⟨exactIndSetLang_inDP,
    isDPHard_of_polyManyOneRed (exactCliqueLang_dpComplete_of_sat_npHard hSatHard).2
      exactClique_red_exactIndSet⟩

/-- Concrete polynomial-time many-one reduction `EXACT_INDSET ≤_m^p EXACT_VERTEX_COVER`. -/
theorem exactIndSet_red_exactVertexCover :
    PolyManyOneRed exactIndSetLang exactVertexCoverLang := by
  refine ⟨exactIndSetToExactVertexCoverFn,
    polyTimeFn_of_wordProg (.prim .redExactIndSetToExactVertexCover) (fun _ => rfl), fun x => ?_⟩
  unfold exactIndSetLang exactIndSetToExactVertexCoverFn exactVertexCoverLang
  cases hu : unpairWord x with
  | none => simp [unpairWord, decodePrefixed]
  | some p =>
      rcases p with ⟨wG, wK⟩; dsimp only
      cases hG : decodeGraph wG with
      | none => simp [unpairWord, decodePrefixed]
      | some G =>
          cases hK : decodeNatUnary wK with
          | none => simp [unpairWord, decodePrefixed]
          | some q =>
              rcases q with ⟨k, qrest⟩
              cases qrest with
              | cons _ _ => simp [unpairWord, decodePrefixed]
              | nil =>
                  dsimp only
                  by_cases hle : k ≤ G.n
                  · simp only [hle, ↓reduceIte, unpairWord_pairWord, decodeGraph_encodeGraph]
                    have hdu : decodeNatUnary (encodeNatUnary (G.n - k)) = some (G.n - k, []) := by
                      simpa using decodeNatUnary_encodeNatUnary (G.n - k) []
                    rw [hdu]; dsimp only; apply Bool.eq_iff_iff.mpr
                    rw [FinGraph.exactIndSetBool_eq_true_iff,
                      FinGraph.exactVertexCoverBool_eq_true_iff]
                    have hnorm :
                        (FinGraph.ofEdge G.n G.hasEdge).exactVertexCover (G.n - k) ↔
                          G.exactVertexCover (G.n - k) := by
                      simp only [FinGraph.exactVertexCover, FinGraph.hasVertexCover,
                        FinGraph.isVertexCover, FinGraph.ofEdge_n, FinGraph.hasEdge_normalize]; rfl
                    rw [hnorm, FinGraph.exactVertexCover_iff_exactIndSet G hle]
                  · simp only [hle, ↓reduceIte, unpairWord_pairWord, decodeGraph_encodeGraph]
                    have hdu : decodeNatUnary (encodeNatUnary 0) = some (0, []) := by
                      simpa using decodeNatUnary_encodeNatUnary 0 []
                    rw [hdu]; dsimp only
                    have h1 : G.exactIndSetBool k = false := by
                      apply Bool.eq_false_iff.mpr
                      intro htr
                      rcases (FinGraph.exactIndSetBool_eq_true_iff G k).mp htr with ⟨⟨S, _, hcard⟩, _⟩
                      have := S.card_le_univ; rw [Fintype.card_fin] at this; omega
                    have h2 : (FinGraph.ofEdge (FinGraph.completeGraph 2).n
                        (FinGraph.completeGraph 2).hasEdge).exactVertexCoverBool 0 = false := by
                      decide
                    rw [h1, h2]

/-- Unconditional membership `EXACT_VERTEX_COVER ∈ D^P`. -/
theorem exactVertexCoverLang_inDP : InDP exactVertexCoverLang := by
  have h1 := inNP_graphMask (op := .checkVertexCoverWitness)
    (pred := fun G k m => G.isVertexCoverMask m && (m.count true == k))
    (prop := fun G k => G.hasVertexCoverBool k) (fun _ => rfl)
    (fun G _ m hm => ((FinGraph.isVertexCoverMask_eq_true_iff G m).mp ((Bool.and_eq_true _ _).mp hm).1).1)
    (fun G k => by
      simp only [FinGraph.hasVertexCoverBool, List.any_eq_true, mem_allBitvecs_iff,
        Bool.and_eq_true, FinGraph.isVertexCoverMask_eq_true_iff, beq_iff_eq]
      exact ⟨fun ⟨m, _, hvc, hc⟩ => ⟨m, hvc, hc⟩, fun ⟨m, hvc, hc⟩ => ⟨m, hvc.1, hvc, hc⟩⟩)
  have h2 := inCoNP_graphMask (op := .checkVertexCoverLtWitness)
    (pred := fun G k m => G.isVertexCoverMask m && decide (m.count true < k))
    (prop := fun G k => (List.range k).any (fun m => G.hasVertexCoverBool m)) (fun _ => rfl)
    (fun G _ m hm => ((FinGraph.isVertexCoverMask_eq_true_iff G m).mp ((Bool.and_eq_true _ _).mp hm).1).1)
    (fun G k => by
      simp only [List.any_eq_true, List.mem_range, FinGraph.hasVertexCoverBool, mem_allBitvecs_iff,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, FinGraph.isVertexCoverMask_eq_true_iff]
      exact ⟨fun ⟨m, hm, w, _, hw, hcnt⟩ => ⟨w, hw, hcnt ▸ hm⟩,
        fun ⟨w, hw, hlt⟩ => ⟨w.count true, hlt, w, hw.1, hw, rfl⟩⟩)
  refine ⟨_, _, h1, h2, fun x => ?_⟩
  unfold exactVertexCoverLang
  cases hu : unpairWord x with
  | none => simp
  | some p =>
      rcases p with ⟨wG, wK⟩; dsimp only
      cases hG : decodeGraph wG with
      | none => simp
      | some G => cases hK : decodeNatUnary wK with
          | none => simp
          | some q =>
              rcases q with ⟨k, qrest⟩
              cases qrest with
              | cons _ _ => simp
              | nil =>
                  simp only [FinGraph.exactVertexCoverBool]
                  congr 1
                  induction (List.range k) with
                  | nil => rfl
                  | cons a t ih => simp [ih]

/-- `EXACT_VERTEX_COVER` is `D^P`-complete under `NP`-hardness of `SAT`. -/
theorem exactVertexCoverLang_dpComplete_of_sat_npHard (hSatHard : IsNPHard satLang) :
    IsDPComplete exactVertexCoverLang :=
  ⟨exactVertexCoverLang_inDP,
    isDPHard_of_polyManyOneRed (exactIndSetLang_dpComplete_of_sat_npHard hSatHard).2
      exactIndSet_red_exactVertexCover⟩

/-- Unconditional membership `AT_MOST_ONE_SAT ∈ co-NP`. -/
theorem atMostOneSatLang_inCoNP : InCoNP atMostOneSatLang := by
  refine ⟨verifyNotAtMostOneSatCert,
    inP_of_wordProg (.prim .checkTwoSatWitness) (fun _ => rfl), 3, 1, fun x => ?_⟩
  unfold atMostOneSatLang verifyNotAtMostOneSatCert; simp only [unpairWord_pairWord]
  cases hd : decodeCNF x with
  | none =>
      dsimp only
      simp only [Bool.not_false, true_iff]
      exact ⟨[], by simp, trivial⟩
  | some φ =>
      dsimp only
      have ⟨_, hbd⟩ := decodeCNF_bounds hd
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, CNF.atMostOneSatBool_eq_true_iff]
      unfold CNF.isAtMostOneSat; constructor
      · intro hnot; push Not at hnot
        obtain ⟨w₁, w₂, h1, h2, he1, he2, hne⟩ := hnot
        exact ⟨pairWord w₁ w₂, by simp only [pairWord_length, h1, h2, pow_one]; omega,
          by simp [h1, h2, he1, he2, bne_iff_ne.mpr hne]⟩
      · rintro ⟨w, _, hw⟩
        cases hu : unpairWord w with
        | none => simp [hu] at hw
        | some p =>
            rcases p with ⟨w₁, w₂⟩
            simp only [hu, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hw
            intro hall; exact hw.1.1.2 (hall w₁ w₂ hw.1.1.1.1 hw.1.1.1.2 hw.1.2 hw.2)

/-- Unconditional membership `UNIQUE_SAT ∈ D^P`. -/
theorem uniqueSatLang_inDP : InDP uniqueSatLang :=
  ⟨satLang, atMostOneSatLang, satLang_inNP, atMostOneSatLang_inCoNP, fun x => by
    unfold uniqueSatLang satLang atMostOneSatLang; cases decodeCNF x <;> rfl⟩

/-- Exactness of `unsatToUniqueSatCNF`: `φ'` is well-formed and uniquely satisfiable iff `¬φ.isSat`. -/
theorem unsatToUniqueSatCNF_isUniqueSat_iff {φ : CNF} (hwf : φ.wellFormed) :
    (unsatToUniqueSatCNF φ).wellFormed ∧ ((unsatToUniqueSatCNF φ).isUniqueSat ↔ ¬φ.isSat) := by
  have hwf' : (unsatToUniqueSatCNF φ).wellFormed := fun c hc l hl => by
    simp only [unsatToUniqueSatCNF, List.mem_append, List.mem_map, List.mem_range] at hc
    rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨i, hi, rfl⟩
    · rcases List.mem_cons.mp hl with rfl | hl₀
      · simp [unsatToUniqueSatCNF]
      · exact Nat.lt_succ_of_lt (hwf c₀ hc₀ l hl₀)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> (simp only [unsatToUniqueSatCNF]; omega)
  refine ⟨hwf', ?_⟩
  let z := φ.numVars
  let wZero : Word := List.replicate z false ++ [false]
  have hwZero_len : wZero.length = (unsatToUniqueSatCNF φ).numVars := by
    simp [wZero, z, unsatToUniqueSatCNF]
  have hwZero_sat : (unsatToUniqueSatCNF φ).evalWord wZero = true := by
    simp only [unsatToUniqueSatCNF, CNF.evalWord, List.all_append, Bool.and_eq_true,
      List.all_map, List.all_eq_true, List.mem_range, Function.comp_def]
    constructor
    · intro _ _
      have hget : wZero.getD z false = false := by
        simp [wZero, List.getD_eq_getElem?_getD]
      simp [Clause.evalWord, Literal.evalWord, show wZero[φ.numVars]?.getD false = false from hget]
    · intro i hi
      have hget : wZero.getD i false = false := by
        have hlt : i < (List.replicate z false).length := by simp [z, hi]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        simp [z, hi]
      simp [Clause.evalWord, Literal.evalWord, show wZero[i]?.getD false = false from hget]
  have hsplit : ∀ w' : Word, w'.length = z + 1 →
      ((unsatToUniqueSatCNF φ).evalWord w' = true ↔
        w' = wZero ∨ (w'.getD z false = true ∧ φ.evalWord (w'.take z) = true)) := by
    intro w' hlen
    have htake_len : (w'.take z).length = z := by rw [List.length_take, hlen]; omega
    have hdecomp : w' = w'.take z ++ [w'.getD z false] := by
      have hlast : w'.drop z = [w'.getD z false] := by
        have hdlen : (w'.drop z).length = 1 := by simp [hlen]
        cases hd : w'.drop z with
        | nil => simp [hd] at hdlen
        | cons b rest =>
            cases rest with
            | cons _ _ => simp [hd] at hdlen
            | nil =>
                have hget : w'[z]'(by omega) = b := by
                  have h1 : (w'.drop z)[0]'(by omega) = w'[z + 0]'(by omega) := List.getElem_drop
                  simp only [Nat.add_zero] at h1; rw [← h1]; simp [hd]
                have hgetD : w'.getD z false = b := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; simp [hget]
                rw [hgetD]
      rw [← hlast, List.take_append_drop]
    have hget_lt : ∀ i < z, (w'.take z).getD i false = w'.getD i false := fun i hi => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
    constructor
    · intro hev
      simp only [unsatToUniqueSatCNF, CNF.evalWord, List.all_append, Bool.and_eq_true,
        List.all_map, List.all_eq_true, List.mem_range, Function.comp_def] at hev
      cases hz : w'.getD z false with
      | false =>
          left
          have hrep : w'.take z = List.replicate z false := by
            apply List.ext_getElem (by simp [htake_len])
            intro i hi1 _
            have hiz : i < z := by omega
            have hc := hev.2 i hiz
            have hzf : w'[φ.numVars]?.getD false = false := hz
            simp only [Clause.evalWord, List.any_cons, List.any_nil, Bool.or_false,
              Literal.evalWord, Bool.false_eq_true, ↓reduceIte] at hc
            rw [List.getD_eq_getElem?_getD, hzf, Bool.false_or, Bool.not_eq_true',
              ← hget_lt i hiz, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1] at hc
            simpa using hc
          rw [hdecomp, hz, hrep]
      | true =>
          right; refine ⟨rfl, List.all_eq_true.mpr (fun c hc => ?_)⟩
          have hcv := hev.1 c hc
          have hzt : w'.getD φ.numVars false = true := hz
          simp only [Clause.evalWord, List.any_cons, Literal.evalWord, ↓reduceIte,
            hzt, Bool.not_true, Bool.false_or, List.any_eq_true] at hcv ⊢
          obtain ⟨l, hl, hlev⟩ := hcv
          refine ⟨l, hl, ?_⟩
          rwa [hget_lt l.var (hwf c hc l hl)]
    · rintro (rfl | ⟨hz, hsat⟩)
      · exact hwZero_sat
      · simp only [unsatToUniqueSatCNF, CNF.evalWord, List.all_append, Bool.and_eq_true,
          List.all_map, List.all_eq_true, List.mem_range, Function.comp_def]
        refine ⟨fun c hc => ?_, fun i _ => by
          have hzt : w'[φ.numVars]?.getD false = true := hz
          simp [Clause.evalWord, Literal.evalWord, hzt]⟩
        obtain ⟨l, hl, hlev⟩ := List.any_eq_true.mp (List.all_eq_true.mp hsat c hc)
        refine List.any_eq_true.mpr ⟨l, List.mem_cons_of_mem _ hl, ?_⟩
        unfold Literal.evalWord at hlev ⊢
        rwa [← hget_lt l.var (hwf c hc l hl)]
  constructor
  · rintro ⟨_, huniq⟩ ⟨w, hlen, hsat⟩
    have hgetz : (w ++ [true]).getD z false = true := by
      simp [List.getD_eq_getElem?_getD, hlen, z]
    have hsat' := (hsplit (w ++ [true]) (by simp [hlen, z])).mpr
      (Or.inr ⟨hgetz, by simpa [hlen, z] using hsat⟩)
    have heq := congrArg (fun u => u.getD z false)
      (huniq (w ++ [true]) wZero (by simp [hlen, unsatToUniqueSatCNF]) hwZero_len hsat' hwZero_sat)
    have hwz : wZero.getD z false = false := by
      simp [wZero, List.getD_eq_getElem?_getD]
    rw [hgetz, hwz] at heq; exact Bool.noConfusion heq
  · intro hunsat
    refine ⟨⟨wZero, hwZero_len, hwZero_sat⟩, fun w₁ w₂ h1 h2 he1 he2 => ?_⟩
    have h1' : w₁.length = z + 1 := h1
    have h2' : w₂.length = z + 1 := h2
    rcases (hsplit w₁ h1').mp he1 with rfl | ⟨_, hs1⟩
    · rcases (hsplit w₂ h2').mp he2 with rfl | ⟨_, hs2⟩
      · rfl
      · exact False.elim (hunsat ⟨w₂.take z, by rw [List.length_take, h2']; omega, hs2⟩)
    · exact False.elim (hunsat ⟨w₁.take z, by rw [List.length_take, h1']; omega, hs1⟩)

/-- Concrete polynomial-time many-one reduction `UNSAT ≤_m^p UNIQUE_SAT`. -/
theorem unsat_red_uniqueSat : PolyManyOneRed unsatLang uniqueSatLang := by
  refine ⟨unsatToUniqueSatFn,
    polyTimeFn_of_wordProg (.prim .redUnsatToUniqueSat) (fun _ => rfl), fun x => ?_⟩
  unfold unsatLang satLang unsatToUniqueSatFn uniqueSatLang
  cases hd : decodeCNF x with
  | none =>
      have hdec : decodeCNF (encodeCNF ⟨1, [[⟨0, false⟩]]⟩) = some ⟨1, [[⟨0, false⟩]]⟩ :=
        decodeCNF_encodeCNF (fun c hc l hl => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; decide)
      have huniq : (⟨1, [[⟨0, false⟩]]⟩ : CNF).uniqueSatBool = true := by decide
      simp [hdec, huniq]
  | some φ =>
      dsimp only
      obtain ⟨hwf', hiff⟩ := unsatToUniqueSatCNF_isUniqueSat_iff (decodeCNF_bounds hd).1
      rw [decodeCNF_encodeCNF hwf']; dsimp only; apply Bool.eq_iff_iff.mpr
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, CNF.satBool_eq_true_iff,
        CNF.uniqueSatBool_eq_true_iff]
      exact hiff.symm

/-- Unconditional membership `MIN_UNSAT ∈ D^P`. -/
theorem minUnsatLang_inDP : InDP minUnsatLang := by
  let L₁ : Word → Bool := fun x =>
    match decodeCNF x with
    | some φ => (List.range φ.clauses.length).all (fun i => (φ.eraseClause i).satBool)
    | none => false
  have hL₁ : InNP L₁ := by
    refine ⟨verifyMinUnsatCert, inP_of_wordProg (.prim .checkMinUnsatWitness) (fun _ => rfl),
      4, 2, fun x => ?_⟩
    unfold L₁ verifyMinUnsatCert; simp only [unpairWord_pairWord]
    cases hd : decodeCNF x with
    | none => simp
    | some φ =>
        have ⟨_, hbd⟩ := decodeCNF_bounds hd
        simp only [List.all_eq_true, List.mem_range, CNF.satBool_eq_true_iff]
        constructor
        · intro hall
          choose f hflen hfev using fun i : Fin φ.clauses.length => hall i.val i.isLt
          let ws : List Word := (List.finRange φ.clauses.length).map f
          refine ⟨encodeWordList ws, ?_, ?_⟩
          · have h1 := encodeWordList_length_le ws φ.numVars (fun u hu => by
              rcases List.mem_map.mp hu with ⟨i, _, rfl⟩; exact le_of_eq (hflen i))
            simp only [ws, List.length_map, List.length_finRange] at h1
            have : φ.numVars ≤ x.length := by omega
            have : φ.clauses.length ≤ x.length := by omega
            have : (x.length + 1) ^ 2 = (x.length + 1) * (x.length + 1) := by ring
            nlinarith
          · have hdwl : decodeWordList (encodeWordList ws) = some (ws, []) := by
              simpa using decodeWordList_encodeWordList ws []
            rw [hdwl]; dsimp only
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
            refine ⟨by simp [ws], fun i hi => ?_⟩
            have hget : ws.getD i [] = f ⟨i, hi⟩ := by
              unfold ws; rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem (by simp [hi])]; simp
            rw [hget]; exact ⟨hflen ⟨i, hi⟩, hfev ⟨i, hi⟩⟩
        · rintro ⟨w, _, hw⟩
          cases hdw : decodeWordList w with
          | none => simp [hdw] at hw
          | some p =>
              rcases p with ⟨ws, prest⟩
              cases prest with
              | cons _ _ => simp [hdw] at hw
              | nil =>
                  simp only [hdw, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
                    List.mem_range] at hw
                  intro i hi; exact ⟨ws.getD i [], (hw.2 i hi).1, (hw.2 i hi).2⟩
  refine ⟨L₁, unsatLang, hL₁, unsatLang_inCoNP, fun x => ?_⟩
  unfold minUnsatLang L₁ unsatLang satLang
  cases decodeCNF x with
  | none => simp
  | some φ => simp [CNF.minUnsatBool, Bool.and_comm]

/-- Unconditional membership `CRITICAL_CLIQUE ∈ D^P`. -/
theorem criticalCliqueLang_inDP : InDP criticalCliqueLang := by
  let L₁ : Word → Bool := fun x =>
    match unpairWord x with
    | some (wG, wK) => match decodeGraph wG, decodeNatUnary wK with
        | some G, some (k, []) =>
            G.hasCliqueBool k && (List.range G.n).all (fun u =>
              (List.range G.n).all (fun v =>
                (u == v) || G.hasEdge u v || (G.addEdge u v).hasCliqueBool (k + 1)))
        | _, _ => false
    | none => false
  have hL₁ : InNP L₁ := by
    refine ⟨verifyCriticalCliqueCert,
      inP_of_wordProg (.prim .checkCriticalCliqueWitness) (fun _ => rfl), 10, 3, fun x => ?_⟩
    unfold L₁ verifyCriticalCliqueCert; simp only [unpairWord_pairWord]
    cases hu : unpairWord x with
    | none => simp
    | some p =>
        rcases p with ⟨wG, wK⟩; dsimp only
        have hpx := decodePrefixed_length_eq x hu
        cases hG : decodeGraph wG with
        | none =>
            simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
            intro w _; cases unpairWord w with | none => simp | some _ => simp [hG]
        | some G =>
            have hlG := decodeGraph_length_eq hG
            cases hK : decodeNatUnary wK with
            | none =>
                simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
                intro w _; cases unpairWord w with | none => simp | some _ => simp [hG, hK]
            | some q =>
                rcases q with ⟨k, qrest⟩
                cases qrest with
                | cons _ _ =>
                    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
                    intro w _; cases unpairWord w with | none => simp | some _ => simp [hG, hK]
                | nil =>
                    dsimp only
                    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
                      beq_iff_eq, FinGraph.hasCliqueBool_eq_true_iff]
                    constructor
                    · rintro ⟨⟨S₀, hS₀, hc₀⟩, hall⟩
                      have hex : ∀ idx : Fin (G.n * G.n), ∃ m : Word, m.length = G.n ∧
                          ((idx.val / G.n = idx.val % G.n ∨
                              G.hasEdge (idx.val / G.n) (idx.val % G.n) = true) ∨
                            ((G.addEdge (idx.val / G.n) (idx.val % G.n)).isCliqueMask m = true ∧
                              m.count true = k + 1)) := fun idx => by
                        have hGpos : 0 < G.n := by
                          by_contra h0; have hG0 : G.n = 0 := by omega
                          have hlt : idx.val < G.n * G.n := idx.isLt
                          have hzero : G.n * G.n = 0 := by simp [hG0]
                          omega
                        rcases hall (idx.val / G.n) (Nat.div_lt_of_lt_mul idx.isLt)
                            (idx.val % G.n) (Nat.mod_lt _ hGpos) with htriv | ⟨S, hS, hcard⟩
                        · exact ⟨List.replicate G.n false, by simp, Or.inl htriv⟩
                        · let S' : Finset (Fin G.n) := S
                          refine ⟨finsetToMask G.n S', finsetToMask_length G.n S', Or.inr ⟨?_, ?_⟩⟩
                          · rw [FinGraph.isCliqueMask_eq_true_iff]
                            refine ⟨finsetToMask_length G.n S', ?_⟩
                            change (G.addEdge (idx.val / G.n) (idx.val % G.n)).isClique
                              (maskToFinset G.n (finsetToMask G.n S'))
                            rw [maskToFinset_finsetToMask]; exact hS
                          · rw [← maskToFinset_card (finsetToMask_length G.n S'),
                              maskToFinset_finsetToMask]; exact hcard
                      choose f hflen hfok using hex
                      let ms := (List.finRange (G.n * G.n)).map f
                      let m₀ := finsetToMask G.n S₀
                      refine ⟨pairWord m₀ (encodeWordList ms), ?_, ?_⟩
                      · have h1 := encodeWordList_length_le ms G.n (fun u hu1 => by
                          rcases List.mem_map.mp hu1 with ⟨idx, _, rfl⟩; exact le_of_eq (hflen idx))
                        simp only [ms, List.length_map, List.length_finRange] at h1
                        rw [pairWord_length]
                        have : m₀.length = G.n := finsetToMask_length G.n S₀
                        have : G.n ≤ x.length := by omega
                        have : G.n * G.n ≤ x.length := by omega
                        have : (x.length + 1) ^ 3 =
                            (x.length + 1) * (x.length + 1) * (x.length + 1) := by ring
                        nlinarith
                      · simp only [unpairWord_pairWord]
                        have hdwl : decodeWordList (encodeWordList ms) = some (ms, []) := by
                          simpa using decodeWordList_encodeWordList ms []
                        rw [hdwl]
                        simp only [hG, hK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
                          List.mem_range, Bool.or_eq_true]
                        refine ⟨⟨⟨(FinGraph.isCliqueMask_eq_true_iff G m₀).mpr
                            ⟨finsetToMask_length G.n S₀, by simpa [m₀] using hS₀⟩,
                          by rw [← maskToFinset_card (finsetToMask_length G.n S₀),
                            maskToFinset_finsetToMask, hc₀]⟩, by simp [ms]⟩, fun u hu' v hv' => ?_⟩
                        have hpos : 0 < G.n := Nat.lt_of_le_of_lt (Nat.zero_le _) hu'
                        have hidx : u * G.n + v < G.n * G.n := by nlinarith
                        have hget : ms.getD (u * G.n + v) [] = f ⟨u * G.n + v, hidx⟩ := by
                          unfold ms; rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                            List.getElem?_eq_getElem (by simp [hidx])]; simp
                        have hd1 : (u * G.n + v) / G.n = u := by
                          rw [Nat.mul_comm u G.n, Nat.mul_add_div hpos, Nat.div_eq_of_lt hv',
                            Nat.add_zero]
                        have hm1 : (u * G.n + v) % G.n = v := by
                          rw [Nat.mul_comm u G.n, Nat.mul_add_mod, Nat.mod_eq_of_lt hv']
                        rw [hget]
                        have hok := hfok ⟨u * G.n + v, hidx⟩
                        simp only [hd1, hm1] at hok; exact hok
                    · rintro ⟨w, _, hw⟩
                      cases huw : unpairWord w with
                      | none => simp [huw] at hw
                      | some pw =>
                          rcases pw with ⟨m₀, wList⟩; simp only [huw] at hw
                          cases hdw : decodeWordList wList with
                          | none => simp [hdw] at hw
                          | some ml =>
                              rcases ml with ⟨ms, mlrest⟩
                              cases mlrest with
                              | cons _ _ => simp [hdw] at hw
                              | nil =>
                                  simp only [hG, hK, hdw, Bool.and_eq_true, beq_iff_eq,
                                    List.all_eq_true, List.mem_range, Bool.or_eq_true] at hw
                                  have hcl0 := (FinGraph.isCliqueMask_eq_true_iff G m₀).mp hw.1.1.1
                                  refine ⟨⟨maskToFinset G.n m₀, hcl0.2,
                                    by rw [maskToFinset_card hcl0.1, hw.1.1.2]⟩,
                                    fun u hu' v hv' => ?_⟩
                                  rcases hw.2 u hu' v hv' with htriv | ⟨hcl, hcnt⟩
                                  · exact Or.inl htriv
                                  · have hcl' := (FinGraph.isCliqueMask_eq_true_iff _ _).mp hcl
                                    exact Or.inr ⟨maskToFinset _ _, hcl'.2,
                                      by rw [maskToFinset_card hcl'.1, hcnt]⟩
  have hL₂ := inCoNP_graphMask (op := .checkCliqueSuccWitness)
    (pred := fun G k m => G.isCliqueMask m && (m.count true == k + 1))
    (prop := fun G k => G.hasCliqueBool (k + 1)) (fun _ => rfl)
    (fun G _ m hm => ((FinGraph.isCliqueMask_eq_true_iff G m).mp ((Bool.and_eq_true _ _).mp hm).1).1)
    (fun G k => by
      simp only [FinGraph.hasCliqueBool, List.any_eq_true, mem_allBitvecs_iff, Bool.and_eq_true,
        FinGraph.isCliqueMask_eq_true_iff, beq_iff_eq]
      exact ⟨fun ⟨m, _, hcl, hc⟩ => ⟨m, hcl, hc⟩, fun ⟨m, hcl, hc⟩ => ⟨m, hcl.1, hcl, hc⟩⟩)
  refine ⟨L₁, _, hL₁, hL₂, fun x => ?_⟩
  unfold criticalCliqueLang L₁
  cases hu : unpairWord x with
  | none => simp
  | some p =>
      rcases p with ⟨wG, wK⟩; dsimp only
      cases hG : decodeGraph wG with
      | none => simp
      | some G => cases hK : decodeNatUnary wK with
          | none => simp
          | some q =>
              rcases q with ⟨k, qrest⟩
              cases qrest with
              | cons _ _ => simp
              | nil =>
                  simp only [FinGraph.isCriticalCliqueBool, FinGraph.exactCliqueBool]
                  cases G.hasCliqueBool k <;> cases G.hasCliqueBool (k + 1) <;> simp

/-- Unconditional membership `MAX_CLIQUE_INEQ_FACET ∈ P` (`O(n^2)` maximal-clique check). -/
theorem maxCliqueIneqLang_inP : InP maxCliqueIneqLang :=
  inP_of_wordProg (.prim .decideMaximalClique) (fun _ => rfl)

end PNP.PY84ExactCliqueJoinCore
