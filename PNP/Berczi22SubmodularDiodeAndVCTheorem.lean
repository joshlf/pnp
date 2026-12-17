/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Berczi22UniqueKeyHornCore
import PNP.Berczi22HypergraphAndImplicantsCore

/-!
# Unique-Key Graphs, Target Set Selection, & Diode Reduction (`Bérczi et al. 2022`)

Zero-Mathlib (`Init`-only) formalization of Sections 3.1, 3.2, and 4.1 of Kristóf Bérczi, Endre
Boros, Ondřej Čepek, Petr Kučera, and Kazuhisa Makino, *"Unique key Horn functions"*
(*Theoretical Computer Science* **922**:170–178, 2022, `doi:10.1016/j.tcs.2022.04.022`;
`arXiv:2002.06964v1`).

## Main Components

1. **Unique-Key Graphs, `co-NP`-Completeness, & Bipartite Dichotomy (`Section 1`):**
   - `Graph n`, `graphEdges`, **Theorem 8** (individual-neighbor MIS characterization with the
     required `E ≠ ∅` guard), **Theorem 9** (`3n + m + 1`-vertex `UNSAT → UniqueKeyGraph`
     reduction with the required tautology-free CNF guard), **Corollary 10** (computable
     `O(n^2)` `co-NP` refutation verifier and Karp reduction), and **Theorem 11** (bipartite
     isolated-free dichotomy).
2. **Target Set Selection, `Min-TSS ↔ Min-Key` Reductions, & Enumeration (`Section 2`):**
   - Undirected Target Set Selection `tssClosure` with its least-closed-superset characterization
     `isTargetSet_iff_forall_closed`.
   - **Theorem 17:** Exact `Min-TSS → Min-Key` reduction `tssToHornCNF` (`IsTargetSet ↔ isKeyCNF`,
     `IsMinTargetSet ↔ isMinKeyCNF`) with explicit polynomial clause bound `≤ n · n^c` for
     constant thresholds `t(v) ≤ c`.
   - **Theorem 18:** Exact `Min-Key → Min-TSS` `n + ∑_{C=(A→v)} (4|A| + 5)`-vertex diode-gadget
     reduction with explicit guards (`|A| ≥ 1`, `v ∉ A`, positive thresholds `t : V' → ℕ`),
     forward key lifting, backward target projection `|K(S)| ≤ |S|`, and exact minimum-size
     equality.
   - **Corollary 19:** Polynomial-delay enumeration of all minimal target sets for constant
     thresholds via Theorems 16 and 17.
-/

set_option autoImplicit false

namespace PNP.Berczi22SubmodularDiodeAndVCTheorem

open PNP.Berczi22UniqueKeyHornCore
open PNP.Berczi22HypergraphAndImplicantsCore

/-! ## Section 1: Unique-Key Graphs (`Theorem 8`, `Theorem 9`, `Corollary 10`, `Theorem 11`) -/

/-- A simple undirected graph on `Fin n`. -/
structure Graph (n : Nat) where
  -- Symmetric irreflexive Boolean adjacency matrix.
  adj : Fin n → Fin n → Bool
  -- Symmetry of adjacency.
  symm : ∀ u v : Fin n, adj u v = adj v u
  -- Irreflexivity (no self-loops).
  loopless : ∀ u : Fin n, adj u u = false

/-- Nonemptiness of the edge set `E(G) ≠ ∅`. -/
def graphHasEdge {n : Nat} (G : Graph n) : Prop := ∃ u v : Fin n, G.adj u v = true

/-- The 2-uniform edge hypergraph `E(G)` of a simple graph `G`. -/
def graphEdges {n : Nat} (G : Graph n) : Family n :=
  fun e => (List.finRange n).any fun u =>
    (List.finRange n).any fun v => G.adj u v && decide (e = maskInsert u (maskSingle v))

/-- Membership characterization of `graphEdges`. -/
theorem mem_graphEdges_iff {n : Nat} (G : Graph n) (e : Mask n) :
    graphEdges G e = true ↔ ∃ u v : Fin n, G.adj u v = true ∧ e = maskInsert u (maskSingle v) := by
  simp [graphEdges, List.any_eq_true]

/-- Every edge in `graphEdges G` has cardinality `2`. -/
theorem maskCard_of_graphEdges {n : Nat} {G : Graph n} {e : Mask n} (he : graphEdges G e = true) :
    maskCard e = 2 := by
  rcases (mem_graphEdges_iff G e).mp he with ⟨u, v, hadj, rfl⟩
  have hne : u ≠ v := fun h => by subst h; rw [G.loopless u] at hadj; cases hadj
  rw [maskCard_insert_of_false (by simp [maskSingle, hne]), maskCard_single]

/-- `graphEdges G` is always a Sperner hypergraph. -/
theorem graphEdges_isSperner {n : Nat} (G : Graph n) : IsSperner (graphEdges G) := by
  intro A C hA hC hsub
  apply Decidable.byContradiction; intro hne
  have hlt := maskCard_lt_of_ssub ⟨hsub, hne⟩
  rw [maskCard_of_graphEdges hA, maskCard_of_graphEdges hC] at hlt; omega

/-- `FamNonempty (graphEdges G) ↔ graphHasEdge G`. -/
theorem graphEdges_nonempty_iff {n : Nat} (G : Graph n) :
    FamNonempty (graphEdges G) ↔ graphHasEdge G := by
  constructor
  · rintro ⟨e, he⟩; rcases (mem_graphEdges_iff G e).mp he with ⟨u, v, hadj, _⟩; exact ⟨u, v, hadj⟩
  · rintro ⟨u, v, hadj⟩
    exact ⟨maskInsert u (maskSingle v), (mem_graphEdges_iff G _).mpr ⟨u, v, hadj, rfl⟩⟩

/-- Independent set predicate in a graph `G`. -/
def IsIndepSet {n : Nat} (G : Graph n) (I : Mask n) : Prop :=
  ∀ u v : Fin n, I u = true → I v = true → G.adj u v = false

/-- Decidability of `IsIndepSet`. -/
instance instDecidableIsIndepSet {n : Nat} (G : Graph n) (I : Mask n) :
    Decidable (IsIndepSet G I) := by unfold IsIndepSet; infer_instance

/-- Maximal independent set (MIS) predicate in a graph `G`. -/
def IsMaxIndepSet {n : Nat} (G : Graph n) (I : Mask n) : Prop :=
  IsIndepSet G I ∧ ∀ I' : Mask n, IsIndepSet G I' → maskSub I I' → I' = I

/-- Decidability of `IsMaxIndepSet`. -/
instance instDecidableIsMaxIndepSet {n : Nat} (G : Graph n) (I : Mask n) :
    Decidable (IsMaxIndepSet G I) := by unfold IsMaxIndepSet; infer_instance

/-- Neighbor characterization of maximal independent sets. -/
theorem isMaxIndepSet_iff_neighbor {n : Nat} (G : Graph n) (I : Mask n) :
    IsMaxIndepSet G I ↔
      IsIndepSet G I ∧ ∀ u : Fin n, I u = false → ∃ v : Fin n, I v = true ∧ G.adj u v = true := by
  constructor
  · rintro ⟨hind, hmax⟩; refine ⟨hind, fun u hu => ?_⟩
    apply Decidable.byContradiction; intro hno
    have hno' : ∀ z, I z = true → G.adj u z = false := fun z hz => by
      cases h : G.adj u z with | false => rfl | true => exact absurd ⟨z, hz, h⟩ hno
    have hind' : IsIndepSet G (maskInsert u I) := fun x y hx hy => by
      simp only [maskInsert, Bool.or_eq_true, decide_eq_true_eq] at hx hy
      rcases hx with hxI | rfl <;> rcases hy with hyI | rfl
      · exact hind x y hxI hyI
      · rw [G.symm]; exact hno' x hxI
      · exact hno' y hyI
      · exact G.loopless _
    have h1 := congrFun (hmax (maskInsert u I) hind' (maskSub_insert u I)) u
    simp [maskInsert, hu] at h1
  · rintro ⟨hind, hnbr⟩; refine ⟨hind, fun I' hind' hsub => maskSub_antisymm ?_ hsub⟩
    intro u hu'
    cases hIu : I u with
    | true => rfl
    | false =>
        exfalso; rcases hnbr u hIu with ⟨v, hvI, hadj⟩
        have hf := hind' u v hu' (hsub v hvI); rw [hadj] at hf; cases hf

/-- `u ∉ I` is an individual neighbor of `v ∈ I` in `G` iff `N(u) ∩ I = {v}`. -/
def IsIndivNeighbor {n : Nat} (G : Graph n) (I : Mask n) (v u : Fin n) : Prop :=
  I v = true ∧ I u = false ∧ G.adj u v = true ∧
    ∀ w : Fin n, I w = true → G.adj u w = true → w = v

/-- Decidability of `IsIndivNeighbor`. -/
instance instDecidableIsIndivNeighbor {n : Nat} (G : Graph n) (I : Mask n) (v u : Fin n) :
    Decidable (IsIndivNeighbor G I v u) := by unfold IsIndivNeighbor; infer_instance

/-- Transversals of `E(G)` are complements of independent sets of `G`. -/
theorem isTransversal_graphEdges_iff {n : Nat} (G : Graph n) (T : Mask n) :
    IsTransversal (graphEdges G) T ↔ IsIndepSet G (maskCompl T) := by
  constructor
  · intro htr u v hu hv; simp only [maskCompl, Bool.not_eq_true'] at hu hv
    cases hadj : G.adj u v with
    | false => rfl
    | true =>
        exfalso
        apply htr (maskInsert u (maskSingle v)) ((mem_graphEdges_iff G _).mpr ⟨u, v, hadj, rfl⟩)
        intro w hTw
        by_cases hwu : w = u
        · subst hwu; rw [hu] at hTw; cases hTw
        · by_cases hwv : w = v
          · subst hwv; rw [hv] at hTw; cases hTw
          · simp [maskInsert, maskSingle, hwu, hwv]
  · intro hind e he hdisj; rcases (mem_graphEdges_iff G e).mp he with ⟨u, v, hadj, rfl⟩
    have hTu : T u = false := by
      cases h : T u with | false => rfl | true => have := hdisj u h; simp [maskInsert] at this
    have hTv : T v = false := by
      cases h : T v with | false => rfl | true => have := hdisj v h; simp [maskInsert, maskSingle] at this
    have hf := hind u v (by simp [maskCompl, hTu]) (by simp [maskCompl, hTv]); rw [hadj] at hf; cases hf

/-- Minimal transversals of `E(G)` are complements of maximal independent sets of `G`. -/
theorem minTrans_graphEdges_iff_maxIndepSet {n : Nat} (G : Graph n) (T : Mask n) :
    minTrans (graphEdges G) T = true ↔ IsMaxIndepSet G (maskCompl T) := by
  rw [mem_minTrans_iff]; simp only [IsMinTransversal, IsMaxIndepSet, isTransversal_graphEdges_iff]
  constructor
  · rintro ⟨hind, hmin⟩; refine ⟨hind, fun I' hind' hsub => ?_⟩
    have hsub' := (maskSub_compl_iff T (maskCompl I')).mp (by simpa using hsub)
    simpa using congrArg maskCompl (hmin (maskCompl I') (by simpa using hind') hsub')
  · rintro ⟨hind, hmax⟩
    exact ⟨hind, fun T' hind' hsub =>
      by simpa using congrArg maskCompl (hmax (maskCompl T') hind' ((maskSub_compl_iff T T').mpr hsub))⟩

/-- **Theorem 8 (Bérczi et al. 2022, with `E ≠ ∅` guard):**
A graph `G = (V, E)` with at least one edge is a unique-key graph iff in every maximal
independent set `I`, every vertex `v ∈ I` has an individual neighbor `u ∉ I`. -/
theorem theorem8_unique_key_graph_iff {n : Nat} (G : Graph n) (hedge : graphHasEdge G) :
    IsUniqueKeyHypergraph (graphEdges G) ↔
      ∀ I : Mask n, IsMaxIndepSet G I → ∀ v : Fin n, I v = true →
        ∃ u : Fin n, IsIndivNeighbor G I v u := by
  rw [theorem5_unique_key_hypergraph_iff (graphEdges_isSperner G)
    ((graphEdges_nonempty_iff G).mpr hedge)]
  constructor
  · intro hswap I hI v hvI
    have hT := (minTrans_graphEdges_iff_maxIndepSet G (maskCompl I)).mpr (by simpa using hI)
    rcases hswap (maskCompl I) hT v (by simp [maskCompl, hvI]) with ⟨T', hT', hne, hsub⟩
    have hI' := (minTrans_graphEdges_iff_maxIndepSet G T').mp hT'
    have hIsub : maskSub (maskErase I v) (maskCompl T') := by
      simpa [maskCompl_insert] using (maskSub_compl_iff (maskInsert v (maskCompl I)) T').mpr hsub
    have hnot : ¬ maskSub (maskCompl T') I := fun hsubI => by
      have hsubE : maskSub (maskCompl T') (maskErase I v) := fun w hw => by
        by_cases hwv : w = v
        · have hsubII' : maskSub I (maskCompl T') := fun z hz => by
            by_cases hzv : z = v
            · exact (hzv.trans hwv.symm) ▸ hw
            · exact hIsub z (by simp [maskErase, hz, hzv])
          exact absurd (by simpa using congrArg maskCompl (hI.2 (maskCompl T') hI'.1 hsubII')) hne
        · simp [maskErase, hsubI w hw, hwv]
      have heq := hI'.2 I hI.1 (maskSub_trans hsubE (maskErase_sub I v))
      exact hne (by simpa using congrArg maskCompl heq.symm)
    rcases exists_mem_not_mem_of_not_maskSub hnot with ⟨u, huI', huI⟩
    rcases ((isMaxIndepSet_iff_neighbor G I).mp hI).2 u huI with ⟨w₀, hw₀I, hadj₀⟩
    have hw_eq : ∀ w : Fin n, I w = true → G.adj u w = true → w = v := fun w hwI hadj => by
      by_cases h : w = v
      · exact h
      · exfalso; have hf := hI'.1 u w huI' (hIsub w (by simp [maskErase, hwI, h])); rw [hadj] at hf; cases hf
    exact ⟨u, hvI, huI, (hw_eq w₀ hw₀I hadj₀) ▸ hadj₀, hw_eq⟩
  · intro hindiv T hT v hvT
    have hI := (minTrans_graphEdges_iff_maxIndepSet G T).mp hT
    rcases hindiv (maskCompl T) hI v (by simp [maskCompl, hvT]) with ⟨u, _, huI, _, huniq⟩
    let S : Mask n := maskInsert u (maskErase (maskCompl T) v)
    have hSind : IsIndepSet G S := fun x y hx hy => by
      simp only [S, maskInsert, maskErase, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hx hy
      have hnu : ∀ z, (maskCompl T) z = true → z ≠ v → G.adj u z = false := fun z hz hzv => by
        cases h : G.adj u z with | false => rfl | true => exact absurd (huniq z hz h) hzv
      rcases hx with hxE | rfl <;> rcases hy with hyE | rfl
      · exact hI.1 x y hxE.1 hyE.1
      · rw [G.symm]; exact hnu x hxE.1 hxE.2
      · exact hnu y hyE.1 hyE.2
      · exact G.loopless _
    rcases exists_maximal_sup (IsIndepSet G) hSind with ⟨I', hI'ind, hSI', hI'max⟩
    have hT' := (minTrans_graphEdges_iff_maxIndepSet G (maskCompl I')).mpr (by simpa using ⟨hI'ind, hI'max⟩)
    refine ⟨maskCompl I', hT', fun heq => ?_, ?_⟩
    · have hcu : maskCompl I' u = false := by simp [maskCompl, hSI' u (by simp [S, maskInsert])]
      rw [heq] at hcu; simp [maskCompl, hcu] at huI
    · simpa [maskCompl_erase] using
        (maskSub_compl_iff I' (maskErase (maskCompl T) v)).mpr (maskSub_trans (maskSub_insert u _) hSI')

/-- A general CNF is tautology-free if no clause contains both `x_i` and `¬x_i`. -/
def IsTautologyFree {n : Nat} (Φ : CNF n) : Prop :=
  ∀ c ∈ Φ, ∀ i : Fin n, ¬ ((i, true) ∈ c ∧ (i, false) ∈ c)

/-- Satisfiability of a general CNF. -/
def IsSatCNF {n : Nat} (Φ : CNF n) : Prop := ∃ α : Mask n, evalCNF Φ α = true

/-- Positive literal vertex `x_i` in `satGraph Φ`. -/
def posLitV {n m : Nat} (i : Fin n) : Fin (3 * n + m + 1) := ⟨3 * i.val, by omega⟩

/-- Negative literal vertex `¬x_i` in `satGraph Φ`. -/
def negLitV {n m : Nat} (i : Fin n) : Fin (3 * n + m + 1) := ⟨3 * i.val + 1, by omega⟩

/-- Auxiliary triangle vertex `y_i` in `satGraph Φ`. -/
def auxV {n m : Nat} (i : Fin n) : Fin (3 * n + m + 1) := ⟨3 * i.val + 2, by omega⟩

/-- Clause vertex `C_j` in `satGraph Φ`. -/
def clauseV {n m : Nat} (j : Fin m) : Fin (3 * n + m + 1) := ⟨3 * n + j.val, by omega⟩

/-- Sink vertex `z` in `satGraph Φ`. -/
def zV (n m : Nat) : Fin (3 * n + m + 1) := ⟨3 * n + m, by omega⟩

private def satAdjHalf {n : Nat} (Φ : CNF n) (u v : Fin (3 * n + Φ.length + 1)) : Bool :=
  if hu : u.val < 3 * n then
    if hv : v.val < 3 * n then decide (u.val / 3 = v.val / 3 ∧ u.val ≠ v.val)
    else if hvc : v.val < 3 * n + Φ.length then
      let c := Φ[v.val - 3 * n]'(by omega)
      let i : Fin n := ⟨u.val / 3, by omega⟩
      if u.val % 3 == 0 then decide ((i, true) ∈ c)
      else if u.val % 3 == 1 then decide ((i, false) ∈ c)
      else false
    else false
  else if hv : v.val < 3 * n then false else decide (u.val ≠ v.val)

/-- The `3n + m + 1`-vertex reduction graph `G_Φ` of Theorem 9. -/
def satGraph {n : Nat} (Φ : CNF n) : Graph (3 * n + Φ.length + 1) where
  adj u v := satAdjHalf Φ u v || satAdjHalf Φ v u
  symm u v := Bool.or_comm _ _
  loopless u := by
    suffices h : satAdjHalf Φ u u = false by simp [h]
    unfold satAdjHalf
    by_cases hu : u.val < 3 * n <;> simp [hu]

private theorem satAdj_eq {n : Nat} (Φ : CNF n) (u v : Fin (3 * n + Φ.length + 1)) :
    (satGraph Φ).adj u v = (satAdjHalf Φ u v || satAdjHalf Φ v u) := rfl

private theorem satAdj_tri {n : Nat} (Φ : CNF n) {u v : Fin (3 * n + Φ.length + 1)}
    (hu : u.val < 3 * n) (hv : v.val < 3 * n) :
    (satGraph Φ).adj u v = decide (u.val / 3 = v.val / 3 ∧ u.val ≠ v.val) := by
  simp only [satAdj_eq, satAdjHalf, hu, hv, dite_true]
  by_cases h : u.val / 3 = v.val / 3 ∧ u.val ≠ v.val
  · rw [decide_eq_true h, decide_eq_true ⟨h.1.symm, Ne.symm h.2⟩]; rfl
  · have h' : ¬ (v.val / 3 = u.val / 3 ∧ v.val ≠ u.val) := fun ⟨a, b⟩ => h ⟨a.symm, Ne.symm b⟩
    rw [decide_eq_false h, decide_eq_false h']; rfl

private theorem satAdj_clique_ge {n : Nat} (Φ : CNF n) {u v : Fin (3 * n + Φ.length + 1)}
    (hu : 3 * n ≤ u.val) (hv : 3 * n ≤ v.val) :
    (satGraph Φ).adj u v = decide (u ≠ v) := by
  have hnu : ¬ (u.val < 3 * n) := by omega
  have hnv : ¬ (v.val < 3 * n) := by omega
  simp only [satAdj_eq, satAdjHalf, hnu, hnv, dite_false]
  by_cases h : u = v
  · subst h; simp
  · have h1 : u.val ≠ v.val := fun hv => h (Fin.ext hv)
    simp [h, h1]

private theorem satAdj_pos_clause_iff {n : Nat} (Φ : CNF n) (i : Fin n) (j : Fin Φ.length) :
    (satGraph Φ).adj (posLitV i) (clauseV j) = true ↔ (i, true) ∈ Φ[j.val] := by
  have h1 : 3 * i.val < 3 * n ∧ ¬ (3 * n + j.val < 3 * n) ∧ 3 * n + j.val < 3 * n + Φ.length ∧
      3 * n + j.val - 3 * n = j.val ∧ (3 * i.val) / 3 = i.val ∧ (3 * i.val) % 3 = 0 := by omega
  simp [satAdj_eq, satAdjHalf, posLitV, clauseV, h1]

private theorem satAdj_neg_clause_iff {n : Nat} (Φ : CNF n) (i : Fin n) (j : Fin Φ.length) :
    (satGraph Φ).adj (negLitV i) (clauseV j) = true ↔ (i, false) ∈ Φ[j.val] := by
  have h1 : 3 * i.val + 1 < 3 * n ∧ ¬ (3 * n + j.val < 3 * n) ∧
      3 * n + j.val < 3 * n + Φ.length ∧ 3 * n + j.val - 3 * n = j.val ∧
      (3 * i.val + 1) / 3 = i.val ∧ (3 * i.val + 1) % 3 = 1 := by omega
  simp [satAdj_eq, satAdjHalf, negLitV, clauseV, h1]

private theorem satAdj_aux_ge_false {n : Nat} (Φ : CNF n) (i : Fin n)
    (v : Fin (3 * n + Φ.length + 1)) (hv : 3 * n ≤ v.val) :
    (satGraph Φ).adj (auxV i) v = false := by
  have h1 : 3 * i.val + 2 < 3 * n ∧ ¬ (v.val < 3 * n) ∧ (3 * i.val + 2) % 3 = 2 := by omega
  simp only [satAdj_eq, satAdjHalf, auxV, h1.1, h1.2.1, dite_true, dite_false, Bool.or_false]
  split <;> simp [h1.2.2]

private theorem satAdj_z_lt_false {n : Nat} (Φ : CNF n) (v : Fin (3 * n + Φ.length + 1))
    (hv : v.val < 3 * n) : (satGraph Φ).adj (zV n Φ.length) v = false := by
  have h1 : ¬ (3 * n + Φ.length < 3 * n) ∧ ¬ (3 * n + Φ.length < 3 * n + Φ.length) := by omega
  simp [satAdj_eq, satAdjHalf, zV, hv, h1]

/-- `satGraph Φ` has at least one edge whenever `n ≥ 1` or `Φ` has at least one clause. -/
theorem satGraph_hasEdge {n : Nat} (Φ : CNF n) (hne : 0 < n ∨ 0 < Φ.length) :
    graphHasEdge (satGraph Φ) := by
  cases hne with
  | inl hn =>
      refine ⟨posLitV ⟨0, hn⟩, negLitV ⟨0, hn⟩, ?_⟩
      rw [satAdj_tri Φ (by simp [posLitV]; exact hn) (by simp [negLitV]; omega)]; simp [posLitV, negLitV]
  | inr hm =>
      refine ⟨clauseV ⟨0, hm⟩, zV n Φ.length, ?_⟩
      rw [satAdj_clique_ge Φ (by simp [clauseV]) (by simp [zV])]
      have hne' : (clauseV (n := n) ⟨0, hm⟩) ≠ zV n Φ.length := fun h => by
        have h' : 3 * n + 0 = 3 * n + Φ.length := congrArg Fin.val h; omega
      simp [hne']

/-- **Theorem 9 (Bérczi et al. 2022, with tautology-free CNF guard):**
For every tautology-free CNF `Φ` with `n ≥ 1` or `m ≥ 1`, `Φ` is unsatisfiable iff the
`3n + m + 1`-vertex graph `G_Φ` is a unique-key graph. -/
theorem theorem9_unsat_iff_unique_key_graph {n : Nat} (Φ : CNF n)
    (htaut : IsTautologyFree Φ) (hne : 0 < n ∨ 0 < Φ.length) :
    ¬ IsSatCNF Φ ↔ IsUniqueKeyHypergraph (graphEdges (satGraph Φ)) := by
  rw [theorem8_unique_key_graph_iff (satGraph Φ) (satGraph_hasEdge Φ hne)]
  have htri_uniq : ∀ I : Mask (3 * n + Φ.length + 1), IsIndepSet (satGraph Φ) I →
      ∀ u w, I u = true → I w = true → u.val < 3 * n → w.val < 3 * n →
      u.val / 3 = w.val / 3 → w = u := fun I hI u w hu hw hu3 hw3 hdiv => by
    apply Decidable.byContradiction; intro hne
    have hf := hI u w hu hw; rw [satAdj_tri Φ hu3 hw3] at hf
    have : u.val ≠ w.val := fun h => hne (Fin.ext h.symm)
    simp [hdiv, this] at hf
  have hcliq_uniq : ∀ I : Mask (3 * n + Φ.length + 1), IsIndepSet (satGraph Φ) I →
      ∀ u w, I u = true → I w = true → 3 * n ≤ u.val → 3 * n ≤ w.val → w = u :=
    fun I hI u w hu hw hu3 hw3 => by
      apply Decidable.byContradiction; intro hne
      have hf := hI u w hu hw; rw [satAdj_clique_ge Φ hu3 hw3] at hf; simp [Ne.symm hne] at hf
  constructor
  · intro hunsat I hI v hvI
    by_cases hv3 : v.val < 3 * n
    · let i : Fin n := ⟨v.val / 3, by omega⟩
      have hi : i.val = v.val / 3 := rfl
      by_cases haux : v = auxV i
      · have hFalseOfAdj : ∀ u, (satGraph Φ).adj u v = true → I u = false := fun u hadj => by
          cases h1 : I u with | false => rfl | true => have hf := hI.1 _ _ h1 hvI; rw [hadj] at hf; cases hf
        have hadjP : (satGraph Φ).adj (posLitV i) v = true := by
          rw [haux, satAdj_tri Φ (by simp [posLitV]) (by simp [auxV]; omega), decide_eq_true_eq]
          simp [posLitV, auxV]; omega
        have hadjN : (satGraph Φ).adj (negLitV i) v = true := by
          rw [haux, satAdj_tri Φ (by simp [negLitV]; omega) (by simp [auxV]; omega), decide_eq_true_eq]
          simp [negLitV, auxV]; omega
        by_cases hPgood : ∀ w, I w = true → (satGraph Φ).adj (posLitV i) w = true → w = v
        · exact ⟨posLitV i, hvI, hFalseOfAdj _ hadjP, hadjP, hPgood⟩
        · refine ⟨negLitV i, hvI, hFalseOfAdj _ hadjN, hadjN, fun w hwI hnw => ?_⟩
          by_cases hw3 : w.val < 3 * n
          · rw [satAdj_tri Φ (by simp [negLitV]; omega) hw3, decide_eq_true_eq] at hnw
            exact htri_uniq I hI.1 v w hvI hwI hv3 hw3 (by dsimp only [negLitV] at hnw; omega)
          · exfalso
            by_cases hwz : w = zV n Φ.length
            · subst hwz; have hf := satAdj_z_lt_false Φ (negLitV i) (by simp [negLitV]; omega)
              rw [(satGraph Φ).symm, hnw] at hf; cases hf
            · have hwvne : w.val ≠ 3 * n + Φ.length := fun h => hwz (Fin.ext h)
              let j : Fin Φ.length := ⟨w.val - 3 * n, by omega⟩
              have hweq : w = clauseV j := Fin.ext (show w.val = 3 * n + (w.val - 3 * n) by omega)
              have hnegM := (satAdj_neg_clause_iff Φ i j).mp (hweq ▸ hnw)
              apply hPgood; intro w' hw'I hpw'
              by_cases hw'3 : w'.val < 3 * n
              · rw [satAdj_tri Φ (by simp [posLitV]) hw'3, decide_eq_true_eq] at hpw'
                exact htri_uniq I hI.1 v w' hvI hw'I hv3 hw'3 (by dsimp only [posLitV] at hpw'; omega)
              · exfalso; have heqw := hcliq_uniq I hI.1 w w' hwI hw'I (by omega) (by omega)
                exact htaut Φ[j.val] (List.getElem_mem j.isLt) i
                  ⟨(satAdj_pos_clause_iff Φ i j).mp (hweq ▸ heqw ▸ hpw'), hnegM⟩
      · have hadjA : (satGraph Φ).adj (auxV i) v = true := by
          rw [satAdj_tri Φ (by simp [auxV]; omega) hv3, decide_eq_true_eq]
          exact ⟨show (3 * i.val + 2) / 3 = v.val / 3 by omega,
            fun heq => haux (Fin.ext (show v.val = 3 * i.val + 2 by exact heq.symm))⟩
        have hauxF : I (auxV i) = false := by
          cases h1 : I (auxV i) with | false => rfl | true => have hf := hI.1 _ _ h1 hvI; rw [hadjA] at hf; cases hf
        refine ⟨auxV i, hvI, hauxF, hadjA, fun w hwI haw => ?_⟩
        by_cases hw3 : w.val < 3 * n
        · rw [satAdj_tri Φ (by simp [auxV]; omega) hw3, decide_eq_true_eq] at haw
          exact htri_uniq I hI.1 v w hvI hwI hv3 hw3 (by dsimp only [auxV] at haw; omega)
        · exfalso; have hf := satAdj_aux_ge_false Φ i w (by omega); rw [haw] at hf; cases hf
    · by_cases hvz : v = zV n Φ.length
      · subst hvz; apply Decidable.byContradiction; intro hno; apply hunsat
        refine ⟨fun i => I (posLitV i), (List.all_eq_true).mpr fun c hc => ?_⟩
        rcases List.getElem_of_mem hc with ⟨j, hj, rfl⟩
        let jf : Fin Φ.length := ⟨j, hj⟩
        have hcz : (satGraph Φ).adj (clauseV jf) (zV n Φ.length) = true := by
          rw [satAdj_clique_ge Φ (by simp [clauseV]) (by simp [zV]), decide_eq_true_eq]
          intro h; have h' : 3 * n + j = 3 * n + Φ.length := congrArg Fin.val h; omega
        have hcjF : I (clauseV jf) = false := by
          cases h1 : I (clauseV jf) with
          | false => rfl | true => have hf := hI.1 _ _ h1 hvI; rw [hcz] at hf; cases hf
        have hex : ∃ w, I w = true ∧ (satGraph Φ).adj (clauseV jf) w = true ∧
            w ≠ zV n Φ.length := Decidable.byContradiction fun hnone =>
          hno ⟨clauseV jf, hvI, hcjF, hcz, fun w hwI hadj =>
            Decidable.byContradiction fun hne => hnone ⟨w, hwI, hadj, hne⟩⟩
        rcases hex with ⟨w, hwI, hadj, hwz⟩
        have hw3 : w.val < 3 * n := Decidable.byContradiction fun hge =>
          hwz (hcliq_uniq I hI.1 (zV n Φ.length) w hvI hwI (by simp [zV]) (by omega))
        let i : Fin n := ⟨w.val / 3, by omega⟩
        have hi : i.val = w.val / 3 := rfl
        rw [evalClause, List.any_eq_true]
        have hwm : w.val % 3 = 0 ∨ w.val % 3 = 1 ∨ w.val % 3 = 2 := by omega
        rcases hwm with h0 | h1 | h2
        · have hweq : w = posLitV i := Fin.ext (show w.val = 3 * i.val by omega)
          exact ⟨(i, true), (satAdj_pos_clause_iff Φ i jf).mp ((satGraph Φ).symm _ _ ▸ (hweq ▸ hadj)),
            by simp [evalLit, hweq ▸ hwI]⟩
        · have hweq : w = negLitV i := Fin.ext (show w.val = 3 * i.val + 1 by omega)
          have hposF : I (posLitV i) = false := by
            cases hp : I (posLitV i) with
            | false => rfl
            | true =>
                have heq := htri_uniq I hI.1 w (posLitV i) hwI hp hw3 (by simp [posLitV])
                  (show w.val / 3 = (3 * i.val) / 3 by omega)
                have hval : 3 * i.val = 3 * i.val + 1 := congrArg Fin.val (hweq ▸ heq); omega
          exact ⟨(i, false), (satAdj_neg_clause_iff Φ i jf).mp ((satGraph Φ).symm _ _ ▸ (hweq ▸ hadj)),
            by simp [evalLit, hposF]⟩
        · exfalso; have hweq : w = auxV i := Fin.ext (show w.val = 3 * i.val + 2 by omega)
          have hf := satAdj_aux_ge_false Φ i (clauseV jf) (by simp [clauseV])
          rw [(satGraph Φ).symm, ← hweq, hadj] at hf; cases hf
      · have hzv : (satGraph Φ).adj (zV n Φ.length) v = true := by
          rw [satAdj_clique_ge Φ (by simp [zV]) (by omega)]; simp [Ne.symm hvz]
        have hzF : I (zV n Φ.length) = false := by
          cases h1 : I (zV n Φ.length) with
          | false => rfl | true => have hf := hI.1 _ _ h1 hvI; rw [hzv] at hf; cases hf
        refine ⟨zV n Φ.length, hvI, hzF, hzv, fun w hwI hzw => ?_⟩
        by_cases hw3 : w.val < 3 * n
        · exfalso; have hf := satAdj_z_lt_false Φ w hw3; rw [hzw] at hf; cases hf
        · exact hcliq_uniq I hI.1 v w hvI hwI (by omega) (by omega)
  · intro huk ⟨α, hα⟩
    let I : Mask (3 * n + Φ.length + 1) := fun v =>
      if hv : v.val < 3 * n then
        if α ⟨v.val / 3, by omega⟩ then decide (v.val % 3 = 0) else decide (v.val % 3 = 1)
      else decide (v.val = 3 * n + Φ.length)
    have hIpos : ∀ i : Fin n, α i = true → I (posLitV i) = true := fun i h => by
      have hlt : 3 * i.val < 3 * n := by omega
      simp [I, posLitV, hlt, h]
    have hIneg : ∀ i : Fin n, α i = false → I (negLitV i) = true := fun i h => by
      have h1 : 3 * i.val + 1 < 3 * n ∧ (3 * i.val + 1) % 3 = 1 := by omega
      have hfi : (⟨(3 * i.val + 1) / 3, by omega⟩ : Fin n) = i :=
        Fin.ext (show (3 * i.val + 1) / 3 = i.val by omega)
      simp [I, negLitV, h1, hfi, h]
    have hzI : I (zV n Φ.length) = true := by
      have hnz : ¬ (3 * n + Φ.length < 3 * n) := by omega
      simp [I, zV, hnz]
    have hIind : IsIndepSet (satGraph Φ) I := fun u v hu hv => by
      by_cases hu3 : u.val < 3 * n
      · by_cases hv3 : v.val < 3 * n
        · rw [satAdj_tri Φ hu3 hv3]
          by_cases hdiv : u.val / 3 = v.val / 3
          · have hu' : (if α ⟨u.val / 3, by omega⟩ then decide (u.val % 3 = 0)
                else decide (u.val % 3 = 1)) = true := by simpa [I, hu3] using hu
            have hv' : (if α ⟨v.val / 3, by omega⟩ then decide (v.val % 3 = 0)
                else decide (v.val % 3 = 1)) = true := by simpa [I, hv3] using hv
            rw [show (⟨u.val / 3, by omega⟩ : Fin n) = ⟨v.val / 3, by omega⟩ from Fin.ext hdiv] at hu'
            have heqv : u.val = v.val := by
              cases hαv : α ⟨v.val / 3, by omega⟩ <;> simp [hαv] at hu' hv' <;> omega
            simp [heqv]
          · simp [hdiv]
        · rw [show v = zV n Φ.length from Fin.ext (show v.val = 3 * n + Φ.length by simpa [I, hv3] using hv),
            (satGraph Φ).symm]; exact satAdj_z_lt_false Φ u hu3
      · rw [show u = zV n Φ.length from Fin.ext (show u.val = 3 * n + Φ.length by simpa [I, hu3] using hu)]
        by_cases hv3 : v.val < 3 * n
        · exact satAdj_z_lt_false Φ v hv3
        · rw [show v = zV n Φ.length from Fin.ext (show v.val = 3 * n + Φ.length by simpa [I, hv3] using hv)]
          exact (satGraph Φ).loopless _
    have hImax : IsMaxIndepSet (satGraph Φ) I := by
      rw [isMaxIndepSet_iff_neighbor]; refine ⟨hIind, fun u hu => ?_⟩
      by_cases hu3 : u.val < 3 * n
      · let i : Fin n := ⟨u.val / 3, by omega⟩
        have hi : i.val = u.val / 3 := rfl
        cases hαi : α i with
        | true =>
            have hne : u.val ≠ (posLitV i).val := fun h => by
              rw [Fin.ext h, hIpos i hαi] at hu; cases hu
            refine ⟨posLitV i, hIpos i hαi, ?_⟩
            rw [satAdj_tri Φ hu3 (by simp [posLitV]), decide_eq_true_eq]
            exact ⟨show u.val / 3 = (3 * i.val) / 3 by omega, hne⟩
        | false =>
            have hne : u.val ≠ (negLitV i).val := fun h => by
              rw [Fin.ext h, hIneg i hαi] at hu; cases hu
            refine ⟨negLitV i, hIneg i hαi, ?_⟩
            rw [satAdj_tri Φ hu3 (by simp [negLitV]; omega), decide_eq_true_eq]
            exact ⟨show u.val / 3 = (3 * i.val + 1) / 3 by omega, hne⟩
      · have hne : u ≠ zV n Φ.length := fun h => by rw [h, hzI] at hu; cases hu
        refine ⟨zV n Φ.length, hzI, ?_⟩
        rw [satAdj_clique_ge Φ (by omega) (by simp [zV])]; simp [hne]
    rcases huk I hImax (zV n Φ.length) hzI with ⟨u, _, huI, huz, huniq⟩
    have hu3 : ¬ (u.val < 3 * n) := fun hlt => by
      have hf := satAdj_z_lt_false Φ u hlt; rw [(satGraph Φ).symm, huz] at hf; cases hf
    have huv : u.val ≠ 3 * n + Φ.length := fun h => by
      have : u = zV n Φ.length := Fin.ext h; rw [this, hzI] at huI; cases huI
    let j : Fin Φ.length := ⟨u.val - 3 * n, by omega⟩
    have hueq : u = clauseV j := Fin.ext (show u.val = 3 * n + (u.val - 3 * n) by omega)
    have hcj := (List.all_eq_true.mp hα) Φ[j.val] (List.getElem_mem j.isLt)
    rcases List.any_eq_true.mp hcj with ⟨⟨i, b⟩, hmem, hev⟩
    cases b with
    | true =>
        simp only [evalLit, ite_true] at hev
        have hadj : (satGraph Φ).adj u (posLitV i) = true := by
          rw [hueq, (satGraph Φ).symm]; exact (satAdj_pos_clause_iff Φ i j).mpr hmem
        have hval : 3 * i.val = 3 * n + Φ.length := congrArg Fin.val (huniq (posLitV i) (hIpos i hev) hadj)
        omega
    | false =>
        simp only [evalLit, Bool.false_eq_true, ite_false, Bool.not_eq_true'] at hev
        have hadj : (satGraph Φ).adj u (negLitV i) = true := by
          rw [hueq, (satGraph Φ).symm]; exact (satAdj_neg_clause_iff Φ i j).mpr hmem
        have hval : 3 * i.val + 1 = 3 * n + Φ.length := congrArg Fin.val (huniq (negLitV i) (hIneg i hev) hadj)
        omega

/-- Explicit `co-NP` refutation certificate `(I, v)` for non-unique-key graphs. -/
structure UKGRefutation (n : Nat) where
  -- Maximal independent set `I`.
  indep : Mask n
  -- Witness vertex `v ∈ I` lacking an individual neighbor.
  vertex : Fin n

/-- Computable polynomial-time verifier for `UKGRefutation` (`O(n^2)` adjacency checks). -/
def verifyUKGRefutation {n : Nat} (G : Graph n) (w : UKGRefutation n) : Bool :=
  decide (IsIndepSet G w.indep) &&
  (List.finRange n).all (fun u =>
    w.indep u || (List.finRange n).any (fun x => w.indep x && G.adj u x)) &&
  w.indep w.vertex &&
  (List.finRange n).all (fun u => !decide (IsIndivNeighbor G w.indep w.vertex u))

/-- **Corollary 10 (Structural `co-NP`-Completeness of `UniqueKeyGraph`):**
`co-NP` membership via `verifyUKGRefutation` paired with the `3n + m + 1`-vertex Karp reduction
from tautology-free `UNSAT`. -/
theorem corollary10_coNP_completeness {n : Nat} (G : Graph n) (hedge : graphHasEdge G) :
    (¬ IsUniqueKeyHypergraph (graphEdges G) ↔
      ∃ w : UKGRefutation n, verifyUKGRefutation G w = true) ∧
    (∀ (k : Nat) (Φ : CNF k), IsTautologyFree Φ → (0 < k ∨ 0 < Φ.length) →
      (¬ IsSatCNF Φ ↔ IsUniqueKeyHypergraph (graphEdges (satGraph Φ)))) := by
  refine ⟨?_, fun _ Φ ht hne => theorem9_unsat_iff_unique_key_graph Φ ht hne⟩
  rw [theorem8_unique_key_graph_iff G hedge]
  constructor
  · intro hnot
    have hex : ∃ I : Mask n, IsMaxIndepSet G I ∧ ∃ v : Fin n, I v = true ∧
        ∀ u : Fin n, ¬ IsIndivNeighbor G I v u := Decidable.byContradiction fun hno =>
      hnot fun I hI v hvI => Decidable.byContradiction fun hnoU =>
        hno ⟨I, hI, v, hvI, fun u hu => hnoU ⟨u, hu⟩⟩
    rcases hex with ⟨I, hI, v, hvI, hnoU⟩
    rcases (isMaxIndepSet_iff_neighbor G I).mp hI with ⟨hind, hnbr⟩
    refine ⟨⟨I, v⟩, ?_⟩
    simp only [verifyUKGRefutation, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_finRange, true_implies, true_and, Bool.or_eq_true, List.any_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨⟨⟨hind, fun u => ?_⟩, hvI⟩, hnoU⟩
    cases hIu : I u with
    | true => exact Or.inl rfl
    | false => rcases hnbr u hIu with ⟨x, hxI, hadj⟩; exact Or.inr ⟨x, hxI, hadj⟩
  · rintro ⟨⟨I, v⟩, hv⟩ hall
    simp only [verifyUKGRefutation, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_finRange, true_implies, true_and, Bool.or_eq_true, List.any_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at hv
    have hI : IsMaxIndepSet G I := (isMaxIndepSet_iff_neighbor G I).mpr ⟨hv.1.1.1, fun u hu => by
      cases hv.1.1.2 u with | inl ht => rw [hu] at ht; cases ht | inr hex => exact hex⟩
    rcases hall I hI v hv.1.2 with ⟨u, hu⟩; exact hv.2 u hu

/-- Bipartition `(A, B)` of a graph `G`: `V = A ⊔ B` with both parts independent. -/
def IsBipartite {n : Nat} (G : Graph n) (A B : Mask n) : Prop :=
  B = maskCompl A ∧ IsIndepSet G A ∧ IsIndepSet G B

/-- A graph has no isolated vertices if every vertex has at least one neighbor. -/
def NoIsolated {n : Nat} (G : Graph n) : Prop := ∀ v : Fin n, ∃ u : Fin n, G.adj v u = true

/-- `E(G)` itself is a perfect matching iff every vertex has degree exactly `1`. -/
def IsPerfectMatchingGraph {n : Nat} (G : Graph n) : Prop :=
  ∀ v : Fin n, ∃ u : Fin n, G.adj v u = true ∧ ∀ w : Fin n, G.adj v w = true → w = u

/-- **Theorem 11 (Bérczi et al. 2022, Bipartite Dichotomy):**
A bipartite graph `G = (V, E)` on `n ≥ 1` vertices without isolated vertices is unique-key iff
`E` itself is a perfect matching (`1`-regular). -/
theorem theorem11_bipartite_unique_key_iff {n : Nat} (hn : 0 < n) (G : Graph n)
    {A B : Mask n} (hbip : IsBipartite G A B) (hnoiso : NoIsolated G) :
    IsUniqueKeyHypergraph (graphEdges G) ↔ IsPerfectMatchingGraph G := by
  have hedge : graphHasEdge G := let ⟨u, hu⟩ := hnoiso ⟨0, hn⟩; ⟨⟨0, hn⟩, u, hu⟩
  rw [theorem8_unique_key_graph_iff G hedge]
  have hB_iff : ∀ x, B x = true ↔ A x = false := fun x => by rw [hbip.1]; simp [maskCompl]
  constructor
  · intro huk
    have hdeg1Side : ∀ (P Q : Mask n), (∀ x, Q x = true ↔ P x = false) →
        IsIndepSet G P → IsIndepSet G Q → ∀ x, P x = true →
        ∃ y : Fin n, G.adj x y = true ∧ ∀ z : Fin n, G.adj y z = true → z = x := by
      intro P Q hPQ hP hQ x hxP
      have hPmax : IsMaxIndepSet G P := (isMaxIndepSet_iff_neighbor G P).mpr ⟨hP, fun u hu => by
        rcases hnoiso u with ⟨w, hadj⟩
        cases hw : P w with
        | true => exact ⟨w, hw, hadj⟩
        | false => have hf := hQ u w ((hPQ u).mpr hu) ((hPQ w).mpr hw); rw [hadj] at hf; cases hf⟩
      rcases huk P hPmax x hxP with ⟨y, _, hyP, hyx, huniq⟩
      refine ⟨y, G.symm y x ▸ hyx, fun z hyz => huniq z ?_ hyz⟩
      cases hz : P z with
      | true => rfl
      | false => have hf := hQ y z ((hPQ y).mpr hyP) ((hPQ z).mpr hz); rw [hyz] at hf; cases hf
    have hA_iff : ∀ x, A x = true ↔ B x = false := fun x => by rw [hbip.1]; simp [maskCompl]
    have hdeg1nbr : ∀ x : Fin n, ∃ y : Fin n, G.adj x y = true ∧
        ∀ z : Fin n, G.adj y z = true → z = x := fun x => by
      cases hAx : A x with
      | true => exact hdeg1Side A B hB_iff hbip.2.1 hbip.2.2 x hAx
      | false => exact hdeg1Side B A hA_iff hbip.2.2 hbip.2.1 x ((hB_iff x).mpr hAx)
    intro v
    rcases hdeg1nbr v with ⟨u, hvu, hu_deg1⟩
    rcases hdeg1nbr u with ⟨w, huw, hw_deg1⟩
    exact ⟨u, hvu, fun z hvz => hw_deg1 z ((hu_deg1 w huw) ▸ hvz)⟩
  · intro hpm I hI v hvI
    rcases hpm v with ⟨u, hvu, _⟩
    rcases hpm u with ⟨w, _, huniqU⟩
    have hwv : w = v := (huniqU v (G.symm v u ▸ hvu)).symm
    have huI : I u = false := by
      cases h1 : I u with
      | false => rfl
      | true => have hf := hI.1 v u hvI h1; rw [hvu] at hf; cases hf
    exact ⟨u, hvI, huI, G.symm v u ▸ hvu, fun z _ huz => hwv ▸ huniqU z huz⟩

/-! ## Section 2: Target Set Selection, `Theorem 17`, `Theorem 18` (Diode Gadget), & `Corollary 19` -/

private theorem exists_submask_card {n : Nat} {S : Mask n} {k : Nat} (hk : k ≤ maskCard S) :
    ∃ A : Mask n, maskSub A S ∧ maskCard A = k := by
  suffices h : ∀ d : Nat, ∀ T : Mask n, maskCard T = k + d →
      ∃ A : Mask n, maskSub A T ∧ maskCard A = k from h (maskCard S - k) S (by omega)
  intro d; induction d with
  | zero => intro T hT; exact ⟨T, maskSub_refl T, by omega⟩
  | succ d ih =>
      intro T hT
      rcases (maskCard_pos_iff T).mp (by omega) with ⟨v, hv⟩
      have hcard : maskCard (maskErase T v) = k + d := by have := maskCard_erase_of_true hv; omega
      rcases ih (maskErase T v) hcard with ⟨A, hAT, hAc⟩
      exact ⟨A, maskSub_trans hAT (maskErase_sub T v), hAc⟩

private theorem maskCard_image_le {m n : Nat} (f : Fin m → Fin n) (S : Mask m) :
    maskCard (fun v : Fin n => (List.finRange m).any fun u => S u && decide (f u = v)) ≤
      maskCard S := by
  suffices h : ∀ l : List (Fin m),
      maskCard (fun v : Fin n => l.any fun u => S u && decide (f u = v)) ≤ l.countP S from
    h (List.finRange m)
  intro l; induction l with
  | nil => simp [maskCard]
  | cons a t ih =>
      simp only [List.countP_cons]
      cases hSa : S a with
      | false =>
          have heq : (fun v : Fin n => (a :: t).any fun u => S u && decide (f u = v)) =
              (fun v : Fin n => t.any fun u => S u && decide (f u = v)) := by funext v; simp [hSa]
          rw [heq]; simpa using ih
      | true =>
          let imgT : Mask n := fun v => t.any fun u => S u && decide (f u = v)
          have iht : maskCard imgT ≤ t.countP S := ih
          have heq : (fun v : Fin n => (a :: t).any fun u => S u && decide (f u = v)) =
              maskInsert (f a) imgT := by
            funext v; simp only [List.any_cons, hSa, Bool.true_and, maskInsert, imgT]
            by_cases hv : v = f a <;> simp [hv, eq_comm]
          rw [heq]
          cases hfa : imgT (f a) with
          | true =>
              have hsame : maskInsert (f a) imgT = imgT := by
                funext v; by_cases hv : v = f a <;> simp [maskInsert, hv, hfa]
              rw [hsame]; simp; omega
          | false => rw [maskCard_insert_of_false hfa]; simp; omega

/-- Number of active neighbors of vertex `v` under active set `S`. -/
def tssNeighborCount {n : Nat} (G : Graph n) (S : Mask n) (v : Fin n) : Nat :=
  (List.finRange n).countP fun u => G.adj v u && S u

/-- One synchronous Target Set Selection activation round. -/
def tssStep {n : Nat} (G : Graph n) (t : Fin n → Nat) (S : Mask n) : Mask n :=
  fun v => S v || decide (t v ≤ tssNeighborCount G S v)

/-- `k`-round iterated TSS activation. -/
def tssIter {n : Nat} (G : Graph n) (t : Fin n → Nat) : Nat → Mask n → Mask n
  | 0, S => S
  | k + 1, S => tssStep G t (tssIter G t k S)

/-- Complete TSS activation closure `tssIter G t n S`. -/
def tssClosure {n : Nat} (G : Graph n) (t : Fin n → Nat) (S : Mask n) : Mask n :=
  tssIter G t n S

/-- `S` is a target set of `(G, t)` if activation spreads to the entire vertex set `V`. -/
def IsTargetSet {n : Nat} (G : Graph n) (t : Fin n → Nat) (S : Mask n) : Prop :=
  tssClosure G t S = maskFull

/-- `S` is an inclusion-minimal target set of `(G, t)`. -/
def IsMinTargetSet {n : Nat} (G : Graph n) (t : Fin n → Nat) (S : Mask n) : Prop :=
  IsTargetSet G t S ∧ ∀ S' : Mask n, IsTargetSet G t S' → maskSub S' S → S' = S

/-- `X` is closed under TSS activation if every vertex with `≥ t(v)` neighbors in `X` is in `X`. -/
def IsTSSClosed {n : Nat} (G : Graph n) (t : Fin n → Nat) (X : Mask n) : Prop :=
  ∀ v : Fin n, t v ≤ tssNeighborCount G X v → X v = true

private theorem maskSub_tssStep {n : Nat} (G : Graph n) (t : Fin n → Nat) (S : Mask n) :
    maskSub S (tssStep G t S) := fun v hv => by simp [tssStep, hv]

private theorem tssIter_stable {n : Nat} (G : Graph n) (t : Fin n → Nat) (S : Mask n) {k : Nat}
    (hfix : tssStep G t (tssIter G t k S) = tssIter G t k S) :
    ∀ d : Nat, tssIter G t (k + d) S = tssIter G t k S := fun d => by
  induction d with
  | zero => rfl
  | succ d ih => show tssStep G t (tssIter G t (k + d) S) = _; rw [ih, hfix]

/-- `tssClosure G t S` is closed under TSS activation. -/
theorem tssClosure_isClosed {n : Nat} (G : Graph n) (t : Fin n → Nat) (S : Mask n) :
    IsTSSClosed G t (tssClosure G t S) := by
  have hfix : tssStep G t (tssClosure G t S) = tssClosure G t S := by
    apply Decidable.byContradiction; intro hne
    have hstrict : ∀ k ≤ n, maskCard (tssIter G t k S) + 1 ≤ maskCard (tssIter G t (k + 1) S) := fun k hk => by
      by_cases hf : tssStep G t (tssIter G t k S) = tssIter G t k S
      · have hst := tssIter_stable G t S hf (n - k)
        rw [show k + (n - k) = n by omega] at hst; exact absurd (by unfold tssClosure; rw [hst, hf]) hne
      · exact maskCard_lt_of_ssub ⟨maskSub_tssStep G t _, fun heq => hf heq.symm⟩
    have hgrow : ∀ k ≤ n, maskCard S + k ≤ maskCard (tssIter G t k S) := fun k => by
      induction k with
      | zero => intro _; simp [tssIter]
      | succ k ih => intro hk; have := ih (by omega); have := hstrict k (by omega); omega
    have := hgrow n (Nat.le_refl n); have := hstrict n (Nat.le_refl n)
    have := maskCard_le_n (tssIter G t (n + 1) S); omega
  intro v hcnt; rw [← congrFun hfix v]; simp [tssStep, hcnt]

private theorem tssNeighborCount_mono {n : Nat} (G : Graph n) {S T : Mask n} (hsub : maskSub S T)
    (v : Fin n) : tssNeighborCount G S v ≤ tssNeighborCount G T v :=
  maskCard_le_of_sub (A := fun u => G.adj v u && S u) (B := fun u => G.adj v u && T u)
    fun u hu => by simp only [Bool.and_eq_true] at hu ⊢; exact ⟨hu.1, hsub u hu.2⟩

/-- Least-closed-superset characterization of `IsTargetSet`. -/
theorem isTargetSet_iff_forall_closed {n : Nat} (G : Graph n) (t : Fin n → Nat) (S : Mask n) :
    IsTargetSet G t S ↔ ∀ X : Mask n, IsTSSClosed G t X → maskSub S X → X = maskFull := by
  have hsubIter : ∀ X, IsTSSClosed G t X → maskSub S X → ∀ k, maskSub (tssIter G t k S) X := fun X hX hSX k => by
    induction k with
    | zero => exact hSX
    | succ k ih =>
        intro v hv; simp only [tssIter, tssStep, Bool.or_eq_true, decide_eq_true_eq] at hv
        rcases hv with h1 | h2
        · exact ih v h1
        · exact hX v (Nat.le_trans h2 (tssNeighborCount_mono G ih v))
  constructor
  · intro hts X hX hSX
    have hsub := hsubIter X hX hSX n; rw [show tssIter G t n S = maskFull from hts] at hsub
    exact maskSub_antisymm (maskSub_full X) hsub
  · intro hall
    have hSsub : ∀ k, maskSub S (tssIter G t k S) := fun k => by
      induction k with | zero => exact maskSub_refl S | succ k ih => exact maskSub_trans ih (maskSub_tssStep G t _)
    exact hall (tssClosure G t S) (tssClosure_isClosed G t S) (hSsub n)

/-- Pure Horn CNF `Ψ_G` associated with a TSS instance `(G, t)` (Theorem 17). -/
def tssToHornCNF {n : Nat} (G : Graph n) (t : Fin n → Nat) : PureHornCNF n :=
  (List.finRange n).flatMap fun v =>
    ((allMasks n).filter fun A =>
      decide (maskCard A = t v) && (List.finRange n).all fun u => !A u || G.adj v u).map
      fun A => ⟨A, v⟩

/-- Exact round-by-round equivalence: `fcStep (tssToHornCNF G t) S = tssStep G t S`. -/
theorem fcStep_tssToHornCNF_eq_tssStep {n : Nat} (G : Graph n) (t : Fin n → Nat) (S : Mask n) :
    fcStep (tssToHornCNF G t) S = tssStep G t S := by
  funext v; apply Bool.eq_iff_iff.mpr
  simp only [fcStep, tssStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    maskSubB_eq_true_iff, decide_eq_true_eq, tssToHornCNF, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro (hSv | ⟨c, ⟨w, A, ⟨_, hcA, hnbr⟩, rfl⟩, hAS, hhead⟩)
    · exact Or.inl hSv
    · right; subst hhead
      have hsub : maskSub A (fun u => G.adj w u && S u) := fun u hu => by
        simp only [Bool.and_eq_true]
        have h1 := (List.all_eq_true.mp hnbr) u (List.mem_finRange u)
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
        cases h1 with | inl hf => rw [hu] at hf; cases hf | inr hadj => exact ⟨hadj, hAS u hu⟩
      rw [← hcA]; exact maskCard_le_of_sub hsub
  · rintro (hSv | hcnt)
    · exact Or.inl hSv
    · right
      rcases exists_submask_card (S := fun u => G.adj v u && S u) hcnt with ⟨A, hAsub, hAcard⟩
      refine ⟨⟨A, v⟩, ⟨v, A, ⟨mem_allMasks A, hAcard, ?_⟩, rfl⟩, ?_, rfl⟩
      · rw [List.all_eq_true]; intro u _
        cases hAu : A u with
        | false => simp
        | true => have h1 := hAsub u hAu; simp only [Bool.and_eq_true] at h1; simp [h1.1]
      · intro u hu; have h1 := hAsub u hu; simp only [Bool.and_eq_true] at h1; exact h1.2

private theorem maskCard_maskCons {n : Nat} (b : Bool) (m : Mask n) :
    maskCard (maskCons b m) = maskCard m + if b then 1 else 0 := by
  have hfin : List.finRange (n + 1) = ⟨0, Nat.zero_lt_succ n⟩ ::
      (List.finRange n).map (fun i : Fin n => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
    rw [List.finRange_succ]; rfl
  unfold maskCard; rw [hfin, List.countP_cons, List.countP_map]
  have hcomp : ((maskCons b m) ∘
      fun i : Fin n => (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1))) = m := by
    funext i; rfl
  rw [hcomp]; cases b <;> simp [maskCons]

private theorem countP_le_one_of_unique {α : Type} {l : List α} {p : α → Bool} (a₀ : α)
    (hnd : l.Nodup) (huniq : ∀ x ∈ l, p x = true → x = a₀) : l.countP p ≤ 1 := by
  induction l with
  | nil => simp
  | cons x t ih =>
      rw [List.nodup_cons] at hnd; simp only [List.countP_cons]
      cases hpx : p x with
      | false => simp; exact ih hnd.2 (fun y hy hpy => huniq y (List.mem_cons_of_mem x hy) hpy)
      | true =>
          have hxeq := huniq x (List.mem_cons_self ..) hpx
          have hzero : t.countP p = 0 := List.countP_eq_zero.mpr fun y hy hpy =>
            hnd.1 (((huniq y (List.mem_cons_of_mem x hy) hpy).trans hxeq.symm) ▸ hy)
          simp [hzero]

private theorem countP_allMasks_card_le_pow :
    (n k : Nat) → (allMasks n).countP (fun A => decide (maskCard A = k)) ≤ n ^ k
  | 0, 0 | 0, _ + 1 => by simp [allMasks, maskCard]
  | n + 1, 0 =>
      countP_le_one_of_unique maskEmpty (nodup_allMasks (n + 1)) fun x _ hx =>
        (maskCard_eq_zero_iff x).mp (of_decide_eq_true hx)
  | n + 1, k + 1 => by
      simp only [allMasks, List.countP_append, List.countP_map]
      have h1 : (fun m : Mask n => decide (maskCard (maskCons false m) = k + 1)) =
          (fun m : Mask n => decide (maskCard m = k + 1)) := by funext m; simp [maskCard_maskCons]
      have h2 : (fun m : Mask n => decide (maskCard (maskCons true m) = k + 1)) =
          (fun m : Mask n => decide (maskCard m = k)) := by funext m; simp [maskCard_maskCons]
      change (allMasks n).countP (fun m => decide (maskCard (maskCons false m) = k + 1)) +
        (allMasks n).countP (fun m => decide (maskCard (maskCons true m) = k + 1)) ≤
        (n + 1) ^ (k + 1)
      rw [h1, h2]
      have ih1 := countP_allMasks_card_le_pow n (k + 1)
      have ih2 := countP_allMasks_card_le_pow n k
      have hpow1 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
      have hpow2 : n * n ^ k ≤ n * (n + 1) ^ k := Nat.mul_le_mul_left n hpow1
      have hsucc1 : n ^ (k + 1) = n * n ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hsucc2 : (n + 1) ^ (k + 1) = n * (n + 1) ^ k + (n + 1) ^ k := by
        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm ((n + 1) ^ k) n]
      omega

/-- **Theorem 17 (Bérczi et al. 2022, `Min-TSS → Min-Key` Reduction):**
For any graph `G` and threshold function `t`, `S` is a (minimal) target set of `(G, t)` iff
`S` is a (minimal) key of `Ψ_G = tssToHornCNF G t`, yielding exact minimum-size equivalence
and explicit polynomial CNF size `|Ψ_G| ≤ n · n^c` whenever `∀ v, t v ≤ c`. -/
theorem theorem17_minTSS_to_minKey {n : Nat} (G : Graph n) (t : Fin n → Nat) :
    (∀ S : Mask n, IsTargetSet G t S ↔ isKeyCNF (tssToHornCNF G t) S) ∧
    (∀ S : Mask n, IsMinTargetSet G t S ↔ isMinKeyCNF (tssToHornCNF G t) S) ∧
    (∀ k : Nat, (∃ S : Mask n, IsTargetSet G t S ∧ maskCard S ≤ k) ↔
      (∃ K : Mask n, isKeyCNF (tssToHornCNF G t) K ∧ maskCard K ≤ k)) ∧
    (∀ c : Nat, (∀ v : Fin n, t v ≤ c) → (tssToHornCNF G t).length ≤ n * n ^ c) := by
  have hiter : ∀ k S, fcIter (tssToHornCNF G t) k S = tssIter G t k S := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro S; simp only [fcIter, tssIter, ih, fcStep_tssToHornCNF_eq_tssStep]
  have hts : ∀ S, IsTargetSet G t S ↔ isKeyCNF (tssToHornCNF G t) S := fun S => by
    simp [IsTargetSet, isKeyCNF, tssClosure, fcClosure, hiter]
  refine ⟨hts, fun S => by simp [IsMinTargetSet, isMinKeyCNF, hts], fun k => by simp [hts], fun c hc => ?_⟩
  have hle : ∀ (l0 : List (Mask n)) (p q : Mask n → Bool),
      (∀ x, p x = true → q x = true) → l0.countP p ≤ l0.countP q := fun l0 p q hpq => by
    induction l0 with
    | nil => simp
    | cons a r ihr =>
        simp only [List.countP_cons]
        cases hpa : p a with | false => cases q a <;> simp <;> omega | true => simp [hpq a hpa]; omega
  have hflat : ∀ (l : List (Fin n)), (l.flatMap fun v =>
      ((allMasks n).filter fun A =>
        decide (maskCard A = t v) && (List.finRange n).all fun u => !A u || G.adj v u).map
        fun A => (⟨A, v⟩ : PureHornClause n)).length ≤ l.length * n ^ c := fun l => by
    induction l with
    | nil => simp
    | cons v vs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
        have hfilt := hle (allMasks n)
          (fun A => decide (maskCard A = t v) && (List.finRange n).all fun u => !A u || G.adj v u)
          (fun A => decide (maskCard A = t v)) (fun A hA => (Bool.and_eq_true _ _).mp hA |>.1)
        rw [List.countP_eq_length_filter] at hfilt
        have hcnt := countP_allMasks_card_le_pow n (t v)
        have hpow : n ^ (t v) ≤ n ^ c := by
          cases n with | zero => exact Fin.elim0 v | succ n' => exact Nat.pow_le_pow_right (Nat.succ_pos n') (hc v)
        rw [Nat.add_mul, Nat.one_mul]; omega
  simpa [tssToHornCNF, List.length_finRange] using hflat (List.finRange n)

/-! ### Theorem 18: `Min-Key → Min-TSS` Diode Gadget Reduction -/

/-- Guard predicate for Theorem 18's diode gadget: every clause `A → v` has `|A| ≥ 1` (ensuring
positive hub thresholds `t(p^C) = |A| ≥ 1`) and is non-tautological (`v ∉ A`, ensuring disjoint
body and head diode vertex names). -/
def IsDiodeValidCNF {n : Nat} (Φ : PureHornCNF n) : Prop :=
  ∀ c ∈ Φ, 1 ≤ maskCard c.body ∧ c.body c.head = false

/-- The four internal vertices `(x, y, z, w)` of a single one-way TSS diode gadget. -/
inductive DiodeRole where
  -- Input vertex `x` (`t = 1`).
  | x
  -- Upper diamond vertex `y` (`t = 1`).
  | y
  -- Lower diamond vertex `z` (`t = 1`).
  | z
  -- Threshold-2 output vertex `w` (`t = 2`).
  | w
  deriving DecidableEq

/-- Exact structured vertex set `V'` of the diode-gadget graph `G_Φ` (size `n + ∑ (4|A| + 5)`). -/
inductive DiodeVert {n : Nat} (Φ : PureHornCNF n) where
  -- Original variable vertex `v ∈ V` (`t = 1`).
  | var (u : Fin n)
  -- Clause hub `p^C` (`t = |A|`).
  | hub (idx : Fin Φ.length)
  -- Body diode vertex `(x/y/z/w)^C_a` for `a ∈ A`.
  | bodyDiode (idx : Fin Φ.length) (a : Fin n) (ha : (Φ[idx.val]).body a = true) (r : DiodeRole)
  -- Head diode vertex `(x/y/z/w)^C_v` for `v = head(C)`.
  | headDiode (idx : Fin Φ.length) (r : DiodeRole)
  deriving DecidableEq

/-- Exact vertex count `|V'| = n + ∑_{C=(A→v) ∈ Φ} (4|A| + 5)`. -/
def diodeVertCount {n : Nat} (Φ : PureHornCNF n) : Nat :=
  n + (Φ.map fun c => 4 * maskCard c.body + 5).sum

private def allRoles : List DiodeRole := [.x, .y, .z, .w]

private def clauseDiodeVerts {n : Nat} (Φ : PureHornCNF n) (idx : Fin Φ.length) :
    List (DiodeVert Φ) :=
  [.hub idx] ++
  ((List.finRange n).flatMap fun a =>
    if ha : (Φ[idx.val]).body a = true then allRoles.map (DiodeVert.bodyDiode idx a ha) else []) ++
  allRoles.map (DiodeVert.headDiode idx)

/-- Exhaustive duplicate-free list of all vertices of `G_Φ`. -/
def diodeVertList {n : Nat} (Φ : PureHornCNF n) : List (DiodeVert Φ) :=
  (List.finRange n).map DiodeVert.var ++
  (List.finRange Φ.length).flatMap (clauseDiodeVerts Φ)

private theorem length_clauseDiodeVerts {n : Nat} (Φ : PureHornCNF n) (idx : Fin Φ.length) :
    (clauseDiodeVerts Φ idx).length = 4 * maskCard (Φ[idx.val]).body + 5 := by
  have hflat : ∀ (l : List (Fin n)),
      (l.flatMap fun a =>
        if ha : (Φ[idx.val]).body a = true then allRoles.map (DiodeVert.bodyDiode idx a ha)
        else []).length = 4 * l.countP (Φ[idx.val]).body := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.countP_cons]
        by_cases ha : (Φ[idx.val]).body a = true
        · rw [ih]; simp only [ha, dite_true, List.length_map, allRoles, List.length_cons,
            List.length_nil, ite_true]; omega
        · rw [ih]; simp [ha]
  rw [clauseDiodeVerts, List.length_append, List.length_append, List.length_singleton, hflat,
    List.length_map]
  simp only [allRoles, List.length_cons, List.length_nil, maskCard]; omega

/-- Exact length identity: `(diodeVertList Φ).length = n + ∑ (4|A| + 5)`. -/
theorem length_diodeVertList {n : Nat} (Φ : PureHornCNF n) :
    (diodeVertList Φ).length = diodeVertCount Φ := by
  have hsum : ((List.finRange Φ.length).flatMap (clauseDiodeVerts Φ)).length =
      (Φ.map fun c => 4 * maskCard c.body + 5).sum := by
    rw [List.length_flatMap]
    have hmap : ((List.finRange Φ.length).map fun idx => (clauseDiodeVerts Φ idx).length) =
        Φ.map fun c => 4 * maskCard c.body + 5 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_finRange]
        exact length_clauseDiodeVerts Φ ⟨i, by simpa using hi1⟩
    rw [hmap]
  simp only [diodeVertList, diodeVertCount, List.length_append, List.length_map,
    List.length_finRange, hsum]

/-- Every vertex of `DiodeVert Φ` belongs to `diodeVertList Φ`. -/
theorem mem_diodeVertList {n : Nat} (Φ : PureHornCNF n) (d : DiodeVert Φ) :
    d ∈ diodeVertList Φ := by
  unfold diodeVertList
  cases d with
  | var u => exact List.mem_append_left _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
  | hub idx =>
      apply List.mem_append_right; rw [List.mem_flatMap]
      exact ⟨idx, List.mem_finRange idx, by simp [clauseDiodeVerts]⟩
  | bodyDiode idx a ha r =>
      apply List.mem_append_right; rw [List.mem_flatMap]
      refine ⟨idx, List.mem_finRange idx, ?_⟩
      simp only [clauseDiodeVerts, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
      left; right; refine ⟨a, ?_⟩
      simp only [ha, dite_true, List.mem_map]
      exact ⟨r, by cases r <;> simp [allRoles], rfl⟩
  | headDiode idx r =>
      apply List.mem_append_right; rw [List.mem_flatMap]
      refine ⟨idx, List.mem_finRange idx, ?_⟩
      simp only [clauseDiodeVerts, List.mem_append, List.mem_map]
      right; exact ⟨r, by cases r <;> simp [allRoles], rfl⟩

private theorem nodup_map_of_inj_on {α β : Type} {f : α → β} {l : List α}
    (hn : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.nodup_cons] at hn; rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hn.2 (fun x hx y hy =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
      rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
      exact hn.1 ((hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb) ▸ hb)

private theorem nodup_flatMap {α β : Type} {f : α → List β} {l : List α}
    (hnd : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hf a (List.mem_cons_self ..),
        ih hnd.2 (fun b hb => hf b (List.mem_cons_of_mem a hb))
          (fun b hb c hc hbc => hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hbc),
        fun x hx y hy hxy => ?_⟩
      rcases List.mem_flatMap.mp hy with ⟨b, hb, hby⟩
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb)
        (fun h => hnd.1 (h ▸ hb)) x hx (hxy ▸ hby)

/-- `diodeVertList Φ` contains no duplicate vertices. -/
theorem nodup_diodeVertList {n : Nat} (Φ : PureHornCNF n) : (diodeVertList Φ).Nodup := by
  have hallR : allRoles.Nodup := by decide
  have hmemBody : ∀ idx x, x ∈ ((List.finRange n).flatMap fun a =>
      if ha : (Φ[idx.val]).body a = true then allRoles.map (DiodeVert.bodyDiode idx a ha) else []) →
      ∃ a ha r, x = DiodeVert.bodyDiode idx a ha r := fun idx x hx => by
    rcases List.mem_flatMap.mp hx with ⟨a, _, ha⟩
    by_cases h1 : (Φ[idx.val]).body a = true
    · simp only [h1, dite_true, List.mem_map] at ha; rcases ha with ⟨r, _, rfl⟩; exact ⟨a, h1, r, rfl⟩
    · simp [h1] at ha
  have hclNd : ∀ idx : Fin Φ.length, (clauseDiodeVerts Φ idx).Nodup := fun idx => by
    unfold clauseDiodeVerts; rw [List.nodup_append]
    refine ⟨?_, nodup_map_of_inj_on hallR (fun _ _ _ _ h => by cases h; rfl), fun x hx y hy hxy => ?_⟩
    · rw [List.nodup_append]
      refine ⟨by simp, nodup_flatMap (List.nodup_finRange n) (fun a _ => by
          by_cases ha : (Φ[idx.val]).body a = true
          · simp only [ha, dite_true]; exact nodup_map_of_inj_on hallR (fun _ _ _ _ h => by cases h; rfl)
          · simp [ha]) (fun a _ b _ hab x hxa hxb => by
          by_cases ha : (Φ[idx.val]).body a = true
          · simp only [ha, dite_true, List.mem_map] at hxa; rcases hxa with ⟨_, _, rfl⟩
            by_cases hb : (Φ[idx.val]).body b = true
            · simp only [hb, dite_true, List.mem_map] at hxb; rcases hxb with ⟨_, _, heq⟩; cases heq; exact hab rfl
            · simp [hb] at hxb
          · simp [ha] at hxa), fun x hx y hy hxy => by
          simp only [List.mem_singleton] at hx; subst hx
          rcases hmemBody idx y hy with ⟨_, _, _, h2⟩; rw [← hxy] at h2; cases h2⟩
    · rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; rw [hxy, List.mem_append] at hx
      rcases hx with h1 | h2
      · simp at h1
      · rcases hmemBody idx _ h2 with ⟨_, _, _, h3⟩; cases h3
  have hclIdx : ∀ idx x, x ∈ clauseDiodeVerts Φ idx →
      match x with
      | .var _ => False | .hub i => i = idx | .bodyDiode i _ _ _ => i = idx | .headDiode i _ => i = idx :=
    fun idx x hx => by
      simp only [clauseDiodeVerts, List.mem_append, List.mem_singleton, List.mem_map] at hx
      rcases hx with ((rfl | h2) | ⟨_, _, rfl⟩)
      · rfl
      · rcases hmemBody idx x h2 with ⟨_, _, _, rfl⟩; rfl
      · rfl
  unfold diodeVertList; rw [List.nodup_append]
  refine ⟨nodup_map_of_inj_on (List.nodup_finRange n) (fun _ _ _ _ h => by cases h; rfl),
    nodup_flatMap (List.nodup_finRange Φ.length) (fun idx _ => hclNd idx) (fun i _ j _ hij x hxi hxj => by
      have h1 := hclIdx i x hxi; have h2 := hclIdx j x hxj
      cases x with | var _ => exact h1 | hub _ | bodyDiode _ _ _ _ | headDiode _ _ => exact hij (h1.symm.trans h2)),
    fun x hx y hy hxy => by
      rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; rcases List.mem_flatMap.mp hy with ⟨idx, _, hidx⟩
      exact hclIdx idx (.var u) (hxy ▸ hidx)⟩

/-- Decode an index in `Fin (diodeVertCount Φ)` to its structured `DiodeVert Φ`. -/
def decodeDiodeVert {n : Nat} (Φ : PureHornCNF n) (k : Fin (diodeVertCount Φ)) : DiodeVert Φ :=
  (diodeVertList Φ)[k.val]'(by rw [length_diodeVertList]; exact k.isLt)

/-- Encode a structured `DiodeVert Φ` to its canonical index in `Fin (diodeVertCount Φ)`. -/
def encodeDiodeVert {n : Nat} (Φ : PureHornCNF n) (d : DiodeVert Φ) : Fin (diodeVertCount Φ) :=
  ⟨(diodeVertList Φ).idxOf d, by
    rw [← length_diodeVertList]; exact List.idxOf_lt_length_of_mem (mem_diodeVertList Φ d)⟩

private theorem decode_encode_diode {n : Nat} (Φ : PureHornCNF n) (d : DiodeVert Φ) :
    decodeDiodeVert Φ (encodeDiodeVert Φ d) = d := List.getElem_idxOf _

private theorem idxOf_getElem_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α), l.Nodup → ∀ (i : Nat) (hi : i < l.length), l.idxOf (l[i]'hi) = i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: t, hnd, 0, _ => by simp
  | a :: t, hnd, i + 1, hi => by
      rw [List.nodup_cons] at hnd
      have hne : (a == t[i]'(Nat.lt_of_succ_lt_succ hi)) = false :=
        beq_false_of_ne fun h => hnd.1 (h ▸ List.getElem_mem _)
      simp [List.idxOf_cons, hne, idxOf_getElem_of_nodup t hnd.2 i (Nat.lt_of_succ_lt_succ hi)]

private theorem encode_decode_diode {n : Nat} (Φ : PureHornCNF n) (k : Fin (diodeVertCount Φ)) :
    encodeDiodeVert Φ (decodeDiodeVert Φ k) = k :=
  Fin.ext (idxOf_getElem_of_nodup _ (nodup_diodeVertList Φ) k.val (by rw [length_diodeVertList]; exact k.isLt))

private def diodeRoleAdj : DiodeRole → DiodeRole → Bool
  | .x, .y => true | .y, .x => true | .x, .z => true | .z, .x => true
  | .y, .w => true | .w, .y => true | .z, .w => true | .w, .z => true
  | _, _ => false

private def diodeAdjRaw {n : Nat} (Φ : PureHornCNF n) : DiodeVert Φ → DiodeVert Φ → Bool
  | .var u, .bodyDiode _ a _ .x => decide (u = a)
  | .bodyDiode _ a _ .x, .var u => decide (u = a)
  | .bodyDiode i a _ r1, .bodyDiode j b _ r2 => decide (i = j ∧ a = b) && diodeRoleAdj r1 r2
  | .bodyDiode i _ _ .w, .hub j => decide (i = j)
  | .hub j, .bodyDiode i _ _ .w => decide (i = j)
  | .hub i, .headDiode j .x => decide (i = j)
  | .headDiode j .x, .hub i => decide (i = j)
  | .headDiode i r1, .headDiode j r2 => decide (i = j) && diodeRoleAdj r1 r2
  | .headDiode i .w, .var u => decide ((Φ[i.val]).head = u)
  | .var u, .headDiode i .w => decide ((Φ[i.val]).head = u)
  | _, _ => false

private theorem diodeAdjRaw_symm {n : Nat} (Φ : PureHornCNF n) (d₁ d₂ : DiodeVert Φ) :
    diodeAdjRaw Φ d₁ d₂ = diodeAdjRaw Φ d₂ d₁ := by
  cases d₁ with
  | var _ | hub _ => cases d₂ with
    | var _ | hub _ => rfl | bodyDiode _ _ _ r | headDiode _ r => cases r <;> rfl
  | bodyDiode i a _ r1 => cases d₂ with
    | var _ | hub _ => cases r1 <;> rfl
    | headDiode _ r2 => cases r1 <;> cases r2 <;> rfl
    | bodyDiode j b _ r2 =>
        have hr : diodeRoleAdj r1 r2 = diodeRoleAdj r2 r1 := by cases r1 <;> cases r2 <;> rfl
        have heq : decide (i = j ∧ a = b) = decide (j = i ∧ b = a) := by
          by_cases h : i = j ∧ a = b
          · rw [decide_eq_true h, decide_eq_true ⟨h.1.symm, h.2.symm⟩]
          · have h' : ¬ (j = i ∧ b = a) := fun ⟨p, q⟩ => h ⟨p.symm, q.symm⟩
            rw [decide_eq_false h, decide_eq_false h']
        simp only [diodeAdjRaw, hr, heq]
  | headDiode i r1 => cases d₂ with
    | var _ | hub _ => cases r1 <;> rfl
    | bodyDiode _ _ _ r2 => cases r1 <;> cases r2 <;> rfl
    | headDiode j r2 =>
        have hr : diodeRoleAdj r1 r2 = diodeRoleAdj r2 r1 := by cases r1 <;> cases r2 <;> rfl
        have heq : decide (i = j) = decide (j = i) := by
          by_cases h : i = j
          · rw [decide_eq_true h, decide_eq_true h.symm]
          · rw [decide_eq_false h, decide_eq_false (Ne.symm h)]
        simp only [diodeAdjRaw, hr, heq]

private theorem diodeAdjRaw_loopless {n : Nat} (Φ : PureHornCNF n) (d : DiodeVert Φ) :
    diodeAdjRaw Φ d d = false := by
  cases d with
  | var _ | hub _ => rfl
  | bodyDiode _ _ _ r | headDiode _ r => cases r <;> simp [diodeAdjRaw, diodeRoleAdj]

/-- The concrete `n + ∑ (4|A| + 5)`-vertex diode-gadget graph `G_Φ` (Theorem 18). -/
def diodeGraph {n : Nat} (Φ : PureHornCNF n) : Graph (diodeVertCount Φ) where
  adj u v := diodeAdjRaw Φ (decodeDiodeVert Φ u) (decodeDiodeVert Φ v)
  symm _ _ := diodeAdjRaw_symm Φ _ _
  loopless _ := diodeAdjRaw_loopless Φ _

/-- Positive threshold function `t : V' → ℕ` on `diodeGraph Φ`. -/
def diodeThresh {n : Nat} (Φ : PureHornCNF n) (u : Fin (diodeVertCount Φ)) : Nat :=
  match decodeDiodeVert Φ u with
  | .var _ => 1
  | .hub idx => maskCard (Φ[idx.val]).body
  | .bodyDiode _ _ _ .w => 2
  | .bodyDiode _ _ _ _ => 1
  | .headDiode _ .w => 2
  | .headDiode _ _ => 1

/-- Under `IsDiodeValidCNF Φ` (`|A| ≥ 1`), every vertex of `G_Φ` has positive threshold `t(u) ≥ 1`. -/
theorem diodeThresh_pos {n : Nat} {Φ : PureHornCNF n} (hval : IsDiodeValidCNF Φ)
    (u : Fin (diodeVertCount Φ)) : 1 ≤ diodeThresh Φ u := by
  unfold diodeThresh
  split <;> first | exact (hval _ (List.getElem_mem _)).1 | omega

/-- Projection map sending every gadget vertex in `V'` to its associated variable in `V`. -/
def projDiodeVert {n : Nat} (Φ : PureHornCNF n) : DiodeVert Φ → Fin n
  | .var u => u
  | .bodyDiode _ a _ _ => a
  | .hub idx => (Φ[idx.val]).head
  | .headDiode idx _ => (Φ[idx.val]).head

/-- Lifts a variable subset `K ⊆ V` into the variable vertices of `diodeGraph Φ`. -/
def liftKeyToDiode {n : Nat} (Φ : PureHornCNF n) (K : Mask n) : Mask (diodeVertCount Φ) :=
  fun u => match decodeDiodeVert Φ u with | .var v => K v | _ => false

/-- Projects any target set `S ⊆ V'` of `diodeGraph Φ` to a subset `K(S) ⊆ V` with `|K(S)| ≤ |S|`. -/
def projDiodeTarget {n : Nat} (Φ : PureHornCNF n) (S : Mask (diodeVertCount Φ)) : Mask n :=
  fun v => (List.finRange (diodeVertCount Φ)).any fun u =>
    S u && decide (projDiodeVert Φ (decodeDiodeVert Φ u) = v)

private theorem diodeAdjRaw_proj_eq {n : Nat} (Φ : PureHornCNF n) (d₁ d₂ : DiodeVert Φ)
    (hadj : diodeAdjRaw Φ d₁ d₂ = true) :
    (∀ u, d₁ = .var u → projDiodeVert Φ d₂ = u) ∧
    (∀ idx a ha r, d₁ = .bodyDiode idx a ha r → r ≠ .w → projDiodeVert Φ d₂ = a) ∧
    (∀ idx r, d₁ = .headDiode idx r → projDiodeVert Φ d₂ = (Φ[idx.val]).head) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro u rfl; cases d₂ with
    | var _ | hub _ => simp [diodeAdjRaw] at hadj
    | bodyDiode _ a _ r => cases r <;> simp [diodeAdjRaw] at hadj; exact hadj.symm
    | headDiode idx r => cases r <;> simp [diodeAdjRaw] at hadj; exact hadj
  · rintro idx a ha r rfl hrw; cases d₂ with
    | var u => cases r <;> simp [diodeAdjRaw] at hadj; exact hadj
    | hub _ => cases r <;> simp [diodeAdjRaw] at hadj; exact absurd rfl hrw
    | bodyDiode _ _ _ _ => simp only [diodeAdjRaw, Bool.and_eq_true, decide_eq_true_eq] at hadj; exact hadj.1.2.symm
    | headDiode _ _ => simp [diodeAdjRaw] at hadj
  · rintro idx r rfl; cases d₂ with
    | var u => cases r <;> simp [diodeAdjRaw] at hadj; exact hadj.symm
    | hub j => cases r <;> simp [diodeAdjRaw] at hadj; subst hadj; rfl
    | bodyDiode _ _ _ _ => simp [diodeAdjRaw] at hadj
    | headDiode _ _ => simp only [diodeAdjRaw, Bool.and_eq_true, decide_eq_true_eq] at hadj; cases hadj.1; rfl

private theorem diodeAdjRaw_bodyW_cases {n : Nat} (Φ : PureHornCNF n)
    (idx : Fin Φ.length) (a : Fin n) (ha : (Φ[idx.val]).body a = true) (d₂ : DiodeVert Φ)
    (hadj : diodeAdjRaw Φ (.bodyDiode idx a ha .w) d₂ = true) :
    d₂ = .hub idx ∨ projDiodeVert Φ d₂ = a := by
  cases d₂ with
  | var _ | headDiode _ _ => simp [diodeAdjRaw] at hadj
  | hub j => simp only [diodeAdjRaw, decide_eq_true_eq] at hadj; exact Or.inl (hadj ▸ rfl)
  | bodyDiode _ _ _ _ =>
      simp only [diodeAdjRaw, Bool.and_eq_true, decide_eq_true_eq] at hadj; exact Or.inr hadj.1.2.symm

private theorem diodeAdjRaw_hub_cases {n : Nat} (Φ : PureHornCNF n)
    (idx : Fin Φ.length) (d₂ : DiodeVert Φ) (hadj : diodeAdjRaw Φ (.hub idx) d₂ = true) :
    projDiodeVert Φ d₂ = (Φ[idx.val]).head ∨
      ∃ (a : Fin n) (ha : (Φ[idx.val]).body a = true), d₂ = .bodyDiode idx a ha .w := by
  cases d₂ with
  | var _ | hub _ => simp [diodeAdjRaw] at hadj
  | headDiode j r => cases r <;> simp [diodeAdjRaw] at hadj; cases hadj; exact Or.inl rfl
  | bodyDiode j a ha r => cases r <;> simp [diodeAdjRaw] at hadj; cases hadj; exact Or.inr ⟨a, ha, rfl⟩

private theorem countP_two_le {α : Type} [DecidableEq α] {l : List α} {p : α → Bool} {a b : α}
    (hnd : l.Nodup) (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) (hpa : p a = true) (hpb : p b = true) :
    2 ≤ l.countP p := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
      rw [List.nodup_cons] at hnd; simp only [List.countP_cons]; rw [List.mem_cons] at ha hb
      rcases ha with rfl | hat <;> rcases hb with rfl | hbt
      · exact absurd rfl hne
      · have := List.countP_pos_iff.mpr ⟨b, hbt, hpb⟩; simp only [hpa, ite_true]; omega
      · have := List.countP_pos_iff.mpr ⟨a, hat, hpa⟩; simp only [hpb, ite_true]; omega
      · have := ih hnd.2 hat hbt
        cases p x <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

private theorem countP_le_of_inj_map {α β : Type} [DecidableEq β]
    {l₁ : List α} {l₂ : List β} {p : α → Bool} {q : β → Bool} {f : α → β}
    (hnd₁ : l₁.Nodup) (hinj : ∀ x y, p x = true → p y = true → f x = f y → x = y)
    (himg : ∀ x ∈ l₁, p x = true → f x ∈ l₂ ∧ q (f x) = true) :
    l₁.countP p ≤ l₂.countP q := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have hndF : ((l₁.filter p).map f).Nodup :=
    nodup_map_of_inj_on (hnd₁.filter p) fun a ha b hb hfab =>
      hinj a b (List.mem_filter.mp ha).2 (List.mem_filter.mp hb).2 hfab
  have hsub : ∀ y ∈ (l₁.filter p).map f, y ∈ l₂.filter q := fun y hy => by
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    rw [List.mem_filter] at hx ⊢; exact himg x hx.1 hx.2
  have hnodup_le : ∀ (s t : List β), s.Nodup → (∀ y ∈ s, y ∈ t) → s.length ≤ t.length := by
    intro s; induction s with
    | nil => intro _ _ _; simp
    | cons a r ih =>
        intro t hnds hst; rw [List.nodup_cons] at hnds
        have ha := hst a (List.mem_cons_self ..)
        have hlen := List.length_erase_of_mem ha; have hpos := List.length_pos_of_mem ha
        have hrec := ih (t.erase a) hnds.2 fun y hy =>
          (List.mem_erase_of_ne (fun h : y = a => hnds.1 (h ▸ hy))).mpr
            (hst y (List.mem_cons_of_mem a hy))
        simp only [List.length_cons]; omega
  simpa [List.length_map] using hnodup_le _ _ hndF hsub

/-- **Theorem 18 (Bérczi et al. 2022, `Min-Key → Min-TSS` Diode Reduction with guards):**
For every pure Horn CNF `Φ` with non-empty non-tautological clauses (`|A| ≥ 1`, `v ∉ A`):
1. `diodeGraph Φ` has `n + ∑_{C=(A→v)} (4|A| + 5)` vertices and positive thresholds `t(u) ≥ 1`,
2. every key `K` of `Φ` lifts to a target set of `(diodeGraph Φ, diodeThresh Φ)` of size `|K|`,
3. every target set `S` projects to a key `K(S)` of `Φ` with `|K(S)| ≤ |S|`,
4. consequently `min |TargetSet(G_Φ, t)| = min |Key(Φ)|`. -/
theorem theorem18_minKey_to_minTSS {n : Nat} {Φ : PureHornCNF n} (hval : IsDiodeValidCNF Φ) :
    (∀ u : Fin (diodeVertCount Φ), 1 ≤ diodeThresh Φ u) ∧
    (∀ K : Mask n, isKeyCNF Φ K →
      IsTargetSet (diodeGraph Φ) (diodeThresh Φ) (liftKeyToDiode Φ K) ∧
        maskCard (liftKeyToDiode Φ K) = maskCard K) ∧
    (∀ S : Mask (diodeVertCount Φ), IsTargetSet (diodeGraph Φ) (diodeThresh Φ) S →
      isKeyCNF Φ (projDiodeTarget Φ S) ∧ maskCard (projDiodeTarget Φ S) ≤ maskCard S) ∧
    (∀ k : Nat, (∃ K : Mask n, isKeyCNF Φ K ∧ maskCard K ≤ k) ↔
      (∃ S : Mask (diodeVertCount Φ), IsTargetSet (diodeGraph Φ) (diodeThresh Φ) S ∧
        maskCard S ≤ k)) := by
  have h1 := diodeThresh_pos hval
  have hX1 : ∀ (X : Mask (diodeVertCount Φ)), IsTSSClosed (diodeGraph Φ) (diodeThresh Φ) X →
      ∀ (d1 d2 : DiodeVert Φ), diodeThresh Φ (encodeDiodeVert Φ d2) = 1 →
        diodeAdjRaw Φ d2 d1 = true → X (encodeDiodeVert Φ d1) = true →
        X (encodeDiodeVert Φ d2) = true := fun X hX d1 d2 ht1 hadj hX1 => by
    apply hX (encodeDiodeVert Φ d2); rw [ht1]; unfold tssNeighborCount
    exact List.countP_pos_iff.mpr ⟨encodeDiodeVert Φ d1, List.mem_finRange _, by
      simp [diodeGraph, decode_encode_diode, hadj, hX1]⟩
  have hX2 : ∀ (X : Mask (diodeVertCount Φ)), IsTSSClosed (diodeGraph Φ) (diodeThresh Φ) X →
      ∀ (d1 d2 d3 : DiodeVert Φ), diodeThresh Φ (encodeDiodeVert Φ d3) = 2 →
        d1 ≠ d2 → diodeAdjRaw Φ d3 d1 = true → diodeAdjRaw Φ d3 d2 = true →
        X (encodeDiodeVert Φ d1) = true → X (encodeDiodeVert Φ d2) = true →
        X (encodeDiodeVert Φ d3) = true := fun X hX d1 d2 d3 ht2 hne ha1 ha2 h1' h2' => by
    apply hX (encodeDiodeVert Φ d3); rw [ht2]; unfold tssNeighborCount
    have hneE : encodeDiodeVert Φ d1 ≠ encodeDiodeVert Φ d2 := fun h =>
      hne (by simpa [decode_encode_diode] using congrArg (decodeDiodeVert Φ) h)
    exact countP_two_le (List.nodup_finRange _) (List.mem_finRange _) (List.mem_finRange _) hneE
      (by simp [diodeGraph, decode_encode_diode, ha1, h1'])
      (by simp [diodeGraph, decode_encode_diode, ha2, h2'])
  have hdiamond : ∀ (X : Mask (diodeVertCount Φ)), IsTSSClosed (diodeGraph Φ) (diodeThresh Φ) X →
      ∀ (g : DiodeRole → DiodeVert Φ),
        diodeThresh Φ (encodeDiodeVert Φ (g .y)) = 1 →
        diodeThresh Φ (encodeDiodeVert Φ (g .z)) = 1 →
        diodeThresh Φ (encodeDiodeVert Φ (g .w)) = 2 →
        g .y ≠ g .z → diodeAdjRaw Φ (g .y) (g .x) = true → diodeAdjRaw Φ (g .z) (g .x) = true →
        diodeAdjRaw Φ (g .w) (g .y) = true → diodeAdjRaw Φ (g .w) (g .z) = true →
        X (encodeDiodeVert Φ (g .x)) = true → ∀ r, X (encodeDiodeVert Φ (g r)) = true := by
    intro X hX g hty htz htw hyz hyx hzx hwy hwz hx r
    have hy := hX1 X hX (g .x) (g .y) hty hyx hx
    have hz := hX1 X hX (g .x) (g .z) htz hzx hx
    have hw := hX2 X hX (g .y) (g .z) (g .w) htw hyz hwy hwz hy hz
    cases r with | x => exact hx | y => exact hy | z => exact hz | w => exact hw
  have hbodyCascade : ∀ (X : Mask (diodeVertCount Φ)), IsTSSClosed (diodeGraph Φ) (diodeThresh Φ) X →
      ∀ (idx : Fin Φ.length) (a : Fin n) (ha : (Φ[idx.val]).body a = true),
        X (encodeDiodeVert Φ (.var a)) = true →
        ∀ r, X (encodeDiodeVert Φ (.bodyDiode idx a ha r)) = true := fun X hX idx a ha hva =>
    hdiamond X hX (DiodeVert.bodyDiode idx a ha)
      (by simp [diodeThresh, decode_encode_diode]) (by simp [diodeThresh, decode_encode_diode])
      (by simp [diodeThresh, decode_encode_diode]) (by intro h; cases h)
      (by simp [diodeAdjRaw, diodeRoleAdj]) (by simp [diodeAdjRaw, diodeRoleAdj])
      (by simp [diodeAdjRaw, diodeRoleAdj]) (by simp [diodeAdjRaw, diodeRoleAdj])
      (hX1 X hX (.var a) (.bodyDiode idx a ha .x) (by simp [diodeThresh, decode_encode_diode])
        (by simp [diodeAdjRaw]) hva)
  have hheadCascade : ∀ (X : Mask (diodeVertCount Φ)), IsTSSClosed (diodeGraph Φ) (diodeThresh Φ) X →
      ∀ (idx : Fin Φ.length), X (encodeDiodeVert Φ (.hub idx)) = true →
        (∀ r, X (encodeDiodeVert Φ (.headDiode idx r)) = true) ∧
        X (encodeDiodeVert Φ (.var (Φ[idx.val]).head)) = true := fun X hX idx hhub => by
    have hall : ∀ r, X (encodeDiodeVert Φ (.headDiode idx r)) = true :=
      hdiamond X hX (DiodeVert.headDiode idx)
        (by simp [diodeThresh, decode_encode_diode]) (by simp [diodeThresh, decode_encode_diode])
        (by simp [diodeThresh, decode_encode_diode]) (by intro h; cases h)
        (by simp [diodeAdjRaw, diodeRoleAdj]) (by simp [diodeAdjRaw, diodeRoleAdj])
        (by simp [diodeAdjRaw, diodeRoleAdj]) (by simp [diodeAdjRaw, diodeRoleAdj])
        (hX1 X hX (.hub idx) (.headDiode idx .x) (by simp [diodeThresh, decode_encode_diode])
          (by simp [diodeAdjRaw]) hhub)
    exact ⟨hall, hX1 X hX (.headDiode idx .w) (.var (Φ[idx.val]).head)
      (by simp [diodeThresh, decode_encode_diode]) (by simp [diodeAdjRaw]) (hall .w)⟩
  have hhubFromBody : ∀ (X : Mask (diodeVertCount Φ)), IsTSSClosed (diodeGraph Φ) (diodeThresh Φ) X →
      ∀ (idx : Fin Φ.length),
        (∀ a : Fin n, (Φ[idx.val]).body a = true → X (encodeDiodeVert Φ (.var a)) = true) →
        X (encodeDiodeVert Φ (.hub idx)) = true := fun X hX idx hall => by
    apply hX (encodeDiodeVert Φ (.hub idx))
    simp only [diodeThresh, decode_encode_diode, tssNeighborCount, maskCard]
    refine countP_le_of_inj_map (List.nodup_finRange n)
      (f := fun a => if ha : (Φ[idx.val]).body a = true
        then encodeDiodeVert Φ (.bodyDiode idx a ha .w) else encodeDiodeVert Φ (.hub idx))
      (fun a b ha hb hfab => by
        simp only [ha, hb, dite_true] at hfab
        have hd := congrArg (decodeDiodeVert Φ) hfab
        simp only [decode_encode_diode] at hd; cases hd; rfl)
      (fun a _ ha => by
        simp only [ha, dite_true, List.mem_finRange, true_and, Bool.and_eq_true]
        exact ⟨by simp [diodeGraph, decode_encode_diode, diodeAdjRaw],
          hbodyCascade X hX idx a ha (hall a ha) .w⟩)
  have hfwd : ∀ K : Mask n, isKeyCNF Φ K →
      IsTargetSet (diodeGraph Φ) (diodeThresh Φ) (liftKeyToDiode Φ K) ∧
        maskCard (liftKeyToDiode Φ K) = maskCard K := fun K hK => by
    constructor
    · rw [isTargetSet_iff_forall_closed]; intro X hX hsub
      let Xv : Mask n := fun v => X (encodeDiodeVert Φ (.var v))
      have hKsub : maskSub K Xv := fun v hv => hsub (encodeDiodeVert Φ (.var v))
        (by simp [liftKeyToDiode, decode_encode_diode, hv])
      have hmodel : evalPureHornCNF Φ Xv = true := (evalPureHornCNF_eq_true_iff Φ Xv).mpr
        fun c hc hcsub => by
          rcases List.getElem_of_mem hc with ⟨j, hj, rfl⟩
          exact (hheadCascade X hX ⟨j, hj⟩ (hhubFromBody X hX ⟨j, hj⟩ hcsub)).2
      have hfullV : ∀ v : Fin n, X (encodeDiodeVert Φ (.var v)) = true := fun v => by
        have hfc := fcIter_sub_of_model Φ hmodel hKsub n v
        rw [← fcClosure, hK] at hfc; exact hfc rfl
      funext u; rw [(encode_decode_diode Φ u).symm]
      cases hd : decodeDiodeVert Φ u with
      | var v => exact hfullV v
      | hub idx => exact hhubFromBody X hX idx (fun a _ => hfullV a)
      | bodyDiode idx a ha r => exact hbodyCascade X hX idx a ha (hfullV a) r
      | headDiode idx r => exact (hheadCascade X hX idx (hhubFromBody X hX idx (fun a _ => hfullV a))).1 r
    · apply Nat.le_antisymm
      · unfold maskCard
        refine countP_le_of_inj_map (List.nodup_finRange _)
          (f := fun u => projDiodeVert Φ (decodeDiodeVert Φ u))
          (fun u₁ u₂ hu₁ hu₂ hfeq => by
            cases hd1 : decodeDiodeVert Φ u₁ <;> simp [liftKeyToDiode, hd1] at hu₁
            cases hd2 : decodeDiodeVert Φ u₂ <;> simp [liftKeyToDiode, hd2] at hu₂
            simp only [hd1, hd2, projDiodeVert] at hfeq; subst hfeq
            simpa [encode_decode_diode] using congrArg (encodeDiodeVert Φ) (hd1.trans hd2.symm))
          (fun u _ hu => by
            cases hd : decodeDiodeVert Φ u <;> simp [liftKeyToDiode, hd] at hu
            exact ⟨List.mem_finRange _, by simp [projDiodeVert, hu]⟩)
      · unfold maskCard
        refine countP_le_of_inj_map (List.nodup_finRange n)
          (f := fun v => encodeDiodeVert Φ (.var v))
          (fun a b _ _ hfab => by
            have hd := congrArg (decodeDiodeVert Φ) hfab
            simp only [decode_encode_diode] at hd; cases hd; rfl)
          (fun v _ hv => ⟨List.mem_finRange _, by simp [liftKeyToDiode, decode_encode_diode, hv]⟩)
  have hbwd : ∀ S : Mask (diodeVertCount Φ), IsTargetSet (diodeGraph Φ) (diodeThresh Φ) S →
      isKeyCNF Φ (projDiodeTarget Φ S) ∧ maskCard (projDiodeTarget Φ S) ≤ maskCard S := fun S hS => by
    refine ⟨?_, maskCard_image_le (fun u => projDiodeVert Φ (decodeDiodeVert Φ u)) S⟩
    let M : Mask n := fcClosure Φ (projDiodeTarget Φ S)
    let X : Mask (diodeVertCount Φ) := fun u => M (projDiodeVert Φ (decodeDiodeVert Φ u))
    have hSsubX : maskSub S X := fun u hu => maskSub_fcIter Φ n (projDiodeTarget Φ S) _
      (List.any_eq_true.mpr ⟨u, List.mem_finRange u, by simp [hu]⟩)
    have hXclosed : IsTSSClosed (diodeGraph Φ) (diodeThresh Φ) X := fun u hcnt => by
      cases hXu : X u with
      | true => rfl
      | false =>
          exfalso; have hMf : M (projDiodeVert Φ (decodeDiodeVert Φ u)) = false := hXu
          have hzero : (∀ w, diodeAdjRaw Φ (decodeDiodeVert Φ u) (decodeDiodeVert Φ w) = true →
              projDiodeVert Φ (decodeDiodeVert Φ w) = projDiodeVert Φ (decodeDiodeVert Φ u)) →
              False := fun hsame => by
            have htpos := h1 u
            have h0 : tssNeighborCount (diodeGraph Φ) X u = 0 := List.countP_eq_zero.mpr fun w _ hw => by
              simp only [diodeGraph, Bool.and_eq_true] at hw
              have hEq : X w = M (projDiodeVert Φ (decodeDiodeVert Φ u)) := by simp only [X, hsame w hw.1]
              rw [hEq, hMf] at hw; cases hw.2
            omega
          cases hd : decodeDiodeVert Φ u with
          | var v =>
              exact hzero (fun w hw => by rw [hd] at hw ⊢; exact (diodeAdjRaw_proj_eq Φ _ _ hw).1 v rfl)
          | headDiode idx r =>
              exact hzero (fun w hw => by rw [hd] at hw ⊢; exact (diodeAdjRaw_proj_eq Φ _ _ hw).2.2 idx r rfl)
          | bodyDiode idx a ha r =>
              cases r with
              | x | y | z =>
                  exact hzero (fun w hw => by
                    rw [hd] at hw ⊢
                    exact (diodeAdjRaw_proj_eq Φ _ _ hw).2.1 idx a ha _ rfl (by intro h; cases h))
              | w =>
                  rw [hd] at hMf; simp only [projDiodeVert] at hMf
                  have ht2 : diodeThresh Φ u = 2 := by simp [diodeThresh, hd]
                  have hle1 : tssNeighborCount (diodeGraph Φ) X u ≤ 1 :=
                    countP_le_one_of_unique (encodeDiodeVert Φ (.hub idx)) (List.nodup_finRange _) fun w _ hw => by
                      simp only [diodeGraph, hd, Bool.and_eq_true] at hw
                      rcases diodeAdjRaw_bodyW_cases Φ idx a ha _ hw.1 with hhub | hproj
                      · exact (encode_decode_diode Φ w).symm.trans (congrArg (encodeDiodeVert Φ) hhub)
                      · have : X w = M a := by simp only [X, hproj]
                        rw [this, hMf] at hw; cases hw.2
                  omega
          | hub idx =>
              rw [hd] at hMf; simp only [projDiodeVert] at hMf
              have htA : diodeThresh Φ u = maskCard (Φ[idx.val]).body := by simp [diodeThresh, hd]
              have hnotSub : ¬ maskSub (Φ[idx.val]).body M := fun hsub => by
                have hm := (evalPureHornCNF_eq_true_iff Φ M).mp (evalPureHornCNF_fcClosure Φ _)
                  Φ[idx.val] (List.getElem_mem idx.isLt) hsub
                rw [hm] at hMf; cases hMf
              rcases exists_mem_not_mem_of_not_maskSub hnotSub with ⟨a₀, ha₀A, ha₀M⟩
              have hbodyOf : ∀ w, (diodeGraph Φ).adj u w = true → X w = true →
                  ∃ (a : Fin n) (ha : (Φ[idx.val]).body a = true),
                    decodeDiodeVert Φ w = .bodyDiode idx a ha .w ∧ M a = true := fun w hadj hXw => by
                simp only [diodeGraph, hd] at hadj
                rcases diodeAdjRaw_hub_cases Φ idx _ hadj with hhead | ⟨a, ha, hw'⟩
                · have : X w = M (Φ[idx.val]).head := by simp only [X, hhead]
                  rw [this, hMf] at hXw; cases hXw
                · exact ⟨a, ha, hw', by simpa [X, hw', projDiodeVert] using hXw⟩
              have hle : tssNeighborCount (diodeGraph Φ) X u ≤
                  maskCard (maskErase (Φ[idx.val]).body a₀) := by
                unfold tssNeighborCount maskCard
                refine countP_le_of_inj_map (List.nodup_finRange _)
                  (f := fun w => projDiodeVert Φ (decodeDiodeVert Φ w))
                  (fun w₁ w₂ hw₁ hw₂ hfeq => by
                    simp only [Bool.and_eq_true] at hw₁ hw₂
                    rcases hbodyOf w₁ hw₁.1 hw₁.2 with ⟨a₁, ha₁, hw₁', _⟩
                    rcases hbodyOf w₂ hw₂.1 hw₂.2 with ⟨a₂, ha₂, hw₂', _⟩
                    simp only [hw₁', hw₂', projDiodeVert] at hfeq; subst hfeq
                    simpa [encode_decode_diode] using
                      congrArg (encodeDiodeVert Φ) (hw₁'.trans hw₂'.symm))
                  (fun w _ hw => by
                    simp only [Bool.and_eq_true] at hw
                    rcases hbodyOf w hw.1 hw.2 with ⟨a, ha, hw', haM⟩
                    have hne : a ≠ a₀ := fun h => by subst h; rw [ha₀M] at haM; cases haM
                    exact ⟨List.mem_finRange _, by simp [hw', projDiodeVert, maskErase, ha, hne]⟩)
              have herase := maskCard_erase_of_true ha₀A; omega
    have hXfull := (isTargetSet_iff_forall_closed (diodeGraph Φ) (diodeThresh Φ) S).mp hS X hXclosed hSsubX
    funext v
    simpa [X, decode_encode_diode, projDiodeVert, M, maskFull] using
      congrFun hXfull (encodeDiodeVert Φ (.var v))
  refine ⟨h1, hfwd, hbwd, fun k => ⟨?_, ?_⟩⟩
  · rintro ⟨K, hK, hle⟩; rcases hfwd K hK with ⟨hts, hcard⟩; exact ⟨liftKeyToDiode Φ K, hts, hcard ▸ hle⟩
  · rintro ⟨S, hS, hle⟩; rcases hbwd S hS with ⟨hK, hcard⟩; exact ⟨projDiodeTarget Φ S, hK, Nat.le_trans hcard hle⟩

/-- Executable polynomial-delay enumerator of all minimal target sets of `(G, t)`. -/
def enumerateMinTargetSets {n : Nat} (G : Graph n) (t : Fin n → Nat) : List (Mask n) :=
  enumerateMinKeys (tssToHornCNF G t)

/-- **Corollary 19 (Bérczi et al. 2022, Polynomial-Delay Minimal Target-Set Enumeration):**
For any graph `G` and constant-bounded threshold function `∀ v, t v ≤ c`,
`enumerateMinTargetSets G t` outputs every minimal target set of `(G, t)` without duplicates and
with explicit polynomial per-output forward-chaining check budget `≤ n · n^c · n`. -/
theorem corollary19_poly_delay_min_tss_enumeration {n : Nat} (G : Graph n) (t : Fin n → Nat)
    {c : Nat} (hc : ∀ v : Fin n, t v ≤ c) :
    (enumerateMinTargetSets G t).Nodup ∧
    (∀ S : Mask n, S ∈ enumerateMinTargetSets G t ↔ IsMinTargetSet G t S) ∧
    enumStepCheckBudget (tssToHornCNF G t) ≤ n * n ^ c * n := by
  have h16 := theorem16_poly_delay_key_enumeration (tssToHornCNF G t)
  have h17 := theorem17_minTSS_to_minKey G t
  refine ⟨h16.1, fun S => (h16.2.1 S).trans (h17.2.1 S).symm, ?_⟩
  exact Nat.mul_le_mul_right n (h17.2.2.2 c hc)

end PNP.Berczi22SubmodularDiodeAndVCTheorem
