/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IndependentSetAndVertexCoverCNFCore
import PNP.RossmanThresholdGraphPatternCore

/-!
# Beame–Impagliazzo–Sabharwal Independent-Set & Clique CNF Core

Formalizes the canonical `k`-Independent-Set and `k`-Clique propositional CNF encodings over
`SimpleGraphSpec n` and `UGraph n`, together with exact graph-complement isomorphism,
vertex-cover duality bridges, and explicit `O(n ^ k)` brute-force `TreeRes` and `DAGRes`
refutation upper bounds whenever `α(G) < k` (or `ω(G) < k`):

1. **`UGraph n` ↔ `SimpleGraphSpec n` Equivalence & Complement Duality (`Section 1`):**
   - Defines `uGraphToSimple`, `simpleToUGraph`, `complGraph`, and `uGraphCompl`, proving exact
     round-trip identities (`uGraphToSimple_simpleToUGraph`, `simpleToUGraph_uGraphToSimple`),
     involution (`complGraph_complGraph`, `uGraphCompl_uGraphCompl`), and exact edge-count
     preservation (`edgeCount_uGraphToSimple`).
   - Defines `IsClique`, `HasClique`, and `cliqueNumber` on `SimpleGraphSpec n`, proving exact
     complement duality (`isClique_iff_isIndSet_compl`, `hasClique_iff_hasIndSet_compl`,
     `indNumber_compl_eq_cliqueNumber`) and exact agreement with `RossmanThresholdGraphPatternCore`
     (`hasClique_uGraphToSimple_iff_kCliqueBool`).

2. **Canonical `k`-Clique & `k`-Independent-Set CNF Encodings (`Section 2`):**
   - Defines `cliqueNonEdgeClauses` and `cliqueCNF G k` over `k * n` variables `x_{i, v}`
     (`i : Fin k`, `v : Fin n`) with block clauses `⋁_{v < n} x_{i, v}`, distinct-slot clauses
     `¬x_{i, v} ∨ ¬x_{j, v}` (`i < j`), and non-edge collision clauses `¬x_{i, u} ∨ ¬x_{j, v}`
     whenever `u ≠ v` and `G.adj u v = false`.
   - Proves exact syntactic complement isomorphism (`cliqueCNF_eq_indSetCNF_compl`,
     `indSetCNF_eq_cliqueCNF_compl`), soundness and completeness (`indSetCNF_sat_iff_hasIndSet`,
     `cliqueCNF_sat_iff_hasClique`, `cliqueCNF_unsat_iff_noClique`), and exact `TreeRes` / `DAGRes`
     size-and-width equivalence between `indSetCNF G k` and `cliqueCNF (complGraph G) k`.

3. **Explicit `O(n ^ k)` Brute-Force `TreeRes` & `DAGRes` Upper Bounds (`Section 3`):**
   - Constructs an explicit recursive `TreeResProof (indSetCNF G k)` whenever `¬ HasIndSet G k`
     (`indSetCNF_bruteForce_treeRes_ub`), achieving leaf count `≤ (n + 1) ^ k`, node count
     `≤ 2 * (n + 1) ^ k`, and width `≤ n + k`, plus the matching `DAGResProof` upper bound
     (`indSetCNF_bruteForce_dagRes_ub`) and `cliqueCNF` complement counterparts
     (`cliqueCNF_bruteForce_treeRes_ub`, `cliqueCNF_bruteForce_dagRes_ub`).

## References

- Paul Beame, Russell Impagliazzo, and Ashish Sabharwal (2007), *"The Resolution Complexity of
  Independent Sets and Vertex Covers in Random Graphs"*, *Computational Complexity*
  16(3):245–297 (`doi:10.1007/s00037-007-0230-0`; conf. *CCC 2001*,
  `doi:10.1109/ccc.2001.933872`).
- Eli Ben-Sasson and Avi Wigderson (2001), *"Short proofs are narrow — resolution made simple"*,
  *J. ACM* 48(2):149–169 (`doi:10.1145/375827.375835`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BISIndependentSetCNFCore

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.RossmanThresholdGraphPatternCore

/-! ## Section 1: `UGraph n` ↔ `SimpleGraphSpec n`, Complement, & Clique Duality -/

/-- Convert an undirected edge-indicator graph `G : UGraph n` to a `SimpleGraphSpec n`. -/
def uGraphToSimple {n : Nat} (G : UGraph n) : SimpleGraphSpec n where
  adj u v := if h : u = v then false else G (mkUndirEdge u v h)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := fun heq => h heq.symm
      simp only [h, h', ↓reduceDIte]
      rw [mkUndirEdge_symm u v h]
  irrefl u := by simp

/-- Convert a `SimpleGraphSpec n` to an undirected edge-indicator graph `UGraph n`. -/
def simpleToUGraph {n : Nat} (G : SimpleGraphSpec n) : UGraph n :=
  fun e => G.adj e.val.1 e.val.2

/-- Adjacency characterization of `uGraphToSimple G`. -/
theorem uGraphToSimple_adj_iff {n : Nat} (G : UGraph n) {u v : Fin n} (h : u ≠ v) :
    (uGraphToSimple G).adj u v = G (mkUndirEdge u v h) := by
  simp [uGraphToSimple, h]

/-- Round-trip identity `simpleToUGraph (uGraphToSimple G) = G`. -/
@[simp] theorem simpleToUGraph_uGraphToSimple {n : Nat} (G : UGraph n) :
    simpleToUGraph (uGraphToSimple G) = G := by
  funext e
  have hne : e.val.1 ≠ e.val.2 := Fin.ne_of_lt e.property
  dsimp only [simpleToUGraph, uGraphToSimple]
  simp only [hne, ↓reduceDIte]
  congr 1
  apply Subtype.ext
  simp [mkUndirEdge, e.property]

/-- Round-trip identity `uGraphToSimple (simpleToUGraph G) = G`. -/
@[simp] theorem uGraphToSimple_simpleToUGraph {n : Nat} (G : SimpleGraphSpec n) :
    uGraphToSimple (simpleToUGraph G) = G := by
  cases G with
  | mk adj symm irrefl =>
      have hadj : (uGraphToSimple (simpleToUGraph ⟨adj, symm, irrefl⟩)).adj = adj := by
        funext u v
        by_cases h : u = v
        · subst h; simp [uGraphToSimple, irrefl]
        · simp only [uGraphToSimple, h, ↓reduceDIte, simpleToUGraph, mkUndirEdge]
          split_ifs with hlt
          · rfl
          · exact symm v u
      cases h1 : uGraphToSimple (simpleToUGraph ⟨adj, symm, irrefl⟩)
      rw [h1] at hadj
      dsimp at hadj
      subst hadj
      rfl

/-- Exact edge-count agreement between `uGraphToSimple G` and `graphEdges G`. -/
theorem edgeCount_uGraphToSimple {n : Nat} (G : UGraph n) :
    edgeCount (uGraphToSimple G) = (graphEdges G).card := by
  classical
  have hnodup := nodup_orderedEdges (uGraphToSimple G)
  have hlen : (orderedEdges (uGraphToSimple G)).length =
      (orderedEdges (uGraphToSimple G)).toFinset.card :=
    (List.toFinset_card_of_nodup hnodup).symm
  unfold edgeCount
  rw [hlen]
  refine Finset.card_bij
    (fun p hp =>
      ⟨p, by
        have hm := (mem_orderedEdges_iff (uGraphToSimple G) p.1 p.2).mp
          (List.mem_toFinset.mp hp)
        exact hm.1⟩)
    ?_ ?_ ?_
  · intro p hp
    have hm := (mem_orderedEdges_iff (uGraphToSimple G) p.1 p.2).mp (List.mem_toFinset.mp hp)
    have hne : p.1 ≠ p.2 := Fin.ne_of_lt hm.1
    have hadj : G (mkUndirEdge p.1 p.2 hne) = true := by
      rw [← uGraphToSimple_adj_iff G hne]; exact hm.2
    have hmk : mkUndirEdge p.1 p.2 hne = ⟨p, hm.1⟩ := by
      apply Subtype.ext
      have hlt : p.1 < p.2 := hm.1
      simp [mkUndirEdge, hlt]
    rw [hmk] at hadj
    simpa [graphEdges] using hadj
  · intro p₁ _ p₂ _ h
    exact congrArg Subtype.val h
  · intro e he
    have hGe : G e = true := by simpa [graphEdges] using he
    have hne : e.val.1 ≠ e.val.2 := Fin.ne_of_lt e.property
    have hmk : mkUndirEdge e.val.1 e.val.2 hne = e := by
      apply Subtype.ext; simp [mkUndirEdge, e.property]
    refine ⟨e.val, List.mem_toFinset.mpr ?_, Subtype.ext rfl⟩
    rw [mem_orderedEdges_iff]
    refine ⟨e.property, ?_⟩
    rw [uGraphToSimple_adj_iff G hne, hmk]
    exact hGe

/-- Complement graph `Gᶜ` of a `SimpleGraphSpec n`: distinct vertices are adjacent in `complGraph G`
iff they are non-adjacent in `G`. -/
def complGraph {n : Nat} (G : SimpleGraphSpec n) : SimpleGraphSpec n where
  adj u v := decide (u ≠ v) && !(G.adj u v)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := fun heq => h heq.symm
      simp [h, h', G.symm u v]
  irrefl u := by simp

/-- Complement of an undirected edge-indicator graph `G : UGraph n`. -/
def uGraphCompl {n : Nat} (G : UGraph n) : UGraph n :=
  fun e => !(G e)

/-- Adjacency characterization of `complGraph G`. -/
theorem complGraph_adj {n : Nat} (G : SimpleGraphSpec n) (u v : Fin n) :
    (complGraph G).adj u v = (decide (u ≠ v) && !(G.adj u v)) := rfl

/-- Graph complement is an involution on `SimpleGraphSpec n`. -/
@[simp] theorem complGraph_complGraph {n : Nat} (G : SimpleGraphSpec n) :
    complGraph (complGraph G) = G := by
  cases G with
  | mk adj symm irrefl =>
      have hadj : (complGraph (complGraph ⟨adj, symm, irrefl⟩)).adj = adj := by
        funext u v
        by_cases h : u = v
        · subst h; simp [complGraph, irrefl]
        · simp [complGraph, h]
      cases h1 : complGraph (complGraph ⟨adj, symm, irrefl⟩)
      rw [h1] at hadj
      dsimp at hadj
      subst hadj
      rfl

/-- Graph complement is an involution on `UGraph n`. -/
@[simp] theorem uGraphCompl_uGraphCompl {n : Nat} (G : UGraph n) :
    uGraphCompl (uGraphCompl G) = G := by
  funext e
  simp [uGraphCompl]

/-- `uGraphToSimple` commutes with graph complementation. -/
theorem uGraphToSimple_compl {n : Nat} (G : UGraph n) :
    uGraphToSimple (uGraphCompl G) = complGraph (uGraphToSimple G) := by
  have hadj : (uGraphToSimple (uGraphCompl G)).adj = (complGraph (uGraphToSimple G)).adj := by
    funext u v
    by_cases h : u = v
    · subst h; simp [uGraphToSimple, complGraph]
    · simp [uGraphToSimple, uGraphCompl, complGraph, h]
  cases h1 : uGraphToSimple (uGraphCompl G)
  cases h2 : complGraph (uGraphToSimple G)
  rw [h1, h2] at hadj
  dsimp at hadj
  subst hadj
  rfl

/-- A vertex subset `S : Finset (Fin n)` is a clique in `G` when every pair of distinct vertices in
`S` is adjacent in `G`. -/
def IsClique {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.adj u v = true

/-- Decidability of `IsClique G S`. -/
instance instDecidableIsClique {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) :
    Decidable (IsClique G S) := by
  unfold IsClique
  infer_instance

/-- Existence of a `k`-element clique in `G`. -/
def HasClique {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ IsClique G S

/-- Clique number `ω(G)` defined as the maximum cardinality of a clique in `G`. -/
def cliqueNumber {n : Nat} (G : SimpleGraphSpec n) : Nat :=
  indNumber (complGraph G)

/-- Exact complement duality for cliques vs. independent sets on subsets. -/
theorem isClique_iff_isIndSet_compl {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) :
    IsClique G S ↔ IsIndSet (complGraph G) S := by
  constructor
  · intro hC u hu v hv
    by_cases h : u = v
    · subst h; simp [complGraph]
    · simp [complGraph, h, hC u hu v hv h]
  · intro hI u hu v hv hne
    have h0 := hI u hu v hv
    simp [complGraph, hne] at h0
    exact h0

/-- Exact complement duality for independent sets vs. cliques on subsets. -/
theorem isIndSet_iff_isClique_compl {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) :
    IsIndSet G S ↔ IsClique (complGraph G) S := by
  rw [isClique_iff_isIndSet_compl, complGraph_complGraph]

/-- Exact complement duality for `HasClique G k` vs. `HasIndSet (complGraph G) k`. -/
theorem hasClique_iff_hasIndSet_compl {n k : Nat} (G : SimpleGraphSpec n) :
    HasClique G k ↔ HasIndSet (complGraph G) k := by
  constructor
  · rintro ⟨S, hcard, hC⟩
    exact ⟨S, hcard, (isClique_iff_isIndSet_compl G S).mp hC⟩
  · rintro ⟨S, hcard, hI⟩
    exact ⟨S, hcard, (isClique_iff_isIndSet_compl G S).mpr hI⟩

/-- Exact complement duality for `HasIndSet G k` vs. `HasClique (complGraph G) k`. -/
theorem hasIndSet_iff_hasClique_compl {n k : Nat} (G : SimpleGraphSpec n) :
    HasIndSet G k ↔ HasClique (complGraph G) k := by
  rw [hasClique_iff_hasIndSet_compl, complGraph_complGraph]

/-- Exact clique-number vs. complement independence-number identity `ω(G) = α(Gᶜ)`. -/
theorem indNumber_compl_eq_cliqueNumber {n : Nat} (G : SimpleGraphSpec n) :
    indNumber (complGraph G) = cliqueNumber G := rfl

/-- `HasClique G k` holds iff `k ≤ cliqueNumber G`. -/
theorem hasClique_iff_le_cliqueNumber {n k : Nat} (G : SimpleGraphSpec n) :
    HasClique G k ↔ k ≤ cliqueNumber G := by
  rw [hasClique_iff_hasIndSet_compl, cliqueNumber, hasIndSet_iff_le_indNumber]

/-- Exact bridge between `HasClique (uGraphToSimple G) k` and `kCliqueBool n k G = true` from
`RossmanThresholdGraphPatternCore`. -/
theorem hasClique_uGraphToSimple_iff_kCliqueBool {n k : Nat} (G : UGraph n) :
    HasClique (uGraphToSimple G) k ↔ kCliqueBool n k G = true := by
  simp only [kCliqueBool, decide_eq_true_eq, HasClique, IsClique]
  constructor
  · rintro ⟨S, hcard, hC⟩
    refine ⟨S, hcard, ?_⟩
    intro e he
    have he' := Finset.mem_filter.mp he
    have hu : e.val.1 ∈ S := he'.2.1
    have hv : e.val.2 ∈ S := he'.2.2
    have hne : e.val.1 ≠ e.val.2 := Fin.ne_of_lt e.property
    have hadj := hC e.val.1 hu e.val.2 hv hne
    rw [uGraphToSimple_adj_iff G hne] at hadj
    have hmk : mkUndirEdge e.val.1 e.val.2 hne = e := by
      apply Subtype.ext; simp [mkUndirEdge, e.property]
    rwa [hmk] at hadj
  · rintro ⟨S, hcard, hE⟩
    refine ⟨S, hcard, ?_⟩
    intro u hu v hv hne
    rw [uGraphToSimple_adj_iff G hne]
    refine hE (mkUndirEdge u v hne) ?_
    simp only [cliqueEdges, Finset.mem_filter, Finset.mem_univ, true_and, mkUndirEdge]
    split_ifs <;> exact ⟨‹_›, ‹_›⟩

/-! ## Section 2: Canonical `k`-Clique & `k`-Independent-Set CNF Encodings -/

/-- All non-edge and distinct-slot collision clauses `¬x_{i, u} ∨ ¬x_{j, v}` (`i < j`) for the
canonical `k`-clique CNF over `G`. -/
def cliqueConflictClauses {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : CNF (k * n) :=
  (List.finRange k).flatMap fun i =>
    ((List.finRange k).filter fun j => decide (i.val < j.val)).flatMap fun j =>
      (List.finRange n).flatMap fun u =>
        ((List.finRange n).filter fun v => decide (u = v) || !(G.adj u v)).map fun v =>
          indConflictClause n i j u v

/-- Canonical `k`-Clique CNF encoding `cliqueCNF G k` over `k * n` variables `x_{i, v}`:
block clauses `⋁_{v < n} x_{i, v}` plus distinct-slot and non-edge collision clauses
`¬x_{i, u} ∨ ¬x_{j, v}` (`i < j`, `u = v ∨ G.adj u v = false`). -/
def cliqueCNF {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : CNF (k * n) :=
  indSetTotalityClauses n k ++ cliqueConflictClauses G k

/-- Functional `k`-Clique CNF encoding `cliqueFuncCNF G k` adding at-most-one-vertex-per-slot
clauses `¬x_{i, u} ∨ ¬x_{i, v}` (`u < v`). -/
def cliqueFuncCNF {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : CNF (k * n) :=
  cliqueCNF G k ++ indSetAtMostOneClauses n k

/-- Exact syntactic complement isomorphism: `cliqueCNF G k` is clause-for-clause identical to
`indSetCNF (complGraph G) k`. -/
theorem cliqueCNF_eq_indSetCNF_compl {n : Nat} (G : SimpleGraphSpec n) (k : Nat) :
    cliqueCNF G k = indSetCNF (complGraph G) k := by
  unfold cliqueCNF indSetCNF cliqueConflictClauses indSetConflictClauses
  congr 1
  congr 1; funext i
  congr 1; funext j
  congr 1; funext u
  congr 1
  refine List.filter_congr fun v _ => ?_
  by_cases huv : u = v
  · subst huv; simp [complGraph]
  · simp [complGraph, huv]

/-- Exact syntactic complement isomorphism in the reverse direction:
`indSetCNF G k = cliqueCNF (complGraph G) k`. -/
theorem indSetCNF_eq_cliqueCNF_compl {n : Nat} (G : SimpleGraphSpec n) (k : Nat) :
    indSetCNF G k = cliqueCNF (complGraph G) k := by
  rw [cliqueCNF_eq_indSetCNF_compl, complGraph_complGraph]

/-- Exact syntactic complement isomorphism for the functional CNF variants. -/
theorem cliqueFuncCNF_eq_indSetFuncCNF_compl {n : Nat} (G : SimpleGraphSpec n) (k : Nat) :
    cliqueFuncCNF G k = indSetFuncCNF (complGraph G) k := by
  unfold cliqueFuncCNF indSetFuncCNF
  rw [cliqueCNF_eq_indSetCNF_compl]

/-- Exact soundness and completeness for `indSetCNF G k`. -/
theorem indSetCNF_sat_iff_hasIndSet {n k : Nat} (G : SimpleGraphSpec n) :
    (∃ a : Assignment (k * n), (indSetCNF G k).eval a = true) ↔ HasIndSet G k :=
  indSetCNF_sat_iff_exists_indSet G

/-- Exact soundness and completeness for `cliqueCNF G k`. -/
theorem cliqueCNF_sat_iff_hasClique {n k : Nat} (G : SimpleGraphSpec n) :
    (∃ a : Assignment (k * n), (cliqueCNF G k).eval a = true) ↔ HasClique G k := by
  rw [cliqueCNF_eq_indSetCNF_compl, indSetCNF_sat_iff_exists_indSet, hasClique_iff_hasIndSet_compl]

/-- Unsatisfiability characterization of `cliqueCNF G k`: unsatisfiable iff `G` has no
`k`-clique (`ω(G) < k`). -/
theorem cliqueCNF_unsat_iff_noClique {n k : Nat} (G : SimpleGraphSpec n) :
    CNF.Unsatisfiable (cliqueCNF G k) ↔ ¬ HasClique G k := by
  rw [cliqueCNF_eq_indSetCNF_compl, indSetCNF_unsat_iff_alpha_lt_k,
    indNumber_lt_iff_not_hasIndSet, hasClique_iff_hasIndSet_compl]

/-- Unsatisfiability characterization of `indSetCNF G k`: unsatisfiable iff `G` has no
`k`-independent set (`α(G) < k`). -/
theorem indSetCNF_unsat_iff_noIndSet {n k : Nat} (G : SimpleGraphSpec n) :
    CNF.Unsatisfiable (indSetCNF G k) ↔ ¬ HasIndSet G k := by
  rw [indSetCNF_unsat_iff_alpha_lt_k, indNumber_lt_iff_not_hasIndSet]

/-- Exact `TreeResProof` equivalence between `indSetCNF G k` and `cliqueCNF (complGraph G) k`
preserving leaves, size, and width. -/
def treeRes_indSet_to_clique_compl {n k : Nat} {G : SimpleGraphSpec n}
    (t : TreeResProof (indSetCNF G k)) : TreeResProof (cliqueCNF (complGraph G) k) where
  tree := t.tree
  valid := indSetCNF_eq_cliqueCNF_compl G k ▸ t.valid
  root_nil := t.root_nil

/-- Exact reverse `TreeResProof` equivalence from `cliqueCNF (complGraph G) k` to `indSetCNF G k`. -/
def treeRes_clique_compl_to_indSet {n k : Nat} {G : SimpleGraphSpec n}
    (t : TreeResProof (cliqueCNF (complGraph G) k)) : TreeResProof (indSetCNF G k) where
  tree := t.tree
  valid := (indSetCNF_eq_cliqueCNF_compl G k).symm ▸ t.valid
  root_nil := t.root_nil

/-- Exact `DAGResProof` equivalence between `indSetCNF G k` and `cliqueCNF (complGraph G) k`
preserving size and width. -/
def dagRes_indSet_to_clique_compl {n k : Nat} {G : SimpleGraphSpec n}
    (π : DAGResProof (indSetCNF G k)) : DAGResProof (cliqueCNF (complGraph G) k) where
  steps := π.steps
  valid := indSetCNF_eq_cliqueCNF_compl G k ▸ π.valid
  nonempty := π.nonempty
  last_nil := π.last_nil

/-- Exact reverse `DAGResProof` equivalence from `cliqueCNF (complGraph G) k` to `indSetCNF G k`. -/
def dagRes_clique_compl_to_indSet {n k : Nat} {G : SimpleGraphSpec n}
    (π : DAGResProof (cliqueCNF (complGraph G) k)) : DAGResProof (indSetCNF G k) where
  steps := π.steps
  valid := (indSetCNF_eq_cliqueCNF_compl G k).symm ▸ π.valid
  nonempty := π.nonempty
  last_nil := π.last_nil

/-- `treeRes_indSet_to_clique_compl` preserves leaves, size, and width verbatim. -/
theorem treeRes_indSet_to_clique_compl_bounds {n k : Nat} {G : SimpleGraphSpec n}
    (t : TreeResProof (indSetCNF G k)) :
    (treeRes_indSet_to_clique_compl t).tree.leaves = t.tree.leaves ∧
    (treeRes_indSet_to_clique_compl t).tree.size = t.tree.size ∧
    treeResWidth (treeRes_indSet_to_clique_compl t).tree = treeResWidth t.tree :=
  ⟨rfl, rfl, rfl⟩

/-- `dagRes_indSet_to_clique_compl` preserves size and width verbatim. -/
theorem dagRes_indSet_to_clique_compl_bounds {n k : Nat} {G : SimpleGraphSpec n}
    (π : DAGResProof (indSetCNF G k)) :
    (dagRes_indSet_to_clique_compl π).size = π.size ∧
    (dagRes_indSet_to_clique_compl π).width = π.width :=
  ⟨rfl, rfl⟩

/-- Exact `TreeResProof` equivalence between `cliqueCNF G k` and `indSetCNF (complGraph G) k`. -/
def treeRes_clique_to_indSet_compl {n k : Nat} {G : SimpleGraphSpec n}
    (t : TreeResProof (cliqueCNF G k)) : TreeResProof (indSetCNF (complGraph G) k) where
  tree := t.tree
  valid := cliqueCNF_eq_indSetCNF_compl G k ▸ t.valid
  root_nil := t.root_nil

/-- Exact `DAGResProof` equivalence between `cliqueCNF G k` and `indSetCNF (complGraph G) k`. -/
def dagRes_clique_to_indSet_compl {n k : Nat} {G : SimpleGraphSpec n}
    (π : DAGResProof (cliqueCNF G k)) : DAGResProof (indSetCNF (complGraph G) k) where
  steps := π.steps
  valid := cliqueCNF_eq_indSetCNF_compl G k ▸ π.valid
  nonempty := π.nonempty
  last_nil := π.last_nil

/-- `treeRes_clique_to_indSet_compl` preserves leaves, size, and width verbatim. -/
theorem treeRes_clique_to_indSet_compl_bounds {n k : Nat} {G : SimpleGraphSpec n}
    (t : TreeResProof (cliqueCNF G k)) :
    (treeRes_clique_to_indSet_compl t).tree.leaves = t.tree.leaves ∧
    (treeRes_clique_to_indSet_compl t).tree.size = t.tree.size ∧
    treeResWidth (treeRes_clique_to_indSet_compl t).tree = treeResWidth t.tree :=
  ⟨rfl, rfl, rfl⟩

/-- `dagRes_clique_to_indSet_compl` preserves size and width verbatim. -/
theorem dagRes_clique_to_indSet_compl_bounds {n k : Nat} {G : SimpleGraphSpec n}
    (π : DAGResProof (cliqueCNF G k)) :
    (dagRes_clique_to_indSet_compl π).size = π.size ∧
    (dagRes_clique_to_indSet_compl π).width = π.width :=
  ⟨rfl, rfl⟩

/-! ## Section 3: Explicit `O(n ^ k)` Brute-Force `TreeRes` & `DAGRes` Upper Bounds -/

/-- Negative prefix clause `[¬x_{0, pref 0}, ..., ¬x_{d-1, pref (d-1)}]` recording the vertices
assigned to slots `0, ..., d - 1`. -/
private def negPrefix {n k : Nat} (d : Nat) (hd : d ≤ k) (pref : Fin d → Fin n) :
    Clause (k * n) :=
  (List.finRange d).map fun j => ⟨indVar n ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩ (pref j), false⟩

/-- Length of `negPrefix` equals `d`. -/
private theorem negPrefix_length {n k : Nat} (d : Nat) (hd : d ≤ k) (pref : Fin d → Fin n) :
    (negPrefix d hd pref).length = d := by
  simp [negPrefix]

/-- Width of `negPrefix` is at most `d`. -/
private theorem clauseWidth_negPrefix_le {n k : Nat} (d : Nat) (hd : d ≤ k) (pref : Fin d → Fin n) :
    clauseWidth (negPrefix d hd pref) ≤ d := by
  calc clauseWidth (negPrefix d hd pref)
      ≤ (negPrefix d hd pref).length := length_dedupLits_le _
    _ = d := negPrefix_length d hd pref

/-- Extend a length-`d` vertex prefix by one additional vertex `v` at slot `d`. -/
private def extendPrefix {n : Nat} (d : Nat) (pref : Fin d → Fin n) (v : Fin n) :
    Fin (d + 1) → Fin n :=
  fun j => if h : j.val < d then pref ⟨j.val, h⟩ else v

/-- Valid partial independent-set prefix invariant on slots `0, ..., d - 1`. -/
private def ValidPrefix {n : Nat} (G : SimpleGraphSpec n) (d : Nat) (pref : Fin d → Fin n) : Prop :=
  ∀ i j : Fin d, i ≠ j → pref i ≠ pref j ∧ G.adj (pref i) (pref j) = false

/-- Subclause-preserving resolution chain over positive literals `vs`:
given `tBase` whose root clause is contained in `(vs.map (+x_{slot, ·})) ++ ctx`, and for each
`v ∈ vs` a tree `tc` deriving a subclause of `¬x_{slot, v} :: ctx` with at most `B` leaves and
width `≤ W`, produces a valid `TreeResTree` deriving a subclause of `ctx` with at most
`tBase.leaves + vs.length * B` leaves and width `≤ W`. -/
private theorem resolvePosListSub {n k : Nat} {G : SimpleGraphSpec n}
    (ctx : Clause (k * n)) (slot : Fin k) (B W : Nat) :
    ∀ (vs : List (Fin n)) (tBase : TreeResTree (k * n)),
      vs.length + ctx.length ≤ W →
      tBase.isValid (indSetCNF G k) = true →
      (∀ lt ∈ tBase.rootClause,
        (∃ v ∈ vs, lt = ⟨indVar n slot v, true⟩) ∨ lt ∈ ctx) →
      treeResWidth tBase ≤ W →
      (∀ v ∈ vs, ∃ tc : TreeResTree (k * n),
        tc.isValid (indSetCNF G k) = true ∧
        (∀ lt ∈ tc.rootClause, lt = ⟨indVar n slot v, false⟩ ∨ lt ∈ ctx) ∧
        tc.leaves ≤ B ∧
        treeResWidth tc ≤ W) →
      ∃ tOut : TreeResTree (k * n),
        tOut.isValid (indSetCNF G k) = true ∧
        (∀ lt ∈ tOut.rootClause, lt ∈ ctx) ∧
        tOut.leaves ≤ tBase.leaves + vs.length * B ∧
        treeResWidth tOut ≤ W := by
  intro vs
  induction vs with
  | nil =>
      intro tBase _ hBv hBsub hBw _
      refine ⟨tBase, hBv, ?_, by simp, hBw⟩
      intro lt hlt
      rcases hBsub lt hlt with ⟨v, hv, _⟩ | hctx
      · cases hv
      · exact hctx
  | cons v vs' ih =>
      intro tBase hlenW hBv hBsub hBw hKids
      have hlenW' : vs'.length + ctx.length ≤ W := by
        simp only [List.length_cons] at hlenW; omega
      have hKids' : ∀ u ∈ vs', ∃ tc : TreeResTree (k * n),
          tc.isValid (indSetCNF G k) = true ∧
          (∀ lt ∈ tc.rootClause, lt = ⟨indVar n slot u, false⟩ ∨ lt ∈ ctx) ∧
          tc.leaves ≤ B ∧ treeResWidth tc ≤ W :=
        fun u hu => hKids u (List.mem_cons_of_mem v hu)
      by_cases hvPos : (⟨indVar n slot v, true⟩ : Lit (k * n)) ∈ tBase.rootClause
      · obtain ⟨tc, hcv, hcsub, hcleaves, hcw⟩ := hKids v List.mem_cons_self
        by_cases hvNeg : (⟨indVar n slot v, false⟩ : Lit (k * n)) ∈ tc.rootClause
        · let cRes : Clause (k * n) :=
            (tBase.rootClause.filter fun lt => decide (lt ≠ ⟨indVar n slot v, true⟩)) ++
            (tc.rootClause.filter fun lt => decide (lt ≠ ⟨indVar n slot v, false⟩))
          let cClean : Clause (k * n) := dedupLits cRes
          let tMid : TreeResTree (k * n) := .resolve (indVar n slot v) cClean tBase tc
          have hmemClean : ∀ lt, lt ∈ cClean ↔ lt ∈ cRes := fun lt => mem_dedupLits
          have hMidSub : ∀ lt ∈ cClean,
              (∃ u ∈ vs', lt = ⟨indVar n slot u, true⟩) ∨ lt ∈ ctx := by
            intro lt hlt
            rw [hmemClean] at hlt
            rcases List.mem_append.mp hlt with h1 | h2
            · have h1' := List.mem_filter.mp h1
              have hne : lt ≠ ⟨indVar n slot v, true⟩ := of_decide_eq_true h1'.2
              rcases hBsub lt h1'.1 with ⟨u, hu, rfl⟩ | hctx
              · rcases List.mem_cons.mp hu with rfl | hu'
                · exact False.elim (hne rfl)
                · exact Or.inl ⟨u, hu', rfl⟩
              · exact Or.inr hctx
            · have h2' := List.mem_filter.mp h2
              have hne : lt ≠ ⟨indVar n slot v, false⟩ := of_decide_eq_true h2'.2
              rcases hcsub lt h2'.1 with heq | hctx
              · exact False.elim (hne heq)
              · exact Or.inr hctx
          have hMidValid : tMid.isValid (indSetCNF G k) = true := by
            simp only [tMid, TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, Bool.or_eq_true]
            refine ⟨⟨⟨⟨⟨hBv, hcv⟩, hvPos⟩, hvNeg⟩, ?_⟩, ?_⟩
            · intro lt hlt
              by_cases heq : lt = ⟨indVar n slot v, true⟩
              · exact Or.inl heq
              · refine Or.inr ((hmemClean lt).mpr (List.mem_append_left _ ?_))
                exact List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩
            · intro lt hlt
              by_cases heq : lt = ⟨indVar n slot v, false⟩
              · exact Or.inl heq
              · refine Or.inr ((hmemClean lt).mpr (List.mem_append_right _ ?_))
                exact List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩
          have hcCleanW : clauseWidth cClean ≤ W := by
            classical
            let target : Clause (k * n) :=
              (vs'.map fun u => (⟨indVar n slot u, true⟩ : Lit (k * n))) ++ ctx
            have hsub2 : (dedupLits cClean).toFinset ⊆ target.toFinset := by
              intro lt hlt
              rw [List.mem_toFinset] at hlt ⊢
              rcases hMidSub lt (mem_dedupLits.mp hlt) with ⟨u, hu, rfl⟩ | hctx
              · exact List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
              · exact List.mem_append_right _ hctx
            have hcard : (dedupLits cClean).length ≤ target.length := by
              calc (dedupLits cClean).length
                  = (dedupLits cClean).toFinset.card :=
                    (List.toFinset_card_of_nodup (nodup_dedupLits cClean)).symm
                _ ≤ target.toFinset.card := Finset.card_le_card hsub2
                _ ≤ target.length := List.toFinset_card_le target
            have htlen : target.length = vs'.length + ctx.length := by simp [target]
            exact le_trans hcard (htlen ▸ hlenW')
          have hMidW : treeResWidth tMid ≤ W := by
            simp only [tMid, treeResWidth]
            exact max_le hcCleanW (max_le hBw hcw)
          obtain ⟨tOut, hOv, hOsub, hOleaves, hOw⟩ :=
            ih tMid hlenW' hMidValid hMidSub hMidW hKids'
          refine ⟨tOut, hOv, hOsub, ?_, hOw⟩
          have hMleaves : tMid.leaves = tBase.leaves + tc.leaves := rfl
          simp only [List.length_cons]
          nlinarith
        · refine ⟨tc, hcv, ?_, ?_, hcw⟩
          · intro lt hlt
            rcases hcsub lt hlt with rfl | hctx
            · exact False.elim (hvNeg hlt)
            · exact hctx
          · have hB1 : 1 ≤ tBase.leaves := tBase.one_le_leaves
            simp only [List.length_cons]
            nlinarith
      · have hBsub' : ∀ lt ∈ tBase.rootClause,
            (∃ u ∈ vs', lt = ⟨indVar n slot u, true⟩) ∨ lt ∈ ctx := by
          intro lt hlt
          rcases hBsub lt hlt with ⟨u, hu, rfl⟩ | hctx
          · rcases List.mem_cons.mp hu with rfl | hu'
            · exact False.elim (hvPos hlt)
            · exact Or.inl ⟨u, hu', rfl⟩
          · exact Or.inr hctx
        obtain ⟨tOut, hOv, hOsub, hOleaves, hOw⟩ := ih tBase hlenW' hBv hBsub' hBw hKids'
        refine ⟨tOut, hOv, hOsub, ?_, hOw⟩
        simp only [List.length_cons]
        nlinarith

/-- Recursive brute-force `TreeRes` construction on remaining slots `rem = k - d`:
for any valid independent-set prefix `pref : Fin d → Fin n`, derives a subclause of
`negPrefix d hd pref` from `indSetCNF G k` with at most `(n + 1) ^ rem` leaves and width
`≤ n + k`. -/
private theorem buildBruteForceTree {n k : Nat} (G : SimpleGraphSpec n)
    (hno : ¬ HasIndSet G k) :
    ∀ (rem d : Nat) (hdk : d + rem = k) (pref : Fin d → Fin n),
      ValidPrefix G d pref →
      ∃ t : TreeResTree (k * n),
        t.isValid (indSetCNF G k) = true ∧
        (∀ lt ∈ t.rootClause, lt ∈ negPrefix d (by omega) pref) ∧
        t.leaves ≤ (n + 1) ^ rem ∧
        treeResWidth t ≤ n + k := by
  intro rem
  induction rem with
  | zero =>
      intro d hdk pref hpref
      exfalso
      apply hno
      rw [hasIndSet_iff_hasInjIndSet]
      have hd : d = k := by omega
      subst hd
      refine ⟨pref, ?_, ?_⟩
      · intro i j hij
        by_contra hne
        exact (hpref i j hne).1 hij
      · intro i j hne
        exact (hpref i j hne).2
  | succ rem' ih =>
      intro d hdk pref hpref
      have hd_lt : d < k := by omega
      let slot : Fin k := ⟨d, hd_lt⟩
      let ctx : Clause (k * n) := negPrefix d (by omega) pref
      have hKids : ∀ v ∈ List.finRange n, ∃ tc : TreeResTree (k * n),
          tc.isValid (indSetCNF G k) = true ∧
          (∀ lt ∈ tc.rootClause, lt = ⟨indVar n slot v, false⟩ ∨ lt ∈ ctx) ∧
          tc.leaves ≤ (n + 1) ^ rem' ∧
          treeResWidth tc ≤ n + k := by
        intro v _
        by_cases hconf : ∃ j : Fin d, pref j = v ∨ G.adj (pref j) v = true
        · obtain ⟨j, hj⟩ := hconf
          let jK : Fin k := ⟨j.val, by omega⟩
          have hjlt : jK.val < slot.val := j.isLt
          let cConf : Clause (k * n) := indConflictClause n jK slot (pref j) v
          have hmem : cConf ∈ indSetCNF G k := indConflictClause_mem_indSetCNF G hjlt hj
          have hpow1 : 1 ≤ (n + 1) ^ rem' := Nat.one_le_pow rem' (n + 1) (by omega)
          have hcw : clauseWidth cConf ≤ n + k := by
            have h2 : clauseWidth cConf ≤ 2 := by
              calc clauseWidth cConf ≤ cConf.length := length_dedupLits_le _
                _ = 2 := rfl
            have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 v)
            omega
          refine ⟨.leaf cConf, decide_eq_true hmem, ?_, hpow1, hcw⟩
          intro lt hlt
          simp only [TreeResTree.rootClause, cConf, indConflictClause, List.mem_cons,
            List.not_mem_nil, or_false] at hlt
          rcases hlt with rfl | rfl
          · exact Or.inr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
          · exact Or.inl rfl
        · push Not at hconf
          let pref' : Fin (d + 1) → Fin n := extendPrefix d pref v
          have hpref' : ValidPrefix G (d + 1) pref' := by
            intro i j hij
            by_cases hi : i.val < d <;> by_cases hj : j.val < d
            · have hne' : (⟨i.val, hi⟩ : Fin d) ≠ ⟨j.val, hj⟩ := by
                intro h
                apply hij
                exact Fin.ext (congrArg (Fin.val : Fin d → Nat) h)
              simpa [pref', extendPrefix, hi, hj] using hpref ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne'
            · simp only [pref', extendPrefix, hi, hj, ↓reduceDIte]
              have hc := hconf ⟨i.val, hi⟩
              exact ⟨hc.1, Bool.eq_false_iff.mpr hc.2⟩
            · simp only [pref', extendPrefix, hi, hj, ↓reduceDIte]
              have hc := hconf ⟨j.val, hj⟩
              exact ⟨hc.1.symm, by rw [G.symm]; exact Bool.eq_false_iff.mpr hc.2⟩
            · exfalso
              apply hij
              exact Fin.ext (by omega)
          obtain ⟨tc, hcv, hcsub, hcleaves, hcw⟩ := ih (d + 1) (by omega) pref' hpref'
          refine ⟨tc, hcv, ?_, hcleaves, hcw⟩
          intro lt hlt
          have hm := hcsub lt hlt
          rcases List.mem_map.mp hm with ⟨j, _, rfl⟩
          by_cases hj : j.val < d
          · refine Or.inr (List.mem_map.mpr ⟨⟨j.val, hj⟩, List.mem_finRange _, ?_⟩)
            simp [pref', extendPrefix, hj]
          · have hjeq : j.val = d := by omega
            refine Or.inl ?_
            simp [pref', extendPrefix, hj, slot, hjeq]
      let axTot : Clause (k * n) := indTotalityClause n slot
      let tBase : TreeResTree (k * n) := .leaf axTot
      have hBv : tBase.isValid (indSetCNF G k) = true :=
        decide_eq_true (indTotalityClause_mem_indSetCNF G slot)
      have hBsub : ∀ lt ∈ tBase.rootClause,
          (∃ v ∈ List.finRange n, lt = ⟨indVar n slot v, true⟩) ∨ lt ∈ ctx := by
        intro lt hlt
        rcases List.mem_map.mp hlt with ⟨v, hv, rfl⟩
        exact Or.inl ⟨v, hv, rfl⟩
      have hBw : treeResWidth tBase ≤ n + k := by
        calc clauseWidth axTot ≤ axTot.length := length_dedupLits_le _
          _ = n := by simp [axTot, indTotalityClause]
          _ ≤ n + k := by omega
      have hlenW : (List.finRange n).length + ctx.length ≤ n + k := by
        simp only [List.length_finRange, ctx, negPrefix_length]
        omega
      obtain ⟨tOut, hOv, hOsub, hOleaves, hOw⟩ :=
        resolvePosListSub ctx slot ((n + 1) ^ rem') (n + k) (List.finRange n) tBase
          hlenW hBv hBsub hBw hKids
      refine ⟨tOut, hOv, hOsub, ?_, hOw⟩
      have hB1 : tBase.leaves = 1 := rfl
      have hpow1 : 1 ≤ (n + 1) ^ rem' := Nat.one_le_pow rem' (n + 1) (by omega)
      calc tOut.leaves
          ≤ 1 + n * (n + 1) ^ rem' := by simpa [hB1, List.length_finRange] using hOleaves
        _ ≤ (n + 1) ^ rem' + n * (n + 1) ^ rem' := by omega
        _ = (n + 1) * (n + 1) ^ rem' := by ring
        _ = (n + 1) ^ (rem' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Exact binary-tree identity: node count of any `TreeResTree` satisfies `t.size + 1 = 2 * t.leaves`. -/
theorem treeResTree_size_add_one_eq {N : Nat} (t : TreeResTree N) :
    t.size + 1 = 2 * t.leaves := by
  induction t with
  | leaf _ => simp [TreeResTree.size, TreeResTree.leaves]
  | resolve _ _ l r ihL ihR =>
      simp only [TreeResTree.size, TreeResTree.leaves]
      omega

/-- Node count of any `TreeResTree` is at most `2 * t.leaves`. -/
theorem treeResTree_size_le_two_mul_leaves {N : Nat} (t : TreeResTree N) :
    t.size ≤ 2 * t.leaves := by
  have h := treeResTree_size_add_one_eq t
  omega

/-- **Explicit `O(n ^ k)` Brute-Force `TreeRes` Upper Bound for `indSetCNF G k`:**
whenever `¬ HasIndSet G k` (`α(G) < k`), `indSetCNF G k` admits an explicit `TreeResProof` with
at most `(n + 1) ^ k` leaves, at most `2 * (n + 1) ^ k` nodes, and width at most `n + k`. -/
theorem indSetCNF_bruteForce_treeRes_ub {n k : Nat} (G : SimpleGraphSpec n)
    (hno : ¬ HasIndSet G k) :
    ∃ t : TreeResProof (indSetCNF G k),
      t.tree.leaves ≤ (n + 1) ^ k ∧
      t.tree.size ≤ 2 * (n + 1) ^ k ∧
      treeResWidth t.tree ≤ n + k := by
  obtain ⟨tr, htrV, htrSub, htrL, htrW⟩ :=
    buildBruteForceTree G hno k 0 (Nat.zero_add k) Fin.elim0 (fun i => Fin.elim0 i)
  have hnil : tr.rootClause = [] := by
    cases hc : tr.rootClause with
    | nil => rfl
    | cons lt _ =>
        have hmem := htrSub lt (hc ▸ List.mem_cons_self)
        simp [negPrefix] at hmem
  refine ⟨⟨tr, htrV, hnil⟩, htrL, ?_, htrW⟩
  calc tr.size ≤ 2 * tr.leaves := treeResTree_size_le_two_mul_leaves tr
    _ ≤ 2 * (n + 1) ^ k := Nat.mul_le_mul_left 2 htrL

/-- **Explicit `O(n ^ k)` Brute-Force `DAGRes` Upper Bound for `indSetCNF G k`:**
whenever `¬ HasIndSet G k` (`α(G) < k`), `indSetCNF G k` admits a `DAGResProof` of size at most
`2 * (n + 1) ^ k` and width at most `n + k`. -/
theorem indSetCNF_bruteForce_dagRes_ub {n k : Nat} (G : SimpleGraphSpec n)
    (hno : ¬ HasIndSet G k) :
    ∃ π : DAGResProof (indSetCNF G k),
      π.size ≤ 2 * (n + 1) ^ k ∧
      π.width ≤ n + k := by
  obtain ⟨t, _, htsize, htw⟩ := indSetCNF_bruteForce_treeRes_ub G hno
  obtain ⟨π, hπsize, hπw⟩ := treeRes_embeds_in_dagRes t
  exact ⟨π, le_trans hπsize htsize, hπw ▸ htw⟩

/-- **Explicit `O(n ^ k)` Brute-Force `TreeRes` Upper Bound for `cliqueCNF G k`:**
whenever `¬ HasClique G k` (`ω(G) < k`), `cliqueCNF G k` admits an explicit `TreeResProof` with
at most `(n + 1) ^ k` leaves, at most `2 * (n + 1) ^ k` nodes, and width at most `n + k`. -/
theorem cliqueCNF_bruteForce_treeRes_ub {n k : Nat} (G : SimpleGraphSpec n)
    (hno : ¬ HasClique G k) :
    ∃ t : TreeResProof (cliqueCNF G k),
      t.tree.leaves ≤ (n + 1) ^ k ∧
      t.tree.size ≤ 2 * (n + 1) ^ k ∧
      treeResWidth t.tree ≤ n + k := by
  have hnoI : ¬ HasIndSet (complGraph G) k := fun h => hno ((hasClique_iff_hasIndSet_compl G).mpr h)
  obtain ⟨t, hl, hs, hw⟩ := indSetCNF_bruteForce_treeRes_ub (complGraph G) hnoI
  let t' : TreeResProof (cliqueCNF G k) :=
    ⟨t.tree, (cliqueCNF_eq_indSetCNF_compl G k).symm ▸ t.valid, t.root_nil⟩
  exact ⟨t', hl, hs, hw⟩

/-- **Explicit `O(n ^ k)` Brute-Force `DAGRes` Upper Bound for `cliqueCNF G k`:**
whenever `¬ HasClique G k` (`ω(G) < k`), `cliqueCNF G k` admits a `DAGResProof` of size at most
`2 * (n + 1) ^ k` and width at most `n + k`. -/
theorem cliqueCNF_bruteForce_dagRes_ub {n k : Nat} (G : SimpleGraphSpec n)
    (hno : ¬ HasClique G k) :
    ∃ π : DAGResProof (cliqueCNF G k),
      π.size ≤ 2 * (n + 1) ^ k ∧
      π.width ≤ n + k := by
  obtain ⟨t, _, htsize, htw⟩ := cliqueCNF_bruteForce_treeRes_ub G hno
  obtain ⟨π, hπsize, hπw⟩ := treeRes_embeds_in_dagRes t
  exact ⟨π, le_trans hπsize htsize, hπw ▸ htw⟩

end PNP.BISIndependentSetCNFCore
