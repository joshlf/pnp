/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GraphOrderingPrincipleCore
import PNP.BSWWidthSizeAndExpanderRes
import PNP.BussFregePHPPolyProof

/-!
# Graph `k`-Colorability CNF Encoding & Sharp `k = 2` vs. `k ≥ 3` Resolution Phase Transition

Formalizes the standard propositional `k`-colorability CNF encoding (`kColorCNF G k`) and its
functional at-most-one variant (`kColorFuncCNF G k`) over `SimpleGraphSpec n`, establishes exact
semantic equivalence with proper graph `k`-colorings, and proves the sharp `k = 2` vs. `k ≥ 3`
Resolution phase transition:

1. **Standard & Functional `k`-Colorability CNF (`Section 1`):**
   - Bijective variable indexing `colorVar k v c : Fin (n * k)` with inverse `decodeColorVar`.
   - Vertex-totality clauses `⋁_{c ∈ Fin k} x_{v, c}` (width `k`), edge-conflict clauses
     `¬x_{u, c} ∨ ¬x_{v, c}` (width `2`) for all edges `{u, v} ∈ E(G)`, and optional at-most-one
     clauses `¬x_{v, c₁} ∨ ¬x_{v, c₂}` (`c₁ < c₂`, width `2`).
   - Exact width bounds (`cnfWidth ≤ k` for `2 ≤ k`) and linear-in-`(n + |E(G)|)` symbol-size
     bounds (`cnfSize_kColorCNF_le`).

2. **Exact Semantic Equivalence (`Section 2`):**
   - `kColorCNF_sat_iff_properColoring` and `kColorCNF_unsat_iff_not_kColorable`, together with
     `kColorFuncCNF_sat_iff_properColoring` and width/size-preserving `DAGRes` lifting
     (`dagResProof_kColor_to_func`).

3. **Sharp `k = 2` Upper Bound — Width-`2`, Linear-Size `DAGRes` (`Section 3`):**
   - Proves `exists_oddClosedWalk_of_not_twoColorable`: every finite non-`2`-colorable graph on `n`
     vertices contains an odd closed walk of length at most `2 * n - 1`.
   - Constructs an explicit width-`2`, `O(L)`-step `DAGResProof (kColorCNF G 2)` from any odd
     closed walk (`oddClosedWalk_twoColorCNF_dagRes`), yielding `twoColorCNF_poly_dagRes`: every
     non-bipartite graph on `n` vertices has a `DAGResProof (kColorCNF G 2)` of width `≤ 2` and
     size `≤ 16 * n + 3`.

4. **`k ≥ 3` Clique Refutation vs. Locally `k`-Degenerate Sparsity (`Section 4`):**
   - Constructs an explicit `DAGResProof (kColorCNF G k)` whenever `G` contains a `(k + 1)`-clique
     (`clique_kColorCNF_dagRes`, specialized to `K_{k+1}` in `completeGraph_kColorCNF_dagRes`).
   - Proves greedy `k`-degeneracy local colorability (`kDegenerate_implies_local_kColorable`) and
     shows locally `k`-colorable graphs up to scale `s ≥ k + 1` contain no `(k + 1)`-clique
     (`locallyKColorable_no_clique`), setting up the Beame–Culberson–Mitchell–Moore subcritical
     width lower-bound engine.

## References

- Paul Beame, Joseph C. Culberson, David G. Mitchell, and Cristopher Moore (2005),
  *"The Resolution Complexity of Random Graph `k`-Colorability"*, *Discrete Applied Mathematics*
  153(1–3):25–47 (`doi:10.1016/j.dam.2005.05.004`).
- Eli Ben-Sasson and Avi Wigderson (2001), *"Short proofs are narrow — resolution made simple"*,
  *J. ACM* 48(2):149–169 (`doi:10.1145/375827.375835`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GraphKColoringCNFCore

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.GraphOrderingPrincipleCore
open PNP.BussFregePHP (cnfSize)

/-! ## Section 1: `k`-Colorability Variable Encoding, Proper Colorings, & CNF Formulas -/

/-- Variable index `x_{v, c} ∈ Fin (n * k)` asserting that vertex `v : Fin n` receives color
`c : Fin k`. -/
def colorVar {n : Nat} (k : Nat) (v : Fin n) (c : Fin k) : Fin (n * k) :=
  ⟨v.val * k + c.val, by
    have hv : v.val + 1 ≤ n := v.isLt
    calc v.val * k + c.val < v.val * k + k := Nat.add_lt_add_left c.isLt _
      _ = (v.val + 1) * k := by rw [Nat.succ_mul]
      _ ≤ n * k := Nat.mul_le_mul_right k hv⟩

/-- Injectivity of `colorVar k` in both vertex and color coordinates. -/
theorem colorVar_inj {n k : Nat} {v₁ v₂ : Fin n} {c₁ c₂ : Fin k}
    (h : colorVar k v₁ c₁ = colorVar k v₂ c₂) : v₁ = v₂ ∧ c₁ = c₂ := by
  have hval : v₁.val * k + c₁.val = v₂.val * k + c₂.val := congrArg Fin.val h
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) c₁.isLt
  have hdiv : (v₁.val * k + c₁.val) / k = (v₂.val * k + c₂.val) / k := congrArg (· / k) hval
  have hmod : (v₁.val * k + c₁.val) % k = (v₂.val * k + c₂.val) % k := congrArg (· % k) hval
  have hd1 : (v₁.val * k + c₁.val) / k = v₁.val := by
    rw [Nat.mul_comm v₁.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt c₁.isLt, Nat.add_zero]
  have hd2 : (v₂.val * k + c₂.val) / k = v₂.val := by
    rw [Nat.mul_comm v₂.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt c₂.isLt, Nat.add_zero]
  have hm1 : (v₁.val * k + c₁.val) % k = c₁.val := by
    rw [Nat.mul_comm v₁.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt c₁.isLt]
  have hm2 : (v₂.val * k + c₂.val) % k = c₂.val := by
    rw [Nat.mul_comm v₂.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt c₂.isLt]
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Decode a variable index `x : Fin (n * k)` back into its vertex `v : Fin n` and color
`c : Fin k`. -/
def decodeColorVar {n k : Nat} (x : Fin (n * k)) : Fin n × Fin k :=
  have hk : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    have := x.isLt
    simp at this
  (⟨x.val / k, by
      by_contra hge
      have hle : n ≤ x.val / k := Nat.le_of_not_lt hge
      have hmul : n * k ≤ (x.val / k) * k := Nat.mul_le_mul_right k hle
      have hdm : (x.val / k) * k ≤ x.val := Nat.div_mul_le_self x.val k
      omega⟩,
   ⟨x.val % k, Nat.mod_lt x.val hk⟩)

/-- `decodeColorVar` is a left inverse to `colorVar k`. -/
theorem decodeColorVar_colorVar {n k : Nat} (v : Fin n) (c : Fin k) :
    decodeColorVar (colorVar k v c) = (v, c) := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  dsimp only [decodeColorVar, colorVar]
  ext
  · simp only
    rw [Nat.mul_comm v.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  · simp only
    rw [Nat.mul_comm v.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]

/-- `decodeColorVar` is a right inverse to `colorVar k`. -/
theorem colorVar_decodeColorVar {n k : Nat} (x : Fin (n * k)) :
    colorVar k (decodeColorVar x).1 (decodeColorVar x).2 = x := by
  dsimp only [decodeColorVar, colorVar]
  apply Fin.ext
  dsimp only
  rw [Nat.mul_comm (x.val / k) k]
  exact Nat.div_add_mod x.val k

/-- A map `χ : Fin n → Fin k` is a proper `k`-coloring of `G` when adjacent vertices receive
distinct colors. -/
def IsProperKColoring {n : Nat} (G : SimpleGraphSpec n) (k : Nat) (χ : Fin n → Fin k) : Prop :=
  ∀ u v : Fin n, G.adj u v = true → χ u ≠ χ v

/-- A map `χ : Fin n → Fin k` is a proper `k`-coloring of the induced subgraph `G[U]`. -/
def IsProperOn {n : Nat} (G : SimpleGraphSpec n) {k : Nat} (U : Finset (Fin n))
    (χ : Fin n → Fin k) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, G.adj u v = true → χ u ≠ χ v

/-- `IsProperOn G Finset.univ χ` is equivalent to `IsProperKColoring G k χ`. -/
theorem isProperOn_univ_iff {n k : Nat} (G : SimpleGraphSpec n) (χ : Fin n → Fin k) :
    IsProperOn G Finset.univ χ ↔ IsProperKColoring G k χ := by
  constructor
  · intro h u v hadj
    exact h u (Finset.mem_univ u) v (Finset.mem_univ v) hadj
  · intro h u _ v _ hadj
    exact h u v hadj

/-- `IsProperOn` is antitone under taking vertex subsets. -/
theorem isProperOn_subset {n k : Nat} {G : SimpleGraphSpec n} {U W : Finset (Fin n)}
    {χ : Fin n → Fin k} (hsub : U ⊆ W) (hW : IsProperOn G W χ) :
    IsProperOn G U χ :=
  fun u hu v hv hadj => hW u (hsub hu) v (hsub hv) hadj

/-- A finite graph `G` is `k`-colorable when it admits a proper `k`-coloring. -/
def IsKColorable {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : Prop :=
  ∃ χ : Fin n → Fin k, IsProperKColoring G k χ

/-- Canonical functional Boolean assignment induced by a coloring `χ : Fin n → Fin k`:
`x_{v, c} = true` iff `χ v = c`. -/
def coloringToAssign {n k : Nat} (χ : Fin n → Fin k) : Assignment (n * k) :=
  fun x => decide (χ (decodeColorVar x).1 = (decodeColorVar x).2)

/-- Evaluating `coloringToAssign χ` on `colorVar k v c` yields `decide (χ v = c)`. -/
@[simp] theorem coloringToAssign_colorVar {n k : Nat} (χ : Fin n → Fin k)
    (v : Fin n) (c : Fin k) :
    coloringToAssign χ (colorVar k v c) = decide (χ v = c) := by
  simp [coloringToAssign, decodeColorVar_colorVar]

/-- Vertex-totality clause `⋁_{c ∈ Fin k} x_{v, c}` requiring vertex `v` to receive at least
one color. -/
def colorTotalityClause {n : Nat} (k : Nat) (v : Fin n) : Clause (n * k) :=
  (List.finRange k).map fun c => ⟨colorVar k v c, true⟩

/-- Edge-conflict clause `¬x_{u, c} ∨ ¬x_{v, c}` forbidding endpoints `u` and `v` from sharing
color `c`. -/
def edgeConflictClause {n : Nat} (k : Nat) (u v : Fin n) (c : Fin k) : Clause (n * k) :=
  [⟨colorVar k u c, false⟩, ⟨colorVar k v c, false⟩]

/-- At-most-one clause `¬x_{v, c₁} ∨ ¬x_{v, c₂}` forbidding vertex `v` from taking two distinct
colors `c₁` and `c₂`. -/
def atMostOneClause {n : Nat} (k : Nat) (v : Fin n) (c₁ c₂ : Fin k) : Clause (n * k) :=
  [⟨colorVar k v c₁, false⟩, ⟨colorVar k v c₂, false⟩]

/-- Duplicate-free list of all undirected edges of `G`, represented canonically as ordered pairs
`(u, v)` with `u.val < v.val` and `G.adj u v = true`. -/
def orderedEdges {n : Nat} (G : SimpleGraphSpec n) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => decide (u.val < v.val) && G.adj u v).map fun v => (u, v)

/-- Membership characterization for `orderedEdges G`. -/
theorem mem_orderedEdges_iff {n : Nat} (G : SimpleGraphSpec n) (u v : Fin n) :
    (u, v) ∈ orderedEdges G ↔ u.val < v.val ∧ G.adj u v = true := by
  simp [orderedEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange]

/-- `orderedEdges G` has no duplicate pairs. -/
theorem nodup_orderedEdges {n : Nat} (G : SimpleGraphSpec n) : (orderedEdges G).Nodup := by
  dsimp only [orderedEdges]
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro u _
    refine List.Nodup.map (fun v₁ v₂ h => (Prod.mk.inj h).2) ?_
    exact (List.nodup_finRange n).filter _
  · refine List.Pairwise.imp ?_ (List.nodup_finRange n)
    intro u₁ u₂ hne p hp₁ hp₂
    simp only [List.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨v₁, _, rfl⟩
    rcases hp₂ with ⟨v₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- Number of undirected edges in `G`. -/
def edgeCount {n : Nat} (G : SimpleGraphSpec n) : Nat :=
  (orderedEdges G).length

/-- All vertex-totality clauses of `kColorCNF G k`. -/
def kColorTotalityClauses (n k : Nat) : CNF (n * k) :=
  (List.finRange n).map (colorTotalityClause k)

/-- All edge-conflict clauses of `kColorCNF G k`. -/
def kColorEdgeClauses {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : CNF (n * k) :=
  (orderedEdges G).flatMap fun e =>
    (List.finRange k).map fun c => edgeConflictClause k e.1 e.2 c

/-- All at-most-one clauses for the functional `k`-coloring CNF. -/
def kColorAtMostOneClauses (n k : Nat) : CNF (n * k) :=
  (List.finRange n).flatMap fun v =>
    (List.finRange k).flatMap fun c₁ =>
      ((List.finRange k).filter fun c₂ => decide (c₁.val < c₂.val)).map fun c₂ =>
        atMostOneClause k v c₁ c₂

/-- Standard `k`-colorability CNF formula `kColorCNF G k` over `n * k` Boolean variables:
vertex-totality clauses plus edge-conflict clauses. -/
def kColorCNF {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : CNF (n * k) :=
  kColorTotalityClauses n k ++ kColorEdgeClauses G k

/-- Functional `k`-colorability CNF formula `kColorFuncCNF G k` adding at-most-one clauses so
that satisfying assignments correspond bijectively to proper `k`-colorings. -/
def kColorFuncCNF {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : CNF (n * k) :=
  kColorCNF G k ++ kColorAtMostOneClauses n k

/-- Every vertex-totality clause belongs to `kColorCNF G k`. -/
theorem colorTotalityClause_mem_kColorCNF {n : Nat} (G : SimpleGraphSpec n) (k : Nat)
    (v : Fin n) : colorTotalityClause k v ∈ kColorCNF G k := by
  exact List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)

/-- Every edge-conflict clause for an ordered edge `(u, v)` (`u.val < v.val`, `G.adj u v = true`)
belongs to `kColorCNF G k`. -/
theorem edgeConflictClause_mem_kColorCNF {n : Nat} (G : SimpleGraphSpec n) (k : Nat)
    {u v : Fin n} (hlt : u.val < v.val) (hadj : G.adj u v = true) (c : Fin k) :
    edgeConflictClause k u v c ∈ kColorCNF G k := by
  refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ⟨(u, v), (mem_orderedEdges_iff G u v).mpr ⟨hlt, hadj⟩, ?_⟩
  exact List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩

/-- Every at-most-one clause (`c₁.val < c₂.val`) belongs to `kColorFuncCNF G k`. -/
theorem atMostOneClause_mem_kColorFuncCNF {n : Nat} (G : SimpleGraphSpec n) (k : Nat)
    (v : Fin n) {c₁ c₂ : Fin k} (hlt : c₁.val < c₂.val) :
    atMostOneClause k v c₁ c₂ ∈ kColorFuncCNF G k := by
  refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩
  refine List.mem_flatMap.mpr ⟨c₁, List.mem_finRange c₁, ?_⟩
  refine List.mem_map.mpr ⟨c₂, ?_, rfl⟩
  simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
  exact hlt

/-- Exact characterization of clauses in `kColorCNF G k`. -/
theorem mem_kColorCNF_iff {n : Nat} (G : SimpleGraphSpec n) (k : Nat) (cl : Clause (n * k)) :
    cl ∈ kColorCNF G k ↔
      (∃ v : Fin n, cl = colorTotalityClause k v) ∨
      (∃ u v : Fin n, ∃ c : Fin k, u.val < v.val ∧ G.adj u v = true ∧
        cl = edgeConflictClause k u v c) := by
  constructor
  · intro h
    rcases List.mem_append.mp h with htot | hedge
    · rcases List.mem_map.mp htot with ⟨v, _, rfl⟩
      exact Or.inl ⟨v, rfl⟩
    · rcases List.mem_flatMap.mp hedge with ⟨⟨u, v⟩, huv, hmap⟩
      rcases List.mem_map.mp hmap with ⟨c, _, rfl⟩
      obtain ⟨hlt, hadj⟩ := (mem_orderedEdges_iff G u v).mp huv
      exact Or.inr ⟨u, v, c, hlt, hadj, rfl⟩
  · rintro (⟨v, rfl⟩ | ⟨u, v, c, hlt, hadj, rfl⟩)
    · exact colorTotalityClause_mem_kColorCNF G k v
    · exact edgeConflictClause_mem_kColorCNF G k hlt hadj c

/-- Exact characterization of clauses in `kColorFuncCNF G k`. -/
theorem mem_kColorFuncCNF_iff {n : Nat} (G : SimpleGraphSpec n) (k : Nat) (cl : Clause (n * k)) :
    cl ∈ kColorFuncCNF G k ↔
      cl ∈ kColorCNF G k ∨
      (∃ v : Fin n, ∃ c₁ c₂ : Fin k, c₁.val < c₂.val ∧ cl = atMostOneClause k v c₁ c₂) := by
  constructor
  · intro h
    rcases List.mem_append.mp h with hk | hamo
    · exact Or.inl hk
    · rcases List.mem_flatMap.mp hamo with ⟨v, _, h1⟩
      rcases List.mem_flatMap.mp h1 with ⟨c₁, _, h2⟩
      rcases List.mem_map.mp h2 with ⟨c₂, hc₂, rfl⟩
      simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hc₂
      exact Or.inr ⟨v, c₁, c₂, hc₂, rfl⟩
  · rintro (hk | ⟨v, c₁, c₂, hlt, rfl⟩)
    · exact List.mem_append_left _ hk
    · exact atMostOneClause_mem_kColorFuncCNF G k v hlt

private theorem clauseWidth_le_length {N : Nat} (c : Clause N) : clauseWidth c ≤ c.length :=
  length_dedupLits_le c

/-- For every `k ≥ 2`, the initial CNF width of `kColorCNF G k` is at most `k`. -/
theorem cnfWidth_kColorCNF_le {n k : Nat} (G : SimpleGraphSpec n) (hk : 2 ≤ k) :
    cnfWidth (kColorCNF G k) ≤ k := by
  refine cnfWidth_le_of_all fun cl hcl => ?_
  rcases (mem_kColorCNF_iff G k cl).mp hcl with ⟨v, rfl⟩ | ⟨u, v, c, _, _, rfl⟩
  · calc clauseWidth (colorTotalityClause k v)
        ≤ (colorTotalityClause k v).length := clauseWidth_le_length _
      _ = k := by simp [colorTotalityClause, List.length_finRange]
  · calc clauseWidth (edgeConflictClause k u v c)
        ≤ (edgeConflictClause k u v c).length := clauseWidth_le_length _
      _ = 2 := rfl
      _ ≤ k := hk

/-- For every `k ≥ 2`, the initial CNF width of `kColorFuncCNF G k` is at most `k`. -/
theorem cnfWidth_kColorFuncCNF_le {n k : Nat} (G : SimpleGraphSpec n) (hk : 2 ≤ k) :
    cnfWidth (kColorFuncCNF G k) ≤ k := by
  refine cnfWidth_le_of_all fun cl hcl => ?_
  rcases (mem_kColorFuncCNF_iff G k cl).mp hcl with hkcl | ⟨v, c₁, c₂, _, rfl⟩
  · exact le_trans (clauseWidth_le_cnfWidth hkcl) (cnfWidth_kColorCNF_le G hk)
  · calc clauseWidth (atMostOneClause k v c₁ c₂)
        ≤ (atMostOneClause k v c₁ c₂).length := clauseWidth_le_length _
      _ = 2 := rfl
      _ ≤ k := hk

private theorem cnfSize_append {N : Nat} (c₁ c₂ : CNF N) :
    cnfSize (c₁ ++ c₂) = cnfSize c₁ + cnfSize c₂ := by
  induction c₁ with
  | nil => simp [cnfSize]
  | cons c cs ih => simp [cnfSize, ih, Nat.add_assoc]

private theorem cnfSize_le_of_all_len {N : Nat} (cnf : CNF N) (L : Nat)
    (hlen : ∀ c ∈ cnf, c.length ≤ L) :
    cnfSize cnf ≤ cnf.length * (L + 1) := by
  induction cnf with
  | nil => simp [cnfSize]
  | cons c cs ih =>
      have hc : c.length ≤ L := hlen c List.mem_cons_self
      have hcs : cnfSize cs ≤ cs.length * (L + 1) :=
        ih fun d hd => hlen d (List.mem_cons_of_mem _ hd)
      simp only [cnfSize, List.length_cons, Nat.succ_mul]
      omega

private theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (hB : ∀ x ∈ l, (f x).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hx := hB x List.mem_cons_self
      have hxs := ih fun y hy => hB y (List.mem_cons_of_mem _ hy)
      omega

/-- Symbol-size upper bound for `kColorCNF G k`: linear in `n` and `edgeCount G`. -/
theorem cnfSize_kColorCNF_le {n k : Nat} (G : SimpleGraphSpec n) :
    cnfSize (kColorCNF G k) ≤ n * (k + 1) + edgeCount G * k * 3 := by
  dsimp only [kColorCNF]
  rw [cnfSize_append]
  have h1 : cnfSize (kColorTotalityClauses n k) ≤ n * (k + 1) := by
    have hle := cnfSize_le_of_all_len (kColorTotalityClauses n k) k fun c hc => by
      rcases List.mem_map.mp hc with ⟨v, _, rfl⟩
      simp [colorTotalityClause, List.length_finRange]
    simpa [kColorTotalityClauses, List.length_finRange] using hle
  have h2 : cnfSize (kColorEdgeClauses G k) ≤ edgeCount G * k * 3 := by
    have hle := cnfSize_le_of_all_len (kColorEdgeClauses G k) 2 fun c hc => by
      rcases List.mem_flatMap.mp hc with ⟨e, _, hmap⟩
      rcases List.mem_map.mp hmap with ⟨col, _, rfl⟩
      simp [edgeConflictClause]
    have hlen : (kColorEdgeClauses G k).length ≤ edgeCount G * k := by
      dsimp only [kColorEdgeClauses, edgeCount]
      exact length_flatMap_le (orderedEdges G) _ k fun e _ => by
        simp [List.length_finRange]
    calc cnfSize (kColorEdgeClauses G k)
        ≤ (kColorEdgeClauses G k).length * 3 := hle
      _ ≤ (edgeCount G * k) * 3 := Nat.mul_le_mul_right 3 hlen
  omega

/-- Symbol-size upper bound for `kColorFuncCNF G k`. -/
theorem cnfSize_kColorFuncCNF_le {n k : Nat} (G : SimpleGraphSpec n) :
    cnfSize (kColorFuncCNF G k) ≤ n * (k + 1) + edgeCount G * k * 3 + n * k * k * 3 := by
  dsimp only [kColorFuncCNF]
  rw [cnfSize_append]
  have h1 := cnfSize_kColorCNF_le G (k := k)
  have h2 : cnfSize (kColorAtMostOneClauses n k) ≤ n * k * k * 3 := by
    have hle := cnfSize_le_of_all_len (kColorAtMostOneClauses n k) 2 fun c hc => by
      rcases List.mem_flatMap.mp hc with ⟨v, _, h1⟩
      rcases List.mem_flatMap.mp h1 with ⟨c₁, _, h2⟩
      rcases List.mem_map.mp h2 with ⟨c₂, _, rfl⟩
      simp [atMostOneClause]
    have hlen : (kColorAtMostOneClauses n k).length ≤ n * k * k := by
      dsimp only [kColorAtMostOneClauses]
      have houter := length_flatMap_le (List.finRange n)
        (fun v => (List.finRange k).flatMap fun c₁ =>
          ((List.finRange k).filter fun c₂ => decide (c₁.val < c₂.val)).map fun c₂ =>
            atMostOneClause k v c₁ c₂)
        (k * k) fun v _ => by
        have hinner := length_flatMap_le (List.finRange k)
          (fun c₁ => ((List.finRange k).filter fun c₂ => decide (c₁.val < c₂.val)).map fun c₂ =>
            atMostOneClause k v c₁ c₂)
          k fun c₁ _ => by
          rw [List.length_map]
          exact le_trans (List.length_filter_le _ _) (by simp)
        simpa [List.length_finRange] using hinner
      simpa [List.length_finRange, Nat.mul_assoc] using houter
    calc cnfSize (kColorAtMostOneClauses n k)
        ≤ (kColorAtMostOneClauses n k).length * 3 := hle
      _ ≤ (n * k * k) * 3 := Nat.mul_le_mul_right 3 hlen
  omega

/-! ## Section 2: Exact Semantic Equivalence & Functional Lift -/

/-- Every vertex-totality clause is satisfied by `coloringToAssign χ` for arbitrary `χ`. -/
theorem colorTotalityClause_eval_coloringToAssign {n k : Nat} (χ : Fin n → Fin k) (v : Fin n) :
    (colorTotalityClause k v).eval (coloringToAssign χ) = true := by
  rw [Clause.eval_eq_true_iff]
  refine ⟨⟨colorVar k v (χ v), true⟩, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨χ v, List.mem_finRange _, rfl⟩
  · simp [Lit.eval, coloringToAssign_colorVar]

/-- Every at-most-one clause (`c₁ ≠ c₂`) is satisfied by `coloringToAssign χ` for arbitrary `χ`. -/
theorem atMostOneClause_eval_coloringToAssign {n k : Nat} (χ : Fin n → Fin k)
    (v : Fin n) {c₁ c₂ : Fin k} (hne : c₁ ≠ c₂) :
    (atMostOneClause k v c₁ c₂).eval (coloringToAssign χ) = true := by
  rw [Clause.eval_eq_true_iff]
  by_cases h1 : χ v = c₁
  · refine ⟨⟨colorVar k v c₂, false⟩, by simp [atMostOneClause], ?_⟩
    have h2 : χ v ≠ c₂ := fun heq => hne (h1.symm.trans heq)
    simp [Lit.eval, coloringToAssign_colorVar, h2]
  · refine ⟨⟨colorVar k v c₁, false⟩, by simp [atMostOneClause], ?_⟩
    simp [Lit.eval, coloringToAssign_colorVar, h1]

/-- An edge-conflict clause `¬x_{u, c} ∨ ¬x_{v, c}` is satisfied by `coloringToAssign χ` whenever
`χ u ≠ χ v`. -/
theorem edgeConflictClause_eval_coloringToAssign {n k : Nat} (χ : Fin n → Fin k)
    {u v : Fin n} (hne : χ u ≠ χ v) (c : Fin k) :
    (edgeConflictClause k u v c).eval (coloringToAssign χ) = true := by
  rw [Clause.eval_eq_true_iff]
  by_cases hu : χ u = c
  · refine ⟨⟨colorVar k v c, false⟩, by simp [edgeConflictClause], ?_⟩
    have hv : χ v ≠ c := fun h => hne (hu.trans h.symm)
    simp [Lit.eval, coloringToAssign_colorVar, hv]
  · refine ⟨⟨colorVar k u c, false⟩, by simp [edgeConflictClause], ?_⟩
    simp [Lit.eval, coloringToAssign_colorVar, hu]

/-- Any proper `k`-coloring `χ` induces a satisfying assignment of `kColorCNF G k`. -/
theorem coloringToAssign_satisfies_kColorCNF {n k : Nat} {G : SimpleGraphSpec n}
    {χ : Fin n → Fin k} (hχ : IsProperKColoring G k χ) :
    (kColorCNF G k).eval (coloringToAssign χ) = true := by
  rw [CNF.eval_eq_true_iff]
  intro cl hcl
  rcases (mem_kColorCNF_iff G k cl).mp hcl with ⟨v, rfl⟩ | ⟨u, v, c, _, hadj, rfl⟩
  · exact colorTotalityClause_eval_coloringToAssign χ v
  · exact edgeConflictClause_eval_coloringToAssign χ (hχ u v hadj) c

/-- Any proper `k`-coloring `χ` induces a satisfying assignment of `kColorFuncCNF G k`. -/
theorem coloringToAssign_satisfies_kColorFuncCNF {n k : Nat} {G : SimpleGraphSpec n}
    {χ : Fin n → Fin k} (hχ : IsProperKColoring G k χ) :
    (kColorFuncCNF G k).eval (coloringToAssign χ) = true := by
  rw [CNF.eval_eq_true_iff]
  intro cl hcl
  rcases (mem_kColorFuncCNF_iff G k cl).mp hcl with hk | ⟨v, c₁, c₂, hlt, rfl⟩
  · exact (CNF.eval_eq_true_iff _ _).mp (coloringToAssign_satisfies_kColorCNF hχ) cl hk
  · exact atMostOneClause_eval_coloringToAssign χ v (fun h => Nat.ne_of_lt hlt (congrArg Fin.val h))

/-- Exact semantic equivalence: `kColorCNF G k` is satisfiable iff `G` is `k`-colorable. -/
theorem kColorCNF_sat_iff_properColoring {n k : Nat} (G : SimpleGraphSpec n) :
    (∃ a : Assignment (n * k), (kColorCNF G k).eval a = true) ↔ IsKColorable G k := by
  constructor
  · rintro ⟨a, ha⟩
    have hcl := (CNF.eval_eq_true_iff _ _).mp ha
    have hex : ∀ v : Fin n, ∃ c : Fin k, a (colorVar k v c) = true := by
      intro v
      have htot := hcl (colorTotalityClause k v) (colorTotalityClause_mem_kColorCNF G k v)
      obtain ⟨l, hl_mem, hl_eval⟩ := (Clause.eval_eq_true_iff _ _).mp htot
      rcases List.mem_map.mp hl_mem with ⟨c, _, rfl⟩
      exact ⟨c, by simpa [Lit.eval] using hl_eval⟩
    choose χ hχ_true using hex
    refine ⟨χ, fun u v hadj heq => ?_⟩
    have hne_uv : u ≠ v := fun huv => by
      subst huv
      rw [G.irrefl u] at hadj
      cases hadj
    rcases Nat.lt_or_gt_of_ne (fun h => hne_uv (Fin.ext h)) with hlt | hgt
    · have hedge := hcl (edgeConflictClause k u v (χ u))
        (edgeConflictClause_mem_kColorCNF G k hlt hadj (χ u))
      obtain ⟨l, hl_mem, hl_eval⟩ := (Clause.eval_eq_true_iff _ _).mp hedge
      simp only [edgeConflictClause, List.mem_cons, List.not_mem_nil, or_false] at hl_mem
      rcases hl_mem with rfl | rfl
      · simp [Lit.eval, hχ_true u] at hl_eval
      · rw [heq] at hl_eval
        simp [Lit.eval, hχ_true v] at hl_eval
    · have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj
      have hedge := hcl (edgeConflictClause k v u (χ v))
        (edgeConflictClause_mem_kColorCNF G k hgt hadj' (χ v))
      obtain ⟨l, hl_mem, hl_eval⟩ := (Clause.eval_eq_true_iff _ _).mp hedge
      simp only [edgeConflictClause, List.mem_cons, List.not_mem_nil, or_false] at hl_mem
      rcases hl_mem with rfl | rfl
      · simp [Lit.eval, hχ_true v] at hl_eval
      · rw [← heq] at hl_eval
        simp [Lit.eval, hχ_true u] at hl_eval
  · rintro ⟨χ, hχ⟩
    exact ⟨coloringToAssign χ, coloringToAssign_satisfies_kColorCNF hχ⟩

/-- `kColorCNF G k` is unsatisfiable iff `G` is not `k`-colorable. -/
theorem kColorCNF_unsat_iff_not_kColorable {n k : Nat} (G : SimpleGraphSpec n) :
    (kColorCNF G k).Unsatisfiable ↔ ¬ IsKColorable G k := by
  constructor
  · intro hunsat hcol
    obtain ⟨a, ha⟩ := (kColorCNF_sat_iff_properColoring G).mpr hcol
    have hf := hunsat a
    rw [ha] at hf
    cases hf
  · intro hnot a
    by_contra hne
    have ht : (kColorCNF G k).eval a = true := by
      cases h : (kColorCNF G k).eval a <;> simp_all
    exact hnot ((kColorCNF_sat_iff_properColoring G).mp ⟨a, ht⟩)

/-- Exact semantic equivalence for the functional at-most-one variant `kColorFuncCNF G k`. -/
theorem kColorFuncCNF_sat_iff_properColoring {n k : Nat} (G : SimpleGraphSpec n) :
    (∃ a : Assignment (n * k), (kColorFuncCNF G k).eval a = true) ↔ IsKColorable G k := by
  constructor
  · rintro ⟨a, ha⟩
    have hcl := (CNF.eval_eq_true_iff _ _).mp ha
    have hk_sat : (kColorCNF G k).eval a = true :=
      (CNF.eval_eq_true_iff _ _).mpr fun cl h => hcl cl (List.mem_append_left _ h)
    exact (kColorCNF_sat_iff_properColoring G).mp ⟨a, hk_sat⟩
  · rintro ⟨χ, hχ⟩
    exact ⟨coloringToAssign χ, coloringToAssign_satisfies_kColorFuncCNF hχ⟩

/-- `kColorFuncCNF G k` is unsatisfiable iff `G` is not `k`-colorable. -/
theorem kColorFuncCNF_unsat_iff_not_kColorable {n k : Nat} (G : SimpleGraphSpec n) :
    (kColorFuncCNF G k).Unsatisfiable ↔ ¬ IsKColorable G k := by
  constructor
  · intro hunsat hcol
    obtain ⟨a, ha⟩ := (kColorFuncCNF_sat_iff_properColoring G).mpr hcol
    have hf := hunsat a
    rw [ha] at hf
    cases hf
  · intro hnot a
    by_contra hne
    have ht : (kColorFuncCNF G k).eval a = true := by
      cases h : (kColorFuncCNF G k).eval a <;> simp_all
    exact hnot ((kColorFuncCNF_sat_iff_properColoring G).mp ⟨a, ht⟩)

/-- Monotonicity of `dagStepsValid` when enlarging the axiom CNF. -/
theorem dagStepsValid_of_subset {N : Nat} {cnf₁ cnf₂ : CNF N} (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂)
    {prev : List (Clause N)} {steps : List (DAGResStep N)}
    (hv : dagStepsValid cnf₁ prev steps = true) :
    dagStepsValid cnf₂ prev steps = true := by
  induction steps generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      simp only [dagStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨?_, ih hv.2⟩
      cases s with
      | axiomClause c =>
          simp only [DAGResStep.isValid, decide_eq_true_eq] at hv ⊢
          exact hsub c hv.1
      | weaken idx c => exact hv.1
      | resolve v iL iR c => exact hv.1

/-- Every `DAGResProof (kColorCNF G k)` lifts directly to `DAGResProof (kColorFuncCNF G k)` with
identical `.size` and `.width`. -/
def dagResProof_kColor_to_func {n k : Nat} {G : SimpleGraphSpec n}
    (π : DAGResProof (kColorCNF G k)) : DAGResProof (kColorFuncCNF G k) where
  steps := π.steps
  valid := dagStepsValid_of_subset (fun _ hc => List.mem_append_left _ hc) π.valid
  nonempty := π.nonempty
  last_nil := π.last_nil

/-- `dagResProof_kColor_to_func` preserves both proof size and proof width verbatim. -/
theorem dagResProof_kColor_to_func_bounds {n k : Nat} {G : SimpleGraphSpec n}
    (π : DAGResProof (kColorCNF G k)) :
    (dagResProof_kColor_to_func π).size = π.size ∧
    (dagResProof_kColor_to_func π).width = π.width :=
  ⟨rfl, rfl⟩

/-! ## Section 3: Sharp `k = 2` Phase Transition — Width-`2`, Linear-Size `DAGRes` -/

/-- Reachability by a walk of exact edge length `d` in `G`. -/
def WalkReach {n : Nat} (G : SimpleGraphSpec n) : Fin n → Fin n → Nat → Prop
  | s, t, 0 => s = t
  | s, t, d + 1 => ∃ u : Fin n, WalkReach G s u d ∧ G.adj u t = true

/-- Walk reachability concatenates additively in length. -/
theorem walkReach_trans {n : Nat} {G : SimpleGraphSpec n} {s u t : Fin n} {d₁ d₂ : Nat}
    (h1 : WalkReach G s u d₁) (h2 : WalkReach G u t d₂) :
    WalkReach G s t (d₁ + d₂) := by
  induction d₂ generalizing t with
  | zero =>
      dsimp only [WalkReach] at h2
      subst h2
      simpa using h1
  | succ d₂ ih =>
      rcases h2 with ⟨w, hw, hadj⟩
      exact ⟨w, ih hw, hadj⟩

/-- Walk reachability is symmetric because `G.adj` is symmetric. -/
theorem walkReach_symm {n : Nat} {G : SimpleGraphSpec n} {s t : Fin n} {d : Nat}
    (h : WalkReach G s t d) : WalkReach G t s d := by
  induction d generalizing t with
  | zero =>
      dsimp only [WalkReach] at h ⊢
      exact h.symm
  | succ d ih =>
      rcases h with ⟨u, hsu, hadj⟩
      have hadj' : G.adj t u = true := by rw [G.symm]; exact hadj
      have h1 : WalkReach G t u 1 := ⟨t, rfl, hadj'⟩
      have h2 := walkReach_trans h1 (ih hsu)
      simpa [Nat.add_comm] using h2

/-- A valid walk in `G` is a list of vertices whose consecutive pairs are adjacent. -/
def IsWalk {n : Nat} (G : SimpleGraphSpec n) : List (Fin n) → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => G.adj u v = true ∧ IsWalk G (v :: rest)

private theorem exists_walk_of_walkReach {n : Nat} {G : SimpleGraphSpec n} {s t : Fin n} {d : Nat}
    (h : WalkReach G s t d) :
    ∃ w : List (Fin n), IsWalk G w ∧ w.length = d + 1 ∧
      ∃ hne : w ≠ [], w.head hne = s ∧ w.getLast hne = t := by
  induction d generalizing t with
  | zero =>
      dsimp only [WalkReach] at h
      subst h
      exact ⟨[s], trivial, rfl, List.cons_ne_nil _ _, rfl, rfl⟩
  | succ d ih =>
      rcases h with ⟨u, hsu, hadj⟩
      obtain ⟨w, hw_walk, hw_len, hw_ne, hw_head, hw_last⟩ := ih hsu
      have hne' : w ++ [t] ≠ [] := by simp
      have hwalk' : IsWalk G (w ++ [t]) := by
        clear ih hsu hw_len hw_head hne'
        induction w with
        | nil => exact False.elim (hw_ne rfl)
        | cons a ws ihw =>
            cases ws with
            | nil =>
                simp only [List.getLast_singleton] at hw_last
                subst hw_last
                exact ⟨hadj, trivial⟩
            | cons b bs =>
                simp only [List.cons_append]
                rcases hw_walk with ⟨hab, hrest⟩
                have hne_b : b :: bs ≠ [] := List.cons_ne_nil _ _
                have hlast_b : (b :: bs).getLast hne_b = u := by
                  simpa [List.getLast_cons hne_b] using hw_last
                exact ⟨hab, ihw hrest hne_b hlast_b⟩
      refine ⟨w ++ [t], hwalk', by simp [hw_len], hne', ?_, ?_⟩
      · rw [List.head_append_of_ne_nil hw_ne]; exact hw_head
      · simp

private theorem walkReach_of_subwalk {n : Nat} {G : SimpleGraphSpec n} :
    ∀ (w : List (Fin n)), IsWalk G w →
      ∀ (i j : Nat) (hi : i < w.length) (hj : j < w.length), i ≤ j →
        WalkReach G (w[i]'hi) (w[j]'hj) (j - i)
  | [], hw, _, _, _, _, _ => False.elim hw
  | [a], _, i, j, hi, hj, hij => by
      have hi0 : i = 0 := by simp at hi; omega
      have hj0 : j = 0 := by simp at hj; omega
      subst hi0; subst hj0
      exact rfl
  | a :: b :: rest, hw, i, j, hi, hj, hij => by
      rcases hw with ⟨hab, hrest⟩
      cases i with
      | zero =>
          cases j with
          | zero => exact rfl
          | succ j' =>
              have hj' : j' < (b :: rest).length := by simp at hj ⊢; omega
              have htail := walkReach_of_subwalk (b :: rest) hrest 0 j' (by simp) hj' (Nat.zero_le _)
              have h1 : WalkReach G a b 1 := ⟨a, rfl, hab⟩
              have hcomb := walkReach_trans h1 htail
              simpa [Nat.add_comm] using hcomb
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
              have hi' : i' < (b :: rest).length := by simp at hi ⊢; omega
              have hj' : j' < (b :: rest).length := by simp at hj ⊢; omega
              have htail := walkReach_of_subwalk (b :: rest) hrest i' j' hi' hj' (by omega)
              simpa [Nat.succ_sub_succ_eq_sub] using htail

private theorem min_walkReach_lt_n {n : Nat} {G : SimpleGraphSpec n} {s t : Fin n}
    (hex : ∃ d : Nat, WalkReach G s t d) :
    ∃ d : Nat, d < n ∧ WalkReach G s t d := by
  classical
  let d₀ := Nat.find hex
  have hd₀ : WalkReach G s t d₀ := Nat.find_spec hex
  refine ⟨d₀, ?_, hd₀⟩
  by_contra hge
  have hle : n ≤ d₀ := Nat.le_of_not_lt hge
  obtain ⟨w, hw_walk, hw_len, hw_ne, hw_head, hw_last⟩ := exists_walk_of_walkReach hd₀
  have hlt_card : Fintype.card (Fin n) < Fintype.card (Fin w.length) := by
    simp only [Fintype.card_fin, hw_len]
    omega
  obtain ⟨i, j, hij_ne, hij_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun idx : Fin w.length => w[idx.val]'idx.isLt) hlt_card
  have hne_val : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm hne_val.symm (by omega)
  have h0_lt : 0 < w.length := by omega
  have hlast_lt : w.length - 1 < w.length := by omega
  have h1 : WalkReach G (w[0]'h0_lt) (w[i.val]'i.isLt) (i.val - 0) :=
    walkReach_of_subwalk w hw_walk 0 i.val h0_lt i.isLt (Nat.zero_le _)
  have h2 : WalkReach G (w[j.val]'j.isLt) (w[w.length - 1]'hlast_lt) (w.length - 1 - j.val) :=
    walkReach_of_subwalk w hw_walk j.val (w.length - 1) j.isLt hlast_lt (by omega)
  have hw0 : w[0]'h0_lt = s := by
    rw [← hw_head]
    cases w with
    | nil => exact False.elim (hw_ne rfl)
    | cons a ws => rfl
  have hwL : w[w.length - 1]'hlast_lt = t := by
    rw [← hw_last, List.getLast_eq_getElem]
  rw [hw0, hij_eq] at h1
  rw [hwL] at h2
  have hshort := walkReach_trans h1 h2
  have hlt_d : (i.val - 0) + (w.length - 1 - j.val) < d₀ := by omega
  exact Nat.find_min hex hlt_d hshort

/-- Every non-`2`-colorable finite graph on `n` vertices contains an odd closed walk of edge
length `2 * r + 1 ≤ 2 * n - 1` (with `r ≥ 1`). -/
theorem exists_oddClosedWalk_of_not_twoColorable {n : Nat} {G : SimpleGraphSpec n}
    (hnot : ¬ IsKColorable G 2) :
    ∃ (v₀ : Fin n) (r : Nat) (w : List (Fin n)),
      1 ≤ r ∧ 2 * r + 1 < 2 * n ∧ IsWalk G w ∧ w.length = 2 * r + 2 ∧
      ∃ hne : w ≠ [], w.head hne = v₀ ∧ w.getLast hne = v₀ := by
  classical
  by_contra hno
  apply hnot
  have hno_odd : ∀ (s : Fin n) (d : Nat), d % 2 = 1 → d < 2 * n → ¬ WalkReach G s s d := by
    intro s d hodd hd_lt hreach
    have hd_ne1 : d ≠ 1 := by
      intro hd1
      subst hd1
      rcases hreach with ⟨u, hsu, hadj⟩
      dsimp only [WalkReach] at hsu
      subst hsu
      rw [G.irrefl s] at hadj
      cases hadj
    let r := d / 2
    have hd_eq : d = 2 * r + 1 := by omega
    have hr1 : 1 ≤ r := by omega
    obtain ⟨w, hw_walk, hw_len, hne, hhead, hlast⟩ := exists_walk_of_walkReach hreach
    exact hno ⟨s, r, w, hr1, by omega, hw_walk, by omega, hne, hhead, hlast⟩
  have hcomp_ex : ∀ v : Fin n, ∃ k : Nat, ∃ hk : k < n, ∃ d : Nat, WalkReach G ⟨k, hk⟩ v d :=
    fun v => ⟨v.val, v.isLt, 0, rfl⟩
  let rootNat : Fin n → Nat := fun v => Nat.find (hcomp_ex v)
  have hroot_spec : ∀ v : Fin n,
      ∃ hk : rootNat v < n, ∃ d : Nat, WalkReach G ⟨rootNat v, hk⟩ v d :=
    fun v => Nat.find_spec (hcomp_ex v)
  let root : Fin n → Fin n := fun v => ⟨rootNat v, (hroot_spec v).1⟩
  have hroot_reach : ∀ v : Fin n, ∃ d : Nat, WalkReach G (root v) v d :=
    fun v => (hroot_spec v).2
  have hroot_eq_of_adj : ∀ {u v : Fin n}, G.adj u v = true → root u = root v := by
    intro u v hadj
    apply Fin.ext
    dsimp only [root]
    have hle1 : rootNat u ≤ rootNat v := by
      obtain ⟨d, hd⟩ := hroot_reach v
      have h1 : WalkReach G (root v) u (d + 1) :=
        walkReach_trans hd ⟨v, rfl, by rw [G.symm]; exact hadj⟩
      exact Nat.find_min' (hcomp_ex u) ⟨(hroot_spec v).1, d + 1, h1⟩
    have hle2 : rootNat v ≤ rootNat u := by
      obtain ⟨d, hd⟩ := hroot_reach u
      have h1 : WalkReach G (root u) v (d + 1) := walkReach_trans hd ⟨u, rfl, hadj⟩
      exact Nat.find_min' (hcomp_ex v) ⟨(hroot_spec u).1, d + 1, h1⟩
    omega
  let dist : Fin n → Nat := fun v => Nat.find (hroot_reach v)
  have hdist_reach : ∀ v : Fin n, WalkReach G (root v) v (dist v) :=
    fun v => Nat.find_spec (hroot_reach v)
  have hdist_lt : ∀ v : Fin n, dist v < n := by
    intro v
    obtain ⟨d, hd_lt, hd_reach⟩ := min_walkReach_lt_n (hroot_reach v)
    have hle : dist v ≤ d := Nat.find_min' (hroot_reach v) hd_reach
    omega
  let χ : Fin n → Fin 2 := fun v => ⟨dist v % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨χ, fun u v hadj heq => ?_⟩
  have hpar : dist u % 2 = dist v % 2 := congrArg Fin.val heq
  have hru : root u = root v := hroot_eq_of_adj hadj
  have h1 : WalkReach G (root u) u (dist u) := hdist_reach u
  have h2 : WalkReach G u v 1 := ⟨u, rfl, hadj⟩
  have h3 : WalkReach G v (root u) (dist v) := by
    rw [hru]
    exact walkReach_symm (hdist_reach v)
  have hclosed : WalkReach G (root u) (root u) (dist u + 1 + dist v) :=
    walkReach_trans (walkReach_trans h1 h2) h3
  have hodd : (dist u + 1 + dist v) % 2 = 1 := by omega
  have hlt : dist u + 1 + dist v < 2 * n := by
    have hu := hdist_lt u
    have hv := hdist_lt v
    omega
  exact hno_odd (root u) (dist u + 1 + dist v) hodd hlt hclosed

private def flipColor2 (c : Fin 2) : Fin 2 :=
  if c.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩

private theorem flipColor2_ne (c : Fin 2) : flipColor2 c ≠ c := by
  fin_cases c <;> decide

private theorem flipColor2_flip (c : Fin 2) : flipColor2 (flipColor2 c) = c := by
  fin_cases c <;> decide

private theorem fin2_eq_or_flip (c d : Fin 2) : d = c ∨ d = flipColor2 c := by
  fin_cases c <;> fin_cases d <;> decide

/-- Canonical edge-conflict axiom in `kColorCNF G 2` for an undirected edge `{u, v}`. -/
private def edgeAxiom2 {n : Nat} (_G : SimpleGraphSpec n) (u v : Fin n) (c : Fin 2) :
    Clause (n * 2) :=
  if u.val < v.val then edgeConflictClause 2 u v c else edgeConflictClause 2 v u c

private theorem edgeAxiom2_mem {n : Nat} (G : SimpleGraphSpec n) {u v : Fin n}
    (hadj : G.adj u v = true) (c : Fin 2) :
    edgeAxiom2 G u v c ∈ kColorCNF G 2 := by
  dsimp only [edgeAxiom2]
  split_ifs with hlt
  · exact edgeConflictClause_mem_kColorCNF G 2 hlt hadj c
  · have hne : u ≠ v := fun heq => by subst heq; rw [G.irrefl u] at hadj; cases hadj
    have hgt : v.val < u.val := by
      have : u.val ≠ v.val := fun h => hne (Fin.ext h)
      omega
    have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj
    exact edgeConflictClause_mem_kColorCNF G 2 hgt hadj' c

private theorem edgeAxiom2_width_le {n : Nat} (_G : SimpleGraphSpec n) (u v : Fin n) (c : Fin 2) :
    clauseWidth (edgeAxiom2 _G u v c) ≤ 2 := by
  dsimp only [edgeAxiom2]
  split_ifs
  · exact le_trans (clauseWidth_le_length _) (by rfl)
  · exact le_trans (clauseWidth_le_length _) (by rfl)

private theorem mem_edgeAxiom2_left {n : Nat} (G : SimpleGraphSpec n) (u v : Fin n) (c : Fin 2) :
    ⟨colorVar 2 u c, false⟩ ∈ edgeAxiom2 G u v c := by
  dsimp only [edgeAxiom2]
  split_ifs <;> simp [edgeConflictClause]

private theorem mem_edgeAxiom2_right {n : Nat} (G : SimpleGraphSpec n) (u v : Fin n) (c : Fin 2) :
    ⟨colorVar 2 v c, false⟩ ∈ edgeAxiom2 G u v c := by
  dsimp only [edgeAxiom2]
  split_ifs <;> simp [edgeConflictClause]

private theorem edgeAxiom2_subset {n : Nat} (G : SimpleGraphSpec n) (u v : Fin n) (c : Fin 2)
    (l : Lit (n * 2)) (hl : l ∈ edgeAxiom2 G u v c) :
    l = ⟨colorVar 2 u c, false⟩ ∨ l = ⟨colorVar 2 v c, false⟩ := by
  dsimp only [edgeAxiom2] at hl
  split_ifs at hl
  · simp only [edgeConflictClause, List.mem_cons, List.not_mem_nil, or_false] at hl; exact hl
  · simp only [edgeConflictClause, List.mem_cons, List.not_mem_nil, or_false] at hl
    exact hl.symm

private theorem dagStepsValid_append_local {N : Nat} {cnf : CNF N}
    {s₁ s₂ : List (DAGResStep N)} :
    ∀ {prev : List (Clause N)},
      dagStepsValid cnf prev (s₁ ++ s₂) =
        (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ with
  | nil => intro prev; simp [dagStepsValid]
  | cons s ss ih =>
      intro prev
      simp only [List.cons_append, dagStepsValid, List.map_cons, ih, List.append_assoc,
        List.singleton_append, List.nil_append, Bool.and_assoc]

private theorem dagStepsValid_snoc {N : Nat} {cnf : CNF N} {steps : List (DAGResStep N)}
    {prev : List (Clause N)} {s : DAGResStep N}
    (hv : dagStepsValid cnf prev steps = true)
    (hs : s.isValid cnf (prev ++ steps.map DAGResStep.clause) = true) :
    dagStepsValid cnf prev (steps ++ [s]) = true := by
  rw [dagStepsValid_append_local]
  simp [hv, dagStepsValid, hs]

private theorem dagStepsWidth_le_append {N : Nat} {s₁ s₂ : List (DAGResStep N)} {w : Nat}
    (h1 : ∀ s ∈ s₁, clauseWidth s.clause ≤ w) (h2 : ∀ s ∈ s₂, clauseWidth s.clause ≤ w) :
    ∀ s ∈ s₁ ++ s₂, clauseWidth s.clause ≤ w := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact h1 s h
  · exact h2 s h

/-- Helper: given a valid prefix `steps` already containing `[¬x_{v₀, c₀}, x_{u, c}]` at index
`idx`, and an edge `G.adj u w = true`, appends `4` width-`≤ 2` steps deriving
`[¬x_{v₀, c₀}, x_{w, flipColor2 c}]` at the final index. -/
private theorem extend_parity_step {n : Nat} (G : SimpleGraphSpec n)
    (v₀ u w : Fin n) (c₀ c : Fin 2) (hadj : G.adj u w = true)
    (steps : List (DAGResStep (n * 2)))
    (hvalid : dagStepsValid (kColorCNF G 2) [] steps = true)
    (hwidth : ∀ s ∈ steps, clauseWidth s.clause ≤ 2)
    (idx : Nat) (hidx : getElem? (steps.map DAGResStep.clause) idx =
      some [⟨colorVar 2 v₀ c₀, false⟩, ⟨colorVar 2 u c, true⟩]) :
    ∃ steps' : List (DAGResStep (n * 2)),
      dagStepsValid (kColorCNF G 2) [] steps' = true ∧
      (∀ s ∈ steps', clauseWidth s.clause ≤ 2) ∧
      steps'.length = steps.length + 4 ∧
      getElem? (steps'.map DAGResStep.clause) (steps.length + 3) =
        some [⟨colorVar 2 v₀ c₀, false⟩, ⟨colorVar 2 w (flipColor2 c), true⟩] ∧
      (∀ i < steps.length, getElem? (steps'.map DAGResStep.clause) i = getElem? (steps.map DAGResStep.clause) i) := by
  let L := steps.length
  let s1 : DAGResStep (n * 2) := .axiomClause (edgeAxiom2 G u w c)
  let cMid : Clause (n * 2) := [⟨colorVar 2 v₀ c₀, false⟩, ⟨colorVar 2 w c, false⟩]
  let s2 : DAGResStep (n * 2) := .resolve (colorVar 2 u c) idx L cMid
  let s3 : DAGResStep (n * 2) := .axiomClause (colorTotalityClause 2 w)
  let cEnd : Clause (n * 2) := [⟨colorVar 2 v₀ c₀, false⟩, ⟨colorVar 2 w (flipColor2 c), true⟩]
  let s4 : DAGResStep (n * 2) := .resolve (colorVar 2 w c) (L + 2) (L + 1) cEnd
  let steps' := steps ++ [s1, s2, s3, s4]
  have hlen_map : (steps.map DAGResStep.clause).length = L := List.length_map _
  have hidx_lt : idx < L := by
    by_contra hge
    have hnone : getElem? (steps.map DAGResStep.clause) idx = none :=
      List.getElem?_eq_none (by rw [hlen_map]; omega)
    rw [hnone] at hidx; cases hidx
  have hs1_v : s1.isValid (kColorCNF G 2) (steps.map DAGResStep.clause) = true := by
    simp [s1, DAGResStep.isValid, edgeAxiom2_mem G hadj c]
  have hs2_v : s2.isValid (kColorCNF G 2) (steps.map DAGResStep.clause ++ [s1.clause]) = true := by
    have hL1 : getElem? (steps.map DAGResStep.clause ++ [s1.clause]) idx =
        some [⟨colorVar 2 v₀ c₀, false⟩, ⟨colorVar 2 u c, true⟩] := by
      rw [List.getElem?_append_left (by rw [hlen_map]; exact hidx_lt), hidx]
    have hR1 : getElem? (steps.map DAGResStep.clause ++ [s1.clause]) L = some (edgeAxiom2 G u w c) := by
      rw [List.getElem?_append_right (by rw [hlen_map])]
      simp [hlen_map, s1, DAGResStep.clause]
    simp only [s2, DAGResStep.isValid, hL1, hR1, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.or_eq_true]
    refine ⟨⟨⟨by simp, mem_edgeAxiom2_left G u w c⟩, ?_⟩, ?_⟩
    · intro lt hlt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
      rcases hlt with rfl | rfl
      · exact Or.inr (by simp [cMid])
      · exact Or.inl rfl
    · intro lt hlt
      rcases edgeAxiom2_subset G u w c lt hlt with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by simp [cMid])
  have hs3_v : s3.isValid (kColorCNF G 2)
      (steps.map DAGResStep.clause ++ [s1.clause, s2.clause]) = true := by
    simp [s3, DAGResStep.isValid, colorTotalityClause_mem_kColorCNF G 2 w]
  have hs4_v : s4.isValid (kColorCNF G 2)
      (steps.map DAGResStep.clause ++ [s1.clause, s2.clause, s3.clause]) = true := by
    have hL2 : getElem? (steps.map DAGResStep.clause ++ [s1.clause, s2.clause, s3.clause]) (L + 2) =
        some (colorTotalityClause 2 w) := by
      rw [List.getElem?_append_right (by rw [hlen_map]; omega)]
      simp [hlen_map, s3, DAGResStep.clause]
    have hR2 : getElem? (steps.map DAGResStep.clause ++ [s1.clause, s2.clause, s3.clause]) (L + 1) =
        some cMid := by
      rw [List.getElem?_append_right (by rw [hlen_map]; omega)]
      simp [hlen_map, s2, DAGResStep.clause]
    simp only [s4, DAGResStep.isValid, hL2, hR2, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.or_eq_true]
    refine ⟨⟨⟨?_, by simp [cMid]⟩, ?_⟩, ?_⟩
    · exact List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩
    · intro lt hlt
      rcases List.mem_map.mp hlt with ⟨d, _, rfl⟩
      rcases fin2_eq_or_flip c d with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by simp [cEnd])
    · intro lt hlt
      simp only [cMid, List.mem_cons, List.not_mem_nil, or_false] at hlt
      rcases hlt with rfl | rfl
      · exact Or.inr (by simp [cEnd])
      · exact Or.inl rfl
  have hv' : dagStepsValid (kColorCNF G 2) [] steps' = true := by
    dsimp only [steps']
    rw [dagStepsValid_append_local]
    simp only [hvalid, Bool.true_and, List.nil_append, dagStepsValid, Bool.and_eq_true,
      Bool.and_true]
    refine ⟨hs1_v, ?_, ?_, ?_⟩
    · exact hs2_v
    · simpa [List.append_assoc] using hs3_v
    · simpa [List.append_assoc] using hs4_v
  have hw' : ∀ s ∈ steps', clauseWidth s.clause ≤ 2 := by
    refine dagStepsWidth_le_append hwidth ?_
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact edgeAxiom2_width_le G u w c
    · exact le_trans (clauseWidth_le_length _) (by simp [s2, DAGResStep.clause, cMid])
    · exact le_trans (clauseWidth_le_length _) (by simp [s3, DAGResStep.clause, colorTotalityClause])
    · exact le_trans (clauseWidth_le_length _) (by simp [s4, DAGResStep.clause, cEnd])
  refine ⟨steps', hv', hw', by simp [steps', L], ?_, ?_⟩
  · dsimp only [steps']
    rw [List.map_append, List.getElem?_append_right (by rw [hlen_map]; omega)]
    have hsub : steps.length + 3 - (steps.map DAGResStep.clause).length = 3 := by
      rw [hlen_map]; dsimp only [L]; omega
    rw [hsub]
    rfl
  · intro i hi
    dsimp only [steps']
    rw [List.map_append, List.getElem?_append_left (by rw [hlen_map]; exact hi)]

/-- Walk propagation: from any walk `u :: rest` starting at `u` and ending at `t` with edge count
`m = rest.length`, starting from `[¬x_{v₀, c₀}, x_{u, c}]`, appends `4 * m` width-`≤ 2` steps
deriving `[¬x_{v₀, c₀}, x_{t, if m % 2 = 0 then c else flipColor2 c}]`. -/
private theorem walk_parity_chain {n : Nat} (G : SimpleGraphSpec n)
    (v₀ : Fin n) (c₀ : Fin 2) :
    ∀ (u : Fin n) (rest : List (Fin n)) (c : Fin 2),
      IsWalk G (u :: rest) →
      ∀ (steps : List (DAGResStep (n * 2))),
      dagStepsValid (kColorCNF G 2) [] steps = true →
      (∀ s ∈ steps, clauseWidth s.clause ≤ 2) →
      ∀ (idx : Nat), getElem? (steps.map DAGResStep.clause) idx =
        some [⟨colorVar 2 v₀ c₀, false⟩, ⟨colorVar 2 u c, true⟩] →
      ∃ (steps' : List (DAGResStep (n * 2))) (idx' : Nat),
        dagStepsValid (kColorCNF G 2) [] steps' = true ∧
        (∀ s ∈ steps', clauseWidth s.clause ≤ 2) ∧
        steps'.length = steps.length + 4 * rest.length ∧
        getElem? (steps'.map DAGResStep.clause) idx' =
          some [⟨colorVar 2 v₀ c₀, false⟩,
            ⟨colorVar 2 ((u :: rest).getLast (List.cons_ne_nil _ _))
              (if rest.length % 2 = 0 then c else flipColor2 c), true⟩] ∧
        (∀ i < steps.length, getElem? (steps'.map DAGResStep.clause) i = getElem? (steps.map DAGResStep.clause) i)
  | u, [], c, _, steps, hvalid, hwidth, idx, hidx =>
      ⟨steps, idx, hvalid, hwidth, by simp, by simpa using hidx, fun _ _ => rfl⟩
  | u, w :: ws, c, hwalk, steps, hvalid, hwidth, idx, hidx => by
      rcases hwalk with ⟨hadj, hrest⟩
      obtain ⟨steps₁, hv₁, hw₁, hlen₁, hlast₁, hpres₁⟩ :=
        extend_parity_step G v₀ u w c₀ c hadj steps hvalid hwidth idx hidx
      obtain ⟨steps₂, idx₂, hv₂, hw₂, hlen₂, hlast₂, hpres₂⟩ :=
        walk_parity_chain G v₀ c₀ w ws (flipColor2 c) hrest steps₁ hv₁ hw₁ (steps.length + 3) hlast₁
      have hcol : (if ws.length % 2 = 0 then flipColor2 c else flipColor2 (flipColor2 c)) =
          (if (w :: ws).length % 2 = 0 then c else flipColor2 c) := by
        rw [flipColor2_flip]
        simp only [List.length_cons]
        by_cases hpar : ws.length % 2 = 0
        · have hne : (ws.length + 1) % 2 ≠ 0 := by omega
          simp [hpar, hne]
        · have heq : (ws.length + 1) % 2 = 0 := by omega
          simp [hpar, heq]
      refine ⟨steps₂, idx₂, hv₂, hw₂, by simp [hlen₂, hlen₁]; omega, ?_, ?_⟩
      · simpa [List.getLast_cons (List.cons_ne_nil w ws), hcol] using hlast₂
      · intro i hi
        rw [hpres₂ i (by omega), hpres₁ i hi]

/-- Given an odd closed walk `v₀ :: v₁ :: rest` (`rest.length = 2 * r`, `getLast = v₀`) and a valid
prefix `steps`, appends at most `4 * (2 * r + 1) + 1` width-`≤ 2` steps deriving the unit clause
`[¬x_{v₀, c₀}]`. -/
private theorem derive_neg_unit_from_odd_walk {n : Nat} (G : SimpleGraphSpec n)
    (v₀ v₁ : Fin n) (rest : List (Fin n)) (r : Nat) (c₀ : Fin 2)
    (hwalk : IsWalk G (v₀ :: v₁ :: rest))
    (hlen : rest.length = 2 * r)
    (hlast : (v₁ :: rest).getLast (List.cons_ne_nil _ _) = v₀)
    (steps : List (DAGResStep (n * 2)))
    (hvalid : dagStepsValid (kColorCNF G 2) [] steps = true)
    (hwidth : ∀ s ∈ steps, clauseWidth s.clause ≤ 2) :
    ∃ (steps' : List (DAGResStep (n * 2))) (idxUnit : Nat),
      dagStepsValid (kColorCNF G 2) [] steps' = true ∧
      (∀ s ∈ steps', clauseWidth s.clause ≤ 2) ∧
      steps'.length = steps.length + 4 * (2 * r) + 1 ∧
      getElem? (steps'.map DAGResStep.clause) idxUnit = some [⟨colorVar 2 v₀ c₀, false⟩] ∧
      (∀ i < steps.length, getElem? (steps'.map DAGResStep.clause) i = getElem? (steps.map DAGResStep.clause) i) := by
  rcases hwalk with ⟨hadj01, hwalk1⟩
  let L := steps.length
  let sA : DAGResStep (n * 2) := .axiomClause (colorTotalityClause 2 v₁)
  let sB : DAGResStep (n * 2) := .axiomClause (edgeAxiom2 G v₀ v₁ c₀)
  let cInit : Clause (n * 2) := [⟨colorVar 2 v₀ c₀, false⟩, ⟨colorVar 2 v₁ (flipColor2 c₀), true⟩]
  let sC : DAGResStep (n * 2) := .resolve (colorVar 2 v₁ c₀) L (L + 1) cInit
  let steps0 := steps ++ [sA, sB, sC]
  have hlen_map : (steps.map DAGResStep.clause).length = L := List.length_map _
  have hv0 : dagStepsValid (kColorCNF G 2) [] steps0 = true := by
    dsimp only [steps0]
    rw [dagStepsValid_append_local]
    simp only [hvalid, Bool.true_and, List.nil_append, dagStepsValid, Bool.and_eq_true,
      Bool.and_true]
    refine ⟨?_, ?_, ?_⟩
    · simp [sA, DAGResStep.isValid, colorTotalityClause_mem_kColorCNF G 2 v₁]
    · simp [sB, DAGResStep.isValid, edgeAxiom2_mem G hadj01 c₀]
    · have hL : getElem? (steps.map DAGResStep.clause ++ [sA.clause] ++ [sB.clause]) L =
          some (colorTotalityClause 2 v₁) := by
        rw [List.append_assoc, List.getElem?_append_right (by rw [hlen_map])]
        simp [hlen_map, sA, DAGResStep.clause]
      have hR : getElem? (steps.map DAGResStep.clause ++ [sA.clause] ++ [sB.clause]) (L + 1) =
          some (edgeAxiom2 G v₀ v₁ c₀) := by
        rw [List.append_assoc, List.getElem?_append_right (by rw [hlen_map]; omega)]
        simp [hlen_map, sB, DAGResStep.clause]
      simp only [sC, DAGResStep.isValid, hL, hR, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, Bool.or_eq_true]
      refine ⟨⟨⟨List.mem_map.mpr ⟨c₀, List.mem_finRange c₀, rfl⟩,
        mem_edgeAxiom2_right G v₀ v₁ c₀⟩, ?_⟩, ?_⟩
      · intro lt hlt
        rcases List.mem_map.mp hlt with ⟨d, _, rfl⟩
        rcases fin2_eq_or_flip c₀ d with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (by simp [cInit])
      · intro lt hlt
        rcases edgeAxiom2_subset G v₀ v₁ c₀ lt hlt with rfl | rfl
        · exact Or.inr (by simp [cInit])
        · exact Or.inl rfl
  have hw0 : ∀ s ∈ steps0, clauseWidth s.clause ≤ 2 := by
    refine dagStepsWidth_le_append hwidth ?_
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact le_trans (clauseWidth_le_length _) (by simp [sA, DAGResStep.clause, colorTotalityClause])
    · exact edgeAxiom2_width_le G v₀ v₁ c₀
    · exact le_trans (clauseWidth_le_length _) (by simp [sC, DAGResStep.clause, cInit])
  have hlast0 : getElem? (steps0.map DAGResStep.clause) (L + 2) = some cInit := by
    dsimp only [steps0]
    rw [List.map_append, List.getElem?_append_right (by rw [hlen_map]; omega)]
    simp [hlen_map, sC, DAGResStep.clause]
  have hpres0 : ∀ i < L, getElem? (steps0.map DAGResStep.clause) i = getElem? (steps.map DAGResStep.clause) i := by
    intro i hi
    dsimp only [steps0]
    rw [List.map_append, List.getElem?_append_left (by rw [hlen_map]; exact hi)]
  cases hrest_rev : rest.reverse with
  | nil =>
      have hnil : rest = [] := List.reverse_eq_nil_iff.mp hrest_rev
      subst hnil
      simp only [List.getLast_singleton] at hlast
      rw [hlast, G.irrefl v₀] at hadj01
      cases hadj01
  | cons lastV revInit =>
      have hrest_eq : rest = revInit.reverse ++ [lastV] := by
        have := congrArg List.reverse hrest_rev
        simpa using this
      have hlastV : v₀ = lastV := by
        have h1 : ((v₁ :: revInit.reverse) ++ [lastV]).getLast (by simp) = lastV :=
          List.getLast_append_singleton (v₁ :: revInit.reverse)
        have h2 : (v₁ :: rest) = (v₁ :: revInit.reverse) ++ [lastV] := by
          rw [hrest_eq]; rfl
        rw [← h1]
        simpa [h2] using hlast.symm
      rcases hlastV with rfl
      have hinit_len : revInit.reverse.length = 2 * r - 1 := by
        have : rest.length = revInit.reverse.length + 1 := by rw [hrest_eq]; simp
        omega
      -- Split `IsWalk G (v₁ :: (revInit.reverse ++ [v₀]))` into `IsWalk G (v₁ :: revInit.reverse)`
      -- and `G.adj uLast v₀ = true` where `uLast = (v₁ :: revInit.reverse).getLast _`.
      have hsplit : IsWalk G (v₁ :: revInit.reverse) ∧
          G.adj ((v₁ :: revInit.reverse).getLast (List.cons_ne_nil _ _)) v₀ = true := by
        rw [hrest_eq] at hwalk1
        have hgen : ∀ (l : List (Fin n)) (v : Fin n), IsWalk G (v :: (l ++ [v₀])) →
            IsWalk G (v :: l) ∧ G.adj ((v :: l).getLast (List.cons_ne_nil _ _)) v₀ = true := by
          intro l
          induction l with
          | nil =>
              intro v hw
              exact ⟨trivial, hw.1⟩
          | cons b bs ih =>
              intro v hw
              rcases hw with ⟨h1, h2⟩
              obtain ⟨hw', ha'⟩ := ih b h2
              refine ⟨⟨h1, hw'⟩, ?_⟩
              simpa [List.getLast_cons (List.cons_ne_nil b bs)] using ha'
        exact hgen revInit.reverse v₁ hwalk1
      set uLast := (v₁ :: revInit.reverse).getLast (List.cons_ne_nil _ _)
      obtain ⟨steps2, idx2, hv2, hw2, hlen2, hlast2, hpres2⟩ :=
        walk_parity_chain G v₀ c₀ v₁ revInit.reverse (flipColor2 c₀) hsplit.1 steps0 hv0 hw0
          (L + 2) hlast0
      have hodd_init : revInit.reverse.length % 2 ≠ 0 := by
        have hpos : 0 < rest.length := by rw [hrest_eq]; simp
        omega
      simp only [hodd_init, ↓reduceIte, flipColor2_flip] at hlast2
      -- Now `steps2` has `[¬x_{v₀, c₀}, x_{uLast, c₀}]` at `idx2`!
      let L2 := steps2.length
      let sEdge : DAGResStep (n * 2) := .axiomClause (edgeAxiom2 G uLast v₀ c₀)
      let sFin : DAGResStep (n * 2) :=
        .resolve (colorVar 2 uLast c₀) idx2 L2 [⟨colorVar 2 v₀ c₀, false⟩]
      let steps3 := steps2 ++ [sEdge, sFin]
      have hlen2_map : (steps2.map DAGResStep.clause).length = L2 := List.length_map _
      have hidx2_lt : idx2 < L2 := by
        by_contra hge
        have hnone : getElem? (steps2.map DAGResStep.clause) idx2 = none :=
          List.getElem?_eq_none (by rw [hlen2_map]; omega)
        rw [hnone] at hlast2; cases hlast2
      have hv3 : dagStepsValid (kColorCNF G 2) [] steps3 = true := by
        dsimp only [steps3]
        rw [dagStepsValid_append_local]
        simp only [hv2, Bool.true_and, List.nil_append, dagStepsValid, Bool.and_eq_true,
          Bool.and_true]
        refine ⟨by simp [sEdge, DAGResStep.isValid, edgeAxiom2_mem G hsplit.2 c₀], ?_⟩
        have hL : getElem? (steps2.map DAGResStep.clause ++ [sEdge.clause]) idx2 =
            some [⟨colorVar 2 v₀ c₀, false⟩, ⟨colorVar 2 uLast c₀, true⟩] := by
          rw [List.getElem?_append_left (by rw [hlen2_map]; exact hidx2_lt), hlast2]
        have hR : getElem? (steps2.map DAGResStep.clause ++ [sEdge.clause]) L2 =
            some (edgeAxiom2 G uLast v₀ c₀) := by
          rw [List.getElem?_append_right (by rw [hlen2_map])]
          simp [hlen2_map, sEdge, DAGResStep.clause]
        simp only [sFin, DAGResStep.isValid, hL, hR, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨by simp, mem_edgeAxiom2_left G uLast v₀ c₀⟩, ?_⟩, ?_⟩
        · intro lt hlt
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
          rcases hlt with rfl | rfl
          · exact Or.inr (by simp)
          · exact Or.inl rfl
        · intro lt hlt
          rcases edgeAxiom2_subset G uLast v₀ c₀ lt hlt with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (by simp)
      have hw3 : ∀ s ∈ steps3, clauseWidth s.clause ≤ 2 := by
        refine dagStepsWidth_le_append hw2 ?_
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact edgeAxiom2_width_le G uLast v₀ c₀
        · exact le_trans (clauseWidth_le_length _) (by simp [sFin, DAGResStep.clause])
      have hr1 : 1 ≤ r := by
        have hpos : 0 < rest.length := by rw [hrest_eq]; simp
        omega
      refine ⟨steps3, L2 + 1, hv3, hw3, ?_, ?_, ?_⟩
      · have hL0 : steps0.length = L + 3 := by simp [steps0, L]
        have hL2 : L2 = L + 3 + 4 * (2 * r - 1) := by
          dsimp only [L2]; rw [hlen2, hL0, hinit_len]
        have hL3 : steps3.length = L2 + 2 := by simp [steps3, L2]
        omega
      · dsimp only [steps3]
        rw [List.map_append, List.getElem?_append_right (by rw [hlen2_map]; omega)]
        simp [hlen2_map, sFin, DAGResStep.clause]
      · intro i hi
        dsimp only [steps3]
        have hi0 : i < steps0.length := by simp [steps0, L]; omega
        have hi2 : i < L2 := by dsimp only [L2]; omega
        rw [List.map_append, List.getElem?_append_left (by rw [hlen2_map]; exact hi2),
          hpres2 i hi0, hpres0 i hi]

/-- Explicit width-`2`, `O(r)`-size `DAGResProof (kColorCNF G 2)` from any odd closed walk of edge
length `2 * r + 1` in `G`. -/
theorem oddClosedWalk_twoColorCNF_dagRes {n : Nat} {G : SimpleGraphSpec n}
    {v₀ : Fin n} {r : Nat} {w : List (Fin n)}
    (_hr : 1 ≤ r) (hwalk : IsWalk G w) (hlen : w.length = 2 * r + 2)
    (hne : w ≠ []) (hhead : w.head hne = v₀) (hlast : w.getLast hne = v₀) :
    ∃ π : DAGResProof (kColorCNF G 2), π.width ≤ 2 ∧ π.size ≤ 16 * r + 11 := by
  match w with
  | [] => exact False.elim (hne rfl)
  | [a] => simp at hlen
  | a :: b :: rest =>
      simp only [List.head_cons] at hhead
      rcases hhead with rfl
      have hrest_len : rest.length = 2 * r := by simp at hlen; omega
      have hlast' : (b :: rest).getLast (List.cons_ne_nil _ _) = a := by
        simpa [List.getLast_cons (List.cons_ne_nil b rest)] using hlast
      let c0 : Fin 2 := ⟨0, by decide⟩
      let c1 : Fin 2 := ⟨1, by decide⟩
      obtain ⟨s1, i0, hv1, hw1, hlen1, hi0, _⟩ :=
        derive_neg_unit_from_odd_walk G a b rest r c0 hwalk hrest_len hlast' [] rfl
          (fun _ h => by cases h)
      obtain ⟨s2, i1, hv2, hw2, hlen2, hi1, hpres2⟩ :=
        derive_neg_unit_from_odd_walk G a b rest r c1 hwalk hrest_len hlast' s1 hv1 hw1
      have hi0_lt : i0 < s1.length := by
        by_contra hge
        have hnone : getElem? (s1.map DAGResStep.clause) i0 = none :=
          List.getElem?_eq_none (by rw [List.length_map]; omega)
        rw [hnone] at hi0; cases hi0
      have hi0_s2 : getElem? (s2.map DAGResStep.clause) i0 = some [⟨colorVar 2 a c0, false⟩] := by
        rw [hpres2 i0 hi0_lt, hi0]
      have hi0_lt2 : i0 < s2.length := by omega
      have hi1_lt2 : i1 < s2.length := by
        by_contra hge
        have hnone : getElem? (s2.map DAGResStep.clause) i1 = none :=
          List.getElem?_eq_none (by rw [List.length_map]; omega)
        rw [hnone] at hi1; cases hi1
      let L := s2.length
      let sT : DAGResStep (n * 2) := .axiomClause (colorTotalityClause 2 a)
      let sR1 : DAGResStep (n * 2) := .resolve (colorVar 2 a c0) L i0 [⟨colorVar 2 a c1, true⟩]
      let sR2 : DAGResStep (n * 2) := .resolve (colorVar 2 a c1) (L + 1) i1 []
      let steps := s2 ++ [sT, sR1, sR2]
      have hL_map : (s2.map DAGResStep.clause).length = L := List.length_map _
      have hv_fin : dagStepsValid (kColorCNF G 2) [] steps = true := by
        dsimp only [steps]
        rw [dagStepsValid_append_local]
        simp only [hv2, Bool.true_and, List.nil_append, dagStepsValid, Bool.and_eq_true,
          Bool.and_true]
        refine ⟨by simp [sT, DAGResStep.isValid, colorTotalityClause_mem_kColorCNF G 2 a], ?_, ?_⟩
        · have hL : getElem? (s2.map DAGResStep.clause ++ [sT.clause]) L =
              some (colorTotalityClause 2 a) := by
            rw [List.getElem?_append_right (by rw [hL_map])]
            simp [hL_map, sT, DAGResStep.clause]
          have hR : getElem? (s2.map DAGResStep.clause ++ [sT.clause]) i0 =
              some [⟨colorVar 2 a c0, false⟩] := by
            rw [List.getElem?_append_left (by rw [hL_map]; exact hi0_lt2), hi0_s2]
          simp only [sR1, DAGResStep.isValid, hL, hR, Bool.and_eq_true, decide_eq_true_eq,
            List.all_eq_true, Bool.or_eq_true]
          refine ⟨⟨⟨List.mem_map.mpr ⟨c0, List.mem_finRange c0, rfl⟩, by simp⟩, ?_⟩, ?_⟩
          · intro lt hlt
            rcases List.mem_map.mp hlt with ⟨d, _, rfl⟩
            fin_cases d
            · exact Or.inl rfl
            · exact Or.inr (by simp [c1])
          · intro lt hlt
            simp only [List.mem_singleton] at hlt
            exact Or.inl hlt
        · have hL : getElem? (s2.map DAGResStep.clause ++ [sT.clause] ++ [sR1.clause]) (L + 1) =
              some [⟨colorVar 2 a c1, true⟩] := by
            rw [List.append_assoc, List.getElem?_append_right (by rw [hL_map]; omega)]
            simp [hL_map, sR1, DAGResStep.clause]
          have hR : getElem? (s2.map DAGResStep.clause ++ [sT.clause] ++ [sR1.clause]) i1 =
              some [⟨colorVar 2 a c1, false⟩] := by
            rw [List.append_assoc, List.getElem?_append_left (by rw [hL_map]; exact hi1_lt2), hi1]
          simp only [sR2, DAGResStep.isValid, hL, hR, Bool.and_eq_true, decide_eq_true_eq,
            List.all_eq_true, Bool.or_eq_true]
          refine ⟨⟨⟨by simp, by simp⟩, ?_⟩, ?_⟩
          · intro lt hlt; simp only [List.mem_singleton] at hlt; exact Or.inl hlt
          · intro lt hlt; simp only [List.mem_singleton] at hlt; exact Or.inl hlt
      have hw_fin : ∀ s ∈ steps, clauseWidth s.clause ≤ 2 := by
        refine dagStepsWidth_le_append hw2 ?_
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        · exact le_trans (clauseWidth_le_length _) (by simp [sT, DAGResStep.clause, colorTotalityClause])
        · exact le_trans (clauseWidth_le_length _) (by simp [sR1, DAGResStep.clause])
        · exact le_trans (clauseWidth_le_length _) (by simp [sR2, DAGResStep.clause])
      have hne_steps : steps ≠ [] := by simp [steps]
      have hlast_steps : (steps.getLast hne_steps).clause = [] := by
        have : steps = (s2 ++ [sT, sR1]) ++ [sR2] := by simp [steps, List.append_assoc]
        simp [this, sR2, DAGResStep.clause]
      let π : DAGResProof (kColorCNF G 2) := ⟨steps, hv_fin, hne_steps, hlast_steps⟩
      refine ⟨π, dagStepsWidth_le_of_all hw_fin, ?_⟩
      change steps.length ≤ 16 * r + 11
      have hlen_s : steps.length = L + 3 := by simp [steps, L]
      have hL_eq : L = 16 * r + 2 := by
        dsimp only [L]; rw [hlen2, hlen1]; simp; omega
      omega

/-- **Sharp `k = 2` Polynomial & Width-`2` `DAGRes` Upper Bound (`twoColorCNF_poly_dagRes`):**
every finite non-`2`-colorable graph `G` on `n` vertices admits a `DAGResProof (kColorCNF G 2)`
of **width at most `2`** and **size at most `16 * n + 11`** (`O(|V|)`). -/
theorem twoColorCNF_poly_dagRes {n : Nat} {G : SimpleGraphSpec n} (hnot : ¬ IsKColorable G 2) :
    ∃ π : DAGResProof (kColorCNF G 2), π.width ≤ 2 ∧ π.size ≤ 16 * n + 11 := by
  obtain ⟨v₀, r, w, hr1, hrn, hwalk, hlen, hne, hhead, hlast⟩ :=
    exists_oddClosedWalk_of_not_twoColorable hnot
  obtain ⟨π, hw, hsz⟩ := oddClosedWalk_twoColorCNF_dagRes hr1 hwalk hlen hne hhead hlast
  exact ⟨π, hw, by omega⟩

/-! ## Section 4: `K_{k+1}` Clique Refutation vs. Locally `k`-Degenerate Sparsity -/

/-- Complete simple graph `K_m` on `m` vertices. -/
def completeGraph (m : Nat) : SimpleGraphSpec m where
  adj := fun u v => decide (u ≠ v)
  symm := fun u v => by by_cases h : u = v <;> simp [h, Ne.symm]
  irrefl := fun u => by simp

/-- Witness that `G` contains an `m`-clique (`K_m` subgraph). -/
def HasClique {n : Nat} (G : SimpleGraphSpec n) (m : Nat) : Prop :=
  ∃ f : Fin m → Fin n, Function.Injective f ∧ ∀ i j : Fin m, i ≠ j → G.adj (f i) (f j) = true

/-- Any graph containing a `(k + 1)`-clique is not `k`-colorable. -/
theorem clique_not_kColorable {n k : Nat} {G : SimpleGraphSpec n} (hcl : HasClique G (k + 1)) :
    ¬ IsKColorable G k := by
  rintro ⟨χ, hχ⟩
  rcases hcl with ⟨f, _, hadj⟩
  have hlt : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun a => χ (f a)) hlt
  exact hχ (f i) (f j) (hadj i j hij) heq

private theorem derivable_index_of_mem {N : Nat} {prev : List (Clause N)} {c : Clause N}
    (h : c ∈ prev) : ∃ i : Nat, prev[i]? = some c := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, List.getElem?_eq_getElem hi⟩

private theorem dagStepsValid_concat {N : Nat} {cnf : CNF N} {prev : List (Clause N)}
    {s₁ s₂ : List (DAGResStep N)}
    (h1 : dagStepsValid cnf prev s₁ = true)
    (h2 : dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂ = true) :
    dagStepsValid cnf prev (s₁ ++ s₂) = true := by
  rw [dagStepsValid_append_local]
  simp [h1, h2]

private theorem dagStepsValid_weaken_extra {N : Nat} {cnf : CNF N} (extra : Lit N)
    {prev : List (Clause N)} {steps : List (DAGResStep N)} :
    ∀ {prev' : List (Clause N)} (idxMap : Nat → Nat),
      (∀ i c, prev[i]? = some c → prev'[idxMap i]? = some (c ++ [extra])) →
      dagStepsValid cnf prev steps = true →
      ∃ steps' : List (DAGResStep N),
        dagStepsValid cnf prev' steps' = true ∧
        steps'.length ≥ steps.length ∧
        (∀ hne : steps ≠ [], ∃ hne' : steps' ≠ [],
          (steps'.getLast hne').clause = (steps.getLast hne).clause ++ [extra]) := by
  induction steps generalizing prev with
  | nil =>
      intro prev' _ _ _
      exact ⟨[], rfl, Nat.le_refl 0, fun hne => False.elim (hne rfl)⟩
  | cons s ss ih =>
      intro prev' idxMap hmap hv
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      obtain ⟨hs_v, hss_v⟩ := hv
      have hemit : ∃ emit : List (DAGResStep N),
          dagStepsValid cnf prev' emit = true ∧
          ∃ hneE : emit ≠ [], (emit.getLast hneE).clause = s.clause ++ [extra] := by
        cases s with
        | axiomClause c =>
            simp only [DAGResStep.isValid, decide_eq_true_eq] at hs_v
            let e1 : DAGResStep N := .axiomClause c
            let e2 : DAGResStep N := .weaken prev'.length (c ++ [extra])
            refine ⟨[e1, e2], ?_, List.cons_ne_nil _ _, rfl⟩
            simp only [dagStepsValid, Bool.and_true, Bool.and_eq_true]
            refine ⟨by simp [e1, DAGResStep.isValid, hs_v], ?_⟩
            have hget : getElem? (prev' ++ [c]) prev'.length = some c := by
              rw [List.getElem?_append_right (Nat.le_refl _)]; simp
            simp only [e1, e2, DAGResStep.clause, DAGResStep.isValid, hget, List.all_eq_true,
              decide_eq_true_eq]
            exact fun x hx => List.mem_append_left _ hx
        | weaken idx c =>
            simp only [DAGResStep.isValid] at hs_v
            cases hget : prev[idx]? with
            | none => rw [hget] at hs_v; cases hs_v
            | some c₀ =>
                rw [hget] at hs_v
                have hget' := hmap idx c₀ hget
                let e : DAGResStep N := .weaken (idxMap idx) (c ++ [extra])
                refine ⟨[e], ?_, List.cons_ne_nil _ _, rfl⟩
                simp only [dagStepsValid, Bool.and_true, e, DAGResStep.isValid, hget',
                  List.all_eq_true, decide_eq_true_eq]
                intro lt hlt
                rcases List.mem_append.mp hlt with h0 | h1
                · have hc0 := (List.all_eq_true.mp hs_v) lt h0
                  exact List.mem_append_left _ (of_decide_eq_true hc0)
                · exact List.mem_append_right _ h1
        | resolve v iL iR c =>
            simp only [DAGResStep.isValid] at hs_v
            cases hL : prev[iL]? with
            | none => rw [hL] at hs_v; cases hs_v
            | some cL =>
                cases hR : prev[iR]? with
                | none => rw [hL, hR] at hs_v; cases hs_v
                | some cR =>
                    rw [hL, hR] at hs_v
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hs_v
                    obtain ⟨⟨⟨hvL, hvR⟩, hallL⟩, hallR⟩ := hs_v
                    have hL' := hmap iL cL hL
                    have hR' := hmap iR cR hR
                    let e : DAGResStep N := .resolve v (idxMap iL) (idxMap iR) (c ++ [extra])
                    refine ⟨[e], ?_, List.cons_ne_nil _ _, rfl⟩
                    simp only [dagStepsValid, Bool.and_true, e, DAGResStep.isValid, hL', hR',
                      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                    refine ⟨⟨⟨List.mem_append_left _ hvL, List.mem_append_left _ hvR⟩, ?_⟩, ?_⟩
                    · intro lt hlt
                      rcases List.mem_append.mp hlt with h0 | h1
                      · rcases hallL lt h0 with rfl | hinc
                        · exact Or.inl rfl
                        · exact Or.inr (List.mem_append_left _ hinc)
                      · exact Or.inr (List.mem_append_right _ h1)
                    · intro lt hlt
                      rcases List.mem_append.mp hlt with h0 | h1
                      · rcases hallR lt h0 with rfl | hinc
                        · exact Or.inl rfl
                        · exact Or.inr (List.mem_append_left _ hinc)
                      · exact Or.inr (List.mem_append_right _ h1)
      obtain ⟨emit, hemit_v, hneE, hlastE⟩ := hemit
      cases ss with
      | nil =>
          refine ⟨emit, hemit_v, ?_, fun _ => ⟨hneE, hlastE⟩⟩
          have hpos : 1 ≤ emit.length := List.length_pos_of_ne_nil hneE
          simpa using hpos
      | cons t ts =>
          let prev2 := prev' ++ emit.map DAGResStep.clause
          let idxMap2 : Nat → Nat := fun i =>
            if i = prev.length then prev'.length + emit.length - 1 else idxMap i
          have hmap2 : ∀ i c, getElem? (prev ++ [s.clause]) i = some c →
              prev2[idxMap2 i]? = some (c ++ [extra]) := by
            intro i c hi
            by_cases heq : i = prev.length
            · subst heq
              rw [List.getElem?_append_right (Nat.le_refl _)] at hi
              simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
              subst hi
              dsimp only [idxMap2, prev2]
              simp only [↓reduceIte]
              have hpos : 0 < emit.length := List.length_pos_of_ne_nil hneE
              rw [List.getElem?_append_right (by omega)]
              have hsub : prev'.length + emit.length - 1 - prev'.length = emit.length - 1 := by omega
              rw [hsub]
              have hlt : emit.length - 1 < (emit.map DAGResStep.clause).length := by
                rw [List.length_map]; omega
              rw [List.getElem?_eq_getElem hlt, List.getElem_map]
              have hgl : emit[emit.length - 1]'(by omega) = emit.getLast hneE :=
                (List.getLast_eq_getElem hneE).symm
              rw [hgl, hlastE]
            · have hilt : i < prev.length := by
                by_contra hge
                have hnone : getElem? (prev ++ [s.clause]) i = none :=
                  List.getElem?_eq_none (by simp; omega)
                rw [hnone] at hi; cases hi
              rw [List.getElem?_append_left hilt] at hi
              dsimp only [idxMap2, prev2]
              simp only [heq, ↓reduceIte]
              have hprev' := hmap i c hi
              have hlt' : idxMap i < prev'.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hprev'
                cases hprev'
              rw [List.getElem?_append_left hlt', hprev']
          obtain ⟨rest', hrest'_v, hrest'_len, hrest'_last⟩ := ih idxMap2 hmap2 hss_v
          obtain ⟨hneR, hlastR⟩ := hrest'_last (List.cons_ne_nil t ts)
          refine ⟨emit ++ rest', dagStepsValid_concat hemit_v hrest'_v, ?_, ?_⟩
          · have hpos : 1 ≤ emit.length := List.length_pos_of_ne_nil hneE
            simp only [List.length_append, List.length_cons] at hrest'_len ⊢
            omega
          · intro _
            refine ⟨by simp [hneR], ?_⟩
            rw [List.getLast_append_of_ne_nil _ hneR, hlastR]
            simp

/-- Recursive `DAGRes` refutation of `m + 1` pairwise adjacent vertices restricted to a duplicate-free
color palette `colors` of size `m`. -/
private theorem clique_palette_refute {n k : Nat} (G : SimpleGraphSpec n) :
    ∀ (m : Nat) (colors : List (Fin k)) (verts : List (Fin n)) (prev : List (Clause (n * k))),
      colors.length = m →
      verts.length = m + 1 →
      verts.Nodup →
      (∀ u ∈ verts, ∀ v ∈ verts, u ≠ v → G.adj u v = true) →
      (∀ v ∈ verts, (colors.map fun c => ⟨colorVar k v c, true⟩) ∈ prev) →
      ∃ steps : List (DAGResStep (n * k)),
        dagStepsValid (kColorCNF G k) prev steps = true ∧
        ∃ hne : steps ≠ [], (steps.getLast hne).clause = [] := by
  intro m
  induction m with
  | zero =>
      intro colors verts prev hclen hvlen _ _ hmem
      have hc0 : colors = [] := List.length_eq_zero_iff.mp hclen
      subst hc0
      match verts with
      | [] => simp at hvlen
      | v :: _ =>
          have hnil_mem : ([] : Clause (n * k)) ∈ prev := by
            simpa using hmem v List.mem_cons_self
          obtain ⟨idx, hidx⟩ := derivable_index_of_mem hnil_mem
          refine ⟨[.weaken idx []], ?_, List.cons_ne_nil _ _, rfl⟩
          simp [dagStepsValid, DAGResStep.isValid, hidx]
  | succ m ih =>
      intro colors verts prev hclen hvlen hnd hadj hmem
      match colors with
      | [] => simp at hclen
      | c0 :: cs =>
          have hcs_len : cs.length = m := by simp at hclen; omega
          -- Helper: for any `v₀ ∈ verts`, derive `cs.map (x_{v₀, ·})` and append to `prev`.
          have hreduce_one : ∀ (v₀ : Fin n) (p : List (Clause (n * k))),
              v₀ ∈ verts →
              (∀ v ∈ verts, ((c0 :: cs).map fun c => ⟨colorVar k v c, true⟩) ∈ p) →
              ∃ steps : List (DAGResStep (n * k)),
                dagStepsValid (kColorCNF G k) p steps = true ∧
                (cs.map fun c => ⟨colorVar k v₀ c, true⟩) ∈
                  p ++ steps.map DAGResStep.clause := by
            intro v₀ p hv₀ hp
            -- First, for every `u ∈ verts.erase v₀`, derive `(cs.map x_{u, ·}) ++ [¬x_{v₀, c0}]`.
            let others := verts.erase v₀
            have hothers_len : others.length = m + 1 := by
              rw [List.length_erase_of_mem hv₀, hvlen]; omega
            have hothers_nd : others.Nodup := hnd.erase v₀
            have hothers_sub : ∀ u ∈ others, u ∈ verts ∧ u ≠ v₀ := fun u hu =>
              ⟨List.mem_of_mem_erase hu, ((List.Nodup.mem_erase_iff hnd).mp hu).1⟩
            -- Build steps deriving `cs(u) ++ [¬x_{v₀, c0}]` for every `u ∈ others`.
            have hbuild_others : ∀ (us : List (Fin n)) (p0 : List (Clause (n * k))),
                (∀ u ∈ us, u ∈ verts ∧ u ≠ v₀) →
                (∀ v ∈ verts, ((c0 :: cs).map fun c => ⟨colorVar k v c, true⟩) ∈ p0) →
                ∃ st : List (DAGResStep (n * k)),
                  dagStepsValid (kColorCNF G k) p0 st = true ∧
                  (∀ u ∈ us, (cs.map (fun c => ⟨colorVar k u c, true⟩) ++
                    [⟨colorVar k v₀ c0, false⟩]) ∈ p0 ++ st.map DAGResStep.clause) := by
              intro us
              induction us with
              | nil =>
                  intro p0 _ _
                  exact ⟨[], rfl, fun _ h => by cases h⟩
              | cons u us' ihu =>
                  intro p0 hus hp0
                  obtain ⟨huV, hune⟩ := hus u List.mem_cons_self
                  have hadj_uv : G.adj u v₀ = true := hadj u huV v₀ hv₀ hune
                  let clE : Clause (n * k) :=
                    if u.val < v₀.val then edgeConflictClause k u v₀ c0
                    else edgeConflictClause k v₀ u c0
                  have hclE_mem : clE ∈ kColorCNF G k := by
                    dsimp only [clE]
                    split_ifs with hlt
                    · exact edgeConflictClause_mem_kColorCNF G k hlt hadj_uv c0
                    · have hgt : v₀.val < u.val := by
                        have : u.val ≠ v₀.val := fun h => hune (Fin.ext h)
                        omega
                      exact edgeConflictClause_mem_kColorCNF G k hgt
                        (by rw [G.symm]; exact hadj_uv) c0
                  obtain ⟨iU, hiU⟩ := derivable_index_of_mem (hp0 u huV)
                  have hiU_lt : iU < p0.length := by
                    by_contra hge
                    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hiU
                    cases hiU
                  let targetU : Clause (n * k) :=
                    cs.map (fun c => ⟨colorVar k u c, true⟩) ++ [⟨colorVar k v₀ c0, false⟩]
                  let s1 : DAGResStep (n * k) := .axiomClause clE
                  let s2 : DAGResStep (n * k) := .resolve (colorVar k u c0) iU p0.length targetU
                  have hv12 : dagStepsValid (kColorCNF G k) p0 [s1, s2] = true := by
                    simp only [dagStepsValid, Bool.and_true, Bool.and_eq_true]
                    refine ⟨by simp [s1, DAGResStep.isValid, hclE_mem], ?_⟩
                    have hL : getElem? (p0 ++ [clE]) iU =
                        some ((c0 :: cs).map fun c => ⟨colorVar k u c, true⟩) := by
                      rw [List.getElem?_append_left hiU_lt, hiU]
                    have hR : getElem? (p0 ++ [clE]) p0.length = some clE := by
                      rw [List.getElem?_append_right (Nat.le_refl _)]; simp
                    simp only [s1, s2, DAGResStep.clause, DAGResStep.isValid, hL, hR,
                      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                    have hmem_u : ⟨colorVar k u c0, false⟩ ∈ clE := by
                      dsimp only [clE]; split_ifs <;> simp [edgeConflictClause]
                    have hsub_clE : ∀ lt ∈ clE,
                        lt = ⟨colorVar k u c0, false⟩ ∨ lt = ⟨colorVar k v₀ c0, false⟩ := by
                      intro lt hlt
                      dsimp only [clE] at hlt
                      split_ifs at hlt <;>
                        simp only [edgeConflictClause, List.mem_cons, List.not_mem_nil, or_false] at hlt
                      · exact hlt
                      · exact hlt.symm
                    refine ⟨⟨⟨by simp, hmem_u⟩, ?_⟩, ?_⟩
                    · intro lt hlt
                      simp only [List.map_cons, List.mem_cons] at hlt
                      rcases hlt with rfl | hrest
                      · exact Or.inl rfl
                      · exact Or.inr (List.mem_append_left _ hrest)
                    · intro lt hlt
                      rcases hsub_clE lt hlt with rfl | rfl
                      · exact Or.inl rfl
                      · exact Or.inr (List.mem_append_right _ (by simp))
                  let p1 := p0 ++ [s1, s2].map DAGResStep.clause
                  obtain ⟨st', hv', hmem'⟩ := ihu p1
                    (fun w hw => hus w (List.mem_cons_of_mem _ hw))
                    (fun v hv => List.mem_append_left _ (hp0 v hv))
                  refine ⟨[s1, s2] ++ st', dagStepsValid_concat hv12 hv', ?_⟩
                  intro w hw
                  rw [List.map_append, ← List.append_assoc]
                  rcases List.mem_cons.mp hw with rfl | hws
                  · exact List.mem_append_left _
                      (List.mem_append_right _ (by simp [s2, DAGResStep.clause, targetU]))
                  · exact hmem' w hws
            obtain ⟨st1, hv1, hmem1⟩ := hbuild_others others p hothers_sub hp
            let p1 := p ++ st1.map DAGResStep.clause
            -- Run IH on `others` with `cs`, starting from `pBase = others.map (cs.map ...)`
            let pBase : List (Clause (n * k)) :=
              others.map fun u => cs.map fun c => ⟨colorVar k u c, true⟩
            have hpBase_mem : ∀ u ∈ others, (cs.map fun c => ⟨colorVar k u c, true⟩) ∈ pBase :=
              fun u hu => List.mem_map.mpr ⟨u, hu, rfl⟩
            obtain ⟨stIH, hvIH, hneIH, hlastIH⟩ := ih cs others pBase hcs_len hothers_len hothers_nd
              (fun u hu v hv hne => hadj u (hothers_sub u hu).1 v (hothers_sub v hv).1 hne)
              hpBase_mem
            -- Map each index `i` of `pBase` to the index of `pBase[i] ++ [¬x_{v₀, c0}]` in `p1`.
            have hexMap : ∀ i : Nat, ∃ j : Nat, ∀ c, pBase[i]? = some c →
                p1[j]? = some (c ++ [⟨colorVar k v₀ c0, false⟩]) := by
              intro i
              cases hget : pBase[i]? with
              | none => exact ⟨0, fun _ h => by cases h⟩
              | some c =>
                  have hc_mem : c ∈ pBase := List.mem_of_getElem? hget
                  rcases List.mem_map.mp hc_mem with ⟨u, hu, rfl⟩
                  obtain ⟨j, hj⟩ := derivable_index_of_mem (hmem1 u hu)
                  exact ⟨j, fun c' hc' => by cases hc'; exact hj⟩
            choose idxMap hidxMap using hexMap
            obtain ⟨stLift, hvLift, _, hlastLift⟩ :=
              dagStepsValid_weaken_extra ⟨colorVar k v₀ c0, false⟩ idxMap
                (fun i c h => hidxMap i c h) hvIH
            obtain ⟨hneLift, hlastLift_eq⟩ := hlastLift hneIH
            rw [hlastIH, List.nil_append] at hlastLift_eq
            -- Now `p1 ++ stLift.map clause` contains `[¬x_{v₀, c0}]` at the last position!
            -- Resolve `((c0 :: cs).map x_{v₀, ·}) ∈ p` with `[¬x_{v₀, c0}]` to get `cs.map x_{v₀, ·}`!
            let p2 := p1 ++ stLift.map DAGResStep.clause
            obtain ⟨iTot, hiTot⟩ := derivable_index_of_mem
              (List.mem_append_left _ (List.mem_append_left _ (hp v₀ hv₀)) :
                ((c0 :: cs).map fun c => ⟨colorVar k v₀ c, true⟩) ∈ p2)
            have hunit_mem : [⟨colorVar k v₀ c0, false⟩] ∈ p2 := by
              refine List.mem_append_right _ ?_
              rw [← hlastLift_eq]
              exact List.mem_map.mpr ⟨stLift.getLast hneLift, List.getLast_mem hneLift, rfl⟩
            obtain ⟨iUnit, hiUnit⟩ := derivable_index_of_mem hunit_mem
            let sRes : DAGResStep (n * k) :=
              .resolve (colorVar k v₀ c0) iTot iUnit (cs.map fun c => ⟨colorVar k v₀ c, true⟩)
            have hvRes : dagStepsValid (kColorCNF G k) p2 [sRes] = true := by
              dsimp only [dagStepsValid, sRes, DAGResStep.isValid]
              rw [hiTot, hiUnit]
              simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true]
              refine ⟨⟨⟨by simp, by simp⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
              · simp only [List.map_cons, List.mem_cons] at hlt
                rcases hlt with rfl | hr
                · exact Or.inl rfl
                · exact Or.inr hr
              · simp only [List.mem_singleton] at hlt
                exact Or.inl hlt
            refine ⟨(st1 ++ stLift) ++ [sRes], ?_, ?_⟩
            · exact dagStepsValid_concat (dagStepsValid_concat hv1 hvLift) (by
                simpa [p2, p1, List.map_append, List.append_assoc] using hvRes)
            · rw [List.map_append, List.map_append, ← List.append_assoc, ← List.append_assoc]
              exact List.mem_append_right _ (by simp [sRes, DAGResStep.clause])
          -- Now apply `hreduce_one` to the first `m + 1` vertices of `verts` (`verts.take (m + 1)`).
          let subVerts := verts.take (m + 1)
          have hsub_len : subVerts.length = m + 1 := by
            rw [List.length_take, hvlen]; omega
          have hsub_nd : subVerts.Nodup := hnd.sublist (List.take_sublist _ _)
          have hsub_in : ∀ v ∈ subVerts, v ∈ verts := fun v hv =>
            List.mem_of_mem_take hv
          have hreduce_all : ∀ (us : List (Fin n)) (p0 : List (Clause (n * k))),
              (∀ u ∈ us, u ∈ verts) →
              (∀ v ∈ verts, ((c0 :: cs).map fun c => ⟨colorVar k v c, true⟩) ∈ p0) →
              ∃ st : List (DAGResStep (n * k)),
                dagStepsValid (kColorCNF G k) p0 st = true ∧
                ∀ u ∈ us, (cs.map fun c => ⟨colorVar k u c, true⟩) ∈
                  p0 ++ st.map DAGResStep.clause := by
            intro us
            induction us with
            | nil => intro p0 _ _; exact ⟨[], rfl, fun _ h => by cases h⟩
            | cons u us' ihu =>
                intro p0 hus hp0
                obtain ⟨st1, hv1, hu1⟩ := hreduce_one u p0 (hus u List.mem_cons_self) hp0
                let p1 := p0 ++ st1.map DAGResStep.clause
                obtain ⟨st2, hv2, hus2⟩ := ihu p1
                  (fun w hw => hus w (List.mem_cons_of_mem _ hw))
                  (fun v hv => List.mem_append_left _ (hp0 v hv))
                refine ⟨st1 ++ st2, dagStepsValid_concat hv1 hv2, ?_⟩
                intro w hw
                rw [List.map_append, ← List.append_assoc]
                rcases List.mem_cons.mp hw with rfl | hrest
                · exact List.mem_append_left _ hu1
                · exact hus2 w hrest
          obtain ⟨stAll, hvAll, hmemAll⟩ := hreduce_all subVerts prev hsub_in hmem
          obtain ⟨stFin, hvFin, hneFin, hlastFin⟩ :=
            ih cs subVerts (prev ++ stAll.map DAGResStep.clause) hcs_len hsub_len hsub_nd
              (fun u hu v hv hne => hadj u (hsub_in u hu) v (hsub_in v hv) hne) hmemAll
          refine ⟨stAll ++ stFin, dagStepsValid_concat hvAll hvFin, by simp [hneFin], ?_⟩
          rw [List.getLast_append_of_ne_nil _ hneFin]
          exact hlastFin

/-- Constructive `DAGRes` refutation of `kColorCNF G k` whenever `G` contains a `(k + 1)`-clique. -/
theorem clique_kColorCNF_dagRes {n k : Nat} {G : SimpleGraphSpec n} (hcl : HasClique G (k + 1)) :
    Nonempty (DAGResProof (kColorCNF G k)) := by
  rcases hcl with ⟨f, hfinj, hadj⟩
  let verts : List (Fin n) := (List.finRange (k + 1)).map f
  have hv_len : verts.length = k + 1 := by simp [verts, List.length_finRange]
  have hv_nd : verts.Nodup := (List.nodup_finRange (k + 1)).map hfinj
  have hv_adj : ∀ u ∈ verts, ∀ v ∈ verts, u ≠ v → G.adj u v = true := by
    intro u hu v hv hne
    rcases List.mem_map.mp hu with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hv with ⟨j, _, rfl⟩
    exact hadj i j (fun hij => hne (congrArg f hij))
  -- First introduce all `k + 1` vertex-totality axioms for `verts`.
  let initSteps : List (DAGResStep (n * k)) := verts.map fun v => .axiomClause (colorTotalityClause k v)
  have hinit_v : dagStepsValid (kColorCNF G k) [] initSteps = true := by
    suffices h : ∀ (vs : List (Fin n)) (p : List (Clause (n * k))),
        dagStepsValid (kColorCNF G k) p (vs.map fun v => .axiomClause (colorTotalityClause k v)) = true from
      h verts []
    intro vs
    induction vs with
    | nil => intro p; rfl
    | cons v ws ih =>
        intro p
        simp [dagStepsValid, DAGResStep.isValid, colorTotalityClause_mem_kColorCNF, ih]
  have hinit_mem : ∀ v ∈ verts, ((List.finRange k).map fun c => ⟨colorVar k v c, true⟩) ∈
      initSteps.map DAGResStep.clause := by
    intro v hv
    refine List.mem_map.mpr ⟨.axiomClause (colorTotalityClause k v),
      List.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩
  obtain ⟨st, hv, hne, hlast⟩ :=
    clique_palette_refute G k (List.finRange k) verts (initSteps.map DAGResStep.clause)
      List.length_finRange hv_len hv_nd hv_adj hinit_mem
  refine ⟨⟨initSteps ++ st, dagStepsValid_concat hinit_v (by simpa using hv), by simp [hne], ?_⟩⟩
  rw [List.getLast_append_of_ne_nil _ hne]
  exact hlast

/-- Constructive `DAGRes` refutation of `kColorCNF (completeGraph (k + 1)) k` (`K_{k+1}`). -/
theorem completeGraph_kColorCNF_dagRes (k : Nat) :
    Nonempty (DAGResProof (kColorCNF (completeGraph (k + 1)) k)) :=
  clique_kColorCNF_dagRes ⟨id, Function.injective_id, fun i j hij => by
    simp [completeGraph, hij]⟩

/-- Induced vertex degree of `v` inside a vertex subset `U : Finset (Fin n)`. -/
def inducedDeg {n : Nat} (G : SimpleGraphSpec n) (U : Finset (Fin n)) (v : Fin n) : Nat :=
  (U.filter fun u => G.adj v u = true).card

/-- A graph `G` is `k`-degenerate up to scale `s` when every nonempty vertex subset `U` of size
`≤ s` contains a vertex of induced degree strictly less than `k`. -/
def IsKDegenerateUpTo {n : Nat} (G : SimpleGraphSpec n) (s k : Nat) : Prop :=
  ∀ U : Finset (Fin n), 1 ≤ U.card → U.card ≤ s → ∃ v ∈ U, inducedDeg G U v < k

/-- Greedy `k`-degeneracy local colorability: if `G` is `k`-degenerate up to scale `s`, then
every induced subgraph `G[U]` with `|U| ≤ s` admits a proper `k`-coloring. -/
theorem kDegenerate_implies_local_kColorable {n s k : Nat} {G : SimpleGraphSpec n}
    (hk : 1 ≤ k) (hdeg : IsKDegenerateUpTo G s k) :
    ∀ U : Finset (Fin n), U.card ≤ s → ∃ χ : Fin n → Fin k, IsProperOn G U χ := by
  classical
  intro U hUs
  induction hm : U.card using Nat.strong_induction_on generalizing U with
  | _ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · refine ⟨fun _ => ⟨0, hk⟩, fun u hu => ?_⟩
        rw [Finset.card_eq_zero.mp hm] at hu
        exact False.elim (Finset.notMem_empty u hu)
      · obtain ⟨v, hvU, hvdeg⟩ := hdeg U (by omega) (by omega)
        let U' := U.erase v
        have hU'card : U'.card = m - 1 := by
          rw [Finset.card_erase_of_mem hvU, hm]
        obtain ⟨χ', hχ'⟩ := ih (m - 1) (by omega) U' (by omega) hU'card
        let nbrsU := U.filter fun u => G.adj v u = true
        let usedColors : Finset (Fin k) := nbrsU.image χ'
        have hused_lt : usedColors.card < Fintype.card (Fin k) := by
          calc usedColors.card ≤ nbrsU.card := Finset.card_image_le
            _ = inducedDeg G U v := rfl
            _ < k := hvdeg
            _ = Fintype.card (Fin k) := (Fintype.card_fin k).symm
        have hex_free : ∃ c : Fin k, c ∉ usedColors := by
          by_contra hall
          have hsub : (Finset.univ : Finset (Fin k)) ⊆ usedColors := by
            intro c _
            by_contra hc
            exact hall ⟨c, hc⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_univ] at hle
          omega
        obtain ⟨c₀, hc₀⟩ := hex_free
        refine ⟨fun w => if w = v then c₀ else χ' w, ?_⟩
        intro u hu w hw hadj
        by_cases huv : u = v
        · rcases huv with rfl
          have hwv : w ≠ u := fun h => by
            rcases h with rfl
            rw [G.irrefl w] at hadj
            cases hadj
          simp only [↓reduceIte, hwv]
          intro heq
          apply hc₀
          exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hadj⟩, heq.symm⟩
        · by_cases hwv : w = v
          · rcases hwv with rfl
            simp only [huv, ↓reduceIte]
            intro heq
            apply hc₀
            have hadj' : G.adj w u = true := by rw [G.symm]; exact hadj
            exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hadj'⟩, heq⟩
          · simp only [huv, hwv, ↓reduceIte]
            exact hχ' u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) hadj

/-- Structural contrast: if every induced subgraph of `G` of size `≤ s` is `k`-colorable and
`k + 1 ≤ s`, then `G` contains no `(k + 1)`-clique. -/
theorem locallyKColorable_no_clique {n s k : Nat} {G : SimpleGraphSpec n}
    (hs : k + 1 ≤ s)
    (hloc : ∀ U : Finset (Fin n), U.card ≤ s → ∃ χ : Fin n → Fin k, IsProperOn G U χ) :
    ¬ HasClique G (k + 1) := by
  classical
  rintro ⟨f, hfinj, hadj⟩
  let U : Finset (Fin n) := Finset.univ.image f
  have hUcard : U.card = k + 1 := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨χ, hχ⟩ := hloc U (by omega)
  have hlt : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun a => χ (f a)) hlt
  have hiU : f i ∈ U := Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hjU : f j ∈ U := Finset.mem_image_of_mem f (Finset.mem_univ j)
  exact hχ (f i) hiU (f j) hjU (hadj i j hij) heq

end PNP.GraphKColoringCNFCore
