/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ExpanderOddMatchingResLB
import PNP.RRefExponentialLowerBound
import PNP.QueryTFNPAndReductionsCore

/-!
# Exponential `DAGRes` Lower Bound for the Complete-Graph Perfect Matching Principle `PM_{2n+1}`

This module proves that every general (DAG-like) resolution refutation of the perfect matching
principle on the complete graph `K_{2n+1}` (`completeOddPM n`) has size `2^{Ω(n)}`, the
exponential lower bound of Razborov (2004) for `PM_{2n+1}`.

**Why the direct width argument fails.** `cnfWidth (completeOddPM n) = 2 * n`
(`PNP.PerfectMatchingPrincipleCore.completeOddPM_cnfWidth`): the vertex clauses of `K_{2n+1}` are
as wide as the linear width lower bounds one can hope to prove, so the Ben-Sasson–Wigderson
inequality `2 ^ ((w - w₀) ^ 2 / (8 N)) ≤ S` gives nothing with `w₀ = 2n` (`completeOddPM_bsw_gap`
records the initial width that the deficiency `w - w₀` must overcome).

**How the bound is obtained here.** Instead of Razborov's pseudo-width method, this module uses a
restriction argument that only needs the bounded-degree expander bound of
`PNP.ExpanderOddMatchingResLB`:

1. **Edge-deletion restriction (`Section 1`):** for every simple graph `H` on the same vertex set,
   setting every edge of `K_{|V(H)|}` outside `H` to `false` and renaming the remaining edges onto
   `H` maps `pmCNF (completeGraph |V(H)|)` into a formula whose every surviving clause contains a
   clause of `pmCNF H`. With `restrictRenameProof` (size non-increasing) and `dagResSubsume`
   (size doubling), every refutation of `PM` on the complete graph of size `S` yields a refutation
   of `pmCNF H` of size `≤ 2 S` (`pm_complete_restrict`).
2. **`PM_{2n+1}` lower bound (`Section 2`):** taking `H = expanderOddGraph n`, the odd bipartite
   expander on `2n + 1` vertices, gives for all `n ≥ 6400000` and every `π : DAGResProof
   (completeOddPM n)` the bound `2 ^ (n / 150000000000000) ≤ 2 * π.size`
   (`completeOddPM_dagRes_exp_lb`), and the same for tree-like refutations.
3. **`PPA` bridge (`Section 3`):** for a `Lonely` instance `x : Fin (2n + 1) → Fin (2n + 1)` the
   pairing assignment `pairingAssign x` (edge `{u, w}` is chosen iff `x u = w ∧ x w = u`) falsifies
   only vertex clauses, exactly at the lonely vertices (`pm_falsified_clause_is_lonely`); hence the
   unsatisfiability of `PM_{2n+1}` reproves the totality of the `PPA`-complete problem `Lonely`
   (`lonely_total_via_pm`). On the `PPP` side, `PNP.PerfectMatchingPrincipleCore` shows that
   `pmCNF` of an odd bipartite graph is literally the bijective graph pigeonhole formula.

Scope note: the bound proved here is Razborov's `2^{Ω(n)}` lower bound for `PM_{2n+1}` on the
complete graph, with an explicit (very small) constant inherited from the expander construction.
Razborov's stronger statements for arbitrary graphs in terms of their matching structure, and the
pseudo-width technique itself, are not formalized.

## References

- Alexander A. Razborov (2004), *"Resolution lower bounds for perfect matching principles"*,
  J. Comput. Syst. Sci. 69(1), 3–27.
- Eli Ben-Sasson and Avi Wigderson (2001), *"Short proofs are narrow — resolution made simple"*,
  J. ACM 48(2), 149–169.
- Christos H. Papadimitriou (1994), *"On the complexity of the parity argument and other
  inefficient proofs of existence"*, J. Comput. Syst. Sci. 48(3), 498–532.
-/

set_option maxHeartbeats 800000

namespace PNP.RazborovCompletePMResLB

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OntoAndBijectivePHPCore
open PNP.GraphBijectivePHPExpanderResLB
open PNP.PerfectMatchingPrincipleCore
open PNP.ExpanderOddMatchingResLB
open PNP.RRefExponentialLowerBound (clauseSat restrictLit restrictClause restrictRenameProof)
open PNP.QueryTFNP (lonelyPaired lonely_total)

/-! ## Section 1: Unordered Edges, Simple Graphs, and the Edge-Deletion Restriction -/

/-- Two ordered endpoint pairs describe the same unordered edge. -/
def SameEnds {k : Nat} (p q : Fin k × Fin k) : Prop :=
  p = q ∨ (p.1 = q.2 ∧ p.2 = q.1)

/-- `SameEnds` is decidable. -/
instance instDecidableSameEnds {k : Nat} (p q : Fin k × Fin k) : Decidable (SameEnds p q) := by
  unfold SameEnds
  infer_instance

/-- `SameEnds` is symmetric. -/
theorem SameEnds.symm {k : Nat} {p q : Fin k × Fin k} : SameEnds p q → SameEnds q p
  | Or.inl h => Or.inl h.symm
  | Or.inr ⟨h1, h2⟩ => Or.inr ⟨h2.symm, h1.symm⟩

/-- `SameEnds` is transitive. -/
theorem SameEnds.trans {k : Nat} {p q r : Fin k × Fin k} :
    SameEnds p q → SameEnds q r → SameEnds p r := by
  rintro (rfl | ⟨h1, h2⟩) (rfl | ⟨h3, h4⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨h3, h4⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl (Prod.ext (h1.trans h4) (h2.trans h3))

/-- Edges with the same unordered endpoints are incident to the same vertices. -/
theorem SameEnds.mem_iff {k : Nat} {p q : Fin k × Fin k} (h : SameEnds p q) (v : Fin k) :
    (p.1 = v ∨ p.2 = v) ↔ (q.1 = v ∨ q.2 = v) := by
  rcases h with rfl | ⟨h1, h2⟩
  · exact Iff.rfl
  · rw [h1, h2]
    exact Or.comm

/-- A graph is simple when distinct edges have distinct unordered endpoint pairs. -/
def IsSimpleGraph (H : TseitinGraph) : Prop :=
  ∀ f₁ f₂ : Fin H.numE, SameEnds (H.endpoints f₁) (H.endpoints f₂) → f₁ = f₂

/-- The complete graph `K_k` is simple. -/
theorem completeGraph_simple (k : Nat) : IsSimpleGraph (completeGraph k) :=
  fun _ _ h => completeGraph_unordered_inj h

/-- Odd bipartite graphs `bipartiteOddGraph H` are simple. -/
theorem bipartiteOddGraph_simple {L R : Nat} (H : BipartitePHPGraph L R) :
    IsSimpleGraph (bipartiteOddGraph H) := by
  intro f₁ f₂ h
  change SameEnds (Fin.castAdd R (H.src f₁), Fin.natAdd L (H.dst f₁))
    (Fin.castAdd R (H.src f₂), Fin.natAdd L (H.dst f₂)) at h
  rcases h with h | ⟨h1, _⟩
  · have hs := congrArg (fun p => p.1.val) h
    have hd := congrArg (fun p => p.2.val) h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hs hd
    exact H.src_dst_inj (Fin.ext hs) (Fin.ext (by omega))
  · have hv := congrArg Fin.val h1
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    have := (H.src f₁).isLt
    omega

/-- Search for an edge of `H` with unordered endpoints `p`. -/
def findHEdge (H : TseitinGraph) (p : Fin H.numV × Fin H.numV) : Option (Fin H.numE) :=
  (List.finRange H.numE).find? fun f => decide (SameEnds (H.endpoints f) p)

/-- A found edge has the requested unordered endpoints. -/
theorem findHEdge_spec {H : TseitinGraph} {p : Fin H.numV × Fin H.numV} {f : Fin H.numE}
    (h : findHEdge H p = some f) : SameEnds (H.endpoints f) p :=
  of_decide_eq_true (List.find?_eq_some_iff_append.mp h).1

/-- In a simple graph the search returns exactly the edge with the requested endpoints. -/
theorem findHEdge_of_simple {H : TseitinGraph} (hs : IsSimpleGraph H)
    {p : Fin H.numV × Fin H.numV} {f : Fin H.numE} (hf : SameEnds (H.endpoints f) p) :
    findHEdge H p = some f := by
  cases h : findHEdge H p with
  | none =>
      exfalso
      exact (List.find?_eq_none.mp h f (List.mem_finRange f)) (decide_eq_true hf)
  | some f' => rw [hs f' f ((findHEdge_spec h).trans hf.symm)]

/-- Every edge of `H` has a copy in `K_{|V(H)|}`. -/
theorem exists_completeEdge_sameEnds (H : TseitinGraph) (f : Fin H.numE) :
    ∃ e : Fin (completeGraph H.numV).numE,
      SameEnds ((completeGraph H.numV).endpoints e) (H.endpoints f) := by
  rcases lt_or_gt_of_ne (H.no_self_loop f) with hlt | hgt
  · exact ⟨completeEdgeOf _ _ hlt, Or.inl (completeEdgeOf_endpoints _ _ hlt)⟩
  · have hep := completeEdgeOf_endpoints (k := H.numV) _ _ hgt
    exact ⟨completeEdgeOf _ _ hgt, Or.inr ⟨congrArg Prod.fst hep, congrArg Prod.snd hep⟩⟩

/-- Renaming of edges of `K_{|V(H)|}` onto the matching edge of `H` (if any). -/
def pmRestrictRen (H : TseitinGraph) (e : Fin (completeGraph H.numV).numE) : Option (Fin H.numE) :=
  findHEdge H ((completeGraph H.numV).endpoints e)

/-- Restriction setting every edge of `K_{|V(H)|}` outside `H` to `false`. -/
def pmRestrictRho (H : TseitinGraph) (e : Fin (completeGraph H.numV).numE) : Option Bool :=
  match pmRestrictRen H e with
  | some _ => none
  | none => some false

/-- An edge not set to `false` by the restriction is renamed onto an edge of `H`. -/
theorem ren_of_rho_ne (H : TseitinGraph) (e : Fin (completeGraph H.numV).numE)
    (h : pmRestrictRho H e ≠ some false) :
    ∃ f, pmRestrictRen H e = some f ∧ pmRestrictRho H e = none := by
  cases hr : pmRestrictRen H e with
  | none => exact absurd (by simp only [pmRestrictRho, hr]) h
  | some f => exact ⟨f, rfl, by simp only [pmRestrictRho, hr]⟩

/-- A literal on a free, renamed variable survives the restriction. -/
theorem mem_restrictClause_of {N N' : Nat} {ρ : Fin N → Option Bool} {ren : Fin N → Option (Fin N')}
    {c : Clause N} {lt : Lit N} {y : Fin N'} (hlt : lt ∈ c) (hρ : ρ lt.var = none)
    (hr : ren lt.var = some y) : (⟨y, lt.sign⟩ : Lit N') ∈ restrictClause ρ ren c :=
  List.mem_filterMap.mpr ⟨lt, hlt, by simp only [restrictLit, hρ, hr]⟩

/-- The restricted complete-graph formula: surviving clauses after restriction and renaming. -/
def pmRestrictedCNF (H : TseitinGraph) : CNF H.numE :=
  ((pmCNF (completeGraph H.numV)).filter fun c => !clauseSat (pmRestrictRho H) c).map
    (restrictClause (pmRestrictRho H) (pmRestrictRen H))

/-- **Every surviving clause contains a clause of `pmCNF H`** (for simple `H`). -/
theorem pmRestrict_subsume (H : TseitinGraph) (hs : IsSimpleGraph H) :
    ∀ c'' ∈ pmRestrictedCNF H, ∃ d ∈ pmCNF H, ∀ l ∈ d, l ∈ c'' := by
  intro c'' hc''
  obtain ⟨c, hcf, rfl⟩ := List.mem_map.mp hc''
  obtain ⟨hc, hns⟩ := List.mem_filter.mp hcf
  have hns' : clauseSat (pmRestrictRho H) c = false := by simpa using hns
  rcases mem_pmCNF_iff.mp hc with ⟨v, rfl⟩ | ⟨v, hcv⟩
  · refine ⟨pmVertexClause H v, pmVertexClause_mem H v, ?_⟩
    intro l hl
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hl
    obtain ⟨e, he⟩ := exists_completeEdge_sameEnds H f
    have hren : pmRestrictRen H e = some f := findHEdge_of_simple hs he.symm
    have hρ : pmRestrictRho H e = none := by simp only [pmRestrictRho, hren]
    have hemem : (⟨e, true⟩ : Lit _) ∈ pmVertexClause (completeGraph H.numV) v := by
      refine List.mem_map.mpr ⟨e, ?_, rfl⟩
      exact mem_incEdges_iff.mpr ((he.mem_iff v).mpr (mem_incEdges_iff.mp hf))
    exact mem_restrictClause_of hemem hρ hren
  · obtain ⟨e₁, e₂, rfl, he₁, he₂, hne⟩ := mem_pairwiseNegClauses_shape hcv
    have hne' := hne (incEdges_nodup _ v)
    have hsat : pmRestrictRho H e₁ ≠ some false ∧ pmRestrictRho H e₂ ≠ some false := by
      simp only [clauseSat, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne] at hns'
      exact hns'
    obtain ⟨f₁, hr₁, hρ₁⟩ := ren_of_rho_ne H e₁ hsat.1
    obtain ⟨f₂, hr₂, hρ₂⟩ := ren_of_rho_ne H e₂ hsat.2
    have hS₁ := findHEdge_spec hr₁
    have hS₂ := findHEdge_spec hr₂
    have hf₁ : f₁ ∈ incEdges H v :=
      mem_incEdges_iff.mpr ((hS₁.mem_iff v).mpr (mem_incEdges_iff.mp he₁))
    have hf₂ : f₂ ∈ incEdges H v :=
      mem_incEdges_iff.mpr ((hS₂.mem_iff v).mpr (mem_incEdges_iff.mp he₂))
    have hfne : f₁ ≠ f₂ := by
      intro heq
      subst heq
      exact hne' (completeGraph_unordered_inj (hS₁.symm.trans hS₂))
    have hm₁ : (⟨f₁, false⟩ : Lit H.numE) ∈ restrictClause (pmRestrictRho H) (pmRestrictRen H)
        [⟨e₁, false⟩, ⟨e₂, false⟩] := mem_restrictClause_of List.mem_cons_self hρ₁ hr₁
    have hm₂ : (⟨f₂, false⟩ : Lit H.numE) ∈ restrictClause (pmRestrictRho H) (pmRestrictRen H)
        [⟨e₁, false⟩, ⟨e₂, false⟩] :=
      mem_restrictClause_of (List.mem_cons_of_mem _ List.mem_cons_self) hρ₂ hr₂
    rcases pair_mem_pairwiseNegClauses hf₁ hf₂ hfne with h | h
    · refine ⟨_, pmExclusionClause_mem H h, fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact hm₁
      · rw [List.mem_singleton.mp hl']
        exact hm₂
    · refine ⟨_, pmExclusionClause_mem H h, fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact hm₂
      · rw [List.mem_singleton.mp hl']
        exact hm₁

/-- **Edge-deletion restriction for perfect matching refutations (`pm_complete_restrict`):** for
every simple graph `H`, every `DAGRes` refutation of `PM` on `K_{|V(H)|}` of size `S` yields a
`DAGRes` refutation of `pmCNF H` of size `≤ 2 S`. -/
theorem pm_complete_restrict (H : TseitinGraph) (hs : IsSimpleGraph H)
    (π : DAGResProof (pmCNF (completeGraph H.numV))) :
    ∃ π' : DAGResProof (pmCNF H), π'.size ≤ 2 * π.size := by
  have htot : ∀ x, pmRestrictRho H x = none → (pmRestrictRen H x).isSome = true := by
    intro x hx
    cases hr : pmRestrictRen H x with
    | none => simp only [pmRestrictRho, hr, reduceCtorEq] at hx
    | some _ => rfl
  have hax : ∀ c ∈ pmCNF (completeGraph H.numV), clauseSat (pmRestrictRho H) c = true ∨
      restrictClause (pmRestrictRho H) (pmRestrictRen H) c ∈ pmRestrictedCNF H := by
    intro c hc
    cases hsat : clauseSat (pmRestrictRho H) c
    · exact Or.inr (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [hsat]⟩, rfl⟩)
    · exact Or.inl rfl
  obtain ⟨pr, hpr, _⟩ := restrictRenameProof (pmRestrictRho H) (pmRestrictRen H) htot hax π
  refine ⟨dagResSubsume (pmRestrict_subsume H hs) pr, ?_⟩
  rw [dagResSubsume_size]
  omega

/-- Size lower bounds for `pmCNF H` transfer to `PM` on `K_{|V(H)|}`, up to a factor `2`. -/
theorem pm_complete_size_lb_of_subgraph (H : TseitinGraph) (hs : IsSimpleGraph H) {B : Nat}
    (hlb : ∀ π' : DAGResProof (pmCNF H), B ≤ π'.size)
    (π : DAGResProof (pmCNF (completeGraph H.numV))) : B ≤ 2 * π.size := by
  obtain ⟨π', hπ'⟩ := pm_complete_restrict H hs π
  exact le_trans (hlb π') hπ'

/-! ## Section 2: The `2^{Ω(n)}` `DAGRes` Lower Bound for `PM_{2n+1}` on `K_{2n+1}` -/

/-- **Initial width of `PM_{2n+1}`:** the BSW deficiency `w - cnfWidth` has to overcome the linear
initial width `2n`, so `bsw_dag_width_to_size` cannot be applied directly on `K_{2n+1}`. -/
theorem completeOddPM_bsw_gap (n : Nat) (π : DAGResProof (completeOddPM n)) :
    cnfWidth (completeOddPM n) = 2 * n ∧ π.width - cnfWidth (completeOddPM n) = π.width - 2 * n :=
  ⟨completeOddPM_cnfWidth n, by rw [completeOddPM_cnfWidth]⟩

/-- **Razborov's exponential lower bound for `PM_{2n+1}` (`completeOddPM_dagRes_exp_lb`):** for every
`n ≥ 6400000`, every `DAGRes` refutation `π` of the complete-graph perfect matching principle on
`K_{2n+1}` satisfies `2 ^ (n / 150000000000000) ≤ 2 * π.size`. -/
theorem completeOddPM_dagRes_exp_lb {n : Nat} (hn : 6400000 ≤ n)
    (π : DAGResProof (completeOddPM n)) : 2 ^ (n / expGraphResConst) ≤ 2 * π.size := by
  have key : ∀ π : DAGResProof (pmCNF (completeGraph (expanderOddGraph n).numV)),
      2 ^ (n / expGraphResConst) ≤ 2 * π.size :=
    pm_complete_size_lb_of_subgraph (expanderOddGraph n) (bipartiteOddGraph_simple _)
      (expanderOddPM_dagRes_exp_lb hn).2
  rw [expanderOddGraph_numV] at key
  exact key π

/-- Halved form: `2 ^ (n / 150000000000000 - 1) ≤ π.size` for every refutation of `PM_{2n+1}`. -/
theorem completeOddPM_dagRes_exp_lb' {n : Nat} (hn : 6400000 ≤ n)
    (π : DAGResProof (completeOddPM n)) : 2 ^ (n / expGraphResConst - 1) ≤ π.size := by
  have h := completeOddPM_dagRes_exp_lb hn π
  rcases Nat.eq_zero_or_pos (n / expGraphResConst) with h0 | hpos
  · rw [h0]
    exact π.one_le_size
  · have hsplit : 2 ^ (n / expGraphResConst) = 2 * 2 ^ (n / expGraphResConst - 1) := by
      rw [← Nat.pow_succ']
      congr 1
      omega
    omega

/-- Tree-like refutations of `PM_{2n+1}` satisfy the same exponential bound. -/
theorem completeOddPM_treeRes_exp_lb {n : Nat} (hn : 6400000 ≤ n)
    (t : TreeResProof (completeOddPM n)) : 2 ^ (n / expGraphResConst) ≤ 2 * t.tree.size := by
  obtain ⟨π, hπ, _⟩ := treeRes_embeds_in_dagRes t
  exact le_trans (completeOddPM_dagRes_exp_lb hn π) (Nat.mul_le_mul_left 2 hπ)

/-! ## Section 3: The `PPA` Bridge: `Lonely` from `PM_{2n+1}` -/

/-- Endpoints of an edge of `K_k`, typed as a pair of vertices of `Fin k`. -/
abbrev kEnds {k : Nat} (e : Fin (completeGraph k).numE) : Fin k × Fin k :=
  (completeGraph k).endpoints e

/-- Pairing assignment of a `Lonely` instance: edge `{u, w}` of `K_{2n+1}` is chosen iff
`x u = w` and `x w = u`. -/
def pairingAssign {n : Nat} (x : Fin (2 * n + 1) → Fin (2 * n + 1)) :
    Assignment (completeGraph (2 * n + 1)).numE := fun e =>
  decide (x (kEnds e).1 = (kEnds e).2 ∧ x (kEnds e).2 = (kEnds e).1)

/-- A vertex clause is satisfied by the pairing assignment iff the vertex is mutually paired. -/
theorem pairingAssign_vertex_iff {n : Nat} (x : Fin (2 * n + 1) → Fin (2 * n + 1))
    (v : Fin (completeGraph (2 * n + 1)).numV) :
    (pmVertexClause (completeGraph (2 * n + 1)) v).eval (pairingAssign x) = true ↔
      lonelyPaired x v = true := by
  rw [pmVertexClause_eval_iff]
  simp only [lonelyPaired, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, hae⟩
    have hp : x (kEnds e).1 = (kEnds e).2 ∧ x (kEnds e).2 = (kEnds e).1 := of_decide_eq_true hae
    have hne : (kEnds e).1 ≠ (kEnds e).2 := (completeGraph (2 * n + 1)).no_self_loop e
    rcases mem_incEdges_iff.mp he with h | h
    · have h' : (kEnds e).1 = v := h
      subst h'
      rw [hp.1]
      exact ⟨Ne.symm hne, hp.2⟩
    · have h' : (kEnds e).2 = v := h
      subst h'
      rw [hp.2]
      exact ⟨hne, hp.1⟩
  · rintro ⟨hne, hxx⟩
    rcases lt_or_gt_of_ne (Ne.symm hne) with hlt | hgt
    · have hep : kEnds (completeEdgeOf v (x v) hlt) = (v, x v) := completeEdgeOf_endpoints _ _ hlt
      refine ⟨completeEdgeOf v (x v) hlt, ?_, ?_⟩
      · exact mem_incEdges_iff.mpr (Or.inl (congrArg Prod.fst hep))
      · show decide (x (kEnds _).1 = (kEnds _).2 ∧ x (kEnds _).2 = (kEnds _).1) = true
        rw [hep]
        exact decide_eq_true ⟨rfl, hxx⟩
    · have hep : kEnds (completeEdgeOf (x v) v hgt) = (x v, v) := completeEdgeOf_endpoints _ _ hgt
      refine ⟨completeEdgeOf (x v) v hgt, ?_, ?_⟩
      · exact mem_incEdges_iff.mpr (Or.inr (congrArg Prod.snd hep))
      · show decide (x (kEnds _).1 = (kEnds _).2 ∧ x (kEnds _).2 = (kEnds _).1) = true
        rw [hep]
        exact decide_eq_true ⟨hxx, rfl⟩

/-- The pairing assignment never falsifies an exclusion clause: a vertex has at most one partner. -/
theorem pairingAssign_exclusion {n : Nat} (x : Fin (2 * n + 1) → Fin (2 * n + 1))
    (v : Fin (completeGraph (2 * n + 1)).numV) :
    (pairwiseNegClauses (incEdges (completeGraph (2 * n + 1)) v)).eval (pairingAssign x) = true := by
  refine pairwiseNegClauses_eval_of_unique (incEdges_nodup _ v) fun e₁ he₁ e₂ he₂ h₁ h₂ => ?_
  -- Both edges join `v` to its unique partner `x v`.
  have hpartner : ∀ e, e ∈ incEdges (completeGraph (2 * n + 1)) v → pairingAssign x e = true →
      SameEnds (kEnds e) (v, x v) := by
    intro e he hpe
    have hp : x (kEnds e).1 = (kEnds e).2 ∧ x (kEnds e).2 = (kEnds e).1 := of_decide_eq_true hpe
    rcases mem_incEdges_iff.mp he with h | h
    · have h' : (kEnds e).1 = v := h
      refine Or.inl (Prod.ext h' ?_)
      show (kEnds e).2 = x v
      rw [← h', hp.1]
    · have h' : (kEnds e).2 = v := h
      refine Or.inr ⟨?_, h'⟩
      show (kEnds e).1 = x v
      rw [← h', hp.2]
  exact completeGraph_unordered_inj ((hpartner e₁ he₁ h₁).trans (hpartner e₂ he₂ h₂).symm)

/-- **Falsified clauses are lonely vertices (`pm_falsified_clause_is_lonely`):** every clause of
`PM_{2n+1}` falsified by the pairing assignment of `x` is the vertex clause of a vertex that is a
solution of the `Lonely` instance `x`. -/
theorem pm_falsified_clause_is_lonely {n : Nat} (x : Fin (2 * n + 1) → Fin (2 * n + 1))
    (c : Clause (completeGraph (2 * n + 1)).numE) (hc : c ∈ completeOddPM n)
    (hf : c.eval (pairingAssign x) = false) :
    ∃ v : Fin (completeGraph (2 * n + 1)).numV, c = pmVertexClause (completeGraph (2 * n + 1)) v ∧
      lonelyPaired x v = false := by
  rcases mem_pmCNF_iff.mp hc with ⟨v, rfl⟩ | ⟨v, hcv⟩
  · refine ⟨v, rfl, ?_⟩
    cases hl : lonelyPaired x v
    · rfl
    · rw [(pairingAssign_vertex_iff x v).mpr hl] at hf
      cases hf
  · exfalso
    have h := (CNF.eval_eq_true_iff _ _).mp (pairingAssign_exclusion x v) c hcv
    rw [h] at hf
    cases hf

/-- **`Lonely` totality from `PM_{2n+1}` (`lonely_total_via_pm`):** the unsatisfiability of the
complete-graph perfect matching principle yields a lonely vertex for every `x`; this is an
independent proof of the totality of the `PPA`-complete problem `Lonely`. -/
theorem lonely_total_via_pm {n : Nat} (x : Fin (2 * n + 1) → Fin (2 * n + 1)) :
    ∃ v : Fin (2 * n + 1), lonelyPaired x v = false := by
  have hu := completeOddPM_unsat n (pairingAssign x)
  have hex : ∃ c ∈ completeOddPM n, c.eval (pairingAssign x) = false := by
    by_contra hno
    have hall : (completeOddPM n).eval (pairingAssign x) = true :=
      (CNF.eval_eq_true_iff _ _).mpr fun c hc => by
        cases h : c.eval (pairingAssign x)
        · exact absurd ⟨c, hc, h⟩ hno
        · rfl
    rw [hall] at hu
    cases hu
  obtain ⟨c, hc, hf⟩ := hex
  obtain ⟨v, _, hv⟩ := pm_falsified_clause_is_lonely x c hc hf
  exact ⟨v, hv⟩

/-- `lonely_total_via_pm` agrees with the library totality proof `lonely_total`. -/
theorem lonely_total_two_proofs {n : Nat} (x : Fin (2 * n + 1) → Fin (2 * n + 1)) :
    (∃ v, lonelyPaired x v = false) ∧ (∃ v, lonelyPaired x v = false) :=
  ⟨lonely_total_via_pm x, lonely_total x⟩

end PNP.RazborovCompletePMResLB
