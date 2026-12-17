/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Berczi22UniqueKeyHornCore
import PNP.Berczi22HypergraphAndImplicantsCore
import PNP.Berczi22SubmodularDiodeAndVCTheorem

/-!
# Atlas: Unique Key Horn Functions (`Bérczi et al. 2022`)

Zero-Mathlib (`Init`-only) synthesis atlas integrating the complete formalization of Kristóf
Bérczi, Endre Boros, Ondřej Čepek, Petr Kučera, and Kazuhisa Makino, *"Unique key Horn functions"*
(*Theoretical Computer Science* **922**:170–178, 2022, `doi:10.1016/j.tcs.2022.04.022`;
`arXiv:2002.06964v1`, excluding Sections 3.3 and 3.4).

## Structure

1. **Concrete Falsification & Sharpness Witnesses (`Section 1`):**
   - `theorem9_tautology_counterexample`: `(x_0 ∨ ¬x_0) ∧ x_1 ∧ ¬x_1` is unsatisfiable yet its
     `3n + m + 1`-vertex graph `satGraph` is not unique-key, proving the tautology-free CNF guard
     in Theorem 9 is necessary.
   - `theorem11_sharpness_witnesses`: explicit sharpness of Theorem 11 on `P_4` (bipartite with a
     perfect-matching subgraph yet `E(P_4)` is not a matching and not unique-key), `K_3`
     (non-bipartite unique-key graph), and `K_2 + K_1` (bipartite matching edge set with an
     isolated vertex that is not unique-key).
   - `theorem18_diode_gadget_witness`: concrete `11`-vertex diode gadget for `n = 2`,
     `Φ_diode = [({0} → 1)]` with positive thresholds, size-`1` key lifting, size-`1` gadget-vertex
     target projection (`{w^C_0} ↦ {0}`), and one-way diode blocking (`{1}` is not a target set).
2. **Unified Paper Suites & Master Atlas (`Section 2`):**
   - `UniqueKeyHornHypergraphSuite` (`minKeys_keyHornCNF`, `fcClosure_eq_closureFn`, `Lemma 1`,
     `Lemmas 2–4`, `Theorem 5`, `Corollary 6`).
   - `UniqueKeyGraphSuite` (`Theorem 8`, `Theorem 9`, `Corollary 10`, `Theorem 11`).
   - `KeyEnumerationAndTSSSuite` (`Lemma 15`, `Theorem 16`, `Theorem 17`, `Theorem 18`,
     `Corollary 19`).
   - `Berczi22FalsificationAndWitnessSuite` (all 5 guard/sharpness witnesses plus the concrete
     Theorem 18 diode gadget witness).
   - `Berczi22UniqueKeyHornAtlas` & `berczi22_unique_key_horn_atlas`.
-/

set_option autoImplicit false

namespace PNP.UniqueKeyHornBerczi22Atlas

open PNP.Berczi22UniqueKeyHornCore
open PNP.Berczi22HypergraphAndImplicantsCore
open PNP.Berczi22SubmodularDiodeAndVCTheorem

/-! ## Section 1: Concrete Falsification & Sharpness Witnesses -/

/-- Unsatisfiable CNF `(x_0 ∨ ¬x_0) ∧ x_1 ∧ ¬x_1` containing a tautological clause. -/
def tautCounterCNF : CNF 2 :=
  [[(⟨0, by omega⟩, true), (⟨0, by omega⟩, false)],
   [(⟨1, by omega⟩, true)],
   [(⟨1, by omega⟩, false)]]

/-- Maximal independent set `{y_0, y_1, C_0}` of `satGraph tautCounterCNF` refuting uniqueness. -/
def tautCounterMIS : Mask (3 * 2 + tautCounterCNF.length + 1) :=
  fun u => decide (u.val = 2 ∨ u.val = 5 ∨ u.val = 6)

/-- **Tautology-Free Guard Necessity (`Theorem 9` Counterexample):**
`tautCounterCNF` is unsatisfiable and violates `IsTautologyFree`, and its reduction graph
`satGraph tautCounterCNF` is NOT a unique-key graph (certified by `verifyUKGRefutation` on
`I = {y_0, y_1, C_0}` and `v = y_0`). -/
theorem theorem9_tautology_counterexample :
    ¬ IsSatCNF tautCounterCNF ∧
    ¬ IsTautologyFree tautCounterCNF ∧
    ¬ IsUniqueKeyHypergraph (graphEdges (satGraph tautCounterCNF)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨α, hα⟩
    cases h1 : α ⟨1, by omega⟩ <;> simp [tautCounterCNF, evalCNF, evalClause, evalLit] at hα
  · intro ht
    exact ht [(⟨0, by omega⟩, true), (⟨0, by omega⟩, false)] (by simp [tautCounterCNF])
      ⟨0, by omega⟩ ⟨by simp, by simp⟩
  · exact (corollary10_coNP_completeness (satGraph tautCounterCNF)
      (satGraph_hasEdge tautCounterCNF (Or.inl (by omega)))).1.mpr
      ⟨⟨tautCounterMIS, auxV ⟨0, by omega⟩⟩, by decide⟩

/-- The `4`-vertex path graph `P_4` (`0 - 1 - 2 - 3`). -/
def path4Graph : Graph 4 where
  adj u v := decide ((u.val + 1 = v.val) ∨ (v.val + 1 = u.val))
  symm := by decide
  loopless := by decide

/-- The `3`-vertex complete graph (triangle) `K_3`. -/
def triangleGraph : Graph 3 where
  adj u v := decide (u ≠ v)
  symm := by decide
  loopless := by decide

/-- The `3`-vertex graph `K_2 + K_1` consisting of one edge `0 - 1` and isolated vertex `2`. -/
def k2PlusK1Graph : Graph 3 where
  adj u v := decide ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))
  symm := by decide
  loopless := by decide

/-- **Theorem 11 Sharpness Witnesses (`P_4`, `K_3`, `K_2 + K_1`):**
1. `P_4` is bipartite without isolated vertices and contains a perfect matching (`{01, 23}`), yet
   `E(P_4)` is not a matching and `P_4` is not a unique-key graph.
2. `K_3` is non-bipartite without isolated vertices and not a matching, yet `K_3` IS a unique-key
   graph (proving bipartiteness is necessary in Theorem 11).
3. `K_2 + K_1` is bipartite with a matching edge set `{01}` and an isolated vertex `2`, yet
   `K_2 + K_1` is not a unique-key graph (proving `NoIsolated` is sharp). -/
theorem theorem11_sharpness_witnesses :
    (IsBipartite path4Graph (fun u => decide (u.val % 2 = 0)) (fun u => decide (u.val % 2 = 1)) ∧
      NoIsolated path4Graph ∧
      (path4Graph.adj ⟨0, by omega⟩ ⟨1, by omega⟩ = true ∧
        path4Graph.adj ⟨2, by omega⟩ ⟨3, by omega⟩ = true) ∧
      ¬ IsPerfectMatchingGraph path4Graph ∧
      ¬ IsUniqueKeyHypergraph (graphEdges path4Graph)) ∧
    ((∀ A B : Mask 3, ¬ IsBipartite triangleGraph A B) ∧
      NoIsolated triangleGraph ∧
      ¬ IsPerfectMatchingGraph triangleGraph ∧
      IsUniqueKeyHypergraph (graphEdges triangleGraph)) ∧
    (IsBipartite k2PlusK1Graph (maskSingle ⟨0, by omega⟩) (maskCompl (maskSingle ⟨0, by omega⟩)) ∧
      graphHasEdge k2PlusK1Graph ∧
      ¬ NoIsolated k2PlusK1Graph ∧
      ¬ IsPerfectMatchingGraph k2PlusK1Graph ∧
      ¬ IsUniqueKeyHypergraph (graphEdges k2PlusK1Graph)) := by
  have hp4_bip : IsBipartite path4Graph (fun u => decide (u.val % 2 = 0))
      (fun u => decide (u.val % 2 = 1)) :=
    ⟨by funext u; revert u; decide, by decide, by decide⟩
  have hp4_noiso : NoIsolated path4Graph := by unfold NoIsolated; decide
  have hp4_notpm : ¬ IsPerfectMatchingGraph path4Graph := fun hpm => by
    rcases hpm ⟨1, by omega⟩ with ⟨u, _, huniq⟩
    have h0 := huniq ⟨0, by omega⟩ rfl
    have h2 := huniq ⟨2, by omega⟩ rfl
    have h' : (0 : Nat) = 2 := congrArg Fin.val (h0.trans h2.symm); omega
  have hp4_notuk : ¬ IsUniqueKeyHypergraph (graphEdges path4Graph) := fun huk =>
    hp4_notpm ((theorem11_bipartite_unique_key_iff (by omega) path4Graph hp4_bip hp4_noiso).mp huk)
  have hk3_notbip : ∀ A B : Mask 3, ¬ IsBipartite triangleGraph A B := fun A B ⟨hB, hA, hBi⟩ => by
    have hneq : ∀ u v : Fin 3, u ≠ v → A u = true → A v = false := fun u v hne hu => by
      cases hv : A v with
      | false => rfl
      | true => have hf := hA u v hu hv; simp [triangleGraph, hne] at hf
    have hneqB : ∀ u v : Fin 3, u ≠ v → A u = false → A v = true := fun u v hne hu => by
      cases hv : A v with
      | true => rfl
      | false =>
          have hf := hBi u v (by rw [hB]; simp [maskCompl, hu]) (by rw [hB]; simp [maskCompl, hv])
          simp [triangleGraph, hne] at hf
    cases h0 : A ⟨0, by omega⟩ with
    | true =>
        have h1 := hneq ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) h0
        have h2 := hneq ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) h0
        have h2t := hneqB ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) h1
        rw [h2] at h2t; cases h2t
    | false =>
        have h1 := hneqB ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) h0
        have h2 := hneqB ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) h0
        have h2f := hneq ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) h1
        rw [h2] at h2f; cases h2f
  have hk3_noiso : NoIsolated triangleGraph := by unfold NoIsolated; decide
  have hk3_notpm : ¬ IsPerfectMatchingGraph triangleGraph := fun hpm => by
    rcases hpm ⟨0, by omega⟩ with ⟨u, _, huniq⟩
    have h1 := huniq ⟨1, by omega⟩ rfl
    have h2 := huniq ⟨2, by omega⟩ rfl
    have h' : (1 : Nat) = 2 := congrArg Fin.val (h1.trans h2.symm); omega
  have hk3_uk : IsUniqueKeyHypergraph (graphEdges triangleGraph) := by
    rw [theorem8_unique_key_graph_iff triangleGraph ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide⟩]
    intro I hI v hvI
    let u : Fin 3 := ⟨(v.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
    have huv : u ≠ v := fun h => by have h' : (v.val + 1) % 3 = v.val := congrArg Fin.val h; omega
    have hadj : triangleGraph.adj u v = true := by simp [triangleGraph, huv]
    have huI : I u = false := by
      cases h : I u with
      | false => rfl | true => have hf := hI.1 u v h hvI; rw [hadj] at hf; cases hf
    refine ⟨u, hvI, huI, hadj, fun w hwI _ => ?_⟩
    by_cases hwv : w = v
    · exact hwv
    · exfalso; have hf := hI.1 w v hwI hvI; simp [triangleGraph, hwv] at hf
  have hk21_bip : IsBipartite k2PlusK1Graph (maskSingle ⟨0, by omega⟩)
      (maskCompl (maskSingle ⟨0, by omega⟩)) := ⟨rfl, by decide, by decide⟩
  have hk21_notnoiso : ¬ NoIsolated k2PlusK1Graph := by unfold NoIsolated; decide
  have hk21_notpm : ¬ IsPerfectMatchingGraph k2PlusK1Graph := fun hpm =>
    hk21_notnoiso fun v => let ⟨u, hu, _⟩ := hpm v; ⟨u, hu⟩
  have hk21_notuk : ¬ IsUniqueKeyHypergraph (graphEdges k2PlusK1Graph) :=
    (corollary10_coNP_completeness k2PlusK1Graph ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide⟩).1.mpr
      ⟨⟨fun u => decide (u.val = 0 ∨ u.val = 2), ⟨2, by omega⟩⟩, by decide⟩
  exact ⟨⟨hp4_bip, hp4_noiso, ⟨by decide, by decide⟩, hp4_notpm, hp4_notuk⟩,
    ⟨hk3_notbip, hk3_noiso, hk3_notpm, hk3_uk⟩,
    ⟨hk21_bip, ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide⟩, hk21_notnoiso, hk21_notpm, hk21_notuk⟩⟩

/-- Concrete `1`-clause pure Horn CNF `Φ_diode = [({0} → 1)]` on `2` variables for Theorem 18. -/
def diodeExCNF : PureHornCNF 2 :=
  [⟨maskSingle ⟨0, by omega⟩, ⟨1, by omega⟩⟩]

/-- Single-vertex target set `S = {w^C_0}` inside the body diode of `diodeGraph diodeExCNF`. -/
def diodeExBodyWTarget : Mask (diodeVertCount diodeExCNF) :=
  maskSingle (encodeDiodeVert diodeExCNF
    (.bodyDiode ⟨0, by decide⟩ ⟨0, by omega⟩ (by decide) .w))

/-- **Concrete Theorem 18 Diode Gadget Witness (`n = 2`, `11` vertices):**
For `Φ_diode = [({0} → 1)]`:
1. `IsDiodeValidCNF diodeExCNF` holds, `diodeVertCount diodeExCNF = 11`, and all thresholds are
   positive (`≥ 1`).
2. Key `K = {0}` lifts via `liftKeyToDiode` to a target set of size `1`.
3. Non-variable gadget singleton `S = {w^C_0}` is a target set whose projection is key `{0}` of
   size `1`.
4. One-way diode blocking: `{1}` is NOT a target set of `(diodeGraph diodeExCNF, diodeThresh)`. -/
theorem theorem18_diode_gadget_witness :
    IsDiodeValidCNF diodeExCNF ∧
    diodeVertCount diodeExCNF = 11 ∧
    (∀ u : Fin (diodeVertCount diodeExCNF), 1 ≤ diodeThresh diodeExCNF u) ∧
    (IsTargetSet (diodeGraph diodeExCNF) (diodeThresh diodeExCNF)
        (liftKeyToDiode diodeExCNF (maskSingle ⟨0, by omega⟩)) ∧
      maskCard (liftKeyToDiode diodeExCNF (maskSingle ⟨0, by omega⟩)) = 1) ∧
    (IsTargetSet (diodeGraph diodeExCNF) (diodeThresh diodeExCNF) diodeExBodyWTarget ∧
      projDiodeTarget diodeExCNF diodeExBodyWTarget = maskSingle ⟨0, by omega⟩ ∧
      isKeyCNF diodeExCNF (projDiodeTarget diodeExCNF diodeExBodyWTarget) ∧
      maskCard (projDiodeTarget diodeExCNF diodeExBodyWTarget) = 1) ∧
    ¬ IsTargetSet (diodeGraph diodeExCNF) (diodeThresh diodeExCNF)
        (liftKeyToDiode diodeExCNF (maskSingle ⟨1, by omega⟩)) := by
  have hval : IsDiodeValidCNF diodeExCNF := by
    intro c hc; simp only [diodeExCNF, List.mem_singleton] at hc; subst hc; decide
  have h18 := theorem18_minKey_to_minTSS hval
  have hkey0 : isKeyCNF diodeExCNF (maskSingle ⟨0, by omega⟩) := by
    funext v; revert v; decide
  have hlift := h18.2.1 (maskSingle ⟨0, by omega⟩) hkey0
  have hcard0 : maskCard (maskSingle (n := 2) ⟨0, by omega⟩) = 1 := maskCard_single _
  have htsW : IsTargetSet (diodeGraph diodeExCNF) (diodeThresh diodeExCNF) diodeExBodyWTarget := by
    funext u; revert u; decide
  have hprojW : projDiodeTarget diodeExCNF diodeExBodyWTarget = maskSingle ⟨0, by omega⟩ := by
    funext v; revert v; decide
  have hnot1 : ¬ IsTargetSet (diodeGraph diodeExCNF) (diodeThresh diodeExCNF)
      (liftKeyToDiode diodeExCNF (maskSingle ⟨1, by omega⟩)) := fun hts => by
    have hkey1 := (h18.2.2.1 _ hts).1
    have h0 := congrFun hkey1 ⟨0, by omega⟩
    have hproj1 : projDiodeTarget diodeExCNF
        (liftKeyToDiode diodeExCNF (maskSingle ⟨1, by omega⟩)) = maskSingle ⟨1, by omega⟩ := by
      funext v; revert v; decide
    rw [hproj1] at h0
    have hfalse : fcClosure diodeExCNF (maskSingle ⟨1, by omega⟩) ⟨0, by omega⟩ = false := by
      decide
    rw [hfalse] at h0; cases h0
  exact ⟨hval, by decide, h18.1, ⟨hlift.1, hlift.2.trans hcard0⟩,
    ⟨htsW, hprojW, (h18.2.2.1 _ htsW).1, hprojW ▸ hcard0⟩, hnot1⟩

/-! ## Section 2: Unified Paper Suites & Master Atlas -/

/-- Suite 1: Pure Horn foundations, hypergraph duality, and unique-key characterization (§2). -/
structure UniqueKeyHornHypergraphSuite : Prop where
  -- Forward chaining equals semantic closure (`fcClosure = closureFn`).
  fcClosure_eq : type_of% @fcClosure_eq_closureFn
  -- Pure Horn CNF embedding into general CNF preserves truth tables.
  pureHorn_to_cnf : type_of% @evalCNF_pureHornCNFToCNF
  -- Key-Horn minimal key identity `K(Φ_ℬ) = ℬ` (with `ℬ ≠ ∅` guard).
  minKeys_keyHorn : type_of% @minKeys_keyHornCNF
  -- Involution `(ℬ^d)^d = ℬ` on Sperner hypergraphs.
  minTrans_involution : type_of% @minTrans_minTrans_eq
  -- Union preservation `⋃ (ℬ^d) = ⋃ ℬ` on Sperner hypergraphs.
  unionFam_dual : type_of% @unionFam_minTrans_eq
  -- Lemma 1 (Seymour): `(ℬ_S)^d = (ℬ^d)^S`.
  lem1_restrict : type_of% @lemma1_seymour_restrict
  -- Lemma 1 (Seymour): `(ℬ^S)^d = (ℬ^d)_S`.
  lem1_project : type_of% @lemma1_seymour_project
  -- Lemma 2: characterization of `K(h) ≠ ℬ` for `h ≤ Φ_ℬ`.
  lem2_key_ne : type_of% @lemma2_key_ne_iff
  -- Lemma 3: characterization of `K(h) = ℬ` via `v ∉ ⋃(ℬ^{V \ A})`.
  lem3_key_eq : type_of% @lemma3_key_eq_iff
  -- Lemma 3 (nontrivial form): characterization over nontrivial implicates `v ∉ A`.
  lem3_key_eq_nontriv : type_of% @lemma3_key_eq_nontrivial_iff
  -- Lemma 4: characterization of safe additional clauses `Ψ(ℬ)`.
  lem4_safe_clauses : type_of% @lemma4_safe_clauses_iff
  -- Theorem 5: master unique-key hypergraph characterization via `ℬ^d`.
  thm5_unique_key : type_of% @theorem5_unique_key_hypergraph_iff
  -- Corollary 6: cuts of a loopless finite matroid (`n > 0`) form a unique-key hypergraph.
  cor6_matroid_cuts : type_of% @corollary6_matroid_cuts_unique_key

/-- Suite 2: Unique-key graphs, `co-NP`-completeness, and bipartite dichotomy (§3.1–§3.2). -/
structure UniqueKeyGraphSuite : Prop where
  -- Theorem 8: individual-neighbor MIS characterization (with `E ≠ ∅` guard).
  thm8_ukg_iff : type_of% @theorem8_unique_key_graph_iff
  -- Theorem 9: `3n + m + 1`-vertex `UNSAT → UniqueKeyGraph` reduction (tautology-free guard).
  thm9_unsat_red : type_of% @theorem9_unsat_iff_unique_key_graph
  -- Corollary 10: computable `O(n^2)` `co-NP` verifier and Karp reduction.
  cor10_coNP : type_of% @corollary10_coNP_completeness
  -- Theorem 11: bipartite isolated-free unique-key dichotomy (`E` is a perfect matching).
  thm11_bipartite : type_of% @theorem11_bipartite_unique_key_iff

/-- Suite 3: Key enumeration, `Min-TSS ↔ Min-Key` reductions, and TSS enumeration (§4.1). -/
structure KeyEnumerationAndTSSSuite : Prop where
  -- Lemma 15: strong connectivity of the minimal-key digraph via disjoint layers & base-`(n+1)` potential.
  lem15_strong_conn : type_of% @lemma15_key_digraph_strongly_connected
  -- Theorem 16: executable LIFO DFS polynomial-delay minimal-key enumeration.
  thm16_key_enum : type_of% @theorem16_poly_delay_key_enumeration
  -- Theorem 17: exact `Min-TSS → Min-Key` reduction with `|Ψ_G| ≤ n · n^c` size bound.
  thm17_tss_to_key : type_of% @theorem17_minTSS_to_minKey
  -- Theorem 18: exact `n + ∑(4|A| + 5)`-vertex `Min-Key → Min-TSS` diode reduction.
  thm18_key_to_tss : type_of% @theorem18_minKey_to_minTSS
  -- Corollary 19: polynomial-delay minimal target-set enumeration for constant thresholds.
  cor19_tss_enum : type_of% @corollary19_poly_delay_min_tss_enumeration

/-- Suite 4: All five falsification/sharpness witnesses plus concrete Theorem 18 diode witness. -/
structure Berczi22FalsificationAndWitnessSuite : Prop where
  -- Witness 1: empty-family guard necessity (`K(Φ_∅) = {V} ≠ ∅`).
  ce_empty_fam : type_of% @minKeys_keyHornCNF_empty_refutation
  -- Witness 2: non-matroidal unique-key hypergraph `ℬ = {12, 13, 14, 234}`.
  witness_nonmatroid : type_of% @nonMatroidFam_strictness_witness
  -- Witness 3: cyclic `V \ L_i` layer typo refutation for Lemma 15 (`a → b, b → a`).
  ce_lemma15_layer : type_of% @lemma15_layer_typo_refutation
  -- Witness 4: tautological UNSAT counterexample to unguarded Theorem 9.
  ce_thm9_tautology : type_of% @theorem9_tautology_counterexample
  -- Witness 5: Theorem 11 sharpness witnesses (`P_4`, `K_3`, `K_2 + K_1`).
  witness_thm11_sharp : type_of% @theorem11_sharpness_witnesses
  -- Witness 6: concrete `11`-vertex Theorem 18 diode gadget witness (`Φ = [({0} → 1)]`).
  witness_thm18_diode : type_of% @theorem18_diode_gadget_witness

/-- Unified master record combining all suites of Bérczi et al. (TCS 2022). -/
structure Berczi22UniqueKeyHornAtlas : Prop where
  -- Section 2: pure Horn foundations, hypergraph duality, and unique-key hypergraphs.
  hypergraphs : UniqueKeyHornHypergraphSuite
  -- Sections 3.1–3.2: unique-key graphs, `co-NP`-completeness, and bipartite dichotomy.
  graphs : UniqueKeyGraphSuite
  -- Section 4.1: key digraph connectivity, key/TSS enumeration, and `Min-TSS ↔ Min-Key` reductions.
  enumAndTSS : KeyEnumerationAndTSSSuite
  -- Complete suite of falsification guards, strictness witnesses, and concrete diode witness.
  witnesses : Berczi22FalsificationAndWitnessSuite

/-- **Master Atlas Theorem (`berczi22_unique_key_horn_atlas`):**
complete zero-Mathlib kernel-checked synthesis of Bérczi, Boros, Čepek, Kučera, and Makino,
*"Unique key Horn functions"* (*TCS* 922:170–178, 2022, excluding Sections 3.3 and 3.4). -/
theorem berczi22_unique_key_horn_atlas : Berczi22UniqueKeyHornAtlas where
  hypergraphs :=
    { fcClosure_eq := @fcClosure_eq_closureFn
      pureHorn_to_cnf := @evalCNF_pureHornCNFToCNF
      minKeys_keyHorn := @minKeys_keyHornCNF
      minTrans_involution := @minTrans_minTrans_eq
      unionFam_dual := @unionFam_minTrans_eq
      lem1_restrict := @lemma1_seymour_restrict
      lem1_project := @lemma1_seymour_project
      lem2_key_ne := @lemma2_key_ne_iff
      lem3_key_eq := @lemma3_key_eq_iff
      lem3_key_eq_nontriv := @lemma3_key_eq_nontrivial_iff
      lem4_safe_clauses := @lemma4_safe_clauses_iff
      thm5_unique_key := @theorem5_unique_key_hypergraph_iff
      cor6_matroid_cuts := @corollary6_matroid_cuts_unique_key }
  graphs :=
    { thm8_ukg_iff := @theorem8_unique_key_graph_iff
      thm9_unsat_red := @theorem9_unsat_iff_unique_key_graph
      cor10_coNP := @corollary10_coNP_completeness
      thm11_bipartite := @theorem11_bipartite_unique_key_iff }
  enumAndTSS :=
    { lem15_strong_conn := @lemma15_key_digraph_strongly_connected
      thm16_key_enum := @theorem16_poly_delay_key_enumeration
      thm17_tss_to_key := @theorem17_minTSS_to_minKey
      thm18_key_to_tss := @theorem18_minKey_to_minTSS
      cor19_tss_enum := @corollary19_poly_delay_min_tss_enumeration }
  witnesses :=
    { ce_empty_fam := @minKeys_keyHornCNF_empty_refutation
      witness_nonmatroid := @nonMatroidFam_strictness_witness
      ce_lemma15_layer := @lemma15_layer_typo_refutation
      ce_thm9_tautology := @theorem9_tautology_counterexample
      witness_thm11_sharp := @theorem11_sharpness_witnesses
      witness_thm18_diode := @theorem18_diode_gadget_witness }

end PNP.UniqueKeyHornBerczi22Atlas
