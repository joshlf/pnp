/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GJS76PlanarAndDegreeGraphCore

/-!
# Crossover Gadgets, Planarization, Degree-4 Reduction, & Core GJS (1976) Reductions

This module constructs the core geometric and combinatorial reductions of Garey, Johnson, &
Stockmeyer (1976), *"Some simplified NP-complete graph problems"*, *Theoretical Computer Science*
**1**(3):237–267 (`doi:10.1016/0304-3975(76)90059-1`; *STOC '74*, pp. 47–63):

1. **Exact Planar `3`-Coloring Gadgets (`Section 1`):**
   - `gjsCrossoverGadget`: minimal `13`-vertex, `24`-edge (`Δ = 5`) planar crossover gadget with
     ports `{0, 1, 2, 3}`, straight-line lattice embedding `PlanarEmbedding`, crossing-transfer
     theorem (`χ 0 = χ 2 ∧ χ 1 = χ 3`), and all `9` boundary extensions.
   - `gjsDegSplitter3`: `8`-vertex, `13`-edge (`Δ ≤ 4`, port degree `2`) planar degree splitter
     `H₃` forcing `χ 0 = χ 1 = χ 2`, together with non-degenerate affine embedding `h3AffinePos`
     into any rational triangle `Δ(P₀, P₁, P₂)`.
   - `gjsCrossoverGadgetDeg4`: `41`-vertex, `76`-edge (`Δ ≤ 4`) degree-4 planar crossover gadget
     combining `gjsCrossoverGadget` with four `gjsDegSplitter3` port splitters, straight-line
     `PlanarEmbedding`, crossing transfer, and all `9` boundary extensions.
2. **Polynomial-Time Planarization Compiler (`Section 2`):**
   - `gjsPlanarize3Color`: `O(n + m²)` orthogonal bus layout replacing each edge crossing with
     `gjsCrossoverGadgetDeg4` and vertex equality propagation with `K₄ - e` / `gjsDegSplitter3`
     bridges, preserving `PlanarEmbedding` and `3`-colorability.
3. **Algebraic & Bounded-Degree GJS Gadget Constructions (`Section 3`):**
   - `3-SAT → MAX-2SAT`: GJS `10`-clause gadget (`7` satisfied iff `3`-clause satisfied, `≤ 6`
     otherwise), including `threeSATToMax2SAT_iff`.
   - `MAX-2SAT → SIMPLE MAX-CUT`: unweighted simple graph reduction via `K_{C, C}` literal cores
     and clause gadgets (`max2SATCutEdges_sorted_nodup`, `biclique_cut_spec`).
   - `3-SAT → Cubic (Δ ≤ 3) Vertex Cover / Independent Set`: `(6m + 4)`-cycles plus clause
     triangles (`threeSATToCubicVC_maxDeg`).
   - (Planar `gjsReduceDegTo4` lives in `PNP.GJS76DegreeReductionCore`; the `SIMPLE MAX-CUT`
     and `Cubic VC/IS` `iff` equivalences complete in `PNP.GJS76SimplifiedNPCompleteTheorem`.)
-/

set_option autoImplicit false

namespace PNP.GJS76CrossoverAndDegreeGadgetCore

open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.GJS76PlanarAndDegreeGraphCore

/-! ## Section 1: Shallow Planarity Reflection & Exact Crossover / Splitter Gadgets -/

/-- Shallow-recursion `Bool` check for straight-line planarity given an explicit edge list
`es : List (Fin n × Fin n)`. Checking `es × es` avoids constructing `O(|E|²)` flat lists
(`allUnorderedPairs`) inside kernel `decide`. -/
def checkEdgesFast {n : Nat} (pos : Fin n → GridPoint) (es : List (Fin n × Fin n)) : Bool :=
  (List.finRange n).all (fun u => (List.finRange n).all fun v => u == v || pos u != pos v) &&
  es.all (fun e => (List.finRange n).all fun w =>
    w == e.1 || w == e.2 || !onClosedSeg (pos e.1) (pos e.2) (pos w)) &&
  es.all (fun e₁ => es.all fun e₂ => e₁ == e₂ || !edgesIntersect pos e₁ e₂)

/-- Every pair `(x, y)` in `allUnorderedPairs l` lies in `l`, and when `l.Nodup` holds we also
have `x ≠ y`. -/
private theorem mem_allUnorderedPairs_ne {α : Type} :
    ∀ (l : List α) (p : α × α), p ∈ allUnorderedPairs l → l.Nodup → p.1 ∈ l ∧ p.2 ∈ l ∧ p.1 ≠ p.2
  | [], _, hp, _ => by cases hp
  | x :: xs, p, hp, hnd => by
      simp only [allUnorderedPairs, List.mem_append, List.mem_map] at hp
      rcases List.nodup_cons.mp hnd with ⟨hxnot, hxs⟩
      rcases hp with ⟨y, hy, rfl⟩ | htail
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hy,
          fun heq => hxnot ((by exact heq : x = y) ▸ hy)⟩
      · obtain ⟨h1, h2, hne⟩ := mem_allUnorderedPairs_ne xs p htail hxs
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, hne⟩

/-- Helper establishing `Nodup` of `flatMap` over a `Nodup` list with disjoint images. -/
theorem nodup_flatMap_aux {α β : Type} (f : α → List β) :
    ∀ (xs : List α), xs.Nodup → (∀ a ∈ xs, (f a).Nodup) →
      (∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ y ∈ f a, y ∉ f b) → (xs.flatMap f).Nodup
  | [], _, _, _ => by simp
  | x :: xs, hnd, hndf, hdisj => by
      rcases List.nodup_cons.mp hnd with ⟨hxnot, hxs⟩
      simp only [List.flatMap_cons, List.nodup_append]
      refine ⟨hndf x List.mem_cons_self,
        nodup_flatMap_aux f xs hxs (fun a ha => hndf a (List.mem_cons_of_mem _ ha))
          (fun a ha b hb => hdisj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)), ?_⟩
      intro y hyf y' hy' heq; subst heq; rw [List.mem_flatMap] at hy'; rcases hy' with ⟨b, hb, hyb⟩
      exact hdisj x List.mem_cons_self b (List.mem_cons_of_mem _ hb) (fun h => hxnot (h ▸ hb)) y hyf hyb

/-- `orderedEdges G` contains no duplicate edges. -/
theorem orderedEdges_nodup {n : Nat} (G : GJSGraph n) : (orderedEdges G).Nodup := by
  have hnodup_fin : (List.finRange n).Nodup := List.nodup_finRange n
  refine nodup_flatMap_aux (fun u =>
      ((List.finRange n).filter fun v => decide (u.val < v.val) && G.adj u v).map fun v => (u, v))
      (List.finRange n) hnodup_fin (fun u _ => (hnodup_fin.filter _).map fun a b h => Prod.ext_iff.mp h |>.2) ?_
  intro a _ b _ hab p hpa hpb; simp only [List.mem_map] at hpa hpb
  rcases hpa with ⟨va, _, rfl⟩; rcases hpb with ⟨vb, _, hEq⟩; exact hab (congrArg Prod.fst hEq).symm

/-- Every edge in `orderedEdges (graphFromEdges n (es.map ...))` belongs to `es` provided all
entries of `es` are strictly ordered (`e.1.val < e.2.val`). -/
theorem orderedEdges_subset_of_sorted {n : Nat} (es : List (Fin n × Fin n))
    (hsorted : es.all (fun e => decide (e.1.val < e.2.val)) = true) (e : Fin n × Fin n)
    (he : e ∈ orderedEdges (graphFromEdges n (es.map fun p => (p.1.val, p.2.val)))) : e ∈ es := by
  have hall := List.all_eq_true.mp hsorted
  obtain ⟨hlt, hadj⟩ := (mem_orderedEdges_iff _ e.1 e.2).mp he
  obtain ⟨_, p, hp, hdir⟩ := (graphFromEdges_adj_true _ e.1 e.2).mp hadj
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  have hq_lt : q.1.val < q.2.val := of_decide_eq_true (hall q hq)
  rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hq1 : q.1 = e.1 := Fin.ext h1; have hq2 : q.2 = e.2 := Fin.ext h2
    rcases q with ⟨q1, q2⟩; rcases e with ⟨e1, e2⟩; dsimp only at hq1 hq2; subst hq1 hq2; exact hq
  · omega

/-- Bridges `checkEdgesFast pos es = true` directly to `PlanarEmbedding` for graphs built from
sorted `Fin n × Fin n` edge lists `es`. -/
theorem planarEmbedding_of_checkEdgesFast {n : Nat} (es : List (Fin n × Fin n))
    (pos : Fin n → GridPoint) (hsorted : es.all (fun e => decide (e.1.val < e.2.val)) = true)
    (hfast : checkEdgesFast pos es = true) :
    PlanarEmbedding (graphFromEdges n (es.map fun p => (p.1.val, p.2.val))) := by
  let G := graphFromEdges n (es.map fun p => (p.1.val, p.2.val))
  unfold checkEdgesFast at hfast
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, Bool.not_eq_true', true_implies] at hfast
  rcases hfast with ⟨⟨hinj, hvert⟩, hcross⟩
  have hmem : ∀ e ∈ orderedEdges G, e ∈ es := orderedEdges_subset_of_sorted es hsorted
  refine ⟨pos, ⟨fun u v huv => (hinj u v).elim (fun h => False.elim (huv h)) id,
    fun e he w hw1 hw2 => ?_⟩, ?_⟩
  · rcases hvert e (hmem e he) w with (rfl | rfl) | hfalse
    · exact False.elim (hw1 rfl)
    · exact False.elim (hw2 rfl)
    · exact hfalse
  · unfold crossingCount; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    rintro ⟨e₁, e₂⟩ hpair
    obtain ⟨he₁, he₂, hne⟩ := mem_allUnorderedPairs_ne (orderedEdges G) (e₁, e₂) hpair (orderedEdges_nodup G)
    exact (hcross e₁ (hmem e₁ he₁) e₂ (hmem e₂ he₂)).elim (fun h => False.elim (hne h)) (by simpa using ·)

/-- Derives `IsProperKColoring` on `graphFromEdges` from an explicit `es.all` edge check. -/
private theorem isProperKColoring_of_edge_all {n k : Nat} (es : List (Fin n × Fin n))
    (χ : Fin n → Fin k) (hchk : es.all (fun e => χ e.1 != χ e.2) = true) :
    IsProperKColoring (graphFromEdges n (es.map fun p => (p.1.val, p.2.val))) k χ := by
  intro u v hadj
  obtain ⟨hne, p, hp, hdir⟩ := (graphFromEdges_adj_true _ u v).mp hadj
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  have hne_col : χ q.1 ≠ χ q.2 := by simpa [bne_iff_ne] using List.all_eq_true.mp hchk q hq
  rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : q.1 = u := Fin.ext h1; have : q.2 = v := Fin.ext h2; subst this; subst ‹q.1 = u›; exact hne_col
  · have : q.1 = v := Fin.ext h1; have : q.2 = u := Fin.ext h2
    subst this; subst ‹q.1 = v›; exact fun h => hne_col h.symm

/-- Canonical edge list of the `13`-vertex, `24`-edge (`Δ = 5`) planar `3`-coloring crossover gadget.
Ports are `0` (West), `1` (North), `2` (East), and `3` (South). -/
def gjsCrossoverEdges : List (Fin 13 × Fin 13) :=
  [(0, 4), (0, 7), (0, 11), (1, 4), (1, 6), (1, 9), (2, 5), (2, 6),
   (2, 10), (3, 5), (3, 7), (3, 8), (4, 9), (4, 11), (4, 12), (5, 8),
   (5, 10), (5, 12), (6, 9), (7, 8), (8, 11), (8, 12), (9, 10), (9, 12)]

/-- Concrete `13`-vertex, `24`-edge (`Δ = 5`) planar crossover gadget for `3`-coloring. -/
def gjsCrossoverGadget : GJSGraph 13 :=
  graphFromEdges 13 (gjsCrossoverEdges.map fun p => (p.1.val, p.2.val))

/-- Exact integer lattice coordinates witnessing straight-line planarity of `gjsCrossoverGadget`. -/
def gjsCrossoverPosArr : Vector GridPoint 13 :=
  #v[⟨-12, 0⟩, ⟨0, 12⟩, ⟨12, 0⟩, ⟨0, -12⟩, ⟨-3, 3⟩, ⟨3, -3⟩, ⟨4, 5⟩,
     ⟨-4, -5⟩, ⟨-2, -4⟩, ⟨2, 4⟩, ⟨6, -1⟩, ⟨-6, 1⟩, ⟨0, 0⟩]

/-- Coordinate placement function for `gjsCrossoverGadget`. -/
def gjsCrossoverPos (v : Fin 13) : GridPoint :=
  gjsCrossoverPosArr[v.val]

/-- Maximum degree of `gjsCrossoverGadget` is at most `5`. -/
theorem gjsCrossoverGadget_maxDeg : HasMaxDeg gjsCrossoverGadget 5 :=
  (hasMaxDegBool_eq_true_iff gjsCrossoverGadget 5).mp (by decide)

/-- Straight-line planar embedding certificate for `gjsCrossoverGadget`. -/
theorem gjsCrossoverGadget_planar : PlanarEmbedding gjsCrossoverGadget :=
  planarEmbedding_of_checkEdgesFast gjsCrossoverEdges gjsCrossoverPos (by decide) (by decide)

/-- Helper lemma on `Fin 3`: any two colors excluding the same distinct pair `{x, y}` are equal. -/
private theorem fin3_diamond {a b x y : Fin 3}
    (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y) (hbx : b ≠ x) (hby : b ≠ y) : a = b := by
  revert a b x y hax hay hxy hbx hby; decide

/-- Helper lemma on `Fin 3`: two distinct pairs excluding `c` must match up to swap. -/
private theorem fin3_match_pairs {c a₁ a₂ b₁ b₂ : Fin 3}
    (ha₁ : a₁ ≠ c) (ha₂ : a₂ ≠ c) (ha₁₂ : a₁ ≠ a₂)
    (hb₁ : b₁ ≠ c) (hb₂ : b₂ ≠ c) (hb₁₂ : b₁ ≠ b₂) :
    (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁) := by
  revert c a₁ a₂ b₁ b₂ ha₁ ha₂ ha₁₂ hb₁ hb₂ hb₁₂; decide

/-- Adjacency helper for concrete pairs in `gjsCrossoverGadget`. -/
private theorem gjsCrossover_adj {u v : Fin 13}
    (h : gjsCrossoverGadget.adj u v = true) : ∀ χ : Fin 13 → Fin 3,
    IsProperKColoring gjsCrossoverGadget 3 χ → χ u ≠ χ v :=
  fun _ hχ => hχ u v h

/-- **Crossing-Transfer Theorem (`gjsCrossoverGadget`):** in every proper `3`-coloring of
`gjsCrossoverGadget`, opposite ports must receive identical colors (`χ 0 = χ 2 ∧ χ 1 = χ 3`). -/
theorem gjsCrossoverGadget_crossing_transfer (χ : Fin 13 → Fin 3)
    (hχ : IsProperKColoring gjsCrossoverGadget 3 χ) : χ 0 = χ 2 ∧ χ 1 = χ 3 := by
  have h1_4 := hχ 1 4 (by decide); have h1_9 := hχ 1 9 (by decide); have h4_9 := hχ 4 9 (by decide)
  have h1_12 : χ 1 = χ 12 := fin3_diamond h1_4 h1_9 h4_9 (hχ 4 12 (by decide)).symm (hχ 9 12 (by decide)).symm
  have h3_5 := hχ 3 5 (by decide); have h3_8 := hχ 3 8 (by decide); have h5_8 := hχ 5 8 (by decide)
  have h3_12 : χ 3 = χ 12 := fin3_diamond h3_5 h3_8 h5_8 (hχ 5 12 (by decide)).symm (hχ 8 12 (by decide)).symm
  have h1_3 : χ 1 = χ 3 := h1_12.trans h3_12.symm
  have h4_6 : χ 4 = χ 6 := fin3_diamond h1_4.symm h4_9 h1_9 (hχ 1 6 (by decide)).symm (hχ 6 9 (by decide))
  have h5_7 : χ 5 = χ 7 := fin3_diamond h3_5.symm h5_8 h3_8 (hχ 3 7 (by decide)).symm (hχ 7 8 (by decide))
  refine ⟨?_, h1_3⟩
  rcases fin3_match_pairs h1_4.symm h1_9.symm h4_9 (h1_3 ▸ h3_5.symm) (h1_3 ▸ h3_8.symm) h5_8 with
    ⟨h45, h98⟩ | ⟨_, h95⟩
  · have h1_11 : χ 1 = χ 11 :=
      fin3_diamond h1_4 h1_9 h4_9 (hχ 4 11 (by decide)).symm (h98 ▸ (hχ 8 11 (by decide)).symm)
    have h0_9 : χ 0 = χ 9 :=
      fin3_diamond (hχ 0 4 (by decide)) (h1_11 ▸ hχ 0 11 (by decide)) h1_4.symm h4_9.symm h1_9.symm
    have h1_10 : χ 1 = χ 10 :=
      fin3_diamond h1_4 h1_9 h4_9 (h45 ▸ (hχ 5 10 (by decide)).symm) (hχ 9 10 (by decide)).symm
    have h2_9 : χ 2 = χ 9 :=
      fin3_diamond (h45 ▸ hχ 2 5 (by decide)) (h1_10 ▸ hχ 2 10 (by decide)) h1_4.symm h4_9.symm h1_9.symm
    exact h0_9.trans h2_9.symm
  · have h0_1 : χ 0 = χ 1 := fin3_diamond (hχ 0 4 (by decide)) (h95 ▸ h5_7 ▸ hχ 0 7 (by decide)) h4_9 h1_4 h1_9
    have h2_1 : χ 2 = χ 1 := fin3_diamond (h4_6 ▸ hχ 2 6 (by decide)) (h95 ▸ hχ 2 5 (by decide)) h4_9 h1_4 h1_9
    exact h0_1.trans h2_1.symm

/-- Explicit `(0, 0)`-boundary proper `3`-coloring of `gjsCrossoverGadget`. -/
def gjsCrossoverWitness00Arr : Vector (Fin 3) 13 := #v[0, 0, 0, 0, 1, 2, 1, 2, 1, 2, 1, 2, 0]

/-- Explicit `(0, 1)`-boundary proper `3`-coloring of `gjsCrossoverGadget`. -/
def gjsCrossoverWitness01Arr : Vector (Fin 3) 13 := #v[0, 1, 0, 1, 2, 2, 2, 2, 0, 0, 1, 1, 1]

/-- Color permutation on `Fin 3` mapping `0 ↦ a` and `1 ↦ b` whenever `a ≠ b`. -/
def perm01 (a b : Fin 3) (x : Fin 3) : Fin 3 := if x = 0 then a else if x = 1 then b else -(a + b)

/-- `perm01 a b` is injective whenever `a ≠ b`. -/
theorem perm01_injective {a b : Fin 3} (hab : a ≠ b) : Function.Injective (perm01 a b) := by
  intro x y hxy; revert a b hab x y hxy; decide

/-- Proper `3`-coloring witness on `gjsCrossoverGadget` extending arbitrary boundary `(a, b)`. -/
def gjsCrossoverWitness (a b : Fin 3) (v : Fin 13) : Fin 3 :=
  if a = b then gjsCrossoverWitness00Arr[v.val] + a else perm01 a b gjsCrossoverWitness01Arr[v.val]

/-- Witness verification for `gjsCrossoverWitness a b` across all edges and ports. -/
theorem gjsCrossoverWitness_spec (a b : Fin 3) :
    IsProperKColoring gjsCrossoverGadget 3 (gjsCrossoverWitness a b) ∧
      gjsCrossoverWitness a b 0 = a ∧ gjsCrossoverWitness a b 1 = b ∧
      gjsCrossoverWitness a b 2 = a ∧ gjsCrossoverWitness a b 3 = b := by
  have h00 : ∀ e ∈ gjsCrossoverEdges,
      gjsCrossoverWitness00Arr[e.1.val] ≠ gjsCrossoverWitness00Arr[e.2.val] := fun e he => by
    simpa [bne_iff_ne] using List.all_eq_true.mp (by decide :
      gjsCrossoverEdges.all (fun e =>
        gjsCrossoverWitness00Arr[e.1.val] != gjsCrossoverWitness00Arr[e.2.val]) = true) e he
  have h01 : ∀ e ∈ gjsCrossoverEdges,
      gjsCrossoverWitness01Arr[e.1.val] ≠ gjsCrossoverWitness01Arr[e.2.val] := fun e he => by
    simpa [bne_iff_ne] using List.all_eq_true.mp (by decide :
      gjsCrossoverEdges.all (fun e =>
        gjsCrossoverWitness01Arr[e.1.val] != gjsCrossoverWitness01Arr[e.2.val]) = true) e he
  refine ⟨isProperKColoring_of_edge_all gjsCrossoverEdges _ ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.all_eq_true]; intro e he; rw [bne_iff_ne]; unfold gjsCrossoverWitness
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]; exact fun hEq => h00 e he (by simpa using congrArg (· - b) hEq)
    · simp only [hab, ↓reduceIte]; exact fun hEq => h01 e he (perm01_injective hab hEq)
  · fin_cases a <;> fin_cases b <;> decide
  · fin_cases a <;> fin_cases b <;> decide
  · fin_cases a <;> fin_cases b <;> decide
  · fin_cases a <;> fin_cases b <;> decide

/-- Every boundary color pair `(a, b) ∈ Fin 3 × Fin 3` extends to a proper `3`-coloring of
`gjsCrossoverGadget` satisfying `χ 0 = a ∧ χ 1 = b ∧ χ 2 = a ∧ χ 3 = b`. -/
theorem gjsCrossoverGadget_all_nine_extensions (a b : Fin 3) :
    ∃ χ : Fin 13 → Fin 3, IsProperKColoring gjsCrossoverGadget 3 χ ∧
      χ 0 = a ∧ χ 1 = b ∧ χ 2 = a ∧ χ 3 = b :=
  ⟨gjsCrossoverWitness a b, gjsCrossoverWitness_spec a b⟩

/-- Canonical edge list of the `8`-vertex, `13`-edge (`Δ ≤ 4`) degree-`2`-port equality splitter
gadget `H₃` (`ports = {0, 1, 2}`). -/
def gjsDegSplitter3Edges : List (Fin 8 × Fin 8) :=
  [(0, 3), (0, 6), (1, 4), (1, 5), (2, 4), (2, 6),
   (3, 5), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)]

/-- Concrete `8`-vertex, `13`-edge planar degree splitter `H₃` with `deg(0) = deg(1) = deg(2) = 2`
and `Δ ≤ 4`. -/
def gjsDegSplitter3 : GJSGraph 8 :=
  graphFromEdges 8 (gjsDegSplitter3Edges.map fun p => (p.1.val, p.2.val))

/-- Exact integer lattice coordinates placing `H₃` strictly inside `Δ((0,0), (20,0), (10,20))`. -/
def gjsDegSplitter3PosArr : Vector GridPoint 8 :=
  #v[⟨0, 0⟩, ⟨20, 0⟩, ⟨10, 20⟩, ⟨7, 1⟩, ⟨17, 2⟩, ⟨10, 6⟩, ⟨2, 3⟩, ⟨8, 9⟩]

/-- Coordinate placement function for `gjsDegSplitter3`. -/
def gjsDegSplitter3Pos (v : Fin 8) : GridPoint :=
  gjsDegSplitter3PosArr[v.val]

/-- Maximum degree of `gjsDegSplitter3` is at most `4`, with port degrees equal to `2`. -/
theorem gjsDegSplitter3_deg_bounds :
    HasMaxDeg gjsDegSplitter3 4 ∧
      deg gjsDegSplitter3 0 = 2 ∧ deg gjsDegSplitter3 1 = 2 ∧ deg gjsDegSplitter3 2 = 2 :=
  ⟨(hasMaxDegBool_eq_true_iff gjsDegSplitter3 4).mp (by decide),
   by decide, by decide, by decide⟩

/-- Straight-line planar embedding certificate for `gjsDegSplitter3`. -/
theorem gjsDegSplitter3_planar : PlanarEmbedding gjsDegSplitter3 :=
  planarEmbedding_of_checkEdgesFast gjsDegSplitter3Edges gjsDegSplitter3Pos (by decide) (by decide)

/-- Every proper `3`-coloring of `gjsDegSplitter3` forces all three ports to share the same color. -/
theorem gjsDegSplitter3_all_equal (χ : Fin 8 → Fin 3)
    (hχ : IsProperKColoring gjsDegSplitter3 3 χ) : χ 0 = χ 1 ∧ χ 1 = χ 2 := by
  have h5_7 := hχ 5 7 (by decide); have h3_7 := hχ 3 7 (by decide)
  have h5_6 : χ 5 = χ 6 :=
    fin3_diamond (hχ 3 5 (by decide)).symm h5_7 h3_7 (hχ 3 6 (by decide)).symm (hχ 6 7 (by decide))
  have h4_5 := hχ 4 5 (by decide); have h4_7 := hχ 4 7 (by decide)
  have h4_3 : χ 4 = χ 3 := fin3_diamond h4_5 h4_7 h5_7 (hχ 3 5 (by decide)) h3_7
  have h0_7 : χ 0 = χ 7 :=
    fin3_diamond (hχ 0 3 (by decide)) (hχ 0 6 (by decide)) (hχ 3 6 (by decide)) h3_7.symm (hχ 6 7 (by decide)).symm
  have h1_7 : χ 1 = χ 7 :=
    fin3_diamond (hχ 1 4 (by decide)) (hχ 1 5 (by decide)) h4_5 h4_7.symm h5_7.symm
  have h2_7 : χ 2 = χ 7 :=
    fin3_diamond (hχ 2 4 (by decide)) (hχ 2 6 (by decide)) (h5_6 ▸ h4_5) h4_7.symm (hχ 6 7 (by decide)).symm
  exact ⟨h0_7.trans h1_7.symm, h1_7.trans h2_7.symm⟩

/-- Base proper `3`-coloring of `gjsDegSplitter3` with all three ports colored `0`. -/
def gjsDegSplitter3Witness0Arr : Vector (Fin 3) 8 :=
  #v[0, 0, 0, 1, 1, 2, 2, 0]

/-- Every color `c : Fin 3` extends to a proper `3`-coloring of `gjsDegSplitter3` with ports `0, 1, 2`
all colored `c`. -/
theorem gjsDegSplitter3_extend (c : Fin 3) :
    ∃ χ : Fin 8 → Fin 3, IsProperKColoring gjsDegSplitter3 3 χ ∧
      χ 0 = c ∧ χ 1 = c ∧ χ 2 = c := by
  refine ⟨fun v => gjsDegSplitter3Witness0Arr[v.val] + c,
    isProperKColoring_of_edge_all gjsDegSplitter3Edges _ ?_, ?_⟩
  · fin_cases c <;> decide
  · fin_cases c <;> decide

/-- Canonical affine barycentric embedding of `gjsDegSplitter3` into any triangle `Δ(P₀, P₁, P₂)`
over `ℚ²`, sending ports `0, 1, 2` to `P₀, P₁, P₂` and internal vertices `3..7` strictly inside. -/
def h3AffinePos (P₀ P₁ P₂ : RatPoint) (v : Fin 8) : RatPoint :=
  let p := gjsDegSplitter3Pos v
  let w₂ : Rat := (p.y : Rat) / 20
  let w₁ : Rat := (2 * (p.x : Rat) - (p.y : Rat)) / 40
  ⟨P₀.x + w₁ * (P₁.x - P₀.x) + w₂ * (P₂.x - P₀.x),
   P₀.y + w₁ * (P₁.y - P₀.y) + w₂ * (P₂.y - P₀.y)⟩

/-- `h3AffinePos P₀ P₁ P₂` maps port vertices `0, 1, 2` to `P₀, P₁, P₂`. -/
theorem h3AffinePos_ports (P₀ P₁ P₂ : RatPoint) :
    h3AffinePos P₀ P₁ P₂ 0 = P₀ ∧
      h3AffinePos P₀ P₁ P₂ 1 = P₁ ∧
      h3AffinePos P₀ P₁ P₂ 2 = P₂ := by
  cases P₀; cases P₁; cases P₂
  simp only [h3AffinePos, gjsDegSplitter3Pos, gjsDegSplitter3PosArr]
  norm_num

/-- Strict positivity of barycentric weights `(w₀, w₁, w₂)` for every internal vertex `v ≥ 3` of `H₃`
and non-negativity for all vertices `v : Fin 8`. -/
theorem h3_barycentric_weights (v : Fin 8) :
    let p := gjsDegSplitter3Pos v
    let w₂ : Rat := (p.y : Rat) / 20
    let w₁ : Rat := (2 * (p.x : Rat) - (p.y : Rat)) / 40
    let w₀ : Rat := 1 - w₁ - w₂
    0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ (3 ≤ v.val → 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂) := by
  fin_cases v <;> norm_num [gjsDegSplitter3Pos, gjsDegSplitter3PosArr]

/-- Exact determinant scaling law of `h3AffinePos`: `ratOrient2` scales by
`(orient2 (h3Pos a) (h3Pos b) (h3Pos c)) / 400`. -/
theorem h3AffinePos_ratOrient2 (P₀ P₁ P₂ : RatPoint) (a b c : Fin 8) :
    ratOrient2 (h3AffinePos P₀ P₁ P₂ a) (h3AffinePos P₀ P₁ P₂ b) (h3AffinePos P₀ P₁ P₂ c) =
      ((orient2 (gjsDegSplitter3Pos a) (gjsDegSplitter3Pos b)
        (gjsDegSplitter3Pos c) : Int) : Rat) / 400 * ratOrient2 P₀ P₁ P₂ := by
  unfold h3AffinePos ratOrient2 orient2
  push_cast
  have hrec : ∀ v : Fin 8,
      ((gjsDegSplitter3Pos v).x : Rat) =
        20 * ((2 * ((gjsDegSplitter3Pos v).x : Rat) - ((gjsDegSplitter3Pos v).y : Rat)) / 40) +
        10 * (((gjsDegSplitter3Pos v).y : Rat) / 20) ∧
      ((gjsDegSplitter3Pos v).y : Rat) = 20 * (((gjsDegSplitter3Pos v).y : Rat) / 20) := fun _ => by
    constructor <;> ring
  have ha := hrec a
  have hb := hrec b
  have hc := hrec c
  rw [ha.1, hb.1, hc.1, ha.2, hb.2, hc.2]
  ring

/-- No three distinct vertices of `gjsDegSplitter3Pos` are collinear. -/
theorem gjsDegSplitter3Pos_no_collinear (a b c : Fin 8)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    orient2 (gjsDegSplitter3Pos a) (gjsDegSplitter3Pos b) (gjsDegSplitter3Pos c) ≠ 0 := by
  revert a b c hab hac hbc
  decide

/-- No pair of vertex-disjoint edges of `gjsDegSplitter3` has properly straddling orientations. -/
theorem gjsDegSplitter3Pos_no_proper :
    gjsDegSplitter3Edges.all (fun e₁ =>
      gjsDegSplitter3Edges.all fun e₂ =>
        if e₁.1 == e₂.1 || e₁.1 == e₂.2 || e₁.2 == e₂.1 || e₁.2 == e₂.2 then true
        else
          let d₁ := orient2 (gjsDegSplitter3Pos e₂.1) (gjsDegSplitter3Pos e₂.2)
            (gjsDegSplitter3Pos e₁.1)
          let d₂ := orient2 (gjsDegSplitter3Pos e₂.1) (gjsDegSplitter3Pos e₂.2)
            (gjsDegSplitter3Pos e₁.2)
          let d₃ := orient2 (gjsDegSplitter3Pos e₁.1) (gjsDegSplitter3Pos e₁.2)
            (gjsDegSplitter3Pos e₂.1)
          let d₄ := orient2 (gjsDegSplitter3Pos e₁.1) (gjsDegSplitter3Pos e₁.2)
            (gjsDegSplitter3Pos e₂.2)
          !(((decide (0 < d₁ ∧ d₂ < 0) || decide (d₁ < 0 ∧ 0 < d₂)) &&
             (decide (0 < d₃ ∧ d₄ < 0) || decide (d₃ < 0 ∧ 0 < d₄))))) = true := by
  decide

/-- Whenever `ratOrient2 P₀ P₁ P₂ ≠ 0`, `h3AffinePos P₀ P₁ P₂` gives distinct vertex positions,
zero collinear vertex-edge triples, and zero edge crossings inside `gjsDegSplitter3`. -/
theorem h3AffinePos_valid_and_noCross (P₀ P₁ P₂ : RatPoint)
    (hdet : ratOrient2 P₀ P₁ P₂ ≠ 0) :
    ValidRatDrawing gjsDegSplitter3 (h3AffinePos P₀ P₁ P₂) ∧
      ratCrossingCount gjsDegSplitter3 (h3AffinePos P₀ P₁ P₂) = 0 := by
  let pos := h3AffinePos P₀ P₁ P₂
  have horient_ne : ∀ a b c : Fin 8, a ≠ b → a ≠ c → b ≠ c → ratOrient2 (pos a) (pos b) (pos c) ≠ 0 := by
    intro a b c hab hac hbc; rw [h3AffinePos_ratOrient2]
    have h0 : ((orient2 (gjsDegSplitter3Pos a) (gjsDegSplitter3Pos b) (gjsDegSplitter3Pos c) : Int) : Rat) ≠ 0 := by
      exact_mod_cast gjsDegSplitter3Pos_no_collinear a b c hab hac hbc
    exact mul_ne_zero (div_ne_zero h0 (by norm_num)) hdet
  have hon_false : ∀ a b c : Fin 8, a ≠ b → a ≠ c → b ≠ c → ratOnClosedSeg (pos a) (pos b) (pos c) = false :=
    fun a b c hab hac hbc => by unfold ratOnClosedSeg; simp [horient_ne a b c hab hac hbc]
  have hov_false : ∀ s a b : Fin 8, s ≠ a → s ≠ b → a ≠ b →
      ratSegsOverlapAtShared (pos s) (pos a) (pos b) = false :=
    fun s a b hsa hsb hab => by unfold ratSegsOverlapAtShared; simp [horient_ne s a b hsa hsb hab]
  have hmem : ∀ e ∈ orderedEdges gjsDegSplitter3, e ∈ gjsDegSplitter3Edges :=
    orderedEdges_subset_of_sorted gjsDegSplitter3Edges (by decide)
  have hlt_all : ∀ e ∈ gjsDegSplitter3Edges, e.1 ≠ e.2 := fun e he heq => by
    have h := of_decide_eq_true (List.all_eq_true.mp (by decide :
      gjsDegSplitter3Edges.all (fun e => decide (e.1.val < e.2.val)) = true) e he)
    rw [heq] at h; exact Nat.lt_irrefl _ h
  refine ⟨⟨fun u v huv heq => ?_, fun e he w hw1 hw2 => ?_⟩, ?_⟩
  · have ⟨w, hwu, hwv⟩ : ∃ w : Fin 8, w ≠ u ∧ w ≠ v := by
      fin_cases u <;> fin_cases v <;>
        (first | exact False.elim (huv rfl) | exact ⟨0, by decide, by decide⟩
               | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩)
    apply horient_ne u v w huv hwu.symm hwv.symm; unfold ratOrient2; dsimp only [pos] at heq ⊢; rw [heq]; ring
  · exact hon_false e.1 e.2 w (hlt_all e (hmem e he)) hw1.symm hw2.symm
  · unfold ratCrossingCount; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    rintro ⟨e₁, e₂⟩ hpair
    obtain ⟨he₁, he₂, hne⟩ := mem_allUnorderedPairs_ne (orderedEdges gjsDegSplitter3) (e₁, e₂) hpair
      (orderedEdges_nodup gjsDegSplitter3)
    have h₁ := hmem e₁ he₁; have h₂ := hmem e₂ he₂
    have hne1 := hlt_all e₁ h₁; have hne2 := hlt_all e₂ h₂
    simp only [Bool.not_eq_true]; unfold ratEdgesIntersect
    split_ifs with h11 h12 h21 h22
    · have h11' : e₁.1 = e₂.1 := of_decide_eq_true (by simpa [beq_iff_eq] using h11)
      rw [h11']; exact hov_false e₂.1 e₁.2 e₂.2 (h11' ▸ hne1) hne2 (fun heq => hne (Prod.ext h11' heq))
    · have h12' : e₁.1 = e₂.2 := of_decide_eq_true (by simpa [beq_iff_eq] using h12)
      have hne_end : e₁.2 ≠ e₂.1 := fun heq => by
        have hlt1 := ((mem_orderedEdges_iff _ e₁.1 e₁.2).mp he₁).1
        have hlt2 := ((mem_orderedEdges_iff _ e₂.1 e₂.2).mp he₂).1
        have := congrArg Fin.val h12'; have := congrArg Fin.val heq; omega
      rw [h12']; exact hov_false e₂.2 e₁.2 e₂.1 (h12' ▸ hne1) hne2.symm hne_end
    · have h21' : e₁.2 = e₂.1 := of_decide_eq_true (by simpa [beq_iff_eq] using h21)
      have hne_end : e₁.1 ≠ e₂.2 := fun heq => by
        have hlt1 := ((mem_orderedEdges_iff _ e₁.1 e₁.2).mp he₁).1
        have hlt2 := ((mem_orderedEdges_iff _ e₂.1 e₂.2).mp he₂).1
        have := congrArg Fin.val h21'; have := congrArg Fin.val heq; omega
      rw [h21']; exact hov_false e₂.1 e₁.1 e₂.2 (h21' ▸ hne1.symm) hne2 hne_end
    · have h22' : e₁.2 = e₂.2 := of_decide_eq_true (by simpa [beq_iff_eq] using h22)
      rw [h22']; exact hov_false e₂.2 e₁.1 e₂.1 (h22' ▸ hne1.symm) hne2.symm (fun heq => hne (Prod.ext heq h22'))
    · have ha11 : e₁.1 ≠ e₂.1 := by simpa [beq_iff_eq] using h11
      have ha12 : e₁.1 ≠ e₂.2 := by simpa [beq_iff_eq] using h12
      have ha21 : e₁.2 ≠ e₂.1 := by simpa [beq_iff_eq] using h21
      have ha22 : e₁.2 ≠ e₂.2 := by simpa [beq_iff_eq] using h22
      have h0 : ratDisjointSegsIntersect (pos e₁.1) (pos e₁.2) (pos e₂.1) (pos e₂.2) = false := by
        unfold ratDisjointSegsIntersect; dsimp only; split_ifs
        · rfl
        · rw [hon_false e₂.1 e₂.2 e₁.1 hne2 ha11.symm ha12.symm,
            hon_false e₂.1 e₂.2 e₁.2 hne2 ha21.symm ha22.symm,
            hon_false e₁.1 e₁.2 e₂.1 hne1 ha11 ha21, hon_false e₁.1 e₁.2 e₂.2 hne1 ha12 ha22]
          simp only [Bool.or_false, decide_eq_false_iff_not]
          have hnp := List.all_eq_true.mp (List.all_eq_true.mp gjsDegSplitter3Pos_no_proper e₁ h₁) e₂ h₂
          simp only [h11, h12, h21, h22, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
            Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnp
          have hopp : ∀ x y u v₁ : Fin 8,
              ((0 < ratOrient2 (pos x) (pos y) (pos u) ∧
                ratOrient2 (pos x) (pos y) (pos v₁) < 0) ∨
               (ratOrient2 (pos x) (pos y) (pos u) < 0 ∧
                0 < ratOrient2 (pos x) (pos y) (pos v₁))) →
              (0 < orient2 (gjsDegSplitter3Pos x) (gjsDegSplitter3Pos y) (gjsDegSplitter3Pos u) ∧
                orient2 (gjsDegSplitter3Pos x) (gjsDegSplitter3Pos y) (gjsDegSplitter3Pos v₁) < 0) ∨
              (orient2 (gjsDegSplitter3Pos x) (gjsDegSplitter3Pos y) (gjsDegSplitter3Pos u) < 0 ∧
                0 < orient2 (gjsDegSplitter3Pos x) (gjsDegSplitter3Pos y) (gjsDegSplitter3Pos v₁)) := by
            have hmul_sgn : ∀ (q d : Rat), (0 < d → (0 < q * d → 0 < q) ∧ (q * d < 0 → q < 0)) ∧
                (d < 0 → (0 < q * d → q < 0) ∧ (q * d < 0 → 0 < q)) := fun q d =>
              ⟨fun hdp => ⟨fun h => by nlinarith, fun h => by nlinarith⟩,
               fun hdn => ⟨fun h => by nlinarith, fun h => by nlinarith⟩⟩
            have hdiv : ∀ z : Int, (0 < ((z : Rat) / 400) → 0 < z) ∧ (((z : Rat) / 400) < 0 → z < 0) :=
              fun z => ⟨fun h => by exact_mod_cast (by linarith : (0 : Rat) < z),
                        fun h => by exact_mod_cast (by linarith : (z : Rat) < 0)⟩
            intro x y u v₁ hp
            rw [h3AffinePos_ratOrient2, h3AffinePos_ratOrient2] at hp
            rcases lt_or_gt_of_ne hdet with hdn | hdp
            · rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
              · exact Or.inr ⟨(hdiv _).2 ((hmul_sgn _ _).2 hdn |>.1 hp1),
                  (hdiv _).1 ((hmul_sgn _ _).2 hdn |>.2 hp2)⟩
              · exact Or.inl ⟨(hdiv _).1 ((hmul_sgn _ _).2 hdn |>.2 hp1),
                  (hdiv _).2 ((hmul_sgn _ _).2 hdn |>.1 hp2)⟩
            · rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
              · exact Or.inl ⟨(hdiv _).1 ((hmul_sgn _ _).1 hdp |>.1 hp1),
                  (hdiv _).2 ((hmul_sgn _ _).1 hdp |>.2 hp2)⟩
              · exact Or.inr ⟨(hdiv _).2 ((hmul_sgn _ _).1 hdp |>.2 hp1),
                  (hdiv _).1 ((hmul_sgn _ _).1 hdp |>.1 hp2)⟩
          rintro ⟨ha, hb⟩
          rcases hnp with hnp1 | hnp2
          · exact (hopp _ _ _ _ ha).elim hnp1.1 hnp1.2
          · exact (hopp _ _ _ _ hb).elim hnp2.1 hnp2.2
      exact h0

/-- Canonical sorted edge list of the `41`-vertex, `76`-edge (`Δ ≤ 4`) planar `3`-coloring crossover
gadget (`ports = {0, 1, 2, 3}`). -/
def gjsCrossoverDeg4Edges : List (Fin 41 × Fin 41) :=
  [(9, 12), (9, 15), (10, 13), (10, 14), (11, 13), (11, 15), (12, 14), (12, 15), (12, 16),
   (13, 14), (13, 16), (14, 16), (15, 16),
   (17, 20), (17, 23), (18, 21), (18, 22), (19, 21), (19, 23), (20, 22), (20, 23), (20, 24),
   (21, 22), (21, 24), (22, 24), (23, 24),
   (25, 28), (25, 31), (26, 29), (26, 30), (27, 29), (27, 31), (28, 30), (28, 31), (28, 32),
   (29, 30), (29, 32), (30, 32), (31, 32),
   (33, 36), (33, 39), (34, 37), (34, 38), (35, 37), (35, 39), (36, 38), (36, 39), (36, 40),
   (37, 38), (37, 40), (38, 40), (39, 40),
   (0, 9), (0, 5), (0, 7), (1, 11), (1, 4), (1, 35), (2, 18), (2, 4), (2, 6),
   (3, 17), (3, 5), (3, 25), (11, 33), (7, 9), (8, 10), (17, 26), (6, 19), (8, 19),
   (4, 35), (5, 25), (7, 27), (8, 27), (6, 34), (8, 33)]

/-- Concrete `41`-vertex, `76`-edge degree-`4` planar crossover gadget (`W₄₁`). -/
def gjsCrossoverGadgetDeg4 : GJSGraph 41 :=
  graphFromEdges 41 (gjsCrossoverDeg4Edges.map fun p => (p.1.val, p.2.val))

/-- Exact integer lattice coordinates witnessing straight-line planarity of `gjsCrossoverGadgetDeg4`
inside `[-2400, 2400] × [-2400, 2400]`. -/
def gjsCrossoverDeg4PosArr : Vector GridPoint 41 :=
  #v[⟨-2400, 0⟩, ⟨0, 2400⟩, ⟨2400, 0⟩, ⟨0, -2400⟩, ⟨800, 1000⟩, ⟨-800, -1000⟩, ⟨1200, -200⟩,
     ⟨-1200, 200⟩, ⟨0, 0⟩,
     ⟨-633, 590⟩, ⟨-575, 575⟩, ⟨-593, 629⟩, ⟨-621, 615⟩, ⟨-595, 596⟩, ⟨-603, 601⟩, ⟨-619, 623⟩,
     ⟨-600, 612⟩,
     ⟨594, -634⟩, ⟨633, -589⟩, ⟨577, -580⟩, ⟨578, -612⟩, ⟨606, -597⟩, ⟨598, -602⟩, ⟨571, -607⟩,
     ⟨589, -594⟩,
     ⟨-410, -833⟩, ⟨-366, -793⟩, ⟨-420, -778⟩, ⟨-424, -809⟩, ⟨-394, -798⟩, ⟨-402, -802⟩,
     ⟨-430, -803⟩, ⟨-410, -793⟩,
     ⟨366, 794⟩, ⟨422, 773⟩, ⟨410, 828⟩, ⟨381, 817⟩, ⟨405, 795⟩, ⟨397, 801⟩, ⟨384, 825⟩,
     ⟨401, 812⟩]

/-- Coordinate placement function for `gjsCrossoverGadgetDeg4`. -/
def gjsCrossoverDeg4Pos (v : Fin 41) : GridPoint :=
  gjsCrossoverDeg4PosArr[v.val]

/-- Maximum degree of `gjsCrossoverGadgetDeg4` is at most `4` (`DegAtMost4`). -/
theorem gjsCrossoverGadgetDeg4_maxDeg : DegAtMost4 gjsCrossoverGadgetDeg4 :=
  (hasMaxDegBool_eq_true_iff gjsCrossoverGadgetDeg4 4).mp (by decide)

/-- Each port `{0, 1, 2, 3}` of `gjsCrossoverGadgetDeg4` has degree `3`. -/
theorem gjsCrossoverGadgetDeg4_port_degs :
    deg gjsCrossoverGadgetDeg4 0 = 3 ∧ deg gjsCrossoverGadgetDeg4 1 = 3 ∧
      deg gjsCrossoverGadgetDeg4 2 = 3 ∧ deg gjsCrossoverGadgetDeg4 3 = 3 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Straight-line planar embedding certificate for `gjsCrossoverGadgetDeg4`. -/
theorem gjsCrossoverGadgetDeg4_planar : PlanarEmbedding gjsCrossoverGadgetDeg4 :=
  planarEmbedding_of_checkEdgesFast gjsCrossoverDeg4Edges gjsCrossoverDeg4Pos (by decide) (by decide)

/-- Helper embedding an offset `8`-vertex `H₃` block starting at `base` inside `gjsCrossoverGadgetDeg4`. -/
private theorem splitter_block_all_equal (χ : Fin 41 → Fin 3)
    (hχ : IsProperKColoring gjsCrossoverGadgetDeg4 3 χ) (base : Nat)
    (hbase : base = 9 ∨ base = 17 ∨ base = 25 ∨ base = 33) :
    χ ⟨base, by omega⟩ = χ ⟨base + 1, by omega⟩ ∧
      χ ⟨base + 1, by omega⟩ = χ ⟨base + 2, by omega⟩ := by
  have hsub : IsProperKColoring gjsDegSplitter3 3 (fun i => χ ⟨base + i.val, by omega⟩) := by
    intro u v hadj
    apply hχ
    rcases hbase with rfl | rfl | rfl | rfl <;> (revert u v hadj; decide)
  exact gjsDegSplitter3_all_equal _ hsub

/-- **Crossing-Transfer Theorem (`gjsCrossoverGadgetDeg4`):** in every proper `3`-coloring of
`gjsCrossoverGadgetDeg4`, opposite ports must receive identical colors (`χ 0 = χ 2 ∧ χ 1 = χ 3`). -/
theorem gjsCrossoverGadgetDeg4_crossing_transfer (χ : Fin 41 → Fin 3)
    (hχ : IsProperKColoring gjsCrossoverGadgetDeg4 3 χ) : χ 0 = χ 2 ∧ χ 1 = χ 3 := by
  have h9 := splitter_block_all_equal χ hχ 9 (Or.inl rfl)
  have h17 := splitter_block_all_equal χ hχ 17 (Or.inr (Or.inl rfl))
  have h25 := splitter_block_all_equal χ hχ 25 (Or.inr (Or.inr (Or.inl rfl)))
  have h33 := splitter_block_all_equal χ hχ 33 (Or.inr (Or.inr (Or.inr rfl)))
  have h9_10 : χ 10 = χ 9 := h9.1.symm; have h9_11 : χ 11 = χ 9 := (h9.1.trans h9.2).symm
  have h17_18 : χ 18 = χ 17 := h17.1.symm; have h17_19 : χ 19 = χ 17 := (h17.1.trans h17.2).symm
  have h25_26 : χ 26 = χ 25 := h25.1.symm; have h25_27 : χ 27 = χ 25 := (h25.1.trans h25.2).symm
  have h33_34 : χ 34 = χ 33 := h33.1.symm; have h33_35 : χ 35 = χ 33 := (h33.1.trans h33.2).symm
  let ψ : Fin 13 → Fin 3 := fun v => match v.val with
    | 0 => χ 0 | 1 => χ 1 | 2 => χ 2 | 3 => χ 3 | 4 => χ 9 | 5 => χ 17 | 6 => χ 4
    | 7 => χ 5 | 8 => χ 25 | 9 => χ 33 | 10 => χ 6 | 11 => χ 7 | _ => χ 8
  have hψ : IsProperKColoring gjsCrossoverGadget 3 ψ := by
    apply isProperKColoring_of_edge_all gjsCrossoverEdges ψ
    simp only [gjsCrossoverEdges, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq, ψ]
    refine ⟨hχ 0 9 (by decide), hχ 0 5 (by decide), hχ 0 7 (by decide),
      h9_11 ▸ hχ 1 11 (by decide), hχ 1 4 (by decide), h33_35 ▸ hχ 1 35 (by decide),
      h17_18 ▸ hχ 2 18 (by decide), hχ 2 4 (by decide), hχ 2 6 (by decide),
      hχ 3 17 (by decide), hχ 3 5 (by decide), hχ 3 25 (by decide),
      h9_11 ▸ hχ 11 33 (by decide), hχ 9 7 (by decide), h9_10 ▸ hχ 10 8 (by decide),
      h25_26 ▸ hχ 17 26 (by decide), h17_19 ▸ hχ 19 6 (by decide), h17_19 ▸ hχ 19 8 (by decide),
      h33_35 ▸ hχ 4 35 (by decide), hχ 5 25 (by decide),
      (h25_27 ▸ hχ 7 27 (by decide)).symm, (h25_27 ▸ hχ 8 27 (by decide)).symm,
      (h33_34 ▸ hχ 6 34 (by decide)).symm, (hχ 8 33 (by decide)).symm⟩
  exact gjsCrossoverGadget_crossing_transfer ψ hψ

/-- Lifts a `13`-vertex `gjsCrossoverGadget` coloring to the `41`-vertex `gjsCrossoverGadgetDeg4`. -/
def liftG24ToDeg4 (χ : Fin 13 → Fin 3) (v : Fin 41) : Fin 3 :=
  if h1 : v.val ≤ 3 then χ ⟨v.val, by omega⟩
  else if v.val = 4 then χ 6
  else if v.val = 5 then χ 7
  else if v.val = 6 then χ 10
  else if v.val = 7 then χ 11
  else if v.val = 8 then χ 12
  else if h9 : v.val < 17 then gjsDegSplitter3Witness0Arr[v.val - 9]'(by omega) + χ 4
  else if h17 : v.val < 25 then gjsDegSplitter3Witness0Arr[v.val - 17]'(by omega) + χ 5
  else if h25 : v.val < 33 then gjsDegSplitter3Witness0Arr[v.val - 25]'(by omega) + χ 8
  else gjsDegSplitter3Witness0Arr[v.val - 33]'(by omega) + χ 9

/-- Distinctness of adjacent pairs under `gjsDegSplitter3Witness0Arr` (`Fin 8`). -/
theorem gjsDegSplitter3Witness0_adj_ne :
    ∀ x y : Fin 8, gjsDegSplitter3.adj x y = true →
      gjsDegSplitter3Witness0Arr[x.val] ≠ gjsDegSplitter3Witness0Arr[y.val] := by
  decide

/-- Every proper `3`-coloring `ψ` of `gjsCrossoverGadget` lifts via `liftG24ToDeg4 ψ` to a
proper `3`-coloring of `gjsCrossoverGadgetDeg4` agreeing on ports `0, 1, 2, 3`. -/
theorem liftG24ToDeg4_isProper (ψ : Fin 13 → Fin 3) (hψ : IsProperKColoring gjsCrossoverGadget 3 ψ) :
    IsProperKColoring gjsCrossoverGadgetDeg4 3 (liftG24ToDeg4 ψ) ∧
      liftG24ToDeg4 ψ 0 = ψ 0 ∧ liftG24ToDeg4 ψ 1 = ψ 1 ∧
      liftG24ToDeg4 ψ 2 = ψ 2 ∧ liftG24ToDeg4 ψ 3 = ψ 3 := by
  have hspEdge : ∀ i j : Fin 8, gjsDegSplitter3.adj i j = true →
      ∀ c : Fin 3, gjsDegSplitter3Witness0Arr[i.val] + c ≠ gjsDegSplitter3Witness0Arr[j.val] + c :=
    fun i j hadj c heq => gjsDegSplitter3Witness0_adj_ne i j hadj (by simpa using congrArg (· - c) heq)
  have heval :
      (∀ i : Fin 8, liftG24ToDeg4 ψ ⟨9 + i.val, by omega⟩ = gjsDegSplitter3Witness0Arr[i.val] + ψ 4) ∧
      (∀ i : Fin 8, liftG24ToDeg4 ψ ⟨17 + i.val, by omega⟩ = gjsDegSplitter3Witness0Arr[i.val] + ψ 5) ∧
      (∀ i : Fin 8, liftG24ToDeg4 ψ ⟨25 + i.val, by omega⟩ = gjsDegSplitter3Witness0Arr[i.val] + ψ 8) ∧
      (∀ i : Fin 8, liftG24ToDeg4 ψ ⟨33 + i.val, by omega⟩ = gjsDegSplitter3Witness0Arr[i.val] + ψ 9) := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> (fin_cases i <;> rfl)
  have hblk : ∀ (base : Nat) (hbase : base + 7 < 41) (c : Fin 3),
      (∀ i : Fin 8, liftG24ToDeg4 ψ ⟨base + i.val, by omega⟩ = gjsDegSplitter3Witness0Arr[i.val] + c) →
      ∀ i j : Fin 8, gjsDegSplitter3.adj i j = true →
        liftG24ToDeg4 ψ ⟨base + i.val, by omega⟩ ≠ liftG24ToDeg4 ψ ⟨base + j.val, by omega⟩ :=
    fun _ _ c h i j hadj => by rw [h i, h j]; exact hspEdge i j hadj c
  have hb9 := hblk 9 (by omega) (ψ 4) heval.1; have hb17 := hblk 17 (by omega) (ψ 5) heval.2.1
  have hb25 := hblk 25 (by omega) (ψ 8) heval.2.2.1; have hb33 := hblk 33 (by omega) (ψ 9) heval.2.2.2
  have h9 : liftG24ToDeg4 ψ 9 = ψ 4 := by simpa [gjsDegSplitter3Witness0Arr] using heval.1 0
  have h10 : liftG24ToDeg4 ψ 10 = ψ 4 := by simpa [gjsDegSplitter3Witness0Arr] using heval.1 1
  have h11 : liftG24ToDeg4 ψ 11 = ψ 4 := by simpa [gjsDegSplitter3Witness0Arr] using heval.1 2
  have h17 : liftG24ToDeg4 ψ 17 = ψ 5 := by simpa [gjsDegSplitter3Witness0Arr] using heval.2.1 0
  have h18 : liftG24ToDeg4 ψ 18 = ψ 5 := by simpa [gjsDegSplitter3Witness0Arr] using heval.2.1 1
  have h19 : liftG24ToDeg4 ψ 19 = ψ 5 := by simpa [gjsDegSplitter3Witness0Arr] using heval.2.1 2
  have h25 : liftG24ToDeg4 ψ 25 = ψ 8 := by simpa [gjsDegSplitter3Witness0Arr] using heval.2.2.1 0
  have h26 : liftG24ToDeg4 ψ 26 = ψ 8 := by simpa [gjsDegSplitter3Witness0Arr] using heval.2.2.1 1
  have h27 : liftG24ToDeg4 ψ 27 = ψ 8 := by simpa [gjsDegSplitter3Witness0Arr] using heval.2.2.1 2
  have h33 : liftG24ToDeg4 ψ 33 = ψ 9 := by simpa [gjsDegSplitter3Witness0Arr] using heval.2.2.2 0
  have h34 : liftG24ToDeg4 ψ 34 = ψ 9 := by simpa [gjsDegSplitter3Witness0Arr] using heval.2.2.2 1
  have h35 : liftG24ToDeg4 ψ 35 = ψ 9 := by simpa [gjsDegSplitter3Witness0Arr] using heval.2.2.2 2
  have h0 : liftG24ToDeg4 ψ 0 = ψ 0 := rfl; have h1 : liftG24ToDeg4 ψ 1 = ψ 1 := rfl
  have h2 : liftG24ToDeg4 ψ 2 = ψ 2 := rfl; have h3 : liftG24ToDeg4 ψ 3 = ψ 3 := rfl
  have h4 : liftG24ToDeg4 ψ 4 = ψ 6 := rfl; have h5 : liftG24ToDeg4 ψ 5 = ψ 7 := rfl
  have h6 : liftG24ToDeg4 ψ 6 = ψ 10 := rfl; have h7 : liftG24ToDeg4 ψ 7 = ψ 11 := rfl
  have h8 : liftG24ToDeg4 ψ 8 = ψ 12 := rfl
  refine ⟨isProperKColoring_of_edge_all gjsCrossoverDeg4Edges _ ?_, rfl, rfl, rfl, rfl⟩
  simp only [gjsCrossoverDeg4Edges, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne]
  exact ⟨hb9 0 3 (by decide), hb9 0 6 (by decide), hb9 1 4 (by decide), hb9 1 5 (by decide),
    hb9 2 4 (by decide), hb9 2 6 (by decide), hb9 3 5 (by decide), hb9 3 6 (by decide), hb9 3 7 (by decide),
    hb9 4 5 (by decide), hb9 4 7 (by decide), hb9 5 7 (by decide), hb9 6 7 (by decide),
    hb17 0 3 (by decide), hb17 0 6 (by decide), hb17 1 4 (by decide), hb17 1 5 (by decide),
    hb17 2 4 (by decide), hb17 2 6 (by decide), hb17 3 5 (by decide), hb17 3 6 (by decide), hb17 3 7 (by decide),
    hb17 4 5 (by decide), hb17 4 7 (by decide), hb17 5 7 (by decide), hb17 6 7 (by decide),
    hb25 0 3 (by decide), hb25 0 6 (by decide), hb25 1 4 (by decide), hb25 1 5 (by decide),
    hb25 2 4 (by decide), hb25 2 6 (by decide), hb25 3 5 (by decide), hb25 3 6 (by decide), hb25 3 7 (by decide),
    hb25 4 5 (by decide), hb25 4 7 (by decide), hb25 5 7 (by decide), hb25 6 7 (by decide),
    hb33 0 3 (by decide), hb33 0 6 (by decide), hb33 1 4 (by decide), hb33 1 5 (by decide),
    hb33 2 4 (by decide), hb33 2 6 (by decide), hb33 3 5 (by decide), hb33 3 6 (by decide), hb33 3 7 (by decide),
    hb33 4 5 (by decide), hb33 4 7 (by decide), hb33 5 7 (by decide), hb33 6 7 (by decide),
    h0 ▸ h9 ▸ hψ 0 4 (by decide), h0 ▸ h5 ▸ hψ 0 7 (by decide), h0 ▸ h7 ▸ hψ 0 11 (by decide),
    h1 ▸ h11 ▸ hψ 1 4 (by decide), h1 ▸ h4 ▸ hψ 1 6 (by decide), h1 ▸ h35 ▸ hψ 1 9 (by decide),
    h2 ▸ h18 ▸ hψ 2 5 (by decide), h2 ▸ h4 ▸ hψ 2 6 (by decide), h2 ▸ h6 ▸ hψ 2 10 (by decide),
    h3 ▸ h17 ▸ hψ 3 5 (by decide), h3 ▸ h5 ▸ hψ 3 7 (by decide), h3 ▸ h25 ▸ hψ 3 8 (by decide),
    h11 ▸ h33 ▸ hψ 4 9 (by decide), h7 ▸ h9 ▸ hψ 11 4 (by decide), h8 ▸ h10 ▸ hψ 12 4 (by decide),
    h17 ▸ h26 ▸ hψ 5 8 (by decide), h6 ▸ h19 ▸ hψ 10 5 (by decide), h8 ▸ h19 ▸ hψ 12 5 (by decide),
    h4 ▸ h35 ▸ hψ 6 9 (by decide), h5 ▸ h25 ▸ hψ 7 8 (by decide), h7 ▸ h27 ▸ hψ 11 8 (by decide),
    h8 ▸ h27 ▸ hψ 12 8 (by decide), h6 ▸ h34 ▸ hψ 10 9 (by decide), h8 ▸ h33 ▸ hψ 12 9 (by decide)⟩

/-- Every boundary pair `(a, b) ∈ Fin 3 × Fin 3` extends to a proper `3`-coloring of
`gjsCrossoverGadgetDeg4` with `χ 0 = a ∧ χ 1 = b ∧ χ 2 = a ∧ χ 3 = b`. -/
theorem gjsCrossoverGadgetDeg4_all_nine_extensions (a b : Fin 3) :
    ∃ χ : Fin 41 → Fin 3, IsProperKColoring gjsCrossoverGadgetDeg4 3 χ ∧
      χ 0 = a ∧ χ 1 = b ∧ χ 2 = a ∧ χ 3 = b := by
  obtain ⟨ψ, hψ, h0, h1, h2, h3⟩ := gjsCrossoverGadget_all_nine_extensions a b
  obtain ⟨hp, g0, g1, g2, g3⟩ := liftG24ToDeg4_isProper ψ hψ
  exact ⟨liftG24ToDeg4 ψ, hp, g0.trans h0, g1.trans h1, g2.trans h2, g3.trans h3⟩

/-! ## Section 2: `O(n + m²)` Planarization Compiler (`gjsPlanarize3Color`) -/

/-- Reflects `(x, y)` across the main diagonal `x = y`. -/
private def swapGP (p : GridPoint) : GridPoint := ⟨p.y, p.x⟩

/-- Reflects across `x = y` iff `horiz = false`, normalizing vertical bridges to horizontal ones. -/
private def swapIf (horiz : Bool) (p : GridPoint) : GridPoint :=
  if horiz then p else swapGP p

/-- Edge list inside a `41`-vertex cell block implementing `gjsDegSplitter3` on ports
`1` (North), `2` (East), and `3` (South), leaving `0` (West) and `9..40` isolated. -/
def h3RightEdges : List (Fin 41 × Fin 41) :=
  [(1, 5), (1, 6), (2, 5), (2, 7), (3, 4), (3, 7),
   (4, 6), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]

/-- Straight-line coordinates inside `[-2400, 2400]²` for `h3RightEdges` (`1=(0,2400)`,
`2=(2400,0)`, `3=(0,-2400)`, `0=(-2400,0)`, all non-ports strictly inside `[-2000, 1080]²`). -/
def h3RightPosArr : Vector GridPoint 41 :=
  #v[⟨-2400, 0⟩, ⟨0, 2400⟩, ⟨2400, 0⟩, ⟨0, -2400⟩,
     ⟨120, -720⟩, ⟨240, 1680⟩, ⟨720, 0⟩, ⟨360, -1920⟩, ⟨1080, -480⟩,
     ⟨-2000, -2000⟩, ⟨-1900, -2000⟩, ⟨-1800, -2000⟩, ⟨-1700, -2000⟩,
     ⟨-1600, -2000⟩, ⟨-1500, -2000⟩, ⟨-1400, -2000⟩, ⟨-1300, -2000⟩,
     ⟨-2000, -1900⟩, ⟨-1900, -1900⟩, ⟨-1800, -1900⟩, ⟨-1700, -1900⟩,
     ⟨-1600, -1900⟩, ⟨-1500, -1900⟩, ⟨-1400, -1900⟩, ⟨-1300, -1900⟩,
     ⟨-2000, -1800⟩, ⟨-1900, -1800⟩, ⟨-1800, -1800⟩, ⟨-1700, -1800⟩,
     ⟨-1600, -1800⟩, ⟨-1500, -1800⟩, ⟨-1400, -1800⟩, ⟨-1300, -1800⟩,
     ⟨-2000, -1700⟩, ⟨-1900, -1700⟩, ⟨-1800, -1700⟩, ⟨-1700, -1700⟩,
     ⟨-1600, -1700⟩, ⟨-1500, -1700⟩, ⟨-1400, -1700⟩, ⟨-1300, -1700⟩]

/-- Coordinate placement function for the right-branch `H₃` cell template. -/
def h3RightPos (v : Fin 41) : GridPoint :=
  h3RightPosArr[v.val]

/-- Edge list inside a `41`-vertex cell block implementing `gjsDegSplitter3` on ports
`0` (West), `1` (North), and `3` (South), leaving `2` (East) and `9..40` isolated. -/
def h3LeftEdges : List (Fin 41 × Fin 41) :=
  [(0, 5), (0, 7), (1, 5), (1, 6), (3, 4), (3, 7),
   (4, 6), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]

/-- Straight-line coordinates inside `[-2400, 2400]²` for `h3LeftEdges`. -/
def h3LeftPos (v : Fin 41) : GridPoint :=
  if v.val ≤ 3 then h3RightPos v
  else ⟨-(h3RightPos v).x, (h3RightPos v).y⟩

/-- Straight-line planarity certificate for the `h3Right` `41`-vertex cell template. -/
theorem h3Right_fast : checkEdgesFast h3RightPos h3RightEdges = true := by decide

/-- Straight-line planarity certificate for the `h3Left` `41`-vertex cell template. -/
theorem h3Left_fast : checkEdgesFast h3LeftPos h3LeftEdges = true := by decide

/-- `h3RightEdges` enforces `χ 3 = χ 1 ∧ χ 1 = χ 2` in every proper `3`-coloring. -/
theorem h3Right_all_equal (χ : Fin 41 → Fin 3)
    (hχ : ∀ e ∈ h3RightEdges, χ e.1 ≠ χ e.2) : χ 3 = χ 1 ∧ χ 1 = χ 2 := by
  let ψ : Fin 8 → Fin 3 := fun i => match i.val with
    | 0 => χ 3 | 1 => χ 1 | 2 => χ 2 | 3 => χ 4 | 4 => χ 5 | 5 => χ 6 | 6 => χ 7 | _ => χ 8
  apply gjsDegSplitter3_all_equal ψ (isProperKColoring_of_edge_all gjsDegSplitter3Edges ψ _)
  simp only [gjsDegSplitter3Edges, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq, ψ]
  have hm : ∀ a b : Fin 41, (a, b) ∈ h3RightEdges → χ a ≠ χ b := fun a b h => hχ (a, b) h
  exact ⟨hm 3 4 (by decide), hm 3 7 (by decide), hm 1 5 (by decide), hm 1 6 (by decide), hm 2 5 (by decide),
    hm 2 7 (by decide), hm 4 6 (by decide), hm 4 7 (by decide), hm 4 8 (by decide), hm 5 6 (by decide),
    hm 5 8 (by decide), hm 6 8 (by decide), hm 7 8 (by decide)⟩

/-- Every color `c : Fin 3` extends cleanly to `h3RightEdges` (fixing ports `0..3` to `c`). -/
def h3RightWitness (c : Fin 3) (v : Fin 41) : Fin 3 :=
  if v.val ≤ 3 then c else if hv : v.val ≤ 8 then gjsDegSplitter3Witness0Arr[v.val - 1]'(by omega) + c else 0

/-- `h3RightWitness c` properly `3`-colors `h3RightEdges` with ports `1, 2, 3` colored `c`. -/
theorem h3RightWitness_spec (c : Fin 3) :
    (∀ e ∈ h3RightEdges, h3RightWitness c e.1 ≠ h3RightWitness c e.2) ∧
      h3RightWitness c 1 = c ∧ h3RightWitness c 2 = c ∧ h3RightWitness c 3 = c := by
  refine ⟨fun e he => ?_, by simp [h3RightWitness], by simp [h3RightWitness], by simp [h3RightWitness]⟩
  simpa [bne_iff_ne] using List.all_eq_true.mp (by fin_cases c <;> decide :
    h3RightEdges.all (fun e => h3RightWitness c e.1 != h3RightWitness c e.2) = true) e he

/-- `h3LeftEdges` enforces `χ 3 = χ 1 ∧ χ 1 = χ 0` in every proper `3`-coloring. -/
theorem h3Left_all_equal (χ : Fin 41 → Fin 3)
    (hχ : ∀ e ∈ h3LeftEdges, χ e.1 ≠ χ e.2) : χ 3 = χ 1 ∧ χ 1 = χ 0 := by
  let ψ : Fin 8 → Fin 3 := fun i => match i.val with
    | 0 => χ 3 | 1 => χ 1 | 2 => χ 0 | 3 => χ 4 | 4 => χ 5 | 5 => χ 6 | 6 => χ 7 | _ => χ 8
  apply gjsDegSplitter3_all_equal ψ (isProperKColoring_of_edge_all gjsDegSplitter3Edges ψ _)
  simp only [gjsDegSplitter3Edges, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq, ψ]
  have hm : ∀ a b : Fin 41, (a, b) ∈ h3LeftEdges → χ a ≠ χ b := fun a b h => hχ (a, b) h
  exact ⟨hm 3 4 (by decide), hm 3 7 (by decide), hm 1 5 (by decide), hm 1 6 (by decide), hm 0 5 (by decide),
    hm 0 7 (by decide), hm 4 6 (by decide), hm 4 7 (by decide), hm 4 8 (by decide), hm 5 6 (by decide),
    hm 5 8 (by decide), hm 6 8 (by decide), hm 7 8 (by decide)⟩

/-- `h3RightWitness c` also properly `3`-colors `h3LeftEdges` with ports `0, 1, 3` colored `c`. -/
theorem h3LeftWitness_spec (c : Fin 3) :
    (∀ e ∈ h3LeftEdges, h3RightWitness c e.1 ≠ h3RightWitness c e.2) ∧
      h3RightWitness c 0 = c ∧ h3RightWitness c 1 = c ∧ h3RightWitness c 3 = c := by
  refine ⟨fun e he => ?_, by simp [h3RightWitness], by simp [h3RightWitness], by simp [h3RightWitness]⟩
  simpa [bne_iff_ne] using List.all_eq_true.mp (by fin_cases c <;> decide :
    h3LeftEdges.all (fun e => h3RightWitness c e.1 != h3RightWitness c e.2) = true) e he

/-- Active vertices of `G`: deduplicated list of edge endpoints appearing in `orderedEdges G`. -/
def activeVerts {n : Nat} (G : GJSGraph n) : List (Fin n) :=
  ((orderedEdges G).flatMap fun e => [e.1, e.2]).dedup

/-- Length of `activeVerts G` is at most `2 * edgeCount G`. -/
theorem activeVerts_length_le {n : Nat} (G : GJSGraph n) :
    (activeVerts G).length ≤ 2 * edgeCount G := by
  unfold activeVerts edgeCount
  have h1 : (((orderedEdges G).flatMap fun e => [e.1, e.2]).dedup).length ≤
      ((orderedEdges G).flatMap fun e => [e.1, e.2]).length :=
    List.Sublist.length_le (List.dedup_sublist _)
  have h2 : ((orderedEdges G).flatMap fun e => [e.1, e.2]).length =
      2 * (orderedEdges G).length := by
    induction orderedEdges G with
    | nil => simp
    | cons e es ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at ih ⊢
        omega
  omega

/-- Number of vertices allocated by `gjsPlanarize3Color G`: `n + 45 * |activeVerts G| * m`. -/
def gjsPlanarizeVerts {n : Nat} (G : GJSGraph n) : Nat :=
  n + 45 * (activeVerts G).length * (orderedEdges G).length

/-- Quadratic edge bound `gjsPlanarizeVerts G ≤ n + 90 * (edgeCount G)^2`. -/
theorem gjsPlanarizeVerts_le {n : Nat} (G : GJSGraph n) :
    gjsPlanarizeVerts G ≤ n + 90 * (edgeCount G) ^ 2 := by
  unfold gjsPlanarizeVerts
  have hk := activeVerts_length_le G
  unfold edgeCount at hk ⊢
  have hmul : 45 * (activeVerts G).length * (orderedEdges G).length ≤
      45 * (2 * (orderedEdges G).length) * (orderedEdges G).length :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 45 hk)
  nlinarith

/-- Cell role inside the orthogonal planarization grid for `(c, j)`. -/
inductive PlanarizeCellKind where
  | cross
  | right
  | left
  deriving DecidableEq, Repr

/-- Column index endpoints `(a_j, b_j)` (`a_j < b_j`) of ordered edge `j` in `activeVerts G`. -/
def edgeActiveCols {n : Nat} (G : GJSGraph n) (j : Fin (orderedEdges G).length) : Nat × Nat :=
  let es := orderedEdges G
  let e := es[j]
  let acts := activeVerts G
  let c₁ := acts.idxOf e.1
  let c₂ := acts.idxOf e.2
  (min c₁ c₂, max c₁ c₂)

/-- Both endpoints of edge `j` lie in `activeVerts G` cleanly separated (`a_j < b_j < k`). -/
theorem edgeActiveCols_lt {n : Nat} (G : GJSGraph n) (j : Fin (orderedEdges G).length) :
    (edgeActiveCols G j).1 < (edgeActiveCols G j).2 ∧
      (edgeActiveCols G j).2 < (activeVerts G).length := by
  unfold edgeActiveCols
  let es := orderedEdges G
  set e := es[j]
  let acts := activeVerts G
  have he_mem : e ∈ orderedEdges G := List.getElem_mem j.isLt
  have h1_mem : e.1 ∈ acts := by
    dsimp only [acts]; rw [activeVerts, List.mem_dedup, List.mem_flatMap]; exact ⟨e, he_mem, by simp⟩
  have h2_mem : e.2 ∈ acts := by
    dsimp only [acts]; rw [activeVerts, List.mem_dedup, List.mem_flatMap]; exact ⟨e, he_mem, by simp⟩
  have hi1 : acts.idxOf e.1 < acts.length := List.idxOf_lt_length_iff.mpr h1_mem
  have hi2 : acts.idxOf e.2 < acts.length := List.idxOf_lt_length_iff.mpr h2_mem
  have hne : e.1 ≠ e.2 := by
    have hlt := ((mem_orderedEdges_iff G e.1 e.2).mp he_mem).1
    intro heq; rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
  have hidx_ne : acts.idxOf e.1 ≠ acts.idxOf e.2 := by
    intro heq
    have hget1 : acts[acts.idxOf e.1] = e.1 := List.getElem_idxOf hi1
    have hget2 : acts[acts.idxOf e.2] = e.2 := List.getElem_idxOf hi2
    have h_eq : acts[acts.idxOf e.1] = acts[acts.idxOf e.2] := by simp [heq]
    exact hne (hget1.symm.trans (h_eq.trans hget2))
  change min (acts.idxOf e.1) (acts.idxOf e.2) < max (acts.idxOf e.1) (acts.idxOf e.2) ∧
    max (acts.idxOf e.1) (acts.idxOf e.2) < acts.length
  omega

/-- Classifies the cell template used at grid coordinate `(c, j)`. -/
def planarizeCellKind {n : Nat} (G : GJSGraph n)
    (c : Fin (activeVerts G).length) (j : Fin (orderedEdges G).length) : PlanarizeCellKind :=
  let (a, b) := edgeActiveCols G j
  if a < c.val ∧ c.val < b then .cross
  else if c.val < b then .right
  else .left

/-- Base vertex offset `n + 45 * (c * m + j)` for cell `(c, j)`. -/
def planarizeCellBase {n : Nat} (G : GJSGraph n) (c j : Nat) : Nat :=
  n + 45 * (c * (orderedEdges G).length + j)

/-- Bound helper showing `planarizeCellBase G c j + 45 ≤ gjsPlanarizeVerts G` whenever
`c < k` and `j < m`. -/
theorem planarizeCellBase_add_le {n : Nat} (G : GJSGraph n) {c j : Nat}
    (hc : c < (activeVerts G).length) (hj : j < (orderedEdges G).length) :
    planarizeCellBase G c j + 45 ≤ gjsPlanarizeVerts G := by
  unfold planarizeCellBase gjsPlanarizeVerts
  set k := (activeVerts G).length
  set m := (orderedEdges G).length
  have h1 : c * m + j + 1 ≤ (c + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (c + 1) * m ≤ k * m := Nat.mul_le_mul_right m hc
  have h3 : 45 * (c * m + j) + 45 = 45 * (c * m + j + 1) := by ring
  have h4 : 45 * (c * m + j + 1) ≤ 45 * k * m := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 45 (Nat.le_trans h1 h2)
  omega

/-- Template edge list for a `PlanarizeCellKind`. -/
def cellKindEdges : PlanarizeCellKind → List (Fin 41 × Fin 41)
  | .cross => gjsCrossoverDeg4Edges
  | .right => h3RightEdges
  | .left => h3LeftEdges

/-- Template coordinate placement for a `PlanarizeCellKind`. -/
def cellKindPos : PlanarizeCellKind → Fin 41 → GridPoint
  | .cross => gjsCrossoverDeg4Pos
  | .right => h3RightPos
  | .left => h3LeftPos

/-- Builds all sorted edges `(Fin N × Fin N)` of `gjsPlanarize3Color G`. -/
def planarizeEdges {n : Nat} (G : GJSGraph n) :
    List (Fin (gjsPlanarizeVerts G) × Fin (gjsPlanarizeVerts G)) :=
  let k := (activeVerts G).length
  let m := (orderedEdges G).length
  let mkV (idx : Nat) (h : idx < gjsPlanarizeVerts G) : Fin (gjsPlanarizeVerts G) := ⟨idx, h⟩
  let cellEdges := (List.finRange k).flatMap fun c =>
    (List.finRange m).flatMap fun j =>
      let base := planarizeCellBase G c.val j.val
      have hbase : base + 45 ≤ gjsPlanarizeVerts G := planarizeCellBase_add_le G c.isLt j.isLt
      (cellKindEdges (planarizeCellKind G c j)).map fun e =>
        (mkV (base + e.1.val) (by omega), mkV (base + e.2.val) (by omega))
  let hBridges := (List.finRange k).flatMap fun c =>
    (List.finRange m).flatMap fun j =>
      if hc : c.val + 1 < k then
        let a := (edgeActiveCols G j).1
        let b := (edgeActiveCols G j).2
        let base := planarizeCellBase G c.val j.val
        let next := planarizeCellBase G (c.val + 1) j.val
        have hbase : base + 45 ≤ gjsPlanarizeVerts G := planarizeCellBase_add_le G c.isLt j.isLt
        have hnext : next + 45 ≤ gjsPlanarizeVerts G := planarizeCellBase_add_le G hc j.isLt
        let E := mkV (base + 2) (by omega)
        let W := mkV (next + 0) (by omega)
        if a ≤ c.val ∧ c.val + 1 < b then
          let x := mkV (base + 41) (by omega)
          let y := mkV (base + 42) (by omega)
          [(E, x), (E, y), (x, y), (x, W), (y, W)]
        else if c.val + 1 = b then [(E, W)] else []
      else []
  let vBridges := (List.finRange k).flatMap fun c =>
    (List.finRange m).flatMap fun j =>
      if hj : j.val + 1 < m then
        let base := planarizeCellBase G c.val j.val
        let up := planarizeCellBase G c.val (j.val + 1)
        have hbase : base + 45 ≤ gjsPlanarizeVerts G := planarizeCellBase_add_le G c.isLt j.isLt
        have hup : up + 45 ≤ gjsPlanarizeVerts G := planarizeCellBase_add_le G c.isLt hj
        let N := mkV (base + 1) (by omega)
        let S := mkV (up + 3) (by omega)
        let x := mkV (base + 43) (by omega)
        let y := mkV (base + 44) (by omega)
        [(N, x), (N, y), (x, y), (x, S), (y, S)]
      else []
  cellEdges ++ hBridges ++ vBridges

/-- The polynomial-size `O(n + m²)` planarization graph `gjsPlanarize3Color G` preserving
`3`-colorability. -/
def gjsPlanarize3Color {n : Nat} (G : GJSGraph n) : GJSGraph (gjsPlanarizeVerts G) :=
  graphFromEdges (gjsPlanarizeVerts G)
    ((planarizeEdges G).map fun p => (p.1.val, p.2.val))

/-- Exact integer lattice coordinates for `gjsPlanarize3Color G`, placing base vertex `i < n` at
`(10000*i, -10000)`, cell `(c, j)` inside `[10000*c ± 2400] × [10000*j ± 2400]`, horizontal bridge
midpoints at `(10000*c + 5000, 10000*j ± 200)`, and vertical bridge midpoints at
`(10000*c ± 200, 10000*j + 5000)`. -/
def planarizePos {n : Nat} (G : GJSGraph n) (v : Fin (gjsPlanarizeVerts G)) : GridPoint :=
  let m := (orderedEdges G).length
  if v.val < n then ⟨10000 * (v.val : Int), -10000⟩
  else if m = 0 then ⟨0, 0⟩
  else
    let off := v.val - n
    let cellIdx := off / 45
    let loc := off % 45
    let c := cellIdx / m
    let j := cellIdx % m
    let cx : Int := 10000 * (c : Int)
    let cy : Int := 10000 * (j : Int)
    if hc : c < (activeVerts G).length then
      if hj : j < m then
        if hloc : loc < 41 then
          let p := cellKindPos (planarizeCellKind G ⟨c, hc⟩ ⟨j, hj⟩) ⟨loc, hloc⟩
          ⟨cx + p.x, cy + p.y⟩
        else if loc = 41 then ⟨cx + 5000, cy + 200⟩
        else if loc = 42 then ⟨cx + 5000, cy - 200⟩
        else if loc = 43 then ⟨cx + 200, cy + 5000⟩
        else ⟨cx - 200, cy + 5000⟩
      else ⟨cx, cy⟩
    else ⟨cx, cy⟩

/-- Shared arithmetic decoder for cell `(c, j)` local offsets `0..44`. -/
private theorem cellIdx_decode {n m c j loc : Nat} (hj : j < m) (hloc : loc < 45) :
    let off := n + 45 * (c * m + j) + loc - n
    off / 45 / m = c ∧ off / 45 % m = j ∧ off % 45 = loc := by
  have hm : 0 < m := Nat.zero_lt_of_lt hj
  have h0 : n + 45 * (c * m + j) + loc - n = 45 * (c * m + j) + loc := by omega
  have h1 : (45 * (c * m + j) + loc) / 45 = c * m + j := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hloc, Nat.add_zero]
  have h2 : (45 * (c * m + j) + loc) % 45 = loc := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hloc]
  have h3 : (c * m + j) / m = c := by
    rw [Nat.mul_comm c m, Nat.mul_add_div hm, Nat.div_eq_of_lt hj, Nat.add_zero]
  have h4 : (c * m + j) % m = j := by
    rw [Nat.mul_comm c m, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  exact ⟨by rw [h0, h1, h3], by rw [h0, h1, h4], by rw [h0, h2]⟩

/-- Helper recovering cell/local coordinates of `base + loc` inside `planarizePos`. -/
private theorem planarizePos_cell {n : Nat} (G : GJSGraph n)
    (c : Fin (activeVerts G).length) (j : Fin (orderedEdges G).length)
    (loc : Nat) (hloc : loc < 45)
    (hv : planarizeCellBase G c.val j.val + loc < gjsPlanarizeVerts G) :
    let cx : Int := 10000 * (c.val : Int)
    let cy : Int := 10000 * (j.val : Int)
    planarizePos G ⟨planarizeCellBase G c.val j.val + loc, hv⟩ =
      if hl : loc < 41 then
        let p := cellKindPos (planarizeCellKind G c j) ⟨loc, hl⟩
        ⟨cx + p.x, cy + p.y⟩
      else if loc = 41 then ⟨cx + 5000, cy + 200⟩
      else if loc = 42 then ⟨cx + 5000, cy - 200⟩
      else if loc = 43 then ⟨cx + 200, cy + 5000⟩
      else ⟨cx - 200, cy + 5000⟩ := by
  have hm : (orderedEdges G).length ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
  have hsub : (⟨planarizeCellBase G c.val j.val + loc, hv⟩ : Fin (gjsPlanarizeVerts G)) =
      ⟨n + 45 * (c.val * (orderedEdges G).length + j.val) + loc, hv⟩ := rfl
  rw [hsub]
  dsimp only [planarizePos]
  have hge : ¬(n + 45 * (c.val * (orderedEdges G).length + j.val) + loc < n) := by omega
  rcases cellIdx_decode j.isLt hloc (n := n) (c := c.val) with ⟨hc_eq, hj_eq, hl_eq⟩
  simp only [hge, hm, ↓reduceIte, hc_eq, hj_eq, hl_eq, c.isLt, j.isLt, ↓reduceDIte]

/-- All `cellKindEdges k` entries satisfy `e.1.val < e.2.val`. -/
private theorem cellKindEdges_sorted (k : PlanarizeCellKind) :
    (cellKindEdges k).all (fun e => decide (e.1.val < e.2.val)) = true := by
  cases k <;> decide

/-- All `cellKindEdges k` entries pass `checkEdgesFast (cellKindPos k)`. -/
private theorem cellKindEdges_fast (k : PlanarizeCellKind) :
    checkEdgesFast (cellKindPos k) (cellKindEdges k) = true := by
  cases k
  · exact (by decide : checkEdgesFast gjsCrossoverDeg4Pos gjsCrossoverDeg4Edges = true)
  · exact h3Right_fast
  · exact h3Left_fast

/-- Every point `cellKindPos k v` lies in `[-2400, 2400]²`, and every non-port vertex `4 ≤ v.val`
lies strictly inside `[-2000, 2000]²`. -/
private theorem cellKindPos_bounds (k : PlanarizeCellKind) (v : Fin 41) :
    -2400 ≤ (cellKindPos k v).x ∧ (cellKindPos k v).x ≤ 2400 ∧
      -2400 ≤ (cellKindPos k v).y ∧ (cellKindPos k v).y ≤ 2400 ∧
      (4 ≤ v.val → -2000 ≤ (cellKindPos k v).x ∧ (cellKindPos k v).x ≤ 2000 ∧
        -2000 ≤ (cellKindPos k v).y ∧ (cellKindPos k v).y ≤ 2000) := by
  cases k <;> revert v <;> decide

/-- Exact port template coordinates `(0=W, 1=N, 2=E, 3=S)` for every `PlanarizeCellKind`. -/
private theorem cell_port_pt (k : PlanarizeCellKind) (p : Fin 4) :
    cellKindPos k ⟨p.val, by omega⟩ = match p.val with
      | 0 => ⟨-2400, 0⟩ | 1 => ⟨0, 2400⟩ | 2 => ⟨2400, 0⟩ | _ => ⟨0, -2400⟩ := by
  cases k <;> revert p <;> decide

/-- Boolean predicate certifying that neighbor `v` lies in the strict inward `45°` cone at port `u`. -/
private def portConeCheck (k : PlanarizeCellKind) (u v : Fin 41) : Bool :=
  if u.val == 0 then 0 < (cellKindPos k v).x + 2400 &&
    Int.natAbs (cellKindPos k v).y < Int.natAbs ((cellKindPos k v).x + 2400)
  else if u.val == 1 then (cellKindPos k v).y < 2400 &&
    Int.natAbs (cellKindPos k v).x < Int.natAbs (2400 - (cellKindPos k v).y)
  else if u.val == 2 then (cellKindPos k v).x < 2400 &&
    Int.natAbs (cellKindPos k v).y < Int.natAbs (2400 - (cellKindPos k v).x)
  else if u.val == 3 then 0 < (cellKindPos k v).y + 2400 &&
    Int.natAbs (cellKindPos k v).x < Int.natAbs ((cellKindPos k v).y + 2400)
  else true

/-- Every port-incident edge in `cellKindEdges k` passes `portConeCheck`. -/
private theorem cellKindEdges_portConeOk (k : PlanarizeCellKind) :
    (cellKindEdges k).all (fun e => portConeCheck k e.1 e.2 && portConeCheck k e.2 e.1) = true := by
  cases k <;> decide

/-- Local inward `45°` cone inequality for any port-incident edge inside `cellKindEdges k`. -/
private theorem cell_cone_local (k : PlanarizeCellKind) {q : Fin 41 × Fin 41}
    (hq : q ∈ cellKindEdges k) {u v : Fin 41} (huv : u = q.1 ∧ v = q.2 ∨ u = q.2 ∧ v = q.1)
    {p : Fin 4} (hup : u.val = p.val) :
    let su := cellKindPos k u; let sv := cellKindPos k v
    match p.val with
    | 0 => su.x < sv.x ∧ Int.natAbs (sv.y - su.y) < Int.natAbs (sv.x - su.x)
    | 1 => sv.y < su.y ∧ Int.natAbs (sv.x - su.x) < Int.natAbs (sv.y - su.y)
    | 2 => sv.x < su.x ∧ Int.natAbs (sv.y - su.y) < Int.natAbs (sv.x - su.x)
    | _ => su.y < sv.y ∧ Int.natAbs (sv.x - su.x) < Int.natAbs (sv.y - su.y) := by
  have hall := List.all_eq_true.mp (cellKindEdges_portConeOk k) q hq
  simp only [Bool.and_eq_true] at hall
  have hpc : portConeCheck k u v = true := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hall.1; exact hall.2]
  have hu_eq : u = ⟨p.val, by omega⟩ := Fin.ext hup
  have hpt := hu_eq ▸ cell_port_pt k p
  fin_cases p <;> dsimp only <;> rw [hpt] <;> unfold portConeCheck at hpc
  · simp only [hup, show ((0 : Nat) == 0) = true by decide, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpc
    simp only [sub_zero, sub_neg_eq_add]; omega
  · simp only [hup, show ((1 : Nat) == 0) = false by decide, show ((1 : Nat) == 1) = true by decide,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpc
    have hcomm : Int.natAbs (2400 - (cellKindPos k v).y) = Int.natAbs ((cellKindPos k v).y - 2400) := by omega
    simp only [sub_zero]; omega
  · simp only [hup, show ((2 : Nat) == 0) = false by decide, show ((2 : Nat) == 1) = false by decide,
      show ((2 : Nat) == 2) = true by decide, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at hpc
    have hcomm : Int.natAbs (2400 - (cellKindPos k v).x) = Int.natAbs ((cellKindPos k v).x - 2400) := by omega
    simp only [sub_zero]; omega
  · simp only [hup, show ((3 : Nat) == 0) = false by decide, show ((3 : Nat) == 1) = false by decide,
      show ((3 : Nat) == 2) = false by decide, show ((3 : Nat) == 3) = true by decide,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpc
    simp only [sub_zero, sub_neg_eq_add]; omega

/-- Translation preserves `onClosedSeg`, `segsOverlapAtShared`, and `disjointSegsIntersect`. -/
private theorem translate_predicates (dx dy : Int) :
    let tr := fun p : GridPoint => (⟨dx + p.x, dy + p.y⟩ : GridPoint)
    (∀ a b c, onClosedSeg (tr a) (tr b) (tr c) = onClosedSeg a b c) ∧
    (∀ s a b, segsOverlapAtShared (tr s) (tr a) (tr b) = segsOverlapAtShared s a b) ∧
    (∀ p₁ q₁ p₂ q₂, disjointSegsIntersect (tr p₁) (tr q₁) (tr p₂) (tr q₂) =
      disjointSegsIntersect p₁ q₁ p₂ q₂) := by
  dsimp only
  have ho : ∀ a b c : GridPoint, orient2 ⟨dx + a.x, dy + a.y⟩ ⟨dx + b.x, dy + b.y⟩ ⟨dx + c.x, dy + c.y⟩ =
      orient2 a b c := fun a b c => by unfold orient2; ring
  have hon : ∀ a b c : GridPoint, onClosedSeg ⟨dx + a.x, dy + a.y⟩ ⟨dx + b.x, dy + b.y⟩ ⟨dx + c.x, dy + c.y⟩ =
      onClosedSeg a b c := fun a b c => by
    unfold onClosedSeg; simp only [ho]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, min_le_iff, le_max_iff]
    constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> exact ⟨h1, by omega, by omega, by omega, by omega⟩
  refine ⟨hon, fun s a b => ?_, fun p₁ q₁ p₂ q₂ => ?_⟩
  · unfold segsOverlapAtShared; simp only [ho]
    rw [show (dx + a.x - (dx + s.x)) * (dx + b.x - (dx + s.x)) + (dy + a.y - (dy + s.y)) * (dy + b.y - (dy + s.y)) =
      (a.x - s.x) * (b.x - s.x) + (a.y - s.y) * (b.y - s.y) by ring]
  · unfold disjointSegsIntersect
    have hbox :
        decide (min (dx + p₁.x) (dx + q₁.x) ≤ max (dx + p₂.x) (dx + q₂.x) ∧
          min (dx + p₂.x) (dx + q₂.x) ≤ max (dx + p₁.x) (dx + q₁.x) ∧
          min (dy + p₁.y) (dy + q₁.y) ≤ max (dy + p₂.y) (dy + q₂.y) ∧
          min (dy + p₂.y) (dy + q₂.y) ≤ max (dy + p₁.y) (dy + q₁.y)) =
        decide (min p₁.x q₁.x ≤ max p₂.x q₂.x ∧ min p₂.x q₂.x ≤ max p₁.x q₁.x ∧
          min p₁.y q₁.y ≤ max p₂.y q₂.y ∧ min p₂.y q₂.y ≤ max p₁.y q₁.y) := by
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, min_le_iff, le_max_iff]
      constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by omega, by omega, by omega, by omega⟩
    dsimp only; rw [hbox]
    cases decide (min p₁.x q₁.x ≤ max p₂.x q₂.x ∧ min p₂.x q₂.x ≤ max p₁.x q₁.x ∧
      min p₁.y q₁.y ≤ max p₂.y q₂.y ∧ min p₂.y q₂.y ≤ max p₁.y q₁.y)
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ho, hon]

/-- Coordinate swap preserves `onClosedSeg`, `segsOverlapAtShared`, `disjointSegsIntersect`, and
`edgesIntersect`. -/
private theorem swapIf_edgesIntersect {n : Nat} (horiz : Bool)
    (pos : Fin n → GridPoint) (e₁ e₂ : Fin n × Fin n) :
    edgesIntersect (fun v => swapIf horiz (pos v)) e₁ e₂ = edgesIntersect pos e₁ e₂ := by
  cases horiz
  · change edgesIntersect (fun v => swapGP (pos v)) e₁ e₂ = edgesIntersect pos e₁ e₂
    have ho : ∀ a b c : GridPoint, orient2 (swapGP a) (swapGP b) (swapGP c) = -orient2 a b c :=
      fun a b c => by unfold orient2 swapGP; ring
    have hon : ∀ a b c : GridPoint, onClosedSeg (swapGP a) (swapGP b) (swapGP c) = onClosedSeg a b c := by
      intro a b c; unfold onClosedSeg; rw [ho]; unfold swapGP
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, min_le_iff, le_max_iff, Int.neg_eq_zero]
      constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> exact ⟨h1, by omega, by omega, by omega, by omega⟩
    have hov : ∀ s a b : GridPoint,
        segsOverlapAtShared (swapGP s) (swapGP a) (swapGP b) = segsOverlapAtShared s a b := by
      intro s a b; unfold segsOverlapAtShared; rw [ho]; unfold swapGP
      rw [show (a.y - s.y) * (b.y - s.y) + (a.x - s.x) * (b.x - s.x) =
        (a.x - s.x) * (b.x - s.x) + (a.y - s.y) * (b.y - s.y) by ring]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, Int.neg_eq_zero]
    have hdj : ∀ p₁ q₁ p₂ q₂ : GridPoint,
        disjointSegsIntersect (swapGP p₁) (swapGP q₁) (swapGP p₂) (swapGP q₂) =
          disjointSegsIntersect p₁ q₁ p₂ q₂ := by
      intro p₁ q₁ p₂ q₂; unfold disjointSegsIntersect; simp only [ho]
      have hbox :
          decide (min (swapGP p₁).x (swapGP q₁).x ≤ max (swapGP p₂).x (swapGP q₂).x ∧
            min (swapGP p₂).x (swapGP q₂).x ≤ max (swapGP p₁).x (swapGP q₁).x ∧
            min (swapGP p₁).y (swapGP q₁).y ≤ max (swapGP p₂).y (swapGP q₂).y ∧
            min (swapGP p₂).y (swapGP q₂).y ≤ max (swapGP p₁).y (swapGP q₁).y) =
          decide (min p₁.x q₁.x ≤ max p₂.x q₂.x ∧ min p₂.x q₂.x ≤ max p₁.x q₁.x ∧
            min p₁.y q₁.y ≤ max p₂.y q₂.y ∧ min p₂.y q₂.y ≤ max p₁.y q₁.y) := by
        unfold swapGP; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; tauto
      rw [hbox]; split_ifs
      · rfl
      · have hneg : ∀ x y : Int, ((-x > 0 ∧ -y < 0) ∨ (-x < 0 ∧ -y > 0)) ↔ ((x > 0 ∧ y < 0) ∨ (x < 0 ∧ y > 0)) :=
          fun x y => by omega
        simp only [hon, hneg]
    unfold edgesIntersect; split_ifs <;> simp [hov, hdj]
  · simp [swapIf]

/-- Opposite `45°` cones along the `x`-axis never overlap (`segsOverlapAtShared = false`). -/
private theorem opp_xcone_not_overlap {s a b : GridPoint}
    (ha : (a.x < s.x ∧ Int.natAbs (a.y - s.y) < Int.natAbs (a.x - s.x)) ∨
          (s.x < a.x ∧ Int.natAbs (a.y - s.y) < Int.natAbs (a.x - s.x)))
    (hb : (a.x < s.x ∧ s.x < b.x ∧ Int.natAbs (b.y - s.y) ≤ Int.natAbs (b.x - s.x)) ∨
          (s.x < a.x ∧ b.x < s.x ∧ Int.natAbs (b.y - s.y) ≤ Int.natAbs (b.x - s.x))) :
    segsOverlapAtShared s a b = false := by
  unfold segsOverlapAtShared; simp only [decide_eq_false_iff_not, not_and, not_lt]; intro _
  rcases ha with ⟨hax, hay⟩ | ⟨hax, hay⟩ <;> rcases hb with ⟨_, hbx, hby⟩ | ⟨_, hbx, hby⟩
  · have ha1 : -(s.x - a.x) ≤ a.y - s.y ∧ a.y - s.y ≤ s.x - a.x := by omega
    have hb1 : -(b.x - s.x) ≤ b.y - s.y ∧ b.y - s.y ≤ b.x - s.x := by omega
    have : (a.y - s.y) * (b.y - s.y) ≤ (s.x - a.x) * (b.x - s.x) := by nlinarith
    linarith
  · omega
  · omega
  · have ha1 : -(a.x - s.x) ≤ a.y - s.y ∧ a.y - s.y ≤ a.x - s.x := by omega
    have hb1 : -(s.x - b.x) ≤ b.y - s.y ∧ b.y - s.y ≤ s.x - b.x := by omega
    have : (a.y - s.y) * (b.y - s.y) ≤ (a.x - s.x) * (s.x - b.x) := by nlinarith
    linarith

/-- Box-separated segments cannot satisfy `disjointSegsIntersect`. -/
private theorem disjointSegsIntersect_of_box_sep {p₁ q₁ p₂ q₂ : GridPoint}
    (hsep : max p₁.x q₁.x < min p₂.x q₂.x ∨ max p₂.x q₂.x < min p₁.x q₁.x ∨
            max p₁.y q₁.y < min p₂.y q₂.y ∨ max p₂.y q₂.y < min p₁.y q₁.y) :
    disjointSegsIntersect p₁ q₁ p₂ q₂ = false := by
  unfold disjointSegsIntersect
  rw [show decide (min p₁.x q₁.x ≤ max p₂.x q₂.x ∧ min p₂.x q₂.x ≤ max p₁.x q₁.x ∧
    min p₁.y q₁.y ≤ max p₂.y q₂.y ∧ min p₂.y q₂.y ≤ max p₁.y q₁.y) = false from by rw [decide_eq_false_iff_not]; omega]
  rfl

/-- Point strictly outside a segment's bounding box cannot satisfy `onClosedSeg`. -/
private theorem onClosedSeg_of_box_out {a b c : GridPoint}
    (hout : c.x < min a.x b.x ∨ max a.x b.x < c.x ∨ c.y < min a.y b.y ∨ max a.y b.y < c.y) :
    onClosedSeg a b c = false := by
  unfold onClosedSeg; rw [decide_eq_false_iff_not]; omega

/-- Symmetry of `disjointSegsIntersect`. -/
private theorem disjointSegsIntersect_symm (p₁ q₁ p₂ q₂ : GridPoint) :
    disjointSegsIntersect p₁ q₁ p₂ q₂ = disjointSegsIntersect p₂ q₂ p₁ q₁ := by
  unfold disjointSegsIntersect
  have hbox :
      decide (min p₁.x q₁.x ≤ max p₂.x q₂.x ∧ min p₂.x q₂.x ≤ max p₁.x q₁.x ∧
        min p₁.y q₁.y ≤ max p₂.y q₂.y ∧ min p₂.y q₂.y ≤ max p₁.y q₁.y) =
      decide (min p₂.x q₂.x ≤ max p₁.x q₁.x ∧ min p₁.x q₁.x ≤ max p₂.x q₂.x ∧
        min p₂.y q₂.y ≤ max p₁.y q₁.y ∧ min p₁.y q₁.y ≤ max p₂.y q₂.y) := by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; tauto
  dsimp only; rw [hbox]; split_ifs
  · rfl
  · apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor <;>
    · rintro ((((⟨h1, h2⟩ | ha) | hb) | hc) | hd)
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h2, h1⟩)))
      · exact Or.inl (Or.inr ha)
      · exact Or.inr hb
      · exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      · exact Or.inl (Or.inl (Or.inr hd))

/-- Symmetry of `edgesIntersect` for strictly ordered edges `a₁.1 < a₁.2` and `a₂.1 < a₂.2`. -/
private theorem edgesIntersect_symm {n : Nat} (pos : Fin n → GridPoint)
    (a₁ a₂ : Fin n × Fin n) (ha₁ : a₁.1.val < a₁.2.val) (ha₂ : a₂.1.val < a₂.2.val) :
    edgesIntersect pos a₁ a₂ = edgesIntersect pos a₂ a₁ := by
  have hov : ∀ s a b : GridPoint, segsOverlapAtShared s a b = segsOverlapAtShared s b a := fun s a b => by
    unfold segsOverlapAtShared; apply Bool.eq_iff_iff.mpr
    have ho : orient2 s a b = 0 ↔ orient2 s b a = 0 := by
      rw [show orient2 s a b = -orient2 s b a from by unfold orient2; ring]; exact Int.neg_eq_zero
    simp only [decide_eq_true_eq, ho, show (a.x - s.x) * (b.x - s.x) + (a.y - s.y) * (b.y - s.y) =
      (b.x - s.x) * (a.x - s.x) + (b.y - s.y) * (a.y - s.y) by ring]
  rcases a₁ with ⟨u₁, v₁⟩; rcases a₂ with ⟨u₂, v₂⟩; dsimp only at ha₁ ha₂
  have ha2 : u₂ ≠ v₂ := Fin.ne_of_lt ha₂
  unfold edgesIntersect; by_cases h11 : u₁ = u₂
  · subst h11; simp [hov]
  · by_cases h12 : u₁ = v₂
    · have ha22 : u₂ ≠ v₁ := fun h => by
        have h1 := congrArg Fin.val h12; have h2 := congrArg Fin.val h; omega
      subst h12; simp [h11, ha2, ha22, hov]
    · by_cases h21 : v₁ = u₂
      · subst h21; simp [h11, h12, Ne.symm h11, hov]
      · by_cases h22 : v₁ = v₂
        · subst h22; simp [h11, h12, h21, ha2, Ne.symm h11, Ne.symm h12, hov]
        · simp [h11, h12, h21, h22, Ne.symm h11, Ne.symm h12, Ne.symm h21, Ne.symm h22,
            disjointSegsIntersect_symm]

/-- Canonical bridge template vertex coordinates (`horiz = true` -> East/West, `false` -> North/South). -/
private def hBridgePosArr : Vector GridPoint 4 :=
  #v[⟨2400, 0⟩, ⟨5000, 200⟩, ⟨5000, -200⟩, ⟨7600, 0⟩]

private def vBridgePosArr : Vector GridPoint 4 :=
  #v[⟨0, 2400⟩, ⟨200, 5000⟩, ⟨-200, 5000⟩, ⟨0, 7600⟩]

private def bridgePos (horiz : Bool) (i : Fin 4) : GridPoint :=
  if horiz then hBridgePosArr[i.val] else vBridgePosArr[i.val]

private theorem hBridgePosArr_props (i : Fin 4) :
    2400 ≤ hBridgePosArr[i.val].x ∧ hBridgePosArr[i.val].x ≤ 7600 ∧
    -200 ≤ hBridgePosArr[i.val].y ∧ hBridgePosArr[i.val].y ≤ 200 ∧
    (i ≠ 0 → 5000 ≤ hBridgePosArr[i.val].x) ∧
    (i ≠ 3 → hBridgePosArr[i.val].x ≤ 5000) ∧
    (i = 0 → hBridgePosArr[i.val] = ⟨2400, 0⟩) ∧
    (i = 3 → hBridgePosArr[i.val] = ⟨7600, 0⟩) ∧
    (i = 1 ∨ i = 2 → hBridgePosArr[i.val].x = 5000) := by
  fin_cases i <;> decide

private theorem bridgePos_eq_swapIf (horiz : Bool) (i : Fin 4) :
    bridgePos horiz i = swapIf horiz hBridgePosArr[i.val] := by
  cases horiz <;> fin_cases i <;> rfl

private def bridgeEdges (single : Bool) : List (Fin 4 × Fin 4) :=
  if single then [(0, 3)] else [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]

private theorem bridgeFast (horiz single : Bool) :
    checkEdgesFast (bridgePos horiz) (bridgeEdges single) = true := by
  cases horiz <;> cases single <;> decide

private def bridgeMap {n : Nat} (G : GJSGraph n) (horiz : Bool) (c j : Nat) (i : Fin 4) : Nat :=
  if horiz then match i.val with
    | 0 => planarizeCellBase G c j + 2 | 1 => planarizeCellBase G c j + 41
    | 2 => planarizeCellBase G c j + 42 | _ => planarizeCellBase G (c + 1) j + 0
  else match i.val with
    | 0 => planarizeCellBase G c j + 1 | 1 => planarizeCellBase G c j + 43
    | 2 => planarizeCellBase G c j + 44 | _ => planarizeCellBase G c (j + 1) + 3

private def bridgeIsSingle {n : Nat} (G : GJSGraph n) (horiz : Bool) (c j : Nat) : Bool :=
  if hj : j < (orderedEdges G).length then
    horiz && decide (c + 1 = (edgeActiveCols G ⟨j, hj⟩).2)
  else false

/-- Every edge `(u, v)` in `planarizeEdges G` satisfies `u.val < v.val`. -/
private theorem planarizeEdges_sorted {n : Nat} (G : GJSGraph n) :
    (planarizeEdges G).all (fun e => decide (e.1.val < e.2.val)) = true := by
  rw [List.all_eq_true]
  intro e he
  unfold planarizeEdges at he
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at he
  rcases he with (⟨c, j, hj⟩ | ⟨c, j, hj⟩) | ⟨c, j, hj⟩
  · rcases List.mem_map.mp hj with ⟨q, hq, rfl⟩
    have hq_lt := of_decide_eq_true
      (List.all_eq_true.mp (cellKindEdges_sorted (planarizeCellKind G c j)) q hq)
    simp only [decide_eq_true_eq]; omega
  · split_ifs at hj with hc h1 h2
    · have hbase_next : planarizeCellBase G c.val j.val + 45 ≤
          planarizeCellBase G (c.val + 1) j.val := by
        unfold planarizeCellBase; have hm := Nat.zero_lt_of_lt j.isLt; nlinarith
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    · have hbase_next : planarizeCellBase G c.val j.val + 45 ≤
          planarizeCellBase G (c.val + 1) j.val := by
        unfold planarizeCellBase; have hm := Nat.zero_lt_of_lt j.isLt; nlinarith
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl; simp; omega
    · cases hj
    · cases hj
  · split_ifs at hj with hjlt
    · have hbase_up : planarizeCellBase G c.val j.val + 45 ≤
          planarizeCellBase G c.val (j.val + 1) := by
        unfold planarizeCellBase; ring_nf; omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    · cases hj

/-- Owner classification for every edge in `planarizeEdges G`. -/
private theorem planarizeEdges_mem_cases {n : Nat} (G : GJSGraph n)
    {e : Fin (gjsPlanarizeVerts G) × Fin (gjsPlanarizeVerts G)} (he : e ∈ planarizeEdges G) :
    (∃ (c : Fin (activeVerts G).length) (j : Fin (orderedEdges G).length)
      (q : Fin 41 × Fin 41), q ∈ cellKindEdges (planarizeCellKind G c j) ∧
      e.1.val = planarizeCellBase G c.val j.val + q.1.val ∧
      e.2.val = planarizeCellBase G c.val j.val + q.2.val) ∨
    (∃ (horiz : Bool) (c j : Nat),
      (if horiz then c + 1 < (activeVerts G).length ∧ j < (orderedEdges G).length
       else c < (activeVerts G).length ∧ j + 1 < (orderedEdges G).length) ∧
      ∃ (q : Fin 4 × Fin 4), q ∈ bridgeEdges (bridgeIsSingle G horiz c j) ∧
        e.1.val = bridgeMap G horiz c j q.1 ∧ e.2.val = bridgeMap G horiz c j q.2) := by
  unfold planarizeEdges at he
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at he
  rcases he with (⟨c, j, hj⟩ | ⟨c, j, hj⟩) | ⟨c, j, hj⟩
  · rcases List.mem_map.mp hj with ⟨q, hq, rfl⟩; exact Or.inl ⟨c, j, q, hq, rfl, rfl⟩
  · split_ifs at hj with hc h1 h2
    · have hs : bridgeIsSingle G true c.val j.val = false := by
        unfold bridgeIsSingle; simp only [j.isLt, ↓reduceDIte, Bool.true_and, decide_eq_false_iff_not]
        exact fun h => by have : (⟨j.val, j.isLt⟩ : Fin (orderedEdges G).length) = j := rfl; rw [this] at h; omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      right; refine ⟨true, c.val, j.val, ⟨hc, j.isLt⟩, ?_⟩; rw [hs]
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> first
        | exact ⟨(0, 1), by decide, rfl, rfl⟩ | exact ⟨(0, 2), by decide, rfl, rfl⟩
        | exact ⟨(1, 2), by decide, rfl, rfl⟩ | exact ⟨(1, 3), by decide, rfl, rfl⟩
        | exact ⟨(2, 3), by decide, rfl, rfl⟩
    · have hs : bridgeIsSingle G true c.val j.val = true := by
        unfold bridgeIsSingle; simp only [j.isLt, ↓reduceDIte, Bool.true_and, decide_eq_true_eq]; exact h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl; right; exact ⟨true, c.val, j.val, ⟨hc, j.isLt⟩, (0, 3), by rw [hs]; decide, rfl, rfl⟩
    · cases hj
    · cases hj
  · split_ifs at hj with hjlt
    · have hs : bridgeIsSingle G false c.val j.val = false := by
        unfold bridgeIsSingle; simp only [j.isLt, ↓reduceDIte, Bool.false_and]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      right; refine ⟨false, c.val, j.val, ⟨c.isLt, hjlt⟩, ?_⟩; rw [hs]
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> first
        | exact ⟨(0, 1), by decide, rfl, rfl⟩ | exact ⟨(0, 2), by decide, rfl, rfl⟩
        | exact ⟨(1, 2), by decide, rfl, rfl⟩ | exact ⟨(1, 3), by decide, rfl, rfl⟩
        | exact ⟨(2, 3), by decide, rfl, rfl⟩
    · cases hj

/-- Geometric bounds for the 4 grid port kinds (`W=0, N=1, E=2, S=3`) and internal points. -/
private theorem planarizePos_bounds {n : Nat} (G : GJSGraph n)
    (v : Fin (gjsPlanarizeVerts G)) :
    (v.val < n → (planarizePos G v).y = -10000) ∧
    (∀ c : Fin (activeVerts G).length, ∀ j : Fin (orderedEdges G).length, ∀ loc : Nat,
      loc < 45 → v.val = planarizeCellBase G c.val j.val + loc →
      let cx : Int := 10000 * (c.val : Int); let cy : Int := 10000 * (j.val : Int)
      (loc < 41 → cx - 2400 ≤ (planarizePos G v).x ∧ (planarizePos G v).x ≤ cx + 2400 ∧
        cy - 2400 ≤ (planarizePos G v).y ∧ (planarizePos G v).y ≤ cy + 2400) ∧
      (4 ≤ loc → loc < 41 → cx - 2000 ≤ (planarizePos G v).x ∧ (planarizePos G v).x ≤ cx + 2000 ∧
        cy - 2000 ≤ (planarizePos G v).y ∧ (planarizePos G v).y ≤ cy + 2000) ∧
      (loc = 41 ∨ loc = 42 → (planarizePos G v).x = cx + 5000 ∧
        cy - 200 ≤ (planarizePos G v).y ∧ (planarizePos G v).y ≤ cy + 200) ∧
      (loc = 43 ∨ loc = 44 → cx - 200 ≤ (planarizePos G v).x ∧ (planarizePos G v).x ≤ cx + 200 ∧
        (planarizePos G v).y = cy + 5000)) := by
  refine ⟨fun hv => by unfold planarizePos; simp only [hv, ↓reduceIte], fun c j loc hloc hv => ?_⟩
  rcases v with ⟨vv, hvv⟩; dsimp only at hv; subst hv
  rw [planarizePos_cell G c j loc hloc hvv]
  refine ⟨fun hl => ?_, fun h4 hl => ?_, fun hhb => ?_, fun hvb => ?_⟩
  · simp only [hl, ↓reduceDIte]; have hb := cellKindPos_bounds (planarizeCellKind G c j) ⟨loc, hl⟩; omega
  · simp only [hl, ↓reduceDIte]; have hb := (cellKindPos_bounds (planarizeCellKind G c j) ⟨loc, hl⟩).2.2.2.2 h4; omega
  · have hl : ¬(loc < 41) := by omega
    simp only [hl, ↓reduceDIte]; rcases hhb with rfl | rfl <;> simp <;> omega
  · have hl : ¬(loc < 41) := by omega
    simp only [hl, ↓reduceDIte]; rcases hvb with rfl | rfl <;> simp <;> omega

/-- Wide unconditional bounding box `[10000*c - 2400, 10000*c + 5000] × [10000*j - 2400, 10000*j + 5000]`
for any slot `loc < 45` inside cell `(c, j)`. -/
private theorem planarizePos_cell_wide_box {n : Nat} (G : GJSGraph n)
    (v : Fin (gjsPlanarizeVerts G)) (c : Fin (activeVerts G).length)
    (j : Fin (orderedEdges G).length) (loc : Nat) (hloc : loc < 45)
    (hv : v.val = planarizeCellBase G c.val j.val + loc) :
    10000 * (c.val : Int) - 2400 ≤ (planarizePos G v).x ∧ (planarizePos G v).x ≤ 10000 * (c.val : Int) + 5000 ∧
    10000 * (j.val : Int) - 2400 ≤ (planarizePos G v).y ∧ (planarizePos G v).y ≤ 10000 * (j.val : Int) + 5000 := by
  have hb := (planarizePos_bounds G v).2 c j loc hloc hv
  by_cases hl : loc < 41
  · have := hb.1 hl; omega
  · rcases (show loc = 41 ∨ loc = 42 ∨ loc = 43 ∨ loc = 44 by omega) with rfl | rfl | rfl | rfl
    · have := hb.2.2.1 (Or.inl rfl); omega
    · have := hb.2.2.1 (Or.inr rfl); omega
    · have := hb.2.2.2 (Or.inl rfl); omega
    · have := hb.2.2.2 (Or.inr rfl); omega

/-- Every non-base vertex `v` (`n ≤ v.val`) belongs to a unique `(c, j, loc)` slot. -/
private theorem vert_decomp {n : Nat} (G : GJSGraph n) (v : Fin (gjsPlanarizeVerts G)) (hge : n ≤ v.val) :
    ∃ c : Fin (activeVerts G).length, ∃ j : Fin (orderedEdges G).length, ∃ loc : Nat,
      loc < 45 ∧ v.val = planarizeCellBase G c.val j.val + loc := by
  have hv' : v.val < n + 45 * (activeVerts G).length * (orderedEdges G).length := v.isLt
  have hm_pos : 0 < (orderedEdges G).length := by
    by_contra h0; have hz : (orderedEdges G).length = 0 := by omega
    rw [hz] at hv'; simp only [Nat.mul_zero, Nat.add_zero] at hv'; omega
  let m := (orderedEdges G).length; let off := v.val - n
  let cellIdx := off / 45; let loc := off % 45; let c := cellIdx / m; let j := cellIdx % m
  have hcell_lt : cellIdx < (activeVerts G).length * m := by
    apply Nat.div_lt_of_lt_mul
    have h1 : off < 45 * ((activeVerts G).length * m) := by
      dsimp only [off, m]; rw [← Nat.mul_assoc]; exact Nat.sub_lt_left_of_lt_add hge hv'
    exact h1
  have hc_lt : c < (activeVerts G).length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hcell_lt)
  refine ⟨⟨c, hc_lt⟩, ⟨j, Nat.mod_lt _ hm_pos⟩, loc, Nat.mod_lt _ (by norm_num), ?_⟩
  unfold planarizeCellBase
  have h1 : cellIdx = m * c + j := (Nat.div_add_mod cellIdx m).symm
  have h2 : off = 45 * cellIdx + loc := (Nat.div_add_mod off 45).symm
  rw [Nat.add_assoc, show 45 * (c * m + j) + loc = off by rw [Nat.mul_comm c m, ← h1, ← h2]]
  exact (Nat.add_sub_of_le hge).symm

/-- Spatial owner block of an edge or vertex in `gjsPlanarize3Color`. -/
private inductive PlanarizeOwner where
  | cell (c j : Nat) | bridge (horiz : Bool) (c j : Nat)
  deriving DecidableEq

/-- Tight bounding box `(xmin, xmax, ymin, ymax)` of each `PlanarizeOwner` block. -/
private def ownerBox : PlanarizeOwner → Int × Int × Int × Int
  | .cell c j =>
      let cx : Int := 10000 * c; let cy : Int := 10000 * j; (cx - 2400, cx + 2400, cy - 2400, cy + 2400)
  | .bridge true c j =>
      let cx : Int := 10000 * c; let cy : Int := 10000 * j; (cx + 2400, cx + 7600, cy - 200, cy + 200)
  | .bridge false c j =>
      let cx : Int := 10000 * c; let cy : Int := 10000 * j; (cx - 200, cx + 200, cy + 2400, cy + 7600)

/-- Exact coordinate formula of grid ports `(0, 1, 2, 3)` in `planarizePos`. -/
private theorem planarizePos_port {n : Nat} (G : GJSGraph n)
    (c : Fin (activeVerts G).length) (j : Fin (orderedEdges G).length)
    (v : Fin (gjsPlanarizeVerts G)) (p : Fin 4) (hv : v.val = planarizeCellBase G c.val j.val + p.val) :
    let cx : Int := 10000 * (c.val : Int); let cy : Int := 10000 * (j.val : Int)
    planarizePos G v = match p.val with
      | 0 => ⟨cx - 2400, cy⟩ | 1 => ⟨cx, cy + 2400⟩ | 2 => ⟨cx + 2400, cy⟩ | _ => ⟨cx, cy - 2400⟩ := by
  rcases v with ⟨vv, hvv⟩; dsimp only at hv; subst hv
  rw [planarizePos_cell G c j p.val (by omega) hvv]; have hp41 : p.val < 41 := by omega
  simp only [hp41, ↓reduceDIte]
  rw [show (⟨p.val, hp41⟩ : Fin 41) = ⟨p.val, by omega⟩ from rfl, cell_port_pt (planarizeCellKind G c j) p]
  fin_cases p <;> rfl

/-- Exact position formula for any bridge template vertex `0..3` via `bridgePos horiz`. -/
private theorem planarizePos_bridge_pt {n : Nat} (G : GJSGraph n) (horiz : Bool) (c j : Nat)
    (hb : if horiz then c + 1 < (activeVerts G).length ∧ j < (orderedEdges G).length
          else c < (activeVerts G).length ∧ j + 1 < (orderedEdges G).length)
    (i : Fin 4) (v : Fin (gjsPlanarizeVerts G)) (hv : v.val = bridgeMap G horiz c j i) :
    planarizePos G v = ⟨10000 * (c : Int) + (bridgePos horiz i).x, 10000 * (j : Int) + (bridgePos horiz i).y⟩ := by
  rcases v with ⟨vv, hvv⟩; dsimp only at hv
  cases horiz <;> simp only [bridgeMap, Bool.false_eq_true, ↓reduceIte] at hb hv
  · have hjlt : j < (orderedEdges G).length := Nat.lt_of_succ_lt hb.2
    fin_cases i <;> simp only at hv
    · rw [planarizePos_port G ⟨c, hb.1⟩ ⟨j, hjlt⟩ ⟨vv, hvv⟩ 1 hv]; rfl
    · subst hv; rw [planarizePos_cell G ⟨c, hb.1⟩ ⟨j, hjlt⟩ 43 (by omega) hvv]; rfl
    · subst hv; rw [planarizePos_cell G ⟨c, hb.1⟩ ⟨j, hjlt⟩ 44 (by omega) hvv]; rfl
    · rw [planarizePos_port G ⟨c, hb.1⟩ ⟨j + 1, hb.2⟩ ⟨vv, hvv⟩ 3 hv]
      exact congrArg₂ GridPoint.mk (by simp [bridgePos, vBridgePosArr]) (by simp [bridgePos, vBridgePosArr]; omega)
  · have hclt : c < (activeVerts G).length := Nat.lt_of_succ_lt hb.1
    fin_cases i <;> simp only at hv
    · rw [planarizePos_port G ⟨c, hclt⟩ ⟨j, hb.2⟩ ⟨vv, hvv⟩ 2 hv]; rfl
    · subst hv; rw [planarizePos_cell G ⟨c, hclt⟩ ⟨j, hb.2⟩ 41 (by omega) hvv]; rfl
    · subst hv; rw [planarizePos_cell G ⟨c, hclt⟩ ⟨j, hb.2⟩ 42 (by omega) hvv]; rfl
    · rw [planarizePos_port G ⟨c + 1, hb.1⟩ ⟨j, hb.2⟩ ⟨vv, hvv⟩ 0 hv]
      exact congrArg₂ GridPoint.mk (by simp [bridgePos, hBridgePosArr]; omega) (by simp [bridgePos, hBridgePosArr])

/-- Any edge `e ∈ planarizeEdges G` maps to an explicit `PlanarizeOwner` block with tight bounds. -/
private theorem edge_owner_spec {n : Nat} (G : GJSGraph n)
    {e : Fin (gjsPlanarizeVerts G) × Fin (gjsPlanarizeVerts G)} (he : e ∈ planarizeEdges G) :
    let pos := planarizePos G
    ∃ b : PlanarizeOwner,
      let (xmin, xmax, ymin, ymax) := ownerBox b
      (xmin ≤ (pos e.1).x ∧ (pos e.1).x ≤ xmax ∧ ymin ≤ (pos e.1).y ∧ (pos e.1).y ≤ ymax) ∧
      (xmin ≤ (pos e.2).x ∧ (pos e.2).x ≤ xmax ∧ ymin ≤ (pos e.2).y ∧ (pos e.2).y ≤ ymax) ∧
      (∀ c j : Nat, b = .cell c j →
        ∃ (hc : c < (activeVerts G).length) (hj : j < (orderedEdges G).length)
          (q : Fin 41 × Fin 41), q ∈ cellKindEdges (planarizeCellKind G ⟨c, hc⟩ ⟨j, hj⟩) ∧
          e.1.val = planarizeCellBase G c j + q.1.val ∧ e.2.val = planarizeCellBase G c j + q.2.val) ∧
      (∀ horiz : Bool, ∀ c j : Nat, b = .bridge horiz c j →
        ∃ (_hb : if horiz then c + 1 < (activeVerts G).length ∧ j < (orderedEdges G).length
                else c < (activeVerts G).length ∧ j + 1 < (orderedEdges G).length)
          (q : Fin 4 × Fin 4), q ∈ bridgeEdges (bridgeIsSingle G horiz c j) ∧
          e.1.val = bridgeMap G horiz c j q.1 ∧ e.2.val = bridgeMap G horiz c j q.2) := by
  intro pos
  rcases planarizeEdges_mem_cases G he with ⟨c, j, q, hq, h1, h2⟩ | ⟨horiz, c, j, hb, q, hq, h1, h2⟩
  · refine ⟨.cell c.val j.val,
      (planarizePos_bounds G e.1).2 c j q.1.val (by omega) h1 |>.1 q.1.isLt,
      (planarizePos_bounds G e.2).2 c j q.2.val (by omega) h2 |>.1 q.2.isLt,
      fun _ _ h => by cases h; exact ⟨c.isLt, j.isLt, q, hq, h1, h2⟩, fun _ _ _ h => by cases h⟩
  · refine ⟨.bridge horiz c j, ?_, ?_, (fun _ _ h => by cases h),
        fun _ _ _ heq => by cases heq; exact ⟨hb, q, hq, h1, h2⟩⟩
    · rw [show pos e.1 = _ from planarizePos_bridge_pt G horiz c j hb q.1 e.1 h1]
      rcases q with ⟨q1, _⟩; dsimp only [ownerBox]
      cases horiz <;> fin_cases q1 <;> simp [bridgePos, hBridgePosArr, vBridgePosArr] <;> omega
    · rw [show pos e.2 = _ from planarizePos_bridge_pt G horiz c j hb q.2 e.2 h2]
      rcases q with ⟨_, q2⟩; dsimp only [ownerBox]
      cases horiz <;> fin_cases q2 <;> simp [bridgePos, hBridgePosArr, vBridgePosArr] <;> omega

/-- Any vertex lying inside the bounding box of `.bridge horiz c j` must be one of its 4 template vertices. -/
private theorem bridge_in_box {n : Nat} (G : GJSGraph n) (horiz : Bool) (c j : Nat)
    (_hb : if horiz then c + 1 < (activeVerts G).length ∧ j < (orderedEdges G).length
          else c < (activeVerts G).length ∧ j + 1 < (orderedEdges G).length)
    (w : Fin (gjsPlanarizeVerts G))
    (hbox : (ownerBox (.bridge horiz c j)).1 ≤ (planarizePos G w).x ∧
      (planarizePos G w).x ≤ (ownerBox (.bridge horiz c j)).2.1 ∧
      (ownerBox (.bridge horiz c j)).2.2.1 ≤ (planarizePos G w).y ∧
      (planarizePos G w).y ≤ (ownerBox (.bridge horiz c j)).2.2.2) :
    ∃ i : Fin 4, w.val = bridgeMap G horiz c j i := by
  by_cases hw_lt : w.val < n
  · have := (planarizePos_bounds G w).1 hw_lt; cases horiz <;> dsimp only [ownerBox] at hbox <;> omega
  · obtain ⟨cw, jw, lw, hlw, hw_eq⟩ := vert_decomp G w (by omega)
    have hbw := (planarizePos_bounds G w).2 cw jw lw hlw hw_eq
    by_cases hl41 : lw < 41
    · by_cases hl4 : lw < 4
      · rw [planarizePos_port G cw jw w ⟨lw, hl4⟩ hw_eq] at hbox
        have hl_cases : lw = 0 ∨ lw = 1 ∨ lw = 2 ∨ lw = 3 := by omega
        cases horiz <;> dsimp only [ownerBox] at hbox <;> rcases hl_cases with rfl | rfl | rfl | rfl <;>
          simp only at hbox
        · omega
        · exact ⟨0, by simp [bridgeMap, hw_eq, show cw.val = c by omega, show jw.val = j by omega]⟩
        · omega
        · exact ⟨3, by simp [bridgeMap, hw_eq, show cw.val = c by omega, show jw.val = j + 1 by omega]⟩
        · exact ⟨3, by simp [bridgeMap, hw_eq, show cw.val = c + 1 by omega, show jw.val = j by omega]⟩
        · omega
        · exact ⟨0, by simp [bridgeMap, hw_eq, show cw.val = c by omega, show jw.val = j by omega]⟩
        · omega
      · have := hbw.2.1 (by omega) hl41; cases horiz <;> dsimp only [ownerBox] at hbox <;> omega
    · rcases (show lw = 41 ∨ lw = 42 ∨ lw = 43 ∨ lw = 44 by omega) with rfl | rfl | rfl | rfl <;>
        cases horiz <;> dsimp only [ownerBox] at hbox
      · have := hbw.2.2.1 (Or.inl rfl); omega
      · have := hbw.2.2.1 (Or.inl rfl)
        exact ⟨1, by simp [bridgeMap, hw_eq, show cw.val = c by omega, show jw.val = j by omega]⟩
      · have := hbw.2.2.1 (Or.inr rfl); omega
      · have := hbw.2.2.1 (Or.inr rfl)
        exact ⟨2, by simp [bridgeMap, hw_eq, show cw.val = c by omega, show jw.val = j by omega]⟩
      · have := hbw.2.2.2 (Or.inl rfl)
        exact ⟨1, by simp [bridgeMap, hw_eq, show cw.val = c by omega, show jw.val = j by omega]⟩
      · have := hbw.2.2.2 (Or.inl rfl); omega
      · have := hbw.2.2.2 (Or.inr rfl)
        exact ⟨2, by simp [bridgeMap, hw_eq, show cw.val = c by omega, show jw.val = j by omega]⟩
      · have := hbw.2.2.2 (Or.inr rfl); omega

/-- Injectivity of `planarizePos G` on the `4` bridge midpoints `41..44` inside a single cell. -/
private theorem planarizePos_41_44_inj {n : Nat} (G : GJSGraph n)
    (c : Fin (activeVerts G).length) (j : Fin (orderedEdges G).length)
    (lu lv : Nat) (hlu : 41 ≤ lu) (hlv : 41 ≤ lv) (hl1 : lu < 45) (hl2 : lv < 45)
    (hu : planarizeCellBase G c.val j.val + lu < gjsPlanarizeVerts G)
    (hv : planarizeCellBase G c.val j.val + lv < gjsPlanarizeVerts G)
    (heq : planarizePos G ⟨planarizeCellBase G c.val j.val + lu, hu⟩ =
           planarizePos G ⟨planarizeCellBase G c.val j.val + lv, hv⟩) : lu = lv := by
  rw [planarizePos_cell G c j lu hl1 hu, planarizePos_cell G c j lv hl2 hv] at heq
  have hn1 : ¬(lu < 41) := by omega
  have hn2 : ¬(lv < 41) := by omega
  simp only [hn1, hn2, ↓reduceDIte] at heq
  rcases (show lu = 41 ∨ lu = 42 ∨ lu = 43 ∨ lu = 44 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show lv = 41 ∨ lv = 42 ∨ lv = 43 ∨ lv = 44 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [show (42 : Nat) ≠ 41 by omega, show (43 : Nat) ≠ 41 by omega,
      show (43 : Nat) ≠ 42 by omega, show (44 : Nat) ≠ 41 by omega, show (44 : Nat) ≠ 42 by omega,
      show (44 : Nat) ≠ 43 by omega, ↓reduceIte, GridPoint.mk.injEq] at heq <;>
    (first | rfl | omega)

/-- Helper dispatching `edgesIntersect posFn e₁ e₂ = false` via shared-endpoint and disjointness checks. -/
private theorem edgesIntersect_symm_case {N : Nat} (posFn : Fin N → GridPoint)
    {e₁ e₂ : Fin N × Fin N}
    (hsh : ∀ a₁ b₁ a₂ b₂,
      (a₁ = e₁.1 ∧ b₁ = e₁.2 ∨ a₁ = e₁.2 ∧ b₁ = e₁.1) →
      (a₂ = e₂.1 ∧ b₂ = e₂.2 ∨ a₂ = e₂.2 ∧ b₂ = e₂.1) →
      a₁ = a₂ → segsOverlapAtShared (posFn a₁) (posFn b₁) (posFn b₂) = false)
    (hdj : e₁.1 ≠ e₂.1 → e₁.1 ≠ e₂.2 → e₁.2 ≠ e₂.1 → e₁.2 ≠ e₂.2 →
      disjointSegsIntersect (posFn e₁.1) (posFn e₁.2) (posFn e₂.1) (posFn e₂.2) = false) :
    edgesIntersect posFn e₁ e₂ = false := by
  unfold edgesIntersect; split_ifs with h11 h12 h21 h22
  · exact hsh e₁.1 e₁.2 e₂.1 e₂.2 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by simpa using h11)
  · exact hsh e₁.1 e₁.2 e₂.2 e₂.1 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by simpa using h12)
  · exact hsh e₁.2 e₁.1 e₂.1 e₂.2 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by simpa using h21)
  · exact hsh e₁.2 e₁.1 e₂.2 e₂.1 (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by simpa using h22)
  · exact hdj (by simpa using h11) (by simpa using h12) (by simpa using h21) (by simpa using h22)

/-- Coordinate lookup for any local cell vertex `i < 41` in `planarizePos G`. -/
private theorem planarizePos_cell_pt {n : Nat} (G : GJSGraph n)
    (c j : Nat) (hc : c < (activeVerts G).length) (hj : j < (orderedEdges G).length)
    (x : Fin (gjsPlanarizeVerts G)) (i : Fin 41)
    (hx : x.val = planarizeCellBase G c j + i.val) :
    planarizePos G x =
      ⟨10000 * (c : Int) + (cellKindPos (planarizeCellKind G ⟨c, hc⟩ ⟨j, hj⟩) i).x,
       10000 * (j : Int) + (cellKindPos (planarizeCellKind G ⟨c, hc⟩ ⟨j, hj⟩) i).y⟩ := by
  rcases x with ⟨xv, hxv⟩; dsimp only at hx; subst hx
  rw [planarizePos_cell G ⟨c, hc⟩ ⟨j, hj⟩ i.val (by omega) hxv]; simp [i.isLt]

/-- Axis-separated bounding boxes force `edgesIntersect posFn a₁ a₂ = false`. -/
private theorem box_sep_noCross {N : Nat} (posFn : Fin N → GridPoint)
    {a₁ a₂ : Fin N × Fin N} {xm₁ xM₁ ym₁ yM₁ xm₂ xM₂ ym₂ yM₂ : Int}
    (h11 : xm₁ ≤ (posFn a₁.1).x ∧ (posFn a₁.1).x ≤ xM₁ ∧ ym₁ ≤ (posFn a₁.1).y ∧ (posFn a₁.1).y ≤ yM₁)
    (h12 : xm₁ ≤ (posFn a₁.2).x ∧ (posFn a₁.2).x ≤ xM₁ ∧ ym₁ ≤ (posFn a₁.2).y ∧ (posFn a₁.2).y ≤ yM₁)
    (h21 : xm₂ ≤ (posFn a₂.1).x ∧ (posFn a₂.1).x ≤ xM₂ ∧ ym₂ ≤ (posFn a₂.1).y ∧ (posFn a₂.1).y ≤ yM₂)
    (h22 : xm₂ ≤ (posFn a₂.2).x ∧ (posFn a₂.2).x ≤ xM₂ ∧ ym₂ ≤ (posFn a₂.2).y ∧ (posFn a₂.2).y ≤ yM₂)
    (hsep : xM₁ < xm₂ ∨ xM₂ < xm₁ ∨ yM₁ < ym₂ ∨ yM₂ < ym₁) :
    edgesIntersect posFn a₁ a₂ = false := by
  have hne11 : a₁.1 ≠ a₂.1 := fun h => by rw [h] at h11; omega
  have hne12 : a₁.1 ≠ a₂.2 := fun h => by rw [h] at h11; omega
  have hne21 : a₁.2 ≠ a₂.1 := fun h => by rw [h] at h12; omega
  have hne22 : a₁.2 ≠ a₂.2 := fun h => by rw [h] at h12; omega
  apply edgesIntersect_symm_case posFn
  · intro x _ y _ hxa hya hx
    rcases hxa with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hya with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact False.elim (hne11 hx)
    · exact False.elim (hne12 hx)
    · exact False.elim (hne21 hx)
    · exact False.elim (hne22 hx)
  · intro _ _ _ _; apply disjointSegsIntersect_of_box_sep; clear * - h11 h12 h21 h22 hsep; omega

/-- No cell edge crosses any bridge edge (extracted cleanly to keep tactic context minimal). -/
private theorem cell_bridge_noCross {n : Nat} (G : GJSGraph n)
    (c₁ j₁ : Nat) (horiz : Bool) (c₂ j₂ : Nat)
    (eC eB : Fin (gjsPlanarizeVerts G) × Fin (gjsPlanarizeVerts G))
    (hc₁ : c₁ < (activeVerts G).length) (hj₁ : j₁ < (orderedEdges G).length)
    (q₁ : Fin 41 × Fin 41) (hq₁ : q₁ ∈ cellKindEdges (planarizeCellKind G ⟨c₁, hc₁⟩ ⟨j₁, hj₁⟩))
    (h11 : eC.1.val = planarizeCellBase G c₁ j₁ + q₁.1.val)
    (h12 : eC.2.val = planarizeCellBase G c₁ j₁ + q₁.2.val)
    (hb₂ : if horiz then c₂ + 1 < (activeVerts G).length ∧ j₂ < (orderedEdges G).length
           else c₂ < (activeVerts G).length ∧ j₂ + 1 < (orderedEdges G).length)
    (q₂ : Fin 4 × Fin 4) (hq₂ : q₂ ∈ bridgeEdges (bridgeIsSingle G horiz c₂ j₂))
    (h21 : eB.1.val = bridgeMap G horiz c₂ j₂ q₂.1)
    (h22 : eB.2.val = bridgeMap G horiz c₂ j₂ q₂.2) :
    edgesIntersect (planarizePos G) eC eB = false := by
  rw [← swapIf_edgesIntersect horiz (planarizePos G) eC eB]
  let pos' := fun v => swapIf horiz (planarizePos G v)
  have hq2ne : q₂.1 ≠ q₂.2 := of_decide_eq_true (List.all_eq_true.mp
    (by cases bridgeIsSingle G horiz c₂ j₂ <;> decide :
      (bridgeEdges (bridgeIsSingle G horiz c₂ j₂)).all (fun p => decide (p.1 ≠ p.2)) = true) q₂ hq₂)
  have hB_pt : ∀ (i : Fin 4) (v : Fin (gjsPlanarizeVerts G)), v.val = bridgeMap G horiz c₂ j₂ i →
      pos' v = ⟨10000 * ((if horiz then c₂ else j₂ : Nat) : Int) + hBridgePosArr[i.val].x,
                10000 * ((if horiz then j₂ else c₂ : Nat) : Int) + hBridgePosArr[i.val].y⟩ := by
    intro i v hv; dsimp only [pos']
    rw [planarizePos_bridge_pt G horiz c₂ j₂ hb₂ i v hv, bridgePos_eq_swapIf]; cases horiz <;> rfl
  let xc : Nat := if horiz then c₁ else j₁; let yc : Nat := if horiz then j₁ else c₁
  let xb : Nat := if horiz then c₂ else j₂; let yb : Nat := if horiz then j₂ else c₂
  have hC_bounds : ∀ (v : Fin (gjsPlanarizeVerts G)) (i : Fin 41),
      v.val = planarizeCellBase G c₁ j₁ + i.val →
      (10000 * (xc : Int) - 2400 ≤ (pos' v).x ∧ (pos' v).x ≤ 10000 * (xc : Int) + 2400 ∧
       10000 * (yc : Int) - 2400 ≤ (pos' v).y ∧ (pos' v).y ≤ 10000 * (yc : Int) + 2400) ∧
      (4 ≤ i.val → 10000 * (xc : Int) - 2000 ≤ (pos' v).x ∧ (pos' v).x ≤ 10000 * (xc : Int) + 2000 ∧
       10000 * (yc : Int) - 2000 ≤ (pos' v).y ∧ (pos' v).y ≤ 10000 * (yc : Int) + 2000) := by
    intro v i hv; have hb := (planarizePos_bounds G v).2 ⟨c₁, hc₁⟩ ⟨j₁, hj₁⟩ i.val (by omega) hv
    have hb1 := hb.1 i.isLt; dsimp only at hb1
    cases horiz <;> dsimp only [pos', swapIf, swapGP, xc, yc]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, fun h4 => by have hb2 := hb.2.1 h4 i.isLt; dsimp only at hb2; omega⟩
    · simp only [↓reduceIte]
      exact ⟨hb1, fun h4 => by have hb2 := hb.2.1 h4 i.isLt; dsimp only at hb2; exact hb2⟩
  have hb1 := hC_bounds eC.1 q₁.1 h11; have hb2 := hC_bounds eC.2 q₁.2 h12
  have hB1 := hB_pt q₂.1 eB.1 h21; have hB2 := hB_pt q₂.2 eB.2 h22
  have hcell_dir : ∀ (isRight : Bool) (a b : Fin (gjsPlanarizeVerts G)) (u v : Fin 41),
      (u = q₁.1 ∧ v = q₁.2 ∨ u = q₁.2 ∧ v = q₁.1) →
      a.val = planarizeCellBase G c₁ j₁ + u.val → b.val = planarizeCellBase G c₁ j₁ + v.val →
      u.val = (if isRight then (if horiz then 0 else 3) else (if horiz then 2 else 1)) →
      (if isRight then (pos' a).x < (pos' b).x else (pos' b).x < (pos' a).x) ∧
        Int.natAbs ((pos' b).y - (pos' a).y) < Int.natAbs ((pos' b).x - (pos' a).x) := by
    intro isRight a b u v huv ha hb_v hu; dsimp only [pos']
    rw [planarizePos_cell_pt G c₁ j₁ hc₁ hj₁ a u ha, planarizePos_cell_pt G c₁ j₁ hc₁ hj₁ b v hb_v]
    cases isRight <;> cases horiz <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu ⊢
    · have h := cell_cone_local _ hq₁ huv (p := ⟨1, by omega⟩) hu
      change (cellKindPos _ v).y < (cellKindPos _ u).y ∧ Int.natAbs ((cellKindPos _ v).x - (cellKindPos _ u).x) <
        Int.natAbs ((cellKindPos _ v).y - (cellKindPos _ u).y) at h
      simp only [swapIf, swapGP, Bool.false_eq_true, ↓reduceIte]; clear * - h; omega
    · have h := cell_cone_local _ hq₁ huv (p := ⟨2, by omega⟩) hu
      change (cellKindPos _ v).x < (cellKindPos _ u).x ∧ Int.natAbs ((cellKindPos _ v).y - (cellKindPos _ u).y) <
        Int.natAbs ((cellKindPos _ v).x - (cellKindPos _ u).x) at h
      simp only [swapIf, ↓reduceIte]; clear * - h; omega
    · have h := cell_cone_local _ hq₁ huv (p := ⟨3, by omega⟩) hu
      change (cellKindPos _ u).y < (cellKindPos _ v).y ∧ Int.natAbs ((cellKindPos _ v).x - (cellKindPos _ u).x) <
        Int.natAbs ((cellKindPos _ v).y - (cellKindPos _ u).y) at h
      simp only [swapIf, swapGP, Bool.false_eq_true, ↓reduceIte]; clear * - h; omega
    · have h := cell_cone_local _ hq₁ huv (p := ⟨0, by omega⟩) hu
      change (cellKindPos _ u).x < (cellKindPos _ v).x ∧ Int.natAbs ((cellKindPos _ v).y - (cellKindPos _ u).y) <
        Int.natAbs ((cellKindPos _ v).x - (cellKindPos _ u).x) at h
      simp only [swapIf, ↓reduceIte]; clear * - h; omega
  have hsh : ∀ a₁ b₁ a₂ b₂, (a₁ = eC.1 ∧ b₁ = eC.2 ∨ a₁ = eC.2 ∧ b₁ = eC.1) →
      (a₂ = eB.1 ∧ b₂ = eB.2 ∨ a₂ = eB.2 ∧ b₂ = eB.1) →
      a₁ = a₂ → segsOverlapAtShared (pos' a₁) (pos' b₁) (pos' b₂) = false := by
    intro a₁ b₁ a₂ b₂ ha₁ ha₂ hs
    have hboxA : 10000 * (xc : Int) - 2400 ≤ (pos' a₁).x ∧ (pos' a₁).x ≤ 10000 * (xc : Int) + 2400 ∧
        10000 * (yc : Int) - 2400 ≤ (pos' a₁).y ∧ (pos' a₁).y ≤ 10000 * (yc : Int) + 2400 :=
      ha₁.elim (fun h => h.1 ▸ hb1.1) (fun h => h.1 ▸ hb2.1)
    obtain ⟨ia, ib, hiab, hia, hib⟩ : ∃ ia ib : Fin 4, ia ≠ ib ∧
        a₂.val = bridgeMap G horiz c₂ j₂ ia ∧ b₂.val = bridgeMap G horiz c₂ j₂ ib :=
      ha₂.elim (fun h => ⟨q₂.1, q₂.2, hq2ne, h.1 ▸ h21, h.2 ▸ h22⟩)
               (fun h => ⟨q₂.2, q₂.1, hq2ne.symm, h.1 ▸ h22, h.2 ▸ h21⟩)
    have hpa := hB_pt ia a₂ hia; have hpb := hB_pt ib b₂ hib; rw [hs, hpa] at hboxA
    have hip := hBridgePosArr_props ia; have hibp := hBridgePosArr_props ib
    have hpair : ∀ (u v : Fin 41), (u = q₁.1 ∧ v = q₁.2 ∨ u = q₁.2 ∧ v = q₁.1) →
        a₁.val = planarizeCellBase G c₁ j₁ + u.val → b₁.val = planarizeCellBase G c₁ j₁ + v.val →
        (ia = 0 ∨ ia = 3) → segsOverlapAtShared (pos' a₁) (pos' b₁) (pos' b₂) = false := by
      intro u v huv hau hbv h03
      have hia' := hau.symm.trans ((congrArg Fin.val hs).trans hia)
      rcases h03 with hia_eq | hia_eq
      · have h0pt := hip.2.2.2.2.2.2.1 hia_eq; rw [h0pt] at hboxA; dsimp only [xc, yc, xb, yb] at hboxA
        have hc_eq : c₁ = c₂ ∧ j₁ = j₂ := by
          cases horiz <;> simp only [Bool.false_eq_true, ↓reduceIte] at hboxA <;>
            exact ⟨by clear * - hboxA; omega, by clear * - hboxA; omega⟩
        have hp_val : u.val = if horiz then 2 else 1 := by
          rw [hia_eq] at hia'
          cases horiz <;>
            simp only [Fin.val_zero, bridgeMap, Bool.false_eq_true, ↓reduceIte, hc_eq.1, hc_eq.2] at hia' ⊢ <;>
            clear * - hia' <;> omega
        have hc1' := hcell_dir false a₁ b₁ u v huv hau hbv hp_val
        apply opp_xcone_not_overlap (Or.inl hc1'); left; refine ⟨hc1'.1, ?_⟩
        rw [← hs] at hpa; rw [hpa, hpb, h0pt]; dsimp only
        have hbx5 := hibp.2.2.2.2.1 (fun h => hiab (hia_eq.trans h.symm)); omega
      · have h3pt := hip.2.2.2.2.2.2.2.1 hia_eq; rw [h3pt] at hboxA; dsimp only [xc, yc, xb, yb] at hboxA
        have hc_eq : (if horiz then c₁ = c₂ + 1 ∧ j₁ = j₂ else c₁ = c₂ ∧ j₁ = j₂ + 1) := by
          cases horiz <;> simp only [Bool.false_eq_true, ↓reduceIte] at hboxA ⊢ <;>
            exact ⟨by clear * - hboxA; omega, by clear * - hboxA; omega⟩
        have hp_val : u.val = if horiz then 0 else 3 := by
          rw [hia_eq] at hia'; have hv3 : (3 : Fin 4).val = 3 := rfl
          cases horiz <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc_eq ⊢
          · simp only [hv3, bridgeMap, Bool.false_eq_true, ↓reduceIte, hc_eq.1, hc_eq.2] at hia'; clear * - hia'; omega
          · simp only [hv3, bridgeMap, ↓reduceIte, hc_eq.1, hc_eq.2] at hia'; clear * - hia'; omega
        have hc1' := hcell_dir true a₁ b₁ u v huv hau hbv hp_val
        apply opp_xcone_not_overlap (Or.inr hc1'); right; refine ⟨hc1'.1, ?_⟩
        rw [← hs] at hpa; rw [hpa, hpb, h3pt]; dsimp only
        have hbx5 := hibp.2.2.2.2.2.1 (fun h => hiab (hia_eq.trans h.symm)); omega
    rcases (show (ia = 0 ∨ ia = 3) ∨ (ia = 1 ∨ ia = 2) by omega) with h03 | h12_i
    · exact ha₁.elim (fun h => hpair q₁.1 q₁.2 (Or.inl ⟨rfl, rfl⟩) (h.1 ▸ h11) (h.2 ▸ h12) h03)
                     (fun h => hpair q₁.2 q₁.1 (Or.inr ⟨rfl, rfl⟩) (h.1 ▸ h12) (h.2 ▸ h11) h03)
    · have hx5 := hip.2.2.2.2.2.2.2.2 h12_i; rw [hx5] at hboxA; dsimp only at hboxA; omega
  have hdj : eC.1 ≠ eB.1 → eC.1 ≠ eB.2 → eC.2 ≠ eB.1 → eC.2 ≠ eB.2 →
      disjointSegsIntersect (pos' eC.1) (pos' eC.2) (pos' eB.1) (pos' eB.2) = false := by
    intro h11n h12n h21n h22n; apply disjointSegsIntersect_of_box_sep
    have hp1 := hBridgePosArr_props q₂.1; have hp2 := hBridgePosArr_props q₂.2
    have hBx1 : 10000 * (xb : Int) + 2400 ≤ (pos' eB.1).x ∧ (pos' eB.1).x ≤ 10000 * (xb : Int) + 7600 ∧
        10000 * (yb : Int) - 200 ≤ (pos' eB.1).y ∧ (pos' eB.1).y ≤ 10000 * (yb : Int) + 200 := by
      rw [hB1]; dsimp only; omega
    have hBx2 : 10000 * (xb : Int) + 2400 ≤ (pos' eB.2).x ∧ (pos' eB.2).x ≤ 10000 * (xb : Int) + 7600 ∧
        10000 * (yb : Int) - 200 ≤ (pos' eB.2).y ∧ (pos' eB.2).y ≤ 10000 * (yb : Int) + 200 := by
      rw [hB2]; dsimp only; omega
    have hne_port : ∀ (t : Fin 4) (hxy : xc = xb + (if t = 0 then 0 else 1) ∧ yc = yb),
        t = 0 ∨ t = 3 → (q₂.1 = t ∨ q₂.2 = t) →
        q₁.1.val ≠ (if t = 0 then (if horiz then 2 else 1) else (if horiz then 0 else 3)) ∧
        q₁.2.val ≠ (if t = 0 then (if horiz then 2 else 1) else (if horiz then 0 else 3)) := by
      intro t ⟨hx', hy'⟩ ht03 hqt
      have h_ne : ∀ (e1 e2 : Fin (gjsPlanarizeVerts G)) (hn : e1 ≠ e2) (k1 k2 : Nat)
          (h_e1 : e1.val = planarizeCellBase G c₁ j₁ + k1) (h_e2 : e2.val = bridgeMap G horiz c₂ j₂ t),
          k1 = (if t = 0 then (if horiz then 2 else 1) else (if horiz then 0 else 3)) → False := by
        intro e1 e2 hn k1 k2 h_e1 h_e2 hk1; apply hn (Fin.ext ?_); rw [h_e1, h_e2, hk1]
        have h3 : (if (3 : Fin 4) = 0 then 0 else 1) = 1 := rfl
        rcases ht03 with rfl | rfl <;> cases horiz <;>
          simp only [xc, yc, xb, yb, h3, Nat.add_zero, Bool.false_eq_true, ↓reduceIte, bridgeMap] at hx' hy' ⊢ <;>
          first | (rw [show c₁ = c₂ by omega, show j₁ = j₂ by omega]; rfl)
                | (rw [show c₁ = c₂ + 1 by omega, show j₁ = j₂ by omega]; rfl)
                | (rw [show c₁ = c₂ by omega, show j₁ = j₂ + 1 by omega]; rfl)
      rcases hqt with rfl | rfl
      · exact ⟨fun h => h_ne eC.1 eB.1 h11n _ 0 h11 h21 h, fun h => h_ne eC.2 eB.1 h21n _ 0 h12 h21 h⟩
      · exact ⟨fun h => h_ne eC.1 eB.2 h12n _ 0 h11 h22 h, fun h => h_ne eC.2 eB.2 h22n _ 0 h12 h22 h⟩
    have hport_in : ∀ (v : Fin (gjsPlanarizeVerts G)) (i : Fin 41),
        v.val = planarizeCellBase G c₁ j₁ + i.val →
        ((i.val ≠ if horiz then 2 else 1) → (pos' v).x ≤ 10000 * (xc : Int) + 2000) ∧
        ((i.val ≠ if horiz then 0 else 3) → 10000 * (xc : Int) - 2000 ≤ (pos' v).x) := by
      intro v i hv; by_cases h4 : i.val < 4
      · rw [show pos' v = swapIf horiz (planarizePos G v) from rfl,
          planarizePos_port G ⟨c₁, hc₁⟩ ⟨j₁, hj₁⟩ v ⟨i.val, h4⟩ hv]
        rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with h | h | h | h <;>
          cases horiz <;>
          exact ⟨fun hn => by simp only [h, Bool.false_eq_true, ↓reduceIte, swapIf, swapGP, xc] at hn ⊢; omega,
                 fun hn => by simp only [h, Bool.false_eq_true, ↓reduceIte, swapIf, swapGP, xc] at hn ⊢; omega⟩
      · have hb := (hC_bounds v i hv).2 (by omega); exact ⟨fun _ => hb.2.1, fun _ => hb.1⟩
    by_cases hy : yc = yb
    · by_cases hx : xc = xb
      · by_cases h0 : q₂.1 = 0 ∨ q₂.2 = 0
        · have hn_port := hne_port 0 ⟨by simpa using hx, hy⟩ (Or.inl rfl) h0
          have := (hport_in eC.1 q₁.1 h11).1 (by simpa using hn_port.1)
          have := (hport_in eC.2 q₁.2 h12).1 (by simpa using hn_port.2); left; omega
        · rw [not_or] at h0; have hx1 := hp1.2.2.2.2.1 h0.1; have hx2 := hp2.2.2.2.2.1 h0.2
          rw [hB1, hB2] at *; left; dsimp only at *; omega
      · by_cases hx1 : xc = xb + 1
        · by_cases h3 : q₂.1 = 3 ∨ q₂.2 = 3
          · have hn_port := hne_port 3 ⟨by simpa using hx1, hy⟩ (Or.inr rfl) h3
            have := (hport_in eC.1 q₁.1 h11).2 (by simpa using hn_port.1)
            have := (hport_in eC.2 q₁.2 h12).2 (by simpa using hn_port.2); right; left; omega
          · rw [not_or] at h3; have hx1' := hp1.2.2.2.2.2.1 h3.1; have hx2' := hp2.2.2.2.2.2.1 h3.2
            rw [hB1, hB2] at *; right; left; dsimp only at *; omega
        · rcases Nat.lt_or_gt_of_ne hx with h | h
          · left; clear * - h hBx1 hBx2 hb1 hb2; omega
          · right; left; clear * - h hx1 hBx1 hBx2 hb1 hb2; omega
    · rcases Nat.lt_or_gt_of_ne hy with h | h
      · right; right; left; clear * - h hBx1 hBx2 hb1 hb2; omega
      · right; right; right; clear * - h hBx1 hBx2 hb1 hb2; omega
  exact edgesIntersect_symm_case pos' hsh hdj

/-- Straight-line planar drawing proof witnessing `ValidDrawing` and `crossingCount = 0` for
`gjsPlanarize3Color G` under `planarizePos G` (`O(n + m²)` grid). -/
theorem gjsPlanarize3Color_validDrawing {n : Nat} (G : GJSGraph n) :
    ValidDrawing (gjsPlanarize3Color G) (planarizePos G) ∧
      crossingCount (gjsPlanarize3Color G) (planarizePos G) = 0 := by
  let pos := planarizePos G
  change ValidDrawing (gjsPlanarize3Color G) pos ∧ crossingCount (gjsPlanarize3Color G) pos = 0
  have hsorted := planarizeEdges_sorted G
  have hmem : ∀ e ∈ orderedEdges (gjsPlanarize3Color G), e ∈ planarizeEdges G :=
    orderedEdges_subset_of_sorted (planarizeEdges G) hsorted
  have hinj : ∀ u v : Fin (gjsPlanarizeVerts G), u ≠ v → pos u ≠ pos v := by
    intro u v huv heq
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · have hx : (pos u).x = (pos v).x := congrArg GridPoint.x heq
      dsimp only [pos, planarizePos] at hx; simp only [hu, hv, ↓reduceIte] at hx; exact huv (Fin.ext (by omega))
    · have hyu := (planarizePos_bounds G u).1 hu; obtain ⟨c, j, loc, hloc, hv_eq⟩ := vert_decomp G v (by omega)
      have hbv := planarizePos_cell_wide_box G v c j loc hloc hv_eq
      have hy : (pos u).y = (pos v).y := congrArg GridPoint.y heq; dsimp only [pos] at hy; rw [hyu] at hy; omega
    · have hyv := (planarizePos_bounds G v).1 hv; obtain ⟨c, j, loc, hloc, hu_eq⟩ := vert_decomp G u (by omega)
      have hbu := planarizePos_cell_wide_box G u c j loc hloc hu_eq
      have hy : (pos u).y = (pos v).y := congrArg GridPoint.y heq; dsimp only [pos] at hy; rw [hyv] at hy; omega
    · obtain ⟨cu, ju, lu, hlu, hu_eq⟩ := vert_decomp G u (by omega)
      obtain ⟨cv, jv, lv, hlv, hv_eq⟩ := vert_decomp G v (by omega)
      have hbu := planarizePos_cell_wide_box G u cu ju lu hlu hu_eq
      have hbv := planarizePos_cell_wide_box G v cv jv lv hlv hv_eq
      have hbu_s := (planarizePos_bounds G u).2 cu ju lu hlu hu_eq
      have hbv_s := (planarizePos_bounds G v).2 cv jv lv hlv hv_eq
      have hc_eq : cu = cv := Fin.ext (by
        have hx : (planarizePos G u).x = (planarizePos G v).x := congrArg GridPoint.x heq
        by_contra hne; rcases Nat.lt_or_gt_of_ne hne with h | h <;> omega)
      subst hc_eq
      have hj_eq : ju = jv := Fin.ext (by
        have hy : (planarizePos G u).y = (planarizePos G v).y := congrArg GridPoint.y heq
        by_contra hne; rcases Nat.lt_or_gt_of_ne hne with h | h <;> omega)
      subst hj_eq
      have hl_ne : lu ≠ lv := fun h => huv (Fin.ext (by omega))
      have h_in_out : ∀ (a b : Fin (gjsPlanarizeVerts G)) (la lb : Nat),
          a.val = planarizeCellBase G cu.val ju.val + la → b.val = planarizeCellBase G cu.val ju.val + lb →
          la < 41 → 41 ≤ lb → lb < 45 → pos a ≠ pos b := by
        intro a b la lb ha hb hla hlb1 hlb2 heq'
        dsimp only [pos] at heq'
        have h1 := ((planarizePos_bounds G a).2 cu ju la (by omega) ha).1 hla
        have h2 := ((planarizePos_bounds G b).2 cu ju lb (by omega) hb).2
        have hx := congrArg GridPoint.x heq'; have hy := congrArg GridPoint.y heq'
        rcases (show lb = 41 ∨ lb = 42 ∨ lb = 43 ∨ lb = 44 by omega) with rfl | rfl | rfl | rfl
        · have := h2.2.1 (Or.inl rfl); omega
        · have := h2.2.1 (Or.inr rfl); omega
        · have := h2.2.2 (Or.inl rfl); omega
        · have := h2.2.2 (Or.inr rfl); omega
      by_cases hlu41 : lu < 41 <;> by_cases hlv41 : lv < 41
      · have htr := congrArg (fun p : GridPoint =>
            (⟨p.x - 10000 * (cu.val : Int), p.y - 10000 * (ju.val : Int)⟩ : GridPoint)) heq
        rcases u with ⟨uu, huu⟩; rcases v with ⟨vv, hvv⟩
        dsimp only at hu_eq hv_eq htr; subst hu_eq hv_eq; dsimp only [pos] at htr
        rw [planarizePos_cell G cu ju lu hlu huu, planarizePos_cell G cu ju lv hlv hvv] at htr
        simp only [hlu41, hlv41, ↓reduceDIte] at htr
        have hfast := cellKindEdges_fast (planarizeCellKind G cu ju); unfold checkEdgesFast at hfast
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
          beq_iff_eq, bne_iff_ne, true_implies] at hfast
        rcases hfast.1.1 ⟨lu, hlu41⟩ ⟨lv, hlv41⟩ with hEq | hne
        · exact hl_ne (congrArg Fin.val hEq)
        · apply hne; cases h1 : cellKindPos (planarizeCellKind G cu ju) ⟨lu, hlu41⟩ with
          | mk x1 y1 => cases h2 : cellKindPos (planarizeCellKind G cu ju) ⟨lv, hlv41⟩ with
            | mk x2 y2 => rw [h1, h2] at htr; simp only [GridPoint.mk.injEq] at htr
                          exact congrArg₂ GridPoint.mk (by omega) (by omega)
      · exact h_in_out u v lu lv hu_eq hv_eq hlu41 (by omega) (by omega) heq
      · exact (h_in_out v u lv lu hv_eq hu_eq hlv41 (by omega) (by omega) heq.symm)
      · rcases u with ⟨uu, huu⟩; rcases v with ⟨vv, hvv⟩; dsimp only at hu_eq hv_eq; subst hu_eq hv_eq
        exact hl_ne (planarizePos_41_44_inj G cu ju lu lv (by omega) (by omega) hlu hlv huu hvv heq)
  have hval_vert : ∀ e ∈ orderedEdges (gjsPlanarize3Color G), ∀ w : Fin (gjsPlanarizeVerts G),
      w ≠ e.1 → w ≠ e.2 → onClosedSeg (pos e.1) (pos e.2) (pos w) = false := by
    intro e he w hw1 hw2
    obtain ⟨b, he1, he2, hcell, hbr⟩ := edge_owner_spec G (hmem e he)
    by_cases hw_box :
        let (xm, xM, ym, yM) := ownerBox b
        xm ≤ (pos w).x ∧ (pos w).x ≤ xM ∧ ym ≤ (pos w).y ∧ (pos w).y ≤ yM
    · cases b with
      | cell c j =>
          obtain ⟨hc, hj, q, hq, hq1, hq2⟩ := hcell c j rfl
          dsimp only [pos, ownerBox] at hw_box
          by_cases hw_lt : w.val < n
          · have := (planarizePos_bounds G w).1 hw_lt; omega
          · obtain ⟨cw, jw, lw, hlw, hw_eq⟩ := vert_decomp G w (by omega)
            have hbw := planarizePos_cell_wide_box G w cw jw lw hlw hw_eq
            have hbw_s := (planarizePos_bounds G w).2 cw jw lw hlw hw_eq
            have hcw : cw.val = c := by by_contra hne; rcases Nat.lt_or_gt_of_ne hne with h | h <;> omega
            have hjw : jw.val = j := by by_contra hne; rcases Nat.lt_or_gt_of_ne hne with h | h <;> omega
            have hlw41 : lw < 41 := by
              by_contra hge
              rcases (show lw = 41 ∨ lw = 42 ∨ lw = 43 ∨ lw = 44 by omega) with rfl | rfl | rfl | rfl <;>
                first | (have := hbw_s.2.2.1 (Or.inl rfl); omega) | (have := hbw_s.2.2.1 (Or.inr rfl); omega)
                      | (have := hbw_s.2.2.2 (Or.inl rfl); omega) | (have := hbw_s.2.2.2 (Or.inr rfl); omega)
            rw [show (⟨c, hc⟩ : Fin (activeVerts G).length) = cw from Fin.ext hcw.symm,
              show (⟨j, hj⟩ : Fin (orderedEdges G).length) = jw from Fin.ext hjw.symm] at hq
            have hfast := cellKindEdges_fast (planarizeCellKind G cw jw); unfold checkEdgesFast at hfast
            simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
              beq_iff_eq, Bool.not_eq_true', true_implies] at hfast
            have hon0 : onClosedSeg (cellKindPos (planarizeCellKind G cw jw) q.1)
                (cellKindPos (planarizeCellKind G cw jw) q.2)
                (cellKindPos (planarizeCellKind G cw jw) ⟨lw, hlw41⟩) = false := by
              rcases hfast.1.2 q hq ⟨lw, hlw41⟩ with (h | h) | hf
              · have hlq : lw = q.1.val := congrArg Fin.val h
                exact False.elim (hw1 (Fin.ext (by rw [hw_eq, hq1, hcw, hjw, hlq])))
              · have hlq : lw = q.2.val := congrArg Fin.val h
                exact False.elim (hw2 (Fin.ext (by rw [hw_eq, hq2, hcw, hjw, hlq])))
              · exact hf
            dsimp only [pos]
            rw [planarizePos_cell_pt G cw.val jw.val cw.isLt jw.isLt e.1 q.1 (by rw [hcw, hjw]; exact hq1),
              planarizePos_cell_pt G cw.val jw.val cw.isLt jw.isLt e.2 q.2 (by rw [hcw, hjw]; exact hq2),
              planarizePos_cell_pt G cw.val jw.val cw.isLt jw.isLt w ⟨lw, hlw41⟩ hw_eq,
              (translate_predicates (10000 * (cw.val : Int)) (10000 * (jw.val : Int))).1]
            exact hon0
      | bridge horiz c j =>
          obtain ⟨hb, q, hq, hq1, hq2⟩ := hbr horiz c j rfl
          obtain ⟨iw, hiw⟩ := bridge_in_box G horiz c j hb w hw_box
          have hfast := bridgeFast horiz (bridgeIsSingle G horiz c j); unfold checkEdgesFast at hfast
          simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
            beq_iff_eq, Bool.not_eq_true', true_implies] at hfast
          have hon0 : onClosedSeg (bridgePos horiz q.1) (bridgePos horiz q.2) (bridgePos horiz iw) = false := by
            rcases hfast.1.2 q hq iw with (h | h) | hf
            · exact False.elim (hw1 (Fin.ext (by rw [hiw, hq1, h])))
            · exact False.elim (hw2 (Fin.ext (by rw [hiw, hq2, h])))
            · exact hf
          dsimp only [pos]
          rw [planarizePos_bridge_pt G horiz c j hb q.1 e.1 hq1,
            planarizePos_bridge_pt G horiz c j hb q.2 e.2 hq2,
            planarizePos_bridge_pt G horiz c j hb iw w hiw,
            (translate_predicates (10000 * (c : Int)) (10000 * (j : Int))).1]
          exact hon0
    · apply onClosedSeg_of_box_out; dsimp only [pos] at he1 he2 hw_box ⊢
      cases b with
      | cell _ _ => dsimp only [ownerBox] at he1 he2 hw_box; omega
      | bridge horiz _ _ => cases horiz <;> dsimp only [ownerBox] at he1 he2 hw_box <;> omega
  refine ⟨⟨hinj, hval_vert⟩, ?_⟩
  unfold crossingCount; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  rintro ⟨e₁, e₂⟩ hpair
  obtain ⟨he₁, he₂, hne⟩ := mem_allUnorderedPairs_ne (orderedEdges (gjsPlanarize3Color G)) (e₁, e₂)
    hpair (orderedEdges_nodup (gjsPlanarize3Color G))
  simp only [Bool.not_eq_true]
  obtain ⟨b₁, hb₁_1, hb₁_2, hcell₁, hbr₁⟩ := edge_owner_spec G (hmem e₁ he₁)
  obtain ⟨b₂, hb₂_1, hb₂_2, hcell₂, hbr₂⟩ := edge_owner_spec G (hmem e₂ he₂)
  by_cases hbeq : b₁ = b₂
  · subst hbeq
    cases b₁ with
    | cell c j =>
        obtain ⟨hc, hj, q₁, hq₁, h11, h12⟩ := hcell₁ c j rfl
        obtain ⟨_, _, q₂, hq₂, h21, h22⟩ := hcell₂ c j rfl
        have hq_ne : q₁ ≠ q₂ := fun heq => hne (Prod.ext (Fin.ext (by rw [h11, h21, heq]))
          (Fin.ext (by rw [h12, h22, heq])))
        have hfast := cellKindEdges_fast (planarizeCellKind G ⟨c, hc⟩ ⟨j, hj⟩); unfold checkEdgesFast at hfast
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hfast
        have hinter0 : edgesIntersect (cellKindPos (planarizeCellKind G ⟨c, hc⟩ ⟨j, hj⟩)) q₁ q₂ = false :=
          (hfast.2 q₁ hq₁ q₂ hq₂).elim (fun h => False.elim (hq_ne h)) id
        have htr := translate_predicates (10000 * (c : Int)) (10000 * (j : Int))
        have h_eq : ∀ {x y : Fin (gjsPlanarizeVerts G)} {i k : Fin 41},
            x.val = planarizeCellBase G c j + i.val → y.val = planarizeCellBase G c j + k.val → (x == y) = (i == k) :=
          fun hx hy => Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, Fin.ext_iff, hx, hy]; omega)
        unfold edgesIntersect; dsimp only [pos]
        rw [h_eq h11 h21, h_eq h11 h22, h_eq h12 h21, h_eq h12 h22,
          planarizePos_cell_pt G c j hc hj e₁.1 q₁.1 h11, planarizePos_cell_pt G c j hc hj e₁.2 q₁.2 h12,
          planarizePos_cell_pt G c j hc hj e₂.1 q₂.1 h21, planarizePos_cell_pt G c j hc hj e₂.2 q₂.2 h22]
        unfold edgesIntersect at hinter0; split_ifs at hinter0 ⊢ <;> simp only [htr.2.1, htr.2.2, hinter0]
    | bridge horiz c j =>
        obtain ⟨hb, q₁, hq₁, h11, h12⟩ := hbr₁ horiz c j rfl; obtain ⟨_, q₂, hq₂, h21, h22⟩ := hbr₂ horiz c j rfl
        have hq_ne : q₁ ≠ q₂ := fun heq =>
          hne (Prod.ext (Fin.ext (by rw [h11, h21, heq])) (Fin.ext (by rw [h12, h22, heq])))
        have hfast := bridgeFast horiz (bridgeIsSingle G horiz c j); unfold checkEdgesFast at hfast
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hfast
        have hinter0 : edgesIntersect (bridgePos horiz) q₁ q₂ = false :=
          (hfast.2 q₁ hq₁ q₂ hq₂).elim (fun h => False.elim (hq_ne h)) id
        have htr := translate_predicates (10000 * (c : Int)) (10000 * (j : Int))
        have h45 : planarizeCellBase G c j + 45 ≤
            planarizeCellBase G (if horiz then c + 1 else c) (if horiz then j else j + 1) := by
          cases horiz <;> unfold planarizeCellBase
          · simp only [Bool.false_eq_true, ↓reduceIte]; ring_nf; omega
          · simp only [↓reduceIte]; have hm := Nat.zero_lt_of_lt hb.2; nlinarith
        have hinj_m : ∀ (x y : Fin (gjsPlanarizeVerts G)) (i k : Fin 4),
            x.val = bridgeMap G horiz c j i → y.val = bridgeMap G horiz c j k →
            (x == y) = (i == k) := fun x y i k hx hy => Bool.eq_iff_iff.mpr (by
          have hlt : ∀ {a b : Fin 4}, a < b → bridgeMap G horiz c j a < bridgeMap G horiz c j b := by
            intro a b hab; fin_cases a <;> fin_cases b <;> simp only [Fin.lt_def] at hab <;> try omega
            all_goals (cases horiz <;> dsimp only [bridgeMap] at * <;>
              simp only [Bool.false_eq_true, ↓reduceIte] at h45 ⊢ <;> omega)
          simp only [beq_iff_eq, Fin.ext_iff]
          refine ⟨fun h => ?_, fun h => hx.trans ((congrArg (bridgeMap G horiz c j) (Fin.ext h)).trans hy.symm)⟩
          rcases lt_trichotomy i k with hl | rfl | hg
          · exact False.elim (Nat.ne_of_lt (hlt hl) (hx.symm.trans (h.trans hy)))
          · rfl
          · exact False.elim (Nat.ne_of_lt (hlt hg) (hy.symm.trans (h.symm.trans hx))))
        unfold edgesIntersect
        rw [hinj_m e₁.1 e₂.1 q₁.1 q₂.1 h11 h21, hinj_m e₁.1 e₂.2 q₁.1 q₂.2 h11 h22,
          hinj_m e₁.2 e₂.1 q₁.2 q₂.1 h12 h21, hinj_m e₁.2 e₂.2 q₁.2 q₂.2 h12 h22]
        dsimp only [pos]
        rw [planarizePos_bridge_pt G horiz c j hb q₁.1 e₁.1 h11, planarizePos_bridge_pt G horiz c j hb q₁.2 e₁.2 h12,
          planarizePos_bridge_pt G horiz c j hb q₂.1 e₂.1 h21, planarizePos_bridge_pt G horiz c j hb q₂.2 e₂.2 h22]
        unfold edgesIntersect at hinter0; split_ifs at hinter0 ⊢ <;> simp only [htr.2.1, htr.2.2, hinter0]
  · have h_cell_cell : ∀ (c₁ j₁ c₂ j₂ : Nat) (hneq : c₁ ≠ c₂ ∨ j₁ ≠ j₂),
        let (x1, X1, y1, Y1) := ownerBox (.cell c₁ j₁); let (x2, X2, y2, Y2) := ownerBox (.cell c₂ j₂)
        X1 < x2 ∨ X2 < x1 ∨ Y1 < y2 ∨ Y2 < y1 := fun c₁ j₁ c₂ j₂ hneq => by
      dsimp only [ownerBox]
      rcases hneq with hc | hj <;> rcases Nat.lt_or_gt_of_ne ‹_› with h | h <;>
        first | left; omega | right; left; omega | right; right; left; omega | right; right; right; omega
    cases b₁ with
    | cell c₁ j₁ => cases b₂ with
      | cell c₂ j₂ =>
          exact box_sep_noCross pos hb₁_1 hb₁_2 hb₂_1 hb₂_2 (h_cell_cell c₁ j₁ c₂ j₂ (by
            by_contra h; rw [not_or] at h; exact hbeq (by rw [not_ne_iff.mp h.1, not_ne_iff.mp h.2])))
      | bridge horiz₂ c₂ j₂ =>
          obtain ⟨hc₁, hj₁, q₁, hq₁, h11, h12⟩ := hcell₁ c₁ j₁ rfl
          obtain ⟨hb₂, q₂, hq₂, h21, h22⟩ := hbr₂ horiz₂ c₂ j₂ rfl
          exact cell_bridge_noCross G c₁ j₁ horiz₂ c₂ j₂ e₁ e₂ hc₁ hj₁ q₁ hq₁ h11 h12 hb₂ q₂ hq₂ h21 h22
    | bridge horiz₁ c₁ j₁ => cases b₂ with
      | cell c₂ j₂ =>
          rw [edgesIntersect_symm pos e₁ e₂ ((mem_orderedEdges_iff _ e₁.1 e₁.2).mp he₁).1
            ((mem_orderedEdges_iff _ e₂.1 e₂.2).mp he₂).1]
          obtain ⟨hc₂, hj₂, q₂, hq₂, h21, h22⟩ := hcell₂ c₂ j₂ rfl
          obtain ⟨hb₁, q₁, hq₁, h11, h12⟩ := hbr₁ horiz₁ c₁ j₁ rfl
          exact cell_bridge_noCross G c₂ j₂ horiz₁ c₁ j₁ e₂ e₁ hc₂ hj₂ q₂ hq₂ h21 h22 hb₁ q₁ hq₁ h11 h12
      | bridge horiz₂ c₂ j₂ =>
          cases horiz₁ <;> cases horiz₂ <;> dsimp only [ownerBox] at hb₁_1 hb₁_2 hb₂_1 hb₂_2 <;>
            refine box_sep_noCross pos hb₁_1 hb₁_2 hb₂_1 hb₂_2 ?_
          · have hne_cj : c₁ ≠ c₂ ∨ j₁ ≠ j₂ := by
              by_contra h; rw [not_or] at h; exact hbeq (by rw [not_ne_iff.mp h.1, not_ne_iff.mp h.2])
            rcases hne_cj with hc | hj <;> rcases Nat.lt_or_gt_of_ne ‹_› with h | h <;>
              first | left; omega | right; left; omega | right; right; left; omega | right; right; right; omega
          · by_cases hc : c₁ ≤ c₂
            · left; omega
            · right; left; omega
          · by_cases hc : c₂ ≤ c₁
            · right; left; omega
            · left; omega
          · have hne_cj : c₁ ≠ c₂ ∨ j₁ ≠ j₂ := by
              by_contra h; rw [not_or] at h; exact hbeq (by rw [not_ne_iff.mp h.1, not_ne_iff.mp h.2])
            rcases hne_cj with hc | hj <;> rcases Nat.lt_or_gt_of_ne ‹_› with h | h <;>
              first | left; omega | right; left; omega | right; right; left; omega | right; right; right; omega

/-- Straight-line planar embedding proof for `gjsPlanarize3Color G` (`O(n + m²)` grid). -/
theorem gjsPlanarize3Color_planar {n : Nat} (G : GJSGraph n) :
    PlanarEmbedding (gjsPlanarize3Color G) :=
  ⟨planarizePos G, gjsPlanarize3Color_validDrawing G⟩

/-- Forward `3`-coloring assignment on `gjsPlanarize3Color G` built from `χ : Fin n → Fin 3`. -/
def planarizeColorMap {n : Nat} (G : GJSGraph n) (χ : Fin n → Fin 3)
    (v : Fin (gjsPlanarizeVerts G)) : Fin 3 :=
  let m := (orderedEdges G).length
  let acts := activeVerts G
  let col (idx : Nat) : Fin 3 :=
    match acts[idx]? with
    | some u => χ u
    | none => 0
  if v.val < n then 0
  else if m = 0 then 0
  else
    let off := v.val - n
    let cellIdx := off / 45
    let loc := off % 45
    let c := cellIdx / m
    let j := cellIdx % m
    if hc : c < acts.length then
      if hj : j < m then
        let (a, _b) := edgeActiveCols G ⟨j, hj⟩
        if hloc : loc < 41 then
          match planarizeCellKind G ⟨c, hc⟩ ⟨j, hj⟩ with
          | .cross => liftG24ToDeg4 (gjsCrossoverWitness (col a) (col c)) ⟨loc, hloc⟩
          | .right => h3RightWitness (col c) ⟨loc, hloc⟩
          | .left => h3RightWitness (col c) ⟨loc, hloc⟩
        else if loc = 41 then col a + 1
        else if loc = 42 then col a + 2
        else if loc = 43 then col c + 1
        else col c + 2
      else 0
    else 0

/-- Cell-offset evaluation lemma for `planarizeColorMap`. -/
private theorem planarizeColorMap_cell {n : Nat} (G : GJSGraph n) (χ : Fin n → Fin 3)
    (c : Fin (activeVerts G).length) (j : Fin (orderedEdges G).length)
    (loc : Nat) (hloc : loc < 45)
    (hv : planarizeCellBase G c.val j.val + loc < gjsPlanarizeVerts G) :
    let acts := activeVerts G
    let col (idx : Nat) : Fin 3 := match acts[idx]? with | some u => χ u | none => 0
    let a := (edgeActiveCols G j).1
    planarizeColorMap G χ ⟨planarizeCellBase G c.val j.val + loc, hv⟩ =
      if hl : loc < 41 then
        match planarizeCellKind G c j with
        | .cross => liftG24ToDeg4 (gjsCrossoverWitness (col a) (col c.val)) ⟨loc, hl⟩
        | .right => h3RightWitness (col c.val) ⟨loc, hl⟩
        | .left => h3RightWitness (col c.val) ⟨loc, hl⟩
      else if loc = 41 then col a + 1
      else if loc = 42 then col a + 2
      else if loc = 43 then col c.val + 1
      else col c.val + 2 := by
  have hm : (orderedEdges G).length ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
  have hsub : (⟨planarizeCellBase G c.val j.val + loc, hv⟩ : Fin (gjsPlanarizeVerts G)) =
      ⟨n + 45 * (c.val * (orderedEdges G).length + j.val) + loc, hv⟩ := rfl
  rw [hsub]
  dsimp only [planarizeColorMap]
  have hge : ¬(n + 45 * (c.val * (orderedEdges G).length + j.val) + loc < n) := by omega
  rcases cellIdx_decode j.isLt hloc (n := n) (c := c.val) with ⟨hc_eq, hj_eq, hl_eq⟩
  simp only [hge, hm, ↓reduceIte, hc_eq, hj_eq, hl_eq, c.isLt, j.isLt, ↓reduceDIte]

/-- Witness verification for `liftG24ToDeg4 (gjsCrossoverWitness a b)` on edges and ports. -/
private theorem liftG24ToDeg4_witness_spec (a b : Fin 3) :
    (∀ q ∈ gjsCrossoverDeg4Edges,
      liftG24ToDeg4 (gjsCrossoverWitness a b) q.1 ≠
        liftG24ToDeg4 (gjsCrossoverWitness a b) q.2) ∧
    liftG24ToDeg4 (gjsCrossoverWitness a b) 0 = a ∧
    liftG24ToDeg4 (gjsCrossoverWitness a b) 1 = b ∧
    liftG24ToDeg4 (gjsCrossoverWitness a b) 2 = a ∧
    liftG24ToDeg4 (gjsCrossoverWitness a b) 3 = b := by
  obtain ⟨hw, hw0, hw1, hw2, hw3⟩ := gjsCrossoverWitness_spec a b
  obtain ⟨hp, g0, g1, g2, g3⟩ := liftG24ToDeg4_isProper (gjsCrossoverWitness a b) hw
  refine ⟨fun q hq => hp q.1 q.2 ?_, g0.trans hw0, g1.trans hw1, g2.trans hw2, g3.trans hw3⟩
  have hlt := of_decide_eq_true (List.all_eq_true.mp (by decide :
    gjsCrossoverDeg4Edges.all (fun e => decide (e.1.val < e.2.val)) = true) q hq)
  exact (graphFromEdges_adj_true _ q.1 q.2).mpr
    ⟨Fin.ne_of_lt hlt, (q.1.val, q.2.val), List.mem_map.mpr ⟨q, hq, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

private theorem fin3_add_ne (z : Fin 3) : z ≠ z + 1 ∧ z ≠ z + 2 ∧ z + 1 ≠ z + 2 := by
  fin_cases z <;> decide

private theorem bridge_diamond_eq {n : Nat} {G : GJSGraph n} {χ' : Fin (gjsPlanarizeVerts G) → Fin 3}
    (hadj : ∀ e ∈ planarizeEdges G, χ' e.1 ≠ χ' e.2)
    (a x y b : Fin (gjsPlanarizeVerts G))
    (h1 : (a, x) ∈ planarizeEdges G) (h2 : (a, y) ∈ planarizeEdges G)
    (h3 : (x, y) ∈ planarizeEdges G) (h4 : (x, b) ∈ planarizeEdges G)
    (h5 : (y, b) ∈ planarizeEdges G) : χ' a = χ' b :=
  fin3_diamond (hadj _ h1) (hadj _ h2) (hadj _ h3) (hadj _ h4).symm (hadj _ h5).symm

/-- **Planarization `3`-Colorability Equivalence (`gjsPlanarize3Color_iff`):** `G` is
`3`-colorable iff `gjsPlanarize3Color G` is `3`-colorable. -/
theorem gjsPlanarize3Color_iff {n : Nat} (G : GJSGraph n) :
    (∃ χ : Fin n → Fin 3, IsProperKColoring G 3 χ) ↔
      (∃ χ' : Fin (gjsPlanarizeVerts G) → Fin 3, IsProperKColoring (gjsPlanarize3Color G) 3 χ') := by
  let acts := activeVerts G; let es := orderedEdges G
  have hact_mem : ∀ j : Fin es.length, es[j].1 ∈ acts ∧ es[j].2 ∈ acts := fun j =>
    ⟨by rw [show acts = activeVerts G from rfl, activeVerts, List.mem_dedup, List.mem_flatMap]
        exact ⟨_, List.getElem_mem j.isLt, by simp⟩,
     by rw [show acts = activeVerts G from rfl, activeVerts, List.mem_dedup, List.mem_flatMap]
        exact ⟨_, List.getElem_mem j.isLt, by simp⟩⟩
  constructor
  · rintro ⟨χ, hχ⟩; refine ⟨planarizeColorMap G χ, fun u v hadj => ?_⟩
    obtain ⟨_, p, hp, hdir⟩ := (graphFromEdges_adj_true _ u v).mp hadj
    rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
    suffices hne_e : planarizeColorMap G χ e.1 ≠ planarizeColorMap G χ e.2 from
      hdir.elim (fun h => (Fin.ext h.1 : e.1 = u) ▸ (Fin.ext h.2 : e.2 = v) ▸ hne_e)
                (fun h => ((Fin.ext h.1 : e.1 = v) ▸ (Fin.ext h.2 : e.2 = u) ▸ hne_e).symm)
    let col : Nat → Fin 3 := fun idx => match acts[idx]? with | some x => χ x | none => 0
    have hport_E : ∀ (c' : Fin acts.length) (j' : Fin es.length)
        (hv : planarizeCellBase G c'.val j'.val + 2 < gjsPlanarizeVerts G),
        (edgeActiveCols G j').1 ≤ c'.val → c'.val < (edgeActiveCols G j').2 →
        planarizeColorMap G χ ⟨planarizeCellBase G c'.val j'.val + 2, hv⟩ = col (edgeActiveCols G j').1 := by
      intro c' j' hv _ hlt; rw [planarizeColorMap_cell G χ c' j' 2 (by omega) hv]
      simp only [show (2 : Nat) < 41 by omega, ↓reduceDIte]; unfold planarizeCellKind; dsimp only; split_ifs with hmid
      · exact (liftG24ToDeg4_witness_spec _ _).2.2.2.1
      · rw [show (⟨2, by omega⟩ : Fin 41) = 2 from rfl, (h3RightWitness_spec _).2.2.1,
          show c'.val = (edgeActiveCols G j').1 by omega]
    have hport_W : ∀ (c' : Fin acts.length) (j' : Fin es.length)
        (hv : planarizeCellBase G c'.val j'.val + 0 < gjsPlanarizeVerts G),
        (edgeActiveCols G j').1 < c'.val →
        planarizeColorMap G χ ⟨planarizeCellBase G c'.val j'.val + 0, hv⟩ =
          if c'.val < (edgeActiveCols G j').2 then col (edgeActiveCols G j').1 else col c'.val := by
      intro c' j' hv hgt; rw [planarizeColorMap_cell G χ c' j' 0 (by omega) hv]
      simp only [show (0 : Nat) < 41 by omega, ↓reduceDIte]; unfold planarizeCellKind; dsimp only; split_ifs with h1 h2
      · exact (liftG24ToDeg4_witness_spec _ _).2.1
      · omega
      · omega
      · rw [show (⟨0, by omega⟩ : Fin 41) = 0 from rfl, (h3LeftWitness_spec _).2.1]
    have hport_NS : ∀ (c' : Fin acts.length) (j' : Fin es.length) (p : Nat) (hp : p = 1 ∨ p = 3)
        (hv : planarizeCellBase G c'.val j'.val + p < gjsPlanarizeVerts G),
        planarizeColorMap G χ ⟨planarizeCellBase G c'.val j'.val + p, hv⟩ = col c'.val := by
      intro c' j' p hp hv; rw [planarizeColorMap_cell G χ c' j' p (by rcases hp with rfl | rfl <;> omega) hv]
      simp only [show p < 41 by rcases hp with rfl | rfl <;> omega, ↓reduceDIte]
      rcases hp with rfl | rfl <;> cases planarizeCellKind G c' j'
      · exact (liftG24ToDeg4_witness_spec _ _).2.2.1
      · exact (h3RightWitness_spec _).2.1
      · exact (h3LeftWitness_spec _).2.2.1
      · exact (liftG24ToDeg4_witness_spec _ _).2.2.2.2
      · exact (h3RightWitness_spec _).2.2.2
      · exact (h3LeftWitness_spec _).2.2.2
    unfold planarizeEdges at he
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at he
    rcases he with (⟨c, j, hj⟩ | ⟨c, j, hj⟩) | ⟨c, j, hj⟩
    · rcases List.mem_map.mp hj with ⟨q, hq, rfl⟩
      rw [planarizeColorMap_cell G χ c j q.1.val (by omega), planarizeColorMap_cell G χ c j q.2.val (by omega)]
      simp only [q.1.isLt, q.2.isLt, ↓reduceDIte]
      cases hk : planarizeCellKind G c j <;> rw [hk] at hq
      · exact (liftG24ToDeg4_witness_spec _ _).1 q hq
      · exact (h3RightWitness_spec (col c.val)).1 q hq
      · exact (h3LeftWitness_spec (col c.val)).1 q hq
    · split_ifs at hj with hc hmid hb_eq
      · have hab := edgeActiveCols_lt G j; have hc1 : c.val + 1 < acts.length := hc
        have hW := hport_W ⟨c.val + 1, hc1⟩ j
          (Nat.lt_of_lt_of_le (by dsimp only; omega) (planarizeCellBase_add_le G hc1 j.isLt))
          (show (edgeActiveCols G j).1 < c.val + 1 by omega)
        dsimp only at hW; simp only [hmid.2, ↓reduceIte] at hW
        have hE := hport_E c j (by have := planarizeCellBase_add_le G c.isLt j.isLt; omega) hmid.1 (by omega)
        have h41 := planarizeColorMap_cell G χ c j 41 (by omega)
          (by have := planarizeCellBase_add_le G c.isLt j.isLt; omega)
        have h42 := planarizeColorMap_cell G χ c j 42 (by omega)
          (by have := planarizeCellBase_add_le G c.isLt j.isLt; omega)
        simp only [show ¬(41 < 41) by omega, ↓reduceDIte, show ¬(42 < 41) by omega,
          show (42 : Nat) ≠ 41 by omega, ↓reduceIte] at h41 h42
        have hne := fin3_add_ne (col (edgeActiveCols G j).1)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl <;> dsimp only
        · rw [hE, h41]; exact hne.1
        · rw [hE, h42]; exact hne.2.1
        · rw [h41, h42]; exact hne.2.2
        · rw [h41, hW]; exact hne.1.symm
        · rw [h42, hW]; exact hne.2.1.symm
      · have hab := edgeActiveCols_lt G j; have hc1 : c.val + 1 < acts.length := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl; dsimp only
        have hE := hport_E c j (by have := planarizeCellBase_add_le G c.isLt j.isLt; omega) (by omega) (by omega)
        have hW := hport_W ⟨c.val + 1, hc1⟩ j
          (Nat.lt_of_lt_of_le (by dsimp only; omega) (planarizeCellBase_add_le G hc1 j.isLt))
          (show (edgeActiveCols G j).1 < c.val + 1 by omega)
        simp only [show ¬(c.val + 1 < (edgeActiveCols G j).2) by omega, ↓reduceIte] at hW
        rw [hE, hW.trans (congrArg col hb_eq)]
        set oe := es[j]; have hadj_oe := ((mem_orderedEdges_iff G oe.1 oe.2).mp (List.getElem_mem j.isLt)).2
        have hi1 := List.idxOf_lt_length_iff.mpr (hact_mem j).1
        have hi2 := List.idxOf_lt_length_iff.mpr (hact_mem j).2
        have hc_eq : ∀ {w : Fin n} (hw : acts.idxOf w < acts.length), col (acts.idxOf w) = χ w :=
          fun hw => by dsimp only [col]; rw [List.getElem?_eq_getElem hw, List.getElem_idxOf hw]
        by_cases hle : acts.idxOf oe.1 ≤ acts.idxOf oe.2
        · rw [show (edgeActiveCols G j).1 = acts.idxOf oe.1 from Nat.min_eq_left hle,
              show (edgeActiveCols G j).2 = acts.idxOf oe.2 from Nat.max_eq_right hle, hc_eq hi1, hc_eq hi2]
          exact hχ oe.1 oe.2 hadj_oe
        · rw [show (edgeActiveCols G j).1 = acts.idxOf oe.2 from Nat.min_eq_right (Nat.le_of_not_ge hle),
              show (edgeActiveCols G j).2 = acts.idxOf oe.1 from Nat.max_eq_left (Nat.le_of_not_ge hle),
              hc_eq hi2, hc_eq hi1]
          exact (hχ oe.1 oe.2 hadj_oe).symm
      · cases hj
      · cases hj
    · split_ifs at hj with hjlt
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        have hN := hport_NS c j 1 (Or.inl rfl) (by have := planarizeCellBase_add_le G c.isLt j.isLt; omega)
        have hS := hport_NS c ⟨j.val + 1, hjlt⟩ 3 (Or.inr rfl)
          (by have := planarizeCellBase_add_le G c.isLt hjlt; dsimp only at this ⊢; omega)
        have h43 := planarizeColorMap_cell G χ c j 43 (by omega)
          (by have := planarizeCellBase_add_le G c.isLt j.isLt; omega)
        have h44 := planarizeColorMap_cell G χ c j 44 (by omega)
          (by have := planarizeCellBase_add_le G c.isLt j.isLt; omega)
        simp only [show ¬(43 < 41) by omega, ↓reduceDIte, show (43 : Nat) ≠ 41 by omega, show (43 : Nat) ≠ 42 by omega,
          ↓reduceIte, show ¬(44 < 41) by omega, show (44 : Nat) ≠ 41 by omega, show (44 : Nat) ≠ 42 by omega,
          show (44 : Nat) ≠ 43 by omega] at h43 h44
        have hne := fin3_add_ne (col c.val)
        rcases hj with rfl | rfl | rfl | rfl | rfl <;> dsimp only
        · rw [hN, h43]; exact hne.1
        · rw [hN, h44]; exact hne.2.1
        · rw [h43, h44]; exact hne.2.2
        · rw [h43, hS]; exact hne.1.symm
        · rw [h44, hS]; exact hne.2.1.symm
      · cases hj
  · rintro ⟨χ', hχ'⟩
    by_cases hm0 : 0 < es.length
    · have hadj_edge : ∀ e ∈ planarizeEdges G, χ' e.1 ≠ χ' e.2 := fun e he => by
        have hlt := of_decide_eq_true (List.all_eq_true.mp (planarizeEdges_sorted G) e he)
        exact hχ' e.1 e.2 ((graphFromEdges_adj_true _ e.1 e.2).mpr
          ⟨Fin.ne_of_lt hlt, (e.1.val, e.2.val), List.mem_map.mpr ⟨e, he, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩)
      let portV (c j : Nat) (hc : c < acts.length) (hj : j < es.length) (p : Fin 4) : Fin (gjsPlanarizeVerts G) :=
        ⟨planarizeCellBase G c j + p.val, by have := planarizeCellBase_add_le G hc hj; omega⟩
      have hcell_edge : ∀ (c j : Nat) (hc : c < acts.length) (hj : j < es.length) (q : Fin 41 × Fin 41),
          q ∈ cellKindEdges (planarizeCellKind G ⟨c, hc⟩ ⟨j, hj⟩) →
          χ' ⟨planarizeCellBase G c j + q.1.val, by have := planarizeCellBase_add_le G hc hj; omega⟩ ≠
          χ' ⟨planarizeCellBase G c j + q.2.val, by have := planarizeCellBase_add_le G hc hj; omega⟩ := by
        intro c j hc hj q hq; apply hadj_edge (_, _); unfold planarizeEdges
        simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
        left; left; exact ⟨⟨c, hc⟩, ⟨j, hj⟩, q, hq, rfl⟩
      have hcell_NS : ∀ (c j : Nat) (hc : c < acts.length) (hj : j < es.length),
          χ' (portV c j hc hj 1) = χ' (portV c j hc hj 3) := fun c j hc hj => by
        let ψ : Fin 41 → Fin 3 := fun i => χ' ⟨planarizeCellBase G c j + i.val,
          by have := planarizeCellBase_add_le G hc hj; omega⟩
        cases hk : planarizeCellKind G ⟨c, hc⟩ ⟨j, hj⟩
        · exact (gjsCrossoverGadgetDeg4_crossing_transfer ψ (isProperKColoring_of_edge_all gjsCrossoverDeg4Edges ψ
            (List.all_eq_true.mpr fun q hq => bne_iff_ne.mpr
              (hcell_edge c j hc hj q (by simpa [hk, cellKindEdges] using hq))))).2
        · exact (h3Right_all_equal ψ fun q hq => hcell_edge c j hc hj q (by simpa [hk, cellKindEdges] using hq)).1.symm
        · exact (h3Left_all_equal ψ fun q hq => hcell_edge c j hc hj q (by simpa [hk, cellKindEdges] using hq)).1.symm
      have hv_col : ∀ (c j : Nat) (hc : c < acts.length) (hj : j < es.length),
          χ' (portV c j hc hj 3) = χ' (portV c 0 hc hm0 3) := by
        intro c j hc hj; induction j with
        | zero => rfl
        | succ j' ih =>
            have hjlt := Nat.lt_of_succ_lt hj
            have h43 : planarizeCellBase G c j' + 43 < gjsPlanarizeVerts G := by
              have := planarizeCellBase_add_le G hc hjlt; omega
            have h44 : planarizeCellBase G c j' + 44 < gjsPlanarizeVerts G := by
              have := planarizeCellBase_add_le G hc hjlt; omega
            let x : Fin (gjsPlanarizeVerts G) := ⟨planarizeCellBase G c j' + 43, h43⟩
            let y : Fin (gjsPlanarizeVerts G) := ⟨planarizeCellBase G c j' + 44, h44⟩
            have hm : ∀ (a' b' : Fin (gjsPlanarizeVerts G)),
                ((a' = portV c j' hc hjlt 1 ∧ b' = x) ∨ (a' = portV c j' hc hjlt 1 ∧ b' = y) ∨ (a' = x ∧ b' = y) ∨
                 (a' = x ∧ b' = portV c (j' + 1) hc hj 3) ∨ (a' = y ∧ b' = portV c (j' + 1) hc hj 3)) →
                (a', b') ∈ planarizeEdges G := fun a' b' hab => by
              unfold planarizeEdges; simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
              right; refine ⟨⟨c, hc⟩, ⟨j', hjlt⟩, ?_⟩
              have hj' : j' + 1 < (orderedEdges G).length := hj
              simp only [hj', ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false]
              rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [portV, x, y]
            have hstep := bridge_diamond_eq hadj_edge (portV c j' hc hjlt 1) x y (portV c (j' + 1) hc hj 3)
              (hm _ _ (Or.inl ⟨rfl, rfl⟩)) (hm _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)))
              (hm _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (hm _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
              (hm _ _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
            exact hstep.symm.trans ((hcell_NS c j' hc hjlt).trans (ih hjlt))
      refine ⟨fun u => if hu : u ∈ acts then χ' (portV (acts.idxOf u) 0 (List.idxOf_lt_length_iff.mpr hu) hm0 3) else 0,
        fun u v hadj => ?_⟩
      have hne : u ≠ v := fun heq => by rw [heq] at hadj; simp [G.irrefl] at hadj
      obtain ⟨oe, hoe_mem, hdir_uv⟩ : ∃ oe ∈ es, (oe.1 = u ∧ oe.2 = v) ∨ (oe.1 = v ∧ oe.2 = u) :=
        (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
          (fun h => ⟨(u, v), (mem_orderedEdges_iff G u v).mpr ⟨h, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩)
          (fun h => ⟨(v, u), (mem_orderedEdges_iff G v u).mpr ⟨h, G.symm u v ▸ hadj⟩, Or.inr ⟨rfl, rfl⟩⟩)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hoe_mem
      have ha_lt := edgeActiveCols_lt G ⟨j, hj⟩
      let a := (edgeActiveCols G ⟨j, hj⟩).1; let b := (edgeActiveCols G ⟨j, hj⟩).2
      have ha_len : a < acts.length := Nat.lt_trans ha_lt.1 ha_lt.2; have hb_len : b < acts.length := ha_lt.2
      have h_eq_E_start : χ' (portV a j ha_len hj 2) = χ' (portV a 0 ha_len hm0 3) := by
        let ψ : Fin 41 → Fin 3 := fun i => χ' ⟨planarizeCellBase G a j + i.val,
          by have := planarizeCellBase_add_le G ha_len hj; omega⟩
        have hk : planarizeCellKind G ⟨a, ha_len⟩ ⟨j, hj⟩ = .right := by
          unfold planarizeCellKind; dsimp only [a, b]; split_ifs <;> first | rfl | omega
        exact (h3Right_all_equal ψ fun q hq => hcell_edge a j ha_len hj q
          (by simpa [hk, cellKindEdges] using hq)).2.symm.trans ((hcell_NS a j ha_len hj).trans (hv_col a j ha_len hj))
      have hh_trans : ∀ d : Nat, ∀ hd : a + d < b,
          χ' (portV (a + d) j (Nat.lt_trans hd hb_len) hj 2) = χ' (portV a j ha_len hj 2) := by
        intro d; induction d with
        | zero => intro _; rfl
        | succ d' ih =>
            intro hd; have hd' := Nat.lt_of_succ_lt hd; set c := a + d'
            have hc1 : c + 1 < acts.length := Nat.lt_trans hd hb_len
            have hclt := Nat.lt_of_succ_lt hc1
            have h41 : planarizeCellBase G c j + 41 < gjsPlanarizeVerts G := by
              have := planarizeCellBase_add_le G hclt hj; omega
            have h42 : planarizeCellBase G c j + 42 < gjsPlanarizeVerts G := by
              have := planarizeCellBase_add_le G hclt hj; omega
            let x : Fin (gjsPlanarizeVerts G) := ⟨planarizeCellBase G c j + 41, h41⟩
            let y : Fin (gjsPlanarizeVerts G) := ⟨planarizeCellBase G c j + 42, h42⟩
            have hm : ∀ (a' b' : Fin (gjsPlanarizeVerts G)),
                ((a' = portV c j hclt hj 2 ∧ b' = x) ∨ (a' = portV c j hclt hj 2 ∧ b' = y) ∨
                 (a' = x ∧ b' = y) ∨ (a' = x ∧ b' = portV (c + 1) j hc1 hj 0) ∨
                 (a' = y ∧ b' = portV (c + 1) j hc1 hj 0)) → (a', b') ∈ planarizeEdges G := fun a' b' hab => by
              unfold planarizeEdges; simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
              left; right; refine ⟨⟨c, hclt⟩, ⟨j, hj⟩, ?_⟩
              have hmid' : (edgeActiveCols G ⟨j, hj⟩).1 ≤ c ∧ c + 1 < (edgeActiveCols G ⟨j, hj⟩).2 :=
                ⟨Nat.le_add_right a d', hd⟩
              split_ifs
              · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [portV, x, y]
              · exfalso; dsimp only [a, b] at *; omega
            have hstep := bridge_diamond_eq hadj_edge (portV c j hclt hj 2) x y (portV (c + 1) j hc1 hj 0)
              (hm _ _ (Or.inl ⟨rfl, rfl⟩)) (hm _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)))
              (hm _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (hm _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
              (hm _ _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
            let ψ : Fin 41 → Fin 3 := fun i => χ' ⟨planarizeCellBase G (c + 1) j + i.val,
              by have := planarizeCellBase_add_le G hc1 hj; omega⟩
            have hk : planarizeCellKind G ⟨c + 1, hc1⟩ ⟨j, hj⟩ = .cross := by
              unfold planarizeCellKind; dsimp only [a, b] at hd ⊢; split_ifs <;> first | rfl | omega
            have hψ := isProperKColoring_of_edge_all gjsCrossoverDeg4Edges ψ (List.all_eq_true.mpr fun q hq =>
              bne_iff_ne.mpr (hcell_edge (c + 1) j hc1 hj q (by simpa [hk, cellKindEdges] using hq)))
            exact (gjsCrossoverGadgetDeg4_crossing_transfer ψ hψ).1.symm.trans (hstep.symm.trans (ih hd'))
      have hbm_lt : b - 1 < acts.length := by omega
      have h_b_minus : χ' (portV (b - 1) j hbm_lt hj 2) = χ' (portV a 0 ha_len hm0 3) := by
        have hsub : a + (b - 1 - a) = b - 1 := by omega
        have := hh_trans (b - 1 - a) (by omega); simp only [hsub] at this; exact this.trans h_eq_E_start
      have h_last_ne : χ' (portV (b - 1) j hbm_lt hj 2) ≠ χ' (portV b j hb_len hj 0) := by
        apply hadj_edge (portV (b - 1) j hbm_lt hj 2, portV b j hb_len hj 0)
        unfold planarizeEdges; simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        left; right; refine ⟨⟨b - 1, hbm_lt⟩, ⟨j, hj⟩, ?_⟩
        split_ifs <;> first | (exfalso; dsimp only [a, b] at *; omega) | simp [portV, show b - 1 + 1 = b by omega]
      have h_end_W : χ' (portV b j hb_len hj 0) = χ' (portV b 0 hb_len hm0 3) := by
        let ψ : Fin 41 → Fin 3 := fun i => χ' ⟨planarizeCellBase G b j + i.val,
          by have := planarizeCellBase_add_le G hb_len hj; omega⟩
        have hk : planarizeCellKind G ⟨b, hb_len⟩ ⟨j, hj⟩ = .left := by
          unfold planarizeCellKind; dsimp only [a, b]; split_ifs <;> first | rfl | omega
        exact (h3Left_all_equal ψ fun q hq => hcell_edge b j hb_len hj q
          (by simpa [hk, cellKindEdges] using hq)).2.symm.trans ((hcell_NS b j hb_len hj).trans (hv_col b j hb_len hj))
      have h_ab_ne : χ' (portV a 0 ha_len hm0 3) ≠ χ' (portV b 0 hb_len hm0 3) := by
        rw [← h_b_minus, ← h_end_W]; exact h_last_ne
      set oe := es[j]
      have hi1 := List.idxOf_lt_length_iff.mpr (hact_mem ⟨j, hj⟩).1
      have hi2 := List.idxOf_lt_length_iff.mpr (hact_mem ⟨j, hj⟩).2
      have hidx_ne : acts.idxOf oe.1 ≠ acts.idxOf oe.2 := fun heq => by
        have hget : acts[acts.idxOf oe.1]'hi1 = acts[acts.idxOf oe.2]'hi2 := by simp [heq]
        have heq_oe := (List.getElem_idxOf hi1).symm.trans (hget.trans (List.getElem_idxOf hi2))
        rcases hdir_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne heq_oe; exact hne heq_oe.symm]
      have hu_m : u ∈ acts := hdir_uv.elim (fun h => h.1 ▸ (hact_mem ⟨j, hj⟩).1) (fun h => h.2 ▸ (hact_mem ⟨j, hj⟩).2)
      have hv_m : v ∈ acts := hdir_uv.elim (fun h => h.2 ▸ (hact_mem ⟨j, hj⟩).2) (fun h => h.1 ▸ (hact_mem ⟨j, hj⟩).1)
      simp only [hu_m, hv_m, ↓reduceDIte]
      have hu_len := List.idxOf_lt_length_iff.mpr hu_m
      have hv_len := List.idxOf_lt_length_iff.mpr hv_m
      have heq_p : ∀ {p₁ p₂ : Nat} (h1 : p₁ < acts.length) (h2 : p₂ < acts.length),
          p₁ = p₂ → χ' (portV p₁ 0 h1 hm0 3) = χ' (portV p₂ 0 h2 hm0 3) :=
        fun _ _ hp => congrArg χ' (Fin.ext (by simp [portV, hp]))
      rcases Nat.lt_or_gt_of_ne hidx_ne with hlt | hgt
      · have ha' : a = acts.idxOf oe.1 := Nat.min_eq_left (Nat.le_of_lt hlt)
        have hb' : b = acts.idxOf oe.2 := Nat.max_eq_right (Nat.le_of_lt hlt)
        rcases hdir_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro hEq
        · exact h_ab_ne ((heq_p hu_len ha_len ha'.symm).symm.trans (hEq.trans (heq_p hv_len hb_len hb'.symm)))
        · exact h_ab_ne.symm ((heq_p hu_len hb_len hb'.symm).symm.trans (hEq.trans (heq_p hv_len ha_len ha'.symm)))
      · have ha' : a = acts.idxOf oe.2 := Nat.min_eq_right (Nat.le_of_lt hgt)
        have hb' : b = acts.idxOf oe.1 := Nat.max_eq_left (Nat.le_of_lt hgt)
        rcases hdir_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro hEq
        · exact h_ab_ne.symm ((heq_p hu_len hb_len hb'.symm).symm.trans (hEq.trans (heq_p hv_len ha_len ha'.symm)))
        · exact h_ab_ne ((heq_p hu_len ha_len ha'.symm).symm.trans (hEq.trans (heq_p hv_len hb_len hb'.symm)))
    · have hempty : es = [] := by rw [← List.length_eq_zero_iff]; omega
      refine ⟨fun _ => 0, fun u v hadj => ?_⟩
      have hne : u ≠ v := fun heq => by rw [heq] at hadj; simp [G.irrefl] at hadj
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hm := (mem_orderedEdges_iff G u v).mpr ⟨hlt, hadj⟩
        rw [show orderedEdges G = es from rfl, hempty] at hm; cases hm
      · have hm := (mem_orderedEdges_iff G v u).mpr ⟨hgt, G.symm u v ▸ hadj⟩
        rw [show orderedEdges G = es from rfl, hempty] at hm; cases hm

/-! ## Section 3: `3-SAT → MAX-2SAT`, `MAX-2SAT → SIMPLE MAX-CUT`, & Cubic `VC` / `IS` Gadgets -/

/-- Lifts a `GJS2Lit n` literal into `GJS2Lit (n + m)` without changing variable index or polarity. -/
def liftGJS2Lit {n m : Nat} (ℓ : GJS2Lit n) : GJS2Lit (n + m) :=
  ⟨⟨ℓ.var.val, by omega⟩, ℓ.neg⟩

private theorem flatMap_length_const {α β : Type} (f : α → List β) (k : Nat)
    (hk : ∀ a, (f a).length = k) : ∀ xs : List α, (xs.flatMap f).length = k * xs.length
  | [] => by simp
  | x :: xs => by
      simp only [List.flatMap_cons, List.length_append, hk x, flatMap_length_const f k hk xs,
        List.length_cons]
      ring

/-- Canonical `10`-clause GJS (1976) `MAX-2SAT` gadget for `(a ∨ b ∨ d)` with auxiliary literal `z`:
satisfies `7` clauses iff `a ∨ b ∨ d = true`, and at most `6` clauses when `a = b = d = false`. -/
def gjs10ClauseBlock {N : Nat} (a b d z : GJS2Lit N) : GJS2SAT N :=
  [(a, a), (b, b), (d, d), (z, z),
   (negGJS2Lit a, negGJS2Lit b), (negGJS2Lit a, negGJS2Lit d), (negGJS2Lit b, negGJS2Lit d),
   (a, negGJS2Lit z), (b, negGJS2Lit z), (d, negGJS2Lit z)]

/-- Exact `7` vs `6` counting law for `gjs10ClauseBlock`. -/
theorem sat2Count_gjs10ClauseBlock {N : Nat} (fn : Fin N → Bool) (a b d z : GJS2Lit N) :
    sat2Count (gjs10ClauseBlock a b d z) fn ≤ 7 ∧
      ((evalGJS2Lit fn a || evalGJS2Lit fn b || evalGJS2Lit fn d) = false →
        sat2Count (gjs10ClauseBlock a b d z) fn ≤ 6) := by
  let score (ba bb bd bz : Bool) : Nat :=
    (if ba then 1 else 0) + (if bb then 1 else 0) + (if bd then 1 else 0) + (if bz then 1 else 0) +
    (if !ba || !bb then 1 else 0) + (if !ba || !bd then 1 else 0) + (if !bb || !bd then 1 else 0) +
    (if ba || !bz then 1 else 0) + (if bb || !bz then 1 else 0) + (if bd || !bz then 1 else 0)
  have hscore : ∀ ba bb bd bz : Bool,
      score ba bb bd bz ≤ 7 ∧ ((ba || bb || bd) = false → score ba bb bd bz ≤ 6) := by decide
  have heq : sat2Count (gjs10ClauseBlock a b d z) fn =
      score (evalGJS2Lit fn a) (evalGJS2Lit fn b) (evalGJS2Lit fn d) (evalGJS2Lit fn z) := by
    unfold sat2Count gjs10ClauseBlock
    simp only [List.filter_cons, List.filter_nil, evalGJS2Clause, evalGJS2Lit_neg]
    cases evalGJS2Lit fn a <;> cases evalGJS2Lit fn b <;> cases evalGJS2Lit fn d <;>
      cases evalGJS2Lit fn z <;> rfl
  rw [heq]; exact hscore _ _ _ _

/-- **GJS `3-SAT → MAX-2SAT` Reduction (`threeSATToMax2SAT`):** expands each `3`-CNF clause into
a `10`-clause `2`-CNF gadget using `1` fresh auxiliary variable per clause. -/
def threeSATToMax2SAT {n : Nat} (φ : GJS3SAT n) : GJS2SAT (n + φ.length) :=
  (List.finRange φ.length).flatMap fun j =>
    let c := φ[j.val]
    gjs10ClauseBlock (liftGJS2Lit c.1) (liftGJS2Lit c.2.1) (liftGJS2Lit c.2.2)
      ⟨⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩, false⟩

/-- Exact clause count `10 * φ.length` of `threeSATToMax2SAT φ`. -/
theorem threeSATToMax2SAT_length {n : Nat} (φ : GJS3SAT n) :
    (threeSATToMax2SAT φ).length = 10 * φ.length := by
  unfold threeSATToMax2SAT
  rw [flatMap_length_const _ 10 (fun _ => rfl), List.length_finRange]

private theorem sat2Count_flatMap_sum {N : Nat} {α : Type} (f : α → GJS2SAT N) (fn : Fin N → Bool) :
    ∀ xs : List α, sat2Count (xs.flatMap f) fn = (xs.map fun x => sat2Count (f x) fn).sum
  | [] => by simp [sat2Count]
  | x :: xs => by
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, sat2Count, List.filter_append,
        List.length_append]
      exact congrArg (_ + ·) (sat2Count_flatMap_sum f fn xs)

/-- **Correctness of `3-SAT → MAX-2SAT` (`threeSATToMax2SAT_iff`):** `φ` is satisfiable iff at least
`7 * φ.length` clauses of `threeSATToMax2SAT φ` can be simultaneously satisfied. -/
theorem threeSATToMax2SAT_iff {n : Nat} (φ : GJS3SAT n) :
    IsSat3SAT φ ↔ HasMax2SAT (threeSATToMax2SAT φ) (7 * φ.length) := by
  let blk (j : Fin φ.length) : GJS2SAT (n + φ.length) :=
    gjs10ClauseBlock (liftGJS2Lit φ[j.val].1) (liftGJS2Lit φ[j.val].2.1) (liftGJS2Lit φ[j.val].2.2)
      ⟨⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩, false⟩
  have hblk_ub : ∀ (fn : Fin (n + φ.length) → Bool) (j : Fin φ.length),
      sat2Count (blk j) fn ≤ 7 :=
    fun fn j => (sat2Count_gjs10ClauseBlock fn (liftGJS2Lit φ[j.val].1)
      (liftGJS2Lit φ[j.val].2.1) (liftGJS2Lit φ[j.val].2.2)
      ⟨⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩, false⟩).1
  have hsum_ub : ∀ (l : List (Fin φ.length)) (fn : Fin (n + φ.length) → Bool),
      (l.map fun j => sat2Count (blk j) fn).sum ≤ 7 * l.length ∧
      (7 * l.length ≤ (l.map fun j => sat2Count (blk j) fn).sum →
        ∀ j ∈ l, sat2Count (blk j) fn = 7) := by
    intro l fn; induction l with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.mem_cons]
        have hx := hblk_ub fn x
        refine ⟨by omega, fun hge y hy => ?_⟩
        rcases hy with rfl | hy' <;> [omega; exact ih.2 (by omega) y hy']
  constructor
  · rintro ⟨a, ha⟩
    let fn : Fin (n + φ.length) → Bool := fun i =>
      if hi : i.val < n then a ⟨i.val, hi⟩
      else
        let c := φ[i.val - n]'(by omega)
        evalGJS2Lit a c.1 && evalGJS2Lit a c.2.1 && evalGJS2Lit a c.2.2
    refine ⟨fn, ?_⟩
    have hsat_b : ∀ j : Fin φ.length, sat2Count (blk j) fn = 7 := fun j => by
      have hcl : evalGJS3Clause a φ[j.val] = true := ha φ[j.val] (List.getElem_mem j.isLt)
      have hev : ∀ ℓ : GJS2Lit n, evalGJS2Lit fn (liftGJS2Lit ℓ) = evalGJS2Lit a ℓ := fun ℓ => by
        unfold evalGJS2Lit liftGJS2Lit; simp [fn, ℓ.var.isLt]
      have hz : evalGJS2Lit fn ⟨⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩, false⟩ =
          (evalGJS2Lit a φ[j.val].1 && evalGJS2Lit a φ[j.val].2.1 && evalGJS2Lit a φ[j.val].2.2) := by
        have hce : (φ[n + j.val - n]'(by omega)) = φ[j.val] := by
          congr 1; exact Nat.add_sub_cancel_left n j.val
        simp only [evalGJS2Lit, Bool.false_eq_true, ↓reduceIte, fn, show ¬(n + j.val < n) by omega,
          ↓reduceDIte, hce]
      unfold blk sat2Count gjs10ClauseBlock
      simp only [List.filter_cons, List.filter_nil, evalGJS2Clause, evalGJS2Lit_neg, hev, hz]
      unfold evalGJS3Clause at hcl
      cases h1 : evalGJS2Lit a φ[j.val].1 <;> cases h2 : evalGJS2Lit a φ[j.val].2.1 <;>
        cases h3 : evalGJS2Lit a φ[j.val].2.2 <;> simp_all
    change 7 * φ.length ≤ sat2Count ((List.finRange φ.length).flatMap blk) fn
    rw [sat2Count_flatMap_sum, List.map_congr_left (g := fun _ => 7) (fun j _ => hsat_b j)]
    have hsum7 : ∀ xs : List (Fin φ.length), (xs.map fun _ => 7).sum = 7 * xs.length := by
      intro xs; induction xs with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    rw [hsum7, List.length_finRange]
  · rintro ⟨fn, hge⟩
    change 7 * φ.length ≤ sat2Count ((List.finRange φ.length).flatMap blk) fn at hge
    rw [sat2Count_flatMap_sum] at hge
    have hall7 := (hsum_ub (List.finRange φ.length) fn).2 (by simpa using hge)
    refine ⟨fun i => fn ⟨i.val, by omega⟩, fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have h7 := hall7 ⟨j, hj⟩ (List.mem_finRange _)
    have hns := (sat2Count_gjs10ClauseBlock fn (liftGJS2Lit φ[j].1) (liftGJS2Lit φ[j].2.1)
      (liftGJS2Lit φ[j].2.2) ⟨⟨n + j, Nat.add_lt_add_left hj n⟩, false⟩).2
    have hev : ∀ ℓ : GJS2Lit n,
        evalGJS2Lit (fun i : Fin n => fn ⟨i.val, by omega⟩) ℓ = evalGJS2Lit fn (liftGJS2Lit ℓ) :=
      fun _ => rfl
    unfold evalGJS3Clause; rw [hev, hev, hev]
    cases h : evalGJS2Lit fn (liftGJS2Lit φ[j].1) || evalGJS2Lit fn (liftGJS2Lit φ[j].2.1) ||
        evalGJS2Lit fn (liftGJS2Lit φ[j].2.2)
    · have := hns h; change sat2Count (blk ⟨j, hj⟩) fn ≤ 6 at this; omega
    · rfl

/-- Generic `cutSize` decomposition lemma for simple graphs built from duplicate-free sorted edge
lists `es`. -/
theorem cutSize_of_sorted_nodup {V : Nat} (es : List (Fin V × Fin V))
    (hsorted : ∀ e ∈ es, e.1.val < e.2.val) (hnodup : es.Nodup) (f : Fin V → Bool) :
    cutSize (graphFromEdges V (es.map fun p => (p.1.val, p.2.val))) f =
      (es.filter fun e => f e.1 != f e.2).length := by
  let G := graphFromEdges V (es.map fun p => (p.1.val, p.2.val))
  have hs : es.all (fun e => decide (e.1.val < e.2.val)) = true :=
    List.all_eq_true.mpr fun e he => decide_eq_true (hsorted e he)
  have hsub1 : ∀ e ∈ orderedEdges G, e ∈ es := orderedEdges_subset_of_sorted es hs
  have hsub2 : ∀ e ∈ es, e ∈ orderedEdges G := fun e he => (mem_orderedEdges_iff G e.1 e.2).mpr
    ⟨hsorted e he, (graphFromEdges_adj_true _ e.1 e.2).mpr
      ⟨Fin.ne_of_lt (hsorted e he), (e.1.val, e.2.val), List.mem_map.mpr ⟨e, he, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hperm := (List.perm_ext_iff_of_nodup ((orderedEdges_nodup G).filter (fun e => f e.1 != f e.2))
    (hnodup.filter (fun e => f e.1 != f e.2))).mpr fun e => by
    simp only [List.mem_filter]; exact ⟨fun ⟨h1, h2⟩ => ⟨hsub1 e h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hsub2 e h1, h2⟩⟩
  unfold cutSize; exact hperm.length_eq

/-- Block width `B := 5 * φ.length + 1` separating biclique penalties from gadget weights in
`max2SATToSimpleMaxCut`. -/
def max2SATCutBlock {n : Nat} (φ : GJS2SAT n) : Nat :=
  5 * φ.length + 1

/-- Total vertices in `max2SATToSimpleMaxCut φ`. -/
def max2SATToCutVerts {n : Nat} (φ : GJS2SAT n) : Nat :=
  (2 + 2 * n) * max2SATCutBlock φ + 2 * φ.length

/-- Target cut threshold `(n + 1) * B² + 3 * m + k` for `MAX-2SAT → SIMPLE MAX-CUT`. -/
def max2SATToCutTarget {n : Nat} (φ : GJS2SAT n) (k : Nat) : Nat :=
  (n + 1) * (max2SATCutBlock φ) ^ 2 + 3 * φ.length + k

/-- Distinguished ground-truth vertex `t₀ = 0` inside `max2SATToSimpleMaxCut φ`. -/
def cutT0 {n : Nat} (φ : GJS2SAT n) : Fin (max2SATToCutVerts φ) :=
  ⟨0, by
    unfold max2SATToCutVerts max2SATCutBlock
    have hmul : 1 ≤ (2 + 2 * n) * (5 * φ.length + 1) := Nat.mul_pos (by omega) (by omega)
    omega⟩

/-- Left biclique block vertex `(idx, r)` in `max2SATToSimpleMaxCut φ`. -/
def cutBlockL {n : Nat} (φ : GJS2SAT n) (idx : Fin (n + 1)) (r : Fin (max2SATCutBlock φ)) :
    Fin (max2SATToCutVerts φ) :=
  let B := max2SATCutBlock φ
  ⟨2 * idx.val * B + r.val, by
    unfold max2SATToCutVerts; have := idx.isLt; have := r.isLt
    have h1 : (2 * idx.val + 1) * B ≤ (2 + 2 * n) * B := Nat.mul_le_mul_right B (by omega)
    have h2 : 2 * idx.val * B + B = (2 * idx.val + 1) * B := by ring
    dsimp only [B] at *; omega⟩

/-- Right biclique block vertex `(idx, s)` in `max2SATToSimpleMaxCut φ`. -/
def cutBlockR {n : Nat} (φ : GJS2SAT n) (idx : Fin (n + 1)) (s : Fin (max2SATCutBlock φ)) :
    Fin (max2SATToCutVerts φ) :=
  let B := max2SATCutBlock φ
  ⟨2 * idx.val * B + B + s.val, by
    unfold max2SATToCutVerts; have := idx.isLt; have := s.isLt
    have h1 : (2 * idx.val + 2) * B ≤ (2 + 2 * n) * B := Nat.mul_le_mul_right B (by omega)
    have h2 : 2 * idx.val * B + B + B = (2 * idx.val + 2) * B := by ring
    dsimp only [B] at *; omega⟩

/-- Clause gadget vertex `(j, off)` in `max2SATToSimpleMaxCut φ`. -/
def cutClV {n : Nat} (φ : GJS2SAT n) (j : Fin φ.length) (off : Fin 2) :
    Fin (max2SATToCutVerts φ) :=
  ⟨(2 + 2 * n) * max2SATCutBlock φ + 2 * j.val + off.val, by
    unfold max2SATToCutVerts; have := j.isLt; have := off.isLt; omega⟩

/-- Designated literal representative vertex in `max2SATToSimpleMaxCut φ`. -/
def cutLitPt {n : Nat} (φ : GJS2SAT n) (ℓ : GJS2Lit n) : Fin (max2SATToCutVerts φ) :=
  let B := max2SATCutBlock φ
  let hB : 0 < B := by unfold B max2SATCutBlock; omega
  if ℓ.neg then cutBlockR φ ⟨ℓ.var.val + 1, by omega⟩ ⟨0, hB⟩
  else cutBlockL φ ⟨ℓ.var.val + 1, by omega⟩ ⟨0, hB⟩

/-- Edge list of the `idx`-th `K_{B,B}` core in `max2SATToSimpleMaxCut φ`. -/
def cutBicliqueEdges {n : Nat} (φ : GJS2SAT n) (idx : Fin (n + 1)) :
    List (Fin (max2SATToCutVerts φ) × Fin (max2SATToCutVerts φ)) :=
  (List.finRange (max2SATCutBlock φ)).flatMap fun r =>
    (List.finRange (max2SATCutBlock φ)).map fun s => (cutBlockL φ idx r, cutBlockR φ idx s)

/-- `5`-edge clause gadget for clause `j` in `max2SATToSimpleMaxCut φ`. -/
def cutClauseEdges {n : Nat} (φ : GJS2SAT n) (j : Fin φ.length) :
    List (Fin (max2SATToCutVerts φ) × Fin (max2SATToCutVerts φ)) :=
  let t0 := cutT0 φ; let u := cutClV φ j 0; let v := cutClV φ j 1; let c := φ[j.val]
  [(cutLitPt φ c.1, u), (cutLitPt φ c.2, v), (u, v), (t0, u), (t0, v)]

/-- Sorted simple edge list of `max2SATToSimpleMaxCut φ`. -/
def max2SATCutEdges {n : Nat} (φ : GJS2SAT n) :
    List (Fin (max2SATToCutVerts φ) × Fin (max2SATToCutVerts φ)) :=
  ((List.finRange (n + 1)).flatMap (cutBicliqueEdges φ)) ++
    ((List.finRange φ.length).flatMap (cutClauseEdges φ))

/-- **GJS `MAX-2SAT → SIMPLE MAX-CUT` Graph (`max2SATToSimpleMaxCut`):** unweighted simple graph
with `n + 1` `K_{B, B}` truth/literal cores (`B = 5m + 1`) and `5`-edge clause gadgets. -/
def max2SATToSimpleMaxCut {n : Nat} (φ : GJS2SAT n) : GJSGraph (max2SATToCutVerts φ) :=
  graphFromEdges (max2SATToCutVerts φ) ((max2SATCutEdges φ).map fun p => (p.1.val, p.2.val))

/-- All edges in `max2SATCutEdges φ` are strictly ordered and duplicate-free. -/
theorem max2SATCutEdges_sorted_nodup {n : Nat} (φ : GJS2SAT n) :
    (∀ e ∈ max2SATCutEdges φ, e.1.val < e.2.val) ∧ (max2SATCutEdges φ).Nodup := by
  let B := max2SATCutBlock φ
  have hB : 1 ≤ B := by unfold B max2SATCutBlock; omega
  have hlit_lt : ∀ ℓ : GJS2Lit n, (cutLitPt φ ℓ).val < (2 + 2 * n) * B := fun ℓ => by
    unfold cutLitPt cutBlockL cutBlockR; dsimp only
    have hv := ℓ.var.isLt
    have h1 : (2 * (ℓ.var.val + 1) + 2) * B ≤ (2 + 2 * n) * B := Nat.mul_le_mul_right B (by omega)
    have h2 : 2 * (ℓ.var.val + 1) * B + B + B = (2 * (ℓ.var.val + 1) + 2) * B := by ring
    dsimp only [B] at *; cases ℓ.neg <;> (simp; try omega)
  have hlit_ge : ∀ ℓ : GJS2Lit n, B ≤ (cutLitPt φ ℓ).val := fun ℓ => by
    unfold cutLitPt cutBlockL cutBlockR; dsimp only
    have h1 : 2 * B ≤ 2 * (ℓ.var.val + 1) * B := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left B (by omega))
    dsimp only [B] at *; cases ℓ.neg <;> (simp; try omega)
  have hbic_nd : ∀ idx : Fin (n + 1), (cutBicliqueEdges φ idx).Nodup := fun idx => by
    unfold cutBicliqueEdges
    refine nodup_flatMap_aux _ (List.finRange B) (List.nodup_finRange B)
      (fun r _ => (List.nodup_finRange B).map fun a b h => Fin.ext (by
        have := congrArg (fun x => x.2.val) h; unfold cutBlockR at this; simp at this; omega))
      (fun r₁ _ r₂ _ hr p hp1 hp2 => by
        simp only [List.mem_map] at hp1 hp2; rcases hp1 with ⟨s1, _, rfl⟩; rcases hp2 with ⟨s2, _, hEq⟩
        exact hr (Fin.ext (by have := congrArg (fun x => x.1.val) hEq; unfold cutBlockL at this; simp at this; omega)))
  have hB_pos : 1 ≤ B := by dsimp only [B]; omega
  have hcls_nd : ∀ j : Fin φ.length, (cutClauseEdges φ j).Nodup := fun j => by
    have h0 : (cutT0 φ).val = 0 := rfl
    have hu : (cutClV φ j 0).val = (2 + 2 * n) * B + 2 * j.val := by unfold cutClV; dsimp only [B]; omega
    have hv : (cutClV φ j 1).val = (2 + 2 * n) * B + 2 * j.val + 1 := by unfold cutClV; dsimp only [B]; omega
    have h01 := hlit_ge φ[j.val].1; have h02 := hlit_ge φ[j.val].2
    have hl1 := hlit_lt φ[j.val].1; have hl2 := hlit_lt φ[j.val].2
    have hne_p : ∀ (a b : Fin (max2SATToCutVerts φ) × Fin (max2SATToCutVerts φ)),
        (a.1.val ≠ b.1.val ∨ a.2.val ≠ b.2.val) → a ≠ b :=
      fun a b h hab => by subst hab; rcases h with h | h <;> exact h rfl
    unfold cutClauseEdges
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨hne_p _ _ (Or.inr (by dsimp only; omega)),
        hne_p _ _ (Or.inl (by dsimp only; omega)),
        hne_p _ _ (Or.inl (by dsimp only; omega)),
        hne_p _ _ (Or.inl (by dsimp only; omega))⟩,
      ⟨hne_p _ _ (Or.inl (by dsimp only; omega)),
        hne_p _ _ (Or.inl (by dsimp only; omega)),
        hne_p _ _ (Or.inl (by dsimp only; omega))⟩,
      ⟨hne_p _ _ (Or.inl (by dsimp only; omega)),
        hne_p _ _ (Or.inl (by dsimp only; omega))⟩,
      hne_p _ _ (Or.inr (by dsimp only; omega))⟩
  have hcls_snd : ∀ (j : Fin φ.length) (e : Fin (max2SATToCutVerts φ) × Fin (max2SATToCutVerts φ)),
      e ∈ cutClauseEdges φ j →
      (2 + 2 * n) * B ≤ e.2.val ∧
      (e.2.val = (2 + 2 * n) * B + 2 * j.val ∨ e.2.val = (2 + 2 * n) * B + 2 * j.val + 1) := by
    intro j e he
    have hu : (cutClV φ j 0).val = (2 + 2 * n) * B + 2 * j.val := by unfold cutClV; dsimp only [B]; omega
    have hv : (cutClV φ j 1).val = (2 + 2 * n) * B + 2 * j.val + 1 := by unfold cutClV; dsimp only [B]; omega
    unfold cutClauseEdges at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> dsimp only
    · exact ⟨by omega, Or.inl hu⟩
    · exact ⟨by omega, Or.inr hv⟩
    · exact ⟨by omega, Or.inr hv⟩
    · exact ⟨by omega, Or.inl hu⟩
    · exact ⟨by omega, Or.inr hv⟩
  refine ⟨fun e he => ?_, ?_⟩
  · unfold max2SATCutEdges at he; simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at he
    rcases he with ⟨idx, hi⟩ | ⟨j, hj⟩
    · unfold cutBicliqueEdges at hi; simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hi
      rcases hi with ⟨r, s, rfl⟩; unfold cutBlockL cutBlockR; dsimp only [B] at *; omega
    · unfold cutClauseEdges at hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      have hl1 := hlit_lt φ[j.val].1; have hl2 := hlit_lt φ[j.val].2
      have h0 : (cutT0 φ).val = 0 := rfl
      have hu : (cutClV φ j 0).val = (2 + 2 * n) * B + 2 * j.val := by unfold cutClV; dsimp only [B]; omega
      have hv : (cutClV φ j 1).val = (2 + 2 * n) * B + 2 * j.val + 1 := by unfold cutClV; dsimp only [B]; omega
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · unfold max2SATCutEdges; rw [List.nodup_append]
    refine ⟨nodup_flatMap_aux _ _ (List.nodup_finRange _) (fun idx _ => hbic_nd idx) ?_,
      nodup_flatMap_aux _ _ (List.nodup_finRange _) (fun j _ => hcls_nd j) ?_, ?_⟩
    · intro i₁ _ i₂ _ hi e he1 he2
      unfold cutBicliqueEdges at he1 he2
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at he1 he2
      rcases he1 with ⟨r1, s1, rfl⟩; rcases he2 with ⟨r2, s2, hEq⟩
      have hv := congrArg (fun x => x.1.val) hEq; unfold cutBlockL at hv; simp only at hv
      have hr1 := r1.isLt; have hr2 := r2.isLt
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h
      · have : (2 * i₁.val + 1) * B ≤ 2 * i₂.val * B := Nat.mul_le_mul_right B (by omega)
        have : 2 * i₁.val * B + B = (2 * i₁.val + 1) * B := by ring
        dsimp only [B] at *; omega
      · have : (2 * i₂.val + 1) * B ≤ 2 * i₁.val * B := Nat.mul_le_mul_right B (by omega)
        have : 2 * i₂.val * B + B = (2 * i₂.val + 1) * B := by ring
        dsimp only [B] at *; omega
    · intro j₁ _ j₂ _ hj e he1 he2
      have hne : j₁.val ≠ j₂.val := Fin.val_ne_of_ne hj
      have hs1 := (hcls_snd j₁ e he1).2
      have hs2 := (hcls_snd j₂ e he2).2
      omega
    · intro e he1 b he2 hEq
      subst hEq
      simp only [List.mem_flatMap, List.mem_finRange, true_and] at he1 he2
      rcases he1 with ⟨idx, hi⟩; rcases he2 with ⟨j, hj⟩
      unfold cutBicliqueEdges at hi
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hi
      rcases hi with ⟨r, s, rfl⟩
      have hlt : (cutBlockR φ idx s).val < (2 + 2 * n) * B := by
        unfold cutBlockR; have := idx.isLt; have := s.isLt
        have hm : (2 * idx.val + 2) * B ≤ (2 + 2 * n) * B := Nat.mul_le_mul_right B (by omega)
        have hsum : 2 * idx.val * B + B + B = (2 * idx.val + 2) * B := by ring
        dsimp only [B] at *; omega
      have hge := (hcls_snd j (cutBlockL φ idx r, cutBlockR φ idx s) hj).1
      dsimp only at hge; omega

/-- Exact biclique `K_{B, B}` cut dichotomy: either all `B²` edges cross the cut, or at least
`B` edges stay monochromatic (`cutCnt + B ≤ B²`). -/
theorem biclique_cut_spec (B : Nat) (hB : 1 ≤ B) (A C : Fin B → Bool) :
    let cutCnt := ((List.finRange B).flatMap fun r => (List.finRange B).map fun s => (r, s)).filter
      (fun p => A p.1 != C p.2) |>.length
    cutCnt ≤ B ^ 2 ∧
      ((∀ r s : Fin B, A r != C s) ∨ cutCnt + B ≤ B ^ 2) := by
  intro cutCnt
  let cntT (f : Fin B → Bool) : Nat := ((List.finRange B).filter f).length
  let cntF (f : Fin B → Bool) : Nat := ((List.finRange B).filter fun x => !f x).length
  have hpart : ∀ f : Fin B → Bool, cntT f + cntF f = B := fun f => by
    have h : ∀ l : List (Fin B), (l.filter f).length + (l.filter fun x => !f x).length = l.length := fun l => by
      induction l with
      | nil => simp
      | cons x xs ih' => cases hx : f x <;> simp [hx] <;> omega
    simpa [cntT, cntF] using h (List.finRange B)
  have hcnt_eq : cutCnt = cntT A * cntF C + cntF A * cntT C := by
    have hrow : ∀ r : Fin B,
        ((List.finRange B).filter fun s => A r != C s).length = if A r then cntF C else cntT C := fun r => by
      cases A r <;> simp [cntF, cntT]
    have hsum : ∀ l : List (Fin B),
        ((l.flatMap fun r => (List.finRange B).map fun s => (r, s)).filter
          fun p => A p.1 != C p.2).length =
        (l.filter A).length * cntF C + (l.filter fun r => !A r).length * cntT C := fun l => by
      induction l with
      | nil => simp
      | cons r rs ih' =>
          rw [List.flatMap_cons, List.filter_append, List.length_append, ih', List.filter_map, List.length_map]
          have hfr : ((List.finRange B).filter ((fun p : Fin B × Fin B => A p.1 != C p.2) ∘ fun s => (r, s))).length =
              if A r then cntF C else cntT C := hrow r
          rw [hfr]; cases hr : A r <;> simp [hr] <;> ring
    exact hsum (List.finRange B)
  have hA := hpart A; have hC := hpart C; rw [hcnt_eq]
  have hsq : B ^ 2 = (cntT A + cntF A) * (cntT C + cntF C) := by rw [hA, hC, Nat.pow_two]
  have hdiff : B ^ 2 = (cntT A * cntF C + cntF A * cntT C) + (cntT A * cntT C + cntF A * cntF C) := by
    rw [hsq]; ring
  refine ⟨by omega, ?_⟩
  by_cases h1 : cntT A = 0 ∧ cntT C = B
  · left; intro r s
    have hr0 : A r = false := Bool.eq_false_iff.mpr fun htrue => by
      have hp : 0 < cntT A := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange r, htrue⟩); omega
    have hs1 : C s = true := Bool.eq_true_of_not_eq_false fun hfalse => by
      have hp : 0 < cntF C :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange s, by simp [hfalse]⟩)
      omega
    simp [hr0, hs1]
  · by_cases h2 : cntT A = B ∧ cntT C = 0
    · left; intro r s
      have hr1 : A r = true := Bool.eq_true_of_not_eq_false fun hfalse => by
        have hp : 0 < cntF A :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange r, by simp [hfalse]⟩)
        omega
      have hs0 : C s = false := Bool.eq_false_iff.mpr fun htrue => by
        have hp : 0 < cntT C := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange s, htrue⟩); omega
      simp [hr1, hs0]
    · right
      suffices hpen : B ≤ cntT A * cntT C + cntF A * cntF C by omega
      have hnt : 1 ≤ cntT A * cntT C + cntF A * cntF C := by
        by_contra h0; have hz1 : cntT A * cntT C = 0 := by omega
        have hz2 : cntF A * cntF C = 0 := by omega
        rcases Nat.mul_eq_zero.mp hz1 with ha0 | hc0 <;> rcases Nat.mul_eq_zero.mp hz2 with hfa | hfc <;> omega
      have hmin : (cntT A = 0 ∧ 1 ≤ cntF C) ∨ (cntT A = B ∧ 1 ≤ cntT C) ∨
          (cntT C = 0 ∧ 1 ≤ cntF A) ∨ (cntT C = B ∧ 1 ≤ cntT A) ∨
          (1 ≤ cntT A ∧ 1 ≤ cntF A ∧ 1 ≤ cntT C ∧ 1 ≤ cntF C) := by
        by_cases ha0 : cntT A = 0
        · exact Or.inl ⟨ha0, by omega⟩
        · by_cases haB : cntT A = B
          · exact Or.inr (Or.inl ⟨haB, by omega⟩)
          · by_cases hc0 : cntT C = 0
            · exact Or.inr (Or.inr (Or.inl ⟨hc0, by omega⟩))
            · by_cases hcB : cntT C = B
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hcB, by omega⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)))
      rcases hmin with ⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨hc, ha⟩ | ⟨hc, ha⟩ | ⟨h1a, h2a, h1c, h2c⟩
      · have : cntF A = B := by omega
        calc B = B * 1 := (Nat.mul_one B).symm
          _ ≤ cntF A * cntF C := Nat.mul_le_mul (by omega) hc
          _ ≤ _ := Nat.le_add_left _ _
      · calc B = B * 1 := (Nat.mul_one B).symm
          _ ≤ cntT A * cntT C := Nat.mul_le_mul (by omega) hc
          _ ≤ _ := Nat.le_add_right _ _
      · have : cntF C = B := by omega
        calc B = 1 * B := (Nat.one_mul B).symm
          _ ≤ cntF A * cntF C := Nat.mul_le_mul ha (by omega)
          _ ≤ _ := Nat.le_add_left _ _
      · calc B = 1 * B := (Nat.one_mul B).symm
          _ ≤ cntT A * cntT C := Nat.mul_le_mul ha (by omega)
          _ ≤ _ := Nat.le_add_right _ _
      · have hprod1 : cntT C + cntF C = B := hC
        nlinarith

/-- Half cycle length `L := max (3 * φ.length) 2` for `threeSATToCubicVC`. -/
def cubicVCCycleHalf {n : Nat} (φ : GJS3SAT n) : Nat :=
  max (3 * φ.length) 2

/-- Vertex count `n * (2 * L) + 3 * φ.length` of `threeSATToCubicVC φ`. -/
def threeSATToCubicVCVerts {n : Nat} (φ : GJS3SAT n) : Nat :=
  n * (2 * cubicVCCycleHalf φ) + 3 * φ.length

/-- Vertex-cover threshold `n * L + 2 * φ.length` for `3-SAT → VC(Δ ≤ 3)`. -/
def threeSATToCubicVCTarget {n : Nat} (φ : GJS3SAT n) : Nat :=
  n * cubicVCCycleHalf φ + 2 * φ.length

/-- Independent-set threshold `n * L + φ.length` for `3-SAT → IS(Δ ≤ 3)`. -/
def threeSATToCubicISTarget {n : Nat} (φ : GJS3SAT n) : Nat :=
  n * cubicVCCycleHalf φ + φ.length

/-- Selects the `s`-th literal (`s ∈ Fin 3`) from a `GJS3Clause n`. -/
def gjs3LitAt {n : Nat} (c : GJS3Clause n) (s : Fin 3) : GJS2Lit n :=
  match s with | 0 => c.1 | 1 => c.2.1 | 2 => c.2.2

/-- Cycle vertex `(i, r)` inside `threeSATToCubicVC φ`. -/
def cubicCycV {n : Nat} (φ : GJS3SAT n) (i : Fin n) (r : Nat)
    (hr : r < 2 * cubicVCCycleHalf φ) : Fin (threeSATToCubicVCVerts φ) :=
  ⟨i.val * (2 * cubicVCCycleHalf φ) + r, by
    have hmul : (i.val + 1) * (2 * cubicVCCycleHalf φ) ≤ n * (2 * cubicVCCycleHalf φ) :=
      Nat.mul_le_mul_right _ i.isLt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    unfold threeSATToCubicVCVerts; omega⟩

/-- Port cycle vertex attached to literal `(j, s)` in `threeSATToCubicVC φ`. -/
def cubicLitPort {n : Nat} (φ : GJS3SAT n) (j : Fin φ.length) (s : Fin 3) :
    Fin (threeSATToCubicVCVerts φ) :=
  let ℓ := gjs3LitAt φ[j.val] s
  cubicCycV φ ℓ.var (2 * (3 * j.val + s.val) + if ℓ.neg then 1 else 0) (by
    have hj := j.isLt; have hs := s.isLt
    have hL : 3 * φ.length ≤ cubicVCCycleHalf φ := le_max_left _ _
    have h3 : 3 * j.val + s.val < 3 * φ.length := by omega
    cases ℓ.neg <;> simp <;> omega)

/-- Clause-triangle vertex `(j, s)` inside `threeSATToCubicVC φ`. -/
def cubicTriVert {n : Nat} (φ : GJS3SAT n) (j : Fin φ.length) (s : Fin 3) :
    Fin (threeSATToCubicVCVerts φ) :=
  ⟨n * (2 * cubicVCCycleHalf φ) + 3 * j.val + s.val, by
    have := j.isLt; have := s.isLt; unfold threeSATToCubicVCVerts; omega⟩

/-- Edge list of `threeSATToCubicVC φ`: `2L`-cycles for variables plus `K₃` clause triangles and
port attachments. -/
def cubicVCEdges {n : Nat} (φ : GJS3SAT n) :
    List (Fin (threeSATToCubicVCVerts φ) × Fin (threeSATToCubicVCVerts φ)) :=
  let L := cubicVCCycleHalf φ
  let cycEdges := (List.finRange n).flatMap fun i =>
    (List.finRange (2 * L)).map fun r =>
      let r1 := if r.val + 1 < 2 * L then r.val + 1 else 0
      (cubicCycV φ i r.val r.isLt, cubicCycV φ i r1 (by dsimp only [r1]; split_ifs <;> have := r.isLt <;> omega))
  let clsEdges := (List.finRange φ.length).flatMap fun j =>
    let w0 := cubicTriVert φ j 0; let w1 := cubicTriVert φ j 1; let w2 := cubicTriVert φ j 2
    [(w0, w1), (w0, w2), (w1, w2),
     (cubicLitPort φ j 0, w0), (cubicLitPort φ j 1, w1), (cubicLitPort φ j 2, w2)]
  cycEdges ++ clsEdges

/-- **GJS `3-SAT → Cubic (Δ ≤ 3) Vertex Cover / Independent Set` Graph (`threeSATToCubicVC`):**
replaces each variable by a `(2 * max (3m) 2)`-cycle and each `3`-clause by a triangle `K₃`. -/
def threeSATToCubicVC {n : Nat} (φ : GJS3SAT n) : GJSGraph (threeSATToCubicVCVerts φ) :=
  graphFromEdges (threeSATToCubicVCVerts φ) ((cubicVCEdges φ).map fun p => (p.1.val, p.2.val))

private def cubicAdjCand {n : Nat} (φ : GJS3SAT n) (w : Fin (threeSATToCubicVCVerts φ)) :
    List (Fin (threeSATToCubicVCVerts φ)) :=
  let L := cubicVCCycleHalf φ; let base := n * (2 * L)
  if hw : w.val < base then
    have hL2 : 2 ≤ L := le_max_right _ _
    let i := w.val / (2 * L); let r := w.val % (2 * L)
    let rPrev := if r = 0 then 2 * L - 1 else r - 1
    let rNext := if r + 1 < 2 * L then r + 1 else 0
    have h2L : 0 < 2 * L := by omega
    have hr : r < 2 * L := Nat.mod_lt _ h2L
    let iF : Fin n := ⟨i, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hw)⟩
    let cycNbrs := [
      cubicCycV φ iF rPrev (by dsimp only [rPrev]; split_ifs <;> omega),
      cubicCycV φ iF rNext (by dsimp only [rNext]; split_ifs <;> omega)]
    let slot := r / 2; let j := slot / 3; let s := slot % 3
    let att :=
      if hj : j < φ.length then
        let ℓ := gjs3LitAt φ[j] ⟨s, by omega⟩
        if ℓ.var.val = i ∧ (if ℓ.neg then 1 else 0) = r % 2 then
          [cubicTriVert φ ⟨j, hj⟩ ⟨s, by omega⟩]
        else []
      else []
    cycNbrs ++ att
  else
    let off := w.val - base; let j := off / 3; let s := off % 3
    if hj : j < φ.length then
      let jF : Fin φ.length := ⟨j, hj⟩
      let triNbrs :=
        if s = 0 then [cubicTriVert φ jF 1, cubicTriVert φ jF 2]
        else if s = 1 then [cubicTriVert φ jF 0, cubicTriVert φ jF 2]
        else [cubicTriVert φ jF 0, cubicTriVert φ jF 1]
      cubicLitPort φ jF ⟨s, by omega⟩ :: triNbrs
    else []

/-- **Cubic Degree-`3` Bound (`threeSATToCubicVC_maxDeg`):** every vertex of
`threeSATToCubicVC φ` has degree at most `3` (`DegAtMost3`). -/
theorem threeSATToCubicVC_maxDeg {n : Nat} (φ : GJS3SAT n) : DegAtMost3 (threeSATToCubicVC φ) := by
  intro w
  have hlen : (cubicAdjCand φ w).length ≤ 3 := by
    unfold cubicAdjCand; dsimp only; split_ifs <;> simp <;> split_ifs <;> simp
  refine Nat.le_trans (List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _) fun z hz => ?_) hlen
  obtain ⟨_, p, hp, hdir⟩ := (graphFromEdges_adj_true _ w z).mp ((mem_nbrs_iff _ w z).mp hz)
  rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
  have hedge : (e.1 = w ∧ e.2 = z) ∨ (e.1 = z ∧ e.2 = w) :=
    hdir.elim (fun h => Or.inl ⟨Fin.ext h.1, Fin.ext h.2⟩) (fun h => Or.inr ⟨Fin.ext h.1, Fin.ext h.2⟩)
  unfold cubicVCEdges at he
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at he
  have hL2 : 2 ≤ cubicVCCycleHalf φ := le_max_right _ _
  have h2L : 0 < 2 * cubicVCCycleHalf φ := by omega
  have hcyc_dec : ∀ (i : Fin n) (r : Nat) (hr : r < 2 * cubicVCCycleHalf φ),
      (cubicCycV φ i r hr).val < n * (2 * cubicVCCycleHalf φ) ∧
      (cubicCycV φ i r hr).val / (2 * cubicVCCycleHalf φ) = i.val ∧
      (cubicCycV φ i r hr).val % (2 * cubicVCCycleHalf φ) = r := fun i r hr => by
    have hval : (cubicCycV φ i r hr).val = i.val * (2 * cubicVCCycleHalf φ) + r := rfl
    rw [hval]
    have hmul : (i.val + 1) * (2 * cubicVCCycleHalf φ) ≤ n * (2 * cubicVCCycleHalf φ) :=
      Nat.mul_le_mul_right _ i.isLt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.mul_comm i.val _, Nat.mul_add_div h2L, Nat.div_eq_of_lt hr, Nat.add_zero]
    · rw [Nat.mul_comm i.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rcases he with ⟨i, r, rfl⟩ | ⟨j, hj⟩
  · have hcyc_nbr : ∀ (i₀ : Fin n) (r₀ r' : Nat) (hr₀ : r₀ < 2 * cubicVCCycleHalf φ)
        (hr' : r' < 2 * cubicVCCycleHalf φ),
        r' = (if r₀ = 0 then 2 * cubicVCCycleHalf φ - 1 else r₀ - 1) ∨
        r' = (if r₀ + 1 < 2 * cubicVCCycleHalf φ then r₀ + 1 else 0) →
        cubicCycV φ i₀ r' hr' ∈ cubicAdjCand φ (cubicCycV φ i₀ r₀ hr₀) := by
      intro i₀ r₀ r' hr₀ hr' hrel
      have hd := hcyc_dec i₀ r₀ hr₀
      unfold cubicAdjCand; dsimp only; simp only [hd.1, ↓reduceDIte, List.mem_append]; left
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hrel with hrp | hrn
      · left; simp only [hd.2.1, hd.2.2, hrp]
      · right; simp only [hd.2.1, hd.2.2, hrn]
    set r1 := if r.val + 1 < 2 * cubicVCCycleHalf φ then r.val + 1 else 0
    have hr1 : r1 < 2 * cubicVCCycleHalf φ := by dsimp only [r1]; split_ifs <;> have := r.isLt <;> omega
    rcases hedge with ⟨hw, hz⟩ | ⟨hz, hw⟩
    · rw [← hw, ← hz]; exact hcyc_nbr i r.val r1 r.isLt hr1 (Or.inr rfl)
    · rw [← hw, ← hz]; refine hcyc_nbr i r1 r.val hr1 r.isLt (Or.inl ?_)
      dsimp only [r1]
      by_cases hrn : r.val + 1 < 2 * cubicVCCycleHalf φ
      · simp only [hrn, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_tsub_cancel_right]
      · simp only [hrn, ↓reduceIte]; have := r.isLt; omega
  · have htri_ge : ∀ (j : Fin φ.length) (s : Fin 3),
        ¬((cubicTriVert φ j s).val < n * (2 * cubicVCCycleHalf φ)) := fun j s => by
      unfold cubicTriVert
      change ¬(n * (2 * cubicVCCycleHalf φ) + 3 * j.val + s.val < n * (2 * cubicVCCycleHalf φ))
      omega
    have htri_dec : ∀ (j : Fin φ.length) (s : Fin 3),
        ((cubicTriVert φ j s).val - n * (2 * cubicVCCycleHalf φ)) / 3 = j.val ∧
        ((cubicTriVert φ j s).val - n * (2 * cubicVCCycleHalf φ)) % 3 = s.val := fun j s => by
      unfold cubicTriVert
      have hsub : n * (2 * cubicVCCycleHalf φ) + 3 * j.val + s.val - n * (2 * cubicVCCycleHalf φ) =
          3 * j.val + s.val := by omega
      rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt s.isLt, Nat.add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
      exact ⟨rfl, rfl⟩
    have hport_dec : ∀ (j : Fin φ.length) (s : Fin 3),
        let w := cubicLitPort φ j s; let ℓ := gjs3LitAt φ[j.val] s
        w.val < n * (2 * cubicVCCycleHalf φ) ∧ w.val / (2 * cubicVCCycleHalf φ) = ℓ.var.val ∧
        w.val % (2 * cubicVCCycleHalf φ) / 2 / 3 = j.val ∧
        w.val % (2 * cubicVCCycleHalf φ) / 2 % 3 = s.val ∧
        w.val % (2 * cubicVCCycleHalf φ) % 2 = if ℓ.neg then 1 else 0 := fun j s => by
      let ℓ := gjs3LitAt φ[j.val] s
      have hL : 3 * φ.length ≤ cubicVCCycleHalf φ := le_max_left _ _
      have hj_lt := j.isLt; have hs_lt := s.isLt
      have h3 : 3 * j.val + s.val < 3 * φ.length := by omega
      have hr : 2 * (3 * j.val + s.val) + (if ℓ.neg then 1 else 0) < 2 * cubicVCCycleHalf φ := by
        cases ℓ.neg <;> simp <;> omega
      have hd := hcyc_dec ℓ.var _ hr
      have hc : cubicLitPort φ j s = cubicCycV φ ℓ.var _ hr := rfl
      rw [hc]; refine ⟨hd.1, hd.2.1, ?_, ?_, ?_⟩
      · have hb : (if ℓ.neg then 1 else 0) < 2 := by cases ℓ.neg <;> simp
        rw [hd.2.2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero,
            Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs_lt, Nat.add_zero]
      · have hb : (if ℓ.neg then 1 else 0) < 2 := by cases ℓ.neg <;> simp
        rw [hd.2.2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hs_lt]
      · have hb : (if ℓ.neg then 1 else 0) < 2 := by cases ℓ.neg <;> simp
        rw [hd.2.2, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    have htri_edge : ∀ (j : Fin φ.length) (a b : Fin 3), a ≠ b →
        cubicTriVert φ j b ∈ cubicAdjCand φ (cubicTriVert φ j a) := fun j a b hab => by
      have hg := htri_ge j a; have hd := htri_dec j a
      unfold cubicAdjCand; simp only [hg, ↓reduceDIte, hd.1, hd.2, j.isLt]
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | simp
    have hpt_rev : ∀ (j : Fin φ.length) (s : Fin 3),
        cubicLitPort φ j s ∈ cubicAdjCand φ (cubicTriVert φ j s) := fun j s => by
      have hg := htri_ge j s; have hd := htri_dec j s
      unfold cubicAdjCand; simp only [hg, ↓reduceDIte, hd.1, hd.2, j.isLt, Fin.eta]
      simp only [List.mem_cons, true_or]
    have hpt_fwd : ∀ (j : Fin φ.length) (s : Fin 3),
        cubicTriVert φ j s ∈ cubicAdjCand φ (cubicLitPort φ j s) := fun j s => by
      have hp := hport_dec j s
      unfold cubicAdjCand
      simp only [hp.1, ↓reduceDIte, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, j.isLt, Fin.eta]
      simp only [List.mem_append]; right; simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact htri_edge j 0 1 (by decide)
    · exact htri_edge j 1 0 (by decide)
    · exact htri_edge j 0 2 (by decide)
    · exact htri_edge j 2 0 (by decide)
    · exact htri_edge j 1 2 (by decide)
    · exact htri_edge j 2 1 (by decide)
    · exact hpt_fwd j 0
    · exact hpt_rev j 0
    · exact hpt_fwd j 1
    · exact hpt_rev j 1
    · exact hpt_fwd j 2
    · exact hpt_rev j 2

end PNP.GJS76CrossoverAndDegreeGadgetCore
