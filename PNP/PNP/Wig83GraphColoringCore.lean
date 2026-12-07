/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Sqrt

/-!
# Graph Coloring Core for Wigderson (1983)

Foundational definitions and computable algorithms for Avi Wigderson's approximate graph coloring
framework (*J. ACM* 30(4):729–735, 1983, doi:10.1145/2157.2158; *STOC '82*, pp. 325–329,
doi:10.1145/800070.802207):

1. **Proper Colorings, Induced Subgraphs, & Subgraph Compression (`Section 1`):**
   - `IsProperColoring G c f`, `IsProperColoringOn G S c f`, `IsKColorable G k`, and
     `IsKColorableOn G S k` over Mathlib's `SimpleGraph (Fin n)` with decidable adjacency.
   - Disjoint-palette coloring composition (`combineColorings`, `isProperColoringOn_combine`).
   - Induced subgraphs (`inducedSubgraph G S`) and canonical order-preserving compression
     `compressSubgraph G S : SimpleGraph (Fin S.card)` with exact colorability equivalence
     (`isKColorable_compressSubgraph_iff`).

2. **Neighborhoods, Degrees, & Hereditary Chromatic-Number Reduction (`Section 2`):**
   - Open neighborhoods (`nbhd`, `nbhdOn`), vertex degrees (`deg`, `degOn`), and maximum degrees
     (`maxDeg`, `maxDegOn`).
   - `nbhd_isKMinusOneColorable` and `nbhdOn_isKMinusOneColorable`: if `G` is `k`-colorable
     (`k ≥ 2`) and `v` is a vertex, the open neighborhood `N(v)` induces a `(k - 1)`-colorable
     subgraph, because no neighbor of `v` can share `v`'s color.

3. **Computable Greedy Graph Coloring (`Section 3`):**
   - `greedyColor G` assigns each vertex in canonical index order the smallest natural-number
     color unused by its earlier neighbors (`firstFree`).
   - `greedyColor_uses_le_maxDeg_add_one`: unconditionally produces a proper coloring using at
     most `Δ(G) + 1` colors (`0` colors when `n = 0`) in `≤ n^2` elementary adjacency inspections.

4. **Computable Bipartite BFS `2`-Coloring & Odd-Cycle Certificates (`Section 4`):**
   - `bipartiteTwoColor G` runs component-by-component frontier BFS, storing root-to-vertex walks,
     and returns either a proper `2`-coloring or an explicit simple odd cycle (`IsOddCycle G C`,
     obtained from any odd closed walk by computable cycle shortening `shortenToOddCycle`).
   - `bipartiteTwoColor_correct` and `bipartiteTwoColor_iff`: exact decision procedure for
     `2`-colorability with `O(n^2)` elementary adjacency inspections.
-/

set_option autoImplicit false

namespace PNP.Wig83

/-! ## Section 1: Proper Colorings, Induced Subgraphs, & Subgraph Compression -/

/-- A map `f : Fin n → Nat` is a proper `c`-coloring of `G` when every vertex receives a color
strictly below `c` and adjacent vertices receive distinct colors. -/
def IsProperColoring {n : Nat} (G : SimpleGraph (Fin n)) (c : Nat) (f : Fin n → Nat) : Prop :=
  (∀ u : Fin n, f u < c) ∧ (∀ u v : Fin n, G.Adj u v → f u ≠ f v)

/-- A map `f : Fin n → Nat` is a proper `c`-coloring on a vertex subset `S : Finset (Fin n)`. -/
def IsProperColoringOn {n : Nat} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (c : Nat)
    (f : Fin n → Nat) : Prop :=
  (∀ u ∈ S, f u < c) ∧ (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v)

/-- A finite graph `G` is `k`-colorable when it admits a proper `k`-coloring. -/
def IsKColorable {n : Nat} (G : SimpleGraph (Fin n)) (k : Nat) : Prop :=
  ∃ f : Fin n → Nat, IsProperColoring G k f

/-- A vertex subset `S` of `G` is `k`-colorable when `G` admits a proper `k`-coloring on `S`. -/
def IsKColorableOn {n : Nat} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k : Nat) : Prop :=
  ∃ f : Fin n → Nat, IsProperColoringOn G S k f

/-- Monotonicity of `IsProperColoring` in the palette size `c`. -/
theorem isProperColoring_mono {n c₁ c₂ : Nat} {G : SimpleGraph (Fin n)} {f : Fin n → Nat}
    (hc : c₁ ≤ c₂) (hf : IsProperColoring G c₁ f) : IsProperColoring G c₂ f :=
  ⟨fun u => Nat.lt_of_lt_of_le (hf.1 u) hc, hf.2⟩

/-- Monotonicity of `IsProperColoringOn` in the palette size `c`. -/
theorem isProperColoringOn_mono {n c₁ c₂ : Nat} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {f : Fin n → Nat} (hc : c₁ ≤ c₂) (hf : IsProperColoringOn G S c₁ f) :
    IsProperColoringOn G S c₂ f :=
  ⟨fun u hu => Nat.lt_of_lt_of_le (hf.1 u hu) hc, hf.2⟩

/-- Restriction of `IsProperColoringOn` to a subset. -/
theorem isProperColoringOn_subset {n c : Nat} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    {f : Fin n → Nat} (hsub : S ⊆ T) (hf : IsProperColoringOn G T c f) :
    IsProperColoringOn G S c f :=
  ⟨fun u hu => hf.1 u (hsub hu), fun u hu v hv hadj => hf.2 u (hsub hu) v (hsub hv) hadj⟩

/-- Equivalence between `IsProperColoringOn G Finset.univ c f` and `IsProperColoring G c f`. -/
theorem isProperColoringOn_univ_iff {n c : Nat} {G : SimpleGraph (Fin n)} {f : Fin n → Nat} :
    IsProperColoringOn G Finset.univ c f ↔ IsProperColoring G c f := by
  constructor
  · intro h
    exact ⟨fun u => h.1 u (Finset.mem_univ u),
      fun u v hadj => h.2 u (Finset.mem_univ u) v (Finset.mem_univ v) hadj⟩
  · intro h
    exact ⟨fun u _ => h.1 u, fun u _ v _ hadj => h.2 u v hadj⟩

/-- Equivalence between `IsKColorableOn G Finset.univ k` and `IsKColorable G k`. -/
theorem isKColorableOn_univ_iff {n k : Nat} {G : SimpleGraph (Fin n)} :
    IsKColorableOn G Finset.univ k ↔ IsKColorable G k := by
  constructor
  · rintro ⟨f, hf⟩; exact ⟨f, isProperColoringOn_univ_iff.mp hf⟩
  · rintro ⟨f, hf⟩; exact ⟨f, isProperColoringOn_univ_iff.mpr hf⟩

/-- Monotonicity of `IsKColorable` in `k`. -/
theorem isKColorable_mono {n k₁ k₂ : Nat} {G : SimpleGraph (Fin n)}
    (hk : k₁ ≤ k₂) (h : IsKColorable G k₁) : IsKColorable G k₂ := by
  rcases h with ⟨f, hf⟩
  exact ⟨f, isProperColoring_mono hk hf⟩

/-- Restriction of `IsKColorableOn` to a subset. -/
theorem isKColorableOn_subset {n k : Nat} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (hsub : S ⊆ T) (h : IsKColorableOn G T k) : IsKColorableOn G S k := by
  rcases h with ⟨f, hf⟩
  exact ⟨f, isProperColoringOn_subset hsub hf⟩

/-- Every `k`-colorable graph is `k`-colorable on every vertex subset `S`. -/
theorem isKColorableOn_of_isKColorable {n k : Nat} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (h : IsKColorable G k) : IsKColorableOn G S k :=
  isKColorableOn_subset (Finset.subset_univ S) (isKColorableOn_univ_iff.mpr h)

/-- Combine a coloring `f₁` on `S₁` (using colors `< offset`) with a coloring `f₂` on `S₂`
shifted up by `offset`. Vertices in `S₁` keep `f₁`; vertices outside `S₁` receive `offset + f₂`. -/
def combineColorings {n : Nat} (S₁ : Finset (Fin n)) (offset : Nat)
    (f₁ f₂ : Fin n → Nat) (u : Fin n) : Nat :=
  if u ∈ S₁ then f₁ u else offset + f₂ u

/-- Disjoint-palette composition lemma: combining a proper `c₁`-coloring on `S₁` with a shifted
proper `c₂`-coloring on `S₂` (with `c₁ ≤ offset`) yields a proper `(offset + c₂)`-coloring on
`S₁ ∪ S₂`, regardless of edges crossing between `S₁` and `S₂ \ S₁`. -/
theorem isProperColoringOn_combine {n c₁ c₂ offset : Nat} {G : SimpleGraph (Fin n)}
    {S₁ S₂ : Finset (Fin n)} {f₁ f₂ : Fin n → Nat}
    (hoff : c₁ ≤ offset)
    (hf₁ : IsProperColoringOn G S₁ c₁ f₁)
    (hf₂ : IsProperColoringOn G S₂ c₂ f₂) :
    IsProperColoringOn G (S₁ ∪ S₂) (offset + c₂) (combineColorings S₁ offset f₁ f₂) := by
  constructor
  · intro u hu
    simp only [combineColorings]
    split_ifs with hu1
    · have h1 := hf₁.1 u hu1
      omega
    · have hu2 : u ∈ S₂ := (Finset.mem_union.mp hu).resolve_left hu1
      have h2 := hf₂.1 u hu2
      omega
  · intro u hu v hv hadj
    simp only [combineColorings]
    by_cases hu1 : u ∈ S₁ <;> by_cases hv1 : v ∈ S₁
    · simp only [hu1, hv1, ↓reduceIte]
      exact hf₁.2 u hu1 v hv1 hadj
    · simp only [hu1, hv1, ↓reduceIte]
      have h1 := hf₁.1 u hu1
      omega
    · simp only [hu1, hv1, ↓reduceIte]
      have h1 := hf₁.1 v hv1
      omega
    · simp only [hu1, hv1, ↓reduceIte]
      have hu2 : u ∈ S₂ := (Finset.mem_union.mp hu).resolve_left hu1
      have hv2 : v ∈ S₂ := (Finset.mem_union.mp hv).resolve_left hv1
      have hne := hf₂.2 u hu2 v hv2 hadj
      omega

/-- The induced subgraph of `G` on `S : Finset (Fin n)`, keeping only edges with both endpoints
in `S` (vertices outside `S` become isolated). -/
def inducedSubgraph {n : Nat} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := u ∈ S ∧ v ∈ S ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ => ⟨hv, hu, G.symm.symm _ _ hadj⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ => G.loopless.irrefl _ hadj⟩

/-- Decidable adjacency for `inducedSubgraph G S`. -/
instance instDecidableRelInducedSubgraph {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) : DecidableRel (inducedSubgraph G S).Adj :=
  fun u v => by
    dsimp [inducedSubgraph]
    infer_instance

/-- Canonical duplicate-free enumeration of a vertex subset `S : Finset (Fin n)`. -/
def subsetEnum {n : Nat} (S : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (v ∈ S))

/-- `subsetEnum S` has no duplicate vertices. -/
theorem nodup_subsetEnum {n : Nat} (S : Finset (Fin n)) : (subsetEnum S).Nodup :=
  (List.nodup_finRange n).filter _

/-- Membership characterization for `subsetEnum S`. -/
@[simp] theorem mem_subsetEnum_iff {n : Nat} (S : Finset (Fin n)) (v : Fin n) :
    v ∈ subsetEnum S ↔ v ∈ S := by
  simp [subsetEnum, List.mem_filter, List.mem_finRange]

/-- The length of `subsetEnum S` equals `S.card`. -/
theorem subsetEnum_length {n : Nat} (S : Finset (Fin n)) : (subsetEnum S).length = S.card := by
  have hto : (subsetEnum S).toFinset = S := by
    ext v
    rw [List.mem_toFinset, mem_subsetEnum_iff]
  have hcard := List.toFinset_card_of_nodup (nodup_subsetEnum S)
  rw [hto] at hcard
  exact hcard.symm

/-- Map a compressed vertex index `i : Fin S.card` back to its vertex in `S`. -/
def decodeVertex {n : Nat} (S : Finset (Fin n)) (i : Fin S.card) : Fin n :=
  (subsetEnum S)[i.val]'(by rw [subsetEnum_length]; exact i.isLt)

/-- Every decoded vertex belongs to `S`. -/
theorem decodeVertex_mem {n : Nat} (S : Finset (Fin n)) (i : Fin S.card) :
    decodeVertex S i ∈ S :=
  (mem_subsetEnum_iff S _).mp (List.getElem_mem _)

/-- `decodeVertex S` is injective. -/
theorem decodeVertex_injective {n : Nat} (S : Finset (Fin n)) :
    Function.Injective (decodeVertex S) := by
  intro i j hij
  have hget : (subsetEnum S)[i.val]'(by rw [subsetEnum_length]; exact i.isLt) =
      (subsetEnum S)[j.val]'(by rw [subsetEnum_length]; exact j.isLt) := hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_subsetEnum S)).mp hget)

/-- Computable inverse of `decodeVertex S`, returning `some i` when `v ∈ S` and `none`
otherwise. -/
def encodeVertex {n : Nat} (S : Finset (Fin n)) (v : Fin n) : Option (Fin S.card) :=
  (List.finRange S.card).find? (fun i => decide (decodeVertex S i = v))

/-- `encodeVertex S (decodeVertex S i) = some i`. -/
theorem encodeVertex_decodeVertex {n : Nat} (S : Finset (Fin n)) (i : Fin S.card) :
    encodeVertex S (decodeVertex S i) = some i := by
  unfold encodeVertex
  cases hfind : (List.finRange S.card).find? (fun j => decide (decodeVertex S j = decodeVertex S i)) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
    simp at hnone
  | some j =>
    have hpred := List.find?_some hfind
    simp only [decide_eq_true_eq] at hpred
    exact congrArg some (decodeVertex_injective S hpred)

/-- If `v ∈ S`, then `encodeVertex S v = some i` for a unique `i` with `decodeVertex S i = v`. -/
theorem encodeVertex_of_mem {n : Nat} (S : Finset (Fin n)) {v : Fin n} (hv : v ∈ S) :
    ∃ i : Fin S.card, encodeVertex S v = some i ∧ decodeVertex S i = v := by
  have hmem : v ∈ subsetEnum S := (mem_subsetEnum_iff S v).mpr hv
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  let i : Fin S.card := ⟨k, by rwa [← subsetEnum_length S]⟩
  have hdec : decodeVertex S i = v := hget
  refine ⟨i, ?_, hdec⟩
  rw [← hdec]
  exact encodeVertex_decodeVertex S i

/-- If `encodeVertex S v = some i`, then `decodeVertex S i = v` and `v ∈ S`. -/
theorem decodeVertex_of_encodeVertex {n : Nat} (S : Finset (Fin n)) {v : Fin n}
    {i : Fin S.card} (h : encodeVertex S v = some i) : decodeVertex S i = v ∧ v ∈ S := by
  unfold encodeVertex at h
  have hpred := List.find?_some h
  simp only [decide_eq_true_eq] at hpred
  exact ⟨hpred, hpred ▸ decodeVertex_mem S i⟩

/-- Induced subgraph of `G` compressed onto `Fin S.card` via `decodeVertex S`. -/
def compressSubgraph {n : Nat} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (Fin S.card) where
  Adj i j := G.Adj (decodeVertex S i) (decodeVertex S j)
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

/-- Decidable adjacency for `compressSubgraph G S`. -/
instance instDecidableRelCompressSubgraph {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) : DecidableRel (compressSubgraph G S).Adj :=
  fun i j => by
    dsimp [compressSubgraph]
    infer_instance

/-- Lift a coloring `g : Fin S.card → Nat` of `compressSubgraph G S` back to `Fin n`. -/
def liftColoring {n : Nat} (S : Finset (Fin n)) (g : Fin S.card → Nat) (v : Fin n) : Nat :=
  match encodeVertex S v with
  | some i => g i
  | none => 0

/-- Lifting a proper `c`-coloring of `compressSubgraph G S` produces a proper `c`-coloring on
`S`. -/
theorem isProperColoring_compress_lift {n c : Nat} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} {g : Fin S.card → Nat}
    (hg : IsProperColoring (compressSubgraph G S) c g) :
    IsProperColoringOn G S c (liftColoring S g) := by
  constructor
  · intro u hu
    obtain ⟨i, hiu, _⟩ := encodeVertex_of_mem S hu
    simp only [liftColoring, hiu]
    exact hg.1 i
  · intro u hu v hv hadj
    obtain ⟨i, hiu, hdi⟩ := encodeVertex_of_mem S hu
    obtain ⟨j, hjv, hdj⟩ := encodeVertex_of_mem S hv
    simp only [liftColoring, hiu, hjv]
    apply hg.2 i j
    show G.Adj (decodeVertex S i) (decodeVertex S j)
    rw [hdi, hdj]
    exact hadj

/-- Exact `k`-colorability equivalence between `compressSubgraph G S` and `IsKColorableOn G S k`. -/
theorem isKColorable_compressSubgraph_iff {n k : Nat} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} :
    IsKColorable (compressSubgraph G S) k ↔ IsKColorableOn G S k := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨liftColoring S g, isProperColoring_compress_lift hg⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun i => f (decodeVertex S i), ?_, ?_⟩
    · intro i
      exact hf.1 (decodeVertex S i) (decodeVertex_mem S i)
    · intro i j hadj
      exact hf.2 (decodeVertex S i) (decodeVertex_mem S i)
        (decodeVertex S j) (decodeVertex_mem S j) hadj

/-! ## Section 2: Open Neighborhoods, Degrees, & Hereditary Chromatic-Number Reduction -/

/-- Open neighborhood of `v` in `G`. -/
def nbhd {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => G.Adj v u)

/-- Open neighborhood of `v` restricted to an active vertex subset `S`. -/
def nbhdOn {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  S.filter (fun u => G.Adj v u)

/-- Membership characterization for `nbhd G v`. -/
@[simp] theorem mem_nbhd_iff {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v u : Fin n) : u ∈ nbhd G v ↔ G.Adj v u := by
  simp [nbhd]

/-- Membership characterization for `nbhdOn G S v`. -/
@[simp] theorem mem_nbhdOn_iff {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (v u : Fin n) : u ∈ nbhdOn G S v ↔ u ∈ S ∧ G.Adj v u := by
  simp [nbhdOn]

/-- `nbhdOn G S v` is a subset of `S`. -/
theorem nbhdOn_subset {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (v : Fin n) : nbhdOn G S v ⊆ S :=
  Finset.filter_subset _ S

/-- No vertex belongs to its own open neighborhood. -/
theorem self_not_mem_nbhd {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : v ∉ nbhd G v := by
  simp

/-- No vertex belongs to its own restricted open neighborhood. -/
theorem self_not_mem_nbhdOn {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (v : Fin n) : v ∉ nbhdOn G S v := by
  simp

/-- Degree of vertex `v` in `G`. -/
def deg {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : Nat :=
  (nbhd G v).card

/-- Degree of vertex `v` inside the induced subgraph on `S`. -/
def degOn {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (v : Fin n) : Nat :=
  (nbhdOn G S v).card

/-- Maximum degree `Δ(G)` of `G` (`0` when `n = 0`). -/
def maxDeg {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Nat :=
  (List.finRange n).foldl (fun acc v => max acc (deg G v)) 0

/-- Maximum degree of `G` restricted to `S` (`0` when `S = ∅`). -/
def maxDegOn {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : Nat :=
  (subsetEnum S).foldl (fun acc v => max acc (degOn G S v)) 0

private theorem foldl_max_ge_init {α : Type*} (f : α → Nat) (l : List α) (init : Nat) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl init
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_ge_mem {α : Type*} (f : α → Nat) (l : List α) (init : Nat)
    {x : α} (hx : x ∈ l) : f x ≤ l.foldl (fun acc y => max acc (f y)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init f t _)
    · exact ih _ ht

private theorem foldl_max_le_of_all {α : Type*} (f : α → Nat) (l : List α) (init B : Nat)
    (hinit : init ≤ B) (hall : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun acc y => max acc (f y)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.max_le.mpr ⟨hinit, hall a List.mem_cons_self⟩
    · intro x hx
      exact hall x (List.mem_cons_of_mem a hx)

/-- Every vertex degree is bounded above by `maxDeg G`. -/
theorem deg_le_maxDeg {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    deg G v ≤ maxDeg G :=
  foldl_max_ge_mem (deg G) (List.finRange n) 0 (List.mem_finRange v)

/-- If every vertex has degree `≤ B`, then `maxDeg G ≤ B`. -/
theorem maxDeg_le_of_all {n B : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : ∀ v : Fin n, deg G v ≤ B) : maxDeg G ≤ B :=
  foldl_max_le_of_all (deg G) (List.finRange n) 0 B (Nat.zero_le B) (fun v _ => h v)

/-- Every vertex degree in `G` is strictly less than `n` when `n > 0`. -/
theorem deg_lt_n {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    deg G v < n := by
  have hsub : nbhd G v ⊆ Finset.univ.erase v := by
    intro u hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
    intro heq
    rw [heq] at hu
    exact self_not_mem_nbhd G v hu
  have hcard : (nbhd G v).card ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcard
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
  dsimp [deg]
  omega

/-- For any `n ≥ 1`, `maxDeg G + 1 ≤ n`. -/
theorem maxDeg_add_one_le {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) : maxDeg G + 1 ≤ n := by
  have hle : maxDeg G ≤ n - 1 :=
    maxDeg_le_of_all G (fun v => Nat.le_sub_one_of_lt (deg_lt_n G v))
  omega

/-- Degree in `compressSubgraph G S` equals `degOn G S` at the decoded vertex. -/
theorem deg_compressSubgraph_eq {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (i : Fin S.card) :
    deg (compressSubgraph G S) i = degOn G S (decodeVertex S i) := by
  dsimp [deg, degOn]
  have himg : (nbhd (compressSubgraph G S) i).image (decodeVertex S) =
      nbhdOn G S (decodeVertex S i) := by
    ext u
    simp only [Finset.mem_image, mem_nbhd_iff, mem_nbhdOn_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨decodeVertex_mem S j, hj⟩
    · rintro ⟨hu, hadj⟩
      obtain ⟨j, _, hdj⟩ := encodeVertex_of_mem S hu
      refine ⟨j, ?_, hdj⟩
      show G.Adj (decodeVertex S i) (decodeVertex S j)
      rw [hdj]
      exact hadj
  rw [← himg, Finset.card_image_of_injective _ (decodeVertex_injective S)]

/-- If every vertex in `S` has `degOn G S v ≤ B`, then `maxDeg (compressSubgraph G S) ≤ B`. -/
theorem maxDeg_compressSubgraph_le {n B : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (h : ∀ v ∈ S, degOn G S v ≤ B) :
    maxDeg (compressSubgraph G S) ≤ B := by
  apply maxDeg_le_of_all
  intro i
  rw [deg_compressSubgraph_eq]
  exact h (decodeVertex S i) (decodeVertex_mem S i)

/-- **Hereditary Chromatic-Number Reduction Lemma on a Subset (`nbhdOn_isKMinusOneColorable`):**
if `S` is `k`-colorable (`k ≥ 1`) and `v ∈ S`, then the open neighborhood `nbhdOn G S v` is
`(k - 1)`-colorable (because every neighbor of `v` avoids color `f v`, leaving `k - 1` colors). -/
theorem nbhdOn_isKMinusOneColorable {n k : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S) (hcol : IsKColorableOn G S k) :
    IsKColorableOn G (nbhdOn G S v) (k - 1) := by
  rcases hcol with ⟨f, hf_lt, hf_adj⟩
  let c₀ := f v
  have hc₀ : c₀ < k := hf_lt v hv
  let g : Fin n → Nat := fun u => if f u < c₀ then f u else f u - 1
  refine ⟨g, ?_, ?_⟩
  · intro u hu
    obtain ⟨huS, hadj⟩ := (mem_nbhdOn_iff G S v u).mp hu
    have hne : f v ≠ f u := hf_adj v hv u huS hadj
    have hlt : f u < k := hf_lt u huS
    dsimp [g, c₀]
    split_ifs with hlt0
    · omega
    · omega
  · intro u hu w hw hadj
    obtain ⟨huS, hvu⟩ := (mem_nbhdOn_iff G S v u).mp hu
    obtain ⟨hwS, hvw⟩ := (mem_nbhdOn_iff G S v w).mp hw
    have hne_vu : f v ≠ f u := hf_adj v hv u huS hvu
    have hne_vw : f v ≠ f w := hf_adj v hv w hwS hvw
    have hne_uw : f u ≠ f w := hf_adj u huS w hwS hadj
    dsimp [g, c₀]
    split_ifs <;> omega

/-- Compressed-subgraph version of `nbhdOn_isKMinusOneColorable`. -/
theorem compressNbhdOn_isKMinusOneColorable {n k : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S)
    (hcol : IsKColorableOn G S k) :
    IsKColorable (compressSubgraph G (nbhdOn G S v)) (k - 1) :=
  isKColorable_compressSubgraph_iff.mpr (nbhdOn_isKMinusOneColorable hv hcol)

/-- **Hereditary Chromatic-Number Reduction Lemma (`nbhd_isKMinusOneColorable`):**
if `G` is `k`-colorable (`k ≥ 2`) and `v : Fin n`, then the open neighborhood `nbhd G v` induces
a `(k - 1)`-colorable subgraph (both as `IsKColorableOn G (nbhd G v) (k - 1)`, as the compressed
subgraph `compressSubgraph G (nbhd G v)`, and as `inducedSubgraph G (nbhd G v)`). -/
theorem nbhd_isKMinusOneColorable {n k : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hk : 2 ≤ k) (hcol : IsKColorable G k) (v : Fin n) :
    IsKColorableOn G (nbhd G v) (k - 1) ∧
    IsKColorable (compressSubgraph G (nbhd G v)) (k - 1) ∧
    IsKColorable (inducedSubgraph G (nbhd G v)) (k - 1) := by
  have hS : IsKColorableOn G (nbhd G v) (k - 1) := by
    have hsub := nbhdOn_isKMinusOneColorable (S := Finset.univ) (Finset.mem_univ v)
      (isKColorableOn_univ_iff.mpr hcol)
    simpa [nbhd, nbhdOn] using hsub
  refine ⟨hS, isKColorable_compressSubgraph_iff.mpr hS, ?_⟩
  rcases hS with ⟨g, hg_lt, hg_adj⟩
  refine ⟨fun u => if u ∈ nbhd G v then g u else 0, ?_, ?_⟩
  · intro u
    dsimp only
    split_ifs with hu
    · exact hg_lt u hu
    · omega
  · intro u w ⟨hu, hw, hadj⟩
    dsimp only
    simp only [hu, hw, ↓reduceIte]
    exact hg_adj u hu w hw hadj

/-! ## Section 3: Computable Greedy Graph Coloring & Brooks/Greedy Bound -/

/-- Find the smallest natural number `c ≥ start` not in `used`, searching at most `fuel` steps. -/
def firstFreeFrom (used : Finset Nat) (start : Nat) : Nat → Nat
  | 0 => start
  | fuel + 1 => if start ∈ used then firstFreeFrom used (start + 1) fuel else start

/-- Smallest natural number not belonging to `used` (computable minimum excluded value, `mex`). -/
def firstFree (used : Finset Nat) : Nat :=
  firstFreeFrom used 0 (used.card + 1)

private theorem firstFreeFrom_spec (used : Finset Nat) (start fuel : Nat)
    (hex : ∃ c, start ≤ c ∧ c < start + fuel ∧ c ∉ used) :
    firstFreeFrom used start fuel ∉ used ∧
    firstFreeFrom used start fuel < start + fuel ∧
    start ≤ firstFreeFrom used start fuel ∧
    (∀ x, start ≤ x → x < firstFreeFrom used start fuel → x ∈ used) := by
  induction fuel generalizing start with
  | zero =>
    rcases hex with ⟨c, h1, h2, _⟩
    omega
  | succ f ih =>
    simp only [firstFreeFrom]
    split_ifs with hmem
    · have hex' : ∃ c, start + 1 ≤ c ∧ c < (start + 1) + f ∧ c ∉ used := by
        rcases hex with ⟨c, h1, h2, hnot⟩
        have hne : c ≠ start := fun heq => hnot (heq ▸ hmem)
        exact ⟨c, by omega, by omega, hnot⟩
      obtain ⟨h1, h2, h3, h4⟩ := ih (start + 1) hex'
      refine ⟨h1, by omega, by omega, ?_⟩
      intro x hx1 hx2
      by_cases hxs : x = start
      · exact hxs ▸ hmem
      · exact h4 x (by omega) hx2
    · refine ⟨hmem, by omega, Nat.le_refl start, ?_⟩
      intro x hx1 hx2
      omega

/-- Exact specification of `firstFree used`: it avoids `used`, is at most `used.card`, and every
strictly smaller natural number belongs to `used`. -/
theorem firstFree_spec (used : Finset Nat) :
    firstFree used ∉ used ∧
    firstFree used ≤ used.card ∧
    (∀ x < firstFree used, x ∈ used) := by
  have hex : ∃ c, 0 ≤ c ∧ c < 0 + (used.card + 1) ∧ c ∉ used := by
    by_contra hall
    push Not at hall
    have hsub : Finset.range (used.card + 1) ⊆ used := by
      intro c hc
      exact hall c (Nat.zero_le c) (by simpa using Finset.mem_range.mp hc)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega
  obtain ⟨h1, h2, _, h4⟩ := firstFreeFrom_spec used 0 (used.card + 1) hex
  dsimp only [firstFree]
  exact ⟨h1, by omega, fun x hx => h4 x (Nat.zero_le x) hx⟩

/-- Colors already assigned to neighbors of vertex `⟨k, hk⟩` with strictly smaller index. -/
def earlierNeighborColors {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : Nat) (hk : k < n) (col : Fin n → Nat) : Finset Nat :=
  (Finset.univ.filter (fun u : Fin n => u.val < k ∧ G.Adj u ⟨k, hk⟩)).image col

/-- Single greedy step assigning vertex `⟨k, hk⟩` the minimum color unused by its earlier
neighbors. -/
def greedyColorStep {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : Nat) (hk : k < n) (col : Fin n → Nat) : Fin n → Nat :=
  let v : Fin n := ⟨k, hk⟩
  let c := firstFree (earlierNeighborColors G k hk col)
  fun w => if w = v then c else col w

/-- Iterative greedy coloring of the first `m` vertices `0, 1, ..., m - 1`. -/
def greedyColorLoop {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (m : Nat) → m ≤ n → (Fin n → Nat) → Fin n → Nat
  | 0, _, col => col
  | m + 1, hm, col =>
    let col' := greedyColorLoop G m (Nat.le_of_succ_le hm) col
    greedyColorStep G m hm col'

/-- Computable greedy graph coloring in canonical index order `0, 1, ..., n - 1`. -/
def greedyColor {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Fin n → Nat :=
  greedyColorLoop G n (Nat.le_refl n) (fun _ => 0)

/-- Number of elementary adjacency inspections performed by `greedyColor` on an `n`-vertex graph
(vertex `k` checks `k` earlier vertices, totaling `n * (n - 1) / 2`). -/
def greedyColorSteps (n : Nat) : Nat :=
  n * (n - 1) / 2

/-- Quadratic upper bound `greedyColorSteps n ≤ n * n`. -/
theorem greedyColorSteps_le (n : Nat) : greedyColorSteps n ≤ n * n := by
  dsimp [greedyColorSteps]
  have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  exact Nat.le_trans (Nat.div_le_self _ 2) h1

/-- Once vertex `u` has index `< m`, later steps of `greedyColorLoop` never modify its color. -/
theorem greedyColorLoop_eq_of_lt {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m₁ m₂ : Nat) (hm₁ : m₁ ≤ n) (hm₂ : m₂ ≤ n) (hle : m₁ ≤ m₂) (col : Fin n → Nat)
    (u : Fin n) (hu : u.val < m₁) :
    greedyColorLoop G m₂ hm₂ col u = greedyColorLoop G m₁ hm₁ col u := by
  induction m₂ with
  | zero => omega
  | succ k ih =>
    by_cases hmk : m₁ = k + 1
    · subst hmk; rfl
    · have hle' : m₁ ≤ k := by omega
      have hne : u ≠ ⟨k, hm₂⟩ := fun heq => by
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
      simp only [greedyColorLoop, greedyColorStep, hne, ↓reduceIte]
      exact ih (Nat.le_of_succ_le hm₂) hle'

/-- Exact color assigned to vertex `v` by `greedyColor G`: it equals `firstFree` of the set of
colors assigned to neighbors of `v` with strictly smaller index. -/
theorem greedyColor_eq_firstFree {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    greedyColor G v = firstFree (earlierNeighborColors G v.val v.isLt (greedyColor G)) := by
  have h1 : greedyColor G v = greedyColorLoop G (v.val + 1) v.isLt (fun _ => 0) v :=
    greedyColorLoop_eq_of_lt G (v.val + 1) n v.isLt (Nat.le_refl n) v.isLt (fun _ => 0) v
      (Nat.lt_succ_self v.val)
  rw [h1]
  simp only [greedyColorLoop, greedyColorStep, Fin.eta, ↓reduceIte]
  congr 1
  dsimp only [earlierNeighborColors]
  apply Finset.image_congr
  intro u hu
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  exact (greedyColorLoop_eq_of_lt G v.val n (Nat.le_of_lt v.isLt) (Nat.le_refl n)
    (Nat.le_of_lt v.isLt) (fun _ => 0) u hu.1).symm

/-- **Brooks/Greedy Degree Bound (`greedyColor_uses_le_maxDeg_add_one`):**
`greedyColor G` produces a proper coloring using at most `maxDeg G + 1` colors (and each vertex
`v` receives a color `≤ deg G v`). -/
theorem greedyColor_uses_le_maxDeg_add_one {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    IsProperColoring G (maxDeg G + 1) (greedyColor G) := by
  constructor
  · intro v
    rw [greedyColor_eq_firstFree G v]
    have hle : firstFree (earlierNeighborColors G v.val v.isLt (greedyColor G)) ≤
        (earlierNeighborColors G v.val v.isLt (greedyColor G)).card :=
      (firstFree_spec _).2.1
    have hcard1 : (earlierNeighborColors G v.val v.isLt (greedyColor G)).card ≤
        (Finset.univ.filter (fun u : Fin n => u.val < v.val ∧ G.Adj u v)).card := by
      simpa [earlierNeighborColors] using Finset.card_image_le
    have hsub : Finset.univ.filter (fun u : Fin n => u.val < v.val ∧ G.Adj u v) ⊆ nbhd G v := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_nbhd_iff] at hu ⊢
      exact G.symm.symm _ _ hu.2
    have hcard2 := Finset.card_le_card hsub
    have hdeg : deg G v ≤ maxDeg G := deg_le_maxDeg G v
    dsimp [deg] at hdeg
    omega
  · intro u v hadj
    have hne : u ≠ v := G.ne_of_adj hadj
    have hlt_or : u.val < v.val ∨ v.val < u.val := by
      have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
      omega
    rcases hlt_or with hlt | hlt
    · rw [greedyColor_eq_firstFree G v]
      intro heq
      have hnot := (firstFree_spec (earlierNeighborColors G v.val v.isLt (greedyColor G))).1
      apply hnot
      rw [← heq]
      dsimp only [earlierNeighborColors]
      refine Finset.mem_image.mpr ⟨u, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hlt, hadj⟩
    · rw [greedyColor_eq_firstFree G u]
      intro heq
      have hnot := (firstFree_spec (earlierNeighborColors G u.val u.isLt (greedyColor G))).1
      apply hnot
      rw [heq]
      dsimp only [earlierNeighborColors]
      refine Finset.mem_image.mpr ⟨v, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hlt, G.symm.symm _ _ hadj⟩

/-- On an empty graph (`n = 0`), `greedyColor` is a proper `0`-coloring. -/
theorem greedyColor_zero_verts (G : SimpleGraph (Fin 0)) [DecidableRel G.Adj] :
    IsProperColoring G 0 (greedyColor G) :=
  ⟨fun u => Fin.elim0 u, fun u => Fin.elim0 u⟩

/-- If every vertex in `G` has degree `< B`, then `greedyColor G` uses `< B` colors (hence at
most `B` colors; even when `B = 0`, `n = 0` holds vacuously if `0 < B`, or `maxDeg G + 1 ≤ B`
whenever `0 < B`). -/
theorem greedyColor_uses_le_of_deg_lt {n B : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, deg G v < B) :
    IsProperColoring G B (greedyColor G) := by
  by_cases hn : n = 0
  · subst hn
    exact isProperColoring_mono (Nat.zero_le B) (greedyColor_zero_verts G)
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (hdeg ⟨0, hpos⟩)
    have hmax : maxDeg G ≤ B - 1 := maxDeg_le_of_all G (fun v => Nat.le_sub_one_of_lt (hdeg v))
    exact isProperColoring_mono (by omega) (greedyColor_uses_le_maxDeg_add_one G)

/-! ## Section 4: Computable Bipartite BFS `2`-Coloring & Odd-Cycle Certificates -/

/-- A cyclic list of vertices `W` is an odd closed walk in `G` when `W.length` is odd and every
cyclically consecutive pair of vertices is adjacent in `G`. -/
def IsOddClosedWalk {n : Nat} (G : SimpleGraph (Fin n)) (W : List (Fin n)) : Prop :=
  W.length % 2 = 1 ∧
  ∀ (i : Nat) (hi : i < W.length),
    G.Adj (W[i]'hi) (W[(i + 1) % W.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)))

/-- An odd simple cycle in `G` is a duplicate-free odd closed walk (automatically of length ≥ 3). -/
def IsOddCycle {n : Nat} (G : SimpleGraph (Fin n)) (C : List (Fin n)) : Prop :=
  IsOddClosedWalk G C ∧ C.Nodup

/-- Every odd closed walk has length at least `3` (length `1` is impossible by irreflexivity). -/
theorem oddClosedWalk_length_ge_three {n : Nat} {G : SimpleGraph (Fin n)} {W : List (Fin n)}
    (hW : IsOddClosedWalk G W) : 3 ≤ W.length := by
  by_contra hlt
  have hodd := hW.1
  have hlen1 : W.length = 1 := by omega
  have h0 : 0 < W.length := by omega
  have hadj := hW.2 0 h0
  have hmod : (0 + 1) % W.length = 0 := by rw [hlen1]
  simp only [hmod] at hadj
  exact G.loopless.irrefl _ hadj

/-- No graph containing an odd closed walk is `2`-colorable. -/
theorem oddClosedWalk_not_twoColorable {n : Nat} {G : SimpleGraph (Fin n)} {W : List (Fin n)}
    (hW : IsOddClosedWalk G W) : ¬ IsKColorable G 2 := by
  rintro ⟨f, hf_lt, hf_adj⟩
  have hlen_pos : 0 < W.length := by have := oddClosedWalk_length_ge_three hW; omega
  have halt : ∀ i (hi : i < W.length), f (W[i]'hi) = (f (W[0]'hlen_pos) + i) % 2 := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h0 : f (W[0]'hlen_pos) < 2 := hf_lt _
      omega
    | succ k ih =>
      intro hi
      have hk : k < W.length := Nat.lt_of_succ_lt hi
      have hprev := ih hk
      have hadj := hW.2 k hk
      have hmod : (k + 1) % W.length = k + 1 := Nat.mod_eq_of_lt hi
      simp only [hmod] at hadj
      have hne := hf_adj _ _ hadj
      have hlt1 := hf_lt (W[k]'hk)
      have hlt2 := hf_lt (W[k + 1]'hi)
      omega
  have hlast_idx : W.length - 1 < W.length := by omega
  have hlast_col := halt (W.length - 1) hlast_idx
  have hadj_wrap := hW.2 (W.length - 1) hlast_idx
  have hwrap : (W.length - 1 + 1) % W.length = 0 := by
    rw [Nat.sub_add_cancel hlen_pos, Nat.mod_self]
  simp only [hwrap] at hadj_wrap
  have hne_wrap := hf_adj _ _ hadj_wrap
  have hodd := hW.1
  have h0 : f (W[0]'hlen_pos) < 2 := hf_lt _
  omega

/-- Find the first pair of indices `(i, j)` with `i < j < L.length` and `L[i] = L[j]`, if any. -/
def findDupPairAux {α : Type*} [DecidableEq α] (L : List α) :
    Nat → Option (Nat × Nat)
  | 0 => none
  | m + 1 =>
    match findDupPairAux L m with
    | some p => some p
    | none =>
      if hm : m < L.length then
        let x := L[m]'hm
        match (List.range m).find? (fun i =>
            if hi : i < L.length then decide (L[i]'hi = x) else false) with
        | some i => some (i, m)
        | none => none
      else none

/-- Find a duplicate pair `(i, j)` with `i < j < L.length` and `L[i] = L[j]`. -/
def findDupPair {α : Type*} [DecidableEq α] (L : List α) : Option (Nat × Nat) :=
  findDupPairAux L L.length

private theorem findDupPairAux_some {α : Type*} [DecidableEq α] (L : List α) (m i j : Nat)
    (h : findDupPairAux L m = some (i, j)) :
    ∃ (hi : i < L.length) (hj : j < L.length), i < j ∧ j < m ∧ L[i]'hi = L[j]'hj := by
  induction m with
  | zero => simp [findDupPairAux] at h
  | succ k ih =>
    simp only [findDupPairAux] at h
    cases hrec : findDupPairAux L k with
    | some p =>
      rw [hrec] at h
      have hp : p = (i, j) := Option.some.inj h
      subst hp
      obtain ⟨hi, hj, hij, hjk, heq⟩ := ih hrec
      exact ⟨hi, hj, hij, Nat.lt_succ_of_lt hjk, heq⟩
    | none =>
      rw [hrec] at h
      split_ifs at h with hk
      cases hfind : (List.range k).find? (fun i' =>
          if hi' : i' < L.length then decide (L[i']'hi' = L[k]'hk) else false) with
      | none => rw [hfind] at h; cases h
      | some i' =>
        rw [hfind] at h
        have hpair : (i', k) = (i, j) := Option.some.inj h
        have hi_eq : i' = i := congrArg Prod.fst hpair
        have hj_eq : k = j := congrArg Prod.snd hpair
        subst hi_eq; subst hj_eq
        have hmem : i' ∈ List.range k := List.mem_of_find?_eq_some hfind
        have hik : i' < k := List.mem_range.mp hmem
        have hpred := List.find?_some hfind
        have hi' : i' < L.length := Nat.lt_trans hik hk
        simp only [hi', ↓reduceDIte, decide_eq_true_eq] at hpred
        exact ⟨hi', hk, hik, Nat.lt_succ_self k, hpred⟩

private theorem findDupPairAux_none {α : Type*} [DecidableEq α] (L : List α) (m : Nat)
    (h : findDupPairAux L m = none) :
    ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), i < j → j < m → L[i]'hi ≠ L[j]'hj := by
  induction m with
  | zero => intro _ _ _ _ _ hj0; omega
  | succ k ih =>
    simp only [findDupPairAux] at h
    cases hrec : findDupPairAux L k with
    | some p => rw [hrec] at h; cases h
    | none =>
      rw [hrec] at h
      intro i j hi hj hij hjk
      by_cases hjk' : j < k
      · exact ih hrec i j hi hj hij hjk'
      · have hjeq : j = k := by omega
        subst hjeq
        simp only [hj, ↓reduceDIte] at h
        cases hfind : (List.range j).find? (fun i' =>
            if hi' : i' < L.length then decide (L[i']'hi' = L[j]'hj) else false) with
        | some i' => rw [hfind] at h; cases h
        | none =>
          have hnone := List.find?_eq_none.mp hfind i (List.mem_range.mpr hij)
          simp only [hi, ↓reduceDIte, decide_eq_true_eq] at hnone
          exact hnone

/-- If `findDupPair L = none`, then `L` is duplicate-free (`L.Nodup`). -/
theorem nodup_of_findDupPair_none {α : Type*} [DecidableEq α] {L : List α}
    (h : findDupPair L = none) : L.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  apply Fin.ext
  dsimp at heq ⊢
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact findDupPairAux_none L L.length h i j hi hj hlt hj heq
  · exact findDupPairAux_none L L.length h j i hj hi hgt hi heq.symm

/-- Sub-walk extracted between indices `i` and `j` (`W[i], W[i+1], ..., W[j-1]`). -/
def innerSubwalk {n : Nat} (W : List (Fin n)) (i j : Nat) : List (Fin n) :=
  (W.drop i).take (j - i)

/-- Outer sub-walk formed by excising `[i, j)` (`W[0..i-1] ++ W[j..L-1]`). -/
def outerSubwalk {n : Nat} (W : List (Fin n)) (i j : Nat) : List (Fin n) :=
  W.take i ++ W.drop j

private theorem innerSubwalk_length {n : Nat} (W : List (Fin n)) {i j : Nat}
    (hij : i < j) (hj : j < W.length) :
    (innerSubwalk W i j).length = j - i := by
  simp only [innerSubwalk, List.length_take, List.length_drop]
  omega

private theorem outerSubwalk_length {n : Nat} (W : List (Fin n)) {i j : Nat}
    (hij : i < j) (hj : j < W.length) :
    (outerSubwalk W i j).length = W.length - (j - i) := by
  simp only [outerSubwalk, List.length_append, List.length_take, List.length_drop]
  omega

private theorem innerSubwalk_getElem {n : Nat} (W : List (Fin n)) {i j k : Nat}
    (hij : i < j) (hj : j < W.length) (hk : k < (innerSubwalk W i j).length) :
    (innerSubwalk W i j)[k]'hk = W[i + k]'(by rw [innerSubwalk_length W hij hj] at hk; omega) := by
  simp only [innerSubwalk, List.getElem_take, List.getElem_drop]

private theorem outerSubwalk_getElem {n : Nat} (W : List (Fin n)) {i j k : Nat}
    (hij : i < j) (hj : j < W.length) (hk : k < (outerSubwalk W i j).length) :
    (outerSubwalk W i j)[k]'hk =
      if hki : k < i then W[k]'(by omega)
      else W[j + (k - i)]'(by rw [outerSubwalk_length W hij hj] at hk; omega) := by
  simp only [outerSubwalk]
  have htake_len : (W.take i).length = i := by simp [List.length_take]; omega
  rw [List.getElem_append]
  simp only [htake_len]
  split_ifs with hki
  · simp [List.getElem_take]
  · simp [List.getElem_drop]

private theorem innerSubwalk_isOddClosedWalk {n : Nat} {G : SimpleGraph (Fin n)} {W : List (Fin n)}
    (hW : IsOddClosedWalk G W) {i j : Nat} (hi : i < W.length) (hj : j < W.length)
    (hij : i < j) (heq : W[i]'hi = W[j]'hj) (hodd : (j - i) % 2 = 1) :
    IsOddClosedWalk G (innerSubwalk W i j) := by
  have hlen := innerSubwalk_length W hij hj
  refine ⟨by omega, ?_⟩
  intro k hk
  have hk_lt : k < j - i := by omega
  rw [innerSubwalk_getElem W hij hj hk]
  by_cases hlast : k + 1 < j - i
  · have hmod : (k + 1) % (innerSubwalk W i j).length = k + 1 := by
      rw [hlen]; exact Nat.mod_eq_of_lt hlast
    have hk1 : (k + 1) % (innerSubwalk W i j).length < (innerSubwalk W i j).length :=
      Nat.mod_lt _ (by omega)
    rw [innerSubwalk_getElem W hij hj hk1]
    have hidx : i + (k + 1) % (innerSubwalk W i j).length = (i + k + 1) % W.length := by
      rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
    have hadj := hW.2 (i + k) (by omega)
    convert hadj using 2
  · have hkeq : k + 1 = j - i := by omega
    have hmod : (k + 1) % (innerSubwalk W i j).length = 0 := by
      rw [hlen, hkeq, Nat.mod_self]
    have hk1 : (k + 1) % (innerSubwalk W i j).length < (innerSubwalk W i j).length :=
      Nat.mod_lt _ (by omega)
    rw [innerSubwalk_getElem W hij hj hk1]
    have hidx0 : i + (k + 1) % (innerSubwalk W i j).length = i := by rw [hmod]; omega
    have hadj := hW.2 (i + k) (by omega)
    have hmodW : (i + k + 1) % W.length = j := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have htarget : W[i + (k + 1) % (innerSubwalk W i j).length]'(by omega) =
        W[(i + k + 1) % W.length]'(by omega) := by
      calc W[i + (k + 1) % (innerSubwalk W i j).length]'(by omega)
          = W[i]'hi := by congr 1
        _ = W[j]'hj := heq
        _ = W[(i + k + 1) % W.length]'(by omega) := by congr 1; exact hmodW.symm
    rw [htarget]
    exact hadj

private theorem outerSubwalk_isOddClosedWalk {n : Nat} {G : SimpleGraph (Fin n)} {W : List (Fin n)}
    (hW : IsOddClosedWalk G W) {i j : Nat} (hi : i < W.length) (hj : j < W.length)
    (hij : i < j) (heq : W[i]'hi = W[j]'hj) (heven : (j - i) % 2 = 0) :
    IsOddClosedWalk G (outerSubwalk W i j) := by
  have hlen := outerSubwalk_length W hij hj
  have hoddW := hW.1
  have hlen_pos : 0 < (outerSubwalk W i j).length := by omega
  refine ⟨by omega, ?_⟩
  intro k hk
  have hk_lt : k < W.length - (j - i) := by omega
  have hk1_lt : (k + 1) % (outerSubwalk W i j).length < (outerSubwalk W i j).length :=
    Nat.mod_lt _ hlen_pos
  rw [outerSubwalk_getElem W hij hj hk, outerSubwalk_getElem W hij hj hk1_lt]
  by_cases hki : k < i
  · simp only [hki, ↓reduceDIte]
    have hmod : (k + 1) % (outerSubwalk W i j).length = k + 1 := by
      rw [Nat.mod_eq_of_lt (by omega)]
    by_cases hki1 : k + 1 < i
    · have hcond : (k + 1) % (outerSubwalk W i j).length < i := by rw [hmod]; exact hki1
      simp only [hcond, ↓reduceDIte]
      have hadj := hW.2 k (by omega)
      have hmodW : (k + 1) % W.length = k + 1 := Nat.mod_eq_of_lt (by omega)
      convert hadj using 2
      rw [hmod, hmodW]
    · have hkeq : k + 1 = i := by omega
      have hcond : ¬ ((k + 1) % (outerSubwalk W i j).length < i) := by rw [hmod]; omega
      simp only [hcond, ↓reduceDIte]
      have hadj := hW.2 k (by omega)
      have hmodW : (k + 1) % W.length = i := by rw [hkeq, Nat.mod_eq_of_lt hi]
      have hidx : j + ((k + 1) % (outerSubwalk W i j).length - i) = j := by rw [hmod]; omega
      have htarget : W[j + ((k + 1) % (outerSubwalk W i j).length - i)]'(by omega) =
          W[(k + 1) % W.length]'(by omega) := by
        calc W[j + ((k + 1) % (outerSubwalk W i j).length - i)]'(by omega)
            = W[j]'hj := by congr 1
          _ = W[i]'hi := heq.symm
          _ = W[(k + 1) % W.length]'(by omega) := by congr 1; exact hmodW.symm
      rw [htarget]
      exact hadj
  · simp only [hki, ↓reduceDIte]
    by_cases hlast : k + 1 < (outerSubwalk W i j).length
    · have hmod : (k + 1) % (outerSubwalk W i j).length = k + 1 := Nat.mod_eq_of_lt hlast
      have hcond : ¬ ((k + 1) % (outerSubwalk W i j).length < i) := by rw [hmod]; omega
      simp only [hcond, ↓reduceDIte]
      have hadj := hW.2 (j + (k - i)) (by omega)
      have hmodW : (j + (k - i) + 1) % W.length = j + ((k + 1) % (outerSubwalk W i j).length - i) := by
        rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
      convert hadj using 2
      exact hmodW.symm
    · have hmod : (k + 1) % (outerSubwalk W i j).length = 0 := by
        have : k + 1 = (outerSubwalk W i j).length := by omega
        rw [this, Nat.mod_self]
      have hji : j + (k - i) = W.length - 1 := by omega
      have hadj := hW.2 (j + (k - i)) (by omega)
      have hmodW : (j + (k - i) + 1) % W.length = 0 := by
        rw [hji, Nat.sub_add_cancel (by omega), Nat.mod_self]
      by_cases hi0 : 0 < i
      · have hcond : (k + 1) % (outerSubwalk W i j).length < i := by rw [hmod]; exact hi0
        simp only [hcond, ↓reduceDIte]
        convert hadj using 2
        rw [hmod, hmodW]
      · have hi_eq : i = 0 := by omega
        have hcond : ¬ ((k + 1) % (outerSubwalk W i j).length < i) := by rw [hmod]; omega
        simp only [hcond, ↓reduceDIte]
        have hidx : j + ((k + 1) % (outerSubwalk W i j).length - i) = j := by rw [hmod]; omega
        have htarget : W[j + ((k + 1) % (outerSubwalk W i j).length - i)]'(by omega) =
            W[(j + (k - i) + 1) % W.length]'(by omega) := by
          calc W[j + ((k + 1) % (outerSubwalk W i j).length - i)]'(by omega)
              = W[j]'hj := by congr 1
            _ = W[i]'hi := heq.symm
            _ = W[(j + (k - i) + 1) % W.length]'(by omega) := by congr 1; omega
        rw [htarget]
        exact hadj

/-- Computable cycle shortening: given an odd closed walk `W`, repeatedly excises repeated
vertices along the even-length sub-loop until a simple odd cycle (`W.Nodup`) remains. -/
def shortenToOddCycle {n : Nat} (W : List (Fin n)) : List (Fin n) :=
  match h : findDupPair W with
  | none => (fun _ => W) h
  | some (i, j) =>
    if (j - i) % 2 = 1 then
      shortenToOddCycle (innerSubwalk W i j)
    else
      shortenToOddCycle (outerSubwalk W i j)
termination_by W.length
decreasing_by
  · obtain ⟨_, hj, hij, _, _⟩ := findDupPairAux_some W W.length i j h
    rw [innerSubwalk_length W hij hj]; omega
  · obtain ⟨_, hj, hij, _, _⟩ := findDupPairAux_some W W.length i j h
    rw [outerSubwalk_length W hij hj]; omega

/-- `shortenToOddCycle` converts any odd closed walk in `G` into a duplicate-free odd simple
cycle in `G`. -/
theorem shortenToOddCycle_spec {n : Nat} {G : SimpleGraph (Fin n)} (W : List (Fin n))
    (hW : IsOddClosedWalk G W) : IsOddCycle G (shortenToOddCycle W) := by
  unfold shortenToOddCycle
  cases h : findDupPair W with
  | none =>
    exact ⟨hW, nodup_of_findDupPair_none h⟩
  | some p =>
    rcases p with ⟨i, j⟩
    obtain ⟨hi, hj, hij, _, heq⟩ := findDupPairAux_some W W.length i j h
    dsimp only
    split_ifs with hodd
    · exact shortenToOddCycle_spec (innerSubwalk W i j)
        (innerSubwalk_isOddClosedWalk hW hi hj hij heq hodd)
    · have heven : (j - i) % 2 = 0 := by omega
      exact shortenToOddCycle_spec (outerSubwalk W i j)
        (outerSubwalk_isOddClosedWalk hW hi hj hij heq heven)
termination_by W.length
decreasing_by
  · rw [innerSubwalk_length W hij hj]; omega
  · rw [outerSubwalk_length W hij hj]; omega

/-- A valid walk from root `r` to vertex `v` in `G`: a nonempty list starting at `r`, ending at
`v`, with every consecutive pair adjacent in `G`. -/
def ValidWalkFrom {n : Nat} (G : SimpleGraph (Fin n)) (r v : Fin n) (p : List (Fin n)) : Prop :=
  ∃ (hne : p ≠ []),
    p.head hne = r ∧
    p.getLast hne = v ∧
    ∀ (i : Nat) (hi : i + 1 < p.length), G.Adj (p[i]'(Nat.lt_of_succ_lt hi)) (p[i + 1]'hi)

/-- The singleton walk `[r]` is a valid walk from `r` to `r`. -/
theorem validWalkFrom_singleton {n : Nat} (G : SimpleGraph (Fin n)) (r : Fin n) :
    ValidWalkFrom G r r [r] := by
  refine ⟨List.cons_ne_nil _ _, rfl, rfl, ?_⟩
  intro i hi
  simp at hi

/-- Appending an adjacent vertex `w` to a valid walk from `r` to `u` yields a valid walk from
`r` to `w`. -/
theorem validWalkFrom_append_edge {n : Nat} {G : SimpleGraph (Fin n)} {r u w : Fin n}
    {p : List (Fin n)} (hp : ValidWalkFrom G r u p) (hadj : G.Adj u w) :
    ValidWalkFrom G r w (p ++ [w]) := by
  rcases hp with ⟨hne, hhead, hlast, hstep⟩
  refine ⟨List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil w []), ?_, ?_, ?_⟩
  · rw [List.head_append_of_ne_nil hne]; exact hhead
  · exact List.getLast_append_singleton p
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < p.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
      exact hstep i hlt
    · have hieq : i = p.length - 1 := by omega
      have hilen : i < p.length := by omega
      have hlen_pos : 0 < p.length := List.length_pos_of_ne_nil hne
      rw [List.getElem_append_left hilen,
          List.getElem_append_right (by omega : p.length ≤ i + 1)]
      have h0 : i + 1 - p.length = 0 := by omega
      simp only [h0, List.getElem_cons_zero]
      have hlast_eq : p[i]'hilen = p.getLast hne := by
        rw [List.getLast_eq_getElem]; congr 1
      rw [hlast_eq, hlast]
      exact hadj

/-- Merge two walks `pu` (from `r` to `u`) and `pv` (from `r` to `v`) of the same length parity
across an edge `G.Adj u v` into an odd closed walk `pu ++ pv.tail.reverse`. -/
def mergeWalks {n : Nat} (pu pv : List (Fin n)) : List (Fin n) :=
  pu ++ pv.tail.reverse

/-- Correctness of `mergeWalks`: same-parity root walks joined by an edge form an odd closed
walk. -/
theorem mergeWalks_isOddClosedWalk {n : Nat} {G : SimpleGraph (Fin n)} {r u v : Fin n}
    {pu pv : List (Fin n)} (hpu : ValidWalkFrom G r u pu) (hpv : ValidWalkFrom G r v pv)
    (hadj : G.Adj u v) (hpar : pu.length % 2 = pv.length % 2) :
    IsOddClosedWalk G (mergeWalks pu pv) := by
  rcases hpu with ⟨hneu, hheadu, hlastu, hstepu⟩
  rcases hpv with ⟨hnev, hheadv, hlastv, hstepv⟩
  cases pv with
  | nil => exact absurd rfl hnev
  | cons r' rest =>
    simp only [List.head_cons] at hheadv
    subst r'
    have hpu_pos : 0 < pu.length := List.length_pos_of_ne_nil hneu
    have hlen : (mergeWalks pu (r :: rest)).length = pu.length + rest.length := by
      simp [mergeWalks]
    have hodd : (mergeWalks pu (r :: rest)).length % 2 = 1 := by
      rw [hlen]
      simp only [List.length_cons] at hpar
      omega
    refine ⟨hodd, ?_⟩
    intro i hi
    rw [hlen] at hi
    have hlen_pos : 0 < (mergeWalks pu (r :: rest)).length := by omega
    by_cases hi1 : i + 1 < pu.length
    · have hmod : (i + 1) % (mergeWalks pu (r :: rest)).length = i + 1 :=
        Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      simp only [mergeWalks]
      rw [List.getElem_append_left (Nat.lt_of_succ_lt hi1), List.getElem_append_left hi1]
      exact hstepu i hi1
    · by_cases hi_eq : i + 1 = pu.length
      · have hiu : pu[i]'(by omega) = u := by
          have : pu[i]'(by omega) = pu.getLast hneu := by
            rw [List.getLast_eq_getElem]; congr 1; omega
          rw [this, hlastu]
        cases rest with
        | nil =>
          simp only [List.getLast_singleton] at hlastv
          have hmod : (i + 1) % (mergeWalks pu [r]).length = 0 := by
            rw [hi_eq, hlen, List.length_nil, Nat.add_zero, Nat.mod_self]
          simp only [hmod]
          simp only [mergeWalks, List.tail_cons, List.reverse_nil, List.append_nil]
          rw [hiu]
          have h0 : pu[0]'hpu_pos = r := by
            rw [← List.head_eq_getElem_zero hneu]; exact hheadu
          rw [h0, hlastv]
          exact hadj
        | cons x xs =>
          have hmod : (i + 1) % (mergeWalks pu (r :: x :: xs)).length = pu.length := by
            rw [hi_eq, Nat.mod_eq_of_lt (by rw [hlen]; simp)]
          simp only [hmod]
          simp only [mergeWalks, List.tail_cons]
          rw [List.getElem_append_left (by omega : i < pu.length),
              List.getElem_append_right (Nat.le_refl pu.length)]
          simp only [Nat.sub_self, List.getElem_reverse]
          rw [hiu]
          have hlast_eq : (x :: xs)[(x :: xs).length - 1]'(by simp) = v := by
            rw [← List.getLast_eq_getElem (List.cons_ne_nil x xs),
                ← List.getLast_cons (a := r) (List.cons_ne_nil x xs)]
            exact hlastv
          have hsub0 : (x :: xs).length - 1 - 0 = (x :: xs).length - 1 := Nat.sub_zero _
          simp only [hsub0, hlast_eq]
          exact hadj
      · have hge : pu.length ≤ i := by omega
        have hj_lt : i - pu.length < rest.length := by omega
        by_cases hlast_all : i + 1 < pu.length + rest.length
        · have hmod : (i + 1) % (mergeWalks pu (r :: rest)).length = i + 1 :=
            Nat.mod_eq_of_lt (by rw [hlen]; exact hlast_all)
          simp only [hmod]
          simp only [mergeWalks, List.tail_cons]
          rw [List.getElem_append_right hge,
              List.getElem_append_right (by omega : pu.length ≤ i + 1)]
          simp only [List.getElem_reverse]
          let t := rest.length - 1 - (i + 1 - pu.length)
          have ht1 : t + 1 = rest.length - 1 - (i - pu.length) := by omega
          have hadj_t := hstepv (t + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at hadj_t
          have hsym := G.symm.symm _ _ hadj_t
          convert hsym using 2
          omega
        · have hi_end : i + 1 = pu.length + rest.length := by omega
          have hmod : (i + 1) % (mergeWalks pu (r :: rest)).length = 0 := by
            rw [hlen, hi_end, Nat.mod_self]
          simp only [hmod]
          simp only [mergeWalks, List.tail_cons]
          rw [List.getElem_append_right hge, List.getElem_append_left hpu_pos]
          simp only [List.getElem_reverse]
          have hidx0 : rest.length - 1 - (i - pu.length) = 0 := by omega
          have h0 : pu[0]'hpu_pos = r := by
            rw [← List.head_eq_getElem_zero hneu]; exact hheadu
          rw [h0]
          have hfirst := hstepv 0 (by simp; omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hfirst
          have hsym := G.symm.symm _ _ hfirst
          convert hsym using 2

/-- Result of `bipartiteTwoColor`: either a proper `2`-coloring or an explicit odd simple
cycle certificate. -/
inductive TwoColorResult (n : Nat) where
  | coloring (f : Fin n → Nat) : TwoColorResult n
  | oddCycle (C : List (Fin n)) : TwoColorResult n

/-- One frontier-BFS expansion wave on a single connected component.
Returns `(updatedWalks, newFrontier, stepsUsed)`. -/
def bfsWave {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (comp : Fin n → Option (List (Fin n))) (frontier : List (Fin n)) :
    (Fin n → Option (List (Fin n))) × List (Fin n) × Nat :=
  let newVerts : List (Fin n × List (Fin n)) :=
    (List.finRange n).filterMap fun v =>
      match comp v with
      | some _ => none
      | none =>
        match frontier.find? (fun u => decide (G.Adj u v)) with
        | none => none
        | some u =>
          match comp u with
          | some pu => some (v, pu ++ [v])
          | none => none
  let comp' : Fin n → Option (List (Fin n)) := fun v =>
    match comp v with
    | some p => some p
    | none =>
      match newVerts.find? (fun p => decide (p.1 = v)) with
      | some (_, pv) => some pv
      | none => none
  (comp', newVerts.map Prod.fst, frontier.length * n)

/-- Frontier-BFS component exploration with fuel `fuel`. Stops early once `frontier = []`. -/
def bfsExplore {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Nat → (Fin n → Option (List (Fin n))) → List (Fin n) → Nat →
    (Fin n → Option (List (Fin n))) × Nat
  | 0, comp, _, steps => (comp, steps)
  | _ + 1, comp, [], steps => (comp, steps)
  | fuel + 1, comp, frontier, steps =>
    let (comp', frontier', dsteps) := bfsWave G comp frontier
    bfsExplore G fuel comp' frontier' (steps + dsteps)

/-- Search a explored component `comp` for a monochromatic edge (same walk-length parity). -/
def findOddConflict {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (comp : Fin n → Option (List (Fin n))) : Option (List (Fin n)) :=
  (List.finRange n).findSome? fun u =>
    match comp u with
    | none => none
    | some pu =>
      (List.finRange n).findSome? fun v =>
        match comp v with
        | none => none
        | some pv =>
          if G.Adj u v ∧ pu.length % 2 = pv.length % 2 then
            some (shortenToOddCycle (mergeWalks pu pv))
          else
            none

/-- Component-by-component driver for `bipartiteTwoColor`, scanning vertices in `roots`. -/
def twoColorDriver {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin n) → (Fin n → Option Nat) → Nat → TwoColorResult n × Nat
  | [], done, steps => (.coloring (fun v => (done v).getD 0), steps)
  | r :: rs, done, steps =>
    match done r with
    | some _ => twoColorDriver G rs done steps
    | none =>
      let initComp : Fin n → Option (List (Fin n)) := fun v => if v = r then some [r] else none
      let (comp, bfsSteps) := bfsExplore G n initComp [r] 0
      let checkSteps := n * n
      match findOddConflict G comp with
      | some C => (.oddCycle C, steps + bfsSteps + checkSteps)
      | none =>
        let done' : Fin n → Option Nat := fun v =>
          match comp v with
          | some p => some ((p.length - 1) % 2)
          | none => done v
        twoColorDriver G rs done' (steps + bfsSteps + checkSteps)

/-- Computable bipartite BFS `2`-coloring algorithm returning either a proper `2`-coloring or an
explicit odd simple cycle, together with its elementary adjacency-inspection count. -/
def bipartiteTwoColorWithSteps {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    TwoColorResult n × Nat :=
  twoColorDriver G (List.finRange n) (fun _ => none) 0

/-- Computable bipartite BFS `2`-coloring algorithm (`bipartiteTwoColor G`). -/
def bipartiteTwoColor {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    TwoColorResult n :=
  (bipartiteTwoColorWithSteps G).1

/-- Number of elementary adjacency inspections performed by `bipartiteTwoColor G`. -/
def bipartiteTwoColorSteps {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Nat :=
  (bipartiteTwoColorWithSteps G).2

/-- Invariant maintained during frontier-BFS exploration of the component of root `r`. -/
private structure BfsInv {n : Nat} (G : SimpleGraph (Fin n)) (r : Fin n)
    (comp : Fin n → Option (List (Fin n))) (frontier : List (Fin n)) : Prop where
  valid : ∀ v p, comp v = some p → ValidWalkFrom G r v p
  frontier_mem : ∀ u ∈ frontier, comp u ≠ none
  frontier_nodup : frontier.Nodup
  boundary : ∀ u v, comp u ≠ none → u ∉ frontier → G.Adj u v → comp v ≠ none

/-- Number of vertices currently reached in `comp`. -/
private def countReached {n : Nat} (comp : Fin n → Option (List (Fin n))) : Nat :=
  (Finset.univ.filter (fun v : Fin n => (comp v).isSome)).card

private theorem countReached_le {n : Nat} (comp : Fin n → Option (List (Fin n))) :
    countReached comp ≤ n := by
  dsimp [countReached]
  simpa [Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_univ (Finset.univ.filter (fun v : Fin n => (comp v).isSome))

private theorem bfsWave_preserves {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : Fin n) (comp : Fin n → Option (List (Fin n))) (frontier : List (Fin n))
    (hinv : BfsInv G r comp frontier) :
    let res := bfsWave G comp frontier
    BfsInv G r res.1 res.2.1 ∧
    (∀ v p, comp v = some p → res.1 v = some p) ∧
    (∀ v ∈ res.2.1, comp v = none) ∧
    res.2.1.length + countReached comp = countReached res.1 := by
  dsimp only [bfsWave]
  set newVerts : List (Fin n × List (Fin n)) :=
    (List.finRange n).filterMap fun v =>
      match comp v with
      | some _ => none
      | none =>
        match frontier.find? (fun u => decide (G.Adj u v)) with
        | none => none
        | some u =>
          match comp u with
          | some pu => some (v, pu ++ [v])
          | none => none
  set comp' : Fin n → Option (List (Fin n)) := fun v =>
    match comp v with
    | some p => some p
    | none =>
      match newVerts.find? (fun p => decide (p.1 = v)) with
      | some (_, pv) => some pv
      | none => none
  have hnv_spec : ∀ v pv, (v, pv) ∈ newVerts →
      comp v = none ∧ ∃ u ∈ frontier, ∃ pu, comp u = some pu ∧ G.Adj u v ∧ pv = pu ++ [v] := by
    intro v pv hmem
    rw [List.mem_filterMap] at hmem
    rcases hmem with ⟨v', _, hfm⟩
    cases hcv : comp v' with
    | some _ => simp only [hcv] at hfm; cases hfm
    | none =>
      simp only [hcv] at hfm
      cases hfind : frontier.find? (fun u => decide (G.Adj u v')) with
      | none => simp only [hfind] at hfm; cases hfm
      | some u =>
        simp only [hfind] at hfm
        cases hcu : comp u with
        | none => simp only [hcu] at hfm; cases hfm
        | some pu =>
          simp only [hcu] at hfm
          have hp := Option.some.inj hfm
          have hv_eq : v' = v := congrArg Prod.fst hp
          have hpv_eq : pu ++ [v'] = pv := congrArg Prod.snd hp
          subst hv_eq
          have hu_mem := List.mem_of_find?_eq_some hfind
          have hu_adj : G.Adj u v' := by simpa using List.find?_some hfind
          exact ⟨hcv, u, hu_mem, pu, hcu, hu_adj, hpv_eq.symm⟩
  have hnv_nodup : (newVerts.map Prod.fst).Nodup := by
    have hfm_eq : newVerts.map Prod.fst =
        (List.finRange n).filter (fun v =>
          match comp v with
          | some _ => false
          | none =>
            match frontier.find? (fun u => decide (G.Adj u v)) with
            | none => false
            | some u => (comp u).isSome) := by
      dsimp only [newVerts]
      induction (List.finRange n) with
      | nil => rfl
      | cons a t ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        cases hca : comp a with
        | some _ => simp [ih]
        | none =>
          cases hfa : frontier.find? (fun u => decide (G.Adj u a)) with
          | none => simp [ih]
          | some u =>
            cases hcu : comp u with
            | none => simp [hcu, ih]
            | some pu => simp [hcu, ih]
    rw [hfm_eq]
    exact (List.nodup_finRange n).filter _
  have hnv_mem_iff : ∀ v, v ∈ newVerts.map Prod.fst ↔
      comp v = none ∧ ∃ u ∈ frontier, G.Adj u v := by
    intro v
    constructor
    · intro hv
      rcases List.mem_map.mp hv with ⟨⟨v', pv⟩, hmem, rfl⟩
      obtain ⟨hnone, u, hu, _, _, hadj, _⟩ := hnv_spec v' pv hmem
      exact ⟨hnone, u, hu, hadj⟩
    · rintro ⟨hnone, u, hu, hadj⟩
      have hne_none : frontier.find? (fun x => decide (G.Adj x v)) ≠ none := by
        intro hnf
        have hbad := List.find?_eq_none.mp hnf u hu
        simp [hadj] at hbad
      cases hfind : frontier.find? (fun x => decide (G.Adj x v)) with
      | none => exact absurd hfind hne_none
      | some u' =>
        have hu'_mem := List.mem_of_find?_eq_some hfind
        have hu'_ne := hinv.frontier_mem u' hu'_mem
        cases hcu' : comp u' with
        | none => exact absurd hcu' hu'_ne
        | some pu' =>
          refine List.mem_map.mpr ⟨(v, pu' ++ [v]), ?_, rfl⟩
          rw [List.mem_filterMap]
          refine ⟨v, List.mem_finRange v, ?_⟩
          simp [hnone, hfind, hcu']
  have hcomp'_some_of_nv : ∀ v, v ∈ newVerts.map Prod.fst → comp' v ≠ none := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨⟨v', pv⟩, hmem, rfl⟩
    have hnone := (hnv_spec v' pv hmem).1
    simp only [comp', hnone]
    cases hfind : newVerts.find? (fun p => decide (p.1 = v')) with
    | none =>
      have hbad := List.find?_eq_none.mp hfind (v', pv) hmem
      simp at hbad
    | some _ => simp
  have hmono : ∀ v p, comp v = some p → comp' v = some p := by
    intro v p hcv
    simp only [comp', hcv]
  have hcomp'_isSome_iff : ∀ v, (comp' v).isSome = true ↔
      (comp v).isSome = true ∨ v ∈ newVerts.map Prod.fst := by
    intro v
    constructor
    · intro h
      cases hcv : comp v with
      | some p => left; simp
      | none =>
        right
        simp only [comp', hcv] at h
        cases hfind : newVerts.find? (fun p => decide (p.1 = v)) with
        | none => rw [hfind] at h; simp at h
        | some q =>
          have hq_mem := List.mem_of_find?_eq_some hfind
          have hq_eq : q.1 = v := by simpa using List.find?_some hfind
          exact List.mem_map.mpr ⟨q, hq_mem, hq_eq⟩
    · rintro (h | h)
      · cases hcv : comp v with
        | none => rw [hcv] at h; simp at h
        | some p => simp [hmono v p hcv]
      · exact Option.isSome_iff_ne_none.mpr (hcomp'_some_of_nv v h)
  have hdisj : Disjoint (newVerts.map Prod.fst).toFinset
      (Finset.univ.filter (fun v : Fin n => (comp v).isSome)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hnone := ((hnv_mem_iff v).mp (List.mem_toFinset.mp hv1)).1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnone, Option.isSome_none] at hv2
    cases hv2
  have hunion : (newVerts.map Prod.fst).toFinset ∪
      Finset.univ.filter (fun v : Fin n => (comp v).isSome) =
      Finset.univ.filter (fun v : Fin n => (comp' v).isSome) := by
    ext v
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      hcomp'_isSome_iff]
    tauto
  have hcard : (newVerts.map Prod.fst).length + countReached comp = countReached comp' := by
    dsimp [countReached]
    rw [← hunion, Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hnv_nodup]
  refine ⟨?_, hmono, fun v hv => ((hnv_mem_iff v).mp hv).1, hcard⟩
  refine ⟨?_, hcomp'_some_of_nv, hnv_nodup, ?_⟩
  · intro v pv hcv'
    cases hcv : comp v with
    | some p =>
      rw [hmono v p hcv] at hcv'
      have hp : p = pv := Option.some.inj hcv'
      exact hp ▸ hinv.valid v p hcv
    | none =>
      simp only [comp', hcv] at hcv'
      cases hfind : newVerts.find? (fun p => decide (p.1 = v)) with
      | none => rw [hfind] at hcv'; cases hcv'
      | some q =>
        rw [hfind] at hcv'
        have hq_mem := List.mem_of_find?_eq_some hfind
        have hq_eq : q.1 = v := by simpa using List.find?_some hfind
        have hq_snd : q.2 = pv := Option.some.inj hcv'
        rcases q with ⟨v', pv'⟩
        dsimp at hq_eq hq_snd
        subst hq_eq; subst hq_snd
        obtain ⟨_, u, _, pu, hcu, hadj, rfl⟩ := hnv_spec v' pv' hq_mem
        exact validWalkFrom_append_edge (hinv.valid u pu hcu) hadj
  · intro u v hcu' hu_not hadj
    have hcu_ne : comp u ≠ none := by
      have h1 := Option.isSome_iff_ne_none.mpr hcu'
      rcases (hcomp'_isSome_iff u).mp h1 with h | h
      · exact Option.isSome_iff_ne_none.mp h
      · exact absurd h hu_not
    by_cases huf : u ∈ frontier
    · cases hcv : comp v with
      | some pv => rw [hmono v pv hcv]; simp
      | none =>
        exact hcomp'_some_of_nv v ((hnv_mem_iff v).mpr ⟨hcv, u, huf, hadj⟩)
    · have hcv_ne := hinv.boundary u v hcu_ne huf hadj
      cases hcv : comp v with
      | none => exact absurd hcv hcv_ne
      | some pv => rw [hmono v pv hcv]; simp

private theorem bfsExplore_spec {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : Fin n) (fuel : Nat) (comp : Fin n → Option (List (Fin n))) (frontier : List (Fin n))
    (steps : Nat) (hinv : BfsInv G r comp frontier)
    (hfuel : n - countReached comp + 1 ≤ fuel) :
    let res := bfsExplore G fuel comp frontier steps
    (∀ v p, res.1 v = some p → ValidWalkFrom G r v p) ∧
    (∀ v p, comp v = some p → res.1 v = some p) ∧
    (∀ u v, res.1 u ≠ none → G.Adj u v → res.1 v ≠ none) ∧
    res.2 ≤ steps + (frontier.length + (n - countReached comp)) * n := by
  induction fuel generalizing comp frontier steps with
  | zero => omega
  | succ f ih =>
    cases frontier with
    | nil =>
      simp only [bfsExplore]
      refine ⟨hinv.valid, fun _ _ h => h, ?_, Nat.le_add_right _ _⟩
      intro u v hu hadj
      exact hinv.boundary u v hu (by simp) hadj
    | cons a as =>
      simp only [bfsExplore]
      have hw := bfsWave_preserves G r comp (a :: as) hinv
      set w := bfsWave G comp (a :: as)
      obtain ⟨hinv', hmono', hnew_none, hcard'⟩ := hw
      have hcr_le : countReached w.1 ≤ n := countReached_le w.1
      by_cases hfnil : w.2.1 = []
      · cases f with
        | zero =>
          simp only [bfsExplore]
          rw [hfnil] at hinv'
          refine ⟨hinv'.valid, hmono', ?_, ?_⟩
          · intro u v hu hadj
            exact hinv'.boundary u v hu (by simp) hadj
          · dsimp only [w, bfsWave]
            have hle : (a :: as).length * n ≤ ((a :: as).length + (n - countReached comp)) * n :=
              Nat.mul_le_mul_right n (Nat.le_add_right _ _)
            omega
        | succ f' =>
          rw [hfnil]
          simp only [bfsExplore]
          rw [hfnil] at hinv'
          refine ⟨hinv'.valid, hmono', ?_, ?_⟩
          · intro u v hu hadj
            exact hinv'.boundary u v hu (by simp) hadj
          · dsimp only [w, bfsWave]
            have hle : (a :: as).length * n ≤ ((a :: as).length + (n - countReached comp)) * n :=
              Nat.mul_le_mul_right n (Nat.le_add_right _ _)
            omega
      · have hpos : 0 < w.2.1.length := List.length_pos_iff.mpr hfnil
        have hfuel' : n - countReached w.1 + 1 ≤ f := by omega
        obtain ⟨h1, h2, h3, h4⟩ := ih w.1 w.2.1 (steps + w.2.2) hinv' hfuel'
        refine ⟨h1, fun v p hv => h2 v p (hmono' v p hv), h3, ?_⟩
        have hsteps_eq : w.2.2 = (a :: as).length * n := rfl
        have harith : (a :: as).length * n + (w.2.1.length + (n - countReached w.1)) * n =
            ((a :: as).length + (n - countReached comp)) * n := by
          rw [← Nat.add_mul]
          congr 1
          omega
        exact Nat.le_trans h4 (by rw [hsteps_eq]; omega)

private theorem findOddConflict_some {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {r : Fin n} {comp : Fin n → Option (List (Fin n))}
    (hvalid : ∀ v p, comp v = some p → ValidWalkFrom G r v p)
    {C : List (Fin n)} (h : findOddConflict G comp = some C) :
    IsOddCycle G C := by
  unfold findOddConflict at h
  rcases List.exists_of_findSome?_eq_some h with ⟨u, _, hu⟩
  cases hcu : comp u with
  | none => simp only [hcu] at hu; cases hu
  | some pu =>
    simp only [hcu] at hu
    rcases List.exists_of_findSome?_eq_some hu with ⟨v, _, hv⟩
    cases hcv : comp v with
    | none => simp only [hcv] at hv; cases hv
    | some pv =>
      simp only [hcv] at hv
      split_ifs at hv with hcond
      have hC : shortenToOddCycle (mergeWalks pu pv) = C := Option.some.inj hv
      rw [← hC]
      exact shortenToOddCycle_spec _ (mergeWalks_isOddClosedWalk
        (hvalid u pu hcu) (hvalid v pv hcv) hcond.1 hcond.2)

private theorem findOddConflict_none {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {comp : Fin n → Option (List (Fin n))} (h : findOddConflict G comp = none)
    {u v : Fin n} {pu pv : List (Fin n)} (hcu : comp u = some pu) (hcv : comp v = some pv)
    (hadj : G.Adj u v) : pu.length % 2 ≠ pv.length % 2 := by
  intro heq
  unfold findOddConflict at h
  have h1 := List.findSome?_eq_none_iff.mp h u (List.mem_finRange u)
  simp only [hcu] at h1
  have h2 := List.findSome?_eq_none_iff.mp h1 v (List.mem_finRange v)
  simp only [hcv, hadj, heq, and_self, ↓reduceIte] at h2
  cases h2

/-- A valid walk starting outside an edge-closed domain `done` stays completely outside `done`. -/
private theorem walk_disjoint_of_closed {n : Nat} {G : SimpleGraph (Fin n)}
    {done : Fin n → Option Nat}
    (hclosed : ∀ u v, done u ≠ none → G.Adj u v → done v ≠ none)
    {r v : Fin n} {p : List (Fin n)} (hp : ValidWalkFrom G r v p) (hr : done r = none) :
    done v = none := by
  rcases hp with ⟨hne, hhead, hlast, hstep⟩
  have hlen_pos : 0 < p.length := List.length_pos_of_ne_nil hne
  have hall : ∀ i (hi : i < p.length), done (p[i]'hi) = none := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h0 : p[0]'hi = r := by rw [← List.head_eq_getElem_zero hne]; exact hhead
      rw [h0]; exact hr
    | succ k ih =>
      intro hi
      have hk := ih (Nat.lt_of_succ_lt hi)
      have hadj := hstep k hi
      by_contra hne_none
      exact (hclosed _ _ hne_none (G.symm.symm _ _ hadj)) hk
  have hv_eq : p[p.length - 1]'(by omega) = v := by
    rw [← List.getLast_eq_getElem hne]; exact hlast
  rw [← hv_eq]
  exact hall (p.length - 1) (by omega)

/-- Invariant for `twoColorDriver`: `done` is a proper `2`-coloring on its domain, closed under
adjacency, and covers all vertices not yet remaining in `roots`. -/
private structure DriverInv {n : Nat} (G : SimpleGraph (Fin n))
    (roots : List (Fin n)) (done : Fin n → Option Nat) : Prop where
  val_lt : ∀ u c, done u = some c → c < 2
  proper : ∀ u v cu cv, done u = some cu → done v = some cv → G.Adj u v → cu ≠ cv
  closed : ∀ u v, done u ≠ none → G.Adj u v → done v ≠ none
  covered : ∀ u : Fin n, u ∉ roots → done u ≠ none

private def countDone {n : Nat} (done : Fin n → Option Nat) : Nat :=
  (Finset.univ.filter (fun v : Fin n => (done v).isSome)).card

private theorem countDone_le {n : Nat} (done : Fin n → Option Nat) : countDone done ≤ n := by
  dsimp [countDone]
  simpa [Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_univ (Finset.univ.filter (fun v : Fin n => (done v).isSome))

private theorem twoColorDriver_spec {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (roots : List (Fin n)) (done : Fin n → Option Nat) (steps : Nat)
    (hinv : DriverInv G roots done) :
    let res := twoColorDriver G roots done steps
    (∀ f, res.1 = .coloring f → IsProperColoring G 2 f) ∧
    (∀ C, res.1 = .oddCycle C → IsOddCycle G C) ∧
    res.2 ≤ steps + (n - countDone done) * (2 * n * n) := by
  induction roots generalizing done steps with
  | nil =>
    simp only [twoColorDriver]
    refine ⟨?_, fun _ h => (by cases h), Nat.le_add_right _ _⟩
    intro f hf
    have hfeq : (fun v => (done v).getD 0) = f := TwoColorResult.coloring.inj hf
    rw [← hfeq]
    constructor
    · intro u
      have hne := hinv.covered u (by simp)
      cases hdu : done u with
      | none => exact absurd hdu hne
      | some c => dsimp only; rw [hdu]; exact hinv.val_lt u c hdu
    · intro u v hadj
      have hneu := hinv.covered u (by simp)
      have hnev := hinv.covered v (by simp)
      cases hdu : done u with
      | none => exact absurd hdu hneu
      | some cu =>
        cases hdv : done v with
        | none => exact absurd hdv hnev
        | some cv => dsimp only; rw [hdu, hdv]; exact hinv.proper u v cu cv hdu hdv hadj
  | cons r rs ih =>
    simp only [twoColorDriver]
    cases hdr : done r with
    | some cr =>
      have hinv' : DriverInv G rs done :=
        ⟨hinv.val_lt, hinv.proper, hinv.closed, fun u hu => by
          by_cases hur : u = r
          · subst hur; rw [hdr]; simp
          · exact hinv.covered u (by simp [hur, hu])⟩
      exact ih done steps hinv'
    | none =>
      let initComp : Fin n → Option (List (Fin n)) := fun v => if v = r then some [r] else none
      have hinit_inv : BfsInv G r initComp [r] := by
        refine ⟨?_, ?_, List.nodup_singleton r, ?_⟩
        · intro v p hvp
          simp only [initComp] at hvp
          by_cases hvr : v = r
          · subst hvr
            simp only [↓reduceIte, Option.some.injEq] at hvp
            exact hvp ▸ validWalkFrom_singleton G v
          · simp [hvr] at hvp
        · intro u hu
          have hur : u = r := List.mem_singleton.mp hu
          subst hur; simp [initComp]
        · intro u _ hcu hu_not _
          simp only [initComp] at hcu
          split_ifs at hcu with hur
          · subst hur; exact absurd List.mem_cons_self hu_not
          · exact absurd rfl hcu
      have hinit_card : countReached initComp = 1 := by
        dsimp [countReached, initComp]
        have heq : Finset.univ.filter (fun v : Fin n => (if v = r then some [r] else none).isSome) =
            {r} := by
          ext v
          by_cases hvr : v = r <;> simp [hvr]
        rw [heq, Finset.card_singleton]
      have hnpos : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
      have hbfs := bfsExplore_spec G r n initComp [r] 0 hinit_inv (by omega)
      set comp := (bfsExplore G n initComp [r] 0).1
      set bfsSteps := (bfsExplore G n initComp [r] 0).2
      obtain ⟨hvalid, hmono_init, hcomp_closed, hbfs_steps⟩ := hbfs
      have hbfs_le : bfsSteps ≤ n * n := by
        have h1 : ([r].length + (n - countReached initComp)) = n := by
          simp [hinit_card]; omega
        rw [h1, Nat.zero_add] at hbfs_steps
        exact hbfs_steps
      have hcomp_r : comp r = some [r] := hmono_init r [r] (by simp [initComp])
      cases hconf : findOddConflict G comp with
      | some C =>
        refine ⟨fun _ h => (by cases h), ?_, ?_⟩
        · intro C' hC'
          have heq : C = C' := TwoColorResult.oddCycle.inj hC'
          exact heq ▸ findOddConflict_some hvalid hconf
        · have hlt_done : countDone done < n := by
            have hsub : Finset.univ.filter (fun v : Fin n => (done v).isSome) ⊆
                Finset.univ.erase r := by
              intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
              intro hvr; subst hvr; simp [hdr] at hv
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
              Fintype.card_fin] at hc
            dsimp [countDone]; omega
          have h1 : 1 * (2 * n * n) ≤ (n - countDone done) * (2 * n * n) :=
            Nat.mul_le_mul_right (2 * n * n) (by omega)
          have h2nn : 2 * n * n = n * n + n * n := by
            rw [Nat.mul_assoc, Nat.two_mul]
          show steps + bfsSteps + n * n ≤ steps + (n - countDone done) * (2 * n * n)
          omega
      | none =>
        let done' : Fin n → Option Nat := fun v =>
          match comp v with
          | some p => some ((p.length - 1) % 2)
          | none => done v
        have hcomp_disj_done : ∀ v p, comp v = some p → done v = none :=
          fun v p hcp => walk_disjoint_of_closed hinv.closed (hvalid v p hcp) hdr
        have hinv' : DriverInv G rs done' := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro u c hdu'
            dsimp only [done'] at hdu'
            cases hcu : comp u with
            | some p =>
              rw [hcu] at hdu'
              have hc : (p.length - 1) % 2 = c := Option.some.inj hdu'
              omega
            | none =>
              rw [hcu] at hdu'
              exact hinv.val_lt u c hdu'
          · intro u v cu cv hdu' hdv' hadj
            dsimp only [done'] at hdu' hdv'
            cases hcu : comp u with
            | some pu =>
              cases hcv : comp v with
              | some pv =>
                rw [hcu] at hdu'; rw [hcv] at hdv'
                have hcu_eq : (pu.length - 1) % 2 = cu := Option.some.inj hdu'
                have hcv_eq : (pv.length - 1) % 2 = cv := Option.some.inj hdv'
                have hpar := findOddConflict_none hconf hcu hcv hadj
                have hpu_pos : 0 < pu.length := by
                  rcases hvalid u pu hcu with ⟨hne, _, _, _⟩
                  exact List.length_pos_of_ne_nil hne
                have hpv_pos : 0 < pv.length := by
                  rcases hvalid v pv hcv with ⟨hne, _, _, _⟩
                  exact List.length_pos_of_ne_nil hne
                omega
              | none =>
                exfalso
                exact hcomp_closed u v (by show comp u ≠ none; rw [hcu]; simp) hadj hcv
            | none =>
              cases hcv : comp v with
              | some pv =>
                exfalso
                exact hcomp_closed v u (by show comp v ≠ none; rw [hcv]; simp)
                  (G.symm.symm _ _ hadj) hcu
              | none =>
                rw [hcu] at hdu'; rw [hcv] at hdv'
                exact hinv.proper u v cu cv hdu' hdv' hadj
          · intro u v hdu' hadj
            dsimp only [done'] at hdu' ⊢
            cases hcu : comp u with
            | some pu =>
              have hcv_ne : comp v ≠ none := hcomp_closed u v (by show comp u ≠ none; rw [hcu]; simp) hadj
              cases hcv : comp v with
              | none => exact absurd hcv hcv_ne
              | some pv => simp
            | none =>
              rw [hcu] at hdu'
              have hdv_ne := hinv.closed u v hdu' hadj
              cases hcv : comp v with
              | some pv => simp
              | none => exact hdv_ne
          · intro u hu
            dsimp only [done']
            by_cases hur : u = r
            · subst hur; rw [hcomp_r]; simp
            · cases hcu : comp u with
              | some _ => simp
              | none => exact hinv.covered u (by simp [hur, hu])
        have hcount_inc : countDone done + 1 ≤ countDone done' := by
          dsimp [countDone]
          have hsub : insert r (Finset.univ.filter (fun v : Fin n => (done v).isSome)) ⊆
              Finset.univ.filter (fun v : Fin n => (done' v).isSome) := by
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            rcases hv with rfl | hdv
            · simp [done', hcomp_r]
            · cases hcv : comp v with
              | some _ => simp [done', hcv]
              | none => simp [done', hcv, hdv]
          have hnotmem : r ∉ Finset.univ.filter (fun v : Fin n => (done v).isSome) := by
            simp [hdr]
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnotmem] at hc
          exact hc
        have hdone'_le : countDone done' ≤ n := countDone_le done'
        obtain ⟨h1, h2, h3⟩ := ih done' (steps + bfsSteps + n * n) hinv'
        refine ⟨h1, h2, ?_⟩
        have harith : (n - countDone done') * (2 * n * n) + 2 * n * n ≤
            (n - countDone done) * (2 * n * n) := by
          calc (n - countDone done') * (2 * n * n) + 2 * n * n
              = (n - countDone done' + 1) * (2 * n * n) := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ (n - countDone done) * (2 * n * n) :=
                Nat.mul_le_mul_right (2 * n * n) (by omega)
        have h2nn : 2 * n * n = n * n + n * n := by
          rw [Nat.mul_assoc, Nat.two_mul]
        exact Nat.le_trans h3 (by omega)

/-- **Exact `2`-Colorability Algorithm (`bipartiteTwoColor_correct`):**
`bipartiteTwoColor G` outputs a valid proper `2`-coloring whenever it returns `.coloring f`, and
outputs an explicit duplicate-free odd cycle certificate proving `¬ IsKColorable G 2` whenever it
returns `.oddCycle C`. -/
theorem bipartiteTwoColor_correct {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∀ f, bipartiteTwoColor G = .coloring f → IsProperColoring G 2 f) ∧
    (∀ C, bipartiteTwoColor G = .oddCycle C → IsOddCycle G C ∧ ¬ IsKColorable G 2) := by
  have hinit : DriverInv G (List.finRange n) (fun _ => none) :=
    ⟨fun _ _ h => (by cases h),
     fun _ _ _ _ h => (by cases h),
     fun _ _ h => absurd rfl h,
     fun u hu => absurd (List.mem_finRange u) hu⟩
  obtain ⟨h1, h2, _⟩ := twoColorDriver_spec G (List.finRange n) (fun _ => none) 0 hinit
  exact ⟨h1, fun C hC => ⟨h2 C hC, oddClosedWalk_not_twoColorable (h2 C hC).1⟩⟩

/-- Exact biconditional characterization of `2`-colorability via `bipartiteTwoColor`. -/
theorem bipartiteTwoColor_iff {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (IsKColorable G 2 ↔ ∃ f, bipartiteTwoColor G = .coloring f) ∧
    (¬ IsKColorable G 2 ↔ ∃ C, bipartiteTwoColor G = .oddCycle C) := by
  obtain ⟨hcol, hodd⟩ := bipartiteTwoColor_correct G
  constructor
  · constructor
    · intro h2
      cases hres : bipartiteTwoColor G with
      | coloring f => exact ⟨f, rfl⟩
      | oddCycle C => exact absurd h2 (hodd C hres).2
    · rintro ⟨f, hf⟩
      exact ⟨f, hcol f hf⟩
  · constructor
    · intro hnot
      cases hres : bipartiteTwoColor G with
      | coloring f => exact absurd ⟨f, hcol f hres⟩ hnot
      | oddCycle C => exact ⟨C, rfl⟩
    · rintro ⟨C, hC⟩
      exact (hodd C hC).2

/-- Polynomial elementary adjacency-inspection bound `bipartiteTwoColorSteps G ≤ 2 * n^3` (in fact
at most `2 * n * n` per connected component, hence `≤ 2 * n^3` across all components). -/
theorem bipartiteTwoColorSteps_le {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    bipartiteTwoColorSteps G ≤ 2 * n * n * n := by
  have hinit : DriverInv G (List.finRange n) (fun _ => none) :=
    ⟨fun _ _ h => (by cases h),
     fun _ _ _ _ h => (by cases h),
     fun _ _ h => absurd rfl h,
     fun u hu => absurd (List.mem_finRange u) hu⟩
  obtain ⟨_, _, hsteps⟩ := twoColorDriver_spec G (List.finRange n) (fun _ => none) 0 hinit
  dsimp [bipartiteTwoColorSteps, bipartiteTwoColorWithSteps]
  have hzero : countDone (fun _ : Fin n => (none : Option Nat)) = 0 := by
    simp [countDone]
  rw [hzero, Nat.sub_zero, Nat.zero_add] at hsteps
  have heq : n * (2 * n * n) = 2 * n * n * n := by
    rw [Nat.mul_comm n (2 * n * n)]
  omega

/-- Extract a proper `2`-coloring from `bipartiteTwoColor G`, falling back to `greedyColor G` if
`G` is non-bipartite. On every `2`-colorable graph this returns the BFS `2`-coloring. -/
def bipartiteTwoColorOrFallback {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Fin n → Nat :=
  match bipartiteTwoColor G with
  | .coloring f => f
  | .oddCycle _ => greedyColor G

/-- On every `2`-colorable graph, `bipartiteTwoColorOrFallback G` is a proper `2`-coloring. -/
theorem bipartiteTwoColorOrFallback_isProper {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (h2 : IsKColorable G 2) :
    IsProperColoring G 2 (bipartiteTwoColorOrFallback G) := by
  unfold bipartiteTwoColorOrFallback
  cases hres : bipartiteTwoColor G with
  | coloring f => exact (bipartiteTwoColor_correct G).1 f hres
  | oddCycle C => exact absurd h2 ((bipartiteTwoColor_correct G).2 C hres).2

end PNP.Wig83
