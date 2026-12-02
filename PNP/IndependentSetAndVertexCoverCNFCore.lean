/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GraphKColoringCNFCore

/-!
# Propositional Independent-Set & Vertex-Cover CNF Encodings, Duality, & Upper Bounds

Formalizes the canonical propositional Independent-Set and Vertex-Cover CNF encodings over
`SimpleGraphSpec n`, proves 100% choice-free semantic equivalence and complement duality, and
establishes both the general `O(n ^ k)` `DAGRes` upper bound and the sharp `(k - 1)`-clique-cover
polynomial-size `DAGRes` collapse:

1. **Graph Independent Sets, Vertex Covers, & Complement Duality (`Section 1`):**
   - Defines `IsIndSet G S`, `HasIndSet G k`, `HasInjIndSet G k`, `indNumber G` (`α(G)`),
     `IsVertexCover G C`, `HasVertexCover G s`, and `vertexCoverNumber G` (`τ(G)`).
   - Proves choice-free equivalence `hasIndSet_iff_hasInjIndSet`, exact complement duality
     `vertexCover_iff_indSet_complement` (`IsVertexCover G C ↔ IsIndSet G (Finset.univ \ C)`),
     `hasVertexCover_iff_hasIndSet_complement` (`HasIndSet G k ↔ HasVertexCover G (n - k)`), and
     Gallai's identity `indNumber_add_vertexCoverNumber` (`α(G) + τ(G) = n`).

2. **Propositional CNF Encodings (`Section 2`):**
   - `indSetCNF G k` over `k * n` selector variables `x_{i, v}` (`i ∈ Fin k`, `v ∈ Fin n`):
     slot-totality clauses `⋁_v x_{i, v}` and conflict clauses `¬x_{i, u} ∨ ¬x_{j, v}` (`i < j`
     whenever `u = v` or `G.adj u v = true`), plus the functional at-most-one variant
     `indSetFuncCNF G k`.
   - `vertexCoverDualCNF G s` over `(n - s) * n` variables via exact literal-polarity duality
     (`y_{i, v} = ¬x_{i, v}`), with positive conflict clauses `y_{i, u} ∨ y_{j, v}` and negative
     totality clauses `⋁_v ¬y_{i, v}`.
   - `vertexCoverCNF G s` over `n + (n - s) * n` variables combining explicit vertex-cover
     indicators `y_v` (monotone edge-cover clauses `y_u ∨ y_v` for `{u, v} ∈ E(G)`) with
     non-cover cardinality selectors `z_{i, v}` (`⋁_v z_{i, v}`, `¬z_{i, v} ∨ ¬y_v`,
     `¬z_{i, v} ∨ ¬z_{j, v}`).
   - Polynomial symbol-size bounds (`cnfSize_indSetCNF_le`, `cnfSize_indSetFuncCNF_le`,
     `cnfSize_vertexCoverCNF_le`) and width bounds (`cnfWidth_indSetCNF_le`).

3. **100% Choice-Free Semantic Equivalence & Proof Transformations (`Section 3`):**
   - `indSetCNF_sat_iff_exists_indSet`, `indSetFuncCNF_sat_iff_exists_indSet`,
     `indSetCNF_unsat_iff_alpha_lt_k`, `vertexCoverDualCNF_sat_iff_hasVertexCover`, and
     `vertexCoverCNF_sat_iff_hasVertexCover` — all proved without `Classical.choice`.
   - Size- and width-preserving `DAGRes` lifting (`dagResProof_indSet_to_func`) and exact
     polarity-flip isomorphisms (`dagResProof_flip`, `treeResProof_flip`) between
     `vertexCoverDualCNF G (n - k)` and `indSetCNF G k`.

4. **General `O(n ^ k)` Upper Bound & `(k - 1)`-Clique-Cover `DAGRes` Collapse (`Section 4`):**
   - Proves `indSetCNF_general_dagRes_ub`: whenever `¬ HasIndSet G k` (`α(G) < k`), `indSetCNF G k`
     admits a `DAGResProof` of width `≤ n + k` and size `≤ (n + 2) * (k + 1) * (n + 1) ^ k`.
   - Defines `HasCliqueCover G m` and the disjoint union of `m` cliques `cliqueUnionGraph n m`
     (complement of the complete `m`-partite Turán graph), proves `cliqueCover_no_indSet`, and
     constructs an explicit dynamic-programming `DAGResProof (indSetCNF G k)` of size
     `≤ 2 ^ k * (2 * k * n ^ 2 + 2 * n + 2)` (`cliqueCover_indSetCNF_dagRes_ub`), specializing at
     `k = 3` (disjoint union of `2` cliques) to `O(n ^ 2)` (`≤ 48 * n ^ 2 + 16 * n + 16`).

## References

- Paul Beame, Russell Impagliazzo, and Ashish Sabharwal (2007), *"The Resolution Complexity of
  Independent Sets and Vertex Covers in Random Graphs"*, *Computational Complexity*
  16(3):245–297 (`doi:10.1007/s00037-007-0230-0`; conf. *CCC 2001*).
- Eli Ben-Sasson and Avi Wigderson (2001), *"Short proofs are narrow — resolution made simple"*,
  *J. ACM* 48(2):149–169 (`doi:10.1145/375827.375835`).
- Olaf Beyersdorff, Nicola Galesi, and Massimo Lauria (2013), *"Parameterized complexity of DPLL
  search procedures"*, *ACM Trans. Comput. Logic* 14(3):Article 20.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.IndependentSetAndVertexCoverCNFCore

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.BussFregePHP (cnfSize)

/-! ## Section 1: Independent Sets, Vertex Covers, & Exact Complement Duality -/

/-- A vertex subset `S : Finset (Fin n)` is an independent set of `G` when no two vertices in `S`
are adjacent. -/
def IsIndSet {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.adj u v = false

/-- Decidability of `IsIndSet G S` for finite graphs. -/
instance instDecidableIsIndSet {n : Nat} (G : SimpleGraphSpec n) (S : Finset (Fin n)) :
    Decidable (IsIndSet G S) := by
  unfold IsIndSet
  infer_instance

/-- Every subset of an independent set is an independent set. -/
theorem isIndSet_subset {n : Nat} {G : SimpleGraphSpec n} {S T : Finset (Fin n)}
    (hsub : S ⊆ T) (hT : IsIndSet G T) : IsIndSet G S :=
  fun u hu v hv => hT u (hsub hu) v (hsub hv)

/-- Existence of a `k`-element independent set in `G`. -/
def HasIndSet {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ IsIndSet G S

/-- Existence of an injective map `f : Fin k → Fin n` whose image is an independent set in `G`. -/
def HasInjIndSet {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : Prop :=
  ∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ i j : Fin k, i ≠ j → G.adj (f i) (f j) = false

/-- Choice-free equivalence between subset independent sets (`HasIndSet G k`) and injective
independent sets (`HasInjIndSet G k`). -/
theorem hasIndSet_iff_hasInjIndSet {n k : Nat} (G : SimpleGraphSpec n) :
    HasIndSet G k ↔ HasInjIndSet G k := by
  constructor
  · rintro ⟨S, hcard, hind⟩
    let L : List (Fin n) := (List.finRange n).filter (fun v => decide (v ∈ S))
    have hnodup : L.Nodup := (List.nodup_finRange n).filter _
    have hmem : ∀ v : Fin n, v ∈ L ↔ v ∈ S := by
      intro v
      simp [L, List.mem_filter, List.mem_finRange]
    have htoFinset : L.toFinset = S := by
      ext v
      rw [List.mem_toFinset, hmem]
    have hlen : L.length = k := by
      have hc := List.toFinset_card_of_nodup hnodup
      rw [htoFinset, hcard] at hc
      exact hc.symm
    let f : Fin k → Fin n := fun i => L[i.val]'(by omega)
    have hfinj : Function.Injective f := by
      intro i j heq
      have hij : i.val = j.val :=
        (List.Nodup.getElem_inj_iff hnodup).mp heq
      exact Fin.ext hij
    refine ⟨f, hfinj, fun i j _ => ?_⟩
    have hi : f i ∈ S := (hmem (f i)).mp (List.getElem_mem _)
    have hj : f j ∈ S := (hmem (f j)).mp (List.getElem_mem _)
    exact hind (f i) hi (f j) hj
  · rintro ⟨f, hinj, hadj⟩
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro u hu v hv
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
      by_cases hij : i = j
      · subst hij; exact G.irrefl (f i)
      · exact hadj i j hij

/-- Monotonicity: if `G` has an independent set of size `k` and `m ≤ k`, then `G` has an
independent set of size `m`. -/
theorem hasIndSet_of_le {n m k : Nat} {G : SimpleGraphSpec n} (hmk : m ≤ k)
    (hk : HasIndSet G k) : HasIndSet G m := by
  rcases (hasIndSet_iff_hasInjIndSet G).mp hk with ⟨f, hinj, hadj⟩
  refine (hasIndSet_iff_hasInjIndSet G).mpr ⟨fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmk⟩, ?_, ?_⟩
  · intro i j heq
    have h : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hmk⟩ : Fin k) =
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ := hinj heq
    exact Fin.ext (congrArg (Fin.val : Fin k → Nat) h)
  · intro i j hne
    exact hadj _ _ (fun heq => hne (Fin.ext (congrArg (Fin.val : Fin k → Nat) heq)))

/-- Every independent set of `G : SimpleGraphSpec n` has cardinality at most `n`. -/
theorem hasIndSet_le_n {n k : Nat} {G : SimpleGraphSpec n} (hk : HasIndSet G k) : k ≤ n := by
  rcases hk with ⟨S, rfl, _⟩
  simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S

/-- Computable list of all independent subsets of `G`. -/
def allIndSets {n : Nat} (G : SimpleGraphSpec n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S => IsIndSet G S

/-- The independence number `α(G)`: maximum cardinality of an independent set in `G`. -/
def indNumber {n : Nat} (G : SimpleGraphSpec n) : Nat :=
  (allIndSets G).sup Finset.card

/-- Every independent set `S` satisfies `S.card ≤ indNumber G`. -/
theorem card_le_indNumber {n : Nat} {G : SimpleGraphSpec n} {S : Finset (Fin n)}
    (hS : IsIndSet G S) : S.card ≤ indNumber G := by
  refine Finset.le_sup (f := Finset.card) ?_
  simp [allIndSets, hS]

/-- There exists an independent set of cardinality exactly `indNumber G`. -/
theorem exists_indSet_card_eq_indNumber {n : Nat} (G : SimpleGraphSpec n) :
    HasIndSet G (indNumber G) := by
  have hne : (allIndSets G).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hu => by cases hu⟩⟩
  obtain ⟨S, hSmem, hSeq⟩ := Finset.exists_mem_eq_sup (allIndSets G) hne Finset.card
  simp only [allIndSets, Finset.mem_filter, Finset.mem_univ, true_and] at hSmem
  exact ⟨S, hSeq.symm, hSmem⟩

/-- `G` has a `k`-independent set iff `k ≤ indNumber G`. -/
theorem hasIndSet_iff_le_indNumber {n k : Nat} (G : SimpleGraphSpec n) :
    HasIndSet G k ↔ k ≤ indNumber G := by
  constructor
  · rintro ⟨S, rfl, hS⟩
    exact card_le_indNumber hS
  · intro hle
    exact hasIndSet_of_le hle (exists_indSet_card_eq_indNumber G)

/-- `G` has no `k`-independent set iff `indNumber G < k`. -/
theorem indNumber_lt_iff_not_hasIndSet {n k : Nat} (G : SimpleGraphSpec n) :
    indNumber G < k ↔ ¬ HasIndSet G k := by
  rw [hasIndSet_iff_le_indNumber]
  exact Nat.not_le.symm

/-- A vertex subset `C : Finset (Fin n)` is a vertex cover of `G` when every edge of `G` has at
least one endpoint in `C`. -/
def IsVertexCover {n : Nat} (G : SimpleGraphSpec n) (C : Finset (Fin n)) : Prop :=
  ∀ u v : Fin n, G.adj u v = true → u ∈ C ∨ v ∈ C

/-- Decidability of `IsVertexCover G C` for finite graphs. -/
instance instDecidableIsVertexCover {n : Nat} (G : SimpleGraphSpec n) (C : Finset (Fin n)) :
    Decidable (IsVertexCover G C) := by
  unfold IsVertexCover
  infer_instance

/-- Existence of a vertex cover of cardinality at most `s` in `G`. -/
def HasVertexCover {n : Nat} (G : SimpleGraphSpec n) (s : Nat) : Prop :=
  ∃ C : Finset (Fin n), C.card ≤ s ∧ IsVertexCover G C

/-- Exact complement duality: `C` is a vertex cover of `G` iff `Finset.univ \ C` is an independent
set of `G`. -/
theorem vertexCover_iff_indSet_complement {n : Nat} (G : SimpleGraphSpec n)
    (C : Finset (Fin n)) :
    IsVertexCover G C ↔ IsIndSet G (Finset.univ \ C) := by
  constructor
  · intro hvc u hu v hv
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hu hv
    cases hadj : G.adj u v with
    | false => rfl
    | true =>
        rcases hvc u v hadj with h | h
        · exact False.elim (hu h)
        · exact False.elim (hv h)
  · intro hind u v hadj
    by_cases hu : u ∈ C
    · exact Or.inl hu
    · by_cases hv : v ∈ C
      · exact Or.inr hv
      · exfalso
        have hf := hind u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)
          v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
        rw [hadj] at hf
        cases hf

/-- Reverse complement duality: `S` is an independent set of `G` iff `Finset.univ \ S` is a vertex
cover of `G`. -/
theorem indSet_iff_vertexCover_complement {n : Nat} (G : SimpleGraphSpec n)
    (S : Finset (Fin n)) :
    IsIndSet G S ↔ IsVertexCover G (Finset.univ \ S) := by
  rw [vertexCover_iff_indSet_complement]
  have hcompl : Finset.univ \ (Finset.univ \ S) = S := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  rw [hcompl]

/-- Exact size duality: for `k ≤ n`, `G` has a `k`-independent set iff `G` has an
`(n - k)`-vertex cover. -/
theorem hasVertexCover_iff_hasIndSet_complement {n k : Nat} (G : SimpleGraphSpec n) (hk : k ≤ n) :
    HasIndSet G k ↔ HasVertexCover G (n - k) := by
  constructor
  · rintro ⟨S, hcard, hind⟩
    refine ⟨Finset.univ \ S, ?_, (indSet_iff_vertexCover_complement G S).mp hind⟩
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
  · rintro ⟨C, hcard, hvc⟩
    have hind : IsIndSet G (Finset.univ \ C) := (vertexCover_iff_indSet_complement G C).mp hvc
    have hScard : k ≤ (Finset.univ \ C).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    exact hasIndSet_of_le hScard ⟨Finset.univ \ C, rfl, hind⟩

/-- Equivalent formulation indexed by cover budget `s`: `G` has an `s`-vertex cover iff `G` has an
`(n - s)`-independent set. -/
theorem hasVertexCover_iff_hasIndSet_sub {n s : Nat} (G : SimpleGraphSpec n) :
    HasVertexCover G s ↔ HasIndSet G (n - s) := by
  by_cases hs : s ≤ n
  · have h := hasVertexCover_iff_hasIndSet_complement G (k := n - s) (by omega)
    have hsub : n - (n - s) = s := by omega
    rw [hsub] at h
    exact h.symm
  · have h0 : n - s = 0 := by omega
    rw [h0]
    constructor
    · intro _
      exact ⟨∅, rfl, fun _ hu => by cases hu⟩
    · intro _
      refine ⟨Finset.univ, ?_, fun u _ _ => Or.inl (Finset.mem_univ u)⟩
      rw [Finset.card_univ, Fintype.card_fin]
      omega

/-- The vertex-cover number `τ(G) := n - α(G)`, equal to the minimum size of a vertex cover of
`G`. -/
def vertexCoverNumber {n : Nat} (G : SimpleGraphSpec n) : Nat :=
  n - indNumber G

/-- `G` has a vertex cover of size `≤ s` iff `vertexCoverNumber G ≤ s`. -/
theorem hasVertexCover_iff_vertexCoverNumber_le {n s : Nat} (G : SimpleGraphSpec n) :
    HasVertexCover G s ↔ vertexCoverNumber G ≤ s := by
  rw [hasVertexCover_iff_hasIndSet_sub, hasIndSet_iff_le_indNumber]
  have hle : indNumber G ≤ n := hasIndSet_le_n (exists_indSet_card_eq_indNumber G)
  dsimp only [vertexCoverNumber]
  omega

/-- Gallai's identity: `indNumber G + vertexCoverNumber G = n`. -/
theorem indNumber_add_vertexCoverNumber {n : Nat} (G : SimpleGraphSpec n) :
    indNumber G + vertexCoverNumber G = n := by
  have hle : indNumber G ≤ n := hasIndSet_le_n (exists_indSet_card_eq_indNumber G)
  dsimp only [vertexCoverNumber]
  omega

/-! ## Section 2: Canonical Propositional CNF Encodings -/

/-- Variable index `x_{i, v} ∈ Fin (k * n)` asserting that independent-set slot `i : Fin k`
selects vertex `v : Fin n`. -/
def indVar {k : Nat} (n : Nat) (i : Fin k) (v : Fin n) : Fin (k * n) :=
  ⟨i.val * n + v.val, by
    have hi : i.val + 1 ≤ k := i.isLt
    calc i.val * n + v.val < i.val * n + n := Nat.add_lt_add_left v.isLt _
      _ = (i.val + 1) * n := by rw [Nat.succ_mul]
      _ ≤ k * n := Nat.mul_le_mul_right n hi⟩

/-- Injectivity of `indVar n` in both slot and vertex coordinates. -/
theorem indVar_inj {k n : Nat} {i₁ i₂ : Fin k} {v₁ v₂ : Fin n}
    (h : indVar n i₁ v₁ = indVar n i₂ v₂) : i₁ = i₂ ∧ v₁ = v₂ := by
  have hval : i₁.val * n + v₁.val = i₂.val * n + v₂.val := congrArg Fin.val h
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) v₁.isLt
  have hdiv : (i₁.val * n + v₁.val) / n = (i₂.val * n + v₂.val) / n := congrArg (· / n) hval
  have hmod : (i₁.val * n + v₁.val) % n = (i₂.val * n + v₂.val) % n := congrArg (· % n) hval
  have hd1 : (i₁.val * n + v₁.val) / n = i₁.val := by
    rw [Nat.mul_comm i₁.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt v₁.isLt, Nat.add_zero]
  have hd2 : (i₂.val * n + v₂.val) / n = i₂.val := by
    rw [Nat.mul_comm i₂.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt v₂.isLt, Nat.add_zero]
  have hm1 : (i₁.val * n + v₁.val) % n = v₁.val := by
    rw [Nat.mul_comm i₁.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt v₁.isLt]
  have hm2 : (i₂.val * n + v₂.val) % n = v₂.val := by
    rw [Nat.mul_comm i₂.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt v₂.isLt]
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Decode a variable index `x : Fin (k * n)` back into its slot `i : Fin k` and vertex
`v : Fin n`. -/
def decodeIndVar {k n : Nat} (x : Fin (k * n)) : Fin k × Fin n :=
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hlt := x.isLt
    simp at hlt
  (⟨x.val / n, by
      by_contra hge
      have hle : k ≤ x.val / n := Nat.le_of_not_lt hge
      have hmul : k * n ≤ (x.val / n) * n := Nat.mul_le_mul_right n hle
      have hdm : (x.val / n) * n ≤ x.val := Nat.div_mul_le_self x.val n
      omega⟩,
   ⟨x.val % n, Nat.mod_lt x.val hn⟩)

/-- `decodeIndVar` is a left inverse to `indVar n`. -/
@[simp] theorem decodeIndVar_indVar {k n : Nat} (i : Fin k) (v : Fin n) :
    decodeIndVar (indVar n i v) = (i, v) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
  dsimp only [decodeIndVar, indVar]
  ext
  · simp only
    rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  · simp only
    rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]

/-- `decodeIndVar` is a right inverse to `indVar n`. -/
@[simp] theorem indVar_decodeIndVar {k n : Nat} (x : Fin (k * n)) :
    indVar n (decodeIndVar x).1 (decodeIndVar x).2 = x := by
  dsimp only [decodeIndVar, indVar]
  apply Fin.ext
  dsimp only
  rw [Nat.mul_comm (x.val / n) n]
  exact Nat.div_add_mod x.val n

/-- Slot-totality clause `⋁_{v ∈ Fin n} x_{i, v}` requiring slot `i` to select a vertex. -/
def indTotalityClause {k : Nat} (n : Nat) (i : Fin k) : Clause (k * n) :=
  (List.finRange n).map fun v => ⟨indVar n i v, true⟩

/-- Conflict clause `¬x_{i, u} ∨ ¬x_{j, v}` forbidding incompatible choices in slots `i` and `j`. -/
def indConflictClause {k : Nat} (n : Nat) (i j : Fin k) (u v : Fin n) : Clause (k * n) :=
  [⟨indVar n i u, false⟩, ⟨indVar n j v, false⟩]

/-- At-most-one clause `¬x_{i, u} ∨ ¬x_{i, v}` forbidding slot `i` from selecting two vertices. -/
def indAtMostOneClause {k : Nat} (n : Nat) (i : Fin k) (u v : Fin n) : Clause (k * n) :=
  [⟨indVar n i u, false⟩, ⟨indVar n i v, false⟩]

/-- All slot-totality clauses of `indSetCNF G k`. -/
def indSetTotalityClauses (n k : Nat) : CNF (k * n) :=
  (List.finRange k).map (indTotalityClause n)

/-- All cross-slot conflict clauses of `indSetCNF G k` (`i < j` and `u = v ∨ G.adj u v = true`). -/
def indSetConflictClauses {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : CNF (k * n) :=
  (List.finRange k).flatMap fun i =>
    ((List.finRange k).filter fun j => decide (i.val < j.val)).flatMap fun j =>
      (List.finRange n).flatMap fun u =>
        ((List.finRange n).filter fun v => decide (u = v) || G.adj u v).map fun v =>
          indConflictClause n i j u v

/-- All at-most-one clauses for the functional independent-set CNF (`u < v`). -/
def indSetAtMostOneClauses (n k : Nat) : CNF (k * n) :=
  (List.finRange k).flatMap fun i =>
    (List.finRange n).flatMap fun u =>
      ((List.finRange n).filter fun v => decide (u.val < v.val)).map fun v =>
        indAtMostOneClause n i u v

/-- Canonical `k`-independent-set CNF `indSetCNF G k` over `k * n` selector variables `x_{i, v}`:
slot-totality clauses `⋁_v x_{i, v}` plus conflict clauses `¬x_{i, u} ∨ ¬x_{j, v}` for `i < j`
whenever `u = v` or `{u, v} ∈ E(G)`. -/
def indSetCNF {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : CNF (k * n) :=
  indSetTotalityClauses n k ++ indSetConflictClauses G k

/-- Functional `k`-independent-set CNF `indSetFuncCNF G k` adding at-most-one clauses
`¬x_{i, u} ∨ ¬x_{i, v}` (`u < v`). -/
def indSetFuncCNF {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : CNF (k * n) :=
  indSetCNF G k ++ indSetAtMostOneClauses n k

/-- Every slot-totality clause belongs to `indSetCNF G k`. -/
theorem indTotalityClause_mem_indSetCNF {n k : Nat} (G : SimpleGraphSpec n) (i : Fin k) :
    indTotalityClause n i ∈ indSetCNF G k :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

/-- Every conflict clause (`i.val < j.val`, `u = v ∨ G.adj u v = true`) belongs to
`indSetCNF G k`. -/
theorem indConflictClause_mem_indSetCNF {n k : Nat} (G : SimpleGraphSpec n)
    {i j : Fin k} (hij : i.val < j.val) {u v : Fin n}
    (hconf : u = v ∨ G.adj u v = true) :
    indConflictClause n i j u v ∈ indSetCNF G k := by
  refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  refine List.mem_flatMap.mpr ⟨j, ?_, ?_⟩
  · simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
    exact hij
  · refine List.mem_flatMap.mpr ⟨u, List.mem_finRange u, ?_⟩
    refine List.mem_map.mpr ⟨v, ?_, rfl⟩
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true, decide_eq_true_eq]
    exact hconf

/-- Every at-most-one clause (`u.val < v.val`) belongs to `indSetFuncCNF G k`. -/
theorem indAtMostOneClause_mem_indSetFuncCNF {n k : Nat} (G : SimpleGraphSpec n)
    (i : Fin k) {u v : Fin n} (huv : u.val < v.val) :
    indAtMostOneClause n i u v ∈ indSetFuncCNF G k := by
  refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  refine List.mem_flatMap.mpr ⟨u, List.mem_finRange u, ?_⟩
  refine List.mem_map.mpr ⟨v, ?_, rfl⟩
  simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
  exact huv

/-- Exact characterization of clauses in `indSetCNF G k`. -/
theorem mem_indSetCNF_iff {n k : Nat} (G : SimpleGraphSpec n) (cl : Clause (k * n)) :
    cl ∈ indSetCNF G k ↔
      (∃ i : Fin k, cl = indTotalityClause n i) ∨
      (∃ i j : Fin k, ∃ u v : Fin n, i.val < j.val ∧ (u = v ∨ G.adj u v = true) ∧
        cl = indConflictClause n i j u v) := by
  constructor
  · intro h
    rcases List.mem_append.mp h with htot | hconf
    · rcases List.mem_map.mp htot with ⟨i, _, rfl⟩
      exact Or.inl ⟨i, rfl⟩
    · rcases List.mem_flatMap.mp hconf with ⟨i, _, h1⟩
      rcases List.mem_flatMap.mp h1 with ⟨j, hj, h2⟩
      rcases List.mem_flatMap.mp h2 with ⟨u, _, h3⟩
      rcases List.mem_map.mp h3 with ⟨v, hv, rfl⟩
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj
      simp only [List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
        decide_eq_true_eq] at hv
      exact Or.inr ⟨i, j, u, v, hj, hv, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, j, u, v, hij, hconf, rfl⟩)
    · exact indTotalityClause_mem_indSetCNF G i
    · exact indConflictClause_mem_indSetCNF G hij hconf

/-- Exact characterization of clauses in `indSetFuncCNF G k`. -/
theorem mem_indSetFuncCNF_iff {n k : Nat} (G : SimpleGraphSpec n) (cl : Clause (k * n)) :
    cl ∈ indSetFuncCNF G k ↔
      cl ∈ indSetCNF G k ∨
      (∃ i : Fin k, ∃ u v : Fin n, u.val < v.val ∧ cl = indAtMostOneClause n i u v) := by
  constructor
  · intro h
    rcases List.mem_append.mp h with hbase | hamo
    · exact Or.inl hbase
    · rcases List.mem_flatMap.mp hamo with ⟨i, _, h1⟩
      rcases List.mem_flatMap.mp h1 with ⟨u, _, h2⟩
      rcases List.mem_map.mp h2 with ⟨v, hv, rfl⟩
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hv
      exact Or.inr ⟨i, u, v, hv, rfl⟩
  · rintro (hbase | ⟨i, u, v, huv, rfl⟩)
    · exact List.mem_append_left _ hbase
    · exact indAtMostOneClause_mem_indSetFuncCNF G i huv

/-- Flip the polarity of a literal (`x ↦ ¬x`, `¬x ↦ x`). -/
def flipLit {N : Nat} (l : Lit N) : Lit N :=
  ⟨l.var, !l.sign⟩

/-- Flipping a literal twice is the identity. -/
@[simp] theorem flipLit_flipLit {N : Nat} (l : Lit N) : flipLit (flipLit l) = l := by
  cases l; simp [flipLit]

/-- Flip every literal in a clause. -/
def flipClause {N : Nat} (c : Clause N) : Clause N :=
  c.map flipLit

/-- Flipping a clause twice is the identity. -/
@[simp] theorem flipClause_flipClause {N : Nat} (c : Clause N) :
    flipClause (flipClause c) = c := by
  dsimp only [flipClause]
  rw [List.map_map]
  simp [Function.comp_def]

/-- Flip every clause in a CNF formula. -/
def flipCNF {N : Nat} (F : CNF N) : CNF N :=
  F.map flipClause

/-- Flipping a CNF formula twice is the identity. -/
@[simp] theorem flipCNF_flipCNF {N : Nat} (F : CNF N) :
    flipCNF (flipCNF F) = F := by
  dsimp only [flipCNF]
  rw [List.map_map]
  simp [Function.comp_def]

/-- Complement a Boolean assignment bitwise (`a ↦ ¬a`). -/
def flipAssign {N : Nat} (a : Assignment N) : Assignment N :=
  fun v => !(a v)

/-- Evaluating a flipped literal on `flipAssign a` equals evaluating the original literal on `a`. -/
@[simp] theorem eval_flipLit_flipAssign {N : Nat} (l : Lit N) (a : Assignment N) :
    (flipLit l).eval (flipAssign a) = l.eval a := by
  cases l with
  | mk v s =>
      cases s <;> cases h : a v <;> simp [flipLit, flipAssign, Lit.eval, h]

/-- Evaluating a flipped clause on `flipAssign a` equals evaluating the original clause on `a`. -/
@[simp] theorem eval_flipClause_flipAssign {N : Nat} (c : Clause N) (a : Assignment N) :
    (flipClause c).eval (flipAssign a) = c.eval a := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [flipClause, List.map_cons, Clause.eval, List.any_cons, eval_flipLit_flipAssign]
      exact congrArg (l.eval a || ·) ih

/-- Evaluating a flipped CNF on `flipAssign a` equals evaluating the original CNF on `a`. -/
@[simp] theorem eval_flipCNF_flipAssign {N : Nat} (F : CNF N) (a : Assignment N) :
    (flipCNF F).eval (flipAssign a) = F.eval a := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      simp only [flipCNF, List.map_cons, CNF.eval, List.all_cons, eval_flipClause_flipAssign]
      exact congrArg (c.eval a && ·) ih

/-- Polarity-dual vertex-cover CNF `vertexCoverDualCNF G s` over `(n - s) * n` variables
`y_{i, v} = ¬x_{i, v}`: positive edge/distinctness conflict clauses `y_{i, u} ∨ y_{j, v}` and
negative non-cover totality clauses `⋁_v ¬y_{i, v}`. -/
def vertexCoverDualCNF {n : Nat} (G : SimpleGraphSpec n) (s : Nat) : CNF ((n - s) * n) :=
  flipCNF (indSetCNF G (n - s))

/-- Vertex-indicator variable `y_v ∈ Fin (n + k * n)` in `vertexCoverCNF G s` asserting that
vertex `v : Fin n` belongs to the vertex cover. -/
def vcVertexVar {n k : Nat} (v : Fin n) : Fin (n + k * n) :=
  ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n (k * n))⟩

/-- Non-cover selector variable `z_{i, v} ∈ Fin (n + k * n)` in `vertexCoverCNF G s` asserting that
outside-cover slot `i : Fin k` selects vertex `v : Fin n`. -/
def vcSelVar {n k : Nat} (i : Fin k) (v : Fin n) : Fin (n + k * n) :=
  ⟨n + (indVar n i v).val, Nat.add_lt_add_left (indVar n i v).isLt n⟩

/-- `vcVertexVar` is injective. -/
theorem vcVertexVar_inj {n k : Nat} {u v : Fin n}
    (h : (vcVertexVar (k := k) u) = vcVertexVar v) : u = v :=
  Fin.ext (congrArg (Fin.val : Fin (n + k * n) → Nat) h)

/-- `vcSelVar` is injective in both slot and vertex coordinates. -/
theorem vcSelVar_inj {n k : Nat} {i₁ i₂ : Fin k} {u₁ u₂ : Fin n}
    (h : vcSelVar i₁ u₁ = vcSelVar i₂ u₂) : i₁ = i₂ ∧ u₁ = u₂ := by
  have hval : (indVar n i₁ u₁).val = (indVar n i₂ u₂).val := by
    have hv := congrArg Fin.val h
    dsimp only [vcSelVar] at hv
    omega
  exact indVar_inj (Fin.ext hval)

/-- Vertex-indicator variables and selector variables are disjoint. -/
theorem vcVertexVar_ne_vcSelVar {n k : Nat} (u : Fin n) (i : Fin k) (v : Fin n) :
    vcVertexVar (k := k) u ≠ vcSelVar i v := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [vcVertexVar, vcSelVar] at hv
  omega

/-- Monotone edge-coverage clause `y_u ∨ y_v` requiring at least one endpoint of `{u, v}` to be in
the vertex cover. -/
def vcEdgeClause {n k : Nat} (u v : Fin n) : Clause (n + k * n) :=
  [⟨vcVertexVar u, true⟩, ⟨vcVertexVar v, true⟩]

/-- Non-cover linking clause `¬z_{i, v} ∨ ¬y_v` enforcing that a vertex chosen as an outside-cover
witness is excluded from the vertex cover. -/
def vcLinkClause {n k : Nat} (i : Fin k) (v : Fin n) : Clause (n + k * n) :=
  [⟨vcSelVar i v, false⟩, ⟨vcVertexVar v, false⟩]

/-- Non-cover totality clause `⋁_{v ∈ Fin n} z_{i, v}` for outside-cover slot `i`. -/
def vcSelTotalityClause {n k : Nat} (i : Fin k) : Clause (n + k * n) :=
  (List.finRange n).map fun v => ⟨vcSelVar i v, true⟩

/-- Non-cover injectivity clause `¬z_{i, v} ∨ ¬z_{j, v}` forbidding two outside-cover slots from
selecting the same vertex. -/
def vcSelInjClause {n k : Nat} (i j : Fin k) (v : Fin n) : Clause (n + k * n) :=
  [⟨vcSelVar i v, false⟩, ⟨vcSelVar j v, false⟩]

/-- Explicit monotone edge-cover + cardinality vertex-cover CNF `vertexCoverCNF G s` over
`n + (n - s) * n` variables (`y_v` for `v ∈ Fin n` and `z_{i, v}` for `i ∈ Fin (n - s)`). -/
def vertexCoverCNF {n : Nat} (G : SimpleGraphSpec n) (s : Nat) : CNF (n + (n - s) * n) :=
  let k := n - s
  let edgeClauses : CNF (n + k * n) :=
    (orderedEdges G).map fun e => vcEdgeClause e.1 e.2
  let linkClauses : CNF (n + k * n) :=
    (List.finRange k).flatMap fun i =>
      (List.finRange n).map fun v => vcLinkClause i v
  let totClauses : CNF (n + k * n) :=
    (List.finRange k).map vcSelTotalityClause
  let injClauses : CNF (n + k * n) :=
    (List.finRange k).flatMap fun i =>
      ((List.finRange k).filter fun j => decide (i.val < j.val)).flatMap fun j =>
        (List.finRange n).map fun v => vcSelInjClause i j v
  edgeClauses ++ linkClauses ++ totClauses ++ injClauses

private theorem cnfSize_append_local {N : Nat} (c₁ c₂ : CNF N) :
    cnfSize (c₁ ++ c₂) = cnfSize c₁ + cnfSize c₂ := by
  induction c₁ with
  | nil => simp [cnfSize]
  | cons c cs ih => simp [cnfSize, ih, Nat.add_assoc]

private theorem cnfSize_le_of_all_len_local {N : Nat} (cnf : CNF N) (L : Nat)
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

private theorem length_flatMap_le_local {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (hB : ∀ x ∈ l, (f x).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hx := hB x List.mem_cons_self
      have hxs := ih fun y hy => hB y (List.mem_cons_of_mem _ hy)
      omega

/-- Width upper bound for `indSetCNF G k` (`max n 2`). -/
theorem cnfWidth_indSetCNF_le {n k : Nat} (G : SimpleGraphSpec n) :
    cnfWidth (indSetCNF G k) ≤ max n 2 := by
  refine cnfWidth_le_of_all fun cl hcl => ?_
  rcases (mem_indSetCNF_iff G cl).mp hcl with ⟨i, rfl⟩ | ⟨i, j, u, v, _, _, rfl⟩
  · calc clauseWidth (indTotalityClause n i)
        ≤ (indTotalityClause n i).length := length_dedupLits_le _
      _ = n := by simp [indTotalityClause, List.length_finRange]
      _ ≤ max n 2 := le_max_left n 2
  · calc clauseWidth (indConflictClause n i j u v)
        ≤ (indConflictClause n i j u v).length := length_dedupLits_le _
      _ = 2 := rfl
      _ ≤ max n 2 := le_max_right n 2

/-- Polynomial symbol-size upper bound for `indSetCNF G k`. -/
theorem cnfSize_indSetCNF_le {n k : Nat} (G : SimpleGraphSpec n) :
    cnfSize (indSetCNF G k) ≤ k * (n + 1) + 3 * k * k * n * n := by
  dsimp only [indSetCNF]
  rw [cnfSize_append_local]
  have h1 : cnfSize (indSetTotalityClauses n k) ≤ k * (n + 1) := by
    have hle := cnfSize_le_of_all_len_local (indSetTotalityClauses n k) n fun c hc => by
      rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
      simp [indTotalityClause, List.length_finRange]
    simpa [indSetTotalityClauses, List.length_finRange] using hle
  have h2 : cnfSize (indSetConflictClauses G k) ≤ 3 * k * k * n * n := by
    have hle := cnfSize_le_of_all_len_local (indSetConflictClauses G k) 2 fun c hc => by
      rcases List.mem_flatMap.mp hc with ⟨i, _, h1⟩
      rcases List.mem_flatMap.mp h1 with ⟨j, _, h2⟩
      rcases List.mem_flatMap.mp h2 with ⟨u, _, h3⟩
      rcases List.mem_map.mp h3 with ⟨v, _, rfl⟩
      simp [indConflictClause]
    have hlen : (indSetConflictClauses G k).length ≤ k * (k * (n * n)) := by
      dsimp only [indSetConflictClauses]
      refine le_trans (length_flatMap_le_local (List.finRange k) _ (k * (n * n)) fun i _ => ?_) ?_
      · refine le_trans (length_flatMap_le_local _ _ (n * n) fun j _ => ?_) ?_
        · refine le_trans (length_flatMap_le_local (List.finRange n) _ n fun u _ => ?_) ?_
          · rw [List.length_map]
            exact le_trans (List.length_filter_le _ _) (by simp)
          · simp [List.length_finRange]
        · exact Nat.mul_le_mul_right _ (le_trans (List.length_filter_le _ _) (by simp))
      · simp [List.length_finRange]
    calc cnfSize (indSetConflictClauses G k)
        ≤ (indSetConflictClauses G k).length * 3 := hle
      _ ≤ (k * (k * (n * n))) * 3 := Nat.mul_le_mul_right 3 hlen
      _ = 3 * k * k * n * n := by ring
  omega

/-- Polynomial symbol-size upper bound for `indSetFuncCNF G k`. -/
theorem cnfSize_indSetFuncCNF_le {n k : Nat} (G : SimpleGraphSpec n) :
    cnfSize (indSetFuncCNF G k) ≤ k * (n + 1) + 3 * k * k * n * n + 3 * k * n * n := by
  dsimp only [indSetFuncCNF]
  rw [cnfSize_append_local]
  have h1 := cnfSize_indSetCNF_le G (k := k)
  have h2 : cnfSize (indSetAtMostOneClauses n k) ≤ 3 * k * n * n := by
    have hle := cnfSize_le_of_all_len_local (indSetAtMostOneClauses n k) 2 fun c hc => by
      rcases List.mem_flatMap.mp hc with ⟨i, _, h1⟩
      rcases List.mem_flatMap.mp h1 with ⟨u, _, h2⟩
      rcases List.mem_map.mp h2 with ⟨v, _, rfl⟩
      simp [indAtMostOneClause]
    have hlen : (indSetAtMostOneClauses n k).length ≤ k * (n * n) := by
      dsimp only [indSetAtMostOneClauses]
      refine le_trans (length_flatMap_le_local (List.finRange k) _ (n * n) fun i _ => ?_) ?_
      · refine le_trans (length_flatMap_le_local (List.finRange n) _ n fun u _ => ?_) ?_
        · rw [List.length_map]
          exact le_trans (List.length_filter_le _ _) (by simp)
        · simp [List.length_finRange]
      · simp [List.length_finRange]
    calc cnfSize (indSetAtMostOneClauses n k)
        ≤ (indSetAtMostOneClauses n k).length * 3 := hle
      _ ≤ (k * (n * n)) * 3 := Nat.mul_le_mul_right 3 hlen
      _ = 3 * k * n * n := by ring
  omega

/-- Symbol-size preservation under literal polarity flipping. -/
theorem cnfSize_flipCNF {N : Nat} (F : CNF N) : cnfSize (flipCNF F) = cnfSize F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      simp only [flipCNF, List.map_cons, cnfSize, flipClause, List.length_map]
      rw [← flipCNF, ih]

/-- Polynomial symbol-size upper bound for `vertexCoverCNF G s`. -/
theorem cnfSize_vertexCoverCNF_le {n s : Nat} (G : SimpleGraphSpec n) :
    cnfSize (vertexCoverCNF G s) ≤
      3 * edgeCount G + 3 * (n - s) * n + (n - s) * (n + 1) + 3 * (n - s) * (n - s) * n := by
  dsimp only [vertexCoverCNF]
  rw [cnfSize_append_local, cnfSize_append_local, cnfSize_append_local]
  set k := n - s
  have h1 : cnfSize ((orderedEdges G).map fun e => vcEdgeClause (k := k) e.1 e.2) ≤
      3 * edgeCount G := by
    have hle := cnfSize_le_of_all_len_local
      ((orderedEdges G).map fun e => vcEdgeClause (k := k) e.1 e.2) 2 fun c hc => by
      rcases List.mem_map.mp hc with ⟨e, _, rfl⟩
      simp [vcEdgeClause]
    rw [List.length_map] at hle
    change cnfSize _ ≤ edgeCount G * 3 at hle
    omega
  have h2 : cnfSize ((List.finRange k).flatMap fun i =>
      (List.finRange n).map fun v => vcLinkClause i v) ≤ 3 * k * n := by
    have hle := cnfSize_le_of_all_len_local
      ((List.finRange k).flatMap fun i => (List.finRange n).map fun v => vcLinkClause i v) 2
      fun c hc => by
        rcases List.mem_flatMap.mp hc with ⟨i, _, h⟩
        rcases List.mem_map.mp h with ⟨v, _, rfl⟩
        simp [vcLinkClause]
    have hlen : ((List.finRange k).flatMap fun i =>
        (List.finRange n).map fun v => vcLinkClause i v).length ≤ k * n := by
      refine le_trans (length_flatMap_le_local (List.finRange k) _ n fun _ _ => ?_) ?_
      · simp [List.length_finRange]
      · simp [List.length_finRange]
    calc _ ≤ _ * 3 := hle
      _ ≤ (k * n) * 3 := Nat.mul_le_mul_right 3 hlen
      _ = 3 * k * n := by ring
  have h3 : cnfSize ((List.finRange k).map (vcSelTotalityClause (n := n) (k := k))) ≤
      k * (n + 1) := by
    have hle := cnfSize_le_of_all_len_local
      ((List.finRange k).map (vcSelTotalityClause (n := n) (k := k))) n fun c hc => by
      rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
      simp [vcSelTotalityClause, List.length_finRange]
    simpa [List.length_finRange] using hle
  have h4 : cnfSize ((List.finRange k).flatMap fun i =>
      ((List.finRange k).filter fun j => decide (i.val < j.val)).flatMap fun j =>
        (List.finRange n).map fun v => vcSelInjClause i j v) ≤ 3 * k * k * n := by
    let c4 : CNF (n + k * n) := (List.finRange k).flatMap fun i =>
      ((List.finRange k).filter fun j => decide (i.val < j.val)).flatMap fun j =>
        (List.finRange n).map fun v => vcSelInjClause i j v
    have hle : cnfSize c4 ≤ c4.length * 3 :=
      cnfSize_le_of_all_len_local c4 2 fun c hc => by
        rcases List.mem_flatMap.mp hc with ⟨i, _, ha⟩
        rcases List.mem_flatMap.mp ha with ⟨j, _, hb⟩
        rcases List.mem_map.mp hb with ⟨v, _, rfl⟩
        simp [vcSelInjClause]
    have hlen : c4.length ≤ k * (k * n) := by
      dsimp only [c4]
      refine le_trans (length_flatMap_le_local (List.finRange k) _ (k * n) fun i _ => ?_) ?_
      · refine le_trans (length_flatMap_le_local _ _ n fun j _ => ?_) ?_
        · simp [List.length_finRange]
        · exact Nat.mul_le_mul_right _ (le_trans (List.length_filter_le _ _) (by simp))
      · simp [List.length_finRange]
    calc cnfSize c4 ≤ c4.length * 3 := hle
      _ ≤ (k * (k * n)) * 3 := Nat.mul_le_mul_right 3 hlen
      _ = 3 * k * k * n := by ring
  omega

/-! ## Section 3: 100% Choice-Free Semantic Equivalence & Proof Transformations -/

/-- Canonical functional assignment induced by a map `f : Fin k → Fin n`: `x_{i, v} = true` iff
`f i = v`. -/
def indSetToAssign {n k : Nat} (f : Fin k → Fin n) : Assignment (k * n) :=
  fun x => decide (f (decodeIndVar x).1 = (decodeIndVar x).2)

/-- Evaluating `indSetToAssign f` on `indVar n i v` yields `decide (f i = v)`. -/
@[simp] theorem indSetToAssign_indVar {n k : Nat} (f : Fin k → Fin n) (i : Fin k) (v : Fin n) :
    indSetToAssign f (indVar n i v) = decide (f i = v) := by
  simp [indSetToAssign, decodeIndVar_indVar]

/-- Every slot-totality clause is satisfied by `indSetToAssign f`. -/
theorem indTotalityClause_eval_indSetToAssign {n k : Nat} (f : Fin k → Fin n) (i : Fin k) :
    (indTotalityClause n i).eval (indSetToAssign f) = true := by
  rw [Clause.eval_eq_true_iff]
  refine ⟨⟨indVar n i (f i), true⟩, List.mem_map.mpr ⟨f i, List.mem_finRange _, rfl⟩, ?_⟩
  simp [Lit.eval]

/-- Every at-most-one clause (`u ≠ v`) is satisfied by `indSetToAssign f`. -/
theorem indAtMostOneClause_eval_indSetToAssign {n k : Nat} (f : Fin k → Fin n)
    (i : Fin k) {u v : Fin n} (hne : u ≠ v) :
    (indAtMostOneClause n i u v).eval (indSetToAssign f) = true := by
  rw [Clause.eval_eq_true_iff]
  by_cases hu : f i = u
  · refine ⟨⟨indVar n i v, false⟩, by simp [indAtMostOneClause], ?_⟩
    have hv : f i ≠ v := fun heq => hne (hu.symm.trans heq)
    simp [Lit.eval, hv]
  · refine ⟨⟨indVar n i u, false⟩, by simp [indAtMostOneClause], ?_⟩
    simp [Lit.eval, hu]

/-- Any injective independent set `f : Fin k → Fin n` satisfies `indSetFuncCNF G k` (and hence
`indSetCNF G k`). -/
theorem indSetToAssign_satisfies_indSetFuncCNF {n k : Nat} {G : SimpleGraphSpec n}
    {f : Fin k → Fin n} (hinj : Function.Injective f)
    (hind : ∀ i j : Fin k, i ≠ j → G.adj (f i) (f j) = false) :
    (indSetFuncCNF G k).eval (indSetToAssign f) = true := by
  rw [CNF.eval_eq_true_iff]
  intro cl hcl
  rcases (mem_indSetFuncCNF_iff G cl).mp hcl with hbase | ⟨i, u, v, huv, rfl⟩
  · rcases (mem_indSetCNF_iff G cl).mp hbase with ⟨i, rfl⟩ | ⟨i, j, u, v, hij, hconf, rfl⟩
    · exact indTotalityClause_eval_indSetToAssign f i
    · rw [Clause.eval_eq_true_iff]
      by_cases hu : f i = u
      · refine ⟨⟨indVar n j v, false⟩, by simp [indConflictClause], ?_⟩
        have hv : f j ≠ v := by
          intro hfv
          have hne_ij : i ≠ j := fun h => Nat.ne_of_lt hij (congrArg Fin.val h)
          rcases hconf with rfl | hadj
          · exact hne_ij (hinj (hu.trans hfv.symm))
          · have hf := hind i j hne_ij
            rw [hu, hfv, hadj] at hf
            cases hf
        simp [Lit.eval, hv]
      · refine ⟨⟨indVar n i u, false⟩, by simp [indConflictClause], ?_⟩
        simp [Lit.eval, hu]
  · exact indAtMostOneClause_eval_indSetToAssign f i (fun h => Nat.ne_of_lt huv (congrArg Fin.val h))

/-- Choice-free helper extracting a witness `v : Fin n` with `p v = true` from an existence proof. -/
private def findFinWitness {n : Nat} (p : Fin n → Bool) (hex : ∃ v : Fin n, p v = true) :
    { v : Fin n // p v = true } :=
  let rec go : (L : List (Fin n)) → (∃ v ∈ L, p v = true) → { v : Fin n // p v = true }
    | [], h => False.elim (by rcases h with ⟨_, hm, _⟩; cases hm)
    | x :: xs, h =>
        if hx : p x = true then ⟨x, hx⟩
        else go xs (by
          rcases h with ⟨v, hv, hp⟩
          rcases List.mem_cons.mp hv with rfl | hxs
          · exact False.elim (hx hp)
          · exact ⟨v, hxs, hp⟩)
  go (List.finRange n) (by rcases hex with ⟨v, hp⟩; exact ⟨v, List.mem_finRange v, hp⟩)

/-- **Choice-Free Semantic Equivalence (`indSetCNF_sat_iff_exists_indSet`):**
`indSetCNF G k` is satisfiable iff `G` contains a `k`-element independent set (`HasIndSet G k`). -/
theorem indSetCNF_sat_iff_exists_indSet {n k : Nat} (G : SimpleGraphSpec n) :
    (∃ a : Assignment (k * n), (indSetCNF G k).eval a = true) ↔ HasIndSet G k := by
  rw [hasIndSet_iff_hasInjIndSet]
  constructor
  · rintro ⟨a, ha⟩
    have hcl := (CNF.eval_eq_true_iff _ _).mp ha
    have hex : ∀ i : Fin k, ∃ v : Fin n, a (indVar n i v) = true := by
      intro i
      have htot := hcl (indTotalityClause n i) (indTotalityClause_mem_indSetCNF G i)
      obtain ⟨l, hl_mem, hl_eval⟩ := (Clause.eval_eq_true_iff _ _).mp htot
      rcases List.mem_map.mp hl_mem with ⟨v, _, rfl⟩
      exact ⟨v, by simpa [Lit.eval] using hl_eval⟩
    let f : Fin k → Fin n := fun i => (findFinWitness (fun v => a (indVar n i v)) (hex i)).val
    have hf_true : ∀ i : Fin k, a (indVar n i (f i)) = true :=
      fun i => (findFinWitness (fun v => a (indVar n i v)) (hex i)).property
    have hno_conf : ∀ i j : Fin k, i ≠ j → ¬ (f i = f j ∨ G.adj (f i) (f j) = true) := by
      intro i j hne hconf
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hij | hji
      · have hc := hcl (indConflictClause n i j (f i) (f j))
          (indConflictClause_mem_indSetCNF G hij hconf)
        obtain ⟨l, hl_mem, hl_eval⟩ := (Clause.eval_eq_true_iff _ _).mp hc
        simp only [indConflictClause, List.mem_cons, List.not_mem_nil, or_false] at hl_mem
        rcases hl_mem with rfl | rfl
        · simp [Lit.eval, hf_true i] at hl_eval
        · simp [Lit.eval, hf_true j] at hl_eval
      · have hconf' : f j = f i ∨ G.adj (f j) (f i) = true := by
          rcases hconf with heq | hadj
          · exact Or.inl heq.symm
          · exact Or.inr (by rw [G.symm]; exact hadj)
        have hc := hcl (indConflictClause n j i (f j) (f i))
          (indConflictClause_mem_indSetCNF G hji hconf')
        obtain ⟨l, hl_mem, hl_eval⟩ := (Clause.eval_eq_true_iff _ _).mp hc
        simp only [indConflictClause, List.mem_cons, List.not_mem_nil, or_false] at hl_mem
        rcases hl_mem with rfl | rfl
        · simp [Lit.eval, hf_true j] at hl_eval
        · simp [Lit.eval, hf_true i] at hl_eval
    refine ⟨f, ?_, ?_⟩
    · intro i j heq
      by_contra hne
      exact hno_conf i j hne (Or.inl heq)
    · intro i j hne
      cases hadj : G.adj (f i) (f j) with
      | false => rfl
      | true => exact False.elim (hno_conf i j hne (Or.inr hadj))
  · rintro ⟨f, hinj, hind⟩
    refine ⟨indSetToAssign f, ?_⟩
    have hfunc := (CNF.eval_eq_true_iff _ _).mp (indSetToAssign_satisfies_indSetFuncCNF hinj hind)
    exact (CNF.eval_eq_true_iff _ _).mpr fun cl hcl => hfunc cl (List.mem_append_left _ hcl)

/-- Choice-free semantic equivalence for the functional at-most-one variant `indSetFuncCNF G k`. -/
theorem indSetFuncCNF_sat_iff_exists_indSet {n k : Nat} (G : SimpleGraphSpec n) :
    (∃ a : Assignment (k * n), (indSetFuncCNF G k).eval a = true) ↔ HasIndSet G k := by
  constructor
  · rintro ⟨a, ha⟩
    have hcl := (CNF.eval_eq_true_iff _ _).mp ha
    have hbase : (indSetCNF G k).eval a = true :=
      (CNF.eval_eq_true_iff _ _).mpr fun cl h => hcl cl (List.mem_append_left _ h)
    exact (indSetCNF_sat_iff_exists_indSet G).mp ⟨a, hbase⟩
  · intro h
    rcases (hasIndSet_iff_hasInjIndSet G).mp h with ⟨f, hinj, hind⟩
    exact ⟨indSetToAssign f, indSetToAssign_satisfies_indSetFuncCNF hinj hind⟩

/-- `indSetCNF G k` is unsatisfiable iff `indNumber G < k` (`α(G) < k`). -/
theorem indSetCNF_unsat_iff_alpha_lt_k {n k : Nat} (G : SimpleGraphSpec n) :
    (indSetCNF G k).Unsatisfiable ↔ indNumber G < k := by
  rw [indNumber_lt_iff_not_hasIndSet, ← indSetCNF_sat_iff_exists_indSet G]
  constructor
  · rintro hunsat ⟨a, ha⟩
    have hf := hunsat a
    rw [ha] at hf
    cases hf
  · intro hnot a
    cases h : (indSetCNF G k).eval a with
    | false => rfl
    | true => exact False.elim (hnot ⟨a, h⟩)

/-- `indSetFuncCNF G k` is unsatisfiable iff `indNumber G < k` (`α(G) < k`). -/
theorem indSetFuncCNF_unsat_iff_alpha_lt_k {n k : Nat} (G : SimpleGraphSpec n) :
    (indSetFuncCNF G k).Unsatisfiable ↔ indNumber G < k := by
  rw [indNumber_lt_iff_not_hasIndSet, ← indSetFuncCNF_sat_iff_exists_indSet G]
  constructor
  · rintro hunsat ⟨a, ha⟩
    have hf := hunsat a
    rw [ha] at hf
    cases hf
  · intro hnot a
    cases h : (indSetFuncCNF G k).eval a with
    | false => rfl
    | true => exact False.elim (hnot ⟨a, h⟩)

/-- Choice-free semantic equivalence for `vertexCoverDualCNF G s`: satisfiable iff `G` has a
vertex cover of size at most `s`. -/
theorem vertexCoverDualCNF_sat_iff_hasVertexCover {n s : Nat} (G : SimpleGraphSpec n) :
    (∃ a : Assignment ((n - s) * n), (vertexCoverDualCNF G s).eval a = true) ↔
      HasVertexCover G s := by
  rw [hasVertexCover_iff_hasIndSet_sub, ← indSetCNF_sat_iff_exists_indSet G]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨flipAssign a, ?_⟩
    have h := eval_flipCNF_flipAssign (indSetCNF G (n - s)) (flipAssign a)
    have hflip : flipAssign (flipAssign a) = a := by
      funext v; simp [flipAssign]
    rw [hflip] at h
    exact h.symm.trans ha
  · rintro ⟨a, ha⟩
    refine ⟨flipAssign a, ?_⟩
    exact (eval_flipCNF_flipAssign (indSetCNF G (n - s)) a).trans ha

/-- `vertexCoverDualCNF G s` is unsatisfiable iff `s < vertexCoverNumber G`. -/
theorem vertexCoverDualCNF_unsat_iff_not_hasVertexCover {n s : Nat} (G : SimpleGraphSpec n) :
    (vertexCoverDualCNF G s).Unsatisfiable ↔ ¬ HasVertexCover G s := by
  rw [← vertexCoverDualCNF_sat_iff_hasVertexCover G]
  constructor
  · rintro hunsat ⟨a, ha⟩
    have hf := hunsat a
    rw [ha] at hf
    cases hf
  · intro hnot a
    cases h : (vertexCoverDualCNF G s).eval a with
    | false => rfl
    | true => exact False.elim (hnot ⟨a, h⟩)

/-- Canonical assignment of `vertexCoverCNF G s` induced by an injective independent set
`f : Fin (n - s) → Fin n`: sets `y_v = true` iff `v` is not in the image of `f`, and
`z_{i, v} = true` iff `f i = v`. -/
def indSetToVCAssign {n s : Nat} (f : Fin (n - s) → Fin n) : Assignment (n + (n - s) * n) :=
  fun x =>
    if hx : x.val < n then
      decide (∀ i : Fin (n - s), f i ≠ ⟨x.val, hx⟩)
    else
      let y : Fin ((n - s) * n) := ⟨x.val - n, by omega⟩
      decide (f (decodeIndVar y).1 = (decodeIndVar y).2)

/-- Evaluating `indSetToVCAssign f` on `vcVertexVar v`. -/
@[simp] theorem indSetToVCAssign_vcVertexVar {n s : Nat} (f : Fin (n - s) → Fin n) (v : Fin n) :
    indSetToVCAssign f (vcVertexVar v) = decide (∀ i : Fin (n - s), f i ≠ v) := by
  by_cases h : ∀ i : Fin (n - s), f i ≠ v
  · simp [indSetToVCAssign, vcVertexVar, v.isLt, Fin.eta, h]
  · simp [indSetToVCAssign, vcVertexVar, v.isLt, Fin.eta, h]

/-- Evaluating `indSetToVCAssign f` on `vcSelVar i v`. -/
@[simp] theorem indSetToVCAssign_vcSelVar {n s : Nat} (f : Fin (n - s) → Fin n)
    (i : Fin (n - s)) (v : Fin n) :
    indSetToVCAssign f (vcSelVar i v) = decide (f i = v) := by
  have hnot : ¬ (n + (indVar n i v).val < n) := by omega
  simp [indSetToVCAssign, vcSelVar, hnot, decodeIndVar_indVar]

/-- **Choice-Free Semantic Equivalence (`vertexCoverCNF_sat_iff_hasVertexCover`):**
the explicit monotone edge-cover + cardinality CNF `vertexCoverCNF G s` is satisfiable iff `G`
admits a vertex cover of cardinality at most `s`. -/
theorem vertexCoverCNF_sat_iff_hasVertexCover {n s : Nat} (G : SimpleGraphSpec n) :
    (∃ a : Assignment (n + (n - s) * n), (vertexCoverCNF G s).eval a = true) ↔
      HasVertexCover G s := by
  rw [hasVertexCover_iff_hasIndSet_sub, hasIndSet_iff_hasInjIndSet]
  set k := n - s
  constructor
  · rintro ⟨a, ha⟩
    have hcl := (CNF.eval_eq_true_iff _ _).mp ha
    have hex : ∀ i : Fin k, ∃ v : Fin n, a (vcSelVar i v) = true := by
      intro i
      have hmem : vcSelTotalityClause i ∈ vertexCoverCNF G s := by
        dsimp only [vertexCoverCNF]
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
      obtain ⟨l, hl_mem, hl_eval⟩ := (Clause.eval_eq_true_iff _ _).mp (hcl _ hmem)
      rcases List.mem_map.mp hl_mem with ⟨v, _, rfl⟩
      exact ⟨v, by simpa [Lit.eval] using hl_eval⟩
    let f : Fin k → Fin n := fun i => (findFinWitness (fun v => a (vcSelVar i v)) (hex i)).val
    have hf_true : ∀ i : Fin k, a (vcSelVar i (f i)) = true :=
      fun i => (findFinWitness (fun v => a (vcSelVar i v)) (hex i)).property
    have hy_false : ∀ i : Fin k, a (vcVertexVar (k := k) (f i)) = false := by
      intro i
      have hmem : vcLinkClause i (f i) ∈ vertexCoverCNF G s := by
        dsimp only [vertexCoverCNF]
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
        refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
        exact List.mem_map.mpr ⟨f i, List.mem_finRange _, rfl⟩
      obtain ⟨l, hl_mem, hl_eval⟩ := (Clause.eval_eq_true_iff _ _).mp (hcl _ hmem)
      simp only [vcLinkClause, List.mem_cons, List.not_mem_nil, or_false] at hl_mem
      rcases hl_mem with rfl | rfl
      · simp [Lit.eval, hf_true i] at hl_eval
      · simpa [Lit.eval] using hl_eval
    have hfinj : Function.Injective f := by
      intro i j heq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hij | hji
      · have hmem : vcSelInjClause i j (f i) ∈ vertexCoverCNF G s := by
          dsimp only [vertexCoverCNF]
          refine List.mem_append_right _ ?_
          refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
          refine List.mem_flatMap.mpr ⟨j, ?_, ?_⟩
          · simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
            exact hij
          · exact List.mem_map.mpr ⟨f i, List.mem_finRange _, rfl⟩
        obtain ⟨l, hl_mem, hl_eval⟩ := (Clause.eval_eq_true_iff _ _).mp (hcl _ hmem)
        simp only [vcSelInjClause, List.mem_cons, List.not_mem_nil, or_false] at hl_mem
        rcases hl_mem with rfl | rfl
        · simp [Lit.eval, hf_true i] at hl_eval
        · rw [heq] at hl_eval
          simp [Lit.eval, hf_true j] at hl_eval
      · have hmem : vcSelInjClause j i (f j) ∈ vertexCoverCNF G s := by
          dsimp only [vertexCoverCNF]
          refine List.mem_append_right _ ?_
          refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
          refine List.mem_flatMap.mpr ⟨i, ?_, ?_⟩
          · simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
            exact hji
          · exact List.mem_map.mpr ⟨f j, List.mem_finRange _, rfl⟩
        obtain ⟨l, hl_mem, hl_eval⟩ := (Clause.eval_eq_true_iff _ _).mp (hcl _ hmem)
        simp only [vcSelInjClause, List.mem_cons, List.not_mem_nil, or_false] at hl_mem
        rcases hl_mem with rfl | rfl
        · simp [Lit.eval, hf_true j] at hl_eval
        · rw [← heq] at hl_eval
          simp [Lit.eval, hf_true i] at hl_eval
    refine ⟨f, hfinj, fun i j hne => ?_⟩
    cases hadj : G.adj (f i) (f j) with
    | false => rfl
    | true =>
        exfalso
        have hfne : f i ≠ f j := fun h => hne (hfinj h)
        rcases Nat.lt_or_gt_of_ne (fun h => hfne (Fin.ext h)) with hlt | hgt
        · have hmem : vcEdgeClause (k := k) (f i) (f j) ∈ vertexCoverCNF G s := by
            dsimp only [vertexCoverCNF]
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
            exact List.mem_map.mpr ⟨(f i, f j), (mem_orderedEdges_iff G _ _).mpr ⟨hlt, hadj⟩, rfl⟩
          obtain ⟨l, hl_mem, hl_eval⟩ := (Clause.eval_eq_true_iff _ _).mp (hcl _ hmem)
          simp only [vcEdgeClause, List.mem_cons, List.not_mem_nil, or_false] at hl_mem
          rcases hl_mem with rfl | rfl
          · simp [Lit.eval, hy_false i] at hl_eval
          · simp [Lit.eval, hy_false j] at hl_eval
        · have hadj' : G.adj (f j) (f i) = true := by rw [G.symm]; exact hadj
          have hmem : vcEdgeClause (k := k) (f j) (f i) ∈ vertexCoverCNF G s := by
            dsimp only [vertexCoverCNF]
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
            exact List.mem_map.mpr ⟨(f j, f i), (mem_orderedEdges_iff G _ _).mpr ⟨hgt, hadj'⟩, rfl⟩
          obtain ⟨l, hl_mem, hl_eval⟩ := (Clause.eval_eq_true_iff _ _).mp (hcl _ hmem)
          simp only [vcEdgeClause, List.mem_cons, List.not_mem_nil, or_false] at hl_mem
          rcases hl_mem with rfl | rfl
          · simp [Lit.eval, hy_false j] at hl_eval
          · simp [Lit.eval, hy_false i] at hl_eval
  · rintro ⟨f, hinj, hind⟩
    refine ⟨indSetToVCAssign f, (CNF.eval_eq_true_iff _ _).mpr fun cl hcl => ?_⟩
    dsimp only [vertexCoverCNF] at hcl
    rcases List.mem_append.mp hcl with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨⟨u, v⟩, huv, rfl⟩
          have hadj : G.adj u v = true := ((mem_orderedEdges_iff G u v).mp huv).2
          rw [Clause.eval_eq_true_iff]
          by_cases hu : ∀ i : Fin k, f i ≠ u
          · refine ⟨⟨vcVertexVar u, true⟩, by simp [vcEdgeClause], ?_⟩
            simp [Lit.eval, hu]
          · refine ⟨⟨vcVertexVar v, true⟩, by simp [vcEdgeClause], ?_⟩
            have hv : ∀ j : Fin k, f j ≠ v := by
              intro j hfv
              apply hu
              intro i hfu
              by_cases hij : i = j
              · subst hij
                rw [hfu.symm.trans hfv, G.irrefl v] at hadj
                cases hadj
              · have hf := hind i j hij
                rw [hfu, hfv, hadj] at hf
                cases hf
            simp [Lit.eval, hv]
        · rcases List.mem_flatMap.mp h2 with ⟨i, _, h2'⟩
          rcases List.mem_map.mp h2' with ⟨v, _, rfl⟩
          rw [Clause.eval_eq_true_iff]
          by_cases hv : f i = v
          · refine ⟨⟨vcVertexVar v, false⟩, by simp [vcLinkClause], ?_⟩
            have hnot : ¬ ∀ j : Fin (n - s), f j ≠ v := fun hall => hall i hv
            simp [Lit.eval, hnot]
          · refine ⟨⟨vcSelVar i v, false⟩, by simp [vcLinkClause], ?_⟩
            simp [Lit.eval, hv]
      · rcases List.mem_map.mp h3 with ⟨i, _, rfl⟩
        rw [Clause.eval_eq_true_iff]
        refine ⟨⟨vcSelVar i (f i), true⟩, List.mem_map.mpr ⟨f i, List.mem_finRange _, rfl⟩, ?_⟩
        simp [Lit.eval]
    · rcases List.mem_flatMap.mp h4 with ⟨i, _, h4a⟩
      rcases List.mem_flatMap.mp h4a with ⟨j, hj, h4b⟩
      rcases List.mem_map.mp h4b with ⟨v, _, rfl⟩
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj
      rw [Clause.eval_eq_true_iff]
      by_cases hi : f i = v
      · refine ⟨⟨vcSelVar j v, false⟩, by simp [vcSelInjClause], ?_⟩
        have hjv : f j ≠ v := fun hfv =>
          Nat.ne_of_lt hj (congrArg Fin.val (hinj (hi.trans hfv.symm)))
        simp [Lit.eval, hjv]
      · refine ⟨⟨vcSelVar i v, false⟩, by simp [vcSelInjClause], ?_⟩
        simp [Lit.eval, hi]

/-- `vertexCoverCNF G s` is unsatisfiable iff `¬ HasVertexCover G s`. -/
theorem vertexCoverCNF_unsat_iff_not_hasVertexCover {n s : Nat} (G : SimpleGraphSpec n) :
    (vertexCoverCNF G s).Unsatisfiable ↔ ¬ HasVertexCover G s := by
  rw [← vertexCoverCNF_sat_iff_hasVertexCover G]
  constructor
  · rintro hunsat ⟨a, ha⟩
    have hf := hunsat a
    rw [ha] at hf
    cases hf
  · intro hnot a
    cases h : (vertexCoverCNF G s).eval a with
    | false => rfl
    | true => exact False.elim (hnot ⟨a, h⟩)

/-- Every `DAGResProof (indSetCNF G k)` lifts directly to `DAGResProof (indSetFuncCNF G k)` with
identical `.size` and `.width`. -/
def dagResProof_indSet_to_func {n k : Nat} {G : SimpleGraphSpec n}
    (π : DAGResProof (indSetCNF G k)) : DAGResProof (indSetFuncCNF G k) where
  steps := π.steps
  valid := dagStepsValid_of_subset (fun _ hc => List.mem_append_left _ hc) π.valid
  nonempty := π.nonempty
  last_nil := π.last_nil

/-- `dagResProof_indSet_to_func` preserves both size and width verbatim. -/
theorem dagResProof_indSet_to_func_bounds {n k : Nat} {G : SimpleGraphSpec n}
    (π : DAGResProof (indSetCNF G k)) :
    (dagResProof_indSet_to_func π).size = π.size ∧
    (dagResProof_indSet_to_func π).width = π.width :=
  ⟨rfl, rfl⟩

/-- Flip all literals in a `DAGResStep`, swapping the positive and negative parents of every
resolution step so the flipped proof remains valid on `flipCNF F`. -/
def flipDAGResStep {N : Nat} : DAGResStep N → DAGResStep N
  | .axiomClause c => .axiomClause (flipClause c)
  | .weaken idx c => .weaken idx (flipClause c)
  | .resolve v iL iR c => .resolve v iR iL (flipClause c)

@[simp] private theorem flipDAGResStep_clause {N : Nat} (s : DAGResStep N) :
    (flipDAGResStep s).clause = flipClause s.clause := by
  cases s <;> rfl

private theorem flipLit_inj {N : Nat} {l₁ l₂ : Lit N} (h : flipLit l₁ = flipLit l₂) : l₁ = l₂ := by
  have h2 := congrArg flipLit h
  simpa using h2

private theorem mem_flipClause_iff {N : Nat} {l : Lit N} {c : Clause N} :
    l ∈ flipClause c ↔ flipLit l ∈ c := by
  dsimp only [flipClause]
  rw [List.mem_map]
  constructor
  · rintro ⟨l', hl', rfl⟩
    simpa using hl'
  · intro h
    exact ⟨flipLit l, h, flipLit_flipLit l⟩

private theorem dedupLits_flipClause {N : Nat} (c : Clause N) :
    dedupLits (flipClause c) = flipClause (dedupLits c) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [flipClause, List.map_cons, dedupLits]
      have hmem : memBool (flipLit l) (ls.map flipLit) = memBool l ls := by
        cases h : memBool l ls with
        | true =>
            have hm : l ∈ ls := by
              have := h
              dsimp only [memBool] at this
              obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp this
              exact (of_decide_eq_true hxy) ▸ hy
            dsimp only [memBool]
            exact List.any_eq_true.mpr ⟨flipLit l, List.mem_map.mpr ⟨l, hm, rfl⟩,
              decide_eq_true rfl⟩
        | false =>
            cases hm : memBool (flipLit l) (ls.map flipLit) with
            | false => rfl
            | true =>
                exfalso
                dsimp only [memBool] at hm
                obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp hm
                rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
                have heq : l = z := flipLit_inj (of_decide_eq_true hxy)
                have ht : memBool l ls = true := by
                  dsimp only [memBool]
                  exact List.any_eq_true.mpr ⟨z, hz, decide_eq_true heq⟩
                rw [ht] at h
                cases h
      rw [hmem]
      cases memBool l ls
      · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
        exact congrArg (flipLit l :: ·) ih
      · simp only [↓reduceIte]
        exact ih

/-- Clause width is invariant under literal polarity flipping. -/
@[simp] theorem clauseWidth_flipClause {N : Nat} (c : Clause N) :
    clauseWidth (flipClause c) = clauseWidth c := by
  dsimp only [clauseWidth]
  rw [dedupLits_flipClause, flipClause, List.length_map]

private theorem dagStepsValid_flip {N : Nat} {cnf : CNF N}
    (prev : List (Clause N)) (steps : List (DAGResStep N))
    (hv : dagStepsValid cnf prev steps = true) :
    dagStepsValid (flipCNF cnf) (prev.map flipClause) (steps.map flipDAGResStep) = true := by
  induction steps generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.map_cons, dagStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨?_, ?_⟩
      · cases s with
        | axiomClause c =>
            simp only [flipDAGResStep, DAGResStep.isValid, decide_eq_true_eq] at hv ⊢
            exact List.mem_map.mpr ⟨c, hv.1, rfl⟩
        | weaken idx c =>
            simp only [flipDAGResStep, DAGResStep.isValid] at hv ⊢
            rw [List.getElem?_map]
            cases hget : prev[idx]? with
            | none => rw [hget] at hv; cases hv.1
            | some c₀ =>
                rw [hget] at hv
                simp only [Option.map_some, flipClause, List.all_map, List.all_eq_true,
                  Function.comp_def, decide_eq_true_eq] at hv ⊢
                intro l hl
                exact decide_eq_true (List.mem_map.mpr ⟨l, hv.1 l hl, rfl⟩)
        | resolve v iL iR c =>
            simp only [flipDAGResStep, DAGResStep.isValid] at hv ⊢
            rw [List.getElem?_map, List.getElem?_map]
            cases hL : prev[iL]? with
            | none => rw [hL] at hv; cases hv.1
            | some cL =>
                cases hR : prev[iR]? with
                | none => rw [hL, hR] at hv; cases hv.1
                | some cR =>
                    rw [hL, hR] at hv
                    simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
                    refine ⟨⟨?_, ?_⟩, ?_⟩
                    · exact ⟨List.mem_map.mpr ⟨⟨v, false⟩, hv.1.1.1.2, rfl⟩,
                        List.mem_map.mpr ⟨⟨v, true⟩, hv.1.1.1.1, rfl⟩⟩
                    · simp only [flipClause, List.all_map, List.all_eq_true, Function.comp_def]
                      intro l hl
                      simp only [Bool.or_eq_true]
                      rcases (Bool.or_eq_true _ _).mp ((List.all_eq_true.mp hv.1.2) l hl) with
                        heq | hmem
                      · left; rw [of_decide_eq_true heq]; exact decide_eq_true rfl
                      · right; exact decide_eq_true (List.mem_map.mpr ⟨l, of_decide_eq_true hmem, rfl⟩)
                    · simp only [flipClause, List.all_map, List.all_eq_true, Function.comp_def]
                      intro l hl
                      simp only [Bool.or_eq_true]
                      rcases (Bool.or_eq_true _ _).mp ((List.all_eq_true.mp hv.1.1.2) l hl) with
                        heq | hmem
                      · left; rw [of_decide_eq_true heq]; exact decide_eq_true rfl
                      · right; exact decide_eq_true (List.mem_map.mpr ⟨l, of_decide_eq_true hmem, rfl⟩)
      · have hih := ih (prev ++ [s.clause]) hv.2
        simpa [List.map_append, flipDAGResStep_clause] using hih

private theorem dagStepsWidth_flip {N : Nat} (steps : List (DAGResStep N)) :
    dagStepsWidth (steps.map flipDAGResStep) = dagStepsWidth steps := by
  suffices h : ∀ (ss : List (DAGResStep N)) (init : Nat),
      (ss.map flipDAGResStep).foldl (fun m s => max m (clauseWidth s.clause)) init =
      ss.foldl (fun m s => max m (clauseWidth s.clause)) init from h steps 0
  intro ss
  induction ss with
  | nil => intro init; rfl
  | cons s ss ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons, flipDAGResStep_clause, clauseWidth_flipClause]
      exact ih _

/-- Polarity-flip isomorphism on `DAGResProof`: maps any `DAGResProof cnf` to a
`DAGResProof (flipCNF cnf)` of identical `.size` and `.width`. -/
def dagResProof_flip {N : Nat} {cnf : CNF N} (π : DAGResProof cnf) :
    DAGResProof (flipCNF cnf) where
  steps := π.steps.map flipDAGResStep
  valid := by simpa using dagStepsValid_flip [] π.steps π.valid
  nonempty := by
    cases h : π.steps with
    | nil => exact False.elim (π.nonempty h)
    | cons _ _ => simp
  last_nil := by
    rw [List.getLast_map, flipDAGResStep_clause, π.last_nil]
    rfl

/-- `dagResProof_flip` preserves both proof size and proof width verbatim. -/
theorem dagResProof_flip_bounds {N : Nat} {cnf : CNF N} (π : DAGResProof cnf) :
    (dagResProof_flip π).size = π.size ∧ (dagResProof_flip π).width = π.width := by
  refine ⟨?_, ?_⟩
  · simp [DAGResProof.size, dagResProof_flip]
  · simp [DAGResProof.width, dagResProof_flip, dagStepsWidth_flip]

private def castDAGResCNF {N : Nat} {F₁ F₂ : CNF N} (h : F₁ = F₂) (π : DAGResProof F₁) :
    DAGResProof F₂ := by
  subst h; exact π

private theorem castDAGResCNF_bounds {N : Nat} {F₁ F₂ : CNF N} (h : F₁ = F₂) (π : DAGResProof F₁) :
    (castDAGResCNF h π).size = π.size ∧ (castDAGResCNF h π).width = π.width := by
  subst h; exact ⟨rfl, rfl⟩

private def castFlippedIndSet {n m k : Nat} {G : SimpleGraphSpec n} (hm : m = k)
    (π : DAGResProof (flipCNF (indSetCNF G m))) : DAGResProof (indSetCNF G k) := by
  subst hm
  exact castDAGResCNF (flipCNF_flipCNF (indSetCNF G m)) (dagResProof_flip π)

private theorem castFlippedIndSet_bounds {n m k : Nat} {G : SimpleGraphSpec n} (hm : m = k)
    (π : DAGResProof (flipCNF (indSetCNF G m))) :
    (castFlippedIndSet hm π).size = π.size ∧ (castFlippedIndSet hm π).width = π.width := by
  subst hm
  dsimp only [castFlippedIndSet]
  have h1 := castDAGResCNF_bounds (flipCNF_flipCNF (indSetCNF G m)) (dagResProof_flip π)
  have h2 := dagResProof_flip_bounds π
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Exact size- and width-preserving translation from `DAGResProof (vertexCoverDualCNF G (n - k))`
to `DAGResProof (indSetCNF G k)` (when `k ≤ n`). -/
def dagResProof_vertexCoverDual_to_indSet {n k : Nat} {G : SimpleGraphSpec n} (hk : k ≤ n)
    (π : DAGResProof (vertexCoverDualCNF G (n - k))) : DAGResProof (indSetCNF G k) :=
  castFlippedIndSet (by omega : n - (n - k) = k) π

/-- `dagResProof_vertexCoverDual_to_indSet` preserves `.size` and `.width` verbatim. -/
theorem dagResProof_vertexCoverDual_to_indSet_bounds {n k : Nat} {G : SimpleGraphSpec n}
    (hk : k ≤ n) (π : DAGResProof (vertexCoverDualCNF G (n - k))) :
    (dagResProof_vertexCoverDual_to_indSet hk π).size = π.size ∧
    (dagResProof_vertexCoverDual_to_indSet hk π).width = π.width :=
  castFlippedIndSet_bounds (by omega : n - (n - k) = k) π

/-- Flip all literals in a `TreeResTree` derivation tree, swapping left and right children on
resolution nodes. -/
def flipTreeRes {N : Nat} : TreeResTree N → TreeResTree N
  | .leaf c => .leaf (flipClause c)
  | .resolve v c tL tR => .resolve v (flipClause c) (flipTreeRes tR) (flipTreeRes tL)

@[simp] private theorem flipTreeRes_rootClause {N : Nat} (t : TreeResTree N) :
    (flipTreeRes t).rootClause = flipClause t.rootClause := by
  cases t <;> rfl

@[simp] private theorem flipTreeRes_size {N : Nat} (t : TreeResTree N) :
    (flipTreeRes t).size = t.size := by
  induction t with
  | leaf _ => rfl
  | resolve v c tL tR ihL ihR =>
      simp only [flipTreeRes, TreeResTree.size, ihL, ihR]
      omega

@[simp] private theorem flipTreeRes_leaves {N : Nat} (t : TreeResTree N) :
    (flipTreeRes t).leaves = t.leaves := by
  induction t with
  | leaf _ => rfl
  | resolve v c tL tR ihL ihR =>
      simp only [flipTreeRes, TreeResTree.leaves, ihL, ihR]
      omega

@[simp] private theorem flipTreeRes_width {N : Nat} (t : TreeResTree N) :
    treeResWidth (flipTreeRes t) = treeResWidth t := by
  induction t with
  | leaf c => simp [flipTreeRes, treeResWidth]
  | resolve v c tL tR ihL ihR =>
      simp only [flipTreeRes, treeResWidth, clauseWidth_flipClause, ihL, ihR]
      omega

private theorem flipTreeRes_valid {N : Nat} {cnf : CNF N} (t : TreeResTree N)
    (hv : t.isValid cnf = true) : (flipTreeRes t).isValid (flipCNF cnf) = true := by
  induction t with
  | leaf c =>
      simp only [flipTreeRes, TreeResTree.isValid, decide_eq_true_eq] at hv ⊢
      exact List.mem_map.mpr ⟨c, hv, rfl⟩
  | resolve v c tL tR ihL ihR =>
      simp only [flipTreeRes, TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq,
        flipTreeRes_rootClause] at hv ⊢
      refine ⟨⟨⟨⟨⟨ihR hv.1.1.1.1.2, ihL hv.1.1.1.1.1⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact List.mem_map.mpr ⟨⟨v, false⟩, hv.1.1.2, rfl⟩
      · exact List.mem_map.mpr ⟨⟨v, true⟩, hv.1.1.1.2, rfl⟩
      · simp only [flipClause, List.all_map, List.all_eq_true, Function.comp_def]
        intro l hl
        simp only [Bool.or_eq_true]
        rcases (Bool.or_eq_true _ _).mp ((List.all_eq_true.mp hv.2) l hl) with heq | hmem
        · left; rw [of_decide_eq_true heq]; exact decide_eq_true rfl
        · right; exact decide_eq_true (List.mem_map.mpr ⟨l, of_decide_eq_true hmem, rfl⟩)
      · simp only [flipClause, List.all_map, List.all_eq_true, Function.comp_def]
        intro l hl
        simp only [Bool.or_eq_true]
        rcases (Bool.or_eq_true _ _).mp ((List.all_eq_true.mp hv.1.2) l hl) with heq | hmem
        · left; rw [of_decide_eq_true heq]; exact decide_eq_true rfl
        · right; exact decide_eq_true (List.mem_map.mpr ⟨l, of_decide_eq_true hmem, rfl⟩)

/-- Polarity-flip isomorphism on `TreeResProof`: maps any `TreeResProof cnf` to a
`TreeResProof (flipCNF cnf)` preserving `.size`, `.leaves`, and `treeResWidth` verbatim. -/
def treeResProof_flip {N : Nat} {cnf : CNF N} (t : TreeResProof cnf) :
    TreeResProof (flipCNF cnf) where
  tree := flipTreeRes t.tree
  valid := flipTreeRes_valid t.tree t.valid
  root_nil := by rw [flipTreeRes_rootClause, t.root_nil]; rfl

/-- `treeResProof_flip` preserves `.size`, `.leaves`, and `treeResWidth` verbatim. -/
theorem treeResProof_flip_bounds {N : Nat} {cnf : CNF N} (t : TreeResProof cnf) :
    (treeResProof_flip t).tree.size = t.tree.size ∧
    (treeResProof_flip t).tree.leaves = t.tree.leaves ∧
    treeResWidth (treeResProof_flip t).tree = treeResWidth t.tree :=
  ⟨flipTreeRes_size t.tree, flipTreeRes_leaves t.tree, flipTreeRes_width t.tree⟩

/-! ## Section 4: General `O(n ^ k)` Upper Bound & `(k - 1)`-Clique-Cover `DAGRes` Collapse -/

private theorem dagStepsValid_append {N : Nat} {cnf : CNF N} (prev : List (Clause N))
    (s₁ s₂ : List (DAGResStep N)) :
    dagStepsValid cnf prev (s₁ ++ s₂) =
      (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [dagStepsValid]
  | cons s ss ih =>
      simp only [List.cons_append, dagStepsValid, Bool.and_assoc, List.map_cons]
      rw [ih (prev ++ [s.clause]), List.append_assoc, List.singleton_append]

private theorem dagStepsValid_append_one {N : Nat} {cnf : CNF N} {steps : List (DAGResStep N)}
    {st : DAGResStep N} (hv : dagStepsValid cnf [] steps = true)
    (hst : st.isValid cnf (steps.map DAGResStep.clause) = true) :
    dagStepsValid cnf [] (steps ++ [st]) = true := by
  rw [dagStepsValid_append, List.nil_append, hv]
  simp [dagStepsValid, hst]

private def HasClauseAt {N : Nat} (steps : List (DAGResStep N)) (c : Clause N) : Prop :=
  let cs := steps.map DAGResStep.clause
  ∃ idx : Nat, cs[idx]? = some c

private theorem getElem?_some_lt {α : Type} {l : List α} {idx : Nat} {x : α}
    (h : l[idx]? = some x) : idx < l.length := by
  rcases Nat.lt_or_ge idx l.length with hlt | hge
  · exact hlt
  · rw [List.getElem?_eq_none hge] at h
    cases h

private theorem hasClauseAt_append_left {N : Nat} {s₁ s₂ : List (DAGResStep N)} {c : Clause N}
    (h : HasClauseAt s₁ c) : HasClauseAt (s₁ ++ s₂) c := by
  obtain ⟨idx, hidx⟩ := h
  have hlt : idx < (s₁.map DAGResStep.clause).length := getElem?_some_lt hidx
  refine ⟨idx, ?_⟩
  rw [List.map_append, List.getElem?_append_left hlt, hidx]

private theorem hasClauseAt_append_singleton {N : Nat} (steps : List (DAGResStep N))
    (st : DAGResStep N) : HasClauseAt (steps ++ [st]) st.clause := by
  refine ⟨steps.length, ?_⟩
  rw [List.map_append, List.map_singleton, List.getElem?_append_right (by simp)]
  simp

private theorem hasClauseAt_append_pair_second {N : Nat} (steps : List (DAGResStep N))
    (s₁ s₂ : DAGResStep N) : HasClauseAt (steps ++ [s₁, s₂]) s₂.clause := by
  have h : steps ++ [s₁, s₂] = (steps ++ [s₁]) ++ [s₂] := by simp [List.append_assoc]
  rw [h]
  exact hasClauseAt_append_singleton (steps ++ [s₁]) s₂

private theorem sum_range_choose_eq_two_pow (m : Nat) :
    ∑ j ∈ Finset.range (m + 1), Nat.choose m j = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hsplit : ∑ j ∈ Finset.range (m + 2), Nat.choose (m + 1) j =
          (∑ j ∈ Finset.range (m + 1), Nat.choose (m + 1) (j + 1)) + Nat.choose (m + 1) 0 :=
        Finset.sum_range_succ' (fun j => Nat.choose (m + 1) j) (m + 1)
      rw [hsplit, Nat.choose_zero_right]
      have hrec : ∑ j ∈ Finset.range (m + 1), Nat.choose (m + 1) (j + 1) =
          (∑ j ∈ Finset.range (m + 1), Nat.choose m j) +
          (∑ j ∈ Finset.range (m + 1), Nat.choose m (j + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Nat.choose_succ_succ m j
      have hshift : (∑ j ∈ Finset.range (m + 1), Nat.choose m (j + 1)) + 1 =
          ∑ j ∈ Finset.range (m + 1), Nat.choose m j := by
        have h1 := Finset.sum_range_succ' (fun j => Nat.choose m j) (m + 1)
        have h2 := Finset.sum_range_succ (fun j => Nat.choose m j) (m + 1)
        have hzero : Nat.choose m (m + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)
        rw [hzero, Nat.add_zero] at h2
        rw [Nat.choose_zero_right] at h1
        exact h1.symm.trans h2
      rw [hrec]
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; ring
      omega

/-- Helper lemma: given a valid prefix `steps₀` containing `L.map pos ++ target` and for every
`v ∈ L` the clause `⟨v, false⟩ :: target`, resolve away all `v ∈ L` in exactly `L.length` steps. -/
private theorem resolve_pos_list {N : Nat} {cnf : CNF N}
    (L : List (Fin N)) (target : Clause N) (steps₀ : List (DAGResStep N))
    (hv₀ : dagStepsValid cnf [] steps₀ = true)
    (hbase : HasClauseAt steps₀ (L.map (fun v => ⟨v, true⟩) ++ target))
    (hneg : ∀ v ∈ L, HasClauseAt steps₀ (⟨v, false⟩ :: target)) :
    ∃ extra : List (DAGResStep N),
      extra.length = L.length ∧
      dagStepsValid cnf [] (steps₀ ++ extra) = true ∧
      (∀ s ∈ extra, clauseWidth s.clause ≤ L.length + target.length) ∧
      HasClauseAt (steps₀ ++ extra) target := by
  induction L generalizing steps₀ with
  | nil =>
      refine ⟨[], rfl, by simpa using hv₀, ?_, ?_⟩
      · intro _ h; cases h
      · simpa using hbase
  | cons v vs ih =>
      obtain ⟨iL, hiL⟩ := hbase
      obtain ⟨iR, hiR⟩ := hneg v List.mem_cons_self
      let cMid : Clause N := vs.map (fun u => ⟨u, true⟩) ++ target
      let st : DAGResStep N := DAGResStep.resolve v iL iR cMid
      have hst_valid : st.isValid cnf (steps₀.map DAGResStep.clause) = true := by
        simp only [st, DAGResStep.isValid, hiL, hiR, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · exact List.mem_append_left _ List.mem_cons_self
        · exact List.mem_cons_self
        · rw [List.all_eq_true]
          intro l hl
          simp only [List.map_cons, List.cons_append, List.mem_cons] at hl
          rcases hl with rfl | hrest
          · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
          · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true hrest))
        · rw [List.all_eq_true]
          intro l hl
          rcases List.mem_cons.mp hl with rfl | hrest
          · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
          · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true (List.mem_append_right _ hrest)))
      have hv1 : dagStepsValid cnf [] (steps₀ ++ [st]) = true :=
        dagStepsValid_append_one hv₀ hst_valid
      have hmid_mem : HasClauseAt (steps₀ ++ [st]) cMid :=
        hasClauseAt_append_singleton steps₀ st
      have hneg' : ∀ u ∈ vs, HasClauseAt (steps₀ ++ [st]) (⟨u, false⟩ :: target) :=
        fun u hu => hasClauseAt_append_left (hneg u (List.mem_cons_of_mem _ hu))
      obtain ⟨extra', hlen', hv', hw', hfin⟩ := ih (steps₀ ++ [st]) hv1 hmid_mem hneg'
      refine ⟨st :: extra', ?_, ?_, ?_, ?_⟩
      · simp [hlen']
      · simpa [List.append_assoc] using hv'
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hmem
        · calc clauseWidth cMid ≤ cMid.length := length_dedupLits_le _
            _ = vs.length + target.length := by simp [cMid]
            _ ≤ (v :: vs).length + target.length := by simp
        · exact le_trans (hw' s hmem) (by simp)
      · simpa [List.append_assoc] using hfin

/-- Backward-search `DAGRes` derivation of the negative partial-assignment clause
`negPrefClause pref` (asserting that slots `0, ..., d - 1` cannot simultaneously pick `pref`). -/
private def negPrefClause {n k : Nat} (d : Nat) (hd : d ≤ k) (pref : Fin d → Fin n) :
    Clause (k * n) :=
  (List.finRange d).map fun j => ⟨indVar n ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩ (pref j), false⟩

private theorem negPrefClause_length {n k : Nat} (d : Nat) (hd : d ≤ k) (pref : Fin d → Fin n) :
    (negPrefClause d hd pref).length = d := by
  simp [negPrefClause, List.length_finRange]

private theorem indSet_backward_derive {n k : Nat} (G : SimpleGraphSpec n)
    (hno : ¬ HasIndSet G k) :
    ∀ (rem : Nat) (d : Nat) (hd : d + rem = k) (pref : Fin d → Fin n)
      (steps₀ : List (DAGResStep (k * n))),
      dagStepsValid (indSetCNF G k) [] steps₀ = true →
      ∃ extra : List (DAGResStep (k * n)),
        extra.length ≤ (n + 2) * (rem + 1) * (n + 1) ^ rem ∧
        dagStepsValid (indSetCNF G k) [] (steps₀ ++ extra) = true ∧
        (∀ s ∈ extra, clauseWidth s.clause ≤ n + k) ∧
        HasClauseAt (steps₀ ++ extra) (negPrefClause d (by omega) pref) := by
  intro rem
  induction rem with
  | zero =>
      intro d hd pref steps₀ hv₀
      have hdk : d = k := by omega
      subst hdk
      have hconf : ∃ a b : Fin d, a.val < b.val ∧ (pref a = pref b ∨ G.adj (pref a) (pref b) = true) := by
        by_contra hnone
        apply hno
        refine (hasIndSet_iff_hasInjIndSet G).mpr ⟨pref, ?_, ?_⟩
        · intro a b heq
          by_contra hne
          rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · exact hnone ⟨a, b, hlt, Or.inl heq⟩
          · exact hnone ⟨b, a, hgt, Or.inl heq.symm⟩
        · intro a b hne
          cases hadj : G.adj (pref a) (pref b) with
          | false => rfl
          | true =>
              exfalso
              rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
              · exact hnone ⟨a, b, hlt, Or.inr hadj⟩
              · exact hnone ⟨b, a, hgt, Or.inr (by rw [G.symm]; exact hadj)⟩
      obtain ⟨a, b, hab, hpair⟩ := hconf
      let ax := indConflictClause n a b (pref a) (pref b)
      let tgt := negPrefClause d (Nat.le_refl d) pref
      let s1 : DAGResStep (d * n) := DAGResStep.axiomClause ax
      let s2 : DAGResStep (d * n) := DAGResStep.weaken steps₀.length tgt
      have hs1_v : s1.isValid (indSetCNF G d) (steps₀.map DAGResStep.clause) = true := by
        simp only [s1, DAGResStep.isValid, decide_eq_true_eq]
        exact indConflictClause_mem_indSetCNF G hab hpair
      have hs2_v : s2.isValid (indSetCNF G d) ((steps₀ ++ [s1]).map DAGResStep.clause) = true := by
        simp only [s2, DAGResStep.isValid]
        rw [List.map_append, List.map_singleton, List.getElem?_append_right (by simp)]
        simp only [List.length_map, Nat.sub_self, List.getElem?_cons_zero, s1, DAGResStep.clause]
        rw [List.all_eq_true]
        intro l hl
        simp only [ax, indConflictClause, List.mem_cons, List.not_mem_nil, or_false] at hl
        rw [decide_eq_true_eq]
        rcases hl with rfl | rfl
        · exact List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
        · exact List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩
      have hv1 : dagStepsValid (indSetCNF G d) [] (steps₀ ++ [s1]) = true :=
        dagStepsValid_append_one hv₀ hs1_v
      have hv2 : dagStepsValid (indSetCNF G d) [] (steps₀ ++ [s1, s2]) = true := by
        simpa [List.append_assoc] using dagStepsValid_append_one hv1 hs2_v
      refine ⟨[s1, s2], ?_, hv2, ?_, ?_⟩
      · simp
      · intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · calc clauseWidth ax ≤ ax.length := length_dedupLits_le _
            _ = 2 := rfl
            _ ≤ n + d := by
                have hd2 : 2 ≤ d := by omega
                omega
        · calc clauseWidth tgt ≤ tgt.length := length_dedupLits_le _
            _ = d := negPrefClause_length d (Nat.le_refl d) pref
            _ ≤ n + d := Nat.le_add_left d n
      · exact hasClauseAt_append_pair_second steps₀ s1 s2
  | succ rem ih =>
      intro d hd pref steps₀ hv₀
      let slot : Fin k := ⟨d, by omega⟩
      let extPref : Fin n → (Fin (d + 1) → Fin n) := fun v j =>
        if hj : j.val < d then pref ⟨j.val, hj⟩ else v
      have hbuild : ∀ (vs : List (Fin n)) (cur : List (DAGResStep (k * n))),
          dagStepsValid (indSetCNF G k) [] cur = true →
          ∃ ext : List (DAGResStep (k * n)),
            ext.length ≤ vs.length * ((n + 2) * (rem + 1) * (n + 1) ^ rem + 1) ∧
            dagStepsValid (indSetCNF G k) [] (cur ++ ext) = true ∧
            (∀ s ∈ ext, clauseWidth s.clause ≤ n + k) ∧
            ∀ v ∈ vs, HasClauseAt (cur ++ ext)
              (⟨indVar n slot v, false⟩ :: negPrefClause d (by omega) pref) := by
        intro vs
        induction vs with
        | nil =>
            intro cur hcur
            refine ⟨[], by simp, by simpa using hcur, ?_, ?_⟩
            · intro _ h; cases h
            · intro _ h; cases h
        | cons v vs' ihv =>
            intro cur hcur
            obtain ⟨e1, he1_len, he1_v, he1_w, idx1, hidx1⟩ :=
              ih (d + 1) (by omega) (extPref v) cur hcur
            let cChild := ⟨indVar n slot v, false⟩ :: negPrefClause d (by omega) pref
            let sw : DAGResStep (k * n) := DAGResStep.weaken idx1 cChild
            have hsw_v : sw.isValid (indSetCNF G k) ((cur ++ e1).map DAGResStep.clause) = true := by
              simp only [sw, DAGResStep.isValid, hidx1]
              rw [List.all_eq_true]
              intro l hl
              rcases List.mem_map.mp hl with ⟨j, _, rfl⟩
              rw [decide_eq_true_eq]
              by_cases hj : j.val < d
              · refine List.mem_cons_of_mem _ ?_
                refine List.mem_map.mpr ⟨⟨j.val, hj⟩, List.mem_finRange _, ?_⟩
                simp [extPref, hj]
              · have hjeq : j.val = d := by omega
                have hlit : (⟨indVar n ⟨j.val, by omega⟩ (extPref v j), false⟩ : Lit (k * n)) =
                    ⟨indVar n slot v, false⟩ := by
                  simp [extPref, hj, slot, hjeq]
                rw [hlit]
                exact List.mem_cons_self
            have hv1 : dagStepsValid (indSetCNF G k) [] ((cur ++ e1) ++ [sw]) = true :=
              dagStepsValid_append_one he1_v hsw_v
            obtain ⟨e2, he2_len, he2_v, he2_w, he2_mem⟩ := ihv ((cur ++ e1) ++ [sw]) hv1
            refine ⟨e1 ++ [sw] ++ e2, ?_, ?_, ?_, ?_⟩
            · simp only [List.length_append, List.length_singleton, List.length_cons]
              set B : Nat := (n + 2) * (rem + 1) * (n + 1) ^ rem
              calc e1.length + 1 + e2.length
                  ≤ B + 1 + vs'.length * (B + 1) := by omega
                _ = (vs'.length + 1) * (B + 1) := by ring
            · simpa [List.append_assoc] using he2_v
            · intro s hs
              rcases List.mem_append.mp hs with hs1 | hs2
              · rcases List.mem_append.mp hs1 with h1 | hsw
                · exact he1_w s h1
                · simp only [List.mem_singleton] at hsw; subst hsw
                  calc clauseWidth cChild ≤ cChild.length := length_dedupLits_le _
                    _ = d + 1 := by simp [cChild, negPrefClause_length]
                    _ ≤ n + k := by omega
              · exact he2_w s hs2
            · intro u hu
              rcases List.mem_cons.mp hu with rfl | hu'
              · have h1 : HasClauseAt ((cur ++ e1) ++ [sw]) cChild :=
                  hasClauseAt_append_singleton (cur ++ e1) sw
                simpa [List.append_assoc] using hasClauseAt_append_left (s₂ := e2) h1
              · simpa [List.append_assoc] using he2_mem u hu'
      obtain ⟨eKids, heKids_len, heKids_v, heKids_w, heKids_mem⟩ :=
        hbuild (List.finRange n) steps₀ hv₀
      let axTot : Clause (k * n) := indTotalityClause n slot
      let posVars : List (Fin (k * n)) := (List.finRange n).map (indVar n slot)
      let baseCl : Clause (k * n) := posVars.map (fun v => ⟨v, true⟩) ++ negPrefClause d (by omega) pref
      let sAx : DAGResStep (k * n) := DAGResStep.axiomClause axTot
      let sWk : DAGResStep (k * n) := DAGResStep.weaken (steps₀ ++ eKids).length baseCl
      have hsAx_v : sAx.isValid (indSetCNF G k) ((steps₀ ++ eKids).map DAGResStep.clause) = true := by
        simp only [sAx, DAGResStep.isValid, decide_eq_true_eq]
        exact indTotalityClause_mem_indSetCNF G slot
      have hsWk_v : sWk.isValid (indSetCNF G k)
          (((steps₀ ++ eKids) ++ [sAx]).map DAGResStep.clause) = true := by
        simp only [sWk, DAGResStep.isValid]
        rw [List.map_append, List.map_singleton, List.getElem?_append_right (by simp)]
        simp only [List.length_map, Nat.sub_self, List.getElem?_cons_zero, sAx, DAGResStep.clause]
        rw [List.all_eq_true]
        intro l hl
        rcases List.mem_map.mp hl with ⟨v, hv, rfl⟩
        rw [decide_eq_true_eq]
        refine List.mem_append_left _ ?_
        exact List.mem_map.mpr ⟨indVar n slot v, List.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩
      have hvMid : dagStepsValid (indSetCNF G k) [] ((steps₀ ++ eKids) ++ [sAx, sWk]) = true := by
        have hvA := dagStepsValid_append_one heKids_v hsAx_v
        simpa [List.append_assoc] using dagStepsValid_append_one hvA hsWk_v
      have hbase_mem : HasClauseAt ((steps₀ ++ eKids) ++ [sAx, sWk]) baseCl :=
        hasClauseAt_append_pair_second (steps₀ ++ eKids) sAx sWk
      have hneg_all : ∀ x ∈ posVars,
          HasClauseAt ((steps₀ ++ eKids) ++ [sAx, sWk]) (⟨x, false⟩ :: negPrefClause d (by omega) pref) := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
        exact hasClauseAt_append_left (heKids_mem v hv)
      obtain ⟨eRes, heRes_len, heRes_v, heRes_w, hfin⟩ :=
        resolve_pos_list posVars (negPrefClause d (by omega) pref)
          ((steps₀ ++ eKids) ++ [sAx, sWk]) hvMid hbase_mem hneg_all
      refine ⟨eKids ++ [sAx, sWk] ++ eRes, ?_, ?_, ?_, ?_⟩
      · have hpos_len : posVars.length = n := by simp [posVars, List.length_finRange]
        have hfin_len : (List.finRange n).length = n := List.length_finRange
        rw [hfin_len] at heKids_len
        have hsum_len : (eKids ++ [sAx, sWk] ++ eRes).length ≤
            n * ((n + 2) * (rem + 1) * (n + 1) ^ rem + 1) + (n + 2) := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        have hpow_ge : 1 ≤ (n + 1) ^ rem := Nat.one_le_pow rem (n + 1) (by omega)
        have halg : n * ((n + 2) * (rem + 1) * (n + 1) ^ rem + 1) + (n + 2) ≤
            (n + 2) * (rem + 2) * (n + 1) ^ (rem + 1) := by
          have h1 : n * ((n + 2) * (rem + 1) * (n + 1) ^ rem + 1) + (n + 2) =
              (n + 2) * (rem + 1) * (n * (n + 1) ^ rem) + 2 * n + 2 := by ring
          have h2 : (n + 2) * (rem + 2) * (n + 1) ^ (rem + 1) =
              (n + 2) * (rem + 1) * (n * (n + 1) ^ rem) +
              (n + 2) * (rem + 1) * (n + 1) ^ rem +
              (n + 2) * (n + 1) * (n + 1) ^ rem := by
            rw [Nat.pow_succ]
            ring
          have h3 : 2 * n + 2 ≤ (n + 2) * (n + 1) * (n + 1) ^ rem := by
            calc 2 * n + 2 ≤ (n + 2) * (n + 1) := by nlinarith
              _ = (n + 2) * (n + 1) * 1 := (Nat.mul_one _).symm
              _ ≤ (n + 2) * (n + 1) * (n + 1) ^ rem := Nat.mul_le_mul_left _ hpow_ge
          omega
        exact le_trans hsum_len halg
      · simpa [List.append_assoc] using heRes_v
      · intro s hs
        rcases List.mem_append.mp hs with hs1 | hs2
        · rcases List.mem_append.mp hs1 with h1 | h2
          · exact heKids_w s h1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl
            · calc clauseWidth axTot ≤ axTot.length := length_dedupLits_le _
                _ = n := by simp [axTot, indTotalityClause, List.length_finRange]
                _ ≤ n + k := Nat.le_add_right n k
            · calc clauseWidth baseCl ≤ baseCl.length := length_dedupLits_le _
                _ = n + d := by simp [baseCl, posVars, List.length_finRange, negPrefClause_length]
                _ ≤ n + k := by omega
        · have hpos_len : posVars.length = n := by simp [posVars, List.length_finRange]
          have hneg_len : (negPrefClause (k := k) d (by omega) pref).length = d :=
            negPrefClause_length _ _ _
          have hw := heRes_w s hs2
          rw [hpos_len, hneg_len] at hw
          omega
      · simpa [List.append_assoc] using hfin

/-- **General `O(n ^ k)` `DAGRes` Upper Bound (`indSetCNF_general_dagRes_ub`):**
whenever `¬ HasIndSet G k` (equivalently `α(G) < k`), `indSetCNF G k` admits an explicit
`DAGResProof` of width `≤ n + k` and size `≤ (n + 2) * (k + 1) * (n + 1) ^ k + 1`. -/
theorem indSetCNF_general_dagRes_ub {n k : Nat} (G : SimpleGraphSpec n)
    (hno : ¬ HasIndSet G k) :
    ∃ π : DAGResProof (indSetCNF G k),
      π.width ≤ n + k ∧ π.size ≤ (n + 2) * (k + 1) * (n + 1) ^ k + 1 := by
  obtain ⟨steps, hlen, hv, hw, idx, hidx⟩ :=
    indSet_backward_derive G hno k 0 (Nat.zero_add k) Fin.elim0 [] rfl
  simp only [List.nil_append] at hv hidx
  have hnil : negPrefClause (n := n) (k := k) 0 (Nat.zero_le k) Fin.elim0 = [] := rfl
  rw [hnil] at hidx
  let sEnd : DAGResStep (k * n) := DAGResStep.weaken idx []
  have hsEnd_v : sEnd.isValid (indSetCNF G k) (steps.map DAGResStep.clause) = true := by
    simp only [sEnd, DAGResStep.isValid, hidx, List.all_nil]
  have hvFinal : dagStepsValid (indSetCNF G k) [] (steps ++ [sEnd]) = true :=
    dagStepsValid_append_one hv hsEnd_v
  refine ⟨{
    steps := steps ++ [sEnd]
    valid := hvFinal
    nonempty := by simp
    last_nil := by simp [sEnd, DAGResStep.clause]
  }, ?_, ?_⟩
  · dsimp only [DAGResProof.width]
    refine dagStepsWidth_le_of_all fun s hs => ?_
    rcases List.mem_append.mp hs with h1 | h2
    · exact hw s h1
    · simp only [List.mem_singleton] at h2; subst h2
      simp [sEnd, DAGResStep.clause, clauseWidth, dedupLits]
  · simp only [DAGResProof.size, List.length_append, List.length_singleton]
    omega

/-- A graph `G` admits an `m`-clique cover when its vertices can be partitioned into `m` cliques
(equivalently, `G` is a supergraph of a disjoint union of `m` cliques / complement of an
`m`-partite graph). -/
def HasCliqueCover {n : Nat} (G : SimpleGraphSpec n) (m : Nat) : Prop :=
  ∃ κ : Fin n → Fin m, ∀ u v : Fin n, κ u = κ v → u = v ∨ G.adj u v = true

/-- Canonical disjoint union of `m` cliques on `Fin n` (complement of the complete `m`-partite
Turán graph): `u ~ v ↔ u ≠ v ∧ u % m = v % m`. -/
def cliqueUnionGraph (n m : Nat) : SimpleGraphSpec n where
  adj := fun u v => decide (u ≠ v ∧ u.val % m = v.val % m)
  symm := fun u v => by
    simp only [decide_eq_decide]
    constructor <;> rintro ⟨hne, hmod⟩ <;> exact ⟨hne.symm, hmod.symm⟩
  irrefl := fun u => by simp

/-- For every `1 ≤ m`, `cliqueUnionGraph n m` has an `m`-clique cover. -/
theorem cliqueUnionGraph_hasCliqueCover (n m : Nat) (hm : 1 ≤ m) :
    HasCliqueCover (cliqueUnionGraph n m) m := by
  refine ⟨fun v => ⟨v.val % m, Nat.mod_lt v.val hm⟩, fun u v heq => ?_⟩
  have hmod : u.val % m = v.val % m := congrArg Fin.val heq
  by_cases huv : u = v
  · exact Or.inl huv
  · exact Or.inr (by simp [cliqueUnionGraph, huv, hmod])

/-- By the Pigeonhole Principle, any graph with a `(k - 1)`-clique cover (`2 ≤ k`) contains no
`k`-independent set (`α(G) < k`). -/
theorem cliqueCover_no_indSet {n k : Nat} {G : SimpleGraphSpec n} (hk : 2 ≤ k)
    (hcov : HasCliqueCover G (k - 1)) : ¬ HasIndSet G k := by
  rcases hcov with ⟨κ, hκ⟩
  intro hind
  rcases (hasIndSet_iff_hasInjIndSet G).mp hind with ⟨f, hinj, hadj⟩
  let g : Fin k → Fin (k - 1) := fun i => κ (f i)
  have hnotinj : ¬ Function.Injective g := by
    intro hginj
    have hcard := Fintype.card_le_of_injective g hginj
    simp only [Fintype.card_fin] at hcard
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i, j, heq, hne⟩
  rcases hκ (f i) (f j) heq with hfv | htrue
  · exact hne (hinj hfv)
  · have hfalse := hadj i j hne
    rw [htrue] at hfalse
    cases hfalse

/-- Prefix-slot clique-cover DP clause `C(m, M) := ⋁_{i ≤ m} ⋁_{κ v ∉ M} x_{i, v}` for a subset
`M : Finset (Fin (k - 1))` of forbidden cliques (`|M| = m ≤ k - 1`). -/
private def cliqueCoverClause {n k : Nat} (κ : Fin n → Fin (k - 1))
    (m : Nat) (hm : m < k) (M : Finset (Fin (k - 1))) : Clause (k * n) :=
  (List.finRange (m + 1)).flatMap fun i =>
    ((List.finRange n).filter fun v => decide (κ v ∉ M)).map fun v =>
      ⟨indVar n ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ v, true⟩

private theorem mem_cliqueCoverClause_iff {n k : Nat} (κ : Fin n → Fin (k - 1))
    (m : Nat) (hm : m < k) (M : Finset (Fin (k - 1))) (l : Lit (k * n)) :
    l ∈ cliqueCoverClause κ m hm M ↔
      ∃ (i : Fin (m + 1)) (v : Fin n), κ v ∉ M ∧
        l = ⟨indVar n ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ v, true⟩ := by
  simp only [cliqueCoverClause, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨i, v, hv, rfl⟩
    exact ⟨i, v, hv, rfl⟩
  · rintro ⟨i, v, hv, rfl⟩
    exact ⟨i, v, hv, rfl⟩

/-- Single-vertex conflict resolution step inside clique `c`: from `cliqueCoverClause κ m hm (M.erase c)`
(where `c ∈ M`) and a vertex `u` with `κ u = c`, resolve out every literal `x_{i, v}` (`i ≤ m`,
`κ v = c`) against the conflict axiom `¬x_{i, v} ∨ ¬x_{m+1, u}`, yielding
`¬x_{m+1, u} ∨ cliqueCoverClause κ (m + 1) hm' M` in `≤ 3 * (m + 1) * n + 1` steps. -/
private theorem cliqueCover_derive_neg_u {n k : Nat} (G : SimpleGraphSpec n)
    (κ : Fin n → Fin (k - 1)) (hκ : ∀ u v : Fin n, κ u = κ v → u = v ∨ G.adj u v = true)
    (m : Nat) (hm1 : m + 1 < k) (M : Finset (Fin (k - 1)))
    (u : Fin n) (_huM : κ u ∈ M)
    (steps₀ : List (DAGResStep (k * n)))
    (hv₀ : dagStepsValid (indSetCNF G k) [] steps₀ = true)
    (hprev : HasClauseAt steps₀ (cliqueCoverClause κ m (by omega) (M.erase (κ u)))) :
    ∃ extra : List (DAGResStep (k * n)),
      extra.length ≤ 3 * (m + 1) * n + 1 ∧
      dagStepsValid (indSetCNF G k) [] (steps₀ ++ extra) = true ∧
      HasClauseAt (steps₀ ++ extra)
        (⟨indVar n ⟨m + 1, hm1⟩ u, false⟩ :: cliqueCoverClause κ (m + 1) hm1 M) := by
  let slotNew : Fin k := ⟨m + 1, hm1⟩
  let tgt : Clause (k * n) :=
    ⟨indVar n slotNew u, false⟩ :: cliqueCoverClause κ (m + 1) hm1 M
  let elimPairs : List (Fin (m + 1) × Fin n) :=
    (List.finRange (m + 1)).flatMap fun i =>
      ((List.finRange n).filter fun v => decide (κ v = κ u)).map fun v => (i, v)
  let elimVars : List (Fin (k * n)) :=
    elimPairs.map fun p => indVar n ⟨p.1.val, by omega⟩ p.2
  have helim_len : elimVars.length ≤ (m + 1) * n := by
    dsimp only [elimVars, elimPairs]
    rw [List.length_map]
    refine le_trans (length_flatMap_le_local (List.finRange (m + 1)) _ n fun _ _ => ?_) ?_
    · rw [List.length_map]
      exact le_trans (List.length_filter_le _ _) (by simp)
    · simp [List.length_finRange]
  obtain ⟨idxPrev, hidxPrev⟩ := hprev
  let baseCl : Clause (k * n) := elimVars.map (fun x => ⟨x, true⟩) ++ tgt
  let sBase : DAGResStep (k * n) := DAGResStep.weaken idxPrev baseCl
  have hsBase_v : sBase.isValid (indSetCNF G k) (steps₀.map DAGResStep.clause) = true := by
    simp only [sBase, DAGResStep.isValid, hidxPrev]
    rw [List.all_eq_true]
    intro l hl
    rw [decide_eq_true_eq]
    obtain ⟨i, v, hvNot, rfl⟩ := (mem_cliqueCoverClause_iff κ m (by omega) (M.erase (κ u)) l).mp hl
    by_cases hku : κ v = κ u
    · refine List.mem_append_left _ ?_
      refine List.mem_map.mpr ⟨indVar n ⟨i.val, by omega⟩ v, ?_, rfl⟩
      refine List.mem_map.mpr ⟨(i, v), ?_, rfl⟩
      refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
      refine List.mem_map.mpr ⟨v, ?_, rfl⟩
      simp [List.mem_filter, List.mem_finRange, hku]
    · have hvNotM : κ v ∉ M := fun hvM => hvNot (Finset.mem_erase.mpr ⟨hku, hvM⟩)
      refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
      exact (mem_cliqueCoverClause_iff κ (m + 1) hm1 M _).mpr
        ⟨⟨i.val, by omega⟩, v, hvNotM, rfl⟩
  have hv1 : dagStepsValid (indSetCNF G k) [] (steps₀ ++ [sBase]) = true :=
    dagStepsValid_append_one hv₀ hsBase_v
  have hbuildAx : ∀ (ps : List (Fin (m + 1) × Fin n))
      (hps : ∀ p ∈ ps, κ p.2 = κ u) (cur : List (DAGResStep (k * n))),
      dagStepsValid (indSetCNF G k) [] cur = true →
      ∃ ext : List (DAGResStep (k * n)),
        ext.length = 2 * ps.length ∧
        dagStepsValid (indSetCNF G k) [] (cur ++ ext) = true ∧
        ∀ p ∈ ps, HasClauseAt (cur ++ ext) (⟨indVar n ⟨p.1.val, by omega⟩ p.2, false⟩ :: tgt) := by
    intro ps
    induction ps with
    | nil =>
        intro _ cur hcur
        exact ⟨[], rfl, by simpa using hcur, fun _ h => by cases h⟩
    | cons p ps' ihp =>
        intro hps cur hcur
        have hp_eq : κ p.2 = κ u := hps p List.mem_cons_self
        have hconf : p.2 = u ∨ G.adj p.2 u = true := hκ p.2 u hp_eq
        let slotI : Fin k := ⟨p.1.val, by omega⟩
        have hlt : slotI.val < slotNew.val := by dsimp only [slotI, slotNew]; omega
        let ax := indConflictClause n slotI slotNew p.2 u
        let clW := ⟨indVar n slotI p.2, false⟩ :: tgt
        let sa : DAGResStep (k * n) := DAGResStep.axiomClause ax
        let sw : DAGResStep (k * n) := DAGResStep.weaken cur.length clW
        have hsa_v : sa.isValid (indSetCNF G k) (cur.map DAGResStep.clause) = true := by
          simp only [sa, DAGResStep.isValid, decide_eq_true_eq]
          exact indConflictClause_mem_indSetCNF G hlt hconf
        have hsw_v : sw.isValid (indSetCNF G k) ((cur ++ [sa]).map DAGResStep.clause) = true := by
          simp only [sw, DAGResStep.isValid]
          rw [List.map_append, List.map_singleton, List.getElem?_append_right (by simp)]
          simp only [List.length_map, Nat.sub_self, List.getElem?_cons_zero, sa, DAGResStep.clause]
          rw [List.all_eq_true]
          intro l hl
          simp only [ax, indConflictClause, List.mem_cons, List.not_mem_nil, or_false] at hl
          rw [decide_eq_true_eq]
          rcases hl with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
        have hvNext : dagStepsValid (indSetCNF G k) [] (cur ++ [sa, sw]) = true := by
          have hvA := dagStepsValid_append_one hcur hsa_v
          simpa [List.append_assoc] using dagStepsValid_append_one hvA hsw_v
        obtain ⟨eRest, heLen, heV, heMem⟩ :=
          ihp (fun q hq => hps q (List.mem_cons_of_mem _ hq)) (cur ++ [sa, sw]) hvNext
        refine ⟨[sa, sw] ++ eRest, ?_, ?_, ?_⟩
        · simp [heLen]; omega
        · simpa [List.append_assoc] using heV
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · have h1 := hasClauseAt_append_pair_second cur sa sw
            simpa [List.append_assoc, sw, clW, slotI, DAGResStep.clause] using
              hasClauseAt_append_left (s₂ := eRest) h1
          · simpa [List.append_assoc] using heMem q hq'
  have helim_prop : ∀ p ∈ elimPairs, κ p.2 = κ u := by
    intro p hp
    rcases List.mem_flatMap.mp hp with ⟨i, _, hp1⟩
    rcases List.mem_map.mp hp1 with ⟨v, hv, rfl⟩
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hv
    exact hv
  obtain ⟨eAx, heAx_len, heAx_v, heAx_mem⟩ := hbuildAx elimPairs helim_prop (steps₀ ++ [sBase]) hv1
  have hbase_mem : HasClauseAt ((steps₀ ++ [sBase]) ++ eAx) baseCl :=
    hasClauseAt_append_left (hasClauseAt_append_singleton steps₀ sBase)
  have hneg_all : ∀ x ∈ elimVars, HasClauseAt ((steps₀ ++ [sBase]) ++ eAx) (⟨x, false⟩ :: tgt) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact heAx_mem p hp
  obtain ⟨eRes, heRes_len, heRes_v, _, hTgt⟩ :=
    resolve_pos_list elimVars tgt ((steps₀ ++ [sBase]) ++ eAx) heAx_v hbase_mem hneg_all
  refine ⟨[sBase] ++ eAx ++ eRes, ?_, ?_, ?_⟩
  · have hlen_eq : elimVars.length = elimPairs.length := List.length_map _
    have hmul : 3 * ((m + 1) * n) = 3 * (m + 1) * n := by ring
    simp only [List.length_append, List.length_singleton]
    omega
  · simpa [List.append_assoc] using heRes_v
  · simpa [List.append_assoc] using hTgt

/-- Derive `cliqueCoverClause κ (m + 1) hm1 M` given that every `cliqueCoverClause κ m hm (M.erase c)`
(`c ∈ M`) is already present in `steps₀`, adding at most `3 * k * n ^ 2 + 2 * n + 2` steps. -/
private theorem cliqueCover_derive_one {n k : Nat} (G : SimpleGraphSpec n)
    (κ : Fin n → Fin (k - 1)) (hκ : ∀ u v : Fin n, κ u = κ v → u = v ∨ G.adj u v = true)
    (m : Nat) (hm1 : m + 1 < k) (M : Finset (Fin (k - 1)))
    (steps₀ : List (DAGResStep (k * n)))
    (hv₀ : dagStepsValid (indSetCNF G k) [] steps₀ = true)
    (hprev : ∀ c ∈ M, HasClauseAt steps₀ (cliqueCoverClause κ m (by omega) (M.erase c))) :
    ∃ extra : List (DAGResStep (k * n)),
      extra.length ≤ 3 * k * n ^ 2 + 2 * n + 2 ∧
      dagStepsValid (indSetCNF G k) [] (steps₀ ++ extra) = true ∧
      HasClauseAt (steps₀ ++ extra) (cliqueCoverClause κ (m + 1) hm1 M) := by
  let slotNew : Fin k := ⟨m + 1, hm1⟩
  let tgt : Clause (k * n) := cliqueCoverClause κ (m + 1) hm1 M
  let coveredVerts : List (Fin n) := (List.finRange n).filter fun u => decide (κ u ∈ M)
  have hcov_len : coveredVerts.length ≤ n :=
    le_trans (List.length_filter_le _ _) (by simp)
  have hbuildU : ∀ (us : List (Fin n)) (hus : ∀ u ∈ us, κ u ∈ M)
      (cur : List (DAGResStep (k * n))),
      dagStepsValid (indSetCNF G k) [] cur = true →
      (∀ c ∈ M, HasClauseAt cur (cliqueCoverClause κ m (by omega) (M.erase c))) →
      ∃ ext : List (DAGResStep (k * n)),
        ext.length ≤ us.length * (3 * (m + 1) * n + 1) ∧
        dagStepsValid (indSetCNF G k) [] (cur ++ ext) = true ∧
        ∀ u ∈ us, HasClauseAt (cur ++ ext) (⟨indVar n slotNew u, false⟩ :: tgt) := by
    intro us
    induction us with
    | nil =>
        intro _ cur hcur _
        exact ⟨[], by simp, by simpa using hcur, fun _ h => by cases h⟩
    | cons u us' ihu =>
        intro hus cur hcur hcurPrev
        have huM : κ u ∈ M := hus u List.mem_cons_self
        obtain ⟨e1, he1_len, he1_v, h1⟩ :=
          cliqueCover_derive_neg_u G κ hκ m hm1 M u huM cur hcur (hcurPrev (κ u) huM)
        have hprev1 : ∀ c ∈ M, HasClauseAt (cur ++ e1) (cliqueCoverClause κ m (by omega) (M.erase c)) :=
          fun c hc => hasClauseAt_append_left (hcurPrev c hc)
        obtain ⟨e2, he2_len, he2_v, he2_mem⟩ :=
          ihu (fun v hv => hus v (List.mem_cons_of_mem _ hv)) (cur ++ e1) he1_v hprev1
        refine ⟨e1 ++ e2, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_cons]
          calc e1.length + e2.length
              ≤ (3 * (m + 1) * n + 1) + us'.length * (3 * (m + 1) * n + 1) :=
                Nat.add_le_add he1_len he2_len
            _ = (us'.length + 1) * (3 * (m + 1) * n + 1) := by ring
        · simpa [List.append_assoc] using he2_v
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · simpa [List.append_assoc] using hasClauseAt_append_left (s₂ := e2) h1
          · simpa [List.append_assoc] using he2_mem v hv'
  have hcov_prop : ∀ u ∈ coveredVerts, κ u ∈ M := by
    intro u hu
    simp only [coveredVerts, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hu
    exact hu
  obtain ⟨eU, heU_len, heU_v, heU_mem⟩ := hbuildU coveredVerts hcov_prop steps₀ hv₀ hprev
  let covVars : List (Fin (k * n)) := coveredVerts.map (indVar n slotNew)
  let baseCl : Clause (k * n) := covVars.map (fun x => ⟨x, true⟩) ++ tgt
  let sAx : DAGResStep (k * n) := DAGResStep.axiomClause (indTotalityClause n slotNew)
  let sWk : DAGResStep (k * n) := DAGResStep.weaken (steps₀ ++ eU).length baseCl
  have hsAx_v : sAx.isValid (indSetCNF G k) ((steps₀ ++ eU).map DAGResStep.clause) = true := by
    simp only [sAx, DAGResStep.isValid, decide_eq_true_eq]
    exact indTotalityClause_mem_indSetCNF G slotNew
  have hsWk_v : sWk.isValid (indSetCNF G k) (((steps₀ ++ eU) ++ [sAx]).map DAGResStep.clause) = true := by
    simp only [sWk, DAGResStep.isValid]
    rw [List.map_append, List.map_singleton, List.getElem?_append_right (by simp)]
    simp only [List.length_map, Nat.sub_self, List.getElem?_cons_zero, sAx, DAGResStep.clause]
    rw [List.all_eq_true]
    intro l hl
    rcases List.mem_map.mp hl with ⟨v, _, rfl⟩
    rw [decide_eq_true_eq]
    by_cases hvM : κ v ∈ M
    · refine List.mem_append_left _ ?_
      refine List.mem_map.mpr ⟨indVar n slotNew v, ?_, rfl⟩
      refine List.mem_map.mpr ⟨v, ?_, rfl⟩
      simp [coveredVerts, List.mem_filter, List.mem_finRange, hvM]
    · refine List.mem_append_right _ ?_
      exact (mem_cliqueCoverClause_iff κ (m + 1) hm1 M _).mpr ⟨⟨m + 1, by omega⟩, v, hvM, rfl⟩
  have hvMid : dagStepsValid (indSetCNF G k) [] ((steps₀ ++ eU) ++ [sAx, sWk]) = true := by
    have hvA := dagStepsValid_append_one heU_v hsAx_v
    simpa [List.append_assoc] using dagStepsValid_append_one hvA hsWk_v
  have hbase_mem : HasClauseAt ((steps₀ ++ eU) ++ [sAx, sWk]) baseCl :=
    hasClauseAt_append_pair_second (steps₀ ++ eU) sAx sWk
  have hneg_all : ∀ x ∈ covVars, HasClauseAt ((steps₀ ++ eU) ++ [sAx, sWk]) (⟨x, false⟩ :: tgt) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    exact hasClauseAt_append_left (heU_mem u hu)
  obtain ⟨eRes, heRes_len, heRes_v, _, hTgt⟩ :=
    resolve_pos_list covVars tgt ((steps₀ ++ eU) ++ [sAx, sWk]) hvMid hbase_mem hneg_all
  refine ⟨eU ++ [sAx, sWk] ++ eRes, ?_, ?_, ?_⟩
  · have hcov_vars_len : covVars.length = coveredVerts.length := List.length_map _
    have hm_le : m + 1 ≤ k := Nat.le_of_lt hm1
    have h1 : coveredVerts.length * (3 * (m + 1) * n + 1) ≤ n * (3 * k * n + 1) := by
      refine Nat.mul_le_mul hcov_len ?_
      have : 3 * (m + 1) * n ≤ 3 * k * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 3 hm_le)
      omega
    have h2 : n * (3 * k * n + 1) = 3 * k * n ^ 2 + n := by ring
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · simpa [List.append_assoc] using heRes_v
  · simpa [List.append_assoc] using hTgt

/-- Derive all level-`m` DP clauses `cliqueCoverClause κ m hm M` (`|M| = m`) by induction on `m`. -/
private theorem cliqueCover_dp_levels {n k : Nat} (G : SimpleGraphSpec n)
    (κ : Fin n → Fin (k - 1)) (hκ : ∀ u v : Fin n, κ u = κ v → u = v ∨ G.adj u v = true) :
    ∀ (m : Nat) (hm : m < k),
      ∃ steps : List (DAGResStep (k * n)),
        steps.length ≤ (∑ j ∈ Finset.range (m + 1), Nat.choose (k - 1) j) * (3 * k * n ^ 2 + 2 * n + 2) ∧
        dagStepsValid (indSetCNF G k) [] steps = true ∧
        ∀ M : Finset (Fin (k - 1)), M.card = m →
          HasClauseAt steps (cliqueCoverClause κ m hm M) := by
  intro m
  induction m with
  | zero =>
      intro hm
      let s0 : DAGResStep (k * n) := DAGResStep.axiomClause (indTotalityClause n ⟨0, hm⟩)
      have hs0_v : s0.isValid (indSetCNF G k) [] = true := by
        simp only [s0, DAGResStep.isValid, decide_eq_true_eq]
        exact indTotalityClause_mem_indSetCNF G ⟨0, hm⟩
      have hcl_eq : cliqueCoverClause κ 0 hm ∅ = indTotalityClause n ⟨0, hm⟩ := by
        simp [cliqueCoverClause, indTotalityClause, List.finRange_succ]
      refine ⟨[s0], ?_, ?_, ?_⟩
      · rw [Finset.sum_range_one, Nat.choose_zero_right, List.length_singleton, Nat.one_mul]
        exact Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
      · simp [dagStepsValid, hs0_v]
      · intro M hM
        have hM0 : M = ∅ := Finset.card_eq_zero.mp hM
        subst hM0
        refine ⟨0, ?_⟩
        simp [s0, DAGResStep.clause, hcl_eq]
  | succ m ih =>
      intro hm1
      obtain ⟨steps₀, hlen₀, hv₀, hprev₀⟩ := ih (by omega)
      let allM : List (Finset (Fin (k - 1))) :=
        ((Finset.univ : Finset (Fin (k - 1))).powersetCard (m + 1)).toList
      have hallM_len : allM.length = Nat.choose (k - 1) (m + 1) := by
        dsimp only [allM]
        rw [Finset.length_toList, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hbuildLevel : ∀ (Ms : List (Finset (Fin (k - 1))))
          (hMs : ∀ M ∈ Ms, M.card = m + 1)
          (cur : List (DAGResStep (k * n))),
          dagStepsValid (indSetCNF G k) [] cur = true →
          (∀ M' : Finset (Fin (k - 1)), M'.card = m →
            HasClauseAt cur (cliqueCoverClause κ m (by omega) M')) →
          ∃ ext : List (DAGResStep (k * n)),
            ext.length ≤ Ms.length * (3 * k * n ^ 2 + 2 * n + 2) ∧
            dagStepsValid (indSetCNF G k) [] (cur ++ ext) = true ∧
            ∀ M ∈ Ms, HasClauseAt (cur ++ ext) (cliqueCoverClause κ (m + 1) hm1 M) := by
        intro Ms
        induction Ms with
        | nil =>
            intro _ cur hcur _
            exact ⟨[], by simp, by simpa using hcur, fun _ h => by cases h⟩
        | cons M Ms' ihM =>
            intro hMs cur hcur hcurPrev
            have hMcard : M.card = m + 1 := hMs M List.mem_cons_self
            have hMprev : ∀ c ∈ M, HasClauseAt cur (cliqueCoverClause κ m (by omega) (M.erase c)) := by
              intro c hc
              exact hcurPrev (M.erase c) (by rw [Finset.card_erase_of_mem hc, hMcard]; omega)
            obtain ⟨e1, he1_len, he1_v, h1⟩ :=
              cliqueCover_derive_one G κ hκ m hm1 M cur hcur hMprev
            have hprev1 : ∀ M' : Finset (Fin (k - 1)), M'.card = m →
                HasClauseAt (cur ++ e1) (cliqueCoverClause κ m (by omega) M') :=
              fun M' hM' => hasClauseAt_append_left (hcurPrev M' hM')
            obtain ⟨e2, he2_len, he2_v, he2_mem⟩ :=
              ihM (fun M' hM' => hMs M' (List.mem_cons_of_mem _ hM')) (cur ++ e1) he1_v hprev1
            refine ⟨e1 ++ e2, ?_, ?_, ?_⟩
            · simp only [List.length_append, List.length_cons]
              calc e1.length + e2.length
                  ≤ (3 * k * n ^ 2 + 2 * n + 2) + Ms'.length * (3 * k * n ^ 2 + 2 * n + 2) :=
                    Nat.add_le_add he1_len he2_len
                _ = (Ms'.length + 1) * (3 * k * n ^ 2 + 2 * n + 2) := by ring
            · simpa [List.append_assoc] using he2_v
            · intro M' hM'
              rcases List.mem_cons.mp hM' with rfl | htail
              · simpa [List.append_assoc] using hasClauseAt_append_left (s₂ := e2) h1
              · simpa [List.append_assoc] using he2_mem M' htail
      have hallM_prop : ∀ M ∈ allM, M.card = m + 1 := by
        intro M hM
        rw [Finset.mem_toList, Finset.mem_powersetCard] at hM
        exact hM.2
      obtain ⟨ext, hext_len, hext_v, hext_mem⟩ := hbuildLevel allM hallM_prop steps₀ hv₀ hprev₀
      refine ⟨steps₀ ++ ext, ?_, hext_v, ?_⟩
      · rw [List.length_append, Finset.sum_range_succ, Nat.add_mul, ← hallM_len]
        omega
      · intro M hM
        refine hext_mem M ?_
        rw [Finset.mem_toList, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ M, hM⟩

/-- **Clique-Cover / Turán-Complement `DAGRes` Upper Bound (`cliqueCover_indSetCNF_dagRes_ub`):**
every graph `G : SimpleGraphSpec n` admitting a `(k - 1)`-clique cover (`2 ≤ k`) has an explicit
dynamic-programming `DAGResProof (indSetCNF G k)` of size
`≤ 2 ^ (k - 1) * (3 * k * n ^ 2 + 2 * n + 2) + 1` (polynomial `O(n ^ 2)` for every fixed `k`,
sharply contrasting with `2 ^ Ω(n)` on sparse random graphs!). -/
theorem cliqueCover_indSetCNF_dagRes_ub {n k : Nat} (G : SimpleGraphSpec n)
    (hk : 2 ≤ k) (hcov : HasCliqueCover G (k - 1)) :
    ∃ π : DAGResProof (indSetCNF G k),
      π.size ≤ 2 ^ (k - 1) * (3 * k * n ^ 2 + 2 * n + 2) + 1 := by
  rcases hcov with ⟨κ, hκ⟩
  obtain ⟨steps, hlen, hv, hall⟩ := cliqueCover_dp_levels G κ hκ (k - 1) (by omega)
  obtain ⟨idx, hidx⟩ := hall Finset.univ (by rw [Finset.card_univ, Fintype.card_fin])
  have hnil : cliqueCoverClause κ (k - 1) (by omega) Finset.univ = [] := by
    have hfilt : ((List.finRange n).filter fun v => decide (κ v ∉ (Finset.univ : Finset (Fin (k - 1))))) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      simp [List.mem_filter] at hv
    simp [cliqueCoverClause, hfilt]
  rw [hnil] at hidx
  let sEnd : DAGResStep (k * n) := DAGResStep.weaken idx []
  have hsEnd_v : sEnd.isValid (indSetCNF G k) (steps.map DAGResStep.clause) = true := by
    simp only [sEnd, DAGResStep.isValid, hidx, List.all_nil]
  have hvFinal : dagStepsValid (indSetCNF G k) [] (steps ++ [sEnd]) = true :=
    dagStepsValid_append_one hv hsEnd_v
  have hsum_pow : ∑ j ∈ Finset.range ((k - 1) + 1), Nat.choose (k - 1) j = 2 ^ (k - 1) :=
    sum_range_choose_eq_two_pow (k - 1)
  rw [hsum_pow] at hlen
  refine ⟨{
    steps := steps ++ [sEnd]
    valid := hvFinal
    nonempty := by simp
    last_nil := by simp [sEnd, DAGResStep.clause]
  }, ?_⟩
  simp only [DAGResProof.size, List.length_append, List.length_singleton]
  omega

/-- Concrete `k = 3` (`2`-clique union) polynomial `DAGRes` collapse: `cliqueUnionGraph n 2` has
no `3`-independent set and admits a `DAGResProof (indSetCNF (cliqueUnionGraph n 2) 3)` of size
`≤ 36 * n ^ 2 + 8 * n + 9` (`O(n ^ 2) ⊆ O(n ^ 3)`). -/
theorem cliqueUnionGraph_3_indSetCNF_poly_dagRes (n : Nat) :
    ¬ HasIndSet (cliqueUnionGraph n 2) 3 ∧
    ∃ π : DAGResProof (indSetCNF (cliqueUnionGraph n 2) 3),
      π.size ≤ 36 * n ^ 2 + 8 * n + 9 := by
  have hcov : HasCliqueCover (cliqueUnionGraph n 2) (3 - 1) :=
    cliqueUnionGraph_hasCliqueCover n 2 (by decide)
  refine ⟨cliqueCover_no_indSet (by decide) hcov, ?_⟩
  obtain ⟨π, hsz⟩ := cliqueCover_indSetCNF_dagRes_ub (cliqueUnionGraph n 2) (by decide) hcov
  refine ⟨π, ?_⟩
  calc π.size ≤ 2 ^ (3 - 1) * (3 * 3 * n ^ 2 + 2 * n + 2) + 1 := hsz
    _ = 36 * n ^ 2 + 8 * n + 9 := by ring

end PNP.IndependentSetAndVertexCoverCNFCore

