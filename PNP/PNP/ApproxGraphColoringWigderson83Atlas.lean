/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Wig83KColorRecursiveTheorem
import PNP.IndependentSetAndVertexCoverCNFCore
import PNP.GraphIndependentSetProofComplexityAtlas
import PNP.LauriaNordstromColoringGroebnerLB
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis
import PNP.OptimalProofSystems

/-!
# Approximate Graph Coloring after Wigderson (1983): Atlas & Cross-Domain Bridges

Capstone atlas unifying our formalization of Avi Wigderson, *Improving the performance guarantee
for approximate graph coloring* (*J. ACM* 30(4):729–735, 1983, doi:10.1145/2157.2158; *STOC '82*,
pp. 325–329, doi:10.1145/800070.802207) and bridging it directly to published modules in `PNP`:

1. **Exact Graph-Representation Isomorphism (`Section 1`):**
   - `toSimpleGraphSpec` and `ofSimpleGraphSpec` translate faithfully between Mathlib's
     `SimpleGraph (Fin n)` (`[DecidableRel G.Adj]`) and `PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n`,
     preserving proper `k`-colorability (`isKColorable_iff_spec`).

2. **Bridge 1 — Independent Sets, Vertex Covers, & Proof-Complexity Atlas (`Section 2`):**
   - Bridges to `PNP.IndependentSetAndVertexCoverCNFCore` and
     `PNP.GraphIndependentSetProofComplexityAtlas`.
   - Every color class of a proper coloring is an independent set (`colorClass_isIndSet`).
   - **Wigderson's Polynomial-Time Independent-Set Corollary (`wigdersonKColor_indSet_corollary`,
     `wigderson3Color_sqrt_indSet_corollary`):** choosing the largest color class of
     `wigdersonKColor k G` yields an explicit computable `IsIndSet` of size
     `≥ n / (k * ceilWigBound k n)` (satisfying `n ≤ k ^ (k - 1) * |I| ^ (k - 1)`, and for
     `3`-colorable graphs `n ≤ 9 * |I| ^ 2`, i.e., `|I| ≥ √n / 3`), together with a complementary
     vertex cover of size `≤ n - |I|` via Gallai duality (`indNumber_add_vertexCoverNumber`).
   - Contrasts this constructive `Ω(n^{1 / (k - 1)})` independent-set guarantee on `k`-colorable
     graphs against the Beame–Impagliazzo–Sabharwal exponential Resolution/CDCL refutation lower
     bounds for `α(G) < k` on sparse/random graphs (`graph_independent_set_proof_complexity_grand_atlas`).

3. **Bridge 2 — Exact `k = 2` vs. `k ≥ 3` Coloring Dichotomy (`Section 3`):**
   - Bridges to `PNP.GraphKColoringCNFCore` and `PNP.LauriaNordstromColoringGroebnerLB`.
   - Whenever `bipartiteTwoColor G` returns an odd cycle, `kColorCNF (toSimpleGraphSpec G) 2`
     admits both a width-`≤ 2`, linear-size `DAGRes` refutation (`twoColorCNF_poly_dagRes`) and a
     degree-`≤ 3` Polynomial Calculus / Gröbner refutation (`twoColor_cei_const_degree_ub`).
   - Contrasts `kColor_algebraic_dichotomy_k2_vs_k3` (exact `k`-coloring exponential algebraic
     hardness for `k ≥ 3`) with Wigderson's polynomial-time `k * ceilWigBound k n` *approximate*
     `k`-coloring (`bridge_coloring_dichotomy_and_approximation`).

4. **Bridge 3 — Advice, Self-Reducibility, & Barrier Synthesis (`Section 4`):**
   - Bridges to `PNP.ConstructiveKarpLipton`, `PNP.SelfReduciblePSPACE`,
     `PNP.GrandBarrierSynthesis`, and `PNP.OptimalProofSystems`, packaging Wigderson (1983)
     together with constructive Karp–Lipton self-reduction, uniform QBF oracle non-collapse,
     the seven-way `¬ InP satWord` equivalence, and `InP coSatWord ↔ InP satWord` in the master
     theorem `approx_graph_coloring_wigderson83_atlas`.

## Honest Scope

- **Complexity accounting:** Running-time upper bounds (`≤ 5 * n ^ 3` for `wigderson3Color`,
  `≤ (3 * k + 1) * n ^ 3` for `wigdersonKColor k`) count elementary graph adjacency inspections
  explicitly inside the computable Lean functions rather than compiling them to single-tape
  Turing-machine step counts.
- **Post-1983 approximation improvements & inapproximability:** Later polynomial-time `3`-coloring
  improvements beyond Wigderson's `O(√n)` barrier — notably Blum's `O(n^{3/8})` combinatorial
  algorithm (1994), Karger–Motwani–Sudan's `O(n^{1/4})` SDP rounding (1998), Chlamtáč (2007), and
  Kawarabayashi–Thorup's `O(n^{0.19996})` algorithm (2017) — as well as PCP-based `|V|^{1 - ε}`
  chromatic-number inapproximability (Feige–Kilian 1998; Zuckerman 2007), are distinct follow-up
  milestones outside the scope of this Wigderson (1983) formalization.
-/

set_option autoImplicit false

namespace PNP.Wig83.Atlas

open PNP.Wig83
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.GraphKColoringCNFCore (IsProperKColoring kColorCNF kColorCNF_sat_iff_properColoring
  twoColorCNF_poly_dagRes)
open PNP.IndependentSetAndVertexCoverCNFCore (IsIndSet HasIndSet indNumber card_le_indNumber
  hasIndSet_of_le IsVertexCover vertexCover_iff_indSet_complement vertexCoverNumber
  indNumber_add_vertexCoverNumber)
open PNP.GraphIndependentSetProofComplexityAtlas (GraphIndependentSetProofComplexityAtlasPackage
  graph_independent_set_proof_complexity_grand_atlas)
open PNP.LauriaNordstromColoringGroebnerLB (kColor_algebraic_dichotomy_k2_vs_k3)

/-! ## Section 1: Exact Isomorphism with `SimpleGraphSpec` & `GraphKColoringCNFCore` -/

/-- Convert a decidable Mathlib `SimpleGraph (Fin n)` into a `SimpleGraphSpec n`. -/
def toSimpleGraphSpec {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    SimpleGraphSpec n where
  adj u v := decide (G.Adj u v)
  symm u v := by
    by_cases h : G.Adj u v
    · have h' : G.Adj v u := G.symm.symm u v h
      simp [h, h']
    · have h' : ¬ G.Adj v u := fun hvu => h (G.symm.symm v u hvu)
      simp [h, h']
  irrefl u := by
    simp

/-- Convert a `SimpleGraphSpec n` into a Mathlib `SimpleGraph (Fin n)`. -/
def ofSimpleGraphSpec {n : Nat} (G : SimpleGraphSpec n) : SimpleGraph (Fin n) where
  Adj u v := G.adj u v = true
  symm := ⟨fun u v h => by rw [G.symm v u]; exact h⟩
  loopless := ⟨fun u h => by rw [G.irrefl u] at h; cases h⟩

/-- Decidable adjacency for `ofSimpleGraphSpec G`. -/
instance instDecidableRelOfSimpleGraphSpec {n : Nat} (G : SimpleGraphSpec n) :
    DecidableRel (ofSimpleGraphSpec G).Adj :=
  fun u v => by dsimp [ofSimpleGraphSpec]; infer_instance

/-- Adjacency characterization for `toSimpleGraphSpec G`. -/
@[simp] theorem toSimpleGraphSpec_adj_iff {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (u v : Fin n) :
    (toSimpleGraphSpec G).adj u v = true ↔ G.Adj u v := by
  simp [toSimpleGraphSpec]

/-- Round-trip identity `toSimpleGraphSpec (ofSimpleGraphSpec G) = G`. -/
theorem toSimpleGraphSpec_ofSimpleGraphSpec {n : Nat} (G : SimpleGraphSpec n) :
    toSimpleGraphSpec (ofSimpleGraphSpec G) = G := by
  cases G with
  | mk adj symm irrefl =>
    dsimp [toSimpleGraphSpec, ofSimpleGraphSpec]
    congr 1
    funext u v
    exact Bool.decide_eq_true

/-- Exact equivalence between `Wig83.IsKColorable G k` and
`GraphKColoringCNFCore.IsKColorable (toSimpleGraphSpec G) k`. -/
theorem isKColorable_iff_spec {n k : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    PNP.Wig83.IsKColorable G k ↔
      PNP.GraphKColoringCNFCore.IsKColorable (toSimpleGraphSpec G) k := by
  constructor
  · rintro ⟨f, hf_lt, hf_adj⟩
    refine ⟨fun u => ⟨f u, hf_lt u⟩, fun u v hadj heq => ?_⟩
    have hadj' : G.Adj u v := (toSimpleGraphSpec_adj_iff G u v).mp hadj
    exact hf_adj u v hadj' (congrArg Fin.val heq)
  · rintro ⟨χ, hχ⟩
    refine ⟨fun u => (χ u).val, fun u => (χ u).isLt, fun u v hadj heq => ?_⟩
    have hadj' : (toSimpleGraphSpec G).adj u v = true := (toSimpleGraphSpec_adj_iff G u v).mpr hadj
    exact hχ u v hadj' (Fin.ext heq)

/-! ## Section 2: Bridge 1 — Polynomial-Time Independent Sets & Vertex Covers -/

/-- The `c`-th color class `{v : Fin n | f v = c}` of a coloring `f`. -/
def colorClass {n : Nat} (f : Fin n → Nat) (c : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => f v = c)

/-- Every color class of a proper coloring is an independent set of `toSimpleGraphSpec G`. -/
theorem colorClass_isIndSet {n c k : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Nat} (hf : IsProperColoring G k f) :
    IsIndSet (toSimpleGraphSpec G) (colorClass f c) := by
  intro u hu v hv
  simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  by_contra hne
  have htrue : (toSimpleGraphSpec G).adj u v = true := by
    cases h : (toSimpleGraphSpec G).adj u v
    · exact absurd h hne
    · rfl
  have hadj : G.Adj u v := (toSimpleGraphSpec_adj_iff G u v).mp htrue
  exact hf.2 u v hadj (hu.trans hv.symm)

/-- Computable selection of a largest color class among colors `0, 1, ..., numColors - 1`. -/
def largestColorClass {n : Nat} (f : Fin n → Nat) (numColors : Nat) : Finset (Fin n) :=
  (List.range numColors).foldl
    (fun best c =>
      let cur := colorClass f c
      if best.card < cur.card then cur else best)
    ∅

private theorem foldl_largestColorClass_spec {n : Nat} (f : Fin n → Nat) (l : List Nat)
    (init : Finset (Fin n)) :
    let best := l.foldl (fun b c => let cur := colorClass f c; if b.card < cur.card then cur else b) init
    (best = init ∨ ∃ c ∈ l, best = colorClass f c) ∧
    init.card ≤ best.card ∧
    (∀ c ∈ l, (colorClass f c).card ≤ best.card) := by
  induction l generalizing init with
  | nil =>
    exact ⟨Or.inl rfl, Nat.le_refl _, fun _ h => by cases h⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    set next := if init.card < (colorClass f a).card then colorClass f a else init
    have hnext_init : init.card ≤ next.card := by
      dsimp only [next]; split_ifs <;> omega
    have hnext_a : (colorClass f a).card ≤ next.card := by
      dsimp only [next]; split_ifs <;> omega
    have hnext_or : next = init ∨ next = colorClass f a := by
      dsimp only [next]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    obtain ⟨h1, h2, h3⟩ := ih next
    refine ⟨?_, Nat.le_trans hnext_init h2, ?_⟩
    · rcases h1 with heq | ⟨c, hc, heq⟩
      · rcases hnext_or with hni | hna
        · exact Or.inl (heq.trans hni)
        · exact Or.inr ⟨a, List.mem_cons_self, heq.trans hna⟩
      · exact Or.inr ⟨c, List.mem_cons_of_mem a hc, heq⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hct
      · exact Nat.le_trans hnext_a h2
      · exact h3 c hct

/-- `largestColorClass f numColors` is an independent set of `toSimpleGraphSpec G` whenever `f` is
a proper `numColors`-coloring of `G`. -/
theorem largestColorClass_isIndSet {n numColors : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {f : Fin n → Nat} (hf : IsProperColoring G numColors f) :
    IsIndSet (toSimpleGraphSpec G) (largestColorClass f numColors) := by
  have hspec := (foldl_largestColorClass_spec f (List.range numColors) ∅).1
  dsimp only [largestColorClass]
  rcases hspec with h0 | ⟨c, _, heq⟩
  · rw [h0]
    intro u hu; cases hu
  · rw [heq]
    exact colorClass_isIndSet hf

/-- Pigeonhole cardinality bound: every proper `numColors`-coloring `f` on `Fin n` has
`n ≤ numColors * (largestColorClass f numColors).card`. -/
theorem largestColorClass_pigeonhole {n numColors : Nat} {f : Fin n → Nat}
    (hlt : ∀ u : Fin n, f u < numColors) :
    n ≤ numColors * (largestColorClass f numColors).card := by
  have hle_each : ∀ c ∈ Finset.range numColors,
      (colorClass f c).card ≤ (largestColorClass f numColors).card := by
    intro c hc
    have hmem : c ∈ List.range numColors := List.mem_range.mpr (Finset.mem_range.mp hc)
    exact (foldl_largestColorClass_spec f (List.range numColors) ∅).2.2 c hmem
  have hpart : (Finset.range numColors).biUnion (colorClass f) = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_range, colorClass, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    exact ⟨f v, hlt v, rfl⟩
  have hsum : n ≤ ∑ c ∈ Finset.range numColors, (colorClass f c).card := by
    calc n = (Finset.univ : Finset (Fin n)).card := (by rw [Finset.card_univ, Fintype.card_fin])
      _ = ((Finset.range numColors).biUnion (colorClass f)).card := by rw [hpart]
      _ ≤ ∑ c ∈ Finset.range numColors, (colorClass f c).card := Finset.card_biUnion_le
  have hbound : ∑ c ∈ Finset.range numColors, (colorClass f c).card ≤
      ∑ _c ∈ Finset.range numColors, (largestColorClass f numColors).card :=
    Finset.sum_le_sum hle_each
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hbound
  exact Nat.le_trans hsum hbound

/-- **Wigderson's Polynomial-Time Independent-Set & Vertex-Cover Corollary
(`wigdersonKColor_indSet_corollary`):**
for every `k ≥ 2`, `n ≥ 1`, and every `k`-colorable `n`-vertex graph `G`, the largest color class
`I := largestColorClass (wigdersonKColor k G).color (wigdersonKColor k G).numColors` is an
explicit computable independent set satisfying:
1. `IsIndSet (toSimpleGraphSpec G) I` and `I.card ≤ indNumber (toSimpleGraphSpec G)`;
2. `n ≤ k * ceilWigBound k n * I.card` and `HasIndSet (toSimpleGraphSpec G) (n / (k * ceilWigBound k n))`;
3. `n ≤ k ^ (k - 1) * I.card ^ (k - 1)` (i.e., `|I| ≥ n ^ (1 / (k - 1)) / k`);
4. `IsVertexCover (toSimpleGraphSpec G) (Finset.univ \ I)` and
   `vertexCoverNumber (toSimpleGraphSpec G) ≤ n - I.card`. -/
theorem wigdersonKColor_indSet_corollary {k n : Nat} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hcol : PNP.Wig83.IsKColorable G k) :
    let res := wigdersonKColor k G
    let I := largestColorClass res.color res.numColors
    IsIndSet (toSimpleGraphSpec G) I ∧
    I.card ≤ indNumber (toSimpleGraphSpec G) ∧
    n ≤ k * ceilWigBound k n * I.card ∧
    HasIndSet (toSimpleGraphSpec G) (n / (k * ceilWigBound k n)) ∧
    n ≤ k ^ (k - 1) * I.card ^ (k - 1) ∧
    IsVertexCover (toSimpleGraphSpec G) (Finset.univ \ I) ∧
    vertexCoverNumber (toSimpleGraphSpec G) ≤ n - I.card := by
  dsimp only
  set res := wigdersonKColor k G
  set I := largestColorClass res.color res.numColors
  obtain ⟨hprop, hnum_le, _, _⟩ := wigderson83_k_colorable_approx hk hcol
  have hind : IsIndSet (toSimpleGraphSpec G) I := largestColorClass_isIndSet hprop
  have hle_alpha : I.card ≤ indNumber (toSimpleGraphSpec G) := card_le_indNumber hind
  have hpig : n ≤ res.numColors * I.card := largestColorClass_pigeonhole hprop.1
  have hlin : n ≤ k * ceilWigBound k n * I.card :=
    Nat.le_trans hpig (Nat.mul_le_mul_right I.card hnum_le)
  have hdiv_le : n / (k * ceilWigBound k n) ≤ I.card :=
    Nat.div_le_of_le_mul hlin
  have hhas : HasIndSet (toSimpleGraphSpec G) (n / (k * ceilWigBound k n)) :=
    hasIndSet_of_le hdiv_le ⟨I, rfl, hind⟩
  have hpow_root : n ≤ k ^ (k - 1) * I.card ^ (k - 1) := by
    have hpow_c := wigderson83_k_colorable_pow hk hn hcol
    have hpig_pow : n ^ (k - 1) ≤ (res.numColors * I.card) ^ (k - 1) :=
      Nat.pow_le_pow_left hpig (k - 1)
    rw [Nat.mul_pow] at hpig_pow
    have hchain : n ^ (k - 1) ≤ k ^ (k - 1) * n ^ (k - 2) * I.card ^ (k - 1) :=
      Nat.le_trans hpig_pow (Nat.mul_le_mul_right (I.card ^ (k - 1)) hpow_c)
    have hsplit : n ^ (k - 1) = n ^ (k - 2) * n := by
      have heq : k - 1 = (k - 2) + 1 := by omega
      rw [heq, Nat.pow_succ]
    have hrearr : k ^ (k - 1) * n ^ (k - 2) * I.card ^ (k - 1) =
        n ^ (k - 2) * (k ^ (k - 1) * I.card ^ (k - 1)) := by
      rw [Nat.mul_comm (k ^ (k - 1)) (n ^ (k - 2)), Nat.mul_assoc]
    rw [hsplit, hrearr] at hchain
    exact Nat.le_of_mul_le_mul_left hchain (Nat.pow_pos hn)
  have hvc : IsVertexCover (toSimpleGraphSpec G) (Finset.univ \ I) := by
    rw [vertexCover_iff_indSet_complement]
    have hcomp : Finset.univ \ (Finset.univ \ I) = I := by
      ext v; simp
    rwa [hcomp]
  have hgallai := indNumber_add_vertexCoverNumber (toSimpleGraphSpec G)
  exact ⟨hind, hle_alpha, hlin, hhas, hpow_root, hvc, by omega⟩

/-- **Specialized `3`-Colorable `√n / 3` Independent-Set Corollary
(`wigderson3Color_sqrt_indSet_corollary`):**
every `3`-colorable `n`-vertex graph (`n ≥ 1`) yields an explicit polynomial-time independent set
`I` from `wigderson3Color G` satisfying `n ≤ 3 * ceilSqrt n * I.card` and `n ≤ 9 * (I.card ^ 2)`
(i.e., `|I| ≥ √n / 3`). -/
theorem wigderson3Color_sqrt_indSet_corollary {n : Nat} (hn : 1 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (h3 : PNP.Wig83.IsKColorable G 3) :
    let res := wigderson3Color G
    let I := largestColorClass res.color res.numColors
    IsIndSet (toSimpleGraphSpec G) I ∧
    n ≤ 3 * ceilSqrt n * I.card ∧
    n ≤ 9 * (I.card ^ 2) ∧
    I.card ≤ indNumber (toSimpleGraphSpec G) := by
  dsimp only
  set res := wigderson3Color G
  set I := largestColorClass res.color res.numColors
  have hprop := wigderson3Color_isProper G
  have hbound := (wigderson3Color_numColors_le h3).2
  have hsq := wigderson3Color_numColors_sq_le hn h3
  have hind : IsIndSet (toSimpleGraphSpec G) I := largestColorClass_isIndSet hprop
  have hpig : n ≤ res.numColors * I.card := largestColorClass_pigeonhole hprop.1
  have hlin : n ≤ 3 * ceilSqrt n * I.card :=
    Nat.le_trans hpig (Nat.mul_le_mul_right I.card hbound)
  have hsq_ind : n ≤ 9 * (I.card ^ 2) := by
    have hp2 : n ^ 2 ≤ (res.numColors * I.card) ^ 2 := Nat.pow_le_pow_left hpig 2
    rw [Nat.mul_pow] at hp2
    have hchain : n ^ 2 ≤ (9 * n) * I.card ^ 2 :=
      Nat.le_trans hp2 (Nat.mul_le_mul_right (I.card ^ 2) hsq)
    have hlhs : n ^ 2 = n * n := sq n
    have hrhs : (9 * n) * I.card ^ 2 = n * (9 * I.card ^ 2) := by
      rw [Nat.mul_comm 9 n, Nat.mul_assoc]
    rw [hlhs, hrhs] at hchain
    exact Nat.le_of_mul_le_mul_left hchain hn
  exact ⟨hind, hlin, hsq_ind, card_le_indNumber hind⟩

/-- Bridge combining Wigderson's guaranteed `Ω(n ^ (1 / (k - 1)))` independent set on
`k`-colorable graphs with the Beame–Impagliazzo–Sabharwal sparse/random independent-set
proof-complexity atlas (`graph_independent_set_proof_complexity_grand_atlas`). -/
theorem bridge_independent_set_and_proof_complexity_atlas :
    (∀ {k n : Nat}, 2 ≤ k → 1 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], PNP.Wig83.IsKColorable G k →
        let res := wigdersonKColor k G
        let I := largestColorClass res.color res.numColors
        IsIndSet (toSimpleGraphSpec G) I ∧
        n ≤ k ^ (k - 1) * I.card ^ (k - 1) ∧
        I.card ≤ indNumber (toSimpleGraphSpec G)) ∧
    GraphIndependentSetProofComplexityAtlasPackage :=
  ⟨fun hk hn _ _ hcol =>
    let h := wigdersonKColor_indSet_corollary hk hn hcol
    ⟨h.1, h.2.2.2.2.1, h.2.1⟩,
   graph_independent_set_proof_complexity_grand_atlas⟩

/-! ## Section 3: Bridge 2 — Exact `k = 2` vs. `k ≥ 3` Proof-Complexity Dichotomy -/

/-- Whenever `bipartiteTwoColor G` produces an odd-cycle certificate `C`, the propositional
`2`-coloring CNF `kColorCNF (toSimpleGraphSpec G) 2` admits a width-`≤ 2`, linear-size
(`≤ 16 * n + 11`) `DAGRes` refutation. -/
theorem bridge_bipartite_oddCycle_to_dagRes {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {C : List (Fin n)} (hC : bipartiteTwoColor G = .oddCycle C) :
    IsOddCycle G C ∧
    ¬ PNP.GraphKColoringCNFCore.IsKColorable (toSimpleGraphSpec G) 2 ∧
    ∃ π : PNP.DAGResolutionWidthSize.DAGResProof (kColorCNF (toSimpleGraphSpec G) 2),
      π.width ≤ 2 ∧ π.size ≤ 16 * n + 11 := by
  have hodd := (bipartiteTwoColor_correct G).2 C hC
  have hnot_spec : ¬ PNP.GraphKColoringCNFCore.IsKColorable (toSimpleGraphSpec G) 2 :=
    fun h => hodd.2 ((isKColorable_iff_spec G).mpr h)
  exact ⟨hodd.1, hnot_spec, twoColorCNF_poly_dagRes hnot_spec⟩

/-- Any satisfying assignment of `kColorCNF (toSimpleGraphSpec G) k` (`k ≥ 2`) triggers Wigderson's
`k * ceilWigBound k n` polynomial-time approximate coloring. -/
theorem bridge_kColorCNF_sat_to_wigderson {k n : Nat} (hk : 2 ≤ k)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hsat : ∃ a : PNP.FiniteSearch.Assignment (n * k),
      (kColorCNF (toSimpleGraphSpec G) k).eval a = true) :
    IsProperColoring G (wigdersonKColor k G).numColors (wigdersonKColor k G).color ∧
    (wigdersonKColor k G).numColors ≤ k * ceilWigBound k n ∧
    (wigdersonKColor k G).steps ≤ (3 * k + 1) * (n * n * n) := by
  have hcol_spec : PNP.GraphKColoringCNFCore.IsKColorable (toSimpleGraphSpec G) k :=
    (kColorCNF_sat_iff_properColoring (toSimpleGraphSpec G)).mp hsat
  have hcol : PNP.Wig83.IsKColorable G k := (isKColorable_iff_spec G).mpr hcol_spec
  have h := wigderson83_k_colorable_approx hk hcol
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- Bridge pairing Wigderson's polynomial-time `k * ceilWigBound k n` approximation for all
`k ≥ 2` against the Lauria–Nordström sharp `k = 2` vs. `k ≥ 3` algebraic & Gröbner-basis
phase transition (`kColor_algebraic_dichotomy_k2_vs_k3`). -/
theorem bridge_coloring_dichotomy_and_approximation :
    (∀ {k n : Nat}, 2 ≤ k →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], PNP.Wig83.IsKColorable G k →
        IsProperColoring G (wigdersonKColor k G).numColors (wigdersonKColor k G).color ∧
        (wigdersonKColor k G).numColors ≤ k * ceilWigBound k n ∧
        (wigdersonKColor k G).steps ≤ (3 * k + 1) * (n * n * n)) ∧
    (∀ {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {C : List (Fin n)},
      bipartiteTwoColor G = .oddCycle C →
        ∃ π : PNP.DAGResolutionWidthSize.DAGResProof (kColorCNF (toSimpleGraphSpec G) 2),
          π.width ≤ 2 ∧ π.size ≤ 16 * n + 11) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat} {G : SimpleGraphSpec n},
      ¬ PNP.GraphKColoringCNFCore.IsKColorable G 2 →
      ∃ π : PNP.AlgebraicProofCore.PCProof F
          (PNP.AlgebraicGraphColoringEncodingCore.kColorBoolPoly F G 2),
        π.deg ≤ 2 ∧ π.size ≤ 156 * n + 20) ∧
    (∀ {k : Nat}, 3 ≤ k →
      ∀ (F : Type) [Field F] {n : Nat}, 160000 * k + 4000000 ≤ n →
        let G := PNP.LauriaNordstromColoringGroebnerLB.lnHardGraph n k
        ¬ PNP.GraphKColoringCNFCore.IsKColorable G k ∧
        ∀ π : PNP.AlgebraicProofCore.PCProof F
            (PNP.AlgebraicGraphColoringEncodingCore.kColorBoolPoly F G k),
          n / 40000 < π.deg) :=
  ⟨fun hk _ _ hcol =>
     let h := wigderson83_k_colorable_approx hk hcol
     ⟨h.1, h.2.1, h.2.2.2⟩,
   fun _ _ _ hC => (bridge_bipartite_oddCycle_to_dagRes hC).2.2,
   fun F _ _ {_ _} hnot => (kColor_algebraic_dichotomy_k2_vs_k3.1 F hnot).1,
   fun {_} hk F _ {_} hn =>
     let h := (kColor_algebraic_dichotomy_k2_vs_k3.2 hk).1 F hn
     ⟨h.1.1, h.2.1⟩⟩

/-! ## Section 4: Bridge 3 — Advice, Self-Reducibility, Barriers, & Master Capstone -/

/-- Unified capstone atlas for Avi Wigderson (1983), *Improving the performance guarantee for
approximate graph coloring* (*J. ACM* 30(4):729–735, 1983; *STOC '82*, pp. 325–329):
combines (1) the `3 ⌈√n⌉` and `2 ⌈√(2n)⌉` `3`-coloring algorithms, (2) the general
`k * ceilWigBound k n` (`k * n ^ (1 - 1 / (k - 1))`) inductive `k`-coloring theorem with cubic
step bound, (3) concrete non-vacuity, adversarial greedy `Ω(n)` vs `O(√n)` separation, and
`Θ(√n)` tightness witnesses, (4) the `Ω(n ^ (1 / (k - 1)))` independent-set / Gallai vertex-cover
bridge, (5) the `k = 2` vs `k ≥ 3` Resolution & Gröbner proof-complexity dichotomy, and
(6) cross-domain links to constructive Karp–Lipton self-reduction, QBF oracle non-collapse,
the seven-way `¬ InP satWord` equivalence, and `InP coSatWord ↔ InP satWord`. -/
theorem approx_graph_coloring_wigderson83_atlas :
    -- 1. Flagship Wigderson (1983) 3-colorable & general k-colorable theorems
    (∀ {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], PNP.Wig83.IsKColorable G 3 →
      IsProperColoring G (wigderson3Color G).numColors (wigderson3Color G).color ∧
      (wigderson3Color G).numColors ≤ 3 * ceilSqrt n ∧
      (wigderson3ColorSharp G).numColors ≤ 2 * ceilSqrt (2 * n) ∧
      (wigderson3Color G).steps ≤ 5 * (n * n * n)) ∧
    (∀ {k n : Nat}, 2 ≤ k → 1 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], PNP.Wig83.IsKColorable G k →
        IsProperColoring G (wigdersonKColor k G).numColors (wigdersonKColor k G).color ∧
        (wigdersonKColor k G).numColors ≤ k * ceilWigBound k n ∧
        (wigdersonKColor k G).numColors ^ (k - 1) ≤ k ^ (k - 1) * n ^ (k - 2) ∧
        (wigdersonKColor k G).steps ≤ (3 * k + 1) * (n * n * n)) ∧
    -- 2. Concrete witnesses, greedy Ω(n) vs O(√n) separation, & Θ(√n) tightness
    (IsKColorable petersenGraph 3 ∧ ¬ IsKColorable petersenGraph 2 ∧
      (∀ {m : Nat} (hm : 73 ≤ m),
        greedyColor (crownGraph m) ⟨2 * m - 1, by omega⟩ = m - 1 ∧
        (wigderson3Color (crownGraph m)).numColors < m) ∧
      (∀ {s : Nat}, 1 ≤ s →
        2 * s ≤ (wigderson3Color (tripartiteBlocksGraph s)).numColors ∧
        (wigderson3Color (tripartiteBlocksGraph s)).numColors ≤ 6 * s)) ∧
    -- 3. Independent-set & proof-complexity bridges
    (∀ {n : Nat}, 1 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      PNP.Wig83.IsKColorable G 3 →
        let res := wigderson3Color G
        let I := largestColorClass res.color res.numColors
        IsIndSet (toSimpleGraphSpec G) I ∧ n ≤ 9 * (I.card ^ 2)) ∧
    GraphIndependentSetProofComplexityAtlasPackage ∧
    -- 4. Advice, self-reducibility, & P vs NP barrier links
    ((∀ {n₁ n₂ c k : Nat} (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
      (∀ m ≤ (PNP.SATCertificate.encodeFormula φ).length,
        ∃ C : PNP.OracleCircuit.Circuit,
          (PNP.OracleCircuit.encode C).length ≤ c * (m + 1) ^ k ∧
          PNP.ConstructiveKarpLipton.ComputesSlice C PNP.SATCertificate.satWord m) →
      (PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
        ∃ pkt : PNP.OracleCircuit.Word,
          pkt.length ≤ (2 * c + 3) * ((PNP.SATCertificate.encodeFormula φ).length + 1) ^ (k + 1) ∧
          ∀ (u : PNP.OracleCircuit.Word) (hu : u.length = n₁),
            (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
              (fun i => PNP.OracleCircuit.lookup
                (PNP.ConstructiveKarpLipton.circuitSelfReduce
                  (PNP.ConstructiveKarpLipton.packetCircuits pkt)
                  (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)) ∧
      (¬ ∃ e : Nat, ∀ A : PNP.OracleCircuit.Word → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : PNP.OracleCircuit.Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (PNP.SATCertificate.InP PNP.OptimalProofSystems.coSatWord ↔
        PNP.SATCertificate.InP PNP.SATCertificate.satWord)) :=
  ⟨fun G _ h3 =>
     ⟨wigderson3Color_isProper G, (wigderson3Color_numColors_le h3).2,
      (wigderson3ColorSharp_spec h3).2.1, (wigderson3Color_steps_le G).2⟩,
   fun hk hn _ _ hcol =>
     let h := wigderson83_k_colorable_approx hk hcol
     ⟨h.1, h.2.1, wigderson83_k_colorable_pow hk hn hcol, h.2.2.2⟩,
   ⟨concrete_nonvacuity_witnesses.2.2.1, concrete_nonvacuity_witnesses.2.2.2.1,
    fun hm =>
      let h := greedy_vs_wigderson3Color_separation hm
      ⟨h.2.1, h.2.2.2⟩,
    fun hs =>
      let h := wigderson3Color_theta_sqrt_sharpness hs
      ⟨h.2.2.2.1, Nat.le_trans h.2.2.2.2.1 h.2.2.2.2.2⟩⟩,
   fun hn _ _ h3 =>
     let h := wigderson3Color_sqrt_indSet_corollary hn h3
     ⟨h.1, h.2.2.1⟩,
   graph_independent_set_proof_complexity_grand_atlas,
   ⟨fun φ hSat => PNP.ConstructiveKarpLipton.constructive_karp_lipton_word_packet φ hSat,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
    PNP.OptimalProofSystems.inP_coSatWord_iff_inP_satWord⟩⟩

end PNP.Wig83.Atlas
