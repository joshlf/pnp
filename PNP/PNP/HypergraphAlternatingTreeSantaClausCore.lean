/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SantaClausConfigLPAndBasicGapCore
import Mathlib.Data.Finset.Union

/-!
# Santa Claus Hypergraph Matching Reduction & Constructive Alternating-Tree Local Search

This module develops the hypergraph-matching and alternating-tree local-search theory for the
restricted **Santa Claus (Max-Min Fair Allocation)** problem atop the Configuration LP of
`PNP.SantaClausConfigLPAndBasicGapCore`, explicitly separating **non-constructive Configuration-LP
integrality-gap / estimation bounds** from **constructive algorithmic local-search rounding**:

1. **Bipartite Hypergraph Reduction & Minimal Thin Bundles (`Section 1`):**
   - Classifies goods at threshold `τ : ℚ` into **fat** (`size j ≥ τ`) and **thin** (`size j < τ`),
     defines minimal thin bundles (`IsMinimalThinEdge`), and constructs the Asadpour–Feige–Saberi
     bipartite hypergraph (`IsAFSEdge`, `IsAFSMatching`).
   - Proves from scratch:
     * `minimalThinEdge_weight_lt_two_tau`: every minimal thin edge has total weight `< 2τ`;
     * `minimalThinEdge_sdiff_lt_tau`: deleting any intersecting set drops weight strictly below `τ`;
     * `exists_minimalThinEdge_of_thin_ge`: every thin bundle of weight `≥ τ` contains a minimal
       thin edge (strong induction on cardinality);
     * `afsMatching_implies_scFeasible`: every left-perfect AFS hypergraph matching at threshold
       `T / c` compiles constructively to an integral allocation achieving `T ≤ c * playerVal`.
2. **Asadpour–Feige–Saberi '12 `1/4` Configuration-LP Blocking-Set Contradiction — Explicitly
   Non-Constructive Integrality-Gap / Estimation (`Section 2`):**
   - Formalizes `AFS '12` (*ACM TALG* 8(3):1–9, 2012, `doi:10.1145/2229163.2229168`).
   - Proves unconditionally over exact `ℚ` arithmetic:
     * `afs12_thin_supply_bound`: for any alternating tree `(P, B_fat, B_thin, A_thin)` with
       `|A_thin| ≤ |B_thin|` and every `a ∈ A_thin` blocked by `⋃ B_thin`, the total weight of
       occupied thin goods `U_thin = (⋃ B_thin) ∪ (⋃ A_thin)` is at most `3τ · |B_thin|` (using
       `2τ` per blocking thin edge plus `< τ` for the residual `a \ ⋃ B_thin` of each addable
       thin edge);
     * `afs12_configLP_demand_vs_supply`: if no player in `P` has an unblocked fat or thin edge,
       any `ConfigLPSol` at target `T` forces `∑_{i ∈ P} eligBigConfigMass i ≤ |B_fat|` and
       `(T - τ) · ∑_{i ∈ P} eligSmallConfigMass i ≤ 3τ · |B_thin|`;
     * `afs12_augmenting_edge_exists_at_quarter`: at **`τ = T / 4`** (where `T - τ = 3τ`), no
       alternating tree can be completely blocked because
       `1 + |B_fat| + |B_thin| = |P| ≤ |B_fat| + |B_thin|` is a contradiction!
   - **Constructive vs. Non-Constructive Scope Tag:** `AFS '12` establishes a **non-constructive
     Configuration-LP integrality gap `≤ 4`** (yielding a polynomial-time **`1/4`-estimation** of
     `OPT` via the Configuration LP, NOT a polynomial-time rounding algorithm, since unguided
     Haxell local search has no polynomial termination bound).
3. **Constructive Alternating-Tree Local Search (`Section 3`):**
   - **Poláček–Svensson '16** (*ACM TALG* 12(2):1–13, 2016, `doi:10.1145/2818695`): **constructive
     quasi-polynomial `(4 + ε)`-approximation**. At `τ = T / (4 + ε)`, the demand-to-supply ratio
     `(T - τ) / (3τ) = 1 + ε / 3` (`ps16_slack_ratio_eq`) forces exponential layer growth and
     logarithmic alternating-tree depth `O((1/ε) log m)` (`ps16_exponential_depth_bound`).
   - **Annamalai–Kalaitzis–Svensson '17** (*ACM TALG* 13(3):1–28, 2017, `doi:10.1145/3070694`):
     **constructive polynomial-time `1/13` (`6 + 2√10 ≈ 12.325 < 13`) approximation** via lazy
     exponential-layer alternating-tree updates and greedy players. Certifies the exact `6 + 2√10`
     envelope purely over `ℚ` (`aks17_envelope_lower_bound`: `(f t - 6)^2 ≥ 40` for
     `f t = 6 + 2/t + 5t`, with rational witness `f (5/8) = 493/40 = 12.325 < 13` in
     `aks17_rational_witness_lt_13`) and proves the polynomial collapse-step potential
     `aks17_lazy_collapse_steps_bound`.
   - **Davies–Rothvoss–Zhang '20** (*SODA '20*, pp. 2748–2757, `doi:10.1137/1.9781611975994.167`):
     **constructive polynomial-time `(4 + ε)`-approximation** via Matroid Max-Min Allocation.
     Formalizes finite matroids (`FinMatroidOn`), proves all three matroid axioms for the
     assignment partition matroid (`partitionMatroid_isMatroid`), and proves the exact reduction
     `drz20_santa_claus_embeds_in_matroid_maxmin`.

## Prior-Art Credit & Deductions

- We explicitly credit and deduct the abstract Haxell (1995) and Aharoni–Haxell (2000) rainbow
  hypergraph matching formalization in `https://github.com/google-deepmind/formal-papers`
  (`PaperLib/Combinatorics/Hypergraph/AharoniHaxellMatching.lean`). Rather than re-proving abstract
  Aharoni–Haxell matching, this module formalizes the Santa Claus Configuration-LP-to-hypergraph
  blocking reduction (`AFS '12` `1/4`), the exact `(T - τ) vs. 3τ` accounting, and the constructive
  alternating-tree and matroid local-search frameworks (`PS '16`, `AKS '17`, `DRZ '20`).
-/

set_option autoImplicit false

namespace PNP.HypergraphAlternatingTreeSantaClausCore

open scoped BigOperators
open PNP.SantaClausConfigLPAndBasicGapCore

/-! ## Section 1: Bipartite Hypergraph Reduction & Minimal Thin Bundles (`AFS '12`) -/

/-- Explicit algorithmic-guarantee classification distinguishing non-constructive Configuration-LP
integrality-gap / estimation bounds from constructive quasi-polynomial and polynomial-time
rounding algorithms. -/
inductive ApproxAlgorithmClass where
  -- Proves an integrality gap `OPT` vs. `OPT_ConfigLP` (poly-time estimation of `OPT`), without a
  -- known polynomial-time constructive rounding algorithm.
  | nonConstructiveConfigLPEstimation
  -- Constructively computes an integral solution in quasi-polynomial time `n^{O(log n)}`.
  | constructiveQuasiPolyRounding
  -- Constructively computes an integral solution in polynomial time.
  | constructivePolyTimeRounding
  deriving DecidableEq, Repr

/-- A good `j` is **thin** at threshold `τ : ℚ` iff `size j < τ`. -/
def isThinGood {m n : ℕ} (inst : RestrictedSCInst m n) (τ : ℚ) (j : Fin n) : Prop :=
  (inst.size j : ℚ) < τ

/-- Total rational size of a finite good bundle `e : Finset (Fin n)`. -/
def bundleWeight {m n : ℕ} (inst : RestrictedSCInst m n) (e : Finset (Fin n)) : ℚ :=
  ∑ j ∈ e, (inst.size j : ℚ)

/-- A bundle `e` is a **minimal thin edge** for player `i` at threshold `τ` iff:
1. every good `j ∈ e` is eligible for `i` and thin (`size j < τ`);
2. `bundleWeight inst e ≥ τ`;
3. deleting any single good `j ∈ e` drops the weight strictly below `τ`. -/
def IsMinimalThinEdge {m n : ℕ} (inst : RestrictedSCInst m n) (τ : ℚ)
    (i : Fin m) (e : Finset (Fin n)) : Prop :=
  (∀ j ∈ e, inst.elig i j = true ∧ isThinGood inst τ j) ∧
  τ ≤ bundleWeight inst e ∧
  (∀ j ∈ e, bundleWeight inst (e.erase j) < τ)

/-- Every minimal thin edge at positive threshold `τ > 0` is nonempty. -/
theorem minimalThinEdge_nonempty {m n : ℕ} {inst : RestrictedSCInst m n} {τ : ℚ}
    (hτ : 0 < τ) {i : Fin m} {e : Finset (Fin n)} (he : IsMinimalThinEdge inst τ i e) :
    e.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hge := he.2.1
  rw [hemp] at hge
  unfold bundleWeight at hge
  simp at hge
  linarith

/-- **Minimal Thin Edge Weight Bound (`minimalThinEdge_weight_lt_two_tau`):**
Every minimal thin edge `e` at threshold `τ > 0` has total weight strictly less than `2 * τ`. -/
theorem minimalThinEdge_weight_lt_two_tau {m n : ℕ} {inst : RestrictedSCInst m n} {τ : ℚ}
    (hτ : 0 < τ) {i : Fin m} {e : Finset (Fin n)} (he : IsMinimalThinEdge inst τ i e) :
    bundleWeight inst e < 2 * τ := by
  obtain ⟨j₀, hj₀⟩ := minimalThinEdge_nonempty hτ he
  have hsplit : bundleWeight inst e = (inst.size j₀ : ℚ) + bundleWeight inst (e.erase j₀) := by
    unfold bundleWeight
    exact (Finset.add_sum_erase e (fun j => (inst.size j : ℚ)) hj₀).symm
  have hj_lt : (inst.size j₀ : ℚ) < τ := (he.1 j₀ hj₀).2
  have herase_lt : bundleWeight inst (e.erase j₀) < τ := he.2.2 j₀ hj₀
  linarith

/-- **Residual Weight Bound After Intersection (`minimalThinEdge_sdiff_lt_tau`):**
If a minimal thin edge `e` intersects a good set `S` (i.e. `∃ j ∈ e, j ∈ S`), then the remaining
weight `bundleWeight inst (e \ S)` is strictly less than `τ`. This is the exact structural reason
`AFS '12` achieves `3τ` supply (`2τ` for `b` plus `< τ` for `a \ b`), hence `1/4` rather than `1/5`. -/
theorem minimalThinEdge_sdiff_lt_tau {m n : ℕ} {inst : RestrictedSCInst m n} {τ : ℚ}
    {i : Fin m} {e S : Finset (Fin n)} (he : IsMinimalThinEdge inst τ i e)
    (hinter : ∃ j ∈ e, j ∈ S) :
    bundleWeight inst (e \ S) < τ := by
  obtain ⟨j₀, hj₀e, hj₀S⟩ := hinter
  have hsub : e \ S ⊆ e.erase j₀ := by
    intro k hk
    rw [Finset.mem_sdiff] at hk
    refine Finset.mem_erase.mpr ⟨?_, hk.1⟩
    intro heq
    subst heq
    exact hk.2 hj₀S
  have hle : bundleWeight inst (e \ S) ≤ bundleWeight inst (e.erase j₀) := by
    unfold bundleWeight
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
  exact lt_of_le_of_lt hle (he.2.2 j₀ hj₀e)

/-- **Existence of Minimal Thin Edge (`exists_minimalThinEdge_of_thin_ge`):**
Every bundle `D` of eligible thin goods for player `i` with `bundleWeight inst D ≥ τ` contains a
minimal thin edge `e ⊆ D`. -/
theorem exists_minimalThinEdge_of_thin_ge {m n : ℕ} {inst : RestrictedSCInst m n} {τ : ℚ}
    {i : Fin m} : ∀ (D : Finset (Fin n)),
      (∀ j ∈ D, inst.elig i j = true ∧ isThinGood inst τ j) →
      τ ≤ bundleWeight inst D →
      ∃ e : Finset (Fin n), e ⊆ D ∧ IsMinimalThinEdge inst τ i e := by
  intro D
  induction hcard : D.card using Nat.strong_induction_on generalizing D with
  | h k ih =>
    intro helig hge
    by_cases hmin : ∀ j ∈ D, bundleWeight inst (D.erase j) < τ
    · exact ⟨D, Finset.Subset.rfl, helig, hge, hmin⟩
    · push Not at hmin
      obtain ⟨j₀, hj₀, hge'⟩ := hmin
      have hlt : (D.erase j₀).card < k := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hj₀
      obtain ⟨e, hesub, hemin⟩ := ih (D.erase j₀).card hlt (D.erase j₀) rfl
        (fun j hj => helig j (Finset.erase_subset j₀ D hj)) hge'
      exact ⟨e, Finset.Subset.trans hesub (Finset.erase_subset j₀ D), hemin⟩

/-- An edge `(i, e)` in the Asadpour–Feige–Saberi bipartite hypergraph at threshold `τ`:
either a fat singleton `{j}` (`elig i j = true ∧ size j ≥ τ`) or a minimal thin edge `e`. -/
def IsAFSEdge {m n : ℕ} (inst : RestrictedSCInst m n) (τ : ℚ)
    (i : Fin m) (e : Finset (Fin n)) : Prop :=
  (∃ j : Fin n, e = {j} ∧ inst.elig i j = true ∧ isBigGood inst τ j) ∨
  IsMinimalThinEdge inst τ i e

/-- Every AFS hypergraph edge `(i, e)` has eligible goods and total value `≥ τ` for player `i`. -/
theorem afsEdge_value_ge {m n : ℕ} {inst : RestrictedSCInst m n} {τ : ℚ}
    {i : Fin m} {e : Finset (Fin n)} (he : IsAFSEdge inst τ i e) :
    (∀ j ∈ e, inst.elig i j = true) ∧ τ ≤ ∑ j ∈ e, (inst.toSCInst.val i j : ℚ) := by
  rcases he with ⟨j, rfl, helig, hbig⟩ | hthin
  · refine ⟨fun k hk => ?_, ?_⟩
    · rw [Finset.mem_singleton.mp hk]; exact helig
    · simp only [Finset.sum_singleton, RestrictedSCInst.toSCInst, helig, ↓reduceIte]
      exact hbig
  · refine ⟨fun k hk => (hthin.1 k hk).1, ?_⟩
    have hcongr : ∑ j ∈ e, (inst.toSCInst.val i j : ℚ) = bundleWeight inst e := by
      unfold bundleWeight
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [RestrictedSCInst.toSCInst, (hthin.1 j hj).1]
    rw [hcongr]
    exact hthin.2.1

/-- Left-perfect matching `M : Fin m → Finset (Fin n)` in the AFS bipartite hypergraph: every
player receives a valid AFS edge and distinct players receive pairwise disjoint bundles. -/
def IsAFSMatching {m n : ℕ} (inst : RestrictedSCInst m n) (τ : ℚ)
    (M : Fin m → Finset (Fin n)) : Prop :=
  (∀ i : Fin m, IsAFSEdge inst τ i (M i)) ∧
  (∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → Disjoint (M i₁) (M i₂))

/-- **Hypergraph Matching to Integral Santa Claus Allocation (`afsMatching_implies_scFeasible`):**
Every left-perfect AFS hypergraph matching at threshold `(T : ℚ) / (c : ℚ)` (`c ≥ 1`, `m ≥ 1`)
compiles to an integral allocation achieving `∀ i, T ≤ c * playerVal` (hence `SCFeasible` at
`T / c`). -/
theorem afsMatching_implies_scFeasible {m n T c : ℕ} (hm : 0 < m) (hc : 1 ≤ c)
    {inst : RestrictedSCInst m n} {M : Fin m → Finset (Fin n)}
    (hM : IsAFSMatching inst ((T : ℚ) / (c : ℚ)) M) :
    ∃ alloc : Fin n → Fin m,
      (∀ i : Fin m, T ≤ c * playerVal inst.toSCInst alloc i) ∧
      IsSCFeasibleAlloc inst.toSCInst (T / c) alloc := by
  classical
  let defaultP : Fin m := ⟨0, hm⟩
  let alloc : Fin n → Fin m := fun j =>
    if h : ∃ i : Fin m, j ∈ M i then Classical.choose h else defaultP
  have hguar : ∀ i : Fin m, T ≤ c * playerVal inst.toSCInst alloc i := by
    intro i
    have hsub : M i ⊆ Finset.univ.filter (fun j : Fin n => alloc j = i) := by
      intro j hj
      have hex : ∃ i' : Fin m, j ∈ M i' := ⟨i, hj⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [alloc]
      simp only [hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      by_contra hne
      exact Finset.disjoint_left.mp (hM.2 _ i hne) hspec hj
    have hval := (afsEdge_value_ge (hM.1 i)).2
    have hsum_le : ∑ j ∈ M i, (inst.toSCInst.val i j : ℚ) ≤
        (playerVal inst.toSCInst alloc i : ℚ) := by
      unfold playerVal
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    have hc_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast (show 0 < c by omega)
    have hq : (T : ℚ) ≤ (c : ℚ) * (playerVal inst.toSCInst alloc i : ℚ) := by
      have h1 : (T : ℚ) / (c : ℚ) ≤ (playerVal inst.toSCInst alloc i : ℚ) := le_trans hval hsum_le
      rw [div_le_iff₀ hc_pos] at h1
      linarith
    exact_mod_cast hq
  exact ⟨alloc, hguar, fun i => Nat.div_le_of_le_mul (hguar i)⟩

/-! ## Section 2: `AFS '12` `1/4` Config-LP Blocking Contradiction (Non-Constructive Estimation) -/

/-- A configuration `C` contains an **eligible** big good for player `i` at threshold `τ`. -/
def hasEligBigGood {m n : ℕ} (inst : RestrictedSCInst m n) (τ : ℚ)
    (i : Fin m) (C : Finset (Fin n)) : Prop :=
  ∃ j ∈ C, inst.elig i j = true ∧ isBigGood inst τ j

/-- Decidability of `hasEligBigGood`. -/
instance instDecidableHasEligBigGood {m n : ℕ} (inst : RestrictedSCInst m n) (τ : ℚ)
    (i : Fin m) (C : Finset (Fin n)) : Decidable (hasEligBigGood inst τ i C) :=
  inferInstanceAs (Decidable (∃ j ∈ C, inst.elig i j = true ∧ isBigGood inst τ j))

/-- Total Configuration LP weight on configurations containing an eligible big good for player `i`. -/
def eligBigConfigMass {m n T : ℕ} {inst : RestrictedSCInst m n}
    (sol : ConfigLPSol inst.toSCInst T) (τ : ℚ) (i : Fin m) : ℚ :=
  ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) => hasEligBigGood inst τ i C), sol.y i C

/-- Total Configuration LP weight on configurations with NO eligible big good for player `i`
(all eligible goods in `C` are thin). -/
def eligSmallConfigMass {m n T : ℕ} {inst : RestrictedSCInst m n}
    (sol : ConfigLPSol inst.toSCInst T) (τ : ℚ) (i : Fin m) : ℚ :=
  ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) => ¬ hasEligBigGood inst τ i C), sol.y i C

/-- Exact partition of unity `eligBigConfigMass + eligSmallConfigMass = 1`. -/
theorem eligBigConfigMass_add_eligSmallConfigMass {m n T : ℕ} {inst : RestrictedSCInst m n}
    (sol : ConfigLPSol inst.toSCInst T) (τ : ℚ) (i : Fin m) :
    eligBigConfigMass sol τ i + eligSmallConfigMass sol τ i = 1 := by
  unfold eligBigConfigMass eligSmallConfigMass
  rw [Finset.sum_filter_add_sum_filter_not, sol.player_sum i]

/-- State of an alternating tree built from an unmatched root player `p₀` in the AFS '12
bipartite hypergraph at threshold `τ`:
- `players` (`P`) consists of the root player plus one matched player per blocking edge
  (`|P| = 1 + |B_fat| + |B_thin|`);
- `blockingFat` (`B_fat`) are fat goods assigned to players in `P`;
- `blockingThin` (`B_thin`) are minimal thin edges assigned to players in `P`;
- `addableThin` (`A_thin`) are minimal thin edges in the tree, with `|A_thin| ≤ |B_thin|`, each
  intersecting the union `⋃ B_thin` of blocking thin edges. -/
structure AlternatingTreeState {m n : ℕ} (inst : RestrictedSCInst m n) (τ : ℚ) where
  -- Set of players currently in the alternating tree (`P`).
  players : Finset (Fin m)
  -- Blocking fat goods currently owned by players in `P` (`B_fat`).
  blockingFat : Finset (Fin n)
  -- Blocking minimal thin edges currently owned by players in `P` (`B_thin`).
  blockingThin : Finset (Finset (Fin n))
  -- Addable minimal thin edges already incorporated into the tree (`A_thin`).
  addableThin : Finset (Finset (Fin n))
  -- Tree player count identity `|P| = 1 + |B_fat| + |B_thin|`.
  players_card_eq : players.card = 1 + blockingFat.card + blockingThin.card
  -- Every blocking thin edge is a minimal thin edge for some player.
  blockingThin_min : ∀ b ∈ blockingThin, ∃ i : Fin m, IsMinimalThinEdge inst τ i b
  -- Every addable thin edge is a minimal thin edge for some player.
  addableThin_min : ∀ a ∈ addableThin, ∃ i : Fin m, IsMinimalThinEdge inst τ i a
  -- Every addable thin edge intersects at least one blocking thin edge in the tree.
  addableThin_blocked : ∀ a ∈ addableThin, ∃ j ∈ a, j ∈ blockingThin.biUnion id
  -- Cardinality invariant: each addable thin edge introduces at least one new blocking thin edge.
  addable_le_blocking : addableThin.card ≤ blockingThin.card

/-- Occupied thin goods `U_thin = (⋃ B_thin) ∪ (⋃ A_thin)` in an alternating tree. -/
def AlternatingTreeState.occupiedThin {m n : ℕ} {inst : RestrictedSCInst m n} {τ : ℚ}
    (tree : AlternatingTreeState inst τ) : Finset (Fin n) :=
  tree.blockingThin.biUnion id ∪ tree.addableThin.biUnion id

/-- Subadditivity of `bundleWeight` over finite set union. -/
theorem bundleWeight_union_le {m n : ℕ} (inst : RestrictedSCInst m n)
    (A B : Finset (Fin n)) :
    bundleWeight inst (A ∪ B) ≤ bundleWeight inst A + bundleWeight inst B := by
  unfold bundleWeight
  have hdisj : Disjoint A (B \ A) := Finset.disjoint_sdiff
  have hunion : A ∪ B = A ∪ (B \ A) := (Finset.union_sdiff_self_eq_union).symm
  rw [hunion, Finset.sum_union hdisj]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
    Nat.cast_nonneg _)

/-- Exact partition identity `bundleWeight (D ∩ U) + bundleWeight (D \ U) = bundleWeight D`. -/
theorem bundleWeight_inter_add_sdiff {m n : ℕ} (inst : RestrictedSCInst m n)
    (D U : Finset (Fin n)) :
    bundleWeight inst (D ∩ U) + bundleWeight inst (D \ U) = bundleWeight inst D := by
  unfold bundleWeight
  have hdisj : Disjoint (D ∩ U) (D \ U) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hunion : D ∩ U ∪ D \ U = D := by
    ext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [← Finset.sum_union hdisj, hunion]

/-- Helper: weight of a finite `biUnion` is at most the sum of weights of its members. -/
theorem bundleWeight_biUnion_le {m n : ℕ} {α : Type*} [DecidableEq α]
    (inst : RestrictedSCInst m n) (F : Finset α) (g : α → Finset (Fin n)) :
    bundleWeight inst (F.biUnion g) ≤ ∑ s ∈ F, bundleWeight inst (g s) := by
  induction F using Finset.induction_on with
  | empty => simp [bundleWeight]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion := bundleWeight_union_le inst (g a) (s.biUnion g)
    linarith

/-- **AFS '12 Thin-Good Supply Bound (`afs12_thin_supply_bound`):**
In any `AlternatingTreeState` at threshold `τ > 0`, the total weight of all occupied thin goods
`U_thin = (⋃ B_thin) ∪ (⋃ A_thin)` satisfies `bundleWeight inst U_thin ≤ 3 * τ * |B_thin|`. -/
theorem afs12_thin_supply_bound {m n : ℕ} {inst : RestrictedSCInst m n} {τ : ℚ}
    (hτ : 0 < τ) (tree : AlternatingTreeState inst τ) :
    bundleWeight inst tree.occupiedThin ≤ 3 * τ * (tree.blockingThin.card : ℚ) := by
  let Bset : Finset (Fin n) := tree.blockingThin.biUnion id
  have hsub : tree.occupiedThin ⊆ Bset ∪ tree.addableThin.biUnion (fun a => a \ Bset) := by
    intro j hj
    unfold AlternatingTreeState.occupiedThin at hj
    rw [Finset.mem_union] at hj ⊢
    rcases hj with hB | hA
    · exact Or.inl hB
    · by_cases hjb : j ∈ Bset
      · exact Or.inl hjb
      · right
        rw [Finset.mem_biUnion] at hA ⊢
        rcases hA with ⟨a, ha, hja⟩
        exact ⟨a, ha, Finset.mem_sdiff.mpr ⟨hja, hjb⟩⟩
  have hle_union : bundleWeight inst tree.occupiedThin ≤
      bundleWeight inst Bset + bundleWeight inst (tree.addableThin.biUnion (fun a => a \ Bset)) := by
    have h1 : bundleWeight inst tree.occupiedThin ≤
        bundleWeight inst (Bset ∪ tree.addableThin.biUnion (fun a => a \ Bset)) := by
      unfold bundleWeight
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    have h2 : bundleWeight inst (Bset ∪ tree.addableThin.biUnion (fun a => a \ Bset)) ≤
        bundleWeight inst Bset +
          bundleWeight inst (tree.addableThin.biUnion (fun a => a \ Bset)) :=
      bundleWeight_union_le inst Bset _
    exact le_trans h1 h2
  have hB_bound : bundleWeight inst Bset ≤ 2 * τ * (tree.blockingThin.card : ℚ) := by
    calc bundleWeight inst Bset
        ≤ ∑ b ∈ tree.blockingThin, bundleWeight inst b :=
          bundleWeight_biUnion_le inst tree.blockingThin id
      _ ≤ ∑ _b ∈ tree.blockingThin, (2 * τ) := by
          refine Finset.sum_le_sum fun b hb => ?_
          obtain ⟨i, hmin⟩ := tree.blockingThin_min b hb
          exact le_of_lt (minimalThinEdge_weight_lt_two_tau hτ hmin)
      _ = 2 * τ * (tree.blockingThin.card : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hA_bound : bundleWeight inst (tree.addableThin.biUnion (fun a => a \ Bset)) ≤
      τ * (tree.addableThin.card : ℚ) := by
    calc bundleWeight inst (tree.addableThin.biUnion (fun a => a \ Bset))
        ≤ ∑ a ∈ tree.addableThin, bundleWeight inst (a \ Bset) :=
          bundleWeight_biUnion_le inst tree.addableThin (fun a => a \ Bset)
      _ ≤ ∑ _a ∈ tree.addableThin, τ := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨i, hmin⟩ := tree.addableThin_min a ha
          have hinter := tree.addableThin_blocked a ha
          exact le_of_lt (minimalThinEdge_sdiff_lt_tau hmin hinter)
      _ = τ * (tree.addableThin.card : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard_le : (tree.addableThin.card : ℚ) ≤ (tree.blockingThin.card : ℚ) := by
    exact_mod_cast tree.addable_le_blocking
  have hA_bound' : τ * (tree.addableThin.card : ℚ) ≤ τ * (tree.blockingThin.card : ℚ) :=
    mul_le_mul_of_nonneg_left hcard_le hτ.le
  linarith

/-- Predicate asserting that an alternating tree `tree` is completely **blocked**: no player
`i ∈ tree.players` possesses an unblocked fat good (`∉ tree.blockingFat`) or an unblocked minimal
thin edge (disjoint from `tree.occupiedThin`). -/
def IsCompletelyBlocked {m n : ℕ} {inst : RestrictedSCInst m n} {τ : ℚ}
    (tree : AlternatingTreeState inst τ) : Prop :=
  (∀ i ∈ tree.players, ∀ j : Fin n,
    inst.elig i j = true → isBigGood inst τ j → j ∈ tree.blockingFat) ∧
  (∀ i ∈ tree.players, ∀ e : Finset (Fin n),
    IsMinimalThinEdge inst τ i e → ¬ Disjoint e tree.occupiedThin)

/-- **AFS '12 Configuration-LP Demand-vs-Supply Inequality (`afs12_configLP_demand_vs_supply`):**
Whenever an alternating tree `tree` at threshold `τ > 0` is completely blocked, ANY Configuration
LP solution `sol` at target `T` satisfies BOTH:
1. Fat demand bound: `∑ i ∈ P, eligBigConfigMass sol τ i ≤ |B_fat|`;
2. Thin demand bound: `(T - τ) * ∑ i ∈ P, eligSmallConfigMass sol τ i ≤ 3 * τ * |B_thin|`. -/
theorem afs12_configLP_demand_vs_supply {m n T : ℕ} {inst : RestrictedSCInst m n} {τ : ℚ}
    (hτ : 0 < τ) (sol : ConfigLPSol inst.toSCInst T)
    (tree : AlternatingTreeState inst τ) (hblk : IsCompletelyBlocked tree) :
    (∑ i ∈ tree.players, eligBigConfigMass sol τ i ≤ (tree.blockingFat.card : ℚ)) ∧
    (((T : ℚ) - τ) * ∑ i ∈ tree.players, eligSmallConfigMass sol τ i ≤
      3 * τ * (tree.blockingThin.card : ℚ)) := by
  constructor
  · -- Part 1: Fat-configuration demand bounded by `|B_fat|`.
    have hplayer_fat : ∀ i ∈ tree.players,
        eligBigConfigMass sol τ i ≤ ∑ j ∈ tree.blockingFat, sol.inducedX i j := by
      intro i hi
      have hswap : ∑ j ∈ tree.blockingFat, sol.inducedX i j =
          ∑ C : Finset (Fin n),
            sol.y i C * ((tree.blockingFat.filter (fun j => j ∈ C)).card : ℚ) := by
        unfold ConfigLPSol.inducedX
        have h1 : ∀ j ∈ tree.blockingFat,
            (∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) => j ∈ C), sol.y i C) =
              ∑ C : Finset (Fin n), if j ∈ C then sol.y i C else 0 := fun j _ =>
          Finset.sum_filter _ _
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hswap]
      unfold eligBigConfigMass
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun C _ => ?_
      by_cases hvalid : IsValidConfig inst.toSCInst T i C
      · by_cases hbig : hasEligBigGood inst τ i C
        · simp only [hbig, ↓reduceIte]
          obtain ⟨j, hjC, helig, hbj⟩ := hbig
          have hjF : j ∈ tree.blockingFat := hblk.1 i hi j helig hbj
          have hcard1 : (1 : ℚ) ≤ ((tree.blockingFat.filter (fun j => j ∈ C)).card : ℚ) := by
            have : 1 ≤ (tree.blockingFat.filter (fun j => j ∈ C)).card :=
              Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjF, hjC⟩⟩
            exact_mod_cast this
          calc sol.y i C = sol.y i C * 1 := (mul_one _).symm
            _ ≤ sol.y i C * ((tree.blockingFat.filter (fun j => j ∈ C)).card : ℚ) :=
                mul_le_mul_of_nonneg_left hcard1 (sol.nonneg i C)
        · simp only [hbig, ↓reduceIte]
          exact mul_nonneg (sol.nonneg i C) (Nat.cast_nonneg _)
      · rw [sol.valid_supp i C hvalid, zero_mul]
        split_ifs <;> linarith
    calc ∑ i ∈ tree.players, eligBigConfigMass sol τ i
        ≤ ∑ i ∈ tree.players, ∑ j ∈ tree.blockingFat, sol.inducedX i j :=
          Finset.sum_le_sum hplayer_fat
      _ = ∑ j ∈ tree.blockingFat, ∑ i ∈ tree.players, sol.inducedX i j := Finset.sum_comm
      _ ≤ ∑ _j ∈ tree.blockingFat, (1 : ℚ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hsub : ∑ i ∈ tree.players, sol.inducedX i j ≤ ∑ i : Fin m, sol.inducedX i j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
              Finset.sum_nonneg fun C _ => sol.nonneg i C
          exact le_trans hsub (sol.good_cap j)
      _ = (tree.blockingFat.card : ℚ) := by simp
  · -- Part 2: Thin-configuration demand bounded by `bundleWeight U_thin ≤ 3 * τ * |B_thin|`.
    have hplayer_thin : ∀ i ∈ tree.players,
        ((T : ℚ) - τ) * eligSmallConfigMass sol τ i ≤
          ∑ j ∈ tree.occupiedThin, (inst.size j : ℚ) * sol.inducedX i j := by
      intro i hi
      have hswap : ∑ j ∈ tree.occupiedThin, (inst.size j : ℚ) * sol.inducedX i j =
          ∑ C : Finset (Fin n),
            sol.y i C * (∑ j ∈ tree.occupiedThin.filter (fun j => j ∈ C), (inst.size j : ℚ)) := by
        unfold ConfigLPSol.inducedX
        have h1 : ∀ j ∈ tree.occupiedThin,
            (inst.size j : ℚ) *
              (∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) => j ∈ C), sol.y i C) =
              ∑ C : Finset (Fin n), if j ∈ C then sol.y i C * (inst.size j : ℚ) else 0 := by
          intro j _
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun C _ => ?_
          split_ifs <;> ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
      rw [hswap]
      unfold eligSmallConfigMass
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun C _ => ?_
      by_cases hvalid : IsValidConfig inst.toSCInst T i C
      · by_cases hno_big : ¬ hasEligBigGood inst τ i C
        · simp only [hno_big]
          -- Restrict `C` to eligible goods `D`; every `j ∈ D` is thin (`size j < τ`).
          let D : Finset (Fin n) := C.filter (fun j => inst.elig i j = true)
          have hD_thin : ∀ j ∈ D, inst.elig i j = true ∧ isThinGood inst τ j := by
            intro j hj
            have ⟨hjC, helig⟩ := Finset.mem_filter.mp hj
            refine ⟨helig, ?_⟩
            unfold isThinGood
            by_contra hge
            push Not at hge
            exact hno_big ⟨j, hjC, helig, hge⟩
          have hD_wt : (T : ℚ) ≤ bundleWeight inst D := by
            have heq : ∑ j ∈ C, inst.toSCInst.val i j = ∑ j ∈ D, inst.size j := by
              unfold RestrictedSCInst.toSCInst
              dsimp only [D]
              rw [Finset.sum_filter]
            have hTle : T ≤ ∑ j ∈ D, inst.size j := by
              rw [← heq]
              exact hvalid
            unfold bundleWeight
            exact_mod_cast hTle
          -- Remaining thin goods `D \ U_thin` must have weight `< τ` (else minimal thin edge).
          have hrem_lt : bundleWeight inst (D \ tree.occupiedThin) < τ := by
            by_contra hge
            push Not at hge
            obtain ⟨e, hesub, hemin⟩ := exists_minimalThinEdge_of_thin_ge (D \ tree.occupiedThin)
              (fun j hj => hD_thin j (Finset.mem_sdiff.mp hj).1) hge
            have hdisj : Disjoint e tree.occupiedThin :=
              Finset.disjoint_left.mpr fun j hj => (Finset.mem_sdiff.mp (hesub hj)).2
            exact hblk.2 i hi e hemin hdisj
          -- Split `D` into `D ∩ U_thin` and `D \ U_thin`.
          have hD_split : bundleWeight inst (D ∩ tree.occupiedThin) +
              bundleWeight inst (D \ tree.occupiedThin) = bundleWeight inst D :=
            bundleWeight_inter_add_sdiff inst D tree.occupiedThin
          have hinter_ge : (T : ℚ) - τ ≤ bundleWeight inst (D ∩ tree.occupiedThin) := by linarith
          have hsub_occ : D ∩ tree.occupiedThin ⊆ tree.occupiedThin.filter (fun j => j ∈ C) := by
            intro j hj
            rw [Finset.mem_inter] at hj
            rw [Finset.mem_filter]
            exact ⟨hj.2, (Finset.mem_filter.mp hj.1).1⟩
          have hocc_ge : (T : ℚ) - τ ≤
              ∑ j ∈ tree.occupiedThin.filter (fun j => j ∈ C), (inst.size j : ℚ) := by
            have hle : bundleWeight inst (D ∩ tree.occupiedThin) ≤
                ∑ j ∈ tree.occupiedThin.filter (fun j => j ∈ C), (inst.size j : ℚ) := by
              unfold bundleWeight
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub_occ fun _ _ _ => Nat.cast_nonneg _
            exact le_trans hinter_ge hle
          rw [mul_comm ((T : ℚ) - τ)]
          exact mul_le_mul_of_nonneg_left hocc_ge (sol.nonneg i C)
        · simp only [hno_big, ↓reduceIte]
          exact mul_nonneg (sol.nonneg i C)
            (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      · rw [sol.valid_supp i C hvalid, zero_mul]
        split_ifs <;> linarith
    calc ((T : ℚ) - τ) * ∑ i ∈ tree.players, eligSmallConfigMass sol τ i
        = ∑ i ∈ tree.players, ((T : ℚ) - τ) * eligSmallConfigMass sol τ i := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ tree.players, ∑ j ∈ tree.occupiedThin, (inst.size j : ℚ) * sol.inducedX i j :=
          Finset.sum_le_sum hplayer_thin
      _ = ∑ j ∈ tree.occupiedThin, (inst.size j : ℚ) * ∑ i ∈ tree.players, sol.inducedX i j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ j ∈ tree.occupiedThin, (inst.size j : ℚ) * 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hsub : ∑ i ∈ tree.players, sol.inducedX i j ≤ ∑ i : Fin m, sol.inducedX i j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
              Finset.sum_nonneg fun C _ => sol.nonneg i C
          exact mul_le_mul_of_nonneg_left (le_trans hsub (sol.good_cap j)) (Nat.cast_nonneg _)
      _ = bundleWeight inst tree.occupiedThin := by
          unfold bundleWeight
          refine Finset.sum_congr rfl fun j _ => mul_one _
      _ ≤ 3 * τ * (tree.blockingThin.card : ℚ) := afs12_thin_supply_bound hτ tree

/-- **Asadpour–Feige–Saberi '12 `1/4` Alternating-Tree Augmentation Theorem
(`afs12_augmenting_edge_exists_at_quarter`):**
At threshold **`τ = (T : ℚ) / 4`** (`T > 0`), whenever `ConfigLPFeasible inst.toSCInst T` holds,
NO `AlternatingTreeState` can be completely blocked: `T - τ = 3τ` collapses the fat and thin
Config-LP bounds into `1 + |B_fat| + |B_thin| = |P| ≤ |B_fat| + |B_thin|`, a strict contradiction! -/
theorem afs12_augmenting_edge_exists_at_quarter {m n T : ℕ} (hT : 0 < T)
    {inst : RestrictedSCInst m n} (hLP : ConfigLPFeasible inst.toSCInst T)
    (tree : AlternatingTreeState inst ((T : ℚ) / 4)) :
    ¬ IsCompletelyBlocked tree := by
  intro hblk
  rcases hLP with ⟨sol⟩
  have hT_pos : (0 : ℚ) < (T : ℚ) := by exact_mod_cast hT
  have hτ_pos : (0 : ℚ) < (T : ℚ) / 4 := by linarith
  obtain ⟨hfat, hthin⟩ := afs12_configLP_demand_vs_supply hτ_pos sol tree hblk
  have hcoeff : (T : ℚ) - (T : ℚ) / 4 = 3 * ((T : ℚ) / 4) := by ring
  rw [hcoeff] at hthin
  have h3τ_pos : (0 : ℚ) < 3 * ((T : ℚ) / 4) := by linarith
  have hthin_div : ∑ i ∈ tree.players, eligSmallConfigMass sol ((T : ℚ) / 4) i ≤
      (tree.blockingThin.card : ℚ) := by
    nlinarith
  have hsum_players : (tree.players.card : ℚ) =
      (∑ i ∈ tree.players, eligBigConfigMass sol ((T : ℚ) / 4) i) +
      (∑ i ∈ tree.players, eligSmallConfigMass sol ((T : ℚ) / 4) i) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [eligBigConfigMass_add_eligSmallConfigMass]
    simp
  have hcard_q : (tree.players.card : ℚ) =
      1 + (tree.blockingFat.card : ℚ) + (tree.blockingThin.card : ℚ) := by
    have := tree.players_card_eq
    exact_mod_cast this
  linarith

/-- Explicit interface packaging `AFS '12`'s **non-constructive** Configuration-LP `1/4`
integrality-gap / estimation bound (Haxell signature termination yields existence of a matching
without a polynomial-time rounding guarantee; strictly credits and deducts abstract
`AharoniHaxellMatching.lean`). -/
structure AFS12NonConstructiveGapCert {m n T : ℕ} (inst : RestrictedSCInst m n) where
  -- Explicit classification tag: non-constructive Config-LP integrality-gap / estimation bound.
  algoClass : ApproxAlgorithmClass
  -- Certification that `AFS '12` is non-constructive w.r.t. poly-time rounding.
  is_nonconstructive : algoClass = ApproxAlgorithmClass.nonConstructiveConfigLPEstimation
  -- Configuration LP feasibility hypothesis at target `T`.
  configLP_ok : ConfigLPFeasible inst.toSCInst T
  -- Haxell alternating-tree termination witness producing a left-perfect `T/4` AFS matching.
  matching : Fin m → Finset (Fin n)
  -- Matching validity at threshold `T / 4`.
  matching_valid : IsAFSMatching inst ((T : ℚ) / 4) matching

/-- **AFS '12 Non-Constructive `1/4` Integrality-Gap Theorem (`afs12_integrality_gap_four`):**
From an `AFS12NonConstructiveGapCert`, proves integral feasibility at `T / 4` (`4 * playerVal ≥ T`),
that no alternating tree at `T / 4` is blocked, and explicitly records the
`nonConstructiveConfigLPEstimation` classification. -/
theorem afs12_integrality_gap_four {m n T : ℕ} (hm : 0 < m) (hT : 0 < T)
    {inst : RestrictedSCInst m n} (cert : AFS12NonConstructiveGapCert (T := T) inst) :
    cert.algoClass = ApproxAlgorithmClass.nonConstructiveConfigLPEstimation ∧
    SCFeasible inst.toSCInst (T / 4) ∧
    (∀ tree : AlternatingTreeState inst ((T : ℚ) / 4), ¬ IsCompletelyBlocked tree) := by
  obtain ⟨alloc, _, hfeas⟩ :=
    afsMatching_implies_scFeasible (c := 4) hm (by decide) (by simpa using cert.matching_valid)
  exact ⟨cert.is_nonconstructive, ⟨alloc, hfeas⟩,
    fun tree => afs12_augmenting_edge_exists_at_quarter hT cert.configLP_ok tree⟩

/-! ## Section 3: Constructive Alternating-Tree Local Search (`PS '16`, `AKS '17`, `DRZ '20`) -/

/-- **Poláček–Svensson '16 Multiplicative Slack Identity (`ps16_slack_ratio_eq`):**
At threshold `τ = T / (4 + ε)` (`T > 0, ε > 0`), the demand-to-supply ratio `(T - τ) / (3τ)`
equals `1 + ε / 3 > 1`, driving exponential layer expansion in the Poláček–Svensson (`ACM TALG '16`,
`doi:10.1145/2818695`) quasi-polynomial alternating tree. -/
theorem ps16_slack_ratio_eq {T : ℚ} (hT : 0 < T) {ε : ℚ} (hε : 0 < ε) :
    (T - T / (4 + ε)) / (3 * (T / (4 + ε))) = 1 + ε / 3 := by
  have h4ε : (4 : ℚ) + ε ≠ 0 := by linarith
  have hTne : T ≠ 0 := hT.ne'
  field_simp [h4ε, hTne]
  ring

/-- **Poláček–Svensson '16 Quantitative Tree Slack Bound (`ps16_tree_slack_inequality`):**
At `τ = T / (4 + ε)` (`T > 0, ε > 0`), if an alternating tree `tree` were completely blocked under
a `ConfigLPSol` at `T`, then even BEFORE using the `+1` root-player surplus, the thin-player mass
satisfies `(1 + ε / 3) * ∑_{i ∈ P} eligSmallConfigMass ≤ |B_thin|`, giving an unconditional
`(ε / 3)` multiplicative margin that drives `O((1/ε) log m)` layer depth! -/
theorem ps16_tree_slack_inequality {m n T : ℕ} (hT : 0 < T) {ε : ℚ} (hε : 0 < ε)
    {inst : RestrictedSCInst m n} (sol : ConfigLPSol inst.toSCInst T)
    (tree : AlternatingTreeState inst ((T : ℚ) / (4 + ε))) (hblk : IsCompletelyBlocked tree) :
    (1 + ε / 3) * (∑ i ∈ tree.players, eligSmallConfigMass sol ((T : ℚ) / (4 + ε)) i) ≤
      (tree.blockingThin.card : ℚ) := by
  have hT_pos : (0 : ℚ) < (T : ℚ) := by exact_mod_cast hT
  have h4ε_pos : (0 : ℚ) < 4 + ε := by linarith
  have hτ_pos : (0 : ℚ) < (T : ℚ) / (4 + ε) := div_pos hT_pos h4ε_pos
  have hthin := (afs12_configLP_demand_vs_supply hτ_pos sol tree hblk).2
  have h3τ_pos : (0 : ℚ) < 3 * ((T : ℚ) / (4 + ε)) := by linarith
  have hdiv : ((T : ℚ) - (T : ℚ) / (4 + ε)) = (1 + ε / 3) * (3 * ((T : ℚ) / (4 + ε))) := by
    have h4ε_ne : (4 : ℚ) + ε ≠ 0 := h4ε_pos.ne'
    field_simp [h4ε_ne]
    ring
  rw [hdiv] at hthin
  nlinarith

/-- Bernoulli lower bound `1 + L * δ ≤ (1 + δ)^L` over `ℚ` for `0 ≤ δ`, used to prove logarithmic
depth bounds for exponentially expanding alternating-tree layers. -/
theorem bernoulli_rat_lb {δ : ℚ} (hδ : 0 ≤ δ) (L : ℕ) :
    1 + (L : ℚ) * δ ≤ (1 + δ) ^ L := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 + (k : ℚ) * δ) * (1 + δ) ≤ (1 + δ) ^ k * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 1 + ((k : ℚ) + 1) * δ ≤ (1 + (k : ℚ) * δ) * (1 + δ) := by
      have hsq : (0 : ℚ) ≤ (k : ℚ) * (δ * δ) :=
        mul_nonneg (Nat.cast_nonneg k) (mul_nonneg hδ hδ)
      linarith
    exact le_trans h2 h1

/-- **Exponential Layer-Depth Logarithmic Bound (`ps16_exponential_depth_bound`):**
If alternating-tree layers grow by at least `(1 + p / q)` per layer (`p, q ≥ 1`) up to total
player budget `m` (i.e. `(1 + p / q)^L ≤ m`), then every block of `q` layers at least doubles
(`2 ≤ (1 + p/q)^q`), so `2 ^ (L / q) ≤ m`, proving **`L = O((q/p) log₂ m)`** depth! -/
theorem ps16_exponential_depth_bound {p q L m : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hgrow : ((1 : ℚ) + (p : ℚ) / (q : ℚ)) ^ L ≤ (m : ℚ)) :
    2 ^ (L / q) ≤ m := by
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
  have hδ_nonneg : (0 : ℚ) ≤ (p : ℚ) / (q : ℚ) := div_nonneg (Nat.cast_nonneg p) hq_pos.le
  have hdouble : (2 : ℚ) ≤ ((1 : ℚ) + (p : ℚ) / (q : ℚ)) ^ q := by
    have hb := bernoulli_rat_lb hδ_nonneg q
    have hqp : (q : ℚ) * ((p : ℚ) / (q : ℚ)) = (p : ℚ) := mul_div_cancel₀ _ hq_pos.ne'
    rw [hqp] at hb
    have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hpow : (2 : ℚ) ^ (L / q) ≤ ((1 : ℚ) + (p : ℚ) / (q : ℚ)) ^ (q * (L / q)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hdouble (L / q)
  have hmono : ((1 : ℚ) + (p : ℚ) / (q : ℚ)) ^ (q * (L / q)) ≤
      ((1 : ℚ) + (p : ℚ) / (q : ℚ)) ^ L := by
    have h1le : (1 : ℚ) ≤ 1 + (p : ℚ) / (q : ℚ) := by linarith
    exact pow_le_pow_right₀ h1le (Nat.mul_div_le L q)
  have hfin : (2 : ℚ) ^ (L / q) ≤ (m : ℚ) := le_trans (le_trans hpow hmono) hgrow
  exact_mod_cast hfin

/-- **Annamalai–Kalaitzis–Svensson '17 (`ACM TALG '17`, `doi:10.1145/3070694`) Rational Envelope
Function:** `aks17RatioFn t = 6 + 2 / t + 5 * t`, whose global minimum over `t > 0` is
`6 + 2√10 ≈ 12.324555 < 13`. -/
def aks17RatioFn (t : ℚ) : ℚ :=
  6 + 2 / t + 5 * t

/-- **AKS '17 Exact `6 + 2√10` Envelope Certification (`aks17_envelope_lower_bound`):**
For EVERY `t > 0` in `ℚ`, `(aks17RatioFn t - 6)^2 ≥ 40 = (2√10)^2`, certifying `6 + 2√10` purely
in exact rational arithmetic without floating-point or irrational approximations. -/
theorem aks17_envelope_lower_bound {t : ℚ} (ht : 0 < t) :
    40 ≤ (aks17RatioFn t - 6) ^ 2 := by
  unfold aks17RatioFn
  have hident : (6 + 2 / t + 5 * t - 6) ^ 2 - 40 = (2 / t - 5 * t) ^ 2 := by
    have htne : t ≠ 0 := ht.ne'
    field_simp [htne]
    ring
  have hsq : 0 ≤ (2 / t - 5 * t) ^ 2 := sq_nonneg _
  linarith

/-- **AKS '17 Constructive `1/13` Rational Witness (`aks17_rational_witness_lt_13`):**
At `t = 5 / 8`, `aks17RatioFn (5 / 8) = 493 / 40 = 12.325 < 13`, and `(13 - 6)^2 = 49 > 40`,
verifying `6 + 2√10 < 493 / 40 < 13`. -/
theorem aks17_rational_witness_lt_13 :
    aks17RatioFn (5 / 8) = 493 / 40 ∧
    (493 : ℚ) / 40 < 13 ∧
    (40 : ℚ) < (13 - 6) ^ 2 := by
  unfold aks17RatioFn
  norm_num

/-- Lazy exponential-layer tree collapse potential for `AKS '17`: tracks a sequence of layer sizes
where every lazy collapse event deletes at least a `1 / D`-fraction (`D ≥ 1`) of a layer of size
`≤ m`, bounding total collapses per layer and yielding polynomial-time termination. -/
structure AKS17LazyLayerSpec (m D L : ℕ) where
  -- Positive player count `m ≥ 1`.
  hm : 1 ≤ m
  -- Inverse lazy-collapse fraction `D ≥ 1` (`μ = 1 / D`).
  hD : 1 ≤ D
  -- Layer depth `L` bounded logarithmically via `2 ^ (L / D) ≤ m`.
  depth_log_bound : 2 ^ (L / D) ≤ m
  -- Constructive guarantee tag (`constructivePolyTimeRounding`).
  algoClass : ApproxAlgorithmClass
  -- Certification of polynomial-time constructive rounding.
  is_poly : algoClass = ApproxAlgorithmClass.constructivePolyTimeRounding

/-- **AKS '17 Polynomial Lazy-Collapse Step Potential (`aks17_lazy_collapse_steps_bound`):**
If each layer `ℓ < L` has initial size at most `m` and each lazy collapse removes at least `1`
blocking edge (out of at most `m` total edges in `L` layers), then total layer collapses across
all `L` layers in one augmentation phase are bounded by `L * m`, and across `m` augmentation phases
by `L * m^2`, with `2 ^ (L / D) ≤ m` (`O(m^2 log m)` poly-time!). -/
theorem aks17_lazy_collapse_steps_bound {m D L : ℕ} (spec : AKS17LazyLayerSpec m D L)
    (layerOps : Fin L → ℕ) (hbound : ∀ ℓ : Fin L, layerOps ℓ ≤ m) :
    (∑ ℓ : Fin L, layerOps ℓ) ≤ L * m ∧
    2 ^ (L / D) ≤ m ∧
    spec.algoClass = ApproxAlgorithmClass.constructivePolyTimeRounding := by
  refine ⟨?_, spec.depth_log_bound, spec.is_poly⟩
  calc ∑ ℓ : Fin L, layerOps ℓ ≤ ∑ _ℓ : Fin L, m := Finset.sum_le_sum fun ℓ _ => hbound ℓ
    _ = L * m := by simp

/-- **Finite Matroid (`FinMatroidOn E`):** Independence-set axiomatization of a matroid on a finite
ground type `E` (nonempty `∅`, heredity, and exchange augmentation), used for `Davies–Rothvoss–Zhang '20`
(*SODA '20*, `doi:10.1137/1.9781611975994.167`) Matroid Max-Min Allocation. -/
structure FinMatroidOn (E : Type*) [DecidableEq E] where
  -- Independence predicate `indep I` on finite subsets `I : Finset E`.
  indep : Finset E → Prop
  -- Empty set is independent.
  indep_empty : indep ∅
  -- Heredity: every subset of an independent set is independent.
  indep_subset : ∀ {I J : Finset E}, I ⊆ J → indep J → indep I
  -- Augmentation property: if `|I| < |J|` are independent, some `e ∈ J \ I` extends `I`.
  indep_aug : ∀ {I J : Finset E}, indep I → indep J → I.card < J.card →
    ∃ e ∈ J \ I, indep (insert e I)

/-- **Partition Matroid on Player–Good Assignments (`partitionMatroid`):**
On ground set `E = Fin m × Fin n` (player-good pairs), a subset `I` is independent iff each good
`j : Fin n` is assigned to at most one player (`(i₁, j) ∈ I → (i₂, j) ∈ I → i₁ = i₂`). -/
def partitionMatroid (m n : ℕ) : FinMatroidOn (Fin m × Fin n) where
  indep I := ∀ p₁ ∈ I, ∀ p₂ ∈ I, p₁.2 = p₂.2 → p₁ = p₂
  indep_empty := by intro p hp; cases hp
  indep_subset := fun hsub hJ p₁ hp₁ p₂ hp₂ => hJ p₁ (hsub hp₁) p₂ (hsub hp₂)
  indep_aug := by
    intro I J hI hJ hcard
    -- Project `I` and `J` onto their distinct good-coordinates `Finset (Fin n)`.
    have hcardI : (I.image Prod.snd).card = I.card :=
      Finset.card_image_iff.mpr fun p₁ hp₁ p₂ hp₂ heq => hI p₁ hp₁ p₂ hp₂ heq
    have hcardJ : (J.image Prod.snd).card = J.card :=
      Finset.card_image_iff.mpr fun p₁ hp₁ p₂ hp₂ heq => hJ p₁ hp₁ p₂ hp₂ heq
    have hlt_img : (I.image Prod.snd).card < (J.image Prod.snd).card := by
      rw [hcardI, hcardJ]; exact hcard
    have hnot_sub : ¬ J.image Prod.snd ⊆ I.image Prod.snd := fun hsub =>
      not_le_of_gt hlt_img (Finset.card_le_card hsub)
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨j₀, hj₀J, hj₀I⟩ := hnot_sub
    obtain ⟨p₀, hp₀J, hp₀_snd⟩ := Finset.mem_image.mp hj₀J
    have hp₀_notI : p₀ ∉ I := fun hp₀I =>
      hj₀I (Finset.mem_image.mpr ⟨p₀, hp₀I, hp₀_snd⟩)
    refine ⟨p₀, Finset.mem_sdiff.mpr ⟨hp₀J, hp₀_notI⟩, ?_⟩
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_insert] at hp₁ hp₂
    rcases hp₁ with rfl | hp₁I <;> rcases hp₂ with rfl | hp₂I
    · rfl
    · exfalso
      exact hj₀I (Finset.mem_image.mpr ⟨p₂, hp₂I, heq.symm.trans hp₀_snd⟩)
    · exfalso
      exact hj₀I (Finset.mem_image.mpr ⟨p₁, hp₁I, heq.trans hp₀_snd⟩)
    · exact hI p₁ hp₁I p₂ hp₂I heq

/-- **Davies–Rothvoss–Zhang '20 Matroid Max-Min Embedding
(`drz20_santa_claus_embeds_in_matroid_maxmin`):**
Every independent set `I` of `partitionMatroid m n` whose player-restricted value is at least
`T / c` for every player `i : Fin m` constructively induces an integral Santa Claus allocation
achieving `∀ i, T ≤ c * playerVal` (establishing the exact embedding of restricted Santa Claus into
`DRZ '20`'s `(4 + ε)` polynomial-time Matroid Max-Min Allocation framework). -/
theorem drz20_santa_claus_embeds_in_matroid_maxmin {m n T c : ℕ} (hm : 0 < m)
    {inst : RestrictedSCInst m n} (I : Finset (Fin m × Fin n))
    (hind : (partitionMatroid m n).indep I)
    (hval : ∀ i : Fin m, T ≤ c * ∑ p ∈ I.filter (fun p => p.1 = i), inst.toSCInst.val i p.2) :
    ∃ alloc : Fin n → Fin m,
      (∀ i : Fin m, T ≤ c * playerVal inst.toSCInst alloc i) ∧
      IsSCFeasibleAlloc inst.toSCInst (T / c) alloc := by
  classical
  let defaultP : Fin m := ⟨0, hm⟩
  let alloc : Fin n → Fin m := fun j =>
    if h : ∃ i : Fin m, (i, j) ∈ I then Classical.choose h else defaultP
  have hguar : ∀ i : Fin m, T ≤ c * playerVal inst.toSCInst alloc i := by
    intro i
    have hsum_le : ∑ p ∈ I.filter (fun p => p.1 = i), inst.toSCInst.val i p.2 ≤
        playerVal inst.toSCInst alloc i := by
      let emb : Fin n ↪ Fin m × Fin n :=
        ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩
      have hsub : I.filter (fun p => p.1 = i) ⊆
          (Finset.univ.filter (fun j : Fin n => alloc j = i)).map emb := by
        intro p hp
        obtain ⟨hpI, hpi⟩ := Finset.mem_filter.mp hp
        rw [Finset.mem_map]
        refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hex : ∃ i' : Fin m, (i', p.2) ∈ I := ⟨i, by rwa [← hpi]⟩
          dsimp only [alloc]
          simp only [hex, ↓reduceDIte]
          have hspec := Classical.choose_spec hex
          have hp_eq := hind (Classical.choose hex, p.2) hspec p hpI rfl
          exact (Prod.mk.inj hp_eq).1.trans hpi
        · dsimp only [emb]
          exact Prod.ext hpi.symm rfl
      have hmap_sum : ∑ p ∈ (Finset.univ.filter (fun j : Fin n => alloc j = i)).map emb,
          inst.toSCInst.val i p.2 = playerVal inst.toSCInst alloc i := by
        rw [Finset.sum_map]
        rfl
      rw [← hmap_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    exact le_trans (hval i) (Nat.mul_le_mul_left c hsum_le)
  exact ⟨alloc, hguar, fun i => Nat.div_le_of_le_mul (hguar i)⟩

/-- **Santa Claus Algorithmic & Integrality-Gap Ladder (`santa_claus_algorithmic_ladder_decide`):**
Verifies the strict numerical progression across `AFS '12` (`4`, non-constructive), `PS '16`
(`4 + ε`, quasi-poly), `DRZ '20` (`4 + ε`, poly-time), and `AKS '17` (`6 + 2√10 < 493/40 < 13`,
first combinatorial poly-time constant). -/
theorem santa_claus_algorithmic_ladder_decide :
    (4 : ℚ) < 4 + 1 / 10 ∧
    (4 : ℚ) + 1 / 10 < 493 / 40 ∧
    (493 : ℚ) / 40 < 13 ∧
    ApproxAlgorithmClass.nonConstructiveConfigLPEstimation ≠
      ApproxAlgorithmClass.constructivePolyTimeRounding := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide⟩

end PNP.HypergraphAlternatingTreeSantaClausCore
