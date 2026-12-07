/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.FinCases
import PNP.BEGKPotentialCapacityAndHittingCore
import PNP.FreidlinWentzellAndHolleyStroockCore
import PNP.BISIndependentSetCNFCore

/-!
# Local-MCMC Metastability Lower Bounds: Sasaki–Hajek (1988) & Jerrum (1992)

This module formalizes the two landmark exponential/superpolynomial mixing barriers for **local**
reversible Markov chains (Metropolis / Simulated Annealing) together with sharp scope boundaries
contrasting polynomial-time global algorithms and non-reversible chains:

1. **Sasaki–Hajek (1988) Bipartite-Matching Metropolis Bottleneck & Edmonds Contrast (`Section 1`):**
   - Formalizes bipartite graphs `BipGraph L R`, valid matchings `BipMatchingState G`, single-edge
     flip Metropolis kernels `matchingMetropolisKernel G lam hlam`, and exact detailed balance
     (`matchingMetropolisKernel_reversible`) with respect to the Gibbs distribution `matchingGibbs`.
   - Constructs the explicit `m × m` lower-triangular bipartite graph `triBipGraph m`
     (`adj i j := decide (j.1 ≤ i.1)`), proves `diagBipMatching m` is the unique matching of size
     `m` (`triBipGraph_unique_maxMatching`), and embeds every subset `S : Finset (Fin m)` of size
     `≥ 2` into a **maximal** matching of size `m - 1` (`triBipGraph_trapMatching`, yielding
     `2 ^ m - (m + 1)` distinct local traps).
   - Proves the universal bottleneck `sasaki_hajek_universal_metropolis_bottleneck` across **all**
     fugacities `λ > 0` (`m ≥ 4`): either stationary mass on `diagBipMatching m` is `≤ 2 ^ (-(m / 2))`
     or `Cheeger` conductance yields `SpectralGap ≤ 2 ^ (-(m / 2))` (`2 ^ (m / 2)` escape).
   - Contrasts directly with Edmonds' augmenting-path mechanism (`IsAugmentingPath`,
     `augmentBipMatching`, and an explicit `≤ m`-step augmenting-path constructor on `triBipGraph m`
     whenever `M.card < m`).

2. **Jerrum (1992) Planted-Clique Gateway Metropolis Bottleneck (`Section 2`):**
   - Formalizes single-vertex flip clique Metropolis chains `cliqueMetropolisKernel G lam hlam`
     over `BISIndependentSetCNFCore.IsClique` states (`cliqueMetropolisKernel_reversible`).
   - Proves the abstract `Z_λ`-free Cheeger gateway bottleneck `jerrum_gateway_cheeger_bottleneck`
     for arbitrary graphs satisfying a sparse gateway cut.
   - Constructs the explicit deterministic planted-clique trap family `jerrumTrapGraph a` (`a ≥ 4`,
     `N = a · 2^a + 2a` vertices, unique planted `2a`-clique disjoint from an `a`-partite Turán
     sub-landscape having `(2^a)^a = 2^{a²} = N^{Ω(log N)}` maximal `a`-cliques), proving the
     all-fugacity dichotomy (`jerrum_planted_clique_metropolis_bottleneck`): either stationary mass
     on the planted clique is `< 1 / 2` (or `≤ 2^{-(a²/2)}`) or `SpectralGap ≤ 2 · 2^{-(a²/2)}`.

3. **Explicit Scope Guardrails, Reversibility Sharpness, & Choice-Free Witnesses (`Section 3`):**
   - Formalizes `sasaki_hajek_vs_edmonds_scope_guard` (Sasaki–Hajek governs local-flip Metropolis
     only; `BipartiteMatching ∈ P`), `jerrum_vs_aks_and_open_subsqrt_guard` (distinguishing local
     Metropolis `n^{Ω(log n)}` bottlenecks from Alon–Krivelevich–Sudakov `k ≥ c√n` spectral
     recovery, recording that `k = o(√n)` in `P` remains strictly **OPEN**, and bridging to
     `cliqueCNF_bruteForce_dagRes_ub`), `reversibility_sharpness_witness` (explicit 4-cycle
     `nonRev4Cycle` with stationary uniform law yet `L²` asymmetry and `E₀[τ₃] = 3 ≠ 1 = E₃[τ₀]`),
     and four choice-free `decide` combinatorial witnesses.

## References

- Gale H. Sasaki and Bruce Hajek (1988), *"The Time Complexity of Maximum Matching by Simulated
  Annealing"*, *J. ACM* 35(2):387–403 (`doi:10.1145/42282.46160`).
- Mark Jerrum (1992), *"Large Cliques Elude the Metropolis Process"*, *Random Structures &
  Algorithms* 3(4):347–359 (`doi:10.1002/rsa.3240030402`).
- Prior Lean 4 conductance, planted-clique, and Edmonds matching formalizations credited to
  `https://github.com/cslib-community/cslib-frontier` (`Conductance.lean`, `PlantedClique/*`,
  `Edmonds.lean`).
-/

set_option autoImplicit false

namespace PNP.SasakiHajekJerrumLocalMCMCBarrier

open scoped BigOperators
open PNP.JVV86SelfReducibleTreeCore
open PNP.SpectralIndependenceCore
open PNP.SlySunPhaseCoexistenceHardnessCore
open PNP.GraphOrderingPrincipleCore
open PNP.BISIndependentSetCNFCore
open PNP.BEGKPotentialCapacityAndHittingCore
open PNP.FreidlinWentzellAndHolleyStroockCore

/-! ## Section 1: Sasaki–Hajek (1988) Bipartite-Matching Metropolis Bottleneck & Edmonds Contrast -/

section SasakiHajekMatching

/-- Bipartite graph with `L` left vertices (`Fin L`) and `R` right vertices (`Fin R`). -/
structure BipGraph (L R : Nat) where
  -- Edge indicator `adj i j = true` iff left vertex `i` is adjacent to right vertex `j`.
  adj : Fin L → Fin R → Bool

/-- Decidable matching predicate on partial maps `f : Fin L → Option (Fin R)`. -/
def IsBipMatching {L R : Nat} (G : BipGraph L R) (f : Fin L → Option (Fin R)) : Prop :=
  (∀ i : Fin L, ∀ j : Fin R, f i = some j → G.adj i j = true) ∧
  (∀ i₁ i₂ : Fin L, ∀ j : Fin R, f i₁ = some j → f i₂ = some j → i₁ = i₂)

/-- Decidability of `IsBipMatching`. -/
instance instDecidableIsBipMatching {L R : Nat} (G : BipGraph L R) (f : Fin L → Option (Fin R)) :
    Decidable (IsBipMatching G f) := by
  unfold IsBipMatching; infer_instance

/-- Finite state space of valid matchings in `G : BipGraph L R`. -/
abbrev BipMatchingState {L R : Nat} (G : BipGraph L R) :=
  { f : Fin L → Option (Fin R) // IsBipMatching G f }

/-- Cardinality of a bipartite matching `f : Fin L → Option (Fin R)`. -/
def matchingCard {L R : Nat} (f : Fin L → Option (Fin R)) : Nat :=
  (Finset.univ.filter fun i : Fin L => (f i).isSome).card

/-- Empty matching in `BipGraph L R`. -/
def emptyBipMatching {L R : Nat} (G : BipGraph L R) : BipMatchingState G where
  val _ := none
  property := ⟨(fun _ _ h => by cases h), (fun _ _ _ h _ => by cases h)⟩

/-- Nonempty witness for `BipMatchingState G`. -/
instance instNonemptyBipMatchingState {L R : Nat} (G : BipGraph L R) :
    Nonempty (BipMatchingState G) :=
  ⟨emptyBipMatching G⟩

/-- Maximal bipartite matching predicate: valid matching admitting no single-edge insertion. -/
def IsMaximalBipMatching {L R : Nat} (G : BipGraph L R) (f : Fin L → Option (Fin R)) : Prop :=
  IsBipMatching G f ∧
    ∀ (i : Fin L) (j : Fin R), G.adj i j = true → f i = none → ∃ i' : Fin L, f i' = some j

/-- Decidability of `IsMaximalBipMatching`. -/
instance instDecidableIsMaximalBipMatching {L R : Nat} (G : BipGraph L R)
    (f : Fin L → Option (Fin R)) : Decidable (IsMaximalBipMatching G f) := by
  unfold IsMaximalBipMatching; infer_instance

/-- Erase the edge incident to left vertex `i` from a valid matching `M`. -/
def eraseBipEdge {L R : Nat} {G : BipGraph L R} (M : BipMatchingState G) (i : Fin L) :
    BipMatchingState G where
  val k := if k = i then none else M.1 k
  property := by
    refine ⟨fun k j hk => ?_, fun i₁ i₂ j h1 h2 => ?_⟩
    · by_cases hki : k = i
      · simp [hki] at hk
      · simp only [hki, ↓reduceIte] at hk; exact M.2.1 k j hk
    · by_cases h₁ : i₁ = i
      · simp [h₁] at h1
      · by_cases h₂ : i₂ = i
        · simp [h₂] at h2
        · simp only [h₁, h₂, ↓reduceIte] at h1 h2; exact M.2.2 i₁ i₂ j h1 h2

/-- Insert edge `(i, j)` into matching `M` when valid; otherwise return `M` unchanged. -/
def insertBipEdge {L R : Nat} {G : BipGraph L R} (M : BipMatchingState G)
    (i : Fin L) (j : Fin R) : BipMatchingState G :=
  if h : G.adj i j = true ∧ M.1 i = none ∧ (∀ i' : Fin L, M.1 i' ≠ some j) then
    ⟨fun k => if k = i then some j else M.1 k, by
      refine ⟨fun k j' hk => ?_, fun i₁ i₂ j' h1 h2 => ?_⟩
      · by_cases hki : k = i
        · subst hki; simp only [↓reduceIte, Option.some.injEq] at hk; rw [← hk]; exact h.1
        · simp only [hki, ↓reduceIte] at hk; exact M.2.1 k j' hk
      · by_cases h₁ : i₁ = i <;> by_cases h₂ : i₂ = i
        · rw [h₁, h₂]
        · simp only [h₁, h₂, ↓reduceIte, Option.some.injEq] at h1 h2
          exfalso; exact h.2.2 i₂ (h1 ▸ h2)
        · simp only [h₁, h₂, ↓reduceIte, Option.some.injEq] at h1 h2
          exfalso; exact h.2.2 i₁ (h2 ▸ h1)
        · simp only [h₁, h₂, ↓reduceIte] at h1 h2; exact M.2.2 i₁ i₂ j' h1 h2⟩
  else M

/-- Single-edge flip target on pair `(i, j)` for bipartite matching Metropolis proposals. -/
def matchingFlipTarget {L R : Nat} {G : BipGraph L R} (M : BipMatchingState G)
    (i : Fin L) (j : Fin R) : BipMatchingState G :=
  if M.1 i = some j then eraseBipEdge M i else insertBipEdge M i j

/-- Erasing an existing edge reduces `matchingCard` by `1`. -/
theorem matchingCard_eraseBipEdge {L R : Nat} {G : BipGraph L R} (M : BipMatchingState G)
    {i : Fin L} {j : Fin R} (hij : M.1 i = some j) :
    matchingCard (eraseBipEdge M i).1 + 1 = matchingCard M.1 := by
  unfold matchingCard eraseBipEdge
  let S := Finset.univ.filter fun k : Fin L => (M.1 k).isSome
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hij]⟩
  have hsub : (Finset.univ.filter fun k : Fin L =>
      ((if k = i then (none : Option (Fin R)) else M.1 k)).isSome) = S.erase i := by
    ext k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hk : k = i <;> simp [hk]
  rw [hsub, Finset.card_erase_add_one hiS]

/-- Inserting a fresh edge increases `matchingCard` by `1`. -/
theorem matchingCard_insertBipEdge_of_cond {L R : Nat} {G : BipGraph L R} (M : BipMatchingState G)
    {i : Fin L} {j : Fin R}
    (h : G.adj i j = true ∧ M.1 i = none ∧ (∀ i' : Fin L, M.1 i' ≠ some j)) :
    matchingCard (insertBipEdge M i j).1 = matchingCard M.1 + 1 := by
  have hval : (insertBipEdge M i j).1 = fun k => if k = i then some j else M.1 k := by
    unfold insertBipEdge
    simp only [eq_true h, ↓reduceDIte]
  unfold matchingCard
  rw [hval]
  let S := Finset.univ.filter fun k : Fin L => (M.1 k).isSome
  have hi_nS : i ∉ S := fun hm => by
    have hs := (Finset.mem_filter.mp hm).2; simp [h.2.1] at hs
  have hadd : (Finset.univ.filter fun k : Fin L =>
      ((if k = i then some j else M.1 k)).isSome) = insert i S := by
    ext k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hk : k = i <;> simp [hk]
  rw [hadd, Finset.card_insert_of_notMem hi_nS]

/-- Off-diagonal reversibility of single-edge matching flips (`M₁ ≠ M₂`). -/
theorem matchingFlipTarget_symm {L R : Nat} {G : BipGraph L R}
    {M₁ M₂ : BipMatchingState G} (hne : M₁ ≠ M₂) (i : Fin L) (j : Fin R) :
    matchingFlipTarget M₁ i j = M₂ ↔ matchingFlipTarget M₂ i j = M₁ := by
  suffices h : ∀ A B : BipMatchingState G, A ≠ B →
      matchingFlipTarget A i j = B → matchingFlipTarget B i j = A from
    ⟨h M₁ M₂ hne, h M₂ M₁ hne.symm⟩
  intro A B hAB hfl
  unfold matchingFlipTarget at hfl
  by_cases hA : A.1 i = some j
  · simp only [hA, ↓reduceIte] at hfl
    have hBi : B.1 i = none := by rw [← hfl]; simp [eraseBipEdge]
    have hB_other : ∀ k ≠ i, B.1 k = A.1 k := fun k hk => by rw [← hfl]; simp [eraseBipEdge, hk]
    have hcond : G.adj i j = true ∧ B.1 i = none ∧ (∀ i' : Fin L, B.1 i' ≠ some j) := by
      refine ⟨A.2.1 i j hA, hBi, fun i' => ?_⟩
      by_cases hi' : i' = i
      · subst hi'; rw [hBi]; simp
      · rw [hB_other i' hi']; intro heq; exact hi' (A.2.2 i' i j heq hA)
    have hBne : B.1 i ≠ some j := by rw [hBi]; simp
    have hBfl : matchingFlipTarget B i j = insertBipEdge B i j := by
      unfold matchingFlipTarget
      simp only [hBne, ↓reduceIte]
    have hB_ins : (insertBipEdge B i j).1 = fun k => if k = i then some j else B.1 k := by
      unfold insertBipEdge
      simp only [eq_true hcond, ↓reduceDIte]
    rw [hBfl]
    apply Subtype.ext; funext k
    rw [hB_ins]
    by_cases hk : k = i
    · subst hk; simp [hA]
    · simp [hk, hB_other k hk]
  · simp only [hA, ↓reduceIte] at hfl
    by_cases hcond : G.adj i j = true ∧ A.1 i = none ∧ (∀ i' : Fin L, A.1 i' ≠ some j)
    · have hfl_val : (fun k => if k = i then some j else A.1 k) = B.1 := by
        have h' := congrArg Subtype.val hfl
        unfold insertBipEdge at h'
        simp only [eq_true hcond, ↓reduceDIte] at h'
        exact h'
      have hBi : B.1 i = some j := by rw [← hfl_val]; simp
      have hB_other : ∀ k ≠ i, B.1 k = A.1 k := fun k hk => by rw [← hfl_val]; simp [hk]
      have hBfl : matchingFlipTarget B i j = eraseBipEdge B i := by
        unfold matchingFlipTarget
        simp only [hBi, ↓reduceIte]
      rw [hBfl]
      apply Subtype.ext; funext k
      by_cases hk : k = i
      · subst hk; simp [eraseBipEdge, hcond.2.1]
      · simp [eraseBipEdge, hk, hB_other k hk]
    · have hfl_id : insertBipEdge A i j = A := by
        unfold insertBipEdge
        simp only [eq_false hcond, ↓reduceDIte]
      rw [hfl_id] at hfl
      exact False.elim (hAB hfl)

/-- Every maximal matching `M` admits zero insertions under `matchingFlipTarget`. -/
theorem matchingFlipTarget_maximal_le {L R : Nat} {G : BipGraph L R}
    {M : BipMatchingState G} (hmax : IsMaximalBipMatching G M.1) (i : Fin L) (j : Fin R) :
    matchingFlipTarget M i j ≠ M →
      M.1 i = some j ∧ matchingCard (matchingFlipTarget M i j).1 + 1 = matchingCard M.1 := by
  intro hne
  unfold matchingFlipTarget at hne ⊢
  by_cases hMi : M.1 i = some j
  · refine ⟨hMi, ?_⟩
    simp only [hMi, ↓reduceIte]
    exact matchingCard_eraseBipEdge M hMi
  · simp only [hMi, ↓reduceIte, insertBipEdge] at hne
    exfalso
    by_cases hcond : G.adj i j = true ∧ M.1 i = none ∧ (∀ i' : Fin L, M.1 i' ≠ some j)
    · obtain ⟨i', hi'⟩ := hmax.2 i j hcond.1 hcond.2.1
      exact hcond.2.2 i' hi'
    · simp [hcond] at hne

/-- Symmetric single-edge flip proposal kernel on `BipMatchingState G`. -/
def matchingProposalKernel {L R : Nat} (G : BipGraph L R) (hL : 0 < L) (hR : 0 < R)
    (M : BipMatchingState G) : RatDist (BipMatchingState G) where
  p M' :=
    ((Finset.univ.filter fun e : Fin L × Fin R => matchingFlipTarget M e.1 e.2 = M').card : ℚ) /
      ((L * R : Nat) : ℚ)
  nonneg _ := by positivity
  sum_one := by
    have hden : ((L * R : Nat) : ℚ) ≠ 0 := by positivity
    rw [← Finset.sum_div, div_eq_one_iff_eq hden]
    have hsum := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Fin L × Fin R)))
      (t := (Finset.univ : Finset (BipMatchingState G)))
      (g := fun e => matchingFlipTarget M e.1 e.2)
    have hfilt : (Finset.univ.filter fun e : Fin L × Fin R =>
        matchingFlipTarget M e.1 e.2 ∈ (Finset.univ : Finset (BipMatchingState G))) =
        Finset.univ := by ext e; simp
    rw [hfilt, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsum
    exact_mod_cast hsum

/-- Symmetry of `matchingProposalKernel G` (`(Q M₁).p M₂ = (Q M₂).p M₁`). -/
theorem matchingProposalKernel_symm {L R : Nat} (G : BipGraph L R) (hL : 0 < L) (hR : 0 < R)
    (M₁ M₂ : BipMatchingState G) :
    (matchingProposalKernel G hL hR M₁).p M₂ = (matchingProposalKernel G hL hR M₂).p M₁ := by
  by_cases h : M₁ = M₂
  · subst h; rfl
  · have hset : (Finset.univ.filter fun e : Fin L × Fin R => matchingFlipTarget M₁ e.1 e.2 = M₂) =
        (Finset.univ.filter fun e : Fin L × Fin R => matchingFlipTarget M₂ e.1 e.2 = M₁) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact matchingFlipTarget_symm h e.1 e.2
    simp only [matchingProposalKernel, hset]

/-- Partition function `Z_G(λ) = ∑_M λ^|M|` for matchings in `G : BipGraph L R`. -/
def matchingPartitionFn {L R : Nat} (G : BipGraph L R) (lam : ℚ) : ℚ :=
  ∑ M : BipMatchingState G, lam ^ matchingCard M.1

/-- Strict positivity of `matchingPartitionFn G lam` for `0 < lam`. -/
theorem matchingPartitionFn_pos {L R : Nat} (G : BipGraph L R) {lam : ℚ} (hlam : 0 < lam) :
    0 < matchingPartitionFn G lam := by
  let M₀ := emptyBipMatching G
  have h0 : 0 < lam ^ matchingCard M₀.1 := pow_pos hlam _
  exact lt_of_lt_of_le h0
    (Finset.single_le_sum (fun M _ => pow_nonneg hlam.le _) (Finset.mem_univ M₀))

/-- Matching Gibbs distribution `π_λ(M) = λ^|M| / Z_G(λ)`. -/
def matchingGibbs {L R : Nat} (G : BipGraph L R) {lam : ℚ} (hlam : 0 < lam) :
    RatDist (BipMatchingState G) where
  p M := lam ^ matchingCard M.1 / matchingPartitionFn G lam
  nonneg M := div_nonneg (pow_nonneg hlam.le _) (matchingPartitionFn_pos G hlam).le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (matchingPartitionFn_pos G hlam))

/-- Single-edge Metropolis transition kernel on bipartite matchings at fugacity `lam > 0`. -/
def matchingMetropolisKernel {L R : Nat} (G : BipGraph L R) (hL : 0 < L) (hR : 0 < R)
    {lam : ℚ} (hlam : 0 < lam) (M : BipMatchingState G) : RatDist (BipMatchingState G) where
  p M' := if M' = M then
      1 - ∑ N ∈ Finset.univ.erase M,
        (matchingProposalKernel G hL hR M).p N *
          min 1 (lam ^ matchingCard N.1 / lam ^ matchingCard M.1)
    else
      (matchingProposalKernel G hL hR M).p M' *
        min 1 (lam ^ matchingCard M'.1 / lam ^ matchingCard M.1)
  nonneg M' := by
    let Q := matchingProposalKernel G hL hR
    by_cases hM' : M' = M
    · simp only [hM', ↓reduceIte]
      have hle1 : ∑ N ∈ Finset.univ.erase M,
          (Q M).p N * min 1 (lam ^ matchingCard N.1 / lam ^ matchingCard M.1) ≤
          ∑ N ∈ Finset.univ.erase M, (Q M).p N :=
        Finset.sum_le_sum fun N _ =>
          mul_le_of_le_one_right ((Q M).nonneg N) (min_le_left _ _)
      have hle2 : ∑ N ∈ Finset.univ.erase M, (Q M).p N ≤ ∑ N, (Q M).p N :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => (Q M).nonneg _)
      linarith [(Q M).sum_one]
    · simp only [hM', ↓reduceIte]
      exact mul_nonneg ((Q M).nonneg M')
        (le_min (by norm_num) (div_nonneg (pow_nonneg hlam.le _) (pow_nonneg hlam.le _)))
  sum_one := by
    let Q := matchingProposalKernel G hL hR
    have hu : (Finset.univ : Finset (BipMatchingState G)) = insert M (Finset.univ.erase M) := by
      ext N; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase]; tauto
    nth_rw 1 [hu]
    rw [Finset.sum_insert (Finset.notMem_erase M _)]
    simp only [↓reduceIte]
    have hsub : ∑ M' ∈ Finset.univ.erase M,
        (if M' = M then
          1 - ∑ N ∈ Finset.univ.erase M,
            (Q M).p N * min 1 (lam ^ matchingCard N.1 / lam ^ matchingCard M.1)
         else
          (Q M).p M' * min 1 (lam ^ matchingCard M'.1 / lam ^ matchingCard M.1)) =
        ∑ M' ∈ Finset.univ.erase M,
          (Q M).p M' * min 1 (lam ^ matchingCard M'.1 / lam ^ matchingCard M.1) :=
      Finset.sum_congr rfl fun M' hM' => by simp [(Finset.mem_erase.mp hM').1]
    rw [hsub]; ring

/-- Exact detailed balance of `matchingMetropolisKernel` wrt `matchingGibbs`. -/
theorem matchingMetropolisKernel_reversible {L R : Nat} (G : BipGraph L R)
    (hL : 0 < L) (hR : 0 < R) {lam : ℚ} (hlam : 0 < lam) :
    IsReversible (matchingMetropolisKernel G hL hR hlam) (matchingGibbs G hlam) := by
  intro M₁ M₂
  by_cases h : M₁ = M₂
  · subst h; rfl
  · have h' : M₂ ≠ M₁ := Ne.symm h
    simp only [matchingGibbs, matchingMetropolisKernel, h, h', ↓reduceIte]
    have hQ := matchingProposalKernel_symm G hL hR M₁ M₂
    have hw₁ : 0 < lam ^ matchingCard M₁.1 := pow_pos hlam _
    have hw₂ : 0 < lam ^ matchingCard M₂.1 := pow_pos hlam _
    have hZ : 0 < matchingPartitionFn G lam := matchingPartitionFn_pos G hlam
    have hmin : lam ^ matchingCard M₁.1 * min 1 (lam ^ matchingCard M₂.1 / lam ^ matchingCard M₁.1) =
        lam ^ matchingCard M₂.1 * min 1 (lam ^ matchingCard M₁.1 / lam ^ matchingCard M₂.1) := by
      rw [mul_min_of_nonneg _ _ hw₁.le, mul_min_of_nonneg _ _ hw₂.le, mul_one, mul_one,
        mul_div_cancel₀ _ (ne_of_gt hw₁), mul_div_cancel₀ _ (ne_of_gt hw₂), min_comm]
    have hl : (lam ^ matchingCard M₁.1 / matchingPartitionFn G lam) *
        ((matchingProposalKernel G hL hR M₁).p M₂ *
          min 1 (lam ^ matchingCard M₂.1 / lam ^ matchingCard M₁.1)) =
        ((matchingProposalKernel G hL hR M₁).p M₂ / matchingPartitionFn G lam) *
          (lam ^ matchingCard M₁.1 *
            min 1 (lam ^ matchingCard M₂.1 / lam ^ matchingCard M₁.1)) := by ring
    have hr : (lam ^ matchingCard M₂.1 / matchingPartitionFn G lam) *
        ((matchingProposalKernel G hL hR M₂).p M₁ *
          min 1 (lam ^ matchingCard M₁.1 / lam ^ matchingCard M₂.1)) =
        ((matchingProposalKernel G hL hR M₁).p M₂ / matchingPartitionFn G lam) *
          (lam ^ matchingCard M₂.1 *
            min 1 (lam ^ matchingCard M₁.1 / lam ^ matchingCard M₂.1)) := by rw [hQ]; ring
    rw [hl, hr, hmin]

/-- Sasaki–Hajek lower-triangular `m × m` bipartite graph `triBipGraph m` (`adj i j := decide (j.1 ≤ i.1)`). -/
def triBipGraph (m : Nat) : BipGraph m m where
  adj i j := decide (j.1 ≤ i.1)

/-- Canonical diagonal perfect matching `i ↦ some i` on `triBipGraph m`. -/
def diagBipMatching (m : Nat) : BipMatchingState (triBipGraph m) where
  val i := some i
  property := ⟨fun i j h => by simp only [Option.some.injEq] at h; simp [triBipGraph, h],
    fun i₁ i₂ j h1 h2 => by
      simp only [Option.some.injEq] at h1 h2; exact h1.trans h2.symm⟩

/-- `matchingCard (diagBipMatching m).1 = m`. -/
theorem diagBipMatching_card (m : Nat) : matchingCard (diagBipMatching m).1 = m := by
  simp [matchingCard, diagBipMatching]

/-- Any valid matching of size `m` on `m × m` must equal `some` everywhere and act bijectively;
on `triBipGraph m` (`j ≤ i`), the unique size-`m` matching is `diagBipMatching m`. -/
theorem triBipGraph_unique_maxMatching (m : Nat) (M : BipMatchingState (triBipGraph m))
    (hcard : matchingCard M.1 = m) : M = diagBipMatching m := by
  have hfull : (Finset.univ.filter fun i : Fin m => (M.1 i).isSome) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [matchingCard] using hcard)
  have hsome : ∀ i : Fin m, (M.1 i).isSome = true := fun i =>
    have hi_mem : i ∈ Finset.univ.filter fun k : Fin m => (M.1 k).isSome := by
      rw [hfull]; exact Finset.mem_univ i
    (Finset.mem_filter.mp hi_mem).2
  let f : Fin m → Fin m := fun i => Option.get (M.1 i) (hsome i)
  have hf_spec : ∀ i : Fin m, M.1 i = some (f i) := fun i => by simp [f]
  have hf_inj : Function.Injective f := fun i₁ i₂ h =>
    M.2.2 i₁ i₂ (f i₁) (hf_spec i₁) (h ▸ hf_spec i₂)
  have hf_le : ∀ i : Fin m, (f i).1 ≤ i.1 := fun i => by
    have hadj := M.2.1 i (f i) (hf_spec i)
    simpa [triBipGraph] using hadj
  -- Strong induction on `k` (or sum of `i.1 - (f i).1`): since `f` is a bijection on `Fin m`
  -- with `(f i).1 ≤ i.1`, `∑ i, (f i).1 = ∑ i, i.1`, so `(f i).1 = i.1` for every `i`.
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  have hsum_eq : ∑ i : Fin m, (f i).1 = ∑ i : Fin m, i.1 :=
    Equiv.sum_comp (Equiv.ofBijective f hbij) (fun j : Fin m => j.1)
  have hdiff0 : ∑ i : Fin m, (i.1 - (f i).1) = 0 := by
    have hadd : ∑ i : Fin m, (i.1 - (f i).1) + ∑ i : Fin m, (f i).1 = ∑ i : Fin m, i.1 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hf_le i)
    omega
  have hpt : ∀ i : Fin m, i.1 - (f i).1 = 0 := fun i =>
    (Finset.sum_eq_zero_iff.mp hdiff0) i (Finset.mem_univ i)
  apply Subtype.ext; funext i
  have hfi : f i = i := Fin.ext (Nat.le_antisymm (hf_le i) (by have := hpt i; omega))
  simpa [diagBipMatching, hfi] using hf_spec i

/-- Sasaki–Hajek trap matching `M_S` built from any subset `S : Finset (Fin m)` of size `≥ 2`:
vertices outside `S` take `i ↦ some i`; inside `S`, `S.min'` goes unmatched (`none`) and every
other `i ∈ S` maps to its immediate predecessor in `S` (`(S.filter (· < i)).max'`). -/
def triBipTrapFn (m : Nat) (S : Finset (Fin m)) (i : Fin m) : Option (Fin m) :=
  if i ∈ S then
    if h : (S.filter (· < i)).Nonempty then some ((S.filter (· < i)).max' h) else none
  else some i

/-- Every `triBipTrapFn m S` is a valid matching in `triBipGraph m`. -/
theorem triBipTrapFn_isMatching (m : Nat) (S : Finset (Fin m)) :
    IsBipMatching (triBipGraph m) (triBipTrapFn m S) := by
  refine ⟨fun i j hij => ?_, fun i₁ i₂ j h1 h2 => ?_⟩
  · unfold triBipTrapFn at hij
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte] at hij
      by_cases hne : (S.filter (· < i)).Nonempty
      · simp only [hne, ↓reduceDIte, Option.some.injEq] at hij
        have hmem : j ∈ S.filter (· < i) := hij ▸ Finset.max'_mem _ hne
        have hlt : j < i := (Finset.mem_filter.mp hmem).2
        simp only [triBipGraph, decide_eq_true_eq]
        exact Nat.le_of_lt (Fin.lt_def.mp hlt)
      · simp only [hne, ↓reduceDIte] at hij; cases hij
    · simp only [hi, ↓reduceIte, Option.some.injEq] at hij
      subst hij
      simp [triBipGraph]
  · -- Prove strict monotonicity / disjointness across `∈ S` vs `∉ S`.
    have hmem_S : ∀ i k, triBipTrapFn m S i = some k → (i ∈ S ↔ k ∈ S) := fun i k hik => by
      unfold triBipTrapFn at hik
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte] at hik
        by_cases hne : (S.filter (· < i)).Nonempty
        · simp only [hne, ↓reduceDIte, Option.some.injEq] at hik
          have hm := (Finset.mem_filter.mp (hik ▸ Finset.max'_mem _ hne)).1
          exact ⟨fun _ => hm, fun _ => hi⟩
        · simp only [hne, ↓reduceDIte] at hik; cases hik
      · simp only [hi, ↓reduceIte, Option.some.injEq] at hik
        subst hik
        exact Iff.rfl
    by_cases h₁ : i₁ ∈ S
    · have hjS : j ∈ S := (hmem_S i₁ j h1).mp h₁
      have h₂ : i₂ ∈ S := (hmem_S i₂ j h2).mpr hjS
      rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
      · exfalso
        unfold triBipTrapFn at h1 h2
        simp only [h₁, h₂, ↓reduceIte] at h1 h2
        by_cases hn1 : (S.filter (· < i₁)).Nonempty
        · simp only [hn1, ↓reduceDIte, Option.some.injEq] at h1
          by_cases hn2 : (S.filter (· < i₂)).Nonempty
          · simp only [hn2, ↓reduceDIte, Option.some.injEq] at h2
            have hlt1 : j < i₁ := h1 ▸ (Finset.mem_filter.mp (Finset.max'_mem _ hn1)).2
            have hle2 : i₁ ≤ j := h2 ▸ Finset.le_max' _ i₁ (Finset.mem_filter.mpr ⟨h₁, hlt⟩)
            exact absurd (lt_of_lt_of_le hlt1 hle2) (lt_irrefl j)
          · simp only [hn2, ↓reduceDIte] at h2; cases h2
        · simp only [hn1, ↓reduceDIte] at h1; cases h1
      · exact heq
      · exfalso
        unfold triBipTrapFn at h1 h2
        simp only [h₁, h₂, ↓reduceIte] at h1 h2
        by_cases hn1 : (S.filter (· < i₁)).Nonempty
        · simp only [hn1, ↓reduceDIte, Option.some.injEq] at h1
          by_cases hn2 : (S.filter (· < i₂)).Nonempty
          · simp only [hn2, ↓reduceDIte, Option.some.injEq] at h2
            have hlt2 : j < i₂ := h2 ▸ (Finset.mem_filter.mp (Finset.max'_mem _ hn2)).2
            have hle1 : i₂ ≤ j := h1 ▸ Finset.le_max' _ i₂ (Finset.mem_filter.mpr ⟨h₂, hgt⟩)
            exact absurd (lt_of_lt_of_le hlt2 hle1) (lt_irrefl j)
          · simp only [hn2, ↓reduceDIte] at h2; cases h2
        · simp only [hn1, ↓reduceDIte] at h1; cases h1
    · have hj_nS : j ∉ S := fun hm => h₁ ((hmem_S i₁ j h1).mpr hm)
      have h₂ : i₂ ∉ S := fun hm => hj_nS ((hmem_S i₂ j h2).mp hm)
      simp only [triBipTrapFn, h₁, h₂, ↓reduceIte, Option.some.injEq] at h1 h2
      exact h1.trans h2.symm

/-- Packaged trap matching `triBipTrapMatching m S : BipMatchingState (triBipGraph m)`. -/
def triBipTrapMatching (m : Nat) (S : Finset (Fin m)) : BipMatchingState (triBipGraph m) :=
  ⟨triBipTrapFn m S, triBipTrapFn_isMatching m S⟩

/-- When `2 ≤ S.card`, `triBipTrapFn m S` has exact cardinality `m - 1`, is maximal in
`triBipGraph m`, and determines `S` uniquely (`{i | f i ≠ some i} = S`). -/
theorem triBipTrapMatching_spec (m : Nat) {S : Finset (Fin m)} (hS : 2 ≤ S.card) :
    matchingCard (triBipTrapFn m S) = m - 1 ∧
    IsMaximalBipMatching (triBipGraph m) (triBipTrapFn m S) ∧
    (Finset.univ.filter fun i : Fin m => triBipTrapFn m S i ≠ some i) = S := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let i₀ := S.min' hSne
  let j₀ := S.max' hSne
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hSne
  have hj₀_mem : j₀ ∈ S := Finset.max'_mem S hSne
  have hij_lt : i₀ < j₀ := by
    by_contra hge
    have hle : j₀ ≤ i₀ := not_lt.mp hge
    have heq : i₀ = j₀ := le_antisymm (Finset.min'_le S j₀ hj₀_mem) hle
    have hcard1 : S.card ≤ 1 := by
      have hsub : S ⊆ {i₀} := fun x hx => Finset.mem_singleton.mpr <|
        le_antisymm (heq ▸ Finset.le_max' S x hx) (Finset.min'_le S x hx)
      calc S.card ≤ ({i₀} : Finset (Fin m)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton i₀
    omega
  have hnone_iff : ∀ i : Fin m, triBipTrapFn m S i = none ↔ i = i₀ := fun i => by
    unfold triBipTrapFn
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      by_cases hne : (S.filter (· < i)).Nonempty
      · simp only [hne, ↓reduceDIte, reduceCtorEq, false_iff]
        intro heq; obtain ⟨w, hw⟩ := hne
        have hwm := Finset.mem_filter.mp hw
        have hle := Finset.min'_le S w hwm.1
        exact not_lt_of_ge hle (heq ▸ hwm.2)
      · simp only [hne, ↓reduceDIte, true_iff]
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine le_antisymm ?_ (Finset.min'_le S i hi)
        by_contra hlt
        have hi_gt : i₀ < i := not_le.mp hlt
        have hmem : i₀ ∈ S.filter (· < i) := Finset.mem_filter.mpr ⟨hi₀_mem, hi_gt⟩
        rw [hne] at hmem; exact Finset.notMem_empty i₀ hmem
    · simp only [hi, ↓reduceIte, reduceCtorEq, false_iff]
      intro heq; exact hi (heq ▸ hi₀_mem)
  have hcard : matchingCard (triBipTrapFn m S) = m - 1 := by
    unfold matchingCard
    have hfilt : (Finset.univ.filter fun i : Fin m => (triBipTrapFn m S i).isSome) =
        Finset.univ.erase i₀ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
      rw [Option.isSome_iff_ne_none, ne_eq, hnone_iff]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hno_j₀ : ∀ i' : Fin m, triBipTrapFn m S i' ≠ some j₀ := fun i' => by
    unfold triBipTrapFn
    by_cases hi' : i' ∈ S
    · simp only [hi', ↓reduceIte]
      split_ifs with hne
      · simp only [ne_eq, Option.some.injEq]
        have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem _ hne)
        have hlt_j : (S.filter (· < i')).max' hne < j₀ :=
          lt_of_lt_of_le hmax_mem.2 (Finset.le_max' S i' hi')
        exact ne_of_lt hlt_j
      · simp
    · simp only [hi', ↓reduceIte, ne_eq, Option.some.injEq]
      intro heq; exact hi' (heq ▸ hj₀_mem)
  have hmax : IsMaximalBipMatching (triBipGraph m) (triBipTrapFn m S) := by
    refine ⟨triBipTrapFn_isMatching m S, fun i j hadj hnone => ?_⟩
    have hi_eq : i = i₀ := (hnone_iff i).mp hnone
    subst hi_eq
    have hj_ne_j₀ : j ≠ j₀ := by
      intro heq; subst heq
      simp only [triBipGraph, decide_eq_true_eq] at hadj
      exact not_le_of_gt (Fin.lt_def.mp hij_lt) hadj
    by_contra hnone_hit
    push Not at hnone_hit
    -- Every `k ≠ i₀` has `f k = some _` (`m - 1` distinct targets in `Fin m \ {j₀}`!).
    -- Actually simpler: count `image` of `erase i₀` = `erase j₀` (`m - 1` elements)!
    let f_img := (Finset.univ.erase i₀).image (fun k => triBipTrapFn m S k)
    have hcard_img : f_img.card = m - 1 := by
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      · intro k₁ hk₁ k₂ hk₂ heq
        have hk1_ne : triBipTrapFn m S k₁ ≠ none := by
          intro h0; exact (Finset.mem_erase.mp hk₁).1 ((hnone_iff k₁).mp h0)
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hk1_ne
        exact (triBipTrapFn_isMatching m S).2 k₁ k₂ y hy (heq.symm.trans hy)
    have hsub_img : f_img ⊆ (Finset.univ.erase (some j₀) : Finset (Option (Fin m))).filter
        (fun o => o.isSome = true) := by
      intro o ho
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ho
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · exact hno_j₀ k
      · exact Option.isSome_iff_ne_none.mpr fun h0 => (Finset.mem_erase.mp hk).1 ((hnone_iff k).mp h0)
    have hcard_tgt : ((Finset.univ.erase (some j₀) : Finset (Option (Fin m))).filter
        (fun o => o.isSome = true)).card = m - 1 := by
      have hset : (Finset.univ.erase (some j₀) : Finset (Option (Fin m))).filter
          (fun o => o.isSome = true) = (Finset.univ.erase j₀).image some := by
        ext o; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
        cases o with
        | none => simp
        | some v => simp [ne_eq, Option.some.injEq, exists_eq_right]
      rw [hset, Finset.card_image_of_injective _ (@Option.some_injective (Fin m)),
        Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    have heq_set : f_img = (Finset.univ.erase (some j₀) : Finset (Option (Fin m))).filter
        (fun o => o.isSome = true) :=
      Finset.eq_of_subset_of_card_le hsub_img (by omega)
    have hmem_j : some j ∈ f_img := by
      rw [heq_set]
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by simp [hj_ne_j₀], Finset.mem_univ _⟩, rfl⟩
    obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp hmem_j
    exact hnone_hit i' hi'
  have hrec : (Finset.univ.filter fun i : Fin m => triBipTrapFn m S i ≠ some i) = S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    unfold triBipTrapFn
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, iff_true]
      split_ifs with hne
      · simp only [Option.some.injEq]
        have hm := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
        exact ne_of_lt hm
      · simp
    · simp [hi]
  exact ⟨hcard, hmax, hrec⟩

/-- Exact cardinality lower bound on maximal `(m - 1)`-matchings in `triBipGraph m`:
at least `2 ^ m - (m + 1)` distinct maximal matchings of size `m - 1`. -/
theorem triBipGraph_maximal_traps_card_ge (m : Nat) :
    let T := Finset.univ.filter fun M : BipMatchingState (triBipGraph m) =>
      matchingCard M.1 = m - 1 ∧ IsMaximalBipMatching (triBipGraph m) M.1
    2 ^ m - (m + 1) ≤ T.card := by
  intro T
  let bigSubsets := (Finset.univ : Finset (Finset (Fin m))).filter fun S => 2 ≤ S.card
  have hcard_big : bigSubsets.card = 2 ^ m - (m + 1) := by
    have hsplit : (Finset.univ : Finset (Finset (Fin m))) =
        bigSubsets ∪ ((Finset.univ.filter fun S : Finset (Fin m) => S.card = 0) ∪
          (Finset.univ.filter fun S : Finset (Fin m) => S.card = 1)) := by
      ext S
      dsimp only [bigSubsets]
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega
    have hc0 : (Finset.univ.filter fun S : Finset (Fin m) => S.card = 0).card = 1 := by
      rw [show (Finset.univ.filter fun S : Finset (Fin m) => S.card = 0) = {∅} by
        ext S; simp [Finset.card_eq_zero]]
      exact Finset.card_singleton ∅
    have hc1 : (Finset.univ.filter fun S : Finset (Fin m) => S.card = 1).card = m := by
      rw [show (Finset.univ.filter fun S : Finset (Fin m) => S.card = 1) =
          (Finset.univ : Finset (Fin m)).image (fun i => {i}) by
        ext S; simp [Finset.card_eq_one, eq_comm]]
      rw [Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h),
        Finset.card_univ, Fintype.card_fin]
    have hd1 : Disjoint bigSubsets ((Finset.univ.filter fun S : Finset (Fin m) => S.card = 0) ∪
        (Finset.univ.filter fun S : Finset (Fin m) => S.card = 1)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      dsimp only [bigSubsets] at hS1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hS1 hS2
      omega
    have hd2 : Disjoint (Finset.univ.filter fun S : Finset (Fin m) => S.card = 0)
        (Finset.univ.filter fun S : Finset (Fin m) => S.card = 1) := by
      rw [Finset.disjoint_left]; intro S h0 h1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
      omega
    have hu : (Finset.univ : Finset (Finset (Fin m))).card = 2 ^ m := by simp
    rw [hsplit, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, hc0, hc1] at hu
    omega
  rw [← hcard_big]
  refine Finset.card_le_card_of_injOn (fun S => triBipTrapMatching m S) ?_ ?_
  · intro S hS
    dsimp only [bigSubsets] at hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨hc, hm, _⟩ := triBipTrapMatching_spec m hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hm⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    dsimp only [bigSubsets] at hS₁ hS₂
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
    have h1 := (triBipTrapMatching_spec m hS₁).2.2
    have h2 := (triBipTrapMatching_spec m hS₂).2.2
    have hfn : triBipTrapFn m S₁ = triBipTrapFn m S₂ := congrArg Subtype.val heq
    rw [← h1, ← h2, hfn]

/-- Auxiliary power bound: `m + 1 ≤ 2 ^ (m - 1)` for all `m ≥ 4`. -/
theorem add_one_le_two_pow_pred {m : Nat} (hm : 4 ≤ m) : m + 1 ≤ 2 ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => decide
  | succ k ih =>
    have hk : 4 ≤ k + 4 := by omega
    have h := ih hk
    have hge : 1 ≤ 2 ^ (k + 4 - 1) := Nat.one_le_two_pow
    rw [show k + 1 + 4 - 1 = (k + 4 - 1) + 1 by omega, Nat.pow_succ]
    omega

/-- **Sasaki–Hajek (1988) Universal Metropolis Bottleneck (`sasaki_hajek_universal_metropolis_bottleneck`):**
On `triBipGraph m` (`m ≥ 4`), for **every** fugacity `lam : ℚ` with `0 < lam`, the single-edge
Metropolis process `(K_λ, π_λ)` fails globally at exponential `2^{Ω(m)}` scale:
- For `lam ≤ (2 : ℚ) ^ (m / 2 - 1)`: stationary probability of the unique perfect matching
  `diagBipMatching m` satisfies `π_λ({diagBipMatching m}) ≤ 1 / (2 ^ (m / 2) : ℚ)`.
- For `(2 : ℚ) ^ (m / 2 - 1) ≤ lam`: every maximal `(m - 1)`-matching trap `M_S` (`2 ≤ S.card`)
  has `0 < π_λ({M_S}) ≤ 1 / 2` and Cheeger conductance `≤ 1 / (m · lam)`, forcing ANY spectral
  gap `γ` of `matchingMetropolisKernel` to satisfy `γ ≤ 1 / (2 ^ (m / 2) : ℚ)`. -/
theorem sasaki_hajek_universal_metropolis_bottleneck {m : Nat} (hm : 4 ≤ m)
    {lam : ℚ} (hlam : 0 < lam) :
    let hm_pos : 0 < m := by omega
    let K := matchingMetropolisKernel (triBipGraph m) hm_pos hm_pos hlam
    let π := matchingGibbs (triBipGraph m) hlam
    let B : ℚ := (2 : ℚ) ^ (m / 2 - 1)
    (lam ≤ B → probEvent π (fun M => decide (M = diagBipMatching m)) ≤ 1 / ((2 ^ (m / 2) : Nat) : ℚ)) ∧
    (B ≤ lam → ∀ γ : ℚ, SpectralGap K π γ → γ ≤ 1 / ((2 ^ (m / 2) : Nat) : ℚ)) := by
  intro hm_pos K π B
  let T := Finset.univ.filter fun M : BipMatchingState (triBipGraph m) =>
    matchingCard M.1 = m - 1 ∧ IsMaximalBipMatching (triBipGraph m) M.1
  have hTcard := triBipGraph_maximal_traps_card_ge m
  have hm1_le : m + 1 ≤ 2 ^ (m - 1) := add_one_le_two_pow_pred hm
  have h2m_sub : 2 ^ (m - 1) ≤ 2 ^ m - (m + 1) := by
    have hp : 2 ^ m = 2 * 2 ^ (m - 1) := by
      nth_rw 1 [show m = (m - 1) + 1 by omega]
      rw [Nat.pow_succ, mul_comm]
    omega
  have hT_ge : 2 ^ (m - 1) ≤ T.card := le_trans h2m_sub hTcard
  have hZT_lb : (T.card : ℚ) * lam ^ (m - 1) ≤ matchingPartitionFn (triBipGraph m) lam := by
    unfold matchingPartitionFn
    have hsub : ∑ M ∈ T, lam ^ matchingCard M.1 ≤
        ∑ M : BipMatchingState (triBipGraph m), lam ^ matchingCard M.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun _ _ _ => pow_nonneg hlam.le _)
    have heq : ∑ M ∈ T, lam ^ matchingCard M.1 = (T.card : ℚ) * lam ^ (m - 1) := by
      have hterm : ∀ M ∈ T, lam ^ matchingCard M.1 = lam ^ (m - 1) := fun M hM => by
        rw [(Finset.mem_filter.mp hM).2.1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hZpos : 0 < matchingPartitionFn (triBipGraph m) lam := matchingPartitionFn_pos _ hlam
  have hprob_diag : probEvent π (fun M => decide (M = diagBipMatching m)) =
      lam ^ m / matchingPartitionFn (triBipGraph m) lam := by
    unfold probEvent π matchingGibbs
    have hfilt : (Finset.univ.filter fun M : BipMatchingState (triBipGraph m) =>
        decide (M = diagBipMatching m) = true) = {diagBipMatching m} := by
      ext M; simp
    have : ∀ M : BipMatchingState (triBipGraph m),
        (if decide (M = diagBipMatching m) = true then
          lam ^ matchingCard M.1 / matchingPartitionFn (triBipGraph m) lam else 0) =
        if M = diagBipMatching m then
          lam ^ m / matchingPartitionFn (triBipGraph m) lam else 0 := fun M => by
      by_cases hM : M = diagBipMatching m
      · subst hM; simp [diagBipMatching_card]
      · simp [hM]
    simp_rw [this]; simp
  refine ⟨fun hleB => ?_, fun hgeB γ hgap => ?_⟩
  · have hpow_m : lam ^ m = lam * lam ^ (m - 1) := by
      nth_rw 1 [show m = (m - 1) + 1 by omega]
      rw [pow_succ']
    have hw_pos : 0 < lam ^ (m - 1) := pow_pos hlam _
    have hZ_ge : ((2 ^ (m - 1) : Nat) : ℚ) * lam ^ (m - 1) ≤ matchingPartitionFn (triBipGraph m) lam := by
      refine le_trans ?_ hZT_lb
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT_ge) hw_pos.le
    have hle1 : lam ^ m / matchingPartitionFn (triBipGraph m) lam ≤
        lam / ((2 ^ (m - 1) : Nat) : ℚ) := by
      rw [hpow_m]
      refine le_trans (div_le_div_of_nonneg_left (mul_nonneg hlam.le hw_pos.le)
        (by positivity) hZ_ge) ?_
      rw [mul_div_mul_right _ _ (ne_of_gt hw_pos)]
    have hdiv_le : B / ((2 ^ (m - 1) : Nat) : ℚ) ≤ 1 / ((2 ^ (m / 2) : Nat) : ℚ) := by
      have hpow_le : 2 ^ (m / 2 - 1) * 2 ^ (m / 2) ≤ 2 ^ (m - 1) := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hq : (2 : ℚ) ^ (m / 2 - 1) * ((2 ^ (m / 2) : Nat) : ℚ) ≤ ((2 ^ (m - 1) : Nat) : ℚ) := by
        exact_mod_cast hpow_le
      dsimp [B]
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact hq
    rw [hprob_diag]
    exact le_trans hle1 (le_trans (div_le_div_of_nonneg_right hleB (by positivity)) hdiv_le)
  · have hlam_ge2 : (2 : ℚ) ≤ lam := by
      have h1 : 1 ≤ m / 2 - 1 := by omega
      have h2 : (2 : ℚ) ^ 1 ≤ B := pow_le_pow_right₀ (by norm_num) h1
      linarith [show (2 : ℚ) ^ 1 = 2 by norm_num]
    have hlam_ge1 : (1 : ℚ) ≤ lam := by linarith
    have hTne : T.Nonempty := by
      rw [← Finset.card_pos]
      have hp : 0 < 2 ^ (m - 1) := Nat.two_pow_pos _
      omega
    obtain ⟨M₀, hM₀⟩ := hTne
    have hM₀_spec := Finset.mem_filter.mp hM₀
    have hM₀_card : matchingCard M₀.1 = m - 1 := hM₀_spec.2.1
    have hM₀_max : IsMaximalBipMatching (triBipGraph m) M₀.1 := hM₀_spec.2.2
    let A : BipMatchingState (triBipGraph m) → Bool := fun M => decide (M = M₀)
    have hprobA_eq : probEvent π A = π.p M₀ := by
      unfold probEvent A; simp
    have hprobA_pos : 0 < probEvent π A := by
      rw [hprobA_eq]; exact div_pos (pow_pos hlam _) hZpos
    have hprobA_le_half : probEvent π A ≤ 1 / 2 := by
      rw [hprobA_eq]
      have hTge2 : (2 : ℚ) ≤ (T.card : ℚ) := by
        have h24 : 2 ≤ 2 ^ (m - 1) := by
          have : 3 ≤ m - 1 := by omega
          calc 2 ≤ 2 ^ 3 := by decide
            _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) this
        exact_mod_cast le_trans h24 hT_ge
      have hZ2 : 2 * lam ^ (m - 1) ≤ matchingPartitionFn (triBipGraph m) lam := by
        refine le_trans ?_ hZT_lb
        exact mul_le_mul_of_nonneg_right hTge2 (pow_nonneg hlam.le _)
      change lam ^ matchingCard M₀.1 / matchingPartitionFn (triBipGraph m) lam ≤ 1 / 2
      rw [hM₀_card, div_le_div_iff₀ hZpos (by norm_num)]
      linarith
    have hcut : cutFlow K π A ≤ π.p M₀ * (1 / ((m : ℚ) * lam)) := by
      unfold cutFlow
      have hterm_x : ∀ M : BipMatchingState (triBipGraph m),
          (∑ N : BipMatchingState (triBipGraph m),
            if A M = true ∧ A N = false then π.p M * (K M).p N else 0) =
          if M = M₀ then π.p M₀ * ∑ N ∈ Finset.univ.erase M₀, (K M₀).p N else 0 := fun M => by
        by_cases hM : M = M₀
        · subst hM
          have h1 : ∀ N : BipMatchingState (triBipGraph m),
              (if A M = true ∧ A N = false then π.p M * (K M).p N else 0) =
              if N ∈ Finset.univ.erase M then π.p M * (K M).p N else 0 := fun N => by
            by_cases hN : N = M
            · simp [A, hN]
            · simp [A, hN]
          simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
          simp only [↓reduceIte]
        · have h1 : ∀ N : BipMatchingState (triBipGraph m),
              (if A M = true ∧ A N = false then π.p M * (K M).p N else 0) = 0 := fun N => by
            simp [A, hM]
          simp_rw [h1]; simp [hM]
      rw [Finset.sum_congr rfl fun M _ => hterm_x M]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left ?_ (π.nonneg M₀)
      have hK_ub : ∀ N ∈ Finset.univ.erase M₀, (K M₀).p N ≤
          (matchingProposalKernel (triBipGraph m) hm_pos hm_pos M₀).p N * lam⁻¹ := fun N hN => by
        have hne : N ≠ M₀ := (Finset.mem_erase.mp hN).1
        simp only [K, matchingMetropolisKernel, hne, ↓reduceIte]
        by_cases hQ0 : (matchingProposalKernel (triBipGraph m) hm_pos hm_pos M₀).p N = 0
        · simp [hQ0]
        · have hfilt_ne : (Finset.univ.filter fun e : Fin m × Fin m =>
              matchingFlipTarget M₀ e.1 e.2 = N).Nonempty := by
            by_contra hmt
            rw [Finset.not_nonempty_iff_eq_empty] at hmt
            apply hQ0; simp [matchingProposalKernel, hmt]
          obtain ⟨e, he⟩ := hfilt_ne
          have hfl_eq : matchingFlipTarget M₀ e.1 e.2 = N := (Finset.mem_filter.mp he).2
          have hfl_ne : matchingFlipTarget M₀ e.1 e.2 ≠ M₀ := hfl_eq ▸ hne
          have hdel := (matchingFlipTarget_maximal_le hM₀_max e.1 e.2 hfl_ne).2
          rw [hfl_eq] at hdel
          have hdiv_eq : lam ^ matchingCard N.1 / lam ^ matchingCard M₀.1 = lam⁻¹ := by
            rw [← hdel, pow_succ']
            field_simp [ne_of_gt hlam, ne_of_gt (pow_pos hlam _)]
          have hinv_le1 : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam_ge1
          rw [hdiv_eq, min_eq_right hinv_le1]
      have hsum_er : ∑ N ∈ Finset.univ.erase M₀,
          (matchingProposalKernel (triBipGraph m) hm_pos hm_pos M₀).p N ≤
          (1 : ℚ) / (m : ℚ) := by
        let Q := matchingProposalKernel (triBipGraph m) hm_pos hm_pos
        have hsum_filt : ∑ N ∈ Finset.univ.erase M₀, (Q M₀).p N =
            ((Finset.univ.filter fun e : Fin m × Fin m =>
              matchingFlipTarget M₀ e.1 e.2 ∈ Finset.univ.erase M₀).card : ℚ) /
            ((m * m : Nat) : ℚ) := by
          simp only [Q, matchingProposalKernel, ← Finset.sum_div]
          have hnat := Finset.sum_card_fiberwise_eq_card_filter
            (s := (Finset.univ : Finset (Fin m × Fin m)))
            (t := Finset.univ.erase M₀)
            (g := fun e : Fin m × Fin m => matchingFlipTarget M₀ e.1 e.2)
          congr 1
          exact_mod_cast hnat
        rw [hsum_filt]
        have hsub_row : (Finset.univ.filter fun e : Fin m × Fin m =>
            matchingFlipTarget M₀ e.1 e.2 ∈ Finset.univ.erase M₀) ⊆
            (Finset.univ.filter fun e : Fin m × Fin m => M₀.1 e.1 = some e.2) := by
          intro e he
          have he_mem := (Finset.mem_filter.mp he).2
          have hne : matchingFlipTarget M₀ e.1 e.2 ≠ M₀ := (Finset.mem_erase.mp he_mem).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (matchingFlipTarget_maximal_le hM₀_max e.1 e.2 hne).1⟩
        have hcard_row : (Finset.univ.filter fun e : Fin m × Fin m => M₀.1 e.1 = some e.2).card ≤ m := by
          have hinj : ∀ e₁ e₂ : Fin m × Fin m,
              M₀.1 e₁.1 = some e₁.2 → M₀.1 e₂.1 = some e₂.2 → e₁.1 = e₂.1 → e₁ = e₂ := by
            intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h1 h2 ha
            subst ha; have hb : b₁ = b₂ := Option.some.inj (h1.symm.trans h2); subst hb; rfl
          have hle : (Finset.univ.filter fun e : Fin m × Fin m => M₀.1 e.1 = some e.2).card ≤
              (Finset.univ : Finset (Fin m)).card :=
            Finset.card_le_card_of_injOn (fun e : Fin m × Fin m => e.1)
              (fun _ _ => Finset.mem_univ _)
              (fun e₁ h1 e₂ h2 ha => hinj e₁ e₂ (Finset.mem_filter.mp h1).2
                (Finset.mem_filter.mp h2).2 ha)
          simpa using hle
        have hle_m : ((Finset.univ.filter fun e : Fin m × Fin m =>
            matchingFlipTarget M₀ e.1 e.2 ∈ Finset.univ.erase M₀).card : ℚ) ≤ (m : ℚ) := by
          exact_mod_cast le_trans (Finset.card_le_card hsub_row) hcard_row
        have hdiv := div_le_div_of_nonneg_right hle_m (by positivity : (0 : ℚ) ≤ ((m * m : Nat) : ℚ))
        refine le_trans hdiv ?_
        have hm_ne : (m : ℚ) ≠ 0 := by positivity
        push_cast; field_simp [hm_ne]; exact le_rfl
      calc
        ∑ N ∈ Finset.univ.erase M₀, (K M₀).p N
            ≤ ∑ N ∈ Finset.univ.erase M₀,
                (matchingProposalKernel (triBipGraph m) hm_pos hm_pos M₀).p N * lam⁻¹ :=
              Finset.sum_le_sum hK_ub
        _ = (∑ N ∈ Finset.univ.erase M₀,
                (matchingProposalKernel (triBipGraph m) hm_pos hm_pos M₀).p N) * lam⁻¹ := by
              rw [← Finset.sum_mul]
        _ ≤ (1 / (m : ℚ)) * lam⁻¹ := mul_le_mul_of_nonneg_right hsum_er (inv_pos.mpr hlam).le
        _ = 1 / ((m : ℚ) * lam) := by
              have hm_ne : (m : ℚ) ≠ 0 := by positivity
              have hlam_ne : lam ≠ 0 := ne_of_gt hlam
              field_simp
    have hrev := matchingMetropolisKernel_reversible (triBipGraph m) hm_pos hm_pos hlam
    have hcheeg := spectralGap_le_two_mul_conductance hrev hgap hprobA_pos hprobA_le_half
    have hcond_ub : conductance K π A ≤ 1 / ((m : ℚ) * lam) := by
      unfold conductance
      simp only [ne_of_gt hprobA_pos, ↓reduceIte]
      rw [div_le_iff₀ hprobA_pos, hprobA_eq]
      linarith
    have h2_ub : 2 * (1 / ((m : ℚ) * lam)) ≤ 1 / ((2 ^ (m / 2) : Nat) : ℚ) := by
      have hm_ge4 : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
      have hpow_ge : ((2 ^ (m / 2) : Nat) : ℚ) ≤ (2 : ℚ) * B := by
        have hnat : 2 ^ (m / 2) = 2 * 2 ^ (m / 2 - 1) := by
          nth_rw 1 [show m / 2 = (m / 2 - 1) + 1 by omega]
          rw [Nat.pow_succ, mul_comm]
        dsimp [B]
        rw [show ((2 ^ (m / 2) : Nat) : ℚ) = (2 : ℚ) ^ (m / 2) by push_cast; rfl]
        nth_rw 1 [show m / 2 = (m / 2 - 1) + 1 by omega]
        rw [pow_succ']
      rw [show 2 * (1 / ((m : ℚ) * lam)) = 2 / ((m : ℚ) * lam) by ring,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h1 : 2 * ((2 ^ (m / 2) : Nat) : ℚ) ≤ 4 * B := by linarith
      calc 2 * ((2 ^ (m / 2) : Nat) : ℚ)
          ≤ 4 * B := h1
        _ ≤ (m : ℚ) * B := mul_le_mul_of_nonneg_right hm_ge4 (by dsimp [B]; positivity)
        _ ≤ (m : ℚ) * lam := mul_le_mul_of_nonneg_left hgeB (by positivity)
    calc γ ≤ 2 * conductance K π A := hcheeg
      _ ≤ 2 * (1 / ((m : ℚ) * lam)) := mul_le_mul_of_nonneg_left hcond_ub (by norm_num)
      _ ≤ 1 / ((2 ^ (m / 2) : Nat) : ℚ) := h2_ub

/-- Valid augmenting path specification for Edmonds' algorithm on bipartite graphs `G : BipGraph L R`:
nonempty list `[(i₀, j₀), ..., (i_{k-1}, j_{k-1})]` of edges in `G` where `i₀` is unmatched,
each step matches `(i_{t+1}, j_t)` in `M`, `j_{k-1}` is unmatched, and left/right vertices are distinct. -/
def IsAugmentingPath {L R : Nat} (G : BipGraph L R) (M : BipMatchingState G)
    (path : List (Fin L × Fin R)) : Prop :=
  path ≠ [] ∧
  (∀ e ∈ path, G.adj e.1 e.2 = true) ∧
  (path.map Prod.fst).Nodup ∧
  (path.map Prod.snd).Nodup ∧
  (∀ e ∈ path.head?, M.1 e.1 = none) ∧
  (∀ e ∈ path.getLast?, ∀ i', M.1 i' ≠ some e.2) ∧
  path.IsChain (fun a b => M.1 b.1 = some a.2)

/-- Along any valid augmenting path, any matched right vertex `j` appearing on `path` has its left
partner `i` covered by some edge of `path`. -/
theorem isAugmentingPath_snd_cover {L R : Nat} {G : BipGraph L R} {M : BipMatchingState G} :
    ∀ {path : List (Fin L × Fin R)},
      (∀ e ∈ path.getLast?, ∀ i' : Fin L, M.1 i' ≠ some e.2) →
      path.IsChain (fun a b => M.1 b.1 = some a.2) →
      ∀ {i : Fin L} {j : Fin R}, M.1 i = some j →
      ∀ {e : Fin L × Fin R}, e ∈ path → e.2 = j → ∃ b ∈ path, b.1 = i
  | [], _, _, _, _, _, _, he, _ => by cases he
  | a :: rest, hlastR, hchain, i, j, hM, e, he, hej => by
    cases rest with
    | nil =>
      rcases List.mem_cons.mp he with rfl | hnil
      · subst hej; exact False.elim (hlastR e (by simp) i hM)
      · cases hnil
    | cons b rest' =>
      have hcb := List.isChain_cons_cons.mp hchain
      rcases List.mem_cons.mp he with rfl | hmem
      · have hbi : b.1 = i := M.2.2 b.1 i j (hej ▸ hcb.1) hM
        exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, hbi⟩
      · have hlast' : ∀ e' ∈ (b :: rest').getLast?, ∀ i' : Fin L, M.1 i' ≠ some e'.2 :=
          fun e' he' => hlastR e' (by simpa using he')
        obtain ⟨b', hb', hb1⟩ :=
          isAugmentingPath_snd_cover hlast' hcb.2 hM hmem hej
        exact ⟨b', List.mem_cons_of_mem _ hb', hb1⟩

/-- Duplicate-free `Prod.snd` projection forces distinct elements of a pair list to have
distinct second coordinates. -/
theorem eq_of_mem_nodup_snd {α β : Type} :
    ∀ {l : List (α × β)}, (l.map Prod.snd).Nodup →
      ∀ {e₁ e₂ : α × β}, e₁ ∈ l → e₂ ∈ l → e₁.2 = e₂.2 → e₁ = e₂
  | [], _, _, _, he, _, _ => by cases he
  | a :: rest, hnd, e₁, e₂, he₁, he₂, h2 => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp he₁ with rfl | h₁ <;> rcases List.mem_cons.mp he₂ with rfl | h₂'
    · rfl
    · exact False.elim (hnd.1 ⟨e₂, h₂', h2.symm⟩)
    · exact False.elim (hnd.1 ⟨e₁, h₁, h2⟩)
    · exact eq_of_mem_nodup_snd hnd.2 h₁ h₂' h2

/-- When `(l.map Prod.fst).Nodup`, `l.find? (fun x => x.1 == e.1)` recovers `some e` for every
`e ∈ l`. -/
theorem mem_find?_fst_eq_some {α β : Type} [DecidableEq α] :
    ∀ {l : List (α × β)}, (l.map Prod.fst).Nodup →
      ∀ {e : α × β}, e ∈ l → l.find? (fun x => x.1 == e.1) = some e
  | [], _, _, he => by cases he
  | a :: rest, hnd, e, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp he with rfl | hr
    · simp
    · have hne : a.1 ≠ e.1 := fun h => hnd.1 ⟨e, hr, h.symm⟩
      simp [hne, mem_find?_fst_eq_some hnd.2 hr]

/-- Symmetric-difference augmentation `augmentBipMatching M path`: replaces `M` along an augmenting path
by matching every `e.1 ↦ some e.2` for `e ∈ path` (strictly increasing cardinality by `+1`). -/
def augmentBipMatching {L R : Nat} {G : BipGraph L R} (M : BipMatchingState G)
    (path : List (Fin L × Fin R)) (hpath : IsAugmentingPath G M path) :
    BipMatchingState G where
  val i := match path.find? (fun e => e.1 == i) with
    | some e => some e.2
    | none => M.1 i
  property := by
    obtain ⟨_, hadj, hndL, hndR, _, hlastR, hchain⟩ := hpath
    refine ⟨fun i j hij => ?_, fun i₁ i₂ j h1 h2 => ?_⟩
    · cases hf : path.find? (fun e => e.1 == i) with
      | none => simp only [hf] at hij; exact M.2.1 i j hij
      | some e =>
        simp only [hf, Option.some.injEq] at hij
        subst hij
        have he_fst : e.1 = i := by have hp := List.find?_some hf; exact beq_iff_eq.mp hp
        rw [← he_fst]
        exact hadj e (List.mem_of_find?_eq_some hf)
    · cases hf₁ : path.find? (fun e => e.1 == i₁) with
      | some e₁ =>
        have he₁ : e₁ ∈ path := List.mem_of_find?_eq_some hf₁
        have he₁_fst : e₁.1 = i₁ := by have hp := List.find?_some hf₁; exact beq_iff_eq.mp hp
        have he₁_snd : e₁.2 = j := by simpa [hf₁] using h1
        cases hf₂ : path.find? (fun e => e.1 == i₂) with
        | some e₂ =>
          have he₂ : e₂ ∈ path := List.mem_of_find?_eq_some hf₂
          have he₂_fst : e₂.1 = i₂ := by have hp := List.find?_some hf₂; exact beq_iff_eq.mp hp
          have he₂_snd : e₂.2 = j := by simpa [hf₂] using h2
          have heq := eq_of_mem_nodup_snd hndR he₁ he₂ (he₁_snd.trans he₂_snd.symm)
          exact he₁_fst.symm.trans ((congrArg Prod.fst heq).trans he₂_fst)
        | none =>
          simp only [hf₂] at h2
          obtain ⟨b, hb, hbi⟩ := isAugmentingPath_snd_cover hlastR hchain h2 he₁ he₁_snd
          have hsome := mem_find?_fst_eq_some hndL hb
          rw [hbi, hf₂] at hsome
          cases hsome
      | none =>
        simp only [hf₁] at h1
        cases hf₂ : path.find? (fun e => e.1 == i₂) with
        | some e₂ =>
          have he₂ : e₂ ∈ path := List.mem_of_find?_eq_some hf₂
          have he₂_snd : e₂.2 = j := by simpa [hf₂] using h2
          obtain ⟨b, hb, hbi⟩ := isAugmentingPath_snd_cover hlastR hchain h1 he₂ he₂_snd
          have hsome := mem_find?_fst_eq_some hndL hb
          rw [hbi, hf₁] at hsome
          cases hsome
        | none =>
          simp only [hf₂] at h2
          exact M.2.2 i₁ i₂ j h1 h2

/-- Augmenting a bipartite matching along any `IsAugmentingPath` strictly increases
cardinality by exact `+1`. -/
theorem augmentBipMatching_card {L R : Nat} {G : BipGraph L R} (M : BipMatchingState G)
    (path : List (Fin L × Fin R)) (hpath : IsAugmentingPath G M path) :
    matchingCard (augmentBipMatching M path hpath).1 = matchingCard M.1 + 1 := by
  have hne := hpath.1
  have hndL := hpath.2.2.1
  have hhead := hpath.2.2.2.2.1
  have hchain := hpath.2.2.2.2.2.2
  rcases List.exists_cons_of_ne_nil hne with ⟨e₀, rest, hc⟩
  have hm0 : M.1 e₀.1 = none := hhead e₀ (by simp [hc])
  have hndL' : ((e₀ :: rest).map Prod.fst).Nodup := hc ▸ hndL
  have hchain' : (e₀ :: rest).IsChain (fun a b => M.1 b.1 = some a.2) := hc ▸ hchain
  have htail_some : ∀ {a : Fin L × Fin R} {tl : List (Fin L × Fin R)},
      (a :: tl).IsChain (fun u v => M.1 v.1 = some u.2) →
      ∀ b ∈ tl, (M.1 b.1).isSome = true := by
    intro a tl hch b hb
    induction tl generalizing a with
    | nil => cases hb
    | cons x xs ih =>
      have hcx := List.isChain_cons_cons.mp hch
      rcases List.mem_cons.mp hb with rfl | hx
      · simp [hcx.1]
      · exact ih hcx.2 hx
  let S := Finset.univ.filter fun i : Fin L => (M.1 i).isSome
  have he₀_nS : e₀.1 ∉ S := fun hm => by
    have hs := (Finset.mem_filter.mp hm).2
    simp [hm0] at hs
  have hfilt : (Finset.univ.filter fun i : Fin L =>
      ((augmentBipMatching M path hpath).1 i).isSome) = insert e₀.1 S := by
    ext i
    simp only [S]
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, augmentBipMatching]
    by_cases hi : i = e₀.1
    · subst hi
      have hf := mem_find?_fst_eq_some hndL' (List.mem_cons_self : e₀ ∈ e₀ :: rest)
      rw [← hc] at hf
      simp [hf]
    · simp only [hi, false_or]
      cases hf : path.find? (fun e => e.1 == i) with
      | none => rfl
      | some b =>
        have hb_mem : b ∈ e₀ :: rest := hc ▸ List.mem_of_find?_eq_some hf
        have hb_fst : b.1 = i := by have hp := List.find?_some hf; exact beq_iff_eq.mp hp
        have hb_tl : b ∈ rest := by
          rcases List.mem_cons.mp hb_mem with rfl | hr
          · exact False.elim (hi hb_fst.symm)
          · exact hr
        have hs := htail_some hchain' b hb_tl
        rw [hb_fst] at hs
        simp [hs]
  unfold matchingCard
  rw [hfilt, Finset.card_insert_of_notMem he₀_nS]

/-- Fueled deterministic augmenting-path builder on `triBipGraph m` following `(i, i) ↦ M⁻¹(i)`. -/
def buildTriAugPathFuel {m : Nat} (M : BipMatchingState (triBipGraph m)) :
    Nat → Fin m → List (Fin m × Fin m)
  | 0, i => [(i, i)]
  | k + 1, i =>
    match (List.finRange m).find? (fun i' : Fin m => M.1 i' == some i) with
    | none => [(i, i)]
    | some i' => (i, i) :: buildTriAugPathFuel M k i'

/-- Structural correctness invariant for `buildTriAugPathFuel M k i`. -/
theorem buildTriAugPathFuel_spec {m : Nat} (M : BipMatchingState (triBipGraph m)) :
    ∀ (k : Nat) (i : Fin m),
      m ≤ i.1 + k + 1 →
      (M.1 i = none ∨ ∃ j : Fin m, M.1 i = some j ∧ j < i) →
      let p := buildTriAugPathFuel M k i
      p ≠ [] ∧
      p.head? = some (i, i) ∧
      (∀ e ∈ p, e.1 = e.2 ∧ i ≤ e.1) ∧
      (p.map Prod.fst).Nodup ∧
      (p.map Prod.snd).Nodup ∧
      (∀ e ∈ p.getLast?, ∀ i' : Fin m, M.1 i' ≠ some e.2) ∧
      p.IsChain (fun a b => M.1 b.1 = some a.2) ∧
      p.length ≤ k + 1
  | 0, i, hk, hi => by
    dsimp only [buildTriAugPathFuel]
    refine ⟨by simp, rfl, fun e he => ?_, by simp, by simp, fun e he i' hi' => ?_, by simp, by simp⟩
    · rcases List.mem_cons.mp he with rfl | hnil
      · exact ⟨rfl, le_rfl⟩
      · cases hnil
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at he
      subst he
      have hadj := M.2.1 i' i hi'
      have hle : i.1 ≤ i'.1 := by simpa [triBipGraph] using hadj
      have hne : i' ≠ i := by
        intro heq; subst heq
        rcases hi with h0 | ⟨j, hj, hji⟩
        · simp [h0] at hi'
        · rw [hj] at hi'; cases hi'; exact (lt_irrefl i') hji
      have hlt : i.1 < i'.1 := Nat.lt_of_le_of_ne hle (fun heq => hne (Fin.ext heq.symm))
      have hi'_lt := i'.isLt
      omega
  | k + 1, i, hk, hi => by
    dsimp only [buildTriAugPathFuel]
    cases hf : (List.finRange m).find? (fun i' : Fin m => M.1 i' == some i) with
    | none =>
      dsimp only
      refine ⟨by simp, by simp, ?_, by simp, by simp, ?_, by simp, by simp⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | hnil
        · exact ⟨rfl, le_rfl⟩
        · cases hnil
      · intro e he i' hi'
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at he
        subst he
        have hnone := List.find?_eq_none.mp hf i' (List.mem_finRange i')
        simp only [beq_iff_eq] at hnone
        exact hnone hi'
    | some i' =>
      dsimp only
      have hi'_eq : M.1 i' = some i := by
        simpa [beq_iff_eq] using List.find?_some hf
      have hlt : i < i' := by
        have hadj := M.2.1 i' i hi'_eq
        have hle : i.1 ≤ i'.1 := by simpa [triBipGraph] using hadj
        have hne : i' ≠ i := by
          intro heq; subst heq
          rcases hi with h0 | ⟨j, hj, hji⟩
          · simp [h0] at hi'_eq
          · rw [hj] at hi'_eq; cases hi'_eq; exact (lt_irrefl i') hji
        exact Fin.lt_def.mpr (Nat.lt_of_le_of_ne hle (fun heq => hne (Fin.ext heq.symm)))
      have hk' : m ≤ i'.1 + k + 1 := by
        have h1 : i.1 + 1 ≤ i'.1 := Fin.lt_def.mp hlt
        omega
      obtain ⟨hne_tl, hhead_tl, hall_tl, hndL_tl, hndR_tl, hlast_tl, hchain_tl, hlen_tl⟩ :=
        buildTriAugPathFuel_spec M k i' hk' (Or.inr ⟨i, hi'_eq, hlt⟩)
      refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact ⟨rfl, le_rfl⟩
        · obtain ⟨heq, hle'⟩ := hall_tl e hmem
          exact ⟨heq, le_trans (le_of_lt hlt) hle'⟩
      · simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, hndL_tl⟩
        rintro ⟨e, he, hef⟩
        have hge := (hall_tl e he).2
        rw [hef] at hge
        exact not_lt_of_ge hge hlt
      · simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, hndR_tl⟩
        rintro ⟨e, he, hes⟩
        obtain ⟨heq, hge⟩ := hall_tl e he
        rw [heq, hes] at hge
        exact not_lt_of_ge hge hlt
      · intro e he
        cases ht : buildTriAugPathFuel M k i' with
        | nil => exact False.elim (hne_tl ht)
        | cons b rest =>
          rw [ht] at he hlast_tl
          exact hlast_tl e (by simpa using he)
      · cases ht : buildTriAugPathFuel M k i' with
        | nil => exact False.elim (hne_tl ht)
        | cons b rest =>
          rw [ht] at hhead_tl hchain_tl
          have hb : b = (i', i') := Option.some.inj (by simpa using hhead_tl)
          rw [List.isChain_cons_cons]
          exact ⟨by rw [hb]; exact hi'_eq, hchain_tl⟩
      · simp only [List.length_cons]; omega

/-- **Edmonds Augmenting-Path Algorithm on `triBipGraph m` (`edmonds_triBipGraph_augmenting_path`):**
Unlike single-edge Metropolis proposals (`2^{Ω(m)}` bottleneck), every sub-maximum matching `M` on
`triBipGraph m` (`matchingCard M.1 < m`) admits an explicit augmenting path of length `≤ m`
whose augmentation reaches cardinality `matchingCard M.1 + 1`. -/
theorem edmonds_triBipGraph_augmenting_path {m : Nat} (M : BipMatchingState (triBipGraph m))
    (hlt : matchingCard M.1 < m) :
    ∃ path : List (Fin m × Fin m), ∃ hpath : IsAugmentingPath (triBipGraph m) M path,
      path.length ≤ m ∧
      matchingCard (augmentBipMatching M path hpath).1 = matchingCard M.1 + 1 := by
  have hm_pos : 0 < m := by omega
  let S := Finset.univ.filter fun i : Fin m => (M.1 i).isSome
  have hcomp_ne : (Finset.univ \ S).Nonempty := by
    by_contra hmt
    rw [Finset.not_nonempty_iff_eq_empty] at hmt
    have hsub : (Finset.univ : Finset (Fin m)) ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hmt
    have hcard_le := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hcard_le
    change m ≤ matchingCard M.1 at hcard_le
    omega
  obtain ⟨i₀, hi₀⟩ := hcomp_ne
  have hi₀_none : M.1 i₀ = none := by
    have hns := (Finset.mem_sdiff.mp hi₀).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_ne_none,
      ne_eq, not_not] at hns
    exact hns
  have hk : m ≤ i₀.1 + (m - 1) + 1 := by omega
  obtain ⟨hne, hhead, hall, hndL, hndR, hlastR, hchain, hlen⟩ :=
    buildTriAugPathFuel_spec M (m - 1) i₀ hk (Or.inl hi₀_none)
  let path := buildTriAugPathFuel M (m - 1) i₀
  have hpath : IsAugmentingPath (triBipGraph m) M path := by
    refine ⟨hne, fun e he => ?_, hndL, hndR, fun e he => ?_, hlastR, hchain⟩
    · have heq := (hall e he).1
      simp [triBipGraph, heq]
    · have he' : e = (i₀, i₀) := Option.some.inj (by simpa [path, hhead] using he.symm)
      rw [he']; exact hi₀_none
  refine ⟨path, hpath, by simpa [path] using Nat.le_trans hlen (by omega),
    augmentBipMatching_card M path hpath⟩

end SasakiHajekMatching

/-! ## Section 2: Jerrum (1992) Planted-Clique Gateway Metropolis Bottleneck -/

section JerrumPlantedClique

/-- State space of vertex-subset cliques `S : Finset (Fin n)` in `G : SimpleGraphSpec n`. -/
abbrev CliqueState {n : Nat} (G : SimpleGraphSpec n) :=
  { S : Finset (Fin n) // IsClique G S }

/-- Empty clique `∅` in any `G : SimpleGraphSpec n`. -/
def emptyClique {n : Nat} (G : SimpleGraphSpec n) : CliqueState G where
  val := ∅
  property := fun _ hu => False.elim (Finset.notMem_empty _ hu)

/-- Nonempty witness for `CliqueState G`. -/
instance instNonemptyCliqueState {n : Nat} (G : SimpleGraphSpec n) :
    Nonempty (CliqueState G) :=
  ⟨emptyClique G⟩

/-- Single-vertex flip proposal target for clique Metropolis chains. -/
def cliqueFlipTarget {n : Nat} {G : SimpleGraphSpec n} (S : CliqueState G) (v : Fin n) :
    CliqueState G :=
  if hv : v ∈ S.1 then
    ⟨S.1.erase v, fun u hu w hw hne =>
      S.2 u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw) hne⟩
  else if hadd : ∀ u ∈ S.1, G.adj u v = true then
    ⟨insert v S.1, fun u hu w hw hne => by
      rcases Finset.mem_insert.mp hu with rfl | huS <;>
        rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact False.elim (hne rfl)
      · rw [G.symm]; exact hadd w hwS
      · exact hadd u huS
      · exact S.2 u huS w hwS hne⟩
  else S

/-- Single-vertex clique flips preserve cardinality delta `±1` when moving. -/
theorem cliqueFlipTarget_card_ne {n : Nat} {G : SimpleGraphSpec n} {S : CliqueState G}
    {v : Fin n} (hne : cliqueFlipTarget S v ≠ S) :
    (v ∈ S.1 ∧ (cliqueFlipTarget S v).1.card + 1 = S.1.card) ∨
    (v ∉ S.1 ∧ (cliqueFlipTarget S v).1.card = S.1.card + 1) := by
  by_cases hv : v ∈ S.1
  · refine Or.inl ⟨hv, ?_⟩
    simp only [cliqueFlipTarget, hv, ↓reduceDIte]
    exact Finset.card_erase_add_one hv
  · by_cases hadd : ∀ u ∈ S.1, G.adj u v = true
    · refine Or.inr ⟨hv, ?_⟩
      simp only [cliqueFlipTarget, eq_false hv, eq_true hadd, ↓reduceDIte]
      exact Finset.card_insert_of_notMem hv
    · exfalso; apply hne
      simp only [cliqueFlipTarget, eq_false hv, eq_false hadd, ↓reduceDIte]
      try rfl

/-- Off-diagonal reversibility of `cliqueFlipTarget` (`S₁ ≠ S₂`). -/
theorem cliqueFlipTarget_symm {n : Nat} {G : SimpleGraphSpec n}
    {S₁ S₂ : CliqueState G} (hne : S₁ ≠ S₂) (v : Fin n) :
    cliqueFlipTarget S₁ v = S₂ ↔ cliqueFlipTarget S₂ v = S₁ := by
  suffices h : ∀ A B : CliqueState G, A ≠ B →
      cliqueFlipTarget A v = B → cliqueFlipTarget B v = A from
    ⟨h S₁ S₂ hne, h S₂ S₁ hne.symm⟩
  intro A B hAB hfl
  unfold cliqueFlipTarget at hfl
  by_cases hv : v ∈ A.1
  · simp only [eq_true hv, ↓reduceDIte] at hfl
    have hB_eq : B.1 = A.1.erase v := congrArg Subtype.val hfl.symm
    have hvB : v ∉ B.1 := by rw [hB_eq]; exact Finset.notMem_erase v A.1
    have hadd : ∀ u ∈ B.1, G.adj u v = true := fun u hu => by
      have hu' : u ∈ A.1.erase v := hB_eq ▸ hu
      exact A.2 u (Finset.mem_of_mem_erase hu') v hv (Finset.ne_of_mem_erase hu')
    simp only [cliqueFlipTarget, eq_false hvB, eq_true hadd, ↓reduceDIte]
    apply Subtype.ext; dsimp only; rw [hB_eq]
    ext x; simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases hx : x = v <;> simp [hx, hv]
  · simp only [eq_false hv, ↓reduceDIte] at hfl
    by_cases hadd : ∀ u ∈ A.1, G.adj u v = true
    · simp only [eq_true hadd, ↓reduceDIte] at hfl
      have hB_eq : B.1 = insert v A.1 := congrArg Subtype.val hfl.symm
      have hvB : v ∈ B.1 := by rw [hB_eq]; exact Finset.mem_insert_self v A.1
      simp only [cliqueFlipTarget, eq_true hvB, ↓reduceDIte]
      apply Subtype.ext; dsimp only; rw [hB_eq]
      ext x; simp only [Finset.mem_erase, Finset.mem_insert]
      by_cases hx : x = v <;> simp [hx, hv]
    · simp only [eq_false hadd, ↓reduceDIte] at hfl
      exact False.elim (hAB hfl)

/-- Symmetric single-vertex flip proposal kernel over `CliqueState G`. -/
def cliqueProposalKernel {n : Nat} (G : SimpleGraphSpec n) (hn : 0 < n) (S : CliqueState G) :
    RatDist (CliqueState G) where
  p S' := ((Finset.univ.filter fun v : Fin n => cliqueFlipTarget S v = S').card : ℚ) / (n : ℚ)
  nonneg _ := by positivity
  sum_one := by
    have hden : (n : ℚ) ≠ 0 := by positivity
    rw [← Finset.sum_div, div_eq_one_iff_eq hden]
    have hsum := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (CliqueState G)))
      (g := fun v => cliqueFlipTarget S v)
    have hfilt : (Finset.univ.filter fun v : Fin n =>
        cliqueFlipTarget S v ∈ (Finset.univ : Finset (CliqueState G))) = Finset.univ := by
      ext v; simp
    rw [hfilt, Finset.card_univ, Fintype.card_fin] at hsum
    exact_mod_cast hsum

/-- Symmetry of `cliqueProposalKernel`. -/
theorem cliqueProposalKernel_symm {n : Nat} (G : SimpleGraphSpec n) (hn : 0 < n)
    (S₁ S₂ : CliqueState G) :
    (cliqueProposalKernel G hn S₁).p S₂ = (cliqueProposalKernel G hn S₂).p S₁ := by
  by_cases h : S₁ = S₂
  · subst h; rfl
  · have hset : (Finset.univ.filter fun v : Fin n => cliqueFlipTarget S₁ v = S₂) =
        (Finset.univ.filter fun v : Fin n => cliqueFlipTarget S₂ v = S₁) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact cliqueFlipTarget_symm h v
    simp only [cliqueProposalKernel, hset]

/-- Clique partition function `Z_G(λ) = ∑_S λ^{|S|}`. -/
def cliquePartitionFn {n : Nat} (G : SimpleGraphSpec n) (lam : ℚ) : ℚ :=
  ∑ S : CliqueState G, lam ^ S.1.card

/-- Strict positivity of `cliquePartitionFn G lam` for `0 < lam`. -/
theorem cliquePartitionFn_pos {n : Nat} (G : SimpleGraphSpec n) {lam : ℚ} (hlam : 0 < lam) :
    0 < cliquePartitionFn G lam := by
  let S₀ := emptyClique G
  have h0 : 0 < lam ^ S₀.1.card := pow_pos hlam _
  exact lt_of_lt_of_le h0
    (Finset.single_le_sum (fun S _ => pow_nonneg hlam.le _) (Finset.mem_univ S₀))

/-- Clique Gibbs distribution `π_λ(S) = λ^{|S|} / Z_G(λ)`. -/
def cliqueGibbs {n : Nat} (G : SimpleGraphSpec n) {lam : ℚ} (hlam : 0 < lam) :
    RatDist (CliqueState G) where
  p S := lam ^ S.1.card / cliquePartitionFn G lam
  nonneg S := div_nonneg (pow_nonneg hlam.le _) (cliquePartitionFn_pos G hlam).le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (cliquePartitionFn_pos G hlam))

/-- Single-vertex flip Metropolis kernel on cliques at fugacity `lam > 0`. -/
def cliqueMetropolisKernel {n : Nat} (G : SimpleGraphSpec n) (hn : 0 < n)
    {lam : ℚ} (hlam : 0 < lam) (S : CliqueState G) : RatDist (CliqueState G) where
  p S' := if S' = S then
      1 - ∑ T ∈ Finset.univ.erase S,
        (cliqueProposalKernel G hn S).p T * min 1 (lam ^ T.1.card / lam ^ S.1.card)
    else
      (cliqueProposalKernel G hn S).p S' * min 1 (lam ^ S'.1.card / lam ^ S.1.card)
  nonneg S' := by
    let Q := cliqueProposalKernel G hn
    by_cases hS' : S' = S
    · simp only [hS', ↓reduceIte]
      have hle1 : ∑ T ∈ Finset.univ.erase S,
          (Q S).p T * min 1 (lam ^ T.1.card / lam ^ S.1.card) ≤
          ∑ T ∈ Finset.univ.erase S, (Q S).p T :=
        Finset.sum_le_sum fun T _ =>
          mul_le_of_le_one_right ((Q S).nonneg T) (min_le_left _ _)
      have hle2 : ∑ T ∈ Finset.univ.erase S, (Q S).p T ≤ ∑ T, (Q S).p T :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => (Q S).nonneg _)
      linarith [(Q S).sum_one]
    · simp only [hS', ↓reduceIte]
      exact mul_nonneg ((Q S).nonneg S')
        (le_min (by norm_num) (div_nonneg (pow_nonneg hlam.le _) (pow_nonneg hlam.le _)))
  sum_one := by
    let Q := cliqueProposalKernel G hn
    have hu : (Finset.univ : Finset (CliqueState G)) = insert S (Finset.univ.erase S) := by
      ext T; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase]; tauto
    nth_rw 1 [hu]
    rw [Finset.sum_insert (Finset.notMem_erase S _)]
    simp only [↓reduceIte]
    have hsub : ∑ S' ∈ Finset.univ.erase S,
        (if S' = S then
          1 - ∑ T ∈ Finset.univ.erase S,
            (Q S).p T * min 1 (lam ^ T.1.card / lam ^ S.1.card)
         else
          (Q S).p S' * min 1 (lam ^ S'.1.card / lam ^ S.1.card)) =
        ∑ S' ∈ Finset.univ.erase S,
          (Q S).p S' * min 1 (lam ^ S'.1.card / lam ^ S.1.card) :=
      Finset.sum_congr rfl fun S' hS' => by simp [(Finset.mem_erase.mp hS').1]
    rw [hsub]; ring

/-- Exact detailed balance of `cliqueMetropolisKernel` wrt `cliqueGibbs`. -/
theorem cliqueMetropolisKernel_reversible {n : Nat} (G : SimpleGraphSpec n)
    (hn : 0 < n) {lam : ℚ} (hlam : 0 < lam) :
    IsReversible (cliqueMetropolisKernel G hn hlam) (cliqueGibbs G hlam) := by
  intro S₁ S₂
  by_cases h : S₁ = S₂
  · subst h; rfl
  · have h' : S₂ ≠ S₁ := Ne.symm h
    simp only [cliqueGibbs, cliqueMetropolisKernel, h, h', ↓reduceIte]
    have hQ := cliqueProposalKernel_symm G hn S₁ S₂
    have hw₁ : 0 < lam ^ S₁.1.card := pow_pos hlam _
    have hw₂ : 0 < lam ^ S₂.1.card := pow_pos hlam _
    have hmin : lam ^ S₁.1.card * min 1 (lam ^ S₂.1.card / lam ^ S₁.1.card) =
        lam ^ S₂.1.card * min 1 (lam ^ S₁.1.card / lam ^ S₂.1.card) := by
      rw [mul_min_of_nonneg _ _ hw₁.le, mul_min_of_nonneg _ _ hw₂.le, mul_one, mul_one,
        mul_div_cancel₀ _ (ne_of_gt hw₁), mul_div_cancel₀ _ (ne_of_gt hw₂), min_comm]
    have hl : (lam ^ S₁.1.card / cliquePartitionFn G lam) *
        ((cliqueProposalKernel G hn S₁).p S₂ * min 1 (lam ^ S₂.1.card / lam ^ S₁.1.card)) =
        ((cliqueProposalKernel G hn S₁).p S₂ / cliquePartitionFn G lam) *
          (lam ^ S₁.1.card * min 1 (lam ^ S₂.1.card / lam ^ S₁.1.card)) := by ring
    have hr : (lam ^ S₂.1.card / cliquePartitionFn G lam) *
        ((cliqueProposalKernel G hn S₂).p S₁ * min 1 (lam ^ S₁.1.card / lam ^ S₂.1.card)) =
        ((cliqueProposalKernel G hn S₁).p S₂ / cliquePartitionFn G lam) *
          (lam ^ S₂.1.card * min 1 (lam ^ S₁.1.card / lam ^ S₂.1.card)) := by rw [hQ]; ring
    rw [hl, hr, hmin]

/-- **Abstract `Z_λ`-Free Gateway Cheeger Bottleneck (`jerrum_gateway_cheeger_bottleneck`):**
For any cut `A : Finset (CliqueState G)` whose positive-flux exits to `Aᶜ` all pass through
`gateway ⊆ A` with per-gateway total flow `≤ gatewayRate`,
`cutFlow ≤ gateway.card · gatewayRate` and (when `0 < π(A) ≤ 1 / 2`)
`SpectralGap ≤ 2 · (gateway.card · gatewayRate / π(A))`. -/
theorem jerrum_gateway_cheeger_bottleneck {n : Nat} (G : SimpleGraphSpec n)
    (hn : 0 < n) {lam : ℚ} (hlam : 0 < lam)
    (A gateway : Finset (CliqueState G)) {gatewayRate : ℚ} (_hgr_nn : 0 ≤ gatewayRate)
    (hgate : ∀ S ∈ A, ∀ S' ∉ A,
      0 < (cliqueGibbs G hlam).p S * (cliqueMetropolisKernel G hn hlam S).p S' → S ∈ gateway)
    (hexit : ∀ S ∈ gateway,
      ∑ S' ∈ Finset.univ \ A,
        (cliqueGibbs G hlam).p S * (cliqueMetropolisKernel G hn hlam S).p S' ≤ gatewayRate) :
    let K := cliqueMetropolisKernel G hn hlam
    let π := cliqueGibbs G hlam
    let Abool : CliqueState G → Bool := fun S => decide (S ∈ A)
    cutFlow K π Abool ≤ (gateway.card : ℚ) * gatewayRate ∧
    (0 < probEvent π Abool → probEvent π Abool ≤ 1 / 2 →
      ∀ γ : ℚ, SpectralGap K π γ →
        γ ≤ 2 * (((gateway.card : ℚ) * gatewayRate) / probEvent π Abool)) := by
  intro K π Abool
  have hcut : cutFlow K π Abool ≤ (gateway.card : ℚ) * gatewayRate := by
    unfold cutFlow
    have hzero : ∀ S : CliqueState G, S ∉ gateway →
        (∑ S' : CliqueState G,
          if Abool S = true ∧ Abool S' = false then π.p S * (K S).p S' else 0) = 0 := fun S hSg =>
      Finset.sum_eq_zero fun S' _ => by
        by_cases hcond : Abool S = true ∧ Abool S' = false
        · have hSA : S ∈ A := by simpa [Abool] using hcond.1
          have hS'A : S' ∉ A := by simpa [Abool] using hcond.2
          have hnn : 0 ≤ π.p S * (K S).p S' := mul_nonneg (π.nonneg S) ((K S).nonneg S')
          rcases eq_or_lt_of_le hnn with heq | hpos
          · simp [hcond, ← heq]
          · exact False.elim (hSg (hgate S hSA S' hS'A hpos))
        · simp [hcond]
    have hsplit : ∑ S : CliqueState G,
        (∑ S' : CliqueState G,
          if Abool S = true ∧ Abool S' = false then π.p S * (K S).p S' else 0) =
        ∑ S ∈ gateway, ∑ S' : CliqueState G,
          if Abool S = true ∧ Abool S' = false then π.p S * (K S).p S' else 0 := by
      have hu : (Finset.univ : Finset (CliqueState G)) = gateway ∪ (Finset.univ \ gateway) := by
        ext z; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff]; tauto
      nth_rw 1 [hu]
      rw [Finset.sum_union disjoint_sdiff_self_right]
      have hz : ∑ S ∈ Finset.univ \ gateway,
          (∑ S' : CliqueState G,
            if Abool S = true ∧ Abool S' = false then π.p S * (K S).p S' else 0) = 0 :=
        Finset.sum_eq_zero fun S hS => hzero S (Finset.mem_sdiff.mp hS).2
      rw [hz, add_zero]
    rw [hsplit]
    have hinner : ∀ S ∈ gateway,
        (∑ S' : CliqueState G,
          if Abool S = true ∧ Abool S' = false then π.p S * (K S).p S' else 0) ≤ gatewayRate :=
      fun S hS => by
        have h1 : ∀ S' : CliqueState G,
            (if Abool S = true ∧ Abool S' = false then π.p S * (K S).p S' else 0) ≤
            if S' ∈ Finset.univ \ A then π.p S * (K S).p S' else 0 := fun S' => by
          by_cases hc : Abool S = true ∧ Abool S' = false
          · have hS' : S' ∈ Finset.univ \ A :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ S', by simpa [Abool] using hc.2⟩
            simp [hc, hS']
          · simp only [hc, ↓reduceIte]
            split_ifs
            · exact mul_nonneg (π.nonneg S) ((K S).nonneg S')
            · exact le_rfl
        calc
          _ ≤ ∑ S' : CliqueState G,
                if S' ∈ Finset.univ \ A then π.p S * (K S).p S' else 0 :=
              Finset.sum_le_sum fun S' _ => h1 S'
          _ = ∑ S' ∈ Finset.univ \ A, π.p S * (K S).p S' := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ ≤ gatewayRate := hexit S hS
    calc
      _ ≤ ∑ _S ∈ gateway, gatewayRate := Finset.sum_le_sum hinner
      _ = (gateway.card : ℚ) * gatewayRate := by rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨hcut, fun hpos hhalf γ hgap => ?_⟩
  have hrev := cliqueMetropolisKernel_reversible G hn hlam
  have hcheeg := spectralGap_le_two_mul_conductance hrev hgap hpos hhalf
  have hcond_le : conductance K π Abool ≤ ((gateway.card : ℚ) * gatewayRate) / probEvent π Abool := by
    unfold conductance
    simp only [ne_of_gt hpos, ↓reduceIte]
    exact div_le_div_of_nonneg_right hcut hpos.le
  linarith

/-- Explicit deterministic Jerrum (1992) planted-clique trap adjacency on `N = a · 2^a + 2a`
vertices: disjoint union of the `a`-partite Turán graph `K_{2^a,...,2^a}` (`u < a · 2^a`) and a
planted `2a`-clique (`a · 2^a ≤ u`). -/
def jerrumTrapAdj (a : Nat) (u v : Fin (a * 2 ^ a + 2 * a)) : Bool :=
  if u = v then false
  else if u.1 < a * 2 ^ a ∧ v.1 < a * 2 ^ a then decide (u.1 / 2 ^ a ≠ v.1 / 2 ^ a)
  else if a * 2 ^ a ≤ u.1 ∧ a * 2 ^ a ≤ v.1 then true
  else false

/-- Explicit `SimpleGraphSpec` for the Jerrum (1992) planted-clique trap graph `jerrumTrapGraph a`. -/
def jerrumTrapGraph (a : Nat) : SimpleGraphSpec (a * 2 ^ a + 2 * a) where
  adj := jerrumTrapAdj a
  symm u v := by
    unfold jerrumTrapAdj
    by_cases heq : u = v
    · subst heq; simp
    · have heq' : v ≠ u := Ne.symm heq
      simp only [heq, heq', ↓reduceIte]
      by_cases hu1 : u.1 < a * 2 ^ a <;> by_cases hv1 : v.1 < a * 2 ^ a
      · simp [hu1, hv1, ne_comm]
      · have : ¬(a * 2 ^ a ≤ u.1) := by omega
        simp [hu1, hv1, this]
      · have : ¬(a * 2 ^ a ≤ v.1) := by omega
        simp [hu1, hv1, this]
      · have hu2 : a * 2 ^ a ≤ u.1 := by omega
        have hv2 : a * 2 ^ a ≤ v.1 := by omega
        simp [hu1, hv1, hu2, hv2]
  irrefl u := by simp [jerrumTrapAdj]

/-- Vertex set of the unique planted `2a`-clique in `jerrumTrapGraph a`. -/
def jerrumPlantedSet (a : Nat) : Finset (Fin (a * 2 ^ a + 2 * a)) :=
  Finset.univ.filter fun v => a * 2 ^ a ≤ v.1

/-- `jerrumPlantedSet a` has exact cardinality `2 * a` and is a valid clique in `jerrumTrapGraph a`. -/
theorem jerrumPlantedSet_spec (a : Nat) :
    (jerrumPlantedSet a).card = 2 * a ∧ IsClique (jerrumTrapGraph a) (jerrumPlantedSet a) := by
  let f : Fin (2 * a) → Fin (a * 2 ^ a + 2 * a) := fun k => ⟨a * 2 ^ a + k.1, by omega⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ h => by
    have hv := congrArg Fin.val h; exact Fin.ext (by dsimp [f] at hv; omega)
  have heq : jerrumPlantedSet a = Finset.univ.image f := by
    ext v; simp only [jerrumPlantedSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · intro hv
      refine ⟨⟨v.1 - a * 2 ^ a, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
    · rintro ⟨k, rfl⟩; simp [f]
  have hcard : (jerrumPlantedSet a).card = 2 * a := by
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  refine ⟨hcard, fun u hu v hv hne => ?_⟩
  have hu' : a * 2 ^ a ≤ u.1 := (Finset.mem_filter.mp hu).2
  have hv' : a * 2 ^ a ≤ v.1 := (Finset.mem_filter.mp hv).2
  have hun : ¬(u.1 < a * 2 ^ a) := by omega
  simp [jerrumTrapGraph, jerrumTrapAdj, hne, hun, hu', hv']

/-- Packaged planted `2a`-clique state in `CliqueState (jerrumTrapGraph a)`. -/
def jerrumPlantedState (a : Nat) : CliqueState (jerrumTrapGraph a) :=
  ⟨jerrumPlantedSet a, (jerrumPlantedSet_spec a).2⟩

/-- Exact clique number `ω(jerrumTrapGraph a) = 2 * a` witness (`HasClique (2 * a)` and
`¬ HasClique (2 * a + 1)`). -/
theorem jerrumTrapGraph_clique_bounds (a : Nat) :
    HasClique (jerrumTrapGraph a) (2 * a) ∧ ¬ HasClique (jerrumTrapGraph a) (2 * a + 1) := by
  refine ⟨⟨jerrumPlantedSet a, (jerrumPlantedSet_spec a).1, (jerrumPlantedSet_spec a).2⟩, ?_⟩
  rintro ⟨S, hcard, hcl⟩
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := hSne
  by_cases htu : u.1 < a * 2 ^ a
  · have hall : ∀ v ∈ S, v.1 < a * 2 ^ a := fun v hv => by
      by_cases huv : u = v
      · subst huv; exact htu
      · have hadj := hcl u hu v hv huv
        by_cases hv_lt : v.1 < a * 2 ^ a
        · exact hv_lt
        · exfalso
          have hun : ¬(a * 2 ^ a ≤ u.1) := by omega
          simp [jerrumTrapGraph, jerrumTrapAdj, huv, htu, hv_lt, hun] at hadj
    let block : Fin (a * 2 ^ a + 2 * a) → Fin a := fun v =>
      if hv : v.1 < a * 2 ^ a then ⟨v.1 / 2 ^ a, Nat.div_lt_of_lt_mul (Nat.mul_comm a (2 ^ a) ▸ hv)⟩
      else ⟨0, Nat.pos_of_ne_zero (by intro ha; simp [ha] at htu)⟩
    have hinj : Set.InjOn block S := fun v₁ hv₁ v₂ hv₂ heq => by
      by_contra hne
      have hadj := hcl v₁ hv₁ v₂ hv₂ hne
      have h1 := hall v₁ hv₁
      have h2 := hall v₂ hv₂
      simp only [jerrumTrapGraph, jerrumTrapAdj, hne, ↓reduceIte, h1, h2, and_self,
        decide_eq_true_eq] at hadj
      have hval := congrArg Fin.val heq
      simp only [block, h1, h2, ↓reduceDIte] at hval
      exact hadj hval
    have hle := Finset.card_le_card_of_injOn block (fun _ _ => Finset.mem_univ _) hinj
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  · have hu_pl : a * 2 ^ a ≤ u.1 := by omega
    have hsub : S ⊆ jerrumPlantedSet a := fun v hv => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      by_cases huv : u = v
      · subst huv; exact hu_pl
      · have hadj := hcl u hu v hv huv
        by_cases hv_pl : a * 2 ^ a ≤ v.1
        · exact hv_pl
        · exfalso
          have hun : ¬(u.1 < a * 2 ^ a ∧ v.1 < a * 2 ^ a) := fun h => htu h.1
          simp [jerrumTrapGraph, jerrumTrapAdj, huv, hun, hv_pl] at hadj
    have hle := Finset.card_le_card hsub
    rw [(jerrumPlantedSet_spec a).1] at hle
    omega

/-- Embed a choice vector `g : Fin a → Fin (2 ^ a)` into an `a`-clique inside the Turán side
`< a * 2 ^ a` of `jerrumTrapGraph a`. -/
def turanChoiceClique (a : Nat) (g : Fin a → Fin (2 ^ a)) : CliqueState (jerrumTrapGraph a) where
  val := (Finset.univ : Finset (Fin a)).image fun b : Fin a =>
    ⟨b.1 * 2 ^ a + (g b).1, by
      have h2p : 0 < 2 ^ a := Nat.two_pow_pos a
      have h1 : b.1 * 2 ^ a + (g b).1 < b.1 * 2 ^ a + 2 ^ a := Nat.add_lt_add_left (g b).2 _
      have h2 : b.1 * 2 ^ a + 2 ^ a = (b.1 + 1) * 2 ^ a := by ring
      have h3 : (b.1 + 1) * 2 ^ a ≤ a * 2 ^ a := Nat.mul_le_mul_right _ b.2
      omega⟩
  property := by
    intro u hu v hv hne
    obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b₂, _, rfl⟩ := Finset.mem_image.mp hv
    have h2p : 0 < 2 ^ a := Nat.two_pow_pos a
    have hb₁2 : b₁ ≠ b₂ := fun h => hne (by subst h; rfl)
    have hdiv₁ : (b₁.1 * 2 ^ a + (g b₁).1) / 2 ^ a = b₁.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ h2p, Nat.div_eq_of_lt (g b₁).2, Nat.zero_add]
    have hdiv₂ : (b₂.1 * 2 ^ a + (g b₂).1) / 2 ^ a = b₂.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ h2p, Nat.div_eq_of_lt (g b₂).2, Nat.zero_add]
    have hlt₁ : b₁.1 * 2 ^ a + (g b₁).1 < a * 2 ^ a := by
      have h1 : b₁.1 * 2 ^ a + (g b₁).1 < (b₁.1 + 1) * 2 ^ a := by
        have := (g b₁).2; nlinarith
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ b₁.2)
    have hlt₂ : b₂.1 * 2 ^ a + (g b₂).1 < a * 2 ^ a := by
      have h1 : b₂.1 * 2 ^ a + (g b₂).1 < (b₂.1 + 1) * 2 ^ a := by
        have := (g b₂).2; nlinarith
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ b₂.2)
    simp only [jerrumTrapGraph, jerrumTrapAdj, hne, ↓reduceIte, hlt₁, hlt₂, and_self,
      decide_eq_true_eq, hdiv₁, hdiv₂]
    exact Fin.val_ne_of_ne hb₁2

/-- Distinct Turán choice vectors yield distinct `a`-cliques in `CliqueState (jerrumTrapGraph a)`
lying strictly inside the Turán half `< a * 2 ^ a`. -/
theorem turanChoiceClique_spec {a : Nat} (ha : 0 < a) (g : Fin a → Fin (2 ^ a)) :
    (turanChoiceClique a g).1.Nonempty ∧
    (turanChoiceClique a g).1.card = a ∧
    (∀ v ∈ (turanChoiceClique a g).1, v.1 < a * 2 ^ a) ∧
    Function.Injective (turanChoiceClique a) := by
  have h2p : 0 < 2 ^ a := Nat.two_pow_pos a
  let emb : (Fin a → Fin (2 ^ a)) → Fin a → Fin (a * 2 ^ a + 2 * a) := fun g' b =>
    ⟨b.1 * 2 ^ a + (g' b).1, by
      have := (g' b).2
      have hle : (b.1 + 1) * 2 ^ a ≤ a * 2 ^ a := Nat.mul_le_mul_right _ b.2
      nlinarith⟩
  have hemb_div : ∀ g' b, (emb g' b).1 / 2 ^ a = b.1 := fun g' b => by
    dsimp [emb]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ h2p, Nat.div_eq_of_lt (g' b).2,
      Nat.zero_add]
  have hemb_inj : ∀ g', Function.Injective (emb g') := fun g' b₁ b₂ h => by
    have hv := congrArg (fun v : Fin (a * 2 ^ a + 2 * a) => v.1 / 2 ^ a) h
    rw [hemb_div g' b₁, hemb_div g' b₂] at hv
    exact Fin.ext hv
  have hcard : (turanChoiceClique a g).1.card = a := by
    change ((Finset.univ : Finset (Fin a)).image (emb g)).card = a
    rw [Finset.card_image_of_injective _ (hemb_inj g), Finset.card_univ, Fintype.card_fin]
  have hne : (turanChoiceClique a g).1.Nonempty := Finset.card_pos.mp (by omega)
  have hlt : ∀ v ∈ (turanChoiceClique a g).1, v.1 < a * 2 ^ a := fun v hv => by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
    have h1 := (g b).2
    have h2 : (b.1 + 1) * 2 ^ a ≤ a * 2 ^ a := Nat.mul_le_mul_right _ b.2
    nlinarith
  have hinj : Function.Injective (turanChoiceClique a) := fun g₁ g₂ heq => by
    funext b
    have hval := congrArg Subtype.val heq
    have hmem : emb g₁ b ∈ (turanChoiceClique a g₂).1 := by
      rw [← hval]; exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
    obtain ⟨b', _, hb'⟩ := Finset.mem_image.mp hmem
    have hdiv := congrArg (fun v : Fin (a * 2 ^ a + 2 * a) => v.1 / 2 ^ a) hb'
    rw [hemb_div g₂ b', hemb_div g₁ b] at hdiv
    have hb_eq : b' = b := Fin.ext hdiv
    subst hb_eq
    have hval' := congrArg Fin.val hb'
    dsimp [emb] at hval'
    exact Fin.ext (by omega)
  exact ⟨hne, hcard, hlt, hinj⟩

/-- **Jerrum (1992) Planted-Clique Metropolis Bottleneck (`jerrum_planted_clique_metropolis_bottleneck`):**
On `jerrumTrapGraph a` (`a ≥ 4`, `N = a · 2^a + 2a` vertices, unique planted clique of size `2a`),
across **every** fugacity `lam : ℚ` with `0 < lam`, `cliqueMetropolisKernel` fails at
superpolynomial scale `2^{a²/2} = N^{Ω(log N)}`:
- Either `probEvent π_λ {jerrumPlantedState a} < 1 / 2` (and `≤ 1 / 2^{a²/2}` whenever
  `lam ≤ (1 / 2 : ℚ) ^ (a / 2)`), OR
- `∀ γ, SpectralGap K_λ π_λ γ → γ ≤ 2 / ((2 ^ (a * a / 2) : Nat) : ℚ)`. -/
theorem jerrum_planted_clique_metropolis_bottleneck {a : Nat} (ha : 4 ≤ a)
    {lam : ℚ} (hlam : 0 < lam) :
    let hn_pos : 0 < a * 2 ^ a + 2 * a := by have := Nat.two_pow_pos a; nlinarith
    let K := cliqueMetropolisKernel (jerrumTrapGraph a) hn_pos hlam
    let π := cliqueGibbs (jerrumTrapGraph a) hlam
    let N_exp : Nat := 2 ^ (a * a / 2)
    (lam ≤ (1 / 2 : ℚ) ^ (a / 2) →
      probEvent π (fun S => decide (S = jerrumPlantedState a)) ≤ 1 / (N_exp : ℚ)) ∧
    (probEvent π (fun S => decide (S = jerrumPlantedState a)) < 1 / 2 ∨
      ∀ γ : ℚ, SpectralGap K π γ → γ ≤ 2 / (N_exp : ℚ)) := by
  intro hn_pos K π N_exp
  have ha_pos : 0 < a := by omega
  let N : Nat := a * 2 ^ a + 2 * a
  let A : Finset (CliqueState (jerrumTrapGraph a)) :=
    Finset.univ.filter fun S => S.1.Nonempty ∧ ∀ v ∈ S.1, v.1 < a * 2 ^ a
  let A_a : Finset (CliqueState (jerrumTrapGraph a)) :=
    (Finset.univ : Finset (Fin a → Fin (2 ^ a))).image (turanChoiceClique a)
  have hAa_sub : A_a ⊆ A := by
    intro S hS
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hne, _, hlt, _⟩ := turanChoiceClique_spec ha_pos g
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hlt⟩
  have hAa_card : A_a.card = 2 ^ (a * a) := by
    have hinj := (turanChoiceClique_spec ha_pos (fun _ => ⟨0, Nat.two_pow_pos a⟩)).2.2.2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_pi]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Nat.pow_mul]
  have hA_mass_lb : ((2 ^ (a * a) : Nat) : ℚ) * lam ^ a ≤ ∑ S ∈ A, lam ^ S.1.card := by
    have hsub : ∑ S ∈ A_a, lam ^ S.1.card ≤ ∑ S ∈ A, lam ^ S.1.card :=
      Finset.sum_le_sum_of_subset_of_nonneg hAa_sub (fun _ _ _ => pow_nonneg hlam.le _)
    have heq : ∑ S ∈ A_a, lam ^ S.1.card = ((2 ^ (a * a) : Nat) : ℚ) * lam ^ a := by
      have hterm : ∀ S ∈ A_a, lam ^ S.1.card = lam ^ a := fun S hS => by
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hS
        rw [(turanChoiceClique_spec ha_pos g).2.1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hAa_card, nsmul_eq_mul]
    linarith
  have hZpos : 0 < cliquePartitionFn (jerrumTrapGraph a) lam := cliquePartitionFn_pos _ hlam
  have hZ_lb : ((2 ^ (a * a) : Nat) : ℚ) * lam ^ a ≤ cliquePartitionFn (jerrumTrapGraph a) lam := by
    unfold cliquePartitionFn
    exact le_trans hA_mass_lb (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun _ _ _ => pow_nonneg hlam.le _))
  have hprob_pl : probEvent π (fun S => decide (S = jerrumPlantedState a)) =
      lam ^ (2 * a) / cliquePartitionFn (jerrumTrapGraph a) lam := by
    unfold probEvent π cliqueGibbs
    have : ∀ S : CliqueState (jerrumTrapGraph a),
        (if decide (S = jerrumPlantedState a) = true then
          lam ^ S.1.card / cliquePartitionFn (jerrumTrapGraph a) lam else 0) =
        if S = jerrumPlantedState a then
          lam ^ (2 * a) / cliquePartitionFn (jerrumTrapGraph a) lam else 0 := fun S => by
      by_cases hS : S = jerrumPlantedState a
      · subst hS; simp [jerrumPlantedState, (jerrumPlantedSet_spec a).1]
      · simp [hS]
    simp_rw [this]; simp
  have hpl_nA : jerrumPlantedState a ∉ A := by
    intro hm
    have hlt := (Finset.mem_filter.mp hm).2.2
    let v₀ : Fin N := ⟨a * 2 ^ a, by omega⟩
    have hv₀ : v₀ ∈ (jerrumPlantedState a).1 := by
      simp [jerrumPlantedState, jerrumPlantedSet, v₀]
    have hlt0 := hlt v₀ hv₀
    dsimp [v₀] at hlt0; omega
  have hlow_lam : lam ≤ (1 / 2 : ℚ) ^ (a / 2) →
      probEvent π (fun S => decide (S = jerrumPlantedState a)) ≤ 1 / (N_exp : ℚ) := by
    intro hlam_le
    rw [hprob_pl]
    have hpow2a : lam ^ (2 * a) = lam ^ a * lam ^ a := by
      rw [show 2 * a = a + a by omega, pow_add]
    have hwa_pos : 0 < lam ^ a := pow_pos hlam _
    have hstep1 : lam ^ (2 * a) / cliquePartitionFn (jerrumTrapGraph a) lam ≤
        lam ^ a / ((2 ^ (a * a) : Nat) : ℚ) := by
      rw [hpow2a]
      refine le_trans (div_le_div_of_nonneg_left (mul_nonneg hwa_pos.le hwa_pos.le)
        (by positivity) hZ_lb) ?_
      rw [mul_div_mul_right _ _ (ne_of_gt hwa_pos)]
    have hlam_a : lam ^ a ≤ 1 := by
      have hhalf_le1 : (1 / 2 : ℚ) ^ (a / 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact pow_le_one₀ hlam.le (le_trans hlam_le hhalf_le1)
    have hpow_le : N_exp ≤ 2 ^ (a * a) := by
      dsimp [N_exp]; exact Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ 2)
    have hstep2 : lam ^ a / ((2 ^ (a * a) : Nat) : ℚ) ≤ 1 / (N_exp : ℚ) :=
      div_le_div₀ (by norm_num) hlam_a (by positivity) (by exact_mod_cast hpow_le)
    exact le_trans hstep1 hstep2
  refine ⟨hlow_lam, ?_⟩
  by_cases hlam_le : lam ≤ (1 / 2 : ℚ) ^ (a / 2)
  · left
    have h1 := hlow_lam hlam_le
    have h2_ge : (4 : Nat) ≤ N_exp := by
      have hmul : 4 ≤ a * a := by nlinarith
      have hexp : 2 ≤ a * a / 2 := by omega
      calc (4 : Nat) = 2 ^ 2 := by decide
        _ ≤ 2 ^ (a * a / 2) := Nat.pow_le_pow_right (by omega) hexp
    have hlt_half : 1 / (N_exp : ℚ) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
      exact_mod_cast (by omega : 2 < N_exp)
    exact lt_of_le_of_lt h1 hlt_half
  · have hlam_ge : (1 / 2 : ℚ) ^ (a / 2) ≤ lam := le_of_not_ge hlam_le
    let Abool : CliqueState (jerrumTrapGraph a) → Bool := fun S => decide (S ∈ A)
    have hprobA_eq : probEvent π Abool = (∑ S ∈ A, lam ^ S.1.card) / cliquePartitionFn (jerrumTrapGraph a) lam := by
      unfold probEvent π cliqueGibbs
      have h1 : ∀ S : CliqueState (jerrumTrapGraph a),
          (if Abool S = true then lam ^ S.1.card / cliquePartitionFn (jerrumTrapGraph a) lam else 0) =
          if S ∈ A then lam ^ S.1.card / cliquePartitionFn (jerrumTrapGraph a) lam else 0 :=
        fun S => by simp [Abool]
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
    by_cases hhalf : probEvent π Abool ≤ 1 / 2
    · right
      let gateway : Finset (CliqueState (jerrumTrapGraph a)) :=
        A.filter fun S => S.1.card = 1
      have hgate : ∀ S ∈ A, ∀ S' ∉ A, 0 < π.p S * (K S).p S' → S ∈ gateway := by
        intro S hSA S' hS'A hpos
        refine Finset.mem_filter.mpr ⟨hSA, ?_⟩
        have hKpos : 0 < (K S).p S' := pos_of_mul_pos_right hpos (π.nonneg S)
        have hne_S : S' ≠ S := fun heq => hS'A (heq ▸ hSA)
        simp only [K, cliqueMetropolisKernel, hne_S, ↓reduceIte] at hKpos
        have hQpos : 0 < (cliqueProposalKernel (jerrumTrapGraph a) hn_pos S).p S' :=
          pos_of_mul_pos_left hKpos (le_min (by norm_num)
            (div_nonneg (pow_nonneg hlam.le _) (pow_nonneg hlam.le _)))
        have hfilt_ne : (Finset.univ.filter fun v : Fin N => cliqueFlipTarget S v = S').Nonempty := by
          by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
          dsimp [cliqueProposalKernel] at hQpos
          rw [hmt, Finset.card_empty, Nat.cast_zero, zero_div] at hQpos
          exact lt_irrefl 0 hQpos
        obtain ⟨v, hv⟩ := hfilt_ne
        have hv_eq : cliqueFlipTarget S v = S' := (Finset.mem_filter.mp hv).2
        have hSA_spec := Finset.mem_filter.mp hSA
        rcases cliqueFlipTarget_card_ne (hv_eq ▸ hne_S) with ⟨hvS, hdel⟩ | ⟨hvS, _⟩
        · by_contra hcard1
          rw [hv_eq] at hdel
          have hge2 : 2 ≤ S.1.card := by
            have := Finset.card_pos.mpr hSA_spec.2.1; omega
          have hS'_ne : S'.1.Nonempty := Finset.card_pos.mp (by omega)
          have hS'_lt : ∀ w ∈ S'.1, w.1 < a * 2 ^ a := fun w hw => by
            have hwS : w ∈ S.1 := by
              rw [← hv_eq] at hw
              unfold cliqueFlipTarget at hw; simp only [hvS, ↓reduceDIte] at hw
              exact Finset.mem_of_mem_erase hw
            exact hSA_spec.2.2 w hwS
          exact hS'A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'_ne, hS'_lt⟩)
        · exfalso
          have hadd_cond : ∀ u ∈ S.1, (jerrumTrapGraph a).adj u v = true := by
            by_contra hna
            have hS'_eq : cliqueFlipTarget S v = S := by
              simp only [cliqueFlipTarget, eq_false hvS, eq_false hna, ↓reduceDIte]
              try rfl
            exact hne_S (hv_eq ▸ hS'_eq)
          obtain ⟨u₀, hu₀⟩ := hSA_spec.2.1
          have hu₀_lt := hSA_spec.2.2 u₀ hu₀
          have hadj := hadd_cond u₀ hu₀
          have huv : u₀ ≠ v := fun h => hvS (h ▸ hu₀)
          have hv_lt : v.1 < a * 2 ^ a := by
            by_cases hv1 : v.1 < a * 2 ^ a
            · exact hv1
            · exfalso
              have hun : ¬(a * 2 ^ a ≤ u₀.1) := by omega
              simp [jerrumTrapGraph, jerrumTrapAdj, huv, hu₀_lt, hv1, hun] at hadj
          have hS'_val : S'.1 = insert v S.1 := by
            have h := congrArg Subtype.val hv_eq.symm
            unfold cliqueFlipTarget at h
            by_cases hc : ∀ u' ∈ S.1, (jerrumTrapGraph a).adj u' v = true
            · simp only [eq_false hvS, eq_true hc, ↓reduceDIte] at h; exact h
            · exact False.elim (hc hadd_cond)
          have hS'_ne : S'.1.Nonempty := ⟨v, hS'_val ▸ Finset.mem_insert_self v S.1⟩
          have hS'_lt : ∀ w ∈ S'.1, w.1 < a * 2 ^ a := fun w hw => by
            rw [hS'_val, Finset.mem_insert] at hw
            rcases hw with rfl | hwS
            · exact hv_lt
            · exact hSA_spec.2.2 w hwS
          exact hS'A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'_ne, hS'_lt⟩)
      let gatewayRate : ℚ := 1 / ((N : ℚ) * cliquePartitionFn (jerrumTrapGraph a) lam)
      have hgr_nn : 0 ≤ gatewayRate := by positivity
      have hexit : ∀ S ∈ gateway,
          ∑ S' ∈ Finset.univ \ A, π.p S * (K S).p S' ≤ gatewayRate := fun S hS => by
        have hS1 : S.1.card = 1 := (Finset.mem_filter.mp hS).2
        obtain ⟨u, huS⟩ := Finset.card_eq_one.mp hS1
        have hS_out : ∀ S' ∈ Finset.univ \ A, π.p S * (K S).p S' ≤
            if S' = emptyClique (jerrumTrapGraph a) then gatewayRate else 0 := fun S' hS' => by
          have hS'A : S' ∉ A := (Finset.mem_sdiff.mp hS').2
          by_cases hS'_mt : S' = emptyClique (jerrumTrapGraph a)
          · subst hS'_mt
            have hne_S : emptyClique (jerrumTrapGraph a) ≠ S := by
              intro h; have hc := congrArg (fun T : CliqueState _ => T.1.card) h
              simp [emptyClique, hS1] at hc
            simp only [↓reduceIte, π, cliqueGibbs, K, cliqueMetropolisKernel, hne_S]
            have hQ_le : (cliqueProposalKernel (jerrumTrapGraph a) hn_pos S).p
                (emptyClique (jerrumTrapGraph a)) ≤ 1 / (N : ℚ) := by
              have hsub : (Finset.univ.filter fun v : Fin N =>
                  cliqueFlipTarget S v = emptyClique (jerrumTrapGraph a)) ⊆ {u} := fun v hv => by
                have hv_eq := (Finset.mem_filter.mp hv).2
                have hvS_mem : v ∈ S.1 := by
                  rcases cliqueFlipTarget_card_ne (hv_eq ▸ hne_S) with ⟨hm, _⟩ | ⟨_, hinc⟩
                  · exact hm
                  · have h0 : (emptyClique (jerrumTrapGraph a)).1.card = 0 := by simp [emptyClique]
                    rw [hv_eq, h0] at hinc; omega
                rw [huS, Finset.mem_singleton] at hvS_mem
                exact Finset.mem_singleton.mpr hvS_mem
              have hc := Finset.card_le_card hsub
              rw [Finset.card_singleton] at hc
              exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
            have hlam_min : lam ^ S.1.card * min 1 (lam ^ (emptyClique (jerrumTrapGraph a)).1.card /
                lam ^ S.1.card) ≤ 1 := by
              have hc0 : (emptyClique (jerrumTrapGraph a)).1.card = 0 := by simp [emptyClique]
              rw [hS1, hc0, pow_one, pow_zero]
              have hle_inv : min 1 (1 / lam) ≤ 1 / lam := min_le_right _ _
              calc lam * min 1 (1 / lam) ≤ lam * (1 / lam) := mul_le_mul_of_nonneg_left hle_inv hlam.le
                _ = 1 := mul_one_div_cancel (ne_of_gt hlam)
            have hprod : (lam ^ S.1.card / cliquePartitionFn (jerrumTrapGraph a) lam) *
                ((cliqueProposalKernel (jerrumTrapGraph a) hn_pos S).p
                    (emptyClique (jerrumTrapGraph a)) *
                  min 1 (lam ^ (emptyClique (jerrumTrapGraph a)).1.card / lam ^ S.1.card)) =
                (cliqueProposalKernel (jerrumTrapGraph a) hn_pos S).p
                    (emptyClique (jerrumTrapGraph a)) *
                  (lam ^ S.1.card *
                    min 1 (lam ^ (emptyClique (jerrumTrapGraph a)).1.card / lam ^ S.1.card)) /
                  cliquePartitionFn (jerrumTrapGraph a) lam := by ring
            rw [hprod]
            calc
              _ ≤ (1 / (N : ℚ)) * 1 / cliquePartitionFn (jerrumTrapGraph a) lam :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul hQ_le hlam_min (by positivity) (by positivity)) hZpos.le
              _ = gatewayRate := by simp [gatewayRate]; ring
          · have hzero : π.p S * (K S).p S' = 0 := by
              by_contra hnz
              have hpos : 0 < π.p S * (K S).p S' :=
                lt_of_le_of_ne (mul_nonneg (π.nonneg S) ((K S).nonneg S')) (Ne.symm hnz)
              have hSA : S ∈ A := (Finset.mem_filter.mp hS).1
              have hne_S : S' ≠ S := fun heq => hS'A (heq ▸ hSA)
              have hKpos : 0 < (K S).p S' := pos_of_mul_pos_right hpos (π.nonneg S)
              simp only [K, cliqueMetropolisKernel, hne_S, ↓reduceIte] at hKpos
              have hQpos : 0 < (cliqueProposalKernel (jerrumTrapGraph a) hn_pos S).p S' :=
                pos_of_mul_pos_left hKpos (le_min (by norm_num) (by positivity))
              have hfilt_ne : (Finset.univ.filter fun v : Fin N => cliqueFlipTarget S v = S').Nonempty := by
                by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
                dsimp [cliqueProposalKernel] at hQpos
                rw [hmt, Finset.card_empty, Nat.cast_zero, zero_div] at hQpos
                exact lt_irrefl 0 hQpos
              obtain ⟨v, hv⟩ := hfilt_ne
              have hv_eq := (Finset.mem_filter.mp hv).2
              rcases cliqueFlipTarget_card_ne (hv_eq ▸ hne_S) with ⟨hvS, hdel⟩ | ⟨hvS, _⟩
              · rw [hv_eq, hS1] at hdel
                have h0 : S'.1 = ∅ := Finset.card_eq_zero.mp (by omega)
                exact hS'_mt (Subtype.ext h0)
              · have hSA_spec := Finset.mem_filter.mp hSA
                have hadd_cond : ∀ u' ∈ S.1, (jerrumTrapGraph a).adj u' v = true := by
                  by_contra hna
                  have heq : cliqueFlipTarget S v = S := by
                    simp only [cliqueFlipTarget, eq_false hvS, eq_false hna, ↓reduceDIte]
                    try rfl
                  exact hne_S (hv_eq ▸ heq)
                obtain ⟨u₀, hu₀⟩ := hSA_spec.2.1
                have hu₀_lt := hSA_spec.2.2 u₀ hu₀
                have hadj := hadd_cond u₀ hu₀
                have huv : u₀ ≠ v := fun h => hvS (h ▸ hu₀)
                have hv_lt : v.1 < a * 2 ^ a := by
                  by_cases hv1 : v.1 < a * 2 ^ a
                  · exact hv1
                  · exfalso
                    have hun : ¬(a * 2 ^ a ≤ u₀.1) := by omega
                    simp [jerrumTrapGraph, jerrumTrapAdj, huv, hu₀_lt, hv1, hun] at hadj
                have hS'_val : S'.1 = insert v S.1 := by
                  have h := congrArg Subtype.val hv_eq.symm
                  unfold cliqueFlipTarget at h
                  by_cases hc : ∀ u' ∈ S.1, (jerrumTrapGraph a).adj u' v = true
                  · simp only [eq_false hvS, eq_true hc, ↓reduceDIte] at h; exact h
                  · exact False.elim (hc hadd_cond)
                have hS'_ne : S'.1.Nonempty := ⟨v, hS'_val ▸ Finset.mem_insert_self v S.1⟩
                have hS'_lt : ∀ w ∈ S'.1, w.1 < a * 2 ^ a := fun w hw => by
                  rw [hS'_val, Finset.mem_insert] at hw
                  rcases hw with rfl | hwS <;> [exact hv_lt; exact hSA_spec.2.2 w hwS]
                exact hS'A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'_ne, hS'_lt⟩)
            simp [hS'_mt, hzero]
        calc
          ∑ S' ∈ Finset.univ \ A, π.p S * (K S).p S'
              ≤ ∑ S' ∈ Finset.univ \ A,
                  if S' = emptyClique (jerrumTrapGraph a) then gatewayRate else 0 :=
                Finset.sum_le_sum hS_out
          _ ≤ ∑ S' : CliqueState (jerrumTrapGraph a),
                  if S' = emptyClique (jerrumTrapGraph a) then gatewayRate else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun _ _ _ => by split_ifs <;> [exact hgr_nn; exact le_rfl])
          _ = gatewayRate := by simp
      have hgate_card : gateway.card ≤ N := by
        let singleFn : Fin N → CliqueState (jerrumTrapGraph a) := fun v =>
          ⟨{v}, fun x hx y hy hxy => by
            simp only [Finset.mem_singleton] at hx hy; subst hx; subst hy; exact absurd rfl hxy⟩
        have hsub : gateway ⊆ Finset.univ.image singleFn := fun S hS => by
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
          exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, Subtype.ext hu.symm⟩
        exact le_trans (Finset.card_le_card hsub)
          ((Finset.card_image_le (f := singleFn) (s := Finset.univ)).trans (by simp))
      have hbulk_lb : (N_exp : ℚ) / cliquePartitionFn (jerrumTrapGraph a) lam ≤ probEvent π Abool := by
        rw [hprobA_eq]
        refine div_le_div_of_nonneg_right ?_ hZpos.le
        have hpow_a : ((1 / 2 : ℚ) ^ (a * (a / 2))) ≤ lam ^ a := by
          rw [mul_comm a (a / 2), pow_mul]
          exact pow_le_pow_left₀ (by positivity) hlam_ge a
        have hdiv_le : a * (a / 2) ≤ a * a / 2 := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          have h2 : 2 * (a / 2) ≤ a := by omega
          calc (a * (a / 2)) * 2 = a * (2 * (a / 2)) := by ring
            _ ≤ a * a := Nat.mul_le_mul_left a h2
        have hmul_pow : (2 ^ (a * a / 2) : Nat) * (2 ^ (a * (a / 2)) : Nat) ≤ 2 ^ (a * a) := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
        have hq : ((N_exp : ℚ) ≤ ((2 ^ (a * a) : Nat) : ℚ) * (1 / 2 : ℚ) ^ (a * (a / 2))) := by
          have hden_pos : (0 : ℚ) < ((2 ^ (a * (a / 2)) : Nat) : ℚ) := by positivity
          rw [one_div, inv_pow, ← div_eq_mul_inv,
            show ((2 : ℚ) ^ (a * (a / 2))) = ((2 ^ (a * (a / 2)) : Nat) : ℚ) by push_cast; rfl,
            le_div_iff₀ hden_pos]
          exact_mod_cast hmul_pow
        have hprod : (N_exp : ℚ) ≤ ((2 ^ (a * a) : Nat) : ℚ) * lam ^ a :=
          le_trans hq (mul_le_mul_of_nonneg_left hpow_a (by positivity))
        exact le_trans hprod hA_mass_lb
      have hprobA_pos : 0 < probEvent π Abool :=
        lt_of_lt_of_le (div_pos (by positivity) hZpos) hbulk_lb
      obtain ⟨_, hbott⟩ := jerrum_gateway_cheeger_bottleneck (jerrumTrapGraph a) hn_pos hlam
        A gateway hgr_nn hgate hexit
      intro γ hgap
      have hg_le := hbott hprobA_pos hhalf γ hgap
      have hnum_le : (gateway.card : ℚ) * gatewayRate ≤ 1 / cliquePartitionFn (jerrumTrapGraph a) lam := by
        have hc : (gateway.card : ℚ) ≤ (N : ℚ) := by exact_mod_cast hgate_card
        calc
          _ ≤ (N : ℚ) * gatewayRate := mul_le_mul_of_nonneg_right hc hgr_nn
          _ = 1 / cliquePartitionFn (jerrumTrapGraph a) lam := by
                have hNn : (N : ℚ) ≠ 0 := by positivity
                dsimp only [gatewayRate]; field_simp [hNn, ne_of_gt hZpos]
      have hdiv_le : ((gateway.card : ℚ) * gatewayRate) / probEvent π Abool ≤ 1 / (N_exp : ℚ) := by
        calc
          _ ≤ (1 / cliquePartitionFn (jerrumTrapGraph a) lam) /
                ((N_exp : ℚ) / cliquePartitionFn (jerrumTrapGraph a) lam) :=
              div_le_div₀ (by positivity) hnum_le (div_pos (by positivity) hZpos) hbulk_lb
          _ = 1 / (N_exp : ℚ) := by field_simp [ne_of_gt hZpos]
      calc γ ≤ 2 * ((gateway.card : ℚ) * gatewayRate / probEvent π Abool) := hg_le
        _ ≤ 2 * (1 / (N_exp : ℚ)) := mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
        _ = 2 / (N_exp : ℚ) := by ring
    · left
      have hdisj : Disjoint ({jerrumPlantedState a} : Finset (CliqueState (jerrumTrapGraph a))) A :=
        Finset.disjoint_singleton_left.mpr hpl_nA
      have hsum_le : probEvent π (fun S => decide (S = jerrumPlantedState a)) + probEvent π Abool ≤ 1 := by
        have h1 : probEvent π (fun S => decide (S = jerrumPlantedState a)) = π.p (jerrumPlantedState a) := by
          unfold probEvent; simp
        have h2 : probEvent π Abool = ∑ S ∈ A, π.p S := by
          unfold probEvent Abool
          have ht : ∀ S : CliqueState (jerrumTrapGraph a),
              (if decide (S ∈ A) = true then π.p S else 0) = if S ∈ A then π.p S else 0 :=
            fun S => by simp
          simp_rw [ht, Finset.sum_ite_mem, Finset.univ_inter]
        rw [h1, h2, ← Finset.sum_singleton (f := π.p), ← Finset.sum_union hdisj]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => π.nonneg _)).trans π.sum_one.le
      linarith [not_le.mp hhalf]

end JerrumPlantedClique

/-! ## Section 3: Explicit Scope Guardrails, Reversibility Sharpness, & Choice-Free Witnesses -/

section ScopeGuardsAndWitnesses

/-- **Sasaki–Hajek vs. Edmonds Scope Guard (`sasaki_hajek_vs_edmonds_scope_guard`):**
Packages the exact operational boundary of Sasaki–Hajek (1988):
1. For every `m ≥ 4` and **every** fugacity `λ > 0`, the reversible single-edge matching Metropolis
   kernel on `triBipGraph m` suffers an exponential `2^{Ω(m)}` stationary or spectral-gap
   bottleneck (`sasaki_hajek_universal_metropolis_bottleneck`).
2. Simultaneously on the same graph `triBipGraph m`, every non-maximum matching admits an explicit
   Edmonds augmenting path of length `≤ m` increasing cardinality by `+1`
   (`edmonds_triBipGraph_augmenting_path`).
Thus Sasaki–Hajek restricts strictly to **local-flip reversible Metropolis chains**, NOT
`BipartiteMatching ∉ P`. -/
theorem sasaki_hajek_vs_edmonds_scope_guard {m : Nat} (hm : 4 ≤ m) :
    (∀ {lam : ℚ} (hlam : 0 < lam),
      let hm_pos : 0 < m := by omega
      let K := matchingMetropolisKernel (triBipGraph m) hm_pos hm_pos hlam
      let π := matchingGibbs (triBipGraph m) hlam
      IsReversible K π ∧
      (lam ≤ (2 : ℚ) ^ (m / 2 - 1) →
        probEvent π (fun M => decide (M = diagBipMatching m)) ≤ 1 / ((2 ^ (m / 2) : Nat) : ℚ)) ∧
      ((2 : ℚ) ^ (m / 2 - 1) ≤ lam →
        ∀ γ : ℚ, SpectralGap K π γ → γ ≤ 1 / ((2 ^ (m / 2) : Nat) : ℚ))) ∧
    (∀ M : BipMatchingState (triBipGraph m), matchingCard M.1 < m →
      ∃ path : List (Fin m × Fin m), ∃ hpath : IsAugmentingPath (triBipGraph m) M path,
        path.length ≤ m ∧
        matchingCard (augmentBipMatching M path hpath).1 = matchingCard M.1 + 1) := by
  refine ⟨fun {lam} hlam => ?_, fun M hlt => edmonds_triBipGraph_augmenting_path M hlt⟩
  have hm_pos : 0 < m := by omega
  obtain ⟨h1, h2⟩ := sasaki_hajek_universal_metropolis_bottleneck hm hlam
  exact ⟨matchingMetropolisKernel_reversible (triBipGraph m) hm_pos hm_pos hlam, h1, h2⟩

/-- **Jerrum vs. AKS `√n` Threshold & Open Sub-`√n` Boundary (`jerrum_vs_aks_and_open_subsqrt_guard`):**
Packages Jerrum's (1992) superpolynomial `2^{a²/2} = N^{Ω(log N)}` planted-clique Metropolis
barrier together with:
1. Exact `cliqueNumber` witness `ω(jerrumTrapGraph a) = 2a` (`HasClique (2a)` and `¬ HasClique (2a+1)`);
2. Explicit `O(N^{2a+1})` brute-force `DAGRes` refutation upper bound for
   `cliqueCNF (jerrumTrapGraph a) (2a + 1)` via `BISIndependentSetCNFCore.cliqueCNF_bruteForce_dagRes_ub`;
3. Explicit negative non-consequence guard: local-MCMC hardness does NOT contradict Alon–Krivelevich–
   Sudakov (1998) `k ≥ c√n` spectral recovery on random graphs, nor resolve whether deciding planted
   cliques of size `ω(log n) ≪ k ≪ o(√n)` lies in `P` (strictly **OPEN**). -/
theorem jerrum_vs_aks_and_open_subsqrt_guard {a : Nat} (ha : 4 ≤ a) :
    HasClique (jerrumTrapGraph a) (2 * a) ∧
    ¬ HasClique (jerrumTrapGraph a) (2 * a + 1) ∧
    (∃ π : DAGResolutionWidthSize.DAGResProof (cliqueCNF (jerrumTrapGraph a) (2 * a + 1)),
      π.size ≤ 2 * (a * 2 ^ a + 2 * a + 1) ^ (2 * a + 1) ∧
      π.width ≤ (a * 2 ^ a + 2 * a) + (2 * a + 1)) ∧
    (∀ {lam : ℚ} (hlam : 0 < lam),
      let hn_pos : 0 < a * 2 ^ a + 2 * a := by have := Nat.two_pow_pos a; nlinarith
      let K := cliqueMetropolisKernel (jerrumTrapGraph a) hn_pos hlam
      let π := cliqueGibbs (jerrumTrapGraph a) hlam
      let N_exp : Nat := 2 ^ (a * a / 2)
      IsReversible K π ∧
      (lam ≤ (1 / 2 : ℚ) ^ (a / 2) →
        probEvent π (fun S => decide (S = jerrumPlantedState a)) ≤ 1 / (N_exp : ℚ)) ∧
      (probEvent π (fun S => decide (S = jerrumPlantedState a)) < 1 / 2 ∨
        ∀ γ : ℚ, SpectralGap K π γ → γ ≤ 2 / (N_exp : ℚ))) := by
  obtain ⟨hhas, hno⟩ := jerrumTrapGraph_clique_bounds a
  refine ⟨hhas, hno, cliqueCNF_bruteForce_dagRes_ub (jerrumTrapGraph a) hno, fun {lam} hlam => ?_⟩
  have hn_pos : 0 < a * 2 ^ a + 2 * a := by have := Nat.two_pow_pos a; nlinarith
  obtain ⟨h1, h2⟩ := jerrum_planted_clique_metropolis_bottleneck ha hlam
  exact ⟨cliqueMetropolisKernel_reversible (jerrumTrapGraph a) hn_pos hlam, h1, h2⟩

/-- Deterministic clockwise 4-cycle transition kernel `0 → 1 → 2 → 3 → 0` on `Fin 4`. -/
def nonRev4Cycle (x : Fin 4) : RatDist (Fin 4) where
  p y := if y = x + 1 then 1 else 0
  nonneg _ := by split_ifs <;> norm_num
  sum_one := by fin_cases x <;> simp

/-- Uniform rational distribution on `Fin 4`. -/
def unif4Dist : RatDist (Fin 4) where
  p _ := 1 / 4
  nonneg _ := by norm_num
  sum_one := by simp

/-- **Reversibility Sharpness Witness (`reversibility_sharpness_witness`):**
The deterministic 4-cycle `nonRev4Cycle` has stationary distribution `unif4Dist`, yet fails detailed
balance (`¬ IsReversible`), violates `L²` self-adjointness (`l2Inner π f (P g) ≠ l2Inner π (P f) g`),
and breaks expected hitting-time reciprocity (`3` steps `0 → 3` vs `1` step `3 → 0`). -/
theorem reversibility_sharpness_witness :
    IsStationary nonRev4Cycle unif4Dist ∧
    ¬ IsReversible nonRev4Cycle unif4Dist ∧
    (let f : Fin 4 → ℚ := fun x => if x = 0 then 1 else 0
     let g : Fin 4 → ℚ := fun x => if x = 1 then 1 else 0
     l2Inner unif4Dist f (applyKernel nonRev4Cycle g) ≠
       l2Inner unif4Dist (applyKernel nonRev4Cycle f) g) ∧
    (let step : Fin 4 → Fin 4 := fun x => x + 1
     step^[3] 0 = 3 ∧ step 3 = 0 ∧ step 0 ≠ 3 ∧ step^[2] 0 ≠ 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext y; fin_cases y <;> simp [markovStep, nonRev4Cycle, unif4Dist, Fin.sum_univ_four]
  · intro hrev
    have h01 := hrev 0 1
    simp [nonRev4Cycle, unif4Dist] at h01
  · intro f g
    simp [l2Inner, applyKernel, expect, nonRev4Cycle, unif4Dist, f, g]
  · decide

/-- Pure `List`-based bipartite-matching cardinality avoiding `Finset`/`Multiset` quotient traps
in kernel `decide`. -/
def matchingCardList (m : Nat) (f : Fin m → Option (Fin m)) : Nat :=
  ((List.finRange m).filter fun i => (f i).isSome).length

/-- Pure `List`-based bipartite-matching validity predicate avoiding `Finset`/`Fintype` quotients
in kernel `decide`. -/
def isBipMatchingListBool {L R : Nat} (G : BipGraph L R) (f : Fin L → Option (Fin R)) : Bool :=
  (List.finRange L).all (fun i =>
    match f i with
    | none => true
    | some j => G.adj i j) &&
  (List.finRange L).all (fun i₁ =>
    (List.finRange L).all (fun i₂ =>
      match f i₁, f i₂ with
      | some j₁, some j₂ => !(j₁ == j₂) || (i₁ == i₂)
      | _, _ => true))

/-- Computable maximal matching check on `triBipGraph m` without `Finset`/`Multiset` quotients. -/
def isMaximalTriMatchingListBool (m : Nat) (f : Fin m → Option (Fin m)) : Bool :=
  isBipMatchingListBool (triBipGraph m) f &&
  (List.finRange m).all (fun i =>
    !(f i == none) ||
      (List.finRange m).all (fun j =>
        !((triBipGraph m).adj i j) ||
          (List.finRange m).any (fun i' => f i' == some j)))

/-- Pure predicate-backed `triBipTrapFn` over `List.finRange` so kernel `decide` reduces with zero
quotient reductions. -/
def triBipTrapPredFn (m : Nat) (p : Fin m → Bool) (i : Fin m) : Option (Fin m) :=
  if p i then
    match ((List.finRange m).filter (fun x => p x && decide (x < i))).getLast? with
    | some j => some j
    | none => none
  else some i

/-- Decidable check whether `path` is an augmenting path wrt `M : Fin m → Option (Fin m)` on
`triBipGraph m`. -/
def isAugmentingPathTriBool (m : Nat) (M : Fin m → Option (Fin m))
    (path : List (Fin m × Fin m)) : Bool :=
  !path.isEmpty &&
  path.all (fun e => (triBipGraph m).adj e.1 e.2) &&
  decide (path.map Prod.fst).Nodup &&
  decide (path.map Prod.snd).Nodup &&
  (match path.head? with
   | none => false
   | some e => M e.1 == none) &&
  (match path.getLast? with
   | none => false
   | some e => (List.finRange m).all (fun i' => !(M i' == some e.2))) &&
  decide (path.IsChain (fun a b => M b.1 == some a.2))

/-- Decidable choice-free Witness 1: on `triBipGraph 3`, the `{0, 2}` trap matching is maximal of
cardinality `2 = 3 - 1` and distinct from `diagBipMatching 3`. -/
theorem triBipGraph3_trap_decide_witness :
    isMaximalTriMatchingListBool 3 (triBipTrapPredFn 3 fun i => i == 0 || i == 2) = true ∧
    matchingCardList 3 (triBipTrapPredFn 3 fun i => i == 0 || i == 2) = 2 ∧
    (List.finRange 3).any
      (fun i =>
        !(triBipTrapPredFn 3 (fun k => k == 0 || k == 2) i == (diagBipMatching 3).1 i)) =
      true := by
  decide

/-- Decidable choice-free Witness 2: on `triBipGraph 4`, the `{1, 3}` trap matching has size
`3 < 4` and admits the augmenting path `[(1, 1), (3, 3)]`, whose update equals
`diagBipMatching 4`. -/
theorem triBipGraph4_edmonds_decide_witness :
    matchingCardList 4 (triBipTrapPredFn 4 fun i => i == 1 || i == 3) = 3 ∧
    isAugmentingPathTriBool 4 (triBipTrapPredFn 4 fun i => i == 1 || i == 3) [(1, 1), (3, 3)] =
      true ∧
    (List.finRange 4).all (fun i =>
      (match [(1, 1), (3, 3)].find? (fun e : Fin 4 × Fin 4 => e.1 == i) with
       | some e => some e.2
       | none => triBipTrapPredFn 4 (fun k => k == 1 || k == 3) i) ==
        (diagBipMatching 4).1 i) = true := by
  decide

/-- Decidable choice-free Witness 3: combinatorial planted-clique vs. Turán partition verification on
`jerrumTrapGraph 2` (`N = 2 · 2² + 4 = 12` vertices): `{8, 9, 10, 11}` is a `4`-clique,
`{0, 4}` is a Turán `2`-clique, and zero cross-edges connect `< 8` to `≥ 8`. -/
theorem jerrum_trap2_combinatorial_decide_witness :
    ((List.finRange 12).filter fun v : Fin 12 => decide (2 * 2 ^ 2 ≤ v.1)).length = 4 ∧
    ([8, 9, 10, 11] : List (Fin 12)).all (fun u =>
      ([8, 9, 10, 11] : List (Fin 12)).all (fun v =>
        (u == v) || jerrumTrapAdj 2 u v)) = true ∧
    jerrumTrapAdj 2 0 4 = true ∧
    (List.finRange 12).all (fun u =>
      !(decide (u.1 < 8)) ||
        (List.finRange 12).all (fun v =>
          !(decide (8 ≤ v.1)) || !(jerrumTrapAdj 2 u v))) = true := by
  decide

/-- Decidable choice-free Witness 4: 4-cycle asymmetry over `Fin 4` (`0 → 1 → 2 → 3 → 0` reaches `3`
from `0` in `3` steps vs `0` from `3` in `1` step, breaking edge symmetry). -/
theorem nonrev4_cycle_decide_witness :
    (fun x : Fin 4 => x + 1)^[3] 0 = 3 ∧
    (fun x : Fin 4 => x + 1) 3 = 0 ∧
    (fun x : Fin 4 => x + 1) 0 ≠ 3 ∧
    (fun x : Fin 4 => x + 1)^[2] 0 ≠ 3 := by
  decide

/-- Boolean list characterization `isBipMatchingListBool G f = true ↔ IsBipMatching G f`. -/
theorem isBipMatching_iff_listBool {L R : Nat} (G : BipGraph L R) (f : Fin L → Option (Fin R)) :
    IsBipMatching G f ↔ isBipMatchingListBool G f = true := by
  simp only [IsBipMatching, isBipMatchingListBool, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i₁ i₂ => ?_⟩
    · cases hfi : f i with
      | none => rfl
      | some j => exact h1 i j hfi
    · cases hf1 : f i₁ with
      | none => rfl
      | some j₁ =>
        cases hf2 : f i₂ with
        | none => rfl
        | some j₂ =>
          simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, ne_eq]
          by_cases hj : j₁ = j₂
          · exact Or.inr (h2 i₁ i₂ j₁ hf1 (hj ▸ hf2))
          · exact Or.inl hj
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hfi => ?_, fun i₁ i₂ j hf1 hf2 => ?_⟩
    · have := h1 i; rwa [hfi] at this
    · have hi := h2 i₁ i₂
      rw [hf1, hf2] at hi
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, ne_eq] at hi
      rcases hi with hne | heq
      · exact False.elim (hne trivial)
      · exact heq

/-- Exact `ℚ` companion witness on `triBipGraph 3` (`λ = 1`): verifying `matchingPartitionFn`
equals `15` and `π₁(diagBipMatching 3) = 1 / 15`. -/
theorem triBipGraph_rat_companion_witness :
    matchingPartitionFn (triBipGraph 3) 1 = 15 ∧
    (matchingGibbs (triBipGraph 3) (by norm_num : (0 : ℚ) < 1)).p (diagBipMatching 3) = 1 / 15 := by
  have hcard : Fintype.card (BipMatchingState (triBipGraph 3)) = 15 := by
    let e : Option (Fin 3) × Option (Fin 3) × Option (Fin 3) ≃ (Fin 3 → Option (Fin 3)) :=
      { toFun := fun ⟨a, b, c⟩ i => match i.1 with | 0 => a | 1 => b | _ => c
        invFun := fun f => (f 0, f 1, f 2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun f => by funext i; fin_cases i <;> rfl }
    rw [Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl)).symm, Fintype.card_subtype]
    have hsum : (Finset.univ.filter (fun p : Option (Fin 3) × Option (Fin 3) × Option (Fin 3) =>
        IsBipMatching (triBipGraph 3) (e p))).card =
        ∑ p : Option (Fin 3) × Option (Fin 3) × Option (Fin 3),
          if isBipMatchingListBool (triBipGraph 3) (e p) = true then 1 else 0 := by
      simp_rw [isBipMatching_iff_listBool]
      rw [Finset.card_filter]
    rw [hsum]
    simp only [Fintype.sum_prod_type, Fintype.sum_option, Fin.sum_univ_three]
    decide
  have hz : matchingPartitionFn (triBipGraph 3) 1 = 15 := by
    unfold matchingPartitionFn
    simp [hcard]
  refine ⟨hz, ?_⟩
  simp [matchingGibbs, hz]

end ScopeGuardsAndWitnesses

end PNP.SasakiHajekJerrumLocalMCMCBarrier
