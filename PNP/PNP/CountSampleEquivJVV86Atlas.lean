/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.JVV86CountSampleEquivTheorem
import PNP.NisanZuckermanExtractorCore
import PNP.SelfReduciblePSPACE
import PNP.ConstructiveKarpLipton
import PNP.HardnessVsRandomnessNW
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Jerrum–Valiant–Vazirani (1986) Counting–Sampling Equivalence

This capstone module packages the complete formalization of Mark R. Jerrum, Leslie G. Valiant, and
Vijay V. Vazirani, *Random generation of combinatorial structures from a uniform distribution*
(*Theoretical Computer Science* 43:169–188, 1986, `doi:10.1016/0304-3975(86)90174-x`) into a single
closed atlas theorem `count_sample_equiv_jvv86_grand_atlas`, together with live bridges to five
published repository modules: `NisanZuckermanExtractorCore`, `SelfReduciblePSPACE`,
`ConstructiveKarpLipton`, `HardnessVsRandomnessNW`, and `GrandBarrierSynthesis`.

## What Is Proved

1. **Self-Reducible Trees, Exact `ℚ` Probability & Concentration (`JVV86SelfReducibleTreeCore`):**
   - `SelfReducibleTree`: finite witness trees of bounded depth `depth x` and branching `branch`,
     decidable `O(1)` leaves, pairwise-disjoint child witness partitions (`count_eq_sum_children`),
     pigeonhole heavy-child existence (`exists_heavy_child`, `branchProb ≥ 1 / branch`), and exact
     telescoping identities (`telescoping_prod_branchProb`, `telescoping_count_eq_prod_inv`).
   - Exact `ℚ`-valued finite distributions (`RatDist`), total-variation distance (`tvDist`),
     multiplicative closeness (`MultClose`, `DistMultClose`, `multClose_inv`, `multClose_div`,
     `tvDist_le_of_distMultClose`), product error accumulation (`one_sub_pow_ge`,
     `one_add_pow_le_inv`, `one_add_pow_le`, `prod_multClose`), exact i.i.d. Chebyshev variance
     concentration (`variance_iid_sampleMean`, `iid_bernoulli_chebyshev`), and exact rational
     exponential-moment Chernoff bounds (`iid_bernoulli_exp_moment`,
     `iid_bernoulli_chernoff_upper`, `iid_bernoulli_majority_tail`).
2. **Direction 1 — `FPAUS → FPRAS` (`JVV86ApproxCountFromSamplerCore`):**
   - Adaptive telescoping tree-walk counter (`jvvWalkDist`, `jvvCountEst`) with both empirical
     heaviest-child selection (`empirical_argmax_finds_heavy_child`, `p_{i, j*} ≥ 1 / (5 * b)`,
     `jvv_fpaus_to_fpras_heavy_child`) and single-sample heavy-path selection
     (`single_sample_finds_heavy_child`, `jvv_fpaus_to_fpras_poly_calls`, strictly
     `O(b * d^3 / ε^2)` sampler calls), achieving success probability `≥ 3 / 4` via exact unit
     expectation (`expect_qRatio_eq_one`) and exponential second-moment control
     (`expect_qRatio_sq_le`).
   - Median-of-means amplification (`ratMedian_in_interval`, `median_of_means_amplification`,
     `amplifyApproxCounter`) boosting `3 / 4 → 1 - δ` in `O(log(1 / δ))` rounds
     (`jvv86_fpaus_to_fpras`).
3. **Direction 2 (`FPRAS → FPAUS`), Equivalence, Exact Upgrade & Sharpness
   (`JVV86CountSampleEquivTheorem`):**
   - Root-to-leaf weighted-branch sampler (`jvvSampleFromCounter`, `b * d` counter queries) with
     TV bound `jvv_fpras_to_fpaus_tv` (`jvvSamplerFromCounter`) and exact pointwise multiplicative
     closeness `jvv_fpras_to_fpaus_multClose` at `η = ε / (4 * d)`.
   - Quantitative equivalence (`jvv86_quantitative_count_sample_equiv`) and resource-closed
     equivalency (`HasFPRAS M ↔ HasFPAUS M`, `jvv86_count_sample_equiv`).
   - Exact `#P` uniform generation (`exactCounter_gives_exactUniform`) and rejection-sampling
     exact-uniform upgrade (`rejection_sampling_exact_uniform`,
     `multUniform_rejection_exact_uniform`).
   - Concrete verified non-vacuity witnesses (`k33MatchingTree_verified` for `K_{3, 3}` perfect
     matchings with `|W| = 6 = 3 * 2 * 1`; `c4IndSetTree_verified` for `C_4` independent sets with
     `|W| = 7` and branch ratios `5 / 7`, `2 / 7`) and exponential-sample sharpness counterexample
     (`skewedTree_light_child_needs_exp_samples`).
4. **Live Repository Bridges (`Section 1` – `Section 4` below):**
   - Exact isomorphism between JVV86's `RatDist`/`tvDist`/`unifDist` and
     `NisanZuckermanExtractorCore.Dist`/`tvDist`/`unifDist` (`jvvDistToNZ_tvDist`,
     `jvv_fpaus_nz_distinguisher_bound`).
   - Concrete self-reducible witness tree `formulaWitnessTree` for every Boolean `Formula n`,
     bridging JVV86 witness trees directly to `SelfReduciblePSPACE` (`evalQBF`,
     `passesQBFLocalTests_iff_correct`, `universal_one_sided_spoofing_barrier`) and
     `ConstructiveKarpLipton` (`circuitSelfReduce`, `constructive_karp_lipton_pi2_to_sigma2`).
   - Structural bridge to `HardnessVsRandomnessNW` (`acceptCount_split_first`,
     `condExpSearchB2_spec`, `hardness_vs_randomness_synthesis`) and
     `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`.

## Honest Scope Caveats & Distinctions

- **Oracle & Exact-Rational Model vs. Bit-Level Randomized Turing Machines:** The reductions
  `jvv86_fpaus_to_fpras` and `jvvSamplerFromCounter` are formalized over exact `ℚ`-valued finite
  distributions with explicit polynomial query-count formulas (`polyPathTotalCalls b d ε` and
  `b * d`) and an abstract resource-closure interface `JVVPolyReductionModel`. Compiling these
  black-box reductions onto concrete bit-level probabilistic Turing machines with bounded-precision
  dyadic coin sampling and explicit rational bit-length accounting is a separate engineering layer.
- **Nonemptiness Precondition in Direction 1:** Following JVV (1986), Direction 1
  (`jvv86_fpaus_to_fpras`) assumes that queried nodes have nonempty witness sets (`0 < T.count x`,
  discharged in standard applications by an `NP`/self-reducible witness existence check at the root
  and guaranteed inductively on heavy children). Empty leaves return `0` directly in `jvvCountEst`.
- **Distinct Complexity-Theoretic Companions:** Exact `#P`-completeness of counting (Valiant 1979,
  e.g. permanent / bipartite perfect matchings) and `BPP^{NP}` approximate counting via universal
  hashing (Stockmeyer 1983/1985) are distinct companion results not mechanized here; likewise, this
  formalization makes no claim regarding `P` vs `NP` or `#P` vs `FP`.

## References

- Mark R. Jerrum, Leslie G. Valiant, and Vijay V. Vazirani, *Random generation of combinatorial
  structures from a uniform distribution*, Theor. Comput. Sci. 43:169–188, 1986,
  `doi:10.1016/0304-3975(86)90174-x`.
- Leslie G. Valiant, *The complexity of computing the permanent*, Theor. Comput. Sci. 8(2):189–201,
  1979.
- Larry Stockmeyer, *On approximation algorithms for `#P`*, SIAM J. Comput. 14(4):849–861, 1985.
- Noam Nisan and David Zuckerman, *Randomness is linear in space*, J. Comput. System Sci.
  52(1):43–52, 1996.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CountSampleEquivJVV86Atlas

open scoped BigOperators
open PNP.JVV86SelfReducibleTreeCore
open PNP.JVV86ApproxCountFromSamplerCore
open PNP.JVV86CountSampleEquivTheorem

/-! ## Section 1: Exact Isomorphism Bridge to `NisanZuckermanExtractorCore` -/

section NisanZuckermanBridge

/-- Canonical conversion from JVV86's `RatDist α` to `NisanZuckermanExtractorCore.Dist α`. -/
def jvvDistToNZ {α : Type} [Fintype α] (D : RatDist α) :
    PNP.NisanZuckermanExtractorCore.Dist α where
  p := D.p
  nonneg := D.nonneg
  sum_one := D.sum_one

/-- Inverse conversion from `NisanZuckermanExtractorCore.Dist α` to JVV86's `RatDist α`. -/
def nzDistToJVV {α : Type} [Fintype α] (D : PNP.NisanZuckermanExtractorCore.Dist α) :
    RatDist α where
  p := D.p
  nonneg := D.nonneg
  sum_one := D.sum_one

/-- `nzDistToJVV ∘ jvvDistToNZ = id`. -/
@[simp] theorem nzDistToJVV_jvvDistToNZ {α : Type} [Fintype α] (D : RatDist α) :
    nzDistToJVV (jvvDistToNZ D) = D := rfl

/-- `jvvDistToNZ ∘ nzDistToJVV = id`. -/
@[simp] theorem jvvDistToNZ_nzDistToJVV {α : Type} [Fintype α]
    (D : PNP.NisanZuckermanExtractorCore.Dist α) :
    jvvDistToNZ (nzDistToJVV D) = D := rfl

/-- `jvvDistToNZ` maps `JVV86SelfReducibleTreeCore.unifDist` identically to
`NisanZuckermanExtractorCore.unifDist`. -/
theorem jvvDistToNZ_unif {α : Type} [Fintype α] [Nonempty α] :
    jvvDistToNZ (unifDist α) = PNP.NisanZuckermanExtractorCore.unifDist α := rfl

/-- `jvvDistToNZ` preserves `probEvent` identically. -/
theorem jvvDistToNZ_probEvent {α : Type} [Fintype α] (D : RatDist α) (E : α → Bool) :
    PNP.NisanZuckermanExtractorCore.probEvent (jvvDistToNZ D) E = probEvent D E := rfl

/-- `jvvDistToNZ` preserves `tvDist` identically. -/
theorem jvvDistToNZ_tvDist {α : Type} [Fintype α] (P Q : RatDist α) :
    PNP.NisanZuckermanExtractorCore.tvDist (jvvDistToNZ P) (jvvDistToNZ Q) = tvDist P Q := rfl

/-- **Live Bridge 1 (`jvv_fpaus_nz_distinguisher_bound`):**
Every JVV86 `AlmostUniformSampler T ε` (including any sampler compiled from an `FPRAS` via
`jvvSamplerFromCounter`) maps under `jvvDistToNZ` to a `NisanZuckermanExtractorCore.Dist Witness`
within `NisanZuckermanExtractorCore.tvDist ≤ ε` of `jvvDistToNZ (T.unifWitness x hc)`, bounding
every Boolean distinguisher advantage by `ε` and attaining exact TV distance on the maximum-
likelihood distinguisher (`NisanZuckermanExtractorCore.tvDist_achieved`). -/
theorem jvv_fpaus_nz_distinguisher_bound {Node Witness : Type}
    [Fintype Witness] [DecidableEq Witness]
    (T : SelfReducibleTree Node Witness) {ε : ℚ}
    (S : AlmostUniformSampler T ε) (x : Node) (hc : 0 < T.count x) :
    let P := jvvDistToNZ (S.sample x hc)
    let U := jvvDistToNZ (T.unifWitness x hc)
    PNP.NisanZuckermanExtractorCore.tvDist P U ≤ ε ∧
    (∀ E : Witness → Bool,
      |PNP.NisanZuckermanExtractorCore.probEvent P E -
        PNP.NisanZuckermanExtractorCore.probEvent U E| ≤ ε) ∧
    (PNP.NisanZuckermanExtractorCore.probEvent P (fun w => decide (U.p w ≤ P.p w)) -
      PNP.NisanZuckermanExtractorCore.probEvent U (fun w => decide (U.p w ≤ P.p w)) =
      tvDist (S.sample x hc) (T.unifWitness x hc)) := by
  intro P U
  have htv : PNP.NisanZuckermanExtractorCore.tvDist P U ≤ ε := by
    rw [jvvDistToNZ_tvDist]
    exact S.tv_le x hc
  refine ⟨htv, fun E => ?_, ?_⟩
  · exact le_trans (PNP.NisanZuckermanExtractorCore.abs_probEvent_sub_le_tvDist P U E) htv
  · rw [PNP.NisanZuckermanExtractorCore.tvDist_achieved P U, jvvDistToNZ_tvDist]

end NisanZuckermanBridge

/-! ## Section 2: Boolean Formula Witness Trees & Bridges to `SelfReduciblePSPACE` / `ConstructiveKarpLipton` -/

section SelfReducibilityBridges

/-- Prefix compatibility predicate for partial Boolean assignments `p : List Bool` of length `≤ n`. -/
def matchesFormulaPrefix (n : Nat) (p : List Bool) (a : Fin n → Bool) : Bool :=
  (List.finRange n).all fun i =>
    match p[i.1]? with
    | none => true
    | some b => a i == b

/-- Satisfying-assignment witness set extending prefix `p` for a propositional formula `f`. -/
def formulaWitnesses {n : Nat} (f : PNP.FiniteSearch.Formula n) (p : List Bool) :
    Finset (Fin n → Bool) :=
  if p.length ≤ n then
    Finset.univ.filter (fun a => f.eval a && matchesFormulaPrefix n p a)
  else ∅

/-- `O(1)` leaf witness decider for a complete `n`-bit assignment prefix `p`. -/
def formulaLeafWitness {n : Nat} (f : PNP.FiniteSearch.Formula n) (p : List Bool) :
    Option (Fin n → Bool) :=
  if p.length = n then
    let a : Fin n → Bool := fun i => p.getD i.1 false
    if f.eval a then some a else none
  else none

/-- **Universal Boolean Formula Self-Reduction Tree (`formulaWitnessTree`):**
Every `n`-variable propositional formula `f : FiniteSearch.Formula n` defines a binary
`SelfReducibleTree` of depth `n` and branching `2` whose root witness set `W([])` is the exact
set of satisfying assignments of `f`. -/
def formulaWitnessTree {n : Nat} (f : PNP.FiniteSearch.Formula n) :
    SelfReducibleTree (List Bool) (Fin n → Bool) where
  branch := 2
  branch_pos := by omega
  depth p := n - p.length
  witnesses := formulaWitnesses f
  leafWitness := formulaLeafWitness f
  child p j := p ++ [decide (j.1 = 1)]
  leaf_spec := by
    intro p hleaf
    have hge : n ≤ p.length := by omega
    by_cases hlen : p.length = n
    · unfold formulaWitnesses formulaLeafWitness
      simp only [hlen, le_refl, ↓reduceIte]
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        Option.mem_toFinset]
      have hmatch : matchesFormulaPrefix n p a = true ↔
          a = fun i : Fin n => p.getD i.1 false := by
        unfold matchesFormulaPrefix
        rw [List.all_eq_true]
        constructor
        · intro hall
          funext i
          have hi := hall i (List.mem_finRange i)
          have hlt : i.1 < p.length := by omega
          rw [List.getElem?_eq_getElem hlt] at hi
          simp only [beq_iff_eq] at hi
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          exact hi
        · intro heq
          subst heq
          intro i _
          have hlt : i.1 < p.length := by omega
          rw [List.getElem?_eq_getElem hlt]
          dsimp only
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          simp
      by_cases his : f.eval (fun i : Fin n => p.getD i.1 false) = true
      · simp only [his, ↓reduceIte, Option.mem_def, Option.some.injEq]
        constructor
        · rintro ⟨_, hm⟩; exact (hmatch.mp hm).symm
        · intro heq; subst heq; exact ⟨his, hmatch.mpr rfl⟩
      · simp only [his, ↓reduceIte, Option.mem_def, reduceCtorEq, iff_false]
        rintro ⟨ha, hm⟩
        rw [hmatch.mp hm] at ha
        exact his ha
    · have hgt : ¬(p.length ≤ n) := by omega
      simp [formulaWitnesses, formulaLeafWitness, hlen, hgt]
  child_depth := by
    intro p hd j
    simp only [List.length_append, List.length_singleton]
    omega
  child_disjoint := by
    intro p hd j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro a h1 h2
    have hlt : p.length < n := by omega
    unfold formulaWitnesses at h1 h2
    have hle1 : (p ++ [decide (j₁.1 = 1)]).length ≤ n := by simp; omega
    have hle2 : (p ++ [decide (j₂.1 = 1)]).length ≤ n := by simp; omega
    simp only [hle1, hle2, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true] at h1 h2
    let idx : Fin n := ⟨p.length, hlt⟩
    have hm1 := (List.all_eq_true.mp h1.2) idx (List.mem_finRange idx)
    have hm2 := (List.all_eq_true.mp h2.2) idx (List.mem_finRange idx)
    let xs1 := p ++ [decide (j₁.1 = 1)]
    let xs2 := p ++ [decide (j₂.1 = 1)]
    have hget1 : xs1[p.length]? = some (decide (j₁.1 = 1)) := by
      dsimp only [xs1]; rw [List.getElem?_append_right (le_refl _)]; simp
    have hget2 : xs2[p.length]? = some (decide (j₂.1 = 1)) := by
      dsimp only [xs2]; rw [List.getElem?_append_right (le_refl _)]; simp
    change (match xs1[idx.1]? with | none => true | some b => a idx == b) = true at hm1
    change (match xs2[idx.1]? with | none => true | some b => a idx == b) = true at hm2
    simp only [idx, hget1, hget2, beq_iff_eq] at hm1 hm2
    have hbj : decide (j₁.1 = 1) = decide (j₂.1 = 1) := hm1.symm.trans hm2
    apply hne
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  child_biUnion := by
    intro p hd
    have hlt : p.length < n := by omega
    ext a
    unfold formulaWitnesses
    have hle : p.length ≤ n := by omega
    have hle_c : ∀ j : Fin 2, (p ++ [decide (j.1 = 1)]).length ≤ n := fun j => by simp; omega
    simp only [hle, hle_c, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Bool.and_eq_true]
    constructor
    · rintro ⟨ha, hp⟩
      let idx : Fin n := ⟨p.length, hlt⟩
      let j : Fin 2 := if a idx then 1 else 0
      refine ⟨j, ha, ?_⟩
      unfold matchesFormulaPrefix
      rw [List.all_eq_true]
      intro i _
      let xs := p ++ [decide (j.1 = 1)]
      change (match xs[i.1]? with | none => true | some b => a i == b) = true
      by_cases hi : i.1 < p.length
      · have hget : xs[i.1]? = p[i.1]? := List.getElem?_append_left hi
        rw [hget]
        exact List.all_eq_true.mp hp i (List.mem_finRange i)
      · by_cases heq : i.1 = p.length
        · have hi_eq : i = idx := Fin.ext heq
          rw [hi_eq]
          have hget : xs[p.length]? = some (decide (j.1 = 1)) := by
            dsimp only [xs]; rw [List.getElem?_append_right (le_refl _)]; simp
          simp only [idx, hget, beq_iff_eq]
          change a idx = decide ((if a idx = true then (1 : Fin 2) else 0).1 = 1)
          cases a idx <;> rfl
        · have hgt : xs.length ≤ i.1 := by dsimp only [xs]; simp; omega
          rw [List.getElem?_eq_none hgt]
    · rintro ⟨j, ha, hp⟩
      refine ⟨ha, ?_⟩
      unfold matchesFormulaPrefix
      rw [List.all_eq_true]
      intro i _
      let xs := p ++ [decide (j.1 = 1)]
      by_cases hi : i.1 < p.length
      · have hget : xs[i.1]? = p[i.1]? := List.getElem?_append_left hi
        have hpi := List.all_eq_true.mp hp i (List.mem_finRange i)
        change (match xs[i.1]? with | none => true | some b => a i == b) = true at hpi
        rwa [hget] at hpi
      · rw [List.getElem?_eq_none (by omega)]

/-- Membership in the root witness set of `formulaWitnessTree f` is equivalent to `f.eval a = true`. -/
theorem mem_formulaWitnessTree_root {n : Nat} (f : PNP.FiniteSearch.Formula n)
    (a : Fin n → Bool) :
    a ∈ (formulaWitnessTree f).witnesses [] ↔ f.eval a = true := by
  unfold formulaWitnessTree formulaWitnesses matchesFormulaPrefix
  simp

/-- Positivity of `(formulaWitnessTree f).count []` is equivalent to satisfiability of `f`. -/
theorem formulaWitnessTree_count_pos_iff {n : Nat} (f : PNP.FiniteSearch.Formula n) :
    0 < (formulaWitnessTree f).count [] ↔ ∃ a : Fin n → Bool, f.eval a = true := by
  unfold SelfReducibleTree.count
  rw [Finset.card_pos]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (mem_formulaWitnessTree_root f a).mp ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (mem_formulaWitnessTree_root f a).mpr ha⟩

/-- **Live Bridge 2 (`jvv86_selfReduciblePSPACE_bridge`):**
Connects JVV86 downward self-reducible witness trees to `PNP.SelfReduciblePSPACE`:
1. On any existential `QBF` prefix `qs` (`∀ q ∈ qs, q = true`), positivity of the JVV86 witness
   tree count `0 < (formulaWitnessTree f).count []` is equivalent to `evalQBF qs f = true`, and
   every witness yields a valid root-to-leaf path whose reciprocal branch probabilities telescope
   to `(formulaWitnessTree f).count []`.
2. Contrasts the existential witness-tree regime (`SAT` / `#SAT`, where single branches certify
   truth and heavy-child telescoping counts all witnesses) with `SelfReduciblePSPACE`'s Bellman
   characterization (`passesQBFLocalTests_iff_correct`) and universal one-sided spoofing barrier
   (`universal_one_sided_spoofing_barrier`). -/
theorem jvv86_selfReduciblePSPACE_bridge :
    (∀ (qs : List Bool) (_ : ∀ q ∈ qs, q = true) (f : PNP.FiniteSearch.Formula qs.length),
      (0 < (formulaWitnessTree f).count [] ↔ PNP.SelfReduciblePSPACE.evalQBF qs f = true) ∧
      (∀ a, a ∈ (formulaWitnessTree f).witnesses [] →
        ∃ js : List (Fin (formulaWitnessTree f).branch),
          js.length ≤ qs.length ∧
          (formulaWitnessTree f).ValidWitnessPath [] js ∧
          ((formulaWitnessTree f).count [] : ℚ) =
            (formulaWitnessTree f).pathInvBranchProd [] js)) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (qs : List Bool), (∀ q ∈ qs, q = false) →
      ∀ (Q : List (PNP.FiniteSearch.Assignment qs.length)), Q.length < 2 ^ qs.length →
        ∃ s : PNP.FiniteSearch.Assignment qs.length,
          PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.avoidSecret s) = false ∧
          PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.tautFormula qs.length) = true) := by
  refine ⟨fun qs hq f => ⟨?_, ?_⟩,
    PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    fun qs hq Q hQ => ?_⟩
  · rw [formulaWitnessTree_count_pos_iff]
    constructor
    · rintro ⟨a, ha⟩
      exact PNP.SelfReduciblePSPACE.sat_one_branch_witness qs hq f a ha
    · intro hev
      induction qs with
      | nil =>
        refine ⟨Fin.elim0, ?_⟩
        simpa [PNP.SelfReduciblePSPACE.evalQBF] using hev
      | cons q qs' ih =>
        have hq0 : q = true := hq q (List.mem_cons_self)
        have hq' : ∀ q' ∈ qs', q' = true := fun q' hmem => hq q' (List.mem_cons_of_mem _ hmem)
        subst hq0
        simp only [PNP.SelfReduciblePSPACE.evalQBF, Bool.or_eq_true] at hev
        rcases hev with hf | ht
        · obtain ⟨a, ha⟩ := ih hq' (f.restrict false) hf
          refine ⟨Fin.cons false a, ?_⟩
          rwa [PNP.FiniteSearch.Formula.eval_restrict] at ha
        · obtain ⟨a, ha⟩ := ih hq' (f.restrict true) ht
          refine ⟨Fin.cons true a, ?_⟩
          rwa [PNP.FiniteSearch.Formula.eval_restrict] at ha
  · intro a ha
    obtain ⟨js, hlen, hval, _⟩ := (formulaWitnessTree f).exists_valid_path_of_mem [] ha
    have htel := (formulaWitnessTree f).telescoping_count_eq_prod_inv [] js hval
    have hdepth : (formulaWitnessTree f).depth [] = qs.length := by
      simp [formulaWitnessTree]
    exact ⟨js, by omega, hval, htel⟩
  · obtain ⟨s, h1, h2, _, _, _⟩ :=
      PNP.SelfReduciblePSPACE.universal_one_sided_spoofing_barrier qs hq Q hQ
    exact ⟨s, h1, h2⟩

/-- **Live Bridge 3 (`jvv86_constructiveKarpLipton_bridge`):**
Contrasts two fundamental applications of downward self-reducibility on `formulaWitnessTree`:
1. **Search-to-Decision (`ConstructiveKarpLipton`):** under `InPPoly satWord`,
   `circuitSelfReduce` descends the self-reduction tree with a Boolean decision oracle to collapse
   `evalPi2 n₁ n₂ φ` to `Σ₂` certificates, certifying `0 < (formulaWitnessTree (restrictMany φ u hu)).count []`
   for every `u`.
2. **Counting-to-Sampling (`JVV86`):** over any nonempty self-reducible tree `T`, `FPAUS` and
   `FPRAS` are mutually reducible with explicit polynomial query overhead. -/
theorem jvv86_constructiveKarpLipton_bridge :
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true →
        ∃ Cs : List PNP.OracleCircuit.Circuit,
          Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
          (∀ (m : Nat) (hm : m < Cs.length),
            (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
          ∀ (u : PNP.ConstructiveKarpLipton.Word) (hu : u.length = n₁),
            0 < (formulaWitnessTree (PNP.ConstructiveKarpLipton.restrictMany φ u hu)).count []) ∧
    (∀ {Node Witness : Type} [Fintype Witness] [DecidableEq Witness] [Nonempty Witness]
      (T : SelfReducibleTree Node Witness) (d : Nat) (_ : 1 ≤ d)
      (_ : ∀ x, T.depth x ≤ d) (_ : ∀ x, 0 < T.count x)
      {ε δ : ℚ} (_ : 0 < ε) (_ : ε ≤ 1) (_ : 0 < δ),
      (Nonempty (AlmostUniformSampler T (ε / (512 * (T.branch : ℚ) * (d : ℚ) ^ 2))) →
        Nonempty (ApproxCounter T ε δ)) ∧
      (Nonempty (ApproxCounter T (ε / (4 * (d : ℚ))) (ε / (2 * (T.branch : ℚ) * (d : ℚ)))) →
        Nonempty (AlmostUniformSampler T ε))) := by
  constructor
  · intro hPPoly
    obtain ⟨c, k, hck⟩ := PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2 hPPoly
    refine ⟨c, k, fun n₁ n₂ φ hpi2 => ?_⟩
    obtain ⟨Cs, hlen, hsz, hall⟩ := (hck n₁ n₂ φ).mp hpi2
    refine ⟨Cs, hlen, hsz, fun u hu => ?_⟩
    rw [formulaWitnessTree_count_pos_iff]
    exact ⟨fun i => PNP.OracleCircuit.lookup
        (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
          (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i,
      hall u hu⟩
  · intro Node Witness _ _ _ T d hd1 hdepth hne ε δ hε0 hε1 hδ
    exact jvv86_quantitative_count_sample_equiv T d hd1 hdepth hne hε0 hε1 hδ

end SelfReducibilityBridges

/-! ## Section 3: Bridges to `HardnessVsRandomnessNW` and `GrandBarrierSynthesis` -/

section DerandomizationAndGrandAtlas

/-- **Live Bridge 4 (`jvv86_hardnessVsRandomness_capp_bridge`):**
Unites two approximate-counting self-reduction paradigms side by side:
1. **Deterministic CAPP Method of Conditional Expectations (`HardnessVsRandomnessNW`):** splits
   `acceptCount (n + 1) P` additively on the first bit (`acceptCount_split_first`) and descends
   greedily via `condExpSearchB2` to find an accepting witness (`condExpSearchB2_spec`) and derive
   the hardness-vs-randomness synthesis (`hardness_vs_randomness_synthesis`).
2. **Randomized JVV (1986) Counting–Sampling Descent:** splits `T.count x` additively across
   children (`count_eq_sum_children`) and samples proportionally to approximate counts to achieve
   both TV closeness (`jvv_fpras_to_fpaus_tv`) and pointwise multiplicative closeness
   (`jvv_fpras_to_fpaus_multClose`). -/
theorem jvv86_hardnessVsRandomness_capp_bridge :
    (∀ (n : Nat) (P : (Fin (n + 1) → Bool) → Bool),
      PNP.HardnessVsRandomnessNW.acceptCount (n + 1) P =
        PNP.HardnessVsRandomnessNW.acceptCount n
          (fun v => P (PNP.HardnessVsRandomnessNW.consFinVec false v)) +
        PNP.HardnessVsRandomnessNW.acceptCount n
          (fun v => P (PNP.HardnessVsRandomnessNW.consFinVec true v))) ∧
    (∀ {s scale invErr : Nat} {est : PNP.NearMaxCircuitAndLinearBounds.B2Circuit → Nat},
      PNP.HardnessVsRandomnessNW.IsCAPPEstimatorB2 s scale invErr est →
      ∀ (N : Nat) (C : PNP.NearMaxCircuitAndLinearBounds.B2Circuit),
        C.WellFormed → C.varCount = N → C.size ≤ s →
        2 * N * 2 ^ N <
          PNP.HardnessVsRandomnessNW.acceptCount N (PNP.HardnessVsRandomnessNW.evalB2Fin C) *
            invErr →
        C.eval (PNP.HardnessVsRandomnessNW.condExpSearchB2 est N C) = true) ∧
    (∀ {Node Witness : Type} [Fintype Witness] [DecidableEq Witness] [Nonempty Witness]
      (T : SelfReducibleTree Node Witness) (detC : Node → ℚ) (hnn : ∀ y, 0 ≤ detC y)
      {ε : ℚ} (d : Nat) (_ : 1 ≤ d) (_ : 0 < ε) (_ : ε ≤ 1),
      (∀ y, MultClose (ε / (4 * (d : ℚ))) (T.count y : ℚ) (detC y)) →
      ∀ (x : Node) (_ : T.depth x ≤ d) (hc : 0 < T.count x),
        DistMultClose ε (jvvDetCounterSample T detC hnn d x) (T.unifWitness x hc) ∧
        tvDist (jvvDetCounterSample T detC hnn d x) (T.unifWitness x hc) ≤ ε / 2) :=
  ⟨PNP.HardnessVsRandomnessNW.acceptCount_split_first,
   fun hEst => PNP.HardnessVsRandomnessNW.condExpSearchB2_spec hEst,
   fun {_ _ _ _ _} T detC hnn {_} d hd1 hε0 hε1 hacc x hdx hc =>
     jvv_fpras_to_fpaus_multClose T detC hnn d hd1 hε0 hε1 hacc x hdx hc⟩

/-- **Unified JVV (1986) Grand Atlas Package:** bundles all four pillars of the JVV (1986)
formalization together with all five live published repository bridges. -/
structure CountSampleEquivJVV86AtlasPackage : Prop where
  -- Pillar 1: Direction 1 (`FPAUS → FPRAS`) with `O(b * d^3 / ε^2)` sampler calls and `≥ 3 / 4` success.
  fpaus_to_fpras_three_fourths :
    ∀ {Node Witness : Type} [Fintype Witness] [DecidableEq Witness] [Nonempty Witness]
      (T : SelfReducibleTree Node Witness) {ε ε' : ℚ}
      (S : AlmostUniformSampler T ε') (d : Nat),
      1 ≤ d → 0 < ε → ε ≤ 1 → 0 ≤ ε' →
      ε' ≤ ε / (512 * (T.branch : ℚ) * (d : ℚ) ^ 2) →
      ∀ (x : Node), T.depth x ≤ d → 0 < T.count x →
        (3 / 4 : ℚ) ≤
          probEvent (jvvWalkDist T S 1 (polyPathStageBSamples T.branch d ε)
            (singleSampleChild T) d x)
            (fun ω => decide (MultClose ε (T.count x : ℚ)
              (jvvCountEst T 1 (polyPathStageBSamples T.branch d ε)
                (singleSampleChild T) d x ω)))
  -- Pillar 2: Median-of-means amplification (`3 / 4 → 1 - δ` in `O(log(1 / δ))` rounds).
  median_amplification :
    ∀ {Node Witness : Type} [Fintype Witness] [DecidableEq Witness]
      {T : SelfReducibleTree Node Witness} {ε : ℚ}
      (C : ApproxCounter T ε (1 / 4)) (m : Nat) (x : Node),
      1 - (1 / 2 : ℚ) * (3 / 4 : ℚ) ^ m ≤
        @probEvent (Fin (2 * m + 1) → C.Ω x)
          (@Pi.instFintype (Fin (2 * m + 1)) (fun _ => C.Ω x) _ _ (fun _ => C.fintypeΩ x))
          (@iidDist (C.Ω x) (C.fintypeΩ x) (C.dist x) (2 * m + 1))
          (fun v => decide (MultClose ε (T.count x : ℚ)
            (ratMedian m (fun i => C.est x (v i)))))
  -- Pillar 3: Direction 2 (`FPRAS → FPAUS`) TV bound and unified `HasFPRAS ↔ HasFPAUS` equivalence.
  fpras_to_fpaus_and_equiv :
    (∀ {Node Witness : Type} [Fintype Witness] [DecidableEq Witness] [Nonempty Witness]
      (T : SelfReducibleTree Node Witness) {η δc : ℚ}
      (C : ApproxCounter T η δc),
      0 ≤ η → η ≤ 1 / 3 → 0 ≤ δc →
      ∀ (k : Nat) (x : Node), T.depth x ≤ k → (hc : 0 < T.count x) →
        tvDist (jvvSampleFromCounter T C k x) (T.unifWitness x hc) ≤
          (T.depth x : ℚ) * ((3 / 2 : ℚ) * η + (T.branch : ℚ) * δc)) ∧
    (∀ {R : PolyBalancedSelfReducible}
      {hnonemptyW : ∀ x, Nonempty (R.Witness x)}
      {hdepthAll : ∀ x y,
        @SelfReducibleTree.depth (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x) (R.tree x) y ≤
          R.depthBound.eval (R.size x) + 1}
      {hnonemptyAll : ∀ x y,
        0 < @SelfReducibleTree.count (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
          (R.tree x) y}
      (M : JVVPolyReductionModel R hnonemptyW hdepthAll hnonemptyAll),
      HasFPRAS M ↔ HasFPAUS M)
  -- Pillar 4: Exact `#P` uniform generation & multiplicative-to-exact rejection upgrade.
  exact_upgrade :
    (∀ {Node Witness : Type} [Fintype Witness] [DecidableEq Witness] [Nonempty Witness]
      (T : SelfReducibleTree Node Witness) (k : Nat) (x : Node),
      T.depth x ≤ k → (hc : 0 < T.count x) →
        tvDist (jvvDetCounterSample T (fun y => (T.count y : ℚ))
          (fun _ => Nat.cast_nonneg _) k x) (T.unifWitness x hc) = 0) ∧
    (∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
      (Q : RatDist α) {ε : ℚ} (hε1 : ε < 1), DistMultClose ε Q (unifOn S hS) →
      let acc : α → ℚ := fun w => if w ∈ S then ((1 - ε) / (S.card : ℚ)) / Q.p w else 0
      acceptProb Q acc = 1 - ε ∧
      ∃ hpos : 0 < acceptProb Q acc,
        condAcceptDist Q acc (fun w => by
          dsimp only [acc]
          split_ifs
          · exact div_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Q.nonneg w)
          · exact le_rfl) hpos = unifOn S hS)
  -- Pillar 5: Verified combinatorial non-vacuity (`K_{3, 3}`, `C_4`) & heavy-child sharpness.
  concrete_witnesses_and_sharpness :
    k33MatchingTree.count [] = 6 ∧
    c4IndSetTree.count [] = 7 ∧
    (∀ d N : Nat,
      2 * N ≤ 2 ^ d →
      have hc : 0 < (skewedTree d).count [] := by
        rw [(skewedTree_counts d).2.2]; exact Nat.succ_pos _
      (1 / 2 : ℚ) ≤
        probEvent (iidDist ((skewedTree d).unifWitness [] hc) N)
          (fun v => decide (empiricalChildFreq (skewedTree d) [] (skewedChild1 d) N v = 0)))
  -- Bridge 1: Exact `NisanZuckermanExtractorCore` TV & distinguisher bridge.
  nz_bridge :
    ∀ {Node Witness : Type} [Fintype Witness] [DecidableEq Witness]
      (T : SelfReducibleTree Node Witness) {ε : ℚ}
      (S : AlmostUniformSampler T ε) (x : Node) (hc : 0 < T.count x),
      PNP.NisanZuckermanExtractorCore.tvDist (jvvDistToNZ (S.sample x hc))
        (jvvDistToNZ (T.unifWitness x hc)) ≤ ε
  -- Bridges 2–4: `SelfReduciblePSPACE`, `ConstructiveKarpLipton`, `HardnessVsRandomnessNW`,
  -- and `GrandBarrierSynthesis` constructive lower-bound foundation.
  complexity_atlas_bridges :
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true →
        ∃ Cs : List PNP.OracleCircuit.Circuit,
          Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
          (∀ (m : Nat) (hm : m < Cs.length),
            (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
          ∀ (u : PNP.ConstructiveKarpLipton.Word) (hu : u.length = n₁),
            0 < (formulaWitnessTree (PNP.ConstructiveKarpLipton.restrictMany φ u hu)).count []) ∧
    (∀ (n : Nat) (P : (Fin (n + 1) → Bool) → Bool),
      PNP.HardnessVsRandomnessNW.acceptCount (n + 1) P =
        PNP.HardnessVsRandomnessNW.acceptCount n
          (fun v => P (PNP.HardnessVsRandomnessNW.consFinVec false v)) +
        PNP.HardnessVsRandomnessNW.acceptCount n
          (fun v => P (PNP.HardnessVsRandomnessNW.consFinVec true v))) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang

/-- **Closed Grand Atlas Theorem (`count_sample_equiv_jvv86_grand_atlas`):**
Instantiates `CountSampleEquivJVV86AtlasPackage` with zero assumptions, uniting all JVV (1986)
theorems, concrete combinatorial witnesses, sharpness bounds, and all five live bridges. -/
theorem count_sample_equiv_jvv86_grand_atlas : CountSampleEquivJVV86AtlasPackage where
  fpaus_to_fpras_three_fourths := fun {_ _ _ _ _} T {_ _} S d hd1 hε0 hε1 hε'0 hε'_le x hdx hc =>
    jvv_fpaus_to_fpras_poly_calls T S d hd1 hε0 hε1 hε'0 hε'_le x hdx hc
  median_amplification := fun {_ _ _ _ _ _} C m x => median_of_means_amplification C m x
  fpras_to_fpaus_and_equiv :=
    ⟨fun {_ _ _ _ _} T {_ _} C hη0 hη hδ0 k x hdk hc =>
      jvv_fpras_to_fpaus_tv T C hη0 hη hδ0 k x hdk hc,
     fun {_ _ _ _} M => jvv86_count_sample_equiv M⟩
  exact_upgrade :=
    ⟨fun {_ _ _ _ _} T k x hdx hc => (exactCounter_gives_exactUniform T k x hdx hc).2,
     fun {_ _ _} S hS Q {_} hε1 hmult => by
       obtain ⟨_, hacc, _, hpos, heq⟩ := multUniform_rejection_exact_uniform S hS Q hε1 hmult
       exact ⟨hacc, hpos, heq⟩⟩
  concrete_witnesses_and_sharpness :=
    ⟨k33MatchingTree_verified.1,
     c4IndSetTree_verified.1,
     fun d N hN => (skewedTree_light_child_needs_exp_samples d N).2.2.2 hN⟩
  nz_bridge := fun {_ _ _ _} T {_} S x hc => (jvv_fpaus_nz_distinguisher_bound T S x hc).1
  complexity_atlas_bridges :=
    ⟨jvv86_selfReduciblePSPACE_bridge.2.1,
     jvv86_constructiveKarpLipton_bridge.1,
     jvv86_hardnessVsRandomness_capp_bridge.1,
     PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

end DerandomizationAndGrandAtlas

end PNP.CountSampleEquivJVV86Atlas
