/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DeanGoemansVondrakStochasticKnapsackCore
import PNP.GuptaNagarajanOuterInnerProbingCRSCore
import PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem
import PNP.ContentionResolutionSubmodularCore
import PNP.MeasuredContinuousGreedyMatroidCore
import PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Prefix-Closed Multi-Value Submodular Probing & Stochastic Adaptivity-Gap Frontier Atlas

This **zero-direct-`Mathlib.*`** module proves the tight `2` (`2 - 2^{-d}`) prefix-closed
multi-value monotone submodular probing adaptivity-gap theory and unifies the entire six-paper
stochastic probing adaptivity-gap frontier across all four modules:

1. **Prefix-Closed Multi-Value Monotone Submodular Probing (`Section 1`):**
   - Formalizes multi-value independent probing distributions `MultiValProbInst n m` and
     duplicate-free adaptive probing trees `MultiValTree n m` over arbitrary prefix-closed
     constraint families (`Gupta–Nagarajan–Singla '16`, `doi:10.1137/1.9781611974331.ch120`;
     `Gupta–Nagarajan–Singla '17`, `doi:10.1137/1.9781611974782.111`; and
     `Bradač–Singla–Žužić '19`, *LIPIcs Vol. 145 (APPROX/RANDOM 2019), Art. 49*, pp. 49:1–49:21,
     `https://drops.dagstuhl.de/opus/volltexte/2019/11264/`).
   - Proves the exact **Tight `≤ 2` Adaptivity-Gap Theorem**
     (`bsz19_gns17_prefix_closed_adaptivity_gap_le_two`) by direct structural induction on
     `MultiValTree` via the stem-by-stem tree-sampling algorithm `stemAlgVal` and finite
     path averaging: for every prefix-closed family, every nonnegative monotone submodular
     multi-value objective `f`, and every valid adaptive tree `T`, there exists a single
     deterministic valid root-to-leaf path `L` of `T` satisfying
     `adapVal inst T f ≤ 2 * nonAdapPathVal inst L f`.
   - Contrasts submodular probing against **Additive Independence (`gap = 1`)**
     (`gns16_additive_prefix_closed_gap_one`), proving `adapVal inst T f = stemAlgVal inst T f`
     identically for every additive objective and certifying the exact rational witness
     `83 / 15 == 83 / 15` (`witness_additive_83_15_identity`).

2. **BSZ '19 Matching `2` (`2 - 2^{-d}`) Finite-DAG Lower Bound & `9 / 7 ≤ 2` Witness
   (`Section 2`):**
   - Formalizes the Bradač–Singla–Žužić '19 prefix-closed column-coverage DAG on `{(k, l) : k + l < r}`
     with active probability `ε ∈ (0, 1)` and column weights `(1 - ε)^k`.
   - Proves that EVERY non-adaptive root-to-leaf path of length `r` achieves the exact same
     expected value `1 - (1 - ε)^r` (`bsz19_dag_all_nonadap_paths_eq`), while the adaptive policy
     achieves the exact closed form `(2 - ε) - (2 - ε + r * ε) * (1 - ε)^r`
     (`bsz19_dag_adapVal_closed_form`).
   - Certifies:
     - the concrete `r = 3, ε = 1 / 2` finite-DAG witness (`Adap = 9 / 8`, every non-adaptive
       path `= 7 / 8`, exact ratio `9 / 7 ≤ 2`, `bsz19_9_7_dag_witness`),
     - the asymptotic `2 - 2^{-d}` family (`bsz19_two_sub_inv_two_pow_tight`), and
     - tightness of the constant `2` (`bsz19_tight_two_lower_bound`).

3. **Four-Pillar Unified Adaptivity-Gap Atlas & Live `PNP` Bridges (`Sections 3–5`):**
   - Synthesizes:
     - **Pillar 1 (`DeanGoemansVondrakStochasticKnapsackCore`):** Dean–Goemans–Vondrák '08
       (`doi:10.1287/moor.1080.0330`) effective-value LP truncation guard (`100 >> 4` raw-value
       blowup counterexample), `≤ 4` adaptivity gap, and `71 / 64 > 1` strict separation witness.
     - **Pillar 2 (`GuptaNagarajanOuterInnerProbingCRSCore` + `ContentionResolutionSubmodularCore`):**
       Gupta–Nagarajan '13 (`doi:10.1007/978-3-642-36694-9_18`) outer/inner `(ℐ_out, ℐ_in)`
       probing via ordered CRS + Dominance Lemma (`2 (k_out + k_in)` and `4 (k_out + k_in)` gaps,
       `7 / 6 > 1` witness).
     - **Pillar 3 (`AsadpourNazerzadehSubmodularMatroidGapTheorem` +
       `MeasuredContinuousGreedyMatroidCore`):** Asadpour–Nazerzadeh '16
       (`doi:10.1287/mnsc.2015.2254`) tight `e / (e - 1)` matroid submodular adaptivity gap via
       multilinear ODE + compactness pipage rounding, asymptotic `e / (e - 1)` tightness family,
       and `29 / 24 > 1` witness.
     - **Pillar 4 (Prefix-Closed `2` / `2 - 2^{-d}` vs. Additive `1` & `DBIPW` Bridge):**
       GNS '16/'17 & BSZ '19 tight `2` frontier bridged to live
       `PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem` (`adaptive_vs_nonadaptive_phase_transition` and
       `adaptive_phase_transition_concrete_witnesses`).
   - Fences all stochastic-probing adaptivity gaps and information-theoretic query bounds off
     from unrelativized Boolean circuit or proof-complexity separations via `AlgebrizationBarrier`,
     `NaturalProofsBarrier`, and `PichVTC0AndVNC1Unprovability`.

4. **Strictly Isolated Peano-Conditional Grand Barrier Capstone (`Section 6`):**
   - `stochastic_probing_grand_barrier_peano_capstone` is the **sole** declaration across all
     four modules assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## References

- Brian C. Dean, Michel X. Goemans, and Jan Vondrák (2008), *"Approximating the Stochastic
  Knapsack Problem: The Benefit of Adaptivity"*, *Mathematics of Operations Research*
  33(4):945–964, `doi:10.1287/moor.1080.0330`.
- Anupam Gupta and Viswanath Nagarajan (2013), *"A Stochastic Probing Problem with
  Applications"*, *IPCO 2013*, LNCS, pp. 205–216, `doi:10.1007/978-3-642-36694-9_18`.
- Arash Asadpour and Hamid Nazerzadeh (2016), *"Maximizing Stochastic Monotone Submodular
  Functions"*, *Management Science* 62(8):2374–2391, `doi:10.1287/mnsc.2015.2254`.
- Anupam Gupta, Viswanath Nagarajan, and Sahil Singla (2016), *"Algorithms and Adaptivity Gaps
  for Stochastic Probing"*, *SODA 2016*, pp. 1731–1747, `doi:10.1137/1.9781611974331.ch120`.
- Anupam Gupta, Viswanath Nagarajan, and Sahil Singla (2017), *"Adaptivity Gaps for Stochastic
  Probing: Submodular and XOS Functions"*, *SODA 2017*, pp. 1688–1702,
  `doi:10.1137/1.9781611974782.111`.
- Domagoj Bradač, Sahil Singla, and Goran Žužić (2019), *"(Near) Optimal Adaptivity Gaps for
  Stochastic Multi-Value Probing"*, *LIPIcs Vol. 145 (APPROX/RANDOM 2019), Art. 49*,
  pp. 49:1–49:21, `https://drops.dagstuhl.de/opus/volltexte/2019/11264/`.
-/

set_option autoImplicit false

namespace PNP.PrefixClosedSubmodularProbingAdaptivityAtlas

open scoped BigOperators Classical
open Finset

noncomputable section

/-! ## Section 1: Prefix-Closed Multi-Value Submodular Probing (`≤ 2`) & Additive Identity (`= 1`) -/

section MultiValueProbing

/-- Finite independent multi-value probing distribution over `n` elements, each taking values
in `Fin m` according to `prob i`. -/
structure MultiValProbInst (n m : ℕ) where
  prob : Fin n → Fin m → ℝ
  prob_nonneg : ∀ i s, 0 ≤ prob i s
  prob_sum : ∀ i, ∑ s : Fin m, prob i s = 1

/-- Adaptive multi-value probing decision tree over `Fin n` with branching factor `Fin m`. -/
inductive MultiValTree (n m : ℕ) where
  | leaf : MultiValTree n m
  | node (e : Fin n) (ch : Fin m → MultiValTree n m) : MultiValTree n m

/-- Duplicate-free invariant: no element is probed twice along any root-to-leaf path. -/
def MultiValTree.NoDup {n m : ℕ} : Finset (Fin n) → MultiValTree n m → Prop
  | _, .leaf => True
  | tried, .node e ch => e ∉ tried ∧ ∀ s : Fin m, (ch s).NoDup (insert e tried)

/-- Prefix-closed feasibility invariant: starting from already-probed prefix `pref`, every
root-to-leaf sequence probed by `T` lies in the prefix-closed constraint family `ℱ`. -/
def MultiValTree.ValidIn {n m : ℕ} (ℱ : List (Fin n) → Prop) :
    List (Fin n) → MultiValTree n m → Prop
  | pref, .leaf => ℱ pref
  | pref, .node e ch => ℱ (pref ++ [e]) ∧ ∀ s : Fin m, (ch s).ValidIn ℱ (pref ++ [e])

/-- Root-to-leaf path membership predicate for `MultiValTree`. -/
def MultiValTree.IsPath {n m : ℕ} : MultiValTree n m → List (Fin n) → Prop
  | .leaf, L => L = []
  | .node e ch, L => ∃ s : Fin m, ∃ rest : List (Fin n), L = e :: rest ∧ (ch s).IsPath rest

/-- Every root-to-leaf path of a `ValidIn ℱ pref` tree satisfies `ℱ (pref ++ L)`. -/
lemma MultiValTree.isPath_validIn {n m : ℕ} {ℱ : List (Fin n) → Prop} :
    ∀ {T : MultiValTree n m} {pref L : List (Fin n)},
      T.ValidIn ℱ pref → T.IsPath L → ℱ (pref ++ L)
  | .leaf, pref, L, hv, hp => by
      subst hp; simpa [MultiValTree.ValidIn] using hv
  | .node e ch, pref, L, hv, hp => by
      rcases hp with ⟨s, rest, rfl, hrest⟩
      have hsub := MultiValTree.isPath_validIn (hv.2 s) hrest
      simpa [List.append_assoc] using hsub

/-- Every root-to-leaf path of a `NoDup tried` tree is `Nodup` and disjoint from `tried`. -/
lemma MultiValTree.isPath_noDup {n m : ℕ} :
    ∀ {T : MultiValTree n m} {tried : Finset (Fin n)} {L : List (Fin n)},
      T.NoDup tried → T.IsPath L → L.Nodup ∧ ∀ x ∈ L, x ∉ tried
  | .leaf, _, L, _, hp => by
      subst hp; exact ⟨List.nodup_nil, by simp⟩
  | .node e ch, tried, L, hnd, hp => by
      rcases hp with ⟨s, rest, rfl, hrest⟩
      obtain ⟨hnd_r, hdisj_r⟩ := MultiValTree.isPath_noDup (hnd.2 s) hrest
      refine ⟨List.nodup_cons.mpr ⟨fun he_r => hdisj_r e he_r (Finset.mem_insert_self e tried),
        hnd_r⟩, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact hnd.1
      · exact fun hxt => hdisj_r x hxr (Finset.mem_insert_of_mem hxt)

/-- Nonnegative monotone submodular objective on realized multi-value sets
`Finset (Fin n × Fin m)`. -/
def IsNonnegMonotoneSubmodMV {n m : ℕ} (f : Finset (Fin n × Fin m) → ℝ) : Prop :=
  (∀ S, 0 ≤ f S) ∧
  (∀ ⦃S T⦄, S ⊆ T → f S ≤ f T) ∧
  (∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T)

/-- Contraction monotonicity for monotone submodular multi-value objectives:
if `A ⊆ B`, then `f (B ∪ C) - f B ≤ f (A ∪ C) - f A` for every `C`. -/
lemma mv_contract_antitone {n m : ℕ} {f : Finset (Fin n × Fin m) → ℝ}
    (hf : IsNonnegMonotoneSubmodMV f) {A B : Finset (Fin n × Fin m)} (hAB : A ⊆ B)
    (C : Finset (Fin n × Fin m)) :
    f (B ∪ C) - f B ≤ f (A ∪ C) - f A := by
  have h1 := hf.2.2 B (A ∪ C)
  have hu : B ∪ (A ∪ C) = B ∪ C := by
    ext x; simp only [Finset.mem_union]
    constructor
    · rintro (hB | hA | hC)
      · exact Or.inl hB
      · exact Or.inl (hAB hA)
      · exact Or.inr hC
    · rintro (hB | hC)
      · exact Or.inl hB
      · exact Or.inr (Or.inr hC)
  have hi_sub : A ⊆ B ∩ (A ∪ C) := fun x hxA =>
    Finset.mem_inter.mpr ⟨hAB hxA, Finset.mem_union_left C hxA⟩
  have hmono : f A ≤ f (B ∩ (A ∪ C)) := hf.2.1 hi_sub
  rw [hu] at h1
  linarith

/-- Contracting a monotone submodular objective `f` by any set `A` yields a normalized (`g ∅ = 0`)
nonnegative monotone submodular objective `g B := f (A ∪ B) - f A`. -/
lemma mv_contract_props {n m : ℕ} {f : Finset (Fin n × Fin m) → ℝ}
    (hf : IsNonnegMonotoneSubmodMV f) (A : Finset (Fin n × Fin m)) :
    IsNonnegMonotoneSubmodMV (fun B => f (A ∪ B) - f A) ∧
      (fun B => f (A ∪ B) - f A) ∅ = 0 := by
  refine ⟨⟨fun B => sub_nonneg.mpr (hf.2.1 Finset.subset_union_left),
    fun S T hST => sub_le_sub_right (hf.2.1 (Finset.union_subset_union_right hST)) (f A),
    fun S T => ?_⟩, by simp⟩
  have hu : A ∪ (S ∪ T) = (A ∪ S) ∪ (A ∪ T) := by ext x; simp; tauto
  have hi : A ∪ (S ∩ T) = (A ∪ S) ∩ (A ∪ T) := by ext x; simp; tauto
  have hsub := hf.2.2 (A ∪ S) (A ∪ T)
  dsimp only
  rw [hu, hi]
  linarith

/-- Expected adaptive value `adapVal inst T f` of running `T` against independent draws from
`inst.prob`. -/
def adapVal {n m : ℕ} (inst : MultiValProbInst n m) :
    MultiValTree n m → (Finset (Fin n × Fin m) → ℝ) → ℝ
  | .leaf, f => f ∅
  | .node e ch, f =>
      ∑ s : Fin m, inst.prob e s * adapVal inst (ch s) (fun B => f (insert (e, s) B))

/-- Expected value `stemAlgVal inst T f` of the BSZ '19 / GNS '17 non-adaptive stem-sampling
algorithm: samples an independent hallucinated path `s` down `T` and evaluates it against
independent true outcomes `r`. -/
def stemAlgVal {n m : ℕ} (inst : MultiValProbInst n m) :
    MultiValTree n m → (Finset (Fin n × Fin m) → ℝ) → ℝ
  | .leaf, f => f ∅
  | .node e ch, f =>
      ∑ s : Fin m, inst.prob e s *
        ∑ r : Fin m, inst.prob e r * stemAlgVal inst (ch s) (fun B => f (insert (e, r) B))

/-- Expected value `nonAdapPathVal inst L f` of probing a fixed non-adaptive list `L` against
independent draws from `inst.prob`. -/
def nonAdapPathVal {n m : ℕ} (inst : MultiValProbInst n m) :
    List (Fin n) → (Finset (Fin n × Fin m) → ℝ) → ℝ
  | [], f => f ∅
  | e :: rest, f =>
      ∑ r : Fin m, inst.prob e r * nonAdapPathVal inst rest (fun B => f (insert (e, r) B))

/-- Constant shift linearity for `adapVal`: adding constant `c` shifts `adapVal` by `c`. -/
lemma adapVal_add_const {n m : ℕ} (inst : MultiValProbInst n m) :
    ∀ (T : MultiValTree n m) (f : Finset (Fin n × Fin m) → ℝ) (c : ℝ),
      adapVal inst T (fun B => c + f B) = c + adapVal inst T f
  | .leaf, _, _ => rfl
  | .node e ch, f, c => by
      simp only [adapVal]
      have hterm : ∀ s : Fin m,
          adapVal inst (ch s) (fun B => c + f (insert (e, s) B)) =
            c + adapVal inst (ch s) (fun B => f (insert (e, s) B)) :=
        fun s => adapVal_add_const inst (ch s) (fun B => f (insert (e, s) B)) c
      simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, inst.prob_sum e, one_mul]

/-- Constant shift linearity for `stemAlgVal`: adding constant `c` shifts `stemAlgVal` by `c`. -/
lemma stemAlgVal_add_const {n m : ℕ} (inst : MultiValProbInst n m) :
    ∀ (T : MultiValTree n m) (f : Finset (Fin n × Fin m) → ℝ) (c : ℝ),
      stemAlgVal inst T (fun B => c + f B) = c + stemAlgVal inst T f
  | .leaf, _, _ => rfl
  | .node e ch, f, c => by
      simp only [stemAlgVal]
      have hterm : ∀ s r : Fin m,
          stemAlgVal inst (ch s) (fun B => c + f (insert (e, r) B)) =
            c + stemAlgVal inst (ch s) (fun B => f (insert (e, r) B)) :=
        fun s r => stemAlgVal_add_const inst (ch s) (fun B => f (insert (e, r) B)) c
      simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, inst.prob_sum e, one_mul]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, inst.prob_sum e, one_mul]

/-- Monotonicity of `adapVal` in the objective `f`. -/
lemma adapVal_mono {n m : ℕ} (inst : MultiValProbInst n m) :
    ∀ (T : MultiValTree n m) {f g : Finset (Fin n × Fin m) → ℝ},
      (∀ B, f B ≤ g B) → adapVal inst T f ≤ adapVal inst T g
  | .leaf, _, _, hfg => hfg ∅
  | .node e ch, _, _, hfg =>
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (adapVal_mono inst (ch s) fun B => hfg (insert (e, s) B)) (inst.prob_nonneg e s)

/-- Monotonicity of `stemAlgVal` in the objective `f`. -/
lemma stemAlgVal_mono {n m : ℕ} (inst : MultiValProbInst n m) :
    ∀ (T : MultiValTree n m) {f g : Finset (Fin n × Fin m) → ℝ},
      (∀ B, f B ≤ g B) → stemAlgVal inst T f ≤ stemAlgVal inst T g
  | .leaf, _, _, hfg => hfg ∅
  | .node e ch, _, _, hfg =>
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
          (stemAlgVal_mono inst (ch s) fun B => hfg (insert (e, r) B)) (inst.prob_nonneg e r))
        (inst.prob_nonneg e s)

/-- Finite averaging over `stemAlgVal`: for every tree `T` and objective `f`, there exists a
deterministic root-to-leaf path `L` of `T` achieving `stemAlgVal inst T f ≤ nonAdapPathVal inst L f`. -/
lemma exists_path_ge_stemAlgVal {n m : ℕ} (inst : MultiValProbInst n m) :
    ∀ (T : MultiValTree n m) (f : Finset (Fin n × Fin m) → ℝ),
      ∃ L : List (Fin n), T.IsPath L ∧ stemAlgVal inst T f ≤ nonAdapPathVal inst L f
  | .leaf, _ => ⟨[], rfl, le_rfl⟩
  | .node e ch, f => by
      -- For each branch `s : Fin m`, the weighted sub-objective `g_s B := ∑ r, prob e r * f (insert (e, r) B)`
      -- satisfies `stemAlgVal (ch s) g_s = ∑ r, prob e r * stemAlgVal (ch s) (f ∘ insert (e, r))`!
      have hstem_lin : ∀ (U : MultiValTree n m) (h : Fin m → Finset (Fin n × Fin m) → ℝ),
          ∑ r : Fin m, inst.prob e r * stemAlgVal inst U (h r) =
            stemAlgVal inst U (fun B => ∑ r : Fin m, inst.prob e r * h r B) := by
        intro U
        induction U with
        | leaf => intro h; rfl
        | node e' ch' ih =>
            intro h
            simp only [stemAlgVal]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r' _ => ?_
            rw [← ih s' (fun r B => h r (insert (e', r') B))]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
      have hpath_lin : ∀ (L : List (Fin n)) (h : Fin m → Finset (Fin n × Fin m) → ℝ),
          ∑ r : Fin m, inst.prob e r * nonAdapPathVal inst L (h r) =
            nonAdapPathVal inst L (fun B => ∑ r : Fin m, inst.prob e r * h r B) := by
        intro L
        induction L with
        | nil => intro h; rfl
        | cons e' rest ih =>
            intro h
            simp only [nonAdapPathVal]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r' _ => ?_
            rw [← ih (fun r B => h r (insert (e', r') B))]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
      -- Pick a branch `sStar : Fin m` maximizing `∑ r, prob e r * stemAlgVal (ch s) (f ∘ insert (e, r))`.
      have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hsum := inst.prob_sum e
        rw [h] at hsum; norm_num at hsum
      let branchVal : Fin m → ℝ := fun s =>
        ∑ r : Fin m, inst.prob e r * stemAlgVal inst (ch s) (fun B => f (insert (e, r) B))
      obtain ⟨sStar, _, hsMax⟩ := Finset.exists_max_image Finset.univ branchVal hm_ne
      have hge_avg : stemAlgVal inst (.node e ch) f ≤ branchVal sStar := by
        calc stemAlgVal inst (.node e ch) f
            = ∑ s : Fin m, inst.prob e s * branchVal s := rfl
          _ ≤ ∑ s : Fin m, inst.prob e s * branchVal sStar :=
              Finset.sum_le_sum fun s _ =>
                mul_le_mul_of_nonneg_left (hsMax s (Finset.mem_univ s)) (inst.prob_nonneg e s)
          _ = (∑ s : Fin m, inst.prob e s) * branchVal sStar := (Finset.sum_mul ..).symm
          _ = branchVal sStar := by rw [inst.prob_sum e, one_mul]
      let g : Finset (Fin n × Fin m) → ℝ := fun B => ∑ r : Fin m, inst.prob e r * f (insert (e, r) B)
      obtain ⟨rest, hrestP, hrestVal⟩ := exists_path_ge_stemAlgVal inst (ch sStar) g
      refine ⟨e :: rest, ⟨sStar, rest, rfl, hrestP⟩, ?_⟩
      have hb_eq : branchVal sStar = stemAlgVal inst (ch sStar) g :=
        hstem_lin (ch sStar) (fun r B => f (insert (e, r) B))
      have hp_eq : nonAdapPathVal inst (e :: rest) f = nonAdapPathVal inst rest g :=
        hpath_lin rest (fun r B => f (insert (e, r) B))
      linarith

/-- Core 6-line inductive proof of the BSZ '19 / GNS '17 factor-`2` adaptivity gap for normalized
(`f ∅ = 0`) nonnegative monotone submodular multi-value objectives. -/
lemma adapVal_le_two_stemAlgVal_zero {n m : ℕ} (inst : MultiValProbInst n m) :
    ∀ (T : MultiValTree n m) (f : Finset (Fin n × Fin m) → ℝ),
      IsNonnegMonotoneSubmodMV f → f ∅ = 0 →
      adapVal inst T f ≤ 2 * stemAlgVal inst T f
  | .leaf, f, _, h0 => by simp [adapVal, stemAlgVal, h0]
  | .node e ch, f, hf, h0 => by
      simp only [adapVal, stemAlgVal]
      have hpair : ∀ s r : Fin m,
          adapVal inst (ch s) (fun B => f (insert (e, s) B)) ≤
            f {(e, s)} + f {(e, r)} +
              2 * stemAlgVal inst (ch s) (fun B => f (insert (e, r) B) - f {(e, r)}) := by
        intro s r
        let A : Finset (Fin n × Fin m) := {(e, s), (e, r)}
        have hcontr := mv_contract_props hf A
        -- Step 1: Monotonicity lifts `insert (e, s) B` to `A ∪ B`.
        have h1 : adapVal inst (ch s) (fun B => f (insert (e, s) B)) ≤
            f A + adapVal inst (ch s) (fun B => f (A ∪ B) - f A) := by
          rw [← adapVal_add_const inst (ch s)]
          refine adapVal_mono inst (ch s) fun B => ?_
          have hsub : insert (e, s) B ⊆ A ∪ B := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxB
            · exact Finset.mem_union_left B (Finset.mem_insert_self _ _)
            · exact Finset.mem_union_right A hxB
          linarith [hf.2.1 hsub]
        -- Step 2: Submodularity with `f ∅ = 0` bounds `f A ≤ f {(e, s)} + f {(e, r)}`.
        have h2 : f A ≤ f {(e, s)} + f {(e, r)} := by
          have hsub := hf.2.2 ({(e, s)} : Finset (Fin n × Fin m)) {(e, r)}
          have hu : ({(e, s)} : Finset (Fin n × Fin m)) ∪ {(e, r)} = A := by ext x; simp [A]
          have hnn : 0 ≤ f (({(e, s)} : Finset (Fin n × Fin m)) ∩ {(e, r)}) := hf.1 _
          rw [hu] at hsub; linarith
        -- Step 3: Induction hypothesis on `ch s` and normalized contracted objective `f_A`.
        have h3 := adapVal_le_two_stemAlgVal_zero inst (ch s) (fun B => f (A ∪ B) - f A)
          hcontr.1 hcontr.2
        -- Step 4: Submodular contraction monotonicity `f_A(B) ≤ f_{(e, r)}(B)`.
        have h4 : stemAlgVal inst (ch s) (fun B => f (A ∪ B) - f A) ≤
            stemAlgVal inst (ch s) (fun B => f (insert (e, r) B) - f {(e, r)}) := by
          refine stemAlgVal_mono inst (ch s) fun B => ?_
          have hsubA : ({(e, r)} : Finset (Fin n × Fin m)) ⊆ A := fun x hx => by
            rw [Finset.mem_singleton.mp hx]; simp [A]
          have hcm := mv_contract_antitone hf hsubA B
          have hu : ({(e, r)} : Finset (Fin n × Fin m)) ∪ B = insert (e, r) B := by ext x; simp
          rwa [hu] at hcm
        linarith
      -- Average `hpair s r` over `r ~ inst.prob e` and `s ~ inst.prob e`.
      have havg :
          ∑ s : Fin m, inst.prob e s *
            ∑ r : Fin m, inst.prob e r * adapVal inst (ch s) (fun B => f (insert (e, s) B)) ≤
          ∑ s : Fin m, inst.prob e s *
            ∑ r : Fin m, inst.prob e r *
              (f {(e, s)} + f {(e, r)} +
                2 * stemAlgVal inst (ch s) (fun B => f (insert (e, r) B) - f {(e, r)})) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hpair s r) (inst.prob_nonneg e r))
          (inst.prob_nonneg e s)
      have hlhs :
          ∑ s : Fin m, inst.prob e s *
            ∑ r : Fin m, inst.prob e r * adapVal inst (ch s) (fun B => f (insert (e, s) B)) =
          ∑ s : Fin m, inst.prob e s * adapVal inst (ch s) (fun B => f (insert (e, s) B)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_mul, inst.prob_sum e, one_mul]
      have hrhs :
          ∑ s : Fin m, inst.prob e s *
            ∑ r : Fin m, inst.prob e r *
              (f {(e, s)} + f {(e, r)} +
                2 * stemAlgVal inst (ch s) (fun B => f (insert (e, r) B) - f {(e, r)})) =
          2 * ∑ s : Fin m, inst.prob e s *
            ∑ r : Fin m, inst.prob e r * stemAlgVal inst (ch s) (fun B => f (insert (e, r) B)) := by
        -- Expand `stemAlgVal (ch s) (f (insert (e, r) B) - f {(e, r)}) = stemAlgVal ... - f {(e, r)}`.
        have hshift : ∀ s r : Fin m,
            f {(e, r)} + stemAlgVal inst (ch s) (fun B => f (insert (e, r) B) - f {(e, r)}) =
              stemAlgVal inst (ch s) (fun B => f (insert (e, r) B)) := by
          intro s r
          rw [← stemAlgVal_add_const inst (ch s)]
          congr 1; funext B; ring
        have h1 :
            ∑ s : Fin m, inst.prob e s *
              ∑ r : Fin m, inst.prob e r *
                (f {(e, s)} + f {(e, r)} +
                  2 * stemAlgVal inst (ch s) (fun B => f (insert (e, r) B) - f {(e, r)})) =
            (∑ s : Fin m, inst.prob e s * f {(e, s)}) +
            (∑ r : Fin m, inst.prob e r * f {(e, r)}) +
            2 * ∑ s : Fin m, inst.prob e s *
              ∑ r : Fin m, inst.prob e r *
                stemAlgVal inst (ch s) (fun B => f (insert (e, r) B) - f {(e, r)}) := by
          have hexp : ∀ s : Fin m,
              ∑ r : Fin m, inst.prob e r *
                (f {(e, s)} + f {(e, r)} +
                  2 * stemAlgVal inst (ch s) (fun B => f (insert (e, r) B) - f {(e, r)})) =
              f {(e, s)} + (∑ r : Fin m, inst.prob e r * f {(e, r)}) +
                2 * ∑ r : Fin m, inst.prob e r *
                  stemAlgVal inst (ch s) (fun B => f (insert (e, r) B) - f {(e, r)}) := by
            intro s
            have hspl :
                ∑ r : Fin m, inst.prob e r *
                  (f {(e, s)} + f {(e, r)} +
                    2 * stemAlgVal inst (ch s) (fun B => f (insert (e, r) B) - f {(e, r)})) =
                (∑ r : Fin m, inst.prob e r * f {(e, s)}) +
                (∑ r : Fin m, inst.prob e r * f {(e, r)}) +
                (∑ r : Fin m, 2 * (inst.prob e r *
                  stemAlgVal inst (ch s) (fun B => f (insert (e, r) B) - f {(e, r)}))) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ => by ring
            rw [hspl, ← Finset.sum_mul, inst.prob_sum e, one_mul, ← Finset.mul_sum]
          simp_rw [hexp]
          have hspl2 :
              ∑ s : Fin m, inst.prob e s *
                (f {(e, s)} + (∑ r : Fin m, inst.prob e r * f {(e, r)}) +
                  2 * ∑ r : Fin m, inst.prob e r *
                    stemAlgVal inst (ch s) (fun B => f (insert (e, r) B) - f {(e, r)})) =
              (∑ s : Fin m, inst.prob e s * f {(e, s)}) +
              (∑ s : Fin m, inst.prob e s * (∑ r : Fin m, inst.prob e r * f {(e, r)})) +
              (∑ s : Fin m, 2 * (inst.prob e s *
                ∑ r : Fin m, inst.prob e r *
                  stemAlgVal inst (ch s) (fun B => f (insert (e, r) B) - f {(e, r)}))) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ => by ring
          rw [hspl2, ← Finset.sum_mul, inst.prob_sum e, one_mul, ← Finset.mul_sum]
        have h2 :
            2 * ∑ s : Fin m, inst.prob e s *
              ∑ r : Fin m, inst.prob e r * stemAlgVal inst (ch s) (fun B => f (insert (e, r) B)) =
            2 * (∑ r : Fin m, inst.prob e r * f {(e, r)}) +
            2 * ∑ s : Fin m, inst.prob e s *
              ∑ r : Fin m, inst.prob e r *
                stemAlgVal inst (ch s) (fun B => f (insert (e, r) B) - f {(e, r)}) := by
          simp_rw [← hshift]
          have hinner : ∀ s : Fin m,
              ∑ r : Fin m, inst.prob e r *
                (f {(e, r)} + stemAlgVal inst (ch s) (fun B => f (insert (e, r) B) - f {(e, r)})) =
              (∑ r : Fin m, inst.prob e r * f {(e, r)}) +
                ∑ r : Fin m, inst.prob e r *
                  stemAlgVal inst (ch s) (fun B => f (insert (e, r) B) - f {(e, r)}) := by
            intro s
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => by ring
          simp_rw [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, inst.prob_sum e,
            one_mul]
          ring
        rw [h1, h2]
        ring
      linarith

/-- **BSZ '19 / GNS '17 Tight `≤ 2` Prefix-Closed Adaptivity-Gap Theorem
(`bsz19_gns17_prefix_closed_adaptivity_gap_le_two`):**
For every finite multi-value distribution `inst`, prefix-closed constraint family `ℱ`, nonnegative
monotone submodular objective `f`, and valid adaptive tree `T` (`T.ValidIn ℱ []`, `T.NoDup ∅`):
1. `adapVal inst T f ≤ 2 * stemAlgVal inst T f`; and
2. There exists a single deterministic valid duplicate-free non-adaptive path `L` (`ℱ L`, `L.Nodup`,
   `T.IsPath L`) satisfying `adapVal inst T f ≤ 2 * nonAdapPathVal inst L f`. -/
theorem bsz19_gns17_prefix_closed_adaptivity_gap_le_two {n m : ℕ}
    (inst : MultiValProbInst n m) {ℱ : List (Fin n) → Prop}
    {f : Finset (Fin n × Fin m) → ℝ} (hf : IsNonnegMonotoneSubmodMV f)
    {T : MultiValTree n m} (hnd : T.NoDup ∅) (hv : T.ValidIn ℱ []) :
    adapVal inst T f ≤ 2 * stemAlgVal inst T f ∧
    ∃ L : List (Fin n), T.IsPath L ∧ L.Nodup ∧ ℱ L ∧
      adapVal inst T f ≤ 2 * nonAdapPathVal inst L f := by
  let f0 : Finset (Fin n × Fin m) → ℝ := fun B => f B - f ∅
  have hf0 : IsNonnegMonotoneSubmodMV f0 ∧ f0 ∅ = 0 := by
    have hc := mv_contract_props hf ∅
    simpa [f0] using hc
  have h2_0 := adapVal_le_two_stemAlgVal_zero inst T f0 hf0.1 hf0.2
  have hshift_a : adapVal inst T f = f ∅ + adapVal inst T f0 := by
    rw [← adapVal_add_const inst T]
    congr 1; funext B; dsimp only [f0]; ring
  have hshift_s : stemAlgVal inst T f = f ∅ + stemAlgVal inst T f0 := by
    rw [← stemAlgVal_add_const inst T]
    congr 1; funext B; dsimp only [f0]; ring
  have h2 : adapVal inst T f ≤ 2 * stemAlgVal inst T f := by
    linarith [hf.1 ∅]
  obtain ⟨L, hLP, hLval⟩ := exists_path_ge_stemAlgVal inst T f
  have hLnd := (MultiValTree.isPath_noDup hnd hLP).1
  have hLvalid : ℱ L := by simpa using MultiValTree.isPath_validIn hv hLP
  exact ⟨h2, L, hLP, hLnd, hLvalid, by linarith⟩

/-- Additive multi-value objective `mvAdditive w S := ∑ p ∈ S, w p`. -/
def mvAdditive {n m : ℕ} (w : Fin n → Fin m → ℝ) (S : Finset (Fin n × Fin m)) : ℝ :=
  ∑ p ∈ S, w p.1 p.2

/-- Exact additive identity on arbitrary duplicate-free trees: `adapVal` and `stemAlgVal` agree
identically (`gap = 1`). -/
lemma adapVal_eq_stemAlgVal_additive_aux {n m : ℕ} (inst : MultiValProbInst n m)
    (w : Fin n → Fin m → ℝ) :
    ∀ (T : MultiValTree n m) (tried : Finset (Fin n)) (base : Finset (Fin n × Fin m)),
      T.NoDup tried →
      (∀ p ∈ base, p.1 ∈ tried) →
      adapVal inst T (fun B => mvAdditive w (base ∪ B)) =
        stemAlgVal inst T (fun B => mvAdditive w (base ∪ B))
  | .leaf, _, _, _, _ => rfl
  | .node e ch, tried, base, hnd, hbase => by
      simp only [adapVal, stemAlgVal]
      have he_not_base : ∀ r : Fin m, (e, r) ∉ base := fun r hm => hnd.1 (hbase (e, r) hm)
      -- First show for any `T'` with `T'.NoDup (insert e tried)`, adding `(e, r)` to `base` shifts by `w e r`.
      have hshift_a : ∀ (U : MultiValTree n m) (Utr : Finset (Fin n))
          (B0 : Finset (Fin n × Fin m)) (q : Fin n × Fin m),
          U.NoDup Utr → q.1 ∈ Utr → q ∉ B0 →
          adapVal inst U (fun B => mvAdditive w (insert q B0 ∪ B)) =
            w q.1 q.2 + adapVal inst U (fun B => mvAdditive w (B0 ∪ B)) := by
        intro U
        induction U with
        | leaf =>
            intro _ B0 q _ _ hqB0
            simp only [adapVal, Finset.union_empty, mvAdditive, Finset.sum_insert hqB0]
        | node e' ch' ih =>
            intro Utr B0 q hndU hqU hqB0
            have hne : e' ≠ q.1 := fun h => hndU.1 (h ▸ hqU)
            simp only [adapVal]
            have hterm : ∀ s' : Fin m,
                adapVal inst (ch' s') (fun B => mvAdditive w (insert q B0 ∪ insert (e', s') B)) =
                  w q.1 q.2 + adapVal inst (ch' s') (fun B => mvAdditive w (B0 ∪ insert (e', s') B)) := by
              intro s'
              have hq_not' : q ∉ insert (e', s') B0 := by
                intro hm
                rcases Finset.mem_insert.mp hm with hEq | hm'
                · exact hne (congrArg Prod.fst hEq).symm
                · exact hqB0 hm'
              have hu1 : (fun B => mvAdditive w (insert q B0 ∪ insert (e', s') B)) =
                  fun B => mvAdditive w (insert q (insert (e', s') B0) ∪ B) := by
                funext B; congr 1; ext x; simp; tauto
              have hu2 : (fun B => mvAdditive w (B0 ∪ insert (e', s') B)) =
                  fun B => mvAdditive w (insert (e', s') B0 ∪ B) := by
                funext B; congr 1; ext x; simp
              rw [hu1, hu2]
              exact ih s' (insert e' Utr) (insert (e', s') B0) q (hndU.2 s')
                (Finset.mem_insert_of_mem hqU) hq_not'
            simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, inst.prob_sum e',
              one_mul]
      have hshift_s : ∀ (U : MultiValTree n m) (Utr : Finset (Fin n))
          (B0 : Finset (Fin n × Fin m)) (q : Fin n × Fin m),
          U.NoDup Utr → q.1 ∈ Utr → q ∉ B0 →
          stemAlgVal inst U (fun B => mvAdditive w (insert q B0 ∪ B)) =
            w q.1 q.2 + stemAlgVal inst U (fun B => mvAdditive w (B0 ∪ B)) := by
        intro U
        induction U with
        | leaf =>
            intro _ B0 q _ _ hqB0
            simp only [stemAlgVal, Finset.union_empty, mvAdditive, Finset.sum_insert hqB0]
        | node e' ch' ih =>
            intro Utr B0 q hndU hqU hqB0
            have hne : e' ≠ q.1 := fun h => hndU.1 (h ▸ hqU)
            simp only [stemAlgVal]
            have hterm : ∀ s' r' : Fin m,
                stemAlgVal inst (ch' s') (fun B => mvAdditive w (insert q B0 ∪ insert (e', r') B)) =
                  w q.1 q.2 +
                    stemAlgVal inst (ch' s') (fun B => mvAdditive w (B0 ∪ insert (e', r') B)) := by
              intro s' r'
              have hq_not' : q ∉ insert (e', r') B0 := by
                intro hm
                rcases Finset.mem_insert.mp hm with hEq | hm'
                · exact hne (congrArg Prod.fst hEq).symm
                · exact hqB0 hm'
              have hu1 : (fun B => mvAdditive w (insert q B0 ∪ insert (e', r') B)) =
                  fun B => mvAdditive w (insert q (insert (e', r') B0) ∪ B) := by
                funext B; congr 1; ext x; simp; tauto
              have hu2 : (fun B => mvAdditive w (B0 ∪ insert (e', r') B)) =
                  fun B => mvAdditive w (insert (e', r') B0 ∪ B) := by
                funext B; congr 1; ext x; simp
              rw [hu1, hu2]
              exact ih s' (insert e' Utr) (insert (e', r') B0) q (hndU.2 s')
                (Finset.mem_insert_of_mem hqU) hq_not'
            simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, inst.prob_sum e',
              one_mul]
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, inst.prob_sum e', one_mul]
      have hL : ∀ s : Fin m,
          adapVal inst (ch s) (fun B => mvAdditive w (base ∪ insert (e, s) B)) =
            w e s + adapVal inst (ch s) (fun B => mvAdditive w (base ∪ B)) := fun s => by
        have hu : (fun B => mvAdditive w (base ∪ insert (e, s) B)) =
            fun B => mvAdditive w (insert (e, s) base ∪ B) := by
          funext B; congr 1; ext x; simp
        rw [hu]
        exact hshift_a (ch s) (insert e tried) base (e, s) (hnd.2 s)
          (Finset.mem_insert_self e tried) (he_not_base s)
      have hR : ∀ s r : Fin m,
          stemAlgVal inst (ch s) (fun B => mvAdditive w (base ∪ insert (e, r) B)) =
            w e r + stemAlgVal inst (ch s) (fun B => mvAdditive w (base ∪ B)) := fun s r => by
        have hu : (fun B => mvAdditive w (base ∪ insert (e, r) B)) =
            fun B => mvAdditive w (insert (e, r) base ∪ B) := by
          funext B; congr 1; ext x; simp
        rw [hu]
        exact hshift_s (ch s) (insert e tried) base (e, r) (hnd.2 s)
          (Finset.mem_insert_self e tried) (he_not_base r)
      have hih : ∀ s : Fin m,
          adapVal inst (ch s) (fun B => mvAdditive w (base ∪ B)) =
            stemAlgVal inst (ch s) (fun B => mvAdditive w (base ∪ B)) := fun s =>
        adapVal_eq_stemAlgVal_additive_aux inst w (ch s) (insert e tried) base (hnd.2 s)
          (fun p hp => Finset.mem_insert_of_mem (hbase p hp))
      simp_rw [hL, hR, hih, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, inst.prob_sum e,
        one_mul]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, inst.prob_sum e, one_mul]

/-- **GNS '16 Additive Independence Identity (`gns16_additive_prefix_closed_gap_one`):**
For every additive multi-value objective `mvAdditive w`, every valid duplicate-free adaptive tree
`T` satisfies `adapVal inst T (mvAdditive w) = stemAlgVal inst T (mvAdditive w)` (adaptivity gap
identically `1`), and there exists a deterministic valid path `L` of `T` achieving at least
`adapVal inst T (mvAdditive w)`. -/
theorem gns16_additive_prefix_closed_gap_one {n m : ℕ}
    (inst : MultiValProbInst n m) {ℱ : List (Fin n) → Prop} (w : Fin n → Fin m → ℝ)
    {T : MultiValTree n m} (hnd : T.NoDup ∅) (hv : T.ValidIn ℱ []) :
    adapVal inst T (mvAdditive w) = stemAlgVal inst T (mvAdditive w) ∧
    ∃ L : List (Fin n), T.IsPath L ∧ L.Nodup ∧ ℱ L ∧
      adapVal inst T (mvAdditive w) ≤ nonAdapPathVal inst L (mvAdditive w) := by
  have heq : adapVal inst T (mvAdditive w) = stemAlgVal inst T (mvAdditive w) := by
    have h := adapVal_eq_stemAlgVal_additive_aux inst w T ∅ ∅ hnd (by simp)
    simpa using h
  obtain ⟨L, hLP, hLval⟩ := exists_path_ge_stemAlgVal inst T (mvAdditive w)
  have hLnd := (MultiValTree.isPath_noDup hnd hLP).1
  have hLvalid : ℱ L := by simpa using MultiValTree.isPath_validIn hv hLP
  exact ⟨heq, L, hLP, hLnd, hLvalid, heq ▸ hLval⟩

/-- Concrete 3-element, 2-outcome multi-value probing instance witnessing the exact `83 / 15 == 83 / 15`
additive independence identity. -/
def witness8315Inst : MultiValProbInst 3 2 where
  prob := fun i s =>
    if i = 0 then (if s = 0 then (1 : ℝ) / 3 else (2 : ℝ) / 3)
    else if i = 1 then (if s = 0 then (1 : ℝ) / 5 else (4 : ℝ) / 5)
    else (if s = 0 then (2 : ℝ) / 5 else (3 : ℝ) / 5)
  prob_nonneg := fun i s => by fin_cases i <;> fin_cases s <;> norm_num
  prob_sum := fun i => by fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num

/-- Multi-value weights for `witness8315Inst`: `𝔼[w_0] = 7 / 3`, `𝔼[w_1] = 16 / 5`, `𝔼[w_2] = 16 / 5`,
so `7 / 3 + 16 / 5 = 83 / 15`. -/
def witness8315Weights : Fin 3 → Fin 2 → ℝ := fun i s =>
  if i = 0 then (if s = 0 then 5 else 1)
  else if i = 1 then (if s = 0 then 8 else 2)
  else (if s = 0 then 5 else 2)

/-- Branching adaptive tree on `witness8315Inst`: probe `0`; if outcome `0`, probe `1`; if
outcome `1`, probe `2`. -/
def witness8315Tree : MultiValTree 3 2 :=
  .node 0 fun s =>
    if s = 0 then .node 1 (fun _ => .leaf) else .node 2 (fun _ => .leaf)

/-- **Certified Additive Independence Witness (`witness_additive_83_15_identity`):**
On `witness8315Inst` with branching tree `witness8315Tree` and additive weights `witness8315Weights`:
`adapVal = 83 / 15`, `stemAlgVal = 83 / 15`, both root-to-leaf paths `[0, 1]` and `[0, 2]` achieve
`83 / 15`, and `adapVal / stemAlgVal = 1`. -/
theorem witness_additive_83_15_identity :
    witness8315Tree.NoDup ∅ ∧
    adapVal witness8315Inst witness8315Tree (mvAdditive witness8315Weights) = 83 / 15 ∧
    stemAlgVal witness8315Inst witness8315Tree (mvAdditive witness8315Weights) = 83 / 15 ∧
    nonAdapPathVal witness8315Inst [0, 1] (mvAdditive witness8315Weights) = 83 / 15 ∧
    nonAdapPathVal witness8315Inst [0, 2] (mvAdditive witness8315Weights) = 83 / 15 ∧
    adapVal witness8315Inst witness8315Tree (mvAdditive witness8315Weights) /
      stemAlgVal witness8315Inst witness8315Tree (mvAdditive witness8315Weights) = 1 := by
  have hnd : witness8315Tree.NoDup ∅ := by
    refine ⟨by decide, fun s => ?_⟩
    fin_cases s
    · exact ⟨by decide, fun _ => trivial⟩
    · exact ⟨by decide, fun _ => trivial⟩
  have hadap : adapVal witness8315Inst witness8315Tree (mvAdditive witness8315Weights) = 83 / 15 := by
    simp [adapVal, witness8315Tree, witness8315Inst, mvAdditive, witness8315Weights,
      Fin.sum_univ_two]
    norm_num
  have hstem : stemAlgVal witness8315Inst witness8315Tree (mvAdditive witness8315Weights) = 83 / 15 := by
    have heq := (gns16_additive_prefix_closed_gap_one witness8315Inst (ℱ := fun _ => True)
      witness8315Weights hnd ⟨trivial, fun s => by fin_cases s <;> exact ⟨trivial, fun _ => trivial⟩⟩).1
    linarith
  have hp01 : nonAdapPathVal witness8315Inst [0, 1] (mvAdditive witness8315Weights) = 83 / 15 := by
    simp [nonAdapPathVal, witness8315Inst, mvAdditive, witness8315Weights, Fin.sum_univ_two]
    norm_num
  have hp02 : nonAdapPathVal witness8315Inst [0, 2] (mvAdditive witness8315Weights) = 83 / 15 := by
    simp [nonAdapPathVal, witness8315Inst, mvAdditive, witness8315Weights, Fin.sum_univ_two]
    norm_num
  refine ⟨hnd, hadap, hstem, hp01, hp02, ?_⟩
  rw [hadap, hstem]; norm_num

end MultiValueProbing

/-! ## Section 2: BSZ '19 Matching `2` (`2 - 2^{-d}`) Finite-DAG Lower Bound & `9 / 7` Witness -/

section BSZ19FiniteDAG

/-- Normalized adaptive DP value `bszDagAdapVal ε d l` in the BSZ '19 prefix-closed column-coverage
DAG with active probability `ε`, remaining depth `d`, and `l` prior failures in the current column:
- `bszDagAdapVal ε 0 l = 0`;
- `bszDagAdapVal ε (d + 1) l = ε * (1 + (1 - ε)^(l + 1) * bszDagAdapVal ε d 0) +
  (1 - ε) * bszDagAdapVal ε d (l + 1)`. -/
def bszDagAdapVal (ε : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | d + 1, l =>
      ε * (1 + (1 - ε) ^ (l + 1) * bszDagAdapVal ε d 0) + (1 - ε) * bszDagAdapVal ε d (l + 1)

/-- Expected value `bszDagPathVal ε k l path` of ANY non-adaptive path `path : List Bool` starting
from DAG node `(k, l)` (where `false` stays in column `k` moving to `(k, l + 1)` and `true` jumps
to fresh column `k + l + 1` at `(k + l + 1, 0)`), summing marginal column-coverage contributions
`(1 - ε)^k * (1 - ε)^l * ε` at each probed node. -/
def bszDagPathVal (ε : ℝ) : ℕ → ℕ → List Bool → ℝ
  | _, _, [] => 0
  | k, l, false :: rest => (1 - ε) ^ k * (1 - ε) ^ l * ε + bszDagPathVal ε k (l + 1) rest
  | k, l, true :: rest => (1 - ε) ^ k * (1 - ε) ^ l * ε + bszDagPathVal ε (k + l + 1) 0 rest

/-- **Universal Non-Adaptive Path Invariance (`bsz19_dag_all_nonadap_paths_eq`):**
In the BSZ '19 finite DAG, EVERY non-adaptive path `path : List Bool` of length `r` starting at
node `(k, l)` has the EXACT same expected value `(1 - ε)^(k + l) * (1 - (1 - ε)^r)`. In
particular, starting at root `(0, 0)`, every full non-adaptive path of depth `r` achieves
`1 - (1 - ε)^r`. -/
theorem bsz19_dag_all_nonadap_paths_eq (ε : ℝ) :
    ∀ (path : List Bool) (k l : ℕ),
      bszDagPathVal ε k l path = (1 - ε) ^ (k + l) * (1 - (1 - ε) ^ path.length)
  | [], k, l => by simp [bszDagPathVal]
  | false :: rest, k, l => by
      simp only [bszDagPathVal, List.length_cons]
      rw [bsz19_dag_all_nonadap_paths_eq ε rest k (l + 1), pow_add, pow_add, pow_succ, pow_succ]
      ring
  | true :: rest, k, l => by
      simp only [bszDagPathVal, List.length_cons]
      rw [bsz19_dag_all_nonadap_paths_eq ε rest (k + l + 1) 0, add_zero, pow_add,
        pow_succ, pow_succ, pow_add]
      ring

/-- **Exact Closed Form of BSZ '19 Adaptive Value (`bsz19_dag_adapVal_closed_form`):**
For every `ε : ℝ` and all `d l : ℕ`, letting `q := 1 - ε`:
`bszDagAdapVal ε d l = (1 - q ^ d) + q ^ l * (q - (q + (d : ℝ) * ε) * q ^ d)`.
At root `(l = 0, d = r)`, this yields
`bszDagAdapVal ε r 0 = (2 - ε) - (2 - ε + (r : ℝ) * ε) * (1 - ε) ^ r`. -/
theorem bsz19_dag_adapVal_closed_form (ε : ℝ) :
    ∀ (d l : ℕ),
      bszDagAdapVal ε d l =
        (1 - (1 - ε) ^ d) + (1 - ε) ^ l * ((1 - ε) - ((1 - ε) + (d : ℝ) * ε) * (1 - ε) ^ d)
  | 0, l => by simp [bszDagAdapVal]
  | d + 1, l => by
      simp only [bszDagAdapVal]
      rw [bsz19_dag_adapVal_closed_form ε d 0, bsz19_dag_adapVal_closed_form ε d (l + 1)]
      push_cast
      rw [pow_zero, one_mul, pow_succ (1 - ε) l, pow_succ (1 - ε) d]
      ring

/-- Root specialization (`l = 0`) of `bsz19_dag_adapVal_closed_form`. -/
lemma bsz19_dag_adapVal_root (ε : ℝ) (r : ℕ) :
    bszDagAdapVal ε r 0 = (2 - ε) - (2 - ε + (r : ℝ) * ε) * (1 - ε) ^ r := by
  rw [bsz19_dag_adapVal_closed_form ε r 0, pow_zero, one_mul]
  ring

/-- **Certified BSZ '19 Concrete Finite-DAG Witness (`bsz19_9_7_dag_witness`):**
At depth `r = 3` and `ε = 1 / 2`:
1. The adaptive DAG policy achieves `bszDagAdapVal (1 / 2) 3 0 = 9 / 8`;
2. Every non-adaptive root-to-leaf path of length `3` achieves `7 / 8`;
3. The exact adaptivity ratio is `(9 / 8) / (7 / 8) = 9 / 7`, strictly exceeding `1` and
   satisfying the universal BSZ '19 / GNS '17 upper bound `≤ 2`. -/
theorem bsz19_9_7_dag_witness :
    bszDagAdapVal ((1 : ℝ) / 2) 3 0 = 9 / 8 ∧
    (∀ path : List Bool, path.length = 3 → bszDagPathVal ((1 : ℝ) / 2) 0 0 path = 7 / 8) ∧
    bszDagAdapVal ((1 : ℝ) / 2) 3 0 / bszDagPathVal ((1 : ℝ) / 2) 0 0 [false, false, false] = 9 / 7 ∧
    (1 : ℝ) < 9 / 7 ∧ (9 : ℝ) / 7 ≤ 2 := by
  have hadap : bszDagAdapVal ((1 : ℝ) / 2) 3 0 = 9 / 8 := by
    rw [bsz19_dag_adapVal_root]; norm_num
  have hna : ∀ path : List Bool, path.length = 3 →
      bszDagPathVal ((1 : ℝ) / 2) 0 0 path = 7 / 8 := fun path hlen => by
    rw [bsz19_dag_all_nonadap_paths_eq, hlen]; norm_num
  refine ⟨hadap, hna, ?_, by norm_num, by norm_num⟩
  rw [hadap, hna [false, false, false] rfl]
  norm_num

/-- Helper geometric-exponential tail bound: for `0 < ε < 1`, `(2 - ε + r * ε) * (1 - ε)^r`
becomes arbitrarily small as `r → ∞`. -/
lemma bsz19_tail_lt {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) :
    ∃ r : ℕ, 1 ≤ r ∧ (2 - ε + (r : ℝ) * ε) * (1 - ε) ^ r < δ := by
  let t : ℝ := ε / (1 - ε)
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have ht_pos : 0 < t := div_pos hε0 h1ε_pos
  have ht_ge : ε ≤ t := by
    dsimp only [t]; rw [le_div_iff₀ h1ε_pos]; nlinarith
  have hrecip : (1 - ε)⁻¹ = 1 + t := by
    dsimp only [t]; field_simp [h1ε_pos.ne']; ring
  have hbinom : ∀ k : ℕ, 1 + (k : ℝ) * t + ((k : ℝ) * ((k : ℝ) - 1) / 2) * t ^ 2 ≤ (1 + t) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ (1 + t) k]
        have h1t : 0 ≤ 1 + t := by linarith
        have hmul := mul_le_mul_of_nonneg_right ih h1t
        have hquad : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * t ^ 3 := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
            rcases k with _ | k'
            · simp
            · push_cast; nlinarith
          positivity
        push_cast
        nlinarith
  obtain ⟨K0, hK0⟩ := exists_nat_gt (24 / (ε ^ 2 * δ))
  let K : ℕ := max K0 2
  have hK2 : 2 ≤ K := le_max_right _ _
  have hK1 : 1 ≤ K := by omega
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hK_gt : 24 / (ε ^ 2 * δ) < (K : ℝ) :=
    lt_of_lt_of_le hK0 (by exact_mod_cast le_max_left K0 2)
  have h1tK_pos : 0 < (1 + t) ^ K := pow_pos (by linarith) K
  have hpowK : (1 - ε) ^ K = ((1 + t) ^ K)⁻¹ := by rw [← inv_pow, ← hrecip, inv_inv]
  have hlbK : (K : ℝ) ^ 2 * ε ^ 2 / 4 ≤ (1 + t) ^ K := by
    have hb := hbinom K
    have hKsub : (K : ℝ) / 2 ≤ (K : ℝ) - 1 := by linarith
    have ht2 : ε ^ 2 ≤ t ^ 2 := by nlinarith
    have hq1 : (K : ℝ) ^ 2 / 4 ≤ (K : ℝ) * ((K : ℝ) - 1) / 2 := by nlinarith
    have hq2 : (K : ℝ) ^ 2 * ε ^ 2 / 4 ≤ ((K : ℝ) * ((K : ℝ) - 1) / 2) * t ^ 2 := by
      have : (K : ℝ) ^ 2 * ε ^ 2 / 4 = ((K : ℝ) ^ 2 / 4) * ε ^ 2 := by ring
      rw [this]
      exact mul_le_mul hq1 ht2 (sq_nonneg ε) (by nlinarith)
    have hKt : 0 ≤ (K : ℝ) * t := mul_nonneg hK_pos.le ht_pos.le
    linarith
  have hKε2δ : 24 < (K : ℝ) * (ε ^ 2 * δ) := (div_lt_iff₀ (mul_pos (sq_pos_of_pos hε0) hδ)).mp hK_gt
  have hnum_lt : 2 - ε + (K : ℝ) * ε < δ * ((K : ℝ) ^ 2 * ε ^ 2 / 4) := by
    have h1 : 2 - ε < (K : ℝ) * (ε ^ 2 * δ) / 8 := by linarith
    have h2 : (K : ℝ) * ε < (K : ℝ) ^ 2 * ε ^ 2 * δ / 8 := by
      have h8 : 8 < (K : ℝ) * ε * δ := by
        have : (K : ℝ) * ε ^ 2 * δ < (K : ℝ) * ε * δ := by
          have hmul := mul_lt_mul_of_pos_left hε1 (mul_pos (mul_pos hK_pos hε0) hδ)
          nlinarith
        linarith
      have hmul := mul_lt_mul_of_pos_left h8 (mul_pos hK_pos hε0)
      nlinarith
    have h3 : (K : ℝ) * (ε ^ 2 * δ) / 8 ≤ (K : ℝ) ^ 2 * ε ^ 2 * δ / 8 := by
      have hle : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
      have hpos : 0 ≤ ε ^ 2 * δ / 8 := by positivity
      nlinarith
    linarith
  refine ⟨K, hK1, ?_⟩
  rw [hpowK, ← div_eq_mul_inv, div_lt_iff₀ h1tK_pos]
  calc 2 - ε + (K : ℝ) * ε
      < δ * ((K : ℝ) ^ 2 * ε ^ 2 / 4) := hnum_lt
    _ ≤ δ * (1 + t) ^ K := mul_le_mul_of_nonneg_left hlbK hδ.le

/-- **BSZ '19 `2 - 2^{-d}` Asymptotic Tightness (`bsz19_two_sub_inv_two_pow_tight`):**
For every `d ≥ 1` (`ε = 1 / 2^d`) and every tolerance `δ > 0`, there exists a finite DAG depth
`r ≥ 1` such that for EVERY full non-adaptive path `path` of length `r`,
`(2 - 1 / (2 : ℝ) ^ d - δ) * bszDagPathVal (1 / 2^d) 0 0 path < bszDagAdapVal (1 / 2^d) r 0`. -/
theorem bsz19_two_sub_inv_two_pow_tight (d : ℕ) (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ, 1 ≤ r ∧
      ∀ path : List Bool, path.length = r →
        (2 - (1 : ℝ) / (2 : ℝ) ^ d - δ) * bszDagPathVal ((1 : ℝ) / (2 : ℝ) ^ d) 0 0 path <
          bszDagAdapVal ((1 : ℝ) / (2 : ℝ) ^ d) r 0 := by
  let ε : ℝ := (1 : ℝ) / (2 : ℝ) ^ d
  have h2d_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    exact_mod_cast this
  have hε0 : 0 < ε := div_pos zero_lt_one (by linarith)
  have hε1 : ε < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨r, hr1, htail⟩ := bsz19_tail_lt hε0 hε1 hδ
  refine ⟨r, hr1, fun path hlen => ?_⟩
  rw [bsz19_dag_all_nonadap_paths_eq, hlen, bsz19_dag_adapVal_root]
  have hpow_nn : 0 ≤ (1 - ε) ^ r := pow_nonneg (by linarith) r
  have hpow_le1 : (1 - ε) ^ r ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hna_le1 : (1 - ε) ^ (0 + 0) * (1 - (1 - ε) ^ r) ≤ 1 := by simp; linarith
  have hna_nn : 0 ≤ (1 - ε) ^ (0 + 0) * (1 - (1 - ε) ^ r) := by simp; linarith
  by_cases hsign : 0 ≤ 2 - ε - δ
  · calc (2 - ε - δ) * ((1 - ε) ^ (0 + 0) * (1 - (1 - ε) ^ r))
        ≤ (2 - ε - δ) * 1 := mul_le_mul_of_nonneg_left hna_le1 hsign
      _ = 2 - ε - δ := mul_one _
      _ < (2 - ε) - (2 - ε + (r : ℝ) * ε) * (1 - ε) ^ r := by linarith
  · push Not at hsign
    have h0 : (2 - ε - δ) * ((1 - ε) ^ (0 + 0) * (1 - (1 - ε) ^ r)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hsign.le hna_nn
    have hadap_pos : 0 < (2 - ε) - (2 - ε + (r : ℝ) * ε) * (1 - ε) ^ r := by
      -- Even simpler: since `bszDagAdapVal ε r 0 > 0` for `r ≥ 1, ε ∈ (0, 1)`:
      have hpos_r : ∀ k : ℕ, 1 ≤ k → 0 < bszDagAdapVal ε k 0 := by
        intro k hk
        cases k with
        | zero => omega
        | succ k' =>
            simp only [bszDagAdapVal, Nat.zero_add]
            have hnn_all : ∀ a b : ℕ, 0 ≤ bszDagAdapVal ε a b := by
              intro a; induction a with
              | zero => intro _; simp [bszDagAdapVal]
              | succ a' iha =>
                  intro b; simp only [bszDagAdapVal]
                  have h1 : 0 ≤ (1 - ε) ^ (b + 1) * bszDagAdapVal ε a' 0 :=
                    mul_nonneg (pow_nonneg (by linarith) _) (iha 0)
                  have h2 : 0 ≤ (1 - ε) * bszDagAdapVal ε a' (b + 1) :=
                    mul_nonneg (by linarith) (iha (b + 1))
                  nlinarith
            have h1 := hnn_all k' 0
            have h2 := hnn_all k' 1
            have hp1 : 0 ≤ (1 - ε) ^ 1 * bszDagAdapVal ε k' 0 :=
              mul_nonneg (pow_nonneg (by linarith) _) h1
            have hp2 : 0 ≤ (1 - ε) * bszDagAdapVal ε k' 1 := mul_nonneg (by linarith) h2
            nlinarith
      rw [← bsz19_dag_adapVal_root]
      exact hpos_r r hr1
    change (2 - ε - δ) * ((1 - ε) ^ (0 + 0) * (1 - (1 - ε) ^ r)) <
      (2 - ε) - (2 - ε + (r : ℝ) * ε) * (1 - ε) ^ r
    linarith

/-- **BSZ '19 Matching Constant `2` Lower Bound (`bsz19_tight_two_lower_bound`):**
For every `δ > 0`, there exist `d ≥ 1` and `r ≥ 1` such that on the BSZ '19 finite DAG with
`ε = 1 / 2^d` and depth `r`, the adaptivity ratio strictly exceeds `2 - δ` against every
non-adaptive path of length `r`. -/
theorem bsz19_tight_two_lower_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ (d r : ℕ), 1 ≤ d ∧ 1 ≤ r ∧
      ∀ path : List Bool, path.length = r →
        (2 - δ) * bszDagPathVal ((1 : ℝ) / (2 : ℝ) ^ d) 0 0 path <
          bszDagAdapVal ((1 : ℝ) / (2 : ℝ) ^ d) r 0 := by
  obtain ⟨d0, hd0⟩ := exists_nat_gt (2 / δ)
  let d : ℕ := max d0 1
  have hd1 : 1 ≤ d := le_max_right _ _
  have hd_gt : 2 / δ < (d : ℝ) := lt_of_lt_of_le hd0 (by exact_mod_cast le_max_left d0 1)
  have h2d_ge : (d : ℝ) ≤ (2 : ℝ) ^ d := by
    have : d ≤ 2 ^ d := Nat.le_of_lt Nat.lt_two_pow_self
    exact_mod_cast this
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
  have hinv_lt : (1 : ℝ) / (2 : ℝ) ^ d < δ / 2 := by
    rw [div_lt_iff₀ h2d_pos]
    have hmul := (div_lt_iff₀ hδ).mp hd_gt
    nlinarith
  obtain ⟨r, hr1, hr⟩ := bsz19_two_sub_inv_two_pow_tight d hd1 (show 0 < δ / 2 by linarith)
  refine ⟨d, r, hd1, hr1, fun path hlen => ?_⟩
  have hstep := hr path hlen
  have hna_nn : 0 ≤ bszDagPathVal ((1 : ℝ) / (2 : ℝ) ^ d) 0 0 path := by
    rw [bsz19_dag_all_nonadap_paths_eq]
    have hε0 : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ d := by positivity
    have hε1 : (1 : ℝ) / (2 : ℝ) ^ d ≤ 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ d := by
        have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
        exact_mod_cast this
      exact (div_le_one h2d_pos).mpr this
    have h1 : (1 - (1 : ℝ) / (2 : ℝ) ^ d) ^ path.length ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    simp only [add_zero, pow_zero, one_mul]; linarith
  have hle : 2 - δ ≤ 2 - (1 : ℝ) / (2 : ℝ) ^ d - δ / 2 := by linarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle hna_nn) hstep

end BSZ19FiniteDAG

/-! ## Section 3: Four-Pillar Stochastic Probing Adaptivity-Gap Synthesis -/

section FourPillarSynthesis

/-- **Pillar 1 (`pillar1_dgv08_stochastic_knapsack`):**
Synthesizes Dean–Goemans–Vondrák '08 (`doi:10.1287/moor.1080.0330`): Wald's identity,
effective-value LP truncation (`w_i := v_i · Pr[S_i ≤ B]`) with `RawLP / NonAdap = 100 > 4`
counterexample, Lemma 4 product lower bound, exact `≤ 4` adaptivity gap, and `71 / 64 > 1` witness. -/
theorem pillar1_dgv08_stochastic_knapsack :
    (type_of% @PNP.DeanGoemansVondrakStochasticKnapsackCore.StochKnapsack.wald_identity) ∧
    (type_of% @PNP.DeanGoemansVondrakStochasticKnapsackCore.StochKnapsack.adaptTree_half_attemptProb_lp_B_feasible) ∧
    (type_of% @PNP.DeanGoemansVondrakStochasticKnapsackCore.dgv08_raw_lp_blowup_counterexample) ∧
    (type_of% @PNP.DeanGoemansVondrakStochasticKnapsackCore.StochKnapsack.dgv08_lemma4_prod_lower_bound) ∧
    (type_of%
      @PNP.DeanGoemansVondrakStochasticKnapsackCore.StochKnapsack.dgv08_stochastic_knapsack_adaptivity_gap_le_four) ∧
    (type_of% @PNP.DeanGoemansVondrakStochasticKnapsackCore.dgv08_71_64_adaptivity_gap_witness) :=
  ⟨@PNP.DeanGoemansVondrakStochasticKnapsackCore.StochKnapsack.wald_identity,
   @PNP.DeanGoemansVondrakStochasticKnapsackCore.StochKnapsack.adaptTree_half_attemptProb_lp_B_feasible,
   @PNP.DeanGoemansVondrakStochasticKnapsackCore.dgv08_raw_lp_blowup_counterexample,
   @PNP.DeanGoemansVondrakStochasticKnapsackCore.StochKnapsack.dgv08_lemma4_prod_lower_bound,
   @PNP.DeanGoemansVondrakStochasticKnapsackCore.StochKnapsack.dgv08_stochastic_knapsack_adaptivity_gap_le_four,
   @PNP.DeanGoemansVondrakStochasticKnapsackCore.dgv08_71_64_adaptivity_gap_witness⟩

/-- **Pillar 2 (`pillar2_gn13_outer_inner_probing_and_crs`):**
Synthesizes Gupta–Nagarajan '13 (`doi:10.1007/978-3-642-36694-9_18`) outer/inner probing
(`2(k_out + k_in)` and `4(k_out + k_in)` adaptivity gaps, ordered `k`-matroid CRS, Dominance Lemma,
`7 / 6 > 1` witness) bridged directly to live `PNP.ContentionResolutionSubmodularCore`. -/
theorem pillar2_gn13_outer_inner_probing_and_crs :
    (type_of% @PNP.GuptaNagarajanOuterInnerProbingCRSCore.OuterInnerProbingInst.valid_probingTree_lp_feasible) ∧
    (type_of% @PNP.GuptaNagarajanOuterInnerProbingCRSCore.interGreedy_subset_kMatroidGreedy) ∧
    (type_of% @PNP.GuptaNagarajanOuterInnerProbingCRSCore.gn13_ordered_k_matroid_crs_exists) ∧
    (type_of% @PNP.GuptaNagarajanOuterInnerProbingCRSCore.gn13_outer_inner_crs_composition) ∧
    (type_of% @PNP.GuptaNagarajanOuterInnerProbingCRSCore.gn13_probing_adaptivity_gap_two_k) ∧
    (type_of% @PNP.GuptaNagarajanOuterInnerProbingCRSCore.gn13_probing_adaptivity_gap_four_k) ∧
    (type_of% @PNP.GuptaNagarajanOuterInnerProbingCRSCore.gn13_7_6_outer_inner_witness) ∧
    (type_of% @PNP.ContentionResolutionSubmodularCore.cvz14_matroid_monotone_crs_exists) ∧
    (type_of% @PNP.ContentionResolutionSubmodularCore.composeCRS_isBC) :=
  ⟨@PNP.GuptaNagarajanOuterInnerProbingCRSCore.OuterInnerProbingInst.valid_probingTree_lp_feasible,
   @PNP.GuptaNagarajanOuterInnerProbingCRSCore.interGreedy_subset_kMatroidGreedy,
   @PNP.GuptaNagarajanOuterInnerProbingCRSCore.gn13_ordered_k_matroid_crs_exists,
   @PNP.GuptaNagarajanOuterInnerProbingCRSCore.gn13_outer_inner_crs_composition,
   @PNP.GuptaNagarajanOuterInnerProbingCRSCore.gn13_probing_adaptivity_gap_two_k,
   @PNP.GuptaNagarajanOuterInnerProbingCRSCore.gn13_probing_adaptivity_gap_four_k,
   @PNP.GuptaNagarajanOuterInnerProbingCRSCore.gn13_7_6_outer_inner_witness,
   @PNP.ContentionResolutionSubmodularCore.cvz14_matroid_monotone_crs_exists,
   @PNP.ContentionResolutionSubmodularCore.composeCRS_isBC⟩

/-- **Pillar 3 (`pillar3_an16_submodular_matroid_and_measured_cg`):**
Synthesizes Asadpour–Nazerzadeh '16 (`doi:10.1287/mnsc.2015.2254`) tight `e / (e - 1)` matroid
submodular probing adaptivity gap (Theorem 2 ODE, compactness pipage rounding, asymptotic
`e / (e - 1)` tightness family, `29 / 24 > 1` witness) bridged directly to live
`PNP.MeasuredContinuousGreedyMatroidCore`. -/
theorem pillar3_an16_submodular_matroid_and_measured_cg :
    (type_of% @PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem.an16_theorem2_multilinear_lb) ∧
    (type_of% @PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem.matroid_pipage_rounding) ∧
    (type_of% @PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem.an16_submodular_matroid_adaptivity_gap) ∧
    (type_of% @PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem.an16_bridge_crs_and_measured_cg) ∧
    (type_of% @PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem.an16_e_div_e_sub_one_tight) ∧
    (type_of% @PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem.an16_29_24_adaptivity_gap_witness) ∧
    (type_of% @PNP.MeasuredContinuousGreedyMatroidCore.hasDerivAt_multilinearExt) ∧
    (type_of% @PNP.MeasuredContinuousGreedyMatroidCore.fns11_measured_greedy_one_div_exp) :=
  ⟨@PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem.an16_theorem2_multilinear_lb,
   @PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem.matroid_pipage_rounding,
   @PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem.an16_submodular_matroid_adaptivity_gap,
   @PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem.an16_bridge_crs_and_measured_cg,
   @PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem.an16_e_div_e_sub_one_tight,
   @PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem.an16_29_24_adaptivity_gap_witness,
   @PNP.MeasuredContinuousGreedyMatroidCore.hasDerivAt_multilinearExt,
   @PNP.MeasuredContinuousGreedyMatroidCore.fns11_measured_greedy_one_div_exp⟩

/-- **Pillar 4 (`pillar4_prefix_closed_bsz19_gns17_and_dbipw_bridge`):**
Synthesizes GNS '16/'17 (`doi:10.1137/1.9781611974331.ch120`, `doi:10.1137/1.9781611974782.111`)
and BSZ '19 (*LIPIcs Vol. 145 (APPROX/RANDOM 2019), Art. 49*,
`https://drops.dagstuhl.de/opus/volltexte/2019/11264/`) tight `2` (`2 - 2^{-d}`) prefix-closed
submodular adaptivity gap contrasted against exact `1` additive independence (`83 / 15 == 83 / 15`),
bridged to live `PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem` adaptive-vs-non-adaptive phase transitions. -/
theorem pillar4_prefix_closed_bsz19_gns17_and_dbipw_bridge :
    (type_of% @bsz19_gns17_prefix_closed_adaptivity_gap_le_two) ∧
    (type_of% @gns16_additive_prefix_closed_gap_one) ∧
    (type_of% @witness_additive_83_15_identity) ∧
    (type_of% @bsz19_dag_all_nonadap_paths_eq) ∧
    (type_of% @bsz19_dag_adapVal_closed_form) ∧
    (type_of% @bsz19_9_7_dag_witness) ∧
    (type_of% @bsz19_two_sub_inv_two_pow_tight) ∧
    (type_of% @bsz19_tight_two_lower_bound) ∧
    (type_of% @PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem.adaptive_vs_nonadaptive_phase_transition) ∧
    (type_of% @PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem.adaptive_phase_transition_concrete_witnesses) :=
  ⟨@bsz19_gns17_prefix_closed_adaptivity_gap_le_two,
   @gns16_additive_prefix_closed_gap_one,
   @witness_additive_83_15_identity,
   @bsz19_dag_all_nonadap_paths_eq,
   @bsz19_dag_adapVal_closed_form,
   @bsz19_9_7_dag_witness,
   @bsz19_two_sub_inv_two_pow_tight,
   @bsz19_tight_two_lower_bound,
   @PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem.adaptive_vs_nonadaptive_phase_transition,
   @PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem.adaptive_phase_transition_concrete_witnesses⟩

end FourPillarSynthesis

/-! ## Section 4: Complexity-Barrier & Relativization Fences and Witness Bundle -/

/-- **Classical Complexity-Barrier & Relativization Fence (`bridge_complexity_barriers_fence`):**
explicitly fences all stochastic-probing adaptivity gaps (`DGV '08`, `GN '13`, `AN '16`,
`GNS '16/'17`, `BSZ '19`) and information-theoretic adaptive-vs-non-adaptive sensing lower bounds
(`DBIPW`) off from unrelativized Boolean circuit or proof-complexity separations via:
- `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` and
  `algebrization_prevents_p_eq_np_and_p_neq_np`;
- `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`; and
- `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`. -/
theorem bridge_complexity_barriers_fence :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast⟩

/-- **Complete Constructive Witness Bundle (`witness_stochastic_probing_adaptivity_bundle`):**
collects every certified finite rational separation and counterexample across all four modules:
1. `DGV '08` effective-value LP truncation guard (`RawLP / NonAdap = 100 > 4` vs. `EffLP = 1`) and
   strict stochastic-knapsack separation `71 / 64 > 1`;
2. `GN '13` outer/inner `(U_{2, 3}, partMatroid01_2)` probing separation `7 / 6 > 1`;
3. `AN '16` rank-2 partition-matroid submodular separation `29 / 24 > 1`;
4. `BSZ '19` depth-3 finite-DAG separation `9 / 7 ≤ 2`; and
5. `GNS '16` additive independence identity `83 / 15 == 83 / 15`. -/
theorem witness_stochastic_probing_adaptivity_bundle :
    (type_of% PNP.DeanGoemansVondrakStochasticKnapsackCore.dgv08_raw_lp_blowup_counterexample) ∧
    (type_of% PNP.DeanGoemansVondrakStochasticKnapsackCore.dgv08_71_64_adaptivity_gap_witness) ∧
    (type_of% PNP.GuptaNagarajanOuterInnerProbingCRSCore.gn13_7_6_outer_inner_witness) ∧
    (type_of% PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem.an16_29_24_adaptivity_gap_witness) ∧
    (type_of% bsz19_9_7_dag_witness) ∧
    (type_of% witness_additive_83_15_identity) :=
  ⟨PNP.DeanGoemansVondrakStochasticKnapsackCore.dgv08_raw_lp_blowup_counterexample,
   PNP.DeanGoemansVondrakStochasticKnapsackCore.dgv08_71_64_adaptivity_gap_witness,
   PNP.GuptaNagarajanOuterInnerProbingCRSCore.gn13_7_6_outer_inner_witness,
   PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem.an16_29_24_adaptivity_gap_witness,
   bsz19_9_7_dag_witness,
   witness_additive_83_15_identity⟩

/-! ## Section 5: Unified Peano-Free Stochastic Probing Adaptivity-Gap Atlas -/

/-- **Master Peano-Free Stochastic Probing Adaptivity-Gap Atlas
(`stochastic_probing_adaptivity_atlas`):**
packages every Peano-free theorem across all four modules
(`DeanGoemansVondrakStochasticKnapsackCore`, `GuptaNagarajanOuterInnerProbingCRSCore`,
`AsadpourNazerzadehSubmodularMatroidGapTheorem`, and
`PrefixClosedSubmodularProbingAdaptivityAtlas`) into a single unconditional Peano-free theorem. -/
theorem stochastic_probing_adaptivity_atlas :
    (type_of% pillar1_dgv08_stochastic_knapsack) ∧
    (type_of% pillar2_gn13_outer_inner_probing_and_crs) ∧
    (type_of% pillar3_an16_submodular_matroid_and_measured_cg) ∧
    (type_of% pillar4_prefix_closed_bsz19_gns17_and_dbipw_bridge) ∧
    (type_of% bridge_complexity_barriers_fence) ∧
    (type_of% witness_stochastic_probing_adaptivity_bundle) :=
  ⟨pillar1_dgv08_stochastic_knapsack,
   pillar2_gn13_outer_inner_probing_and_crs,
   pillar3_an16_submodular_matroid_and_measured_cg,
   pillar4_prefix_closed_bsz19_gns17_and_dbipw_bridge,
   bridge_complexity_barriers_fence,
   witness_stochastic_probing_adaptivity_bundle⟩

/-! ## Section 6: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Strictly Isolated Peano-Conditional Grand Barrier Capstone
(`stochastic_probing_grand_barrier_peano_capstone`):**
the **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. It pairs the complete Peano-free
stochastic-probing adaptivity-gap atlas (`stochastic_probing_adaptivity_atlas`) with
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. Unrelativized `P` versus `NP`
remains completely open and is not claimed. -/
theorem stochastic_probing_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) ∧
    (type_of% stochastic_probing_adaptivity_atlas) :=
  ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis,
   stochastic_probing_adaptivity_atlas⟩

end

end PNP.PrefixClosedSubmodularProbingAdaptivityAtlas
