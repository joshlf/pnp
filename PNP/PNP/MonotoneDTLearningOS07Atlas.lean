/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OS07MonotoneDTInfluenceCore
import PNP.OS07FourierConcentrationDTCore
import PNP.OS07MonotoneDTLearningTheorem
import PNP.DeterministicQueryLiftingCore
import PNP.AC0ParityLowerBound
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.NaturalProofsBarrier

/-!
# Atlas: Learning Monotone Decision Trees (O'Donnell & Servedio, SICOMP 2007)

This atlas unifies the four-module Lean 4 formalization of Ryan O'Donnell and Rocco A. Servedio,
*"Learning Monotone Decision Trees in Polynomial Time"*, *SIAM Journal on Computing*
37(3):827–844 (2007), `doi:10.1137/060669309` (preliminary *CCC 2006*, pp. 213–225,
`doi:10.1109/ccc.2006.25`), and bridges it to four published complexity-theoretic foundations in
the repository:

1. `PNP.DeterministicQueryLiftingCore`: exact isomorphism between `DecTree n` and `QueryDT n Bool`
   preserving evaluation, worst-case depth, and leaf count, transferring monotone decision-tree
   influence bounds directly onto query-to-communication lifting protocols (`gpw_trivial_cc_upper_bound_fn`).
2. `PNP.AC0ParityLowerBound`: juxtaposes the non-monotone `PARITY_n` total-influence witness
   (`I(PARITY_n) = n = log₂ s`) with `PARITY`'s low-degree polynomial-approximation barrier and
   `AC⁰` pseudorandom-function distinguishability (`parity_satisfies_failsLowDegreeSpan`,
   `rsApproxProp_usefulAgainstAC0`, `ac0_prf_distinguished`).
3. `PNP.ThresholdAndNaturalProofsFrontier`: juxtaposes the monotone majority sharpness witness
   `MAJ_{2k+1}` (`√(log₂ s / 2) ≤ I ≤ √(log₂ s)`) with the depth-2 vs. depth-3 `TC⁰` threshold
   discrepancy frontier (`highDiscrepancyProp_largeDensity`, `highDiscrepancyProp_usefulAgainstBitSize`,
   `discrepancy_razborov_rudich_barrier`).
4. `PNP.NaturalProofsBarrier`: juxtaposes uniform-distribution Fourier learning with the abstract
   Razborov–Rudich natural-proofs barrier (`razborov_rudich_barrier`) and the anti-large diagonal
   witness (`firstHardTable_useful_yet_anti_large`).

## Architecture

- `PNP.OS07MonotoneDTInfluenceCore`: exact Boolean Fourier analysis (orthonormality, inversion,
  Plancherel, Parseval, variance), influence Fourier formulas, monotone identity `Inf_i(f) = f̂({i})`,
  decision-tree restriction/simplification, the AM-GM entropy depth bound `avgDepth ≤ log₂ s`,
  and both O'Donnell–Servedio total-influence bounds:
  - Direct three-term Cauchy–Schwarz induction (`4 p(1-p) = 2 p₀(1-p₀) + 2 p₁(1-p₁) + (p₁ - p₀)²`):
    `I(T) ≤ 2 √(p (1 - p) · s) ≤ √s`.
  - Path-bias martingale identity (`𝔼[pathBias²] = avgDepth`) + Cauchy–Schwarz + AM-GM:
    `I(T) ≤ 2 √(p (1 - p) · avgDepth T) ≤ √(avgDepth T) ≤ √(log₂ s)`.
- `PNP.OS07FourierConcentrationDTCore`: Fourier `L₂` degree-tail concentration (`√(log₂ s) / d` and
  `√s / d`), general decision-tree spectral `L₁` norm (`L₁(T) ≤ s`), heavy-coefficient sparsity
  (`s² / ε` coefficients within `L₂²` error `ε`), the full OSSS inequality
  `Var(T) ≤ ∑_i δ_i(T) Inf_i(T)` proved via reverse-order path coupling, the `Var(T) / log₂ s`
  high-influence variable theorem, and exact monotone split variance drop `(Inf_i(f))²`.
- `PNP.OS07MonotoneDTLearningTheorem`: exact finite product-space empirical Fourier estimation,
  Chebyshev and simultaneous degree-1 influence estimation (`M ≥ n / (η² δ)`), Algorithm A
  (low-degree uniform-distribution PAC learner at cutoff `d = max 1 ⌈2 √(log₂ s) / ε⌉` and `√s`),
  Algorithm B (top-down OSSS-guided monotone DT learner with exact `C / (2 (C + r))` error decay
  for `C = (log₂ s / α)²`), and exact sharpness witnesses (`MAJ_{2k+1}`, `MAJ₃^{∘ h}`, `PARITY_n`).
- `PNP.MonotoneDTLearningOS07Atlas` (this module): constructive `DecTree ≃ QueryDT` bridge,
  bundled proposition `MonotoneDTLearningOS07Atlas`, and its proof `monotone_dt_learning_os07_atlas`.

## Honest Scope Notes

- **Unconditional verification.** Every theorem in this four-module chain is proved unconditionally
  using only the standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`, with no
  unfinished proofs or custom axioms.
- **Exact influence bounds and sharpness.** We prove BOTH the `I(T) ≤ 2 √(p(1-p) s) ≤ √s` bound
  via the exact `4 p(1-p)` Cauchy–Schwarz induction AND the strictly stronger O'Donnell–Servedio
  Theorem 2 bound `I(T) ≤ 2 √(p(1-p) log₂ s) ≤ √(log₂ s)`. The odd majority family `MAJ_{2k+1}`
  (`os07_majOdd_tight_sharpness`) matches `√(log₂ s)` up to a factor of `√2` for every `k : ℕ`,
  while non-monotone `PARITY_n` achieves `I = n = log₂ s`. For iterated 3-majority `MAJ₃^{∘ h}`,
  we prove the exact influence `I = (3/2)^h` and the exact decision-tree leaf recurrence
  `s_h = 2 a_h` (`a_0 = 1`, `a_{h+1} = 2 a_h³ + a_h²`; `s_1 = 6`, `s_2 = 126`): because substituting
  a tree at every internal node compounds leaf count doubly exponentially, `MAJ₃^{∘ h}` obeys
  `I ≤ √(log₂ s_h)` rather than violating `O(log s)` (which is impossible given `I ≤ √(log₂ s)`).
- **Learning complexity caveats.** Algorithm A (`os07_low_degree_fourier_learner`) proves exact
  sample complexity `M = O((n + 1)^d / (ε δ))` at degree `d = max 1 ⌈2 √(log₂ s) / ε⌉`
  (i.e. `n^{O(√(log s) / ε)}`, strictly improving generic `n^{O(log s)}` by a square root in the
  exponent). Algorithm B (`os07_top_down_monotone_dt_learner`) proves exact `r`-round error
  `≤ C / (2 (C + r))` with `C = (log₂ s / α)²` and at most `2^r` leaves (quasipolynomial
  `2^{O((log s)² / ε)}` leaves for full-level splitting). The full O'Donnell–Servedio (SICOMP 2007,
  Theorem 1) `poly(n, s)` runtime for constant `ε` (via hypercontractive / random-walk
  variable-finding and size-pruned improper hypotheses) is not claimed here.
- **Out of scope.** Non-monotone decision-tree learning (Ehrenfeucht–Haussler `n^{O(log s)}`
  proper learning or Kushilevitz–Mansour `poly(n, s, 1/ε)` learning with membership queries),
  `p`-biased distributions (`p ≠ 1/2`), real-valued monotone trees, and partition-size
  generalizations are outside the scope of this formalization.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace PNP.OS07MonotoneDT

open Finset
open PNP.DeterministicQueryLiftingCore
open PNP.AC0ParityLowerBound
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.NaturalProofsBarrier
open PNP.ConstructiveKarpLipton

/-! ## Section 1: Constructive Isomorphism `DecTree n ≃ QueryDT n Bool` & Lifting Bridge -/

/-- Translate a `DecTree n` into `PNP.DeterministicQueryLiftingCore.QueryDT n Bool`. -/
def DecTree.toQueryDT {n : ℕ} : DecTree n → QueryDT n Bool
  | .leaf b => .leaf b
  | .branch i t0 t1 => .branch i (fun b => if b then t1.toQueryDT else t0.toQueryDT)

/-- Translate a `QueryDT n Bool` back into `DecTree n`. -/
def DecTree.ofQueryDT {n : ℕ} : QueryDT n Bool → DecTree n
  | .leaf b => .leaf b
  | .branch i k => .branch i (DecTree.ofQueryDT (k false)) (DecTree.ofQueryDT (k true))

/-- `toQueryDT` preserves Boolean evaluation identically on all inputs. -/
theorem DecTree.toQueryDT_eval {n : ℕ} :
    ∀ (T : DecTree n) (x : BoolInput n), T.toQueryDT.eval x = T.eval x
  | .leaf _, _ => rfl
  | .branch i t0 t1, x => by
      simp only [DecTree.toQueryDT, PNP.QueryTFNP.QueryDT.eval, DecTree.eval]
      cases x i
      · exact t0.toQueryDT_eval x
      · exact t1.toQueryDT_eval x

/-- `toQueryDT` preserves worst-case query depth (`dtDepth T.toQueryDT = T.depth`). -/
theorem DecTree.toQueryDT_depth {n : ℕ} :
    ∀ T : DecTree n, dtDepth T.toQueryDT = T.depth
  | .leaf _ => rfl
  | .branch _ t0 t1 => by
      simp only [DecTree.toQueryDT, dtDepth, DecTree.depth, Bool.false_eq_true, ↓reduceIte,
        t0.toQueryDT_depth, t1.toQueryDT_depth]

/-- `toQueryDT` preserves leaf count (`dtLeaves T.toQueryDT = T.leafSize`). -/
theorem DecTree.toQueryDT_leaves {n : ℕ} :
    ∀ T : DecTree n, dtLeaves T.toQueryDT = T.leafSize
  | .leaf _ => rfl
  | .branch _ t0 t1 => by
      simp only [DecTree.toQueryDT, dtLeaves, DecTree.leafSize, Bool.false_eq_true, ↓reduceIte,
        t0.toQueryDT_leaves, t1.toQueryDT_leaves]

/-- Left inverse: `ofQueryDT (toQueryDT T) = T`. -/
theorem DecTree.ofQueryDT_toQueryDT {n : ℕ} :
    ∀ T : DecTree n, DecTree.ofQueryDT T.toQueryDT = T
  | .leaf _ => rfl
  | .branch _ t0 t1 => by
      simp only [DecTree.toQueryDT, DecTree.ofQueryDT, Bool.false_eq_true, ↓reduceIte,
        t0.ofQueryDT_toQueryDT, t1.ofQueryDT_toQueryDT]

/-- Right inverse: `toQueryDT (ofQueryDT t) = t`. -/
theorem DecTree.toQueryDT_ofQueryDT {n : ℕ} :
    ∀ t : QueryDT n Bool, (DecTree.ofQueryDT t).toQueryDT = t
  | .leaf _ => rfl
  | .branch i k => by
      simp only [DecTree.ofQueryDT, DecTree.toQueryDT]
      congr 1; funext b
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact DecTree.toQueryDT_ofQueryDT (k false)
      · simp only [↓reduceIte]; exact DecTree.toQueryDT_ofQueryDT (k true)

/-- **Query-to-Communication Lifting Bridge for Monotone Decision Trees:**
Every monotone `T : DecTree n` induces a lifted indexing-gadget communication protocol of cost
at most `T.depth * (Nat.log 2 m + 2)` via `gpw_trivial_cc_upper_bound_fn`, while its `QueryDT`
leaf count satisfies `dtLeaves T.toQueryDT ≤ 2 ^ dtDepth T.toQueryDT` and bounds total influence
by both `√(log₂ (dtLeaves T.toQueryDT))` and `√(dtLeaves T.toQueryDT)`. -/
theorem monotone_dt_query_lifting_bridge {n m : ℕ} (hm : 0 < m) (T : DecTree n)
    (hmono : IsMonotone T.eval) :
    HasCCCost (liftedFn T.eval m) (T.depth * (Nat.log 2 m + 2)) ∧
    dtLeaves T.toQueryDT ≤ 2 ^ dtDepth T.toQueryDT ∧
    totalInf T.eval ≤ Real.sqrt (Real.logb 2 (dtLeaves T.toQueryDT : ℝ)) ∧
    totalInf T.eval ≤ Real.sqrt (dtLeaves T.toQueryDT : ℝ) := by
  have hdt : HasDTDepth T.eval T.depth :=
    ⟨T.toQueryDT, le_of_eq T.toQueryDT_depth, fun x => T.toQueryDT_eval x⟩
  refine ⟨gpw_trivial_cc_upper_bound_fn hm hdt, dtLeaves_le_two_pow_dtDepth T.toQueryDT, ?_, ?_⟩
  · rw [T.toQueryDT_leaves]; exact os07_monotone_dt_influence_le_sqrt_log2_size T hmono
  · rw [T.toQueryDT_leaves]; exact os07_monotone_dt_influence_le_sqrt_size T hmono

/-! ## Section 2: Unified O'Donnell–Servedio (2007) Atlas Structure & Capstone -/

/-- The bundled O'Donnell–Servedio (2007) monotone decision-tree learning atlas, packaging the
influence bounds, spectral concentration, OSSS inequality, uniform-distribution learning theorems,
exact sharpness witnesses, and bridges to four live complexity-theoretic foundations. -/
structure MonotoneDTLearningOS07Atlas : Prop where
  -- Exact Fourier & monotone influence identities: `I(f) = ∑ |S| f̂(S)²` and `I(f) = ∑ f̂({i})`.
  fourier_and_monotone_identities :
    ∀ {n : ℕ} (f : BoolInput n → Bool),
      (∑ S : Finset (Fin n), (fourierCoeff (sgnFn f) S) ^ 2 = 1) ∧
      totalInf f = ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff (sgnFn f) S) ^ 2 ∧
      (IsMonotone f → totalInf f = ∑ i : Fin n, fourierCoeff (sgnFn f) {i})
  -- Exact `4 p (1 - p)` Cauchy–Schwarz leaf-size bound: `I(T) ≤ 2 √(p(1-p) s) ≤ √s`.
  influence_le_sqrt_size :
    ∀ {n : ℕ} (T : DecTree n), IsMonotone T.eval →
      totalInf T.eval ≤
        2 * Real.sqrt (acceptProb T.eval * (1 - acceptProb T.eval) * (T.leafSize : ℝ)) ∧
      totalInf T.eval ≤ Real.sqrt (T.leafSize : ℝ)
  -- Exact O'Donnell–Servedio Theorem 2 bound via path-bias martingale + AM-GM:
  -- `I(T) ≤ 2 √(p(1-p) avgDepth T) ≤ √(log₂ s)`.
  influence_le_sqrt_log2_size :
    ∀ {n : ℕ} (T : DecTree n), IsMonotone T.eval →
      totalInf T.eval ≤
        2 * Real.sqrt (acceptProb T.eval * (1 - acceptProb T.eval) * T.avgDepth) ∧
      totalInf T.eval ≤ Real.sqrt (Real.logb 2 (T.leafSize : ℝ))
  -- General decision-tree Fourier `L₁` norm (`L₁(T) ≤ s`) and heavy-coefficient approximation.
  dt_l1_and_heavy_approx :
    ∀ {n : ℕ} (T : DecTree n) {ε : ℝ}, 0 < ε →
      fourierL1 (sgnFn T.eval) ≤ (T.leafSize : ℝ) ∧
      let τ : ℝ := ε / (T.leafSize : ℝ)
      let H := heavySet (sgnFn T.eval) τ
      (H.card : ℝ) ≤ (T.leafSize : ℝ) ^ 2 / ε ∧
      disagreeProb T.eval (signHyp (fourierTrunc (sgnFn T.eval) H)) ≤ ε
  -- Full OSSS inequality (`Var(T) ≤ ∑ δ_i(T) Inf_i(T)`) and `Var(T) / log₂ s` variable discovery.
  osss_and_high_inf_var :
    ∀ {n : ℕ} (T : DecTree n),
      variance (sgnFn T.eval) ≤ ∑ j : Fin n, T.revealProb j * coordInf T.eval j ∧
      (0 < n → 2 ≤ T.leafSize → IsMonotone T.eval →
        ∃ i : Fin n,
          variance (sgnFn T.eval) / Real.logb 2 (T.leafSize : ℝ) ≤
            fourierCoeff (sgnFn T.eval) {i})
  -- Algorithm A: uniform-distribution low-degree Fourier PAC learner at `d = max 1 ⌈2 √(log₂ s)/ε⌉`.
  low_degree_pac_learner :
    ∀ {n M : ℕ}, 0 < M → ∀ (T : DecTree n), IsMonotone T.eval →
      ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      2 * ((degLeSet n (max 1 (Nat.ceil (2 * Real.sqrt (Real.logb 2 (T.leafSize : ℝ)) / ε)))).card
        : ℝ) / (ε * δ) ≤ (M : ℝ) →
      let d := max 1 (Nat.ceil (2 * Real.sqrt (Real.logb 2 (T.leafSize : ℝ)) / ε))
      (degLeSet n d).card ≤ (n + 1) ^ d ∧
      1 - δ ≤ sampleProb (fun xs : Sample n M =>
        disagreeProb T.eval (signHyp (empHyp T.eval (degLeSet n d) xs)) ≤ ε)
  -- Algorithm B: top-down OSSS-guided monotone DT learner with exact `C / (2 (C + r))` decay.
  top_down_monotone_dt_learner :
    ∀ {n : ℕ} (T : DecTree n), IsMonotone T.eval → 2 ≤ T.leafSize →
      ∀ {α : ℝ}, 0 < α → ∀ (choose : (BoolInput n → Bool) → Fin n),
      (∀ T' : DecTree n, IsMonotone T'.eval → T'.leafSize ≤ T.leafSize →
        α * (variance (sgnFn T'.eval) / Real.logb 2 (T.leafSize : ℝ)) ≤
          coordInf T'.eval (choose T'.eval)) →
      (∀ g : BoolInput n → Bool, 0 < variance (sgnFn g) → 0 < coordInf g (choose g)) →
      ∀ r : ℕ,
        let H := SplitTree.runRounds choose T.eval r
        let C := (Real.logb 2 (T.leafSize : ℝ) / α) ^ 2
        (H.toDecTree T.eval).leafSize ≤ 2 ^ r ∧
        disagreeProb T.eval (H.toDecTree T.eval).eval ≤ C / (2 * (C + (r : ℝ)))
  -- Sharpness witnesses: tight `Θ(√(log₂ s))` for `MAJ_{2k+1}`, exact `(3/2)^h` for `MAJ₃^{∘ h}`,
  -- and non-monotone `PARITY_n` contrast `I = n = log₂ s`.
  sharpness_and_parity_contrast :
    (∀ k : ℕ,
      let T := fullTree (2 * k + 1) (majOdd k)
      IsMonotone T.eval ∧
      Real.sqrt (Real.logb 2 (T.leafSize : ℝ) / 2) ≤ totalInf T.eval ∧
      totalInf T.eval ≤ Real.sqrt (Real.logb 2 (T.leafSize : ℝ))) ∧
    (∀ h : ℕ,
      IsMonotone (iterMaj3 h) ∧
      totalInf (iterMaj3 h) = (3 / 2 : ℝ) ^ h ∧
      (iterMaj3Tree h).leafSize = 2 * iterMaj3HalfLeaves h) ∧
    (∀ n : ℕ,
      let T := fullTree n (parityFn n)
      totalInf T.eval = (n : ℝ) ∧ totalInf T.eval = Real.logb 2 (T.leafSize : ℝ))
  -- Bridge 1 (`PNP.DeterministicQueryLiftingCore`): `DecTree ≃ QueryDT` and communication lifting.
  bridge_query_lifting :
    ∀ {n m : ℕ}, 0 < m → ∀ (T : DecTree n), IsMonotone T.eval →
      HasCCCost (liftedFn T.eval m) (T.depth * (Nat.log 2 m + 2)) ∧
      dtLeaves T.toQueryDT ≤ 2 ^ dtDepth T.toQueryDT ∧
      totalInf T.eval ≤ Real.sqrt (Real.logb 2 (dtLeaves T.toQueryDT : ℝ))
  -- Bridge 2 (`PNP.AC0ParityLowerBound`): `PARITY` low-degree barrier and `AC⁰` PRF distinguisher.
  bridge_ac0_parity :
    (∀ n : ℕ, failsLowDegreeSpan (fun m => m / 4) 32 n (parityTable n) = true) ∧
    (∀ d A k : ℕ, UsefulAgainstAC0 rsApproxProp d (fun n => A * (n + 2) ^ k)) ∧
    (∀ (d A k : ℕ) (F : AC0PRFEnsemble d (fun n => A * (n + 2) ^ k)),
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ac0PrfHits F rsApproxProp n = 0 ∧
        2 ^ (2 ^ n) ≤ 2 * uniformHits rsApproxProp n ∧
        2 ^ (2 ^ n) * F.seedCount n ≤
          2 * (uniformHits rsApproxProp n * F.seedCount n -
            ac0PrfHits F rsApproxProp n * 2 ^ (2 ^ n)))
  -- Bridge 3 (`PNP.ThresholdAndNaturalProofsFrontier`): threshold discrepancy & depth-2 vs depth-3 `TC⁰`.
  bridge_threshold_frontier :
    LargeDensity highDiscrepancyProp (fun _ => 2) ∧
    UsefulAgainstBitSize highDiscrepancyProp (fun m => m + m / 4) ∧
    (∀ n : ℕ, (ip2TC0Depth3Circuit (2 * n)).WellFormed ∧
      (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
      highDiscrepancyProp (2 * n) (ip2Table n) = true)
  -- Bridge 4 (`PNP.NaturalProofsBarrier`): abstract Razborov–Rudich barrier and anti-large witness.
  bridge_natural_proofs :
    (∀ {S invDenom : ℕ → ℕ} (F : PRFEnsemble S) (IsEasy : TruthTableProperty → Prop),
      (∀ D : TruthTableProperty, IsEasy D →
        ¬ ∃ n₀ : ℕ, ∀ n ≥ n₀, DistinguishesPRFWithInvAdvantage F D invDenom n) →
      ∀ P : TruthTableProperty,
        ¬ (IsEasy P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ (S : ℕ → ℕ), (∃ n₀ : ℕ, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
      (∀ n : ℕ, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1) ∧
      (∀ invDenom : ℕ → ℕ, (∃ n : ℕ, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
        ¬ LargeDensity (isFirstHardProp S) invDenom))

/-- **Capstone Theorem (`monotone_dt_learning_os07_atlas`):**
All fields of `MonotoneDTLearningOS07Atlas` hold unconditionally over the standard Lean 4 axioms. -/
theorem monotone_dt_learning_os07_atlas : MonotoneDTLearningOS07Atlas where
  fourier_and_monotone_identities f :=
    ⟨parseval_bool f, totalInf_eq_fourier f, fun hf => totalInf_eq_sum_deg1_of_monotone hf⟩
  influence_le_sqrt_size T hmono :=
    ⟨os07_monotone_dt_influence_le_two_sqrt_var_size T hmono,
      os07_monotone_dt_influence_le_sqrt_size T hmono⟩
  influence_le_sqrt_log2_size T hmono :=
    ⟨os07_monotone_dt_influence_le_two_sqrt_var_avgDepth T hmono,
      os07_monotone_dt_influence_le_sqrt_log2_size T hmono⟩
  dt_l1_and_heavy_approx T _ hε :=
    let h := dt_heavy_fourier_approx T hε
    ⟨dt_fourier_l1_le_leafSize T, h.1, h.2.2⟩
  osss_and_high_inf_var T :=
    ⟨osss_inequality T, fun hn hs hmono => os07_monotone_exists_large_deg1_fourier hn T hmono hs⟩
  low_degree_pac_learner hM T hmono _ _ hε hδ hM_ge :=
    os07_low_degree_fourier_learner hM T hmono hε hδ hM_ge
  top_down_monotone_dt_learner T hmono hs _ hα choose hchoose hpos r :=
    os07_top_down_monotone_dt_learner T hmono hs hα choose hchoose hpos r
  sharpness_and_parity_contrast :=
    ⟨fun k =>
      let h := os07_majOdd_tight_sharpness k
      ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩,
     fun h => ⟨iterMaj3_isMonotone h, iterMaj3_totalInf h, iterMaj3Tree_leafSize h⟩,
     fun n =>
      let h := parityFn_totalInf n
      ⟨h.2.1, h.2.2⟩⟩
  bridge_query_lifting hm T hmono :=
    let h := monotone_dt_query_lifting_bridge hm T hmono
    ⟨h.1, h.2.1, h.2.2.1⟩
  bridge_ac0_parity :=
    ⟨parity_satisfies_failsLowDegreeSpan, rsApproxProp_usefulAgainstAC0, ac0_prf_distinguished⟩
  bridge_threshold_frontier :=
    ⟨highDiscrepancyProp_largeDensity, highDiscrepancyProp_usefulAgainstBitSize, fun n =>
      let h := highDiscrepancyProp_fails_at_depth3_TC0 n
      ⟨h.1, h.2.1, h.2.2.2.2.2⟩⟩
  bridge_natural_proofs :=
    ⟨fun F IsEasy hSec P => razborov_rudich_barrier F IsEasy hSec P,
      fun S hS => firstHardTable_useful_yet_anti_large S hS⟩

end PNP.OS07MonotoneDT
