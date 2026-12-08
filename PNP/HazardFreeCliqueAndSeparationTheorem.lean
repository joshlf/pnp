/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HazardFreeCircuitCore
import PNP.HazardDerivativeMonotoneBridge
import PNP.KBitHazardFreeMuxCompiler
import PNP.RW92MatchingKWGameCore
import PNP.CGRSSMatchingSunflowerMonotoneLB
import PNP.MonotoneKWAndRazborovBarrier
import PNP.FM71CircuitAndComplexityTheorem
import PNP.RazborovUnprovabilityBarrier
import PNP.AlgebraicNaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Hazard-Free Separation Theorems & Complexity-Barrier Bridge (IKLLMS '19 / IKS '23)

This module proves unconditional exponential, superpolynomial, and exact cubic separations for
hazard-free Boolean DAG circuits by bridging `hazardFreeComplexity_eq_monotoneComplexity` (`L_u = L_+`)
directly to the repository's live monotone circuit lower bounds and complexity barriers
(Ikenmeyer, Komarath, Lenzen, Lysikov, Mokhov & Sreenivasaiah, *STOC '18*,
`doi:10.1145/3188745.3188912`; *J. ACM* 66(4), 2019, `doi:10.1145/3320123`;
Ikenmeyer, Komarath & Saurabh, *ITCS '23*, `doi:10.4230/LIPIcs.ITCS.2023.74`;
Jukna, *SIAM J. Discrete Math.* 35(2), 2021, `doi:10.1137/20M1355240`):

1. **Monotone-to-Hazard-Free Separation Bridge (Section 1):**
   Translates every well-formed monotone circuit lower bound directly into lower bounds on
   arbitrary hazard-free `DeMorganCircuit` size (`L_u(f)`) and proves that every smaller Boolean
   circuit computing `f` must suffer Kleene ternary hazards.

2. **Bipartite & General Perfect Matching Separations (Section 2):**
   Bridges `bipPMFn`, general `pmFn`, `oddFactorFn` (`Odd ∈ NC² ⊆ DSPACE(log² n)`), and
   `grigniSipserFn` (`f_k ∈ AC⁰` via `grigniSipserCircuit` of quadratic size) directly to
   `PNP.CGRSSMatchingSunflowerMonotoneLB`:
   - `2 ^ t ≤ hazardFreeComplexity (bipPMFn n)` and `2 ^ t ≤ hazardFreeComplexity (pmFn (n + n))`;
   - Super-quasipolynomial `bipPM_hazardFree_beats_quasipoly` beating `n ^ (d * (log₂ n + 1))`;
   - Unconditional `AC⁰` (`O(N^2)`) vs. `n ^ (d * (log₂ n)^k)` hazard-free hierarchy on
     `grigniSipserFn k N`.

3. **`k`-`CLIQUE` & Clique-Coloring Separators (Section 3):**
   Bridges `hasCliqueFn n k` and every monotone clique-coloring separator cleanly to
   `razborov_alon_boppana_exp_bound` (`2 ^ t ≤ L_u` for `256 * t ^ 8 ≤ n`, `k = t ^ 2 + 1`) and
   `razborov_alon_boppana_superpoly` (`A * n ^ d < L_u`).

4. **Boolean Matrix Multiplication Exact `2n³ - n²` Complexity (Section 4):**
   Bridges multi-output hazard-free Boolean DAGs `DeMorganMultiCircuit (2 * (n * n)) (n * n)`
   to `PNP.FM71.MonoCirc n n n` (`fm71_monotone_bmm_cubic_lb`), establishing:
   - Unconditional lower bound `≥ n ^ 3` `AND`, `≥ n ^ 2 * (n - 1)` `OR`, `≥ 2 * n ^ 3 - n ^ 2`
     gates total for every hazard-free `BMM_n` circuit;
   - Exact constructive attainment of `2 * n ^ 3 - n ^ 2` gates via `bmmHazardFreeWitness n`;
   - Asymptotic separation against any subcubic non-hazard-free `BmmCirc` family.

5. **Complexity Barriers & Single Peano-Guarded Capstone (Section 5):**
   Unifies the `k`-bit uncertainty compiler (`compileKBitHazardFree`, `2 · 3^n - 1` `MUX_n` leaves)
   and all hazard-free separations with the Peano-free Boolean and algebraic barriers, isolating
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final capstone
   theorem `hazardFree_and_grand_complexity_panorama`.
-/

set_option autoImplicit false

namespace PNP.HazardFreeCliqueAndSeparationTheorem

open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation (MonotoneCircuit InterpCircuit)
open PNP.MonotoneNCHierarchyCore (ComputesMonoFn)
open PNP.RW92MatchingKWGameCore (bipPMFn bipPMFn_monotone pmFn pmFn_monotone)
open PNP.CGRSSMatchingSunflowerMonotoneLB
  (cgrssVertexThreshold cgrss_bipPM_monotone_exp_lb cgrss_pm_general_monotone_exp_lb
   cgrss_match_beats_razborov85_quasipoly oddFactorFn oddFactorFn_monotone oddFactor_monotone_exp_lb
   oddFactor_in_NC2_and_DSPACE_log_sq oddFactor_negation_barrier grigniSipserFn
   grigniSipserFn_monotone grigniSipserCircuit grigniSipserFn_in_AC0
   grigniSipserFn_monotone_quasipoly_hierarchy_lb bipPM_negation_barrier)
open PNP.MonotoneKWAndRazborovBarrier
  (hasClique cliqueAssign coloringAssign SeparatesCliqueColoring
   razborov_alon_boppana_exp_bound razborov_alon_boppana_superpoly)
open PNP.FM71
  (BoolMat bmmMul matIdx matRow matCol matRow_matIdx matCol_matIdx leftMatIdx rightMatIdx
   encodePairMat encodePairMat_left encodePairMat_right BmmCirc MonoGate evalMonoGate MonoCirc
   schoolbookMonoCirc schoolbookMonoCirc_spec fm71_monotone_bmm_cubic_lb
   fm71_monotone_vs_nonmonotone_separation)
open PNP.HazardFreeCircuitCore
open PNP.HazardDerivativeMonotoneBridge
open PNP.KBitHazardFreeMuxCompiler

/-! ## Section 1: Monotone-to-Hazard-Free Separation Bridge -/

/-- Lift any well-formed hazard-free `DeMorganCircuit` computing a monotone Boolean function `f`
into an equal-size well-formed `MonotoneCircuit` computing `f`. -/
theorem deMorgan_hazardFree_yields_computesMonoFn {n : Nat} {f : Assignment n → Bool}
    (hf : IsMonotoneBool f) {C : DeMorganCircuit n} (hHF : C.IsHazardFreeFor f) :
    ComputesMonoFn (deMorganCircuitToMonotone C) f ∧
    (deMorganCircuitToMonotone C).size = C.size ∧
    monotoneComplexity hf ≤ C.size := by
  have hm := deMorganCircuitToMonotone_spec C
  have ⟨_, hszPos, hHFpos⟩ := posDeMorganCircuit_hazardFree_of_monotone hf hHF
  have hev : ∀ z : Assignment n, (deMorganCircuitToMonotone C).eval z = f z := fun z => by
    rw [hm.2.2 z]
    apply K3.ofBool_injective
    have hs := deMorganCircuit_toInterpCircuit_spec (toPositiveDeMorganCircuit C)
    have hK3 := hHFpos.2 (fun i => K3.ofBool (z i))
    rw [← hs.2.2.2, interpCircuitEvalK3_ofBool, hs.2.2.1] at hK3
    rw [hK3, hazardExt_ofBool]
  have hcomp : ComputesMonoFn (deMorganCircuitToMonotone C) f := ⟨hm.1 hHF.1, hev⟩
  have hle : monotoneComplexity hf ≤ C.size :=
    (monotoneComplexity_spec hf).2 C.size ⟨deMorganCircuitToMonotone C, hcomp.1, hcomp.2,
      hm.2.1.le⟩
  exact ⟨hcomp, hm.2.1, hle⟩

/-- Translate any lower bound on `MonotoneCircuit n` computing `f` directly into a lower bound
on every hazard-free `DeMorganCircuit n` for `f` and on `hazardFreeComplexity f`. -/
theorem hazardFree_lb_of_monotone_lb {n : Nat} {f : Assignment n → Bool} (hf : IsMonotoneBool f)
    {M : Nat} (hlb : ∀ C : MonotoneCircuit n, ComputesMonoFn C f → M ≤ C.size) :
    (∀ C : DeMorganCircuit n, C.IsHazardFreeFor f → M ≤ C.size) ∧
    M ≤ hazardFreeComplexity f := by
  have hC : ∀ C : DeMorganCircuit n, C.IsHazardFreeFor f → M ≤ C.size := fun C hHF => by
    obtain ⟨hcomp, hsz, _⟩ := deMorgan_hazardFree_yields_computesMonoFn hf hHF
    exact hsz ▸ hlb (deMorganCircuitToMonotone C) hcomp
  have hex : M ≤ hazardFreeComplexity f := by
    rw [hazardFreeComplexity_eq_monotoneComplexity hf]
    obtain ⟨MC, hWF, hev, hsz⟩ := (monotoneComplexity_spec hf).1
    exact (hlb MC ⟨hWF, hev⟩).trans hsz
  exact ⟨hC, hex⟩

/-- Strict-inequality counterpart of `hazardFree_lb_of_monotone_lb`. -/
theorem hazardFree_lt_of_monotone_lt {n : Nat} {f : Assignment n → Bool} (hf : IsMonotoneBool f)
    {M : Nat} (hlb : ∀ C : MonotoneCircuit n, ComputesMonoFn C f → M < C.size) :
    (∀ C : DeMorganCircuit n, C.IsHazardFreeFor f → M < C.size) ∧
    M < hazardFreeComplexity f := by
  obtain ⟨hC, hex⟩ := hazardFree_lb_of_monotone_lb hf (M := M + 1) (fun C hC => hlb C hC)
  exact ⟨fun C hHF => hC C hHF, hex⟩

/-- Any Boolean `DeMorganCircuit` computing a monotone function `f` with size strictly smaller than
a monotone circuit lower bound `M` MUST suffer Kleene ternary hazards. -/
theorem short_circuit_must_suffer_hazard {n : Nat} {f : Assignment n → Bool}
    (hf : IsMonotoneBool f) {M : Nat}
    (hlb : ∀ MC : MonotoneCircuit n, ComputesMonoFn MC f → M ≤ MC.size)
    {D : DeMorganCircuit n} (hsz : D.size < M) :
    ¬ D.IsHazardFreeFor f := by
  intro hHF
  have hge := (hazardFree_lb_of_monotone_lb hf hlb).1 D hHF
  omega

/-! ## Section 2: Bipartite & General Perfect Matching Exponential Separations -/

/-- `bipPMFn n` satisfies `PNP.HazardFreeCircuitCore.IsMonotoneBool`. -/
theorem bipPMFn_isMonotoneBool (n : Nat) : IsMonotoneBool (bipPMFn n) :=
  fun x y hxy hx => bipPMFn_monotone n x y hxy hx

/-- `pmFn N` satisfies `PNP.HazardFreeCircuitCore.IsMonotoneBool`. -/
theorem pmFn_isMonotoneBool (N : Nat) : IsMonotoneBool (pmFn N) :=
  fun x y hxy hx => pmFn_monotone N x y hxy hx

/-- `oddFactorFn m` satisfies `PNP.HazardFreeCircuitCore.IsMonotoneBool`. -/
theorem oddFactorFn_isMonotoneBool (m : Nat) : IsMonotoneBool (oddFactorFn m) :=
  fun _ _ hxy hx => oddFactorFn_monotone hxy hx

/-- `grigniSipserFn k N` satisfies `PNP.HazardFreeCircuitCore.IsMonotoneBool`. -/
theorem grigniSipserFn_isMonotoneBool (k N : Nat) : IsMonotoneBool (grigniSipserFn k N) :=
  fun _ _ hxy hx => grigniSipserFn_monotone k N hxy hx

/-- **Bipartite Perfect Matching Hazard-Free Exponential Lower Bound (IKLLMS '19 + CGRSS '26):**
For every `t ≥ 1` and `n ≥ cgrssVertexThreshold t`, every hazard-free De Morgan circuit for
`bipPMFn n` has size at least `2 ^ t`, so `2 ^ t ≤ hazardFreeComplexity (bipPMFn n)`. -/
theorem bipPM_hazardFree_exp_lb {n t : Nat} (ht : 1 ≤ t) (hn : cgrssVertexThreshold t ≤ n) :
    (∀ C : DeMorganCircuit (n * n), C.IsHazardFreeFor (bipPMFn n) → 2 ^ t ≤ C.size) ∧
    2 ^ t ≤ hazardFreeComplexity (bipPMFn n) :=
  hazardFree_lb_of_monotone_lb (bipPMFn_isMonotoneBool n)
    (fun C hC => cgrss_bipPM_monotone_exp_lb ht hn C hC)

/-- **Bipartite Perfect Matching Beats Quasipolynomial Bounds (`n ^ Ω(log n)`):**
For every `A, d : Nat`, for all sufficiently large `n`, `hazardFreeComplexity (bipPMFn n)`
strictly exceeds `A * (n + 2) ^ (d * (Nat.log 2 (n + 2) + 1))`. -/
theorem bipPM_hazardFree_beats_quasipoly (A d : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      A * (n + 2) ^ (d * (Nat.log 2 (n + 2) + 1)) < hazardFreeComplexity (bipPMFn n) ∧
      ∀ C : DeMorganCircuit (n * n), C.IsHazardFreeFor (bipPMFn n) →
        A * (n + 2) ^ (d * (Nat.log 2 (n + 2) + 1)) < C.size := by
  obtain ⟨n₀, hn₀⟩ := cgrss_match_beats_razborov85_quasipoly A d
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hC, hL⟩ := hazardFree_lt_of_monotone_lt (bipPMFn_isMonotoneBool n)
    (fun C hC => hn₀ n hn C hC)
  exact ⟨hL, hC⟩

/-- **General Graph Perfect Matching Hazard-Free Exponential Lower Bound:**
For every `t ≥ 1` and `n ≥ cgrssVertexThreshold t`, every hazard-free De Morgan circuit for
general graph perfect matching `pmFn (n + n)` has size at least `2 ^ t`. -/
theorem pm_general_hazardFree_exp_lb {n t : Nat} (ht : 1 ≤ t) (hn : cgrssVertexThreshold t ≤ n) :
    (∀ C : DeMorganCircuit ((n + n) * (n + n)),
      C.IsHazardFreeFor (pmFn (n + n)) → 2 ^ t ≤ C.size) ∧
    2 ^ t ≤ hazardFreeComplexity (pmFn (n + n)) :=
  hazardFree_lb_of_monotone_lb (pmFn_isMonotoneBool (n + n))
    (fun C hC => cgrss_pm_general_monotone_exp_lb ht hn C hC)

/-- **Odd-Factor Exponential Separation vs. `NC² ⊆ DSPACE(log² n)`:**
While `oddFactorFn` lies unconditionally in `NC² ⊆ DSPACE(log² n)` via `oddFactor_in_NC2_and_DSPACE_log_sq`,
every hazard-free circuit for `oddFactorFn (n + n)` requires exponential size `≥ 2 ^ t`, and
its negation admits no monotone separator (`oddFactor_negation_barrier`). -/
theorem oddFactor_hazardFree_exp_and_space_separation :
    (∀ {n t : Nat}, 1 ≤ t → cgrssVertexThreshold t ≤ n →
      2 ^ t ≤ hazardFreeComplexity (oddFactorFn (n + n)) ∧
      ∀ C : DeMorganCircuit ((n + n) * (n + n)),
        C.IsHazardFreeFor (oddFactorFn (n + n)) → 2 ^ t ≤ C.size) ∧
    (∀ {n : Nat}, 1 ≤ n → ∀ C : MonotoneCircuit ((n + n) * (n + n)),
      C.eval (fun _ => false) ≠ !oddFactorFn (n + n) (fun _ => false) ∨
      C.eval (fun _ => true) ≠ !oddFactorFn (n + n) (fun _ => true)) :=
  ⟨fun {n _t} ht hn =>
      let h := hazardFree_lb_of_monotone_lb (oddFactorFn_isMonotoneBool (n + n))
        (fun C hC => oddFactor_monotone_exp_lb ht hn C hC)
      ⟨h.2, h.1⟩,
   fun hn C => oddFactor_negation_barrier hn C⟩

/-- **Unconditional `AC⁰` (`O(N²)`) vs. `n ^ (log^k n)` Hazard-Free Hierarchy (`grigniSipserFn`):**
For every `k : Nat`, `grigniSipserFn k N` is unconditionally computed by the quadratic-size,
constant-depth `AC⁰` circuit `grigniSipserCircuit k N` (`depth ≤ 24 * k + 75`,
`size ≤ (24 * k + 77) * (N + 2) ^ 2`), yet for every `A, d : Nat` its hazard-free complexity
`L_u(grigniSipserFn k N)` strictly exceeds `A * (N + 2) ^ (d * (Nat.log 2 (N + 2)) ^ k)`
for all sufficiently large `N`. -/
theorem grigniSipser_ac0_vs_hazardFree_hierarchy (k A d : Nat) :
    (∀ N : Nat, (grigniSipserCircuit k N).WellFormed ∧
      (grigniSipserCircuit k N).size ≤ (24 * k + 77) * (N + 2) ^ 2 ∧
      (grigniSipserCircuit k N).depth ≤ 24 * k + 75 ∧
      ∀ x : Assignment N, (grigniSipserCircuit k N).eval x = grigniSipserFn k N x) ∧
    ∃ N₀ : Nat, ∀ N ≥ N₀,
      A * (N + 2) ^ (d * (Nat.log 2 (N + 2)) ^ k) < hazardFreeComplexity (grigniSipserFn k N) ∧
      ∀ C : DeMorganCircuit N, C.IsHazardFreeFor (grigniSipserFn k N) →
        A * (N + 2) ^ (d * (Nat.log 2 (N + 2)) ^ k) < C.size := by
  refine ⟨(grigniSipserFn_in_AC0 k).1, ?_⟩
  obtain ⟨N₀, hN₀⟩ := grigniSipserFn_monotone_quasipoly_hierarchy_lb k A d
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hC, hL⟩ := hazardFree_lt_of_monotone_lt (grigniSipserFn_isMonotoneBool k N)
    (fun C hC => hN₀ N hN C hC)
  exact ⟨hL, hC⟩

/-! ## Section 3: `k`-`CLIQUE` & Clique-Coloring Hazard-Free Separations -/

/-- Decidable Boolean indicator `hasCliqueFn n k` of the `k`-clique predicate `hasClique n k`. -/
noncomputable def hasCliqueFn (n k : Nat) (z : Assignment (n * n)) : Bool :=
  @decide (hasClique n k z) (Classical.propDecidable _)

/-- Characterization `hasCliqueFn n k z = true ↔ hasClique n k z`. -/
theorem hasCliqueFn_eq_true_iff (n k : Nat) (z : Assignment (n * n)) :
    hasCliqueFn n k z = true ↔ hasClique n k z := by
  dsimp only [hasCliqueFn]
  exact @decide_eq_true_iff (hasClique n k z) (Classical.propDecidable _)

/-- `hasCliqueFn n k` is monotone increasing (`IsMonotoneBool`). -/
theorem hasCliqueFn_isMonotoneBool (n k : Nat) : IsMonotoneBool (hasCliqueFn n k) := by
  intro x y hxy hx
  rw [hasCliqueFn_eq_true_iff] at hx ⊢
  obtain ⟨S, hcard, hclique⟩ := hx
  exact ⟨S, hcard, fun u hu v hv huv => hxy _ (hclique u hu v hv huv)⟩

/-- **Clique-Coloring Separator Hazard-Free Exponential Lower Bound (IKLLMS '19 + Razborov '85):**
For `2 ≤ t` and `256 * t ^ 8 ≤ n`, EVERY monotone function `f : Assignment (n * n) → Bool`
that accepts all `(t ^ 2 + 1)`-cliques and rejects all `t ^ 2`-colorings satisfies
`2 ^ t ≤ hazardFreeComplexity f` and `2 ^ t ≤ C.size` for every hazard-free `C`. -/
theorem hazardFree_separatesCliqueColoring_exp_lb {t n : Nat} (ht : 2 ≤ t)
    (hn : 256 * t ^ 8 ≤ n) {f : Assignment (n * n) → Bool} (hf : IsMonotoneBool f)
    (hclique : ∀ S : Finset (Fin n), S.card = t ^ 2 + 1 → f (cliqueAssign S) = true)
    (hcol : ∀ col : Fin n → Fin (t ^ 2), f (coloringAssign col) = false) :
    (∀ C : DeMorganCircuit (n * n), C.IsHazardFreeFor f → 2 ^ t ≤ C.size) ∧
    2 ^ t ≤ hazardFreeComplexity f := by
  refine hazardFree_lb_of_monotone_lb hf fun MC hMC => ?_
  have hsep : SeparatesCliqueColoring n (t ^ 2 + 1) MC := by
    refine ⟨fun S hS => (hMC.2 (cliqueAssign S)).trans (hclique S hS), fun col => ?_⟩
    exact (hMC.2 (coloringAssign col)).trans (hcol col)
  exact razborov_alon_boppana_exp_bound ht hn hsep

/-- **`k`-`CLIQUE` Hazard-Free Exponential Lower Bound (`2 ^ Ω(n ^ (1/8))`):**
Specializing `hazardFree_separatesCliqueColoring_exp_lb` directly to `hasCliqueFn n (t ^ 2 + 1)`. -/
theorem clique_hazardFree_exp_lb {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n) :
    (∀ C : DeMorganCircuit (n * n),
      C.IsHazardFreeFor (hasCliqueFn n (t ^ 2 + 1)) → 2 ^ t ≤ C.size) ∧
    2 ^ t ≤ hazardFreeComplexity (hasCliqueFn n (t ^ 2 + 1)) := by
  refine hazardFree_separatesCliqueColoring_exp_lb ht hn (hasCliqueFn_isMonotoneBool n (t ^ 2 + 1))
    (fun S hS => (hasCliqueFn_eq_true_iff _ _ _).mpr
      (PNP.MonotoneKWAndRazborovBarrier.hasClique_cliqueAssign hS))
    (fun col => ?_)
  cases h : hasCliqueFn n (t ^ 2 + 1) (coloringAssign col) with
  | false => rfl
  | true =>
      exact False.elim (PNP.MonotoneKWAndRazborovBarrier.not_hasClique_coloringAssign
        (Nat.le_add_left 1 _) col ((hasCliqueFn_eq_true_iff _ _ _).mp h))

/-- **Superpolynomial Hazard-Free Lower Bound for `CLIQUE` & Any Clique-Coloring Separator:**
For every polynomial degree `d` and constant `A`, there exists `N ≥ 1` such that for all `n ≥ N`,
there exists `k` (`1 ≤ k ≤ n`) for which EVERY hazard-free circuit separating `k`-cliques from
`(k - 1)`-colorings (and in particular computing `hasCliqueFn n k`) has size `> A * n ^ d`.
Hence any `O(n)` or polynomial-size Boolean circuit separating cliques from colorings MUST
suffer Kleene hazards. -/
theorem cliqueSeparator_hazardFree_superpoly (A d : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ k : Nat, 1 ≤ k ∧ k ≤ n ∧
        (A * n ^ d < hazardFreeComplexity (hasCliqueFn n k) ∧
        ∀ C : DeMorganCircuit (n * n), C.IsHazardFreeFor (hasCliqueFn n k) → A * n ^ d < C.size) ∧
        (∀ {f : Assignment (n * n) → Bool}, IsMonotoneBool f →
          (∀ S : Finset (Fin n), S.card = k → f (cliqueAssign S) = true) →
          (∀ col : Fin n → Fin (k - 1), f (coloringAssign col) = false) →
          (A * n ^ d < hazardFreeComplexity f ∧
          ∀ C : DeMorganCircuit (n * n), C.IsHazardFreeFor f → A * n ^ d < C.size)) ∧
        (∀ {f : Assignment (n * n) → Bool}, IsMonotoneBool f →
          (∀ S : Finset (Fin n), S.card = k → f (cliqueAssign S) = true) →
          (∀ col : Fin n → Fin (k - 1), f (coloringAssign col) = false) →
          ∀ D : DeMorganCircuit (n * n), D.size ≤ A * n ^ d → ¬ D.IsHazardFreeFor f) := by
  obtain ⟨N, hN⟩ := razborov_alon_boppana_superpoly A d
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnPos : 0 < n := by omega
  obtain ⟨k, hkn, hk⟩ := hN n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h1k : 1 ≤ k := by
    by_contra hk0
    have hkzero : k = 0 := by omega
    subst hkzero
    have hsep0 : SeparatesCliqueColoring n 0 ⟨[], .const true⟩ :=
      ⟨fun _ _ => rfl, fun col => False.elim (Fin.elim0 (col ⟨0, hnPos⟩))⟩
    have hlt := hk ⟨[], .const true⟩ hsep0
    simp [MonotoneCircuit.size] at hlt
  refine ⟨k, h1k, hkn, ?_, ?_, ?_⟩
  · have ⟨hC, hL⟩ := hazardFree_lt_of_monotone_lt (hasCliqueFn_isMonotoneBool n k) (M := A * n ^ d)
        fun MC hMC => by
      have hsep : SeparatesCliqueColoring n k MC := by
        refine ⟨fun S hS => (hMC.2 _).trans ((hasCliqueFn_eq_true_iff _ _ _).mpr
          (PNP.MonotoneKWAndRazborovBarrier.hasClique_cliqueAssign hS)), fun col => ?_⟩
        rw [hMC.2]
        cases h : hasCliqueFn n k (coloringAssign col) with
        | false => rfl
        | true =>
            exact False.elim (PNP.MonotoneKWAndRazborovBarrier.not_hasClique_coloringAssign
              h1k col ((hasCliqueFn_eq_true_iff _ _ _).mp h))
      exact hk MC hsep
    exact ⟨hL, hC⟩
  · intro f hf hcl hcol
    have ⟨hC, hL⟩ := hazardFree_lt_of_monotone_lt hf (M := A * n ^ d) fun MC hMC => by
      have hsep : SeparatesCliqueColoring n k MC :=
        ⟨fun S hS => (hMC.2 _).trans (hcl S hS), fun col => (hMC.2 _).trans (hcol col)⟩
      exact hk MC hsep
    exact ⟨hL, hC⟩
  · intro f hf hcl hcol D hsz hHF
    have ⟨hC, _⟩ := hazardFree_lt_of_monotone_lt hf (M := A * n ^ d) fun MC hMC => by
      have hsep : SeparatesCliqueColoring n k MC :=
        ⟨fun S hS => (hMC.2 _).trans (hcl S hS), fun col => (hMC.2 _).trans (hcol col)⟩
      exact hk MC hsep
    have hgt := hC D hHF
    omega

/-! ## Section 4: Boolean Matrix Multiplication Exact `2n³ - n²` Complexity -/

/-- Multi-output De Morgan Boolean DAG circuit with `m` inputs and `k` outputs. -/
structure DeMorganMultiCircuit (m k : Nat) where
  -- Shared topological gate list.
  gates : List (DeMorganGate m)
  -- Wire reference for each of the `k` outputs.
  out : Fin k → DeMorganWire m
  deriving DecidableEq, Repr

/-- Total gate count of a `DeMorganMultiCircuit`. -/
def DeMorganMultiCircuit.size {m k : Nat} (C : DeMorganMultiCircuit m k) : Nat :=
  C.gates.length

/-- Single-output slice of a `DeMorganMultiCircuit` at output coordinate `o : Fin k`. -/
def DeMorganMultiCircuit.outputCircuit {m k : Nat} (C : DeMorganMultiCircuit m k)
    (o : Fin k) : DeMorganCircuit m where
  gates := C.gates
  output := C.out o

/-- Well-formedness of a `DeMorganMultiCircuit`: every output slice is acyclic. -/
def DeMorganMultiCircuit.WellFormed {m k : Nat} (C : DeMorganMultiCircuit m k) : Prop :=
  ∀ o : Fin k, (C.outputCircuit o).WellFormed

/-- Boolean evaluation of output `o` of `C : DeMorganMultiCircuit m k`. -/
def DeMorganMultiCircuit.eval {m k : Nat} (C : DeMorganMultiCircuit m k)
    (z : Assignment m) (o : Fin k) : Bool :=
  (C.outputCircuit o).eval z

/-- Three-valued Kleene evaluation of output `o` of `C : DeMorganMultiCircuit m k`. -/
def DeMorganMultiCircuit.evalK3 {m k : Nat} (C : DeMorganMultiCircuit m k)
    (x : Fin m → K3) (o : Fin k) : K3 :=
  (C.outputCircuit o).evalK3 x

/-- `C : DeMorganMultiCircuit m k` is hazard-free for multi-output function `f` iff every
output slice is hazard-free for `fun z => f z o`. -/
def DeMorganMultiCircuit.IsHazardFreeFor {m k : Nat} (C : DeMorganMultiCircuit m k)
    (f : Assignment m → Fin k → Bool) : Prop :=
  ∀ o : Fin k, (C.outputCircuit o).IsHazardFreeFor (fun z => f z o)

/-- Positivity predicate for `DeMorganMultiCircuit`: every output slice uses only positive literals. -/
def isPositiveMulti {m k : Nat} (C : DeMorganMultiCircuit m k) : Prop :=
  ∀ o : Fin k, isPositiveCircuit (C.outputCircuit o)

/-- Componentwise positive projection of a `DeMorganMultiCircuit` preserving shared gates. -/
def toPositiveDeMorganMultiCircuit {m k : Nat} (C : DeMorganMultiCircuit m k) :
    DeMorganMultiCircuit m k where
  gates := C.gates.map toPositiveDeMorganGate
  out := fun o => toPositiveDeMorganWire (C.out o)

/-- Multi-output flattened Boolean matrix multiplication function `BMM_n`. -/
def bmmOutFn (n : Nat) (z : Assignment (2 * (n * n))) (o : Fin (n * n)) : Bool :=
  let A : BoolMat n := fun i j => z (leftMatIdx i j)
  let B : BoolMat n := fun i j => z (rightMatIdx i j)
  bmmMul A B (matRow o) (matCol o)

/-- Evaluating `bmmOutFn n` on `encodePairMat A B` recovers `bmmMul A B`. -/
theorem bmmOutFn_encodePairMat {n : Nat} (A B : BoolMat n) (i j : Fin n) :
    bmmOutFn n (encodePairMat A B) (matIdx i j) = bmmMul A B i j := by
  have hA : (fun i' j' => encodePairMat A B (leftMatIdx i' j')) = A := by
    funext i' j'; exact encodePairMat_left A B i' j'
  have hB : (fun i' j' => encodePairMat A B (rightMatIdx i' j')) = B := by
    funext i' j'; exact encodePairMat_right A B i' j'
  dsimp only [bmmOutFn]; rw [hA, hB, matRow_matIdx, matCol_matIdx]

private theorem encodePairMat_reconstruct {n : Nat} (z : Assignment (2 * (n * n))) :
    encodePairMat (fun i j => z (leftMatIdx i j)) (fun i j => z (rightMatIdx i j)) = z := by
  funext idx
  by_cases h : idx.val < n * n
  · have hleft : leftMatIdx (matRow ⟨idx.val, h⟩) (matCol ⟨idx.val, h⟩) = idx := by
      apply Fin.ext
      dsimp only [leftMatIdx, matIdx, matRow, matCol]
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp at h
        · exact hn
      have hdiv := Nat.div_add_mod idx.val n
      rw [Nat.mul_comm] at hdiv; exact hdiv
    simp only [encodePairMat, h, ↓reduceDIte, PNP.FM71.encodeSingleMat]
    exact congrArg z hleft
  · have hn2 : ¬ (idx.val < n * n) := h
    have hsub : idx.val - n * n < n * n := by have := idx.isLt; omega
    have hright : rightMatIdx (matRow ⟨idx.val - n * n, hsub⟩) (matCol ⟨idx.val - n * n, hsub⟩) = idx := by
      apply Fin.ext
      dsimp only [rightMatIdx, matIdx, matRow, matCol]
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp at hsub
        · exact hn
      have hdiv := Nat.div_add_mod (idx.val - n * n) n
      rw [Nat.mul_comm] at hdiv
      omega
    simp only [encodePairMat, hn2, ↓reduceDIte, PNP.FM71.encodeSingleMat]
    exact congrArg z hright

/-- Every output coordinate of `bmmOutFn n` is monotone increasing (`IsMonotoneBool`). -/
theorem bmmOutFn_isMonotoneBool (n : Nat) (o : Fin (n * n)) :
    IsMonotoneBool (fun z => bmmOutFn n z o) := by
  intro x y hxy hx
  dsimp only [bmmOutFn, bmmMul] at hx ⊢
  rw [List.any_eq_true] at hx ⊢
  obtain ⟨k, hkmem, hkb⟩ := hx
  rw [Bool.and_eq_true] at hkb
  exact ⟨k, hkmem, (Bool.and_eq_true _ _).mpr ⟨hxy _ hkb.1, hxy _ hkb.2⟩⟩

/-- Positive projection of a hazard-free multi-output BMM circuit stays positive, well-formed,
equal-size, and hazard-free for `bmmOutFn n`. -/
theorem toPositiveDeMorganMulti_bmm_spec {n : Nat}
    {C : DeMorganMultiCircuit (2 * (n * n)) (n * n)}
    (hHF : C.IsHazardFreeFor (bmmOutFn n)) :
    (toPositiveDeMorganMultiCircuit C).WellFormed ∧
    isPositiveMulti (toPositiveDeMorganMultiCircuit C) ∧
    (toPositiveDeMorganMultiCircuit C).size = C.size ∧
    (toPositiveDeMorganMultiCircuit C).IsHazardFreeFor (bmmOutFn n) ∧
    ∀ z o, (toPositiveDeMorganMultiCircuit C).eval z o = bmmOutFn n z o := by
  have hSlice : ∀ o : Fin (n * n),
      (toPositiveDeMorganMultiCircuit C).outputCircuit o =
        toPositiveDeMorganCircuit (C.outputCircuit o) := fun _ => rfl
  have hPos : isPositiveMulti (toPositiveDeMorganMultiCircuit C) := fun o => by
    rw [hSlice o]; exact toPositiveDeMorganCircuit_isPositive (C.outputCircuit o)
  have hHF' : (toPositiveDeMorganMultiCircuit C).IsHazardFreeFor (bmmOutFn n) := fun o => by
    rw [hSlice o]
    exact (posDeMorganCircuit_hazardFree_of_monotone (bmmOutFn_isMonotoneBool n o) (hHF o)).2.2
  have hev : ∀ z o, (toPositiveDeMorganMultiCircuit C).eval z o = bmmOutFn n z o := fun z o => by
    apply K3.ofBool_injective
    have hs := deMorganCircuit_toInterpCircuit_spec
      ((toPositiveDeMorganMultiCircuit C).outputCircuit o)
    have hk := (hHF' o).2 (fun i => K3.ofBool (z i))
    dsimp only [DeMorganMultiCircuit.eval]
    rw [← hs.2.2.2, interpCircuitEvalK3_ofBool, hs.2.2.1] at hk
    rw [hk, hazardExt_ofBool]
  refine ⟨fun o => (hHF' o).1, hPos, by simp [toPositiveDeMorganMultiCircuit, DeMorganMultiCircuit.size],
    hHF', hev⟩

private def bmmPrefixGates (n : Nat) : List (MonoGate n n n) :=
  (List.finRange (n * n)).map (fun k => .inputA (matRow k) (matCol k)) ++
  (List.finRange (n * n)).map (fun k => .inputB (matRow k) (matCol k)) ++
  [.const false, .const true]

private def dmWireToMonoIdx (n : Nat) : DeMorganWire (2 * (n * n)) → Nat
  | .const false => 2 * (n * n)
  | .const true => 2 * (n * n) + 1
  | .lit v _ => v.val
  | .gate idx => 2 * (n * n) + 2 + idx

private def dmGateToMonoGate (n : Nat) : DeMorganGate (2 * (n * n)) → MonoGate n n n
  | .and l r => .and (dmWireToMonoIdx n l) (dmWireToMonoIdx n r)
  | .or l r => .or (dmWireToMonoIdx n l) (dmWireToMonoIdx n r)

/-- Embed any `DeMorganMultiCircuit (2 * (n * n)) (n * n)` into `FM71.MonoCirc n n n` with
`andCount + orCount = D.size` (and `ComputesBmm` whenever `D` is positive, well-formed, and
computes `bmmOutFn n`). -/
def dmPosToMonoCirc (n : Nat) (D : DeMorganMultiCircuit (2 * (n * n)) (n * n)) : MonoCirc n n n where
  gates := bmmPrefixGates n ++ D.gates.map (dmGateToMonoGate n)
  out := fun i j =>
    let idx := dmWireToMonoIdx n (D.out (matIdx i j))
    if idx < (bmmPrefixGates n ++ D.gates.map (dmGateToMonoGate n)).length then idx else 0
  out_lt := fun i j => by
    have hpre : (bmmPrefixGates n).length = 2 * (n * n) + 2 := by
      simp [bmmPrefixGates, List.length_append, List.length_map, List.length_finRange]; omega
    dsimp only
    split_ifs with h
    · exact h
    · rw [List.length_append, hpre]; omega

private theorem list_drop_eq_getElem_cons {α : Type} :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length),
      xs.drop i = xs[i] :: xs.drop (i + 1)
  | [], _, hi => (by cases hi)
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => list_drop_eq_getElem_cons xs i (Nat.lt_of_succ_lt_succ hi)

/-- Gate-count & BMM-computation specification of `dmPosToMonoCirc`. -/
theorem dmPosToMonoCirc_spec {n : Nat} (D : DeMorganMultiCircuit (2 * (n * n)) (n * n)) :
    (dmPosToMonoCirc n D).andCount + (dmPosToMonoCirc n D).orCount = D.size ∧
    (D.WellFormed → isPositiveMulti D → (∀ z o, D.eval z o = bmmOutFn n z o) →
      (dmPosToMonoCirc n D).ComputesBmm) := by
  have hpreLen : (bmmPrefixGates n).length = 2 * (n * n) + 2 := by
    simp [bmmPrefixGates, List.length_append, List.length_map, List.length_finRange]; omega
  have hcount : (dmPosToMonoCirc n D).andCount + (dmPosToMonoCirc n D).orCount = D.size := by
    have hzero : ∀ (p : MonoGate n n n → Bool) (gs : List (MonoGate n n n)),
        (∀ g ∈ gs, p g = false) → gs.countP p = 0 := fun p gs hgs => by
      rw [List.countP_eq_zero]
      exact fun g hg => by rw [hgs g hg]; decide
    have hpreZero : ∀ (p : MonoGate n n n → Bool),
        (∀ k : Fin (n * n), p (.inputA (matRow k) (matCol k)) = false) →
        (∀ k : Fin (n * n), p (.inputB (matRow k) (matCol k)) = false) →
        p (.const false) = false → p (.const true) = false →
        (bmmPrefixGates n).countP p = 0 := fun p hpA hpB hpF hpT =>
      hzero p (bmmPrefixGates n) fun g hg => by
        simp only [bmmPrefixGates, List.mem_append, List.mem_map, List.mem_cons,
          List.not_mem_nil, or_false] at hg
        rcases hg with (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) | (rfl | rfl)
        · exact hpA k
        · exact hpB k
        · exact hpF
        · exact hpT
    have hmapGen : ∀ (p q : MonoGate n n n → Bool) (gs : List (DeMorganGate (2 * (n * n)))),
        (∀ l r, p (.and (dmWireToMonoIdx n l) (dmWireToMonoIdx n r)) = true ∧
                q (.and (dmWireToMonoIdx n l) (dmWireToMonoIdx n r)) = false) →
        (∀ l r, p (.or (dmWireToMonoIdx n l) (dmWireToMonoIdx n r)) = false ∧
                q (.or (dmWireToMonoIdx n l) (dmWireToMonoIdx n r)) = true) →
        (gs.map (dmGateToMonoGate n)).countP p +
          (gs.map (dmGateToMonoGate n)).countP q = gs.length := by
      intro p q gs hpqA hpqO
      induction gs with
      | nil => rfl
      | cons g gs ih =>
          cases g with
          | and l r =>
              simp only [List.map_cons, List.countP_cons, dmGateToMonoGate, (hpqA l r).1,
                (hpqA l r).2, ↓reduceIte, Bool.false_eq_true, List.length_cons]
              omega
          | or l r =>
              simp only [List.map_cons, List.countP_cons, dmGateToMonoGate, (hpqO l r).1,
                (hpqO l r).2, ↓reduceIte, Bool.false_eq_true, List.length_cons]
              omega
    dsimp only [MonoCirc.andCount, MonoCirc.orCount, dmPosToMonoCirc, DeMorganMultiCircuit.size]
    rw [List.countP_append, List.countP_append]
    rw [hpreZero _ (fun _ => rfl) (fun _ => rfl) rfl rfl,
      hpreZero _ (fun _ => rfl) (fun _ => rfl) rfl rfl, Nat.zero_add, Nat.zero_add]
    exact hmapGen _ _ D.gates (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
  refine ⟨hcount, fun hWF hPos hEv A B i j => ?_⟩
  let mono := dmPosToMonoCirc n D
  let gates := mono.gates
  let z := encodePairMat A B
  let pre := bmmPrefixGates n
  have hpreGet : ∀ idx : Nat, idx < pre.length → gates[idx]? = pre[idx]? := fun idx hidx => by
    dsimp only [gates, mono, dmPosToMonoCirc, pre]
    exact List.getElem?_append_left hidx
  let xs₁ : List (MonoGate n n n) :=
    (List.finRange (n * n)).map (fun k => MonoGate.inputA (matRow k) (matCol k))
  let xs₂ : List (MonoGate n n n) :=
    (List.finRange (n * n)).map (fun k => MonoGate.inputB (matRow k) (matCol k))
  let xsFull : List (MonoGate n n n) := (xs₁ ++ xs₂) ++ [.const false, .const true]
  have hpreEq : pre = xsFull := rfl
  have hpreGetA : ∀ k : Fin (n * n), gates[k.val]? = some (.inputA (matRow k) (matCol k)) := fun k => by
    rw [hpreGet k.val (by dsimp only [pre]; rw [hpreLen]; omega), hpreEq]
    dsimp only [xsFull]
    have h1 : k.val < (xs₁ ++ xs₂).length := by
      simp only [xs₁, xs₂, List.length_append, List.length_map, List.length_finRange]
      have := k.isLt; omega
    have h2 : k.val < xs₁.length := by
      simp only [xs₁, List.length_map, List.length_finRange]; exact k.isLt
    rw [List.getElem?_append_left h1, List.getElem?_append_left h2, List.getElem?_eq_getElem h2]
    simp [xs₁]
  have hpreGetB : ∀ k : Fin (n * n), gates[n * n + k.val]? = some (.inputB (matRow k) (matCol k)) :=
    fun k => by
      rw [hpreGet (n * n + k.val) (by dsimp only [pre]; rw [hpreLen]; have := k.isLt; omega), hpreEq]
      dsimp only [xsFull]
      have h1 : n * n + k.val < (xs₁ ++ xs₂).length := by
        simp only [xs₁, xs₂, List.length_append, List.length_map, List.length_finRange]
        have := k.isLt; omega
      have h2 : k.val < xs₂.length := by
        simp only [xs₂, List.length_map, List.length_finRange]; exact k.isLt
      rw [List.getElem?_append_left h1, List.getElem?_append_right (by simp [xs₁]),
        show xs₁.length = n * n from by simp [xs₁], Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem h2]
      simp [xs₂]
  have hpreGetFalse : gates[2 * (n * n)]? = some (.const false) := by
    rw [hpreGet (2 * (n * n)) (by dsimp only [pre]; rw [hpreLen]; omega)]
    dsimp only [pre, bmmPrefixGates]
    have hl12 : ((List.finRange (n * n)).map (fun k => MonoGate.inputA (matRow k) (matCol k)) ++
        (List.finRange (n * n)).map (fun k => MonoGate.inputB (matRow k) (matCol k))).length =
        2 * (n * n) := by simp; omega
    rw [List.getElem?_append_right hl12.le, hl12, Nat.sub_self]; rfl
  have hpreGetTrue : gates[2 * (n * n) + 1]? = some (.const true) := by
    rw [hpreGet (2 * (n * n) + 1) (by dsimp only [pre]; rw [hpreLen]; omega)]
    dsimp only [pre, bmmPrefixGates]
    have hl12 : ((List.finRange (n * n)).map (fun k => MonoGate.inputA (matRow k) (matCol k)) ++
        (List.finRange (n * n)).map (fun k => MonoGate.inputB (matRow k) (matCol k))).length =
        2 * (n * n) := by simp; omega
    rw [List.getElem?_append_right (by rw [hl12]; omega), hl12, Nat.add_sub_cancel_left]; rfl
  have hwireLT : ∀ {bound : Nat} {w : DeMorganWire (2 * (n * n))},
      w.valid bound = true → dmWireToMonoIdx n w < 2 * (n * n) + 2 + bound := by
    intro bound w hw
    rcases w with b | ⟨v, _⟩ | idx
    · cases b <;> simp [dmWireToMonoIdx] <;> omega
    · simp only [dmWireToMonoIdx]; have := v.isLt; omega
    · have hidx : idx < bound := of_decide_eq_true hw
      simp only [dmWireToMonoIdx]; omega
  let vals := evalDeMorganGates z D.gates []
  have hvalsLen : vals.length = D.gates.length := by
    dsimp only [vals]; rw [evalDeMorganGates_length, List.length_nil, Nat.zero_add]
  have hgateVal : ∀ idx : Nat, idx < D.gates.length →
      evalMonoGate gates A B (2 * (n * n) + 2 + idx) = vals.getD idx false := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | h idx ih =>
      intro hidx
      have hgateGet : gates[2 * (n * n) + 2 + idx]? = some (dmGateToMonoGate n D.gates[idx]) := by
        dsimp only [gates, mono, dmPosToMonoCirc]
        rw [List.getElem?_append_right (by rw [hpreLen]; omega), hpreLen, Nat.add_sub_cancel_left,
          List.getElem?_map, List.getElem?_eq_getElem hidx]; rfl
      have hvalIdx : D.gates[idx].valid idx = true := (hWF (matIdx i j)).2 idx hidx
      have hposG : isPositiveGate D.gates[idx] := (hPos (matIdx i j)).2 idx hidx
      have hdmVal : vals.getD idx false =
          D.gates[idx].eval z (evalDeMorganGates z (D.gates.take idx) []) := by
        dsimp only [vals]
        have hsp : D.gates = D.gates.take idx ++ D.gates[idx] :: D.gates.drop (idx + 1) := by
          rw [← list_drop_eq_getElem_cons D.gates idx hidx, List.take_append_drop]
        conv_lhs => rw [hsp]
        have hstep : evalDeMorganGates z (D.gates[idx] :: D.gates.drop (idx + 1))
            (evalDeMorganGates z (D.gates.take idx) []) =
            evalDeMorganGates z (D.gates.drop (idx + 1))
              (evalDeMorganGates z (D.gates.take idx) [] ++
                [D.gates[idx].eval z (evalDeMorganGates z (D.gates.take idx) [])]) := rfl
        have hpre : (evalDeMorganGates z (D.gates.take idx) []).length = idx := by
          rw [evalDeMorganGates_length, List.length_nil, Nat.zero_add, List.length_take_of_le hidx.le]
        have hlen1 : idx < (evalDeMorganGates z (D.gates.take idx) [] ++
            [D.gates[idx].eval z (evalDeMorganGates z (D.gates.take idx) [])]).length := by
          rw [List.length_append, hpre, List.length_singleton]; omega
        rw [evalDeMorganGates_append, hstep, List.getD_eq_getElem?_getD,
          evalDeMorganGates_getElem?_prefix z _ _ idx hlen1,
          List.getElem?_append_right hpre.le, hpre, Nat.sub_self, List.getElem?_cons_zero]; rfl
      have hevalW : ∀ {w : DeMorganWire (2 * (n * n))},
          w.valid idx = true → isPositiveWire w →
          evalMonoGate gates A B (dmWireToMonoIdx n w) =
            w.eval z (evalDeMorganGates z (D.gates.take idx) []) := fun {w} hw hp => by
        rcases w with b | ⟨v, s⟩ | k
        · cases b
          · simp [dmWireToMonoIdx, DeMorganWire.eval]; rw [evalMonoGate, hpreGetFalse]
          · simp [dmWireToMonoIdx, DeMorganWire.eval]; rw [evalMonoGate, hpreGetTrue]
        · have hs : s = true := hp
          subst hs
          simp only [dmWireToMonoIdx, DeMorganWire.eval, beq_true]
          by_cases hv : v.val < n * n
          · rw [evalMonoGate, hpreGetA ⟨v.val, hv⟩]
            dsimp only [z, encodePairMat, PNP.FM71.encodeSingleMat]
            simp only [hv, ↓reduceDIte]
          · have hv2 : n * n ≤ v.val := Nat.le_of_not_lt hv
            have hsub : v.val - n * n < n * n := by have := v.isLt; omega
            have hEq : n * n + (v.val - n * n) = v.val := Nat.add_sub_cancel' hv2
            rw [← hEq, evalMonoGate, hpreGetB ⟨v.val - n * n, hsub⟩]
            simp only [z, encodePairMat, hv, ↓reduceDIte, PNP.FM71.encodeSingleMat]
        · have hk : k < idx := of_decide_eq_true hw
          have hkG : k < D.gates.length := lt_trans hk hidx
          have hih := ih k hk hkG
          have hwTake : DeMorganWire.eval z (evalDeMorganGates z (D.gates.take idx) []) (.gate k) =
              vals.getD k false := by
            have hsp : D.gates = D.gates.take idx ++ D.gates.drop idx :=
              (List.take_append_drop idx D.gates).symm
            dsimp only [vals]
            conv_rhs => rw [hsp]
            have hltTake : k < (evalDeMorganGates z (D.gates.take idx) []).length := by
              rw [evalDeMorganGates_length, List.length_nil, Nat.zero_add,
                List.length_take_of_le hidx.le]; exact hk
            simp only [DeMorganWire.eval, List.getD_eq_getElem?_getD, evalDeMorganGates_append,
              evalDeMorganGates_getElem?_prefix z _ _ k hltTake]
          rw [dmWireToMonoIdx, hih, hwTake]
      rw [evalMonoGate, hgateGet, hdmVal]
      cases hg : D.gates[idx] with
      | and l r =>
          rw [hg] at hvalIdx hposG
          simp only [DeMorganGate.valid, Bool.and_eq_true] at hvalIdx
          have hu : dmWireToMonoIdx n l < 2 * (n * n) + 2 + idx := hwireLT hvalIdx.1
          have hv : dmWireToMonoIdx n r < 2 * (n * n) + 2 + idx := hwireLT hvalIdx.2
          simp only [dmGateToMonoGate, hu, hv, ↓reduceDIte, DeMorganGate.eval]
          rw [hevalW hvalIdx.1 hposG.1, hevalW hvalIdx.2 hposG.2]
      | or l r =>
          rw [hg] at hvalIdx hposG
          simp only [DeMorganGate.valid, Bool.and_eq_true] at hvalIdx
          have hu : dmWireToMonoIdx n l < 2 * (n * n) + 2 + idx := hwireLT hvalIdx.1
          have hv : dmWireToMonoIdx n r < 2 * (n * n) + 2 + idx := hwireLT hvalIdx.2
          simp only [dmGateToMonoGate, hu, hv, ↓reduceDIte, DeMorganGate.eval]
          rw [hevalW hvalIdx.1 hposG.1, hevalW hvalIdx.2 hposG.2]
  have houtIdx : dmWireToMonoIdx n (D.out (matIdx i j)) <
      (bmmPrefixGates n ++ D.gates.map (dmGateToMonoGate n)).length := by
    have hlt := hwireLT (hWF (matIdx i j)).1
    rw [List.length_append, List.length_map, hpreLen]; exact hlt
  have houtEq : mono.out i j = dmWireToMonoIdx n (D.out (matIdx i j)) := by
    dsimp only [mono, dmPosToMonoCirc]; simp only [houtIdx, ↓reduceIte]
  rw [houtEq]
  have hEvIJ := (hEv z (matIdx i j)).trans (bmmOutFn_encodePairMat A B i j)
  rw [← hEvIJ]
  change evalMonoGate gates A B (dmWireToMonoIdx n (D.out (matIdx i j))) =
    (D.out (matIdx i j)).eval z vals
  have hposOut : isPositiveWire (D.out (matIdx i j)) := (hPos (matIdx i j)).1
  rcases hwo : D.out (matIdx i j) with b | ⟨v, s⟩ | idx
  · cases b
    · simp [dmWireToMonoIdx, DeMorganWire.eval]; rw [evalMonoGate, hpreGetFalse]
    · simp [dmWireToMonoIdx, DeMorganWire.eval]; rw [evalMonoGate, hpreGetTrue]
  · rw [hwo] at hposOut
    have hs : s = true := hposOut
    subst hs
    simp only [dmWireToMonoIdx, DeMorganWire.eval, beq_true]
    by_cases hv : v.val < n * n
    · rw [evalMonoGate, hpreGetA ⟨v.val, hv⟩]
      simp [z, encodePairMat, PNP.FM71.encodeSingleMat, hv]
    · have hv2 : n * n ≤ v.val := Nat.le_of_not_lt hv
      have hsub : v.val - n * n < n * n := by have := v.isLt; omega
      have hEq : n * n + (v.val - n * n) = v.val := Nat.add_sub_cancel' hv2
      rw [← hEq, evalMonoGate, hpreGetB ⟨v.val - n * n, hsub⟩]
      simp [z, encodePairMat, PNP.FM71.encodeSingleMat, hv]
  · have hvalOut := (hWF (matIdx i j)).1
    dsimp only [DeMorganMultiCircuit.outputCircuit] at hvalOut
    rw [hwo] at hvalOut
    exact hgateVal idx (of_decide_eq_true hvalOut)

private def monoToDmStep {n : Nat} (src : List (MonoGate n n n))
    (st : List (DeMorganGate (2 * (n * n))) × List (DeMorganWire (2 * (n * n))))
    (t : Nat) : List (DeMorganGate (2 * (n * n))) × List (DeMorganWire (2 * (n * n))) :=
  match src[t]? with
  | none => (st.1, st.2 ++ [.const false])
  | some (.inputA i k) => (st.1, st.2 ++ [.lit (leftMatIdx i k) true])
  | some (.inputB k j) => (st.1, st.2 ++ [.lit (rightMatIdx k j) true])
  | some (.const b) => (st.1, st.2 ++ [.const b])
  | some (.and u v) =>
      if u < t ∧ v < t then
        let wl := st.2.getD u (.const false)
        let wr := st.2.getD v (.const false)
        (st.1 ++ [.and wl wr], st.2 ++ [.gate st.1.length])
      else (st.1, st.2 ++ [.const false])
  | some (.or u v) =>
      if u < t ∧ v < t then
        let wl := st.2.getD u (.const false)
        let wr := st.2.getD v (.const false)
        (st.1 ++ [.or wl wr], st.2 ++ [.gate st.1.length])
      else (st.1, st.2 ++ [.const false])

private def monoToDmRun {n : Nat} (src : List (MonoGate n n n)) :
    Nat → List (DeMorganGate (2 * (n * n))) × List (DeMorganWire (2 * (n * n)))
  | 0 => ([], [])
  | t + 1 => monoToDmStep src (monoToDmRun src t) t

/-- Convert any `FM71.MonoCirc n n n` into a positive, well-formed `DeMorganMultiCircuit`
by folding `.inputA`, `.inputB`, and `.const` gates directly into wires and keeping only
acyclic `.and`/`.or` gates (`size ≤ M.andCount + M.orCount`). -/
def monoCircToDeMorganMulti {n : Nat} (M : MonoCirc n n n) :
    DeMorganMultiCircuit (2 * (n * n)) (n * n) where
  gates := (monoToDmRun M.gates M.gates.length).1
  out := fun o => (monoToDmRun M.gates M.gates.length).2.getD (M.out (matRow o) (matCol o)) (.const false)

/-- Exact specification of `monoCircToDeMorganMulti`: positive, well-formed, size bounded by
`M.andCount + M.orCount`, and computing `bmmOutFn n` hazards-free whenever `M.ComputesBmm`. -/
theorem monoCircToDeMorganMulti_spec {n : Nat} (M : MonoCirc n n n) :
    (monoCircToDeMorganMulti M).WellFormed ∧
    isPositiveMulti (monoCircToDeMorganMulti M) ∧
    (monoCircToDeMorganMulti M).size ≤ M.andCount + M.orCount ∧
    (M.ComputesBmm →
      (monoCircToDeMorganMulti M).IsHazardFreeFor (bmmOutFn n) ∧
      ∀ z o, (monoCircToDeMorganMulti M).eval z o = bmmOutFn n z o) := by
  let isAnd : MonoGate n n n → Bool := fun g => match g with | .and _ _ => true | _ => false
  let isOr : MonoGate n n n → Bool := fun g => match g with | .or _ _ => true | _ => false
  let isAndOr : MonoGate n n n → Bool := fun g => isAnd g || isOr g
  have hAO : M.gates.countP isAndOr = M.andCount + M.orCount := by
    dsimp only [MonoCirc.andCount, MonoCirc.orCount]
    induction M.gates with
    | nil => rfl
    | cons g gs ih =>
        cases g with
        | inputA _ _ => simp only [List.countP_cons, isAndOr, isAnd, isOr, Bool.false_or,
            Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
        | inputB _ _ => simp only [List.countP_cons, isAndOr, isAnd, isOr, Bool.false_or,
            Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
        | const _ => simp only [List.countP_cons, isAndOr, isAnd, isOr, Bool.false_or,
            Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
        | and _ _ =>
            simp only [List.countP_cons, isAndOr, isAnd, isOr, Bool.true_or, ↓reduceIte,
              Bool.false_eq_true, Nat.add_zero, ih]; omega
        | or _ _ =>
            simp only [List.countP_cons, isAndOr, isAnd, isOr, Bool.false_or, ↓reduceIte,
              Bool.false_eq_true, Nat.add_zero, ih]; omega
  have hmem : ∀ {α : Type} (xs : List α) (i : Nat) (d : α), i < xs.length → xs.getD i d ∈ xs :=
    fun xs i d hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  have hrun : ∀ t : Nat,
      let st := monoToDmRun M.gates t
      st.2.length = t ∧
      st.1.length ≤ (M.gates.take t).countP isAndOr ∧
      (∀ i (hi : i < st.1.length), st.1[i].valid i = true ∧ isPositiveGate st.1[i]) ∧
      (∀ w ∈ st.2, w.valid st.1.length = true ∧ isPositiveWire w) ∧
      (∀ (A B : BoolMat n) (s : Nat), s < t →
        (st.2.getD s (.const false)).eval (encodePairMat A B)
          (evalDeMorganGates (encodePairMat A B) st.1 []) = evalMonoGate M.gates A B s) := by
    intro t
    induction t with
    | zero =>
        exact ⟨rfl, Nat.zero_le _, fun _ h => (by cases h), fun _ h => (by cases h),
          fun _ _ _ h => (by cases h)⟩
    | succ t ih =>
        obtain ⟨hlen2, hlen1, hgs, hws, hev⟩ := ih
        let st := monoToDmRun M.gates t
        have htake : (M.gates.take (t + 1)).countP isAndOr =
            (M.gates.take t).countP isAndOr +
              match M.gates[t]? with
              | some (.and _ _) | some (.or _ _) => 1
              | _ => 0 := by
          by_cases htl : t < M.gates.length
          · rw [List.take_succ_eq_append_getElem htl, List.countP_append,
              List.getElem?_eq_getElem htl]
            congr 1; cases hgt : M.gates[t] <;> rfl
          · have hge : M.gates.length ≤ t := Nat.le_of_not_lt htl
            rw [List.take_of_length_le (by omega), List.take_of_length_le hge,
              List.getElem?_eq_none hge]
            simp
        have hstep_push : ∀ (gs' : List (DeMorganGate (2 * (n * n))))
            (w' : DeMorganWire (2 * (n * n))),
            (gs' = st.1 ∨ ∃ gNew : DeMorganGate (2 * (n * n)),
              gs' = st.1 ++ [gNew] ∧ gNew.valid st.1.length = true ∧ isPositiveGate gNew) →
            w'.valid gs'.length = true → isPositiveWire w' →
            (∀ A B, w'.eval (encodePairMat A B) (evalDeMorganGates (encodePairMat A B) gs' []) =
              evalMonoGate M.gates A B t) →
            (st.2 ++ [w']).length = t + 1 ∧
            (∀ i (hi : i < gs'.length), gs'[i].valid i = true ∧ isPositiveGate gs'[i]) ∧
            (∀ w ∈ st.2 ++ [w'], w.valid gs'.length = true ∧ isPositiveWire w) ∧
            (∀ (A B : BoolMat n) (s : Nat), s < t + 1 →
              ((st.2 ++ [w']).getD s (.const false)).eval (encodePairMat A B)
                (evalDeMorganGates (encodePairMat A B) gs' []) =
                evalMonoGate M.gates A B s) := by
          intro gs' w' hgsEq hw'V hw'P hw'Ev
          have hgsLen : st.1.length ≤ gs'.length := by
            rcases hgsEq with rfl | ⟨gNew, rfl, _⟩
            · exact Nat.le_refl _
            · rw [List.length_append, List.length_singleton]; omega
          refine ⟨by rw [List.length_append, List.length_singleton, hlen2], ?_, ?_, ?_⟩
          · intro i hi
            rcases hgsEq with rfl | ⟨gNew, rfl, hgV, hgP⟩
            · exact hgs i hi
            · have hi' : i < st.1.length + 1 := by simpa using hi
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi') with hlt | rfl
              · rw [List.getElem_append_left hlt]; exact hgs i hlt
              · let gs := st.1 ++ [gNew]
                have hs : gs[st.1.length]? = some gNew := by
                  dsimp only [gs]
                  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                have hget : gs[st.1.length]'hi = gNew := by
                  have h1 : gs[st.1.length]? = some (gs[st.1.length]'hi) := List.getElem?_eq_getElem hi
                  rw [hs] at h1; exact Option.some.inj h1.symm
                change DeMorganGate.valid st.1.length (gs[st.1.length]'hi) = true ∧
                  isPositiveGate (gs[st.1.length]'hi)
                rw [hget]; exact ⟨hgV, hgP⟩
          · intro w hw
            rcases List.mem_append.mp hw with hmw | hsing
            · exact ⟨DeMorganWire.valid_mono hgsLen (hws w hmw).1, (hws w hmw).2⟩
            · rw [List.mem_singleton.mp hsing]; exact ⟨hw'V, hw'P⟩
          · intro A B s hs
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
            · have hsl : s < st.2.length := hlen2.symm ▸ hlt
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hsl,
                ← List.getD_eq_getElem?_getD]
              have hwsS := hws (st.2.getD s (.const false)) (hmem st.2 s (.const false) hsl)
              rcases hgsEq with rfl | ⟨gNew, rfl, _⟩
              · exact hev A B s hlt
              · rw [DeMorganWire.eval_append _ st.1 [gNew] hwsS.1]
                exact hev A B s hlt
            · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen2.le, hlen2,
                Nat.sub_self, List.getElem?_cons_zero]
              exact hw'Ev A B
        dsimp only [monoToDmRun, monoToDmStep]
        cases hm : M.gates[t]? with
        | none =>
            have hp := hstep_push st.1 (.const false) (Or.inl rfl) rfl trivial fun A B => by
              rw [evalMonoGate, hm]; rfl
            refine ⟨hp.1, ?_, hp.2.1, hp.2.2.1, hp.2.2.2⟩
            rw [htake, hm]; exact hlen1
        | some gate =>
            cases gate with
            | inputA i k =>
                have hp := hstep_push st.1 (.lit (leftMatIdx i k) true) (Or.inl rfl) rfl rfl
                  fun A B => by
                    rw [evalMonoGate, hm]
                    simp [DeMorganWire.eval, encodePairMat_left]
                refine ⟨hp.1, ?_, hp.2.1, hp.2.2.1, hp.2.2.2⟩
                rw [htake, hm]; exact hlen1
            | inputB k j =>
                have hp := hstep_push st.1 (.lit (rightMatIdx k j) true) (Or.inl rfl) rfl rfl
                  fun A B => by
                    rw [evalMonoGate, hm]
                    simp [DeMorganWire.eval, encodePairMat_right]
                refine ⟨hp.1, ?_, hp.2.1, hp.2.2.1, hp.2.2.2⟩
                rw [htake, hm]; exact hlen1
            | const b =>
                have hp := hstep_push st.1 (.const b) (Or.inl rfl) rfl trivial fun A B => by
                  rw [evalMonoGate, hm]; rfl
                refine ⟨hp.1, ?_, hp.2.1, hp.2.2.1, hp.2.2.2⟩
                rw [htake, hm]; exact hlen1
            | and u v =>
                by_cases huv : u < t ∧ v < t
                · have hlu : u < st.2.length := hlen2.symm ▸ huv.1
                  have hlv : v < st.2.length := hlen2.symm ▸ huv.2
                  let wl := st.2.getD u (.const false)
                  let wr := st.2.getD v (.const false)
                  have hwl : wl.valid st.1.length = true ∧ isPositiveWire wl :=
                    hws wl (hmem st.2 u (.const false) hlu)
                  have hwr : wr.valid st.1.length = true ∧ isPositiveWire wr :=
                    hws wr (hmem st.2 v (.const false) hlv)
                  have hp := hstep_push (st.1 ++ [.and wl wr]) (.gate st.1.length)
                    (Or.inr ⟨.and wl wr, rfl, by simp [DeMorganGate.valid, hwl.1, hwr.1],
                      ⟨hwl.2, hwr.2⟩⟩)
                    (by simp [DeMorganWire.valid]) trivial fun A B => by
                      rw [evalMonoGate, hm]
                      simp only [huv.1, huv.2, ↓reduceDIte]
                      change (evalDeMorganGates (encodePairMat A B) (st.1 ++ [.and wl wr]) []).getD
                        st.1.length false = _
                      have hlenSt : (evalDeMorganGates (encodePairMat A B) st.1 []).length =
                          st.1.length := by
                        rw [evalDeMorganGates_length, List.length_nil, Nat.zero_add]
                      have hsuf : evalDeMorganGates (encodePairMat A B) (st.1 ++ [.and wl wr]) [] =
                          evalDeMorganGates (encodePairMat A B) st.1 [] ++
                            [(DeMorganGate.and wl wr).eval (encodePairMat A B)
                              (evalDeMorganGates (encodePairMat A B) st.1 [])] := by
                        rw [evalDeMorganGates_append]; rfl
                      rw [hsuf, List.getD_eq_getElem?_getD,
                        List.getElem?_append_right hlenSt.le, hlenSt, Nat.sub_self,
                        List.getElem?_cons_zero, Option.getD_some]
                      dsimp only [DeMorganGate.eval, wl, wr]
                      rw [hev A B u huv.1, hev A B v huv.2]
                  simp only [huv, and_self, ↓reduceIte]
                  refine ⟨hp.1, ?_, hp.2.1, hp.2.2.1, hp.2.2.2⟩
                  rw [List.length_append, List.length_singleton, htake, hm]
                  dsimp only; omega
                · have hp := hstep_push st.1 (.const false) (Or.inl rfl) rfl trivial fun A B => by
                    rw [evalMonoGate, hm]
                    dsimp only [DeMorganWire.eval]
                    split_ifs with hu hv
                    · exact False.elim (huv ⟨hu, hv⟩)
                    · rfl
                    · rfl
                  simp only [huv, ↓reduceIte]
                  refine ⟨hp.1, ?_, hp.2.1, hp.2.2.1, hp.2.2.2⟩
                  rw [htake, hm]; dsimp only; omega
            | or u v =>
                by_cases huv : u < t ∧ v < t
                · have hlu : u < st.2.length := hlen2.symm ▸ huv.1
                  have hlv : v < st.2.length := hlen2.symm ▸ huv.2
                  let wl := st.2.getD u (.const false)
                  let wr := st.2.getD v (.const false)
                  have hwl : wl.valid st.1.length = true ∧ isPositiveWire wl :=
                    hws wl (hmem st.2 u (.const false) hlu)
                  have hwr : wr.valid st.1.length = true ∧ isPositiveWire wr :=
                    hws wr (hmem st.2 v (.const false) hlv)
                  have hp := hstep_push (st.1 ++ [.or wl wr]) (.gate st.1.length)
                    (Or.inr ⟨.or wl wr, rfl, by simp [DeMorganGate.valid, hwl.1, hwr.1],
                      ⟨hwl.2, hwr.2⟩⟩)
                    (by simp [DeMorganWire.valid]) trivial fun A B => by
                      rw [evalMonoGate, hm]
                      simp only [huv.1, huv.2, ↓reduceDIte]
                      change (evalDeMorganGates (encodePairMat A B) (st.1 ++ [.or wl wr]) []).getD
                        st.1.length false = _
                      have hlenSt : (evalDeMorganGates (encodePairMat A B) st.1 []).length =
                          st.1.length := by
                        rw [evalDeMorganGates_length, List.length_nil, Nat.zero_add]
                      have hsuf : evalDeMorganGates (encodePairMat A B) (st.1 ++ [.or wl wr]) [] =
                          evalDeMorganGates (encodePairMat A B) st.1 [] ++
                            [(DeMorganGate.or wl wr).eval (encodePairMat A B)
                              (evalDeMorganGates (encodePairMat A B) st.1 [])] := by
                        rw [evalDeMorganGates_append]; rfl
                      rw [hsuf, List.getD_eq_getElem?_getD,
                        List.getElem?_append_right hlenSt.le, hlenSt, Nat.sub_self,
                        List.getElem?_cons_zero, Option.getD_some]
                      dsimp only [DeMorganGate.eval, wl, wr]
                      rw [hev A B u huv.1, hev A B v huv.2]
                  simp only [huv, and_self, ↓reduceIte]
                  refine ⟨hp.1, ?_, hp.2.1, hp.2.2.1, hp.2.2.2⟩
                  rw [List.length_append, List.length_singleton, htake, hm]
                  dsimp only; omega
                · have hp := hstep_push st.1 (.const false) (Or.inl rfl) rfl trivial fun A B => by
                    rw [evalMonoGate, hm]
                    dsimp only [DeMorganWire.eval]
                    split_ifs with hu hv
                    · exact False.elim (huv ⟨hu, hv⟩)
                    · rfl
                    · rfl
                  simp only [huv, ↓reduceIte]
                  refine ⟨hp.1, ?_, hp.2.1, hp.2.2.1, hp.2.2.2⟩
                  rw [htake, hm]; dsimp only; omega
  obtain ⟨hlen2, hlen1, hgs, hws, hev⟩ := hrun M.gates.length
  have houtMem : ∀ o : Fin (n * n),
      (monoToDmRun M.gates M.gates.length).2.getD (M.out (matRow o) (matCol o)) (.const false) ∈
        (monoToDmRun M.gates M.gates.length).2 := fun o => by
    have hlt : M.out (matRow o) (matCol o) < (monoToDmRun M.gates M.gates.length).2.length :=
      hlen2.symm ▸ M.out_lt (matRow o) (matCol o)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt
  have hWF : (monoCircToDeMorganMulti M).WellFormed := fun o =>
    ⟨(hws _ (houtMem o)).1, fun i hi => (hgs i hi).1⟩
  have hPos : isPositiveMulti (monoCircToDeMorganMulti M) := fun o =>
    ⟨(hws _ (houtMem o)).2, fun i hi => (hgs i hi).2⟩
  have hSz : (monoCircToDeMorganMulti M).size ≤ M.andCount + M.orCount := by
    dsimp only [DeMorganMultiCircuit.size, monoCircToDeMorganMulti]
    rw [List.take_length, hAO] at hlen1
    exact hlen1
  refine ⟨hWF, hPos, hSz, fun hComp => ?_⟩
  have hevZ : ∀ z o, (monoCircToDeMorganMulti M).eval z o = bmmOutFn n z o := fun z o => by
    let A : BoolMat n := fun i j => z (leftMatIdx i j)
    let B : BoolMat n := fun i j => z (rightMatIdx i j)
    have hz : z = encodePairMat A B := (encodePairMat_reconstruct z).symm
    rw [hz]
    dsimp only [DeMorganMultiCircuit.eval, DeMorganCircuit.eval, DeMorganMultiCircuit.outputCircuit,
      monoCircToDeMorganMulti]
    rw [hev A B (M.out (matRow o) (matCol o)) (M.out_lt _ _), hComp A B (matRow o) (matCol o)]
    have hA : (fun i' j' => encodePairMat A B (leftMatIdx i' j')) = A :=
      funext fun i' => funext fun j' => encodePairMat_left A B i' j'
    have hB : (fun i' j' => encodePairMat A B (rightMatIdx i' j')) = B :=
      funext fun i' => funext fun j' => encodePairMat_right A B i' j'
    dsimp only [bmmOutFn]; rw [hA, hB]
  refine ⟨fun o => ?_, hevZ⟩
  have hHF := posDeMorganCircuit_hazardFree (hWF o) (hPos o)
  refine ⟨hHF.1, fun x => (hHF.2 x).trans ?_⟩
  congr 1; funext z; exact hevZ z o

/-- Constructive positive hazard-free De Morgan circuit for `BMM_n` attaining the exact gate count
`2 * n ^ 3 - n ^ 2` (for `n ≥ 1`, and `0` for `n = 0`). -/
def bmmHazardFreeWitness (n : Nat) : DeMorganMultiCircuit (2 * (n * n)) (n * n) :=
  monoCircToDeMorganMulti (schoolbookMonoCirc n n n)

/-- **Boolean Matrix Multiplication Exact `2n³ - n²` Hazard-Free Complexity (IKLLMS '19 Cor 1.8):**
1. Every well-formed hazard-free `DeMorganMultiCircuit (2 * (n * n)) (n * n)` computing `bmmOutFn n`
   embeds into a monotone `BMM_n` circuit `M : MonoCirc n n n` with `M.andCount + M.orCount = C.size`,
   forcing `n ^ 3 ≤ M.andCount`, `1 ≤ n → n ^ 2 * (n - 1) ≤ M.orCount`, and `2 * n ^ 3 - n ^ 2 ≤ C.size`.
2. `bmmHazardFreeWitness n` is well-formed, positive, hazard-free for `bmmOutFn n`, and has
   size **exactly `2 * n ^ 3 - n ^ 2`**. -/
theorem hazardFree_bmm_exact_cubic_complexity (n : Nat) :
    (∀ C : DeMorganMultiCircuit (2 * (n * n)) (n * n), C.IsHazardFreeFor (bmmOutFn n) →
      ∃ M : MonoCirc n n n, M.ComputesBmm ∧ M.andCount + M.orCount = C.size ∧
        n ^ 3 ≤ M.andCount ∧ (1 ≤ n → n ^ 2 * (n - 1) ≤ M.orCount) ∧
        2 * n ^ 3 - n ^ 2 ≤ C.size) ∧
    ((bmmHazardFreeWitness n).WellFormed ∧ isPositiveMulti (bmmHazardFreeWitness n) ∧
      (bmmHazardFreeWitness n).IsHazardFreeFor (bmmOutFn n) ∧
      (bmmHazardFreeWitness n).size = 2 * n ^ 3 - n ^ 2) := by
  obtain ⟨hlb, hsb, hsbAnd, hsbOr⟩ := fm71_monotone_bmm_cubic_lb n
  have hLB : ∀ C : DeMorganMultiCircuit (2 * (n * n)) (n * n),
      C.IsHazardFreeFor (bmmOutFn n) →
      ∃ M : MonoCirc n n n, M.ComputesBmm ∧ M.andCount + M.orCount = C.size ∧
        n ^ 3 ≤ M.andCount ∧ (1 ≤ n → n ^ 2 * (n - 1) ≤ M.orCount) ∧
        2 * n ^ 3 - n ^ 2 ≤ C.size := fun C hHF => by
    obtain ⟨hPosWF, hPos, hPosSz, _, hPosEv⟩ := toPositiveDeMorganMulti_bmm_spec hHF
    let M := dmPosToMonoCirc n (toPositiveDeMorganMultiCircuit C)
    obtain ⟨hcnt, hcomp⟩ := dmPosToMonoCirc_spec (toPositiveDeMorganMultiCircuit C)
    have hMcomp : M.ComputesBmm := hcomp hPosWF hPos hPosEv
    obtain ⟨hand, hor⟩ := hlb M hMcomp
    have hMsum : M.andCount + M.orCount = C.size := by
      have hc : M.andCount + M.orCount = (toPositiveDeMorganMultiCircuit C).size := hcnt
      exact hc.trans hPosSz
    have htot : 2 * n ^ 3 - n ^ 2 ≤ C.size := by
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · simp
      · have hor1 := hor hn1
        have heq : n ^ 3 + n ^ 2 * (n - 1) = 2 * n ^ 3 - n ^ 2 := by
          have : n ^ 3 = n ^ 2 * n := by ring
          have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn1
          zify [hn1, show n ^ 2 ≤ 2 * n ^ 3 by nlinarith]; ring
        omega
    exact ⟨M, hMcomp, hMsum, hand, hor, htot⟩
  obtain ⟨hWwf, hWpos, hWsz, hWhf⟩ := monoCircToDeMorganMulti_spec (schoolbookMonoCirc n n n)
  have hWspec := hWhf hsb
  have hWeq : (bmmHazardFreeWitness n).size = 2 * n ^ 3 - n ^ 2 := by
    obtain ⟨_, _, _, _, _, htot⟩ := hLB (bmmHazardFreeWitness n) hWspec.1
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · have : (schoolbookMonoCirc 0 0 0).andCount = 0 := hsbAnd
      have : (schoolbookMonoCirc 0 0 0).orCount = 0 := by simp [schoolbookMonoCirc, MonoCirc.orCount]
      dsimp only [bmmHazardFreeWitness] at hWsz ⊢; omega
    · have hor1 := hsbOr hn1
      have hup : (bmmHazardFreeWitness n).size ≤ 2 * n ^ 3 - n ^ 2 := by
        have heq : n ^ 3 + n ^ 2 * (n - 1) = 2 * n ^ 3 - n ^ 2 := by
          have : n ^ 3 = n ^ 2 * n := by ring
          have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn1
          zify [hn1, show n ^ 2 ≤ 2 * n ^ 3 by nlinarith]; ring
        dsimp only [bmmHazardFreeWitness] at hWsz ⊢; omega
      omega
  exact ⟨hLB, hWwf, hWpos, hWspec.1, hWeq⟩

/-- **Subcubic Non-Hazard-Free vs. Hazard-Free `BMM_n` Separation:**
Any subcubic Boolean `BMM` circuit family (`(bmmC n).gates.length ^ q ≤ K * n ^ p` with `p < 3 * q`)
strictly beats every hazard-free `BMM_n` circuit for all sufficiently large `n`. -/
theorem hazardFree_bmm_vs_subcubic_nonhazardFree_separation {p q K : ℕ} (hq : 1 ≤ q)
    (hsub : p < 3 * q) (bmmC : ∀ n : ℕ, BmmCirc n)
    (hsize : ∀ n : ℕ, 1 ≤ n → (bmmC n).gates.length ^ q ≤ K * n ^ p) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : DeMorganMultiCircuit (2 * (n * n)) (n * n),
      C.IsHazardFreeFor (bmmOutFn n) → (bmmC n).gates.length < C.size := by
  obtain ⟨N₀, hN₀⟩ := fm71_monotone_vs_nonmonotone_separation hq hsub bmmC hsize
  refine ⟨N₀, fun n hn C hHF => ?_⟩
  obtain ⟨M, hMcomp, hcnt, _, _, _⟩ := (hazardFree_bmm_exact_cubic_complexity n).1 C hHF
  exact (hN₀ n hn M hMcomp).trans_le (by omega)

/-! ## Section 5: Unified Separations & Complexity Barriers (Single Peano-Guarded Capstone) -/

/-- Bundles the `k`-bit uncertainty compiler theorems (`compileKnownPosMuxK`, `compileKnownPosMaj3`,
`compileKBitHazardFree`, `kBitCompiler_oneBit_demo_witness`) with the tight `2 * 3 ^ n - 1`
hazard-free formula leaf bound for `muxFn n`. -/
theorem kBitCompiler_and_mux_sharpness_summary :
    (∀ {k m : Nat} (C : InterpCircuit (k + m)), C.WellFormed →
      (compileKnownPosMuxK C).WellFormed ∧
      (compileKnownPosMuxK C).size = 2 ^ k * (2 * C.size) + 4 * (2 ^ k - 1) ∧
      (compileKnownPosMaj3 C).WellFormed ∧
      (compileKnownPosMaj3 C).size = 2 ^ k * (2 * C.size) + 4 * (2 ^ k - 1) ∧
      (∀ x : Fin (k + m) → K3, (∀ j : Fin m, x ⟨k + j.val, by omega⟩ ≠ .unk) →
        (compileKnownPosMuxK C).evalK3 x = hazardExt C.eval x)) ∧
    (∀ {n : Nat} (k : Nat) (C : DeMorganCircuit n), C.WellFormed →
      (compileKBitHazardFree k C).WellFormed ∧
      (∀ a : Assignment n, (compileKBitHazardFree k C).eval a = C.eval a) ∧
      (∀ x : Fin n → K3, unkCount x ≤ k →
        (compileKBitHazardFree k C).evalK3 x = hazardExt C.eval x)) ∧
    (∀ n : Nat,
      (muxFormula n).IsHazardFreeFor (muxFn n) ∧
      (muxFormula n).leafCount = 2 * 3 ^ n - 1 ∧
      ∀ F : DeMorganFormula (n + 2 ^ n), F.IsHazardFreeFor (muxFn n) → 2 * 3 ^ n - 1 ≤ F.leafCount) ∧
    (mux1ConsensusCircuit.WellFormed ∧ mux1ConsensusCircuit.size = 6 ∧
      (muxFormula 1).leafCount = 5 ∧ rawMux1DeMorganCircuit.size = 3) := by
  refine ⟨fun {k m} C hWF => ?_, fun {n} k C hWF => ?_, fun n => ?_, ?_⟩
  · obtain ⟨hwf1, hsz1, _, hk1⟩ := compileKnownPosMuxK_spec C hWF
    obtain ⟨hwf2, hsz2, _, _⟩ := compileKnownPosMaj3_spec C hWF
    exact ⟨hwf1, hsz1, hwf2, hsz2, hk1⟩
  · obtain ⟨hwf, hev, hk3, _⟩ := compileKBitHazardFree_spec k C hWF
    exact ⟨hwf, hev, hk3⟩
  · exact mux_hazardFree_formula_leafCount_exact n
  · obtain ⟨_, hleaf, _, ⟨hconsWF, _⟩, hcsz⟩ := mux1_leaf_vs_gate_comparison
    exact ⟨hconsWF, hcsz, hleaf, rfl⟩

/-- **Unconditional Hazard-Free Separations & Peano-Free Complexity Barriers (`bad=0`, zero Peano):**
Unifies every unconditional hazard-free exponential, superpolynomial, and cubic separation from
Sections 1–4 together with the Peano-free Boolean and algebraic complexity barriers
(`RazborovUnprovability.four_barriers_p_vs_np_grand_synthesis`,
`AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis`, and
`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`), using strictly standard
Lean axioms `{propext, Classical.choice, Quot.sound}`. -/
theorem hazardFree_unconditional_separations_and_peano_free_barriers :
    -- (1) Exact L_u = L_+ bridge & k-bit compiler sharpness:
    ((∀ {n : Nat} {f : Assignment n → Bool} (hf : IsMonotoneBool f),
        hazardFreeComplexity f = monotoneComplexity hf) ∧
      (∀ n : Nat, (muxFormula n).IsHazardFreeFor (muxFn n) ∧
        (muxFormula n).leafCount = 2 * 3 ^ n - 1 ∧
        ∀ F : DeMorganFormula (n + 2 ^ n),
          F.IsHazardFreeFor (muxFn n) → 2 * 3 ^ n - 1 ≤ F.leafCount)) ∧
    -- (2) Perfect matching (bipPMFn, pmFn, oddFactorFn ∈ NC², grigniSipserFn ∈ AC⁰ vs L_u hierarchy):
    ((∀ {n t : Nat}, 1 ≤ t → cgrssVertexThreshold t ≤ n →
        2 ^ t ≤ hazardFreeComplexity (bipPMFn n) ∧
        2 ^ t ≤ hazardFreeComplexity (pmFn (n + n))) ∧
      (∀ A d : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀,
        A * (n + 2) ^ (d * (Nat.log 2 (n + 2) + 1)) < hazardFreeComplexity (bipPMFn n)) ∧
      (∀ k A d : Nat, ∃ N₀ : Nat, ∀ N ≥ N₀,
        A * (N + 2) ^ (d * (Nat.log 2 (N + 2)) ^ k) < hazardFreeComplexity (grigniSipserFn k N))) ∧
    -- (3) k-CLIQUE & clique-coloring separators (2^Ω(n^{1/8}) & superpolynomial vs poly-size):
    ((∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n →
        2 ^ t ≤ hazardFreeComplexity (hasCliqueFn n (t ^ 2 + 1))) ∧
      (∀ A d : Nat, ∃ N : Nat, ∀ n ≥ N, ∃ k : Nat, 1 ≤ k ∧ k ≤ n ∧
        A * n ^ d < hazardFreeComplexity (hasCliqueFn n k))) ∧
    -- (4) Boolean matrix multiplication exact 2n³ - n² hazard-free complexity:
    (∀ n : Nat,
      (∀ C : DeMorganMultiCircuit (2 * (n * n)) (n * n),
        C.IsHazardFreeFor (bmmOutFn n) → 2 * n ^ 3 - n ^ 2 ≤ C.size) ∧
      ((bmmHazardFreeWitness n).IsHazardFreeFor (bmmOutFn n) ∧
        (bmmHazardFreeWitness n).size = 2 * n ^ 3 - n ^ 2)) ∧
    -- (5) Peano-free complexity barriers (Boolean + Algebraic + Choice-Free Core):
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      PNP.RazborovUnprovability.BoundedArithmeticBarrier ∧
      (∀ (F : Type) [Field F] (k : Nat) (C : PNP.AlgebraicNaturalProofsCore.SetMultilinearCirc F k),
        C.toMvPoly = PNP.AlgebraicNaturalProofsCore.diagProdPoly k F → 2 ^ k ≤ C.size) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  refine ⟨⟨fun hf => hazardFreeComplexity_eq_monotoneComplexity hf,
      fun n => mux_hazardFree_formula_leafCount_exact n⟩,
    ⟨fun ht hn => ⟨(bipPM_hazardFree_exp_lb ht hn).2, (pm_general_hazardFree_exp_lb ht hn).2⟩,
      fun A d => let ⟨n₀, hn₀⟩ := bipPM_hazardFree_beats_quasipoly A d; ⟨n₀, fun n hn => (hn₀ n hn).1⟩,
      fun k A d => let ⟨N₀, hN₀⟩ := (grigniSipser_ac0_vs_hazardFree_hierarchy k A d).2
        ⟨N₀, fun N hN => (hN₀ N hN).1⟩⟩,
    ⟨fun ht hn => (clique_hazardFree_exp_lb ht hn).2,
      fun A d => let ⟨N, hN⟩ := cliqueSeparator_hazardFree_superpoly A d
        ⟨N, fun n hn => let ⟨k, hk1, hkn, hkC, _⟩ := hN n hn; ⟨k, hk1, hkn, hkC.1⟩⟩⟩,
    fun n =>
      let h := hazardFree_bmm_exact_cubic_complexity n
      ⟨fun C hHF => let ⟨_, _, _, _, _, htot⟩ := h.1 C hHF; htot, h.2.2.2.1, h.2.2.2.2⟩,
    ⟨PNP.RazborovUnprovability.four_barriers_p_vs_np_grand_synthesis.2.1,
      PNP.RazborovUnprovability.four_barriers_p_vs_np_grand_synthesis.2.2.2,
      fun F _ k C hC => (PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis.2.2.1 F).1 k C hC,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Single Peano-Guarded Capstone (`hazardFree_and_grand_complexity_panorama`):**
The unique theorem in this module carrying `[Entailment.Consistent Peano]`,
connecting `hazardFree_unconditional_separations_and_peano_free_barriers` cleanly to
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama`. -/
theorem hazardFree_and_grand_complexity_panorama [Entailment.Consistent Peano] :
    (∀ {n : Nat} {f : Assignment n → Bool} (hf : IsMonotoneBool f),
      hazardFreeComplexity f = monotoneComplexity hf) ∧
    (∀ {n t : Nat}, 1 ≤ t → cgrssVertexThreshold t ≤ n →
      2 ^ t ≤ hazardFreeComplexity (bipPMFn n)) ∧
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n →
      2 ^ t ≤ hazardFreeComplexity (hasCliqueFn n (t ^ 2 + 1))) ∧
    (∀ n : Nat,
      (∀ C : DeMorganMultiCircuit (2 * (n * n)) (n * n),
        C.IsHazardFreeFor (bmmOutFn n) → 2 * n ^ 3 - n ^ 2 ≤ C.size) ∧
      ((bmmHazardFreeWitness n).IsHazardFreeFor (bmmOutFn n) ∧
        (bmmHazardFreeWitness n).size = 2 * n ^ 3 - n ^ 2)) ∧
    (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (∀ k : Nat, Peano ⊬
      PNP.UnextractableInvariants.kInductiveDef/[(↑k : ClosedTerm ℒₒᵣ)]) := by
  have hbase := hazardFree_unconditional_separations_and_peano_free_barriers
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hpan := PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  exact ⟨hbase.1.1, fun ht hn => (hbase.2.1.1 ht hn).1, hbase.2.2.1.1, hbase.2.2.2.1,
    hfour.1.1.2.2.2.2.2.2, hpan.2.2.2.2.1⟩

end

end PNP.HazardFreeCliqueAndSeparationTheorem
