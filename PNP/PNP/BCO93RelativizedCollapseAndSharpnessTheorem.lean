/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BCO93HardStringInductionCore

/-!
# Beigel–Chang–Ogiwara (1993) Flagship Relativized Collapse, Trade-Off, and Sharpness Theorems

This module establishes the three flagship theorems formalizing Beigel, Chang, & Ogiwara (1993,
*"A relationship between difference hierarchies and relativized polynomial hierarchies"*,
*Mathematical Systems Theory* 26(3):293–310, `doi:10.1007/bf01371729`):

1. **Flagship Theorem 1 (`bco93_diff_collapse_implies_ph_collapse`):** For every oracle `A`, every
   `PH` level `j ≥ 1`, and every difference-hierarchy level `k ≥ 1`, if
   `DIFF_k(Σ_j^{P,A}) = co-DIFF_k(Σ_j^{P,A})`, then:
   - `Σ_{j+2}^{P,A} = Π_{j+2}^{P,A}` and `PH^A = Σ_{j+2}^{P,A} = Π_{j+2}^{P,A}`,
   - `PH^A = DIFF_{2k-1}(Σ_{j+1}^{P,A}) = P^{Σ_{j+1}^{P,A}[⌈log₂ k⌉ + 1]} ⊆ Δ_{j+2}^{P,A}`,
   - `DIFF_m(Σ_j^{P,A}) = co-DIFF_m(Σ_j^{P,A}) = DIFF_k(Σ_j^{P,A})` for all `m ≥ k`, and
   - `Π_j^{P,A} ⊆ Σ_j^{P,A} / poly`.
   Includes the `j = 1` Kadin/BCO specialization (`kadin88_bco93_bh_collapse_at_np`) and the sharp
   `k = 1` collapse all the way to `PH^A = Σ_j^{P,A}` (`bco93_k_eq_1_collapse_to_sigma_j`).
2. **Flagship Theorem 2 (`bco93_relativized_tradeoff_and_infinite_diff_barrier`):** Full
   relativization across all oracles `A`, the exact contrapositive barrier
   `Σ_{j+2}^{P,A} ≠ Π_{j+2}^{P,A} → ∀ k ≥ 1, DIFF_k(Σ_j^{P,A}) ≠ co-DIFF_k(Σ_j^{P,A}) ∧
   DIFF_k(Σ_j^{P,A}) ⊊ DIFF_{k+1}(Σ_j^{P,A})`, and the BCO inter-level difference-hierarchy
   trade-off (`DIFF_{2k-1}(Σ_{j+1}^{P,A}) ≠ co-DIFF_{2k-1}(Σ_{j+1}^{P,A}) →
   DIFF_k(Σ_j^{P,A}) ≠ co-DIFF_k(Σ_j^{P,A}) ∧ DIFF_k(Σ_j^{P,A}) ⊊ DIFF_{k+1}(Σ_j^{P,A})`).
3. **Flagship Theorem 3 (Sharpness, Unconditional Monotone Strictness, Model Non-Vacuity, and
   Kernel-Checked `decide` Witnesses):**
   - Unconditional strictness `DIFF_k(MonoClass) ⊊ DIFF_{k+1}(MonoClass)` and
     `DIFF_k(MonoClass) ≠ co-DIFF_k(MonoClass)` for every `k : ℕ`,
   - Non-vacuity of the clocked polynomial-time model (`no_oexpr_exp_output`),
   - Sharp `k = 1` vs. `k = 2` hard-string advice contrast (`bco93_k1_vs_k2_contrast`), and
   - Kernel-checked `decide` finite `k = 2` and `k = 3` reduction tables verifying exact
     `ℓ`-hard sequence extraction, interior maximality detection `ℓ* = 1 < k - 1`, `bcoChainBits`
     recovery, and `co-U` reconstruction via `EasyWitness`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BCO93RelativizedCollapseAndSharpnessTheorem

open PNP.BCO93DiffHierarchyOverPHCore
open PNP.BCO93HardStringInductionCore

/-! ## Section 1: Flagship Theorem 1 — `DIFF_k(Σ_j^{P,A}) = co-DIFF_k(Σ_j^{P,A}) → PH^A` Collapse -/

/-- **Flagship Theorem 1 (`bco93_diff_collapse_implies_ph_collapse`):**
For EVERY oracle `A`, EVERY level `j ≥ 1`, and EVERY `k ≥ 1`, if
`DIFF_k(Σ_j^{P,A}) = co-DIFF_k(Σ_j^{P,A})`, then:
1. `Σ_{j+2}^{P,A} = Π_{j+2}^{P,A}`,
2. `PH^A = Σ_{j+2}^{P,A}`,
3. `PH^A = DIFF_{2k-1}(Σ_{j+1}^{P,A})`,
4. `PH^A = P^{Σ_{j+1}^{P,A}[Nat.clog 2 k + 1]}`,
5. `PH^A ⊆ Δ_{j+2}^{P,A}`,
6. `∀ m ≥ k, DIFF_m(Σ_j^{P,A}) = co-DIFF_m(Σ_j^{P,A}) = DIFF_k(Σ_j^{P,A})`, and
7. `Π_j^{P,A} ⊆ Σ_j^{P,A} / poly`. -/
theorem bco93_diff_collapse_implies_ph_collapse (A : Oracle) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hcol : ∀ L : Lang, InDiffK (InSigmaP A j) k L ↔ InCoDiffK (InSigmaP A j) k L) :
    (∀ L : Lang, InSigmaP A (j + 2) L ↔ InPiP A (j + 2) L) ∧
    (∀ L : Lang, InPH A L ↔ InSigmaP A (j + 2) L) ∧
    (∀ L : Lang, InPH A L ↔ InDiffK (InSigmaP A (j + 1)) (2 * k - 1) L) ∧
    (∀ L : Lang, InPH A L ↔ InPQueryConst A (InSigmaP A (j + 1)) (Nat.clog 2 k + 1) L) ∧
    (∀ L : Lang, InPH A L → InDeltaP A (j + 2) L) ∧
    (∀ m : ℕ, k ≤ m → ∀ L : Lang,
      (InDiffK (InSigmaP A j) m L ↔ InDiffK (InSigmaP A j) k L) ∧
      (InCoDiffK (InSigmaP A j) m L ↔ InDiffK (InSigmaP A j) k L)) ∧
    (∀ L : Lang, InPiP A j L → InSigmaPAdvice A j L) := by
  have hSigPi : ∀ L : Lang, InSigmaP A (j + 2) L ↔ InPiP A (j + 2) L :=
    bco93_sigma_j_plus_2_eq_pi_j_plus_2 hj hk hcol
  have hPH : ∀ L : Lang, InPH A L ↔ InSigmaP A (j + 2) L :=
    (ph_upward_collapse (by omega : 1 ≤ j + 2) hSigPi).2
  have hDiff : ∀ L : Lang, InPH A L ↔ InDiffK (InSigmaP A (j + 1)) (2 * k - 1) L := by
    intro L
    rw [hPH L]
    constructor
    · exact bco93_sigma_j_plus_2_in_diff_2k_minus_1 hj hk hcol L
    · intro hd
      have hq := (diff_hierarchy_inclusion_chain A (j + 1) (2 * k - 1) L (Or.inl hd)).2.1
      exact (inPQueryConst_subset_sigma_pi_succ hq).1
  have hLog : ∀ L : Lang, InPH A L ↔
      InPQueryConst A (InSigmaP A (j + 1)) (Nat.clog 2 k + 1) L := by
    intro L
    rw [hPH L]
    exact ⟨fun h => (bco93_sigma_j_plus_2_in_pQuery_log hj hk hcol L h).1,
      fun h => (inPQueryConst_subset_sigma_pi_succ h).1⟩
  have hDelta : ∀ L : Lang, InPH A L → InDeltaP A (j + 2) L := fun L hL =>
    inPQueryConst_subset_inDeltaP ((hLog L).mp hL)
  have hUp := diff_hierarchy_upward_collapse (inSigmaP_const A j false) (inSigmaP_const A j true)
    (fun h₁ h₂ => inSigmaP_and h₁ h₂) hcol
  exact ⟨hSigPi, hPH, hDiff, hLog, hDelta, hUp, diff_collapse_implies_pi_in_sigma_poly hj hk hcol⟩

/-- **Kadin (1988) / BCO (1993) Specialization at `j = 1` (`NP^A` Boolean Hierarchy):**
if `BH_k^A = co-BH_k^A`, then `Σ_3^{P,A} = Π_3^{P,A}`, `PH^A = Σ_3^{P,A} = DIFF_{2k-1}(Σ_2^{P,A})
= P^{Σ_2^{P,A}[⌈log₂ k⌉ + 1]} ⊆ Δ_3^{P,A}`, and `coNP^A ⊆ NP^A / poly`. -/
theorem kadin88_bco93_bh_collapse_at_np (A : Oracle) {k : ℕ} (hk : 1 ≤ k)
    (hcol : ∀ L : Lang, InDiffK (InNPA A) k L ↔ InCoDiffK (InNPA A) k L) :
    (∀ L : Lang, InSigmaP A 3 L ↔ InPiP A 3 L) ∧
    (∀ L : Lang, InPH A L ↔ InSigmaP A 3 L) ∧
    (∀ L : Lang, InPH A L ↔ InDiffK (InSigmaP A 2) (2 * k - 1) L) ∧
    (∀ L : Lang, InPH A L ↔ InPQueryConst A (InSigmaP A 2) (Nat.clog 2 k + 1) L) ∧
    (∀ L : Lang, InPH A L → InDeltaP A 3 L) ∧
    (∀ L : Lang, InCoNPA A L → InSigmaPAdvice A 1 L) := by
  have h := bco93_diff_collapse_implies_ph_collapse A (j := 1) (k := k) le_rfl hk hcol
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- **Sharp `k = 1` Specialization (`bco93_k_eq_1_collapse_to_sigma_j`):**
when `k = 1`, `DIFF_1(Σ_j^{P,A}) = co-DIFF_1(Σ_j^{P,A})` collapses `PH^A` directly to `Σ_j^{P,A}`
(two full quantifier levels sharper than the general `k ≥ 2` collapse to `Σ_{j+2}^{P,A}`). -/
theorem bco93_k_eq_1_collapse_to_sigma_j (A : Oracle) {j : ℕ} (hj : 1 ≤ j)
    (hcol : ∀ L : Lang, InDiffK (InSigmaP A j) 1 L ↔ InCoDiffK (InSigmaP A j) 1 L) :
    (∀ L : Lang, InSigmaP A j L ↔ InPiP A j L) ∧
    (∀ L : Lang, InPH A L ↔ InSigmaP A j L) :=
  bco93_k_eq_1_sharp_collapse hj hcol

/-! ## Section 2: Flagship Theorem 2 — Relativization Barrier & Inter-Level Trade-Off -/

/-- If `DIFF_{k+1}(Σ_j^{P,A}) ⊆ DIFF_k(Σ_j^{P,A})`, then `DIFF_k(Σ_j^{P,A}) = co-DIFF_k(Σ_j^{P,A})`. -/
theorem diff_succ_subset_implies_eq_coDiff (A : Oracle) (j k : ℕ)
    (hsub : ∀ L : Lang, InDiffK (InSigmaP A j) (k + 1) L → InDiffK (InSigmaP A j) k L) :
    ∀ L : Lang, InDiffK (InSigmaP A j) k L ↔ InCoDiffK (InSigmaP A j) k L := by
  have hco : ∀ M : Lang, InCoDiffK (InSigmaP A j) k M → InDiffK (InSigmaP A j) k M := fun M hM =>
    hsub M (diff_hierarchy_inclusion_chain A j k M (Or.inr hM)).1.1
  intro L
  constructor
  · intro hL
    have hcomp : InCoDiffK (InSigmaP A j) k (compLang L) := by
      have hcc : compLang (compLang L) = L := funext fun x => by simp [compLang]
      simpa [InCoDiffK, hcc] using hL
    exact hco (compLang L) hcomp
  · exact hco L

/-- **Contrapositive Infinite-Difference-Hierarchy Barrier (`relativized_ph_sep_implies_infinite_diff_hierarchy`):**
for ANY oracle `A` and `j ≥ 1`, if `Σ_{j+2}^{P,A} ≠ Π_{j+2}^{P,A}` (witnessed by a separating
language `L ∈ Σ_{j+2}^{P,A} \ Π_{j+2}^{P,A}`), then for EVERY `k ≥ 1`, `DIFF_k(Σ_j^{P,A})` is
neither closed under complement nor equal to `DIFF_{k+1}(Σ_j^{P,A})`. -/
theorem relativized_ph_sep_implies_infinite_diff_hierarchy (A : Oracle) {j : ℕ} (hj : 1 ≤ j)
    (hsep : ∃ L : Lang, InSigmaP A (j + 2) L ∧ ¬ InPiP A (j + 2) L) :
    ∀ k : ℕ, 1 ≤ k →
      ¬ (∀ L : Lang, InDiffK (InSigmaP A j) k L ↔ InCoDiffK (InSigmaP A j) k L) ∧
      ∃ L : Lang, InDiffK (InSigmaP A j) (k + 1) L ∧ ¬ InDiffK (InSigmaP A j) k L := by
  intro k hk
  have hne : ¬ (∀ L : Lang, InDiffK (InSigmaP A j) k L ↔ InCoDiffK (InSigmaP A j) k L) := by
    intro hcol
    rcases hsep with ⟨L, hSig, hNotPi⟩
    exact hNotPi ((bco93_diff_collapse_implies_ph_collapse A hj hk hcol).1 L |>.mp hSig)
  refine ⟨hne, ?_⟩
  by_contra hnotex
  push Not at hnotex
  exact hne (diff_succ_subset_implies_eq_coDiff A j k hnotex)

/-- **BCO Inter-Level Difference-Hierarchy Trade-Off (`bco93_diff_level_tradeoff`):**
for ANY oracle `A`, `j ≥ 1`, and `k ≥ 1`, if `DIFF_{2k-1}(Σ_{j+1}^{P,A}) ≠
co-DIFF_{2k-1}(Σ_{j+1}^{P,A})`, then `DIFF_k(Σ_j^{P,A}) ≠ co-DIFF_k(Σ_j^{P,A})` and
`DIFF_k(Σ_j^{P,A}) ⊊ DIFF_{k+1}(Σ_j^{P,A})`. -/
theorem bco93_diff_level_tradeoff (A : Oracle) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hneNext : ¬ (∀ L : Lang,
      InDiffK (InSigmaP A (j + 1)) (2 * k - 1) L ↔
        InCoDiffK (InSigmaP A (j + 1)) (2 * k - 1) L)) :
    ¬ (∀ L : Lang, InDiffK (InSigmaP A j) k L ↔ InCoDiffK (InSigmaP A j) k L) ∧
    ∃ L : Lang, InDiffK (InSigmaP A j) (k + 1) L ∧ ¬ InDiffK (InSigmaP A j) k L := by
  have hne : ¬ (∀ L : Lang, InDiffK (InSigmaP A j) k L ↔ InCoDiffK (InSigmaP A j) k L) := by
    intro hcol
    have hF := bco93_diff_collapse_implies_ph_collapse A hj hk hcol
    apply hneNext
    intro L
    have hcompPH : InPH A L ↔ InPH A (compLang L) := by
      rw [hF.2.1 L, hF.2.1 (compLang L), hF.1 L]; rfl
    rw [← hF.2.2.1 L, hcompPH, hF.2.2.1 (compLang L)]; rfl
  refine ⟨hne, ?_⟩
  by_contra hnotex
  push Not at hnotex
  exact hne (diff_succ_subset_implies_eq_coDiff A j k hnotex)

/-- **Flagship Theorem 2 (`bco93_relativized_tradeoff_and_infinite_diff_barrier`):**
unifies full universal-oracle relativization across all oracles `A`, the contrapositive infinite
difference-hierarchy barrier at all levels `j ≥ 1` (and specifically at `j = 1` for `BH^A`), and
the BCO inter-level difference-hierarchy trade-off. -/
theorem bco93_relativized_tradeoff_and_infinite_diff_barrier :
    (∀ (A : Oracle) (j k : ℕ), 1 ≤ j → 1 ≤ k →
      (∀ L : Lang, InDiffK (InSigmaP A j) k L ↔ InCoDiffK (InSigmaP A j) k L) →
      (∀ L : Lang, InPH A L ↔ InSigmaP A (j + 2) L) ∧
      (∀ L : Lang, InPH A L ↔ InDiffK (InSigmaP A (j + 1)) (2 * k - 1) L)) ∧
    (∀ (A : Oracle) (j : ℕ), 1 ≤ j →
      (∃ L : Lang, InSigmaP A (j + 2) L ∧ ¬ InPiP A (j + 2) L) →
      ∀ k : ℕ, 1 ≤ k →
        ¬ (∀ L : Lang, InDiffK (InSigmaP A j) k L ↔ InCoDiffK (InSigmaP A j) k L) ∧
        ∃ L : Lang, InDiffK (InSigmaP A j) (k + 1) L ∧ ¬ InDiffK (InSigmaP A j) k L) ∧
    (∀ (A : Oracle),
      (∃ L : Lang, InSigmaP A 3 L ∧ ¬ InPiP A 3 L) →
      ∀ k : ℕ, 1 ≤ k →
        ¬ (∀ L : Lang, InDiffK (InNPA A) k L ↔ InCoDiffK (InNPA A) k L) ∧
        ∃ L : Lang, InDiffK (InNPA A) (k + 1) L ∧ ¬ InDiffK (InNPA A) k L) ∧
    (∀ (A : Oracle) (j k : ℕ), 1 ≤ j → 1 ≤ k →
      ¬ (∀ L : Lang,
        InDiffK (InSigmaP A (j + 1)) (2 * k - 1) L ↔
          InCoDiffK (InSigmaP A (j + 1)) (2 * k - 1) L) →
      ¬ (∀ L : Lang, InDiffK (InSigmaP A j) k L ↔ InCoDiffK (InSigmaP A j) k L) ∧
      ∃ L : Lang, InDiffK (InSigmaP A j) (k + 1) L ∧ ¬ InDiffK (InSigmaP A j) k L) :=
  ⟨fun A _ _ hj hk hcol =>
      let h := bco93_diff_collapse_implies_ph_collapse A hj hk hcol
      ⟨h.2.1, h.2.2.1⟩,
    fun A _ hj hsep => relativized_ph_sep_implies_infinite_diff_hierarchy A hj hsep,
    fun A hsep => relativized_ph_sep_implies_infinite_diff_hierarchy A (j := 1) le_rfl hsep,
    fun A _ _ hj hk hne => bco93_diff_level_tradeoff A hj hk hne⟩

/-! ## Section 3: Flagship Theorem 3 — Unconditional Strictness, Non-Vacuity, Sharpness & `decide` -/

/-! ### 3A. Unconditional Strictness of `DIFF_k(MonoClass)` -/

/-- The class of languages monotone along unary natural-number encodings `natToVal n`. -/
def MonoClass (L : Lang) : Prop :=
  ∀ n₁ n₂ : ℕ, n₁ ≤ n₂ → L (natToVal n₁) = true → L (natToVal n₂) = true

/-- Every threshold predicate `fun x => decide (t ≤ valToNat x)` belongs to `MonoClass`. -/
theorem monoThreshold_mem (t : ℕ) : MonoClass (fun x => decide (t ≤ valToNat x)) := by
  intro n₁ n₂ hle h1
  simp only [valToNat_natToVal, decide_eq_true_eq] at h1 ⊢
  omega

/-- Alternating difference of `a` leading `true` bits followed by `b` trailing `false` bits equals
`decide (a % 2 = 1)`. -/
theorem altDiff_replicate_true_append_false : ∀ a b : ℕ,
    altDiff (List.replicate a true ++ List.replicate b false) = decide (a % 2 = 1) := by
  intro a
  induction a with
  | zero =>
    intro b
    induction b with
    | zero => rfl
    | succ b ih => simp [List.replicate_succ, altDiff]
  | succ a ih =>
    intro b
    rw [List.replicate_succ, List.cons_append, altDiff, ih b]
    cases ha : a % 2 with
    | zero => simp [Nat.add_mod, ha]
    | succ r =>
      have hr : r = 0 := by omega
      subst hr; simp [Nat.add_mod, ha]

/-- Explicit `k`-level alternating threshold language witnessing `DIFF_{k+1}(MonoClass) \ DIFF_k`. -/
def monoAltLang (k : ℕ) (x : Val) : Bool :=
  altDiff ((List.range k).map fun r => decide (r ≤ valToNat x))

/-- Shifted `k`-level alternating threshold language whose complement witnesses
`co-DIFF_k(MonoClass) \ DIFF_k(MonoClass)`. -/
def monoShiftAltLang (k : ℕ) (x : Val) : Bool :=
  altDiff ((List.range k).map fun r => decide (r + 1 ≤ valToNat x))

/-- Helper: mapping `(fun r => decide (r + c ≤ i))` over `List.range k` produces `true` on the
first `min k (i + 1 - c)` positions (when `c = 0`) or `min k i` positions (when `c = 1`). -/
private theorem range_map_le_eq_replicate (k i : ℕ) (hi : i < k) :
    (List.range k).map (fun r => decide (r ≤ i)) =
      List.replicate (i + 1) true ++ List.replicate (k - (i + 1)) false := by
  apply List.ext_getElem
  · simp; omega
  · intro m h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_append, List.length_replicate,
      List.getElem_replicate]
    by_cases hm : m < i + 1
    · simp only [hm, ↓reduceIte]; exact decide_eq_true (by omega)
    · simp only [hm, ↓reduceIte]; exact decide_eq_false (by omega)

/-- Helper for shifted thresholds `r + 1 ≤ i` over `List.range k` when `i ≤ k`. -/
private theorem range_map_succ_le_eq_replicate (k i : ℕ) (hi : i ≤ k) :
    (List.range k).map (fun r => decide (r + 1 ≤ i)) =
      List.replicate i true ++ List.replicate (k - i) false := by
  apply List.ext_getElem
  · simp; omega
  · intro m h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_append, List.length_replicate,
      List.getElem_replicate]
    by_cases hm : m < i
    · simp only [hm, ↓reduceIte]; exact decide_eq_true (by omega)
    · simp only [hm, ↓reduceIte]; exact decide_eq_false (by omega)

/-- `monoAltLang k ∈ InDiffK MonoClass k` for all `k`. -/
theorem monoAltLang_inDiffK (k : ℕ) : InDiffK MonoClass k (monoAltLang k) := by
  rw [inDiffK_iff_list]
  refine ⟨(List.range k).map (fun r x => decide (r ≤ valToNat x)), by simp, ?_, fun x => ?_⟩
  · intro M hM
    simp only [List.mem_map, List.mem_range] at hM
    rcases hM with ⟨r, _, rfl⟩
    exact monoThreshold_mem r
  · simp [monoAltLang, List.map_map, Function.comp_def]

/-- `monoShiftAltLang k ∈ InDiffK MonoClass k` for all `k`. -/
theorem monoShiftAltLang_inDiffK (k : ℕ) : InDiffK MonoClass k (monoShiftAltLang k) := by
  rw [inDiffK_iff_list]
  refine ⟨(List.range k).map (fun r x => decide (r + 1 ≤ valToNat x)), by simp, ?_, fun x => ?_⟩
  · intro M hM
    simp only [List.mem_map, List.mem_range] at hM
    rcases hM with ⟨r, _, rfl⟩
    exact monoThreshold_mem (r + 1)
  · simp [monoShiftAltLang, List.map_map, Function.comp_def]

/-- Exact alternating evaluation of `monoAltLang (k + 1)` on `0, ..., k`. -/
theorem monoAltLang_eval (k i : ℕ) (hi : i ≤ k) :
    monoAltLang (k + 1) (natToVal i) = decide (i % 2 = 0) := by
  simp only [monoAltLang, valToNat_natToVal]
  rw [range_map_le_eq_replicate (k + 1) i (by omega), altDiff_replicate_true_append_false]
  cases h : i % 2 with
  | zero => simp [Nat.add_mod, h]
  | succ r =>
    have hr : r = 0 := by omega
    subst hr; simp [Nat.add_mod, h]

/-- Exact alternating evaluation of `compLang (monoShiftAltLang k)` on `0, ..., k`. -/
theorem comp_monoShiftAltLang_eval (k i : ℕ) (hi : i ≤ k) :
    compLang (monoShiftAltLang k) (natToVal i) = decide (i % 2 = 0) := by
  simp only [compLang, monoShiftAltLang, valToNat_natToVal]
  rw [range_map_succ_le_eq_replicate k i hi, altDiff_replicate_true_append_false]
  cases h : i % 2 with
  | zero => simp [h]
  | succ r =>
    have hr : r = 0 := by omega
    subst hr; simp [h]

/-- **Alternation Lower Bound (`inDiffK_monoClass_no_alt`):** no language in `DIFF_k(MonoClass)`
can alternate `T, F, T, F, ...` across `k + 1` consecutive unary inputs `a, a + 1, ..., a + k`. -/
theorem inDiffK_monoClass_no_alt : ∀ k : ℕ, ∀ M : Lang, InDiffK MonoClass k M →
    ∀ a : ℕ, ¬ (∀ i ≤ k, M (natToVal (a + i)) = decide (i % 2 = 0)) := by
  intro k
  induction k with
  | zero =>
    intro M hM a halt
    have h0 := halt 0 le_rfl
    rw [hM (natToVal (a + 0))] at h0
    exact Bool.noConfusion h0
  | succ k ih =>
    intro M hM a halt
    rcases hM with ⟨L₁, L₂, hL₁, hL₂, hEq⟩
    have h0 := halt 0 (Nat.zero_le _)
    rw [hEq] at h0
    have hL1a : L₁ (natToVal a) = true := by
      simp only [Nat.add_zero, Nat.zero_mod, decide_true, Bool.and_eq_true] at h0; exact h0.1
    apply ih L₂ hL₂ (a + 1)
    intro j hj
    have hstep := halt (j + 1) (by omega)
    rw [hEq] at hstep
    have hL1j : L₁ (natToVal (a + (j + 1))) = true := hL₁ a (a + (j + 1)) (by omega) hL1a
    have hadd : a + 1 + j = a + (j + 1) := by omega
    rw [hadd]
    rw [hL1j, Bool.true_and] at hstep
    have hneg : L₂ (natToVal (a + (j + 1))) = !decide ((j + 1) % 2 = 0) := by
      cases hb : L₂ (natToVal (a + (j + 1))) <;> simp_all
    rw [hneg]
    cases hj2 : j % 2 with
    | zero => simp [Nat.add_mod, hj2]
    | succ r =>
      have hr : r = 0 := by omega
      subst hr; simp [Nat.add_mod, hj2]

/-- **Unconditional Monotone Difference-Hierarchy Strictness (`monotone_diff_hierarchy_strict`):**
for EVERY `k : ℕ`, `DIFF_k(MonoClass) ⊊ DIFF_{k+1}(MonoClass)` and
`DIFF_k(MonoClass) ≠ co-DIFF_k(MonoClass)`. -/
theorem monotone_diff_hierarchy_strict (k : ℕ) :
    (∃ M : Lang, InDiffK MonoClass (k + 1) M ∧ ¬ InDiffK MonoClass k M) ∧
    (∃ M : Lang, InCoDiffK MonoClass k M ∧ ¬ InDiffK MonoClass k M) := by
  refine ⟨⟨monoAltLang (k + 1), monoAltLang_inDiffK (k + 1), fun h =>
      inDiffK_monoClass_no_alt k _ h 0 (fun i hi => by simpa using monoAltLang_eval k i hi)⟩,
    ⟨compLang (monoShiftAltLang k), ?_, fun h =>
      inDiffK_monoClass_no_alt k _ h 0
        (fun i hi => by simpa using comp_monoShiftAltLang_eval k i hi)⟩⟩
  have hcc : compLang (compLang (monoShiftAltLang k)) = monoShiftAltLang k :=
    funext fun x => by simp [compLang]
  simpa [InCoDiffK, hcc] using monoShiftAltLang_inDiffK k

/-! ### 3B. Model Non-Vacuity: No Clocked `PolyFn` Computes Exponential-Size Output -/

/-- Every polynomial `c * (n + 1) ^ d` is eventually strictly beaten by `2 ^ n`. -/
theorem exists_poly_lt_two_pow : ∀ d c : ℕ, ∃ n : ℕ, c * (n + 1) ^ d < 2 ^ n := by
  intro d
  induction d with
  | zero =>
    intro c
    refine ⟨c + 1, ?_⟩
    simp only [pow_zero, Nat.mul_one]
    exact lt_trans (Nat.lt_succ_self c) Nat.lt_two_pow_self
  | succ d ih =>
    intro c
    obtain ⟨m, hm⟩ := ih ((c + 1) * 3 ^ (d + 1))
    refine ⟨2 * m + 2, ?_⟩
    have hbase : 2 * m + 2 + 1 ≤ 3 * (m + 1) := by omega
    have hpow : (2 * m + 2 + 1) ^ (d + 1) ≤ 3 ^ (d + 1) * (m + 1) ^ (d + 1) := by
      calc (2 * m + 2 + 1) ^ (d + 1)
          ≤ (3 * (m + 1)) ^ (d + 1) := Nat.pow_le_pow_left hbase (d + 1)
        _ = 3 ^ (d + 1) * (m + 1) ^ (d + 1) := Nat.mul_pow 3 (m + 1) (d + 1)
    have h1 : c * (2 * m + 2 + 1) ^ (d + 1) ≤
        ((c + 1) * 3 ^ (d + 1) * (m + 1) ^ d) * (m + 1) := by
      calc c * (2 * m + 2 + 1) ^ (d + 1)
          ≤ (c + 1) * (3 ^ (d + 1) * (m + 1) ^ (d + 1)) :=
            Nat.mul_le_mul (Nat.le_succ c) hpow
        _ = ((c + 1) * 3 ^ (d + 1) * (m + 1) ^ d) * (m + 1) := by rw [pow_succ]; ring
    have h2 : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
    have h3 : ((c + 1) * 3 ^ (d + 1) * (m + 1) ^ d) * (m + 1) < 2 ^ m * 2 ^ (m + 1) :=
      Nat.mul_lt_mul'' hm h2
    have h4 : 2 ^ m * 2 ^ (m + 1) ≤ 2 ^ (2 * m + 2) := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- **Model Non-Vacuity (`no_oexpr_exp_output`):** for EVERY oracle `A` and purity flag `pure`,
the exponential-size function `fun x => natToVal (2 ^ x.size)` is NOT computable by any
polynomially clocked `OExpr` transducer (`PolyFn`). -/
theorem no_oexpr_exp_output (pure : Bool) (A : Oracle) :
    ¬ PolyFn pure A (fun x => natToVal (2 ^ x.size)) := by
  intro hpoly
  obtain ⟨c, d, hbd⟩ := hpoly.size_bound
  obtain ⟨n, hn⟩ := exists_poly_lt_two_pow d (c * 3 ^ d)
  let x := natToVal n
  have h1 := hbd x
  have hsz : x.size = 2 * n + 1 := natToVal_size n
  have h2 : (natToVal (2 ^ x.size)).size = 2 * 2 ^ x.size + 1 := natToVal_size (2 ^ x.size)
  have hle1 : x.size + 1 ≤ 3 * (n + 1) := by omega
  have hpow : (x.size + 1) ^ d ≤ 3 ^ d * (n + 1) ^ d := by
    calc (x.size + 1) ^ d ≤ (3 * (n + 1)) ^ d := Nat.pow_le_pow_left hle1 d
      _ = 3 ^ d * (n + 1) ^ d := Nat.mul_pow 3 (n + 1) d
  have h3 : c * (x.size + 1) ^ d ≤ c * 3 ^ d * (n + 1) ^ d := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c hpow
  have h4 : 2 ^ n ≤ 2 ^ x.size := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-! ### 3C. Sharp `k = 1` vs. `k = 2` Hard-String Contrast -/

/-- **Sharp `k = 1` vs. `k = 2` Contrast (`bco93_k1_vs_k2_contrast`):**
contrasts the exact hard-sequence length, query complexity, and collapse level at `k = 1` (zero
advice strings, `Nat.clog 2 1 = 0`, collapse directly to `PH^A = Σ_j^{P,A}`) against `k = 2`
(maximal hard sequence length `≤ 1`, `Nat.clog 2 2 + 1 = 2` queries, collapse to
`PH^A = DIFF_3(Σ_{j+1}^{P,A}) = P^{Σ_{j+1}^{P,A}[2]} = Σ_{j+2}^{P,A}`). -/
theorem bco93_k1_vs_k2_contrast (A : Oracle) {j : ℕ} (hj : 1 ≤ j) :
    (∀ (U : Lang) (h : Val → Val) (n : ℕ) (s : List Val),
      IsMaxHardSeq U h 1 n s → s = []) ∧
    (Nat.clog 2 1 = 0 ∧ 2 * 1 - 1 = 1 ∧ Nat.clog 2 2 + 1 = 2 ∧ 2 * 2 - 1 = 3) ∧
    ((∀ L : Lang, InDiffK (InSigmaP A j) 1 L ↔ InCoDiffK (InSigmaP A j) 1 L) →
      ∀ L : Lang, InPH A L ↔ InSigmaP A j L) ∧
    ((∀ L : Lang, InDiffK (InSigmaP A j) 2 L ↔ InCoDiffK (InSigmaP A j) 2 L) →
      (∀ L : Lang, InPH A L ↔ InDiffK (InSigmaP A (j + 1)) 3 L) ∧
      (∀ L : Lang, InPH A L ↔ InPQueryConst A (InSigmaP A (j + 1)) 2 L) ∧
      (∀ L : Lang, InPH A L ↔ InSigmaP A (j + 2) L)) := by
  refine ⟨fun U h n s hmax => List.eq_nil_of_length_eq_zero (by have := hmax.1; omega),
    by decide,
    fun hcol => (bco93_k_eq_1_collapse_to_sigma_j A hj hcol).2,
    fun hcol => ?_⟩
  have h := bco93_diff_collapse_implies_ph_collapse A hj (k := 2) (by omega) hcol
  have hclog2 : Nat.clog 2 2 + 1 = 2 := by decide
  refine ⟨by simpa using h.2.2.1, by simpa [hclog2] using h.2.2.2.1, h.2.1⟩

/-! ### 3D. Kernel-Checked `decide` Finite `k = 2` and `k = 3` Reduction Tables & Hard Sequences -/

/-- Exact enumeration of all `Val` elements of size `≤ 1`: `nil`, `bit false`, and `bit true`. -/
def domSize1 : List Val := [.nil, .bit false, .bit true]

/-- Characterization of `y.size ≤ 1` as membership in `domSize1`. -/
theorem val_size_le_one_iff (y : Val) :
    y.size ≤ 1 ↔ y = .nil ∨ y = .bit false ∨ y = .bit true := by
  cases y with
  | nil => simp [Val.size]
  | bit b => cases b <;> simp [Val.size]
  | pair a b => have := a.size_pos; have := b.size_pos; simp [Val.size]; omega

/-- Concrete test language `toyU`: accepts `.nil` and rejects every other value. -/
def toyU : Lang
  | .nil => true
  | _ => false

/-- Concrete `k = 2` reduction `toyH2` witnessing `co-L_2(toyU) ≤ L_2(toyU)` across ALL `Val`,
with maximal hard sequence `s* = [.bit false]` of length `ℓ* = 1 = k - 1`. -/
def toyH2 (v : Val) : Val :=
  let x₀ := valListGet 0 v
  let x₁ := valListGet 1 v
  if toyU x₀ && !toyU x₁ then listToVal [.bit false, .bit false]
  else listToVal [.nil, .bit false]

/-- `toyH2` satisfies the exact `co-L_2 → L_2` `bhEval` reduction identity on EVERY `v : Val`. -/
theorem toyH2_reduces (v : Val) :
    (!bhEval ((valToTuple 2 v).map toyU)) = bhEval ((valToTuple 2 (toyH2 v)).map toyU) := by
  simp only [toyH2, valToTuple, valListGet, List.map_cons, List.map_nil]
  rcases Bool.eq_false_or_eq_true (toyU v.fstVal) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (toyU v.sndVal.fstVal) with h1 | h1 <;>
    simp only [h0, h1] <;> decide

/-- Kernel-checked `decide` verification of `toyH2` across all `3 × 3 = 9` size-`≤ 1` pairs,
showing exact `co-L_2 → L_2` inversion, `[.bit false]` 1-hardness, and `EasyWitness` recovery
of `co-toyU` on `domSize1`. -/
theorem toyH2_table_decide :
    (domSize1.all fun x₀ => domSize1.all fun x₁ =>
      (!bhEval ([x₀, x₁].map toyU)) ==
        bhEval ((valToTuple 2 (toyH2 (listToVal [x₀, x₁]))).map toyU)) = true ∧
    (domSize1.all fun y =>
      toyU (valListGet 1 (toyH2 (listToVal [y, .bit false]))) == false) = true ∧
    (domSize1.all fun x =>
      (toyU x == false) == (toyU (valListGet 0 (toyH2 (listToVal [x, .bit false]))) == true)) =
        true := by
  decide

/-- Full semantic verification that `s* = [.bit false]` is a maximal 1-hard sequence for `toyH2`
at size bound `n = 1` and recovers `co-toyU` via `EasyWitness`. -/
theorem toyH2_maxHardSeq_and_recovery :
    IsMaxHardSeq toyU toyH2 2 1 [.bit false] ∧
    ∀ x : Val, x.size ≤ 1 → (toyU x = false ↔ EasyWitness toyU toyH2 2 1 [.bit false] x) := by
  have hmax : IsMaxHardSeq toyU toyH2 2 1 [.bit false] := by
    refine ⟨by decide, ⟨by decide, rfl, trivial, fun p hplen _ => ?_⟩, fun h => by simp at h⟩
    rcases p with _ | ⟨y, _ | ⟨_, _⟩⟩ <;> simp at hplen
    simp only [toyH2, listToVal, valListGet, List.cons_append, List.nil_append,
      List.length_nil]
    change toyU (valListGet 1 (if (toyU y && !toyU (.bit false)) = true
      then listToVal [.bit false, .bit false] else listToVal [.nil, .bit false])) = false
    rcases Bool.eq_false_or_eq_true (toyU y) with hy | hy <;> simp only [hy] <;> decide
  exact ⟨hmax, fun x hx => maxHardSeq_dichotomy toyH2_reduces hmax hx⟩

/-- Concrete `k = 3` reduction `toyH3` witnessing `co-L_3(toyU) ≤ L_3(toyU)` across ALL `Val`,
engineered so that its exact maximal hard-sequence length at `n = 1` is the STRICT INTERIOR value
`ℓ* = 1 < 2 = k - 1` (exercising the non-trivial interior branch of `maxHardSeq_dichotomy`!). -/
def toyH3 (v : Val) : Val :=
  let x₀ := valListGet 0 v
  let x₁ := valListGet 1 v
  let x₂ := valListGet 2 v
  if toyU x₂ then listToVal [.bit false, .bit false, .bit false]
  else if toyU x₁ then listToVal [.nil, .bit false, .bit false]
  else if toyU x₀ then listToVal [.bit false, .nil, .bit false]
  else listToVal [.nil, .bit false, .bit false]

/-- `toyH3` satisfies the exact `co-L_3 → L_3` `bhEval` reduction identity on EVERY `v : Val`. -/
theorem toyH3_reduces (v : Val) :
    (!bhEval ((valToTuple 3 v).map toyU)) = bhEval ((valToTuple 3 (toyH3 v)).map toyU) := by
  simp only [toyH3, valToTuple, valListGet, List.map_cons, List.map_nil]
  rcases Bool.eq_false_or_eq_true (toyU v.fstVal) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (toyU v.sndVal.fstVal) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (toyU v.sndVal.sndVal.fstVal) with h2 | h2 <;>
    simp only [h0, h1, h2] <;> decide

/-- Kernel-checked `decide` verification of `toyH3` across all `3 × 3 × 3 = 27` size-`≤ 1`
triples, verifying:
1. Exact `co-L_3 → L_3` inversion on all 27 triples,
2. `[.bit false]` is 1-hard across all 9 size-`≤ 1` prefixes `[x₀, x₁]`,
3. No 2-hard sequence `[x₁, x₂]` exists (refuted by prefix `[.nil]`),
4. `EasyWitness` at interior maximal `s* = [.bit false]` recovers `co-toyU` via `q = [.nil]`, and
5. `altDiff (bcoChainBits E Q 3 0) = Q 1` for all 8 Boolean triples `(Q 0, Q 1, Q 2)` when
   `E = [true, true, false]` (`ℓ* = 1`). -/
theorem toyH3_table_and_bcoChain_decide :
    (domSize1.all fun x₀ => domSize1.all fun x₁ => domSize1.all fun x₂ =>
      (!bhEval ([x₀, x₁, x₂].map toyU)) ==
        bhEval ((valToTuple 3 (toyH3 (listToVal [x₀, x₁, x₂]))).map toyU)) = true ∧
    (domSize1.all fun x₀ => domSize1.all fun x₁ =>
      toyU (valListGet 2 (toyH3 (listToVal [x₀, x₁, .bit false]))) == false) = true ∧
    (domSize1.all fun x₁ => domSize1.all fun x₂ =>
      (toyU x₁ == false && toyU x₂ == false) →
        toyU (valListGet 1 (toyH3 (listToVal [.nil, x₁, x₂]))) == true) = true ∧
    (domSize1.all fun x =>
      (toyU x == false) ==
        (domSize1.any fun q => toyU (valListGet 1 (toyH3 (listToVal [q, x, .bit false]))))) =
          true ∧
    ([false, true].all fun q0 => [false, true].all fun q1 => [false, true].all fun q2 =>
      let E : ℕ → Bool := fun i => decide (i ≤ 1)
      let Q : ℕ → Bool := fun i => if i = 0 then q0 else if i = 1 then q1 else q2
      (bcoChainBits E Q 3 0).length == 5 && altDiff (bcoChainBits E Q 3 0) == q1) = true := by
  decide

/-- Full semantic verification that `toyH3` has exact interior maximal hard-sequence length
`ℓ* = 1 < 2 = k - 1` (`ExistsHardSeq ... 1`, `¬ ExistsHardSeq ... 2`, `IsMaxHardSeq ... [.bit false]`),
and recovers `co-toyU` via `EasyWitness`. -/
theorem toyH3_interior_maxHardSeq_and_recovery :
    ExistsHardSeq toyU toyH3 3 1 1 ∧
    ¬ ExistsHardSeq toyU toyH3 3 1 2 ∧
    IsMaxHardSeq toyU toyH3 3 1 [.bit false] ∧
    ∀ x : Val, x.size ≤ 1 → (toyU x = false ↔ EasyWitness toyU toyH3 3 1 [.bit false] x) := by
  have h1 : IsHardSeq toyU toyH3 3 1 [.bit false] := by
    refine ⟨by decide, rfl, trivial, fun p hplen _ => ?_⟩
    rcases p with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨_, _⟩⟩⟩ <;> simp at hplen
    change toyU (valListGet 2 (if toyU (.bit false) = true
      then listToVal [.bit false, .bit false, .bit false]
      else if toyU x₁ = true then listToVal [.nil, .bit false, .bit false]
      else if toyU x₀ = true then listToVal [.bit false, .nil, .bit false]
      else listToVal [.nil, .bit false, .bit false])) = false
    rcases Bool.eq_false_or_eq_true (toyU x₀) with h0 | h0 <;>
      rcases Bool.eq_false_or_eq_true (toyU x₁) with h1' | h1' <;>
      simp only [h0, h1'] <;> decide
  have hno2 : ¬ ExistsHardSeq toyU toyH3 3 1 2 := by
    rintro ⟨s, hslen, hs⟩
    rcases s with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨_, _⟩⟩⟩ <;> simp at hslen
    have hcontra := hs.2.2.2 [.nil] rfl (fun y hy => by simp at hy; subst hy; decide)
    have hx1 : toyU x₁ = false := hs.2.1
    have hx2 : toyU x₂ = false := hs.2.2.1.2.1
    have hstep : toyU (valListGet 1 (if toyU x₂ = true
      then listToVal [.bit false, .bit false, .bit false]
      else if toyU x₁ = true then listToVal [.nil, .bit false, .bit false]
      else if toyU .nil = true then listToVal [.bit false, .nil, .bit false]
      else listToVal [.nil, .bit false, .bit false])) = false := hcontra
    simp only [hx1, hx2] at hstep
    exact absurd hstep (by decide)
  have hmax : IsMaxHardSeq toyU toyH3 3 1 [.bit false] :=
    ⟨by decide, h1, fun _ z _ hzs => hno2 ⟨z :: [.bit false], rfl, hzs⟩⟩
  exact ⟨⟨[.bit false], rfl, h1⟩, hno2, hmax, fun x hx => maxHardSeq_dichotomy toyH3_reduces hmax hx⟩

/-- **Flagship Theorem 3 (`bco93_sharpness_nonvacuity_and_decide_witnesses`):**
bundles unconditional `MonoClass` difference-hierarchy strictness, clocked transducer non-vacuity,
the `k = 1` vs. `k = 2` sharpness contrast, and both kernel-checked finite `k = 2` and interior
`k = 3` (`ℓ* = 1`) reduction witnesses. -/
theorem bco93_sharpness_nonvacuity_and_decide_witnesses (A : Oracle) {j : ℕ} (hj : 1 ≤ j) :
    (∀ k : ℕ,
      (∃ M : Lang, InDiffK MonoClass (k + 1) M ∧ ¬ InDiffK MonoClass k M) ∧
      (∃ M : Lang, InCoDiffK MonoClass k M ∧ ¬ InDiffK MonoClass k M)) ∧
    (∀ pure : Bool, ¬ PolyFn pure A (fun x => natToVal (2 ^ x.size))) ∧
    ((∀ L : Lang, InDiffK (InSigmaP A j) 1 L ↔ InCoDiffK (InSigmaP A j) 1 L) →
      ∀ L : Lang, InPH A L ↔ InSigmaP A j L) ∧
    (IsMaxHardSeq toyU toyH2 2 1 [.bit false] ∧
      IsMaxHardSeq toyU toyH3 3 1 [.bit false] ∧
      ¬ ExistsHardSeq toyU toyH3 3 1 2) :=
  ⟨monotone_diff_hierarchy_strict,
    fun pure => no_oexpr_exp_output pure A,
    fun hcol => (bco93_k_eq_1_collapse_to_sigma_j A hj hcol).2,
    ⟨toyH2_maxHardSeq_and_recovery.1,
      toyH3_interior_maxHardSeq_and_recovery.2.2.1,
      toyH3_interior_maxHardSeq_and_recovery.2.1⟩⟩

end PNP.BCO93RelativizedCollapseAndSharpnessTheorem
