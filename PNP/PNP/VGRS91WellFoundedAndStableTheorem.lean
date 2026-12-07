/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VGRS91AlternatingFixpointCore
import Mathlib.Data.Fintype.Fin

/-!
# Stable Model Approximation, Stratified Totality, and Win–Move / Loop Sharpness (VGRS 1991)

This module proves Flagship Theorems 2 and 3 of the Van Gelder–Ross–Schlipf (1991) well-founded
semantics formalization (*Journal of the ACM* **38**(3):619–649, `doi:10.1145/116825.116838`),
relating the Well-Founded Model `WFS(P)` to Gelfond–Lifschitz stable models (1988), local
stratification, and Van Gelder's Win–Move directed graph game.

## Contents

1. **Gelfond–Lifschitz Stable Models (`IsStableModel P M`) and Minimal-Model Properties:**
   - `IsStableModel P M ↔ gamma P M = M` (decidable for finite Herbrand bases).
   - Every stable model is a supported minimal classical model (`isStableModel_isClassicalModel`,
     `isStableModel_minimal_model`, `isStableModel_supported`, `isStableModel_antichain`).
2. **Flagship Theorem 2 — Stable Model Approximation & Stratified Totality:**
   - **(a) Universal Approximation (`WFS_approximates_stableModel`):** For EVERY stable model
     `M` of `P`, `(WFS P).t ⊆ M` and `Disjoint M (WFS P).f` (equivalently
     `WFS P ≤ PartialInterp.ofTotal M`).
   - **(b) Total WFS ⇒ Unique Stable Model (`isStableModel_unique_of_WFS_isTotal`):** Whenever
     `(WFS P).IsTotal`, `(WFS P).t` is the UNIQUE stable model of `P`.
   - **(c) Locally Stratified Programs ⇒ Total WFS (`stratified_WFS_isTotal`,
     `stratified_unique_stableModel`):** Every locally stratified ground program (`IsStratified P
     level`) has a two-valued total well-founded model coinciding with its unique stable model
     (including every positive Horn program as the `0`-stratum special case).
   - **Bundled Theorem (`vgrs91_stable_and_stratified_theorem`):** Unites (a), (b), and (c).
3. **Flagship Theorem 3 — Odd/Even Loop Sharpness, Non-Total Unique-Stable Counterexample, and
   Van Gelder's Win–Move Graph Game (`win(x) ← move(x, y), ¬win(y)`):**
   - **(a) Odd Loop (`oddLoopProg`, `p ← ¬p`):** Zero stable models, clean three-valued
     `WFS = (∅, ∅)` (`p` unknown).
   - **(b) Even Loop (`evenLoopProg`, `p ← ¬q; q ← ¬p`):** Exactly two stable models (`{false}`
     and `{true}`), while `WFS = (∅, ∅)` captures their exact cautious approximation.
   - **(c) Converse Sharpness (`uniqueStableNonTotalProg` on `Fin 3`):** Unique stable model
     `{0, 2}` yet non-total `WFS = (∅, ∅)`, proving the converse of Theorem 2(b) strictly fails.
   - **(d) Win–Move Directed Graph Game (`winMoveProg edges`):** General winning/losing
     recurrence (`winMove_true_iff_exists_false_move`, `winMove_false_of_all_moves_true`,
     `winMove_deadEnd_false`, `winMove_acyclic_total`), plus a concrete 6-node game graph
     (`winMoveGraph6 : List (Fin 6 × Fin 6)`) with `rfl`/`decide` verified winning (`{1, 3}`),
     losing (`{0, 2}`), and drawn cycle (`{4, 5}`) nodes and exact two-stable-model analysis
     (`{1, 3, 4}` and `{1, 3, 5}`).

## Prior Art Credit

- A. Van Gelder, K. A. Ross, and J. S. Schlipf, *"The well-founded semantics for general logic
  programs"*, *J. ACM* **38**(3):619–649 (1991), `doi:10.1145/116825.116838`.
- M. Gelfond and V. Lifschitz, *"The stable model semantics for logic programming"*, ICLP/SLP 1988.
- A. Van Gelder, *"The alternating fixpoint of logic programs with negation"*, PODS 1989 /
  *J. Comput. Syst. Sci.* **47**(1):185–221 (1993).
- K. R. Apt, H. A. Blair, and A. Walker, *"Towards a theory of declarative knowledge"* (1988);
  T. C. Przymusinski, *"On the declarative semantics of deductive databases and logic programs"*
  (1988).
- Prior mechanizations of stable models, answer-set programming, and well-founded semantics exist
  in Coq, Isabelle/HOL, and Lean.
-/

namespace PNP.VGRS91WellFoundedAndStableTheorem

open PNP.VGRS91NormalLogicProgCore
open PNP.VGRS91AlternatingFixpointCore

/-! ## Section 1: Classical Models and Gelfond–Lifschitz Stable Models -/

section StableModels

variable {A : Type} [DecidableEq A]

/-- Classical two-valued model predicate for a normal logic program `P`:
every rule whose positive body lies in `M` and whose negative body is disjoint from `M`
has its head in `M`. -/
def IsClassicalModel (P : NormalProg A) (M : Finset A) : Prop :=
  ∀ r ∈ P, (∀ b ∈ r.pos, b ∈ M) → (∀ c ∈ r.neg, c ∉ M) → r.head ∈ M

/-- Decidability of `IsClassicalModel`. -/
instance (P : NormalProg A) (M : Finset A) : Decidable (IsClassicalModel P M) :=
  inferInstanceAs
    (Decidable (∀ r ∈ P, (∀ b ∈ r.pos, b ∈ M) → (∀ c ∈ r.neg, c ∉ M) → r.head ∈ M))

/-- `IsClassicalModel P M` is equivalent to `posTP (reduct P M) M ⊆ M`. -/
theorem isClassicalModel_iff_posTP_reduct_subset (P : NormalProg A) (M : Finset A) :
    IsClassicalModel P M ↔ posTP (reduct P M) M ⊆ M := by
  constructor
  · intro hM a ha
    rw [mem_posTP_reduct_iff] at ha
    rcases ha with ⟨r, hrP, rfl, hneg, hpos⟩
    exact hM r hrP hpos hneg
  · intro hsub r hrP hpos hneg
    exact hsub ((mem_posTP_reduct_iff P M M r.head).mpr ⟨r, hrP, rfl, hneg, hpos⟩)

section FiniteStable

variable [Fintype A]

/-- **Gelfond–Lifschitz Stable Model (1988):** A set of atoms `M : Finset A` is a stable model
(answer set) of `P` iff `M` coincides with the least Herbrand model of its reduct `reduct P M`,
i.e., `gamma P M = M`. -/
def IsStableModel (P : NormalProg A) (M : Finset A) : Prop :=
  gamma P M = M

/-- Decidability of `IsStableModel`. -/
instance (P : NormalProg A) (M : Finset A) : Decidable (IsStableModel P M) :=
  inferInstanceAs (Decidable (gamma P M = M))

/-- Computable stable-model check using `computeGamma`. -/
theorem isStableModel_iff_computeGamma (P : NormalProg A) (M : Finset A) :
    IsStableModel P M ↔ computeGamma P M = M := by
  unfold IsStableModel
  rw [computeGamma_eq_gamma]

/-- Every stable model is a classical model of `P`. -/
theorem isStableModel_isClassicalModel {P : NormalProg A} {M : Finset A}
    (hM : IsStableModel P M) : IsClassicalModel P M := by
  rw [isClassicalModel_iff_posTP_reduct_subset]
  have h := posTP_reduct_gamma P M
  rw [hM] at h
  exact le_of_eq h

/-- Every stable model is **supported**: an atom `a` belongs to `M` iff some rule with head `a`
fires classically under `M`. -/
theorem isStableModel_supported {P : NormalProg A} {M : Finset A}
    (hM : IsStableModel P M) (a : A) :
    a ∈ M ↔ ∃ r ∈ P, r.head = a ∧ (∀ c ∈ r.neg, c ∉ M) ∧ ∀ b ∈ r.pos, b ∈ M := by
  conv_lhs => rw [← hM, ← posTP_reduct_gamma P M, hM]
  exact mem_posTP_reduct_iff P M M a

/-- Every stable model is a **minimal** classical model of `P`. -/
theorem isStableModel_minimal_model {P : NormalProg A} {M M' : Finset A}
    (hM : IsStableModel P M) (hM' : IsClassicalModel P M') (hsub : M' ⊆ M) : M' = M := by
  apply Finset.Subset.antisymm hsub
  rw [← hM]
  refine gamma_le_of_prefix P M ?_
  intro a ha
  rw [mem_posTP_reduct_iff] at ha
  rcases ha with ⟨r, hrP, rfl, hneg, hpos⟩
  exact hM' r hrP hpos (fun c hc hcM' => hneg c hc (hsub hcM'))

/-- **Anti-Chain Property:** Distinct stable models are pairwise incomparable under `⊆`. -/
theorem isStableModel_antichain {P : NormalProg A} {M₁ M₂ : Finset A}
    (h₁ : IsStableModel P M₁) (h₂ : IsStableModel P M₂) (hsub : M₁ ⊆ M₂) : M₁ = M₂ :=
  isStableModel_minimal_model h₂ (isStableModel_isClassicalModel h₁) hsub

/-! ## Section 2: Flagship Theorem 2 — Approximation, Total Uniqueness, and Stratification -/

/-- **Flagship Theorem 2(a) — Universal Approximation (VGRS 1991, Corollary 5.6 / Van Gelder
1989):** Every stable model `M` of `P` extends the Well-Founded Model `WFS P`:
`(WFS P).t ⊆ M` and `Disjoint M (WFS P).f` (equivalently `WFS P ≤ PartialInterp.ofTotal M`). -/
theorem WFS_approximates_stableModel {P : NormalProg A} {M : Finset A}
    (hM : IsStableModel P M) :
    (WFS P).t ⊆ M ∧ Disjoint M (WFS P).f := by
  have hsq : gammaSq P M = M := by
    unfold gammaSq
    rw [hM, hM]
  have hunder : altUnder P ⊆ M := altUnder_le_of_prefix P (le_of_eq hsq)
  have hover : M ⊆ altOver P := le_altOver_of_postfix P (le_of_eq hsq.symm)
  rw [WFS_t_eq_altUnder P, WFS_f_eq_sdiff_altOver P]
  refine ⟨hunder, Finset.disjoint_left.mpr fun a haM haF => ?_⟩
  exact (Finset.mem_sdiff.mp haF).2 (hover haM)

/-- Equivalent order-theoretic form of Universal Approximation: `WFS P ≤ PartialInterp.ofTotal M`. -/
theorem WFS_le_ofTotal_of_isStableModel {P : NormalProg A} {M : Finset A}
    (hM : IsStableModel P M) : WFS P ≤ PartialInterp.ofTotal M :=
  (PartialInterp.le_ofTotal_iff (WFS P) M).mpr (WFS_approximates_stableModel hM)

/-- **Cautious & Brave Bracketing Corollary:** Every true atom of `WFS P` holds in all stable
models (cautious consequence), and no false atom of `WFS P` holds in any stable model (outside
brave consequence). -/
theorem WFS_cautious_brave_bracket (P : NormalProg A) :
    (∀ a ∈ (WFS P).t, ∀ M, IsStableModel P M → a ∈ M) ∧
    (∀ a ∈ (WFS P).f, ∀ M, IsStableModel P M → a ∉ M) := by
  constructor
  · intro a hat M hM
    exact (WFS_approximates_stableModel hM).1 hat
  · intro a haf M hM haM
    exact Finset.disjoint_left.mp (WFS_approximates_stableModel hM).2 haM haf

/-- Helper: when `(WFS P).IsTotal`, `Finset.univ \ (WFS P).f = (WFS P).t`. -/
theorem sdiff_WFS_f_eq_t_of_isTotal {P : NormalProg A} (htot : (WFS P).IsTotal) :
    Finset.univ \ (WFS P).f = (WFS P).t := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · intro hnf
    have hun : a ∈ (WFS P).t ∪ (WFS P).f := by rw [htot]; exact Finset.mem_univ a
    rcases Finset.mem_union.mp hun with ht | hf
    · exact ht
    · exact (hnf hf).elim
  · intro ht hf
    exact Finset.disjoint_left.mp (WFS P).disjoint ht hf

/-- **Flagship Theorem 2(b) — Total WFS ⇒ Unique Stable Model (VGRS 1991, Corollary 5.6):**
Whenever `WFS P` is two-valued total (`(WFS P).t ∪ (WFS P).f = univ`), `(WFS P).t` is a stable
model of `P` and is the UNIQUE stable model of `P`. -/
theorem isStableModel_unique_of_WFS_isTotal {P : NormalProg A} (htot : (WFS P).IsTotal) :
    IsStableModel P (WFS P).t ∧ ∀ M : Finset A, IsStableModel P M → M = (WFS P).t := by
  have hsdiff : Finset.univ \ (WFS P).f = (WFS P).t := sdiff_WFS_f_eq_t_of_isTotal htot
  have hstable : IsStableModel P (WFS P).t := by
    unfold IsStableModel
    rw [gamma_WFS_t_eq_sdiff_f P, hsdiff]
  refine ⟨hstable, fun M hM => ?_⟩
  obtain ⟨ht_sub, hdisj⟩ := WFS_approximates_stableModel hM
  apply Finset.Subset.antisymm _ ht_sub
  intro a haM
  rw [← hsdiff]
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ?_⟩
  intro haF
  exact Finset.disjoint_left.mp hdisj haM haF

/-- **Local Stratification Predicate (Przymusinski 1988; VGRS 1991 Section 6):**
A ground program `P` is locally stratified by level function `level : A → ℕ` iff every positive
body atom has stratum `≤` the head's stratum and every negative body atom has stratum strictly
`<` the head's stratum. -/
def IsStratified {α : Type} (P : NormalProg α) (level : α → ℕ) : Prop :=
  ∀ r ∈ P, (∀ b ∈ r.pos, level b ≤ level r.head) ∧ (∀ c ∈ r.neg, level c < level r.head)

/-- A ground normal program is **positive** (negation-free) iff every rule has `r.neg = []`. -/
def IsPositiveProg {α : Type} (P : NormalProg α) : Prop :=
  ∀ r ∈ P, r.neg = []

/-- Every positive normal program is stratified by the constant `0` level function. -/
theorem isStratified_of_isPositiveProg {α : Type} {P : NormalProg α} (hpos : IsPositiveProg P) :
    IsStratified P (fun _ => 0) := by
  intro r hrP
  refine ⟨fun _ _ => le_rfl, fun c hc => ?_⟩
  rw [hpos r hrP] at hc
  exact (List.not_mem_nil hc).elim

/-- Stratum induction lemma: in any locally stratified program `P`, `altOver P` and `altUnder P`
agree on all atoms of stratum `< n`. -/
theorem stratified_altOver_subset_altUnder_lt {P : NormalProg A} {level : A → ℕ}
    (hstrat : IsStratified P level) :
    ∀ n : ℕ, ∀ a : A, level a < n → a ∈ altOver P → a ∈ altUnder P := by
  intro n
  induction n with
  | zero =>
    intro a hlt
    exact (Nat.not_lt_zero _ hlt).elim
  | succ n ih =>
    -- Define the stratum-guarded pre-fixed-point candidate `S`.
    let S : Finset A := Finset.univ.filter (fun a => decide (level a ≤ n → a ∈ altUnder P))
    have hpre : posTP (reduct P (altUnder P)) S ⊆ S := by
      intro a ha
      rw [mem_posTP_reduct_iff] at ha
      rcases ha with ⟨r, hrP, hhead, hneg, hpos⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, decide_eq_true ?_⟩
      intro hale
      have hrstrat := hstrat r hrP
      have hposU : ∀ b ∈ r.pos, b ∈ altUnder P := by
        intro b hb
        have hbS := Finset.mem_filter.mp (hpos b hb)
        have hble : level b ≤ n := le_trans (hrstrat.1 b hb) (hhead ▸ hale)
        exact (of_decide_eq_true hbS.2) hble
      have hnegO : ∀ c ∈ r.neg, c ∉ altOver P := by
        intro c hc hcO
        have hclt : level c < n := lt_of_lt_of_le (hrstrat.2 c hc) (hhead ▸ hale)
        exact hneg c hc (ih c hclt hcO)
      have hstep : a ∈ posTP (reduct P (altOver P)) (altUnder P) :=
        (mem_posTP_reduct_iff P (altOver P) (altUnder P) a).mpr ⟨r, hrP, hhead, hnegO, hposU⟩
      have hfix : posTP (reduct P (altOver P)) (altUnder P) = altUnder P := by
        conv_lhs => rw [← gamma_altOver P]
        exact (posTP_reduct_gamma P (altOver P)).trans (gamma_altOver P)
      rw [hfix] at hstep
      exact hstep
    have hsub : altOver P ⊆ S := gamma_le_of_prefix P (altUnder P) hpre
    intro a hlt haO
    have haS := Finset.mem_filter.mp (hsub haO)
    exact (of_decide_eq_true haS.2) (Nat.lt_succ_iff.mp hlt)

/-- **Flagship Theorem 2(c) — Locally Stratified Programs Have Total WFS (VGRS 1991, Theorem 6.1):**
If `IsStratified P level`, then `altOver P = altUnder P` and `(WFS P).IsTotal`. -/
theorem stratified_WFS_isTotal {P : NormalProg A} {level : A → ℕ}
    (hstrat : IsStratified P level) : (WFS P).IsTotal := by
  have heq : altOver P = altUnder P := by
    apply Finset.Subset.antisymm _ (altUnder_subset_altOver P)
    intro a haO
    exact stratified_altOver_subset_altUnder_lt hstrat (level a + 1) a (Nat.lt_succ_self _) haO
  unfold PartialInterp.IsTotal
  rw [WFS_t_eq_altUnder P, WFS_f_eq_sdiff_altOver P, heq]
  ext a
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
  exact em (a ∈ altUnder P)

/-- **Corollary — Stratified Programs Have a Unique Stable Model Coinciding with `WFS(P)`:**
Every locally stratified program has `(WFS P).t` as its unique stable model. -/
theorem stratified_unique_stableModel {P : NormalProg A} {level : A → ℕ}
    (hstrat : IsStratified P level) :
    IsStableModel P (WFS P).t ∧ ∀ M : Finset A, IsStableModel P M → M = (WFS P).t :=
  isStableModel_unique_of_WFS_isTotal (stratified_WFS_isTotal hstrat)

/-- **Positive-Program Corollary:** Every negation-free normal program has a total well-founded
model whose true set equals the least Herbrand model `posLFP (reduct P ∅)` and is the unique
stable model. -/
theorem positiveProg_WFS_eq_posLFP {P : NormalProg A} (hpos : IsPositiveProg P) :
    (WFS P).IsTotal ∧
    (WFS P).t = posLFP (reduct P ∅) ∧
    (∀ M : Finset A, IsStableModel P M ↔ M = posLFP (reduct P ∅)) := by
  have htot : (WFS P).IsTotal := stratified_WFS_isTotal (isStratified_of_isPositiveProg hpos)
  have hred : ∀ J : Finset A, reduct P J = reduct P ∅ := by
    intro J
    unfold reduct
    congr 1
    apply List.filter_congr
    intro r hrP
    simp [hpos r hrP]
  have hgam : ∀ J : Finset A, gamma P J = posLFP (reduct P ∅) := by
    intro J
    unfold gamma
    rw [hred J]
  have ht : (WFS P).t = posLFP (reduct P ∅) := by
    have hst := (isStableModel_unique_of_WFS_isTotal htot).1
    unfold IsStableModel at hst
    rw [hgam] at hst
    exact hst.symm
  refine ⟨htot, ht, fun M => ?_⟩
  unfold IsStableModel
  rw [hgam, eq_comm]

/-- **Flagship Theorem 2 (Bundled) — Stable Model Approximation, Total Uniqueness, and
Stratified Totality (VGRS 1991, Sections 5–6):** -/
theorem vgrs91_stable_and_stratified_theorem (P : NormalProg A) :
    (∀ M : Finset A, IsStableModel P M →
      (WFS P).t ⊆ M ∧ Disjoint M (WFS P).f) ∧
    ((WFS P).IsTotal →
      IsStableModel P (WFS P).t ∧ ∀ M : Finset A, IsStableModel P M → M = (WFS P).t) ∧
    ((∃ level : A → ℕ, IsStratified P level) →
      (WFS P).IsTotal ∧
      IsStableModel P (WFS P).t ∧
      ∀ M : Finset A, IsStableModel P M → M = (WFS P).t) := by
  refine ⟨fun M hM => WFS_approximates_stableModel hM,
    fun htot => isStableModel_unique_of_WFS_isTotal htot, ?_⟩
  rintro ⟨level, hstrat⟩
  have htot := stratified_WFS_isTotal hstrat
  have huniq := isStableModel_unique_of_WFS_isTotal htot
  exact ⟨htot, huniq.1, huniq.2⟩

end FiniteStable

end StableModels

/-! ## Section 3: Flagship Theorem 3 — Odd/Even Loop Sharpness and Win–Move Games -/

/-! ### 3A. Odd-Cycle Sharpness (`p ← ¬p`): Zero Stable Models, Clean 3-Valued WFS -/

/-- The canonical odd negative loop `p ← ¬p` over the single-atom Herbrand base `Unit`. -/
def oddLoopProg : NormalProg Unit :=
  [⟨(), [], [()]⟩]

/-- `computeWFS oddLoopProg` leaves `()` unknown (`t = ∅`, `f = ∅`), checked by kernel `decide`. -/
theorem oddLoop_computeWFS_decide :
    (computeWFS oddLoopProg).t = ∅ ∧
    (computeWFS oddLoopProg).f = ∅ ∧
    (computeWFS oddLoopProg).unknown = {()} := by
  decide

/-- The Well-Founded Model of `p ← ¬p` is `⊥ = (∅, ∅)` (`()` unknown). -/
theorem oddLoop_WFS :
    (WFS oddLoopProg).t = ∅ ∧
    (WFS oddLoopProg).f = ∅ ∧
    (WFS oddLoopProg).unknown = {()} := by
  rw [← computeWFS_eq_WFS oddLoopProg]
  exact oddLoop_computeWFS_decide

/-- **`p ← ¬p` has ZERO stable models:** neither `∅` nor `{()}` is a fixed point of `γ_P`. -/
theorem oddLoop_no_stableModel : ∀ M : Finset Unit, ¬ IsStableModel oddLoopProg M := by
  have hall : ∀ M ∈ (Finset.univ : Finset Unit).powerset, computeGamma oddLoopProg M ≠ M := by
    decide
  intro M
  rw [isStableModel_iff_computeGamma]
  exact hall M (Finset.mem_powerset.mpr (Finset.subset_univ M))

/-! ### 3B. Even-Cycle Sharpness (`p ← ¬q; q ← ¬p`): Two Stable Models, Exact Cautious WFS -/

/-- The canonical even negative loop `false ← ¬true; true ← ¬false` over `Bool`. -/
def evenLoopProg : NormalProg Bool :=
  [⟨false, [], [true]⟩, ⟨true, [], [false]⟩]

/-- `computeWFS evenLoopProg` leaves both atoms unknown, verified by kernel `decide`. -/
theorem evenLoop_computeWFS_decide :
    (computeWFS evenLoopProg).t = ∅ ∧
    (computeWFS evenLoopProg).f = ∅ ∧
    (computeWFS evenLoopProg).unknown = {false, true} := by
  decide

/-- The Well-Founded Model of `p ← ¬q; q ← ¬p` is `⊥ = (∅, ∅)` (exact intersection of its
two stable models `{false}` and `{true}`). -/
theorem evenLoop_WFS :
    (WFS evenLoopProg).t = ∅ ∧
    (WFS evenLoopProg).f = ∅ ∧
    (WFS evenLoopProg).unknown = {false, true} := by
  rw [← computeWFS_eq_WFS evenLoopProg]
  exact evenLoop_computeWFS_decide

/-- **`p ← ¬q; q ← ¬p` has EXACTLY TWO stable models:** `{false}` and `{true}`. -/
theorem evenLoop_stableModels_iff :
    ∀ M : Finset Bool, IsStableModel evenLoopProg M ↔ M = {false} ∨ M = {true} := by
  have hall : ∀ M ∈ (Finset.univ : Finset Bool).powerset,
      computeGamma evenLoopProg M = M ↔ M = {false} ∨ M = {true} := by
    decide
  intro M
  rw [isStableModel_iff_computeGamma]
  exact hall M (Finset.mem_powerset.mpr (Finset.subset_univ M))

/-! ### 3C. Converse Sharpness: Unique Stable Model Without Total WFS -/

/-- A 3-atom normal program (`0 ← ¬1; 1 ← ¬0; 2 ← ¬2; 2 ← 0`) whose UNIQUE stable model is
`{0, 2}`, yet whose Well-Founded Model is `(∅, ∅)` (strictly non-total!). This proves the
converse of Theorem 2(b) (`Total WFS ⇒ Unique Stable Model`) does NOT hold in general. -/
def uniqueStableNonTotalProg : NormalProg (Fin 3) :=
  [⟨0, [], [1]⟩, ⟨1, [], [0]⟩, ⟨2, [], [2]⟩, ⟨2, [0], []⟩]

/-- `uniqueStableNonTotalProg` has `{0, 2}` as its unique stable model, while `WFS` is
non-total `(∅, ∅)`. -/
theorem uniqueStableNonTotal_sharpness :
    (∀ M : Finset (Fin 3), IsStableModel uniqueStableNonTotalProg M ↔ M = {0, 2}) ∧
    (WFS uniqueStableNonTotalProg).t = ∅ ∧
    (WFS uniqueStableNonTotalProg).f = ∅ ∧
    ¬ (WFS uniqueStableNonTotalProg).IsTotal := by
  have hall : ∀ M ∈ (Finset.univ : Finset (Fin 3)).powerset,
      computeGamma uniqueStableNonTotalProg M = M ↔ M = {0, 2} := by
    decide
  have hst : ∀ M : Finset (Fin 3),
      IsStableModel uniqueStableNonTotalProg M ↔ M = {0, 2} := by
    intro M
    rw [isStableModel_iff_computeGamma]
    exact hall M (Finset.mem_powerset.mpr (Finset.subset_univ M))
  have hcomp :
      (computeWFS uniqueStableNonTotalProg).t = ∅ ∧
      (computeWFS uniqueStableNonTotalProg).f = ∅ ∧
      ¬ (computeWFS uniqueStableNonTotalProg).IsTotal := by
    decide
  rw [computeWFS_eq_WFS] at hcomp
  exact ⟨hst, hcomp.1, hcomp.2.1, hcomp.2.2⟩

/-! ### 3D. Van Gelder's Win–Move Graph Game (`win(x) ← move(x, y), ¬win(y)`) -/

section WinMoveGame

variable {V : Type} [DecidableEq V]

/-- **Van Gelder's Win–Move Game Program** on a directed graph given by edge list `edges`:
for every directed move `(x, y) ∈ edges`, emit the ground rule `x ← ¬y`
(encoding `win(x) ← move(x, y), ¬win(y)` over ground vertices `V`). -/
def winMoveProg (edges : List (V × V)) : NormalProg V :=
  edges.map (fun e => ⟨e.1, [], [e.2]⟩)

variable [Fintype V]

/-- **Dead-End Losing Lemma:** Any sink vertex `v` with no outgoing move in `edges` is losing
(`v ∈ (WFS (winMoveProg edges)).f`). -/
theorem winMove_deadEnd_false (edges : List (V × V)) {v : V}
    (hsink : ∀ e ∈ edges, e.1 ≠ v) :
    v ∈ (WFS (winMoveProg edges)).f := by
  refine mem_WFS_f_of_no_rule ?_
  intro r hr
  simp only [winMoveProg, List.mem_map] at hr
  rcases hr with ⟨e, he, rfl⟩
  exact hsink e he

/-- **Winning-Position Characterization:** A vertex `v` is winning in `WFS (winMoveProg edges)`
iff there exists a move `(v, w) ∈ edges` to a losing vertex `w ∈ (WFS (winMoveProg edges)).f`. -/
theorem winMove_true_iff_exists_false_move (edges : List (V × V)) (v : V) :
    v ∈ (WFS (winMoveProg edges)).t ↔
      ∃ w : V, (v, w) ∈ edges ∧ w ∈ (WFS (winMoveProg edges)).f := by
  rw [mem_WFS_t_iff]
  constructor
  · rintro ⟨r, hrP, hhead, _, hneg⟩
    simp only [winMoveProg, List.mem_map] at hrP
    rcases hrP with ⟨⟨x, y⟩, hxy, rfl⟩
    simp only at hhead
    subst hhead
    exact ⟨y, hxy, hneg y (List.mem_singleton_self y)⟩
  · rintro ⟨w, hvw, hwf⟩
    refine ⟨⟨v, [], [w]⟩, ?_, rfl, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨(v, w), hvw, rfl⟩
    · intro b hb; exact (List.not_mem_nil hb).elim
    · intro c hc; rw [List.mem_singleton.mp hc]; exact hwf

/-- **Losing-Position Sufficient Condition:** If every outgoing move `(v, w) ∈ edges` leads to
a winning vertex `w ∈ (WFS (winMoveProg edges)).t`, then `v` is losing
(`v ∈ (WFS (winMoveProg edges)).f`). -/
theorem winMove_false_of_all_moves_true (edges : List (V × V)) {v : V}
    (hall : ∀ w : V, (v, w) ∈ edges → w ∈ (WFS (winMoveProg edges)).t) :
    v ∈ (WFS (winMoveProg edges)).f := by
  refine mem_WFS_f_of_all_rules_false ?_
  intro r hrP hhead
  simp only [winMoveProg, List.mem_map] at hrP
  rcases hrP with ⟨⟨x, y⟩, hxy, rfl⟩
  simp only at hhead
  subst hhead
  exact Or.inr ⟨y, List.mem_singleton_self y, hall y hxy⟩

/-- **Losing-Position Exact Characterization:** A vertex `v` is losing in
`WFS (winMoveProg edges)` iff every outgoing move `(v, w) ∈ edges` goes to a winning vertex `w`!
(Since `winMoveProg` rules have empty positive bodies, unfounded sets reduce to rules falsified
by `WFS`.) -/
theorem winMove_false_iff_all_moves_true (edges : List (V × V)) (v : V) :
    v ∈ (WFS (winMoveProg edges)).f ↔
      ∀ w : V, (v, w) ∈ edges → w ∈ (WFS (winMoveProg edges)).t := by
  constructor
  · intro hvf w hvw
    have hunf : IsUnfounded (winMoveProg edges) (WFS (winMoveProg edges))
        (WFS (winMoveProg edges)).f := by
      rw [WFS_f_eq_GUS]
      exact isUnfounded_GUS _ _
    have hrP : (⟨v, [], [w]⟩ : NormalRule V) ∈ winMoveProg edges :=
      List.mem_map.mpr ⟨(v, w), hvw, rfl⟩
    rcases hunf v hvf ⟨v, [], [w]⟩ hrP rfl with hfalse | ⟨b, hb, _⟩
    · rcases hfalse with ⟨b, hb, _⟩ | ⟨c, hc, hct⟩
      · exact (List.not_mem_nil hb).elim
      · rw [List.mem_singleton.mp hc] at hct
        exact hct
    · exact (List.not_mem_nil hb).elim
  · exact winMove_false_of_all_moves_true edges

/-- **Acyclic Game Determinacy (Zermelo on Finite DAGs via Stratification):**
If the directed move graph admits a strictly decreasing rank function `rank : V → ℕ` along
every move `(x, y) ∈ edges` (`rank y < rank x`), then `winMoveProg edges` is stratified and
`WFS (winMoveProg edges)` is two-valued total (every position is either winning or losing,
with zero drawn positions). -/
theorem winMove_acyclic_total (edges : List (V × V)) {rank : V → ℕ}
    (hdag : ∀ e ∈ edges, rank e.2 < rank e.1) :
    (WFS (winMoveProg edges)).IsTotal ∧
    IsStableModel (winMoveProg edges) (WFS (winMoveProg edges)).t := by
  have hstrat : IsStratified (winMoveProg edges) rank := by
    intro r hrP
    simp only [winMoveProg, List.mem_map] at hrP
    rcases hrP with ⟨⟨x, y⟩, hxy, rfl⟩
    refine ⟨fun b hb => (List.not_mem_nil hb).elim, fun c hc => ?_⟩
    rw [List.mem_singleton.mp hc]
    exact hdag (x, y) hxy
  have htot := stratified_WFS_isTotal hstrat
  exact ⟨htot, (isStableModel_unique_of_WFS_isTotal htot).1⟩

end WinMoveGame

/-! ### 3E. Concrete 6-Node Win–Move Graph Game with Winning, Losing, and Drawn (Cycle) Nodes -/

/-- A 6-node directed game graph (`Fin 6`) showcasing all three well-founded game outcomes:
- Node `0`: dead end (sink) ⇒ **losing** (`f`)
- Node `1`: `1 → 0` ⇒ **winning** (`t`)
- Node `2`: `2 → 1` ⇒ **losing** (`f`)
- Node `3`: `3 → 2`, `3 → 4` ⇒ **winning** (`t`, bypasses the draw cycle to reach losing `2`)
- Nodes `4, 5`: 2-cycle `4 → 5`, `5 → 4` plus bad move `4 → 1` ⇒ **drawn** (`unknown`)! -/
def winMoveGraph6 : List (Fin 6 × Fin 6) :=
  [(1, 0), (2, 1), (3, 2), (3, 4), (4, 5), (5, 4), (4, 1)]

/-- The ground normal logic program for `winMoveGraph6`. -/
def winMoveProg6 : NormalProg (Fin 6) :=
  winMoveProg winMoveGraph6

/-- **Kernel-Checked `decide` Witness for `winMoveGraph6`:**
`computeWFS winMoveProg6` classifies winning nodes `{1, 3}`, losing nodes `{0, 2}`, and drawn
cycle nodes `{4, 5}` (converging within `computeWFSOuterSteps ≤ 6` rounds!). -/
theorem winMove6_computeWFS_decide :
    (computeWFS winMoveProg6).t = {1, 3} ∧
    (computeWFS winMoveProg6).f = {0, 2} ∧
    (computeWFS winMoveProg6).unknown = {4, 5} ∧
    computeWFSOuterSteps winMoveProg6 = 3 := by
  decide

/-- **Exact `WFS` Outcome for `winMoveGraph6`:**
Winning nodes = `{1, 3}`, losing nodes = `{0, 2}`, drawn cycle nodes = `{4, 5}`. -/
theorem winMove6_WFS :
    (WFS winMoveProg6).t = {1, 3} ∧
    (WFS winMoveProg6).f = {0, 2} ∧
    (WFS winMoveProg6).unknown = {4, 5} := by
  rw [← computeWFS_eq_WFS winMoveProg6]
  exact ⟨winMove6_computeWFS_decide.1, winMove6_computeWFS_decide.2.1,
    winMove6_computeWFS_decide.2.2.1⟩

/-- **Exact Stable-Model Enumeration for `winMoveGraph6`:**
`winMoveProg6` has exactly two stable models, `{1, 3, 4}` and `{1, 3, 5}` (each breaking the
`4 ↔ 5` draw cycle in one direction), whose intersection is `{1, 3} = (WFS winMoveProg6).t`
and whose complement of union is `{0, 2} = (WFS winMoveProg6).f`. -/
theorem winMove6_stableModels_iff :
    ∀ M : Finset (Fin 6), IsStableModel winMoveProg6 M ↔ M = {1, 3, 4} ∨ M = {1, 3, 5} := by
  have h134 : IsStableModel winMoveProg6 {1, 3, 4} := by
    rw [isStableModel_iff_computeGamma]; decide
  have h135 : IsStableModel winMoveProg6 {1, 3, 5} := by
    rw [isStableModel_iff_computeGamma]; decide
  have h13 : ¬ IsStableModel winMoveProg6 {1, 3} := by
    rw [isStableModel_iff_computeGamma]; decide
  have h1345 : ¬ IsStableModel winMoveProg6 {1, 3, 4, 5} := by
    rw [isStableModel_iff_computeGamma]; decide
  intro M
  constructor
  · intro hM
    -- Universal approximation immediately pins `{1, 3} ⊆ M` and `0, 2 ∉ M`.
    obtain ⟨ht, hf⟩ := WFS_approximates_stableModel hM
    rw [winMove6_WFS.1] at ht
    rw [winMove6_WFS.2.1] at hf
    have h1M : (1 : Fin 6) ∈ M := ht (by decide)
    have h3M : (3 : Fin 6) ∈ M := ht (by decide)
    have h0M : (0 : Fin 6) ∉ M := fun h => Finset.disjoint_left.mp hf h (by decide)
    have h2M : (2 : Fin 6) ∉ M := fun h => Finset.disjoint_left.mp hf h (by decide)
    by_cases h4 : (4 : Fin 6) ∈ M <;> by_cases h5 : (5 : Fin 6) ∈ M
    · have hEq : M = {1, 3, 4, 5} := by
        ext x
        match x with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ =>
          simp [h0M, h1M, h2M, h3M, h4, h5]
      exact (h1345 (hEq ▸ hM)).elim
    · left
      ext x
      match x with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ =>
        simp [h0M, h1M, h2M, h3M, h4, h5]
    · right
      ext x
      match x with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ =>
        simp [h0M, h1M, h2M, h3M, h4, h5]
    · have hEq : M = {1, 3} := by
        ext x
        match x with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ =>
          simp [h0M, h1M, h2M, h3M, h4, h5]
      exact (h13 (hEq ▸ hM)).elim
  · rintro (rfl | rfl)
    · exact h134
    · exact h135

/-- A 4-node acyclic Win–Move game (`0 ← 1 ← 2 ← 3` with shortcut `3 → 1`): stratified and
two-valued total (`WFS.t = {1, 3}`, `WFS.f = {0, 2}`, zero draws). -/
def winMoveDag4 : List (Fin 4 × Fin 4) :=
  [(1, 0), (2, 1), (3, 2), (3, 1)]

/-- `decide` witness verifying total determinacy on `winMoveDag4`. -/
theorem winMoveDag4_WFS_total :
    (WFS (winMoveProg winMoveDag4)).t = {1, 3} ∧
    (WFS (winMoveProg winMoveDag4)).f = {0, 2} ∧
    (WFS (winMoveProg winMoveDag4)).IsTotal := by
  rw [← computeWFS_eq_WFS]
  decide

/-- **Flagship Theorem 3 (Bundled) — Odd/Even Loop Sharpness, Non-Total Unique-Stable
Counterexample, and 6-Node Win–Move Game Witnesses:** -/
theorem vgrs91_loops_and_winmove_sharpness :
    -- (a) Odd loop `p ← ¬p`: zero stable models, clean 3-valued WFS
    ((∀ M : Finset Unit, ¬ IsStableModel oddLoopProg M) ∧
      (WFS oddLoopProg).t = ∅ ∧ (WFS oddLoopProg).f = ∅) ∧
    -- (b) Even loop `p ← ¬q; q ← ¬p`: two stable models, exact cautious WFS
    ((∀ M : Finset Bool, IsStableModel evenLoopProg M ↔ M = {false} ∨ M = {true}) ∧
      (WFS evenLoopProg).t = ∅ ∧ (WFS evenLoopProg).f = ∅) ∧
    -- (c) Converse sharpness: unique stable model `{0, 2}` yet non-total WFS
    ((∀ M : Finset (Fin 3), IsStableModel uniqueStableNonTotalProg M ↔ M = {0, 2}) ∧
      ¬ (WFS uniqueStableNonTotalProg).IsTotal) ∧
    -- (d) 6-node Win–Move game: winning `{1, 3}`, losing `{0, 2}`, drawn cycle `{4, 5}`
    ((WFS winMoveProg6).t = {1, 3} ∧
      (WFS winMoveProg6).f = {0, 2} ∧
      (WFS winMoveProg6).unknown = {4, 5} ∧
      (∀ M : Finset (Fin 6), IsStableModel winMoveProg6 M ↔ M = {1, 3, 4} ∨ M = {1, 3, 5})) :=
  ⟨⟨oddLoop_no_stableModel, oddLoop_WFS.1, oddLoop_WFS.2.1⟩,
   ⟨evenLoop_stableModels_iff, evenLoop_WFS.1, evenLoop_WFS.2.1⟩,
   ⟨uniqueStableNonTotal_sharpness.1, uniqueStableNonTotal_sharpness.2.2.2⟩,
   ⟨winMove6_WFS.1, winMove6_WFS.2.1, winMove6_WFS.2.2, winMove6_stableModels_iff⟩⟩

end PNP.VGRS91WellFoundedAndStableTheorem
