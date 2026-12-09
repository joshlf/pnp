/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Alekseev21RationalToIntClearingLB
import PNP.AGHTPositivstellensatzResLinCore

/-!
# `Res(lin)` Polynomial Simulations in `Ext-PC_ℚ^sqrt` and `ΣΠΣ-PC_ℚ` & `BVP_n` Lower Bounds

This module formalizes the `Res(lin)` simulation and lower-bound suite of Yaroslav Alekseev
(*A Lower Bound for Polynomial Calculus with Extension Rule*, *CCC 2021*, LIPIcs Vol. 200,
Art. 21, pp. 21:1–21:18, https://doi.org/10.4230/LIPIcs.CCC.2021.21 ), directly extending the
live `PNP.AGHTPositivstellensatzResLinCore.ResLinProof` formalization:

1. **Contraction-Complete `Res(lin)` & Faithful Bit/Unary Sizes (`Section 1`):**
   - Extends `AGHTPositivstellensatzResLinCore.ResLinStep` / `ResLinProof` with the contraction
     rule `contract` (`e :: e :: r ⊢ e :: r`) in `ResLinContractStep` / `ResLinContractProof`,
     proves unconditional Boolean soundness (`resLinContract_sound`), and embeds every live
     `ResLinProof F axioms` losslessly via `resLinProofToContract`.
   - Defines faithful binary and unary equation sizes (`linEqBinarySize`, `linEqAbsSum`,
     `linEqUnarySize`) explicitly charging the constant term `|a_0| = e.rhs.natAbs` in both size
     and the coefficient sum `M = ∑_{i=0}^n |a_i|`, together with both uncharged line-only
     (`binarySizeLines`, `unarySizeLines`) and scalar-charged full (`binarySizeFull`,
     `unarySizeFull`) proof sizes.

2. **Composable `Ext-PC_ℚ` Trace Builder & Shared Simulation Core (`Sections 2–3`):**
   - Builds a modular certified trace combinator (`PCTrace`) with exact `stepsRatSizeFull`
     additivity and variable-multiplication invariance (`emitMulVars_spec`), and compiles all six
     non-contraction `Res(lin)` rules (`axiomEq`, `boolSplit`, `weaken`, `swapHead`, `dropContra`,
     `linMerge`) uniformly for ANY `allowSqrt` using `cramer_linComb_reparam` over `ℚ` on
     `linMerge` so simulated `Ext-PC_ℚ` scalar bit-sizes are polynomially bounded by uncharged
     `binarySizeLines` alone.

3. **Theorem 17 & Corollary 2 / Theorem 21 (`Section 4`):**
   - **`alekseev21_thm17_extPCRat_sqrt_p_simulates_resLinB`:** Polynomial simulation of binary
     `Res-Lin_B` (`ResLinContractProof ℤ axioms`) in `Ext-PC_ℚ^sqrt`, handling `contract` via
     `emitMulVars` + a single `.sqrt` step with `ρ.ratSizeFull ≤ 1200 * (π.binarySizeLines + 1) ^ 3`.
   - **`alekseev21_cor2_thm21_resLinB_bvp_exp_lb` & `alekseev21_aght_resLin_bvp_exp_lb`:**
     Unconditional `2 ^ Ω(n)` binary bit-size lower bounds on `BVP_n` (`bvpLinEq n`) for BOTH
     `ResLinContractProof ℤ [bvpLinEq n]` and live `AGHTPositivstellensatzResLinCore.ResLinProof`
     (`2 ^ (n - 1) ≤ 1200 * (S + 1) ^ 3`, `2 ^ ((n - 1) / 3) ≤ 11 * (S + 1)`).

4. **Self-Contained `O(ab)` DP Lemma 20 & Theorem 19 (`Sections 5–6`):**
   - **`alekseev21_lem20_sum_product_dp`:** 100%-self-contained `ΣΠΣ-PC_ℚ` (`allowSqrt = false`)
     derivation of `∏_{k=0}^{a+b} (A + B - k)` from `∏_{r=0}^a (A - r)` and `∏_{s=0}^b (B - s)`
     via an `(a + 1) × (b + 1)` dynamic-programming grid using the exact relation
     `z_{i+j} - x_i - y_j = (z_{i+j} - (A + B - (i + j))) - (x_i - (A - i)) - (y_j - (B - j))`
     with `≤ 3`-monomial `±1`-coefficient intermediate polynomials.
   - **`alekseev21_thm19_sigmaPiSigmaPC_p_simulates_resLinU`:** Polynomial simulation of unary
     `Res-Lin_U` in square-root-free `ΣΠΣ-PC_ℚ` (`SigmaPiSigmaRefutation ℚ`) using shifted positive
     coordinate folding via Lemma 20 and monic factor peeling (`±1 / r_s`) to simulate `contract`
     without `.sqrt` or factorial coefficient blowup.

## References

- Yaroslav Alekseev (2021), *A Lower Bound for Polynomial Calculus with Extension Rule*,
  Proc. 36th CCC, LIPIcs Vol. 200, Art. 21, pp. 21:1–21:18,
  https://doi.org/10.4230/LIPIcs.CCC.2021.21 .
- Yaroslav Alekseev, Dima Grigoriev, Edward A. Hirsch, and Iddo Tzameret (2020), *Semialgebraic
  Proofs, IPS Lower Bounds, and the `τ`-Conjecture: Can a Natural Number Be Negative?*,
  *STOC 2020*, pp. 54–67, https://doi.org/10.1145/3357713.3384245 .
-/

set_option autoImplicit false

namespace PNP.Alekseev21ResLinSimulationCore

open scoped BigOperators
open PNP.Alekseev21ExtPCRadicalCore
open PNP.Alekseev21RationalToIntClearingLB
open PNP.AGHTPositivstellensatzResLinCore
  (LinEq ResLinClause ResLinStep ResLinProof boolSplitClause resLinEvalStep resLinStepValid
   resLinRun resLinStepsValid)
open PNP.ROABPAndEvalDimension (boolVec)

/-! ## Section 1: Contraction-Complete `Res(lin)` & Faithful Bit/Unary Sizes -/

/-- Extensionality for `LinEq F n`. -/
theorem linEq_ext {F : Type} {n : Nat} {e₁ e₂ : LinEq F n}
    (hc : ∀ i : Fin n, e₁.coeffs i = e₂.coeffs i) (hr : e₁.rhs = e₂.rhs) : e₁ = e₂ := by
  cases e₁; cases e₂; congr; exact funext hc

/-- Decidable Boolean equality test on `LinEq F n`. -/
def linEqEqb {F : Type} [DecidableEq F] {n : Nat} (e₁ e₂ : LinEq F n) : Bool :=
  (List.finRange n).all (fun i => decide (e₁.coeffs i = e₂.coeffs i)) && decide (e₁.rhs = e₂.rhs)

/-- `linEqEqb e₁ e₂ = true` iff `e₁ = e₂`. -/
theorem linEqEqb_eq_true_iff {F : Type} [DecidableEq F] {n : Nat} (e₁ e₂ : LinEq F n) :
    linEqEqb e₁ e₂ = true ↔ e₁ = e₂ := by
  unfold linEqEqb
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hc, hr⟩
    exact linEq_ext (fun i => of_decide_eq_true (hc i (List.mem_finRange i)))
      (of_decide_eq_true hr)
  · rintro rfl
    exact ⟨fun i _ => decide_eq_true rfl, decide_eq_true rfl⟩

/-- Derivation steps for contraction-complete `Res(lin_F)`, extending
`AGHTPositivstellensatzResLinCore.ResLinStep` with duplicate-equation contraction `contract`. -/
inductive ResLinContractStep (F : Type) (n : Nat) where
  -- Introduce an input linear equation axiom `axioms[j]` as a unit clause `[e]`.
  | axiomEq (j : Nat)
  -- Introduce Booleanity split clause `[x_i = 0, x_i = 1]`.
  | boolSplit (i : Fin n)
  -- Weaken clause `idx` by prepending an arbitrary linear equation `e`.
  | weaken (idx : Nat) (e : LinEq F n)
  -- Linear-combination merge of the head equations of clauses `idx₁` and `idx₂` with scalars `α, β`.
  | linMerge (idx₁ idx₂ : Nat) (α β : F)
  -- Drop a syntactically false head equation (`0 = c`, `c ≠ 0`) from clause `idx`.
  | dropContra (idx : Nat)
  -- Move the `k`-th equation of clause `idx` to the head position.
  | swapHead (idx k : Nat)
  -- Contract duplicate head equations `e :: e :: r` of clause `idx` into `e :: r`.
  | contract (idx : Nat)

/-- Evaluate one `ResLinContractStep` against `axioms` and accumulated clauses `acc`. -/
def resLinContractEvalStep {F : Type} [CommRing F] {n : Nat} (axioms : List (LinEq F n))
    (acc : List (ResLinClause F n)) : ResLinContractStep F n → ResLinClause F n
  | .axiomEq j => match axioms[j]? with | some e => [e] | none => []
  | .boolSplit i => boolSplitClause F i
  | .weaken idx e => e :: acc.getD idx []
  | .linMerge idx₁ idx₂ α β =>
      match acc.getD idx₁ [], acc.getD idx₂ [] with
      | e₁ :: r₁, e₂ :: r₂ => LinEq.comb α β e₁ e₂ :: (r₁ ++ r₂)
      | _, _ => []
  | .dropContra idx => match acc.getD idx [] with | _ :: r => r | [] => []
  | .swapHead idx k =>
      let c := acc.getD idx []
      match c[k]? with | some e => e :: c.eraseIdx k | none => c
  | .contract idx => match acc.getD idx [] with | e :: _ :: r => e :: r | c => c

/-- Validity check for one `ResLinContractStep`. -/
def resLinContractStepValid {F : Type} [CommRing F] [DecidableEq F] {n : Nat}
    (axioms : List (LinEq F n)) (acc : List (ResLinClause F n)) : ResLinContractStep F n → Bool
  | .axiomEq j => decide (j < axioms.length)
  | .boolSplit _ => true
  | .weaken idx _ => decide (idx < acc.length)
  | .linMerge idx₁ idx₂ _ _ =>
      decide (idx₁ < acc.length) && decide (idx₂ < acc.length) &&
      !(acc.getD idx₁ []).isEmpty && !(acc.getD idx₂ []).isEmpty
  | .dropContra idx =>
      decide (idx < acc.length) &&
      match acc.getD idx [] with | e :: _ => e.isFalse | [] => false
  | .swapHead idx k => decide (idx < acc.length) && decide (k < (acc.getD idx []).length)
  | .contract idx =>
      decide (idx < acc.length) &&
      match acc.getD idx [] with | e₁ :: e₂ :: _ => linEqEqb e₁ e₂ | _ => false

/-- Execute a list of `ResLinContractStep`s, accumulating all derived clauses. -/
def resLinContractRun {F : Type} [CommRing F] {n : Nat} (axioms : List (LinEq F n)) :
    List (ResLinClause F n) → List (ResLinContractStep F n) → List (ResLinClause F n)
  | acc, [] => acc
  | acc, s :: ss => resLinContractRun axioms (acc ++ [resLinContractEvalStep axioms acc s]) ss

/-- Sequential validity check for a list of `ResLinContractStep`s. -/
def resLinContractStepsValid {F : Type} [CommRing F] [DecidableEq F] {n : Nat}
    (axioms : List (LinEq F n)) : List (ResLinClause F n) → List (ResLinContractStep F n) → Bool
  | _, [] => true
  | acc, s :: ss =>
      resLinContractStepValid axioms acc s &&
      resLinContractStepsValid axioms (acc ++ [resLinContractEvalStep axioms acc s]) ss

/-- **Contraction-Complete `Res(lin_F)` Refutation (`ResLinContractProof F axioms`):**
Derives the empty clause `[]` from linear equations `axioms` over `{0, 1}^n`. -/
structure ResLinContractProof (F : Type) [CommRing F] [DecidableEq F] {n : Nat}
    (axioms : List (LinEq F n)) where
  -- Sequence of derivation steps.
  steps : List (ResLinContractStep F n)
  -- Sequential validity witness.
  valid : resLinContractStepsValid axioms [] steps = true
  -- Final derived clause is empty.
  last_empty : (resLinContractRun axioms [] steps).getLast? = some []

/-- Derived clause lines of a `ResLinContractProof`. -/
def ResLinContractProof.lines {F : Type} [CommRing F] [DecidableEq F] {n : Nat}
    {axioms : List (LinEq F n)} (π : ResLinContractProof F axioms) :
    List (ResLinClause F n) :=
  resLinContractRun axioms [] π.steps

private theorem resLinContractRun_length {F : Type} [CommRing F] {n : Nat}
    (axioms : List (LinEq F n)) (acc : List (ResLinClause F n))
    (steps : List (ResLinContractStep F n)) :
    (resLinContractRun axioms acc steps).length = acc.length + steps.length := by
  induction steps generalizing acc with
  | nil => simp [resLinContractRun]
  | cons s ss ih =>
      simp only [resLinContractRun, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem mem_resLinContractRun_of_mem_acc {F : Type} [CommRing F] {n : Nat}
    (axioms : List (LinEq F n)) (steps : List (ResLinContractStep F n))
    (acc : List (ResLinClause F n)) (C : ResLinClause F n) (hC : C ∈ acc) :
    C ∈ resLinContractRun axioms acc steps := by
  induction steps generalizing acc with
  | nil => exact hC
  | cons s ss ih => exact ih _ (List.mem_append_left _ hC)

private theorem mem_eraseIdx_of_ne {α : Type} :
    ∀ (l : List α) (k j : Nat) (_hk : k < l.length) (hj : j < l.length),
      j ≠ k → l[j]'hj ∈ l.eraseIdx k
  | [], _, _, hk, _, _ => nomatch hk
  | _ :: _, 0, 0, _, _, hne => absurd rfl hne
  | _ :: tl, 0, j' + 1, _, hj, _ => by
      simp only [List.eraseIdx_cons_zero, List.getElem_cons_succ]
      exact List.getElem_mem (by simp at hj; omega)
  | _ :: _, _ + 1, 0, _, _, _ => List.mem_cons_self
  | hd :: tl, k' + 1, j' + 1, hk, hj, hne =>
      List.mem_cons_of_mem hd (mem_eraseIdx_of_ne tl k' j' (by simp at hk; omega)
        (by simp at hj; omega) (by omega))

private theorem resLinContractEvalStep_sound {F : Type} [CommRing F] [DecidableEq F] {n : Nat}
    {axioms : List (LinEq F n)} {acc : List (ResLinClause F n)} {s : ResLinContractStep F n}
    (hs : resLinContractStepValid axioms acc s = true) (a : Fin n → Bool)
    (hax : ∀ e ∈ axioms, e.Satisfies (boolVec a))
    (hacc : ∀ C ∈ acc, C.Satisfies (boolVec a)) :
    (resLinContractEvalStep axioms acc s).Satisfies (boolVec a) := by
  have hget : ∀ idx < acc.length, (acc.getD idx []).Satisfies (boolVec a) := by
    intro idx hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    exact hacc _ (List.getElem_mem hidx)
  cases s with
  | axiomEq j =>
      have hj : j < axioms.length := of_decide_eq_true hs
      dsimp only [resLinContractEvalStep]; rw [List.getElem?_eq_getElem hj]
      exact ⟨axioms[j], List.mem_cons_self, hax _ (List.getElem_mem hj)⟩
  | boolSplit i =>
      dsimp only [resLinContractEvalStep, boolSplitClause, ResLinClause.Satisfies]
      have hsum : (∑ j : Fin n, (if j = i then (1 : F) else 0) * boolVec a j) =
          if a i then 1 else 0 := by
        rw [Finset.sum_eq_single i]
        · simp [boolVec]
        · intro j _ hji; simp [hji]
        · intro hn; exact absurd (Finset.mem_univ i) hn
      cases hai : a i
      · refine ⟨⟨fun j => if j = i then 1 else 0, 0⟩, List.mem_cons_self, ?_⟩
        dsimp only [LinEq.Satisfies, LinEq.eval]; rw [hsum, hai]; simp
      · refine ⟨⟨fun j => if j = i then 1 else 0, 1⟩,
          List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        dsimp only [LinEq.Satisfies, LinEq.eval]; rw [hsum, hai]; simp
  | weaken idx e =>
      obtain ⟨e', he', hsat⟩ := hget idx (of_decide_eq_true hs)
      exact ⟨e', List.mem_cons_of_mem e he', hsat⟩
  | linMerge idx₁ idx₂ α β =>
      simp only [resLinContractStepValid, Bool.and_eq_true, Bool.not_eq_true'] at hs
      have h1 : idx₁ < acc.length := of_decide_eq_true hs.1.1.1
      have h2 : idx₂ < acc.length := of_decide_eq_true hs.1.1.2
      cases hc1 : acc.getD idx₁ [] with
      | nil => rw [hc1] at hs; simp at hs
      | cons e₁ r₁ =>
          cases hc2 : acc.getD idx₂ [] with
          | nil => rw [hc2] at hs; simp at hs
          | cons e₂ r₂ =>
              have hs1 := hget idx₁ h1; rw [hc1] at hs1
              have hs2 := hget idx₂ h2; rw [hc2] at hs2
              dsimp only [resLinContractEvalStep]; rw [hc1, hc2]
              obtain ⟨x₁, hx1, hsat1⟩ := hs1; obtain ⟨x₂, hx2, hsat2⟩ := hs2
              rcases List.mem_cons.mp hx1 with rfl | hx1'
              · rcases List.mem_cons.mp hx2 with rfl | hx2'
                · refine ⟨LinEq.comb α β x₁ x₂, List.mem_cons_self, ?_⟩
                  dsimp only [LinEq.Satisfies] at hsat1 hsat2 ⊢
                  rw [LinEq.eval_comb, hsat1, hsat2]; ring
                · exact ⟨x₂, List.mem_cons_of_mem _ (List.mem_append_right _ hx2'), hsat2⟩
              · exact ⟨x₁, List.mem_cons_of_mem _ (List.mem_append_left _ hx1'), hsat1⟩
  | dropContra idx =>
      simp only [resLinContractStepValid, Bool.and_eq_true] at hs
      have hidx : idx < acc.length := of_decide_eq_true hs.1
      cases hc : acc.getD idx [] with
      | nil => rw [hc] at hs; simp at hs
      | cons e r =>
          rw [hc] at hs
          have hnsat := LinEq.not_satisfies_of_isFalse hs.2 (boolVec a)
          have hsat := hget idx hidx; rw [hc] at hsat
          obtain ⟨x, hx, hxsat⟩ := hsat
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd hxsat hnsat
          · dsimp only [resLinContractEvalStep]; rw [hc]; exact ⟨x, hx', hxsat⟩
  | swapHead idx k =>
      simp only [resLinContractStepValid, Bool.and_eq_true] at hs
      have hidx : idx < acc.length := of_decide_eq_true hs.1
      let c := acc.getD idx []
      have hk : k < c.length := of_decide_eq_true hs.2
      have hsat : c.Satisfies (boolVec a) := hget idx hidx
      dsimp only [resLinContractEvalStep]
      change ResLinClause.Satisfies (match c[k]? with | some e => e :: c.eraseIdx k | none => c) (boolVec a)
      rw [List.getElem?_eq_getElem hk]
      obtain ⟨x, hx, hxsat⟩ := hsat
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      by_cases hjk : j = k
      · subst hjk; exact ⟨c[j], List.mem_cons_self, hxsat⟩
      · exact ⟨c[j], List.mem_cons_of_mem _ (mem_eraseIdx_of_ne c k j hk hj hjk), hxsat⟩
  | contract idx =>
      simp only [resLinContractStepValid, Bool.and_eq_true] at hs
      have hidx : idx < acc.length := of_decide_eq_true hs.1
      cases hc : acc.getD idx [] with
      | nil => rw [hc] at hs; simp at hs
      | cons e₁ tl =>
          cases tl with
          | nil => rw [hc] at hs; simp at hs
          | cons e₂ r =>
              rw [hc] at hs
              have heq : e₁ = e₂ := (linEqEqb_eq_true_iff e₁ e₂).mp hs.2
              subst heq
              have hsat := hget idx hidx; rw [hc] at hsat
              dsimp only [resLinContractEvalStep]; rw [hc]
              obtain ⟨x, hx, hxsat⟩ := hsat
              rcases List.mem_cons.mp hx with rfl | hx1
              · exact ⟨x, List.mem_cons_self, hxsat⟩
              · rcases List.mem_cons.mp hx1 with rfl | hx2
                · exact ⟨x, List.mem_cons_self, hxsat⟩
                · exact ⟨x, List.mem_cons_of_mem _ hx2, hxsat⟩

/-- **Unconditional Soundness of `ResLinContractProof` (`resLinContract_sound`):**
No Boolean assignment `a : Fin n → Bool` satisfies every axiom of a `ResLinContractProof`. -/
theorem resLinContract_sound {F : Type} [CommRing F] [DecidableEq F] {n : Nat}
    {axioms : List (LinEq F n)} (π : ResLinContractProof F axioms) :
    ¬ ∃ a : Fin n → Bool, ∀ e ∈ axioms, e.Satisfies (boolVec a) := by
  rintro ⟨a, hax⟩
  have hrun : ∀ (steps : List (ResLinContractStep F n)) (acc : List (ResLinClause F n)),
      resLinContractStepsValid axioms acc steps = true →
      (∀ C ∈ acc, C.Satisfies (boolVec a)) →
      ∀ C ∈ resLinContractRun axioms acc steps, C.Satisfies (boolVec a) := by
    intro steps
    induction steps with
    | nil => intro acc _ hacc; exact hacc
    | cons s ss ih =>
        intro acc hval hacc
        simp only [resLinContractStepsValid, Bool.and_eq_true] at hval
        apply ih _ hval.2
        intro C hC
        rcases List.mem_append.mp hC with h1 | h2
        · exact hacc C h1
        · obtain rfl := List.mem_singleton.mp h2
          exact resLinContractEvalStep_sound hval.1 a hax hacc
  have hall := hrun π.steps [] π.valid (fun _ h => nomatch h)
  obtain ⟨e, he, _⟩ := hall [] (List.mem_of_getLast? π.last_empty)
  exact nomatch he

/-- Lossless embedding of `AGHTPositivstellensatzResLinCore.ResLinStep` into
`ResLinContractStep`. -/
def resLinStepToContract {F : Type} {n : Nat} : ResLinStep F n → ResLinContractStep F n
  | .axiomEq j => .axiomEq j
  | .boolSplit i => .boolSplit i
  | .weaken idx e => .weaken idx e
  | .linMerge idx₁ idx₂ α β => .linMerge idx₁ idx₂ α β
  | .dropContra idx => .dropContra idx
  | .swapHead idx k => .swapHead idx k

private theorem resLinStepToContract_eval_valid {F : Type} [CommRing F] [DecidableEq F] {n : Nat}
    (axioms : List (LinEq F n)) (steps : List (ResLinStep F n))
    (acc : List (ResLinClause F n)) :
    resLinContractRun axioms acc (steps.map resLinStepToContract) = resLinRun axioms acc steps ∧
    resLinContractStepsValid axioms acc (steps.map resLinStepToContract) =
      resLinStepsValid axioms acc steps := by
  induction steps generalizing acc with
  | nil => exact ⟨rfl, rfl⟩
  | cons s ss ih =>
      have hev : resLinContractEvalStep axioms acc (resLinStepToContract s) =
          resLinEvalStep axioms acc s := by cases s <;> rfl
      have hval : resLinContractStepValid axioms acc (resLinStepToContract s) =
          resLinStepValid axioms acc s := by cases s <;> rfl
      simp only [List.map_cons, resLinContractRun, resLinRun, resLinContractStepsValid,
        resLinStepsValid, hev, hval]
      exact ⟨(ih _).1, by rw [(ih _).2]⟩

/-- Lossless embedding of every live `AGHTPositivstellensatzResLinCore.ResLinProof F axioms`
into `ResLinContractProof F axioms`, preserving every derived clause line verbatim. -/
def resLinProofToContract {F : Type} [CommRing F] [DecidableEq F] {n : Nat}
    {axioms : List (LinEq F n)} (π : ResLinProof F axioms) : ResLinContractProof F axioms where
  steps := π.steps.map resLinStepToContract
  valid := by rw [(resLinStepToContract_eval_valid axioms π.steps []).2]; exact π.valid
  last_empty := by rw [(resLinStepToContract_eval_valid axioms π.steps []).1]; exact π.last_empty

/-- `resLinProofToContract` preserves step count and derived clause lines verbatim. -/
theorem resLinProofToContract_spec {F : Type} [CommRing F] [DecidableEq F] {n : Nat}
    {axioms : List (LinEq F n)} (π : ResLinProof F axioms) :
    (resLinProofToContract π).steps.length = π.steps.length ∧
    (resLinProofToContract π).lines = resLinRun axioms [] π.steps :=
  ⟨List.length_map _, (resLinStepToContract_eval_valid axioms π.steps []).1⟩

/-- Binary bit-size of an integer linear equation `∑ a_i x_i = rhs`, explicitly charging BOTH
the constant term `rhs` (`a_0`) and every coefficient `a_i`. -/
def linEqBinarySize {n : Nat} (e : LinEq ℤ n) : Nat :=
  intBitSize e.rhs + ∑ i : Fin n, intBitSize (e.coeffs i)

/-- Total `ℓ₁` coefficient sum `M = |rhs| + ∑_{i < n} |a_i|` (explicitly including `|a_0|`). -/
def linEqAbsSum {n : Nat} (e : LinEq ℤ n) : Nat :=
  e.rhs.natAbs + ∑ i : Fin n, (e.coeffs i).natAbs

/-- Unary encoding size of an integer linear equation: `(|rhs| + 1) + ∑_{i < n} (|a_i| + 1)`. -/
def linEqUnarySize {n : Nat} (e : LinEq ℤ n) : Nat :=
  linEqAbsSum e + n + 1

/-- Every linear equation has `n + 1 ≤ linEqBinarySize e`. -/
theorem n_add_one_le_linEqBinarySize {n : Nat} (e : LinEq ℤ n) : n + 1 ≤ linEqBinarySize e := by
  unfold linEqBinarySize
  have h1 : 1 ≤ intBitSize e.rhs := intBitSize_pos e.rhs
  have h2 : n ≤ ∑ i : Fin n, intBitSize (e.coeffs i) := by
    calc n = ∑ _ : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, intBitSize (e.coeffs i) :=
        Finset.sum_le_sum fun i _ => intBitSize_pos (e.coeffs i)
  omega

/-- Every integer satisfies `intBitSize z ≤ z.natAbs + 1`. -/
theorem intBitSize_le_natAbs_add_one (z : ℤ) : intBitSize z ≤ z.natAbs + 1 := by
  unfold intBitSize
  have hlt : z.natAbs < 2 ^ (z.natAbs + 1) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  exact natBitLen_le_of_lt_two_pow (by omega) hlt

/-- Binary equation size is always bounded by unary equation size. -/
theorem linEqBinarySize_le_linEqUnarySize {n : Nat} (e : LinEq ℤ n) :
    linEqBinarySize e ≤ linEqUnarySize e := by
  unfold linEqBinarySize linEqUnarySize linEqAbsSum
  have h1 : intBitSize e.rhs ≤ e.rhs.natAbs + 1 := intBitSize_le_natAbs_add_one e.rhs
  have h2 : ∑ i : Fin n, intBitSize (e.coeffs i) ≤ (∑ i : Fin n, (e.coeffs i).natAbs) + n := by
    calc ∑ i : Fin n, intBitSize (e.coeffs i)
        ≤ ∑ i : Fin n, ((e.coeffs i).natAbs + 1) :=
          Finset.sum_le_sum fun i _ => intBitSize_le_natAbs_add_one (e.coeffs i)
      _ = (∑ i : Fin n, (e.coeffs i).natAbs) + n := by rw [Finset.sum_add_distrib]; simp
  omega

/-- Evaluating `e` at any Boolean point obeys `|e.eval (boolVec a)| ≤ linEqAbsSum e`. -/
theorem linEq_eval_boolVec_natAbs_le {n : Nat} (e : LinEq ℤ n) (a : Fin n → Bool) :
    (e.eval (boolVec a)).natAbs ≤ linEqAbsSum e := by
  unfold LinEq.eval linEqAbsSum
  have hsum : (∑ i : Fin n, e.coeffs i * boolVec a i).natAbs ≤
      ∑ i : Fin n, (e.coeffs i).natAbs := by
    have haux : ∀ (s : Finset (Fin n)),
        (∑ i ∈ s, e.coeffs i * boolVec a i).natAbs ≤ ∑ i ∈ s, (e.coeffs i).natAbs := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          have hterm : (e.coeffs i * boolVec a i).natAbs ≤ (e.coeffs i).natAbs := by
            cases hai : a i <;> simp [boolVec, hai]
          exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add hterm ih)
    exact haux Finset.univ
  have hsub := Int.natAbs_sub_le (∑ i : Fin n, e.coeffs i * boolVec a i) e.rhs
  omega

/-- Binary bit-size of a `Res(lin)` clause (`1 + ∑_{e ∈ C} linEqBinarySize e`). -/
def clauseBinarySize {n : Nat} (C : ResLinClause ℤ n) : Nat :=
  1 + (C.map linEqBinarySize).sum

/-- Unary bit-size of a `Res(lin)` clause (`1 + ∑_{e ∈ C} linEqUnarySize e`). -/
def clauseUnarySize {n : Nat} (C : ResLinClause ℤ n) : Nat :=
  1 + (C.map linEqUnarySize).sum

/-- Binary scalar bit-size charged to a `ResLinContractStep` (`linMerge` scalars `α, β`). -/
def resLinStepBinaryScalarSize {n : Nat} : ResLinContractStep ℤ n → Nat
  | .linMerge _ _ α β => intBitSize α + intBitSize β
  | _ => 0

/-- Unary scalar size charged to a `ResLinContractStep` (`linMerge` scalars `|α| + |β| + 2`). -/
def resLinStepUnaryScalarSize {n : Nat} : ResLinContractStep ℤ n → Nat
  | .linMerge _ _ α β => α.natAbs + β.natAbs + 2
  | _ => 0

/-- Line-only binary bit-size of a `ResLinContractProof ℤ` (uncharged `linMerge` scalars). -/
def ResLinContractProof.binarySizeLines {n : Nat} {axioms : List (LinEq ℤ n)}
    (π : ResLinContractProof ℤ axioms) : Nat :=
  (π.lines.map clauseBinarySize).sum

/-- Full binary bit-size of a `ResLinContractProof ℤ` (charging clauses and `linMerge` scalars). -/
def ResLinContractProof.binarySizeFull {n : Nat} {axioms : List (LinEq ℤ n)}
    (π : ResLinContractProof ℤ axioms) : Nat :=
  π.binarySizeLines + (π.steps.map resLinStepBinaryScalarSize).sum

/-- Line-only unary size of a `ResLinContractProof ℤ` (uncharged `linMerge` scalars). -/
def ResLinContractProof.unarySizeLines {n : Nat} {axioms : List (LinEq ℤ n)}
    (π : ResLinContractProof ℤ axioms) : Nat :=
  (π.lines.map clauseUnarySize).sum

/-- Full unary size of a `ResLinContractProof ℤ` (charging clauses and `linMerge` scalars). -/
def ResLinContractProof.unarySizeFull {n : Nat} {axioms : List (LinEq ℤ n)}
    (π : ResLinContractProof ℤ axioms) : Nat :=
  π.unarySizeLines + (π.steps.map resLinStepUnaryScalarSize).sum

/-- Binary line-only size is always `≤` unary line-only size, and line-only `≤` full size. -/
theorem resLinContract_size_monotone {n : Nat} {axioms : List (LinEq ℤ n)}
    (π : ResLinContractProof ℤ axioms) :
    π.binarySizeLines ≤ π.binarySizeFull ∧
    π.unarySizeLines ≤ π.unarySizeFull ∧
    π.binarySizeLines ≤ π.unarySizeLines := by
  refine ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, ?_⟩
  unfold ResLinContractProof.binarySizeLines ResLinContractProof.unarySizeLines
  have haux : ∀ l : List (ResLinClause ℤ n),
      (l.map clauseBinarySize).sum ≤ (l.map clauseUnarySize).sum := by
    intro l; induction l with
    | nil => simp
    | cons C Cs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hC : clauseBinarySize C ≤ clauseUnarySize C := by
          unfold clauseBinarySize clauseUnarySize
          have hm : ∀ es : List (LinEq ℤ n),
              (es.map linEqBinarySize).sum ≤ (es.map linEqUnarySize).sum := by
            intro es; induction es with
            | nil => simp
            | cons e rest ihe =>
                simp only [List.map_cons, List.sum_cons]
                exact Nat.add_le_add (linEqBinarySize_le_linEqUnarySize e) ihe
          exact Nat.add_le_add_left (hm C) 1
        exact Nat.add_le_add hC ih
  exact haux π.lines

/-- Binary Value Principle encoded as a `Res(lin)` linear equation `∑_{i < n} 2^i x_i = -1`. -/
def bvpLinEq (n : Nat) : LinEq ℤ n where
  coeffs := fun i => (2 : ℤ) ^ i.val
  rhs := -1

/-- Polynomial encoding `(∑_{i < n} e.coeffs i * X_i) - e.rhs` of an integer linear equation. -/
noncomputable def linEqToPoly (R : Type) [CommRing R] {n : Nat} (e : LinEq ℤ n) :
    MvPolynomial (Fin n) R :=
  (∑ i : Fin n, MvPolynomial.C (e.coeffs i : R) * MvPolynomial.X i) - MvPolynomial.C (e.rhs : R)

/-- `linEqToPoly ℚ (bvpLinEq n)` equals `bvpPoly ℚ n` identically. -/
theorem linEqToPoly_bvpLinEq (n : Nat) : linEqToPoly ℚ (bvpLinEq n) = bvpPoly ℚ n := by
  unfold linEqToPoly bvpLinEq bvpPoly
  simp only [Int.cast_pow, Int.cast_ofNat, Int.cast_neg, Int.cast_one, map_neg, map_one,
    sub_neg_eq_add]
  ring

/-- `linEqToPoly` respects `LinEq.comb` identically. -/
theorem linEqToPoly_comb (R : Type) [CommRing R] {n : Nat} (α β : ℤ) (e₁ e₂ : LinEq ℤ n) :
    linEqToPoly R (LinEq.comb α β e₁ e₂) =
      MvPolynomial.C (α : R) * linEqToPoly R e₁ + MvPolynomial.C (β : R) * linEqToPoly R e₂ := by
  unfold linEqToPoly LinEq.comb
  have hsum : (∑ i : Fin n, MvPolynomial.C (((α * e₁.coeffs i + β * e₂.coeffs i : ℤ) : R)) *
        MvPolynomial.X i) =
      MvPolynomial.C (α : R) * (∑ i : Fin n, MvPolynomial.C (e₁.coeffs i : R) * MvPolynomial.X i) +
      MvPolynomial.C (β : R) * (∑ i : Fin n, MvPolynomial.C (e₂.coeffs i : R) * MvPolynomial.X i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    simp only [Int.cast_add, Int.cast_mul, map_add, map_mul]; ring
  rw [hsum]; simp only [Int.cast_add, Int.cast_mul, map_add, map_mul]; ring

/-- `linEqToPoly ℚ e` has total degree `≤ 1`. -/
theorem totalDegree_linEqToPoly_le_one {n : Nat} (e : LinEq ℤ n) :
    (linEqToPoly ℚ e).totalDegree ≤ 1 := by
  unfold linEqToPoly
  rw [sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (MvPolynomial.totalDegree_finsetSum Finset.univ _) ?_
    rw [Finset.sup_le_iff]; intro i _
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
  · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]; omega

/-- Sparse rational bit-size of `linEqToPoly ℚ e` is at most `2 * linEqBinarySize e`. -/
theorem ratPolyBitSize_linEqToPoly_le {n : Nat} (e : LinEq ℤ n) :
    ratPolyBitSize (linEqToPoly ℚ e) ≤ 2 * linEqBinarySize e := by
  classical
  have hcoeff0 : (linEqToPoly ℚ e).coeff 0 = -(e.rhs : ℚ) := by
    unfold linEqToPoly
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, MvPolynomial.coeff_C]
    simp only [↓reduceIte]
    have h0 : ∑ i : Fin n, (MvPolynomial.C (e.coeffs i : ℚ) * MvPolynomial.X i).coeff 0 = 0 := by
      apply Finset.sum_eq_zero; intro i _
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      have hne : Finsupp.single i 1 ≠ (0 : Fin n →₀ Nat) := Finsupp.single_ne_zero.mpr one_ne_zero
      simp [hne]
    rw [h0, zero_sub]
  have hcoeffX : ∀ j : Fin n,
      (linEqToPoly ℚ e).coeff (Finsupp.single j 1) = (e.coeffs j : ℚ) := by
    intro j; unfold linEqToPoly
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, MvPolynomial.coeff_C]
    have hne0 : (0 : Fin n →₀ Nat) ≠ Finsupp.single j 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp only [hne0, ↓reduceIte, sub_zero]
    rw [Finset.sum_eq_single j]
    · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]; simp
    · intro i _ hij
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      have hne : Finsupp.single i 1 ≠ Finsupp.single j 1 := fun h =>
        hij ((Finsupp.single_left_inj one_ne_zero).mp h)
      simp [hne]
    · intro hn; exact absurd (Finset.mem_univ j) hn
  let Sset : Finset (Fin n →₀ Nat) :=
    insert 0 (Finset.univ.image fun i : Fin n => Finsupp.single i 1)
  have hsub : (linEqToPoly ℚ e).support ⊆ Sset := by
    intro μ hμ
    have hne : (linEqToPoly ℚ e).coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
    by_cases h0 : μ = 0
    · subst h0; exact Finset.mem_insert_self 0 _
    · apply Finset.mem_insert_of_mem
      unfold linEqToPoly at hne
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, MvPolynomial.coeff_C] at hne
      have hne0 : (0 : Fin n →₀ Nat) ≠ μ := Ne.symm h0
      simp only [hne0, ↓reduceIte, sub_zero] at hne
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hi
      by_cases heq : Finsupp.single i 1 = μ
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩
      · simp [heq] at hi
  have h0not : (0 : Fin n →₀ Nat) ∉ Finset.univ.image (fun i : Fin n => Finsupp.single i 1) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i h => Finsupp.single_ne_zero.mpr one_ne_zero h
  unfold ratPolyBitSize linEqBinarySize
  calc
    ∑ μ ∈ (linEqToPoly ℚ e).support, ratBitSize ((linEqToPoly ℚ e).coeff μ)
      ≤ ∑ μ ∈ Sset, ratBitSize ((linEqToPoly ℚ e).coeff μ) := Finset.sum_le_sum_of_subset hsub
    _ = ratBitSize ((linEqToPoly ℚ e).coeff 0) +
        ∑ μ ∈ Finset.univ.image (fun i : Fin n => Finsupp.single i 1),
          ratBitSize ((linEqToPoly ℚ e).coeff μ) := Finset.sum_insert h0not
    _ = ratBitSize (-(e.rhs : ℚ)) + ∑ i : Fin n, ratBitSize (e.coeffs i : ℚ) := by
        rw [hcoeff0, Finset.sum_image (fun a _ b _ h => (Finsupp.single_left_inj one_ne_zero).mp h)]
        congr 1; apply Finset.sum_congr rfl; intro i _; rw [hcoeffX i]
    _ = (intBitSize e.rhs + 1) + ∑ i : Fin n, (intBitSize (e.coeffs i) + 1) := by
        simp [ratBitSize_neg, ratBitSize_intCast]
    _ ≤ 2 * intBitSize e.rhs + ∑ i : Fin n, 2 * intBitSize (e.coeffs i) := by
        apply Nat.add_le_add
        · have := intBitSize_pos e.rhs; omega
        · apply Finset.sum_le_sum; intro i _; have := intBitSize_pos (e.coeffs i); omega
    _ = 2 * (intBitSize e.rhs + ∑ i : Fin n, intBitSize (e.coeffs i)) := by
        rw [← Finset.mul_sum]; ring

/-- Polynomial axioms corresponding to `axioms : List (LinEq ℤ n)` plus all `n` Boolean axioms. -/
noncomputable def resLinAxiomsToExtPC {n : Nat} (axioms : List (LinEq ℤ n)) :
    List (MvPolynomial (Fin n) ℚ) :=
  axioms.map (linEqToPoly ℚ) ++ (List.finRange n).map (boolAxiomPoly ℚ)

/-- On `[bvpLinEq n]`, `resLinAxiomsToExtPC [bvpLinEq n]` equals `bvpAxioms ℚ n` identically. -/
theorem resLinAxiomsToExtPC_bvp (n : Nat) :
    resLinAxiomsToExtPC [bvpLinEq n] = bvpAxioms ℚ n := by
  unfold resLinAxiomsToExtPC bvpAxioms
  simp only [List.map_cons, List.map_nil, List.singleton_append, linEqToPoly_bvpLinEq]

/-! ## Section 2: Composable `Ext-PC_ℚ` Trace Builder (`PCTrace`) & Size Additivity -/

/-- Negation preserves `ratPolyBitSize`. -/
theorem ratPolyBitSize_neg {σ : Type} (p : MvPolynomial σ ℚ) :
    ratPolyBitSize (-p) = ratPolyBitSize p := by
  unfold ratPolyBitSize
  have hsupp : (-p).support = p.support := by ext m; simp [MvPolynomial.mem_support_iff]
  rw [hsupp]; apply Finset.sum_congr rfl; intro m _; rw [MvPolynomial.coeff_neg, ratBitSize_neg]

/-- Subtraction bound `ratPolyBitSize (p - q) ≤ 3 * (ratPolyBitSize p + ratPolyBitSize q)`. -/
theorem ratPolyBitSize_sub_le {σ : Type} (p q : MvPolynomial σ ℚ) :
    ratPolyBitSize (p - q) ≤ 3 * (ratPolyBitSize p + ratPolyBitSize q) := by
  rw [sub_eq_add_neg]; simpa [ratPolyBitSize_neg] using ratPolyBitSize_add_le p (-q)

/-- Multiplying by a list of variables preserves `ratPolyBitSize` identically. -/
theorem ratPolyBitSize_prodX_mul {σ : Type} (vs : List σ) (p : MvPolynomial σ ℚ) :
    ratPolyBitSize ((vs.map MvPolynomial.X).prod * p) = ratPolyBitSize p := by
  induction vs with
  | nil => simp
  | cons v rest ih => simp only [List.map_cons, List.prod_cons, mul_assoc]; rw [ratPolyBitSize_X_mul, ih]

/-- Constant `1` has `ratPolyBitSize 1 = 2`. -/
@[simp] theorem ratPolyBitSize_one {σ : Type} :
    ratPolyBitSize (1 : MvPolynomial σ ℚ) = 2 := by
  rw [← map_one MvPolynomial.C, ratPolyBitSize_C_of_ne_zero one_ne_zero, ratBitSize_one]

/-- Every product of variables `(vs.map X).prod` has `ratPolyBitSize = 2`. -/
theorem ratPolyBitSize_prodX {σ : Type} (vs : List σ) :
    ratPolyBitSize ((vs.map MvPolynomial.X).prod : MvPolynomial σ ℚ) = 2 := by
  have h := ratPolyBitSize_prodX_mul vs (1 : MvPolynomial σ ℚ)
  simpa using h

/-- `ratPolyBitSize (C a * X v) ≤ ratBitSize a`. -/
theorem ratPolyBitSize_C_mul_X_le {σ : Type} (a : ℚ) (v : σ) :
    ratPolyBitSize (MvPolynomial.C a * MvPolynomial.X v : MvPolynomial σ ℚ) ≤ ratBitSize a := by
  rw [mul_comm, ratPolyBitSize_X_mul]; exact ratPolyBitSize_C_le a

/-- Bit-size contribution (lines + scalars) of appending `steps` to accumulator `acc`. -/
noncomputable def stepsRatSizeFull {n m : Nat} (axioms : List (MvPolynomial (Fin n) ℚ))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ)
    (acc : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)) (steps : List (ExtPCStep ℚ n m)) : Nat :=
  (((extPCRun axioms extDefs acc steps).drop acc.length).map ratPolyBitSize).sum +
    (steps.map ratStepScalarSize).sum

/-- `stepsRatSizeFull` at `acc = []` equals `ExtPCDeriv.ratSizeFull`. -/
theorem stepsRatSizeFull_nil_acc {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {target : MvPolynomial (Fin n) ℚ}
    (π : ExtPCDeriv ℚ allowSqrt axioms target) :
    stepsRatSizeFull axioms π.extDefs [] π.steps = π.ratSizeFull := by
  unfold stepsRatSizeFull ExtPCDeriv.ratSizeFull ExtPCDeriv.ratSizeLines ExtPCDeriv.lines; simp

/-- `stepsRatSizeFull` on `[]` is `0`. -/
@[simp] theorem stepsRatSizeFull_nil {n m : Nat} (axioms : List (MvPolynomial (Fin n) ℚ))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ)
    (acc : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)) :
    stepsRatSizeFull axioms extDefs acc [] = 0 := by
  unfold stepsRatSizeFull extPCRun; simp

private theorem extPCRun_eq_acc_append_drop {R : Type} [CommRing R] {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) R))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R)
    (acc : List (MvPolynomial (Fin n ⊕ Fin m) R)) (steps : List (ExtPCStep R n m)) :
    ∃ extra : List (MvPolynomial (Fin n ⊕ Fin m) R),
      extPCRun axioms extDefs acc steps = acc ++ extra := by
  induction steps generalizing acc with
  | nil => exact ⟨[], by simp [extPCRun]⟩
  | cons s ss ih =>
      obtain ⟨extra, heq⟩ := ih (acc ++ [extPCEvalStep axioms extDefs acc s])
      exact ⟨extPCEvalStep axioms extDefs acc s :: extra, by
        dsimp only [extPCRun]; rw [heq, List.append_assoc]; rfl⟩

/-- Exact additivity of `stepsRatSizeFull` across step concatenation `s₁ ++ s₂`. -/
theorem stepsRatSizeFull_append {n m : Nat} (axioms : List (MvPolynomial (Fin n) ℚ))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ)
    (acc : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)) (s₁ s₂ : List (ExtPCStep ℚ n m)) :
    stepsRatSizeFull axioms extDefs acc (s₁ ++ s₂) =
      stepsRatSizeFull axioms extDefs acc s₁ +
        stepsRatSizeFull axioms extDefs (extPCRun axioms extDefs acc s₁) s₂ := by
  unfold stepsRatSizeFull
  rw [extPCRun_append, List.map_append, List.sum_append]
  obtain ⟨e₁, he₁⟩ := extPCRun_eq_acc_append_drop axioms extDefs acc s₁
  obtain ⟨e₂, he₂⟩ := extPCRun_eq_acc_append_drop axioms extDefs (extPCRun axioms extDefs acc s₁) s₂
  have hdrop : (extPCRun axioms extDefs (extPCRun axioms extDefs acc s₁) s₂).drop acc.length =
      e₁ ++ e₂ := by rw [he₂, he₁, List.append_assoc, List.drop_left]
  have hdrop1 : (extPCRun axioms extDefs acc s₁).drop acc.length = e₁ := by
    rw [he₁, List.drop_left]
  have hdrop2 : (extPCRun axioms extDefs (extPCRun axioms extDefs acc s₁) s₂).drop
      (extPCRun axioms extDefs acc s₁).length = e₂ := by rw [he₂, List.drop_left]
  rw [hdrop, hdrop1, hdrop2, List.map_append, List.sum_append]; omega

/-- Exact `stepsRatSizeFull` of a single step `[s]`. -/
theorem stepsRatSizeFull_singleton {n m : Nat} (axioms : List (MvPolynomial (Fin n) ℚ))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ)
    (acc : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)) (s : ExtPCStep ℚ n m) :
    stepsRatSizeFull axioms extDefs acc [s] =
      ratPolyBitSize (extPCEvalStep axioms extDefs acc s) + ratStepScalarSize s := by
  unfold stepsRatSizeFull
  change (((acc ++ [extPCEvalStep axioms extDefs acc s]).drop acc.length).map ratPolyBitSize).sum +
    ([s].map ratStepScalarSize).sum = _
  rw [List.drop_left]; simp

private theorem getD_append_self {α : Type} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp [List.getD_eq_getElem?_getD]

/-- Emit a sequence of `.mulVar` steps multiplying line `curIdx` sequentially by every variable
in `vs`, returning the emitted step list and final line index. -/
def emitMulVars {n m : Nat} :
    Nat → Nat → List (Fin n ⊕ Fin m) → List (ExtPCStep ℚ n m) × Nat
  | _, curIdx, [] => ([], curIdx)
  | curLen, curIdx, v :: vs =>
      let rest := emitMulVars (curLen + 1) curLen vs
      (.mulVar v curIdx :: rest.1, rest.2)

/-- Complete specification of `emitMulVars`: length, validity, final index, exact product polynomial,
and exact `stepsRatSizeFull = vs.length * ratPolyBitSize (acc.getD curIdx 0)`. -/
theorem emitMulVars_spec {allowSqrt : Bool} {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) ℚ))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ) :
    ∀ (vs : List (Fin n ⊕ Fin m)) (acc : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)) (curIdx : Nat),
      curIdx < acc.length →
      let res := emitMulVars acc.length curIdx vs
      res.1.length = vs.length ∧
      extPCStepsValid allowSqrt axioms extDefs acc res.1 ∧
      res.2 < (extPCRun axioms extDefs acc res.1).length ∧
      (extPCRun axioms extDefs acc res.1).getD res.2 0 =
        (vs.map MvPolynomial.X).prod * acc.getD curIdx 0 ∧
      stepsRatSizeFull axioms extDefs acc res.1 =
        vs.length * ratPolyBitSize (acc.getD curIdx 0) := by
  intro vs
  induction vs with
  | nil => intro acc curIdx hcur; simp [emitMulVars, extPCStepsValid, extPCRun, hcur]
  | cons v rest ih =>
      intro acc curIdx hcur
      dsimp only [emitMulVars]
      let acc1 := acc ++ [MvPolynomial.X v * acc.getD curIdx 0]
      have hlen1 : acc1.length = acc.length + 1 := by simp [acc1]
      have hih := ih acc1 acc.length (by omega)
      rw [hlen1] at hih
      have hget1 : acc1.getD acc.length 0 = MvPolynomial.X v * acc.getD curIdx 0 :=
        getD_append_self acc _ 0
      refine ⟨by simp [hih.1], ⟨hcur, hih.2.1⟩, hih.2.2.1, ?_, ?_⟩
      · change (extPCRun axioms extDefs acc1 (emitMulVars (acc.length + 1) acc.length rest).1).getD
            (emitMulVars (acc.length + 1) acc.length rest).2 0 = _
        rw [hih.2.2.2.1, hget1]; simp only [List.map_cons, List.prod_cons]; ring
      · have hsplit : ExtPCStep.mulVar v curIdx ::
            (emitMulVars (acc.length + 1) acc.length rest).1 =
            [ExtPCStep.mulVar v curIdx] ++
            (emitMulVars (acc.length + 1) acc.length rest).1 := rfl
        rw [hsplit, stepsRatSizeFull_append, stepsRatSizeFull_singleton]
        change ratPolyBitSize (MvPolynomial.X v * acc.getD curIdx 0) + 0 +
          stepsRatSizeFull axioms extDefs acc1 (emitMulVars (acc.length + 1) acc.length rest).1 = _
        rw [hih.2.2.2.2, hget1, ratPolyBitSize_X_mul, add_zero, List.length_cons]; ring

/-- Certified `Ext-PC_ℚ` step extension from a base accumulator `base`. -/
private structure PCTrace (allowSqrt : Bool) {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) ℚ))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ)
    (base : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)) where
  -- Emitted derivation steps.
  steps : List (ExtPCStep ℚ n m)
  -- Sequential validity from `base`.
  valid : extPCStepsValid allowSqrt axioms extDefs base steps

private noncomputable def PCTrace.acc {allowSqrt : Bool} {n m : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ}
    {base : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (t : PCTrace allowSqrt axioms extDefs base) : List (MvPolynomial (Fin n ⊕ Fin m) ℚ) :=
  extPCRun axioms extDefs base t.steps

private noncomputable def PCTrace.cost {allowSqrt : Bool} {n m : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ}
    {base : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (t : PCTrace allowSqrt axioms extDefs base) : Nat :=
  stepsRatSizeFull axioms extDefs base t.steps

private def PCTrace.empty (allowSqrt : Bool) {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) ℚ)) (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ)
    (base : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)) :
    PCTrace allowSqrt axioms extDefs base :=
  ⟨[], trivial⟩

private theorem PCTrace.empty_acc {allowSqrt : Bool} {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) ℚ)) (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ)
    (base : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)) :
    (PCTrace.empty allowSqrt axioms extDefs base).acc = base := rfl

private theorem PCTrace.empty_cost {allowSqrt : Bool} {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) ℚ)) (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ)
    (base : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)) :
    (PCTrace.empty allowSqrt axioms extDefs base).cost = 0 :=
  stepsRatSizeFull_nil axioms extDefs base

private def PCTrace.snoc {allowSqrt : Bool} {n m : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ}
    {base : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (t : PCTrace allowSqrt axioms extDefs base) (s : ExtPCStep ℚ n m)
    (hs : extPCStepValid allowSqrt axioms t.acc s) :
    PCTrace allowSqrt axioms extDefs base :=
  ⟨t.steps ++ [s], (extPCStepsValid_append axioms extDefs base t.steps [s]).mpr
    ⟨t.valid, ⟨hs, trivial⟩⟩⟩

private theorem PCTrace.snoc_spec {allowSqrt : Bool} {n m : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ}
    {base : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (t : PCTrace allowSqrt axioms extDefs base) (s : ExtPCStep ℚ n m)
    (hs : extPCStepValid allowSqrt axioms t.acc s)
    (t' : PCTrace allowSqrt axioms extDefs base := t.snoc s hs)
    (ht' : t' = t.snoc s hs := by rfl) :
    t'.acc.length = t.acc.length + 1 ∧
    t.acc.length < t'.acc.length ∧
    t'.acc.getD t.acc.length 0 = extPCEvalStep axioms extDefs t.acc s ∧
    (∀ {i : Nat}, i < t.acc.length → t'.acc.getD i 0 = t.acc.getD i 0) ∧
    t'.cost = t.cost + ratPolyBitSize (extPCEvalStep axioms extDefs t.acc s) + ratStepScalarSize s := by
  subst ht'
  have hacc : (t.snoc s hs).acc = t.acc ++ [extPCEvalStep axioms extDefs t.acc s] := by
    unfold PCTrace.acc PCTrace.snoc; rw [extPCRun_append]; rfl
  refine ⟨by rw [hacc]; simp, by rw [hacc]; simp, by rw [hacc]; exact getD_append_self _ _ 0,
    fun {i} hi => by rw [hacc]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi], ?_⟩
  unfold PCTrace.cost PCTrace.snoc PCTrace.acc
  rw [stepsRatSizeFull_append, stepsRatSizeFull_singleton, Nat.add_assoc]

private noncomputable def PCTrace.mulVars {allowSqrt : Bool} {n m : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ}
    {base : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (t : PCTrace allowSqrt axioms extDefs base) (idx : Nat) (hidx : idx < t.acc.length)
    (vs : List (Fin n ⊕ Fin m)) : PCTrace allowSqrt axioms extDefs base × Nat :=
  let res := emitMulVars t.acc.length idx vs
  (⟨t.steps ++ res.1, (extPCStepsValid_append axioms extDefs base t.steps res.1).mpr
    ⟨t.valid, (emitMulVars_spec (allowSqrt := allowSqrt) axioms extDefs vs t.acc idx hidx).2.1⟩⟩,
   res.2)

private theorem PCTrace.mulVars_spec {allowSqrt : Bool} {n m : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ}
    {base : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (t : PCTrace allowSqrt axioms extDefs base) (idx : Nat) (hidx : idx < t.acc.length)
    (vs : List (Fin n ⊕ Fin m))
    (t' : PCTrace allowSqrt axioms extDefs base := (t.mulVars idx hidx vs).1)
    (i' : Nat := (t.mulVars idx hidx vs).2)
    (ht' : t' = (t.mulVars idx hidx vs).1 := by rfl)
    (hi' : i' = (t.mulVars idx hidx vs).2 := by rfl) :
    t.acc.length ≤ t'.acc.length ∧
    i' < t'.acc.length ∧
    t'.acc.getD i' 0 = (vs.map MvPolynomial.X).prod * t.acc.getD idx 0 ∧
    (∀ {i : Nat}, i < t.acc.length → t'.acc.getD i 0 = t.acc.getD i 0) ∧
    t'.cost = t.cost + vs.length * ratPolyBitSize (t.acc.getD idx 0) := by
  subst ht'; subst hi'
  have hm := emitMulVars_spec (allowSqrt := allowSqrt) axioms extDefs vs t.acc idx hidx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [PCTrace.acc, PCTrace.mulVars, extPCRun_append, extPCRun_length]; omega
  · unfold PCTrace.acc PCTrace.mulVars; rw [extPCRun_append]; exact hm.2.2.1
  · unfold PCTrace.acc PCTrace.mulVars; rw [extPCRun_append]; exact hm.2.2.2.1
  · intro i hi; unfold PCTrace.acc PCTrace.mulVars
    rw [extPCRun_append]; exact extPCRun_getD_prefix axioms extDefs t.acc _ hi
  · unfold PCTrace.cost PCTrace.mulVars; rw [stepsRatSizeFull_append]
    exact congrArg (t.cost + ·) hm.2.2.2.2

/-- Commutative clause product identity: swapping element `k` to the front preserves `List.prod`. -/
theorem list_prod_swapHead {R : Type} [CommMonoid R] {α : Type} (f : α → R) :
    ∀ (l : List α) (k : Nat) (hk : k < l.length),
      f (l[k]'hk) * ((l.eraseIdx k).map f).prod = (l.map f).prod
  | [], _, hk => nomatch hk
  | _ :: _, 0, _ => by simp
  | a :: tl, k' + 1, hk => by
      have hk' : k' < tl.length := by simp at hk; omega
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ, List.map_cons, List.prod_cons]
      rw [← mul_assoc, mul_comm (f (tl[k']'hk')), mul_assoc, list_prod_swapHead f tl k' hk']

/-! ## Section 3: Shared Non-Contraction Compiler & Generic `Res(lin)` Simulation Engine -/

/-- Clause polynomial product `∏_{e ∈ C} y_{varOf e}` in `ℚ[x_0..x_{n-1}, y_0..y_{m-1}]`. -/
noncomputable def clausePoly {n m : Nat} (varOf : LinEq ℤ n → Fin m) (C : ResLinClause ℤ n) :
    MvPolynomial (Fin n ⊕ Fin m) ℚ :=
  (C.map fun e => MvPolynomial.X (Sum.inr (varOf e) : Fin n ⊕ Fin m)).prod

/-- `clausePoly` of `[]` is `1`. -/
@[simp] theorem clausePoly_nil {n m : Nat} (varOf : LinEq ℤ n → Fin m) :
    clausePoly varOf [] = 1 := rfl

/-- `clausePoly` of `e :: r` is `X (Sum.inr (varOf e)) * clausePoly varOf r`. -/
@[simp] theorem clausePoly_cons {n m : Nat} (varOf : LinEq ℤ n → Fin m)
    (e : LinEq ℤ n) (r : ResLinClause ℤ n) :
    clausePoly varOf (e :: r) = MvPolynomial.X (Sum.inr (varOf e)) * clausePoly varOf r := rfl

/-- `clausePoly` of `r₁ ++ r₂` is `clausePoly r₁ * clausePoly r₂`. -/
theorem clausePoly_append {n m : Nat} (varOf : LinEq ℤ n → Fin m)
    (r₁ r₂ : ResLinClause ℤ n) :
    clausePoly varOf (r₁ ++ r₂) = clausePoly varOf r₁ * clausePoly varOf r₂ := by
  unfold clausePoly; simp

/-- `clausePoly` equals `((C.map (Sum.inr ∘ varOf)).map MvPolynomial.X).prod`. -/
theorem clausePoly_eq_prodX {n m : Nat} (varOf : LinEq ℤ n → Fin m) (C : ResLinClause ℤ n) :
    clausePoly varOf C =
      ((C.map (fun e => (Sum.inr (varOf e) : Fin n ⊕ Fin m))).map MvPolynomial.X).prod := by
  unfold clausePoly; simp only [List.map_map]; rfl

/-- Every `clausePoly` is a single monic monomial, so `ratPolyBitSize (clausePoly varOf C) = 2`. -/
theorem ratPolyBitSize_clausePoly {n m : Nat} (varOf : LinEq ℤ n → Fin m)
    (C : ResLinClause ℤ n) : ratPolyBitSize (clausePoly varOf C) = 2 := by
  rw [clausePoly_eq_prodX]; exact ratPolyBitSize_prodX _

private theorem linEqToPoly_boolSplit {n : Nat} (i : Fin n) :
    linEqToPoly ℚ (⟨fun j => if j = i then 1 else 0, 0⟩ : LinEq ℤ n) = MvPolynomial.X i ∧
    linEqToPoly ℚ (⟨fun j => if j = i then 1 else 0, 1⟩ : LinEq ℤ n) = MvPolynomial.X i - 1 := by
  have hsum : (∑ j : Fin n, MvPolynomial.C (((if j = i then (1 : ℤ) else 0) : ℤ) : ℚ) *
      MvPolynomial.X j) = MvPolynomial.X i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hn; exact absurd (Finset.mem_univ i) hn
  exact ⟨by unfold linEqToPoly; dsimp only; rw [hsum]; simp,
         by unfold linEqToPoly; dsimp only; rw [hsum]; simp⟩

/-- Simulates any non-contraction `ResLinContractStep` in `Ext-PC_ℚ` (uniformly for BOTH
`allowSqrt = true` and `allowSqrt = false`!), applying `cramer_linComb_reparam` on `linMerge` so
simulated bit-size depends ONLY on `S` (an upper bound on clause lengths and `linEqBinarySize`). -/
theorem simulate_nonContract_step {allowSqrt : Bool} {n m : Nat}
    (axioms : List (LinEq ℤ n))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ)
    (varOf : LinEq ℤ n → Fin m)
    (S : Nat) (hS1 : 1 ≤ S)
    (rAcc : List (ResLinClause ℤ n))
    (pAcc : List (MvPolynomial (Fin n ⊕ Fin m) ℚ))
    (pos : List Nat) (hplen : pos.length = rAcc.length)
    (hinv : ∀ (i : Nat) (hi : i < rAcc.length),
      pos[i]'(by omega) < pAcc.length ∧
      pAcc.getD (pos[i]'(by omega)) 0 = clausePoly varOf (rAcc.getD i []))
    (s : ResLinContractStep ℤ n)
    (hnotC : ∀ idx, s ≠ .contract idx)
    (hs : resLinContractStepValid axioms rAcc s = true)
    (hext_ok : ∀ C ∈ rAcc ++ [resLinContractEvalStep axioms rAcc s],
      C.length ≤ S ∧ ∀ e ∈ C,
        extDefs (varOf e) = MvPolynomial.rename Sum.inl (linEqToPoly ℚ e) ∧
        linEqBinarySize e ≤ S) :
    ∃ (emit : List (ExtPCStep ℚ n m)) (outIdx : Nat),
      extPCStepsValid allowSqrt (resLinAxiomsToExtPC axioms) extDefs pAcc emit ∧
      outIdx < (extPCRun (resLinAxiomsToExtPC axioms) extDefs pAcc emit).length ∧
      (extPCRun (resLinAxiomsToExtPC axioms) extDefs pAcc emit).getD outIdx 0 =
        clausePoly varOf (resLinContractEvalStep axioms rAcc s) ∧
      stepsRatSizeFull (resLinAxiomsToExtPC axioms) extDefs pAcc emit ≤ 1150 * (S + 1) ^ 2 := by
  let axPC := resLinAxiomsToExtPC axioms
  have hS_le_sq : S ≤ (S + 1) ^ 2 := by
    have h2 : S + 1 ≤ (S + 1) * (S + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [sq]; omega
  have h1_le_sq : 1 ≤ (S + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hC_new := hext_ok _ (List.mem_append_right _ List.mem_cons_self)
  have hC_old : ∀ (i : Nat) (hi : i < rAcc.length),
      (rAcc.getD i []).length ≤ S ∧ ∀ e ∈ rAcc.getD i [],
        extDefs (varOf e) = MvPolynomial.rename Sum.inl (linEqToPoly ℚ e) ∧
        linEqBinarySize e ≤ S := fun i hi => by
    have hmem : rAcc.getD i [] ∈ rAcc := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    exact hext_ok _ (List.mem_append_left _ hmem)
  cases s with
  | contract idx => exact absurd rfl (hnotC idx)
  | axiomEq j =>
      have hj : j < axioms.length := of_decide_eq_true hs
      set e := axioms[j]'hj
      have hres : resLinContractEvalStep axioms rAcc (.axiomEq j) = [e] := by
        dsimp only [resLinContractEvalStep]; rw [List.getElem?_eq_getElem hj]
      have ⟨he_ext, he_sz⟩ := hC_new.2 e (by rw [hres]; exact List.mem_cons_self)
      have hj_pc : j < axPC.length := by
        dsimp only [axPC, resLinAxiomsToExtPC]; rw [List.length_append, List.length_map]; omega
      have hax_get : axPC.getD j 0 = linEqToPoly ℚ e := by
        dsimp only [axPC, resLinAxiomsToExtPC]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hj]),
          List.getElem?_eq_getElem (by simp [hj]), List.getElem_map, Option.getD_some]
      let L := MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin m) (linEqToPoly ℚ e)
      let t0 := PCTrace.empty allowSqrt axPC extDefs pAcc
      let i1 := t0.acc.length
      let t1 := t0.snoc (.origAxiom j) hj_pc
      obtain ⟨hl1, hi1, hget1, _, hc1⟩ := t0.snoc_spec (.origAxiom j) hj_pc t1
      let i2 := t1.acc.length
      let t2 := t1.snoc (.extAxiom (varOf e)) trivial
      obtain ⟨hl2, hi2, hget2, hold2, hc2⟩ := t1.snoc_spec (.extAxiom (varOf e)) trivial t2
      have hi1_2 : i1 < t2.acc.length := by omega
      let i3 := t2.acc.length
      let t3 := t2.snoc (.linComb i1 i2 1 1) ⟨hi1_2, hi2⟩
      obtain ⟨_, hi3, hget3, _, hc3⟩ := t2.snoc_spec (.linComb i1 i2 1 1) ⟨hi1_2, hi2⟩ t3
      have he1 : extPCEvalStep axPC extDefs t0.acc (.origAxiom j) = L := by
        simp only [extPCEvalStep, hax_get, L]
      have he2 : extPCEvalStep axPC extDefs t1.acc (.extAxiom (varOf e)) =
          MvPolynomial.X (Sum.inr (varOf e)) - L := by
        simp [extPCEvalStep, extAxiomPoly, he_ext, L]
      have hv1 : t1.acc.getD i1 0 = L := by rw [hget1, he1]
      have hv1_2 : t2.acc.getD i1 0 = L := by rw [hold2 hi1, hv1]
      have hv2 : t2.acc.getD i2 0 = MvPolynomial.X (Sum.inr (varOf e)) - L := by rw [hget2, he2]
      have hv3 : extPCEvalStep axPC extDefs t2.acc (.linComb i1 i2 1 1) =
          MvPolynomial.X (Sum.inr (varOf e)) := by
        simp only [extPCEvalStep, hv1_2, hv2, map_one, one_mul]; ring
      refine ⟨t3.steps, i3, t3.valid, hi3, ?_, ?_⟩
      · change t3.acc.getD i3 0 = _; rw [hget3, hv3, hres]; simp
      · change t3.cost ≤ _
        rw [hc3, hc2, hc1, PCTrace.empty_cost, he1, he2, hv3, ratPolyBitSize_X]
        have hL_sz : ratPolyBitSize L ≤ 2 * S := by
          dsimp only [L]; rw [ratPolyBitSize_rename_eq Sum.inl_injective]
          exact le_trans (ratPolyBitSize_linEqToPoly_le e) (by omega)
        have hsub_sz := ratPolyBitSize_sub_le (MvPolynomial.X (Sum.inr (varOf e) : Fin n ⊕ Fin m)) L
        rw [ratPolyBitSize_X] at hsub_sz
        simp only [ratStepScalarSize, ratBitSize_one]
        omega
  | boolSplit i =>
      let e0 : LinEq ℤ n := ⟨fun j => if j = i then 1 else 0, 0⟩
      let e1 : LinEq ℤ n := ⟨fun j => if j = i then 1 else 0, 1⟩
      have hres : resLinContractEvalStep axioms rAcc (.boolSplit i) = [e0, e1] := rfl
      have ⟨he0_ext, _⟩ := hC_new.2 e0 (by rw [hres]; exact List.mem_cons_self)
      have ⟨he1_ext, _⟩ := hC_new.2 e1
        (by rw [hres]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have ⟨hp0, hp1⟩ := linEqToPoly_boolSplit i
      let xi : MvPolynomial (Fin n ⊕ Fin m) ℚ := MvPolynomial.X (Sum.inl i)
      let y0 : MvPolynomial (Fin n ⊕ Fin m) ℚ := MvPolynomial.X (Sum.inr (varOf e0))
      let y1 : MvPolynomial (Fin n ⊕ Fin m) ℚ := MvPolynomial.X (Sum.inr (varOf e1))
      have hQ0 : extDefs (varOf e0) = xi := by rw [he0_ext, hp0, MvPolynomial.rename_X]
      have hQ1 : extDefs (varOf e1) = xi - 1 := by
        rw [he1_ext, hp1, map_sub, MvPolynomial.rename_X, map_one]
      have hi_pc : axioms.length + i.val < axPC.length := by
        dsimp only [axPC, resLinAxiomsToExtPC]
        rw [List.length_append, List.length_map, List.length_map, List.length_finRange]
        have := i.isLt; omega
      have hax_bool : axPC.getD (axioms.length + i.val) 0 = boolAxiomPoly ℚ i := by
        dsimp only [axPC, resLinAxiomsToExtPC]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map,
          Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simp [i.isLt]), List.getElem_map,
          List.getElem_finRange, Option.getD_some]; rfl
      let t0 := PCTrace.empty allowSqrt axPC extDefs pAcc
      let i1 := t0.acc.length; let t1 := t0.snoc (.origAxiom (axioms.length + i.val)) hi_pc
      obtain ⟨hl1, hi1, hget1, _, hc1⟩ := t0.snoc_spec (.origAxiom (axioms.length + i.val)) hi_pc t1
      let i2 := t1.acc.length; let t2 := t1.snoc (.extAxiom (varOf e0)) trivial
      obtain ⟨hl2, hi2, hget2, hold2, hc2⟩ := t1.snoc_spec (.extAxiom (varOf e0)) trivial t2
      let i3 := t2.acc.length; let t3 := t2.snoc (.extAxiom (varOf e1)) trivial
      obtain ⟨hl3, hi3, hget3, hold3, hc3⟩ := t2.snoc_spec (.extAxiom (varOf e1)) trivial t3
      let i4 := t3.acc.length; let t4 := t3.snoc (.mulVar (Sum.inl i) i3) hi3
      obtain ⟨hl4, hi4, hget4, hold4, hc4⟩ := t3.snoc_spec (.mulVar (Sum.inl i) i3) hi3 t4
      have hi1_4 : i1 < t4.acc.length := by omega
      let i5 := t4.acc.length; let t5 := t4.snoc (.linComb i1 i4 1 1) ⟨hi1_4, hi4⟩
      obtain ⟨hl5, hi5, hget5, hold5, hc5⟩ := t4.snoc_spec (.linComb i1 i4 1 1) ⟨hi1_4, hi4⟩ t5
      have hi2_5 : i2 < t5.acc.length := by omega
      let i6 := t5.acc.length; let t6 := t5.snoc (.mulVar (Sum.inr (varOf e1)) i2) hi2_5
      obtain ⟨hl6, hi6, hget6, hold6, hc6⟩ := t5.snoc_spec (.mulVar (Sum.inr (varOf e1)) i2) hi2_5 t6
      have hi5_6 : i5 < t6.acc.length := by omega
      let i7 := t6.acc.length; let t7 := t6.snoc (.linComb i5 i6 1 1) ⟨hi5_6, hi6⟩
      obtain ⟨_, hi7, hget7, _, hc7⟩ := t6.snoc_spec (.linComb i5 i6 1 1) ⟨hi5_6, hi6⟩ t7
      have he1 : extPCEvalStep axPC extDefs t0.acc (.origAxiom (axioms.length + i.val)) = xi ^ 2 - xi := by
        dsimp only [extPCEvalStep, xi]; rw [hax_bool]; unfold boolAxiomPoly; simp
      have he2 : extPCEvalStep axPC extDefs t1.acc (.extAxiom (varOf e0)) = y0 - xi := by
        simp [extPCEvalStep, extAxiomPoly, hQ0, y0]
      have he3 : extPCEvalStep axPC extDefs t2.acc (.extAxiom (varOf e1)) = y1 - (xi - 1) := by
        simp [extPCEvalStep, extAxiomPoly, hQ1, y1]
      have hv1 : t1.acc.getD i1 0 = xi ^ 2 - xi := by rw [hget1, he1]
      have hv2 : t2.acc.getD i2 0 = y0 - xi := by rw [hget2, he2]
      have hv3 : t3.acc.getD i3 0 = y1 - (xi - 1) := by rw [hget3, he3]
      have he4 : extPCEvalStep axPC extDefs t3.acc (.mulVar (Sum.inl i) i3) = xi * (y1 - (xi - 1)) := by
        dsimp only [extPCEvalStep, xi]; rw [hv3]
      have hv4 : t4.acc.getD i4 0 = xi * (y1 - (xi - 1)) := by rw [hget4, he4]
      have hv1_4 : t4.acc.getD i1 0 = xi ^ 2 - xi := by
        rw [hold4 (by omega), hold3 (by omega), hold2 (by omega), hv1]
      have he5 : extPCEvalStep axPC extDefs t4.acc (.linComb i1 i4 1 1) = xi * y1 := by
        simp only [extPCEvalStep, hv1_4, hv4, map_one, one_mul]; ring
      have hv5 : t5.acc.getD i5 0 = xi * y1 := by rw [hget5, he5]
      have hv2_5 : t5.acc.getD i2 0 = y0 - xi := by
        rw [hold5 (by omega), hold4 (by omega), hold3 (by omega), hv2]
      have he6 : extPCEvalStep axPC extDefs t5.acc (.mulVar (Sum.inr (varOf e1)) i2) = y1 * (y0 - xi) := by
        dsimp only [extPCEvalStep, y1]; rw [hv2_5]
      have hv6 : t6.acc.getD i6 0 = y1 * (y0 - xi) := by rw [hget6, he6]
      have hv5_6 : t6.acc.getD i5 0 = xi * y1 := by rw [hold6 (by omega), hv5]
      have he7 : extPCEvalStep axPC extDefs t6.acc (.linComb i5 i6 1 1) = y0 * y1 := by
        simp only [extPCEvalStep, hv5_6, hv6, map_one, one_mul]; ring
      refine ⟨t7.steps, i7, t7.valid, hi7, ?_, ?_⟩
      · change t7.acc.getD i7 0 = _; rw [hget7, he7, hres]; simp [y0, y1]
      · change t7.cost ≤ _
        rw [hc7, hc6, hc5, hc4, hc3, hc2, hc1, PCTrace.empty_cost, he1, he2, he3, he4, he5, he6, he7]
        have hb1 : ratPolyBitSize (xi ^ 2 - xi) ≤ 12 := by
          have h := ratPolyBitSize_sub_le (xi ^ 2) xi
          have hsq : ratPolyBitSize (xi ^ 2) = 2 := by
            dsimp only [xi]; rw [sq, ratPolyBitSize_X_mul, ratPolyBitSize_X]
          rw [hsq, ratPolyBitSize_X] at h; exact h
        have hb2 : ratPolyBitSize (y0 - xi) ≤ 12 := by
          have h := ratPolyBitSize_sub_le y0 xi; rw [ratPolyBitSize_X, ratPolyBitSize_X] at h; exact h
        have hb3 : ratPolyBitSize (y1 - (xi - 1)) ≤ 42 := by
          have h1' := ratPolyBitSize_sub_le xi (1 : MvPolynomial (Fin n ⊕ Fin m) ℚ)
          rw [ratPolyBitSize_X, ratPolyBitSize_one] at h1'
          have h2' := ratPolyBitSize_sub_le y1 (xi - 1); rw [ratPolyBitSize_X] at h2'; omega
        have hb4 : ratPolyBitSize (xi * (y1 - (xi - 1))) ≤ 42 := by
          dsimp only [xi]; rw [ratPolyBitSize_X_mul]; exact hb3
        have hb5 : ratPolyBitSize (xi * y1) = 2 := by
          dsimp only [xi, y1]; rw [ratPolyBitSize_X_mul, ratPolyBitSize_X]
        have hb6 : ratPolyBitSize (y1 * (y0 - xi)) ≤ 12 := by
          dsimp only [y1]; rw [ratPolyBitSize_X_mul]; exact hb2
        have hb7 : ratPolyBitSize (y0 * y1) = 2 := by
          dsimp only [y0, y1]; rw [ratPolyBitSize_X_mul, ratPolyBitSize_X]
        simp only [ratStepScalarSize, ratBitSize_one]
        omega
  | weaken idx e =>
      have hidx : idx < rAcc.length := of_decide_eq_true hs
      have ⟨hp_lt, hp_eq⟩ := hinv idx hidx
      let pIdx := pos[idx]'(by omega)
      refine ⟨[.mulVar (Sum.inr (varOf e)) pIdx], pAcc.length,
        by simp [extPCStepsValid, extPCStepValid, pIdx, hp_lt], by rw [extPCRun_length]; simp, ?_, ?_⟩
      · simp only [extPCRun, extPCEvalStep, getD_append_self]; dsimp only [resLinContractEvalStep]
        rw [clausePoly_cons, hp_eq]
      · rw [stepsRatSizeFull_singleton]
        dsimp only [extPCEvalStep, ratStepScalarSize, pIdx]
        rw [add_zero, ratPolyBitSize_X_mul, hp_eq, ratPolyBitSize_clausePoly]; omega
  | swapHead idx k =>
      simp only [resLinContractStepValid, Bool.and_eq_true] at hs
      have hidx : idx < rAcc.length := of_decide_eq_true hs.1
      have hk : k < (rAcc.getD idx []).length := of_decide_eq_true hs.2
      have ⟨hp_lt, hp_eq⟩ := hinv idx hidx
      refine ⟨[], pos[idx]'(by omega), trivial, hp_lt, ?_, by simp⟩
      simp only [extPCRun, hp_eq]; dsimp only [resLinContractEvalStep]
      rw [List.getElem?_eq_getElem hk, clausePoly_cons]
      exact (list_prod_swapHead (fun e => MvPolynomial.X (Sum.inr (varOf e) : Fin n ⊕ Fin m))
        (rAcc.getD idx []) k hk).symm
  | dropContra idx =>
      simp only [resLinContractStepValid, Bool.and_eq_true] at hs
      have hidx : idx < rAcc.length := of_decide_eq_true hs.1
      cases hc : rAcc.getD idx [] with
      | nil => rw [hc] at hs; simp at hs
      | cons e r =>
          rw [hc] at hs
          have hfalse : e.isFalse = true := hs.2
          have ⟨hC_len, hC_ext⟩ := hC_old idx hidx; rw [hc] at hC_len hC_ext
          have ⟨he_ext, he_sz⟩ := hC_ext e List.mem_cons_self
          have ⟨hp_lt, hp_eq⟩ := hinv idx hidx; rw [hc, clausePoly_cons] at hp_eq
          let pIdx := pos[idx]'(by omega)
          have hcoeffs0 : ∀ i : Fin n, e.coeffs i = 0 := by
            unfold LinEq.isFalse at hfalse; rw [Bool.and_eq_true, List.all_eq_true] at hfalse
            exact fun i => of_decide_eq_true (hfalse.1 i (List.mem_finRange i))
          have hrhs_ne : e.rhs ≠ 0 := by
            unfold LinEq.isFalse at hfalse; rw [Bool.and_eq_true] at hfalse
            exact of_decide_eq_true hfalse.2
          have hrhsQ_ne : (e.rhs : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hrhs_ne
          have hQe : extDefs (varOf e) = -MvPolynomial.C (e.rhs : ℚ) := by
            have hLe : linEqToPoly ℚ e = -MvPolynomial.C (e.rhs : ℚ) := by
              unfold linEqToPoly
              have h0 : ∑ i : Fin n, MvPolynomial.C (e.coeffs i : ℚ) * MvPolynomial.X i = 0 :=
                Finset.sum_eq_zero fun i _ => by rw [hcoeffs0 i]; simp
              rw [h0, zero_sub]
            rw [he_ext, hLe, map_neg, MvPolynomial.rename_C]
          let t0 := PCTrace.empty allowSqrt axPC extDefs pAcc
          have hl0 : t0.acc.length = pAcc.length := rfl
          let i1 := t0.acc.length; let t1 := t0.snoc (.extAxiom (varOf e)) trivial
          obtain ⟨hl1, hi1, hget1, hold1, hc1⟩ := t0.snoc_spec (.extAxiom (varOf e)) trivial t1
          let vs := r.map fun e' => (Sum.inr (varOf e') : Fin n ⊕ Fin m)
          let r2 := t1.mulVars i1 hi1 vs; let t2 := r2.1; let i2 := r2.2
          obtain ⟨hl2, hi2, hget2, hold2, hc2⟩ := t1.mulVars_spec i1 hi1 vs t2 i2
          have hp_2 : pIdx < t2.acc.length := by omega
          let α : ℚ := -((e.rhs : ℚ)⁻¹); let β : ℚ := (e.rhs : ℚ)⁻¹
          let i3 := t2.acc.length; let t3 := t2.snoc (.linComb pIdx i2 α β) ⟨hp_2, hi2⟩
          obtain ⟨_, hi3, hget3, _, hc3⟩ := t2.snoc_spec (.linComb pIdx i2 α β) ⟨hp_2, hi2⟩ t3
          have he1 : extPCEvalStep axPC extDefs t0.acc (.extAxiom (varOf e)) =
              MvPolynomial.X (Sum.inr (varOf e)) + MvPolynomial.C (e.rhs : ℚ) := by
            simp [extPCEvalStep, extAxiomPoly, hQe]
          have hv1 : t1.acc.getD i1 0 =
              MvPolynomial.X (Sum.inr (varOf e)) + MvPolynomial.C (e.rhs : ℚ) := by
            rw [hget1, he1]
          have hv2 : t2.acc.getD i2 0 =
              clausePoly varOf r * (MvPolynomial.X (Sum.inr (varOf e)) + MvPolynomial.C (e.rhs : ℚ)) := by
            rw [hget2, hv1, ← clausePoly_eq_prodX]
          have hvp2 : t2.acc.getD pIdx 0 = MvPolynomial.X (Sum.inr (varOf e)) * clausePoly varOf r := by
            rw [hold2 (by omega), hold1 (by omega)]; exact hp_eq
          have he3 : extPCEvalStep axPC extDefs t2.acc (.linComb pIdx i2 α β) = clausePoly varOf r := by
            simp only [extPCEvalStep, hvp2, hv2, α, β, map_neg]
            have hinv_c : MvPolynomial.C (σ := Fin n ⊕ Fin m) ((e.rhs : ℚ)⁻¹) *
                MvPolynomial.C (e.rhs : ℚ) = 1 := by
              rw [← map_mul, inv_mul_cancel₀ hrhsQ_ne, map_one]
            calc -MvPolynomial.C ((e.rhs : ℚ)⁻¹) * (MvPolynomial.X (Sum.inr (varOf e)) * clausePoly varOf r) +
                MvPolynomial.C ((e.rhs : ℚ)⁻¹) * (clausePoly varOf r *
                  (MvPolynomial.X (Sum.inr (varOf e)) + MvPolynomial.C (e.rhs : ℚ)))
              = (MvPolynomial.C ((e.rhs : ℚ)⁻¹) * MvPolynomial.C (e.rhs : ℚ)) * clausePoly varOf r := by ring
              _ = clausePoly varOf r := by rw [hinv_c, one_mul]
          refine ⟨t3.steps, i3, t3.valid, hi3, ?_, ?_⟩
          · change t3.acc.getD i3 0 = _; dsimp only [resLinContractEvalStep]; rw [hc, hget3, he3]
          · change t3.cost ≤ _
            rw [hc3, hc2, hc1, PCTrace.empty_cost, he1, hv1, he3, ratPolyBitSize_clausePoly]
            have hrhs_sz : ratBitSize (e.rhs : ℚ) ≤ S + 1 := by
              rw [ratBitSize_intCast]; have : intBitSize e.rhs ≤ linEqBinarySize e := Nat.le_add_right _ _; omega
            have hsum_sz : ratPolyBitSize (MvPolynomial.X (Sum.inr (varOf e) : Fin n ⊕ Fin m) +
                MvPolynomial.C (e.rhs : ℚ)) ≤ 3 * (S + 3) := by
              have h := ratPolyBitSize_add_le (MvPolynomial.X (Sum.inr (varOf e) : Fin n ⊕ Fin m))
                (MvPolynomial.C (e.rhs : ℚ))
              rw [ratPolyBitSize_X] at h
              have hc' := ratPolyBitSize_C_le (σ := Fin n ⊕ Fin m) (e.rhs : ℚ); omega
            have hvs_len : vs.length ≤ S := by
              dsimp only [vs]; rw [List.length_map]; simp only [List.length_cons] at hC_len; omega
            have hmul_le : vs.length * ratPolyBitSize (MvPolynomial.X (Sum.inr (varOf e) : Fin n ⊕ Fin m) +
                MvPolynomial.C (e.rhs : ℚ)) ≤ S * (3 * (S + 3)) := Nat.mul_le_mul hvs_len hsum_sz
            have hsc3 : ratStepScalarSize (.linComb pIdx i2 α β : ExtPCStep ℚ n m) ≤ 2 * (S + 1) := by
              dsimp only [ratStepScalarSize, α, β]; rw [ratBitSize_neg, ratBitSize_inv hrhsQ_ne]; omega
            have hsc1 : ratStepScalarSize (.extAxiom (varOf e) : ExtPCStep ℚ n m) = 0 := rfl
            have hS_quad : S * (3 * (S + 3)) ≤ 9 * (S + 1) ^ 2 := by
              have hle' : 3 * (S + 3) ≤ 9 * (S + 1) := by omega
              calc S * (3 * (S + 3)) ≤ (S + 1) * (9 * (S + 1)) := Nat.mul_le_mul (Nat.le_succ S) hle'
                _ = 9 * (S + 1) ^ 2 := by ring
            rw [hsc1]; omega
  | linMerge idx₁ idx₂ α0 β0 =>
      simp only [resLinContractStepValid, Bool.and_eq_true, Bool.not_eq_true'] at hs
      have h1 : idx₁ < rAcc.length := of_decide_eq_true hs.1.1.1
      have h2 : idx₂ < rAcc.length := of_decide_eq_true hs.1.1.2
      cases hc1 : rAcc.getD idx₁ [] with
      | nil => rw [hc1] at hs; simp at hs
      | cons e₁ r₁ =>
          cases hc2 : rAcc.getD idx₂ [] with
          | nil => rw [hc2] at hs; simp at hs
          | cons e₂ r₂ =>
              let e₃ := LinEq.comb α0 β0 e₁ e₂
              have hres : resLinContractEvalStep axioms rAcc (.linMerge idx₁ idx₂ α0 β0) =
                  e₃ :: (r₁ ++ r₂) := by dsimp only [resLinContractEvalStep, e₃]; rw [hc1, hc2]
              have ⟨hC1_len, hC1_ext⟩ := hC_old idx₁ h1; rw [hc1] at hC1_len hC1_ext
              have ⟨hC2_len, hC2_ext⟩ := hC_old idx₂ h2; rw [hc2] at hC2_len hC2_ext
              have ⟨he1_ext, he1_sz⟩ := hC1_ext e₁ List.mem_cons_self
              have ⟨he2_ext, he2_sz⟩ := hC2_ext e₂ List.mem_cons_self
              have ⟨he3_ext, he3_sz⟩ := hC_new.2 e₃ (by rw [hres]; exact List.mem_cons_self)
              have ⟨hp1_lt, hp1_eq⟩ := hinv idx₁ h1; rw [hc1, clausePoly_cons] at hp1_eq
              have ⟨hp2_lt, hp2_eq⟩ := hinv idx₂ h2; rw [hc2, clausePoly_cons] at hp2_eq
              let pIdx1 := pos[idx₁]'(by omega); let pIdx2 := pos[idx₂]'(by omega)
              -- Apply Cramer 2×2-minor over ℚ so α, β have bit-size bounded by S!
              obtain ⟨α, β, hαβ_eq, _, _, hαβ_bits⟩ :=
                cramer_linComb_reparam (linEqToPoly ℚ e₁) (linEqToPoly ℚ e₂) (linEqToPoly ℚ e₃)
                  ⟨(α0 : ℚ), (β0 : ℚ), (linEqToPoly_comb ℚ α0 β0 e₁ e₂).symm⟩
              have hL1_sz : ratPolyBitSize (linEqToPoly ℚ e₁) ≤ 2 * S :=
                le_trans (ratPolyBitSize_linEqToPoly_le e₁) (by omega)
              have hL2_sz : ratPolyBitSize (linEqToPoly ℚ e₂) ≤ 2 * S :=
                le_trans (ratPolyBitSize_linEqToPoly_le e₂) (by omega)
              have hL3_sz : ratPolyBitSize (linEqToPoly ℚ e₃) ≤ 2 * S :=
                le_trans (ratPolyBitSize_linEqToPoly_le e₃) (by omega)
              have hαβ_S : ratBitSize α + ratBitSize β ≤ 24 * S + 8 := by omega
              let L₁ := MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin m) (linEqToPoly ℚ e₁)
              let L₂ := MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin m) (linEqToPoly ℚ e₂)
              let L₃ := MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin m) (linEqToPoly ℚ e₃)
              have hL_comb : MvPolynomial.C α * L₁ + MvPolynomial.C β * L₂ = L₃ := by
                dsimp only [L₁, L₂, L₃]
                rw [← hαβ_eq, map_add, map_mul, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_C]
              let y₁ : MvPolynomial (Fin n ⊕ Fin m) ℚ := MvPolynomial.X (Sum.inr (varOf e₁))
              let y₂ : MvPolynomial (Fin n ⊕ Fin m) ℚ := MvPolynomial.X (Sum.inr (varOf e₂))
              let y₃ : MvPolynomial (Fin n ⊕ Fin m) ℚ := MvPolynomial.X (Sum.inr (varOf e₃))
              let P₁ := clausePoly varOf r₁; let P₂ := clausePoly varOf r₂
              let t0 := PCTrace.empty allowSqrt axPC extDefs pAcc
              have hl0 : t0.acc.length = pAcc.length := rfl
              let i1 := t0.acc.length; let t1 := t0.snoc (.extAxiom (varOf e₁)) trivial
              obtain ⟨hl1, hi1, hget1, hold1, hc1⟩ := t0.snoc_spec (.extAxiom (varOf e₁)) trivial t1
              let i2 := t1.acc.length; let t2 := t1.snoc (.extAxiom (varOf e₂)) trivial
              obtain ⟨hl2, hi2, hget2, hold2, hc2⟩ := t1.snoc_spec (.extAxiom (varOf e₂)) trivial t2
              let i3 := t2.acc.length; let t3 := t2.snoc (.extAxiom (varOf e₃)) trivial
              obtain ⟨hl3, hi3, hget3, hold3, hc3⟩ := t2.snoc_spec (.extAxiom (varOf e₃)) trivial t3
              have hi1_3 : i1 < t3.acc.length := by omega
              have hi2_3 : i2 < t3.acc.length := by omega
              let i4 := t3.acc.length; let t4 := t3.snoc (.linComb i1 i2 α β) ⟨hi1_3, hi2_3⟩
              obtain ⟨hl4, hi4, hget4, hold4, hc4⟩ := t3.snoc_spec (.linComb i1 i2 α β) ⟨hi1_3, hi2_3⟩ t4
              have hi3_4 : i3 < t4.acc.length := by omega
              let i5 := t4.acc.length; let t5 := t4.snoc (.linComb i3 i4 1 (-1)) ⟨hi3_4, hi4⟩
              obtain ⟨hl5, hi5, hget5, hold5, hc5⟩ := t4.snoc_spec (.linComb i3 i4 1 (-1)) ⟨hi3_4, hi4⟩ t5
              let vs12 := (r₁ ++ r₂).map fun e => (Sum.inr (varOf e) : Fin n ⊕ Fin m)
              let vs2 := r₂.map fun e => (Sum.inr (varOf e) : Fin n ⊕ Fin m)
              let vs1 := r₁.map fun e => (Sum.inr (varOf e) : Fin n ⊕ Fin m)
              let m6 := t5.mulVars i5 hi5 vs12; let t6 := m6.1; let i6 := m6.2
              obtain ⟨hl6, hi6, hget6, hold6, hc6⟩ := t5.mulVars_spec i5 hi5 vs12 t6 i6
              have hp1_6 : pIdx1 < t6.acc.length := by omega
              let m7 := t6.mulVars pIdx1 hp1_6 vs2; let t7 := m7.1; let i7 := m7.2
              obtain ⟨hl7, hi7, hget7, hold7, hc7⟩ := t6.mulVars_spec pIdx1 hp1_6 vs2 t7 i7
              have hp2_7 : pIdx2 < t7.acc.length := by omega
              let m8 := t7.mulVars pIdx2 hp2_7 vs1; let t8 := m8.1; let i8 := m8.2
              obtain ⟨hl8, hi8, hget8, hold8, hc8⟩ := t7.mulVars_spec pIdx2 hp2_7 vs1 t8 i8
              have hi6_8 : i6 < t8.acc.length := by omega
              have hi7_8 : i7 < t8.acc.length := by omega
              let i9 := t8.acc.length; let t9 := t8.snoc (.linComb i6 i7 1 α) ⟨hi6_8, hi7_8⟩
              obtain ⟨hl9, hi9, hget9, hold9, hc9⟩ := t8.snoc_spec (.linComb i6 i7 1 α) ⟨hi6_8, hi7_8⟩ t9
              have hi8_9 : i8 < t9.acc.length := by omega
              let i10 := t9.acc.length; let t10 := t9.snoc (.linComb i9 i8 1 β) ⟨hi9, hi8_9⟩
              obtain ⟨_, hi10, hget10, _, hc10⟩ := t9.snoc_spec (.linComb i9 i8 1 β) ⟨hi9, hi8_9⟩ t10
              have he1 : extPCEvalStep axPC extDefs t0.acc (.extAxiom (varOf e₁)) = y₁ - L₁ := by
                simp [extPCEvalStep, extAxiomPoly, he1_ext, y₁, L₁]
              have he2 : extPCEvalStep axPC extDefs t1.acc (.extAxiom (varOf e₂)) = y₂ - L₂ := by
                simp [extPCEvalStep, extAxiomPoly, he2_ext, y₂, L₂]
              have he3 : extPCEvalStep axPC extDefs t2.acc (.extAxiom (varOf e₃)) = y₃ - L₃ := by
                simp [extPCEvalStep, extAxiomPoly, he3_ext, y₃, L₃]
              have hv1_3 : t3.acc.getD i1 0 = y₁ - L₁ := by
                rw [hold3 (by omega), hold2 hi1, hget1, he1]
              have hv2_3 : t3.acc.getD i2 0 = y₂ - L₂ := by rw [hold3 hi2, hget2, he2]
              have hv3_3 : t3.acc.getD i3 0 = y₃ - L₃ := by rw [hget3, he3]
              let q4 := MvPolynomial.C α * y₁ + MvPolynomial.C β * y₂ - L₃
              let q5 := y₃ - MvPolynomial.C α * y₁ - MvPolynomial.C β * y₂
              have he4 : extPCEvalStep axPC extDefs t3.acc (.linComb i1 i2 α β) = q4 := by
                simp only [extPCEvalStep, hv1_3, hv2_3, q4]; rw [← hL_comb]; ring
              have hv3_4 : t4.acc.getD i3 0 = y₃ - L₃ := by rw [hold4 hi3, hv3_3]
              have hv4_4 : t4.acc.getD i4 0 = q4 := by rw [hget4, he4]
              have he5 : extPCEvalStep axPC extDefs t4.acc (.linComb i3 i4 1 (-1)) = q5 := by
                simp only [extPCEvalStep, hv3_4, hv4_4, map_one, one_mul, map_neg, q4, q5]; ring
              have hv5 : t5.acc.getD i5 0 = q5 := by rw [hget5, he5]
              have hv6 : t6.acc.getD i6 0 = (P₁ * P₂) * q5 := by
                rw [hget6, hv5, ← clausePoly_eq_prodX, clausePoly_append]
              have hvp1_6 : t6.acc.getD pIdx1 0 = y₁ * P₁ := by
                rw [hold6 (by omega), hold5 (by omega), hold4 (by omega),
                  hold3 (by omega), hold2 (by omega), hold1 (by omega)]; exact hp1_eq
              have hv7 : t7.acc.getD i7 0 = P₂ * (y₁ * P₁) := by
                rw [hget7, hvp1_6, ← clausePoly_eq_prodX]
              have hvp2_7 : t7.acc.getD pIdx2 0 = y₂ * P₂ := by
                rw [hold7 (by omega), hold6 (by omega), hold5 (by omega), hold4 (by omega),
                  hold3 (by omega), hold2 (by omega), hold1 (by omega)]; exact hp2_eq
              have hv8 : t8.acc.getD i8 0 = P₁ * (y₂ * P₂) := by
                rw [hget8, hvp2_7, ← clausePoly_eq_prodX]
              have hv6_8 : t8.acc.getD i6 0 = (P₁ * P₂) * q5 := by
                rw [hold8 (by omega), hold7 hi6, hv6]
              have hv7_8 : t8.acc.getD i7 0 = P₂ * (y₁ * P₁) := by rw [hold8 hi7, hv7]
              let midP := (P₁ * P₂) * (y₃ - MvPolynomial.C β * y₂)
              have he9 : extPCEvalStep axPC extDefs t8.acc (.linComb i6 i7 1 α) = midP := by
                simp only [extPCEvalStep, hv6_8, hv7_8, map_one, one_mul, q5, midP]; ring
              have hv9 : t9.acc.getD i9 0 = midP := by rw [hget9, he9]
              have hv8_9 : t9.acc.getD i8 0 = P₁ * (y₂ * P₂) := by rw [hold9 hi8, hv8]
              have he10 : extPCEvalStep axPC extDefs t9.acc (.linComb i9 i8 1 β) = y₃ * (P₁ * P₂) := by
                simp only [extPCEvalStep, hv9, hv8_9, map_one, one_mul, midP]; ring
              refine ⟨t10.steps, i10, t10.valid, hi10, ?_, ?_⟩
              · change t10.acc.getD i10 0 = _; rw [hget10, he10, hres, clausePoly_cons, clausePoly_append]
              · change t10.cost ≤ _
                rw [hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1, PCTrace.empty_cost,
                  he1, he2, he3, he4, he5, hv5, hvp1_6, hvp2_7, he9, he10]
                have hq1_sz : ratPolyBitSize (y₁ - L₁) ≤ 6 * S + 6 := by
                  have h := ratPolyBitSize_sub_le y₁ L₁
                  rw [ratPolyBitSize_X, ratPolyBitSize_rename_eq Sum.inl_injective] at h; omega
                have hq2_sz : ratPolyBitSize (y₂ - L₂) ≤ 6 * S + 6 := by
                  have h := ratPolyBitSize_sub_le y₂ L₂
                  rw [ratPolyBitSize_X, ratPolyBitSize_rename_eq Sum.inl_injective] at h; omega
                have hq3_sz : ratPolyBitSize (y₃ - L₃) ≤ 6 * S + 6 := by
                  have h := ratPolyBitSize_sub_le y₃ L₃
                  rw [ratPolyBitSize_X, ratPolyBitSize_rename_eq Sum.inl_injective] at h; omega
                have ha_y1 : ratPolyBitSize (MvPolynomial.C α * y₁) ≤ ratBitSize α :=
                  ratPolyBitSize_C_mul_X_le α (Sum.inr (varOf e₁) : Fin n ⊕ Fin m)
                have hb_y2 : ratPolyBitSize (MvPolynomial.C β * y₂) ≤ ratBitSize β :=
                  ratPolyBitSize_C_mul_X_le β (Sum.inr (varOf e₂) : Fin n ⊕ Fin m)
                have hq4_sz : ratPolyBitSize q4 ≤ 222 * S + 72 := by
                  dsimp only [q4]
                  have hab := ratPolyBitSize_add_le (MvPolynomial.C α * y₁) (MvPolynomial.C β * y₂)
                  have hall := ratPolyBitSize_sub_le (MvPolynomial.C α * y₁ + MvPolynomial.C β * y₂) L₃
                  rw [ratPolyBitSize_rename_eq Sum.inl_injective] at hall; omega
                have hq5_sz : ratPolyBitSize q5 ≤ 216 * S + 90 := by
                  dsimp only [q5]
                  have h31 := ratPolyBitSize_sub_le y₃ (MvPolynomial.C α * y₁)
                  rw [ratPolyBitSize_X] at h31
                  have hall := ratPolyBitSize_sub_le (y₃ - MvPolynomial.C α * y₁) (MvPolynomial.C β * y₂)
                  omega
                have hmid_sz : ratPolyBitSize midP ≤ 72 * S + 30 := by
                  dsimp only [midP]; rw [← clausePoly_append, clausePoly_eq_prodX, ratPolyBitSize_prodX_mul]
                  have h := ratPolyBitSize_sub_le y₃ (MvPolynomial.C β * y₂)
                  rw [ratPolyBitSize_X] at h; omega
                have hp3_sz : ratPolyBitSize (y₃ * (P₁ * P₂)) = 2 := by
                  dsimp only [y₃, P₁, P₂]
                  rw [ratPolyBitSize_X_mul, ← clausePoly_append, ratPolyBitSize_clausePoly]
                have hp1_sz : ratPolyBitSize (y₁ * P₁) = 2 := by
                  dsimp only [y₁, P₁]; rw [ratPolyBitSize_X_mul, ratPolyBitSize_clausePoly]
                have hp2_sz : ratPolyBitSize (y₂ * P₂) = 2 := by
                  dsimp only [y₂, P₂]; rw [ratPolyBitSize_X_mul, ratPolyBitSize_clausePoly]
                rw [hp3_sz, hp1_sz, hp2_sz]
                have hr1_le : vs1.length ≤ S := by
                  dsimp only [vs1]; rw [List.length_map]; simp only [List.length_cons] at hC1_len; omega
                have hr2_le : vs2.length ≤ S := by
                  dsimp only [vs2]; rw [List.length_map]; simp only [List.length_cons] at hC2_len; omega
                have hr12_le : vs12.length ≤ 2 * S := by
                  dsimp only [vs12]; rw [List.length_map, List.length_append]
                  simp only [List.length_cons] at hC1_len hC2_len; omega
                have hm6 : vs12.length * ratPolyBitSize q5 ≤ (2 * S) * (216 * S + 90) :=
                  Nat.mul_le_mul hr12_le hq5_sz
                have hm6_sq : (2 * S) * (216 * S + 90) ≤ 432 * (S + 1) ^ 2 := by
                  have h1' : 2 * S ≤ 2 * (S + 1) := by omega
                  have h2' : 216 * S + 90 ≤ 216 * (S + 1) := by omega
                  have h3' := Nat.mul_le_mul h1' h2'
                  calc (2 * S) * (216 * S + 90) ≤ (2 * (S + 1)) * (216 * (S + 1)) := h3'
                    _ = 432 * (S + 1) ^ 2 := by ring
                have h2S_sq : 2 * (S + 1) ≤ (S + 1) ^ 2 := by
                  have h := Nat.mul_le_mul_right (S + 1) (by omega : 2 ≤ S + 1); rw [sq]; omega
                simp only [ratStepScalarSize, ratBitSize_one, ratBitSize_neg]
                omega

/-- Shared step-by-step `Res(lin)`-to-`Ext-PC_ℚ` compiler used by BOTH Theorem 17 (`allowSqrt = true`)
and Theorem 19 (`allowSqrt = false`), parameterized by a single-step `contract` compiler callback. -/
private theorem simulate_resLin_core {allowSqrt : Bool} {n m : Nat}
    {axioms : List (LinEq ℤ n)} (π : ResLinContractProof ℤ axioms)
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ) (hacyc : ExtDefsAcyclic extDefs)
    (varOf : LinEq ℤ n → Fin m) (S B_step : Nat) (hS1 : 1 ≤ S)
    (hB_ge : 1150 * (S + 1) ^ 2 ≤ B_step)
    (hC_ok : ∀ C ∈ π.lines, C.length ≤ S ∧ ∀ e ∈ C,
      extDefs (varOf e) = MvPolynomial.rename Sum.inl (linEqToPoly ℚ e) ∧ linEqBinarySize e ≤ S)
    (hcontract : ∀ (pAcc : List (MvPolynomial (Fin n ⊕ Fin m) ℚ))
      (e : LinEq ℤ n) (r : ResLinClause ℤ n) (pIdx : Nat),
      (e :: e :: r) ∈ π.lines → pIdx < pAcc.length →
      pAcc.getD pIdx 0 = MvPolynomial.X (Sum.inr (varOf e)) *
        (MvPolynomial.X (Sum.inr (varOf e)) * clausePoly varOf r) →
      ∃ (emit : List (ExtPCStep ℚ n m)) (outIdx : Nat),
        extPCStepsValid allowSqrt (resLinAxiomsToExtPC axioms) extDefs pAcc emit ∧
        outIdx < (extPCRun (resLinAxiomsToExtPC axioms) extDefs pAcc emit).length ∧
        (extPCRun (resLinAxiomsToExtPC axioms) extDefs pAcc emit).getD outIdx 0 =
          MvPolynomial.X (Sum.inr (varOf e)) * clausePoly varOf r ∧
        stepsRatSizeFull (resLinAxiomsToExtPC axioms) extDefs pAcc emit ≤ B_step) :
    ∃ ρ : ExtPCRefutation ℚ allowSqrt (resLinAxiomsToExtPC axioms),
      ρ.deriv.numExt = m ∧
      (ρ.deriv.numExt = m → HEq ρ.deriv.extDefs extDefs) ∧
      (IsSigmaPiSigma extDefs → IsSigmaPiSigma ρ.deriv.extDefs) ∧
      ρ.ratSizeFull ≤ π.steps.length * B_step + 6 := by
  let axPC := resLinAxiomsToExtPC axioms
  have hsim : ∀ (steps : List (ResLinContractStep ℤ n))
      (rAcc : List (ResLinClause ℤ n)) (pAcc : List (MvPolynomial (Fin n ⊕ Fin m) ℚ))
      (pos : List Nat),
      resLinContractStepsValid axioms rAcc steps = true →
      (∀ C ∈ resLinContractRun axioms rAcc steps, C ∈ π.lines) →
      (hplen : pos.length = rAcc.length) →
      (∀ (i : Nat) (hi : i < rAcc.length),
        pos[i]'(by omega) < pAcc.length ∧
        pAcc.getD (pos[i]'(by omega)) 0 = clausePoly varOf (rAcc.getD i [])) →
      ∃ (emit : List (ExtPCStep ℚ n m)) (pos' : List Nat),
        extPCStepsValid allowSqrt axPC extDefs pAcc emit ∧
        stepsRatSizeFull axPC extDefs pAcc emit ≤ steps.length * B_step ∧
        ∃ hp' : pos'.length = (resLinContractRun axioms rAcc steps).length,
          ∀ (i : Nat) (hi : i < (resLinContractRun axioms rAcc steps).length),
            pos'[i]'(by omega) < (extPCRun axPC extDefs pAcc emit).length ∧
            (extPCRun axPC extDefs pAcc emit).getD (pos'[i]'(by omega)) 0 =
              clausePoly varOf ((resLinContractRun axioms rAcc steps).getD i []) := by
    intro steps
    induction steps with
    | nil => intro rAcc pAcc pos _ _ hplen hinv; exact ⟨[], pos, trivial, by simp, hplen, hinv⟩
    | cons s ss ih =>
        intro rAcc pAcc pos hval hsub hplen hinv
        simp only [resLinContractStepsValid, Bool.and_eq_true] at hval
        let rLine := resLinContractEvalStep axioms rAcc s
        have hsub_acc : ∀ C ∈ rAcc ++ [rLine], C ∈ π.lines := fun C hC =>
          hsub C (mem_resLinContractRun_of_mem_acc axioms ss (rAcc ++ [rLine]) C hC)
        have hstep : ∃ (emit1 : List (ExtPCStep ℚ n m)) (outIdx : Nat),
            extPCStepsValid allowSqrt axPC extDefs pAcc emit1 ∧
            outIdx < (extPCRun axPC extDefs pAcc emit1).length ∧
            (extPCRun axPC extDefs pAcc emit1).getD outIdx 0 = clausePoly varOf rLine ∧
            stepsRatSizeFull axPC extDefs pAcc emit1 ≤ B_step := by
          by_cases hC : ∃ idx, s = .contract idx
          · obtain ⟨idx, rfl⟩ := hC
            have hs := hval.1; simp only [resLinContractStepValid, Bool.and_eq_true] at hs
            have hidx : idx < rAcc.length := of_decide_eq_true hs.1
            cases hc : rAcc.getD idx [] with
            | nil => rw [hc] at hs; simp at hs
            | cons e₁ tl =>
                cases tl with
                | nil => rw [hc] at hs; simp at hs
                | cons e₂ r =>
                    rw [hc] at hs
                    have heq : e₁ = e₂ := (linEqEqb_eq_true_iff e₁ e₂).mp hs.2
                    subst heq
                    have ⟨hp_lt, hp_eq⟩ := hinv idx hidx
                    rw [hc, clausePoly_cons, clausePoly_cons] at hp_eq
                    have hmem : e₁ :: e₁ :: r ∈ π.lines := by
                      have hm : e₁ :: e₁ :: r ∈ rAcc := by
                        rw [← hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx,
                          Option.getD_some]
                        exact List.getElem_mem hidx
                      exact hsub_acc _ (List.mem_append_left _ hm)
                    obtain ⟨emit1, outIdx, hv1, ho1, heq1, hsz1⟩ :=
                      hcontract pAcc e₁ r (pos[idx]'(by omega)) hmem hp_lt hp_eq
                    refine ⟨emit1, outIdx, hv1, ho1, ?_, hsz1⟩
                    dsimp only [rLine, resLinContractEvalStep]; rw [hc, clausePoly_cons]; exact heq1
          · obtain ⟨emit1, outIdx, hv1, ho1, heq1, hsz1⟩ :=
              simulate_nonContract_step axioms extDefs varOf S hS1 rAcc pAcc pos hplen hinv s
                (fun idx h => hC ⟨idx, h⟩) hval.1 (fun C hC => hC_ok C (hsub_acc C hC))
            exact ⟨emit1, outIdx, hv1, ho1, heq1, le_trans hsz1 hB_ge⟩
        obtain ⟨emit1, outIdx, hemit1_val, hout_lt, hout_eq, hemit1_sz⟩ := hstep
        let pAcc1 := extPCRun axPC extDefs pAcc emit1
        let pos1 := pos ++ [outIdx]
        have hinv1 : ∀ (i : Nat) (hi : i < (rAcc ++ [rLine]).length),
            pos1[i]'(by dsimp only [pos1]; simp [hplen]; simpa using hi) < pAcc1.length ∧
            pAcc1.getD (pos1[i]'(by dsimp only [pos1]; simp [hplen]; simpa using hi)) 0 =
              clausePoly varOf ((rAcc ++ [rLine]).getD i []) := by
          intro i hi; simp only [List.length_append, List.length_singleton] at hi
          by_cases hilt : i < rAcc.length
          · have ⟨hpi, heqi⟩ := hinv i hilt
            have hp_eq : pos1[i]'(by dsimp only [pos1]; simp [hplen]; omega) = pos[i]'(by omega) := by
              dsimp only [pos1]; rw [List.getElem_append_left (by omega)]
            rw [hp_eq]
            have hle1 : pAcc.length ≤ pAcc1.length := by dsimp only [pAcc1]; rw [extPCRun_length]; omega
            refine ⟨by omega, ?_⟩
            dsimp only [pAcc1]; rw [extPCRun_getD_prefix axPC extDefs pAcc emit1 hpi]
            have hr_eq : (rAcc ++ [rLine]).getD i [] = rAcc.getD i [] := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]
            rw [hr_eq]; exact heqi
          · have hieq : i = rAcc.length := by omega
            subst hieq
            have hp_eq : pos1[rAcc.length]'(by dsimp only [pos1]; simp [hplen]) = outIdx := by
              dsimp only [pos1]; rw [List.getElem_append_right (by omega)]; simp [hplen]
            rw [hp_eq]; refine ⟨hout_lt, ?_⟩
            rw [getD_append_self]; exact hout_eq
        obtain ⟨emitRest, pos', hrest_val, hrest_sz, hp'_len, hrest_inv⟩ :=
          ih (rAcc ++ [rLine]) pAcc1 pos1 hval.2 hsub (by dsimp only [pos1]; simp [hplen]) hinv1
        refine ⟨emit1 ++ emitRest, pos',
          (extPCStepsValid_append axPC extDefs pAcc emit1 emitRest).mpr ⟨hemit1_val, hrest_val⟩,
          ?_, hp'_len, fun i hi => by rw [extPCRun_append]; exact hrest_inv i hi⟩
        rw [stepsRatSizeFull_append]; dsimp only [pAcc1] at hrest_sz
        simp only [List.length_cons, Nat.add_mul, one_mul]; omega
  obtain ⟨emit, pos', hemit_val, hemit_sz, hp'_len, hinv'⟩ :=
    hsim π.steps [] [] [] π.valid (fun _ h => h) rfl (fun _ hi => nomatch hi)
  have hnonempty : 0 < π.lines.length := by
    have hlast := π.last_empty
    cases h : π.lines with
    | nil => unfold ResLinContractProof.lines at h; rw [h] at hlast; simp at hlast
    | cons _ _ => simp
  let lastIdx := π.lines.length - 1
  have hlast_lt : lastIdx < π.lines.length := by omega
  have hp'_lines : pos'.length = π.lines.length := hp'_len
  have ⟨hpos_last_lt, hpos_last_eq⟩ := hinv' lastIdx hlast_lt
  have hlast_clause : π.lines.getD lastIdx [] = [] := by
    have hne : π.lines ≠ [] := by intro h0; rw [h0] at hnonempty; simp at hnonempty
    have hlast := π.last_empty
    change π.lines.getLast? = some [] at hlast
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
    rw [← hlast, List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlast_lt, Option.getD_some]
  rw [show resLinContractRun axioms [] π.steps = π.lines from rfl, hlast_clause, clausePoly_nil]
    at hpos_last_eq
  let pLast := pos'[lastIdx]'(by omega)
  have hpLast_lt : pLast < (extPCRun axPC extDefs [] emit).length := hpos_last_lt
  let finStep : ExtPCStep ℚ n m := .linComb pLast pLast 1 0
  have hfin_eval : extPCEvalStep axPC extDefs (extPCRun axPC extDefs [] emit) finStep =
      MvPolynomial.rename Sum.inl (MvPolynomial.C (1 : ℚ)) := by
    simp only [extPCEvalStep, finStep, pLast, hpos_last_eq, map_one, map_zero, mul_one, add_zero]
  let d : ExtPCDeriv ℚ allowSqrt axPC (MvPolynomial.C (1 : ℚ)) :=
    { numExt := m, extDefs := extDefs, extAcyclic := hacyc, steps := emit ++ [finStep]
      valid := (extPCStepsValid_append axPC extDefs [] emit [finStep]).mpr
        ⟨hemit_val, ⟨⟨hpLast_lt, hpLast_lt⟩, trivial⟩⟩
      last_eq := by rw [extPCRun_append]; simp [extPCRun, hfin_eval] }
  refine ⟨⟨1, one_ne_zero, d⟩, rfl, fun _ => HEq.rfl, fun h => h, ?_⟩
  change d.ratSizeFull ≤ _; rw [← stepsRatSizeFull_nil_acc d]
  dsimp only [d]; rw [stepsRatSizeFull_append, stepsRatSizeFull_singleton, hfin_eval]
  have h1_sz : ratPolyBitSize (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
      (MvPolynomial.C (1 : ℚ))) = 2 := by
    rw [MvPolynomial.rename_C, ratPolyBitSize_C_of_ne_zero one_ne_zero, ratBitSize_one]
  have hsc_fin : ratStepScalarSize finStep = 4 := by simp [ratStepScalarSize, finStep]
  rw [h1_sz, hsc_fin]; omega

/-! ## Section 4: Alekseev Theorem 17 (`Ext-PC_ℚ^sqrt ≥_p Res-Lin_B`) & Cor. 2 / Thm. 21 -/

/-- Index of an equation `e` inside a list `allEqs` via `findIdx` (deduplicating equal equations
automatically so equal equations share the exact same extension variable). -/
def eqVarIdx {n : Nat} (allEqs : List (LinEq ℤ n)) (e : LinEq ℤ n) : Nat :=
  allEqs.findIdx (linEqEqb e)

private theorem eqVarIdx_lt {n : Nat} {allEqs : List (LinEq ℤ n)} {e : LinEq ℤ n}
    (he : e ∈ allEqs) : eqVarIdx allEqs e < allEqs.length := by
  unfold eqVarIdx; rw [List.findIdx_lt_length]
  exact ⟨e, he, (linEqEqb_eq_true_iff e e).mpr rfl⟩

private theorem eqVarIdx_getElem {n : Nat} {allEqs : List (LinEq ℤ n)} {e : LinEq ℤ n}
    (he : e ∈ allEqs) : allEqs[eqVarIdx allEqs e]'(eqVarIdx_lt he) = e := by
  have hpred := List.findIdx_getElem (p := linEqEqb e) (xs := allEqs) (w := eqVarIdx_lt he)
  exact ((linEqEqb_eq_true_iff e _).mp hpred).symm

private theorem resLin_binarySizeLines_bounds {n : Nat} {axioms : List (LinEq ℤ n)}
    (π : ResLinContractProof ℤ axioms) :
    1 ≤ π.binarySizeLines ∧ π.steps.length ≤ π.binarySizeLines ∧
    ∀ C ∈ π.lines, C.length ≤ π.binarySizeLines ∧
      ∀ e ∈ C, linEqBinarySize e ≤ π.binarySizeLines := by
  have h1 : ∀ l : List (ResLinClause ℤ n), l.length ≤ (l.map clauseBinarySize).sum := by
    intro l; induction l with
    | nil => simp
    | cons C Cs ih => simp only [List.length_cons, List.map_cons, List.sum_cons, clauseBinarySize]; omega
  have hlen_eq : π.lines.length = π.steps.length := by
    unfold ResLinContractProof.lines; rw [resLinContractRun_length, List.length_nil, zero_add]
  have hnonempty : 0 < π.lines.length := by
    have hlast := π.last_empty
    cases h : π.lines with
    | nil => unfold ResLinContractProof.lines at h; rw [h] at hlast; simp at hlast
    | cons _ _ => simp
  have hsteps : π.steps.length ≤ π.binarySizeLines := by
    unfold ResLinContractProof.binarySizeLines; rw [← hlen_eq]; exact h1 π.lines
  refine ⟨by omega, hsteps, fun C hC => ?_⟩
  have hC_le : clauseBinarySize C ≤ π.binarySizeLines :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hC)
  have hlenC : C.length ≤ clauseBinarySize C := by
    unfold clauseBinarySize
    have haux : ∀ es : List (LinEq ℤ n), es.length ≤ (es.map linEqBinarySize).sum := by
      intro es; induction es with
      | nil => simp
      | cons e rest ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have := n_add_one_le_linEqBinarySize e; omega
    have := haux C; omega
  refine ⟨le_trans hlenC hC_le, fun e he => ?_⟩
  have he_le : linEqBinarySize e ≤ clauseBinarySize C := by
    unfold clauseBinarySize
    have h : linEqBinarySize e ≤ (C.map linEqBinarySize).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem he)
    omega
  exact le_trans he_le hC_le

/-- **Alekseev Theorem 17 (`alekseev21_thm17_extPCRat_sqrt_p_simulates_resLinB`):**
`Ext-PC_ℚ^sqrt` polynomially simulates binary `Res-Lin_B` (`ResLinContractProof ℤ axioms`) even
against uncharged line-only `Res(lin)` size `π.binarySizeLines` (with every extension variable
strictly affine in the original variables `IsSigmaPiSigma`):
`ρ.ratSizeFull ≤ 1200 * (π.binarySizeLines + 1) ^ 3`. -/
theorem alekseev21_thm17_extPCRat_sqrt_p_simulates_resLinB {n : Nat}
    {axioms : List (LinEq ℤ n)} (π : ResLinContractProof ℤ axioms) :
    ∃ ρ : ExtPCRefutation ℚ true (resLinAxiomsToExtPC axioms),
      IsSigmaPiSigma ρ.deriv.extDefs ∧
      ρ.ratSizeFull ≤ 1200 * (π.binarySizeLines + 1) ^ 3 := by
  classical
  let S := π.binarySizeLines
  have ⟨hS1, hsteps_le, hC_bds⟩ := resLin_binarySizeLines_bounds π
  let dummyEq : LinEq ℤ n := ⟨fun _ => 0, 0⟩
  let allEqs : List (LinEq ℤ n) := π.lines.flatten ++ [dummyEq]
  let m := allEqs.length
  let extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ :=
    fun k => MvPolynomial.rename Sum.inl (linEqToPoly ℚ (allEqs[k.val]'k.isLt))
  have hsps : IsSigmaPiSigma extDefs := by
    intro j; dsimp only [extDefs]; constructor
    · exact le_trans (MvPolynomial.totalDegree_rename_le Sum.inl _) (totalDegree_linEqToPoly_le_one _)
    · intro k hk
      have hsub := MvPolynomial.vars_rename (f := (Sum.inl : Fin n → Fin n ⊕ Fin m))
        (linEqToPoly ℚ (allEqs[j.val]'j.isLt)) hk
      simp only [Finset.mem_image] at hsub; obtain ⟨i, _, hi⟩ := hsub; exact Sum.inl_ne_inr hi
  let varOf : LinEq ℤ n → Fin m := fun e =>
    if h : e ∈ allEqs then ⟨eqVarIdx allEqs e, eqVarIdx_lt h⟩
    else ⟨allEqs.length - 1, by dsimp only [m, allEqs]; simp⟩
  have hvarOf_ext : ∀ C ∈ π.lines, ∀ e ∈ C,
      extDefs (varOf e) = MvPolynomial.rename Sum.inl (linEqToPoly ℚ e) := by
    intro C hC e he
    have hmem : e ∈ allEqs := List.mem_append_left _ (List.mem_flatten.mpr ⟨C, hC, he⟩)
    dsimp only [varOf, extDefs]; simp only [hmem, ↓reduceDIte]; rw [eqVarIdx_getElem hmem]
  let axPC := resLinAxiomsToExtPC axioms
  obtain ⟨ρ, _, _, hρ_sps, hρ_sz⟩ := simulate_resLin_core (allowSqrt := true) π extDefs hsps.acyclic
    varOf S (1150 * (S + 1) ^ 2) hS1 le_rfl
    (fun C hC => ⟨(hC_bds C hC).1, fun e he => ⟨hvarOf_ext C hC e he, (hC_bds C hC).2 e he⟩⟩)
    (fun pAcc e r pIdx hC_mem hp_lt hp_eq => by
      let vs := r.map fun e' => (Sum.inr (varOf e') : Fin n ⊕ Fin m)
      let t0 := PCTrace.empty true axPC extDefs pAcc
      let m1 := t0.mulVars pIdx hp_lt vs
      have h1 := t0.mulVars_spec pIdx hp_lt vs
      let targetP := MvPolynomial.X (Sum.inr (varOf e)) * clausePoly varOf r
      have hsq : targetP ^ 2 = m1.1.acc.getD m1.2 0 := by
        rw [h1.2.2.1, PCTrace.empty_acc, hp_eq, ← clausePoly_eq_prodX]; dsimp only [targetP]; ring
      let i2 := m1.1.acc.length
      let t2 := m1.1.snoc (.sqrt m1.2 targetP) ⟨rfl, h1.2.1, hsq⟩
      have h2 := m1.1.snoc_spec (.sqrt m1.2 targetP) ⟨rfl, h1.2.1, hsq⟩
      refine ⟨t2.steps, i2, t2.valid, h2.2.1, ?_, ?_⟩
      · change t2.acc.getD i2 0 = _; rw [h2.2.2.1]; rfl
      · change t2.cost ≤ _
        rw [h2.2.2.2.2, h1.2.2.2.2, PCTrace.empty_cost, PCTrace.empty_acc, hp_eq]
        have hlen_r : vs.length ≤ S := by
          dsimp only [vs]; rw [List.length_map]
          have hle := (hC_bds _ hC_mem).1; simp only [List.length_cons] at hle; omega
        have hp_sz : ratPolyBitSize (MvPolynomial.X (Sum.inr (varOf e)) *
            (MvPolynomial.X (Sum.inr (varOf e)) * clausePoly varOf r)) = 2 := by
          rw [ratPolyBitSize_X_mul, ratPolyBitSize_X_mul, ratPolyBitSize_clausePoly]
        have ht_sz : ratPolyBitSize targetP = 2 := by
          dsimp only [targetP]; rw [ratPolyBitSize_X_mul, ratPolyBitSize_clausePoly]
        have hS_le_sq : S ≤ (S + 1) ^ 2 := by
          have h := Nat.le_mul_of_pos_right (S + 1) (by omega : 1 ≤ S + 1); rw [sq]; omega
        have h1_le_sq : 1 ≤ (S + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
        simp only [extPCEvalStep, ratStepScalarSize, hp_sz, ht_sz]; omega)
  refine ⟨ρ, hρ_sps hsps, ?_⟩
  have h1 : π.steps.length * (1150 * (S + 1) ^ 2) ≤ S * (1150 * (S + 1) ^ 2) :=
    Nat.mul_le_mul_right _ hsteps_le
  have h2 : S * (1150 * (S + 1) ^ 2) + 6 ≤ 1200 * (S + 1) ^ 3 := by
    have ha : S * (1150 * (S + 1) ^ 2) ≤ (S + 1) * (1150 * (S + 1) ^ 2) :=
      Nat.mul_le_mul_right _ (Nat.le_succ S)
    have hb : (S + 1) * (1150 * (S + 1) ^ 2) = 1150 * (S + 1) ^ 3 := by ring
    have hc : 1 ≤ (S + 1) ^ 3 := Nat.one_le_pow 3 (S + 1) (by omega)
    omega
  exact le_trans hρ_sz (le_trans (Nat.add_le_add_right h1 6) h2)

private theorem le_of_cube_le_cube {a b : Nat} (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  by_contra hlt
  have h1 : b ^ 3 < a ^ 3 := Nat.pow_lt_pow_left (Nat.lt_of_not_ge hlt) (by norm_num)
  omega

private def castRefutationAxioms {allowSqrt : Bool} {n : Nat}
    {ax₁ ax₂ : List (MvPolynomial (Fin n) ℚ)} (h : ax₁ = ax₂)
    (ρ : ExtPCRefutation ℚ allowSqrt ax₁) : ExtPCRefutation ℚ allowSqrt ax₂ := by
  subst h; exact ρ

private theorem castRefutationAxioms_ratSizeFull {allowSqrt : Bool} {n : Nat}
    {ax₁ ax₂ : List (MvPolynomial (Fin n) ℚ)} (h : ax₁ = ax₂)
    (ρ : ExtPCRefutation ℚ allowSqrt ax₁) :
    (castRefutationAxioms h ρ).ratSizeFull = ρ.ratSizeFull := by
  subst h; rfl

/-- **Alekseev Corollary 2 / Theorem 21 (`alekseev21_cor2_thm21_resLinB_bvp_exp_lb`):**
For EVERY `n ≥ 1` and EVERY binary `Res-Lin_B` refutation `π : ResLinContractProof ℤ [bvpLinEq n]`
of the Binary Value Principle `BVP_n`:
1. `2 ^ (n - 1) ≤ 1200 * (π.binarySizeLines + 1) ^ 3`,
2. `2 ^ ((n - 1) / 3) ≤ 11 * (π.binarySizeLines + 1)`,
3. `2 ^ (n - 1) ≤ 1200 * (π.binarySizeFull + 1) ^ 3` and
   `2 ^ ((n - 1) / 3) ≤ 11 * (π.binarySizeFull + 1)`. -/
theorem alekseev21_cor2_thm21_resLinB_bvp_exp_lb {n : Nat} (hn : 1 ≤ n)
    (π : ResLinContractProof ℤ [bvpLinEq n]) :
    2 ^ (n - 1) ≤ 1200 * (π.binarySizeLines + 1) ^ 3 ∧
    2 ^ ((n - 1) / 3) ≤ 11 * (π.binarySizeLines + 1) ∧
    2 ^ (n - 1) ≤ 1200 * (π.binarySizeFull + 1) ^ 3 ∧
    2 ^ ((n - 1) / 3) ≤ 11 * (π.binarySizeFull + 1) := by
  obtain ⟨ρ, _, hρ_sz⟩ := alekseev21_thm17_extPCRat_sqrt_p_simulates_resLinB π
  let ρ' := castRefutationAxioms (resLinAxiomsToExtPC_bvp n) ρ
  have hlb := (alekseev21_thm11_extPCRat_sqrt_bvp_lb hn ρ').1
  rw [castRefutationAxioms_ratSizeFull] at hlb
  have h1 : 2 ^ (n - 1) ≤ 1200 * (π.binarySizeLines + 1) ^ 3 := le_trans hlb hρ_sz
  have h2 : 2 ^ ((n - 1) / 3) ≤ 11 * (π.binarySizeLines + 1) := by
    apply le_of_cube_le_cube
    calc (2 ^ ((n - 1) / 3)) ^ 3 = 2 ^ (3 * ((n - 1) / 3)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 1200 * (π.binarySizeLines + 1) ^ 3 := h1
      _ ≤ 1331 * (π.binarySizeLines + 1) ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      _ = (11 * (π.binarySizeLines + 1)) ^ 3 := by ring
  have hmono := (resLinContract_size_monotone π).1
  exact ⟨h1, h2, le_trans h1 (Nat.mul_le_mul_left 1200 (Nat.pow_le_pow_left (by omega) 3)),
    le_trans h2 (Nat.mul_le_mul_left 11 (by omega))⟩

/-- **Direct Lower Bound on Live `AGHTPositivstellensatzResLinCore.ResLinProof` (`BVP_n`):**
Applies Corollary 2 / Theorem 21 verbatim to the live `ResLinProof ℤ [bvpLinEq n]` formalization
via `resLinProofToContract`. -/
theorem alekseev21_aght_resLin_bvp_exp_lb {n : Nat} (hn : 1 ≤ n)
    (π : ResLinProof ℤ [bvpLinEq n]) :
    2 ^ (n - 1) ≤ 1200 * ((resLinProofToContract π).binarySizeLines + 1) ^ 3 ∧
    2 ^ ((n - 1) / 3) ≤ 11 * ((resLinProofToContract π).binarySizeLines + 1) ∧
    2 ^ (n - 1) ≤ 1200 * ((resLinProofToContract π).binarySizeFull + 1) ^ 3 ∧
    2 ^ ((n - 1) / 3) ≤ 11 * ((resLinProofToContract π).binarySizeFull + 1) :=
  alekseev21_cor2_thm21_resLinB_bvp_exp_lb hn (resLinProofToContract π)

/-! ## Section 5: Self-Contained `O(ab)` DP Grid for Alekseev Lemma 20 (`ΣΠΣ-PC_ℚ`) -/

/-- Variable list `x_off, x_{off+1}, ..., x_{off+len-1}` via a total `Nat → Fin m` map (zero `attach`). -/
def rangeExtVars {n m : Nat} (vMap : Nat → Fin m) (off len : Nat) : List (Fin n ⊕ Fin m) :=
  (List.range len).map fun d => Sum.inr (vMap (off + d))

/-- Length of `rangeExtVars vMap off len` equals `len`. -/
@[simp] theorem rangeExtVars_length {n m : Nat} (vMap : Nat → Fin m) (off len : Nat) :
    (rangeExtVars (n := n) vMap off len).length = len := by
  simp [rangeExtVars]

/-- Splitting `rangeExtVars` at the back (`len + 1`). -/
theorem rangeExtVars_prod_succ_right {n m : Nat} (vMap : Nat → Fin m) (off len : Nat) :
    ((rangeExtVars (n := n) vMap off (len + 1)).map (MvPolynomial.X (R := ℚ))).prod =
      (MvPolynomial.X (Sum.inr (vMap (off + len))) : MvPolynomial (Fin n ⊕ Fin m) ℚ) *
        ((rangeExtVars (n := n) vMap off len).map (MvPolynomial.X (R := ℚ))).prod := by
  unfold rangeExtVars
  rw [List.range_succ, List.map_append, List.map_append, List.prod_append, mul_comm]; simp

/-- Splitting `rangeExtVars` at the front (`len + 1`). -/
theorem rangeExtVars_prod_succ_left {n m : Nat} (vMap : Nat → Fin m) (off len : Nat) :
    ((rangeExtVars (n := n) vMap off (len + 1)).map (MvPolynomial.X (R := ℚ))).prod =
      (MvPolynomial.X (Sum.inr (vMap off)) : MvPolynomial (Fin n ⊕ Fin m) ℚ) *
        ((rangeExtVars (n := n) vMap (off + 1) len).map (MvPolynomial.X (R := ℚ))).prod := by
  induction len with
  | zero => simp [rangeExtVars]
  | succ k ih =>
      rw [rangeExtVars_prod_succ_right, ih, rangeExtVars_prod_succ_right]
      have hidx : off + (k + 1) = off + 1 + k := by omega
      rw [hidx]; ring

/-- Concatenating adjacent `rangeExtVars` ranges. -/
theorem rangeExtVars_prod_add {n m : Nat} (vMap : Nat → Fin m) (off l₁ l₂ : Nat) :
    ((rangeExtVars (n := n) vMap off (l₁ + l₂)).map (MvPolynomial.X (R := ℚ))).prod =
      ((rangeExtVars (n := n) vMap off l₁).map (MvPolynomial.X (R := ℚ))).prod *
        ((rangeExtVars (n := n) vMap (off + l₁) l₂).map (MvPolynomial.X (R := ℚ))).prod := by
  induction l₂ with
  | zero => simp [rangeExtVars]
  | succ k ih =>
      rw [← Nat.add_assoc, rangeExtVars_prod_succ_right, ih, rangeExtVars_prod_succ_right]
      have hidx : off + (l₁ + k) = off + l₁ + k := by omega
      rw [hidx]; ring

-- DP target polynomial `G(i, j) = (∏_{r=i}^a x_r) * (∏_{s=j}^b y_s) * (∏_{k=0}^{i+j-2} z_k)`.
private noncomputable def dpPoly {n m : Nat} (a b : Nat) (xVar yVar zVar : Nat → Fin m)
    (i j : Nat) : MvPolynomial (Fin n ⊕ Fin m) ℚ :=
  ((rangeExtVars (n := n) xVar i (a + 1 - i)).map MvPolynomial.X).prod *
  ((rangeExtVars (n := n) yVar j (b + 1 - j)).map MvPolynomial.X).prod *
  ((rangeExtVars (n := n) zVar 0 (i + j - 1)).map MvPolynomial.X).prod

/-- **Alekseev Lemma 20 (100%-Self-Contained `O(ab)` DP Grid in `ΣΠΣ-PC_ℚ`,
`alekseev21_lem20_sum_product_dp`):**
Given `X = ∏_{r=0}^a x_r` (`x_r = A - r`) and `Y = ∏_{s=0}^b y_s` (`y_s = B - s`), derives
`Z = ∏_{k=0}^{a+b} z_k` (`z_k = A + B - k`) in square-root-free `Ext-PC_ℚ` (`allowSqrt = false`)
using the exact relation `z_{i+j} - x_i - y_j = (z_{i+j} - (A + B - (i + j))) - (x_i - (A - i))
- (y_j - (B - j))` and an `(a + 1) × (b + 1)` dynamic-programming grid of `≤ 3`-monomial `±1`
intermediate polynomials, with total `stepsRatSizeFull` polynomial in `(a, b, Size(A), Size(B))`. -/
theorem alekseev21_lem20_sum_product_dp {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) ℚ))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ)
    (A B : MvPolynomial (Fin n ⊕ Fin m) ℚ) (a b : Nat)
    (xVar yVar zVar : Nat → Fin m)
    (hxDef : ∀ r ≤ a, extDefs (xVar r) = A - MvPolynomial.C (r : ℚ))
    (hyDef : ∀ s ≤ b, extDefs (yVar s) = B - MvPolynomial.C (s : ℚ))
    (hzDef : ∀ k ≤ a + b, extDefs (zVar k) = (A + B) - MvPolynomial.C (k : ℚ))
    (acc : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)) (idxX idxY : Nat)
    (hidxX : idxX < acc.length) (hidxY : idxY < acc.length)
    (hX : acc.getD idxX 0 = ((rangeExtVars (n := n) xVar 0 (a + 1)).map MvPolynomial.X).prod)
    (hY : acc.getD idxY 0 = ((rangeExtVars (n := n) yVar 0 (b + 1)).map MvPolynomial.X).prod) :
    ∃ (emit : List (ExtPCStep ℚ n m)) (outIdx : Nat),
      extPCStepsValid false axioms extDefs acc emit ∧
      outIdx < (extPCRun axioms extDefs acc emit).length ∧
      (extPCRun axioms extDefs acc emit).getD outIdx 0 =
        ((rangeExtVars (n := n) zVar 0 (a + b + 1)).map MvPolynomial.X).prod ∧
      stepsRatSizeFull axioms extDefs acc emit ≤
        (a + 2) * (b + 2) * (80 * (ratPolyBitSize A + ratPolyBitSize B + a + b + 4)) := by
  let cellCost := 80 * (ratPolyBitSize A + ratPolyBitSize B + a + b + 4)
  have hnat_bits : ∀ k : Nat, ratBitSize (k : ℚ) ≤ k + 2 := by
    intro k; have h1 : (k : ℚ) = ((k : ℤ) : ℚ) := by norm_cast
    rw [h1, ratBitSize_intCast]
    have h2 := intBitSize_le_natAbs_add_one (k : ℤ); simp only [Int.natAbs_natCast] at h2; omega
  -- Single DP cell step: `G(i, j + 1)` and `G(i + 1, j)` ⊢ `G(i + 1, j + 1)` in cost `≤ cellCost`.
  have hcell : ∀ (curAcc : List (MvPolynomial (Fin n ⊕ Fin m) ℚ))
      (i j : Nat) (hi : i ≤ a) (hj : j ≤ b) (upIdx leftIdx : Nat),
      upIdx < curAcc.length → leftIdx < curAcc.length →
      curAcc.getD upIdx 0 = dpPoly (n := n) a b xVar yVar zVar i (j + 1) →
      curAcc.getD leftIdx 0 = dpPoly (n := n) a b xVar yVar zVar (i + 1) j →
      ∃ (emitC : List (ExtPCStep ℚ n m)) (newIdx : Nat),
        extPCStepsValid false axioms extDefs curAcc emitC ∧
        newIdx < (extPCRun axioms extDefs curAcc emitC).length ∧
        (extPCRun axioms extDefs curAcc emitC).getD newIdx 0 =
          dpPoly (n := n) a b xVar yVar zVar (i + 1) (j + 1) ∧
        stepsRatSizeFull axioms extDefs curAcc emitC ≤ cellCost := by
    intro curAcc i j hi hj upIdx leftIdx hup_lt hleft_lt hup_eq hleft_eq
    let xi : MvPolynomial (Fin n ⊕ Fin m) ℚ := MvPolynomial.X (Sum.inr (xVar i))
    let yj : MvPolynomial (Fin n ⊕ Fin m) ℚ := MvPolynomial.X (Sum.inr (yVar j))
    let zij : MvPolynomial (Fin n ⊕ Fin m) ℚ := MvPolynomial.X (Sum.inr (zVar (i + j)))
    let t0 := PCTrace.empty false axioms extDefs curAcc
    have hl0 : t0.acc.length = curAcc.length := rfl
    let i1 := t0.acc.length; let t1 := t0.snoc (.extAxiom (xVar i)) trivial
    obtain ⟨hl1, hi1, hget1, hold1, hc1⟩ := t0.snoc_spec (.extAxiom (xVar i)) trivial t1
    let i2 := t1.acc.length; let t2 := t1.snoc (.extAxiom (yVar j)) trivial
    obtain ⟨hl2, hi2, hget2, hold2, hc2⟩ := t1.snoc_spec (.extAxiom (yVar j)) trivial t2
    let i3 := t2.acc.length; let t3 := t2.snoc (.extAxiom (zVar (i + j))) trivial
    obtain ⟨hl3, hi3, hget3, hold3, hc3⟩ := t2.snoc_spec (.extAxiom (zVar (i + j))) trivial t3
    have hi1_3 : i1 < t3.acc.length := by omega
    have hi2_3 : i2 < t3.acc.length := by omega
    let i4 := t3.acc.length; let t4 := t3.snoc (.linComb i1 i2 1 1) ⟨hi1_3, hi2_3⟩
    obtain ⟨hl4, hi4, hget4, hold4, hc4⟩ := t3.snoc_spec (.linComb i1 i2 1 1) ⟨hi1_3, hi2_3⟩ t4
    have hi3_4 : i3 < t4.acc.length := by omega
    let i5 := t4.acc.length; let t5 := t4.snoc (.linComb i3 i4 1 (-1)) ⟨hi3_4, hi4⟩
    obtain ⟨hl5, hi5, hget5, hold5, hc5⟩ := t4.snoc_spec (.linComb i3 i4 1 (-1)) ⟨hi3_4, hi4⟩ t5
    let varsC : List (Fin n ⊕ Fin m) :=
      rangeExtVars xVar (i + 1) (a + 1 - (i + 1)) ++
      rangeExtVars yVar (j + 1) (b + 1 - (j + 1)) ++
      rangeExtVars zVar 0 (i + j)
    let m6 := t5.mulVars i5 hi5 varsC; let t6 := m6.1; let i6 := m6.2
    obtain ⟨hl6, hi6, hget6, hold6, hc6⟩ := t5.mulVars_spec i5 hi5 varsC t6 i6
    have hup_6 : upIdx < t6.acc.length := by omega
    let i7 := t6.acc.length; let t7 := t6.snoc (.linComb i6 upIdx 1 1) ⟨hi6, hup_6⟩
    obtain ⟨hl7, hi7, hget7, hold7, hc7⟩ := t6.snoc_spec (.linComb i6 upIdx 1 1) ⟨hi6, hup_6⟩ t7
    have hleft_7 : leftIdx < t7.acc.length := by omega
    let i8 := t7.acc.length; let t8 := t7.snoc (.linComb i7 leftIdx 1 1) ⟨hi7, hleft_7⟩
    obtain ⟨_, hi8, hget8, _, hc8⟩ := t7.snoc_spec (.linComb i7 leftIdx 1 1) ⟨hi7, hleft_7⟩ t8
    let q1 := xi - (A - MvPolynomial.C (i : ℚ))
    let q2 := yj - (B - MvPolynomial.C (j : ℚ))
    let q3 := zij - ((A + B) - MvPolynomial.C ((i + j : Nat) : ℚ))
    let q4 := xi + yj - ((A + B) - MvPolynomial.C ((i + j : Nat) : ℚ))
    let q5 := zij - xi - yj
    have he1 : extPCEvalStep axioms extDefs t0.acc (.extAxiom (xVar i)) = q1 := by
      simp [extPCEvalStep, extAxiomPoly, hxDef i hi, q1, xi]
    have he2 : extPCEvalStep axioms extDefs t1.acc (.extAxiom (yVar j)) = q2 := by
      simp [extPCEvalStep, extAxiomPoly, hyDef j hj, q2, yj]
    have he3 : extPCEvalStep axioms extDefs t2.acc (.extAxiom (zVar (i + j))) = q3 := by
      simp [extPCEvalStep, extAxiomPoly, hzDef (i + j) (by omega), q3, zij]
    have hv1_3 : t3.acc.getD i1 0 = q1 := by
      rw [hold3 (by omega), hold2 hi1, hget1, he1]
    have hv2_3 : t3.acc.getD i2 0 = q2 := by rw [hold3 hi2, hget2, he2]
    have hv3_3 : t3.acc.getD i3 0 = q3 := by rw [hget3, he3]
    have he4 : extPCEvalStep axioms extDefs t3.acc (.linComb i1 i2 1 1) = q4 := by
      simp only [extPCEvalStep, hv1_3, hv2_3, map_one, one_mul, q1, q2, q4, Nat.cast_add, map_add]
      ring
    have hv3_4 : t4.acc.getD i3 0 = q3 := by rw [hold4 hi3, hv3_3]
    have hv4_4 : t4.acc.getD i4 0 = q4 := by rw [hget4, he4]
    have he5 : extPCEvalStep axioms extDefs t4.acc (.linComb i3 i4 1 (-1)) = q5 := by
      simp only [extPCEvalStep, hv3_4, hv4_4, map_one, one_mul, map_neg, q3, q4, q5]; ring
    have hv5 : t5.acc.getD i5 0 = q5 := by rw [hget5, he5]
    let polyC : MvPolynomial (Fin n ⊕ Fin m) ℚ := (varsC.map MvPolynomial.X).prod
    have hC_eq : polyC =
        ((rangeExtVars (n := n) xVar (i + 1) (a + 1 - (i + 1))).map MvPolynomial.X).prod *
        ((rangeExtVars (n := n) yVar (j + 1) (b + 1 - (j + 1))).map MvPolynomial.X).prod *
        ((rangeExtVars (n := n) zVar 0 (i + j)).map MvPolynomial.X).prod := by
      dsimp only [polyC, varsC]; simp [mul_assoc]
    have hup_prod : dpPoly (n := n) a b xVar yVar zVar i (j + 1) = xi * polyC := by
      unfold dpPoly
      have h1' : a + 1 - i = (a + 1 - (i + 1)) + 1 := by omega
      have h2' : i + (j + 1) - 1 = i + j := by omega
      rw [h1', h2', rangeExtVars_prod_succ_left, hC_eq]; ring
    have hleft_prod : dpPoly (n := n) a b xVar yVar zVar (i + 1) j = yj * polyC := by
      unfold dpPoly
      have h1' : b + 1 - j = (b + 1 - (j + 1)) + 1 := by omega
      have h2' : (i + 1) + j - 1 = i + j := by omega
      rw [h1', h2', rangeExtVars_prod_succ_left, hC_eq]; ring
    have hnew_prod : dpPoly (n := n) a b xVar yVar zVar (i + 1) (j + 1) = zij * polyC := by
      unfold dpPoly
      have h2' : (i + 1) + (j + 1) - 1 = (i + j) + 1 := by omega
      rw [h2', rangeExtVars_prod_succ_right, Nat.zero_add, hC_eq]; ring
    have hv6 : t6.acc.getD i6 0 = polyC * q5 := by rw [hget6, hv5]
    have hvup_6 : t6.acc.getD upIdx 0 = xi * polyC := by
      rw [hold6 (by omega), hold5 (by omega), hold4 (by omega),
        hold3 (by omega), hold2 (by omega), hold1 (by omega), PCTrace.empty_acc, hup_eq, hup_prod]
    have hvleft_7 : t7.acc.getD leftIdx 0 = yj * polyC := by
      rw [hold7 (by omega), hold6 (by omega), hold5 (by omega),
        hold4 (by omega), hold3 (by omega), hold2 (by omega),
        hold1 (by omega), PCTrace.empty_acc, hleft_eq, hleft_prod]
    have he7 : extPCEvalStep axioms extDefs t6.acc (.linComb i6 upIdx 1 1) = (zij - yj) * polyC := by
      simp only [extPCEvalStep, hv6, hvup_6, map_one, one_mul, q5]; ring
    have hv7 : t7.acc.getD i7 0 = (zij - yj) * polyC := by rw [hget7, he7]
    have he8 : extPCEvalStep axioms extDefs t7.acc (.linComb i7 leftIdx 1 1) = zij * polyC := by
      simp only [extPCEvalStep, hv7, hvleft_7, map_one, one_mul]; ring
    refine ⟨t8.steps, i8, t8.valid, hi8, ?_, ?_⟩
    · change t8.acc.getD i8 0 = _; rw [hget8, he8, hnew_prod]
    · change t8.cost ≤ _
      rw [hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1, PCTrace.empty_cost, he1, he2, he3, he4, he5,
        hv5, he7, he8]
      have hq5_sz : ratPolyBitSize q5 ≤ 42 := by
        dsimp only [q5]
        have h1' := ratPolyBitSize_sub_le zij xi; rw [ratPolyBitSize_X, ratPolyBitSize_X] at h1'
        have h2' := ratPolyBitSize_sub_le (zij - xi) yj; rw [ratPolyBitSize_X] at h2'; omega
      have hq1_sz : ratPolyBitSize q1 ≤ 9 * ratPolyBitSize A + 9 * i + 24 := by
        dsimp only [q1]
        have h1' := ratPolyBitSize_sub_le A (MvPolynomial.C (i : ℚ))
        have hc := le_trans (ratPolyBitSize_C_le (σ := Fin n ⊕ Fin m) (i : ℚ)) (hnat_bits i)
        have h2' := ratPolyBitSize_sub_le xi (A - MvPolynomial.C (i : ℚ))
        rw [ratPolyBitSize_X] at h2'; omega
      have hq2_sz : ratPolyBitSize q2 ≤ 9 * ratPolyBitSize B + 9 * j + 24 := by
        dsimp only [q2]
        have h1' := ratPolyBitSize_sub_le B (MvPolynomial.C (j : ℚ))
        have hc := le_trans (ratPolyBitSize_C_le (σ := Fin n ⊕ Fin m) (j : ℚ)) (hnat_bits j)
        have h2' := ratPolyBitSize_sub_le yj (B - MvPolynomial.C (j : ℚ))
        rw [ratPolyBitSize_X] at h2'; omega
      have hAB_sz : ratPolyBitSize ((A + B) - MvPolynomial.C ((i + j : Nat) : ℚ)) ≤
          9 * (ratPolyBitSize A + ratPolyBitSize B) + 3 * (i + j) + 6 := by
        have h1' := ratPolyBitSize_add_le A B
        have hc := le_trans (ratPolyBitSize_C_le (σ := Fin n ⊕ Fin m) ((i + j : Nat) : ℚ))
          (hnat_bits (i + j))
        have h2' := ratPolyBitSize_sub_le (A + B) (MvPolynomial.C ((i + j : Nat) : ℚ)); omega
      have hq3_sz : ratPolyBitSize q3 ≤ 27 * (ratPolyBitSize A + ratPolyBitSize B) +
          9 * (i + j) + 24 := by
        dsimp only [q3]
        have h := ratPolyBitSize_sub_le zij ((A + B) - MvPolynomial.C ((i + j : Nat) : ℚ))
        rw [ratPolyBitSize_X] at h; omega
      have hq4_sz : ratPolyBitSize q4 ≤ 27 * (ratPolyBitSize A + ratPolyBitSize B) +
          9 * (i + j) + 54 := by
        dsimp only [q4]
        have hxy := ratPolyBitSize_add_le xi yj; rw [ratPolyBitSize_X, ratPolyBitSize_X] at hxy
        have h := ratPolyBitSize_sub_le (xi + yj) ((A + B) - MvPolynomial.C ((i + j : Nat) : ℚ))
        omega
      have hvarsC_len : varsC.length = a + b := by
        dsimp only [varsC]; simp only [List.length_append, rangeExtVars_length]; omega
      have hmid_sz : ratPolyBitSize ((zij - yj) * polyC) ≤ 12 := by
        dsimp only [polyC]; rw [mul_comm, ratPolyBitSize_prodX_mul]
        have h := ratPolyBitSize_sub_le zij yj; rw [ratPolyBitSize_X, ratPolyBitSize_X] at h; exact h
      have hfin_sz : ratPolyBitSize (zij * polyC) = 2 := by
        dsimp only [zij, polyC]; rw [ratPolyBitSize_X_mul, ratPolyBitSize_prodX]
      rw [hvarsC_len, hfin_sz]
      have hmul_bd : (a + b) * ratPolyBitSize q5 ≤ 42 * (a + b) := by
        have h := Nat.mul_le_mul_left (a + b) hq5_sz; rw [mul_comm (a + b) 42] at h; exact h
      simp only [ratStepScalarSize, ratBitSize_one, ratBitSize_neg, cellCost]
      omega
  -- Base row `i = 0`: derive `G(0, j + 1)` for `j = 0 .. b` from `idxX` (`b` mulVars each).
  have hbaseRow : ∀ (k : Nat) (hk : k ≤ b + 1),
      ∃ (emit0 : List (ExtPCStep ℚ n m)) (row : List Nat),
        extPCStepsValid false axioms extDefs acc emit0 ∧
        stepsRatSizeFull axioms extDefs acc emit0 ≤ k * (2 * b) ∧
        ∃ hrlen : row.length = k,
          ∀ (j : Nat) (hj : j < k),
            row[j]'(by omega) < (extPCRun axioms extDefs acc emit0).length ∧
            (extPCRun axioms extDefs acc emit0).getD (row[j]'(by omega)) 0 =
              dpPoly (n := n) a b xVar yVar zVar 0 (j + 1) := by
    intro k; induction k with
    | zero => intro _; exact ⟨[], [], trivial, by simp, rfl, fun _ hj => nomatch hj⟩
    | succ k' ih =>
        intro hk
        obtain ⟨emit0, row0, hval0, hsz0, hrlen0, hinv0⟩ := ih (by omega)
        let curAcc := extPCRun axioms extDefs acc emit0
        have hidxX' : idxX < curAcc.length := by dsimp only [curAcc]; rw [extPCRun_length]; omega
        have hX' : curAcc.getD idxX 0 =
            ((rangeExtVars (n := n) xVar 0 (a + 1)).map MvPolynomial.X).prod := by
          dsimp only [curAcc]; rw [extPCRun_getD_prefix axioms extDefs acc emit0 hidxX, hX]
        let vs : List (Fin n ⊕ Fin m) :=
          rangeExtVars yVar (k' + 1) (b + 1 - (k' + 1)) ++ rangeExtVars zVar 0 k'
        let mulR := emitMulVars curAcc.length idxX vs
        have hmul := emitMulVars_spec (allowSqrt := false) axioms extDefs vs curAcc idxX hidxX'
        let nextAcc := extPCRun axioms extDefs curAcc mulR.1
        refine ⟨emit0 ++ mulR.1, row0 ++ [mulR.2],
          (extPCStepsValid_append axioms extDefs acc emit0 mulR.1).mpr ⟨hval0, hmul.2.1⟩, ?_,
          by simp [hrlen0], ?_⟩
        · rw [stepsRatSizeFull_append]
          change stepsRatSizeFull axioms extDefs acc emit0 +
            stepsRatSizeFull axioms extDefs curAcc mulR.1 ≤ _
          rw [hmul.2.2.2.2, hX', ratPolyBitSize_prodX]
          have hvlen : vs.length = b := by
            dsimp only [vs]; rw [List.length_append, rangeExtVars_length, rangeExtVars_length]; omega
          rw [hvlen, Nat.succ_mul]; omega
        · intro j hj; rw [extPCRun_append]
          by_cases hlt : j < k'
          · rw [List.getElem_append_left (by omega)]
            have ⟨h1, h2⟩ := hinv0 j hlt
            have hle : curAcc.length ≤ nextAcc.length := by
              dsimp only [nextAcc]; rw [extPCRun_length (acc := curAcc)]; omega
            exact ⟨lt_of_lt_of_le h1 hle,
              by rw [extPCRun_getD_prefix axioms extDefs curAcc mulR.1 h1]; exact h2⟩
          · have hjeq : j = k' := by omega
            subst hjeq
            rw [List.getElem_append_right (by omega)]; simp only [hrlen0, Nat.sub_self, List.getElem_cons_zero]
            refine ⟨hmul.2.2.1, ?_⟩
            change nextAcc.getD mulR.2 0 = _
            dsimp only [nextAcc, mulR]; rw [hmul.2.2.2.1, hX']
            unfold dpPoly; dsimp only [vs]
            simp only [List.map_append, List.prod_append, Nat.sub_zero, Nat.zero_add,
              Nat.add_sub_cancel]; ring
  -- Row transition `i → i + 1` (`0 ≤ i ≤ a`).
  have hrowStep : ∀ (curAcc : List (MvPolynomial (Fin n ⊕ Fin m) ℚ))
      (i : Nat) (hi : i ≤ a) (prevRow : List Nat) (hpr_len : prevRow.length = b + 1),
      idxY < curAcc.length →
      curAcc.getD idxY 0 = ((rangeExtVars (n := n) yVar 0 (b + 1)).map MvPolynomial.X).prod →
      (∀ (j : Nat) (hj : j < b + 1),
        prevRow[j]'(by omega) < curAcc.length ∧
        curAcc.getD (prevRow[j]'(by omega)) 0 = dpPoly (n := n) a b xVar yVar zVar i (j + 1)) →
      ∃ (emitR : List (ExtPCStep ℚ n m)) (newRow : List Nat),
        extPCStepsValid false axioms extDefs curAcc emitR ∧
        stepsRatSizeFull axioms extDefs curAcc emitR ≤ 2 * a + (b + 1) * cellCost ∧
        ∃ hnr_len : newRow.length = b + 1,
          ∀ (j : Nat) (hj : j < b + 1),
            newRow[j]'(by omega) < (extPCRun axioms extDefs curAcc emitR).length ∧
            (extPCRun axioms extDefs curAcc emitR).getD (newRow[j]'(by omega)) 0 =
              dpPoly (n := n) a b xVar yVar zVar (i + 1) (j + 1) := by
    intro curAcc i hi prevRow hpr_len hidxY' hY' hprev
    let vs0 : List (Fin n ⊕ Fin m) :=
      rangeExtVars xVar (i + 1) (a + 1 - (i + 1)) ++ rangeExtVars zVar 0 i
    let mul0 := emitMulVars curAcc.length idxY vs0
    have hmul0 := emitMulVars_spec (allowSqrt := false) axioms extDefs vs0 curAcc idxY hidxY'
    let acc0 := extPCRun axioms extDefs curAcc mul0.1
    have hleft0_eq : acc0.getD mul0.2 0 = dpPoly (n := n) a b xVar yVar zVar (i + 1) 0 := by
      dsimp only [acc0, mul0]; rw [hmul0.2.2.2.1, hY']; unfold dpPoly; dsimp only [vs0]
      simp only [List.map_append, List.prod_append, Nat.sub_zero, Nat.add_zero,
        Nat.add_sub_cancel]; ring
    have hsweep : ∀ (k : Nat) (hk : k ≤ b + 1),
        ∃ (emitS : List (ExtPCStep ℚ n m)) (rowS : List Nat) (curLeft : Nat),
          extPCStepsValid false axioms extDefs acc0 emitS ∧
          stepsRatSizeFull axioms extDefs acc0 emitS ≤ k * cellCost ∧
          curLeft < (extPCRun axioms extDefs acc0 emitS).length ∧
          (extPCRun axioms extDefs acc0 emitS).getD curLeft 0 =
            dpPoly (n := n) a b xVar yVar zVar (i + 1) k ∧
          ∃ hrs_len : rowS.length = k,
            ∀ (j : Nat) (hj : j < k),
              rowS[j]'(by omega) < (extPCRun axioms extDefs acc0 emitS).length ∧
              (extPCRun axioms extDefs acc0 emitS).getD (rowS[j]'(by omega)) 0 =
                dpPoly (n := n) a b xVar yVar zVar (i + 1) (j + 1) := by
      intro k; induction k with
      | zero =>
          intro _
          exact ⟨[], [], mul0.2, trivial, by simp, hmul0.2.2.1, hleft0_eq, rfl,
            fun _ hj => nomatch hj⟩
      | succ k' ih =>
          intro hk
          obtain ⟨emitS, rowS, curLeft, hvalS, hszS, hleft_lt, hleft_eq, hrs_len, hinvS⟩ :=
            ih (by omega)
          let accS := extPCRun axioms extDefs acc0 emitS
          have hup_orig := hprev k' (by omega)
          have hup_lt : prevRow[k']'(by omega) < accS.length := by
            dsimp only [accS, acc0]; rw [extPCRun_length, extPCRun_length]; omega
          have hup_eq : accS.getD (prevRow[k']'(by omega)) 0 =
              dpPoly (n := n) a b xVar yVar zVar i (k' + 1) := by
            dsimp only [accS, acc0]
            rw [extPCRun_getD_prefix axioms extDefs acc0 emitS (by rw [extPCRun_length]; omega),
              extPCRun_getD_prefix axioms extDefs curAcc mul0.1 hup_orig.1, hup_orig.2]
          obtain ⟨emitC, newIdx, hvalC, hnew_lt, hnew_eq, hszC⟩ :=
            hcell accS i k' hi (by omega) (prevRow[k']'(by omega)) curLeft
              hup_lt hleft_lt hup_eq hleft_eq
          refine ⟨emitS ++ emitC, rowS ++ [newIdx], newIdx,
            (extPCStepsValid_append axioms extDefs acc0 emitS emitC).mpr ⟨hvalS, hvalC⟩, ?_,
            by rw [extPCRun_append]; exact hnew_lt, by rw [extPCRun_append]; exact hnew_eq,
            by simp [hrs_len], ?_⟩
          · rw [stepsRatSizeFull_append, Nat.succ_mul]; dsimp only [accS] at hszC; omega
          · intro j hj; rw [extPCRun_append]
            by_cases hlt : j < k'
            · rw [List.getElem_append_left (by omega)]
              have ⟨h1, h2⟩ := hinvS j hlt
              have hle : accS.length ≤ (extPCRun axioms extDefs accS emitC).length := by
                rw [extPCRun_length (acc := accS)]; omega
              exact ⟨lt_of_lt_of_le h1 hle,
                by rw [extPCRun_getD_prefix axioms extDefs accS emitC h1]; exact h2⟩
            · have hjeq : j = k' := by omega
              subst hjeq
              rw [List.getElem_append_right (by omega)]
              simp only [hrs_len, Nat.sub_self, List.getElem_cons_zero]
              exact ⟨hnew_lt, hnew_eq⟩
    obtain ⟨emitS, newRow, _, hvalS, hszS, _, _, hnr_len, hinvS⟩ := hsweep (b + 1) le_rfl
    refine ⟨mul0.1 ++ emitS, newRow,
      (extPCStepsValid_append axioms extDefs curAcc mul0.1 emitS).mpr ⟨hmul0.2.1, hvalS⟩, ?_,
      hnr_len, fun j hj => by rw [extPCRun_append]; exact hinvS j hj⟩
    rw [stepsRatSizeFull_append]
    change stepsRatSizeFull axioms extDefs curAcc mul0.1 +
      stepsRatSizeFull axioms extDefs acc0 emitS ≤ _
    rw [hmul0.2.2.2.2, hY', ratPolyBitSize_prodX]
    have hv0 : vs0.length = a := by
      dsimp only [vs0]; rw [List.length_append, rangeExtVars_length, rangeExtVars_length]; omega
    rw [hv0]; omega
  -- Iterate rows `0 .. a + 1`.
  obtain ⟨emit0, row0, hval0, hsz0, hrlen0, hinv0⟩ := hbaseRow (b + 1) le_rfl
  have hrows : ∀ (r : Nat) (hr : r ≤ a + 1),
      ∃ (emit : List (ExtPCStep ℚ n m)) (row : List Nat),
        extPCStepsValid false axioms extDefs acc emit ∧
        stepsRatSizeFull axioms extDefs acc emit ≤
          (b + 1) * (2 * b) + r * (2 * a + (b + 1) * cellCost) ∧
        ∃ hrlen : row.length = b + 1,
          ∀ (j : Nat) (hj : j < b + 1),
            row[j]'(by omega) < (extPCRun axioms extDefs acc emit).length ∧
            (extPCRun axioms extDefs acc emit).getD (row[j]'(by omega)) 0 =
              dpPoly (n := n) a b xVar yVar zVar r (j + 1) := by
    intro r; induction r with
    | zero => intro _; exact ⟨emit0, row0, hval0, by omega, hrlen0, hinv0⟩
    | succ r' ih =>
        intro hr
        obtain ⟨emitP, rowP, hvalP, hszP, hrlenP, hinvP⟩ := ih (by omega)
        let curAcc := extPCRun axioms extDefs acc emitP
        have hidxY' : idxY < curAcc.length := by dsimp only [curAcc]; rw [extPCRun_length]; omega
        have hY' : curAcc.getD idxY 0 =
            ((rangeExtVars (n := n) yVar 0 (b + 1)).map MvPolynomial.X).prod := by
          dsimp only [curAcc]; rw [extPCRun_getD_prefix axioms extDefs acc emitP hidxY, hY]
        obtain ⟨emitR, newRow, hvalR, hszR, hnr_len, hinvR⟩ :=
          hrowStep curAcc r' (by omega) rowP hrlenP hidxY' hY' hinvP
        refine ⟨emitP ++ emitR, newRow,
          (extPCStepsValid_append axioms extDefs acc emitP emitR).mpr ⟨hvalP, hvalR⟩, ?_,
          hnr_len, fun j hj => by rw [extPCRun_append]; exact hinvR j hj⟩
        rw [stepsRatSizeFull_append, Nat.succ_mul r']; dsimp only [curAcc] at hszR; omega
  obtain ⟨emit, finalRow, hval, hsz, hfrlen, hinvF⟩ := hrows (a + 1) le_rfl
  have ⟨hout_lt, hout_eq⟩ := hinvF b (Nat.lt_succ_self b)
  refine ⟨emit, finalRow[b]'(by omega), hval, hout_lt, ?_, ?_⟩
  · rw [hout_eq]; unfold dpPoly
    have h1' : a + 1 - (a + 1) = 0 := Nat.sub_self _
    have h2' : b + 1 - (b + 1) = 0 := Nat.sub_self _
    have h3' : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
    rw [h1', h2', h3']; simp [rangeExtVars]
  · have h2a : 2 * a ≤ cellCost := by dsimp only [cellCost]; omega
    have h2b : 2 * b ≤ cellCost := by dsimp only [cellCost]; omega
    have hterm1 : (b + 1) * (2 * b) ≤ (b + 1) * cellCost := Nat.mul_le_mul_left _ h2b
    have hterm2 : (a + 1) * (2 * a + (b + 1) * cellCost) ≤ (a + 1) * ((b + 2) * cellCost) := by
      have hstep : (b + 2) * cellCost = (b + 1) * cellCost + cellCost := Nat.succ_mul (b + 1) cellCost
      exact Nat.mul_le_mul_left _ (by omega)
    have hterm3 : (b + 1) * cellCost + (a + 1) * ((b + 2) * cellCost) ≤ (a + 2) * (b + 2) * cellCost := by
      have : (b + 1) * cellCost ≤ (b + 2) * cellCost := Nat.mul_le_mul_right _ (by omega)
      calc (b + 1) * cellCost + (a + 1) * ((b + 2) * cellCost)
          ≤ (b + 2) * cellCost + (a + 1) * ((b + 2) * cellCost) := Nat.add_le_add_right this _
        _ = (a + 2) * (b + 2) * cellCost := by ring
    exact le_trans hsz (le_trans (Nat.add_le_add hterm1 hterm2) hterm3)

/-! ## Section 6: Alekseev Theorem 19 (`ΣΠΣ-PC_ℚ ≥_p Res-Lin_U`, Square-Root-Free) -/

/-- Shifted nonnegative coordinate polynomial `shiftTerm e i`:
`a_i x_i` if `a_i ≥ 0`, or `|a_i| + a_i x_i = |a_i| (1 - x_i)` if `a_i < 0`. -/
noncomputable def shiftTerm {n : Nat} (e : LinEq ℤ n) (i : Fin n) : MvPolynomial (Fin n) ℚ :=
  if 0 ≤ e.coeffs i then MvPolynomial.C (e.coeffs i : ℚ) * MvPolynomial.X i
  else MvPolynomial.C ((e.coeffs i).natAbs : ℚ) + MvPolynomial.C (e.coeffs i : ℚ) * MvPolynomial.X i

/-- Prefix sum `∑_{i < k} shiftTerm e i` of shifted coordinate polynomials. -/
noncomputable def prefShiftPoly {n : Nat} (e : LinEq ℤ n) (k : Nat) : MvPolynomial (Fin n) ℚ :=
  ((List.finRange n).take k).map (shiftTerm e) |>.sum

/-- Prefix coefficient magnitude bound `∑_{i < k} |e.coeffs i|`. -/
def prefAbsBound {n : Nat} (e : LinEq ℤ n) (k : Nat) : Nat :=
  ((List.finRange n).take k).map (fun i => (e.coeffs i).natAbs) |>.sum

/-- Total shift offset `negShift e = ∑_{a_i < 0} |a_i|`. -/
def negShift {n : Nat} (e : LinEq ℤ n) : Nat :=
  ((List.finRange n).map fun i => if 0 ≤ e.coeffs i then 0 else (e.coeffs i).natAbs).sum

private theorem prefShiftPoly_zero {n : Nat} (e : LinEq ℤ n) : prefShiftPoly e 0 = 0 := by
  simp [prefShiftPoly]

private theorem prefAbsBound_zero {n : Nat} (e : LinEq ℤ n) : prefAbsBound e 0 = 0 := by
  simp [prefAbsBound]

private theorem prefShiftPoly_succ {n : Nat} (e : LinEq ℤ n) {k : Nat} (hk : k < n) :
    prefShiftPoly e (k + 1) = prefShiftPoly e k + shiftTerm e ⟨k, hk⟩ := by
  unfold prefShiftPoly
  have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk]), List.getElem_finRange]; rfl
  rw [htake, List.map_append, List.sum_append]; simp

private theorem prefAbsBound_succ {n : Nat} (e : LinEq ℤ n) {k : Nat} (hk : k < n) :
    prefAbsBound e (k + 1) = prefAbsBound e k + (e.coeffs ⟨k, hk⟩).natAbs := by
  unfold prefAbsBound
  have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk]), List.getElem_finRange]; rfl
  rw [htake, List.map_append, List.sum_append]; simp

private theorem prefAbsBound_le {n : Nat} (e : LinEq ℤ n) (k : Nat) :
    prefAbsBound e k ≤ linEqAbsSum e := by
  have hfull : prefAbsBound e n = ∑ i : Fin n, (e.coeffs i).natAbs := by
    unfold prefAbsBound; rw [List.take_of_length_le (by simp)]
    rw [← List.sum_toFinset _ (List.nodup_finRange n)]
    have hto : (List.finRange n).toFinset = Finset.univ := by ext i; simp
    rw [hto]
  have hmono : prefAbsBound e k ≤ prefAbsBound e n := by
    unfold prefAbsBound
    have htakeN : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
    rw [htakeN]
    have hsp : List.finRange n = (List.finRange n).take k ++ (List.finRange n).drop k :=
      (List.take_append_drop k (List.finRange n)).symm
    conv_rhs => rw [hsp, List.map_append, List.sum_append]
    omega
  unfold linEqAbsSum; omega

private theorem negShift_le_prefAbsBound {n : Nat} (e : LinEq ℤ n) :
    negShift e ≤ prefAbsBound e n := by
  unfold negShift prefAbsBound; rw [List.take_of_length_le (by simp)]
  have haux : ∀ l : List (Fin n),
      (l.map fun i => if 0 ≤ e.coeffs i then 0 else (e.coeffs i).natAbs).sum ≤
        (l.map fun i => (e.coeffs i).natAbs).sum := by
    intro l; induction l with
    | nil => simp
    | cons i rest ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> omega
  exact haux (List.finRange n)

private theorem prefShiftPoly_n_eq {n : Nat} (e : LinEq ℤ n) :
    prefShiftPoly e n =
      linEqToPoly ℚ e + MvPolynomial.C (((negShift e : ℤ) + e.rhs : ℤ) : ℚ) := by
  unfold prefShiftPoly negShift linEqToPoly; rw [List.take_of_length_le (by simp)]
  have hlist : ∀ l : List (Fin n),
      (l.map (shiftTerm e)).sum =
        (l.map fun i => MvPolynomial.C (e.coeffs i : ℚ) * MvPolynomial.X i).sum +
        MvPolynomial.C (((l.map fun i => if 0 ≤ e.coeffs i then 0 else (e.coeffs i).natAbs).sum : Nat) : ℚ) := by
    intro l; induction l with
    | nil => simp
    | cons i rest ih =>
        simp only [List.map_cons, List.sum_cons, ih, shiftTerm, Nat.cast_add, map_add]
        split_ifs <;> simp <;> ring
  rw [hlist (List.finRange n)]
  have hsum : ((List.finRange n).map fun i => MvPolynomial.C (e.coeffs i : ℚ) * MvPolynomial.X i).sum =
      ∑ i : Fin n, MvPolynomial.C (e.coeffs i : ℚ) * MvPolynomial.X i := by
    rw [← List.sum_toFinset _ (List.nodup_finRange n)]
    have hto : (List.finRange n).toFinset = Finset.univ := by ext i; simp
    rw [hto]
  rw [hsum]; simp only [Int.cast_add, Int.cast_natCast, map_add]; ring

private theorem totalDegree_shiftTerm_le_one {n : Nat} (e : LinEq ℤ n) (i : Fin n) :
    (shiftTerm e i).totalDegree ≤ 1 := by
  unfold shiftTerm; split_ifs
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_C]; omega
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]

private theorem totalDegree_prefShiftPoly_le_one {n : Nat} (e : LinEq ℤ n) (k : Nat) :
    (prefShiftPoly e k).totalDegree ≤ 1 := by
  unfold prefShiftPoly
  have haux : ∀ l : List (Fin n), (l.map (shiftTerm e)).sum.totalDegree ≤ 1 := by
    intro l; induction l with
    | nil => simp
    | cons i rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact le_trans (MvPolynomial.totalDegree_add _ _)
          (max_le (totalDegree_shiftTerm_le_one e i) ih)
  exact haux _

private theorem totalDegree_sub_C_le_one {n : Nat} {p : MvPolynomial (Fin n) ℚ}
    (hp : p.totalDegree ≤ 1) (c : ℚ) : (p - MvPolynomial.C c).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg]
  exact le_trans (MvPolynomial.totalDegree_add _ _)
    (max_le hp (by rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]; omega))

private theorem ratBitSize_natCast_le (m : Nat) : ratBitSize (m : ℚ) ≤ m + 2 := by
  have h1 : (m : ℚ) = ((m : ℤ) : ℚ) := by norm_cast
  rw [h1, ratBitSize_intCast]
  have h2 := intBitSize_le_natAbs_add_one (m : ℤ); simp only [Int.natAbs_natCast] at h2; omega

private theorem ratPolyBitSize_shiftTerm_le {n : Nat} (e : LinEq ℤ n) (i : Fin n) :
    ratPolyBitSize (shiftTerm e i) ≤ 6 * (e.coeffs i).natAbs + 12 := by
  unfold shiftTerm
  have h1 : ratPolyBitSize (MvPolynomial.C (e.coeffs i : ℚ) * MvPolynomial.X i) ≤
      (e.coeffs i).natAbs + 2 := by
    have h := ratPolyBitSize_C_mul_X_le (e.coeffs i : ℚ) i
    rw [ratBitSize_intCast] at h; have hb := intBitSize_le_natAbs_add_one (e.coeffs i); omega
  split_ifs
  · omega
  · have h2 : ratPolyBitSize (MvPolynomial.C ((e.coeffs i).natAbs : ℚ) : MvPolynomial (Fin n) ℚ) ≤
        (e.coeffs i).natAbs + 2 :=
      le_trans (ratPolyBitSize_C_le _) (ratBitSize_natCast_le _)
    have hadd := ratPolyBitSize_add_le
      (MvPolynomial.C ((e.coeffs i).natAbs : ℚ))
      (MvPolynomial.C (e.coeffs i : ℚ) * MvPolynomial.X i)
    omega

private theorem ratPolyBitSize_prefShiftPoly_le {n : Nat} (e : LinEq ℤ n) (k : Nat) :
    ratPolyBitSize (prefShiftPoly e k) ≤ 4 * linEqUnarySize e := by
  classical
  let prefList := (List.finRange n).take k
  let cOff : Nat := (prefList.map fun i => if 0 ≤ e.coeffs i then 0 else (e.coeffs i).natAbs).sum
  have hval : prefShiftPoly e k =
      (prefList.map fun i => MvPolynomial.C (e.coeffs i : ℚ) * MvPolynomial.X i).sum +
        MvPolynomial.C (cOff : ℚ) := by
    unfold prefShiftPoly; dsimp only [prefList, cOff]
    have haux : ∀ l : List (Fin n),
        (l.map (shiftTerm e)).sum =
          (l.map fun i => MvPolynomial.C (e.coeffs i : ℚ) * MvPolynomial.X i).sum +
          MvPolynomial.C (((l.map fun i => if 0 ≤ e.coeffs i then 0 else (e.coeffs i).natAbs).sum : Nat) : ℚ) := by
      intro l; induction l with
      | nil => simp
      | cons i rest ih =>
          simp only [List.map_cons, List.sum_cons, ih, shiftTerm, Nat.cast_add, map_add]
          split_ifs <;> simp <;> ring
    exact haux prefList
  let e' : LinEq ℤ n := { coeffs := fun i => if i ∈ prefList then e.coeffs i else 0, rhs := -(cOff : ℤ) }
  have hpoly_eq : prefShiftPoly e k = linEqToPoly ℚ e' := by
    rw [hval]; unfold linEqToPoly e'
    simp only [Int.cast_neg, Int.cast_natCast, map_neg, sub_neg_eq_add]; congr 1
    rw [← List.sum_toFinset _ (List.nodup_finRange n).take,
      ← Finset.sum_subset (Finset.subset_univ prefList.toFinset)]
    · apply Finset.sum_congr rfl; intro i hi; simp [prefList, List.mem_toFinset.mp hi]
    · intro i _ hnot; have : i ∉ prefList := fun h => hnot (List.mem_toFinset.mpr h); simp [this]
  rw [hpoly_eq]
  have h1 := ratPolyBitSize_linEqToPoly_le e'
  have hcOff_le : cOff ≤ linEqAbsSum e := by
    have hsub : cOff ≤ negShift e := by
      dsimp only [cOff, negShift, prefList]
      have hsp : List.finRange n = (List.finRange n).take k ++ (List.finRange n).drop k :=
        (List.take_append_drop k (List.finRange n)).symm
      conv_rhs => rw [hsp, List.map_append, List.sum_append]
      omega
    exact le_trans hsub (le_trans (negShift_le_prefAbsBound e) (prefAbsBound_le e n))
  have hrhs : intBitSize e'.rhs ≤ linEqAbsSum e + 1 := by
    dsimp only [e']; rw [intBitSize_neg]
    have h := intBitSize_le_natAbs_add_one (cOff : ℤ); simp only [Int.natAbs_natCast] at h; omega
  have hsum : ∑ i : Fin n, intBitSize (e'.coeffs i) ≤ (∑ i : Fin n, (e.coeffs i).natAbs) + n := by
    dsimp only [e']
    calc ∑ i : Fin n, intBitSize (if i ∈ prefList then e.coeffs i else 0)
        ≤ ∑ i : Fin n, ((e.coeffs i).natAbs + 1) := by
          apply Finset.sum_le_sum; intro i _
          split_ifs
          · exact intBitSize_le_natAbs_add_one (e.coeffs i)
          · simp [intBitSize, natBitLen]
      _ = (∑ i : Fin n, (e.coeffs i).natAbs) + n := by rw [Finset.sum_add_distrib]; simp
  have hsum_le : ∑ i : Fin n, (e.coeffs i).natAbs ≤ linEqAbsSum e := Nat.le_add_left _ _
  have hb_e' : linEqBinarySize e' ≤ 2 * linEqUnarySize e := by
    unfold linEqBinarySize linEqUnarySize; omega
  omega

/-- Coordinate single-variable product derivation for `shiftTerm e i`: derives
`∏_{r=0}^{|a_i|} (shiftTerm e i - r)` in `ΣΠΣ-PC_ℚ` (`allowSqrt = false`) from Boolean axiom `i`. -/
private theorem derive_shiftTerm_prod {n m : Nat}
    (axioms : List (LinEq ℤ n)) (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ)
    (e : LinEq ℤ n) (i : Fin n) (wVar : Nat → Fin m)
    (hwDef : ∀ r ≤ (e.coeffs i).natAbs,
      extDefs (wVar r) = MvPolynomial.rename Sum.inl (shiftTerm e i) - MvPolynomial.C (r : ℚ))
    (acc : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)) :
    ∃ (emit : List (ExtPCStep ℚ n m)) (outIdx : Nat),
      extPCStepsValid false (resLinAxiomsToExtPC axioms) extDefs acc emit ∧
      outIdx < (extPCRun (resLinAxiomsToExtPC axioms) extDefs acc emit).length ∧
      (extPCRun (resLinAxiomsToExtPC axioms) extDefs acc emit).getD outIdx 0 =
        ((rangeExtVars (n := n) wVar 0 ((e.coeffs i).natAbs + 1)).map MvPolynomial.X).prod ∧
      stepsRatSizeFull (resLinAxiomsToExtPC axioms) extDefs acc emit ≤
        2500 * ((e.coeffs i).natAbs + 1) ^ 2 := by
  let axPC := resLinAxiomsToExtPC axioms
  let ai := (e.coeffs i).natAbs
  by_cases h0 : e.coeffs i = 0
  · have hai0 : ai = 0 := by dsimp only [ai]; simp [h0]
    have hshift0 : shiftTerm e i = 0 := by unfold shiftTerm; simp [h0]
    have hdef0 : extDefs (wVar 0) = 0 := by rw [hwDef 0 (Nat.zero_le _), hshift0, map_zero]; simp
    let s : ExtPCStep ℚ n m := .extAxiom (wVar 0)
    refine ⟨[s], acc.length, by simp [extPCStepsValid, extPCStepValid, s],
      by rw [extPCRun_length]; simp, ?_, ?_⟩
    · simp only [extPCRun, extPCEvalStep, extAxiomPoly, s, getD_append_self, hdef0, sub_zero]
      have h1 : (e.coeffs i).natAbs + 1 = 1 := by simp [h0]
      rw [h1]; simp [rangeExtVars]
    · rw [stepsRatSizeFull_singleton]
      simp only [extPCEvalStep, extAxiomPoly, ratStepScalarSize, s, hdef0, sub_zero, add_zero,
        ratPolyBitSize_X]
      have : 1 ≤ ((e.coeffs i).natAbs + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      omega
  · have hai_pos : 1 ≤ ai := Int.natAbs_pos.mpr h0
    have hi_pc : axioms.length + i.val < axPC.length := by
      dsimp only [axPC, resLinAxiomsToExtPC]
      rw [List.length_append, List.length_map, List.length_map, List.length_finRange]
      have := i.isLt; omega
    have hax_bool : axPC.getD (axioms.length + i.val) 0 = boolAxiomPoly ℚ i := by
      dsimp only [axPC, resLinAxiomsToExtPC]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map,
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simp [i.isLt]), List.getElem_map,
        List.getElem_finRange, Option.getD_some]; rfl
    let xi : MvPolynomial (Fin n ⊕ Fin m) ℚ := MvPolynomial.X (Sum.inl i)
    let U : MvPolynomial (Fin n ⊕ Fin m) ℚ := MvPolynomial.rename Sum.inl (shiftTerm e i)
    let cQ : ℚ := (e.coeffs i : ℚ); let aQ : ℚ := (ai : ℚ)
    let offQ : ℚ := if 0 ≤ e.coeffs i then 0 else aQ
    have hU_sq : U * (U - MvPolynomial.C aQ) = MvPolynomial.C (aQ ^ 2) * (xi ^ 2 - xi) := by
      dsimp only [U, shiftTerm, aQ, ai, xi]
      split_ifs with hnonneg
      · have hz : ((e.coeffs i).natAbs : ℤ) = e.coeffs i := Int.natAbs_of_nonneg hnonneg
        have hcast : ((e.coeffs i).natAbs : ℚ) = (e.coeffs i : ℚ) := by
          rw [← Int.cast_natCast, hz]
        rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, hcast, map_pow]; ring
      · have hz : ((e.coeffs i).natAbs : ℤ) = -e.coeffs i :=
          Int.ofNat_natAbs_of_nonpos (le_of_lt (lt_of_not_ge hnonneg))
        have hcast : ((e.coeffs i).natAbs : ℚ) = -(e.coeffs i : ℚ) := by
          rw [← Int.cast_natCast, hz, Int.cast_neg]
        rw [map_add, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_C, MvPolynomial.rename_X,
          hcast, map_neg, map_pow, map_neg]; ring
    have hU_form : U = MvPolynomial.C cQ * xi + MvPolynomial.C offQ := by
      dsimp only [U, shiftTerm, cQ, offQ, aQ, ai, xi]; split_ifs
      · rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]; simp
      · rw [map_add, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_C, MvPolynomial.rename_X]; ring
    let w0 : MvPolynomial (Fin n ⊕ Fin m) ℚ := MvPolynomial.X (Sum.inr (wVar 0))
    let wA : MvPolynomial (Fin n ⊕ Fin m) ℚ := MvPolynomial.X (Sum.inr (wVar ai))
    have hQ0 : extDefs (wVar 0) = U := by rw [hwDef 0 (Nat.zero_le _)]; simp [U]
    have hQA : extDefs (wVar ai) = U - MvPolynomial.C aQ := hwDef ai le_rfl
    let t0 := PCTrace.empty false axPC extDefs acc
    have hl0 : t0.acc.length = acc.length := rfl
    let i1 := t0.acc.length; let t1 := t0.snoc (.origAxiom (axioms.length + i.val)) hi_pc
    obtain ⟨hl1, hi1, hget1, hold1, hc1⟩ := t0.snoc_spec (.origAxiom (axioms.length + i.val)) hi_pc t1
    let i2 := t1.acc.length; let t2 := t1.snoc (.extAxiom (wVar 0)) trivial
    obtain ⟨hl2, hi2, hget2, hold2, hc2⟩ := t1.snoc_spec (.extAxiom (wVar 0)) trivial t2
    let i3 := t2.acc.length; let t3 := t2.snoc (.extAxiom (wVar ai)) trivial
    obtain ⟨hl3, hi3, hget3, hold3, hc3⟩ := t2.snoc_spec (.extAxiom (wVar ai)) trivial t3
    let i4 := t3.acc.length; let t4 := t3.snoc (.mulVar (Sum.inl i) i3) hi3
    obtain ⟨hl4, hi4, hget4, hold4, hc4⟩ := t3.snoc_spec (.mulVar (Sum.inl i) i3) hi3 t4
    have hi3_4 : i3 < t4.acc.length := by omega
    let i5 := t4.acc.length; let t5 := t4.snoc (.linComb i4 i3 cQ offQ) ⟨hi4, hi3_4⟩
    obtain ⟨hl5, hi5, hget5, hold5, hc5⟩ := t4.snoc_spec (.linComb i4 i3 cQ offQ) ⟨hi4, hi3_4⟩ t5
    have hi1_5 : i1 < t5.acc.length := by omega
    let i6 := t5.acc.length; let t6 := t5.snoc (.linComb i1 i5 (aQ ^ 2) 1) ⟨hi1_5, hi5⟩
    obtain ⟨hl6, hi6, hget6, hold6, hc6⟩ := t5.snoc_spec (.linComb i1 i5 (aQ ^ 2) 1) ⟨hi1_5, hi5⟩ t6
    have hi2_6 : i2 < t6.acc.length := by omega
    let i7 := t6.acc.length; let t7 := t6.snoc (.mulVar (Sum.inr (wVar ai)) i2) hi2_6
    obtain ⟨hl7, hi7, hget7, hold7, hc7⟩ := t6.snoc_spec (.mulVar (Sum.inr (wVar ai)) i2) hi2_6 t7
    have hi6_7 : i6 < t7.acc.length := by omega
    let i8 := t7.acc.length; let t8 := t7.snoc (.linComb i6 i7 1 1) ⟨hi6_7, hi7⟩
    obtain ⟨hl8, hi8, hget8, hold8, hc8⟩ := t7.snoc_spec (.linComb i6 i7 1 1) ⟨hi6_7, hi7⟩ t8
    let midVars : List (Fin n ⊕ Fin m) := rangeExtVars wVar 1 (ai - 1)
    let m9 := t8.mulVars i8 hi8 midVars; let t9 := m9.1; let i9 := m9.2
    obtain ⟨_, hi9, hget9, _, hc9⟩ := t8.mulVars_spec i8 hi8 midVars t9 i9
    have he1 : extPCEvalStep axPC extDefs t0.acc (.origAxiom (axioms.length + i.val)) = xi ^ 2 - xi := by
      dsimp only [extPCEvalStep, xi]; rw [hax_bool]; unfold boolAxiomPoly; simp
    have he2 : extPCEvalStep axPC extDefs t1.acc (.extAxiom (wVar 0)) = w0 - U := by
      simp [extPCEvalStep, extAxiomPoly, hQ0, w0]
    have he3 : extPCEvalStep axPC extDefs t2.acc (.extAxiom (wVar ai)) = wA - (U - MvPolynomial.C aQ) := by
      simp [extPCEvalStep, extAxiomPoly, hQA, wA]
    have hv3 : t3.acc.getD i3 0 = wA - (U - MvPolynomial.C aQ) := by rw [hget3, he3]
    have he4 : extPCEvalStep axPC extDefs t3.acc (.mulVar (Sum.inl i) i3) = xi * (wA - (U - MvPolynomial.C aQ)) := by
      dsimp only [extPCEvalStep, xi]; rw [hv3]
    have hv4 : t4.acc.getD i4 0 = xi * (wA - (U - MvPolynomial.C aQ)) := by rw [hget4, he4]
    have hv3_4 : t4.acc.getD i3 0 = wA - (U - MvPolynomial.C aQ) := by rw [hold4 hi3, hv3]
    have he5 : extPCEvalStep axPC extDefs t4.acc (.linComb i4 i3 cQ offQ) = U * (wA - (U - MvPolynomial.C aQ)) := by
      simp only [extPCEvalStep, hv4, hv3_4]; rw [hU_form]; ring
    have hv5 : t5.acc.getD i5 0 = U * (wA - (U - MvPolynomial.C aQ)) := by rw [hget5, he5]
    have hv1_5 : t5.acc.getD i1 0 = xi ^ 2 - xi := by
      rw [hold5 (by omega), hold4 (by omega), hold3 (by omega), hold2 hi1, hget1, he1]
    have he6 : extPCEvalStep axPC extDefs t5.acc (.linComb i1 i5 (aQ ^ 2) 1) = U * wA := by
      simp only [extPCEvalStep, hv1_5, hv5, map_one, one_mul]; rw [← hU_sq]; ring
    have hv6 : t6.acc.getD i6 0 = U * wA := by rw [hget6, he6]
    have hv2_6 : t6.acc.getD i2 0 = w0 - U := by
      rw [hold6 (by omega), hold5 (by omega), hold4 (by omega), hold3 hi2, hget2, he2]
    have he7 : extPCEvalStep axPC extDefs t6.acc (.mulVar (Sum.inr (wVar ai)) i2) = wA * (w0 - U) := by
      dsimp only [extPCEvalStep, wA]; rw [hv2_6]
    have hv7 : t7.acc.getD i7 0 = wA * (w0 - U) := by rw [hget7, he7]
    have hv6_7 : t7.acc.getD i6 0 = U * wA := by rw [hold7 hi6, hv6]
    have he8 : extPCEvalStep axPC extDefs t7.acc (.linComb i6 i7 1 1) = w0 * wA := by
      simp only [extPCEvalStep, hv6_7, hv7, map_one, one_mul]; ring
    have hv8 : t8.acc.getD i8 0 = w0 * wA := by rw [hget8, he8]
    have hprod_eq : (midVars.map MvPolynomial.X).prod * (w0 * wA) =
        ((rangeExtVars (n := n) wVar 0 (ai + 1)).map MvPolynomial.X).prod := by
      have hai_split : ai = (ai - 1) + 1 := by omega
      have hpre : ((rangeExtVars (n := n) wVar 0 ai).map (MvPolynomial.X (R := ℚ))).prod =
          w0 * (midVars.map MvPolynomial.X).prod := by
        rw [hai_split, rangeExtVars_prod_succ_left]
      rw [rangeExtVars_prod_succ_right, Nat.zero_add, hpre]; dsimp only [wA]; ring
    refine ⟨t9.steps, i9, t9.valid, hi9, ?_, ?_⟩
    · change t9.acc.getD i9 0 = _; rw [hget9, hv8, hprod_eq]
    · change t9.cost ≤ _
      rw [hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1, PCTrace.empty_cost,
        he1, he2, he3, he4, he5, he6, he7, he8, hv8]
      have hU_sz : ratPolyBitSize U ≤ 6 * ai + 12 := by
        dsimp only [U]; rw [ratPolyBitSize_rename_eq Sum.inl_injective]
        exact ratPolyBitSize_shiftTerm_le e i
      have haQ_bits : ratBitSize aQ ≤ ai + 2 := ratBitSize_natCast_le ai
      have hcQ_bits : ratBitSize cQ ≤ ai + 2 := by
        dsimp only [cQ]; rw [ratBitSize_intCast]; have := intBitSize_le_natAbs_add_one (e.coeffs i); omega
      have hoff_bits : ratBitSize offQ ≤ ai + 2 := by
        dsimp only [offQ]; split_ifs
        · simp [ratBitSize_zero]
        · exact haQ_bits
      have haQ2_bits : ratBitSize (aQ ^ 2) ≤ 2 * ai + 4 := by
        rw [sq]; have := ratBitSize_mul_le aQ aQ; omega
      have hp1_sz : ratPolyBitSize (xi ^ 2 - xi) ≤ 12 := by
        have h := ratPolyBitSize_sub_le (xi ^ 2) xi
        have hsq : ratPolyBitSize (xi ^ 2) = 2 := by
          dsimp only [xi]; rw [sq, ratPolyBitSize_X_mul, ratPolyBitSize_X]
        rw [hsq, ratPolyBitSize_X] at h; exact h
      have hp2_sz : ratPolyBitSize (w0 - U) ≤ 18 * ai + 42 := by
        have h := ratPolyBitSize_sub_le w0 U; rw [ratPolyBitSize_X] at h; omega
      have hp3_sz : ratPolyBitSize (wA - (U - MvPolynomial.C aQ)) ≤ 63 * ai + 132 := by
        have h1' := ratPolyBitSize_sub_le U (MvPolynomial.C aQ)
        have hc := le_trans (ratPolyBitSize_C_le (σ := Fin n ⊕ Fin m) aQ) haQ_bits
        have h2' := ratPolyBitSize_sub_le wA (U - MvPolynomial.C aQ); rw [ratPolyBitSize_X] at h2'; omega
      have hp4_sz : ratPolyBitSize (xi * (wA - (U - MvPolynomial.C aQ))) ≤ 63 * ai + 132 := by
        dsimp only [xi]; rw [ratPolyBitSize_X_mul]; exact hp3_sz
      have hp5_sz : ratPolyBitSize (U * (wA - (U - MvPolynomial.C aQ))) ≤ 1800 * (ai + 1) ^ 2 := by
        let q := wA - (U - MvPolynomial.C aQ)
        have hlin : U * q = MvPolynomial.C cQ * (xi * q) + MvPolynomial.C offQ * q := by
          rw [hU_form]; ring
        rw [hlin]
        have h1' := ratPolyBitSize_C_mul_le cQ (xi * q)
        have h2' := ratPolyBitSize_C_mul_le offQ q
        have hxq_sz : ratPolyBitSize (xi * q) ≤ 63 * ai + 132 := hp4_sz
        have hq_sz : ratPolyBitSize q ≤ 63 * ai + 132 := hp3_sz
        have hc1 : (xi * q).support.card ≤ 63 * ai + 132 := by
          have := two_mul_support_card_le_ratPolyBitSize (xi * q); omega
        have hc2 : q.support.card ≤ 63 * ai + 132 := by
          have := two_mul_support_card_le_ratPolyBitSize q; omega
        have hadd := ratPolyBitSize_add_le (MvPolynomial.C cQ * (xi * q)) (MvPolynomial.C offQ * q)
        have hm1 : (xi * q).support.card * ratBitSize cQ ≤ (63 * ai + 132) * (ai + 2) :=
          Nat.mul_le_mul hc1 hcQ_bits
        have hm2 : q.support.card * ratBitSize offQ ≤ (63 * ai + 132) * (ai + 2) :=
          Nat.mul_le_mul hc2 hoff_bits
        have hsq_b : (63 * ai + 132) * (ai + 2) ≤ 200 * (ai + 1) ^ 2 := by
          have hA' : 63 * ai + 132 ≤ 100 * (ai + 1) := by omega
          have hB' : ai + 2 ≤ 2 * (ai + 1) := by omega
          calc (63 * ai + 132) * (ai + 2) ≤ (100 * (ai + 1)) * (2 * (ai + 1)) := Nat.mul_le_mul hA' hB'
            _ = 200 * (ai + 1) ^ 2 := by ring
        have hsq_lin : 63 * ai + 132 ≤ 100 * (ai + 1) ^ 2 := by
          have : ai + 1 ≤ (ai + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
          omega
        omega
      have hp6_sz : ratPolyBitSize (U * wA) ≤ 6 * ai + 12 := by
        dsimp only [wA]; rw [mul_comm, ratPolyBitSize_X_mul]; exact hU_sz
      have hp7_sz : ratPolyBitSize (wA * (w0 - U)) ≤ 18 * ai + 42 := by
        dsimp only [wA]; rw [ratPolyBitSize_X_mul]; exact hp2_sz
      have hp8_sz : ratPolyBitSize (w0 * wA) = 2 := by
        dsimp only [w0, wA]; rw [ratPolyBitSize_X_mul, ratPolyBitSize_X]
      rw [hp8_sz, rangeExtVars_length]
      have hsq_ge : ai + 1 ≤ (ai + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      have hsq_ge2 : 2 * (ai + 1) ≤ (ai + 1) ^ 2 := by
        have h := Nat.mul_le_mul_right (ai + 1) (by omega : 2 ≤ ai + 1); rw [sq]; omega
      change _ ≤ 2500 * (ai + 1) ^ 2
      simp only [ratStepScalarSize, ratBitSize_one]
      omega

/-- Helper: peeling off a single nonzero factor `v_r` (`v_r = L_e - r`, `r ≠ 0`) from
`v_r * y_e * P * R` using `y_e^2 * P` in `ΣΠΣ-PC_ℚ` without `.sqrt` or factorial blowup. -/
private theorem peel_single_factor {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) ℚ))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ)
    (L : MvPolynomial (Fin n ⊕ Fin m) ℚ) (yVar vVar : Fin m)
    {r : ℤ} (hr : r ≠ 0) (hyDef : extDefs yVar = L)
    (hvDef : extDefs vVar = L - MvPolynomial.C (r : ℚ))
    (varsP varsR : List (Fin n ⊕ Fin m))
    (acc : List (MvPolynomial (Fin n ⊕ Fin m) ℚ))
    (idxSq idxCur : Nat) (hsq_lt : idxSq < acc.length) (hcur_lt : idxCur < acc.length)
    (hsq_eq : acc.getD idxSq 0 =
      MvPolynomial.X (Sum.inr yVar) * (MvPolynomial.X (Sum.inr yVar) * (varsP.map MvPolynomial.X).prod))
    (hcur_eq : acc.getD idxCur 0 =
      MvPolynomial.X (Sum.inr vVar) * MvPolynomial.X (Sum.inr yVar) *
        (varsP.map MvPolynomial.X).prod * (varsR.map MvPolynomial.X).prod) :
    ∃ (emit : List (ExtPCStep ℚ n m)) (outIdx : Nat),
      extPCStepsValid false axioms extDefs acc emit ∧
      outIdx < (extPCRun axioms extDefs acc emit).length ∧
      (extPCRun axioms extDefs acc emit).getD outIdx 0 =
        MvPolynomial.X (Sum.inr yVar) * (varsP.map MvPolynomial.X).prod *
          (varsR.map MvPolynomial.X).prod ∧
      stepsRatSizeFull axioms extDefs acc emit ≤
        30 * (ratPolyBitSize L + r.natAbs + 4) +
        (1 + varsP.length + varsR.length) * (4 * r.natAbs + 50) := by
  let y : MvPolynomial (Fin n ⊕ Fin m) ℚ := MvPolynomial.X (Sum.inr yVar)
  let v : MvPolynomial (Fin n ⊕ Fin m) ℚ := MvPolynomial.X (Sum.inr vVar)
  let P : MvPolynomial (Fin n ⊕ Fin m) ℚ := (varsP.map MvPolynomial.X).prod
  let R : MvPolynomial (Fin n ⊕ Fin m) ℚ := (varsR.map MvPolynomial.X).prod
  let rQ : ℚ := (r : ℚ)
  have hrQ_ne : rQ ≠ 0 := Int.cast_ne_zero.mpr hr
  let t0 := PCTrace.empty false axioms extDefs acc
  have hl0 : t0.acc.length = acc.length := rfl
  let i1 := t0.acc.length; let t1 := t0.snoc (.extAxiom vVar) trivial
  obtain ⟨hl1, hi1, hget1, hold1, hc1⟩ := t0.snoc_spec (.extAxiom vVar) trivial t1
  let i2 := t1.acc.length; let t2 := t1.snoc (.extAxiom yVar) trivial
  obtain ⟨hl2, hi2, hget2, hold2, hc2⟩ := t1.snoc_spec (.extAxiom yVar) trivial t2
  have hi1_2 : i1 < t2.acc.length := by omega
  let i3 := t2.acc.length; let t3 := t2.snoc (.linComb i1 i2 1 (-1)) ⟨hi1_2, hi2⟩
  obtain ⟨hl3, hi3, hget3, hold3, hc3⟩ := t2.snoc_spec (.linComb i1 i2 1 (-1)) ⟨hi1_2, hi2⟩ t3
  let varsAll : List (Fin n ⊕ Fin m) := Sum.inr yVar :: (varsP ++ varsR)
  let m4 := t3.mulVars i3 hi3 varsAll; let t4 := m4.1; let i4 := m4.2
  obtain ⟨hl4, hi4, hget4, hold4, hc4⟩ := t3.mulVars_spec i3 hi3 varsAll t4 i4
  have hsq_4 : idxSq < t4.acc.length := by omega
  let m5 := t4.mulVars idxSq hsq_4 varsR; let t5 := m5.1; let i5 := m5.2
  obtain ⟨hl5, hi5, hget5, hold5, hc5⟩ := t4.mulVars_spec idxSq hsq_4 varsR t5 i5
  have hi4_5 : i4 < t5.acc.length := by omega
  let i6 := t5.acc.length; let t6 := t5.snoc (.linComb i4 i5 1 1) ⟨hi4_5, hi5⟩
  obtain ⟨hl6, hi6, hget6, hold6, hc6⟩ := t5.snoc_spec (.linComb i4 i5 1 1) ⟨hi4_5, hi5⟩ t6
  have hcur_6 : idxCur < t6.acc.length := by omega
  let i7 := t6.acc.length; let t7 := t6.snoc (.linComb i6 idxCur (rQ⁻¹) (-(rQ⁻¹))) ⟨hi6, hcur_6⟩
  obtain ⟨_, hi7, hget7, _, hc7⟩ := t6.snoc_spec (.linComb i6 idxCur (rQ⁻¹) (-(rQ⁻¹))) ⟨hi6, hcur_6⟩ t7
  have he1 : extPCEvalStep axioms extDefs t0.acc (.extAxiom vVar) = v - (L - MvPolynomial.C rQ) := by
    simp [extPCEvalStep, extAxiomPoly, hvDef, v, rQ]
  have he2 : extPCEvalStep axioms extDefs t1.acc (.extAxiom yVar) = y - L := by
    simp [extPCEvalStep, extAxiomPoly, hyDef, y]
  have hv1_2 : t2.acc.getD i1 0 = v - (L - MvPolynomial.C rQ) := by rw [hold2 hi1, hget1, he1]
  have hv2_2 : t2.acc.getD i2 0 = y - L := by rw [hget2, he2]
  let q3 := v - y + MvPolynomial.C rQ
  have he3 : extPCEvalStep axioms extDefs t2.acc (.linComb i1 i2 1 (-1)) = q3 := by
    simp only [extPCEvalStep, hv1_2, hv2_2, map_one, one_mul, map_neg, q3]; ring
  have hv3 : t3.acc.getD i3 0 = q3 := by rw [hget3, he3]
  have hv4 : t4.acc.getD i4 0 = (y * P * R) * q3 := by
    rw [hget4, hv3]; dsimp only [varsAll, y, P, R]; simp [mul_assoc]
  have hsq_t4 : t4.acc.getD idxSq 0 = y * (y * P) := by
    rw [hold4 (by omega), hold3 (by omega), hold2 (by omega), hold1 (by omega), PCTrace.empty_acc]
    exact hsq_eq
  have hv5 : t5.acc.getD i5 0 = R * (y * (y * P)) := by rw [hget5, hsq_t4]
  have hv4_5 : t5.acc.getD i4 0 = (y * P * R) * q3 := by rw [hold5 hi4, hv4]
  let sumP := (v + MvPolynomial.C rQ) * (y * P * R)
  have he6 : extPCEvalStep axioms extDefs t5.acc (.linComb i4 i5 1 1) = sumP := by
    simp only [extPCEvalStep, hv4_5, hv5, map_one, one_mul, q3, sumP]; ring
  have hv6 : t6.acc.getD i6 0 = sumP := by rw [hget6, he6]
  have hvcur_6 : t6.acc.getD idxCur 0 = v * y * P * R := by
    rw [hold6 (by omega), hold5 (by omega), hold4 (by omega),
      hold3 (by omega), hold2 (by omega), hold1 (by omega), PCTrace.empty_acc]; exact hcur_eq
  have he7 : extPCEvalStep axioms extDefs t6.acc (.linComb i6 idxCur (rQ⁻¹) (-(rQ⁻¹))) = y * P * R := by
    simp only [extPCEvalStep, hv6, hvcur_6, sumP, map_neg]
    have hinv : MvPolynomial.C (σ := Fin n ⊕ Fin m) (rQ⁻¹) * MvPolynomial.C rQ = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hrQ_ne, map_one]
    calc MvPolynomial.C (rQ⁻¹) * ((v + MvPolynomial.C rQ) * (y * P * R)) +
          -MvPolynomial.C (rQ⁻¹) * (v * y * P * R)
        = (MvPolynomial.C (rQ⁻¹) * MvPolynomial.C rQ) * (y * P * R) := by ring
      _ = y * P * R := by rw [hinv, one_mul]
  refine ⟨t7.steps, i7, t7.valid, hi7, ?_, ?_⟩
  · change t7.acc.getD i7 0 = _; rw [hget7, he7]
  · change t7.cost ≤ _
    rw [hc7, hc6, hc5, hc4, hc3, hc2, hc1, PCTrace.empty_cost, he1, he2, he3, hv3, hsq_t4, he6, he7]
    have hrQ_bits : ratBitSize rQ ≤ r.natAbs + 2 := by
      dsimp only [rQ]; rw [ratBitSize_intCast]; have := intBitSize_le_natAbs_add_one r; omega
    have hq1_sz : ratPolyBitSize (v - (L - MvPolynomial.C rQ)) ≤ 9 * ratPolyBitSize L + 9 * r.natAbs + 24 := by
      have h1' := ratPolyBitSize_sub_le L (MvPolynomial.C rQ)
      have hc := le_trans (ratPolyBitSize_C_le (σ := Fin n ⊕ Fin m) rQ) hrQ_bits
      have h2' := ratPolyBitSize_sub_le v (L - MvPolynomial.C rQ); rw [ratPolyBitSize_X] at h2'; omega
    have hq2_sz : ratPolyBitSize (y - L) ≤ 3 * ratPolyBitSize L + 6 := by
      have h := ratPolyBitSize_sub_le y L; rw [ratPolyBitSize_X] at h; omega
    have hq3_sz : ratPolyBitSize q3 ≤ 3 * r.natAbs + 42 := by
      dsimp only [q3]
      have h1' := ratPolyBitSize_sub_le v y; rw [ratPolyBitSize_X, ratPolyBitSize_X] at h1'
      have hc := le_trans (ratPolyBitSize_C_le (σ := Fin n ⊕ Fin m) rQ) hrQ_bits
      have h2' := ratPolyBitSize_add_le (v - y) (MvPolynomial.C rQ); omega
    have hsq_sz : ratPolyBitSize (y * (y * P)) = 2 := by
      dsimp only [y, P]; rw [ratPolyBitSize_X_mul, ratPolyBitSize_X_mul, ratPolyBitSize_prodX]
    have hsum_sz : ratPolyBitSize sumP ≤ 3 * r.natAbs + 12 := by
      have hre : sumP = (varsAll.map MvPolynomial.X).prod * (v + MvPolynomial.C rQ) := by
        dsimp only [sumP, varsAll, y, P, R]; simp; ring
      rw [hre, ratPolyBitSize_prodX_mul]
      have hc := le_trans (ratPolyBitSize_C_le (σ := Fin n ⊕ Fin m) rQ) hrQ_bits
      have h := ratPolyBitSize_add_le v (MvPolynomial.C rQ); rw [ratPolyBitSize_X] at h; omega
    have hfin_sz : ratPolyBitSize (y * P * R) = 2 := by
      have hre : y * P * R = (varsAll.map MvPolynomial.X).prod := by
        dsimp only [varsAll, y, P, R]; simp [mul_assoc]
      rw [hre, ratPolyBitSize_prodX]
    rw [hsq_sz, hfin_sz]
    have hlenAll : varsAll.length = 1 + varsP.length + varsR.length := by
      dsimp only [varsAll]; simp; omega
    rw [hlenAll]
    have hm1 : (1 + varsP.length + varsR.length) * ratPolyBitSize q3 ≤
        (1 + varsP.length + varsR.length) * (3 * r.natAbs + 42) := Nat.mul_le_mul_left _ hq3_sz
    have hm2 : varsR.length * 2 ≤ (1 + varsP.length + varsR.length) * 2 := by omega
    have hsc7 : ratStepScalarSize (.linComb i6 idxCur (rQ⁻¹) (-(rQ⁻¹)) : ExtPCStep ℚ n m) ≤
        2 * r.natAbs + 4 := by
      dsimp only [ratStepScalarSize]; rw [ratBitSize_neg, ratBitSize_inv hrQ_ne]; omega
    simp only [ratStepScalarSize, ratBitSize_one, ratBitSize_neg] at *
    have hmul_split : (1 + varsP.length + varsR.length) * (3 * r.natAbs + 42) +
        (1 + varsP.length + varsR.length) * 2 ≤
        (1 + varsP.length + varsR.length) * (4 * r.natAbs + 50) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega

-- Finite list of all affine original-variable polynomials needed by Theorem 19 (`ΣΠΣ-PC_ℚ`).
private noncomputable def sigmaPiSigmaAffines {n : Nat} (allEqs : List (LinEq ℤ n)) :
    List (MvPolynomial (Fin n) ℚ) :=
  allEqs.map (linEqToPoly ℚ) ++
  allEqs.flatMap (fun e =>
    (List.finRange n).flatMap (fun i =>
      (List.range ((e.coeffs i).natAbs + 1)).map (fun (r : Nat) =>
        shiftTerm e i - MvPolynomial.C (r : ℚ))) ++
    (List.range (n + 1)).flatMap (fun k =>
      (List.range (prefAbsBound e k + 1)).map (fun (t : Nat) =>
        prefShiftPoly e k - MvPolynomial.C (t : ℚ))) ++
    (List.range (2 * linEqAbsSum e + 1)).map (fun (s : Nat) =>
      linEqToPoly ℚ e - MvPolynomial.C (((s : ℤ) - (linEqAbsSum e : ℤ) : ℤ) : ℚ))) ++
  [0]

private theorem sigmaPiSigmaAffines_deg_le_one {n : Nat} (allEqs : List (LinEq ℤ n)) :
    ∀ p ∈ sigmaPiSigmaAffines allEqs, p.totalDegree ≤ 1 := by
  intro p hp; unfold sigmaPiSigmaAffines at hp
  rcases List.mem_append.mp hp with h12 | h0
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h1; exact totalDegree_linEqToPoly_le_one e
    · obtain ⟨e, _, he⟩ := List.mem_flatMap.mp h2
      rcases List.mem_append.mp he with hab | hc
      · rcases List.mem_append.mp hab with ha | hb
        · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ha
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hi
          exact totalDegree_sub_C_le_one (totalDegree_shiftTerm_le_one e i) _
        · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hb
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hk
          exact totalDegree_sub_C_le_one (totalDegree_prefShiftPoly_le_one e k) _
      · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hc
        exact totalDegree_sub_C_le_one (totalDegree_linEqToPoly_le_one e) _
  · obtain rfl := List.mem_singleton.mp h0; simp

private theorem resLin_unarySizeLines_bounds {n : Nat} {axioms : List (LinEq ℤ n)}
    (π : ResLinContractProof ℤ axioms) :
    1 ≤ π.unarySizeLines ∧ π.steps.length ≤ π.unarySizeLines ∧
    ∀ C ∈ π.lines, C.length ≤ π.unarySizeLines ∧
      ∀ e ∈ C, linEqBinarySize e ≤ π.unarySizeLines ∧ linEqUnarySize e ≤ π.unarySizeLines ∧
        linEqAbsSum e ≤ π.unarySizeLines ∧ n + 1 ≤ π.unarySizeLines := by
  have hmono := (resLinContract_size_monotone π).2.2
  have ⟨hS1, hsteps, hCb⟩ := resLin_binarySizeLines_bounds π
  refine ⟨by omega, le_trans hsteps hmono, fun C hC => ?_⟩
  have hC_le : clauseUnarySize C ≤ π.unarySizeLines :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hC)
  refine ⟨le_trans (hCb C hC).1 hmono, fun e he => ?_⟩
  have he_u : linEqUnarySize e ≤ clauseUnarySize C := by
    unfold clauseUnarySize
    have h : linEqUnarySize e ≤ (C.map linEqUnarySize).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem he)
    omega
  have he_le : linEqUnarySize e ≤ π.unarySizeLines := le_trans he_u hC_le
  have hb_le := linEqBinarySize_le_linEqUnarySize e
  unfold linEqUnarySize at he_le
  exact ⟨le_trans hb_le (le_trans he_u hC_le), le_trans he_u hC_le, by omega, by omega⟩

/-- **Alekseev Theorem 19 (`alekseev21_thm19_sigmaPiSigmaPC_p_simulates_resLinU`):**
Square-root-free `ΣΠΣ-PC_ℚ` (`SigmaPiSigmaRefutation ℚ`) polynomially simulates unary `Res-Lin_U`
(`ResLinContractProof ℤ axioms`) — even against uncharged line-only unary size `π.unarySizeLines`
(and hence also `π.unarySizeFull`) — using our 100%-self-contained `O(ab)` Lemma 20 DP grid and
monic factor peeling without `.sqrt`:
`ρ.ref.ratSizeFull ≤ 50000 * (π.unarySizeLines + 1) ^ 5`. -/
theorem alekseev21_thm19_sigmaPiSigmaPC_p_simulates_resLinU {n : Nat}
    {axioms : List (LinEq ℤ n)} (π : ResLinContractProof ℤ axioms) :
    ∃ ρ : SigmaPiSigmaRefutation ℚ (resLinAxiomsToExtPC axioms),
      ρ.ref.ratSizeFull ≤ 50000 * (π.unarySizeLines + 1) ^ 5 := by
  classical
  let U := π.unarySizeLines
  have ⟨hU1, hsteps_le, hC_bds⟩ := resLin_unarySizeLines_bounds π
  let allEqs : List (LinEq ℤ n) := π.lines.flatten
  let affs : List (MvPolynomial (Fin n) ℚ) := sigmaPiSigmaAffines allEqs
  let m := affs.length
  have hm_pos : 0 < m := by dsimp only [m, affs, sigmaPiSigmaAffines]; simp
  let extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ :=
    fun k => MvPolynomial.rename Sum.inl (affs[k.val]'k.isLt)
  have hsps : IsSigmaPiSigma extDefs := by
    intro j; dsimp only [extDefs]; constructor
    · exact le_trans (MvPolynomial.totalDegree_rename_le Sum.inl _)
        (sigmaPiSigmaAffines_deg_le_one allEqs _ (List.getElem_mem j.isLt))
    · intro k hk
      have hsub := MvPolynomial.vars_rename (f := (Sum.inl : Fin n → Fin n ⊕ Fin m))
        (affs[j.val]'j.isLt) hk
      simp only [Finset.mem_image] at hsub; obtain ⟨i, _, hi⟩ := hsub; exact Sum.inl_ne_inr hi
  let polyVar : MvPolynomial (Fin n) ℚ → Fin m := fun p =>
    if h : p ∈ affs then
      ⟨affs.findIdx (fun q => decide (q = p)),
        List.findIdx_lt_length.mpr ⟨p, h, decide_eq_true rfl⟩⟩
    else ⟨0, hm_pos⟩
  have hpolyVar_def : ∀ {p : MvPolynomial (Fin n) ℚ}, p ∈ affs →
      extDefs (polyVar p) = MvPolynomial.rename Sum.inl p := by
    intro p hp; dsimp only [polyVar, extDefs]; simp only [hp, ↓reduceDIte]
    have hpred := List.findIdx_getElem (p := fun q => decide (q = p)) (xs := affs)
      (w := List.findIdx_lt_length.mpr ⟨p, hp, decide_eq_true rfl⟩)
    rw [of_decide_eq_true hpred]
  let varOf : LinEq ℤ n → Fin m := fun e => polyVar (linEqToPoly ℚ e)
  have hmem_linEq : ∀ {e : LinEq ℤ n}, e ∈ allEqs → linEqToPoly ℚ e ∈ affs := fun he =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))
  have hmem_shift : ∀ {e : LinEq ℤ n}, e ∈ allEqs → ∀ (i : Fin n) (r : Nat),
      r ≤ (e.coeffs i).natAbs → shiftTerm e i - MvPolynomial.C (r : ℚ) ∈ affs := by
    intro e he i r hr
    apply List.mem_append_left; apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
    apply List.mem_append_left; apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
    exact List.mem_map_of_mem
      (f := fun r : Nat => shiftTerm e i - MvPolynomial.C (r : ℚ))
      (List.mem_range.mpr (Nat.lt_succ_of_le hr))
  have hmem_pref : ∀ {e : LinEq ℤ n}, e ∈ allEqs → ∀ (k : Nat), k ≤ n →
      ∀ (t : Nat), t ≤ prefAbsBound e k → prefShiftPoly e k - MvPolynomial.C (t : ℚ) ∈ affs := by
    intro e he k hk t ht
    apply List.mem_append_left; apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
    apply List.mem_append_left; apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), ?_⟩
    exact List.mem_map_of_mem
      (f := fun t : Nat => prefShiftPoly e k - MvPolynomial.C (t : ℚ))
      (List.mem_range.mpr (Nat.lt_succ_of_le ht))
  have hmem_val : ∀ {e : LinEq ℤ n}, e ∈ allEqs → ∀ (s : Nat), s ≤ 2 * linEqAbsSum e →
      linEqToPoly ℚ e - MvPolynomial.C (((s : ℤ) - (linEqAbsSum e : ℤ) : ℤ) : ℚ) ∈ affs := by
    intro e he s hs
    apply List.mem_append_left; apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
    apply List.mem_append_right
    exact List.mem_map_of_mem
      (f := fun s : Nat =>
        linEqToPoly ℚ e - MvPolynomial.C (((s : ℤ) - (linEqAbsSum e : ℤ) : ℤ) : ℚ))
      (List.mem_range.mpr (Nat.lt_succ_of_le hs))
  let axPC := resLinAxiomsToExtPC axioms
  have hU_pows : 1 ≤ U + 1 ∧ (U + 1) ^ 2 ≤ (U + 1) ^ 3 ∧ (U + 1) ^ 3 ≤ (U + 1) ^ 4 := by
    have h1 : 1 ≤ U + 1 := by omega
    have h2 : (U + 1) ^ 2 ≤ (U + 1) ^ 3 := Nat.pow_le_pow_right h1 (by omega)
    have h3 : (U + 1) ^ 3 ≤ (U + 1) ^ 4 := Nat.pow_le_pow_right h1 (by omega)
    exact ⟨h1, h2, h3⟩
  -- Contraction callback in `ΣΠΣ-PC_ℚ` (NO `.sqrt`!).
  have hcontract_sps : ∀ (pAcc : List (MvPolynomial (Fin n ⊕ Fin m) ℚ))
      (e : LinEq ℤ n) (r : ResLinClause ℤ n) (pIdx : Nat),
      (e :: e :: r) ∈ π.lines → pIdx < pAcc.length →
      pAcc.getD pIdx 0 = MvPolynomial.X (Sum.inr (varOf e)) *
        (MvPolynomial.X (Sum.inr (varOf e)) * clausePoly varOf r) →
      ∃ (emit : List (ExtPCStep ℚ n m)) (outIdx : Nat),
        extPCStepsValid false axPC extDefs pAcc emit ∧
        outIdx < (extPCRun axPC extDefs pAcc emit).length ∧
        (extPCRun axPC extDefs pAcc emit).getD outIdx 0 =
          MvPolynomial.X (Sum.inr (varOf e)) * clausePoly varOf r ∧
        stepsRatSizeFull axPC extDefs pAcc emit ≤ 49000 * (U + 1) ^ 4 := by
    intro pAcc e r pIdx hC_mem hp_lt hp_eq
    have he_all : e ∈ allEqs := List.mem_flatten.mpr ⟨e :: e :: r, hC_mem, List.mem_cons_self⟩
    have hCb := hC_bds _ hC_mem
    have ⟨he_bin, he_un, hMe_le, hn_le⟩ := hCb.2 e List.mem_cons_self
    have hr_len : r.length ≤ U := by have := hCb.1; simp only [List.length_cons] at this; omega
    let Me := linEqAbsSum e
    -- Stage 1: fold `k = 0 .. n` via Lemma 20.
    let prefVar : Nat → Nat → Fin m := fun k t =>
      polyVar (prefShiftPoly e k - MvPolynomial.C (t : ℚ))
    have hpref_def : ∀ (k : Nat), k ≤ n → ∀ (t : Nat), t ≤ prefAbsBound e k →
        extDefs (prefVar k t) =
          MvPolynomial.rename Sum.inl (prefShiftPoly e k) - MvPolynomial.C (t : ℚ) := by
      intro k hk t ht
      dsimp only [prefVar]
      rw [hpolyVar_def (hmem_pref he_all k hk t ht), map_sub, MvPolynomial.rename_C]
    have hfold : ∀ (k : Nat) (hk : k ≤ n),
        ∃ (emitF : List (ExtPCStep ℚ n m)) (idxF : Nat),
          extPCStepsValid false axPC extDefs pAcc emitF ∧
          idxF < (extPCRun axPC extDefs pAcc emitF).length ∧
          (extPCRun axPC extDefs pAcc emitF).getD idxF 0 =
            ((rangeExtVars (n := n) (prefVar k) 0 (prefAbsBound e k + 1)).map MvPolynomial.X).prod ∧
          stepsRatSizeFull axPC extDefs pAcc emitF ≤ 2 + k * (10000 * (U + 1) ^ 3) := by
      intro k; induction k with
      | zero =>
          intro _
          have h0_def : extDefs (prefVar 0 0) = 0 := by
            rw [hpref_def 0 (Nat.zero_le n) 0 (Nat.zero_le _), prefShiftPoly_zero, map_zero]; simp
          let s0 : ExtPCStep ℚ n m := .extAxiom (prefVar 0 0)
          refine ⟨[s0], pAcc.length, by simp [extPCStepsValid, extPCStepValid, s0],
            by rw [extPCRun_length]; simp, ?_, ?_⟩
          · simp only [extPCRun, extPCEvalStep, extAxiomPoly, s0, getD_append_self, h0_def, sub_zero]
            rw [prefAbsBound_zero]; simp [rangeExtVars]
          · rw [stepsRatSizeFull_singleton]
            simp [extPCEvalStep, extAxiomPoly, ratStepScalarSize, s0, h0_def, ratPolyBitSize_X]
      | succ k' ih =>
          intro hk
          obtain ⟨emitP, idxP, hvalP, hidxP_lt, hidxP_eq, hszP⟩ := ih (by omega)
          let curAcc := extPCRun axPC extDefs pAcc emitP
          let ik : Fin n := ⟨k', by omega⟩
          let wVar : Nat → Fin m := fun t => polyVar (shiftTerm e ik - MvPolynomial.C (t : ℚ))
          have hwDef : ∀ t ≤ (e.coeffs ik).natAbs,
              extDefs (wVar t) = MvPolynomial.rename Sum.inl (shiftTerm e ik) - MvPolynomial.C (t : ℚ) := by
            intro t ht; dsimp only [wVar]
            rw [hpolyVar_def (hmem_shift he_all ik t ht), map_sub, MvPolynomial.rename_C]
          obtain ⟨emitW, idxW, hvalW, hidxW_lt, hidxW_eq, hszW⟩ :=
            derive_shiftTerm_prod axioms extDefs e ik wVar hwDef curAcc
          let accW := extPCRun axPC extDefs curAcc emitW
          have hidxP_cur : idxP < curAcc.length := hidxP_lt
          have hidxP_W : idxP < accW.length := by dsimp only [accW]; rw [extPCRun_length]; omega
          have hP_W : accW.getD idxP 0 =
              ((rangeExtVars (n := n) (prefVar k') 0 (prefAbsBound e k' + 1)).map MvPolynomial.X).prod := by
            dsimp only [accW]; rw [extPCRun_getD_prefix axPC extDefs curAcc emitW hidxP_lt, hidxP_eq]
          let a := prefAbsBound e k'; let b := (e.coeffs ik).natAbs
          have hab : prefAbsBound e (k' + 1) = a + b := prefAbsBound_succ e (by omega)
          have hzDef : ∀ t ≤ a + b,
              extDefs (prefVar (k' + 1) t) =
                (MvPolynomial.rename Sum.inl (prefShiftPoly e k') +
                  MvPolynomial.rename Sum.inl (shiftTerm e ik)) - MvPolynomial.C (t : ℚ) := by
            intro t ht
            rw [hpref_def (k' + 1) hk t (by omega), prefShiftPoly_succ e (by omega), map_add]
          obtain ⟨emitDP, idxDP, hvalDP, hidxDP_lt, hidxDP_eq, hszDP⟩ :=
            alekseev21_lem20_sum_product_dp axPC extDefs
              (MvPolynomial.rename Sum.inl (prefShiftPoly e k'))
              (MvPolynomial.rename Sum.inl (shiftTerm e ik))
              a b (prefVar k') wVar (prefVar (k' + 1))
              (hpref_def k' (by omega)) hwDef hzDef
              accW idxP idxW hidxP_W hidxW_lt hP_W hidxW_eq
          refine ⟨emitP ++ emitW ++ emitDP, idxDP,
            (extPCStepsValid_append axPC extDefs pAcc (emitP ++ emitW) emitDP).mpr
              ⟨(extPCStepsValid_append axPC extDefs pAcc emitP emitW).mpr ⟨hvalP, hvalW⟩,
                by rw [extPCRun_append]; exact hvalDP⟩,
            by rw [extPCRun_append, extPCRun_append]; exact hidxDP_lt,
            by rw [extPCRun_append, extPCRun_append, hidxDP_eq, hab], ?_⟩
          rw [stepsRatSizeFull_append, stepsRatSizeFull_append, extPCRun_append]
          change stepsRatSizeFull axPC extDefs pAcc emitP +
            stepsRatSizeFull axPC extDefs curAcc emitW +
            stepsRatSizeFull axPC extDefs accW emitDP ≤ _
          have ha_le : a ≤ U := le_trans (prefAbsBound_le e k') hMe_le
          have hb_le : b ≤ U := by
            have h1' : b ≤ ∑ i : Fin n, (e.coeffs i).natAbs :=
              Finset.single_le_sum (f := fun i => (e.coeffs i).natAbs)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ ik)
            have h2' : e.rhs.natAbs + ∑ i : Fin n, (e.coeffs i).natAbs ≤ U := hMe_le
            exact le_trans h1' (le_trans (Nat.le_add_left _ e.rhs.natAbs) h2')
          have hab_le : a + b ≤ U := by rw [← hab]; exact le_trans (prefAbsBound_le e (k' + 1)) hMe_le
          have hA_sz : ratPolyBitSize (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
              (prefShiftPoly e k')) ≤ 4 * U := by
            rw [ratPolyBitSize_rename_eq Sum.inl_injective]
            exact le_trans (ratPolyBitSize_prefShiftPoly_le e k') (Nat.mul_le_mul_left 4 he_un)
          have hB_sz : ratPolyBitSize (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
              (shiftTerm e ik)) ≤ 6 * U + 12 := by
            rw [ratPolyBitSize_rename_eq Sum.inl_injective]
            exact le_trans (ratPolyBitSize_shiftTerm_le e ik)
              (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hb_le) 12)
          have hdp_bd : stepsRatSizeFull axPC extDefs accW emitDP ≤ 6000 * (U + 1) ^ 3 := by
            have h1a : a + 2 ≤ 2 * (U + 1) := by
              have := ha_le; have := hU1; clear * - this ha_le hU1; omega
            have h1b : b + 2 ≤ 2 * (U + 1) := by
              have := hb_le; have := hU1; clear * - this hb_le hU1; omega
            have h1' : (a + 2) * (b + 2) ≤ (2 * (U + 1)) * (2 * (U + 1)) := Nat.mul_le_mul h1a h1b
            have h2' : 80 * (ratPolyBitSize (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
                  (prefShiftPoly e k')) +
                ratPolyBitSize (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
                  (shiftTerm e ik)) + a + b + 4) ≤ 80 * (16 * (U + 1)) := by
              have hinner : ratPolyBitSize (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
                  (prefShiftPoly e k')) +
                ratPolyBitSize (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
                  (shiftTerm e ik)) + a + b + 4 ≤ 16 * (U + 1) := by
                clear * - hA_sz hB_sz hab_le hU1; omega
              exact Nat.mul_le_mul_left 80 hinner
            have h3' := Nat.mul_le_mul h1' h2'
            have h4' : (2 * (U + 1)) * (2 * (U + 1)) * (80 * (16 * (U + 1))) = 5120 * (U + 1) ^ 3 := by ring
            have h5' : 5120 * (U + 1) ^ 3 ≤ 6000 * (U + 1) ^ 3 :=
              Nat.mul_le_mul_right _ (by decide)
            exact le_trans hszDP (le_trans h3' (h4' ▸ h5'))
          have hW_bd : stepsRatSizeFull axPC extDefs curAcc emitW ≤ 2500 * (U + 1) ^ 3 := by
            have hsq : (b + 1) ^ 2 ≤ (U + 1) ^ 2 := Nat.pow_le_pow_left (Nat.add_le_add_right hb_le 1) 2
            exact le_trans hszW (Nat.mul_le_mul_left 2500 (le_trans hsq hU_pows.2.1))
          have hstep_sum : (2 + k' * (10000 * (U + 1) ^ 3)) + 2500 * (U + 1) ^ 3 +
              6000 * (U + 1) ^ 3 ≤ 2 + (k' + 1) * (10000 * (U + 1) ^ 3) := by
            rw [Nat.succ_mul k']; clear * -; omega
          exact le_trans (Nat.add_le_add (Nat.add_le_add hszP hW_bd) hdp_bd) hstep_sum
    -- Stage 2: pad `prefShiftPoly e n` to full `∏_{s=0}^{2*Me} valVar s`, then peel `s ≠ Me`!
    obtain ⟨emitF, idxF, hvalF, hidxF_lt, hidxF_eq, hszF⟩ := hfold n le_rfl
    let accF := extPCRun axPC extDefs pAcc emitF
    let Be := prefAbsBound e n
    let valVar : Nat → Fin m := fun s =>
      polyVar (linEqToPoly ℚ e - MvPolynomial.C (((s : ℤ) - (Me : ℤ) : ℤ) : ℚ))
    have hvalVar_def : ∀ s ≤ 2 * Me,
        extDefs (valVar s) =
          MvPolynomial.rename Sum.inl (linEqToPoly ℚ e) -
            MvPolynomial.C (((s : ℤ) - (Me : ℤ) : ℤ) : ℚ) := by
      intro s hs; dsimp only [valVar]
      rw [hpolyVar_def (hmem_val he_all s hs), map_sub, MvPolynomial.rename_C]
    have hvalVar_mid : valVar Me = varOf e := by dsimp only [valVar, varOf]; congr 1; simp
    have hBe_sum : Be + e.rhs.natAbs = Me := by
      dsimp only [Be, Me, linEqAbsSum, prefAbsBound]
      rw [List.take_of_length_le (by simp), ← List.sum_toFinset _ (List.nodup_finRange n)]
      have hto : (List.finRange n).toFinset = Finset.univ := by ext i; simp
      rw [hto]; omega
    have hs0_nonneg : 0 ≤ (Me : ℤ) - (negShift e : ℤ) - e.rhs := by
      have h1' := negShift_le_prefAbsBound e; have h2' : e.rhs ≤ (e.rhs.natAbs : ℤ) := Int.le_natAbs
      omega
    let s0 : Nat := ((Me : ℤ) - (negShift e : ℤ) - e.rhs).toNat
    have hs0_cast : (s0 : ℤ) = (Me : ℤ) - (negShift e : ℤ) - e.rhs :=
      Int.toNat_of_nonneg hs0_nonneg
    have hs0_upper : s0 + Be ≤ 2 * Me := by
      have hneg : -(e.rhs.natAbs : ℤ) ≤ e.rhs := by
        have h := Int.le_natAbs (a := -e.rhs); rw [Int.natAbs_neg] at h; omega
      omega
    have hpref_eq_val : ∀ t : Nat, prefVar n t = valVar (s0 + t) := by
      intro t; dsimp only [prefVar, valVar]; congr 1; rw [prefShiftPoly_n_eq e]
      have hsub : (((s0 + t : Nat) : ℤ) - (Me : ℤ) : ℤ) = (t : ℤ) - ((negShift e : ℤ) + e.rhs) := by omega
      rw [hsub]; simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, map_sub, map_add]; ring
    let padLow := rangeExtVars (n := n) valVar 0 s0
    let padHigh := rangeExtVars (n := n) valVar (s0 + Be + 1) (2 * Me - (s0 + Be))
    let varsP : List (Fin n ⊕ Fin m) := r.map fun e' => (Sum.inr (varOf e') : Fin n ⊕ Fin m)
    let padAll := padLow ++ padHigh ++ varsP
    let mulPad := emitMulVars accF.length idxF padAll
    have hmulPad := emitMulVars_spec (allowSqrt := false) axPC extDefs padAll accF idxF hidxF_lt
    let accPad := extPCRun axPC extDefs accF mulPad.1
    let peelIndices : List Nat := List.range Me ++ (List.range Me).map (fun d => Me + 1 + d)
    let peelVars : List (Fin n ⊕ Fin m) := peelIndices.map fun s => Sum.inr (valVar s)
    have hpad_eq : accPad.getD mulPad.2 0 =
        MvPolynomial.X (Sum.inr (varOf e)) * (varsP.map MvPolynomial.X).prod *
          (peelVars.map MvPolynomial.X).prod := by
      dsimp only [accPad, mulPad]; rw [hmulPad.2.2.2.1, hidxF_eq]
      dsimp only [padAll]; simp only [List.map_append, List.prod_append]
      have hmid_rew : ((rangeExtVars (n := n) (prefVar n) 0 (Be + 1)).map
            (MvPolynomial.X (R := ℚ))).prod =
          ((rangeExtVars (n := n) valVar s0 (Be + 1)).map (MvPolynomial.X (R := ℚ))).prod := by
        unfold rangeExtVars; rw [List.map_map, List.map_map]
        congr 1; apply List.map_congr_left; intro d _; simp [hpref_eq_val]
      have hfull_all : (padLow.map (MvPolynomial.X (R := ℚ))).prod *
          ((rangeExtVars (n := n) (prefVar n) 0 (Be + 1)).map (MvPolynomial.X (R := ℚ))).prod *
          (padHigh.map (MvPolynomial.X (R := ℚ))).prod =
          ((rangeExtVars (n := n) valVar 0 (2 * Me + 1)).map (MvPolynomial.X (R := ℚ))).prod := by
        rw [hmid_rew]
        dsimp only [padLow, padHigh]
        have h1' := rangeExtVars_prod_add (n := n) valVar 0 s0 (Be + 1)
        have h2' := rangeExtVars_prod_add (n := n) valVar 0 (s0 + (Be + 1)) (2 * Me - (s0 + Be))
        rw [Nat.zero_add] at h1' h2'
        have hlen : s0 + (Be + 1) + (2 * Me - (s0 + Be)) = 2 * Me + 1 := by omega
        have hoff : s0 + (Be + 1) = s0 + Be + 1 := by omega
        rw [hlen, hoff] at h2'
        rw [← h1', hoff, ← h2']
      have hsplit_mid :
          ((rangeExtVars (n := n) valVar 0 (2 * Me + 1)).map (MvPolynomial.X (R := ℚ))).prod =
          MvPolynomial.X (Sum.inr (varOf e)) * (peelVars.map (MvPolynomial.X (R := ℚ))).prod := by
        have hlen : 2 * Me + 1 = Me + (1 + Me) := by omega
        rw [hlen, rangeExtVars_prod_add, Nat.zero_add,
          show 1 + Me = Me + 1 from Nat.add_comm _ _, rangeExtVars_prod_succ_left, hvalVar_mid]
        dsimp only [peelVars, peelIndices, rangeExtVars]
        simp only [List.map_append, List.prod_append, List.map_map, Function.comp_def, Nat.zero_add]
        ring
      calc (padLow.map MvPolynomial.X).prod * (padHigh.map MvPolynomial.X).prod *
            (varsP.map MvPolynomial.X).prod *
            ((rangeExtVars (n := n) (prefVar n) 0 (Be + 1)).map MvPolynomial.X).prod
          = ((padLow.map MvPolynomial.X).prod *
              ((rangeExtVars (n := n) (prefVar n) 0 (Be + 1)).map MvPolynomial.X).prod *
              (padHigh.map MvPolynomial.X).prod) * (varsP.map MvPolynomial.X).prod := by ring
        _ = (MvPolynomial.X (Sum.inr (varOf e)) * (peelVars.map MvPolynomial.X).prod) *
              (varsP.map MvPolynomial.X).prod := by rw [hfull_all, hsplit_mid]
        _ = MvPolynomial.X (Sum.inr (varOf e)) * (varsP.map MvPolynomial.X).prod *
              (peelVars.map MvPolynomial.X).prod := by ring
    -- Stage 3: peel off all `2 * Me` factors in `peelIndices`.
    have hpeel_loop : ∀ (rem : List Nat) (curAcc : List (MvPolynomial (Fin n ⊕ Fin m) ℚ))
        (curIdx : Nat), (∀ s ∈ rem, s ≤ 2 * Me ∧ s ≠ Me) →
        pIdx < curAcc.length → curIdx < curAcc.length →
        curAcc.getD pIdx 0 = MvPolynomial.X (Sum.inr (varOf e)) *
          (MvPolynomial.X (Sum.inr (varOf e)) * (varsP.map MvPolynomial.X).prod) →
        curAcc.getD curIdx 0 = MvPolynomial.X (Sum.inr (varOf e)) * (varsP.map MvPolynomial.X).prod *
          ((rem.map fun s => (Sum.inr (valVar s) : Fin n ⊕ Fin m)).map MvPolynomial.X).prod →
        ∃ (emitP : List (ExtPCStep ℚ n m)) (finIdx : Nat),
          extPCStepsValid false axPC extDefs curAcc emitP ∧
          finIdx < (extPCRun axPC extDefs curAcc emitP).length ∧
          (extPCRun axPC extDefs curAcc emitP).getD finIdx 0 =
            MvPolynomial.X (Sum.inr (varOf e)) * (varsP.map MvPolynomial.X).prod ∧
          stepsRatSizeFull axPC extDefs curAcc emitP ≤
            rem.length * (30 * (2 * U + Me + 4) + (1 + varsP.length + rem.length) * (4 * Me + 50)) := by
      intro rem; induction rem with
      | nil =>
          intro curAcc curIdx _ _ hcur_lt _ hcur_eq
          exact ⟨[], curIdx, trivial, hcur_lt, by simpa [extPCRun] using hcur_eq, by simp⟩
      | cons s rest ih =>
          intro curAcc curIdx hne hp_c hcur_c hp_ceq hcur_ceq
          have ⟨hs_le, hs_ne⟩ := hne s List.mem_cons_self
          let rZ : ℤ := (s : ℤ) - (Me : ℤ)
          have hrZ_ne : rZ ≠ 0 := by dsimp only [rZ]; omega
          have hrZ_abs : rZ.natAbs ≤ Me := by dsimp only [rZ]; omega
          let varsR : List (Fin n ⊕ Fin m) := rest.map fun s' => Sum.inr (valVar s')
          have hcur_rearr : curAcc.getD curIdx 0 =
              MvPolynomial.X (Sum.inr (valVar s)) * MvPolynomial.X (Sum.inr (varOf e)) *
                (varsP.map MvPolynomial.X).prod * (varsR.map MvPolynomial.X).prod := by
            rw [hcur_ceq]; dsimp only [varsR]; simp only [List.map_cons, List.prod_cons]; ring
          obtain ⟨emit1, midIdx, hval1, hmid_lt, hmid_eq, hsz1⟩ :=
            peel_single_factor axPC extDefs
              (MvPolynomial.rename Sum.inl (linEqToPoly ℚ e)) (varOf e) (valVar s)
              hrZ_ne (hpolyVar_def (hmem_linEq he_all)) (hvalVar_def s hs_le)
              varsP varsR curAcc pIdx curIdx hp_c hcur_c hp_ceq hcur_rearr
          let nextAcc := extPCRun axPC extDefs curAcc emit1
          have hp_n : pIdx < nextAcc.length := by dsimp only [nextAcc]; rw [extPCRun_length]; omega
          have hp_neq : nextAcc.getD pIdx 0 = MvPolynomial.X (Sum.inr (varOf e)) *
              (MvPolynomial.X (Sum.inr (varOf e)) * (varsP.map MvPolynomial.X).prod) := by
            dsimp only [nextAcc]; rw [extPCRun_getD_prefix axPC extDefs curAcc emit1 hp_c, hp_ceq]
          obtain ⟨emit2, finIdx, hval2, hfin_lt, hfin_eq, hsz2⟩ :=
            ih nextAcc midIdx (fun s' hs' => hne s' (List.mem_cons_of_mem _ hs'))
              hp_n hmid_lt hp_neq hmid_eq
          refine ⟨emit1 ++ emit2, finIdx,
            (extPCStepsValid_append axPC extDefs curAcc emit1 emit2).mpr ⟨hval1, hval2⟩,
            by rw [extPCRun_append]; exact hfin_lt, by rw [extPCRun_append]; exact hfin_eq, ?_⟩
          rw [stepsRatSizeFull_append]
          have hL_sz : ratPolyBitSize (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
              (linEqToPoly ℚ e)) ≤ 2 * U := by
            rw [ratPolyBitSize_rename_eq Sum.inl_injective]
            exact le_trans (ratPolyBitSize_linEqToPoly_le e) (by omega)
          have hR_len : varsR.length = rest.length := List.length_map _
          let Bcell := 30 * (2 * U + Me + 4) + (1 + varsP.length + (s :: rest).length) * (4 * Me + 50)
          have h1_bd : stepsRatSizeFull axPC extDefs curAcc emit1 ≤ Bcell := by
            have ha' : 30 * (ratPolyBitSize (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
                (linEqToPoly ℚ e)) + rZ.natAbs + 4) ≤ 30 * (2 * U + Me + 4) := by omega
            have hb' : (1 + varsP.length + varsR.length) * (4 * rZ.natAbs + 50) ≤
                (1 + varsP.length + (s :: rest).length) * (4 * Me + 50) :=
              Nat.mul_le_mul (by rw [hR_len]; simp) (by omega)
            exact le_trans hsz1 (Nat.add_le_add ha' hb')
          have h2_bd : stepsRatSizeFull axPC extDefs nextAcc emit2 ≤ rest.length * Bcell :=
            le_trans hsz2 (Nat.mul_le_mul_left rest.length
              (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simp)) _))
          have htot : Bcell + rest.length * Bcell = (s :: rest).length * Bcell := by
            simp only [List.length_cons, Nat.succ_mul, Nat.add_comm]
          exact le_trans (Nat.add_le_add h1_bd h2_bd) (le_of_eq htot)
    have hp_pad : pIdx < accPad.length := by
      dsimp only [accPad, accF]; rw [extPCRun_length, extPCRun_length]; omega
    have hp_pad_eq : accPad.getD pIdx 0 = MvPolynomial.X (Sum.inr (varOf e)) *
        (MvPolynomial.X (Sum.inr (varOf e)) * (varsP.map MvPolynomial.X).prod) := by
      dsimp only [accPad, accF]
      rw [extPCRun_getD_prefix axPC extDefs accF mulPad.1 (by rw [extPCRun_length]; omega),
        extPCRun_getD_prefix axPC extDefs pAcc emitF hp_lt, hp_eq, clausePoly_eq_prodX]
    have hpeel_valid : ∀ s ∈ peelIndices, s ≤ 2 * Me ∧ s ≠ Me := by
      intro s hs; dsimp only [peelIndices] at hs
      rcases List.mem_append.mp hs with h1 | h2
      · rw [List.mem_range] at h1; omega
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h2; rw [List.mem_range] at hd; omega
    obtain ⟨emitPeel, finIdx, hvalPeel, hfin_lt, hfin_eq, hszPeel⟩ :=
      hpeel_loop peelIndices accPad mulPad.2 hpeel_valid hp_pad hmulPad.2.2.1 hp_pad_eq hpad_eq
    refine ⟨emitF ++ mulPad.1 ++ emitPeel, finIdx,
      (extPCStepsValid_append axPC extDefs pAcc (emitF ++ mulPad.1) emitPeel).mpr
        ⟨(extPCStepsValid_append axPC extDefs pAcc emitF mulPad.1).mpr ⟨hvalF, hmulPad.2.1⟩,
          by rw [extPCRun_append]; exact hvalPeel⟩,
      by rw [extPCRun_append, extPCRun_append]; exact hfin_lt,
      by rw [extPCRun_append, extPCRun_append, hfin_eq, clausePoly_eq_prodX], ?_⟩
    rw [stepsRatSizeFull_append, stepsRatSizeFull_append, extPCRun_append]
    change stepsRatSizeFull axPC extDefs pAcc emitF +
      stepsRatSizeFull axPC extDefs accF mulPad.1 +
      stepsRatSizeFull axPC extDefs accPad emitPeel ≤ _
    rw [hmulPad.2.2.2.2, hidxF_eq, ratPolyBitSize_prodX]
    have hF_bd : stepsRatSizeFull axPC extDefs pAcc emitF ≤ 10002 * (U + 1) ^ 4 := by
      have h1' : n * (10000 * (U + 1) ^ 3) ≤ (U + 1) * (10000 * (U + 1) ^ 3) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2' : (U + 1) * (10000 * (U + 1) ^ 3) = 10000 * (U + 1) ^ 4 := by ring
      have h3' : 1 ≤ (U + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
      omega
    have hpad_bd : padAll.length * 2 ≤ 6 * (U + 1) ^ 4 := by
      have hlen : padAll.length ≤ 3 * (U + 1) := by
        dsimp only [padAll, padLow, padHigh, varsP]
        simp only [List.length_append, List.length_map, rangeExtVars_length]; omega
      have hpow : U + 1 ≤ (U + 1) ^ 4 := le_trans (by rw [sq]; exact Nat.le_mul_self _)
        (le_trans hU_pows.2.1 hU_pows.2.2)
      omega
    have hpeel_bd : stepsRatSizeFull axPC extDefs accPad emitPeel ≤ 2000 * (U + 1) ^ 4 := by
      have hplen : peelIndices.length = 2 * Me := by dsimp only [peelIndices]; simp; omega
      have hvP : varsP.length = r.length := List.length_map _
      have hA : peelIndices.length ≤ 2 * (U + 1) := by omega
      have hB : 30 * (2 * U + Me + 4) ≤ 120 * (U + 1) := by omega
      have hC1 : 1 + varsP.length + peelIndices.length ≤ 4 * (U + 1) := by omega
      have hC2 : 4 * Me + 50 ≤ 54 * (U + 1) := by omega
      have hC : (1 + varsP.length + peelIndices.length) * (4 * Me + 50) ≤ 216 * (U + 1) ^ 2 := by
        calc (1 + varsP.length + peelIndices.length) * (4 * Me + 50)
            ≤ (4 * (U + 1)) * (54 * (U + 1)) := Nat.mul_le_mul hC1 hC2
          _ = 216 * (U + 1) ^ 2 := by ring
      have hlin_sq : U + 1 ≤ (U + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      have hBC : 30 * (2 * U + Me + 4) + (1 + varsP.length + peelIndices.length) * (4 * Me + 50) ≤
          336 * (U + 1) ^ 2 := by omega
      have hprod : peelIndices.length * (30 * (2 * U + Me + 4) +
          (1 + varsP.length + peelIndices.length) * (4 * Me + 50)) ≤ 672 * (U + 1) ^ 3 := by
        calc _ ≤ (2 * (U + 1)) * (336 * (U + 1) ^ 2) := Nat.mul_le_mul hA hBC
          _ = 672 * (U + 1) ^ 3 := by ring
      exact le_trans hszPeel (le_trans hprod (by have := hU_pows.2.2; omega))
    omega
  -- Invoke `simulate_resLin_core` with `allowSqrt = false` and our `ΣΠΣ-PC_ℚ` contraction callback!
  have hB_ge : 1150 * (U + 1) ^ 2 ≤ 49000 * (U + 1) ^ 4 := by
    have := le_trans hU_pows.2.1 hU_pows.2.2; omega
  obtain ⟨ρ, _, _, hρ_sps, hρ_sz⟩ := simulate_resLin_core (allowSqrt := false) π extDefs hsps.acyclic
    varOf U (49000 * (U + 1) ^ 4) hU1 hB_ge
    (fun C hC => ⟨(hC_bds C hC).1, fun e he =>
      ⟨hpolyVar_def (hmem_linEq (List.mem_flatten.mpr ⟨C, hC, he⟩)), ((hC_bds C hC).2 e he).1⟩⟩)
    hcontract_sps
  refine ⟨⟨ρ, hρ_sps hsps⟩, ?_⟩
  have h1 : π.steps.length * (49000 * (U + 1) ^ 4) ≤ U * (49000 * (U + 1) ^ 4) :=
    Nat.mul_le_mul_right _ hsteps_le
  have h2 : U * (49000 * (U + 1) ^ 4) + 6 ≤ 50000 * (U + 1) ^ 5 := by
    have ha : U * (49000 * (U + 1) ^ 4) ≤ (U + 1) * (49000 * (U + 1) ^ 4) :=
      Nat.mul_le_mul_right _ (Nat.le_succ U)
    have hb : (U + 1) * (49000 * (U + 1) ^ 4) = 49000 * (U + 1) ^ 5 := by ring
    have hc : 1 ≤ (U + 1) ^ 5 := Nat.one_le_pow 5 (U + 1) (by omega)
    omega
  exact le_trans hρ_sz (le_trans (Nat.add_le_add_right h1 6) h2)

end PNP.Alekseev21ResLinSimulationCore
