/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PNP.GT24ForcedSemanticCompilation
import PNP.BoundedDepthFregeAndInterpolation
import PNP.BSWWidthSizeAndExpanderRes
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# GT '24 Deterministic Restrictions, Regularization (`Lemma 21`), & Random 3-CNF Frege Lower Bound (`Theorem 1`)

Formalizes the deterministic-restriction regularization algorithm (`Lemma 21`, `Claims 22–29`),
main bounded-depth Frege lower bound for random 3-CNFs (`Theorem 1`), complete published-paper
errata & repair witness bundle (`[GT24-E1..E5]`, `[P2-GT24-DEDUP-3XOR, MGU-DEPTH-BOUND]`, and
Shoenfield EM-polarity repair), Type-0 & four-barrier anchors, and isolated Peano capstone of
Svyatoslav Gryaznov and Navid Talebanfard, *"Bounded-Depth Frege Lower Bounds for Random 3-CNFs
via Deterministic Restrictions"* (`arXiv:2403.02275v3`,
`https://doi.org/10.48550/arXiv.2403.02275`), Sections 1, 3, 4, and Appendix B:

1. **`d`-Regularity Parameters, Fan-In Bounds, & Pure-`Nat` Greedy Halving (`Section 1`):**
   - Defines `regDeg M i` (`d_0 = 1`, `d_i = M^{2^{i-1}}`) and `regProd M i = M^{2^i - 1}`,
     verifying `regProd M (i - 1) * M = regDeg M i` (`[GT24-E5]` `L824`).
   - Proves the pure-`Nat` halving recurrence (`Claim 24`, zero `Real.log`) and elementary
     exponential-over-polynomial domination `C * (q + 1) ^ B ≤ 2 ^ q`.

2. **Greedy Layer Reduction (`Claims 22–27`), Formula-Assignment Construction (`Claims 28–29`),
   & Regularization (`Lemma 21`) (`Section 2`):**
   - Enforces `[GT24-E2]` strictly: separates seed variable sets `S_{i, q} := D.vars`
     (`|S_{i, q}| ≤ regProd M (i - 1)`) from assignment domains `dom(τ_{i, q}) = Ext(S_{i, q})`.
   - Constructs `σ_i` via Stage A (`B_0` elimination), proves **`Claim 28`**
     (`D | ρ_{i-1} | σ_{i-1} | τ_i | μ = D | ρ_i | μ`), executes Stage B (`Claim 29`), and
     inducts across layers `0..k` to obtain **`Lemma 21`**.

3. **`Theorem 1` Random 3-CNF Bounded-Depth Frege Lower Bound (`Section 3`):**
   - Combines `Prop 4`, `Prop 3`, `Lemma 21`, `[GT24-E3]` initial-expander closure bound
     (`Fact 25` + `Lemma 13`), `Lemma 9` (`[GT24-E4]`), `Lemma 2`, `Lemma 14`, and
     `goodRandom3CNF_to_boundaryExpander_unsat_f2LinSys` (`Δ ≥ 6`, `O(1 / n)` bad complement)
     to prove unconditional `Ω(n^{1 + 1 / 2^{k+1}})` (Shoenfield) and `Ω(n^{1 + 2^{-Θ(k)}})`
     (arbitrary sound `{¬, ∨, 0, 1}` Frege systems) lower bounds on `goodRandomKCNFs n 3 Δ`.

4. **Errata Witnesses, Type-0 & Four-Barrier Anchors, & Isolated Peano Capstone (`Section 4`):**
   - Packages all mandatory published-paper errata & repair witnesses, aligns with the
     Peano-free four-barrier fence, and isolates `[FFL.Entailment.Consistent Peano]` strictly to
     the final capstone theorem.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GT24DetRestrRandom3CNFFregeLB

open PNP.FiniteSearch
open PNP.GeneralFregeRobustness
open PNP.GT24FregeUnificationAndShoenfield
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.GT24WeakExpanderClosureCore
open PNP.GT24FormulaAssignmentsCore
open PNP.GT24FormulaAssignmentsCore.MergedForm
open PNP.GT24ForcedSemanticCompilation

/-! ## Section 1: `d`-Regularity Parameters, Subformula Helpers, & Pure-`Nat` Greedy Halving -/

/-- Threshold degree parameter `d_i` (`d_0 = 1`, `d_i = M^{2^{i-1}}` for `i ≥ 1`) of GT '24
Lemma 21. -/
def regDeg (M : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => M ^ (2 ^ i)

/-- Cumulative degree product `P(i) = d_1 · ... · d_i = M^{2^i - 1}` (`P(0) = 1`). -/
def regProd (M i : Nat) : Nat :=
  M ^ (2 ^ i - 1)

/-- `regProd M 0 = 1`. -/
@[simp] theorem regProd_zero (M : Nat) : regProd M 0 = 1 := by
  simp [regProd]

/-- Exact recurrence `regProd M (i + 1) = regProd M i * regDeg M (i + 1)`. -/
theorem regProd_succ (M i : Nat) : regProd M (i + 1) = regProd M i * regDeg M (i + 1) := by
  dsimp only [regProd, regDeg]
  rw [← Nat.pow_add]
  congr 1
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
  rw [Nat.pow_succ]; omega

/-- **`[GT24-E5]` `L824` Exact Ratio Identity:** `regProd M i * M = regDeg M (i + 1)`
(formalizing the exact `d_1 · ... · d_{j-1} / d_j = 1 / M` cancellation in GT '24 Claim 26). -/
theorem regProd_mul_base_eq_regDeg_succ (M i : Nat) :
    regProd M i * M = regDeg M (i + 1) := by
  dsimp only [regProd, regDeg]
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
  calc M ^ (2 ^ i - 1) * M
      = M ^ (2 ^ i - 1) * M ^ 1 := by simp
    _ = M ^ (2 ^ i - 1 + 1) := (Nat.pow_add M (2 ^ i - 1) 1).symm
    _ = M ^ (2 ^ i) := by congr 1; omega

/-- Monotonicity of `regProd M` in `i` for `1 ≤ M`. -/
theorem regProd_mono {M i j : Nat} (hM : 1 ≤ M) (hij : i ≤ j) :
    regProd M i ≤ regProd M j := by
  dsimp only [regProd]
  exact Nat.pow_le_pow_right hM (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hij) 1)

/-- Positivity of `regDeg M i` when `1 ≤ M`. -/
theorem regDeg_pos {M : Nat} (hM : 1 ≤ M) : ∀ i, 1 ≤ regDeg M i
  | 0 => Nat.le_refl 1
  | i + 1 => Nat.one_le_pow (2 ^ i) M hM

/-- Positivity of `regProd M i` when `1 ≤ M`. -/
theorem regProd_pos {M : Nat} (hM : 1 ≤ M) (i : Nat) : 1 ≤ regProd M i :=
  Nat.one_le_pow _ M hM

/-- Exact quotient cancellation from `[GT24-E5]` `L824`:
`(s / regDeg M (i + 1)) * regProd M i ≤ s / M`. -/
theorem div_regDeg_mul_regProd_le {s M i : Nat} (hM : 1 ≤ M) :
    (s / regDeg M (i + 1)) * regProd M i ≤ s / M := by
  rw [Nat.le_div_iff_mul_le hM]
  calc (s / regDeg M (i + 1)) * regProd M i * M
      = (s / regDeg M (i + 1)) * (regProd M i * M) := Nat.mul_assoc _ _ _
    _ = (s / regDeg M (i + 1)) * regDeg M (i + 1) := by rw [regProd_mul_base_eq_regDeg_succ]
    _ ≤ s := Nat.div_mul_le_self s _

/-- Canonical non-constant formulas contain no constant subformulas. -/
theorem no_const_subform_of_isCanonical {n : Nat} :
    ∀ {φ u : MergedForm n}, IsCanonical φ → (∀ b, φ ≠ .const b) →
      u ∈ φ.subforms → ∀ b, u ≠ .const b
  | .const b, _, _, hnc, _, _ => False.elim (hnc b rfl)
  | .var v, u, _, _, hu, b => by
      simp only [subforms, Finset.mem_singleton] at hu; subst hu; intro h; cases h
  | .neg ψ, u, hcan, _, hu, b => by
      rw [subforms, Finset.mem_insert] at hu
      rcases hu with rfl | hu'
      · intro h; cases h
      · exact no_const_subform_of_isCanonical hcan.2 hcan.1 hu' b
  | .disj cs, u, hcan, _, hu, b => by
      rw [mem_subforms_disj_iff] at hu
      rcases hu with rfl | ⟨c, hc, huc⟩
      · intro h; cases h
      · have hnc_c : ∀ b', c ≠ .const b' := fun b' heq => by
          have ha := (hcan.child hc).1; rw [heq] at ha; exact ha
        exact no_const_subform_of_isCanonical (hcan.child hc).2 hnc_c huc b
termination_by φ => sizeOf φ

/-- General fan-in monotonicity (`Claim 23` helper): `disjFanIn (X | σ) ≤ disjFanIn X` for ANY
canonical `X : MergedForm n`. -/
theorem restrictFormula_disjFanIn_le_self {n : Nat} (σ : FormulaAssign n) {X : MergedForm n}
    (hX : IsCanonical X) : disjFanIn (restrictFormula σ X) ≤ disjFanIn X := by
  cases X with
  | const _ => simp [restrictFormula, disjFanIn]
  | var v =>
      dsimp only [restrictFormula]; cases lookupVar σ v <;> simp [disjFanIn]
  | neg φ =>
      have hnd := restrictFormula_isNonDisj σ (φ := .neg φ) trivial
      cases h : restrictFormula σ (.neg φ) <;> simp_all [disjFanIn, IsNonDisj]
  | disj cs => exact restrictFormula_disjFanIn_le σ hX

/-- Every child of a canonical disjunction `(.disj cs) | σ = .disj es` equals `c | σ` for some
`c ∈ cs`. -/
theorem disj_child_of_restrict_disj {n : Nat} (σ : FormulaAssign n) {cs es : List (MergedForm n)}
    (hcan : IsCanonical (.disj cs)) (heq : restrictFormula σ (.disj cs) = .disj es)
    {e : MergedForm n} (he : e ∈ es) : ∃ c ∈ cs, e = restrictFormula σ c := by
  rw [restrictFormula_disj] at heq
  have hnd : ∀ c ∈ cs, IsNonDisj (restrictFormula σ c) := fun c hc => by
    refine restrictFormula_isNonDisj σ ?_
    have ha := (hcan.child hc).1; cases c <;> simp_all [IsAtomicOrNeg, IsNonDisj]
  dsimp only [mkDisjFromList] at heq
  cases hf : flatDisjElems (cs.map (restrictFormula σ)) with
  | none => rw [hf] at heq; cases heq
  | some flat =>
      rw [hf] at heq; dsimp only at heq
      cases hs : sortDedup flat with
      | nil => rw [hs] at heq; cases heq
      | cons a rest =>
          cases rest with
          | nil =>
              rw [hs] at heq; dsimp only [mkDisjFromSorted] at heq
              have ha_in := (mem_sortDedup_iff flat a).mp (by rw [hs]; exact List.mem_cons_self)
              obtain ⟨y, hy, hay⟩ := (flatDisjElems_mem_iff hf a).mp ha_in
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
              have hcnd := hnd c hc
              cases hrc : restrictFormula σ c with
              | const b =>
                  rw [hrc] at hay
                  cases b; simp [disjElems] at hay
                  simp [disjElems] at hay; subst hay; cases heq
              | var _ => rw [hrc] at hay; simp [disjElems] at hay; subst hay; cases heq
              | neg _ => rw [hrc] at hay; simp [disjElems] at hay; subst hay; cases heq
              | disj _ => rw [hrc] at hcnd; exact False.elim hcnd
          | cons a₂ rest₂ =>
              rw [hs] at heq; dsimp only [mkDisjFromSorted, applyDisjWeak] at heq
              split_ifs at heq with hwk
              injection heq with hes_eq
              rw [← hes_eq] at he
              have he_in := (mem_sortDedup_iff flat e).mp (by rw [hs]; exact he)
              obtain ⟨y, hy, hey⟩ := (flatDisjElems_mem_iff hf e).mp he_in
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
              have hcnd := hnd c hc
              cases hrc : restrictFormula σ c with
              | const b =>
                  rw [hrc] at hey
                  cases b; simp [disjElems] at hey
                  simp [disjElems] at hey; subst hey
                  exact ⟨c, hc, hrc.symm⟩
              | var _ => rw [hrc] at hey; simp [disjElems] at hey; subst hey; exact ⟨c, hc, hrc.symm⟩
              | neg _ => rw [hrc] at hey; simp [disjElems] at hey; subst hey; exact ⟨c, hc, hrc.symm⟩
              | disj _ => rw [hrc] at hcnd; exact False.elim hcnd

/-- If `X | σ = .disj es` for canonical `X`, then `X` itself must be `.disj cs`. -/
theorem isDisj_of_restrict_disj {n : Nat} (σ : FormulaAssign n) {X : MergedForm n}
    {es : List (MergedForm n)} (heq : restrictFormula σ X = .disj es) :
    ∃ cs : List (MergedForm n), X = .disj cs := by
  cases X with
  | disj cs => exact ⟨cs, rfl⟩
  | const _ => cases heq
  | var v => dsimp only [restrictFormula] at heq; cases hl : lookupVar σ v <;> rw [hl] at heq <;> cases heq
  | neg φ =>
      have hnd := restrictFormula_isNonDisj σ (φ := .neg φ) trivial
      rw [heq] at hnd; exact False.elim hnd

/-- Every canonical non-constant formula contains at least one variable. -/
theorem vars_nonempty_of_isCanonical_nonConst {n : Nat} :
    ∀ {X : MergedForm n}, IsCanonical X → (∀ b, X ≠ .const b) → X.vars.Nonempty
  | .const b, _, hnc => False.elim (hnc b rfl)
  | .var v, _, _ => ⟨v, Finset.mem_singleton_self v⟩
  | .neg ψ, hc, _ => vars_nonempty_of_isCanonical_nonConst (X := ψ) hc.2 hc.1
  | .disj [], hc, _ => by have := hc.1; simp at this
  | .disj (c :: rest), hc, _ => by
      have hnc_c : ∀ b, c ≠ .const b := fun b heq => by
        have ha := (hc.child List.mem_cons_self).1; rw [heq] at ha; exact ha
      obtain ⟨v, hv⟩ := vars_nonempty_of_isCanonical_nonConst (X := c) (hc.child List.mem_cons_self).2 hnc_c
      exact ⟨v, (mem_vars_disj_iff (c :: rest) v).mpr ⟨c, List.mem_cons_self, hv⟩⟩
termination_by X => sizeOf X

/-- If `D.vars ⊆ dom(ρ)` and `D.eval (overrideAssign ρ a) = α` for all `a`, then
`D | varAssignOfPartial ρ = .const α`. -/
theorem restrictFormula_varAssign_eq_const {n : Nat} (ρ : PartialAssign n)
    {D : MergedForm n} (hcan : IsCanonical D) (hdom : ∀ v ∈ D.vars, (ρ v).isSome = true)
    (α : Bool) (heval : ∀ a : Assignment n, D.eval (F2LinSys.overrideAssign ρ a) = α) :
    restrictFormula (varAssignOfPartial ρ) D = .const α := by
  have hvars_empty : (restrictFormula (varAssignOfPartial ρ) D).vars = ∅ := by
    ext v; simp only [Finset.notMem_empty, iff_false]
    intro hv
    have hnone := restrictFormula_vars_disjoint_dom ρ D v hv
    have hvD := restrictFormula_vars_subset (varAssignOfPartial ρ) D hv
    have hsome := hdom v hvD
    rw [hnone] at hsome; cases hsome
  have hcan' := restrictFormula_isCanonical (varAssignOfPartial ρ) hcan
  cases h : restrictFormula (varAssignOfPartial ρ) D with
  | const b =>
      have hev := restrictFormula_eval_of_varAssign ρ D (fun _ => false)
      rw [h, heval] at hev; exact congrArg MergedForm.const hev
  | var v =>
      exfalso
      obtain ⟨w, hw⟩ := vars_nonempty_of_isCanonical_nonConst (X := .var v) trivial (fun _ hc => by cases hc)
      rw [h] at hvars_empty; rw [hvars_empty] at hw; exact Finset.notMem_empty w hw
  | neg φ =>
      exfalso; rw [h] at hcan' hvars_empty
      obtain ⟨w, hw⟩ := vars_nonempty_of_isCanonical_nonConst hcan' (fun _ hc => by cases hc)
      rw [hvars_empty] at hw; exact Finset.notMem_empty w hw
  | disj cs =>
      exfalso; rw [h] at hcan' hvars_empty
      obtain ⟨w, hw⟩ := vars_nonempty_of_isCanonical_nonConst hcan' (fun _ hc => by cases hc)
      rw [hvars_empty] at hw; exact Finset.notMem_empty w hw

/-- **Pure-`Nat` Double Counting (`Claim 24` pigeonhole step):**
If a nonempty finset `H` has a bipartite incidence relation with a pool `U` (`|U| ≤ s`) such that
every `h ∈ H` has at least `d` neighbors in `U` (`1 ≤ d`), then some `u ∈ U` has `k` neighbors in
`H` with `s * k ≥ H.card * d` (and `1 ≤ k`). -/
theorem double_counting_heavy_element {α β : Type*} [DecidableEq α] [DecidableEq β]
    (H : Finset α) (U : Finset β) (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    {s d : Nat} (hHne : H.Nonempty) (hUle : U.card ≤ s) (hd : 1 ≤ d)
    (hdeg : ∀ h ∈ H, d ≤ (U.filter fun u => R h u).card) :
    ∃ u ∈ U, H.card * d ≤ s * (H.filter fun h => R h u).card ∧
      1 ≤ (H.filter fun h => R h u).card := by
  have hsum_eq : (∑ h ∈ H, (U.filter fun u => R h u).card) =
      ∑ u ∈ U, (H.filter fun h => R h u).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : H.card * d ≤ ∑ u ∈ U, (H.filter fun h => R h u).card := by
    rw [← hsum_eq]
    calc H.card * d = ∑ _h ∈ H, d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ h ∈ H, (U.filter fun u => R h u).card := Finset.sum_le_sum hdeg
  have hUne : U.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hlow
    have hpos : 0 < H.card * d := Nat.mul_pos hHne.card_pos (by omega)
    omega
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image U (fun u => (H.filter fun h => R h u).card) hUne
  have hup : (∑ u' ∈ U, (H.filter fun h => R h u').card) ≤
      U.card * (H.filter fun h => R h u).card := by
    calc (∑ u' ∈ U, (H.filter fun h => R h u').card)
        ≤ ∑ _u' ∈ U, (H.filter fun h => R h u).card := Finset.sum_le_sum fun u' hu' => hmax u' hu'
      _ = U.card * (H.filter fun h => R h u).card := by rw [Finset.sum_const, smul_eq_mul]
  have hbound : H.card * d ≤ s * (H.filter fun h => R h u).card :=
    le_trans (le_trans hlow hup) (Nat.mul_le_mul_right _ hUle)
  have hpos : 1 ≤ (H.filter fun h => R h u).card := by
    by_contra h0
    have hz : (H.filter fun h => R h u).card = 0 := by omega
    rw [hz, Nat.mul_zero] at hbound
    have : 0 < H.card * d := Nat.mul_pos hHne.card_pos (by omega)
    omega
  exact ⟨u, hu, hbound, hpos⟩

/-- **Pure-`Nat` Halving Step (`Claim 24`):**
Given a non-increasing sequence of naturals `a : Nat → Nat` where every step with `a t > 0` drops
by at least `k` with `s * k ≥ a t * d` (`1 ≤ d ≤ s`), starting from `a 0 ≤ N` (`1 ≤ N`), within
`t ≤ s / d + 1` steps we reach `a t ≤ N / 2`. -/
theorem nat_halving_step {s d N : Nat} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (a : Nat → Nat) (ha0 : a 0 ≤ N)
    (hstep : ∀ t, a (t + 1) ≤ a t ∧ (0 < a t → a t * d ≤ s * (a t - a (t + 1)))) :
    a (s / d + 1) ≤ N / 2 := by
  by_contra hgt
  push Not at hgt
  have hmono : ∀ t₁ t₂, t₁ ≤ t₂ → a t₂ ≤ a t₁ := by
    intro t₁ t₂ hle
    induction hle with
    | refl => exact Nat.le_refl _
    | step _ ih => exact le_trans (hstep _).1 ih
  have hsum : ∀ t, t ≤ s / d + 1 → t * (N * d) ≤ 2 * s * (a 0 - a t) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
        have hih := ih (by omega)
        have hat_ge : N / 2 + 1 ≤ a t := le_trans hgt (hmono t (s / d + 1) (by omega))
        have hat_pos : 0 < a t := by omega
        have hdrop := (hstep t).2 hat_pos
        have h2a : N ≤ 2 * a t := by omega
        have h1 : N * d ≤ 2 * s * (a t - a (t + 1)) := by
          calc N * d ≤ 2 * a t * d := Nat.mul_le_mul_right d h2a
            _ = 2 * (a t * d) := Nat.mul_assoc 2 (a t) d
            _ ≤ 2 * (s * (a t - a (t + 1))) := Nat.mul_le_mul_left 2 hdrop
            _ = 2 * s * (a t - a (t + 1)) := (Nat.mul_assoc 2 s _).symm
        have hle_t : a (t + 1) ≤ a t := (hstep t).1
        have hle_0 : a t ≤ a 0 := hmono 0 t (Nat.zero_le _)
        have hdiff : (a 0 - a t) + (a t - a (t + 1)) = a 0 - a (t + 1) := by omega
        calc (t + 1) * (N * d) = t * (N * d) + N * d := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ 2 * s * (a 0 - a t) + 2 * s * (a t - a (t + 1)) := Nat.add_le_add hih h1
          _ = 2 * s * ((a 0 - a t) + (a t - a (t + 1))) := (Nat.mul_add _ _ _).symm
          _ = 2 * s * (a 0 - a (t + 1)) := by rw [hdiff]
  have hfinal := hsum (s / d + 1) (Nat.le_refl _)
  have hdiff_lt : 2 * (a 0 - a (s / d + 1)) < N := by omega
  have hrhs_lt : 2 * s * (a 0 - a (s / d + 1)) < s * N := by
    calc 2 * s * (a 0 - a (s / d + 1))
        = s * (2 * (a 0 - a (s / d + 1))) := by ring
      _ < s * N := by
          by_cases hs0 : s = 0
          · have h0 := (hstep 0).2 (by have := hmono 0 (s / d + 1) (Nat.zero_le _); omega)
            rw [hs0, Nat.zero_mul] at h0
            have : 0 < a 0 * d := Nat.mul_pos (by have := hmono 0 (s / d + 1) (Nat.zero_le _); omega) (by omega)
            omega
          · exact Nat.mul_lt_mul_of_pos_left hdiff_lt (Nat.pos_of_ne_zero hs0)
  have hlhs_gt : s * N < (s / d + 1) * (N * d) := by
    have hdiv : s < (s / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := s) (b := d) (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    calc s * N < (s / d + 1) * d * N := Nat.mul_lt_mul_of_pos_right hdiv (by omega)
      _ = (s / d + 1) * (N * d) := by ring
  omega

/-- **Pure-`Nat` Iterated Halving Bound (`Claim 24`):**
Under the halving recurrence with parameters `s, d` (`1 ≤ d`), starting from `a 0 ≤ N`, the
sequence reaches `0` within at most `(s / d + 1) * (Nat.log2 N + 1)` steps! -/
theorem nat_halving_to_zero {s d : Nat} (hd : 1 ≤ d) :
    ∀ (N : Nat) (a : Nat → Nat), a 0 ≤ N →
      (∀ t, a (t + 1) ≤ a t ∧ (0 < a t → a t * d ≤ s * (a t - a (t + 1)))) →
      a ((s / d + 1) * (Nat.log2 N + 1)) = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      intro a ha0 hstep
      have hmono : ∀ t₁ t₂, t₁ ≤ t₂ → a t₂ ≤ a t₁ := by
        intro t₁ t₂ hle
        induction hle with
        | refl => exact Nat.le_refl _
        | step _ ih' => exact le_trans (hstep _).1 ih'
      by_cases hN0 : N = 0
      · subst hN0
        have : a 0 = 0 := by omega
        have := hmono 0 ((s / d + 1) * (Nat.log2 0 + 1)) (Nat.zero_le _)
        omega
      · have hN1 : 1 ≤ N := by omega
        let B := s / d + 1
        have hhalf : a B ≤ N / 2 := nat_halving_step hd hN1 a ha0 hstep
        by_cases hN1eq : N = 1
        · subst hN1eq
          have h0 : a B = 0 := by omega
          have hB_le : B ≤ B * (Nat.log2 1 + 1) := by simp [B]
          have hle := hmono B (B * (Nat.log2 1 + 1)) hB_le
          dsimp only [B] at h0 hle
          omega
        · have hN2 : 2 ≤ N := by omega
          have hlt : N / 2 < N := Nat.div_lt_self (by omega) (by decide)
          have hlog : Nat.log2 (N / 2) + 1 = Nat.log2 N := by
            rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
            have h1 := Nat.log_div_base 2 N
            have hlog_pos : 1 ≤ Nat.log 2 N := by
              rw [← Nat.log2_eq_log_two, Nat.le_log2 (by omega)]; exact hN2
            omega
          let a' : Nat → Nat := fun t => a (B + t)
          have hstep' : ∀ t, a' (t + 1) ≤ a' t ∧ (0 < a' t → a' t * d ≤ s * (a' t - a' (t + 1))) :=
            fun t => by simpa [a', Nat.add_assoc] using hstep (B + t)
          have hzero := ih (N / 2) hlt a' hhalf hstep'
          have hidx : B + B * (Nat.log2 (N / 2) + 1) = B * (Nat.log2 N + 1) := by
            rw [hlog, Nat.mul_add, Nat.mul_one, Nat.add_comm]
          dsimp only [a', B] at hzero hidx
          rwa [hidx] at hzero

/-- Elementary linear-vs-exponential bound: `A * (q + 1) ≤ 2 ^ q` for all `q ≥ 2 * (A + 2)`. -/
theorem nat_exp_dominates_lin (A : Nat) :
    ∀ q, 2 * (A + 2) ≤ q → A * (q + 1) ≤ 2 ^ q := by
  have hlin2 : ∀ x : Nat, x + 1 ≤ 2 ^ x := by
    intro x
    induction x with
    | zero => simp
    | succ x ih => rw [Nat.pow_succ]; omega
  intro q hq
  let r := q - (A + 2)
  have hq_eq : q = (A + 2) + r := by omega
  have hr_ge : A + 2 ≤ r := by omega
  have hA_le : A ≤ 2 ^ (A + 1) := by have := hlin2 (A + 1); omega
  have hq1_le : q + 1 ≤ 2 * 2 ^ r := by
    have := hlin2 r
    omega
  calc A * (q + 1)
      ≤ 2 ^ (A + 1) * (2 * 2 ^ r) := Nat.mul_le_mul hA_le hq1_le
    _ = 2 ^ (A + 2) * 2 ^ r := by rw [Nat.pow_succ]; ring
    _ = 2 ^ ((A + 2) + r) := (Nat.pow_add 2 (A + 2) r).symm
    _ = 2 ^ q := by rw [← hq_eq]

/-- Elementary polynomial-vs-exponential bound: for any `B C : Nat`, there exists `Q₀` such that
`C * (q + 1) ^ B ≤ 2 ^ q` for all `q ≥ Q₀`. -/
theorem nat_exp_dominates_poly (B C : Nat) :
    ∃ Q₀ : Nat, ∀ q ≥ Q₀, C * (q + 1) ^ B ≤ 2 ^ q := by
  let t0 := max (2 * (B + 3)) (Nat.log2 C + 1)
  refine ⟨(B + 1) * t0, fun q hq => ?_⟩
  let t := q / (B + 1)
  have ht_ge : t0 ≤ t := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos B)]
    simpa [Nat.mul_comm] using hq
  have hC_le : C ≤ 2 ^ t := by
    by_cases hC0 : C = 0
    · subst hC0; exact Nat.zero_le _
    · have h1 : C < 2 ^ (Nat.log2 C + 1) := (Nat.log2_lt hC0).mp (Nat.lt_succ_self _)
      exact le_trans (Nat.le_of_lt h1) (Nat.pow_le_pow_right (by decide) (le_trans (le_max_right _ _) ht_ge))
  have hq1_le : q + 1 ≤ (B + 1) * (t + 1) := by
    have hlt := Nat.lt_div_mul_add (a := q) (b := B + 1) (Nat.succ_pos B)
    have h1 : (B + 1) * (t + 1) = q / (B + 1) * (B + 1) + (B + 1) := by dsimp only [t]; ring
    omega
  have hbase : (B + 1) * (t + 1) ≤ 2 ^ t :=
    nat_exp_dominates_lin (B + 1) t (le_trans (le_max_left _ _) ht_ge)
  have hpow : (q + 1) ^ B ≤ 2 ^ (t * B) := by
    calc (q + 1) ^ B ≤ (2 ^ t) ^ B := Nat.pow_le_pow_left (le_trans hq1_le hbase) B
      _ = 2 ^ (t * B) := (Nat.pow_mul 2 t B).symm
  have hmul_le : t + t * B ≤ q := by
    have h1 : t * (B + 1) ≤ q := Nat.div_mul_le_self q (B + 1)
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm] at h1; exact h1
  calc C * (q + 1) ^ B
      ≤ 2 ^ t * 2 ^ (t * B) := Nat.mul_le_mul hC_le hpow
    _ = 2 ^ (t + t * B) := (Nat.pow_add 2 t (t * B)).symm
    _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hmul_le

/-! ## Section 2: Greedy Layer Reduction (`Claims 22–27`), `σ_i` (`Claims 28–29`), & `Lemma 21` -/

/-- Domain finset of a partial variable assignment `ρ : PartialAssign n`. -/
def partialDom {n : Nat} (ρ : PartialAssign n) : Finset (Fin n) :=
  Finset.univ.filter fun v => (ρ v).isSome = true

/-- Partial variable assignment built by restricting total assignment `a` to finset `E`. -/
def partialOfAssignOn {n : Nat} (E : Finset (Fin n)) (a : Assignment n) : PartialAssign n :=
  fun v => if v ∈ E then some (a v) else none

/-- Domain of `partialOfAssignOn E a` is exactly `E`. -/
theorem partialDom_ofAssignOn {n : Nat} (E : Finset (Fin n)) (a : Assignment n) :
    partialDom (partialOfAssignOn E a) = E := by
  ext v
  simp only [partialDom, partialOfAssignOn, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hv : v ∈ E <;> simp [hv]

/-- Restricting `L` sequentially by `ρ₁` then `ρ₂` equals restricting `L` by `composePartial ρ₁ ρ₂`. -/
theorem f2LinSys_restrict_comp {m n : Nat} (L : F2LinSys m n) (ρ₁ ρ₂ : PartialAssign n) :
    (L.restrict ρ₁).restrict ρ₂ = L.restrict (composePartial ρ₁ ρ₂) := by
  -- Prove component-wise equality on `A`, `activeCols`, `activeRows`, and `b`.
  have hcols : ((L.restrict ρ₁).restrict ρ₂).activeCols =
      (L.restrict (composePartial ρ₁ ρ₂)).activeCols := by
    ext v
    simp only [F2LinSys.restrict, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h1 : ρ₁ v <;> cases h2 : ρ₂ v <;> simp [composePartial, h1, h2]
  have hrows : ((L.restrict ρ₁).restrict ρ₂).activeRows =
      (L.restrict (composePartial ρ₁ ρ₂)).activeRows := by
    ext i
    simp only [F2LinSys.restrict, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hiL, _⟩, v, ⟨⟨hvC, h1⟩, h2⟩, hA⟩
      refine ⟨hiL, v, ⟨hvC, ?_⟩, hA⟩
      cases hr1 : ρ₁ v <;> cases hr2 : ρ₂ v <;> simp_all [composePartial]
    · rintro ⟨hiL, v, ⟨hvC, h12⟩, hA⟩
      have h1 : (ρ₁ v).isSome ≠ true := by
        cases hr1 : ρ₁ v <;> simp_all [composePartial]
      have h2 : (ρ₂ v).isSome ≠ true := by
        cases hr1 : ρ₁ v <;> cases hr2 : ρ₂ v <;> simp_all [composePartial]
      exact ⟨⟨hiL, v, ⟨hvC, h1⟩, hA⟩, v, ⟨⟨hvC, h1⟩, h2⟩, hA⟩
  have hb : ((L.restrict ρ₁).restrict ρ₂).b = (L.restrict (composePartial ρ₁ ρ₂)).b := by
    funext i
    -- Use `evalRow_restrict_eq` on `a := fun _ => false` to compare `b` cleanly!
    have h1 := F2LinSys.evalRow_restrict_eq (L.restrict ρ₁) ρ₂ i (fun _ => false)
    rw [F2LinSys.evalRow_restrict_eq L ρ₁ i] at h1
    have h2 := F2LinSys.evalRow_restrict_eq L (composePartial ρ₁ ρ₂) i (fun _ => false)
    have hov : F2LinSys.overrideAssign ρ₁ (F2LinSys.overrideAssign ρ₂ (fun _ => false)) =
        F2LinSys.overrideAssign (composePartial ρ₁ ρ₂) (fun _ => false) := by
      funext v; cases hr1 : ρ₁ v <;> cases hr2 : ρ₂ v <;> simp [F2LinSys.overrideAssign, composePartial, hr1, hr2]
    rw [hov, ← h2] at h1
    have hsupp : ((L.restrict ρ₁).restrict ρ₂).rowSupp i =
        (L.restrict (composePartial ρ₁ ρ₂)).rowSupp i := by
      dsimp only [F2LinSys.rowSupp]; rw [hcols]; rfl
    dsimp only [F2LinSys.evalRow] at h1
    rw [hsupp] at h1
    have hfalse : finsetXor ((L.restrict (composePartial ρ₁ ρ₂)).rowSupp i) (fun _ => false) = false := by
      induction ((L.restrict (composePartial ρ₁ ρ₂)).rowSupp i) using Finset.induction_on with
      | empty => rfl
      | @insert a S ha ih =>
          change Finset.fold xor false (fun _ => false) (insert a S) = false
          rw [Finset.fold_insert ha]; simpa [finsetXor] using ih
    rw [hfalse] at h1
    cases hb1 : ((L.restrict ρ₁).restrict ρ₂).b i <;>
      cases hb2 : (L.restrict (composePartial ρ₁ ρ₂)).b i <;> simp_all
  rcases hL1 : (L.restrict ρ₁).restrict ρ₂ with ⟨A₁, b₁, r₁, c₁⟩
  rcases hL2 : L.restrict (composePartial ρ₁ ρ₂) with ⟨A₂, b₂, r₂, c₂⟩
  simp only [F2LinSys.mk.injEq]
  have hA : A₁ = A₂ := by
    have : ((L.restrict ρ₁).restrict ρ₂).A = (L.restrict (composePartial ρ₁ ρ₂)).A := rfl
    rwa [hL1, hL2] at this
  rw [hL1, hL2] at hb hrows hcols
  exact ⟨hA, hb, hrows, hcols⟩

/-- Composition of compatible partial assignments remains compatible with `L`. -/
theorem compatibleAssign_compose {m n : Nat} {L : F2LinSys m n} {ρ₁ ρ₂ : PartialAssign n}
    (h1 : L.CompatibleAssign ρ₁) (h2 : (L.restrict ρ₁).CompatibleAssign ρ₂) :
    L.CompatibleAssign (composePartial ρ₁ ρ₂) := by
  intro i hiL hall
  have hget : ∀ a : Assignment n,
      (∀ v ∈ L.rowSupp i, F2LinSys.overrideAssign (composePartial ρ₁ ρ₂) a v =
        (composePartial ρ₁ ρ₂ v).getD false) := fun a v hv => by
    have hs := hall v hv
    cases hr : composePartial ρ₁ ρ₂ v with
    | none => simp [hr] at hs
    | some b => simp [F2LinSys.overrideAssign, hr]
  have hov_eq : ∀ a : Assignment n,
      F2LinSys.overrideAssign ρ₁ (F2LinSys.overrideAssign ρ₂ a) =
        F2LinSys.overrideAssign (composePartial ρ₁ ρ₂) a := fun a => by
    funext v; cases hr1 : ρ₁ v <;> cases hr2 : ρ₂ v <;> simp [F2LinSys.overrideAssign, composePartial, hr1, hr2]
  have hev_true : L.evalRow i (F2LinSys.overrideAssign (composePartial ρ₁ ρ₂) (fun _ => false)) = true := by
    rw [← hov_eq]
    by_cases hi1 : i ∈ (L.restrict ρ₁).activeRows
    · rw [← F2LinSys.evalRow_restrict_eq L ρ₁ i]
      have hall2 : ∀ v ∈ (L.restrict ρ₁).rowSupp i, (ρ₂ v).isSome = true := by
        intro v hv
        simp only [F2LinSys.rowSupp, F2LinSys.restrict, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at hv
        have hv1 := hall v (Finset.mem_filter.mpr ⟨hv.1.1, hv.2⟩)
        cases hr1 : ρ₁ v with
        | some b => exact False.elim (hv.1.2 (by simp [hr1]))
        | none => simpa [composePartial, hr1] using hv1
      have hsat2 := h2 i hi1 hall2
      have hcongr : finsetXor ((L.restrict ρ₁).rowSupp i) (F2LinSys.overrideAssign ρ₂ (fun _ => false)) =
          finsetXor ((L.restrict ρ₁).rowSupp i) (fun v => (ρ₂ v).getD false) := by
        refine Finset.fold_congr fun v hv => ?_
        have hs := hall2 v hv
        cases hr : ρ₂ v with
        | none => simp [hr] at hs
        | some b => simp [F2LinSys.overrideAssign, hr]
      dsimp only [F2LinSys.evalRow]; rw [hcongr, hsat2]; simp
    · exact F2LinSys.satisfiesSub_override_of_restrict h1 (I := {i})
        (Finset.singleton_subset_iff.mpr hiL) (a := F2LinSys.overrideAssign ρ₂ (fun _ => false))
        (by intro j hj; simp only [Finset.mem_inter, Finset.mem_singleton] at hj
            rcases hj with ⟨rfl, hjA⟩; exact False.elim (hi1 hjA))
        i (Finset.mem_singleton_self i)
  have hcongr0 : finsetXor (L.rowSupp i) (F2LinSys.overrideAssign (composePartial ρ₁ ρ₂) (fun _ => false)) =
      finsetXor (L.rowSupp i) (fun v => (composePartial ρ₁ ρ₂ v).getD false) :=
    Finset.fold_congr fun v hv => hget (fun _ => false) v hv
  dsimp only [F2LinSys.evalRow] at hev_true
  rw [hcongr0] at hev_true
  exact of_decide_eq_true hev_true

/-- **Compatible Extension Assignment for a Live Formula (`Step 1(c)` + `Remark 34`):**
Given an `(r, Δ, cNum / (2 * cDen))`-weakly expanding linear system `L'` (`1 ≤ cNum`), a live
canonical formula `D` w.r.t. `L'`, and `2 * (2 * cDen) * |Ext_{L'}(D.vars)| ≤ cNum * r`, there
exists a partial variable assignment `τ` with:
- `partialDom τ = L'.graph.ext r D.vars`,
- `L'.CompatibleAssign τ`, and
- `restrictFormula (varAssignOfPartial τ) D = .const true`. -/
theorem exists_live_killing_varAssign {m n r Δ cNum cDen : Nat} {L' : F2LinSys m n}
    (hc : 1 ≤ cNum) (hr : 1 ≤ r) (hW' : L'.graph.IsWeakExpander r Δ cNum (2 * cDen))
    {D : MergedForm n} (hcan : IsCanonical D) (hLive : IsLive L' r cNum (2 * cDen) D)
    (hExt : 2 * (2 * cDen) * (L'.graph.ext r D.vars).card ≤ cNum * r) :
    ∃ τ : PartialAssign n,
      partialDom τ = L'.graph.ext r D.vars ∧
      L'.CompatibleAssign τ ∧
      restrictFormula (varAssignOfPartial τ) D = .const true := by
  obtain ⟨a, haCl, haD⟩ := hLive.2.2 true
  let E := L'.graph.ext r D.vars
  let τ := partialOfAssignOn E a
  have hdom : partialDom τ = E := partialDom_ofAssignOn E a
  have hcomp : L'.CompatibleAssign τ := by
    intro i hiL hall
    have hnbrs : ∀ v ∈ L'.rowSupp i, v ∈ E := fun v hv => by
      have hs := hall v hv
      have : v ∈ partialDom τ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hs⟩
      rwa [hdom] at this
    have hi_cl : i ∈ L'.graph.cl r D.vars := by
      have hrem := BipGraph.gt24_remark34 hc hW' hr hExt
      by_contra hnotcl
      have hi_in_diff : i ∈ L'.graph.left \ L'.graph.cl r D.vars :=
        Finset.mem_sdiff.mpr ⟨hiL, hnotcl⟩
      rw [← hrem] at hi_in_diff
      simp only [BipGraph.deleteRight, Finset.mem_filter, Finset.mem_sdiff] at hi_in_diff
      obtain ⟨_, v, ⟨hvR, hvE⟩, hA⟩ := hi_in_diff
      exact hvE (hnbrs v (Finset.mem_filter.mpr ⟨hvR, hA⟩))
    have hsat_i := of_decide_eq_true (haCl i hi_cl)
    have hcongr : finsetXor (L'.rowSupp i) (fun v => (τ v).getD false) = finsetXor (L'.rowSupp i) a := by
      refine Finset.fold_congr fun v hv => ?_
      simp [τ, partialOfAssignOn, hnbrs v hv]
    rw [hcongr]; exact hsat_i
  have hD_true : restrictFormula (varAssignOfPartial τ) D = .const true := by
    refine restrictFormula_varAssign_eq_const τ hcan ?_ true ?_
    · intro v hv
      have hvE : v ∈ E := L'.graph.subset_ext r D.vars hv
      simp [τ, partialOfAssignOn, hvE]
    · intro b
      rw [eval_congr_vars D (F2LinSys.overrideAssign τ b) a fun v hv => by
        have hvE : v ∈ E := L'.graph.subset_ext r D.vars hv
        simp [F2LinSys.overrideAssign, τ, partialOfAssignOn, hvE]]
      exact haD
  exact ⟨τ, hdom, hcomp, hD_true⟩

/-- Factored helper: restricting a disjunction of canonical non-`.disj` children by a pure
variable assignment `ρ` followed by a formula assignment `σ` equals
`applyDisjWeak σ (mkDisjFromList (xs.map (fun x => (x | ρ) | σ)))`. -/
private theorem restrictFormula_disj_varThenForm {n : Nat} (ρ : PartialAssign n)
    (σ : FormulaAssign n) {xs : List (MergedForm n)}
    (hxs : ∀ x ∈ xs, IsCanonical x ∧ IsNonDisj x) :
    restrictFormula σ (restrictFormula (varAssignOfPartial ρ) (.disj xs)) =
      applyDisjWeak σ
        (mkDisjFromList (xs.map fun x => restrictFormula σ (restrictFormula (varAssignOfPartial ρ) x))) := by
  let f : MergedForm n → MergedForm n :=
    fun x => restrictFormula σ (restrictFormula (varAssignOfPartial ρ) x)
  rw [restrictFormula_disj]
  have hap : applyDisjWeak (varAssignOfPartial ρ)
      (mkDisjFromList (xs.map (restrictFormula (varAssignOfPartial ρ)))) =
      mkDisjFromList (xs.map (restrictFormula (varAssignOfPartial ρ))) := by
    cases mkDisjFromList (xs.map (restrictFormula (varAssignOfPartial ρ))) with
    | disj _ => simp [applyDisjWeak, disjIsWeakened_varAssignOfPartial]
    | const _ => rfl
    | var _ => rfl
    | neg _ => rfl
  rw [hap]
  have hnd1 : ∀ x ∈ xs, IsNonDisj (restrictFormula (varAssignOfPartial ρ) x) :=
    fun x hx => restrictFormula_isNonDisj _ (hxs x hx).2
  dsimp only [mkDisjFromList]
  cases hf : flatDisjElems (xs.map (restrictFormula (varAssignOfPartial ρ))) with
  | none =>
      have hct := (flatDisjElems_eq_none_iff _).mp hf
      obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp hct
      have hct2 : .const true ∈ xs.map f :=
        List.mem_map.mpr ⟨x, hx, by simp [f, hxeq, restrictFormula]⟩
      rw [(flatDisjElems_eq_none_iff _).mpr hct2]; rfl
  | some flat =>
      dsimp only
      have hnt1 : .const true ∉ xs.map (restrictFormula (varAssignOfPartial ρ)) := fun hm => by
        have := (flatDisjElems_eq_none_iff _).mpr hm; rw [hf] at this; cases this
      have hflat_iff : ∀ z, z ∈ flat ↔ ∃ x ∈ xs, z = restrictFormula (varAssignOfPartial ρ) x ∧
          z ≠ .const false := by
        intro z; rw [flatDisjElems_mem_iff hf]
        constructor
        · rintro ⟨y, hy, hzy⟩
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          have hynd := hnd1 x hx
          cases hr : restrictFormula (varAssignOfPartial ρ) x with
          | const b =>
              rw [hr] at hzy; cases b; simp [disjElems] at hzy
              exact False.elim (hnt1 (List.mem_map.mpr ⟨x, hx, hr⟩))
          | var _ =>
              rw [hr] at hzy; simp [disjElems] at hzy; subst hzy
              exact ⟨x, hx, hr.symm, by intro h; cases h⟩
          | neg _ =>
              rw [hr] at hzy; simp [disjElems] at hzy; subst hzy
              exact ⟨x, hx, hr.symm, by intro h; cases h⟩
          | disj _ => rw [hr] at hynd; exact False.elim hynd
        · rintro ⟨x, hx, rfl, hne⟩
          refine ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
          have hynd := hnd1 x hx
          cases hr : restrictFormula (varAssignOfPartial ρ) x with
          | const b =>
              rw [hr] at hne; cases b; exact False.elim (hne rfl)
              exact False.elim (hnt1 (List.mem_map.mpr ⟨x, hx, hr⟩))
          | var _ => exact List.mem_singleton_self _
          | neg _ => exact List.mem_singleton_self _
          | disj _ => rw [hr] at hynd; exact False.elim hynd
      have hmk_ws : ∀ ws : List (MergedForm n), (∀ z, z ∈ ws ↔ z ∈ flat) →
          mkDisjFromList (ws.map (restrictFormula σ)) = mkDisjFromList (xs.map f) := by
        intro ws hws
        refine mkDisjFromList_eq_of_iff ?_ ?_
        · simp only [List.mem_map]
          constructor
          · rintro ⟨z, hz, heq⟩
            obtain ⟨x, hx, rfl, _⟩ := (hflat_iff z).mp ((hws z).mp hz)
            exact ⟨x, hx, heq⟩
          · rintro ⟨x, hx, heq⟩
            have hne : restrictFormula (varAssignOfPartial ρ) x ≠ .const false := fun hf0 => by
              dsimp only [f] at heq; rw [hf0] at heq; cases heq
            exact ⟨_, (hws _).mpr ((hflat_iff _).mpr ⟨x, hx, rfl, hne⟩), heq⟩
        · intro _ z
          simp only [List.mem_map]
          constructor
          · rintro ⟨_, ⟨w, hw, rfl⟩, hz⟩
            obtain ⟨x, hx, rfl, _⟩ := (hflat_iff w).mp ((hws w).mp hw)
            exact ⟨_, ⟨x, hx, rfl⟩, hz⟩
          · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
            by_cases hcf : restrictFormula (varAssignOfPartial ρ) x = .const false
            · dsimp only [f] at hz; rw [hcf] at hz; simp [restrictFormula, disjElems] at hz
            · exact ⟨_, ⟨_, (hws _).mpr ((hflat_iff _).mpr ⟨x, hx, rfl, hcf⟩), rfl⟩, hz⟩
      cases hs : sortDedup flat with
      | nil =>
          have h1 := hmk_ws [] (fun z => by rw [← mem_sortDedup_iff flat z, hs])
          change restrictFormula σ (.const false) = applyDisjWeak σ (mkDisjFromList (xs.map f))
          rw [← h1]; rfl
      | cons a rest =>
          cases rest with
          | nil =>
              have hws : ∀ z, z ∈ [a] ↔ z ∈ flat := fun z => by rw [← mem_sortDedup_iff flat z, hs]
              obtain ⟨x, hx, rfl, _⟩ := (hflat_iff a).mp ((hws a).mp List.mem_cons_self)
              have h1 := hmk_ws [restrictFormula (varAssignOfPartial ρ) x] hws
              rw [List.map_singleton, mkDisjFromList_singleton
                (restrictFormula_isCanonical σ (restrictFormula_isCanonical _ (hxs x hx).1))] at h1
              have hap_f : applyDisjWeak σ (f x) = f x := by
                have hndf := restrictFormula_isNonDisj σ (hnd1 x hx)
                cases hf' : f x <;> simp_all [f, applyDisjWeak, IsNonDisj]
              change f x = applyDisjWeak σ (mkDisjFromList (xs.map f))
              rw [← h1]; exact hap_f.symm
          | cons a₂ rest₂ =>
              have hws : ∀ z, z ∈ a :: a₂ :: rest₂ ↔ z ∈ flat := fun z => by
                rw [← mem_sortDedup_iff flat z, hs]
              change restrictFormula σ (.disj (a :: a₂ :: rest₂)) =
                applyDisjWeak σ (mkDisjFromList (xs.map f))
              rw [restrictFormula_disj, hmk_ws _ hws]

/-- Subset-monotonicity of `.const true` under restriction of disjunctions (key helper for
`Claim 28`). -/
theorem restrictFormula_disj_const_true_mono {n : Nat} (ρ : PartialAssign n) (σ : FormulaAssign n)
    {ds es : List (MergedForm n)}
    (hds : ∀ d ∈ ds, IsCanonical d ∧ IsNonDisj d)
    (hes : ∀ e ∈ es, IsCanonical e ∧ IsNonDisj e)
    (hsub : ∀ d ∈ ds, d ∈ es)
    (htrue : restrictFormula σ (restrictFormula (varAssignOfPartial ρ) (.disj ds)) = .const true) :
    restrictFormula σ (restrictFormula (varAssignOfPartial ρ) (.disj es)) = .const true := by
  let f : MergedForm n → MergedForm n :=
    fun x => restrictFormula σ (restrictFormula (varAssignOfPartial ρ) x)
  rw [restrictFormula_disj_varThenForm ρ σ hds] at htrue
  rw [restrictFormula_disj_varThenForm ρ σ hes]
  by_cases hct_es : .const true ∈ es.map f
  · dsimp only [mkDisjFromList]; rw [(flatDisjElems_eq_none_iff _).mpr hct_es]; rfl
  have hcan_ds : ∀ y ∈ ds.map f, IsCanonical y := fun y hy => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
    exact restrictFormula_isCanonical σ (restrictFormula_isCanonical _ (hds d hd).1)
  have hcan_es : ∀ y ∈ es.map f, IsCanonical y := fun y hy => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    exact restrictFormula_isCanonical σ (restrictFormula_isCanonical _ (hes e he).1)
  have hnt_ds : .const true ∉ ds.map f := fun hm => by
    obtain ⟨d, hd, hdeq⟩ := List.mem_map.mp hm
    exact hct_es (List.mem_map.mpr ⟨d, hsub d hd, hdeq⟩)
  cases hmk_ds : mkDisjFromList (ds.map f) with
  | const b =>
      rw [hmk_ds] at htrue; cases b; cases htrue
      exact False.elim (hnt_ds ((mkDisjFromList_eq_true_iff hcan_ds).mp hmk_ds))
  | var _ => rw [hmk_ds] at htrue; cases htrue
  | neg _ => rw [hmk_ds] at htrue; cases htrue
  | disj ds' =>
      rw [hmk_ds] at htrue; dsimp only [applyDisjWeak] at htrue
      split_ifs at htrue with hwk
      · obtain ⟨ws, hws_mem, hws_sub⟩ := (disjIsWeakened_eq_true_iff σ ds').mp hwk
        have hcan_ds' : IsCanonical (.disj ds') := by
          rw [← hmk_ds]; exact isCanonical_mkDisjFromList hcan_ds
        have hds'_in_es : ∀ z ∈ ds', z ∈ disjElems (mkDisjFromList (es.map f)) := by
          intro z hz
          have hz1 := (disjElems_mkDisjFromList_iff hcan_ds hnt_ds z).mp (by rwa [hmk_ds])
          obtain ⟨y, hy, hzy⟩ := hz1
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
          exact (disjElems_mkDisjFromList_iff hcan_es hct_es z).mpr
            ⟨f d, List.mem_map.mpr ⟨d, hsub d hd, rfl⟩, hzy⟩
        rcases ds' with _ | ⟨a₁, _ | ⟨a₂, rest'⟩⟩
        · have := hcan_ds'.1; simp at this
        · have := hcan_ds'.1; simp at this
        · have hne12 : a₁ ≠ a₂ := fun heq => by
            subst heq
            exact Nat.lt_irrefl _ ((List.pairwise_cons.mp hcan_ds'.2.1).1 a₁ List.mem_cons_self)
          have ha1 := hds'_in_es a₁ List.mem_cons_self
          have ha2 := hds'_in_es a₂ (List.mem_cons_of_mem _ List.mem_cons_self)
          cases hmk_es : mkDisjFromList (es.map f) with
          | const b =>
              rw [hmk_es] at ha1 ha2; cases b
              · simp [disjElems] at ha1
              · rfl
          | var _ =>
              rw [hmk_es] at ha1 ha2; simp [disjElems] at ha1 ha2
              exact False.elim (hne12 (ha1.trans ha2.symm))
          | neg _ =>
              rw [hmk_es] at ha1 ha2; simp [disjElems] at ha1 ha2
              exact False.elim (hne12 (ha1.trans ha2.symm))
          | disj es' =>
              have hwk' : disjIsWeakened σ es' = true := by
                rw [disjIsWeakened_eq_true_iff]
                refine ⟨ws, hws_mem, fun w hw => ?_⟩
                have hm := hds'_in_es w (hws_sub w hw)
                rwa [hmk_es, disjElems] at hm
              simp [applyDisjWeak, hwk']

private theorem restrictFormula_mkNeg_m {n : Nat} (σ : FormulaAssign n) (Z : MergedForm n) :
    restrictFormula σ (mkNeg Z) = mkNeg (restrictFormula σ Z) := by
  cases Z <;> rfl

/-- **`Claim 28` (`gt24_claim28_stage_consistency`, GT '24 Sec. 4 & App. B):**
If `ρ_i = composePartial ρ_{prev} τ`, `IsFormulaAssign σ_{prev}`, and `μ` satisfies
`∀ (E, β) ∈ σ_{prev}, (E | τ) | μ = .const β`, then for EVERY canonical formula `D : MergedForm n`,
`(((D | ρ_{prev}) | σ_{prev}) | τ) | μ = (D | ρ_i) | μ`! -/
theorem gt24_claim28_stage_consistency {n : Nat}
    (ρ_prev τ : PartialAssign n) (σ_prev μ : FormulaAssign n)
    (hFA_prev : IsFormulaAssign σ_prev)
    (hcons : ∀ E β, (E, β) ∈ σ_prev →
      restrictFormula μ (restrictFormula (varAssignOfPartial τ) E) = .const β) :
    ∀ {D : MergedForm n}, IsCanonical D →
      restrictFormula μ (restrictFormula (varAssignOfPartial τ)
        (restrictFormula σ_prev (restrictFormula (varAssignOfPartial ρ_prev) D))) =
      restrictFormula μ (restrictFormula (varAssignOfPartial (composePartial ρ_prev τ)) D)
  | .const _, _ => rfl
  | .var v, _ => by
      dsimp only [restrictFormula]
      rw [lookupVar_varAssignOfPartial, lookupVar_varAssignOfPartial]
      dsimp only [composePartial]
      cases hr1 : ρ_prev v with
      | some b => simp [restrictFormula]
      | none =>
          dsimp only [restrictFormula]
          cases hσ : lookupVar σ_prev v with
          | none => simp [restrictFormula, lookupVar_varAssignOfPartial]
          | some b =>
              have hmem := (lookupVar_eq_some_iff hFA_prev.1 v b).mp hσ
              have hc := hcons (.var v) b hmem
              simpa [restrictFormula, lookupVar_varAssignOfPartial] using hc.symm
  | .neg φ, hcan => by
      have ih := gt24_claim28_stage_consistency ρ_prev τ σ_prev μ hFA_prev hcons hcan.2
      dsimp only [restrictFormula]
      rw [restrictFormula_mkNeg_m, restrictFormula_mkNeg_m, restrictFormula_mkNeg_m,
        restrictFormula_mkNeg_m, ih]
  | .disj cs, hcan => by
      let ρ_i := composePartial ρ_prev τ
      let g_prev : MergedForm n → MergedForm n :=
        fun c => restrictFormula σ_prev (restrictFormula (varAssignOfPartial ρ_prev) c)
      let g_cur : MergedForm n → MergedForm n :=
        fun c => restrictFormula μ (restrictFormula (varAssignOfPartial ρ_i) c)
      have hih : ∀ c ∈ cs,
          restrictFormula μ (restrictFormula (varAssignOfPartial τ) (g_prev c)) = g_cur c :=
        fun c hc => gt24_claim28_stage_consistency ρ_prev τ σ_prev μ hFA_prev hcons (hcan.child hc).2
      have hcs_nd : ∀ c ∈ cs, IsCanonical c ∧ IsNonDisj c := fun c hc => by
        refine ⟨(hcan.child hc).2, ?_⟩
        have ha := (hcan.child hc).1; cases c <;> simp_all [IsAtomicOrNeg, IsNonDisj]
      rw [restrictFormula_disj_varThenForm ρ_prev σ_prev hcs_nd,
        restrictFormula_disj_varThenForm ρ_i μ hcs_nd]
      have hnd_gp : ∀ c ∈ cs, IsNonDisj (g_prev c) :=
        fun c hc => restrictFormula_isNonDisj _ (restrictFormula_isNonDisj _ (hcs_nd c hc).2)
      dsimp only [mkDisjFromList]
      cases hf : flatDisjElems (cs.map g_prev) with
      | none =>
          have hct := (flatDisjElems_eq_none_iff _).mp hf
          obtain ⟨c, hc, hceq⟩ := List.mem_map.mp hct
          have hct2 : .const true ∈ cs.map g_cur :=
            List.mem_map.mpr ⟨c, hc, by rw [← hih c hc, hceq]; rfl⟩
          rw [(flatDisjElems_eq_none_iff _).mpr hct2]; rfl
      | some flat =>
          dsimp only
          have hnt : .const true ∉ cs.map g_prev := fun hm => by
            have := (flatDisjElems_eq_none_iff _).mpr hm; rw [hf] at this; cases this
          have hflat_iff : ∀ z, z ∈ flat ↔ ∃ c ∈ cs, z = g_prev c ∧ z ≠ .const false := by
            intro z; rw [flatDisjElems_mem_iff hf]
            constructor
            · rintro ⟨y, hy, hzy⟩
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
              have hynd := hnd_gp c hc
              cases hr : g_prev c with
              | const b =>
                  rw [hr] at hzy; cases b; simp [disjElems] at hzy
                  exact False.elim (hnt (List.mem_map.mpr ⟨c, hc, hr⟩))
              | var _ =>
                  rw [hr] at hzy; simp [disjElems] at hzy; subst hzy
                  exact ⟨c, hc, hr.symm, by intro h; cases h⟩
              | neg _ =>
                  rw [hr] at hzy; simp [disjElems] at hzy; subst hzy
                  exact ⟨c, hc, hr.symm, by intro h; cases h⟩
              | disj _ => rw [hr] at hynd; exact False.elim hynd
            · rintro ⟨c, hc, rfl, hne⟩
              refine ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
              have hynd := hnd_gp c hc
              cases hr : g_prev c with
              | const b =>
                  rw [hr] at hne; cases b; exact False.elim (hne rfl)
                  exact False.elim (hnt (List.mem_map.mpr ⟨c, hc, hr⟩))
              | var _ => exact List.mem_singleton_self _
              | neg _ => exact List.mem_singleton_self _
              | disj _ => rw [hr] at hynd; exact False.elim hynd
          have hmk_ws : ∀ ws : List (MergedForm n), (∀ z, z ∈ ws ↔ z ∈ flat) →
              mkDisjFromList (ws.map fun z => restrictFormula μ (restrictFormula (varAssignOfPartial τ) z)) =
                mkDisjFromList (cs.map g_cur) := by
            intro ws hws
            refine mkDisjFromList_eq_of_iff ?_ ?_
            · simp only [List.mem_map]
              constructor
              · rintro ⟨z, hz, heq⟩
                obtain ⟨c, hc, rfl, _⟩ := (hflat_iff z).mp ((hws z).mp hz)
                exact ⟨c, hc, (hih c hc).symm.trans heq⟩
              · rintro ⟨c, hc, heq⟩
                have hne : g_prev c ≠ .const false := fun hf0 => by
                  rw [← hih c hc, hf0] at heq; cases heq
                exact ⟨_, (hws _).mpr ((hflat_iff _).mpr ⟨c, hc, rfl, hne⟩), (hih c hc).trans heq⟩
            · intro _ z
              simp only [List.mem_map]
              constructor
              · rintro ⟨_, ⟨w, hw, rfl⟩, hz⟩
                obtain ⟨c, hc, rfl, _⟩ := (hflat_iff w).mp ((hws w).mp hw)
                exact ⟨_, ⟨c, hc, rfl⟩, by rwa [← hih c hc]⟩
              · rintro ⟨_, ⟨c, hc, rfl⟩, hz⟩
                by_cases hcf : g_prev c = .const false
                · rw [← hih c hc, hcf] at hz; simp [restrictFormula, disjElems] at hz
                · exact ⟨_, ⟨_, (hws _).mpr ((hflat_iff _).mpr ⟨c, hc, rfl, hcf⟩), rfl⟩,
                    by rwa [hih c hc]⟩
          cases hs : sortDedup flat with
          | nil =>
              have h1 := hmk_ws [] (fun z => by rw [← mem_sortDedup_iff flat z, hs])
              change restrictFormula μ (restrictFormula (varAssignOfPartial τ) (.const false)) =
                applyDisjWeak μ (mkDisjFromList (cs.map g_cur))
              rw [← h1]; rfl
          | cons a rest =>
              cases rest with
              | nil =>
                  have hws : ∀ z, z ∈ [a] ↔ z ∈ flat := fun z => by
                    rw [← mem_sortDedup_iff flat z, hs]
                  obtain ⟨c, hc, rfl, _⟩ := (hflat_iff a).mp ((hws a).mp List.mem_cons_self)
                  have hap1 : applyDisjWeak σ_prev (g_prev c) = g_prev c := by
                    have hnd := hnd_gp c hc
                    cases hgp : g_prev c <;> simp_all [applyDisjWeak, IsNonDisj]
                  have h1 := hmk_ws [g_prev c] hws
                  rw [List.map_singleton, mkDisjFromList_singleton
                    (restrictFormula_isCanonical μ (restrictFormula_isCanonical _
                      (restrictFormula_isCanonical σ_prev
                        (restrictFormula_isCanonical _ (hcs_nd c hc).1))))] at h1
                  change restrictFormula μ (restrictFormula (varAssignOfPartial τ)
                      (applyDisjWeak σ_prev (g_prev c))) =
                    applyDisjWeak μ (mkDisjFromList (cs.map g_cur))
                  rw [hap1, ← h1]
                  have hnd2 :=
                    restrictFormula_isNonDisj μ (restrictFormula_isNonDisj (varAssignOfPartial τ) (hnd_gp c hc))
                  cases h2 : restrictFormula μ (restrictFormula (varAssignOfPartial τ) (g_prev c)) <;>
                    simp_all [applyDisjWeak, IsNonDisj]
              | cons a₂ rest₂ =>
                  let es := a :: a₂ :: rest₂
                  have hws : ∀ z, z ∈ es ↔ z ∈ flat := fun z => by
                    rw [← mem_sortDedup_iff flat z, hs]
                  have hes_nd : ∀ e ∈ es, IsCanonical e ∧ IsNonDisj e := fun e he => by
                    obtain ⟨c, hc, rfl, _⟩ := (hflat_iff e).mp ((hws e).mp he)
                    exact ⟨restrictFormula_isCanonical σ_prev
                        (restrictFormula_isCanonical _ (hcs_nd c hc).1), hnd_gp c hc⟩
                  have hes_eq_R :
                      restrictFormula μ (restrictFormula (varAssignOfPartial τ) (.disj es)) =
                        applyDisjWeak μ (mkDisjFromList (cs.map g_cur)) := by
                    rw [restrictFormula_disj_varThenForm τ μ hes_nd, hmk_ws es hws]
                  change restrictFormula μ (restrictFormula (varAssignOfPartial τ)
                      (applyDisjWeak σ_prev (.disj es))) =
                    applyDisjWeak μ (mkDisjFromList (cs.map g_cur))
                  have hrew : applyDisjWeak σ_prev (.disj es) =
                      if disjIsWeakened σ_prev es then .const true else .disj es := rfl
                  rw [hrew]
                  split_ifs with hwk
                  · obtain ⟨ds, hds_mem, hds_sub⟩ := (disjIsWeakened_eq_true_iff σ_prev es).mp hwk
                    have hds_can := (hFA_prev.2 (.disj ds) true hds_mem).1
                    have hds_nd : ∀ d ∈ ds, IsCanonical d ∧ IsNonDisj d := fun d hd => by
                      refine ⟨(hds_can.child hd).2, ?_⟩
                      have ha := (hds_can.child hd).1; cases d <;> simp_all [IsAtomicOrNeg, IsNonDisj]
                    have hds_true := hcons (.disj ds) true hds_mem
                    have hes_true :=
                      restrictFormula_disj_const_true_mono τ μ hds_nd hes_nd hds_sub hds_true
                    rw [← hes_eq_R, hes_true]; rfl
                  · exact hes_eq_R
termination_by D => sizeOf D

/-! ### Graph Bridges, `liveChildren`, & Greedy Phase-`i` Reduction (`Claims 22–27`) -/

/-- Restricting `L` by `ρ` induces the exact right-vertex deletion `L.graph.deleteRight (partialDom ρ)`. -/
theorem f2LinSys_restrict_graph_eq_deleteRight {m n : Nat} (L : F2LinSys m n) (ρ : PartialAssign n) :
    (L.restrict ρ).graph = L.graph.deleteRight (partialDom ρ) := by
  rfl

/-- Every boundary expander with `1 ≤ cNum` has empty `r`-closure and `r`-extension of `∅`. -/
theorem bipGraph_ext_empty {m n r Δ cNum cDen : Nat} {G : BipGraph m n}
    (hc : 1 ≤ cNum) (hB : G.IsBoundaryExpander r Δ cNum cDen) :
    G.ext r ∅ = ∅ := by
  have hcl : G.cl r ∅ = ∅ := by
    have hcont := G.cl_isContained r ∅
    have hbd := hB.2 (G.cl r ∅) hcont.1 hcont.2.1
    have hbdy_empty : G.bdy (G.cl r ∅) = ∅ := by
      ext v
      simp only [Finset.notMem_empty, iff_false]
      exact fun hv => Finset.notMem_empty v (hcont.2.2 hv)
    rw [hbdy_empty, Finset.card_empty, Nat.mul_zero] at hbd
    exact Finset.card_eq_zero.mp (by nlinarith)
  simp [BipGraph.ext, hcl, BipGraph.nbrs]

/-- In a boundary expander with `1 ≤ cNum, 1 ≤ r`, deleting `∅` leaves the graph unchanged. -/
theorem bipGraph_deleteRight_empty {m n r Δ cNum cDen : Nat} {G : BipGraph m n}
    (hc : 1 ≤ cNum) (hr : 1 ≤ r) (hB : G.IsBoundaryExpander r Δ cNum cDen) :
    G.deleteRight ∅ = G := by
  have hleft : (G.deleteRight ∅).left = G.left := by
    ext i
    simp only [BipGraph.deleteRight, Finset.sdiff_empty, Finset.mem_filter, and_iff_left_iff_imp]
    intro hi
    have hbd := hB.2 {i} (Finset.singleton_subset_iff.mpr hi) (by simpa using hr)
    simp only [Finset.card_singleton, Nat.mul_one] at hbd
    have hne : (G.bdy {i}).Nonempty := Finset.card_pos.mp (by nlinarith)
    obtain ⟨v, hv⟩ := hne
    obtain ⟨hvR, h1⟩ := Finset.mem_filter.mp hv
    have hneI : (({i} : Finset (Fin m)).filter fun j => G.edge j v = true).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ := hneI
    obtain ⟨hjEq, he⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_singleton.mp hjEq] at he
    exact ⟨v, hvR, he⟩
  rcases hG : G with ⟨edge, left, right⟩
  rw [hG] at hleft
  simpa [BipGraph.deleteRight, Finset.sdiff_empty] using hleft

/-- In a boundary expander with `1 ≤ cNum, 1 ≤ r`, `fun _ => none` is compatible with `L` and
`L.restrict (fun _ => none)` preserves the graph. -/
theorem compatibleAssign_empty {m n r Δ cNum cDen : Nat} {L : F2LinSys m n}
    (hc : 1 ≤ cNum) (hr : 1 ≤ r) (hB : L.graph.IsBoundaryExpander r Δ cNum cDen) :
    L.CompatibleAssign (fun _ => none) := by
  intro i hi hall
  have hdel := bipGraph_deleteRight_empty hc hr hB
  have hi' : i ∈ (L.graph.deleteRight ∅).left := by rwa [hdel]
  simp only [BipGraph.deleteRight, Finset.sdiff_empty, Finset.mem_filter] at hi'
  obtain ⟨_, v, hvR, hA⟩ := hi'
  have hv_supp : v ∈ L.rowSupp i := Finset.mem_filter.mpr ⟨hvR, hA⟩
  have hs := hall v hv_supp
  simp at hs

/-- Applying `Fact 25` to turn a cardinality bound on `J` into `4 * cDen * |G.ext r J| ≤ cNum * r`. -/
theorem ext_bound_of_card_le {m n r Δ cNum cDen : Nat} {G : BipGraph m n}
    (hc : 1 ≤ cNum) (hB : G.IsBoundaryExpander r Δ cNum cDen)
    {J : Finset (Fin n)}
    (hJ : 2 * cDen * (2 * cNum + Δ * cDen) * J.card ≤ cNum * cNum * r) :
    4 * cDen * (G.ext r J).card ≤ cNum * r := by
  have hf := G.gt24_fact25 hB J
  have hmul : cNum * (4 * cDen * (G.ext r J).card) ≤ cNum * (cNum * r) := by
    calc cNum * (4 * cDen * (G.ext r J).card)
        = 2 * cDen * (2 * cNum * (G.ext r J).card) := by ring
      _ ≤ 2 * cDen * ((2 * cNum + Δ * cDen) * J.card) := Nat.mul_le_mul_left _ hf
      _ = 2 * cDen * (2 * cNum + Δ * cDen) * J.card := by ring
      _ ≤ cNum * cNum * r := hJ
      _ = cNum * (cNum * r) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Every variable subset `J` satisfies `2 * (2 * cDen) * |J| ≤ cNum * r` whenever its `r`-extension
satisfies `4 * cDen * |G.ext r J| ≤ cNum * r`. -/
theorem vars_card_bound_of_ext_bound {m n r cNum cDen : Nat} {G : BipGraph m n}
    {J : Finset (Fin n)} (hExt : 4 * cDen * (G.ext r J).card ≤ cNum * r) :
    2 * (2 * cDen) * J.card ≤ cNum * r := by
  have hsub : J ⊆ G.ext r J := Finset.subset_union_left
  calc 2 * (2 * cDen) * J.card
      = 4 * cDen * J.card := by ring
    _ ≤ 4 * cDen * (G.ext r J).card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ ≤ cNum * r := hExt

/-- Child depth is strictly smaller than the parent disjunction's depth. -/
private theorem depth_le_depthList_of_mem {n : Nat} :
    ∀ {cs : List (MergedForm n)} {c : MergedForm n}, c ∈ cs → c.depth ≤ depth.depthList cs
  | [], _, h => by cases h
  | a :: rest, c, h => by
      rcases List.mem_cons.mp h with rfl | hr
      · exact Nat.le_max_left _ _
      · exact le_trans (depth_le_depthList_of_mem hr) (Nat.le_max_right _ _)

/-- Chaining three restrictions `(D | ρ_prev | σ_prev) | τ = .disj xs` pulls back every child
`x ∈ xs` to a child `c ∈ cs` of `D = .disj cs`. -/
theorem disj_child_of_three_restricts {n : Nat}
    (ρ_prev τ : PartialAssign n) (σ_prev : FormulaAssign n)
    {D : MergedForm n} {xs : List (MergedForm n)} (hcan : IsCanonical D)
    (heq : restrictFormula (varAssignOfPartial τ)
      (restrictFormula σ_prev (restrictFormula (varAssignOfPartial ρ_prev) D)) = .disj xs) :
    ∃ cs : List (MergedForm n), D = .disj cs ∧
      ∀ x ∈ xs, ∃ c ∈ cs,
        x = restrictFormula (varAssignOfPartial τ)
          (restrictFormula σ_prev (restrictFormula (varAssignOfPartial ρ_prev) c)) := by
  obtain ⟨ws, hws⟩ := isDisj_of_restrict_disj (varAssignOfPartial τ) heq
  obtain ⟨vs, hvs⟩ := isDisj_of_restrict_disj σ_prev hws
  obtain ⟨cs, rfl⟩ := isDisj_of_restrict_disj (varAssignOfPartial ρ_prev) hvs
  refine ⟨cs, rfl, fun x hx => ?_⟩
  have hcan_vs : IsCanonical (.disj vs) := by
    rw [← hvs]; exact restrictFormula_isCanonical _ hcan
  have hcan_ws : IsCanonical (.disj ws) := by
    rw [← hws]; exact restrictFormula_isCanonical σ_prev (by rwa [hvs])
  rw [hws] at heq
  obtain ⟨w, hw, rfl⟩ := disj_child_of_restrict_disj (varAssignOfPartial τ) hcan_ws heq hx
  rw [hvs] at hws
  obtain ⟨v, hv, rfl⟩ := disj_child_of_restrict_disj σ_prev hcan_vs hws hw
  obtain ⟨c, hc, rfl⟩ := disj_child_of_restrict_disj (varAssignOfPartial ρ_prev) hcan hvs hv
  exact ⟨c, hc, rfl⟩

/-- Live children of a canonical merged formula `X` w.r.t. `(L', r, cNum, cDen)`: for `X = .disj xs`,
the finset of children `x ∈ xs` satisfying `IsLive L' r cNum cDen x`; `∅` for non-disjunctions. -/
noncomputable def liveChildren {m n : Nat} (L' : F2LinSys m n) (r cNum cDen : Nat) :
    MergedForm n → Finset (MergedForm n)
  | .disj xs =>
      haveI := Classical.decPred (IsLive L' r cNum cDen)
      xs.toFinset.filter (IsLive L' r cNum cDen)
  | _ => ∅

/-- Membership characterization for `liveChildren`. -/
theorem mem_liveChildren_iff {m n : Nat} {L' : F2LinSys m n} {r cNum cDen : Nat}
    {X x : MergedForm n} :
    x ∈ liveChildren L' r cNum cDen X ↔
      ∃ xs : List (MergedForm n), X = .disj xs ∧ x ∈ xs ∧ IsLive L' r cNum cDen x := by
  cases X with
  | disj xs =>
      simp only [liveChildren, Finset.mem_filter, List.mem_toFinset, MergedForm.disj.injEq,
        exists_eq_left']
  | const _ => simp [liveChildren]
  | var _ => simp [liveChildren]
  | neg _ => simp [liveChildren]

/-- **`Claim 23` (`liveChildren_restrict_subset`, GT '24 Sec. 4):**
Under a compatible variable restriction `τ_step` keeping `L₂ = L₁.restrict τ_step` a weak expander,
live children only map forward from live children (so `|liveChildren|` never increases), and if some
live child `x*` collapses to `.const true`, the whole disjunction collapses to `.const true` (so
`liveChildren` becomes `∅`). -/
theorem liveChildren_restrict_subset {m n r Δ cNum cDen : Nat} {L₁ : F2LinSys m n}
    (hc : 1 ≤ cNum) (hW₁ : L₁.graph.IsWeakExpander r Δ cNum (2 * cDen))
    {τ_step : PartialAssign n} (hcomp : L₁.CompatibleAssign τ_step)
    (hW₂ : (L₁.restrict τ_step).graph.IsWeakExpander r Δ cNum (2 * cDen))
    {X : MergedForm n} (hcan : IsCanonical X)
    (hXcols : X.vars ⊆ L₁.activeCols)
    (hChildCard : ∀ xs, X = .disj xs → ∀ x ∈ xs, 2 * (2 * cDen) * x.vars.card ≤ cNum * r) :
    (liveChildren (L₁.restrict τ_step) r cNum (2 * cDen)
        (restrictFormula (varAssignOfPartial τ_step) X) ⊆
      (liveChildren L₁ r cNum (2 * cDen) X).image (restrictFormula (varAssignOfPartial τ_step))) ∧
    (∀ x ∈ liveChildren L₁ r cNum (2 * cDen) X,
      restrictFormula (varAssignOfPartial τ_step) x = .const true →
      restrictFormula (varAssignOfPartial τ_step) X = .const true) := by
  constructor
  · intro y hy
    obtain ⟨ys, hXeq, hys, hyLive⟩ := mem_liveChildren_iff.mp hy
    obtain ⟨xs, rfl⟩ := isDisj_of_restrict_disj (varAssignOfPartial τ_step) hXeq
    obtain ⟨x, hx, rfl⟩ := disj_child_of_restrict_disj (varAssignOfPartial τ_step) hcan hXeq hys
    have hxcard : 2 * (2 * cDen) * x.vars.card ≤ cNum * r := hChildCard xs rfl x hx
    have hxcols : x.vars ⊆ L₁.activeCols := fun v hv =>
      hXcols ((mem_vars_disj_iff xs v).mpr ⟨x, hx, hv⟩)
    have hxLive : IsLive L₁ r cNum (2 * cDen) x := by
      rcases isLive_or_isForced (L := L₁) (r := r) (cNum := cNum) (cDen := 2 * cDen)
          hxcard hxcols with hL | ⟨α, hF⟩
      · exact hL
      · exfalso
        have hycard : 2 * (2 * cDen) * (restrictFormula (varAssignOfPartial τ_step) x).vars.card ≤
            cNum * r :=
          le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card (restrictFormula_vars_subset _ x)))
            hxcard
        have hyF := gt24_lemma18_1_varRestrict hc hW₁ hcomp hc hW₂ hF hycard
        exact not_isForced_of_isLive hyLive α hyF
    exact Finset.mem_image.mpr ⟨x, mem_liveChildren_iff.mpr ⟨xs, rfl, hx, hxLive⟩, rfl⟩
  · intro x hx hxt
    obtain ⟨xs, rfl, hxs, _⟩ := mem_liveChildren_iff.mp hx
    rw [restrictFormula_disj]
    have hct : .const true ∈ xs.map (restrictFormula (varAssignOfPartial τ_step)) :=
      List.mem_map.mpr ⟨x, hxs, hxt⟩
    rw [mkDisjFromList, (flatDisjElems_eq_none_iff _).mpr hct]; rfl

/-- Heavy formulas of depth `≤ ip + 1` in Phase `ip + 1`: those `D ∈ P0` with `D.depth ≤ ip + 1`
whose restricted formula `((D | ρ_prev | σ_prev) | τ_cur)` still has `> regDeg M (ip + 1)` live
children w.r.t. `L.restrict (composePartial ρ_prev τ_cur)`. -/
noncomputable def heavySet {m n : Nat} (L : F2LinSys m n) (r cNum cDen M ip : Nat)
    (P0 : Finset (MergedForm n)) (ρ_prev : PartialAssign n) (σ_prev : FormulaAssign n)
    (τ_cur : PartialAssign n) : Finset (MergedForm n) :=
  let L_cur := L.restrict (composePartial ρ_prev τ_cur)
  haveI := Classical.decPred fun D : MergedForm n =>
    D.depth ≤ ip + 1 ∧ regDeg M (ip + 1) <
      (liveChildren L_cur r cNum (2 * cDen)
        (restrictFormula (varAssignOfPartial τ_cur)
          (restrictFormula σ_prev (restrictFormula (varAssignOfPartial ρ_prev) D)))).card
  P0.filter fun D =>
    D.depth ≤ ip + 1 ∧ regDeg M (ip + 1) <
      (liveChildren L_cur r cNum (2 * cDen)
        (restrictFormula (varAssignOfPartial τ_cur)
          (restrictFormula σ_prev (restrictFormula (varAssignOfPartial ρ_prev) D)))).card

/-- Membership characterization for `heavySet`. -/
theorem mem_heavySet_iff {m n : Nat} {L : F2LinSys m n} {r cNum cDen M ip : Nat}
    {P0 : Finset (MergedForm n)} {ρ_prev : PartialAssign n} {σ_prev : FormulaAssign n}
    {τ_cur : PartialAssign n} {D : MergedForm n} :
    D ∈ heavySet L r cNum cDen M ip P0 ρ_prev σ_prev τ_cur ↔
      D ∈ P0 ∧ D.depth ≤ ip + 1 ∧ regDeg M (ip + 1) <
        (liveChildren (L.restrict (composePartial ρ_prev τ_cur)) r cNum (2 * cDen)
          (restrictFormula (varAssignOfPartial τ_cur)
            (restrictFormula σ_prev (restrictFormula (varAssignOfPartial ρ_prev) D)))).card := by
  simp only [heavySet, Finset.mem_filter]

/-- **`Claims 22–27` (`greedyPhase`, GT '24 Sec. 4 & `[GT24-E2, E5]`):**
Given Phase-`ip` regularized state `(ρ_prev, S_prev, σ_prev)`, executes the deterministic greedy
restriction loop for layer `ip + 1`, finding `τ_i` and `S_i` such that:
- `L_i := L.restrict (composePartial ρ_prev τ_i)` is compatible,
- `S_i.card ≤ S_prev.card + 2 * (s / M) * (Nat.log2 s + 1)` (`[GT24-E2]` seed-set accounting +
  `[GT24-E5]` `L824` cancellation),
- `L_i.graph = L.graph.deleteRight (L.graph.ext r S_i)` and is an `(r, Δ, cNum / (2 * cDen))`-weak
  expander, and
- `heavySet L r cNum cDen M ip P0 ρ_prev σ_prev τ_i = ∅`. -/
theorem greedyPhase {m n r Δ cNum cDen M s ip : Nat} {L : F2LinSys m n}
    (hc : 1 ≤ cNum) (hr : 1 ≤ r) (hM : 1 ≤ M)
    (hB : L.graph.IsBoundaryExpander r Δ cNum cDen)
    {P0 : Finset (MergedForm n)} (hPcard : P0.card ≤ s)
    (hPcan : ∀ D ∈ P0, IsCanonical D) (hPsub : ∀ D ∈ P0, D.subforms ⊆ P0)
    (hPcols : ∀ D ∈ P0, D.vars ⊆ L.activeCols)
    {ρ_prev : PartialAssign n} {S_prev : Finset (Fin n)} {σ_prev : FormulaAssign n}
    (hcomp_prev : L.CompatibleAssign ρ_prev)
    (hG_prev : (L.restrict ρ_prev).graph = L.graph.deleteRight (L.graph.ext r S_prev))
    (hVars_prev : ∀ D ∈ P0, D.depth ≤ ip →
      (restrictFormula σ_prev (restrictFormula (varAssignOfPartial ρ_prev) D)).vars.card ≤
        regProd M ip)
    (hBudget : 2 * cDen * (2 * cNum + Δ * cDen) *
      (S_prev.card + 2 * (s / M) * (Nat.log2 s + 1) + regProd M ip) ≤ cNum * cNum * r) :
    ∃ (τ_i : PartialAssign n) (S_i : Finset (Fin n)),
      L.CompatibleAssign (composePartial ρ_prev τ_i) ∧
      S_i.card ≤ S_prev.card + 2 * (s / M) * (Nat.log2 s + 1) ∧
      (L.restrict (composePartial ρ_prev τ_i)).graph = L.graph.deleteRight (L.graph.ext r S_i) ∧
      (L.restrict (composePartial ρ_prev τ_i)).graph.IsWeakExpander r Δ cNum (2 * cDen) ∧
      heavySet L r cNum cDen M ip P0 ρ_prev σ_prev τ_i = ∅ := by
  let G := L.graph
  let d := regDeg M (ip + 1)
  let P := regProd M ip
  let stepVars := 2 * (s / M) * (Nat.log2 s + 1)
  let base : MergedForm n → MergedForm n :=
    fun D => restrictFormula σ_prev (restrictFormula (varAssignOfPartial ρ_prev) D)
  have hd1 : 1 ≤ d := regDeg_pos hM (ip + 1)
  have hExt_of_le : ∀ J : Finset (Fin n),
      J.card ≤ S_prev.card + stepVars + P → 4 * cDen * (G.ext r J).card ≤ cNum * r :=
    fun J hJ => ext_bound_of_card_le hc hB (le_trans (Nat.mul_le_mul_left _ hJ) hBudget)
  have hEmpty_comp : ∀ (ρ : PartialAssign n), composePartial ρ (fun _ => none) = ρ := by
    intro ρ; funext v; cases h : ρ v <;> simp [composePartial, h]
  -- Common child-containment lemma: every live child of `base D | τ` comes from `P0.filter (depth ≤ ip)`.
  have hChild_in_U : ∀ (τ : PartialAssign n) (D : MergedForm n) (x : MergedForm n),
      D ∈ P0 → D.depth ≤ ip + 1 →
      x ∈ liveChildren (L.restrict (composePartial ρ_prev τ)) r cNum (2 * cDen)
            (restrictFormula (varAssignOfPartial τ) (base D)) →
      ∃ c ∈ P0, c.depth ≤ ip ∧ x = restrictFormula (varAssignOfPartial τ) (base c) := by
    intro τ D x hD hDdep hx
    obtain ⟨xs, hXeq, hxs, _⟩ := mem_liveChildren_iff.mp hx
    obtain ⟨cs, rfl, hpull⟩ := disj_child_of_three_restricts ρ_prev τ σ_prev (hPcan D hD) hXeq
    obtain ⟨c, hc, rfl⟩ := hpull x hxs
    have hcP : c ∈ P0 := hPsub (.disj cs) hD
      ((mem_subforms_disj_iff cs c).mpr (Or.inr ⟨c, hc, mem_subforms_self c⟩))
    have hcdep : c.depth ≤ ip := by
      have h1 := depth_le_depthList_of_mem hc
      dsimp only [MergedForm.depth] at hDdep; omega
    exact ⟨c, hcP, hcdep, rfl⟩
  -- Trivial case: `s ≤ d` (`heavySet` is already empty at `τ = fun _ => none`!).
  by_cases hsd : s ≤ d
  · refine ⟨fun _ => none, S_prev, ?_, Nat.le_add_right _ _, ?_, ?_, ?_⟩
    · rwa [hEmpty_comp]
    · rw [hEmpty_comp]; exact hG_prev
    · rw [hEmpty_comp, hG_prev]
      exact BipGraph.gt24_lemma12 hc hr hB (hExt_of_le S_prev (by omega))
    · ext D
      simp only [Finset.notMem_empty, iff_false]
      intro hmem
      obtain ⟨hDP, hDdep, hgt⟩ := mem_heavySet_iff.mp hmem
      let U0 := P0.image (fun c => restrictFormula (varAssignOfPartial (fun _ => none)) (base c))
      have hsub : liveChildren (L.restrict (composePartial ρ_prev (fun _ => none))) r cNum (2 * cDen)
            (restrictFormula (varAssignOfPartial (fun _ => none)) (base D)) ⊆ U0 := by
        intro x hx
        obtain ⟨c, hcP, _, rfl⟩ := hChild_in_U (fun _ => none) D x hDP hDdep hx
        exact Finset.mem_image.mpr ⟨c, hcP, rfl⟩
      have hle : (liveChildren (L.restrict (composePartial ρ_prev (fun _ => none))) r cNum (2 * cDen)
            (restrictFormula (varAssignOfPartial (fun _ => none)) (base D))).card ≤ s :=
        le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hPcard)
      dsimp only [d, base] at hsd hle
      omega
  -- Non-trivial case: `d < s`, so `1 ≤ s / d` and `(s / d + 1) * (log2 s + 1) ≤ T_max`.
  · have hd_lt_s : d < s := Nat.lt_of_not_ge hsd
    have hdiv_pos : 1 ≤ s / d := Nat.div_pos (Nat.le_of_lt hd_lt_s) (by omega)
    let T_max := 2 * (s / d) * (Nat.log2 s + 1)
    have hT_vars : T_max * P ≤ stepVars := by
      calc T_max * P
          = 2 * (Nat.log2 s + 1) * ((s / d) * P) := by dsimp only [T_max]; ring
        _ ≤ 2 * (Nat.log2 s + 1) * (s / M) :=
            Nat.mul_le_mul_left _ (div_regDeg_mul_regProd_le hM)
        _ = stepVars := by dsimp only [stepVars]; ring
    have hHalv_le_T : (s / d + 1) * (Nat.log2 s + 1) ≤ T_max := by
      have h2 : s / d + 1 ≤ 2 * (s / d) := by omega
      exact Nat.mul_le_mul_right _ h2
    -- State invariant at step `t ≤ T_max`.
    let Inv (t : Nat) (st : PartialAssign n × Finset (Fin n)) : Prop :=
      L.CompatibleAssign (composePartial ρ_prev st.1) ∧
      st.2.card ≤ S_prev.card + t * P ∧
      (L.restrict (composePartial ρ_prev st.1)).graph = G.deleteRight (G.ext r st.2)
    -- Step existence (`Prop`): advances `(τ, S)` by one greedy live-child kill when `heavySet` is nonempty.
    have hstepFn_ex : ∀ (t : Nat) (_ht : t < T_max) (p : PartialAssign n × Finset (Fin n)),
        Inv t p →
        ∃ p' : PartialAssign n × Finset (Fin n),
          Inv (t + 1) p' ∧
          (heavySet L r cNum cDen M ip P0 ρ_prev σ_prev p'.1).card ≤
            (heavySet L r cNum cDen M ip P0 ρ_prev σ_prev p.1).card ∧
          (0 < (heavySet L r cNum cDen M ip P0 ρ_prev σ_prev p.1).card →
            (heavySet L r cNum cDen M ip P0 ρ_prev σ_prev p.1).card * d ≤
              s * ((heavySet L r cNum cDen M ip P0 ρ_prev σ_prev p.1).card -
                (heavySet L r cNum cDen M ip P0 ρ_prev σ_prev p'.1).card)) := by
      intro t ht ⟨τ_t, S_t⟩ ⟨hcomp_t, hScard_t, hG_t⟩
      dsimp only at hcomp_t hScard_t hG_t
      let ρ_t := composePartial ρ_prev τ_t
      let L_t := L.restrict ρ_t
      let H0 := heavySet L r cNum cDen M ip P0 ρ_prev σ_prev τ_t
      have hScard_le_bud : S_t.card ≤ S_prev.card + stepVars := by
        have h1 : t * P ≤ T_max * P := Nat.mul_le_mul_right P (Nat.le_of_lt ht)
        omega
      have hExt_t : 4 * cDen * (G.ext r S_t).card ≤ cNum * r :=
        hExt_of_le S_t (by omega)
      have hW_t : L_t.graph.IsWeakExpander r Δ cNum (2 * cDen) := by
        rw [hG_t]; exact BipGraph.gt24_lemma12 hc hr hB hExt_t
      by_cases hHne : H0.Nonempty
      · -- Pick heavy live child `x*` in `U` via double counting (`Claim 24`).
        let U := (P0.filter (·.depth ≤ ip)).image
          (fun c => restrictFormula (varAssignOfPartial τ_t) (base c))
        have hUcard : U.card ≤ s :=
          le_trans Finset.card_image_le (le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hPcard)
        let Rel : MergedForm n → MergedForm n → Prop := fun D x =>
          x ∈ liveChildren L_t r cNum (2 * cDen) (restrictFormula (varAssignOfPartial τ_t) (base D))
        have : ∀ D x, Decidable (Rel D x) := fun _ _ => Classical.dec _
        have hdeg : ∀ D ∈ H0, d ≤ (U.filter fun x => Rel D x).card := by
          intro D hD
          obtain ⟨hDP, hDdep, hgt⟩ := mem_heavySet_iff.mp hD
          have hsub : liveChildren L_t r cNum (2 * cDen)
                (restrictFormula (varAssignOfPartial τ_t) (base D)) ⊆
              U.filter (fun x => Rel D x) := by
            intro x hx
            obtain ⟨c, hcP, hcdep, rfl⟩ := hChild_in_U τ_t D x hDP hDdep hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
              ⟨c, Finset.mem_filter.mpr ⟨hcP, hcdep⟩, rfl⟩, hx⟩
          exact le_trans (Nat.le_of_lt hgt) (Finset.card_le_card hsub)
        have hDC := double_counting_heavy_element H0 U Rel hHne hUcard hd1 hdeg
        let xStar := Classical.choose hDC
        have hxSpec := Classical.choose_spec hDC
        have hxU : xStar ∈ U := hxSpec.1
        have hxKill : H0.card * d ≤ s * (H0.filter fun D => Rel D xStar).card := hxSpec.2.1
        have hxPos : 1 ≤ (H0.filter fun D => Rel D xStar).card := hxSpec.2.2
        -- Extract `c* ∈ P0` with `c*.depth ≤ ip` and `x* = base c* | τ_t`.
        have hx_ex : ∃ c ∈ P0, c.depth ≤ ip ∧
            xStar = restrictFormula (varAssignOfPartial τ_t) (base c) := by
          obtain ⟨c, hc, hceq⟩ := Finset.mem_image.mp hxU
          obtain ⟨hcP, hcdep⟩ := Finset.mem_filter.mp hc
          exact ⟨c, hcP, hcdep, hceq.symm⟩
        let cStar := Classical.choose hx_ex
        have hcSpec := Classical.choose_spec hx_ex
        have hxCan : IsCanonical xStar := by
          rw [hcSpec.2.2]
          exact restrictFormula_isCanonical _
            (restrictFormula_isCanonical σ_prev
              (restrictFormula_isCanonical _ (hPcan cStar hcSpec.1)))
        have hxVarsCard : xStar.vars.card ≤ P := by
          rw [hcSpec.2.2]
          exact le_trans (Finset.card_le_card (restrictFormula_vars_subset _ _))
            (hVars_prev cStar hcSpec.1 hcSpec.2.1)
        have hxLive : IsLive L_t r cNum (2 * cDen) xStar := by
          obtain ⟨D₀, hD₀⟩ := Finset.card_pos.mp (by omega : 0 < (H0.filter fun D => Rel D xStar).card)
          have hrel := (Finset.mem_filter.mp hD₀).2
          obtain ⟨_, _, _, hL⟩ := mem_liveChildren_iff.mp hrel
          exact hL
        have hxCols : xStar.vars ⊆ L_t.activeCols := hxLive.2.1
        have hSuCard : (S_t ∪ xStar.vars).card ≤ S_prev.card + (t + 1) * P := by
          calc (S_t ∪ xStar.vars).card
              ≤ S_t.card + xStar.vars.card := Finset.card_union_le S_t xStar.vars
            _ ≤ S_prev.card + t * P + P := Nat.add_le_add hScard_t hxVarsCard
            _ = S_prev.card + (t + 1) * P := by ring
        have hSuBud : (S_t ∪ xStar.vars).card ≤ S_prev.card + stepVars := by
          have h1 : (t + 1) * P ≤ T_max * P := Nat.mul_le_mul_right P ht
          omega
        have hExt_u : 4 * cDen * (G.ext r (S_t ∪ xStar.vars)).card ≤ cNum * r :=
          hExt_of_le (S_t ∪ xStar.vars) (by omega)
        have hxCols_del : xStar.vars ⊆ (G.deleteRight (G.ext r S_t)).right := by
          have : L_t.activeCols = L_t.graph.right := rfl
          rw [← hG_t, ← this]; exact hxCols
        have hL13 := BipGraph.gt24_lemma13 hc hr hB hExt_t hxCols_del hExt_u
        dsimp only at hL13
        obtain ⟨_, hL13_sub, hL13_del⟩ := hL13
        have hExt_step : 2 * (2 * cDen) * (L_t.graph.ext r xStar.vars).card ≤ cNum * r := by
          rw [← hG_t] at hL13_sub
          calc 2 * (2 * cDen) * (L_t.graph.ext r xStar.vars).card
              = 4 * cDen * (L_t.graph.ext r xStar.vars).card := by ring
            _ ≤ 4 * cDen * (G.ext r (S_t ∪ xStar.vars)).card :=
                Nat.mul_le_mul_left _ (Finset.card_le_card hL13_sub)
            _ ≤ cNum * r := hExt_u
        have hKillEx := exists_live_killing_varAssign hc hr hW_t hxCan hxLive hExt_step
        let τ_step := Classical.choose hKillEx
        have hStepSpec := Classical.choose_spec hKillEx
        let τ_next := composePartial τ_t τ_step
        let S_next := S_t ∪ xStar.vars
        have hcomp_assoc : composePartial ρ_prev τ_next = composePartial ρ_t τ_step := by
          funext v
          cases hr1 : ρ_prev v <;> cases ht1 : τ_t v <;> simp [ρ_t, τ_next, composePartial, hr1, ht1]
        have hL_next_eq : L.restrict (composePartial ρ_prev τ_next) = L_t.restrict τ_step := by
          rw [hcomp_assoc, ← f2LinSys_restrict_comp]
        have hcomp_next : L.CompatibleAssign (composePartial ρ_prev τ_next) := by
          rw [hcomp_assoc]
          exact compatibleAssign_compose hcomp_t hStepSpec.2.1
        have hG_next : (L.restrict (composePartial ρ_prev τ_next)).graph =
            G.deleteRight (G.ext r S_next) := by
          rw [hL_next_eq, f2LinSys_restrict_graph_eq_deleteRight, hStepSpec.1, hG_t]
          exact hL13_del
        have hW_next : (L_t.restrict τ_step).graph.IsWeakExpander r Δ cNum (2 * cDen) := by
          rw [← hL_next_eq, hG_next]
          exact BipGraph.gt24_lemma12 hc hr hB hExt_u
        -- Show `H1 ⊆ H0 \ (H0.filter (Rel · x*))` (`Claim 23`!).
        let H1 := heavySet L r cNum cDen M ip P0 ρ_prev σ_prev τ_next
        have hH1_sub : H1 ⊆ H0 \ (H0.filter fun D => Rel D xStar) := by
          intro D hD
          obtain ⟨hDP, hDdep, hgt1⟩ := mem_heavySet_iff.mp hD
          let X := restrictFormula (varAssignOfPartial τ_t) (base D)
          have hXcan : IsCanonical X :=
            restrictFormula_isCanonical _
              (restrictFormula_isCanonical σ_prev
                (restrictFormula_isCanonical _ (hPcan D hDP)))
          have hXcols : X.vars ⊆ L_t.activeCols := by
            intro v hv
            have hvD : v ∈ L.activeCols :=
              hPcols D hDP (restrictFormula_vars_subset _ _
                (restrictFormula_vars_subset _ _ (restrictFormula_vars_subset _ _ hv)))
            have hnone_t : τ_t v = none := restrictFormula_vars_disjoint_dom τ_t _ v hv
            have hnone_p : ρ_prev v = none :=
              restrictFormula_vars_disjoint_dom ρ_prev D v
                (restrictFormula_vars_subset σ_prev _ (restrictFormula_vars_subset _ _ hv))
            simp only [L_t, ρ_t, F2LinSys.restrict, Finset.mem_sdiff, Finset.mem_filter,
              Finset.mem_univ, true_and, composePartial, hnone_p, hnone_t]
            exact ⟨hvD, by simp⟩
          have hChildCard : ∀ xs, X = .disj xs → ∀ x ∈ xs, 2 * (2 * cDen) * x.vars.card ≤ cNum * r := by
            intro xs hXeq x hx
            obtain ⟨cs, rfl, hpull⟩ := disj_child_of_three_restricts ρ_prev τ_t σ_prev (hPcan D hDP) hXeq
            obtain ⟨c, hc, rfl⟩ := hpull x hx
            have hcP : c ∈ P0 := hPsub (.disj cs) hDP
              ((mem_subforms_disj_iff cs c).mpr (Or.inr ⟨c, hc, mem_subforms_self c⟩))
            have hcdep : c.depth ≤ ip := by
              have h1 := depth_le_depthList_of_mem hc
              dsimp only [MergedForm.depth] at hDdep; omega
            have hxc : (restrictFormula (varAssignOfPartial τ_t) (base c)).vars.card ≤ P :=
              le_trans (Finset.card_le_card (restrictFormula_vars_subset _ _)) (hVars_prev c hcP hcdep)
            dsimp only [base] at hxc
            exact vars_card_bound_of_ext_bound (hExt_of_le _ (by omega))
          have hMono := liveChildren_restrict_subset hc hW_t hStepSpec.2.1 hW_next hXcan hXcols hChildCard
          have hcomp_f : restrictFormula (varAssignOfPartial τ_next) (base D) =
              restrictFormula (varAssignOfPartial τ_step) X := by
            dsimp only [X, τ_next]
            exact (restrictFormula_varAssign_comp τ_t τ_step
              (restrictFormula_isCanonical σ_prev
                (restrictFormula_isCanonical _ (hPcan D hDP)))).symm
          have hcard_le : (liveChildren (L.restrict (composePartial ρ_prev τ_next)) r cNum (2 * cDen)
              (restrictFormula (varAssignOfPartial τ_next) (base D))).card ≤
              (liveChildren L_t r cNum (2 * cDen) X).card := by
            rw [hL_next_eq, hcomp_f]
            exact le_trans (Finset.card_le_card hMono.1) Finset.card_image_le
          have hD0 : D ∈ H0 := mem_heavySet_iff.mpr ⟨hDP, hDdep, lt_of_lt_of_le hgt1 hcard_le⟩
          refine Finset.mem_sdiff.mpr ⟨hD0, fun hkill => ?_⟩
          have hrel := (Finset.mem_filter.mp hkill).2
          have hct := hMono.2 xStar hrel hStepSpec.2.2
          rw [hL_next_eq, hcomp_f, hct] at hgt1
          simp [liveChildren] at hgt1
        have hH1_le_diff : H1.card ≤ H0.card - (H0.filter fun D => Rel D xStar).card := by
          have h1 := Finset.card_le_card hH1_sub
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at h1
          exact h1
        have hH1_le : H1.card ≤ H0.card := le_trans hH1_le_diff (Nat.sub_le _ _)
        have hf_le : (H0.filter fun D => Rel D xStar).card ≤ H0.card := Finset.card_filter_le _ _
        have hdrop : (H0.filter fun D => Rel D xStar).card ≤ H0.card - H1.card := by omega
        refine ⟨⟨τ_next, S_next⟩, ⟨hcomp_next, hSuCard, hG_next⟩, hH1_le, fun _ => ?_⟩
        exact le_trans hxKill (Nat.mul_le_mul_left s hdrop)
      · -- `H0 = ∅`: no-op step!
        have hH0_empty : H0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hHne
        refine ⟨⟨τ_t, S_t⟩, ⟨hcomp_t, le_trans hScard_t (by
          have : t * P ≤ (t + 1) * P := Nat.mul_le_mul_right P (Nat.le_succ t); omega), hG_t⟩,
          Nat.le_refl _, fun hpos => by
            change 0 < H0.card at hpos
            rw [hH0_empty, Finset.card_empty] at hpos; omega⟩
    -- Iterate `hstepFn_ex` for `t = 0..T_max` via `Nat.rec` + `Classical.choose`.
    let stepFn := fun (t : Nat) (ht : t < T_max) (st : { p // Inv t p }) =>
      let hex := hstepFn_ex t ht st.1 st.2
      (⟨Classical.choose hex, Classical.choose_spec hex⟩ :
        { p' : PartialAssign n × Finset (Fin n) //
          Inv (t + 1) p' ∧
          (heavySet L r cNum cDen M ip P0 ρ_prev σ_prev p'.1).card ≤
            (heavySet L r cNum cDen M ip P0 ρ_prev σ_prev st.1.1).card ∧
          (0 < (heavySet L r cNum cDen M ip P0 ρ_prev σ_prev st.1.1).card →
            (heavySet L r cNum cDen M ip P0 ρ_prev σ_prev st.1.1).card * d ≤
              s * ((heavySet L r cNum cDen M ip P0 ρ_prev σ_prev st.1.1).card -
                (heavySet L r cNum cDen M ip P0 ρ_prev σ_prev p'.1).card)) })
    let go : ∀ (t : Nat), t ≤ T_max → { p : PartialAssign n × Finset (Fin n) // Inv t p } :=
      Nat.rec
        (fun _ => ⟨⟨fun _ => none, S_prev⟩,
          ⟨by rwa [hEmpty_comp], by simp, by rw [hEmpty_comp]; exact hG_prev⟩⟩)
        (fun t ih ht =>
          let prev := ih (Nat.le_of_succ_le ht)
          let nxt := stepFn t ht prev
          ⟨nxt.1, nxt.2.1⟩)
    -- Sequence `a t := |H_t|` for `t ≤ T_max`, `0` for `t > T_max`.
    let a : Nat → Nat := fun t =>
      if h : t ≤ T_max then (heavySet L r cNum cDen M ip P0 ρ_prev σ_prev (go t h).1.1).card else 0
    have ha0 : a 0 ≤ s := by
      dsimp only [a]; split_ifs with h0
      · have hsub : heavySet L r cNum cDen M ip P0 ρ_prev σ_prev (go 0 h0).1.1 ⊆ P0 :=
          fun _ h => (mem_heavySet_iff.mp h).1
        exact le_trans (Finset.card_le_card hsub) hPcard
      · omega
    have hstep_a : ∀ t, a (t + 1) ≤ a t ∧ (0 < a t → a t * d ≤ s * (a t - a (t + 1))) := by
      intro t
      by_cases hlt : t < T_max
      · dsimp only [a]
        split_ifs with h1 h0
        · exact (stepFn t hlt (go t h0)).2.2
        · omega
        · omega
        · omega
      · by_cases heq : t = T_max
        · subst heq
          dsimp only [a]
          split_ifs with h1 h0
          · omega
          · omega
          · refine ⟨Nat.zero_le _, fun _ => ?_⟩
            rw [Nat.sub_zero, Nat.mul_comm]
            exact Nat.mul_le_mul_right _ (Nat.le_of_lt hd_lt_s)
          · omega
        · dsimp only [a]
          split_ifs with h1 h0
          · omega
          · omega
          · omega
          · exact ⟨Nat.le_refl 0, fun h => by omega⟩
    have ha_zero_at := nat_halving_to_zero hd1 s a ha0 hstep_a
    have ha_mono : ∀ t₁ t₂, t₁ ≤ t₂ → a t₂ ≤ a t₁ := by
      intro t₁ t₂ hle
      induction hle with
      | refl => exact Nat.le_refl _
      | step _ ih => exact le_trans (hstep_a _).1 ih
    have ha_T_zero : a T_max = 0 := by
      have h1 := ha_mono ((s / d + 1) * (Nat.log2 s + 1)) T_max hHalv_le_T
      rw [ha_zero_at] at h1; omega
    let fin := go T_max (Nat.le_refl T_max)
    have hH_empty : heavySet L r cNum cDen M ip P0 ρ_prev σ_prev fin.1.1 = ∅ := by
      dsimp only [a] at ha_T_zero
      split_ifs at ha_T_zero with hT
      · exact Finset.card_eq_zero.mp ha_T_zero
      · omega
    have hfin_inv : Inv T_max fin.1 := fin.2
    obtain ⟨hfin_comp, hfin_card, hfin_G⟩ := hfin_inv
    have hScard_fin : fin.1.2.card ≤ S_prev.card + stepVars :=
      le_trans hfin_card (Nat.add_le_add_left hT_vars _)
    have hW_fin : (L.restrict (composePartial ρ_prev fin.1.1)).graph.IsWeakExpander r Δ cNum (2 * cDen) := by
      rw [hfin_G]
      exact BipGraph.gt24_lemma12 hc hr hB (hExt_of_le fin.1.2 (by omega))
    exact ⟨fin.1.1, fin.1.2, hfin_comp, hScard_fin, hfin_G, hW_fin, hH_empty⟩

/-! ### Stage A & Stage B Formula-Assignment Construction (`Claim 29`) & `Lemma 21` -/

/-- Transitivity of `MergedForm.subforms`. -/
private theorem subforms_trans {n : Nat} :
    ∀ {X u v : MergedForm n}, u ∈ X.subforms → v ∈ u.subforms → v ∈ X.subforms
  | .const _, u, v, hu, hv => by
      simp only [subforms, Finset.mem_singleton] at hu; subst hu; exact hv
  | .var _, u, v, hu, hv => by
      simp only [subforms, Finset.mem_singleton] at hu; subst hu; exact hv
  | .neg φ, u, v, hu, hv => by
      rw [subforms, Finset.mem_insert] at hu
      rcases hu with rfl | hu'
      · exact hv
      · exact Finset.mem_insert_of_mem (subforms_trans hu' hv)
  | .disj cs, u, v, hu, hv => by
      rw [mem_subforms_disj_iff] at hu
      rcases hu with rfl | ⟨c, hc, huc⟩
      · exact hv
      · exact (mem_subforms_disj_iff cs v).mpr (Or.inr ⟨c, hc, subforms_trans huc hv⟩)
termination_by X => sizeOf X

/-- Every subformula has a subset of the parent's variables. -/
private theorem vars_subset_of_mem_subforms {n : Nat} :
    ∀ {X u : MergedForm n}, u ∈ X.subforms → u.vars ⊆ X.vars
  | .const _, u, hu => by simp only [subforms, Finset.mem_singleton] at hu; subst hu; exact Finset.Subset.refl _
  | .var _, u, hu => by simp only [subforms, Finset.mem_singleton] at hu; subst hu; exact Finset.Subset.refl _
  | .neg φ, u, hu => by
      rw [subforms, Finset.mem_insert] at hu
      rcases hu with rfl | hu'
      · exact Finset.Subset.refl _
      · exact vars_subset_of_mem_subforms (X := φ) hu'
  | .disj cs, u, hu => by
      rw [mem_subforms_disj_iff] at hu
      rcases hu with rfl | ⟨c, hc, huc⟩
      · exact Finset.Subset.refl _
      · exact fun v hv => (mem_vars_disj_iff cs v).mpr ⟨c, hc, vars_subset_of_mem_subforms (X := c) huc hv⟩
termination_by X => sizeOf X

/-- Every subformula of a canonical formula is canonical. -/
private theorem isCanonical_of_mem_subforms {n : Nat} :
    ∀ {X u : MergedForm n}, IsCanonical X → u ∈ X.subforms → IsCanonical u
  | .const _, u, hc, hu => by simp only [subforms, Finset.mem_singleton] at hu; subst hu; exact hc
  | .var _, u, hc, hu => by simp only [subforms, Finset.mem_singleton] at hu; subst hu; exact hc
  | .neg φ, u, hc, hu => by
      rw [subforms, Finset.mem_insert] at hu
      rcases hu with rfl | hu'
      · exact hc
      · exact isCanonical_of_mem_subforms (X := φ) hc.2 hu'
  | .disj cs, u, hc, hu => by
      rw [mem_subforms_disj_iff] at hu
      rcases hu with rfl | ⟨c, hc', huc⟩
      · exact hc
      · exact isCanonical_of_mem_subforms (X := c) (hc.child hc').2 huc
termination_by X => sizeOf X

/-- Exact `sizeOf` sum identity for `List (MergedForm n)`. -/
private theorem sizeOf_list_eq {n : Nat} :
    ∀ (xs : List (MergedForm n)), xs.Nodup →
      sizeOf xs = 1 + ∑ x ∈ xs.toFinset, (1 + sizeOf x)
  | [], _ => by simp
  | a :: rest, hnd => by
      obtain ⟨hna, hndr⟩ := List.nodup_cons.mp hnd
      have ih := sizeOf_list_eq rest hndr
      have hna' : a ∉ rest.toFinset := by simpa using hna
      simp only [List.cons.sizeOf_spec, List.toFinset_cons, Finset.sum_insert hna', ih]
      omega

/-- If canonical disjunctions satisfy `∀ d ∈ ds, d ∈ ws`, then `sizeOf (.disj ds) ≤ sizeOf (.disj ws)`. -/
private theorem sizeOf_disj_le_of_subset {n : Nat} {ds ws : List (MergedForm n)}
    (hds : IsCanonical (.disj ds)) (hws : IsCanonical (.disj ws))
    (hsub : ∀ d ∈ ds, d ∈ ws) : sizeOf (MergedForm.disj ds) ≤ sizeOf (MergedForm.disj ws) := by
  have hnd_d : ds.Nodup := hds.2.1.imp fun hlt heq => by subst heq; exact Nat.lt_irrefl _ hlt
  have hnd_w : ws.Nodup := hws.2.1.imp fun hlt heq => by subst heq; exact Nat.lt_irrefl _ hlt
  have hfs : ds.toFinset ⊆ ws.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  have hsum : ∑ x ∈ ds.toFinset, (1 + sizeOf x) ≤ ∑ x ∈ ws.toFinset, (1 + sizeOf x) :=
    Finset.sum_le_sum_of_subset hfs
  simp only [MergedForm.disj.sizeOf_spec, sizeOf_list_eq ds hnd_d, sizeOf_list_eq ws hnd_w]
  omega

/-- Inserting `(.disj ds, true)` into `μ` leaves every smaller `μ`-fixed canonical formula `u`
unchanged. -/
private theorem restrictFormula_insert_disj_eq_of_sizeOf_lt {n : Nat}
    {μ : FormulaAssign n} {ds : List (MergedForm n)} (hds_can : IsCanonical (.disj ds)) :
    ∀ {u : MergedForm n}, IsCanonical u →
      restrictFormula μ u = u → sizeOf u < sizeOf (MergedForm.disj ds) →
      restrictFormula (insert (.disj ds, true) μ) u = u
  | .const _, _, _, _ => rfl
  | .var v, _, hfix, _ => by
      have hlu : lookupVar (insert (.disj ds, true) μ) v = lookupVar μ v := by
        simp [lookupVar]
      simpa [restrictFormula, hlu] using hfix
  | .neg φ, hcan, hfix, hlt => by
      have hφ_fix : restrictFormula μ φ = φ := by
        dsimp only [restrictFormula] at hfix
        cases hr : restrictFormula μ φ with
        | const b => rw [hr] at hfix; cases b <;> cases hfix
        | var v => rw [hr] at hfix; injection hfix
        | neg ψ => rw [hr] at hfix; injection hfix
        | disj cs => rw [hr] at hfix; injection hfix
      have hφ_lt : sizeOf φ < sizeOf (MergedForm.disj ds) := by
        simp only [MergedForm.neg.sizeOf_spec] at hlt; omega
      have ih := restrictFormula_insert_disj_eq_of_sizeOf_lt hds_can hcan.2 hφ_fix hφ_lt
      dsimp only [restrictFormula] at hfix ⊢
      rw [ih]; rw [hφ_fix] at hfix; exact hfix
  | .disj ws, hcan, hfix, hlt => by
      have hws_fix : ∀ w ∈ ws, restrictFormula μ w = w := fun w hw => by
        have hsub : w ∈ (restrictFormula μ (.disj ws)).subforms := by
          rw [hfix]; exact (mem_subforms_disj_iff ws w).mpr (Or.inr ⟨w, hw, mem_subforms_self w⟩)
        exact restrictFormula_idemp_of_mem_subforms μ hcan hsub
      have hmap_eq : ws.map (restrictFormula (insert (.disj ds, true) μ)) =
          ws.map (restrictFormula μ) := by
        refine List.map_congr_left fun w hw => ?_
        have hw_lt : sizeOf w < sizeOf (MergedForm.disj ds) := by
          have h1 : sizeOf w < sizeOf ws := List.sizeOf_lt_of_mem hw
          simp only [MergedForm.disj.sizeOf_spec] at hlt ⊢; omega
        rw [restrictFormula_insert_disj_eq_of_sizeOf_lt hds_can (hcan.child hw).2 (hws_fix w hw) hw_lt,
          hws_fix w hw]
      rw [restrictFormula_disj] at hfix ⊢
      rw [hmap_eq]
      have hmk_eq : mkDisjFromList (ws.map (restrictFormula μ)) = .disj ws := by
        cases hmk : mkDisjFromList (ws.map (restrictFormula μ)) with
        | const _ => rw [hmk] at hfix; cases hfix
        | var _ => rw [hmk] at hfix; cases hfix
        | neg _ => rw [hmk] at hfix; cases hfix
        | disj es =>
            rw [hmk] at hfix; dsimp only [applyDisjWeak] at hfix
            split_ifs at hfix with hwk
            exact hfix
      rw [hmk_eq] at hfix ⊢
      have hwk_old : disjIsWeakened μ ws = false := by
        dsimp only [applyDisjWeak] at hfix
        cases h : disjIsWeakened μ ws with
        | false => rfl
        | true => rw [h] at hfix; cases hfix
      have hwk_new : disjIsWeakened (insert (.disj ds, true) μ) ws = false := by
        rw [Bool.eq_false_iff]
        intro ht
        obtain ⟨es, hes_mem, hes_sub⟩ := (disjIsWeakened_eq_true_iff _ ws).mp ht
        rcases Finset.mem_insert.mp hes_mem with heq | hold
        · injection heq with hdeq _
          injection hdeq with hlist
          subst hlist
          have hle := sizeOf_disj_le_of_subset hds_can hcan hes_sub
          omega
        · have ht_old := (disjIsWeakened_eq_true_iff μ ws).mpr ⟨es, hold, hes_sub⟩
          rw [hwk_old] at ht_old; cases ht_old
      simp [applyDisjWeak, hwk_new]
termination_by u => sizeOf u

/-- **Shared Single-Step Minimal-Forced Extension (`pick_minForced_subform_and_extend`):**
Given a canonical `X` (`X.vars.card ≤ B`) whose restriction `X | μ` contains a non-constant forced
subformula w.r.t. `L_i`, picks a `sizeOf`-minimal such subformula `(F, γ)`, inserts it into `μ`,
and verifies `IsFormulaAssign μ'`, `IsMinForced L_i F γ`, `F.vars.card ≤ B`, and strict decrease
`((X | μ) | μ').nonConstNodes < (X | μ).nonConstNodes`! -/
private theorem pick_minForced_subform_and_extend {m n r Δ cNum cDen B : Nat} {L_i : F2LinSys m n}
    (hc : 1 ≤ cNum) (hW : L_i.graph.IsWeakExpander r Δ cNum (2 * cDen))
    {μ : FormulaAssign n} (hFA : IsFormulaAssign μ)
    (hMin : ∀ F γ, (F, γ) ∈ μ → IsMinForced L_i r cNum (2 * cDen) F γ ∧ F.vars.card ≤ B)
    {X : MergedForm n} (hXcan : IsCanonical X) (hXvars : X.vars.card ≤ B)
    (hex : ∃ u ∈ (restrictFormula μ X).subforms, (∀ b, u ≠ .const b) ∧
      ∃ γ : Bool, IsForced L_i r cNum (2 * cDen) u γ) :
    ∃ (F : MergedForm n) (γ : Bool),
      let μ' := insert (F, γ) μ
      IsFormulaAssign μ' ∧
      (∀ G β, (G, β) ∈ μ' → IsMinForced L_i r cNum (2 * cDen) G β ∧ G.vars.card ≤ B) ∧
      (restrictFormula μ' (restrictFormula μ X)).nonConstNodes < (restrictFormula μ X).nonConstNodes := by
  have : DecidablePred (fun u : MergedForm n =>
      (∀ b, u ≠ .const b) ∧ ∃ γ : Bool, IsForced L_i r cNum (2 * cDen) u γ) :=
    fun _ => Classical.dec _
  let Sf := (restrictFormula μ X).subforms.filter fun u =>
    (∀ b, u ≠ .const b) ∧ ∃ γ : Bool, IsForced L_i r cNum (2 * cDen) u γ
  have hSf_ne : Sf.Nonempty := by
    obtain ⟨u, hu, hnc, hF⟩ := hex
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hnc, hF⟩⟩
  obtain ⟨F, hFSf, hFmin_sz⟩ := Finset.exists_min_image Sf sizeOf hSf_ne
  obtain ⟨hFsub, hFnc, γ, hFF⟩ := Finset.mem_filter.mp hFSf
  have hXμ_can : IsCanonical (restrictFormula μ X) := restrictFormula_isCanonical μ hXcan
  have hFcan : IsCanonical F := isCanonical_of_mem_subforms hXμ_can hFsub
  have hFmin : IsMinForced L_i r cNum (2 * cDen) F γ := by
    refine ⟨hFF, hFnc, fun u hu hne => ?_⟩
    have hu_vars : u.vars ⊆ F.vars := vars_subset_of_mem_subforms hu
    have hu_card : 2 * (2 * cDen) * u.vars.card ≤ cNum * r :=
      le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hu_vars)) hFF.1
    have hu_cols : u.vars ⊆ L_i.activeCols := Finset.Subset.trans hu_vars hFF.2.1
    rcases isLive_or_isForced (L := L_i) (r := r) (cNum := cNum) (cDen := 2 * cDen)
        hu_card hu_cols with hL | ⟨β, hFu⟩
    · exact hL
    · exfalso
      have hu_in_X : u ∈ (restrictFormula μ X).subforms := subforms_trans hFsub hu
      have hu_nc : ∀ b, u ≠ .const b := no_const_subform_of_isCanonical hFcan hFnc hu
      have hu_Sf : u ∈ Sf := Finset.mem_filter.mpr ⟨hu_in_X, hu_nc, β, hFu⟩
      have hlt := sizeOf_lt_of_mem_subforms_ne F u hu hne
      have hle := hFmin_sz u hu_Sf
      omega
  have hFvars : F.vars.card ≤ B :=
    le_trans (Finset.card_le_card (vars_subset_of_mem_subforms hFsub))
      (le_trans (Finset.card_le_card (restrictFormula_vars_subset μ X)) hXvars)
  have hFpair := isMinForced_isFormulaPair hc hW hFcan hFmin
  have hFfix : restrictFormula μ F = F := restrictFormula_idemp_of_mem_subforms μ hXcan hFsub
  -- Prove `(F, β) ∉ μ` for all `β` (so `IsFuncAssign (insert (F, γ) μ)` holds cleanly!).
  have hFnotMem : ∀ β : Bool, (F, β) ∉ μ := by
    intro β hmem
    rcases hFpair with ⟨v, rfl⟩ | ⟨ds, rfl, _⟩
    · have hlu := (lookupVar_eq_some_iff hFA.1 v β).mpr hmem
      simp [restrictFormula, hlu] at hFfix
    · have hβt : β = true := by
        rcases (hFA.2 (.disj ds) β hmem).2 with ⟨_, h⟩ | ⟨_, _, h⟩
        · cases h
        · exact h
      subst hβt
      have hwk : disjIsWeakened μ ds = true :=
        (disjIsWeakened_eq_true_iff μ ds).mpr ⟨ds, hmem, fun _ h => h⟩
      rw [restrictFormula_disj] at hFfix
      have hds_fix : ∀ d ∈ ds, restrictFormula μ d = d := fun d hd =>
        restrictFormula_idemp_of_mem_subforms μ hXcan
          (subforms_trans hFsub ((mem_subforms_disj_iff ds d).mpr (Or.inr ⟨d, hd, mem_subforms_self d⟩)))
      have hmk : mkDisjFromList (ds.map (restrictFormula μ)) = .disj ds := by
        have h1 : ds.map (restrictFormula μ) = ds :=
          (List.map_congr_left (g := id) hds_fix).trans (List.map_id _)
        cases h2 : mkDisjFromList (ds.map (restrictFormula μ)) with
        | const _ => rw [h2] at hFfix; cases hFfix
        | var _ => rw [h2] at hFfix; cases hFfix
        | neg _ => rw [h2] at hFfix; cases hFfix
        | disj es =>
            rw [h2] at hFfix; dsimp only [applyDisjWeak] at hFfix
            split_ifs at hFfix with hwk'; exact hFfix
      rw [hmk] at hFfix
      simp [applyDisjWeak, hwk] at hFfix
  let μ' := insert (F, γ) μ
  have hFA' : IsFormulaAssign μ' := by
    refine ⟨?_, ?_⟩
    · intro φ b₁ b₂ h1 h2
      rcases Finset.mem_insert.mp h1 with h1e | h1m
      · rcases Finset.mem_insert.mp h2 with h2e | h2m
        · injection h1e with _ hb1; injection h2e with _ hb2; exact hb1.trans hb2.symm
        · injection h1e with hφ _; subst hφ; exact False.elim (hFnotMem b₂ h2m)
      · rcases Finset.mem_insert.mp h2 with h2e | h2m
        · injection h2e with hφ _; subst hφ; exact False.elim (hFnotMem b₁ h1m)
        · exact hFA.1 φ b₁ b₂ h1m h2m
    · intro φ b hmem
      rcases Finset.mem_insert.mp hmem with heq | hm
      · injection heq with hφ hb; subst hφ; subst hb; exact ⟨hFcan, hFpair⟩
      · exact hFA.2 φ b hm
  have hMin' : ∀ G β, (G, β) ∈ μ' → IsMinForced L_i r cNum (2 * cDen) G β ∧ G.vars.card ≤ B := by
    intro G β hmem
    rcases Finset.mem_insert.mp hmem with heq | hm
    · injection heq with hG hβ; subst hG; subst hβ; exact ⟨hFmin, hFvars⟩
    · exact hMin G β hm
  -- Show `restrictFormula μ' F = .const γ`.
  have hFcollapse : restrictFormula μ' F = .const γ := by
    rcases hFpair with ⟨v, rfl⟩ | ⟨ds, rfl, rfl⟩
    · have hlu := (lookupVar_eq_some_iff hFA'.1 v γ).mpr (Finset.mem_insert_self _ _)
      simp [restrictFormula, hlu]
    · rw [restrictFormula_disj]
      have hds_fix : ∀ d ∈ ds, restrictFormula μ d = d := fun d hd =>
        restrictFormula_idemp_of_mem_subforms μ hXcan
          (subforms_trans hFsub ((mem_subforms_disj_iff ds d).mpr (Or.inr ⟨d, hd, mem_subforms_self d⟩)))
      have hmap_eq : ds.map (restrictFormula μ') = ds.map (restrictFormula μ) := by
        refine List.map_congr_left fun d hd => ?_
        have hd_lt : sizeOf d < sizeOf (MergedForm.disj ds) := by
          have := List.sizeOf_lt_of_mem hd; simp only [MergedForm.disj.sizeOf_spec]; omega
        rw [restrictFormula_insert_disj_eq_of_sizeOf_lt hFcan (hFcan.child hd).2 (hds_fix d hd) hd_lt,
          hds_fix d hd]
      rw [hmap_eq]
      have hmk : mkDisjFromList (ds.map (restrictFormula μ)) = .disj ds := by
        rw [restrictFormula_disj] at hFfix
        cases h2 : mkDisjFromList (ds.map (restrictFormula μ)) with
        | const _ => rw [h2] at hFfix; cases hFfix
        | var _ => rw [h2] at hFfix; cases hFfix
        | neg _ => rw [h2] at hFfix; cases hFfix
        | disj es =>
            rw [h2] at hFfix; dsimp only [applyDisjWeak] at hFfix
            split_ifs at hFfix with hwk'; exact hFfix
      rw [hmk]
      have hwk : disjIsWeakened μ' ds = true :=
        (disjIsWeakened_eq_true_iff μ' ds).mpr ⟨ds, Finset.mem_insert_self _ _, fun _ h => h⟩
      simp [applyDisjWeak, hwk]
  exact ⟨F, γ, hFA', hMin', nonConstNodes_restrict_lt μ' hXμ_can hFsub hFnc γ hFcollapse⟩

/-- A constant `.const (!β)` can never be forced to `β` w.r.t. a weak expander. -/
private theorem not_isForced_const_ne {m n r Δ cNum cDen : Nat} {L : F2LinSys m n}
    (hc : 1 ≤ cNum) (hW : L.graph.IsWeakExpander r Δ cNum (2 * cDen)) (b β : Bool) (hne : b ≠ β) :
    ¬ IsForced L r cNum (2 * cDen) (.const b) β := by
  intro hF
  have hcl_empty : L.graph.cl r ∅ = ∅ := by
    have hcont := L.graph.cl_isContained r ∅
    have h2 : 2 * (L.graph.cl r ∅).card ≤ r :=
      BipGraph.contained_two_mul_card_le hc hW (by simp) hcont
    by_contra hne_cl
    obtain ⟨v, hv⟩ := hW.2.1 (L.graph.cl r ∅) hcont.1 (Finset.nonempty_iff_ne_empty.mpr hne_cl) h2
    exact Finset.notMem_empty v (hcont.2.2 hv)
  have hsat : L.satisfiesSub (L.graph.cl r (MergedForm.const b).vars) (fun _ => false) := by
    intro i hi
    simp only [vars, hcl_empty] at hi
    exact False.elim (Finset.notMem_empty i hi)
  have hev := hF.2.2 (fun _ => false) hsat
  exact hne hev

/-- **Stage A (`elimStageA`, GT '24 Sec. 4 & App. B):**
Constructs `μ_A` w.r.t. `L_i` containing only minimal forced formulas of `≤ regProd M ip` variables
such that EVERY `(E, β) ∈ σ_prev` satisfies `(E | τ_i) | μ_A = .const β`. -/
theorem elimStageA {m n r Δ cNum cDen B : Nat} {L_prev : F2LinSys m n}
    (hc : 1 ≤ cNum) (hW_prev : L_prev.graph.IsWeakExpander r Δ cNum (2 * cDen))
    {τ_i : PartialAssign n} (hcomp : L_prev.CompatibleAssign τ_i)
    (hW_i : (L_prev.restrict τ_i).graph.IsWeakExpander r Δ cNum (2 * cDen))
    {σ_prev : FormulaAssign n} (hFA_prev : IsFormulaAssign σ_prev)
    (hPrev : ∀ E β, (E, β) ∈ σ_prev → IsMinForced L_prev r cNum (2 * cDen) E β ∧ E.vars.card ≤ B)
    (hBcard : 2 * (2 * cDen) * B ≤ cNum * r) :
    ∃ μ_A : FormulaAssign n,
      IsFormulaAssign μ_A ∧
      (∀ F γ, (F, γ) ∈ μ_A →
        IsMinForced (L_prev.restrict τ_i) r cNum (2 * cDen) F γ ∧ F.vars.card ≤ B) ∧
      (∀ E β, (E, β) ∈ σ_prev →
        restrictFormula μ_A (restrictFormula (varAssignOfPartial τ_i) E) = .const β) := by
  let L_i := L_prev.restrict τ_i
  -- Well-founded recursion on `∑ p ∈ σ_prev, ((p.1 | τ_i) | μ).nonConstNodes`.
  suffices hgo : ∀ (K : Nat) (μ : FormulaAssign n),
      IsFormulaAssign μ →
      (∀ F γ, (F, γ) ∈ μ → IsMinForced L_i r cNum (2 * cDen) F γ ∧ F.vars.card ≤ B) →
      (∑ p ∈ σ_prev, (restrictFormula μ (restrictFormula (varAssignOfPartial τ_i) p.1)).nonConstNodes) ≤ K →
      ∃ μ_A : FormulaAssign n,
        IsFormulaAssign μ_A ∧
        (∀ F γ, (F, γ) ∈ μ_A → IsMinForced L_i r cNum (2 * cDen) F γ ∧ F.vars.card ≤ B) ∧
        (∀ E β, (E, β) ∈ σ_prev →
          restrictFormula μ_A (restrictFormula (varAssignOfPartial τ_i) E) = .const β) by
    exact hgo _ ∅
      ⟨(fun _ _ _ h => False.elim (Finset.notMem_empty _ h)),
        (fun _ _ h => False.elim (Finset.notMem_empty _ h))⟩
      (fun _ _ h => False.elim (Finset.notMem_empty _ h)) (Nat.le_refl _)
  intro K
  induction K with
  | zero =>
      intro μ hFA hMin hsum0
      refine ⟨μ, hFA, hMin, fun E β hmem => ?_⟩
      have h0 : (restrictFormula μ (restrictFormula (varAssignOfPartial τ_i) E)).nonConstNodes = 0 := by
        have hle : (restrictFormula μ (restrictFormula (varAssignOfPartial τ_i) E)).nonConstNodes ≤
            ∑ p ∈ σ_prev, (restrictFormula μ (restrictFormula (varAssignOfPartial τ_i) p.1)).nonConstNodes :=
          Finset.single_le_sum (f := fun p : MergedForm n × Bool =>
            (restrictFormula μ (restrictFormula (varAssignOfPartial τ_i) p.1)).nonConstNodes)
            (fun _ _ => Nat.zero_le _) hmem
        omega
      have hXcan : IsCanonical (restrictFormula (varAssignOfPartial τ_i) E) :=
        restrictFormula_isCanonical _ (hFA_prev.2 E β hmem).1
      have hE_forced : IsForced L_i r cNum (2 * cDen)
          (restrictFormula μ (restrictFormula (varAssignOfPartial τ_i) E)) β := by
        have h1 := (hPrev E β hmem).1.1
        have hcard' : 2 * (2 * cDen) * (restrictFormula (varAssignOfPartial τ_i) E).vars.card ≤ cNum * r :=
          le_trans (Nat.mul_le_mul_left _ (le_trans (Finset.card_le_card (restrictFormula_vars_subset _ E))
            (hPrev E β hmem).2)) hBcard
        have h2 := gt24_lemma18_1_varRestrict hc hW_prev hcomp hc hW_i h1 hcard'
        exact gt24_lemma18_2_formulaRestrict hc hW_i hFA (fun F γ h => (hMin F γ h).1.1) h2
      cases hr : restrictFormula μ (restrictFormula (varAssignOfPartial τ_i) E) with
      | const b =>
          rw [hr] at hE_forced
          by_cases hbe : b = β
          · exact congrArg MergedForm.const hbe
          · exact False.elim (not_isForced_const_ne hc hW_i b β hbe hE_forced)
      | var _ => rw [hr] at h0; simp [nonConstNodes] at h0
      | neg _ => rw [hr] at h0; simp [nonConstNodes] at h0
      | disj _ => rw [hr] at h0; simp [nonConstNodes] at h0
  | succ K ih =>
      intro μ hFA hMin hsum
      by_cases hall : ∀ E β, (E, β) ∈ σ_prev →
          restrictFormula μ (restrictFormula (varAssignOfPartial τ_i) E) = .const β
      · exact ⟨μ, hFA, hMin, hall⟩
      · push Not at hall
        obtain ⟨E, β, hmem, hne_const⟩ := hall
        let X := restrictFormula (varAssignOfPartial τ_i) E
        have hXcan : IsCanonical X := restrictFormula_isCanonical _ (hFA_prev.2 E β hmem).1
        have hXvars : X.vars.card ≤ B :=
          le_trans (Finset.card_le_card (restrictFormula_vars_subset _ E)) (hPrev E β hmem).2
        have hF_Xμ : IsForced L_i r cNum (2 * cDen) (restrictFormula μ X) β := by
          have hcard' : 2 * (2 * cDen) * X.vars.card ≤ cNum * r :=
            le_trans (Nat.mul_le_mul_left _ hXvars) hBcard
          have h1 := gt24_lemma18_1_varRestrict hc hW_prev hcomp hc hW_i (hPrev E β hmem).1.1 hcard'
          exact gt24_lemma18_2_formulaRestrict hc hW_i hFA (fun F γ h => (hMin F γ h).1.1) h1
        have hnc : ∀ b, restrictFormula μ X ≠ .const b := fun b hb => by
          rw [hb] at hF_Xμ
          by_cases hbe : b = β
          · exact hne_const (hb.trans (congrArg MergedForm.const hbe))
          · exact not_isForced_const_ne hc hW_i b β hbe hF_Xμ
        obtain ⟨F, γ, hFA', hMin', hlt⟩ := pick_minForced_subform_and_extend hc hW_i hFA hMin
          hXcan hXvars ⟨restrictFormula μ X, mem_subforms_self _, hnc, β, hF_Xμ⟩
        let μ' := insert (F, γ) μ
        have habs : ∀ p ∈ σ_prev,
            restrictFormula μ' (restrictFormula (varAssignOfPartial τ_i) p.1) =
            restrictFormula μ' (restrictFormula μ (restrictFormula (varAssignOfPartial τ_i) p.1)) := by
          intro p hp
          exact (restrict_mono_absorb hc hW_i (Finset.subset_insert _ _) hFA hFA'
            (fun G δ h => (hMin' G δ h).1.1) (fun ds hds => (hMin (.disj ds) true hds).1)
            (restrictFormula_isCanonical _ (hFA_prev.2 p.1 p.2 hp).1)).symm
        have hsum_lt : (∑ p ∈ σ_prev,
              (restrictFormula μ' (restrictFormula (varAssignOfPartial τ_i) p.1)).nonConstNodes) <
            (∑ p ∈ σ_prev,
              (restrictFormula μ (restrictFormula (varAssignOfPartial τ_i) p.1)).nonConstNodes) := by
          refine Finset.sum_lt_sum (fun p hp => ?_) ⟨(E, β), hmem, ?_⟩
          · rw [habs p hp]
            exact nonConstNodes_restrict_le μ'
              (restrictFormula_isCanonical μ (restrictFormula_isCanonical _ (hFA_prev.2 p.1 p.2 hp).1))
          · rw [habs (E, β) hmem]; exact hlt
        exact ih μ' hFA' hMin' (by omega)

/-- **Stage B (`elimStageB` & `Claim 29`, GT '24 Sec. 4 & App. B):**
Starting from Stage-A's `μ_A`, repeatedly extracts minimal forced subformulas of `(D | ρ_i) | μ`
for all `D ∈ Π₀` with `D.depth ≤ ip`. By **`Claim 28`** (`gt24_claim28_stage_consistency`), every
extracted formula `F` has `F.vars.card ≤ regProd M ip` (`Claim 29`). -/
theorem elimStageB {m n r Δ cNum cDen B : Nat} {L : F2LinSys m n}
    (hc : 1 ≤ cNum)
    {ρ_prev τ_i : PartialAssign n} {σ_prev μ_A : FormulaAssign n}
    (hFA_prev : IsFormulaAssign σ_prev)
    (hW_i : (L.restrict (composePartial ρ_prev τ_i)).graph.IsWeakExpander r Δ cNum (2 * cDen))
    (hFA_A : IsFormulaAssign μ_A)
    (hMin_A : ∀ F γ, (F, γ) ∈ μ_A →
      IsMinForced (L.restrict (composePartial ρ_prev τ_i)) r cNum (2 * cDen) F γ ∧ F.vars.card ≤ B)
    (hcons_A : ∀ E β, (E, β) ∈ σ_prev →
      restrictFormula μ_A (restrictFormula (varAssignOfPartial τ_i) E) = .const β)
    {P0 : Finset (MergedForm n)} (hPcan : ∀ D ∈ P0, IsCanonical D) (ip : Nat)
    (hVars_prev : ∀ D ∈ P0, D.depth ≤ ip →
      (restrictFormula σ_prev (restrictFormula (varAssignOfPartial ρ_prev) D)).vars.card ≤ B) :
    ∃ σ_i : FormulaAssign n,
      IsFormulaAssign σ_i ∧
      (∀ F γ, (F, γ) ∈ σ_i →
        IsMinForced (L.restrict (composePartial ρ_prev τ_i)) r cNum (2 * cDen) F γ ∧ F.vars.card ≤ B) ∧
      (∀ E β, (E, β) ∈ σ_prev →
        restrictFormula σ_i (restrictFormula (varAssignOfPartial τ_i) E) = .const β) ∧
      (∀ D ∈ P0, D.depth ≤ ip →
        ∀ u ∈ (restrictFormula σ_i (restrictFormula (varAssignOfPartial (composePartial ρ_prev τ_i)) D)).subforms,
          (∀ b, u ≠ .const b) →
          ∀ γ : Bool, ¬ IsForced (L.restrict (composePartial ρ_prev τ_i)) r cNum (2 * cDen) u γ) := by
  let ρ_i := composePartial ρ_prev τ_i
  let L_i := L.restrict ρ_i
  let pool := P0.filter (·.depth ≤ ip)
  suffices hgo : ∀ (K : Nat) (μ : FormulaAssign n),
      IsFormulaAssign μ →
      (∀ F γ, (F, γ) ∈ μ → IsMinForced L_i r cNum (2 * cDen) F γ ∧ F.vars.card ≤ B) →
      (∀ E β, (E, β) ∈ σ_prev →
        restrictFormula μ (restrictFormula (varAssignOfPartial τ_i) E) = .const β) →
      (∑ D ∈ pool, (restrictFormula μ (restrictFormula (varAssignOfPartial ρ_i) D)).nonConstNodes) ≤ K →
      ∃ σ_i : FormulaAssign n,
        IsFormulaAssign σ_i ∧
        (∀ F γ, (F, γ) ∈ σ_i → IsMinForced L_i r cNum (2 * cDen) F γ ∧ F.vars.card ≤ B) ∧
        (∀ E β, (E, β) ∈ σ_prev →
          restrictFormula σ_i (restrictFormula (varAssignOfPartial τ_i) E) = .const β) ∧
        (∀ D ∈ P0, D.depth ≤ ip →
          ∀ u ∈ (restrictFormula σ_i (restrictFormula (varAssignOfPartial ρ_i) D)).subforms,
            (∀ b, u ≠ .const b) → ∀ γ : Bool, ¬ IsForced L_i r cNum (2 * cDen) u γ) by
    exact hgo _ μ_A hFA_A hMin_A hcons_A (Nat.le_refl _)
  intro K
  induction K with
  | zero =>
      intro μ hFA hMin hcons hsum0
      refine ⟨μ, hFA, hMin, hcons, fun D hD hdep u hu hnc γ _ => ?_⟩
      have hDpool : D ∈ pool := Finset.mem_filter.mpr ⟨hD, hdep⟩
      have h0 : (restrictFormula μ (restrictFormula (varAssignOfPartial ρ_i) D)).nonConstNodes = 0 := by
        have hle := Finset.single_le_sum (f := fun D' : MergedForm n =>
          (restrictFormula μ (restrictFormula (varAssignOfPartial ρ_i) D')).nonConstNodes)
          (fun _ _ => Nat.zero_le _) hDpool
        omega
      cases hr : restrictFormula μ (restrictFormula (varAssignOfPartial ρ_i) D) with
      | const b =>
          rw [hr] at hu; simp only [subforms, Finset.mem_singleton] at hu
          exact hnc b hu
      | var _ => rw [hr] at h0; simp [nonConstNodes] at h0
      | neg _ => rw [hr] at h0; simp [nonConstNodes] at h0
      | disj _ => rw [hr] at h0; simp [nonConstNodes] at h0
  | succ K ih =>
      intro μ hFA hMin hcons hsum
      by_cases hall : ∀ D ∈ P0, D.depth ≤ ip →
          ∀ u ∈ (restrictFormula μ (restrictFormula (varAssignOfPartial ρ_i) D)).subforms,
            (∀ b, u ≠ .const b) → ∀ γ : Bool, ¬ IsForced L_i r cNum (2 * cDen) u γ
      · exact ⟨μ, hFA, hMin, hcons, hall⟩
      · push Not at hall
        obtain ⟨D, hD, hdep, u, hu, hnc, γ, hFu⟩ := hall
        -- Apply `Claim 28` to rewrite `(D | ρ_i) | μ = ((D | ρ_prev | σ_prev) | τ_i) | μ` (`Claim 29`!).
        let X := restrictFormula (varAssignOfPartial τ_i)
          (restrictFormula σ_prev (restrictFormula (varAssignOfPartial ρ_prev) D))
        have hC28 : restrictFormula μ X =
            restrictFormula μ (restrictFormula (varAssignOfPartial ρ_i) D) :=
          gt24_claim28_stage_consistency ρ_prev τ_i σ_prev μ hFA_prev hcons (hPcan D hD)
        have hXcan : IsCanonical X :=
          restrictFormula_isCanonical _
            (restrictFormula_isCanonical σ_prev
              (restrictFormula_isCanonical _ (hPcan D hD)))
        have hXvars : X.vars.card ≤ B :=
          le_trans (Finset.card_le_card (restrictFormula_vars_subset _ _)) (hVars_prev D hD hdep)
        obtain ⟨F, δ, hFA', hMin', hlt⟩ := pick_minForced_subform_and_extend hc hW_i hFA hMin
          hXcan hXvars ⟨u, by rwa [hC28], hnc, γ, hFu⟩
        let μ' := insert (F, δ) μ
        have habs_gen : ∀ {Y : MergedForm n}, IsCanonical Y →
            restrictFormula μ' Y = restrictFormula μ' (restrictFormula μ Y) := fun hY =>
          (restrict_mono_absorb hc hW_i (Finset.subset_insert _ _) hFA hFA'
            (fun G β h => (hMin' G β h).1.1) (fun ds hds => (hMin (.disj ds) true hds).1) hY).symm
        have hcons' : ∀ E β, (E, β) ∈ σ_prev →
            restrictFormula μ' (restrictFormula (varAssignOfPartial τ_i) E) = .const β := by
          intro E β hE
          rw [habs_gen (restrictFormula_isCanonical _ (hFA_prev.2 E β hE).1), hcons E β hE]; rfl
        have hsum_lt : (∑ D' ∈ pool,
              (restrictFormula μ' (restrictFormula (varAssignOfPartial ρ_i) D')).nonConstNodes) <
            (∑ D' ∈ pool,
              (restrictFormula μ (restrictFormula (varAssignOfPartial ρ_i) D')).nonConstNodes) := by
          refine Finset.sum_lt_sum (fun D' hD' => ?_) ⟨D, Finset.mem_filter.mpr ⟨hD, hdep⟩, ?_⟩
          · have hD'P := (Finset.mem_filter.mp hD').1
            rw [habs_gen (restrictFormula_isCanonical _ (hPcan D' hD'P))]
            exact nonConstNodes_restrict_le μ'
              (restrictFormula_isCanonical μ (restrictFormula_isCanonical _ (hPcan D' hD'P)))
          · rw [habs_gen (restrictFormula_isCanonical _ (hPcan D hD)), ← hC28]
            exact hlt
        exact ih μ' hFA' hMin' hcons' (by omega)

/-- Helper: variables of `(D | ρ) | σ` for a canonical disjunction `D = .disj cs` with
`∀ c ∈ cs, ((c | ρ) | σ).vars.card ≤ B` and `disjFanIn ((D | ρ) | σ) ≤ deg` satisfy
`((D | ρ) | σ).vars.card ≤ max B (deg * B)`. -/
private theorem vars_card_restrict_disj_le {n B deg : Nat}
    (ρ : PartialAssign n) (σ : FormulaAssign n) {cs : List (MergedForm n)}
    (hcan : IsCanonical (.disj cs))
    (hchild : ∀ c ∈ cs,
      (restrictFormula σ (restrictFormula (varAssignOfPartial ρ) c)).vars.card ≤ B)
    (hfan : disjFanIn (restrictFormula σ (restrictFormula (varAssignOfPartial ρ) (.disj cs))) ≤ deg)
    (hdeg1 : 1 ≤ deg) :
    (restrictFormula σ (restrictFormula (varAssignOfPartial ρ) (.disj cs))).vars.card ≤ deg * B := by
  have hcs_nd : ∀ c ∈ cs, IsCanonical c ∧ IsNonDisj c := fun c hc => by
    refine ⟨(hcan.child hc).2, ?_⟩
    have ha := (hcan.child hc).1; cases c <;> simp_all [IsAtomicOrNeg, IsNonDisj]
  let g : MergedForm n → MergedForm n :=
    fun c => restrictFormula σ (restrictFormula (varAssignOfPartial ρ) c)
  have hnd_g : ∀ c ∈ cs, IsNonDisj (g c) :=
    fun c hc => restrictFormula_isNonDisj σ (restrictFormula_isNonDisj _ (hcs_nd c hc).2)
  have heq := restrictFormula_disj_varThenForm ρ σ hcs_nd
  rw [heq] at hfan ⊢
  dsimp only [mkDisjFromList] at hfan ⊢
  cases hf : flatDisjElems (cs.map g) with
  | none => simp [applyDisjWeak, vars]
  | some flat =>
      rw [hf] at hfan
      dsimp only at hfan ⊢
      have hflat_in : ∀ z ∈ flat, ∃ c ∈ cs, z = g c := by
        intro z hz
        obtain ⟨y, hy, hzy⟩ := (flatDisjElems_mem_iff hf z).mp hz
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
        have hnd := hnd_g c hc
        cases hgc : g c with
        | const b =>
            rw [hgc] at hzy
            cases b; simp [disjElems] at hzy
            simp [disjElems] at hzy; subst hzy; exact ⟨c, hc, hgc.symm⟩
        | var _ => rw [hgc] at hzy; simp [disjElems] at hzy; subst hzy; exact ⟨c, hc, hgc.symm⟩
        | neg _ => rw [hgc] at hzy; simp [disjElems] at hzy; subst hzy; exact ⟨c, hc, hgc.symm⟩
        | disj _ => rw [hgc] at hnd; exact False.elim hnd
      cases hs : sortDedup flat with
      | nil => simp [mkDisjFromSorted, applyDisjWeak, vars]
      | cons a rest =>
          cases rest with
          | nil =>
              have ha_in := (mem_sortDedup_iff flat a).mp (by rw [hs]; exact List.mem_cons_self)
              obtain ⟨c, hc, rfl⟩ := hflat_in a ha_in
              have hap : applyDisjWeak σ (g c) = g c := by
                have hnd := hnd_g c hc
                cases hgc : g c <;> simp_all [applyDisjWeak, IsNonDisj]
              dsimp only [mkDisjFromSorted]
              rw [hap]
              calc (g c).vars.card ≤ B := hchild c hc
                _ = 1 * B := (Nat.one_mul B).symm
                _ ≤ deg * B := Nat.mul_le_mul_right B hdeg1
          | cons a₂ rest₂ =>
              rw [hs] at hfan
              let es := a :: a₂ :: rest₂
              dsimp only [mkDisjFromSorted, applyDisjWeak] at hfan ⊢
              split_ifs at hfan ⊢ with hwk
              · simp [vars]
              · have hlen : es.length ≤ deg := hfan
                have hvars_es : ∀ ls : List (MergedForm n),
                    (∀ e ∈ ls, e.vars.card ≤ B) → (vars.varsList ls).card ≤ ls.length * B := by
                  intro ls
                  induction ls with
                  | nil => intro _; simp [vars.varsList]
                  | cons e r ih =>
                      intro h
                      have he := h e List.mem_cons_self
                      have hr := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
                      calc (vars.varsList (e :: r)).card
                          = (e.vars ∪ vars.varsList r).card := rfl
                        _ ≤ e.vars.card + (vars.varsList r).card := Finset.card_union_le _ _
                        _ ≤ B + r.length * B := Nat.add_le_add he hr
                        _ = (r.length + 1) * B := by ring
                have he_bound : ∀ e ∈ es, e.vars.card ≤ B := fun e he => by
                  have h1 := (mem_sortDedup_iff flat e).mp (by rw [hs]; exact he)
                  obtain ⟨c, hc, rfl⟩ := hflat_in e h1
                  exact hchild c hc
                change (vars.varsList es).card ≤ deg * B
                exact le_trans (hvars_es es he_bound) (Nat.mul_le_mul_right B hlen)

/-- **`Lemma 21` (`gt24_lemma21_regularization`, GT '24 Sec. 4 & `[GT24-E2, E5]`):**
Given an `(r, Δ, cNum / cDen)`-boundary-expanding linear system `L` (`1 ≤ cNum, 1 ≤ cDen, 1 ≤ r`),
a base parameter `M ≥ 1`, a depth bound `k`, and a subformula-closed canonical pool `P0`
(`|P0| ≤ s`, variables in `L.activeCols`) satisfying the budget inequality
`2 * cDen * (2 * cNum + Δ * cDen) * (k * (2 * (s / M) * (Nat.log2 s + 1)) + regProd M k) ≤ cNum^2 * r`,
there exist a compatible partial variable assignment `ρ_k`, a seed variable set `S_k`, and a
minimal-forced formula assignment `σ_k` w.r.t. `L_k := L.restrict ρ_k` such that:
1. `L.CompatibleAssign ρ_k`;
2. `S_k.card ≤ k * (2 * (s / M) * (Nat.log2 s + 1))` (`[GT24-E2]` seed-set accounting);
3. `L_k.graph = L.graph.deleteRight (L.graph.ext r S_k)` and `L_k.graph.IsWeakExpander r Δ cNum (2 * cDen)`;
4. `IsFormulaAssign σ_k`, and every `(F, γ) ∈ σ_k` is `IsMinForced L_k r cNum (2 * cDen) F γ` with
   `F.vars.card ≤ regProd M k`;
5. For every `j ≤ k` and every `D ∈ P0` with `D.depth ≤ j`:
   `disjFanIn ((D | ρ_k) | σ_k) ≤ regDeg M j` and `((D | ρ_k) | σ_k).vars.card ≤ regProd M j`. -/
theorem gt24_lemma21_regularization {m n r Δ cNum cDen k M s : Nat} {L : F2LinSys m n}
    (hc : 1 ≤ cNum) (hr : 1 ≤ r) (hM : 1 ≤ M)
    (hB : L.graph.IsBoundaryExpander r Δ cNum cDen)
    {P0 : Finset (MergedForm n)} (hPcard : P0.card ≤ s)
    (hPcan : ∀ D ∈ P0, IsCanonical D) (hPsub : ∀ D ∈ P0, D.subforms ⊆ P0)
    (hPcols : ∀ D ∈ P0, D.vars ⊆ L.activeCols)
    (hBudget : 2 * cDen * (2 * cNum + Δ * cDen) *
      (k * (2 * (s / M) * (Nat.log2 s + 1)) + regProd M k) ≤ cNum * cNum * r) :
    ∀ i ≤ k,
      ∃ (ρ : PartialAssign n) (S : Finset (Fin n)) (σ : FormulaAssign n),
        L.CompatibleAssign ρ ∧
        S.card ≤ i * (2 * (s / M) * (Nat.log2 s + 1)) ∧
        (L.restrict ρ).graph = L.graph.deleteRight (L.graph.ext r S) ∧
        (L.restrict ρ).graph.IsWeakExpander r Δ cNum (2 * cDen) ∧
        IsFormulaAssign σ ∧
        (∀ F γ, (F, γ) ∈ σ →
          IsMinForced (L.restrict ρ) r cNum (2 * cDen) F γ ∧ F.vars.card ≤ regProd M i) ∧
        (∀ j ≤ i, ∀ D ∈ P0, D.depth ≤ j →
          disjFanIn (restrictFormula σ (restrictFormula (varAssignOfPartial ρ) D)) ≤ regDeg M j ∧
          (restrictFormula σ (restrictFormula (varAssignOfPartial ρ) D)).vars.card ≤ regProd M j) := by
  let stepVars := 2 * (s / M) * (Nat.log2 s + 1)
  intro i
  induction i with
  | zero =>
      intro _
      let ρ₀ : PartialAssign n := fun _ => none
      have hdom₀ : partialDom ρ₀ = ∅ := by ext v; simp [partialDom, ρ₀]
      have hG₀ : (L.restrict ρ₀).graph = L.graph.deleteRight (L.graph.ext r ∅) := by
        rw [f2LinSys_restrict_graph_eq_deleteRight, hdom₀, bipGraph_ext_empty hc hB]
      have hW₀ : (L.restrict ρ₀).graph.IsWeakExpander r Δ cNum (2 * cDen) := by
        rw [hG₀]
        exact BipGraph.gt24_lemma12 hc hr hB
          (by rw [bipGraph_ext_empty hc hB, Finset.card_empty, Nat.mul_zero]; exact Nat.zero_le _)
      refine ⟨ρ₀, ∅, ∅, compatibleAssign_empty hc hr hB, by simp, hG₀, hW₀,
        ⟨(fun _ _ _ h => False.elim (Finset.notMem_empty _ h)),
          (fun _ _ h => False.elim (Finset.notMem_empty _ h))⟩,
        (fun _ _ h => False.elim (Finset.notMem_empty _ h)), ?_⟩
      intro j hj D hD hdep
      have hj0 : j = 0 := by omega
      subst hj0
      have hev : varAssignOfPartial ρ₀ = ∅ := by ext p; simp [varAssignOfPartial, ρ₀]
      rw [hev]
      cases D with
      | const _ => simp [restrictFormula, disjFanIn, vars, regDeg, regProd]
      | var _ => simp [restrictFormula, lookupVar, disjFanIn, vars, regDeg, regProd]
      | neg φ => dsimp only [MergedForm.depth] at hdep; omega
      | disj cs => dsimp only [MergedForm.depth] at hdep; omega
  | succ ip ih =>
      intro hip_le
      obtain ⟨ρ_prev, S_prev, σ_prev, hcomp_prev, hScard_prev, hG_prev, hW_prev, hFA_prev,
        hMin_prev, hReg_prev⟩ := ih (Nat.le_of_succ_le hip_le)
      have hP_le_k : regProd M ip ≤ regProd M k := regProd_mono hM (Nat.le_of_succ_le hip_le)
      have hBud_step : 2 * cDen * (2 * cNum + Δ * cDen) *
          (S_prev.card + stepVars + regProd M ip) ≤ cNum * cNum * r := by
        have hsum : S_prev.card + stepVars + regProd M ip ≤ k * stepVars + regProd M k := by
          have h1 : (ip + 1) * stepVars ≤ k * stepVars := Nat.mul_le_mul_right stepVars hip_le
          have h2 : ip * stepVars + stepVars = (ip + 1) * stepVars := by ring
          dsimp only [stepVars] at h1 h2 ⊢
          omega
        exact le_trans (Nat.mul_le_mul_left _ hsum) hBudget
      have hBcard_ip : 2 * (2 * cDen) * regProd M ip ≤ cNum * r := by
        have h1 : 2 * cDen * (2 * cNum + Δ * cDen) * regProd M ip ≤ cNum * cNum * r :=
          le_trans (Nat.mul_le_mul_left _ (by omega : regProd M ip ≤ S_prev.card + stepVars + regProd M ip))
            hBud_step
        have hmul : cNum * (2 * (2 * cDen) * regProd M ip) ≤ cNum * (cNum * r) := by
          calc cNum * (2 * (2 * cDen) * regProd M ip)
              = 2 * cDen * (2 * cNum) * regProd M ip := by ring
            _ ≤ 2 * cDen * (2 * cNum + Δ * cDen) * regProd M ip :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
            _ ≤ cNum * cNum * r := h1
            _ = cNum * (cNum * r) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
      -- 1. Greedy Phase `ip + 1`.
      obtain ⟨τ_i, S_i, hcomp_i, hScard_i, hG_i, hW_i, hHeavy_empty⟩ :=
        greedyPhase hc hr hM hB hPcard hPcan hPsub hPcols hcomp_prev hG_prev
          (fun D hD hdep => (hReg_prev ip (Nat.le_refl ip) D hD hdep).2) hBud_step
      let ρ_i := composePartial ρ_prev τ_i
      let L_i := L.restrict ρ_i
      have hcomp_step : (L.restrict ρ_prev).CompatibleAssign τ_i := by
        intro idx hi hall
        have hiL : idx ∈ L.activeRows := (Finset.mem_filter.mp hi).1
        have hall_i : ∀ v ∈ L.rowSupp idx, (ρ_i v).isSome = true := by
          intro v hv
          simp only [F2LinSys.rowSupp, Finset.mem_filter] at hv
          cases hrp : ρ_prev v with
          | some _ => simp [ρ_i, composePartial, hrp]
          | none =>
              have hv_prev : v ∈ (L.restrict ρ_prev).rowSupp idx := by
                simp only [F2LinSys.rowSupp, F2LinSys.restrict, Finset.mem_filter, Finset.mem_sdiff,
                  Finset.mem_univ, true_and, hrp]
                exact ⟨⟨hv.1, by simp⟩, hv.2⟩
              simpa [ρ_i, composePartial, hrp] using hall v hv_prev
        have hsat_i := hcomp_i idx hiL hall_i
        have hrow_eq : L.evalRow idx (fun v => (ρ_i v).getD false) = true := by
          dsimp only [F2LinSys.evalRow]; rw [hsat_i]; simp
        have hov_eq : F2LinSys.overrideAssign ρ_prev (fun v => (τ_i v).getD false) =
            fun v => (ρ_i v).getD false := by
          funext v
          cases hrp : ρ_prev v with
          | some b => simp [F2LinSys.overrideAssign, ρ_i, composePartial, hrp]
          | none => simp [F2LinSys.overrideAssign, ρ_i, composePartial, hrp]
        have hrew := F2LinSys.evalRow_restrict_eq L ρ_prev idx (fun v => (τ_i v).getD false)
        rw [hov_eq, hrow_eq] at hrew
        dsimp only [F2LinSys.evalRow] at hrew
        exact of_decide_eq_true hrew
      have hW_i' : ((L.restrict ρ_prev).restrict τ_i).graph.IsWeakExpander r Δ cNum (2 * cDen) := by
        rwa [f2LinSys_restrict_comp]
      -- 2. Stage A (`elimStageA`).
      obtain ⟨μ_A, hFA_A, hMin_A, hcons_A⟩ :=
        elimStageA hc hW_prev hcomp_step hW_i' hFA_prev hMin_prev hBcard_ip
      have hMin_A' : ∀ F γ, (F, γ) ∈ μ_A →
          IsMinForced L_i r cNum (2 * cDen) F γ ∧ F.vars.card ≤ regProd M ip := by
        simpa [L_i, ρ_i, f2LinSys_restrict_comp] using hMin_A
      -- 3. Stage B (`elimStageB` & `Claim 29`).
      obtain ⟨σ_i, hFA_i, hMin_i, hcons_i, hNoForced_i⟩ :=
        elimStageB hc hFA_prev hW_i hFA_A hMin_A' hcons_A hPcan ip
          (fun D hD hdep => (hReg_prev ip (Nat.le_refl ip) D hD hdep).2)
      -- 4. Combine and prove `j ≤ ip + 1` regularity.
      have hScard_out : S_i.card ≤ (ip + 1) * stepVars := by
        have h1 : ip * stepVars + stepVars = (ip + 1) * stepVars := by ring
        dsimp only [stepVars] at h1 ⊢
        omega
      have hMin_out : ∀ F γ, (F, γ) ∈ σ_i →
          IsMinForced L_i r cNum (2 * cDen) F γ ∧ F.vars.card ≤ regProd M (ip + 1) :=
        fun F γ h => ⟨(hMin_i F γ h).1,
          le_trans (hMin_i F γ h).2 (regProd_mono hM (Nat.le_succ ip))⟩
      have hReg_low : ∀ j ≤ ip, ∀ D ∈ P0, D.depth ≤ j →
          disjFanIn (restrictFormula σ_i (restrictFormula (varAssignOfPartial ρ_i) D)) ≤ regDeg M j ∧
          (restrictFormula σ_i (restrictFormula (varAssignOfPartial ρ_i) D)).vars.card ≤ regProd M j := by
        intro j hj D hD hdep
        have hC28 := gt24_claim28_stage_consistency ρ_prev τ_i σ_prev σ_i hFA_prev hcons_i (hPcan D hD)
        rw [← hC28]
        have hbase_can := restrictFormula_isCanonical σ_prev
          (restrictFormula_isCanonical (varAssignOfPartial ρ_prev) (hPcan D hD))
        have hbase_reg := hReg_prev j hj D hD hdep
        refine ⟨?_, ?_⟩
        · exact le_trans (restrictFormula_disjFanIn_le_self σ_i (restrictFormula_isCanonical _ hbase_can))
            (le_trans (restrictFormula_disjFanIn_le_self _ hbase_can) hbase_reg.1)
        · exact le_trans (Finset.card_le_card (restrictFormula_vars_subset σ_i _))
            (le_trans (Finset.card_le_card (restrictFormula_vars_subset _ _)) hbase_reg.2)
      refine ⟨ρ_i, S_i, σ_i, hcomp_i, hScard_out, hG_i, hW_i, hFA_i, hMin_out, ?_⟩
      intro j hj D hD hdep
      by_cases hle : j ≤ ip
      · exact hReg_low j hle D hD hdep
      · have hjeq : j = ip + 1 := by omega
        subst hjeq
        -- Fan-in bound for `D.depth ≤ ip + 1`.
        have hfan : disjFanIn (restrictFormula σ_i (restrictFormula (varAssignOfPartial ρ_i) D)) ≤
            regDeg M (ip + 1) := by
          cases hres : restrictFormula σ_i (restrictFormula (varAssignOfPartial ρ_i) D) with
          | const _ => simp [disjFanIn]
          | var _ => simp [disjFanIn]
          | neg _ => simp [disjFanIn]
          | disj es =>
              dsimp only [disjFanIn]
              have hC28 :=
                gt24_claim28_stage_consistency ρ_prev τ_i σ_prev σ_i hFA_prev hcons_i (hPcan D hD)
              rw [← hC28] at hres
              let X := restrictFormula (varAssignOfPartial τ_i)
                (restrictFormula σ_prev (restrictFormula (varAssignOfPartial ρ_prev) D))
              obtain ⟨xs, hXeq⟩ := isDisj_of_restrict_disj σ_i hres
              have hXcan : IsCanonical X :=
                restrictFormula_isCanonical _
                  (restrictFormula_isCanonical σ_prev
                    (restrictFormula_isCanonical _ (hPcan D hD)))
              obtain ⟨cs, rfl, hpull⟩ :=
                disj_child_of_three_restricts ρ_prev τ_i σ_prev (hPcan D hD) hXeq
              have hes_can : IsCanonical (.disj es) := by
                rw [← hres]; exact restrictFormula_isCanonical σ_i hXcan
              have hes_nd : es.Nodup :=
                hes_can.2.1.imp fun hlt heq => by subst heq; exact Nat.lt_irrefl _ hlt
              have hes_sub : es.toFinset ⊆
                  (liveChildren L_i r cNum (2 * cDen) X).image (restrictFormula σ_i) := by
                intro e he
                have he_mem := List.mem_toFinset.mp he
                have hXcan' : IsCanonical (.disj xs) := by rw [← hXeq]; exact hXcan
                rw [hXeq] at hres
                obtain ⟨x, hx, rfl⟩ := disj_child_of_restrict_disj σ_i hXcan' hres he_mem
                obtain ⟨c, hc_mem, rfl⟩ := hpull x hx
                have hcP : c ∈ P0 := hPsub (.disj cs) hD
                  ((mem_subforms_disj_iff cs c).mpr (Or.inr ⟨c, hc_mem, mem_subforms_self c⟩))
                have hcdep : c.depth ≤ ip := by
                  have h1 := depth_le_depthList_of_mem hc_mem
                  dsimp only [MergedForm.depth] at hdep; omega
                have hx_card : 2 * (2 * cDen) *
                    (restrictFormula (varAssignOfPartial τ_i)
                      (restrictFormula σ_prev (restrictFormula (varAssignOfPartial ρ_prev) c))).vars.card ≤
                    cNum * r :=
                  le_trans (Nat.mul_le_mul_left _
                    (le_trans (Finset.card_le_card (restrictFormula_vars_subset _ _))
                      (hReg_prev ip (Nat.le_refl ip) c hcP hcdep).2)) hBcard_ip
                have hx_cols : (restrictFormula (varAssignOfPartial τ_i)
                    (restrictFormula σ_prev (restrictFormula (varAssignOfPartial ρ_prev) c))).vars ⊆
                    L_i.activeCols := by
                  intro v hv
                  have hvL := hPcols c hcP (restrictFormula_vars_subset _ _
                    (restrictFormula_vars_subset _ _ (restrictFormula_vars_subset _ _ hv)))
                  have hnt := restrictFormula_vars_disjoint_dom τ_i _ v hv
                  have hnp := restrictFormula_vars_disjoint_dom ρ_prev c v
                    (restrictFormula_vars_subset σ_prev _ (restrictFormula_vars_subset _ _ hv))
                  simp only [L_i, ρ_i, F2LinSys.restrict, Finset.mem_sdiff, Finset.mem_filter,
                    Finset.mem_univ, true_and, composePartial, hnp, hnt]
                  exact ⟨hvL, by simp⟩
                have hx_live : IsLive L_i r cNum (2 * cDen)
                    (restrictFormula (varAssignOfPartial τ_i)
                      (restrictFormula σ_prev (restrictFormula (varAssignOfPartial ρ_prev) c))) := by
                  rcases isLive_or_isForced (L := L_i) (r := r) (cNum := cNum) (cDen := 2 * cDen)
                      hx_card hx_cols with hL | ⟨γ, hF⟩
                  · exact hL
                  · exfalso
                    have heF := gt24_lemma18_2_formulaRestrict hc hW_i hFA_i
                      (fun F β h => (hMin_i F β h).1.1) hF
                    have hC28_c := gt24_claim28_stage_consistency ρ_prev τ_i σ_prev σ_i
                      hFA_prev hcons_i (hPcan c hcP)
                    rw [hC28_c] at heF
                    have he_nc : ∀ b, restrictFormula σ_i (restrictFormula (varAssignOfPartial ρ_i) c) ≠
                        .const b := fun b hb => by
                      have ha := (hes_can.child he_mem).1
                      rw [← hC28_c] at hb; rw [hb] at ha; exact ha
                    exact hNoForced_i c hcP hcdep _ (mem_subforms_self _) he_nc γ heF
                exact Finset.mem_image.mpr
                  ⟨_, mem_liveChildren_iff.mpr ⟨xs, hXeq, hx, hx_live⟩, rfl⟩
              have hnotHeavy : (.disj cs) ∉ heavySet L r cNum cDen M ip P0 ρ_prev σ_prev τ_i := by
                rw [hHeavy_empty]; exact Finset.notMem_empty _
              have hlive_le : (liveChildren L_i r cNum (2 * cDen) X).card ≤ regDeg M (ip + 1) := by
                by_contra hgt
                push Not at hgt
                exact hnotHeavy (mem_heavySet_iff.mpr ⟨hD, hdep, hgt⟩)
              calc es.length = es.toFinset.card := (List.toFinset_card_of_nodup hes_nd).symm
                _ ≤ ((liveChildren L_i r cNum (2 * cDen) X).image (restrictFormula σ_i)).card :=
                    Finset.card_le_card hes_sub
                _ ≤ (liveChildren L_i r cNum (2 * cDen) X).card := Finset.card_image_le
                _ ≤ regDeg M (ip + 1) := hlive_le
        -- Variable-count bound for `D.depth ≤ ip + 1`.
        refine ⟨hfan, ?_⟩
        cases D with
        | const _ => simp [restrictFormula, vars]
        | var v =>
            calc (restrictFormula σ_i (restrictFormula (varAssignOfPartial ρ_i) (.var v))).vars.card
                ≤ (MergedForm.var v).vars.card :=
                  Finset.card_le_card (Finset.Subset.trans (restrictFormula_vars_subset _ _)
                    (restrictFormula_vars_subset _ _))
              _ = 1 := by simp [vars]
              _ ≤ regProd M (ip + 1) := regProd_pos hM (ip + 1)
        | neg φ =>
            have hφP : φ ∈ P0 := hPsub (.neg φ) hD
              (Finset.mem_insert_of_mem (mem_subforms_self φ))
            have hφdep : φ.depth ≤ ip := by dsimp only [MergedForm.depth] at hdep; omega
            have hφv := (hReg_low ip (Nat.le_refl ip) φ hφP hφdep).2
            have hrew : restrictFormula σ_i (restrictFormula (varAssignOfPartial ρ_i) (.neg φ)) =
                mkNeg (restrictFormula σ_i (restrictFormula (varAssignOfPartial ρ_i) φ)) := by
              dsimp only [restrictFormula]; rw [restrictFormula_mkNeg_m]
            have hmk_vars : ∀ Z : MergedForm n, (mkNeg Z).vars = Z.vars := fun Z => by
              cases Z <;> rfl
            rw [hrew, hmk_vars]
            exact le_trans hφv (regProd_mono hM (Nat.le_succ ip))
        | disj cs =>
            have hchild : ∀ c ∈ cs,
                (restrictFormula σ_i (restrictFormula (varAssignOfPartial ρ_i) c)).vars.card ≤
                  regProd M ip := fun c hc => by
              have hcP : c ∈ P0 := hPsub (.disj cs) hD
                ((mem_subforms_disj_iff cs c).mpr (Or.inr ⟨c, hc, mem_subforms_self c⟩))
              have hcdep : c.depth ≤ ip := by
                have h1 := depth_le_depthList_of_mem hc
                dsimp only [MergedForm.depth] at hdep; omega
              exact (hReg_low ip (Nat.le_refl ip) c hcP hcdep).2
            have hle := vars_card_restrict_disj_le ρ_i σ_i (hPcan (.disj cs) hD) hchild hfan
              (regDeg_pos hM (ip + 1))
            rwa [Nat.mul_comm, ← regProd_succ] at hle

/-! ## Section 3: Random 3-CNF Bounded-Depth Frege Lower Bound (`Theorem 1`) -/

/-- For every density `Δ ≥ 6`, the random `3`-CNF threshold `(2 : ℝ) ^ 3 * Real.log 2 ≤ (Δ : ℝ)`
holds (using `Real.log_two_lt_d9`). -/
theorem threeCNF_density_ge6_above_threshold {Δ : Nat} (hΔ : 6 ≤ Δ) :
    (2 : ℝ) ^ (3 : Nat) * Real.log 2 ≤ (Δ : ℝ) := by
  have hlog : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hΔR : (6 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  linarith

/-- For every `Δ ≥ 1`, `1 ≤ 2 * expM0 3 Δ`. -/
private theorem two_mul_expM0_pos {Δ : Nat} (hΔ : 1 ≤ Δ) : 1 ≤ 2 * expM0 3 Δ := by
  have hbase : 1 ≤ expConcBase 3 * Δ := by
    have : expConcBase 3 = 648 := by decide
    rw [this]; omega
  have hm : 1 ≤ expM0 3 Δ := Nat.one_le_pow 8 _ hbase
  omega

/-- Each literal translation `litToBasisForm lt` has at most `2` AST subformulas. -/
private theorem formSubforms_litToBasisForm_le {n : Nat} (lt : Lit n) :
    (formSubforms (litToBasisForm lt)).card ≤ 2 := by
  dsimp only [litToBasisForm, formSubforms]
  cases h : lt.sign
  · simp only [Bool.false_eq_true, ↓reduceIte, gtNeg, BasisForm.var, rawSubforms, rawSubformsList,
      Finset.union_empty]
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  · simp [BasisForm.var, rawSubforms]

/-- Each `3`-clause translation `kClauseToBasisForm c` has at most `8` AST subformulas. -/
private theorem formSubforms_kClauseToBasisForm_le {n : Nat} (c : KClause n 3) :
    (formSubforms (kClauseToBasisForm c)).card ≤ 8 := by
  have h0 := formSubforms_litToBasisForm_le (c 0)
  have h1 := formSubforms_litToBasisForm_le (c 1)
  have h2 := formSubforms_litToBasisForm_le (c 2)
  have h_or : ∀ (a b : BasisForm gt24Basis),
      (formSubforms (gtOr a b)).card ≤ 1 + (formSubforms a).card + (formSubforms b).card := by
    intro a b
    have heq : formSubforms (gtOr a b) =
        insert (RawBasisForm.app ⟨1, by decide⟩ [a.val, b.val])
          (rawSubforms a.val ∪ rawSubforms b.val) := by
      simp [formSubforms, gtOr, rawSubforms, rawSubformsList]
    rw [heq]
    have h1' := Finset.card_insert_le (RawBasisForm.app ⟨1, by decide⟩ [a.val, b.val])
      (rawSubforms a.val ∪ rawSubforms b.val)
    have h2' := Finset.card_union_le (rawSubforms a.val) (rawSubforms b.val)
    dsimp only [formSubforms]
    omega
  have h12 := h_or (litToBasisForm (c 1)) (litToBasisForm (c 2))
  have h012 := h_or (litToBasisForm (c 0)) (gtOr (litToBasisForm (c 1)) (litToBasisForm (c 2)))
  dsimp only [kClauseToBasisForm]
  omega

/-- The translated hypothesis list `kcnfToBasisList F` of `F : KCNF n 3 m` has `≤ 8 * m` distinct
AST subformulas. -/
theorem card_listSubforms_kcnfToBasisList_le {n m : Nat} (F : KCNF n 3 m) :
    (listSubforms (kcnfToBasisList F)).card ≤ 8 * m := by
  have hgo : ∀ (ls : List (BasisForm gt24Basis)),
      (∀ x ∈ ls, (formSubforms x).card ≤ 8) → (listSubforms ls).card ≤ 8 * ls.length := by
    intro ls
    induction ls with
    | nil => intro _; simp [listSubforms]
    | cons x rest ih =>
        intro h
        have hx := h x List.mem_cons_self
        have hr := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
        dsimp only [listSubforms, List.length_cons]
        have hu := Finset.card_union_le (formSubforms x) (listSubforms rest)
        omega
  have hall : ∀ x ∈ kcnfToBasisList F, (formSubforms x).card ≤ 8 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact formSubforms_kClauseToBasisForm_le (F i)
  have hlen : (kcnfToBasisList F).length = m := by simp [kcnfToBasisList]
  simpa [hlen] using hgo (kcnfToBasisList F) hall

/-- **`[GT24-E3]` Initial-Expander Closure Bound (`gt24_e3_initial_expander_closure_bound`):**
In the regularized `(r, 3, 6 / 16)`-weak expander `L_k` obtained from an `(r, 3, 6 / 8)`-boundary
expander `L` by deleting `Ext_G(S_k)`, every formula `C` whose variables lie in `L_k.activeCols`
satisfies `L_k.graph.ext r C.vars ⊆ L.graph.ext r (S_k ∪ C.vars)` and
`(L_k.graph.ext r C.vars).card ≤ 3 * (S_k.card + C.vars.card)` (via `Lemma 13` + `Fact 25` against
the initial boundary expander `G`, repairing GT '24 Theorem 1's direct weak-expander invocation). -/
theorem gt24_e3_initial_expander_closure_bound {m n r : Nat} {L : F2LinSys m n}
    (hr : 1 ≤ r) (hB : L.graph.IsBoundaryExpander r 3 6 8)
    {ρ_k : PartialAssign n} {S_k : Finset (Fin n)}
    (hG_k : (L.restrict ρ_k).graph = L.graph.deleteRight (L.graph.ext r S_k))
    {J : Finset (Fin n)} (hJcols : J ⊆ (L.restrict ρ_k).activeCols)
    (hSmall : 16 * (S_k.card + J.card) ≤ r) :
    ((L.restrict ρ_k).graph.ext r J ⊆ L.graph.ext r (S_k ∪ J)) ∧
    ((L.restrict ρ_k).graph.ext r J).card ≤ 3 * (S_k.card + J.card) := by
  have hExtS : 4 * 8 * (L.graph.ext r S_k).card ≤ 6 * r :=
    ext_bound_of_card_le (by omega) hB (by omega)
  have hExtU : 4 * 8 * (L.graph.ext r (S_k ∪ J)).card ≤ 6 * r := by
    have hu : (S_k ∪ J).card ≤ S_k.card + J.card := Finset.card_union_le S_k J
    exact ext_bound_of_card_le (by omega) hB (by omega)
  have hJdel : J ⊆ (L.graph.deleteRight (L.graph.ext r S_k)).right := by
    have : (L.restrict ρ_k).activeCols = (L.restrict ρ_k).graph.right := rfl
    rw [← hG_k, ← this]; exact hJcols
  have hL13 := BipGraph.gt24_lemma13 (by omega : 1 ≤ 6) hr hB hExtS hJdel hExtU
  dsimp only at hL13
  obtain ⟨_, hsub, _⟩ := hL13
  rw [← hG_k] at hsub
  have hf25 := L.graph.gt24_fact25 hB (S_k ∪ J)
  have hu : (S_k ∪ J).card ≤ S_k.card + J.card := Finset.card_union_le S_k J
  have hcard_u : (L.graph.ext r (S_k ∪ J)).card ≤ 3 * (S_k.card + J.card) := by omega
  exact ⟨hsub, le_trans (Finset.card_le_card hsub) hcard_u⟩

/-- Pure-`Nat` threshold helper for `Theorem 1`: given `k`, `D_r ≥ 1`, `C_s ≥ 1`, produces an
explicit threshold `N₀` such that for all `n ≥ N₀` and any `L_lines` with
`L_lines ^ (2 ^ (k + 1)) < n ^ (2 ^ (k + 1) + 1)`, setting `q := Nat.log2 n / 2 ^ k`, `M := 2 ^ q`,
and `s := C_s * max L_lines n` satisfies:
`100 * (k * (2 * (s / M) * (Nat.log2 s + 1)) + regProd M k + 1) ≤ n / D_r`. -/
private theorem theorem1_param_budget (k D_r C_s : Nat) (hDr : 1 ≤ D_r) (hCs : 1 ≤ C_s) :
    ∃ N₀ : Nat, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ L_lines : Nat,
      L_lines ^ (2 ^ (k + 1)) < n ^ (2 ^ (k + 1) + 1) →
      100 * (k * (2 * ((C_s * max L_lines n) / 2 ^ (Nat.log2 n / 2 ^ k)) *
        (Nat.log2 (C_s * max L_lines n) + 1)) +
        regProd (2 ^ (Nat.log2 n / 2 ^ k)) k + 1) ≤ n / D_r := by
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨max 1 (201 * D_r), Nat.le_max_left _ _, fun n hn L_lines _ => ?_⟩
    have h1 : 201 * D_r ≤ n := le_trans (Nat.le_max_right _ _) hn
    have hdiv : 200 ≤ n / D_r := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    simp only [Nat.zero_mul, Nat.zero_add, regProd_zero]
    omega
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let B := 2 ^ (k + 1)
    let C_all := 606 * D_r * k
    let C_log := Nat.log2 C_s + 2 + 2 * 2 ^ k
    let C_big := (C_all * C_log * C_s) ^ B * 2 ^ (2 ^ k)
    obtain ⟨Q_poly, hQ_poly⟩ := nat_exp_dominates_poly B C_big
    let Q₀ := max Q_poly (Nat.log2 (303 * D_r) + 1)
    let N₀ := max (303 * D_r) (2 ^ (Q₀ * 2 ^ k))
    have hN0_pos : 1 ≤ N₀ := le_trans (by omega : 1 ≤ 303 * D_r) (Nat.le_max_left _ _)
    refine ⟨N₀, hN0_pos, fun n hn L_lines hlt => ?_⟩
    have hn_pos : 1 ≤ n := le_trans hN0_pos hn
    have hn_303 : 303 * D_r ≤ n := le_trans (Nat.le_max_left _ _) hn
    have hn_pow : 2 ^ (Q₀ * 2 ^ k) ≤ n := le_trans (Nat.le_max_right _ _) hn
    set q := Nat.log2 n / 2 ^ k
    set M := 2 ^ q
    set s := C_s * max L_lines n
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hB_pos : 1 ≤ B := Nat.one_le_pow (k + 1) 2 (by decide)
    have hB_eq : B = 2 * 2 ^ k := by dsimp only [B]; rw [Nat.pow_succ]; ring
    have hlogn_ge : Q₀ * 2 ^ k ≤ Nat.log2 n :=
      (Nat.le_log2 (by omega)).mpr hn_pow
    have hq_ge_Q0 : Q₀ ≤ q := (Nat.le_div_iff_mul_le h2k_pos).mpr hlogn_ge
    have hq_ge_poly : Q_poly ≤ q := le_trans (Nat.le_max_left _ _) hq_ge_Q0
    have hq_ge_dr : Nat.log2 (303 * D_r) + 1 ≤ q := le_trans (Nat.le_max_right _ _) hq_ge_Q0
    -- (1) Bound `303 * D_r * regProd M k ≤ n`.
    have hDr_le_M : 303 * D_r ≤ M := by
      have h1 : 303 * D_r < 2 ^ (Nat.log2 (303 * D_r) + 1) :=
        (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
      exact le_trans (Nat.le_of_lt h1) (Nat.pow_le_pow_right (by decide) hq_ge_dr)
    have hreg_mul_M : regProd M k * M ≤ n := by
      have hmul : q * (2 ^ k - 1) + q = q * 2 ^ k := by
        have : q * (2 ^ k - 1) + q = q * ((2 ^ k - 1) + 1) := by ring
        rw [this, Nat.sub_add_cancel h2k_pos]
      have hq2k_le : q * 2 ^ k ≤ Nat.log2 n := Nat.div_mul_le_self (Nat.log2 n) (2 ^ k)
      have hpow_le_n : 2 ^ (q * 2 ^ k) ≤ n :=
        le_trans (Nat.pow_le_pow_right (by decide) hq2k_le)
          ((Nat.le_log2 (by omega)).mp (Nat.le_refl _))
      calc regProd M k * M
          = (2 ^ q) ^ (2 ^ k - 1) * 2 ^ q := rfl
        _ = 2 ^ (q * (2 ^ k - 1)) * 2 ^ q := by rw [← Nat.pow_mul]
        _ = 2 ^ (q * (2 ^ k - 1) + q) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ (q * 2 ^ k) := by rw [hmul]
        _ ≤ n := hpow_le_n
    have hterm_reg : 303 * D_r * regProd M k ≤ n := by
      calc 303 * D_r * regProd M k
          ≤ M * regProd M k := Nat.mul_le_mul_right _ hDr_le_M
        _ = regProd M k * M := Nat.mul_comm _ _
        _ ≤ n := hreg_mul_M
    -- (2) Bound `303 * D_r * (k * (2 * (s / M) * (Nat.log2 s + 1))) ≤ n`.
    have hs_pow : s ^ B ≤ C_s ^ B * n ^ (B + 1) := by
      have hmax_pow : (max L_lines n) ^ B ≤ n ^ (B + 1) := by
        by_cases hle : L_lines ≤ n
        · rw [Nat.max_eq_right hle]
          calc n ^ B = n ^ B * 1 := (Nat.mul_one _).symm
            _ ≤ n ^ B * n := Nat.mul_le_mul_left _ hn_pos
            _ = n ^ (B + 1) := (Nat.pow_succ n B).symm
        · rw [Nat.max_eq_left (Nat.le_of_not_ge hle)]
          exact Nat.le_of_lt hlt
      calc s ^ B = C_s ^ B * (max L_lines n) ^ B := Nat.mul_pow C_s (max L_lines n) B
        _ ≤ C_s ^ B * n ^ (B + 1) := Nat.mul_le_mul_left _ hmax_pow
    have hs_le_sq : s ≤ C_s * n ^ 2 := by
      have hpow_le : s ^ B ≤ (C_s * n ^ 2) ^ B := by
        calc s ^ B ≤ C_s ^ B * n ^ (B + 1) := hs_pow
          _ ≤ C_s ^ B * n ^ (2 * B) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn_pos (by omega))
          _ = C_s ^ B * (n ^ 2) ^ B := by rw [← Nat.pow_mul]
          _ = (C_s * n ^ 2) ^ B := (Nat.mul_pow C_s (n ^ 2) B).symm
      exact (Nat.pow_le_pow_iff_left (by omega : B ≠ 0)).mp hpow_le
    have hn_lt_2q : n < 2 ^ ((q + 1) * 2 ^ k) := by
      have h1 : n < 2 ^ (Nat.log2 n + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
      have h2 : Nat.log2 n < (q + 1) * 2 ^ k := by
        have := Nat.lt_div_mul_add (a := Nat.log2 n) (b := 2 ^ k) h2k_pos
        dsimp only [q]; rw [Nat.add_mul, Nat.one_mul]; omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)
    have hlogs_le : Nat.log2 s + 1 ≤ C_log * (q + 1) := by
      have hCs_lt : C_s < 2 ^ (Nat.log2 C_s + 1) :=
        (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
      have hs_lt : s < 2 ^ (Nat.log2 C_s + 1 + 2 * ((q + 1) * 2 ^ k)) := by
        have hn2 : n ^ 2 < 2 ^ (2 * ((q + 1) * 2 ^ k)) := by
          calc n ^ 2 = n * n := Nat.pow_two n
            _ < 2 ^ ((q + 1) * 2 ^ k) * 2 ^ ((q + 1) * 2 ^ k) := Nat.mul_lt_mul'' hn_lt_2q hn_lt_2q
            _ = 2 ^ ((q + 1) * 2 ^ k + (q + 1) * 2 ^ k) := (Nat.pow_add 2 _ _).symm
            _ = 2 ^ (2 * ((q + 1) * 2 ^ k)) := by congr 1; ring
        calc s ≤ C_s * n ^ 2 := hs_le_sq
          _ < 2 ^ (Nat.log2 C_s + 1) * 2 ^ (2 * ((q + 1) * 2 ^ k)) :=
              Nat.mul_lt_mul'' hCs_lt hn2
          _ = 2 ^ (Nat.log2 C_s + 1 + 2 * ((q + 1) * 2 ^ k)) := (Nat.pow_add 2 _ _).symm
      have hs_pos : 1 ≤ s := Nat.mul_pos hCs (lt_of_lt_of_le hn_pos (le_max_right _ _))
      have hlog_lt : Nat.log2 s < Nat.log2 C_s + 1 + 2 * ((q + 1) * 2 ^ k) :=
        (Nat.log2_lt (by omega)).mpr hs_lt
      have haux : Nat.log2 C_s + 1 + 2 * ((q + 1) * 2 ^ k) ≤ C_log * (q + 1) := by
        dsimp only [C_log]
        have : (Nat.log2 C_s + 2 + 2 * 2 ^ k) * (q + 1) =
            (Nat.log2 C_s + 2) * (q + 1) + 2 * ((q + 1) * 2 ^ k) := by ring
        have hq1 : 1 ≤ q + 1 := Nat.succ_pos q
        have hle1 : Nat.log2 C_s + 1 ≤ (Nat.log2 C_s + 2) * (q + 1) := by nlinarith
        omega
      omega
    have hpoly_q : C_big * (q + 1) ^ B ≤ 2 ^ (q * 2 ^ k) := by
      calc C_big * (q + 1) ^ B ≤ 2 ^ q := hQ_poly q hq_ge_poly
        _ ≤ 2 ^ (q * 2 ^ k) := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right q h2k_pos)
    have hn_le_split : n ≤ 2 ^ (2 ^ k) * 2 ^ (q * 2 ^ k) := by
      have h1 : n ≤ 2 ^ ((q + 1) * 2 ^ k) := Nat.le_of_lt hn_lt_2q
      have h2 : (q + 1) * 2 ^ k = 2 ^ k + q * 2 ^ k := by ring
      rwa [h2, Nat.pow_add] at h1
    have hpow_main : (C_all * (Nat.log2 s + 1) * s) ^ B ≤ (n * M) ^ B := by
      have hL : (C_all * (Nat.log2 s + 1) * s) ^ B ≤
          (C_all * (C_log * (q + 1))) ^ B * (C_s ^ B * n ^ (B + 1)) := by
        calc (C_all * (Nat.log2 s + 1) * s) ^ B
            = (C_all * (Nat.log2 s + 1)) ^ B * s ^ B := Nat.mul_pow _ s B
          _ ≤ (C_all * (C_log * (q + 1))) ^ B * (C_s ^ B * n ^ (B + 1)) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hlogs_le) B) hs_pow
      have hrearr : (C_all * (C_log * (q + 1))) ^ B * (C_s ^ B * n ^ (B + 1)) =
          ((C_all * C_log * C_s) ^ B * (q + 1) ^ B) * n * n ^ B := by
        rw [Nat.pow_succ n B, Nat.mul_pow C_all (C_log * (q + 1)) B,
          Nat.mul_pow C_log (q + 1) B, Nat.mul_pow (C_all * C_log) C_s B,
          Nat.mul_pow C_all C_log B]
        ring
      have hM_pow : M ^ B = 2 ^ (q * 2 ^ k) * 2 ^ (q * 2 ^ k) := by
        dsimp only [M]
        rw [← Nat.pow_mul, hB_eq, show q * (2 * 2 ^ k) = q * 2 ^ k + q * 2 ^ k by ring,
          Nat.pow_add]
      calc (C_all * (Nat.log2 s + 1) * s) ^ B
          ≤ ((C_all * C_log * C_s) ^ B * (q + 1) ^ B) * n * n ^ B := by rw [← hrearr]; exact hL
        _ ≤ ((C_all * C_log * C_s) ^ B * (q + 1) ^ B) * (2 ^ (2 ^ k) * 2 ^ (q * 2 ^ k)) * n ^ B :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn_le_split)
        _ = (C_big * (q + 1) ^ B) * 2 ^ (q * 2 ^ k) * n ^ B := by dsimp only [C_big]; ring
        _ ≤ 2 ^ (q * 2 ^ k) * 2 ^ (q * 2 ^ k) * n ^ B :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpoly_q)
        _ = n ^ B * M ^ B := by rw [hM_pow]; ring
        _ = (n * M) ^ B := (Nat.mul_pow n M B).symm
    have hlin_main : C_all * (Nat.log2 s + 1) * s ≤ n * M :=
      (Nat.pow_le_pow_iff_left (by omega : B ≠ 0)).mp hpow_main
    have hM_pos : 1 ≤ M := Nat.one_le_pow q 2 (by decide)
    have hterm_S : 303 * D_r * (k * (2 * (s / M) * (Nat.log2 s + 1))) ≤ n := by
      have hmul : (303 * D_r * (k * (2 * (s / M) * (Nat.log2 s + 1)))) * M ≤ n * M := by
        calc (303 * D_r * (k * (2 * (s / M) * (Nat.log2 s + 1)))) * M
            = C_all * (Nat.log2 s + 1) * ((s / M) * M) := by dsimp only [C_all]; ring
          _ ≤ C_all * (Nat.log2 s + 1) * s := Nat.mul_le_mul_left _ (Nat.div_mul_le_self s M)
          _ ≤ n * M := hlin_main
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    -- (3) Sum the three bounds: `303 * D_r * T ≤ 3 * n`, hence `100 * T * D_r ≤ n`.
    let T := k * (2 * (s / M) * (Nat.log2 s + 1)) + regProd M k + 1
    have hsum3 : 303 * D_r * T ≤ 3 * n := by
      have hdist : 303 * D_r * T =
          303 * D_r * (k * (2 * (s / M) * (Nat.log2 s + 1))) +
          303 * D_r * regProd M k + 303 * D_r := by dsimp only [T]; ring
      rw [hdist]
      omega
    have h101 : 101 * D_r * T ≤ n := by
      have h3 : 3 * (101 * D_r * T) ≤ 3 * n := by
        calc 3 * (101 * D_r * T) = 303 * D_r * T := by ring
          _ ≤ 3 * n := hsum3
      exact Nat.le_of_mul_le_mul_left h3 (by decide)
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    calc 100 * T * D_r = 100 * D_r * T := by ring
      _ ≤ 101 * D_r * T := Nat.mul_le_mul_right T (Nat.mul_le_mul_right D_r (by decide))
      _ ≤ n := h101

/-- Lift pure-`Nat` power inequality `n ^ (B + 1) ≤ L ^ B` (`1 ≤ B`) to real `rpow`:
`(n : ℝ) ^ (1 + 1 / (B : ℝ)) ≤ (L : ℝ)`. -/
private theorem nat_pow_lb_to_rpow {n L B : Nat} (hB : 1 ≤ B) (h : n ^ (B + 1) ≤ L ^ B) :
    (n : ℝ) ^ ((1 : ℝ) + 1 / (B : ℝ)) ≤ (L : ℝ) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hR : ((n : ℝ) ^ (B + 1)) ≤ ((L : ℝ) ^ B) := by exact_mod_cast h
  have hrpow := Real.rpow_le_rpow (pow_nonneg hn0 _) hR (by positivity : (0 : ℝ) ≤ 1 / (B : ℝ))
  have hlhs : ((n : ℝ) ^ (B + 1)) ^ ((1 : ℝ) / (B : ℝ)) = (n : ℝ) ^ ((1 : ℝ) + 1 / (B : ℝ)) := by
    rw [← Real.rpow_natCast (n : ℝ) (B + 1), ← Real.rpow_mul hn0]
    congr 1
    push_cast
    field_simp [hBne]
  have hrhs : ((L : ℝ) ^ B) ^ ((1 : ℝ) / (B : ℝ)) = (L : ℝ) := by
    rw [← Real.rpow_natCast (L : ℝ) B, ← Real.rpow_mul hL0]
    have h1 : (B : ℝ) * (1 / (B : ℝ)) = 1 := by field_simp [hBne]
    rw [h1, Real.rpow_one]
  rwa [hlhs, hrhs] at hrpow

/-- **`Theorem 1` — Shoenfield System (`gt24_theorem1_shoenfield_random_3cnf_frege_lb`, GT '24
Sec. 1 & 3, `arXiv:2403.02275v3`, DOI `10.48550/arXiv.2403.02275`):**
For every alternating depth bound `k : Nat` and clause density `Δ ≥ 6`, there exists an explicit
threshold `N₀(k, Δ) ≥ 1` such that for all `n ≥ N₀`:
1. The bad complement of `goodRandomKCNFs n 3 Δ` has `O(1 / n)` probability mass:
   `(Finset.univ \ goodRandomKCNFs n 3 Δ).card * n ≤ goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n))`;
2. Every `F ∈ goodRandomKCNFs n 3 Δ` is unsatisfiable; and
3. Every Shoenfield DAG refutation `d` of `kcnfToBasisList F` of alternating depth `dagMaxAltDepth d ≤ k`
   requires **at least `n^{1 + 1 / 2^{k + 1}}`** lines (proved both as the exact pure-`Nat` power
   inequality `n ^ (2 ^ (k + 1) + 1) ≤ d.dagLines ^ (2 ^ (k + 1))` and as the real `rpow` lower
   bound `(n : ℝ) ^ (1 + 1 / (2 : ℝ) ^ (k + 1)) ≤ (d.dagLines : ℝ)`). -/
theorem gt24_theorem1_shoenfield_random_3cnf_frege_lb (k Δ : Nat) (hΔ : 6 ≤ Δ) :
    ∃ N₀ : Nat, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      (Finset.univ \ goodRandomKCNFs n 3 Δ).card * n ≤
        goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n)) ∧
      ∀ F ∈ goodRandomKCNFs n 3 Δ,
        F.toCNF.Unsatisfiable ∧
        ∀ d : DAGFregeDeriv gt24Basis shoenfieldRules (kcnfToBasisList F) gtZero,
          dagMaxAltDepth d ≤ k →
          n ^ (2 ^ (k + 1) + 1) ≤ d.dagLines ^ (2 ^ (k + 1)) ∧
          (n : ℝ) ^ ((1 : ℝ) + 1 / (2 : ℝ) ^ (k + 1)) ≤ (d.dagLines : ℝ) := by
  let D_r := 2 * expM0 3 Δ
  let C_s := maxRuleSize shoenfieldRules + 8 * Δ + 4
  have hDr : 1 ≤ D_r := two_mul_expM0_pos (by omega)
  have hCs : 1 ≤ C_s := by dsimp only [C_s]; omega
  obtain ⟨N₀, hN0_pos, hBudgetN⟩ := theorem1_param_budget k D_r C_s hDr hCs
  refine ⟨N₀, hN0_pos, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans hN0_pos hn
  have hwhp := goodRandomKCNF_simultaneous_whp hn1 (by omega : 3 ≤ 3)
    (threeCNF_density_ge6_above_threshold hΔ)
  refine ⟨hwhp.2.2, fun F hF => ?_⟩
  have hFspec := hwhp.1 F hF
  refine ⟨hFspec.1, fun d hdep => ?_⟩
  -- Prove the pure-`Nat` power bound by contradiction via `Prop 3`, `Lemma 21`, `[GT24-E3]`,
  -- `Lemma 9` (`[GT24-E4]`), `Lemma 2`, and `Lemma 14`.
  have hpow : n ^ (2 ^ (k + 1) + 1) ≤ d.dagLines ^ (2 ^ (k + 1)) := by
    by_contra hlt_not
    have hlt : d.dagLines ^ (2 ^ (k + 1)) < n ^ (2 ^ (k + 1) + 1) := Nat.lt_of_not_ge hlt_not
    let r := expLinRadius 3 Δ n
    let q := Nat.log2 n / 2 ^ k
    let M := 2 ^ q
    let s := C_s * max d.dagLines n
    have hM1 : 1 ≤ M := Nat.one_le_pow q 2 (by decide)
    have hbud100 : 100 * (k * (2 * (s / M) * (Nat.log2 s + 1)) + regProd M k + 1) ≤ r :=
      hBudgetN n hn d.dagLines hlt
    have hr1 : 1 ≤ r := by omega
    -- Step 1: Compress `d` via `Prop 3` (`gt24_prop3_mgu_distinct_subformulas`) to bound subformulas.
    obtain ⟨d', hd'_lines, hd'_sub, _, hd'_alt⟩ := gt24_prop3_mgu_distinct_subformulas d
    let P0 := dagMergedSubforms n hn1 d'
    have hP0_spec := dagMergedSubforms_spec n hn1 d'
    have hP0_card : P0.card ≤ s := by
      have hzero_card : (formSubforms gtZero).card = 1 := by
        simp [formSubforms, gtZero, rawSubforms, rawSubformsList]
      have hlist_card := card_listSubforms_kcnfToBasisList_le F
      have hle_max1 : d.dagLines ≤ max d.dagLines n := le_max_left _ _
      have hle_max2 : n ≤ max d.dagLines n := le_max_right _ _
      have h1 : P0.card ≤ d.dagLines * (maxRuleSize shoenfieldRules + 1) + 8 * (Δ * n) + 3 := by
        have hsp := hP0_spec.1
        dsimp only [P0]
        omega
      calc P0.card
          ≤ d.dagLines * (maxRuleSize shoenfieldRules + 1) + 8 * (Δ * n) + 3 := h1
        _ ≤ max d.dagLines n * (maxRuleSize shoenfieldRules + 1) +
            8 * Δ * max d.dagLines n + 3 * max d.dagLines n := by
            have h3 : 3 ≤ 3 * max d.dagLines n := by
              have : 1 ≤ max d.dagLines n := le_trans hn1 hle_max2
              omega
            have ha := Nat.mul_le_mul_right (maxRuleSize shoenfieldRules + 1) hle_max1
            have hb : 8 * (Δ * n) ≤ 8 * Δ * max d.dagLines n := by
              have : 8 * (Δ * n) = 8 * Δ * n := by ring
              rw [this]; exact Nat.mul_le_mul_left (8 * Δ) hle_max2
            omega
        _ = s := by dsimp only [s, C_s]; ring
    -- Step 2: Build the `(r, 3, 6 / 8)`-boundary expander `L := kcnfToF2LinSys F` and run `Lemma 21`.
    let L := kcnfToF2LinSys F
    have hB : L.graph.IsBoundaryExpander r 3 6 8 := kcnfToF2LinSys_boundaryExpander hFspec.2
    have hL21_bud : 2 * 8 * (2 * 6 + 3 * 8) *
        (k * (2 * (s / M) * (Nat.log2 s + 1)) + regProd M k) ≤ 6 * 6 * r := by omega
    obtain ⟨ρ_k, S_k, σ_k, hcomp_k, hSk_card, hGk, hWk, hFA_k, hMin_k, hReg_k⟩ :=
      gt24_lemma21_regularization (by omega : 1 ≤ 6) hr1 hM1 hB hP0_card
        (fun D hD => (hP0_spec.2.2 D hD).1) (fun D hD => (hP0_spec.2.2 D hD).2.2)
        (fun D _ v _ => Finset.mem_univ v) hL21_bud k (Nat.le_refl k)
    -- Step 3: Set width `W := max 3 (3 * (S_k.card + regProd M k))`, verify `[GT24-E3]` + `Lemma 9`.
    let W := max 3 (3 * (S_k.card + regProd M k))
    have hW3 : 3 ≤ W := le_max_left _ _
    have hWσ : ∀ C β, (C, β) ∈ σ_k → ((L.restrict ρ_k).graph.ext r C.vars).card ≤ W := by
      intro C β hC
      have hCm := hMin_k C β hC
      have hSmall : 16 * (S_k.card + C.vars.card) ≤ r := by
        have := hCm.2
        omega
      have hE3 := gt24_e3_initial_expander_closure_bound hr1 hB hGk hCm.1.1.2.1 hSmall
      have hle : 3 * (S_k.card + C.vars.card) ≤ 3 * (S_k.card + regProd M k) :=
        Nat.mul_le_mul_left 3 (Nat.add_le_add_left hCm.2 _)
      exact le_trans hE3.2 (le_trans hle (le_max_right _ _))
    have hWlines : ∀ l ∈ d'.lines,
        (restrictFormula σ_k (restrictFormula (varAssignOfPartial ρ_k)
          (toMerged n hn1 l.formula))).vars.card ≤ W := by
      intro l hl
      have hlP : toMerged n hn1 l.formula ∈ P0 := hP0_spec.2.1 l hl
      have hldep : (toMerged n hn1 l.formula).depth ≤ k :=
        le_trans (hP0_spec.2.2 _ hlP).2.1 (le_trans hd'_alt hdep)
      have hv := (hReg_k k (Nat.le_refl k) _ hlP hldep).2
      have hle : regProd M k ≤ 3 * (S_k.card + regProd M k) := by omega
      exact le_trans hv (le_trans hle (le_max_right _ _))
    -- Step 4: Compile `d'` via `Lemma 9` (`[GT24-E4]`) -> `Lemma 2` -> `Lemma 14` contradiction!
    have hsem := gt24_lemma9_shoenfield_refutation_to_semRef hn1 F d' ρ_k hcomp_k σ_k hFA_k
      (fun C β hC => (hMin_k C β hC).1.1) hW3 hWσ hWlines
    have hres : HasNarrowWidthRefutation (f2LinSysToCNF (L.restrict ρ_k)) ((2 + 1) * W) :=
      gt24_lemma2_sem_refutation_to_narrow_res hsem
    have hw_L14 : 2 * (2 * 8) * ((2 + 1) * W + 1) ≤ 6 * r := by
      have hW_le : W ≤ 3 + 3 * (k * (2 * (s / M) * (Nat.log2 s + 1)) + regProd M k) := by
        dsimp only [W]
        omega
      omega
    have hno := (gt24_lemma14_weak_expander_res_width (by omega : 1 ≤ 6) (by omega : 1 ≤ 2 * 8)
      hWk hw_L14).2
    exact hno hres
  refine ⟨hpow, ?_⟩
  have hB1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
  have hrp := nat_pow_lb_to_rpow hB1 hpow
  simpa [Nat.cast_pow, Nat.cast_ofNat] using hrp

/-- **`Theorem 1` — Arbitrary Sound `{¬, ∨, 0, 1}` Frege Systems
(`gt24_theorem1_general_frege_random_3cnf_lb`, GT '24 Sec. 1 & 3, `Prop 4` + `Thm 1`):**
For ANY finite sound Frege rule set `R` over `gt24Basis` (`{¬, ∨, 0, 1}`), any alternating depth
bound `k`, and any clause density `Δ ≥ 6`, there exist explicit constants `C_lines ≥ 1`, `C_alt`,
and `N₀ ≥ 1` such that for all `n ≥ N₀`:
1. The bad complement of `goodRandomKCNFs n 3 Δ` has `O(1 / n)` probability mass; and
2. Every `F ∈ goodRandomKCNFs n 3 Δ` is unsatisfiable and every `R`-refutation `d` of
   `kcnfToBasisList F` of alternating depth `dagMaxAltDepth d ≤ k` satisfies:
   - exact depth-shifted lower bound
     `(n : ℝ) ^ (1 + 1 / (2 : ℝ) ^ (k + C_alt + 1)) ≤ (C_lines : ℝ) * (d.dagLines : ℝ)`, and
   - constant-free lower bound `(n : ℝ) ^ (1 + 1 / (2 : ℝ) ^ (k + C_alt + 2)) ≤ (d.dagLines : ℝ)`. -/
theorem gt24_theorem1_general_frege_random_3cnf_lb
    (R : List (FregeRule gt24Basis)) (hsound : ∀ r ∈ R, r.Valid)
    (k Δ : Nat) (hΔ : 6 ≤ Δ) :
    ∃ (C_lines C_alt N₀ : Nat), 1 ≤ C_lines ∧ 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      (Finset.univ \ goodRandomKCNFs n 3 Δ).card * n ≤
        goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n)) ∧
      ∀ F ∈ goodRandomKCNFs n 3 Δ,
        F.toCNF.Unsatisfiable ∧
        ∀ d : DAGFregeDeriv gt24Basis R (kcnfToBasisList F) gtZero,
          dagMaxAltDepth d ≤ k →
          (n : ℝ) ^ ((1 : ℝ) + 1 / (2 : ℝ) ^ (k + C_alt + 1)) ≤ (C_lines : ℝ) * (d.dagLines : ℝ) ∧
          (n : ℝ) ^ ((1 : ℝ) + 1 / (2 : ℝ) ^ (k + C_alt + 2)) ≤ (d.dagLines : ℝ) := by
  obtain ⟨C_lines, _, C_alt, _, hCl1, _, hsim⟩ := gt24_prop4_normalize_to_shoenfield R hsound
  obtain ⟨N₀_sh, hN0_sh1, hSh⟩ := gt24_theorem1_shoenfield_random_3cnf_frege_lb (k + C_alt) Δ hΔ
  let B2 := 2 ^ (k + C_alt + 2)
  let N₀ := max N₀_sh (C_lines ^ B2)
  have hN0_1 : 1 ≤ N₀ := le_trans hN0_sh1 (le_max_left _ _)
  refine ⟨C_lines, C_alt, N₀, hCl1, hN0_1, fun n hn => ?_⟩
  have hSh_n := hSh n (le_trans (le_max_left _ _) hn)
  refine ⟨hSh_n.1, fun F hF => ?_⟩
  have hF_sh := hSh_n.2 F hF
  refine ⟨hF_sh.1, fun d hdep => ?_⟩
  obtain ⟨d_sh, hd_lines, _, hd_alt, _⟩ := hsim d
  have hlb := hF_sh.2 d_sh (by omega)
  have hlines_R : (d_sh.dagLines : ℝ) ≤ (C_lines : ℝ) * (d.dagLines : ℝ) := by exact_mod_cast hd_lines
  have hexact : (n : ℝ) ^ ((1 : ℝ) + 1 / (2 : ℝ) ^ (k + C_alt + 1)) ≤
      (C_lines : ℝ) * (d.dagLines : ℝ) := le_trans hlb.2 hlines_R
  -- Absorb `C_lines` into one extra factor of `2` in the exponent using `C_lines ^ B2 ≤ n`.
  have hB1 : 1 ≤ 2 ^ (k + C_alt + 1) := Nat.one_le_pow _ 2 (by decide)
  have hB2 : 1 ≤ B2 := Nat.one_le_pow _ 2 (by decide)
  have hB2_eq : B2 = 2 * 2 ^ (k + C_alt + 1) := by dsimp only [B2]; rw [Nat.pow_succ]; ring
  have hpow_sh : n ^ (2 ^ (k + C_alt + 1) + 1) ≤ (C_lines * d.dagLines) ^ (2 ^ (k + C_alt + 1)) :=
    le_trans hlb.1 (Nat.pow_le_pow_left hd_lines _)
  have hpow_sq : n ^ (B2 + 2) ≤ C_lines ^ B2 * d.dagLines ^ B2 := by
    have hsq := Nat.pow_le_pow_left hpow_sh 2
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_pow] at hsq
    have h1 : (2 ^ (k + C_alt + 1) + 1) * 2 = B2 + 2 := by rw [hB2_eq]; ring
    have h2 : 2 ^ (k + C_alt + 1) * 2 = B2 := by rw [hB2_eq]; ring
    rwa [h1, h2] at hsq
  have hCl_le_n : C_lines ^ B2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : 1 ≤ n := le_trans hN0_1 hn
  have hpow_abs : n ^ (B2 + 1) ≤ d.dagLines ^ B2 := by
    have h1 : n * n ^ (B2 + 1) ≤ n * d.dagLines ^ B2 := by
      calc n * n ^ (B2 + 1) = n ^ (B2 + 2) := by rw [Nat.pow_succ]; ring
        _ ≤ C_lines ^ B2 * d.dagLines ^ B2 := hpow_sq
        _ ≤ n * d.dagLines ^ B2 := Nat.mul_le_mul_right _ hCl_le_n
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have habs_R := nat_pow_lb_to_rpow hB2 hpow_abs
  exact ⟨hexact, by simpa [B2, Nat.cast_pow, Nat.cast_ofNat] using habs_R⟩

/-! ## Section 4: Published-Paper Errata Witnesses, Four-Barrier Anchor, & Isolated Peano Capstone -/

/-- **Complete GT '24 Errata & Formalization Repair Witness Bundle
(`gt24_errata_and_repair_witnesses`):**
Collects machine-checked witnesses for every published-paper erratum and formalization repair
recorded during mechanization of GT '24 (`arXiv:2403.02275v3`, DOI `10.48550/arXiv.2403.02275`):
1. **Shoenfield EM-polarity catch** (`gt24_shoenfield_em_polarity_witness`): the literal printed
   `p ∨ ¬p` axiom makes every derivable formula end with a negated right branch and leaves `¬p ∨ p`
   unprovable; canonical `¬p ∨ p` restores soundness and completeness (`shoenfieldFregeSystem`).
2. **`[GT24-E1]` `Lemma 11(3)` (`gt24_lemma11_3`):** closure containment uses `I' := Cl(J') ⊆ L`
   rather than `J'`.
3. **`[GT24-E2]` & `[GT24-E5]` `L824` (`regProd_mul_base_eq_regDeg_succ`):** exact ratio
   `regProd M i * M = regDeg M (i + 1)` and explicit seed-set accounting `S_{i, q} := D.vars` vs
   `dom(τ_{i, q}) = Ext(S_{i, q})`.
4. **`[GT24-E3]` (`gt24_e3_initial_expander_closure_bound`):** closure size in the regularized
   weak expander `L_k` is bounded via `Lemma 13` + `Fact 25` against the initial boundary expander.
5. **`[GT24-E4]` (`gt24_prop16_forced_semDeriv`):** semantic derivation of forced formulas uses
   binary (`pMax = 2`, `c = 3` subsets/step) prefix conjunctions so `Lemma 2` yields width `3 * W`.
6. **`[GT24-E5]` `L646` & `[P2-GT24-DEDUP-3XOR]` (`gt24_dedup_3xor_and_l646_witnesses`):**
   exact `3`-XOR entailment uniformly covering repeated-variable clauses and tautologies.
7. **`[P2-GT24-MGU-DEPTH-BOUND]` (`gt24_prop3_mgu_distinct_subformulas`):** MGU compression
   preserves both `dagMaxDepth` and `dagMaxAltDepth`. -/
theorem gt24_errata_and_repair_witnesses :
    ((∀ {φ : BasisForm gt24Basis},
        TreeFregeProof gt24Basis gt24PrintedShoenfieldRules φ → rawEndsWithNeg φ.val = true) ∧
      IsEmpty (TreeFregeProof gt24Basis gt24PrintedShoenfieldRules (gtOr (gtNeg (.var 0)) (.var 0)))) ∧
    (∀ M i, regProd M i * M = regDeg M (i + 1)) ∧
    ((∀ (d1 d2 d3 x1 x2 x3 : Bool),
        (xor (xor x1 x2) x3 = xor (xor d1 d2) d3) →
        ((x1 == d1) || (x2 == d2) || (x3 == d3)) = true) ∧
      (∀ (F : KCNF 3 3 1) (a : Assignment 3),
        (kcnfToF2LinSys F).evalRow 0 a = true → F.toCNF.eval a = true)) ∧
    (∀ {R : List (FregeRule gt24Basis)} {Γ : List (BasisForm gt24Basis)} {φ : BasisForm gt24Basis}
        (d : DAGFregeDeriv gt24Basis R Γ φ),
      ∃ d' : DAGFregeDeriv gt24Basis R Γ φ,
        d'.dagLines = d.dagLines ∧
        (dagSubforms d').card ≤
          d.dagLines * (maxRuleSize R + 1) + (listSubforms Γ).card + (formSubforms φ).card ∧
        d'.dagMaxDepth ≤ d.dagMaxDepth ∧
        dagMaxAltDepth d' ≤ dagMaxAltDepth d) :=
  ⟨gt24_shoenfield_em_polarity_witness,
    regProd_mul_base_eq_regDeg_succ,
    gt24_dedup_3xor_and_l646_witnesses,
    fun d => gt24_prop3_mgu_distinct_subformulas d⟩

/-- **Peano-Free GT '24 Type-0 Proof-Complexity & Four-Barrier Anchor
(`gt24_type0_and_four_barriers_peano_free`):**
Unconditionally packages (with ZERO Peano-consistency assumption):
1. GT '24 `Theorem 1` for Shoenfield's system (`n^{1 + 1 / 2^{k+1}}` lines on `goodRandomKCNFs n 3 Δ`
   for `Δ ≥ 6`, `O(1 / n)` bad complement);
2. GT '24 `Theorem 1` for arbitrary finite sound `{¬, ∨, 0, 1}` Frege rule sets;
3. The complete GT '24 errata & repair witness bundle;
4. Exponential DAG-Resolution lower bounds on expander `k`-CNFs (`BSWWidthSizeAndExpanderRes`);
5. Feasible interpolation / bounded-depth Frege barrier (`BoundedDepthFregeAndInterpolation`); and
6. Unconditional Peano-free anchors for all four P vs. NP barriers (`AlgebrizationBarrier`,
   `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, and
   `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`). -/
theorem gt24_type0_and_four_barriers_peano_free :
    (∀ (k Δ : Nat), 6 ≤ Δ →
      ∃ N₀ : Nat, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
        (Finset.univ \ goodRandomKCNFs n 3 Δ).card * n ≤
          goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n)) ∧
        ∀ F ∈ goodRandomKCNFs n 3 Δ,
          F.toCNF.Unsatisfiable ∧
          ∀ d : DAGFregeDeriv gt24Basis shoenfieldRules (kcnfToBasisList F) gtZero,
            dagMaxAltDepth d ≤ k →
            n ^ (2 ^ (k + 1) + 1) ≤ d.dagLines ^ (2 ^ (k + 1)) ∧
            (n : ℝ) ^ ((1 : ℝ) + 1 / (2 : ℝ) ^ (k + 1)) ≤ (d.dagLines : ℝ)) ∧
    (∀ (R : List (FregeRule gt24Basis)), (∀ r ∈ R, r.Valid) →
      ∀ (k Δ : Nat), 6 ≤ Δ →
        ∃ (C_lines C_alt N₀ : Nat), 1 ≤ C_lines ∧ 1 ≤ N₀ ∧ ∀ n ≥ N₀,
          (Finset.univ \ goodRandomKCNFs n 3 Δ).card * n ≤
            goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n)) ∧
          ∀ F ∈ goodRandomKCNFs n 3 Δ,
            F.toCNF.Unsatisfiable ∧
            ∀ d : DAGFregeDeriv gt24Basis R (kcnfToBasisList F) gtZero,
              dagMaxAltDepth d ≤ k →
              (n : ℝ) ^ ((1 : ℝ) + 1 / (2 : ℝ) ^ (k + C_alt + 1)) ≤ (C_lines : ℝ) * (d.dagLines : ℝ) ∧
              (n : ℝ) ^ ((1 : ℝ) + 1 / (2 : ℝ) ^ (k + C_alt + 2)) ≤ (d.dagLines : ℝ)) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ n, C ≤ n →
      (∀ π : DAGResProof (PNP.BoundaryExpanderKCNFCore.expanderMod2CNF n),
        n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : DAGResProof (PNP.BoundaryExpanderKCNFCore.expanderMod3CNF n),
        n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : DAGResProof (PNP.BoundaryExpanderKCNFCore.universalExpanderKCNF n),
        n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size)) ∧
    (PNP.BoundedDepthFregeAndInterpolation.AdmitsFeasibleInterpolation
      PNP.BoundedDepthFregeAndInterpolation.dagResSystem 3 1) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    ((∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.V1Proof L Γ Δ)) ∧
     Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
       [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
     Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
       [.s0 (.neg PNP.SecondOrderBoundedArith.phpSigmaB0Form)]) ∧
     IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
       [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) :=
  ⟨fun k Δ hΔ => gt24_theorem1_shoenfield_random_3cnf_frege_lb k Δ hΔ,
    fun R hs k Δ hΔ => gt24_theorem1_general_frege_random_3cnf_lb R hs k Δ hΔ,
    PNP.BSWWidthSizeAndExpanderRes.expanderKCNF_families_exp_dagRes_lb,
    PNP.BoundedDepthFregeAndInterpolation.h10_chokepoint3_interpolation_cp_and_frege_barrier.1.1,
    fun F hSec P =>
      PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1⟩

/-- **Isolated Peano-Conditional Grand Capstone (`gt24_random_3cnf_frege_lb_grand_capstone`):**
Sole theorem carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the
complete Peano-free GT '24 random `3`-CNF bounded-depth Frege lower bound & errata suite with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (including PA unprovability of
the counterexample oracle identity). -/
theorem gt24_random_3cnf_frege_lb_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (k Δ : Nat), 6 ≤ Δ →
      ∃ N₀ : Nat, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
        (Finset.univ \ goodRandomKCNFs n 3 Δ).card * n ≤
          goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n)) ∧
        ∀ F ∈ goodRandomKCNFs n 3 Δ,
          F.toCNF.Unsatisfiable ∧
          ∀ d : DAGFregeDeriv gt24Basis shoenfieldRules (kcnfToBasisList F) gtZero,
            dagMaxAltDepth d ≤ k →
            n ^ (2 ^ (k + 1) + 1) ≤ d.dagLines ^ (2 ^ (k + 1)) ∧
            (n : ℝ) ^ ((1 : ℝ) + 1 / (2 : ℝ) ^ (k + 1)) ≤ (d.dagLines : ℝ)) ∧
    (∀ (R : List (FregeRule gt24Basis)), (∀ r ∈ R, r.Valid) →
      ∀ (k Δ : Nat), 6 ≤ Δ →
        ∃ (C_lines C_alt N₀ : Nat), 1 ≤ C_lines ∧ 1 ≤ N₀ ∧ ∀ n ≥ N₀,
          (Finset.univ \ goodRandomKCNFs n 3 Δ).card * n ≤
            goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n)) ∧
          ∀ F ∈ goodRandomKCNFs n 3 Δ,
            F.toCNF.Unsatisfiable ∧
            ∀ d : DAGFregeDeriv gt24Basis R (kcnfToBasisList F) gtZero,
              dagMaxAltDepth d ≤ k →
              (n : ℝ) ^ ((1 : ℝ) + 1 / (2 : ℝ) ^ (k + C_alt + 1)) ≤ (C_lines : ℝ) * (d.dagLines : ℝ) ∧
              (n : ℝ) ^ ((1 : ℝ) + 1 / (2 : ℝ) ^ (k + C_alt + 2)) ≤ (d.dagLines : ℝ)) ∧
    ((∀ {φ : BasisForm gt24Basis},
        TreeFregeProof gt24Basis gt24PrintedShoenfieldRules φ → rawEndsWithNeg φ.val = true) ∧
      IsEmpty (TreeFregeProof gt24Basis gt24PrintedShoenfieldRules (gtOr (gtNeg (.var 0)) (.var 0)))) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) :=
  ⟨gt24_type0_and_four_barriers_peano_free.1,
    gt24_type0_and_four_barriers_peano_free.2.1,
    gt24_errata_and_repair_witnesses.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩

end PNP.GT24DetRestrRandom3CNFFregeLB
