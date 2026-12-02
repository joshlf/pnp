/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneSequentMLKCore

/-!
# Constructive Batcher Sorting Networks & Divide-and-Conquer Monotone Threshold Proofs in `MLK` / `MEF`

This module constructs both the Batcher bitonic sorting network (`O(n log² n)` comparators,
`O(log² n)` depth) and the recursive divide-and-conquer monotone threshold formulas `divConqTH`
and proves all Atserias–Galesi–Pudlák (*J. Comput. System Sci.* 65(4):626–638, 2002,
`doi:10.1016/S0022-0000(02)00020-X`; preliminary *CCC 2001* / *ECCC* TR00-087) threshold and
slice-duality axioms constructively inside pure `MLK` and polynomial-size `MEF`.

## Main Components

1. **Budgeted Monotone Sequent Calculus (`MLKDerives`):**
   - Prefix-preserving budgeted derivability `MLKDerives hyps avail w target steps` for `MLK`,
     with every monotone rule (`hyp`, `ax`, `botL`, `topR`, `struct`, `andL1`, `andL2`, `andR`,
     `orL`, `orR1`, `orR2`, `cut`, `chain`, `toMLKDeriv`) and derived rules for `bigOr`
     (`bigOrL`, `bigOrR`).

2. **Constructive Batcher Bitonic Sorting Network (`batcherSortNet`):**
   - 100% monotone comparator `(a, b) ↦ (a ∧ b, a ∨ b)` on Boolean vectors of length `2 ^ r`,
     bitonic merge (`batcherMergeNet`, depth `r`, `r * 2^(r-1)` comparators), and full bitonic
     sort (`batcherSortNet`, depth `r * (r + 1) / 2`, `≤ r * (r + 1) * 2 ^ r` comparators).
   - Proves the **0–1 Sorting Principle** (`batcherSort_sorted`, `batcherSort_count_true`) and
     **Exact Threshold Semantics** (`batcherSort_out_iff_card_ge`): the `k`-th output (counting
     from the high end) equals `true` iff at least `k + 1` inputs are `true`.

3. **Divide-and-Conquer Monotone Threshold Formulas (`divConqTH`):**
   - For a height-`h` binary tree of leaves (`2 ^ h` inputs starting at offset `off`, padded with
     `⊥` above `n`), `divConqTH n h off k` is defined recursively:
     * `h = 0`: `k = 0 ↦ ⊤`, `k = 1 ↦ leaf(off)`, `k ≥ 2 ↦ ⊥`;
     * `h + 1`: `⋁_{i = 0}^{min(k, 2^h)} (divConqTH n h off i ∧ divConqTH n h (off + 2^h) (k - i))`.
   - Proves exact threshold semantics (`eval_divConqTH_iff_count_ge`), exact `O(log² n)` binary
     formula depth (`depth_divConqTH_le`), and quasi-polynomial formula size
     `≤ (2 ^ (h + 2)) ^ (h + 1)` (`size_divConqTH_le`).
   - Also defines the single-variable punctured threshold `divConqTHDel n h off idx k` (replacing
     leaf `idx` by `⊥`, corresponding to `TH_k(x_{-idx})`) with matching semantics and size bounds.

4. **Constructive `MLK` Proofs of All AGP Threshold & Slice-Duality Axioms:**
   - **Boundary axioms:** `⊢ divConqTH n h off 0` (`mlk_th_zero`) and
     `divConqTH n h off k ⊢` for `2 ^ h < k` (`mlk_th_gt`).
   - **Monotonicity:** `divConqTH n h off (k + 1) ⊢ divConqTH n h off k` (`mlk_th_mono`).
   - **Slice-Negation Duality (the engine of AGP 2002):**
     * `x_i, TH_k(x_{-i}) ⊢ TH_{k+1}(x)` (`mlk_slice_duality_pos`),
     * `TH_{k+1}(x) ⊢ x_i, TH_{k+1}(x_{-i})` (`mlk_slice_duality_neg`),
     * plus `TH_k(x_{-i}) ⊢ TH_k(x)` and `x_i, TH_k(x) ⊢ ...` derived in `poly(2^h)` `MLK` lines
       by induction along the single height-`h` root-to-leaf path of `i`!

5. **Polynomial-Size `MEF` Circuit Encoding of Shared `divConqTH` Thresholds (`thCircuitTable`):**
   - Shares every `divConqTH` subnode (and every single-index punctured node `TH_k(x_{-i})`) via
     acyclic monotone extension variables `e_u ↔ A_u ∧ B_u` / `e_u ↔ A_u ∨ B_u` over `O(m² log m)`
     gates (strictly polynomial in `n`!), and proves all AGP boundary, monotonicity, and
     slice-duality axioms directly in `MEF` in strictly polynomial lines and polynomial symbol size!
-/

namespace PNP.BatcherMonotoneThreshold

open PNP.MonotoneSequentMLK

/-! ## Section 1: Budgeted Monotone Sequent Calculus (`MLKDerives`) -/

/-- Budgeted `MLK` derivability: every valid `MLKBuilder hyps` whose trace contains all sequents
in `avail` extends by appending at most `steps` steps (each of sequent size `≤ w`) to a builder
whose trace contains `target`. -/
def MLKDerives (hyps avail : List MonoSequent) (w : Nat) (target : MonoSequent)
    (steps : Nat) : Prop :=
  ∀ b : MLKBuilder hyps,
    (∀ S ∈ avail, S ∈ b.trace) →
    ∃ b' : MLKBuilder hyps,
      target ∈ b'.trace ∧
      b'.steps.length ≤ b.steps.length + steps ∧
      (∃ extra : List MLKStep, b'.steps = b.steps ++ extra) ∧
      (∀ k, b.steps.length ≤ k → k < b'.steps.length →
        (b'.trace.getD k ⟨[], []⟩).size ≤ w)

namespace MLKDerives

private theorem prefix_mem {hyps : List MonoSequent} {b b' : MLKBuilder hyps}
    (hpref : ∃ extra : List MLKStep, b'.steps = b.steps ++ extra) {S : MonoSequent}
    (hS : S ∈ b.trace) : S ∈ b'.trace := by
  obtain ⟨extra, heq⟩ := hpref
  dsimp only [MLKBuilder.trace] at hS ⊢
  rw [heq, mlkRun_append, mlkRun_eq_append_map]
  exact List.mem_append_left _ hS

private theorem prefix_getElem? {hyps : List MonoSequent} {b b' : MLKBuilder hyps}
    (hpref : ∃ extra : List MLKStep, b'.steps = b.steps ++ extra) {k : Nat}
    (hk : k < b.steps.length) : b'.trace[k]? = b.trace[k]? := by
  obtain ⟨extra, heq⟩ := hpref
  dsimp only [MLKBuilder.trace]
  rw [heq, mlkRun_append, mlkRun_eq_append_map, List.getElem?_append_left]
  rw [mlkRun_length, List.length_nil, Nat.zero_add]
  exact hk

private theorem prefix_trans {hyps : List MonoSequent} {b b₁ b₂ : MLKBuilder hyps}
    (h₁ : ∃ e₁ : List MLKStep, b₁.steps = b.steps ++ e₁)
    (h₂ : ∃ e₂ : List MLKStep, b₂.steps = b₁.steps ++ e₂) :
    ∃ e : List MLKStep, b₂.steps = b.steps ++ e := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  exact ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩

private theorem exists_index_of_mem {α : Type} {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ i : Nat, xs[i]? = some x := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨0, rfl⟩
      · obtain ⟨i, hi⟩ := ih h'
        exact ⟨i + 1, hi⟩

private theorem push_one {hyps : List MonoSequent} (b : MLKBuilder hyps) (s : MLKStep)
    (hv : s.isValid hyps b.trace = true) {w : Nat} (hsz : s.sequent.size ≤ w) :
    ∃ b' : MLKBuilder hyps,
      s.sequent ∈ b'.trace ∧
      b'.steps.length ≤ b.steps.length + 1 ∧
      (∃ extra : List MLKStep, b'.steps = b.steps ++ extra) ∧
      (∀ k, b.steps.length ≤ k → k < b'.steps.length →
        (b'.trace.getD k ⟨[], []⟩).size ≤ w) := by
  refine ⟨b.push s hv, ?_, ?_, ⟨[s], rfl⟩, ?_⟩
  · rw [b.push_trace s hv]; exact List.mem_append_right _ List.mem_cons_self
  · simp
  · intro k hk1 hk2
    rw [b.push_length] at hk2
    have hkeq : k = b.steps.length := by omega
    subst hkeq
    rw [List.getD_eq_getElem?_getD, b.push_getElem?_new s hv, Option.getD_some]
    exact hsz

/-- Monotonicity of `MLKDerives` in width and step budgets. -/
theorem mono {hyps avail : List MonoSequent} {w w' k k' : Nat} {S : MonoSequent}
    (h : MLKDerives hyps avail w S k) (hw : w ≤ w') (hk : k ≤ k') :
    MLKDerives hyps avail w' S k' := by
  intro b hb
  obtain ⟨b', hm, hl, hp, hs⟩ := h b hb
  exact ⟨b', hm, by omega, hp, fun j hj1 hj2 => Nat.le_trans (hs j hj1 hj2) hw⟩

/-- Weakening available sequents `avail₁ ⊆ avail₂`. -/
theorem mono_avail {hyps avail₁ avail₂ : List MonoSequent} {w k : Nat} {S : MonoSequent}
    (h : MLKDerives hyps avail₁ w S k) (hsub : ∀ T ∈ avail₁, T ∈ avail₂) :
    MLKDerives hyps avail₂ w S k :=
  fun b hb => h b (fun T hT => hb T (hsub T hT))

/-- A sequent already in `avail` is derivable in `0` steps. -/
theorem of_mem {hyps avail : List MonoSequent} {w : Nat} {S : MonoSequent}
    (hm : S ∈ avail) : MLKDerives hyps avail w S 0 := by
  intro b hb
  exact ⟨b, hb S hm, Nat.le_refl _, ⟨[], by simp⟩, fun k hk1 hk2 => by omega⟩

/-- Chain two `MLKDerives` proofs sequentially. -/
theorem chain {hyps avail : List MonoSequent} {w k₁ k₂ : Nat} {S₁ S₂ : MonoSequent}
    (h₁ : MLKDerives hyps avail w S₁ k₁)
    (h₂ : MLKDerives hyps (S₁ :: avail) w S₂ k₂) :
    MLKDerives hyps avail w S₂ (k₁ + k₂) := by
  intro b hb
  obtain ⟨b₁, hm₁, hl₁, hp₁, hs₁⟩ := h₁ b hb
  obtain ⟨b₂, hm₂, hl₂, hp₂, hs₂⟩ := h₂ b₁ (fun T hT =>
    (List.mem_cons.mp hT).elim (fun h => h ▸ hm₁) (fun h => prefix_mem hp₁ (hb T h)))
  refine ⟨b₂, hm₂, by omega, prefix_trans hp₁ hp₂, fun k hk1 hk2 => ?_⟩
  by_cases hlt : k < b₁.steps.length
  · rw [List.getD_eq_getElem?_getD, prefix_getElem? hp₂ hlt, ← List.getD_eq_getElem?_getD]
    exact hs₁ k hk1 hlt
  · exact hs₂ k (by omega) hk2

/-- Hypothesis rule in `MLKDerives`. -/
theorem hyp {hyps avail : List MonoSequent} {w : Nat} {S : MonoSequent}
    (hm : S ∈ hyps) (hw : S.size ≤ w) : MLKDerives hyps avail w S 1 :=
  fun b _ => push_one b (.hyp S) (decide_eq_true hm) hw

/-- Identity axiom `φ ⊢ φ` in `MLKDerives`. -/
theorem ax {hyps avail : List MonoSequent} {w : Nat} (φ : MonoForm)
    (hw : (⟨[φ], [φ]⟩ : MonoSequent).size ≤ w) : MLKDerives hyps avail w ⟨[φ], [φ]⟩ 1 :=
  fun b _ => push_one b (.ax φ) rfl hw

/-- Falsum-left axiom `⊥ ⊢` in `MLKDerives`. -/
theorem botL {hyps avail : List MonoSequent} {w : Nat}
    (hw : (⟨[.bot], []⟩ : MonoSequent).size ≤ w) : MLKDerives hyps avail w ⟨[.bot], []⟩ 1 :=
  fun b _ => push_one b .botL rfl hw

/-- Verum-right axiom `⊢ ⊤` in `MLKDerives`. -/
theorem topR {hyps avail : List MonoSequent} {w : Nat}
    (hw : (⟨[], [.top]⟩ : MonoSequent).size ≤ w) : MLKDerives hyps avail w ⟨[], [.top]⟩ 1 :=
  fun b _ => push_one b .topR rfl hw

/-- Structural rule (weakening/contraction/exchange) in `MLKDerives`. -/
theorem struct {hyps avail : List MonoSequent} {w k : Nat} {S : MonoSequent}
    {Γ' Δ' : List MonoForm} (h : MLKDerives hyps avail w S k)
    (hl : ∀ φ ∈ S.lhs, φ ∈ Γ') (hr : ∀ ψ ∈ S.rhs, ψ ∈ Δ')
    (hw : (⟨Γ', Δ'⟩ : MonoSequent).size ≤ w) :
    MLKDerives hyps avail w ⟨Γ', Δ'⟩ (k + 1) := by
  refine chain h (fun b hb => ?_)
  obtain ⟨i, hi⟩ := exists_index_of_mem (hb S List.mem_cons_self)
  refine push_one b (.struct i Γ' Δ') ?_ hw
  simp only [MLKStep.isValid, hi, Bool.and_eq_true, listSubset_eq_true_iff]
  exact ⟨hl, hr⟩

/-- `∧L1` rule in `MLKDerives`. -/
theorem andL1 {hyps avail : List MonoSequent} {w k : Nat} {φ ψ : MonoForm}
    {Γ Δ : List MonoForm} (h : MLKDerives hyps avail w ⟨φ :: Γ, Δ⟩ k)
    (hw : (⟨.and φ ψ :: Γ, Δ⟩ : MonoSequent).size ≤ w) :
    MLKDerives hyps avail w ⟨.and φ ψ :: Γ, Δ⟩ (k + 1) := by
  refine chain h (fun b hb => ?_)
  obtain ⟨i, hi⟩ := exists_index_of_mem (hb ⟨φ :: Γ, Δ⟩ List.mem_cons_self)
  exact push_one b (.andL1 i φ ψ Γ Δ) (decide_eq_true hi) hw

/-- `∧L2` rule in `MLKDerives`. -/
theorem andL2 {hyps avail : List MonoSequent} {w k : Nat} {φ ψ : MonoForm}
    {Γ Δ : List MonoForm} (h : MLKDerives hyps avail w ⟨ψ :: Γ, Δ⟩ k)
    (hw : (⟨.and φ ψ :: Γ, Δ⟩ : MonoSequent).size ≤ w) :
    MLKDerives hyps avail w ⟨.and φ ψ :: Γ, Δ⟩ (k + 1) := by
  refine chain h (fun b hb => ?_)
  obtain ⟨i, hi⟩ := exists_index_of_mem (hb ⟨ψ :: Γ, Δ⟩ List.mem_cons_self)
  exact push_one b (.andL2 i φ ψ Γ Δ) (decide_eq_true hi) hw

/-- `∧R` rule in `MLKDerives`. -/
theorem andR {hyps avail : List MonoSequent} {w k₁ k₂ : Nat} {φ ψ : MonoForm}
    {Γ Δ : List MonoForm}
    (h₁ : MLKDerives hyps avail w ⟨Γ, φ :: Δ⟩ k₁)
    (h₂ : MLKDerives hyps avail w ⟨Γ, ψ :: Δ⟩ k₂)
    (hw : (⟨Γ, .and φ ψ :: Δ⟩ : MonoSequent).size ≤ w) :
    MLKDerives hyps avail w ⟨Γ, .and φ ψ :: Δ⟩ (k₁ + k₂ + 1) := by
  intro b hb
  obtain ⟨b₁, hm₁, hl₁, hp₁, hs₁⟩ := h₁ b hb
  obtain ⟨b₂, hm₂, hl₂, hp₂, hs₂⟩ := h₂ b₁ (fun T hT => prefix_mem hp₁ (hb T hT))
  obtain ⟨i, hi⟩ := exists_index_of_mem (prefix_mem hp₂ hm₁)
  obtain ⟨j, hj⟩ := exists_index_of_mem hm₂
  have hv : (MLKStep.andR i j φ ψ Γ Δ).isValid hyps b₂.trace = true := by
    simp [MLKStep.isValid, hi, hj]
  obtain ⟨b₃, hm₃, hl₃, hp₃, hs₃⟩ := push_one b₂ (.andR i j φ ψ Γ Δ) hv hw
  refine ⟨b₃, hm₃, by omega, prefix_trans (prefix_trans hp₁ hp₂) hp₃, fun k hk1 hk2 => ?_⟩
  by_cases hlt1 : k < b₁.steps.length
  · rw [List.getD_eq_getElem?_getD, prefix_getElem? (prefix_trans hp₂ hp₃) hlt1,
      ← List.getD_eq_getElem?_getD]
    exact hs₁ k hk1 hlt1
  · by_cases hlt2 : k < b₂.steps.length
    · rw [List.getD_eq_getElem?_getD, prefix_getElem? hp₃ hlt2, ← List.getD_eq_getElem?_getD]
      exact hs₂ k (by omega) hlt2
    · exact hs₃ k (by omega) hk2

/-- `∨L` rule in `MLKDerives`. -/
theorem orL {hyps avail : List MonoSequent} {w k₁ k₂ : Nat} {φ ψ : MonoForm}
    {Γ Δ : List MonoForm}
    (h₁ : MLKDerives hyps avail w ⟨φ :: Γ, Δ⟩ k₁)
    (h₂ : MLKDerives hyps avail w ⟨ψ :: Γ, Δ⟩ k₂)
    (hw : (⟨.or φ ψ :: Γ, Δ⟩ : MonoSequent).size ≤ w) :
    MLKDerives hyps avail w ⟨.or φ ψ :: Γ, Δ⟩ (k₁ + k₂ + 1) := by
  intro b hb
  obtain ⟨b₁, hm₁, hl₁, hp₁, hs₁⟩ := h₁ b hb
  obtain ⟨b₂, hm₂, hl₂, hp₂, hs₂⟩ := h₂ b₁ (fun T hT => prefix_mem hp₁ (hb T hT))
  obtain ⟨i, hi⟩ := exists_index_of_mem (prefix_mem hp₂ hm₁)
  obtain ⟨j, hj⟩ := exists_index_of_mem hm₂
  have hv : (MLKStep.orL i j φ ψ Γ Δ).isValid hyps b₂.trace = true := by
    simp [MLKStep.isValid, hi, hj]
  obtain ⟨b₃, hm₃, hl₃, hp₃, hs₃⟩ := push_one b₂ (.orL i j φ ψ Γ Δ) hv hw
  refine ⟨b₃, hm₃, by omega, prefix_trans (prefix_trans hp₁ hp₂) hp₃, fun k hk1 hk2 => ?_⟩
  by_cases hlt1 : k < b₁.steps.length
  · rw [List.getD_eq_getElem?_getD, prefix_getElem? (prefix_trans hp₂ hp₃) hlt1,
      ← List.getD_eq_getElem?_getD]
    exact hs₁ k hk1 hlt1
  · by_cases hlt2 : k < b₂.steps.length
    · rw [List.getD_eq_getElem?_getD, prefix_getElem? hp₃ hlt2, ← List.getD_eq_getElem?_getD]
      exact hs₂ k (by omega) hlt2
    · exact hs₃ k (by omega) hk2

/-- `∨R1` rule in `MLKDerives`. -/
theorem orR1 {hyps avail : List MonoSequent} {w k : Nat} {φ ψ : MonoForm}
    {Γ Δ : List MonoForm} (h : MLKDerives hyps avail w ⟨Γ, φ :: Δ⟩ k)
    (hw : (⟨Γ, .or φ ψ :: Δ⟩ : MonoSequent).size ≤ w) :
    MLKDerives hyps avail w ⟨Γ, .or φ ψ :: Δ⟩ (k + 1) := by
  refine chain h (fun b hb => ?_)
  obtain ⟨i, hi⟩ := exists_index_of_mem (hb ⟨Γ, φ :: Δ⟩ List.mem_cons_self)
  exact push_one b (.orR1 i φ ψ Γ Δ) (decide_eq_true hi) hw

/-- `∨R2` rule in `MLKDerives`. -/
theorem orR2 {hyps avail : List MonoSequent} {w k : Nat} {φ ψ : MonoForm}
    {Γ Δ : List MonoForm} (h : MLKDerives hyps avail w ⟨Γ, ψ :: Δ⟩ k)
    (hw : (⟨Γ, .or φ ψ :: Δ⟩ : MonoSequent).size ≤ w) :
    MLKDerives hyps avail w ⟨Γ, .or φ ψ :: Δ⟩ (k + 1) := by
  refine chain h (fun b hb => ?_)
  obtain ⟨i, hi⟩ := exists_index_of_mem (hb ⟨Γ, ψ :: Δ⟩ List.mem_cons_self)
  exact push_one b (.orR2 i φ ψ Γ Δ) (decide_eq_true hi) hw

/-- Monotone `cut` rule in `MLKDerives`. -/
theorem cut {hyps avail : List MonoSequent} {w k₁ k₂ : Nat} (φ : MonoForm)
    {Γ Δ : List MonoForm}
    (h₁ : MLKDerives hyps avail w ⟨Γ, φ :: Δ⟩ k₁)
    (h₂ : MLKDerives hyps avail w ⟨φ :: Γ, Δ⟩ k₂)
    (hw : (⟨Γ, Δ⟩ : MonoSequent).size ≤ w) :
    MLKDerives hyps avail w ⟨Γ, Δ⟩ (k₁ + k₂ + 1) := by
  intro b hb
  obtain ⟨b₁, hm₁, hl₁, hp₁, hs₁⟩ := h₁ b hb
  obtain ⟨b₂, hm₂, hl₂, hp₂, hs₂⟩ := h₂ b₁ (fun T hT => prefix_mem hp₁ (hb T hT))
  obtain ⟨i, hi⟩ := exists_index_of_mem (prefix_mem hp₂ hm₁)
  obtain ⟨j, hj⟩ := exists_index_of_mem hm₂
  have hv : (MLKStep.cut i j φ Γ Δ).isValid hyps b₂.trace = true := by
    simp [MLKStep.isValid, hi, hj]
  obtain ⟨b₃, hm₃, hl₃, hp₃, hs₃⟩ := push_one b₂ (.cut i j φ Γ Δ) hv hw
  refine ⟨b₃, hm₃, by omega, prefix_trans (prefix_trans hp₁ hp₂) hp₃, fun k hk1 hk2 => ?_⟩
  by_cases hlt1 : k < b₁.steps.length
  · rw [List.getD_eq_getElem?_getD, prefix_getElem? (prefix_trans hp₂ hp₃) hlt1,
      ← List.getD_eq_getElem?_getD]
    exact hs₁ k hk1 hlt1
  · by_cases hlt2 : k < b₂.steps.length
    · rw [List.getD_eq_getElem?_getD, prefix_getElem? hp₃ hlt2, ← List.getD_eq_getElem?_getD]
      exact hs₂ k (by omega) hlt2
    · exact hs₃ k (by omega) hk2

/-- Extract a concrete `MLKDeriv hyps target` with explicit line and symbol-size bounds from
`MLKDerives hyps [] w target k`. -/
theorem toMLKDeriv {hyps : List MonoSequent} {w k : Nat} {target : MonoSequent}
    (h : MLKDerives hyps [] w target k) (hw : target.size ≤ w) :
    ∃ π : MLKDeriv hyps target,
      π.lineCount ≤ k + 1 ∧ π.symbolSize ≤ (k + 1) * w + 1 := by
  obtain ⟨b₀, hm₀, hlen₀, _, hsz₀⟩ := h (MLKBuilder.empty hyps) (fun _ hx => nomatch hx)
  obtain ⟨i₀, hi₀⟩ := exists_index_of_mem hm₀
  have hv₀ : (MLKStep.struct i₀ target.lhs target.rhs).isValid hyps b₀.trace = true := by
    simp only [MLKStep.isValid, hi₀, Bool.and_eq_true, listSubset_eq_true_iff]
    exact ⟨fun _ hx => hx, fun _ hx => hx⟩
  let bf := b₀.push (.struct i₀ target.lhs target.rhs) hv₀
  have hne : bf.steps ≠ [] := by
    intro heq
    have hlenf : bf.steps.length = b₀.steps.length + 1 := by simp [bf]
    rw [heq] at hlenf; simp at hlenf
  have hlast : bf.trace[bf.steps.length - 1]? = some target := by
    have hlenf : bf.steps.length - 1 = b₀.steps.length := by simp [bf]
    rw [hlenf]
    exact b₀.push_getElem?_new (.struct i₀ target.lhs target.rhs) hv₀
  let π : MLKDeriv hyps target := bf.finish hne hlast
  have hlc : π.lineCount ≤ k + 1 := by
    dsimp only [π, MLKBuilder.finish, MLKDeriv.lineCount, bf]
    simp only [MLKBuilder.push_length, MLKBuilder.empty, List.length_nil, Nat.zero_add] at hlen₀ ⊢
    omega
  have hmax : ∀ S ∈ mlkRun [] π.steps, S.size ≤ w := by
    intro S hS
    obtain ⟨j, hj⟩ := exists_index_of_mem hS
    have hjlt : j < bf.steps.length := by
      have hlen : j < (mlkRun [] π.steps).length := by
        by_contra hge
        let tr := mlkRun [] π.steps
        have hnone : tr[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
        rw [hnone] at hj; cases hj
      simpa [π, MLKBuilder.finish, mlkRun_length] using hlen
    by_cases hjb : j < b₀.steps.length
    · have hget := hsz₀ j (Nat.zero_le _) hjb
      have hsame : bf.trace[j]? = b₀.trace[j]? := b₀.push_getElem?_old _ hv₀ hjb
      have hj' : bf.trace[j]? = some S := hj
      rw [hsame] at hj'
      rw [List.getD_eq_getElem?_getD, hj', Option.getD_some] at hget
      exact hget
    · have hjeq : j = b₀.steps.length := by
        simp only [bf, MLKBuilder.push_length] at hjlt; omega
      subst hjeq
      have hnew := b₀.push_getElem?_new (.struct i₀ target.lhs target.rhs) hv₀
      have hj' : bf.trace[b₀.steps.length]? = some S := hj
      rw [hnew, Option.some.injEq] at hj'
      subst hj'
      exact hw
  have hsym : π.symbolSize ≤ (k + 1) * w + 1 := by
    have h1 := π.symbolSize_le_of_bound w hmax
    have h2 : π.lineCount * w ≤ (k + 1) * w := Nat.mul_le_mul_right w hlc
    omega
  exact ⟨π, hlc, hsym⟩

/-- Derived `bigOr`-right rule: if `φ ∈ fs` and `Γ ⊢ φ, Δ` is derivable in `k` steps, then
`Γ ⊢ bigOr fs, Δ` is derivable in `k + fs.length` steps. -/
theorem bigOrR {hyps avail : List MonoSequent} {w k : Nat} {Γ Δ : List MonoForm} {φ : MonoForm} :
    ∀ fs : List MonoForm, φ ∈ fs →
      MLKDerives hyps avail w ⟨Γ, φ :: Δ⟩ k →
      (⟨Γ, MonoForm.bigOr fs :: Δ⟩ : MonoSequent).size ≤ w →
      MLKDerives hyps avail w ⟨Γ, MonoForm.bigOr fs :: Δ⟩ (k + fs.length)
  | [], hmem, _, _ => by cases hmem
  | [ψ], hmem, h, _ => by
      obtain rfl := List.mem_singleton.mp hmem
      exact h.mono (Nat.le_refl _) (by simp)
  | ψ :: χ :: rest, hmem, h, hw => by
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact (orR1 h hw).mono (Nat.le_refl _) (by simp)
      · have hw' : (⟨Γ, MonoForm.bigOr (χ :: rest) :: Δ⟩ : MonoSequent).size ≤ w := by
          simp only [MonoSequent.size, MonoForm.listSize, MonoForm.bigOr, MonoForm.size] at hw ⊢
          omega
        have ih := bigOrR (χ :: rest) hrest h hw'
        exact (orR2 ih hw).mono (Nat.le_refl _) (by simp)

/-- Derived `bigOr`-left rule: if every `φ ∈ fs` yields `φ, Γ ⊢ Δ` in `k` steps, then
`bigOr fs, Γ ⊢ Δ` is derivable in `fs.length * (k + 1) + 2` steps. -/
theorem bigOrL {hyps avail : List MonoSequent} {w k : Nat} {Γ Δ : List MonoForm} :
    ∀ fs : List MonoForm,
      (∀ φ ∈ fs, MLKDerives hyps avail w ⟨φ :: Γ, Δ⟩ k) →
      (⟨MonoForm.bigOr fs :: Γ, Δ⟩ : MonoSequent).size ≤ w →
      MLKDerives hyps avail w ⟨MonoForm.bigOr fs :: Γ, Δ⟩ (fs.length * (k + 1) + 2)
  | [], _, hw => by
      have hbot : MLKDerives hyps avail w ⟨[.bot], []⟩ 1 :=
        botL (by
          simp only [MonoSequent.size, MonoForm.listSize, MonoForm.bigOr, MonoForm.size] at hw ⊢
          omega)
      exact (struct hbot (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (fun _ h => nomatch h) hw).mono (Nat.le_refl _) (by omega)
  | [ψ], hall, _ =>
      (hall ψ List.mem_cons_self).mono (Nat.le_refl _) (by simp; omega)
  | ψ :: χ :: rest, hall, hw => by
      have h1 := hall ψ List.mem_cons_self
      have hw' : (⟨MonoForm.bigOr (χ :: rest) :: Γ, Δ⟩ : MonoSequent).size ≤ w := by
        simp only [MonoSequent.size, MonoForm.listSize, MonoForm.bigOr, MonoForm.size] at hw ⊢
        omega
      have h2 := bigOrL (χ :: rest) (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hw'
      have hor := orL h1 h2 hw
      refine hor.mono (Nat.le_refl _) ?_
      simp only [List.length_cons]
      have hmul : (rest.length + 1 + 1) * (k + 1) = (rest.length + 1) * (k + 1) + (k + 1) :=
        Nat.succ_mul _ _
      omega

end MLKDerives

/-- Budgeted list derivability in `MLK`: extends any `MLKBuilder hyps` containing `avail` by at
most `steps` steps (each of sequent size `≤ w`) so that EVERY sequent in `targets` appears in the
resulting trace. Essential for DAG sharing across levels of the divide-and-conquer tree. -/
def MLKDerivesAll (hyps avail : List MonoSequent) (w : Nat) (targets : List MonoSequent)
    (steps : Nat) : Prop :=
  ∀ b : MLKBuilder hyps,
    (∀ S ∈ avail, S ∈ b.trace) →
    ∃ b' : MLKBuilder hyps,
      (∀ T ∈ targets, T ∈ b'.trace) ∧
      b'.steps.length ≤ b.steps.length + steps ∧
      (∃ extra : List MLKStep, b'.steps = b.steps ++ extra) ∧
      (∀ k, b.steps.length ≤ k → k < b'.steps.length →
        (b'.trace.getD k ⟨[], []⟩).size ≤ w)

namespace MLKDerivesAll

/-- Monotonicity of `MLKDerivesAll` in width and step budgets. -/
theorem mono {hyps avail targets : List MonoSequent} {w w' k k' : Nat}
    (h : MLKDerivesAll hyps avail w targets k) (hw : w ≤ w') (hk : k ≤ k') :
    MLKDerivesAll hyps avail w' targets k' := by
  intro b hb
  obtain ⟨b', hm, hl, hp, hs⟩ := h b hb
  exact ⟨b', hm, by omega, hp, fun j hj1 hj2 => Nat.le_trans (hs j hj1 hj2) hw⟩

/-- Empty target list is derivable in `0` steps. -/
theorem nil {hyps avail : List MonoSequent} {w : Nat} :
    MLKDerivesAll hyps avail w [] 0 := by
  intro b _
  refine ⟨b, ?_, Nat.le_refl _, ⟨[], by simp⟩, fun _ h1 h2 => by omega⟩
  intro _ h; cases h

/-- Chain a list derivation with another list derivation that may reuse all targets of the first. -/
theorem append {hyps avail t₁ t₂ : List MonoSequent} {w k₁ k₂ : Nat}
    (h₁ : MLKDerivesAll hyps avail w t₁ k₁)
    (h₂ : MLKDerivesAll hyps (t₁ ++ avail) w t₂ k₂) :
    MLKDerivesAll hyps avail w (t₁ ++ t₂) (k₁ + k₂) := by
  intro b hb
  obtain ⟨b₁, hm₁, hl₁, hp₁, hs₁⟩ := h₁ b hb
  obtain ⟨b₂, hm₂, hl₂, hp₂, hs₂⟩ := h₂ b₁ (fun T hT =>
    (List.mem_append.mp hT).elim (fun h => hm₁ T h) (fun h => MLKDerives.prefix_mem hp₁ (hb T h)))
  refine ⟨b₂, fun T hT => (List.mem_append.mp hT).elim
      (fun h => MLKDerives.prefix_mem hp₂ (hm₁ T h)) (fun h => hm₂ T h),
    by omega, MLKDerives.prefix_trans hp₁ hp₂, fun k hk1 hk2 => ?_⟩
  by_cases hlt : k < b₁.steps.length
  · rw [List.getD_eq_getElem?_getD, MLKDerives.prefix_getElem? hp₂ hlt,
      ← List.getD_eq_getElem?_getD]
    exact hs₁ k hk1 hlt
  · exact hs₂ k (by omega) hk2

/-- Chain a list derivation with a single-sequent derivation using its targets. -/
theorem chainOne {hyps avail targets : List MonoSequent} {w k₁ k₂ : Nat} {S : MonoSequent}
    (h₁ : MLKDerivesAll hyps avail w targets k₁)
    (h₂ : MLKDerives hyps (targets ++ avail) w S k₂) :
    MLKDerives hyps avail w S (k₁ + k₂) := by
  intro b hb
  obtain ⟨b₁, hm₁, hl₁, hp₁, hs₁⟩ := h₁ b hb
  obtain ⟨b₂, hm₂, hl₂, hp₂, hs₂⟩ := h₂ b₁ (fun T hT =>
    (List.mem_append.mp hT).elim (fun h => hm₁ T h) (fun h => MLKDerives.prefix_mem hp₁ (hb T h)))
  refine ⟨b₂, hm₂, by omega, MLKDerives.prefix_trans hp₁ hp₂, fun k hk1 hk2 => ?_⟩
  by_cases hlt : k < b₁.steps.length
  · rw [List.getD_eq_getElem?_getD, MLKDerives.prefix_getElem? hp₂ hlt,
      ← List.getD_eq_getElem?_getD]
    exact hs₁ k hk1 hlt
  · exact hs₂ k (by omega) hk2

/-- Derive a list of targets independently (each costing at most `s` steps) in `targets.length * s`
total steps. -/
theorem of_forall {hyps avail : List MonoSequent} {w s : Nat} :
    ∀ targets : List MonoSequent,
      (∀ T ∈ targets, MLKDerives hyps avail w T s) →
      MLKDerivesAll hyps avail w targets (targets.length * s)
  | [], _ => nil.mono (Nat.le_refl _) (Nat.zero_le _)
  | T :: rest, hall => by
      have h1 : MLKDerivesAll hyps avail w [T] s := by
        intro b hb
        obtain ⟨b', hm, hl, hp, hs⟩ := hall T List.mem_cons_self b hb
        exact ⟨b', fun U hU => by rw [List.mem_singleton.mp hU]; exact hm, hl, hp, hs⟩
      have h2 := of_forall rest (fun U hU => hall U (List.mem_cons_of_mem _ hU))
      have h2' : MLKDerivesAll hyps ([T] ++ avail) w rest (rest.length * s) :=
        fun b hb => h2 b (fun U hU => hb U (List.mem_append_right _ hU))
      have happ := append h1 h2'
      refine happ.mono (Nat.le_refl _) ?_
      simp only [List.length_cons, Nat.succ_mul]
      omega

/-- Extract a single target `T ∈ targets` from `MLKDerivesAll`. -/
theorem extract {hyps avail targets : List MonoSequent} {w k : Nat} {T : MonoSequent}
    (h : MLKDerivesAll hyps avail w targets k) (hm : T ∈ targets) :
    MLKDerives hyps avail w T k := by
  intro b hb
  obtain ⟨b', hall, hl, hp, hs⟩ := h b hb
  exact ⟨b', hall T hm, hl, hp, hs⟩

end MLKDerivesAll

/-! ## Section 2: Constructive Batcher Bitonic Sorting Network (0–1 Sorting Principle) -/

/-- Monotone Boolean comparator: outputs `(a && b, a || b)` (sorted ascending: `false ≤ true`). -/
def monoCmp (a b : Bool) : Bool × Bool :=
  (a && b, a || b)

/-- Count of `true` entries in a Boolean list. -/
def countTrue : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + countTrue bs

/-- `countTrue` is additive over list append. -/
@[simp] theorem countTrue_append (xs ys : List Bool) :
    countTrue (xs ++ ys) = countTrue xs + countTrue ys := by
  induction xs with
  | nil => simp [countTrue]
  | cons b bs ih => simp [countTrue, ih, Nat.add_assoc]

/-- `countTrue` is invariant under list reversal. -/
@[simp] theorem countTrue_reverse (xs : List Bool) : countTrue xs.reverse = countTrue xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [List.reverse_cons, countTrue, ih, Nat.add_comm]

/-- A Boolean list is sorted descending (`true` before `false`): every `true` precedes every
`false`. -/
def IsDescSorted : List Bool → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => (b = true → a = true) ∧ IsDescSorted (b :: rest)

/-- Exact characterization of a descending-sorted Boolean list: `xs = replicate k true ++ replicate
(xs.length - k) false` where `k = countTrue xs`. -/
theorem isDescSorted_eq_replicates :
    ∀ xs : List Bool, IsDescSorted xs →
      xs = List.replicate (countTrue xs) true ++ List.replicate (xs.length - countTrue xs) false
  | [], _ => rfl
  | [false], _ => rfl
  | [true], _ => rfl
  | a :: b :: rest, ⟨hab, hrest⟩ => by
      have ih := isDescSorted_eq_replicates (b :: rest) hrest
      cases a with
      | true =>
          have hle : countTrue (b :: rest) ≤ (b :: rest).length := by
            clear * -
            induction (b :: rest) with
            | nil => exact Nat.le_refl 0
            | cons x xs ihx =>
                simp only [countTrue, List.length_cons]
                cases x <;> simp at ihx ⊢ <;> omega
          have hsub : (true :: b :: rest).length - countTrue (true :: b :: rest) =
              (b :: rest).length - countTrue (b :: rest) := by
            simp only [List.length_cons, countTrue, ↓reduceIte]; omega
          rw [hsub]
          simp only [countTrue, ↓reduceIte, Nat.add_comm 1, List.replicate_succ, List.cons_append]
          exact congrArg (true :: ·) ih
      | false =>
          have hb : b = false := by
            cases hbv : b
            · rfl
            · exact absurd (hab hbv) (by decide)
          subst hb
          have hall_false : ∀ x ∈ (false :: rest), x = false := by
            have h0 : ∀ ys : List Bool, IsDescSorted (false :: ys) → ∀ x ∈ (false :: ys), x = false := by
              intro ys
              induction ys with
              | nil => intro _ x hx; exact List.mem_singleton.mp hx
              | cons y ys' ihy =>
                  intro ⟨hfy, hys'⟩ x hx
                  have hy : y = false := by cases hy' : y; rfl; exact absurd (hfy hy') (by decide)
                  subst hy
                  rcases List.mem_cons.mp hx with rfl | hmem
                  · rfl
                  · exact ihy hys' x hmem
            exact h0 rest hrest
          have hcnt : countTrue (false :: rest) = 0 := by
            have h0 : ∀ ys : List Bool, (∀ x ∈ ys, x = false) → countTrue ys = 0 := by
              intro ys hys
              induction ys with
              | nil => rfl
              | cons y ys' ihy =>
                  have hy := hys y List.mem_cons_self
                  subst hy
                  simp [countTrue, ihy (fun z hz => hys z (List.mem_cons_of_mem _ hz))]
            exact h0 (false :: rest) hall_false
          rw [hcnt] at ih
          have hcnt2 : countTrue (false :: false :: rest) = 0 := by
            show (if false then 1 else 0) + countTrue (false :: rest) = 0
            rw [hcnt]; rfl
          rw [hcnt2]
          simp only [Nat.sub_zero, List.replicate_zero, List.nil_append, List.length_cons,
            List.replicate_succ] at ih ⊢
          exact congrArg (false :: ·) ih

/-- Bitonic comparator layer on two equal-length halves `xs, ys`: pairs `(xs[i], ys[i])` into
`(hi[i] = xs[i] || ys[i], lo[i] = xs[i] && ys[i])` (descending order: `true` pushed to `hi`). -/
def bitonicCompareLayer : List Bool → List Bool → List Bool × List Bool
  | [], _ => ([], [])
  | _, [] => ([], [])
  | a :: as, b :: bs =>
      let (hi, lo) := bitonicCompareLayer as bs
      ((a || b) :: hi, (a && b) :: lo)

/-- Constructive Batcher bitonic merge network of depth `r` on `2 ^ r` Booleans (descending). -/
def batcherBitonicMerge : Nat → List Bool → List Bool
  | 0, xs => xs
  | r + 1, xs =>
      let half := 2 ^ r
      let left := xs.take half
      let right := xs.drop half
      let (hi, lo) := bitonicCompareLayer left right
      batcherBitonicMerge r hi ++ batcherBitonicMerge r lo

/-- Constructive Batcher bitonic sort network on `2 ^ r` Booleans (descending: `true` first). -/
def batcherBitonicSort : Nat → List Bool → List Bool
  | 0, xs => xs
  | r + 1, xs =>
      let half := 2 ^ r
      let left := batcherBitonicSort r (xs.take half)
      let right := (batcherBitonicSort r (xs.drop half)).reverse
      batcherBitonicMerge (r + 1) (left ++ right)

/-- Exact comparator depth of `batcherBitonicSort r`: `r * (r + 1) / 2`. -/
def batcherSortDepth (r : Nat) : Nat :=
  r * (r + 1) / 2

/-- Exact comparator gate count of `batcherBitonicSort r`: `r * (r + 1) * 2 ^ r / 4` (bounded by
`r * (r + 1) * 2 ^ r`). -/
def batcherSortComparators : Nat → Nat
  | 0 => 0
  | r + 1 => 2 * batcherSortComparators r + (r + 1) * 2 ^ r

/-- Upper bound on Batcher sorting network comparator count: `batcherSortComparators r ≤ r * (r + 1) * 2 ^ r`. -/
theorem batcherSortComparators_le : ∀ r : Nat, batcherSortComparators r ≤ r * (r + 1) * 2 ^ r
  | 0 => Nat.le_refl 0
  | r + 1 => by
      have ih := batcherSortComparators_le r
      dsimp only [batcherSortComparators]
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have h1 : 2 * (r * (r + 1) * 2 ^ r) + (r + 1) * 2 ^ r ≤
          (r + 1) * (r + 2) * (2 * 2 ^ r) := by
        have h2 : 2 * (r * (r + 1)) + (r + 1) ≤ (r + 1) * (r + 2) * 2 := by
          have : (r + 1) * (r + 2) * 2 = 2 * (r * (r + 1)) + 4 * (r + 1) := by ring
          omega
        calc 2 * (r * (r + 1) * 2 ^ r) + (r + 1) * 2 ^ r
            = (2 * (r * (r + 1)) + (r + 1)) * 2 ^ r := by ring
          _ ≤ ((r + 1) * (r + 2) * 2) * 2 ^ r := Nat.mul_le_mul_right _ h2
          _ = (r + 1) * (r + 2) * (2 * 2 ^ r) := by ring
      have hmul : 2 * batcherSortComparators r ≤ 2 * (r * (r + 1) * 2 ^ r) :=
        Nat.mul_le_mul_left 2 ih
      have hgoal : (r + 1) * (r + 1 + 1) * (2 * 2 ^ r) = (r + 1) * (r + 2) * (2 * 2 ^ r) := rfl
      rw [hgoal]
      omega

private theorem bitonicCompareLayer_length :
    ∀ (xs ys : List Bool), xs.length = ys.length →
      (bitonicCompareLayer xs ys).1.length = xs.length ∧
      (bitonicCompareLayer xs ys).2.length = xs.length
  | [], [], _ => ⟨rfl, rfl⟩
  | a :: as, b :: bs, h => by
      have ih := bitonicCompareLayer_length as bs (Nat.succ.inj h)
      simp only [bitonicCompareLayer, List.length_cons]
      exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

private theorem bitonicCompareLayer_countTrue :
    ∀ (xs ys : List Bool), xs.length = ys.length →
      countTrue (bitonicCompareLayer xs ys).1 + countTrue (bitonicCompareLayer xs ys).2 =
        countTrue xs + countTrue ys
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      have ih := bitonicCompareLayer_countTrue as bs (Nat.succ.inj h)
      simp only [bitonicCompareLayer, countTrue]
      cases a <;> cases b <;> simp <;> omega

/-- A Boolean list is *clean-bitonic* (0–1 bitonic): either all `true`s form a single contiguous
block (possibly wrapping around: `0^a 1^b 0^c` or `1^a 0^b 1^c`). Equivalently, it is a cyclic
shift of `1^k 0^{m-k}`! We express this cleanly as: `xs = replicate a true ++ replicate b false ++
replicate c true` OR `xs = replicate a false ++ replicate b true ++ replicate c false`. -/
def IsBitonic01 (xs : List Bool) : Prop :=
  (∃ a b c : Nat, xs = List.replicate a true ++ List.replicate b false ++ List.replicate c true) ∨
  (∃ a b c : Nat, xs = List.replicate a false ++ List.replicate b true ++ List.replicate c false)

/-- Every descending-sorted list concatenated with the reverse of a descending-sorted list is
0–1 bitonic (`1^a 0^b 1^c`!). -/
theorem isBitonic01_desc_append_rev {xs ys : List Bool}
    (hx : IsDescSorted xs) (hy : IsDescSorted ys) :
    IsBitonic01 (xs ++ ys.reverse) := by
  have hx' := isDescSorted_eq_replicates xs hx
  have hy' := isDescSorted_eq_replicates ys hy
  left
  refine ⟨countTrue xs, (xs.length - countTrue xs) + (ys.length - countTrue ys), countTrue ys, ?_⟩
  conv_lhs => rw [hx', hy']
  rw [List.reverse_append, List.reverse_replicate, List.reverse_replicate, List.replicate_add]
  simp only [List.append_assoc]

private theorem bool_tri_or_hi {a b c m i : Nat} (hsum : a + b + c = 2 * m) (hbm : b ≤ m) :
    ((if i < a then true else if i < a + b then false else true) ||
     (if m + i < a then true else if m + i < a + b then false else true)) = true := by
  by_cases h1 : i < a
  · simp [h1]
  · by_cases h2 : i < a + b
    · have h3 : ¬ (m + i < a) := by omega
      have h4 : ¬ (m + i < a + b) := by omega
      simp [h1, h2, h3, h4]
    · simp [h1, h2]

private theorem bool_tri_and_lo_case1 {a b c m i : Nat} (hsum : a + b + c = 2 * m)
    (ha : a + b ≤ m) :
    ((if i < a then true else if i < a + b then false else true) &&
     (if m + i < a then true else if m + i < a + b then false else true)) =
    (if i < a then true else if i < a + b then false else true) := by
  have h3 : ¬ (m + i < a) := by omega
  have h4 : ¬ (m + i < a + b) := by omega
  simp [h3, h4]

private theorem bool_tri_and_lo_case2 {a b c m i : Nat} (hsum : a + b + c = 2 * m)
    (ham : m ≤ a) (hi : i < m) :
    ((if i < a then true else if i < a + b then false else true) &&
     (if m + i < a then true else if m + i < a + b then false else true)) =
    (if i < a - m then true else if i < a - m + b then false else true) := by
  have h1 : i < a := by omega
  simp only [h1, ↓reduceIte, Bool.true_and]
  by_cases h2 : m + i < a
  · have h2' : i < a - m := by omega
    simp [h2, h2']
  · have h2' : ¬ (i < a - m) := by omega
    by_cases h3 : m + i < a + b
    · have h3' : i < a - m + b := by omega
      simp [h2, h2', h3, h3']
    · have h3' : ¬ (i < a - m + b) := by omega
      simp [h2, h2', h3, h3']

private theorem bool_tri_and_lo_case3 {a b c m i : Nat} (hsum : a + b + c = 2 * m)
    (hbm : b ≤ m) (ha : ¬ a + b ≤ m) (ham : ¬ m ≤ a) (hi : i < m) :
    ((if i < a then true else if i < a + b then false else true) &&
     (if m + i < a then true else if m + i < a + b then false else true)) =
    (if i < a + b - m then false else if i < a + b - m + (m - b) then true else false) := by
  have h3 : ¬ (m + i < a) := by omega
  by_cases h1 : i < a + b - m
  · have h2 : i < a := by omega
    have h4 : m + i < a + b := by omega
    simp [h1, h2, h3, h4]
  · by_cases h2 : i < a
    · have h4 : ¬ (m + i < a + b) := by omega
      have h5 : i < a + b - m + (m - b) := by omega
      simp [h1, h2, h3, h4, h5]
    · have h5 : ¬ (i < a + b - m + (m - b)) := by omega
      have h6 : i < a + b := by omega
      simp [h1, h2, h5, h6]

private theorem bool_tri_and_lo_gt {a b c m i : Nat} (hsum : a + b + c = 2 * m)
    (hbm : ¬ b ≤ m) (hi : i < m) :
    ((if i < a then true else if i < a + b then false else true) &&
     (if m + i < a then true else if m + i < a + b then false else true)) = false := by
  by_cases h1 : i < a
  · have h2 : ¬ (m + i < a) := by omega
    have h3 : m + i < a + b := by omega
    simp [h1, h2, h3]
  · by_cases h2 : i < a + b
    · simp [h1, h2]
    · omega

private theorem bool_tri_or_hi_gt {a b c m i : Nat} (hsum : a + b + c = 2 * m)
    (hbm : ¬ b ≤ m) (hi : i < m) :
    ((if i < a then true else if i < a + b then false else true) ||
     (if m + i < a then true else if m + i < a + b then false else true)) =
    (if i < a then true else if i < a + (m - a - c) then false else true) := by
  by_cases h1 : i < a
  · simp [h1]
  · have h2 : i < a + b := by omega
    have h3 : ¬ (m + i < a) := by omega
    by_cases h4 : m + i < a + b
    · have h5 : i < a + (m - a - c) := by omega
      simp [h1, h2, h3, h4, h5]
    · have h5 : ¬ (i < a + (m - a - c)) := by omega
      simp [h1, h2, h3, h4, h5]

private theorem bitonicCompareLayer_not_flip :
    ∀ (xs ys : List Bool),
      bitonicCompareLayer (xs.map (!·)) (ys.map (!·)) =
        ((bitonicCompareLayer xs ys).2.map (!·), (bitonicCompareLayer xs ys).1.map (!·))
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      have ih := bitonicCompareLayer_not_flip as bs
      simp only [List.map_cons, bitonicCompareLayer, ih, Bool.not_and, Bool.not_or]

private theorem isBitonic01_map_not {xs : List Bool} (h : IsBitonic01 xs) :
    IsBitonic01 (xs.map (!·)) := by
  rcases h with ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩
  · right; exact ⟨a, b, c, by simp⟩
  · left; exact ⟨a, b, c, by simp⟩

/-- Helper: case 1 of `bitonicCompareLayer_split_bitonic` (`1^a 0^b 1^c`). -/
private theorem bitonicCompareLayer_split_case1 :
    ∀ {m a b c : Nat} {xs ys : List Bool},
      xs.length = m → ys.length = m →
      xs ++ ys = List.replicate a true ++ List.replicate b false ++ List.replicate c true →
      let (hi, lo) := bitonicCompareLayer xs ys
      IsBitonic01 hi ∧ IsBitonic01 lo ∧
        ((∀ x ∈ hi, x = true) ∨ (∀ x ∈ lo, x = false)) := by
    intro m a b c xs ys hxl hyl heq
    have hget_pair : ∀ (u v : List Bool) (i : Nat) (hi : i < u.length) (hlen : u.length = v.length),
        (bitonicCompareLayer u v).1[i]'(by rw [(bitonicCompareLayer_length u v hlen).1]; exact hi) =
          (u[i] || v[i]'(by omega)) ∧
        (bitonicCompareLayer u v).2[i]'(by rw [(bitonicCompareLayer_length u v hlen).2]; exact hi) =
          (u[i] && v[i]'(by omega)) := by
      intro u
      induction u with
      | nil => intro _ _ hi _; cases hi
      | cons x us ih =>
          intro v i hi hlen
          cases v with
          | nil => simp at hlen
          | cons y vs =>
              cases i with
              | zero => simp [bitonicCompareLayer]
              | succ i' =>
                  have hi' : i' < us.length := Nat.lt_of_succ_lt_succ hi
                  simpa [bitonicCompareLayer] using ih vs i' hi' (Nat.succ.inj hlen)
    have hrep_get : ∀ (p q r i : Nat) (f0 f1 f2 : Bool) (hi : i < p + q + r),
        let L := List.replicate p f0 ++ List.replicate q f1 ++ List.replicate r f2
        L[i]'(by simp [L]; omega) =
          if i < p then f0 else if i < p + q then f1 else f2 := by
      intro p q r i f0 f1 f2 hi
      dsimp only
      by_cases h1 : i < p
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp [h1]
      · by_cases h2 : i < p + q
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp [h1, h2]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [h1, h2]
    have hlen_hi : (bitonicCompareLayer xs ys).1.length = m := by
      rw [(bitonicCompareLayer_length xs ys (by omega)).1, hxl]
    have hlen_lo : (bitonicCompareLayer xs ys).2.length = m := by
      rw [(bitonicCompareLayer_length xs ys (by omega)).2, hxl]
    have hsum : a + b + c = 2 * m := by
      have hl := congrArg List.length heq
      simp [hxl, hyl] at hl; omega
    have hxs_get : ∀ i (hi : i < m),
        xs[i]'(by omega) = if i < a then true else if i < a + b then false else true := by
      intro i hi
      let xy := xs ++ ys
      have h1 : xy[i]'(by simp [xy, hxl, hyl]; omega) = xs[i]'(by omega) :=
        List.getElem_append_left (by omega)
      have h2 := hrep_get a b c i true false true (by omega)
      dsimp only at h2
      rw [← h1]
      have hxy : xy = List.replicate a true ++ List.replicate b false ++ List.replicate c true := heq
      convert h2 using 1
      simp only [hxy]
    have hys_get : ∀ i (hi : i < m),
        ys[i]'(by omega) = if m + i < a then true else if m + i < a + b then false else true := by
      intro i hi
      let xy := xs ++ ys
      have h1 : xy[m + i]'(by simp [xy, hxl, hyl]; omega) = ys[i]'(by omega) := by
        dsimp only [xy]
        rw [List.getElem_append_right (by omega)]; congr 1; omega
      have h2 := hrep_get a b c (m + i) true false true (by omega)
      dsimp only at h2
      rw [← h1]
      have hxy : xy = List.replicate a true ++ List.replicate b false ++ List.replicate c true := heq
      convert h2 using 1
      simp only [hxy]
    have h_all_bitonic : ∀ (k : Nat) (val : Bool) (zs : List Bool),
        zs.length = k → (∀ x ∈ zs, x = val) → IsBitonic01 zs := by
      intro k val zs hzl hall
      have hzeq : zs = List.replicate k val := by
        apply List.ext_getElem (by simp [hzl])
        intro i hi1 _
        simp only [List.getElem_replicate]
        exact hall zs[i] (List.getElem_mem hi1)
      cases val with
      | true => left; exact ⟨k, 0, 0, by simp [hzeq]⟩
      | false => right; exact ⟨k, 0, 0, by simp [hzeq]⟩
    by_cases hbm : b ≤ m
    · have hhi_all : ∀ x ∈ (bitonicCompareLayer xs ys).1, x = true := by
        intro x hx
        obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hx
        have him : i < m := by omega
        rw [(hget_pair xs ys i (by omega) (by omega)).1, hxs_get i him, hys_get i him]
        exact bool_tri_or_hi hsum hbm
      refine ⟨h_all_bitonic m true _ hlen_hi hhi_all, ?_, Or.inl hhi_all⟩
      by_cases ha : a + b ≤ m
      · left
        refine ⟨a, b, m - a - b, ?_⟩
        apply List.ext_getElem (by simp [hlen_lo]; omega)
        intro i hi1 _
        have him : i < m := by omega
        rw [(hget_pair xs ys i (by omega) (by omega)).2, hxs_get i him, hys_get i him]
        have hr := hrep_get a b (m - a - b) i true false true (by omega)
        dsimp only at hr
        rw [hr]
        exact bool_tri_and_lo_case1 hsum ha
      · by_cases ham : m ≤ a
        · left
          refine ⟨a - m, b, 2 * m - a - b, ?_⟩
          apply List.ext_getElem (by simp [hlen_lo]; omega)
          intro i hi1 _
          have him : i < m := by omega
          rw [(hget_pair xs ys i (by omega) (by omega)).2, hxs_get i him, hys_get i him]
          have hr := hrep_get (a - m) b (2 * m - a - b) i true false true (by omega)
          dsimp only at hr
          rw [hr]
          exact bool_tri_and_lo_case2 hsum ham him
        · right
          refine ⟨a + b - m, m - b, m - a, ?_⟩
          apply List.ext_getElem (by simp [hlen_lo]; omega)
          intro i hi1 _
          have him : i < m := by omega
          rw [(hget_pair xs ys i (by omega) (by omega)).2, hxs_get i him, hys_get i him]
          have hr := hrep_get (a + b - m) (m - b) (m - a) i false true false (by omega)
          dsimp only at hr
          rw [hr]
          exact bool_tri_and_lo_case3 hsum hbm ha ham him
    · have hlo_all : ∀ x ∈ (bitonicCompareLayer xs ys).2, x = false := by
        intro x hx
        obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hx
        have him : i < m := by omega
        rw [(hget_pair xs ys i (by omega) (by omega)).2, hxs_get i him, hys_get i him]
        exact bool_tri_and_lo_gt hsum hbm him
      refine ⟨?_, h_all_bitonic m false _ hlen_lo hlo_all, Or.inr hlo_all⟩
      left
      refine ⟨a, m - a - c, c, ?_⟩
      apply List.ext_getElem (by simp [hlen_hi]; omega)
      intro i hi1 _
      have him : i < m := by omega
      rw [(hget_pair xs ys i (by omega) (by omega)).1, hxs_get i him, hys_get i him]
      have hr := hrep_get a (m - a - c) c i true false true (by omega)
      dsimp only at hr
      rw [hr]
      exact bool_tri_or_hi_gt hsum hbm him

/-- Helper: characterizing `(bitonicCompareLayer xs ys)` when `xs ++ ys` is 0–1 bitonic of length
`2 * m`: `hi` and `lo` are both 0–1 bitonic of length `m`, and either `hi` is all `true` or `lo` is
all `false`! -/
private theorem bitonicCompareLayer_split_bitonic :
    ∀ {m : Nat} {xs ys : List Bool},
      xs.length = m → ys.length = m → IsBitonic01 (xs ++ ys) →
      let (hi, lo) := bitonicCompareLayer xs ys
      IsBitonic01 hi ∧ IsBitonic01 lo ∧
        ((∀ x ∈ hi, x = true) ∨ (∀ x ∈ lo, x = false)) := by
  intro m xs ys hxl hyl hbit
  rcases hbit with ⟨a, b, c, heq⟩ | ⟨a, b, c, heq⟩
  · exact bitonicCompareLayer_split_case1 hxl hyl heq
  · -- Dual case `0^a 1^b 0^c`: negate all bits, apply `bitonicCompareLayer_split_case1`, negate back!
    have heq' : xs.map (!·) ++ ys.map (!·) =
        List.replicate a true ++ List.replicate b false ++ List.replicate c true := by
      rw [← List.map_append, heq]
      simp
    have h1 := bitonicCompareLayer_split_case1 (m := m) (by simp [hxl]) (by simp [hyl]) heq'
    rw [bitonicCompareLayer_not_flip] at h1
    have hnot_inv : ∀ zs : List Bool, (zs.map (!·)).map (!·) = zs := by
      intro zs
      induction zs with
      | nil => rfl
      | cons z rest ih => simp [ih]
    refine ⟨?_, ?_, ?_⟩
    · have := isBitonic01_map_not h1.2.1
      rwa [hnot_inv] at this
    · have := isBitonic01_map_not h1.1
      rwa [hnot_inv] at this
    · rcases h1.2.2 with hallT | hallF
      · right
        intro x hx
        have hmx := hallT (!x) (List.mem_map_of_mem hx)
        cases x with
        | false => rfl
        | true => cases hmx
      · left
        intro x hx
        have hmx := hallF (!x) (List.mem_map_of_mem hx)
        cases x with
        | true => rfl
        | false => cases hmx

private theorem isDescSorted_append_of_all_true {xs ys : List Bool}
    (hx : ∀ x ∈ xs, x = true) (hy : IsDescSorted ys) : IsDescSorted (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a as ih =>
      have ha := hx a List.mem_cons_self
      subst ha
      have hrest := ih (fun x h => hx x (List.mem_cons_of_mem _ h))
      simp only [List.cons_append]
      cases htail : as ++ ys with
      | nil => trivial
      | cons b bs =>
          rw [htail] at hrest
          exact ⟨fun _ => rfl, hrest⟩

private theorem isDescSorted_append_of_all_false {xs ys : List Bool}
    (hx : IsDescSorted xs) (hy : ∀ y ∈ ys, y = false) : IsDescSorted (xs ++ ys) := by
  induction xs with
  | nil =>
      induction ys with
      | nil => trivial
      | cons b bs ihy =>
          have hb := hy b List.mem_cons_self
          subst hb
          have hrest := ihy (fun y h => hy y (List.mem_cons_of_mem _ h))
          cases bs with
          | nil => trivial
          | cons c cs =>
              have hc := hy c (List.mem_cons_of_mem _ List.mem_cons_self)
              subst hc
              exact ⟨fun h => absurd h (by decide), hrest⟩
  | cons a as ih =>
      cases as with
      | nil =>
          cases ys with
          | nil => trivial
          | cons b bs =>
              have hb := hy b List.mem_cons_self
              subst hb
              have hrest := ih trivial
              exact ⟨fun h => absurd h (by decide), hrest⟩
      | cons b bs =>
          exact ⟨hx.1, ih hx.2⟩

/-- `batcherBitonicMerge r xs` preserves length and `countTrue`. -/
theorem batcherBitonicMerge_length_countTrue :
    ∀ (r : Nat) (xs : List Bool), xs.length = 2 ^ r →
      (batcherBitonicMerge r xs).length = 2 ^ r ∧
      countTrue (batcherBitonicMerge r xs) = countTrue xs
  | 0, xs, hlen => ⟨hlen, rfl⟩
  | r + 1, xs, hlen => by
      dsimp only [batcherBitonicMerge]
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
      have hl : (xs.take (2 ^ r)).length = 2 ^ r := by simp [hlen, hpow]
      have hr : (xs.drop (2 ^ r)).length = 2 ^ r := by simp [hlen, hpow]
      have hpair := bitonicCompareLayer_length (xs.take (2 ^ r)) (xs.drop (2 ^ r)) (by omega)
      have hcnt := bitonicCompareLayer_countTrue (xs.take (2 ^ r)) (xs.drop (2 ^ r)) (by omega)
      have ih1 := batcherBitonicMerge_length_countTrue r
        (bitonicCompareLayer (xs.take (2 ^ r)) (xs.drop (2 ^ r))).1 (by rw [hpair.1, hl])
      have ih2 := batcherBitonicMerge_length_countTrue r
        (bitonicCompareLayer (xs.take (2 ^ r)) (xs.drop (2 ^ r))).2 (by rw [hpair.2, hl])
      have hsplit : countTrue (xs.take (2 ^ r)) + countTrue (xs.drop (2 ^ r)) = countTrue xs := by
        rw [← countTrue_append, List.take_append_drop]
      refine ⟨by simp [ih1.1, ih2.1, hpow], ?_⟩
      rw [countTrue_append, ih1.2, ih2.2, hcnt, hsplit]

/-- **0–1 Bitonic Merge Correctness:** `batcherBitonicMerge r xs` sorts every 0–1 bitonic list of
length `2 ^ r` into descending order (`true` before `false`). -/
theorem batcherBitonicMerge_sorted :
    ∀ (r : Nat) (xs : List Bool), xs.length = 2 ^ r → IsBitonic01 xs →
      IsDescSorted (batcherBitonicMerge r xs)
  | 0, xs, hlen, _ => by
      cases xs with
      | nil => simp at hlen
      | cons a as =>
          cases as with
          | nil => trivial
          | cons _ _ => simp at hlen
  | r + 1, xs, hlen, hbit => by
      dsimp only [batcherBitonicMerge]
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
      have hl : (xs.take (2 ^ r)).length = 2 ^ r := by simp [hlen, hpow]
      have hr : (xs.drop (2 ^ r)).length = 2 ^ r := by simp [hlen, hpow]
      have hsplit := bitonicCompareLayer_split_bitonic hl hr (by rwa [List.take_append_drop])
      have hpair := bitonicCompareLayer_length (xs.take (2 ^ r)) (xs.drop (2 ^ r)) (by omega)
      set hi := (bitonicCompareLayer (xs.take (2 ^ r)) (xs.drop (2 ^ r))).1
      set lo := (bitonicCompareLayer (xs.take (2 ^ r)) (xs.drop (2 ^ r))).2
      have hshi := batcherBitonicMerge_sorted r hi (by rw [hpair.1, hl]) hsplit.1
      have hslo := batcherBitonicMerge_sorted r lo (by rw [hpair.2, hl]) hsplit.2.1
      have hlc_hi := batcherBitonicMerge_length_countTrue r hi (by rw [hpair.1, hl])
      have hlc_lo := batcherBitonicMerge_length_countTrue r lo (by rw [hpair.2, hl])
      rcases hsplit.2.2 with hallT | hallF
      · have hcntT : countTrue hi = 2 ^ r := by
          have h0 : ∀ zs : List Bool, (∀ z ∈ zs, z = true) → countTrue zs = zs.length := by
            intro zs hzs
            induction zs with
            | nil => rfl
            | cons z zs' ihz =>
                have hz := hzs z List.mem_cons_self; subst hz
                simp [countTrue, ihz (fun w hw => hzs w (List.mem_cons_of_mem _ hw))]; omega
          rw [h0 hi hallT, hpair.1, hl]
        have hmt : ∀ x ∈ batcherBitonicMerge r hi, x = true := by
          have heq := isDescSorted_eq_replicates (batcherBitonicMerge r hi) hshi
          rw [hlc_hi.2, hcntT, hlc_hi.1, Nat.sub_self, List.replicate_zero, List.append_nil] at heq
          intro x hx
          rw [heq] at hx
          exact List.eq_of_mem_replicate hx
        exact isDescSorted_append_of_all_true hmt hslo
      · have hcntF : countTrue lo = 0 := by
          have h0 : ∀ zs : List Bool, (∀ z ∈ zs, z = false) → countTrue zs = 0 := by
            intro zs hzs
            induction zs with
            | nil => rfl
            | cons z zs' ihz =>
                have hz := hzs z List.mem_cons_self; subst hz
                simp [countTrue, ihz (fun w hw => hzs w (List.mem_cons_of_mem _ hw))]
          exact h0 lo hallF
        have hmf : ∀ x ∈ batcherBitonicMerge r lo, x = false := by
          have heq := isDescSorted_eq_replicates (batcherBitonicMerge r lo) hslo
          rw [hlc_lo.2, hcntF, List.replicate_zero, List.nil_append] at heq
          intro x hx
          rw [heq] at hx
          exact List.eq_of_mem_replicate hx
        exact isDescSorted_append_of_all_false hshi hmf

/-- **0–1 Sorting Principle for Batcher's Bitonic Sort (`batcherBitonicSort_spec`):**
on every Boolean list `xs` of length `2 ^ r`, `batcherBitonicSort r xs` preserves length and
Hamming weight (`countTrue`), and outputs a descending-sorted Boolean list. -/
theorem batcherBitonicSort_spec :
    ∀ (r : Nat) (xs : List Bool), xs.length = 2 ^ r →
      (batcherBitonicSort r xs).length = 2 ^ r ∧
      countTrue (batcherBitonicSort r xs) = countTrue xs ∧
      IsDescSorted (batcherBitonicSort r xs)
  | 0, xs, hlen => by
      refine ⟨hlen, rfl, ?_⟩
      cases xs with
      | nil => simp at hlen
      | cons a as =>
          cases as with
          | nil => trivial
          | cons _ _ => simp at hlen
  | r + 1, xs, hlen => by
      dsimp only [batcherBitonicSort]
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
      have hl : (xs.take (2 ^ r)).length = 2 ^ r := by simp [hlen, hpow]
      have hr : (xs.drop (2 ^ r)).length = 2 ^ r := by simp [hlen, hpow]
      have ih1 := batcherBitonicSort_spec r (xs.take (2 ^ r)) hl
      have ih2 := batcherBitonicSort_spec r (xs.drop (2 ^ r)) hr
      have hlen_in : (batcherBitonicSort r (xs.take (2 ^ r)) ++
          (batcherBitonicSort r (xs.drop (2 ^ r))).reverse).length = 2 ^ (r + 1) := by
        simp [ih1.1, ih2.1, hpow]
      have hbit := isBitonic01_desc_append_rev ih1.2.2 ih2.2.2
      have hmlc := batcherBitonicMerge_length_countTrue (r + 1) _ hlen_in
      have hms := batcherBitonicMerge_sorted (r + 1) _ hlen_in hbit
      have hcnt : countTrue (batcherBitonicSort r (xs.take (2 ^ r)) ++
          (batcherBitonicSort r (xs.drop (2 ^ r))).reverse) = countTrue xs := by
        rw [countTrue_append, countTrue_reverse, ih1.2.1, ih2.2.1, ← countTrue_append,
          List.take_append_drop]
      exact ⟨hmlc.1, hmlc.2.trans hcnt, hms⟩

/-- **Exact Threshold Semantics of Batcher's Monotone Sorting Network (`batcherSort_out_iff_card_ge`):**
for every `k < 2 ^ r`, the `k`-th output wire of `batcherBitonicSort r xs` equals `true` iff
at least `k + 1` entries of `xs` are `true`. -/
theorem batcherSort_out_iff_card_ge {r : Nat} {xs : List Bool} (hlen : xs.length = 2 ^ r)
    {k : Nat} (hk : k < 2 ^ r) :
    (batcherBitonicSort r xs).getD k false = true ↔ k + 1 ≤ countTrue xs := by
  have hspec := batcherBitonicSort_spec r xs hlen
  have heq := isDescSorted_eq_replicates (batcherBitonicSort r xs) hspec.2.2
  rw [hspec.1, hspec.2.1] at heq
  have hget : (batcherBitonicSort r xs).getD k false =
      let ys := batcherBitonicSort r xs
      ys[k]'(by simp [ys, hspec.1]; exact hk) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hspec.1]; exact hk)]
    rfl
  rw [hget]
  have hcnt_le : countTrue xs ≤ 2 ^ r := by
    rw [← hlen]
    clear * -
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons b bs ih =>
        simp only [countTrue, List.length_cons]
        cases b <;> simp <;> omega
  let rep := List.replicate (countTrue xs) true ++ List.replicate (2 ^ r - countTrue xs) false
  have h1 : rep[k]'(by simp [rep]; omega) = decide (k + 1 ≤ countTrue xs) := by
    dsimp only [rep]
    by_cases hlt : k < countTrue xs
    · rw [List.getElem_append_left (by simp; exact hlt), List.getElem_replicate]
      symm; exact decide_eq_true (by omega)
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      symm; exact decide_eq_false (by omega)
  let ys := batcherBitonicSort r xs
  have h2 : ys[k]'(by simp [ys, hspec.1]; exact hk) = rep[k]'(by simp [rep]; omega) := by
    congr 1
  change ys[k]'(by simp [ys, hspec.1]; exact hk) = true ↔ k + 1 ≤ countTrue xs
  rw [h2, h1, decide_eq_true_eq]

/-! ## Section 3: Divide-and-Conquer Monotone Threshold Formulas (`divConqTH`) -/

/-- Leaf monotone formula for variable vector `x_0, ..., x_{n-1}` (padded with `⊥` for `i ≥ n`). -/
def inputLeaf (n i : Nat) : MonoForm :=
  if i < n then .var i else .bot

/-- Punctured leaf monotone formula for `x_{-idx}`: replaces index `idx` with `⊥`. -/
def puncturedLeaf (n idx i : Nat) : MonoForm :=
  if i = idx then .bot else inputLeaf n i

/-- **Divide-and-Conquer Monotone Threshold Formula (`divConqTHOf leaf h off k`):**
for any leaf map `leaf : Nat → MonoForm`, tree height `h` (`2 ^ h` leaves starting at `off`), and
threshold `k`, defines `TH_k(leaf(off), ..., leaf(off + 2^h - 1))` recursively by exact binary
merge:
- `h = 0`: `k = 0 ↦ ⊤`, `k = 1 ↦ leaf off`, `k ≥ 2 ↦ ⊥`;
- `h + 1`: `⋁_{i = 0}^{min(k, 2^h)} (TH_i(left) ∧ TH_{k - i}(right))` (when `k ≤ 2 ^ (h + 1)`,
  and `⊥` for `k > 2 ^ (h + 1)`). -/
def divConqTHOf (leaf : Nat → MonoForm) : Nat → Nat → Nat → MonoForm
  | 0, _, 0 => .top
  | 0, off, 1 => leaf off
  | 0, _, _ + 2 => .bot
  | h + 1, off, k =>
      if k ≤ 2 ^ (h + 1) then
        let m := min k (2 ^ h)
        MonoForm.bigOr ((List.range (m + 1)).map fun i =>
          .and (divConqTHOf leaf h off i) (divConqTHOf leaf h (off + 2 ^ h) (k - i)))
      else .bot

/-- Standard divide-and-conquer monotone threshold `TH_k(x_0, ..., x_{n-1})` on `2 ^ h` leaves. -/
abbrev divConqTH (n h off k : Nat) : MonoForm :=
  divConqTHOf (inputLeaf n) h off k

/-- Punctured divide-and-conquer monotone threshold `TH_k(x_{-idx})` on `2 ^ h` leaves. -/
abbrev divConqTHDel (n h off idx k : Nat) : MonoForm :=
  divConqTHOf (puncturedLeaf n idx) h off k

/-- Hamming weight of `leaf` on `[off, off + len)` under assignment `α`. -/
def leafWeight (leaf : Nat → MonoForm) (α : Nat → Bool) (off : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 =>
      leafWeight leaf α off len + if (leaf (off + len)).eval α then 1 else 0

/-- Additive splitting of `leafWeight` across two adjacent blocks. -/
theorem leafWeight_add (leaf : Nat → MonoForm) (α : Nat → Bool) (off a : Nat) :
    ∀ b : Nat, leafWeight leaf α off (a + b) =
      leafWeight leaf α off a + leafWeight leaf α (off + a) b
  | 0 => by simp [leafWeight]
  | b + 1 => by
      have ih := leafWeight_add leaf α off a b
      rw [← Nat.add_assoc, leafWeight, leafWeight, ih, Nat.add_assoc, Nat.add_assoc]

/-- Upper bound `leafWeight leaf α off len ≤ len`. -/
theorem leafWeight_le (leaf : Nat → MonoForm) (α : Nat → Bool) (off : Nat) :
    ∀ len : Nat, leafWeight leaf α off len ≤ len
  | 0 => Nat.le_refl 0
  | len + 1 => by
      have ih := leafWeight_le leaf α off len
      dsimp only [leafWeight]
      split <;> omega

/-- **Exact Threshold Semantics of `divConqTHOf` (`eval_divConqTHOf_iff`):**
`(divConqTHOf leaf h off k).eval α = true ↔ k ≤ leafWeight leaf α off (2 ^ h)`. -/
theorem eval_divConqTHOf_iff (leaf : Nat → MonoForm) (α : Nat → Bool) :
    ∀ (h off k : Nat),
      (divConqTHOf leaf h off k).eval α = true ↔ k ≤ leafWeight leaf α off (2 ^ h)
  | 0, off, 0 => by simp [divConqTHOf, MonoForm.eval]
  | 0, off, 1 => by
      simp only [divConqTHOf, Nat.pow_zero, leafWeight, Nat.add_zero, Nat.zero_add]
      cases (leaf off).eval α <;> simp
  | 0, off, k + 2 => by
      have hle := leafWeight_le leaf α off 1
      simp only [divConqTHOf, MonoForm.eval, Nat.pow_zero]
      constructor
      · intro h; cases h
      · intro h; omega
  | h + 1, off, k => by
      have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ]; omega
      have hsplit : leafWeight leaf α off (2 ^ (h + 1)) =
          leafWeight leaf α off (2 ^ h) + leafWeight leaf α (off + 2 ^ h) (2 ^ h) := by
        rw [hpow, leafWeight_add]
      dsimp only [divConqTHOf]
      split
      · rename_i hkle
        rw [MonoForm.eval_bigOr, List.any_eq_true]
        constructor
        · rintro ⟨φ, hφ, hev⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hφ
          simp only [MonoForm.eval, Bool.and_eq_true] at hev
          have h1 := (eval_divConqTHOf_iff leaf α h off i).mp hev.1
          have h2 := (eval_divConqTHOf_iff leaf α h (off + 2 ^ h) (k - i)).mp hev.2
          have him : i ≤ k := by
            have := List.mem_range.mp hi; omega
          omega
        · intro hk
          let wL := leafWeight leaf α off (2 ^ h)
          let wR := leafWeight leaf α (off + 2 ^ h) (2 ^ h)
          have hwL_le : wL ≤ 2 ^ h := leafWeight_le leaf α off (2 ^ h)
          have hwR_le : wR ≤ 2 ^ h := leafWeight_le leaf α (off + 2 ^ h) (2 ^ h)
          let i := min k wL
          have hi_lt : i < min k (2 ^ h) + 1 := by omega
          have hi_le_wL : i ≤ wL := Nat.min_le_right k wL
          have hki_le_wR : k - i ≤ wR := by omega
          refine ⟨.and (divConqTHOf leaf h off i) (divConqTHOf leaf h (off + 2 ^ h) (k - i)),
            List.mem_map_of_mem (List.mem_range.mpr hi_lt), ?_⟩
          simp only [MonoForm.eval, Bool.and_eq_true]
          exact ⟨(eval_divConqTHOf_iff leaf α h off i).mpr hi_le_wL,
            (eval_divConqTHOf_iff leaf α h (off + 2 ^ h) (k - i)).mpr hki_le_wR⟩
      · rename_i hkgt
        have hle := leafWeight_le leaf α off (2 ^ (h + 1))
        simp only [MonoForm.eval, Bool.false_eq_true, false_iff]
        omega

/-- **Exact Quasi-Polynomial Size Bound for `divConqTHOf` (`size_divConqTHOf_le`):**
if every leaf has size `1`, then `(divConqTHOf leaf h off k).size ≤ (2 ^ (h + 2)) ^ (h + 1)`
(which is `n^{O(log n)}` when `2 ^ h = Θ(n)`!). -/
theorem size_divConqTHOf_le (leaf : Nat → MonoForm) (hleaf : ∀ i, (leaf i).size = 1) :
    ∀ (h off k : Nat), (divConqTHOf leaf h off k).size ≤ (2 ^ (h + 2)) ^ (h + 1)
  | 0, off, 0 => by simp [divConqTHOf, MonoForm.size]
  | 0, off, 1 => by simp [divConqTHOf, hleaf off]
  | 0, _, _ + 2 => by simp [divConqTHOf, MonoForm.size]
  | h + 1, off, k => by
      dsimp only [divConqTHOf]
      split
      · rename_i hkle
        set B := (2 ^ (h + 2)) ^ (h + 1)
        have hBpos : 1 ≤ B := Nat.pow_pos (Nat.pow_pos (by decide))
        let m := min k (2 ^ h)
        let terms := (List.range (m + 1)).map fun i =>
          MonoForm.and (divConqTHOf leaf h off i) (divConqTHOf leaf h (off + 2 ^ h) (k - i))
        have hterm_le : ∀ φ ∈ terms, φ.size ≤ 2 * B + 1 := by
          intro φ hφ
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
          have h1 := size_divConqTHOf_le leaf hleaf h off i
          have h2 := size_divConqTHOf_le leaf hleaf h (off + 2 ^ h) (k - i)
          simp only [MonoForm.size]; omega
        have hlist_le : ∀ fs : List MonoForm, (∀ φ ∈ fs, φ.size ≤ 2 * B + 1) →
            MonoForm.listSize fs ≤ fs.length * (2 * B + 1) := by
          intro fs hfs
          induction fs with
          | nil => simp [MonoForm.listSize]
          | cons f rest ih =>
              simp only [MonoForm.listSize, List.length_cons]
              have h1 := hfs f List.mem_cons_self
              have h2 := ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx))
              have hsm : (rest.length + 1) * (2 * B + 1) = rest.length * (2 * B + 1) + (2 * B + 1) :=
                Nat.succ_mul _ _
              omega
        have hbig := MonoForm.size_bigOr_le terms
        have hls := hlist_le terms hterm_le
        have htlen : terms.length = m + 1 := by simp [terms]
        have hmle : m + 1 ≤ 2 ^ h + 1 := by omega
        have hstep1 : (MonoForm.bigOr terms).size ≤ (2 ^ h + 1) * (2 * B + 2) + 1 := by
          have hmul : terms.length * (2 * B + 1) ≤ (2 ^ h + 1) * (2 * B + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          have hmul2 : (2 ^ h + 1) * (2 * B + 1) + (2 ^ h + 1) = (2 ^ h + 1) * (2 * B + 2) := by
            ring
          omega
        have hstep2 : (2 ^ h + 1) * (2 * B + 2) + 1 ≤ 2 ^ (h + 3) * B := by
          have hpow1 : 2 ^ h ≥ 1 := Nat.pow_pos (by decide)
          have hpow3 : 2 ^ (h + 3) = 8 * 2 ^ h := by
            rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; ring
          rw [hpow3]
          have hB4 : 4 ≤ B := by
            have hbase : 4 ≤ 2 ^ (h + 2) := by
              have : 2 ^ 2 ≤ 2 ^ (h + 2) := Nat.pow_le_pow_right (by decide) (by omega)
              simpa using this
            calc 4 ≤ 2 ^ (h + 2) := hbase
              _ = (2 ^ (h + 2)) ^ 1 := (Nat.pow_one _).symm
              _ ≤ (2 ^ (h + 2)) ^ (h + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2h_B : 2 * 2 ^ h ≤ 2 ^ h * B := by
            calc 2 * 2 ^ h = 2 ^ h * 2 := Nat.mul_comm _ _
              _ ≤ 2 ^ h * B := Nat.mul_le_mul_left _ (by omega)
          have h2B_2h : 2 * B ≤ 2 * 2 ^ h * B := by
            have : 2 ≤ 2 * 2 ^ h := by omega
            exact Nat.mul_le_mul_right B this
          have h3_le : 3 ≤ 2 ^ h * B := by
            have : 4 ≤ 2 ^ h * B := by
              calc 4 = 1 * 4 := by ring
                _ ≤ 2 ^ h * B := Nat.mul_le_mul hpow1 hB4
            omega
          have hexp : (2 ^ h + 1) * (2 * B + 2) + 1 =
              2 * 2 ^ h * B + 2 * 2 ^ h + 2 * B + 3 := by ring
          have hrhs : 8 * 2 ^ h * B = 2 * 2 ^ h * B + 2 ^ h * B + 2 * 2 ^ h * B + 2 ^ h * B +
              2 * 2 ^ h * B := by ring
          omega
        have hstep3 : 2 ^ (h + 3) * B ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := by
          have hpow_le : B ≤ (2 ^ (h + 3)) ^ (h + 1) :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) (h + 1)
          calc 2 ^ (h + 3) * B ≤ 2 ^ (h + 3) * (2 ^ (h + 3)) ^ (h + 1) :=
                Nat.mul_le_mul_left _ hpow_le
            _ = (2 ^ (h + 3)) ^ (h + 1) * 2 ^ (h + 3) := Nat.mul_comm _ _
            _ = (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := (Nat.pow_succ _ _).symm
        exact Nat.le_trans hstep1 (Nat.le_trans hstep2 hstep3)
      · simp only [MonoForm.size]
        exact Nat.pow_pos (Nat.pow_pos (by decide))

/-- `maxVarSucc` of `divConqTHOf` is bounded by `N` whenever every leaf has `maxVarSucc ≤ N`. -/
theorem maxVarSucc_divConqTHOf_le (leaf : Nat → MonoForm) (N : Nat)
    (hleaf : ∀ i, (leaf i).maxVarSucc ≤ N) :
    ∀ (h off k : Nat), (divConqTHOf leaf h off k).maxVarSucc ≤ N
  | 0, _, 0 => Nat.zero_le N
  | 0, off, 1 => hleaf off
  | 0, _, _ + 2 => Nat.zero_le N
  | h + 1, off, k => by
      dsimp only [divConqTHOf]
      split
      · refine Nat.le_trans (MonoForm.maxVarSucc_bigOr_le _) ?_
        have hlist : ∀ fs : List MonoForm, (∀ φ ∈ fs, φ.maxVarSucc ≤ N) →
            MonoForm.listMaxVarSucc fs ≤ N := by
          intro fs hfs
          induction fs with
          | nil => exact Nat.zero_le N
          | cons f rest ih =>
              exact Nat.max_le.mpr ⟨hfs f List.mem_cons_self,
                ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx))⟩
        apply hlist
        intro φ hφ
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
        exact Nat.max_le.mpr ⟨maxVarSucc_divConqTHOf_le leaf N hleaf h off i,
          maxVarSucc_divConqTHOf_le leaf N hleaf h (off + 2 ^ h) (k - i)⟩
      · exact Nat.zero_le N

/-- Every `inputLeaf n i` has size `1` and `maxVarSucc ≤ n`. -/
theorem inputLeaf_size_maxVar (n i : Nat) :
    (inputLeaf n i).size = 1 ∧ (inputLeaf n i).maxVarSucc ≤ n := by
  unfold inputLeaf
  split
  · rename_i h; exact ⟨rfl, h⟩
  · exact ⟨rfl, Nat.zero_le n⟩

/-- Every `puncturedLeaf n idx i` has size `1` and `maxVarSucc ≤ n`. -/
theorem puncturedLeaf_size_maxVar (n idx i : Nat) :
    (puncturedLeaf n idx i).size = 1 ∧ (puncturedLeaf n idx i).maxVarSucc ≤ n := by
  unfold puncturedLeaf
  split
  · exact ⟨rfl, Nat.zero_le n⟩
  · exact inputLeaf_size_maxVar n i

/-- Outside the subtree `[off, off + 2^h)`, `divConqTHOf` depends only on leaves inside `[off, off + 2^h)`. -/
theorem divConqTHOf_congr (leaf₁ leaf₂ : Nat → MonoForm) :
    ∀ (h off k : Nat),
      (∀ i, off ≤ i → i < off + 2 ^ h → leaf₁ i = leaf₂ i) →
      divConqTHOf leaf₁ h off k = divConqTHOf leaf₂ h off k
  | 0, _, 0, _ => rfl
  | 0, off, 1, h => h off (Nat.le_refl off) (by simp)
  | 0, _, _ + 2, _ => rfl
  | h + 1, off, k, hc => by
      have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ]; omega
      dsimp only [divConqTHOf]
      split
      · congr 1
        apply List.map_congr_left
        intro i _
        rw [divConqTHOf_congr leaf₁ leaf₂ h off i (fun j hj1 hj2 => hc j hj1 (by omega)),
          divConqTHOf_congr leaf₁ leaf₂ h (off + 2 ^ h) (k - i)
            (fun j hj1 hj2 => hc j (by omega) (by omega))]
      · rfl

/-- If `idx` lies outside `[off, off + 2^h)`, then `divConqTHDel n h off idx k = divConqTH n h off k`. -/
theorem divConqTHDel_eq_of_not_mem {n h off idx k : Nat}
    (hnot : idx < off ∨ off + 2 ^ h ≤ idx) :
    divConqTHDel n h off idx k = divConqTH n h off k := by
  apply divConqTHOf_congr
  intro i hi1 hi2
  unfold puncturedLeaf
  have hne : i ≠ idx := by omega
  simp [hne]

/-- Width budget function for `divConqTHOf` proofs at height `h`:
`thWidth h := 4 * (2 ^ (h + 2)) ^ (h + 1) + 16`. -/
def thWidth (h : Nat) : Nat :=
  4 * (2 ^ (h + 2)) ^ (h + 1) + 16

/-- Monotonicity of `thWidth` in height `h`. -/
theorem thWidth_mono {h₁ h₂ : Nat} (hle : h₁ ≤ h₂) : thWidth h₁ ≤ thWidth h₂ := by
  dsimp only [thWidth]
  have h1 : (2 ^ (h₁ + 2)) ^ (h₁ + 1) ≤ (2 ^ (h₂ + 2)) ^ (h₂ + 1) :=
    Nat.le_trans
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) (h₁ + 1))
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by omega))
  omega

/-- Every single-formula or pair-formula `divConqTHOf` sequent fits inside `thWidth h`. -/
private theorem size_le_thWidth_helper (leaf : Nat → MonoForm) (hleaf : ∀ i, (leaf i).size = 1)
    {h h' : Nat} (hh : h ≤ h') (off k : Nat) :
    (divConqTHOf leaf h off k).size ≤ (2 ^ (h' + 2)) ^ (h' + 1) := by
  have h1 := size_divConqTHOf_le leaf hleaf h off k
  have h2 : (2 ^ (h + 2)) ^ (h + 1) ≤ (2 ^ (h' + 2)) ^ (h' + 1) :=
    Nat.le_trans
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) (h + 1))
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by omega))
  exact Nat.le_trans h1 h2

/-! ## Section 4: Constructive `MLK` Proofs of All AGP Threshold & Slice Axioms -/

/-- **AGP Boundary Axiom 1 (`⊢ TH_0`):** for every height `h` and offset `off`, `MLK` proves
`⊢ divConqTHOf leaf h off 0` in at most `2 * 2 ^ h - 1` lines! -/
theorem mlk_th_zero (leaf : Nat → MonoForm) (hleaf : ∀ i, (leaf i).size = 1)
    {hyps avail : List MonoSequent} :
    ∀ (h off : Nat),
      MLKDerives hyps avail (thWidth h) ⟨[], [divConqTHOf leaf h off 0]⟩ (2 * 2 ^ h - 1)
  | 0, off => by
      dsimp only [divConqTHOf]
      exact MLKDerives.topR (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, thWidth])
  | h + 1, off => by
      have ihL := (mlk_th_zero leaf hleaf (hyps := hyps) (avail := avail) h off).mono
        (thWidth_mono (Nat.le_succ h)) (Nat.le_refl _)
      have ihR := (mlk_th_zero leaf hleaf (hyps := hyps) (avail := avail) h (off + 2 ^ h)).mono
        (thWidth_mono (Nat.le_succ h)) (Nat.le_refl _)
      have hszL := size_le_thWidth_helper leaf hleaf (Nat.le_succ h) off 0
      have hszR := size_le_thWidth_helper leaf hleaf (Nat.le_succ h) (off + 2 ^ h) 0
      have hconj := MLKDerives.andR ihL ihR (by
        simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, thWidth]; omega)
      have heq : divConqTHOf leaf (h + 1) off 0 =
          .and (divConqTHOf leaf h off 0) (divConqTHOf leaf h (off + 2 ^ h) 0) := by
        simp [divConqTHOf, MonoForm.bigOr]
      rw [heq]
      have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ h := Nat.pow_pos (by decide)
      exact hconj.mono (Nat.le_refl _) (by omega)

/-- **AGP Boundary Axiom 2 (`TH_k ⊢` for `k > 2^h`):** immediate 1-line `⊥L` proof! -/
theorem mlk_th_gt (leaf : Nat → MonoForm) {hyps avail : List MonoSequent}
    {h off k : Nat} (hk : 2 ^ h < k) :
    MLKDerives hyps avail (thWidth h) ⟨[divConqTHOf leaf h off k], []⟩ 1 := by
  have heq : divConqTHOf leaf h off k = .bot := by
    cases h with
    | zero =>
        simp only [Nat.pow_zero] at hk
        match k, hk with
        | _ + 2, _ => rfl
    | succ h' =>
        have hnot : ¬ k ≤ 2 ^ (h' + 1) := by omega
        simp [divConqTHOf, hnot]
  rw [heq]
  exact MLKDerives.botL (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, thWidth])

/-- Helper: from `A₁ ⊢ B₁` (in `s₁` steps) and `A₂ ⊢ B₂` (in `s₂` steps), derive
`A₁ ∧ A₂ ⊢ B₁ ∧ B₂` in `s₁ + s₂ + 3` steps. -/
private theorem mlk_and_mono {hyps avail : List MonoSequent} {w s₁ s₂ : Nat}
    {A₁ A₂ B₁ B₂ : MonoForm}
    (h₁ : MLKDerives hyps avail w ⟨[A₁], [B₁]⟩ s₁)
    (h₂ : MLKDerives hyps avail w ⟨[A₂], [B₂]⟩ s₂)
    (hw : A₁.size + A₂.size + B₁.size + B₂.size + 4 ≤ w) :
    MLKDerives hyps avail w ⟨[.and A₁ A₂], [.and B₁ B₂]⟩ (s₁ + s₂ + 3) := by
  have hl1 : MLKDerives hyps avail w ⟨[.and A₁ A₂], [B₁]⟩ (s₁ + 1) :=
    MLKDerives.andL1 h₁ (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
  have hl2 : MLKDerives hyps avail w ⟨[.and A₁ A₂], [B₂]⟩ (s₂ + 1) :=
    MLKDerives.andL2 h₂ (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
  exact (MLKDerives.andR hl1 hl2 (by
    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)).mono
    (Nat.le_refl _) (by omega)

/-- Helper: from `Γ, A₁ ⊢ B₁, Δ` and `Γ, A₂ ⊢ B₂, Δ`, derive `Γ, A₁ ∧ A₂ ⊢ B₁ ∧ B₂, Δ`. -/
private theorem mlk_and_mono_ctx {hyps avail : List MonoSequent} {w s₁ s₂ : Nat}
    {A₁ A₂ B₁ B₂ : MonoForm} {Γ Δ : List MonoForm}
    (h₁ : MLKDerives hyps avail w ⟨A₁ :: Γ, B₁ :: Δ⟩ s₁)
    (h₂ : MLKDerives hyps avail w ⟨A₂ :: Γ, B₂ :: Δ⟩ s₂)
    (hw : A₁.size + A₂.size + B₁.size + B₂.size +
        MonoForm.listSize Γ + MonoForm.listSize Δ + 4 ≤ w) :
    MLKDerives hyps avail w ⟨.and A₁ A₂ :: Γ, .and B₁ B₂ :: Δ⟩ (s₁ + s₂ + 3) := by
  have hl1 : MLKDerives hyps avail w ⟨.and A₁ A₂ :: Γ, B₁ :: Δ⟩ (s₁ + 1) :=
    MLKDerives.andL1 h₁ (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
  have hl2 : MLKDerives hyps avail w ⟨.and A₁ A₂ :: Γ, B₂ :: Δ⟩ (s₂ + 1) :=
    MLKDerives.andL2 h₂ (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
  exact (MLKDerives.andR hl1 hl2 (by
    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)).mono
    (Nat.le_refl _) (by omega)

/-- List of all monotonicity sequents `TH_{k+1} ⊢ TH_k` for `k = 0 .. 2^h` at subtree `(h, off)`. -/
def monoTargets (leaf : Nat → MonoForm) (h off : Nat) : List MonoSequent :=
  (List.range (2 ^ h + 1)).map fun k =>
    ⟨[divConqTHOf leaf h off (k + 1)], [divConqTHOf leaf h off k]⟩

/-- Polynomial step budget for deriving ALL monotonicity sequents at subtree `(h, off)` via DAG
sharing: `monoAllSteps h := 64 * (2 ^ h) ^ 3` (strictly `O(n^3)` lines!). -/
def monoAllSteps (h : Nat) : Nat :=
  64 * (2 ^ h) ^ 3

/-- Helper inequality: `4 * (2 ^ (h + 2)) ^ (h + 1) ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1)`. -/
private theorem four_mul_thBound_le (h : Nat) :
    4 * (2 ^ (h + 2)) ^ (h + 1) ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := by
  have h1 : (2 ^ (h + 2)) ^ (h + 1) ≤ (2 ^ (h + 3)) ^ (h + 1) :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) (h + 1)
  have h2 : 4 ≤ 2 ^ (h + 3) := by
    have : 2 ^ 2 ≤ 2 ^ (h + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  calc 4 * (2 ^ (h + 2)) ^ (h + 1)
      ≤ 2 ^ (h + 3) * (2 ^ (h + 3)) ^ (h + 1) := Nat.mul_le_mul h2 h1
    _ = (2 ^ (h + 3)) ^ (h + 1) * 2 ^ (h + 3) := Nat.mul_comm _ _
    _ = (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := (Nat.pow_succ _ _).symm

/-- **DAG-Shared `MLK` Derivation of ALL Monotonicity Axioms (`mlk_th_mono_all`):**
derives `TH_{k+1} ⊢ TH_k` simultaneously for ALL `k ≤ 2 ^ h` in at most `64 * (2 ^ h) ^ 3` lines
(strictly polynomial `O(n^3)`!) and sequent width `≤ thWidth h`. -/
theorem mlk_th_mono_all (leaf : Nat → MonoForm) (hleaf : ∀ i, (leaf i).size = 1)
    {hyps avail : List MonoSequent} :
    ∀ (h off : Nat),
      MLKDerivesAll hyps avail (thWidth h) (monoTargets leaf h off) (monoAllSteps h)
  | 0, off => by
      have h0 : MLKDerives hyps avail (thWidth 0)
          ⟨[divConqTHOf leaf 0 off 1], [divConqTHOf leaf 0 off 0]⟩ 2 := by
        dsimp only [divConqTHOf]
        have htop : MLKDerives hyps avail (thWidth 0) ⟨[], [.top]⟩ 1 :=
          MLKDerives.topR (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, thWidth])
        exact MLKDerives.struct htop (fun _ h => nomatch h) (fun x hx => hx) (by
          simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf off, thWidth])
      have h1 : MLKDerives hyps avail (thWidth 0)
          ⟨[divConqTHOf leaf 0 off 2], [divConqTHOf leaf 0 off 1]⟩ 2 := by
        dsimp only [divConqTHOf]
        have hbot : MLKDerives hyps avail (thWidth 0) ⟨[.bot], []⟩ 1 :=
          MLKDerives.botL (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, thWidth])
        exact MLKDerives.struct hbot (fun x hx => hx) (fun _ h => nomatch h) (by
          simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf off, thWidth])
      have hall := MLKDerivesAll.of_forall (s := 2) (monoTargets leaf 0 off) (fun T hT => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hT
        have hkl : k < 2 := by simpa using List.mem_range.mp hk
        match k, hkl with
        | 0, _ => exact h0
        | 1, _ => exact h1)
      exact hall.mono (Nat.le_refl _) (by simp [monoTargets, monoAllSteps])
  | h + 1, off => by
      have hW_sub : thWidth h ≤ thWidth (h + 1) := thWidth_mono (Nat.le_succ h)
      have ihL := (mlk_th_mono_all leaf hleaf (hyps := hyps) (avail := avail) h off).mono
        hW_sub (Nat.le_refl _)
      have ihR := (mlk_th_mono_all leaf hleaf (hyps := hyps)
        (avail := monoTargets leaf h off ++ avail) h (off + 2 ^ h)).mono hW_sub (Nat.le_refl _)
      have ihLR := MLKDerivesAll.append ihL ihR
      set avail' := (monoTargets leaf h off ++ monoTargets leaf h (off + 2 ^ h)) ++ avail
      have hstep_one : ∀ T ∈ monoTargets leaf (h + 1) off,
          MLKDerives hyps avail' (thWidth (h + 1)) T ((2 ^ h + 1) * (2 ^ h + 8) + 2) := by
        intro T hT
        obtain ⟨k, hk_rng, rfl⟩ := List.mem_map.mp hT
        have hk_le : k ≤ 2 ^ (h + 1) := by have := List.mem_range.mp hk_rng; omega
        by_cases hgt : 2 ^ (h + 1) < k + 1
        · have hbot := mlk_th_gt leaf (hyps := hyps) (avail := avail') (h := h + 1) (off := off) hgt
          have hszL := size_le_thWidth_helper leaf hleaf (Nat.le_refl (h + 1)) off (k + 1)
          have hszR := size_le_thWidth_helper leaf hleaf (Nat.le_refl (h + 1)) off k
          exact (MLKDerives.struct hbot (fun x hx => hx) (fun _ h => nomatch h) (by
            simp only [MonoSequent.size, MonoForm.listSize, thWidth]; omega)).mono
            (Nat.le_refl _) (by omega)
        · have hkle1 : k + 1 ≤ 2 ^ (h + 1) := by omega
          have hkle0 : k ≤ 2 ^ (h + 1) := by omega
          let m1 := min (k + 1) (2 ^ h)
          let m0 := min k (2 ^ h)
          let terms1 := (List.range (m1 + 1)).map fun i =>
            MonoForm.and (divConqTHOf leaf h off i) (divConqTHOf leaf h (off + 2 ^ h) (k + 1 - i))
          let terms0 := (List.range (m0 + 1)).map fun i =>
            MonoForm.and (divConqTHOf leaf h off i) (divConqTHOf leaf h (off + 2 ^ h) (k - i))
          have hL_eq : divConqTHOf leaf (h + 1) off (k + 1) = MonoForm.bigOr terms1 := by
            simp [divConqTHOf, hkle1, terms1, m1]
          have hR_eq : divConqTHOf leaf (h + 1) off k = MonoForm.bigOr terms0 := by
            simp [divConqTHOf, hkle0, terms0, m0]
          rw [hL_eq, hR_eq]
          have hpow_step := four_mul_thBound_le h
          have hsz_bigR : (MonoForm.bigOr terms0).size ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := by
            rw [← hR_eq]; exact size_le_thWidth_helper leaf hleaf (Nat.le_refl (h + 1)) off k
          have hsub_le_half : ∀ off' j,
              (divConqTHOf leaf h off' j).size ≤ (2 ^ (h + 2)) ^ (h + 1) :=
            fun off' j => size_divConqTHOf_le leaf hleaf h off' j
          have hterm_steps : ∀ φ ∈ terms1,
              MLKDerives hyps avail' (thWidth (h + 1)) ⟨[φ], [MonoForm.bigOr terms0]⟩
                (2 ^ h + 7) := by
            intro φ hφ
            obtain ⟨i, hi_rng, rfl⟩ := List.mem_map.mp hφ
            have hi_le : i ≤ m1 := by have := List.mem_range.mp hi_rng; omega
            have hlen0 : terms0.length ≤ 2 ^ h + 1 := by simp [terms0, m0]
            cases i with
            | zero =>
                -- Either `k ≤ 2^h` (so `TH_{k+1}(R) ⊢ TH_k(R)` is in `avail'`), or `k > 2^h`
                -- (so `TH_{k+1}(R)` is `⊥` and `mlk_th_gt` gives it in 2 steps)!
                have hR_mono : MLKDerives hyps avail' (thWidth (h + 1))
                    ⟨[divConqTHOf leaf h (off + 2 ^ h) (k + 1)],
                     [divConqTHOf leaf h (off + 2 ^ h) k]⟩ 2 := by
                  by_cases hkR : k ≤ 2 ^ h
                  · have hmR : (⟨[divConqTHOf leaf h (off + 2 ^ h) (k + 1)],
                        [divConqTHOf leaf h (off + 2 ^ h) k]⟩ : MonoSequent) ∈ avail' := by
                      apply List.mem_append_left
                      apply List.mem_append_right
                      exact List.mem_map_of_mem (List.mem_range.mpr (by omega))
                    exact (MLKDerives.of_mem hmR).mono (Nat.le_refl _) (by omega)
                  · have hbot := (mlk_th_gt leaf (hyps := hyps) (avail := avail')
                      (h := h) (off := off + 2 ^ h) (k := k + 1) (by omega)).mono hW_sub (Nat.le_refl _)
                    exact MLKDerives.struct hbot (fun x hx => hx) (fun _ h => nomatch h) (by
                      have h1 := hsub_le_half (off + 2 ^ h) (k + 1)
                      have h2 := hsub_le_half (off + 2 ^ h) k
                      simp only [MonoSequent.size, MonoForm.listSize, thWidth]; omega)
                have haxL : MLKDerives hyps avail' (thWidth (h + 1))
                    ⟨[divConqTHOf leaf h off 0], [divConqTHOf leaf h off 0]⟩ 1 :=
                  MLKDerives.ax _ (by
                    have := hsub_le_half off 0
                    simp only [MonoSequent.size, MonoForm.listSize, thWidth]; omega)
                have hand := mlk_and_mono haxL hR_mono (by
                  have h1 := hsub_le_half off 0
                  have h2 := hsub_le_half (off + 2 ^ h) (k + 1)
                  have h3 := hsub_le_half (off + 2 ^ h) k
                  simp only [thWidth]; omega)
                have hmem0 : MonoForm.and (divConqTHOf leaf h off 0)
                    (divConqTHOf leaf h (off + 2 ^ h) (k - 0)) ∈ terms0 :=
                  List.mem_map_of_mem (List.mem_range.mpr (by omega))
                have hbigR := MLKDerives.bigOrR terms0 hmem0 (by simpa using hand) (by
                  have h1 := hsub_le_half off 0
                  have h2 := hsub_le_half (off + 2 ^ h) (k + 1)
                  simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, thWidth]; omega)
                exact hbigR.mono (Nat.le_refl _) (by omega)
            | succ i' =>
                have hi'_le : i' ≤ m0 := by dsimp only [m0, m1] at hi_le ⊢; omega
                have hsub_eq : k + 1 - (i' + 1) = k - i' := by omega
                rw [hsub_eq]
                have hi'_le_pow : i' ≤ 2 ^ h := by dsimp only [m0] at hi'_le; omega
                have hmL : (⟨[divConqTHOf leaf h off (i' + 1)],
                    [divConqTHOf leaf h off i']⟩ : MonoSequent) ∈ avail' := by
                  apply List.mem_append_left
                  apply List.mem_append_left
                  exact List.mem_map_of_mem (List.mem_range.mpr (by omega))
                have hL_mono : MLKDerives hyps avail' (thWidth (h + 1))
                    ⟨[divConqTHOf leaf h off (i' + 1)], [divConqTHOf leaf h off i']⟩ 0 :=
                  MLKDerives.of_mem hmL
                have haxR : MLKDerives hyps avail' (thWidth (h + 1))
                    ⟨[divConqTHOf leaf h (off + 2 ^ h) (k - i')],
                     [divConqTHOf leaf h (off + 2 ^ h) (k - i')]⟩ 1 :=
                  MLKDerives.ax _ (by
                    have := hsub_le_half (off + 2 ^ h) (k - i')
                    simp only [MonoSequent.size, MonoForm.listSize, thWidth]; omega)
                have hand := mlk_and_mono hL_mono haxR (by
                  have h1 := hsub_le_half off (i' + 1)
                  have h2 := hsub_le_half off i'
                  have h3 := hsub_le_half (off + 2 ^ h) (k - i')
                  simp only [thWidth]; omega)
                have hmem0 : MonoForm.and (divConqTHOf leaf h off i')
                    (divConqTHOf leaf h (off + 2 ^ h) (k - i')) ∈ terms0 :=
                  List.mem_map_of_mem (List.mem_range.mpr (by omega))
                have hbigR := MLKDerives.bigOrR terms0 hmem0 hand (by
                  have h1 := hsub_le_half off (i' + 1)
                  have h2 := hsub_le_half (off + 2 ^ h) (k - i')
                  simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, thWidth]; omega)
                exact hbigR.mono (Nat.le_refl _) (by omega)
          have hbigL := MLKDerives.bigOrL terms1 hterm_steps (by
            have h1 : (MonoForm.bigOr terms1).size ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := by
              rw [← hL_eq]; exact size_le_thWidth_helper leaf hleaf (Nat.le_refl (h + 1)) off (k + 1)
            simp only [MonoSequent.size, MonoForm.listSize, thWidth]; omega)
          have hlen1 : terms1.length ≤ 2 ^ h + 1 := by simp [terms1, m1]
          refine hbigL.mono (Nat.le_refl _) ?_
          have hmul : terms1.length * (2 ^ h + 7 + 1) ≤ (2 ^ h + 1) * (2 ^ h + 8) :=
            Nat.mul_le_mul_right _ hlen1
          omega
      have hall_top := MLKDerivesAll.of_forall (monoTargets leaf (h + 1) off) hstep_one
      have hcomb := MLKDerivesAll.append ihLR hall_top
      -- Extract `monoTargets leaf (h + 1) off` from the appended target list!
      have hfin : MLKDerivesAll hyps avail (thWidth (h + 1)) (monoTargets leaf (h + 1) off)
          ((monoAllSteps h + monoAllSteps h) +
            (monoTargets leaf (h + 1) off).length * ((2 ^ h + 1) * (2 ^ h + 8) + 2)) := by
        intro b hb
        obtain ⟨b', hm, hl, hp, hs⟩ := hcomb b hb
        exact ⟨b', fun T hT => hm T (List.mem_append_right _ hT), hl, hp, hs⟩
      refine hfin.mono (Nat.le_refl _) ?_
      have hlen_top : (monoTargets leaf (h + 1) off).length = 2 ^ (h + 1) + 1 := by
        simp [monoTargets]
      rw [hlen_top]
      dsimp only [monoAllSteps]
      have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      set N := 2 ^ h
      have hN : 1 ≤ N := Nat.pow_pos (by decide)
      have hN2 : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left N hN
      have hN3 : N ^ 2 ≤ N ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hN
      have h1_N3 : 1 ≤ N ^ 3 := Nat.le_trans hN (Nat.le_trans hN2 hN3)
      have hN_N3 : N ≤ N ^ 3 := Nat.le_trans hN2 hN3
      have hlhs : (64 * N ^ 3 + 64 * N ^ 3) + (2 * N + 1) * ((N + 1) * (N + 8) + 2) =
          130 * N ^ 3 + 19 * N ^ 2 + 29 * N + 10 := by ring
      have hrhs : 64 * (2 * N) ^ 3 = 512 * N ^ 3 := by ring
      omega

/-- **AGP Monotonicity Axiom (`TH_{k+1} ⊢ TH_k`) in pure `MLK`:**
for every `h`, `off`, and `k`, `MLK` derives `divConqTHOf leaf h off (k + 1) ⊢ divConqTHOf leaf h
off k` in at most `64 * (2 ^ h) ^ 3` lines (strictly polynomial `O(n^3)`!) and width `≤ thWidth h`. -/
theorem mlk_th_mono (leaf : Nat → MonoForm) (hleaf : ∀ i, (leaf i).size = 1)
    {hyps avail : List MonoSequent} (h off k : Nat) :
    MLKDerives hyps avail (thWidth h)
      ⟨[divConqTHOf leaf h off (k + 1)], [divConqTHOf leaf h off k]⟩ (monoAllSteps h) := by
  by_cases hk : k ≤ 2 ^ h
  · have hm : (⟨[divConqTHOf leaf h off (k + 1)], [divConqTHOf leaf h off k]⟩ : MonoSequent) ∈
        monoTargets leaf h off := List.mem_map_of_mem (List.mem_range.mpr (by omega))
    exact MLKDerivesAll.extract (mlk_th_mono_all leaf hleaf h off) hm
  · have hbot := mlk_th_gt leaf (hyps := hyps) (avail := avail) (h := h) (off := off)
      (k := k + 1) (by omega)
    have hszL := size_le_thWidth_helper leaf hleaf (Nat.le_refl h) off (k + 1)
    have hszR := size_le_thWidth_helper leaf hleaf (Nat.le_refl h) off k
    have hpos : 2 ≤ monoAllSteps h := by
      have : 1 ≤ (2 ^ h) ^ 3 := Nat.pow_pos (Nat.pow_pos (by decide))
      dsimp only [monoAllSteps]; omega
    exact (MLKDerives.struct hbot (fun x hx => hx) (fun _ h => nomatch h) (by
      simp only [MonoSequent.size, MonoForm.listSize, thWidth]; omega)).mono (Nat.le_refl _) hpos

/-! ### AGP Slice-Negation Duality Axioms in Pure `MLK` (Root-to-Leaf Path Induction!) -/

/-- Positive slice-duality targets for index `idx` at subtree `(h, off)`:
all sequents `x_idx, TH_k(x_{-idx}) ⊢ TH_{k+1}(x)` for `k = 0 .. 2 ^ h`. -/
def slicePosTargets (n h off idx : Nat) : List MonoSequent :=
  (List.range (2 ^ h + 1)).map fun k =>
    ⟨[inputLeaf n idx, divConqTHDel n h off idx k], [divConqTH n h off (k + 1)]⟩

/-- Polynomial step budget for slice-duality path induction: `slicePathSteps h := 64 * (2 ^ h) ^ 3`. -/
def slicePathSteps (h : Nat) : Nat :=
  64 * (2 ^ h) ^ 3

/-- **AGP Positive Slice-Duality (`x_i, TH_k(x_{-i}) ⊢ TH_{k+1}(x)`) in pure `MLK`:**
proved constructively by descending the SINGLE root-to-leaf path containing `idx` (`off ≤ idx <
off + 2 ^ h`), using DAG-shared `MLKDerivesAll` in at most `64 * (2 ^ h) ^ 3` lines (`O(n^3)`)
and width `≤ thWidth h`! -/
theorem mlk_slice_duality_pos_all (n idx : Nat) {hyps avail : List MonoSequent} :
    ∀ (h off : Nat), off ≤ idx → idx < off + 2 ^ h →
      MLKDerivesAll hyps avail (thWidth h) (slicePosTargets n h off idx) (slicePathSteps h)
  | 0, off, h1, h2 => by
      have heq : idx = off := by simp at h2; omega
      subst heq
      have hleaf_sz := (inputLeaf_size_maxVar n idx).1
      -- `k = 0`: `x_idx, ⊤ ⊢ x_idx` (ax + struct = 2 steps)
      have hk0 : MLKDerives hyps avail (thWidth 0)
          ⟨[inputLeaf n idx, divConqTHDel n 0 idx idx 0], [divConqTH n 0 idx 1]⟩ 2 := by
        dsimp only [divConqTHDel, divConqTH, divConqTHOf]
        have hax := MLKDerives.ax (hyps := hyps) (avail := avail) (w := thWidth 0) (inputLeaf n idx)
          (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, thWidth])
        exact MLKDerives.struct hax
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (fun x hx => hx)
          (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz, thWidth])
      -- `k = 1`: `x_idx, ⊥ ⊢ ⊥` (botL + struct = 2 steps)
      have hk1 : MLKDerives hyps avail (thWidth 0)
          ⟨[inputLeaf n idx, divConqTHDel n 0 idx idx 1], [divConqTH n 0 idx 2]⟩ 2 := by
        dsimp only [divConqTHDel, divConqTH, divConqTHOf, puncturedLeaf]
        simp only [↓reduceIte]
        have hbot := MLKDerives.botL (hyps := hyps) (avail := avail) (w := thWidth 0)
          (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, thWidth])
        exact MLKDerives.struct hbot
          (fun x hx => by
            rw [List.mem_singleton.mp hx]
            exact List.mem_cons_of_mem _ List.mem_cons_self)
          (fun _ h => nomatch h)
          (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz, thWidth])
      have hall := MLKDerivesAll.of_forall (s := 2) (slicePosTargets n 0 idx idx) (fun T hT => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hT
        have hkl : k < 2 := by simpa using List.mem_range.mp hk
        match k, hkl with
        | 0, _ => exact hk0
        | 1, _ => exact hk1)
      exact hall.mono (Nat.le_refl _) (by simp [slicePosTargets, slicePathSteps])
  | h + 1, off, h1, h2 => by
      have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ]; omega
      have hW_sub : thWidth h ≤ thWidth (h + 1) := thWidth_mono (Nat.le_succ h)
      have hleaf_in : ∀ i, (inputLeaf n i).size = 1 := fun i => (inputLeaf_size_maxVar n i).1
      have hleaf_del : ∀ i, (puncturedLeaf n idx i).size = 1 :=
        fun i => (puncturedLeaf_size_maxVar n idx i).1
      have hpow_step := four_mul_thBound_le h
      have hsub_in : ∀ off' j, (divConqTH n h off' j).size ≤ (2 ^ (h + 2)) ^ (h + 1) :=
        fun off' j => size_divConqTHOf_le (inputLeaf n) hleaf_in h off' j
      have hsub_del : ∀ off' j, (divConqTHDel n h off' idx j).size ≤ (2 ^ (h + 2)) ^ (h + 1) :=
        fun off' j => size_divConqTHOf_le (puncturedLeaf n idx) hleaf_del h off' j
      -- Branch on whether `idx` is in the left half `[off, off + 2^h)` or right half `[off + 2^h, off + 2^(h+1))`!
      by_cases hleft : idx < off + 2 ^ h
      · -- `idx` is in the LEFT half: right half has `TH_j(R_{-idx}) = TH_j(R)` identically!
        have hReq : ∀ j, divConqTHDel n h (off + 2 ^ h) idx j = divConqTH n h (off + 2 ^ h) j :=
          fun j => divConqTHDel_eq_of_not_mem (Or.inl hleft)
        have ihL := (mlk_slice_duality_pos_all n idx (hyps := hyps) (avail := avail)
          h off h1 hleft).mono hW_sub (Nat.le_refl _)
        set avail' := slicePosTargets n h off idx ++ avail
        have hstep_one : ∀ T ∈ slicePosTargets n (h + 1) off idx,
            MLKDerives hyps avail' (thWidth (h + 1)) T ((2 ^ h + 1) * (2 ^ h + 9) + 4) := by
          intro T hT
          obtain ⟨k, hk_rng, rfl⟩ := List.mem_map.mp hT
          have hk_le : k ≤ 2 ^ (h + 1) := by have := List.mem_range.mp hk_rng; omega
          by_cases hgt : 2 ^ (h + 1) < k + 1
          · -- `k = 2^(h+1)`: every term `i + j = 2^(h+1)` in `TH_k(L_{-idx} ++ R)` has either
            -- `i = 2^h` (`TH_{2^h}(L_{-idx})` with `x_idx` gives `TH_{2^h+1}(L) = ⊥` via `avail'`)
            -- or `j > 2^h` (impossible since `i ≤ 2^h` ⇒ `i = 2^h` and `j = 2^h`!).
            -- Actually `k = 2^(h+1)` ⇒ `m = 2^h`, so for `i < 2^h`, `k - i > 2^h` (`TH_{k-i}(R) = ⊥`!),
            -- and for `i = 2^h`, `x_idx, TH_{2^h}(L_{-idx}) ⊢ TH_{2^h+1}(L) = ⊥` via `avail'` + `botL` + `cut`!
            have hkeq : k = 2 ^ (h + 1) := by omega
            subst hkeq
            let m := min (2 ^ (h + 1)) (2 ^ h)
            let terms := (List.range (m + 1)).map fun i =>
              MonoForm.and (divConqTHDel n h off idx i)
                (divConqTHDel n h (off + 2 ^ h) idx (2 ^ (h + 1) - i))
            have hL_eq : divConqTHDel n (h + 1) off idx (2 ^ (h + 1)) = MonoForm.bigOr terms := by
              simp [divConqTHDel, divConqTHOf, terms, m]
            have hR_eq : divConqTH n (h + 1) off (2 ^ (h + 1) + 1) = .bot := by
              simp [divConqTH, divConqTHOf]
            -- Put `bigOr terms` at head of LHS using `struct` at the end!
            have hterm : ∀ φ ∈ terms,
                MLKDerives hyps avail' (thWidth (h + 1)) ⟨[φ, inputLeaf n idx], [.bot]⟩ 5 := by
              intro φ hφ
              obtain ⟨i, hi_rng, rfl⟩ := List.mem_map.mp hφ
              have hi_le : i ≤ 2 ^ h := by have := List.mem_range.mp hi_rng; dsimp only [m] at this; omega
              by_cases hilt : i < 2 ^ h
              · -- `2^(h+1) - i > 2^h`, so right conjunct is `⊥`!
                have hbot := (mlk_th_gt (puncturedLeaf n idx) (hyps := hyps) (avail := avail')
                  (h := h) (off := off + 2 ^ h) (k := 2 ^ (h + 1) - i) (by omega)).mono
                  hW_sub (Nat.le_refl _)
                have hand := MLKDerives.andL2 (φ := divConqTHDel n h off idx i)
                  (Γ := [inputLeaf n idx]) (Δ := [.bot])
                  (MLKDerives.struct hbot
                    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                    (fun _ h => nomatch h) (by
                      have h1' : (divConqTHOf (puncturedLeaf n idx) h (off + 2 ^ h) (2 ^ (h + 1) - i)).size ≤
                          (2 ^ (h + 2)) ^ (h + 1) := hsub_del (off + 2 ^ h) (2 ^ (h + 1) - i)
                      simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                        thWidth]; omega))
                  (by
                    have h1' : (divConqTHOf (puncturedLeaf n idx) h off i).size ≤
                        (2 ^ (h + 2)) ^ (h + 1) := hsub_del off i
                    have h2' : (divConqTHOf (puncturedLeaf n idx) h (off + 2 ^ h) (2 ^ (h + 1) - i)).size ≤
                        (2 ^ (h + 2)) ^ (h + 1) := hsub_del (off + 2 ^ h) (2 ^ (h + 1) - i)
                    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, divConqTHDel,
                      hleaf_in idx, thWidth]; omega)
                exact hand.mono (Nat.le_refl _) (by omega)
              · -- `i = 2^h`: use `x_idx, TH_{2^h}(L_{-idx}) ⊢ TH_{2^h+1}(L) = ⊥` from `avail'`!
                have hieq : i = 2 ^ h := by omega
                subst hieq
                have hm_av : (⟨[inputLeaf n idx, divConqTHDel n h off idx (2 ^ h)],
                    [divConqTH n h off (2 ^ h + 1)]⟩ : MonoSequent) ∈ avail' :=
                  List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
                have hbot_eq : divConqTH n h off (2 ^ h + 1) = .bot := by
                  cases h with
                  | zero => rfl
                  | succ h' => simp [divConqTH, divConqTHOf]
                rw [hbot_eq] at hm_av
                have hsw := MLKDerives.struct
                  (Γ' := [divConqTHDel n h off idx (2 ^ h), inputLeaf n idx]) (Δ' := [.bot])
                  (MLKDerives.of_mem (hyps := hyps) (w := thWidth (h + 1)) hm_av)
                  (fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                  (fun x hx => hx)
                  (by
                    have h1' := hsub_del off (2 ^ h)
                    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                      thWidth]; omega)
                have hand := MLKDerives.andL1 (ψ := divConqTHDel n h (off + 2 ^ h) idx (2 ^ (h + 1) - 2 ^ h))
                  hsw (by
                    have h1' := hsub_del off (2 ^ h)
                    have h2' := hsub_del (off + 2 ^ h) (2 ^ (h + 1) - 2 ^ h)
                    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                      thWidth]; omega)
                exact hand.mono (Nat.le_refl _) (by omega)
            have hbigL := MLKDerives.bigOrL terms hterm (by
              have h1' : (MonoForm.bigOr terms).size ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := by
                rw [← hL_eq]
                exact size_divConqTHOf_le (puncturedLeaf n idx) hleaf_del (h + 1) off (2 ^ (h + 1))
              simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                thWidth]; omega)
            rw [hL_eq, hR_eq]
            have hsw := MLKDerives.struct
              (Γ' := [inputLeaf n idx, MonoForm.bigOr terms]) (Δ' := [.bot]) hbigL
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
              (fun x hx => hx)
              (by
                have h1' : (MonoForm.bigOr terms).size ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := by
                  rw [← hL_eq]
                  exact size_divConqTHOf_le (puncturedLeaf n idx) hleaf_del (h + 1) off (2 ^ (h + 1))
                simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                  thWidth]; omega)
            have hlen_t : terms.length ≤ 2 ^ h + 1 := by simp [terms, m]
            refine hsw.mono (Nat.le_refl _) ?_
            have hmul : terms.length * (5 + 1) ≤ (2 ^ h + 1) * (2 ^ h + 9) :=
              Nat.mul_le_mul hlen_t (by omega)
            omega
          · -- `k + 1 ≤ 2^(h+1)`: both `TH_k(L_{-idx} ++ R)` and `TH_{k+1}(L ++ R)` expand as `bigOr`!
            have hkle1 : k + 1 ≤ 2 ^ (h + 1) := by omega
            have hkle0 : k ≤ 2 ^ (h + 1) := by omega
            let m0 := min k (2 ^ h)
            let m1 := min (k + 1) (2 ^ h)
            let terms0 := (List.range (m0 + 1)).map fun i =>
              MonoForm.and (divConqTHDel n h off idx i) (divConqTHDel n h (off + 2 ^ h) idx (k - i))
            let terms1 := (List.range (m1 + 1)).map fun i =>
              MonoForm.and (divConqTH n h off i) (divConqTH n h (off + 2 ^ h) (k + 1 - i))
            have hL_eq : divConqTHDel n (h + 1) off idx k = MonoForm.bigOr terms0 := by
              simp [divConqTHDel, divConqTHOf, hkle0, terms0, m0]
            have hR_eq : divConqTH n (h + 1) off (k + 1) = MonoForm.bigOr terms1 := by
              simp [divConqTH, divConqTHOf, hkle1, terms1, m1]
            have hsz_bigR : (MonoForm.bigOr terms1).size ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := by
              rw [← hR_eq]
              exact size_divConqTHOf_le (inputLeaf n) hleaf_in (h + 1) off (k + 1)
            have hterm : ∀ φ ∈ terms0,
                MLKDerives hyps avail' (thWidth (h + 1))
                  ⟨[φ, inputLeaf n idx], [MonoForm.bigOr terms1]⟩ (2 ^ h + 8) := by
              intro φ hφ
              obtain ⟨i, hi_rng, rfl⟩ := List.mem_map.mp hφ
              have hi_le : i ≤ m0 := by have := List.mem_range.mp hi_rng; omega
              have hi_pow : i ≤ 2 ^ h := by dsimp only [m0] at hi_le; omega
              have hlen1 : terms1.length ≤ 2 ^ h + 1 := by simp [terms1, m1]
              -- Case A: `i < 2^h`: then `i + 1 ≤ m1` and `k + 1 - (i + 1) = k - i`,
              --   use `x_idx, TH_i(L_{-idx}) ⊢ TH_{i+1}(L)` from `avail'` and `ax (TH_{k-i}(R))`!
              -- Case B: `i = 2^h`: then `x_idx, TH_{2^h}(L_{-idx}) ⊢ TH_{2^h+1}(L) = ⊥` from `avail'`!
              by_cases hilt : i < 2 ^ h
              · have hm_av : (⟨[inputLeaf n idx, divConqTHDel n h off idx i],
                    [divConqTH n h off (i + 1)]⟩ : MonoSequent) ∈ avail' :=
                  List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
                have hL1 : MLKDerives hyps avail' (thWidth (h + 1))
                    ⟨[divConqTHDel n h off idx i, inputLeaf n idx],
                     [divConqTH n h off (i + 1)]⟩ 1 :=
                  MLKDerives.struct (MLKDerives.of_mem hm_av)
                    (fun x hx => by
                      rcases List.mem_cons.mp hx with rfl | hx'
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                    (fun x hx => hx)
                    (by
                      have h1' := hsub_del off i
                      have h2' := hsub_in off (i + 1)
                      simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega)
                have hR1 : MLKDerives hyps avail' (thWidth (h + 1))
                    ⟨[divConqTHDel n h (off + 2 ^ h) idx (k - i), inputLeaf n idx],
                     [divConqTH n h (off + 2 ^ h) (k - i)]⟩ 2 := by
                  rw [hReq (k - i)]
                  have hax := MLKDerives.ax (hyps := hyps) (avail := avail') (w := thWidth (h + 1))
                    (divConqTH n h (off + 2 ^ h) (k - i))
                    (by
                      have h1' := hsub_in (off + 2 ^ h) (k - i)
                      simp only [MonoSequent.size, MonoForm.listSize, thWidth]; omega)
                  exact MLKDerives.struct hax
                    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                    (fun x hx => hx)
                    (by
                      have h1' := hsub_in (off + 2 ^ h) (k - i)
                      simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega)
                have hand := mlk_and_mono_ctx hL1 hR1 (by
                  have h1' := hsub_del off i
                  have h2' := hsub_del (off + 2 ^ h) (k - i)
                  have h3' := hsub_in off (i + 1)
                  have h4' := hsub_in (off + 2 ^ h) (k - i)
                  simp only [MonoForm.listSize, hleaf_in idx, thWidth]; omega)
                have hi1_le : i + 1 ≤ m1 := by dsimp only [m0, m1] at hi_le ⊢; omega
                have hsub_eq : k + 1 - (i + 1) = k - i := by omega
                have hmem1 : MonoForm.and (divConqTH n h off (i + 1))
                    (divConqTH n h (off + 2 ^ h) (k - i)) ∈ terms1 := by
                  rw [← hsub_eq]
                  exact List.mem_map_of_mem (List.mem_range.mpr (by omega))
                have hbigR := MLKDerives.bigOrR terms1 hmem1 hand (by
                  have h1' := hsub_del off i
                  have h2' := hsub_del (off + 2 ^ h) (k - i)
                  simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                    thWidth]; omega)
                exact hbigR.mono (Nat.le_refl _) (by omega)
              · have hieq : i = 2 ^ h := by omega
                subst hieq
                have hm_av : (⟨[inputLeaf n idx, divConqTHDel n h off idx (2 ^ h)],
                    [divConqTH n h off (2 ^ h + 1)]⟩ : MonoSequent) ∈ avail' :=
                  List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
                have hbot_eq : divConqTH n h off (2 ^ h + 1) = .bot := by
                  cases h with
                  | zero => rfl
                  | succ h' => simp [divConqTH, divConqTHOf]
                rw [hbot_eq] at hm_av
                have hsw := MLKDerives.struct
                  (Γ' := [divConqTHDel n h off idx (2 ^ h), inputLeaf n idx]) (Δ' := [.bot])
                  (MLKDerives.of_mem (hyps := hyps) (w := thWidth (h + 1)) hm_av)
                  (fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                  (fun x hx => hx)
                  (by
                    have h1' := hsub_del off (2 ^ h)
                    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                      thWidth]; omega)
                have hbotL := MLKDerives.botL (hyps := hyps) (avail := avail') (w := thWidth (h + 1))
                  (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, thWidth])
                have hbot_ctx : MLKDerives hyps avail' (thWidth (h + 1))
                    ⟨[.bot, divConqTHDel n h off idx (2 ^ h), inputLeaf n idx],
                     [MonoForm.bigOr terms1]⟩ 2 :=
                  MLKDerives.struct hbotL
                    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                    (fun _ h => nomatch h)
                    (by
                      have h1' := hsub_del off (2 ^ h)
                      simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                        thWidth]; omega)
                have hsw_w : MLKDerives hyps avail' (thWidth (h + 1))
                    ⟨[divConqTHDel n h off idx (2 ^ h), inputLeaf n idx],
                     [.bot, MonoForm.bigOr terms1]⟩ 2 :=
                  MLKDerives.struct hsw (fun x hx => hx)
                    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                    (by
                      have h1' := hsub_del off (2 ^ h)
                      simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                        thWidth]; omega)
                have hcut := MLKDerives.cut .bot hsw_w hbot_ctx (by
                  have h1' := hsub_del off (2 ^ h)
                  simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega)
                have hand := MLKDerives.andL1 (ψ := divConqTHDel n h (off + 2 ^ h) idx (k - 2 ^ h))
                  hcut (by
                    have h1' := hsub_del off (2 ^ h)
                    have h2' := hsub_del (off + 2 ^ h) (k - 2 ^ h)
                    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                      thWidth]; omega)
                exact hand.mono (Nat.le_refl _) (by omega)
            have hbigL := MLKDerives.bigOrL terms0 hterm (by
              have h1' : (MonoForm.bigOr terms0).size ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := by
                rw [← hL_eq]
                exact size_divConqTHOf_le (puncturedLeaf n idx) hleaf_del (h + 1) off k
              simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega)
            rw [hL_eq, hR_eq]
            have hsw := MLKDerives.struct
              (Γ' := [inputLeaf n idx, MonoForm.bigOr terms0]) (Δ' := [MonoForm.bigOr terms1]) hbigL
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
              (fun x hx => hx)
              (by
                have h1' : (MonoForm.bigOr terms0).size ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := by
                  rw [← hL_eq]
                  exact size_divConqTHOf_le (puncturedLeaf n idx) hleaf_del (h + 1) off k
                simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega)
            have hlen0 : terms0.length ≤ 2 ^ h + 1 := by simp [terms0, m0]
            refine hsw.mono (Nat.le_refl _) ?_
            have hmul : terms0.length * (2 ^ h + 8 + 1) ≤ (2 ^ h + 1) * (2 ^ h + 9) :=
              Nat.mul_le_mul_right _ hlen0
            omega
        have hall_top := MLKDerivesAll.of_forall (slicePosTargets n (h + 1) off idx) hstep_one
        have hcomb := MLKDerivesAll.append ihL hall_top
        have hfin : MLKDerivesAll hyps avail (thWidth (h + 1)) (slicePosTargets n (h + 1) off idx)
            (slicePathSteps h +
              (slicePosTargets n (h + 1) off idx).length * ((2 ^ h + 1) * (2 ^ h + 9) + 4)) := by
          intro b hb
          obtain ⟨b', hm, hl, hp, hs⟩ := hcomb b hb
          exact ⟨b', fun T hT => hm T (List.mem_append_right _ hT), hl, hp, hs⟩
        refine hfin.mono (Nat.le_refl _) ?_
        have hlen_top : (slicePosTargets n (h + 1) off idx).length = 2 ^ (h + 1) + 1 := by
          simp [slicePosTargets]
        rw [hlen_top]
        dsimp only [slicePathSteps]
        have hpow' : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow']
        set N := 2 ^ h
        have hN : 1 ≤ N := Nat.pow_pos (by decide)
        have hN2 : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left N hN
        have hN3 : N ^ 2 ≤ N ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hN
        have h1_N3 : 1 ≤ N ^ 3 := Nat.le_trans hN (Nat.le_trans hN2 hN3)
        have hN_N3 : N ≤ N ^ 3 := Nat.le_trans hN2 hN3
        have hlhs : 64 * N ^ 3 + (2 * N + 1) * ((N + 1) * (N + 9) + 4) =
            66 * N ^ 3 + 21 * N ^ 2 + 36 * N + 13 := by ring
        have hrhs : 64 * (2 * N) ^ 3 = 512 * N ^ 3 := by ring
        omega
      · -- `idx` is in the RIGHT half `[off + 2^h, off + 2^(h+1))`: symmetric!
        have hright1 : off + 2 ^ h ≤ idx := by omega
        have hright2 : idx < (off + 2 ^ h) + 2 ^ h := by omega
        have hLeq : ∀ j, divConqTHDel n h off idx j = divConqTH n h off j :=
          fun j => divConqTHDel_eq_of_not_mem (Or.inr hright1)
        have ihR := (mlk_slice_duality_pos_all n idx (hyps := hyps) (avail := avail)
          h (off + 2 ^ h) hright1 hright2).mono hW_sub (Nat.le_refl _)
        set avail' := slicePosTargets n h (off + 2 ^ h) idx ++ avail
        have hstep_one : ∀ T ∈ slicePosTargets n (h + 1) off idx,
            MLKDerives hyps avail' (thWidth (h + 1)) T ((2 ^ h + 1) * (2 ^ h + 9) + 4) := by
          intro T hT
          obtain ⟨k, hk_rng, rfl⟩ := List.mem_map.mp hT
          have hk_le : k ≤ 2 ^ (h + 1) := by have := List.mem_range.mp hk_rng; omega
          by_cases hgt : 2 ^ (h + 1) < k + 1
          · have hkeq : k = 2 ^ (h + 1) := by omega
            subst hkeq
            let m := min (2 ^ (h + 1)) (2 ^ h)
            let terms := (List.range (m + 1)).map fun i =>
              MonoForm.and (divConqTHDel n h off idx i)
                (divConqTHDel n h (off + 2 ^ h) idx (2 ^ (h + 1) - i))
            have hL_eq : divConqTHDel n (h + 1) off idx (2 ^ (h + 1)) = MonoForm.bigOr terms := by
              simp [divConqTHDel, divConqTHOf, terms, m]
            have hR_eq : divConqTH n (h + 1) off (2 ^ (h + 1) + 1) = .bot := by
              simp [divConqTH, divConqTHOf]
            have hterm : ∀ φ ∈ terms,
                MLKDerives hyps avail' (thWidth (h + 1)) ⟨[φ, inputLeaf n idx], [.bot]⟩ 5 := by
              intro φ hφ
              obtain ⟨i, hi_rng, rfl⟩ := List.mem_map.mp hφ
              have hi_le : i ≤ 2 ^ h := by have := List.mem_range.mp hi_rng; dsimp only [m] at this; omega
              by_cases hilt : i < 2 ^ h
              · have hbot := (mlk_th_gt (puncturedLeaf n idx) (hyps := hyps) (avail := avail')
                  (h := h) (off := off + 2 ^ h) (k := 2 ^ (h + 1) - i) (by omega)).mono
                  hW_sub (Nat.le_refl _)
                have hand := MLKDerives.andL2 (φ := divConqTHDel n h off idx i)
                  (Γ := [inputLeaf n idx]) (Δ := [.bot])
                  (MLKDerives.struct hbot
                    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                    (fun _ h => nomatch h) (by
                      have h1' : (divConqTHOf (puncturedLeaf n idx) h (off + 2 ^ h) (2 ^ (h + 1) - i)).size ≤
                          (2 ^ (h + 2)) ^ (h + 1) := hsub_del (off + 2 ^ h) (2 ^ (h + 1) - i)
                      simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                        thWidth]; omega))
                  (by
                    have h1' : (divConqTHOf (puncturedLeaf n idx) h off i).size ≤
                        (2 ^ (h + 2)) ^ (h + 1) := hsub_del off i
                    have h2' : (divConqTHOf (puncturedLeaf n idx) h (off + 2 ^ h) (2 ^ (h + 1) - i)).size ≤
                        (2 ^ (h + 2)) ^ (h + 1) := hsub_del (off + 2 ^ h) (2 ^ (h + 1) - i)
                    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, divConqTHDel,
                      hleaf_in idx, thWidth]; omega)
                exact hand.mono (Nat.le_refl _) (by omega)
              · have hieq : i = 2 ^ h := by omega
                subst hieq
                have hdiff : 2 ^ (h + 1) - 2 ^ h = 2 ^ h := by omega
                rw [hdiff]
                have hm_av : (⟨[inputLeaf n idx, divConqTHDel n h (off + 2 ^ h) idx (2 ^ h)],
                    [divConqTH n h (off + 2 ^ h) (2 ^ h + 1)]⟩ : MonoSequent) ∈ avail' :=
                  List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
                have hbot_eq : divConqTH n h (off + 2 ^ h) (2 ^ h + 1) = .bot := by
                  cases h with
                  | zero => rfl
                  | succ h' => simp [divConqTH, divConqTHOf]
                rw [hbot_eq] at hm_av
                have hsw := MLKDerives.struct
                  (Γ' := [divConqTHDel n h (off + 2 ^ h) idx (2 ^ h), inputLeaf n idx]) (Δ' := [.bot])
                  (MLKDerives.of_mem (hyps := hyps) (w := thWidth (h + 1)) hm_av)
                  (fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                  (fun x hx => hx)
                  (by
                    have h1' := hsub_del (off + 2 ^ h) (2 ^ h)
                    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                      thWidth]; omega)
                have hand := MLKDerives.andL2 (φ := divConqTHDel n h off idx (2 ^ h))
                  hsw (by
                    have h1' := hsub_del off (2 ^ h)
                    have h2' := hsub_del (off + 2 ^ h) (2 ^ h)
                    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                      thWidth]; omega)
                exact hand.mono (Nat.le_refl _) (by omega)
            have hbigL := MLKDerives.bigOrL terms hterm (by
              have h1' : (MonoForm.bigOr terms).size ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := by
                rw [← hL_eq]
                exact size_divConqTHOf_le (puncturedLeaf n idx) hleaf_del (h + 1) off (2 ^ (h + 1))
              simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                thWidth]; omega)
            rw [hL_eq, hR_eq]
            have hsw := MLKDerives.struct
              (Γ' := [inputLeaf n idx, MonoForm.bigOr terms]) (Δ' := [.bot]) hbigL
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
              (fun x hx => hx)
              (by
                have h1' : (MonoForm.bigOr terms).size ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := by
                  rw [← hL_eq]
                  exact size_divConqTHOf_le (puncturedLeaf n idx) hleaf_del (h + 1) off (2 ^ (h + 1))
                simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                  thWidth]; omega)
            have hlen_t : terms.length ≤ 2 ^ h + 1 := by simp [terms, m]
            refine hsw.mono (Nat.le_refl _) ?_
            have hmul : terms.length * (5 + 1) ≤ (2 ^ h + 1) * (2 ^ h + 9) :=
              Nat.mul_le_mul hlen_t (by omega)
            omega
          · have hkle1 : k + 1 ≤ 2 ^ (h + 1) := by omega
            have hkle0 : k ≤ 2 ^ (h + 1) := by omega
            let m0 := min k (2 ^ h)
            let m1 := min (k + 1) (2 ^ h)
            let terms0 := (List.range (m0 + 1)).map fun i =>
              MonoForm.and (divConqTHDel n h off idx i) (divConqTHDel n h (off + 2 ^ h) idx (k - i))
            let terms1 := (List.range (m1 + 1)).map fun i =>
              MonoForm.and (divConqTH n h off i) (divConqTH n h (off + 2 ^ h) (k + 1 - i))
            have hL_eq : divConqTHDel n (h + 1) off idx k = MonoForm.bigOr terms0 := by
              simp [divConqTHDel, divConqTHOf, hkle0, terms0, m0]
            have hR_eq : divConqTH n (h + 1) off (k + 1) = MonoForm.bigOr terms1 := by
              simp [divConqTH, divConqTHOf, hkle1, terms1, m1]
            have hsz_bigR : (MonoForm.bigOr terms1).size ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := by
              rw [← hR_eq]
              exact size_divConqTHOf_le (inputLeaf n) hleaf_in (h + 1) off (k + 1)
            have hterm : ∀ φ ∈ terms0,
                MLKDerives hyps avail' (thWidth (h + 1))
                  ⟨[φ, inputLeaf n idx], [MonoForm.bigOr terms1]⟩ (2 ^ h + 8) := by
              intro φ hφ
              obtain ⟨i, hi_rng, rfl⟩ := List.mem_map.mp hφ
              have hi_le : i ≤ m0 := by have := List.mem_range.mp hi_rng; omega
              have hi_pow : i ≤ 2 ^ h := by dsimp only [m0] at hi_le; omega
              have hi_k : i ≤ k := by dsimp only [m0] at hi_le; omega
              have hlen1 : terms1.length ≤ 2 ^ h + 1 := by simp [terms1, m1]
              -- Split on `k - i ≤ 2^h` vs `k - i > 2^h`:
              by_cases hki_gt : 2 ^ h < k - i
              · have hbot := (mlk_th_gt (puncturedLeaf n idx) (hyps := hyps) (avail := avail')
                  (h := h) (off := off + 2 ^ h) (k := k - i) hki_gt).mono hW_sub (Nat.le_refl _)
                have hand := MLKDerives.andL2 (φ := divConqTHDel n h off idx i)
                  (Γ := [inputLeaf n idx]) (Δ := [MonoForm.bigOr terms1])
                  (MLKDerives.struct hbot
                    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                    (fun _ h => nomatch h) (by
                      have h1' : (divConqTHOf (puncturedLeaf n idx) h (off + 2 ^ h) (k - i)).size ≤
                          (2 ^ (h + 2)) ^ (h + 1) := hsub_del (off + 2 ^ h) (k - i)
                      simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega))
                  (by
                    have h1' : (divConqTHOf (puncturedLeaf n idx) h off i).size ≤
                        (2 ^ (h + 2)) ^ (h + 1) := hsub_del off i
                    have h2' : (divConqTHOf (puncturedLeaf n idx) h (off + 2 ^ h) (k - i)).size ≤
                        (2 ^ (h + 2)) ^ (h + 1) := hsub_del (off + 2 ^ h) (k - i)
                    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, divConqTHDel,
                      hleaf_in idx, thWidth]; omega)
                exact hand.mono (Nat.le_refl _) (by omega)
              · -- `k - i ≤ 2^h`, so `x_idx, TH_{k-i}(R_{-idx}) ⊢ TH_{k-i+1}(R)` is in `avail'`!
                have hki_le : k - i ≤ 2 ^ h := by omega
                have hR_eq_sub : k + 1 - i = (k - i) + 1 := by omega
                have hm_av : (⟨[inputLeaf n idx, divConqTHDel n h (off + 2 ^ h) idx (k - i)],
                    [divConqTH n h (off + 2 ^ h) ((k - i) + 1)]⟩ : MonoSequent) ∈ avail' :=
                  List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
                have hL1 : MLKDerives hyps avail' (thWidth (h + 1))
                    ⟨[divConqTHDel n h off idx i, inputLeaf n idx],
                     [divConqTH n h off i]⟩ 2 := by
                  rw [hLeq i]
                  have hax := MLKDerives.ax (hyps := hyps) (avail := avail') (w := thWidth (h + 1))
                    (divConqTH n h off i)
                    (by
                      have h1' := hsub_in off i
                      simp only [MonoSequent.size, MonoForm.listSize, thWidth]; omega)
                  exact MLKDerives.struct hax
                    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                    (fun x hx => hx)
                    (by
                      have h1' := hsub_in off i
                      simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega)
                have hR1 : MLKDerives hyps avail' (thWidth (h + 1))
                    ⟨[divConqTHDel n h (off + 2 ^ h) idx (k - i), inputLeaf n idx],
                     [divConqTH n h (off + 2 ^ h) (k + 1 - i)]⟩ 1 := by
                  rw [hR_eq_sub]
                  exact MLKDerives.struct (MLKDerives.of_mem hm_av)
                    (fun x hx => by
                      rcases List.mem_cons.mp hx with rfl | hx'
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                    (fun x hx => hx)
                    (by
                      have h1' := hsub_del (off + 2 ^ h) (k - i)
                      have h2' := hsub_in (off + 2 ^ h) ((k - i) + 1)
                      simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega)
                have hand := mlk_and_mono_ctx hL1 hR1 (by
                  have h1' := hsub_del off i
                  have h2' := hsub_del (off + 2 ^ h) (k - i)
                  have h3' := hsub_in off i
                  have h4' := hsub_in (off + 2 ^ h) (k + 1 - i)
                  simp only [MonoForm.listSize, hleaf_in idx, thWidth]; omega)
                have hi_le1 : i ≤ m1 := by dsimp only [m0, m1] at hi_le ⊢; omega
                have hmem1 : MonoForm.and (divConqTH n h off i)
                    (divConqTH n h (off + 2 ^ h) (k + 1 - i)) ∈ terms1 :=
                  List.mem_map_of_mem (List.mem_range.mpr (by omega))
                have hbigR := MLKDerives.bigOrR terms1 hmem1 hand (by
                  have h1' := hsub_del off i
                  have h2' := hsub_del (off + 2 ^ h) (k - i)
                  simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                    thWidth]; omega)
                exact hbigR.mono (Nat.le_refl _) (by omega)
            have hbigL := MLKDerives.bigOrL terms0 hterm (by
              have h1' : (MonoForm.bigOr terms0).size ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := by
                rw [← hL_eq]
                exact size_divConqTHOf_le (puncturedLeaf n idx) hleaf_del (h + 1) off k
              simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega)
            rw [hL_eq, hR_eq]
            have hsw := MLKDerives.struct
              (Γ' := [inputLeaf n idx, MonoForm.bigOr terms0]) (Δ' := [MonoForm.bigOr terms1]) hbigL
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
              (fun x hx => hx)
              (by
                have h1' : (MonoForm.bigOr terms0).size ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := by
                  rw [← hL_eq]
                  exact size_divConqTHOf_le (puncturedLeaf n idx) hleaf_del (h + 1) off k
                simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega)
            have hlen0 : terms0.length ≤ 2 ^ h + 1 := by simp [terms0, m0]
            refine hsw.mono (Nat.le_refl _) ?_
            have hmul : terms0.length * (2 ^ h + 8 + 1) ≤ (2 ^ h + 1) * (2 ^ h + 9) :=
              Nat.mul_le_mul_right _ hlen0
            omega
        have hall_top := MLKDerivesAll.of_forall (slicePosTargets n (h + 1) off idx) hstep_one
        have hcomb := MLKDerivesAll.append ihR hall_top
        have hfin : MLKDerivesAll hyps avail (thWidth (h + 1)) (slicePosTargets n (h + 1) off idx)
            (slicePathSteps h +
              (slicePosTargets n (h + 1) off idx).length * ((2 ^ h + 1) * (2 ^ h + 9) + 4)) := by
          intro b hb
          obtain ⟨b', hm, hl, hp, hs⟩ := hcomb b hb
          exact ⟨b', fun T hT => hm T (List.mem_append_right _ hT), hl, hp, hs⟩
        refine hfin.mono (Nat.le_refl _) ?_
        have hlen_top : (slicePosTargets n (h + 1) off idx).length = 2 ^ (h + 1) + 1 := by
          simp [slicePosTargets]
        rw [hlen_top]
        dsimp only [slicePathSteps]
        have hpow' : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow']
        set N := 2 ^ h
        have hN : 1 ≤ N := Nat.pow_pos (by decide)
        have hN2 : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left N hN
        have hN3 : N ^ 2 ≤ N ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hN
        have h1_N3 : 1 ≤ N ^ 3 := Nat.le_trans hN (Nat.le_trans hN2 hN3)
        have hN_N3 : N ≤ N ^ 3 := Nat.le_trans hN2 hN3
        have hlhs : 64 * N ^ 3 + (2 * N + 1) * ((N + 1) * (N + 9) + 4) =
            66 * N ^ 3 + 21 * N ^ 2 + 36 * N + 13 := by ring
        have hrhs : 64 * (2 * N) ^ 3 = 512 * N ^ 3 := by ring
        omega

/-- **AGP Positive Slice-Duality (`x_i, TH_k(x_{-i}) ⊢ TH_{k+1}(x)`):**
for every `idx < 2 ^ h` and `k : Nat`, pure `MLK` derives
`inputLeaf n idx, divConqTHDel n h 0 idx k ⊢ divConqTH n h 0 (k + 1)` in `≤ 64 * (2 ^ h) ^ 3`
lines and width `≤ thWidth h`. -/
theorem mlk_slice_duality_pos (n h idx k : Nat) (hidx : idx < 2 ^ h)
    {hyps avail : List MonoSequent} :
    MLKDerives hyps avail (thWidth h)
      ⟨[inputLeaf n idx, divConqTHDel n h 0 idx k], [divConqTH n h 0 (k + 1)]⟩
      (slicePathSteps h) := by
  by_cases hk : k ≤ 2 ^ h
  · have hm : (⟨[inputLeaf n idx, divConqTHDel n h 0 idx k],
        [divConqTH n h 0 (k + 1)]⟩ : MonoSequent) ∈ slicePosTargets n h 0 idx :=
      List.mem_map_of_mem (List.mem_range.mpr (by omega))
    exact MLKDerivesAll.extract
      (mlk_slice_duality_pos_all n idx h 0 (Nat.zero_le _) (by simpa using hidx)) hm
  · have hbot := mlk_th_gt (puncturedLeaf n idx) (hyps := hyps) (avail := avail)
      (h := h) (off := 0) (k := k) (by omega)
    have hleaf_in := (inputLeaf_size_maxVar n idx).1
    have hszL : (divConqTHDel n h 0 idx k).size ≤ (2 ^ (h + 2)) ^ (h + 1) :=
      size_divConqTHOf_le (puncturedLeaf n idx)
        (fun i => (puncturedLeaf_size_maxVar n idx i).1) h 0 k
    have hszR : (divConqTH n h 0 (k + 1)).size ≤ (2 ^ (h + 2)) ^ (h + 1) :=
      size_divConqTHOf_le (inputLeaf n)
        (fun i => (inputLeaf_size_maxVar n i).1) h 0 (k + 1)
    have hpos : 2 ≤ slicePathSteps h := by
      have : 1 ≤ (2 ^ h) ^ 3 := Nat.pow_pos (Nat.pow_pos (by decide))
      dsimp only [slicePathSteps]; omega
    exact (MLKDerives.struct hbot
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ h => nomatch h)
      (by simp only [MonoSequent.size, MonoForm.listSize, hleaf_in, thWidth]; omega)).mono
      (Nat.le_refl _) hpos

/-- Helper: lift two derivations `φ₁ ⊢ ψ₁, Δ` and `φ₂ ⊢ ψ₂, Δ` to `φ₁ ∧ φ₂ ⊢ ψ₁ ∧ ψ₂, Δ`
in `s₁ + s₂ + 3` lines. -/
private theorem mlk_and_mono_rhs_ctx {hyps avail : List MonoSequent} {w s₁ s₂ : Nat}
    {φ₁ φ₂ ψ₁ ψ₂ : MonoForm} {Δ : List MonoForm}
    (h1 : MLKDerives hyps avail w ⟨[φ₁], ψ₁ :: Δ⟩ s₁)
    (h2 : MLKDerives hyps avail w ⟨[φ₂], ψ₂ :: Δ⟩ s₂)
    (hw : φ₁.size + φ₂.size + ψ₁.size + ψ₂.size + MonoForm.listSize Δ + 4 ≤ w) :
    MLKDerives hyps avail w ⟨[φ₁.and φ₂], (ψ₁.and ψ₂) :: Δ⟩ (s₁ + s₂ + 3) := by
  have hL1 := MLKDerives.andL1 (ψ := φ₂) h1 (by
    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
  have hL2 := MLKDerives.andL2 (φ := φ₁) h2 (by
    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
  have hand := MLKDerives.andR hL1 hL2 (by
    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
  exact hand.mono (Nat.le_refl _) (by omega)

/-- The list of all `2 ^ h` negative slice-duality target sequents
`TH_{k+1}(x) ⊢ x_idx, TH_{k+1}(x_{-idx})` for `k ∈ {0, ..., 2^h - 1}` at node `(h, off)`. -/
def sliceNegTargets (n h off idx : Nat) : List MonoSequent :=
  (List.range (2 ^ h)).map fun k =>
    ⟨[divConqTH n h off (k + 1)], [inputLeaf n idx, divConqTHDel n h off idx (k + 1)]⟩

/-- **Simultaneous Negative Slice-Duality (`TH_{k+1}(x) ⊢ x_i, TH_{k+1}(x_{-i})` for all `k`):**
descending the single root-to-leaf path of length `h` containing `idx`, pure `MLK` derives every
target in `sliceNegTargets n h off idx` simultaneously in `≤ slicePathSteps h = 64 * (2 ^ h) ^ 3`
lines and width `≤ thWidth h`. -/
theorem mlk_slice_duality_neg_all (n idx : Nat) {hyps avail : List MonoSequent} :
    ∀ (h off : Nat), off ≤ idx → idx < off + 2 ^ h →
      MLKDerivesAll hyps avail (thWidth h) (sliceNegTargets n h off idx) (slicePathSteps h)
  | 0, off, h1, h2 => by
      have heq : idx = off := by simp at h2; omega
      subst heq
      have hleaf_sz := (inputLeaf_size_maxVar n idx).1
      -- Only `k = 0`: `x_idx ⊢ x_idx, ⊥` (ax + struct = 2 steps)
      have hk0 : MLKDerives hyps avail (thWidth 0)
          ⟨[divConqTH n 0 idx 1], [inputLeaf n idx, divConqTHDel n 0 idx idx 1]⟩ 2 := by
        dsimp only [divConqTH, divConqTHDel, divConqTHOf, puncturedLeaf]
        simp only [↓reduceIte]
        have hax := MLKDerives.ax (hyps := hyps) (avail := avail) (w := thWidth 0) (inputLeaf n idx)
          (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, thWidth])
        exact MLKDerives.struct hax
          (fun x hx => hx)
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz, thWidth])
      have hall := MLKDerivesAll.of_forall (s := 2) (sliceNegTargets n 0 idx idx) (fun T hT => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hT
        have hkl : k = 0 := by simpa using List.mem_range.mp hk
        subst hkl; exact hk0)
      exact hall.mono (Nat.le_refl _) (by simp [sliceNegTargets, slicePathSteps])
  | h + 1, off, h1, h2 => by
      have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ]; omega
      have hW_sub : thWidth h ≤ thWidth (h + 1) := thWidth_mono (Nat.le_succ h)
      have hleaf_in : ∀ i, (inputLeaf n i).size = 1 := fun i => (inputLeaf_size_maxVar n i).1
      have hleaf_del : ∀ i, (puncturedLeaf n idx i).size = 1 :=
        fun i => (puncturedLeaf_size_maxVar n idx i).1
      have hpow_step := four_mul_thBound_le h
      have hsub_in : ∀ off' j, (divConqTH n h off' j).size ≤ (2 ^ (h + 2)) ^ (h + 1) :=
        fun off' j => size_divConqTHOf_le (inputLeaf n) hleaf_in h off' j
      have hsub_del : ∀ off' j, (divConqTHDel n h off' idx j).size ≤ (2 ^ (h + 2)) ^ (h + 1) :=
        fun off' j => size_divConqTHOf_le (puncturedLeaf n idx) hleaf_del h off' j
      by_cases hleft : idx < off + 2 ^ h
      · -- `idx` is in the LEFT half: right half satisfies `TH_j(R_{-idx}) = TH_j(R)` identically!
        have hReq : ∀ j, divConqTHDel n h (off + 2 ^ h) idx j = divConqTH n h (off + 2 ^ h) j :=
          fun j => divConqTHDel_eq_of_not_mem (Or.inl hleft)
        have ihL := (mlk_slice_duality_neg_all n idx (hyps := hyps) (avail := avail)
          h off h1 hleft).mono hW_sub (Nat.le_refl _)
        set avail' := sliceNegTargets n h off idx ++ avail
        have hstep_one : ∀ T ∈ sliceNegTargets n (h + 1) off idx,
            MLKDerives hyps avail' (thWidth (h + 1)) T ((2 ^ h + 1) * (3 * 2 ^ h + 12) + 4) := by
          intro T hT
          obtain ⟨k, hk_rng, rfl⟩ := List.mem_map.mp hT
          have hk_lt : k < 2 ^ (h + 1) := List.mem_range.mp hk_rng
          have hkle1 : k + 1 ≤ 2 ^ (h + 1) := by omega
          let m := min (k + 1) (2 ^ h)
          let terms0 := (List.range (m + 1)).map fun i =>
            MonoForm.and (divConqTH n h off i) (divConqTH n h (off + 2 ^ h) (k + 1 - i))
          let terms1 := (List.range (m + 1)).map fun i =>
            MonoForm.and (divConqTHDel n h off idx i)
              (divConqTHDel n h (off + 2 ^ h) idx (k + 1 - i))
          have hL_eq : divConqTH n (h + 1) off (k + 1) = MonoForm.bigOr terms0 := by
            simp [divConqTH, divConqTHOf, hkle1, terms0, m]
          have hR_eq : divConqTHDel n (h + 1) off idx (k + 1) = MonoForm.bigOr terms1 := by
            simp [divConqTHDel, divConqTHOf, hkle1, terms1, m]
          have hsz_bigR : (MonoForm.bigOr terms1).size ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := by
            rw [← hR_eq]
            exact size_divConqTHOf_le (puncturedLeaf n idx) hleaf_del (h + 1) off (k + 1)
          have hterm : ∀ φ ∈ terms0,
              MLKDerives hyps avail' (thWidth (h + 1))
                ⟨[φ], [inputLeaf n idx, MonoForm.bigOr terms1]⟩ (3 * 2 ^ h + 11) := by
            intro φ hφ
            obtain ⟨i, hi_rng, rfl⟩ := List.mem_map.mp hφ
            have hi_le : i ≤ m := by have := List.mem_range.mp hi_rng; omega
            have hi_pow : i ≤ 2 ^ h := by dsimp only [m] at hi_le; omega
            have hlen1 : terms1.length ≤ 2 ^ h + 1 := by simp [terms1, m]
            -- Right conjunct: `TH_{k+1-i}(R) ⊢ TH_{k+1-i}(R_{-idx}), x_idx` (2 steps via `hReq`)
            have hR1 : MLKDerives hyps avail' (thWidth (h + 1))
                ⟨[divConqTH n h (off + 2 ^ h) (k + 1 - i)],
                 [divConqTHDel n h (off + 2 ^ h) idx (k + 1 - i), inputLeaf n idx]⟩ 2 := by
              rw [hReq (k + 1 - i)]
              have hax := MLKDerives.ax (hyps := hyps) (avail := avail') (w := thWidth (h + 1))
                (divConqTH n h (off + 2 ^ h) (k + 1 - i))
                (by
                  have h1' := hsub_in (off + 2 ^ h) (k + 1 - i)
                  simp only [MonoSequent.size, MonoForm.listSize, thWidth]; omega)
              exact MLKDerives.struct hax (fun x hx => hx)
                (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                (by
                  have h1' := hsub_in (off + 2 ^ h) (k + 1 - i)
                  simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega)
            -- Left conjunct: `TH_i(L) ⊢ TH_i(L_{-idx}), x_idx` in `≤ 2 * 2^h` steps
            have hL1 : MLKDerives hyps avail' (thWidth (h + 1))
                ⟨[divConqTH n h off i],
                 [divConqTHDel n h off idx i, inputLeaf n idx]⟩ (2 * 2 ^ h) := by
              cases i with
              | zero =>
                  have hz := (mlk_th_zero (puncturedLeaf n idx) hleaf_del (hyps := hyps)
                    (avail := avail') h off).mono hW_sub (Nat.le_refl _)
                  have hsw := MLKDerives.struct
                    (Γ' := [divConqTH n h off 0]) (Δ' := [divConqTHDel n h off idx 0, inputLeaf n idx])
                    hz (fun _ h => nomatch h)
                    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                    (by
                      have h1' := hsub_in off 0
                      have h2' := hsub_del off 0
                      simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega)
                  exact hsw.mono (Nat.le_refl _) (by
                    have : 1 ≤ 2 ^ h := Nat.pow_pos (by decide); omega)
              | succ i' =>
                  have hm_av : (⟨[divConqTH n h off (i' + 1)],
                      [inputLeaf n idx, divConqTHDel n h off idx (i' + 1)]⟩ : MonoSequent) ∈ avail' :=
                    List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
                  have hsw := MLKDerives.struct
                    (Γ' := [divConqTH n h off (i' + 1)])
                    (Δ' := [divConqTHDel n h off idx (i' + 1), inputLeaf n idx])
                    (MLKDerives.of_mem (hyps := hyps) (w := thWidth (h + 1)) hm_av)
                    (fun x hx => hx)
                    (fun x hx => by
                      rcases List.mem_cons.mp hx with rfl | hx'
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                    (by
                      have h1' := hsub_in off (i' + 1)
                      have h2' := hsub_del off (i' + 1)
                      simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega)
                  exact hsw.mono (Nat.le_refl _) (by
                    have : 1 ≤ 2 ^ h := Nat.pow_pos (by decide); omega)
            have hand := mlk_and_mono_rhs_ctx hL1 hR1 (by
              have h1' := hsub_in off i
              have h2' := hsub_in (off + 2 ^ h) (k + 1 - i)
              have h3' := hsub_del off i
              have h4' := hsub_del (off + 2 ^ h) (k + 1 - i)
              simp only [MonoForm.listSize, hleaf_in idx, thWidth]; omega)
            have hmem1 : MonoForm.and (divConqTHDel n h off idx i)
                (divConqTHDel n h (off + 2 ^ h) idx (k + 1 - i)) ∈ terms1 :=
              List.mem_map_of_mem (List.mem_range.mpr (by omega))
            have hbigR := MLKDerives.bigOrR terms1 hmem1 hand (by
              have h1' := hsub_in off i
              have h2' := hsub_in (off + 2 ^ h) (k + 1 - i)
              simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                thWidth]; omega)
            have hsw_rhs := MLKDerives.struct
              (Γ' := [MonoForm.and (divConqTH n h off i) (divConqTH n h (off + 2 ^ h) (k + 1 - i))])
              (Δ' := [inputLeaf n idx, MonoForm.bigOr terms1])
              hbigR (fun x hx => hx)
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
              (by
                have h1' := hsub_in off i
                have h2' := hsub_in (off + 2 ^ h) (k + 1 - i)
                simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                  thWidth]; omega)
            exact hsw_rhs.mono (Nat.le_refl _) (by omega)
          have hbigL := MLKDerives.bigOrL terms0 hterm (by
            have h1' : (MonoForm.bigOr terms0).size ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := by
              rw [← hL_eq]
              exact size_divConqTHOf_le (inputLeaf n) hleaf_in (h + 1) off (k + 1)
            simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega)
          rw [hL_eq, hR_eq]
          have hlen0 : terms0.length ≤ 2 ^ h + 1 := by simp [terms0, m]
          refine hbigL.mono (Nat.le_refl _) ?_
          have hmul : terms0.length * (3 * 2 ^ h + 11 + 1) ≤ (2 ^ h + 1) * (3 * 2 ^ h + 12) :=
            Nat.mul_le_mul_right _ hlen0
          omega
        have hall_top := MLKDerivesAll.of_forall (sliceNegTargets n (h + 1) off idx) hstep_one
        have hcomb := MLKDerivesAll.append ihL hall_top
        have hfin : MLKDerivesAll hyps avail (thWidth (h + 1)) (sliceNegTargets n (h + 1) off idx)
            (slicePathSteps h +
              (sliceNegTargets n (h + 1) off idx).length *
                ((2 ^ h + 1) * (3 * 2 ^ h + 12) + 4)) := by
          intro b hb
          obtain ⟨b', hm, hl, hp, hs⟩ := hcomb b hb
          exact ⟨b', fun T hT => hm T (List.mem_append_right _ hT), hl, hp, hs⟩
        refine hfin.mono (Nat.le_refl _) ?_
        have hlen_top : (sliceNegTargets n (h + 1) off idx).length = 2 ^ (h + 1) := by
          simp [sliceNegTargets]
        rw [hlen_top]
        dsimp only [slicePathSteps]
        have hpow' : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow']
        set N := 2 ^ h
        have hN : 1 ≤ N := Nat.pow_pos (by decide)
        have hN2 : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left N hN
        have hN3 : N ^ 2 ≤ N ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hN
        have hN_N3 : N ≤ N ^ 3 := Nat.le_trans hN2 hN3
        have hlhs : 64 * N ^ 3 + 2 * N * ((N + 1) * (3 * N + 12) + 4) =
            70 * N ^ 3 + 30 * N ^ 2 + 32 * N := by ring
        have hrhs : 64 * (2 * N) ^ 3 = 512 * N ^ 3 := by ring
        omega
      · -- `idx` is in the RIGHT half: left half satisfies `TH_i(L_{-idx}) = TH_i(L)` identically!
        have hright1 : off + 2 ^ h ≤ idx := by omega
        have hright2 : idx < (off + 2 ^ h) + 2 ^ h := by omega
        have hLeq : ∀ j, divConqTHDel n h off idx j = divConqTH n h off j :=
          fun j => divConqTHDel_eq_of_not_mem (Or.inr hright1)
        have ihR := (mlk_slice_duality_neg_all n idx (hyps := hyps) (avail := avail)
          h (off + 2 ^ h) hright1 hright2).mono hW_sub (Nat.le_refl _)
        set avail' := sliceNegTargets n h (off + 2 ^ h) idx ++ avail
        have hstep_one : ∀ T ∈ sliceNegTargets n (h + 1) off idx,
            MLKDerives hyps avail' (thWidth (h + 1)) T ((2 ^ h + 1) * (3 * 2 ^ h + 12) + 4) := by
          intro T hT
          obtain ⟨k, hk_rng, rfl⟩ := List.mem_map.mp hT
          have hk_lt : k < 2 ^ (h + 1) := List.mem_range.mp hk_rng
          have hkle1 : k + 1 ≤ 2 ^ (h + 1) := by omega
          let m := min (k + 1) (2 ^ h)
          let terms0 := (List.range (m + 1)).map fun i =>
            MonoForm.and (divConqTH n h off i) (divConqTH n h (off + 2 ^ h) (k + 1 - i))
          let terms1 := (List.range (m + 1)).map fun i =>
            MonoForm.and (divConqTHDel n h off idx i)
              (divConqTHDel n h (off + 2 ^ h) idx (k + 1 - i))
          have hL_eq : divConqTH n (h + 1) off (k + 1) = MonoForm.bigOr terms0 := by
            simp [divConqTH, divConqTHOf, hkle1, terms0, m]
          have hR_eq : divConqTHDel n (h + 1) off idx (k + 1) = MonoForm.bigOr terms1 := by
            simp [divConqTHDel, divConqTHOf, hkle1, terms1, m]
          have hsz_bigR : (MonoForm.bigOr terms1).size ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := by
            rw [← hR_eq]
            exact size_divConqTHOf_le (puncturedLeaf n idx) hleaf_del (h + 1) off (k + 1)
          have hterm : ∀ φ ∈ terms0,
              MLKDerives hyps avail' (thWidth (h + 1))
                ⟨[φ], [inputLeaf n idx, MonoForm.bigOr terms1]⟩ (3 * 2 ^ h + 11) := by
            intro φ hφ
            obtain ⟨i, hi_rng, rfl⟩ := List.mem_map.mp hφ
            have hi_le : i ≤ m := by have := List.mem_range.mp hi_rng; omega
            have hi_pow : i ≤ 2 ^ h := by dsimp only [m] at hi_le; omega
            have hlen1 : terms1.length ≤ 2 ^ h + 1 := by simp [terms1, m]
            by_cases hgtR : 2 ^ h < k + 1 - i
            · -- `k + 1 - i > 2^h`: right conjunct is `⊥` via `mlk_th_gt`!
              have hbot := (mlk_th_gt (inputLeaf n) (hyps := hyps) (avail := avail')
                (h := h) (off := off + 2 ^ h) (k := k + 1 - i) hgtR).mono hW_sub (Nat.le_refl _)
              have hand := MLKDerives.andL2 (φ := divConqTH n h off i)
                (Γ := []) (Δ := [inputLeaf n idx, MonoForm.bigOr terms1])
                (MLKDerives.struct hbot (fun x hx => hx) (fun _ h => nomatch h) (by
                  have h1' : (divConqTHOf (inputLeaf n) h (off + 2 ^ h) (k + 1 - i)).size ≤
                      (2 ^ (h + 2)) ^ (h + 1) := hsub_in (off + 2 ^ h) (k + 1 - i)
                  simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega))
                (by
                  have h1' : (divConqTHOf (inputLeaf n) h off i).size ≤
                      (2 ^ (h + 2)) ^ (h + 1) := hsub_in off i
                  have h2' : (divConqTHOf (inputLeaf n) h (off + 2 ^ h) (k + 1 - i)).size ≤
                      (2 ^ (h + 2)) ^ (h + 1) := hsub_in (off + 2 ^ h) (k + 1 - i)
                  simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, divConqTH,
                    hleaf_in idx, thWidth]; omega)
              exact hand.mono (Nat.le_refl _) (by omega)
            · -- `k + 1 - i ≤ 2^h`: combine `ax` on left with `mlk_th_zero` or `avail'` on right!
              have hL1 : MLKDerives hyps avail' (thWidth (h + 1))
                  ⟨[divConqTH n h off i],
                   [divConqTHDel n h off idx i, inputLeaf n idx]⟩ 2 := by
                rw [hLeq i]
                have hax := MLKDerives.ax (hyps := hyps) (avail := avail') (w := thWidth (h + 1))
                  (divConqTH n h off i)
                  (by
                    have h1' := hsub_in off i
                    simp only [MonoSequent.size, MonoForm.listSize, thWidth]; omega)
                exact MLKDerives.struct hax (fun x hx => hx)
                  (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                  (by
                    have h1' := hsub_in off i
                    simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega)
              have hR1 : MLKDerives hyps avail' (thWidth (h + 1))
                  ⟨[divConqTH n h (off + 2 ^ h) (k + 1 - i)],
                   [divConqTHDel n h (off + 2 ^ h) idx (k + 1 - i), inputLeaf n idx]⟩ (2 * 2 ^ h) := by
                generalize hj : k + 1 - i = j at hgtR ⊢
                cases j with
                | zero =>
                    have hz := (mlk_th_zero (puncturedLeaf n idx) hleaf_del (hyps := hyps)
                      (avail := avail') h (off + 2 ^ h)).mono hW_sub (Nat.le_refl _)
                    have hsw := MLKDerives.struct
                      (Γ' := [divConqTH n h (off + 2 ^ h) 0])
                      (Δ' := [divConqTHDel n h (off + 2 ^ h) idx 0, inputLeaf n idx])
                      hz (fun _ h => nomatch h)
                      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                      (by
                        have h1' := hsub_in (off + 2 ^ h) 0
                        have h2' := hsub_del (off + 2 ^ h) 0
                        simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega)
                    exact hsw.mono (Nat.le_refl _) (by
                      have : 1 ≤ 2 ^ h := Nat.pow_pos (by decide); omega)
                | succ j' =>
                    have hm_av : (⟨[divConqTH n h (off + 2 ^ h) (j' + 1)],
                        [inputLeaf n idx,
                         divConqTHDel n h (off + 2 ^ h) idx (j' + 1)]⟩ : MonoSequent) ∈ avail' :=
                      List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
                    have hsw := MLKDerives.struct
                      (Γ' := [divConqTH n h (off + 2 ^ h) (j' + 1)])
                      (Δ' := [divConqTHDel n h (off + 2 ^ h) idx (j' + 1), inputLeaf n idx])
                      (MLKDerives.of_mem (hyps := hyps) (w := thWidth (h + 1)) hm_av)
                      (fun x hx => hx)
                      (fun x hx => by
                        rcases List.mem_cons.mp hx with rfl | hx'
                        · exact List.mem_cons_of_mem _ List.mem_cons_self
                        · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                      (by
                        have h1' := hsub_in (off + 2 ^ h) (j' + 1)
                        have h2' := hsub_del (off + 2 ^ h) (j' + 1)
                        simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega)
                    exact hsw.mono (Nat.le_refl _) (by
                      have : 1 ≤ 2 ^ h := Nat.pow_pos (by decide); omega)
              have hand := mlk_and_mono_rhs_ctx hL1 hR1 (by
                have h1' := hsub_in off i
                have h2' := hsub_in (off + 2 ^ h) (k + 1 - i)
                have h3' := hsub_del off i
                have h4' := hsub_del (off + 2 ^ h) (k + 1 - i)
                simp only [MonoForm.listSize, hleaf_in idx, thWidth]; omega)
              have hmem1 : MonoForm.and (divConqTHDel n h off idx i)
                  (divConqTHDel n h (off + 2 ^ h) idx (k + 1 - i)) ∈ terms1 :=
                List.mem_map_of_mem (List.mem_range.mpr (by omega))
              have hbigR := MLKDerives.bigOrR terms1 hmem1 hand (by
                have h1' := hsub_in off i
                have h2' := hsub_in (off + 2 ^ h) (k + 1 - i)
                simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                  thWidth]; omega)
              have hsw_rhs := MLKDerives.struct
                (Γ' := [MonoForm.and (divConqTH n h off i)
                          (divConqTH n h (off + 2 ^ h) (k + 1 - i))])
                (Δ' := [inputLeaf n idx, MonoForm.bigOr terms1])
                hbigR (fun x hx => hx)
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                (by
                  have h1' := hsub_in off i
                  have h2' := hsub_in (off + 2 ^ h) (k + 1 - i)
                  simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_in idx,
                    thWidth]; omega)
              exact hsw_rhs.mono (Nat.le_refl _) (by omega)
          have hbigL := MLKDerives.bigOrL terms0 hterm (by
            have h1' : (MonoForm.bigOr terms0).size ≤ (2 ^ (h + 1 + 2)) ^ (h + 1 + 1) := by
              rw [← hL_eq]
              exact size_divConqTHOf_le (inputLeaf n) hleaf_in (h + 1) off (k + 1)
            simp only [MonoSequent.size, MonoForm.listSize, hleaf_in idx, thWidth]; omega)
          rw [hL_eq, hR_eq]
          have hlen0 : terms0.length ≤ 2 ^ h + 1 := by simp [terms0, m]
          refine hbigL.mono (Nat.le_refl _) ?_
          have hmul : terms0.length * (3 * 2 ^ h + 11 + 1) ≤ (2 ^ h + 1) * (3 * 2 ^ h + 12) :=
            Nat.mul_le_mul_right _ hlen0
          omega
        have hall_top := MLKDerivesAll.of_forall (sliceNegTargets n (h + 1) off idx) hstep_one
        have hcomb := MLKDerivesAll.append ihR hall_top
        have hfin : MLKDerivesAll hyps avail (thWidth (h + 1)) (sliceNegTargets n (h + 1) off idx)
            (slicePathSteps h +
              (sliceNegTargets n (h + 1) off idx).length *
                ((2 ^ h + 1) * (3 * 2 ^ h + 12) + 4)) := by
          intro b hb
          obtain ⟨b', hm, hl, hp, hs⟩ := hcomb b hb
          exact ⟨b', fun T hT => hm T (List.mem_append_right _ hT), hl, hp, hs⟩
        refine hfin.mono (Nat.le_refl _) ?_
        have hlen_top : (sliceNegTargets n (h + 1) off idx).length = 2 ^ (h + 1) := by
          simp [sliceNegTargets]
        rw [hlen_top]
        dsimp only [slicePathSteps]
        have hpow' : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow']
        set N := 2 ^ h
        have hN : 1 ≤ N := Nat.pow_pos (by decide)
        have hN2 : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left N hN
        have hN3 : N ^ 2 ≤ N ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hN
        have hN_N3 : N ≤ N ^ 3 := Nat.le_trans hN2 hN3
        have hlhs : 64 * N ^ 3 + 2 * N * ((N + 1) * (3 * N + 12) + 4) =
            70 * N ^ 3 + 30 * N ^ 2 + 32 * N := by ring
        have hrhs : 64 * (2 * N) ^ 3 = 512 * N ^ 3 := by ring
        omega

/-- **AGP Negative Slice-Duality (`TH_{k+1}(x) ⊢ x_i, TH_{k+1}(x_{-i})`):**
for every `idx < 2 ^ h` and `k : Nat`, pure `MLK` derives
`divConqTH n h 0 (k + 1) ⊢ inputLeaf n idx, divConqTHDel n h 0 idx (k + 1)` in
`≤ 64 * (2 ^ h) ^ 3` lines and width `≤ thWidth h`. -/
theorem mlk_slice_duality_neg (n h idx k : Nat) (hidx : idx < 2 ^ h)
    {hyps avail : List MonoSequent} :
    MLKDerives hyps avail (thWidth h)
      ⟨[divConqTH n h 0 (k + 1)], [inputLeaf n idx, divConqTHDel n h 0 idx (k + 1)]⟩
      (slicePathSteps h) := by
  by_cases hk : k < 2 ^ h
  · have hm : (⟨[divConqTH n h 0 (k + 1)],
        [inputLeaf n idx, divConqTHDel n h 0 idx (k + 1)]⟩ : MonoSequent) ∈
        sliceNegTargets n h 0 idx :=
      List.mem_map_of_mem (List.mem_range.mpr hk)
    exact MLKDerivesAll.extract
      (mlk_slice_duality_neg_all n idx h 0 (Nat.zero_le _) (by simpa using hidx)) hm
  · have hbot := mlk_th_gt (inputLeaf n) (hyps := hyps) (avail := avail)
      (h := h) (off := 0) (k := k + 1) (by omega)
    have hleaf_in := (inputLeaf_size_maxVar n idx).1
    have hszL : (divConqTH n h 0 (k + 1)).size ≤ (2 ^ (h + 2)) ^ (h + 1) :=
      size_divConqTHOf_le (inputLeaf n) (fun i => (inputLeaf_size_maxVar n i).1) h 0 (k + 1)
    have hszR : (divConqTHDel n h 0 idx (k + 1)).size ≤ (2 ^ (h + 2)) ^ (h + 1) :=
      size_divConqTHOf_le (puncturedLeaf n idx)
        (fun i => (puncturedLeaf_size_maxVar n idx i).1) h 0 (k + 1)
    have hpos : 2 ≤ slicePathSteps h := by
      have : 1 ≤ (2 ^ h) ^ 3 := Nat.pow_pos (Nat.pow_pos (by decide))
      dsimp only [slicePathSteps]; omega
    exact (MLKDerives.struct hbot (fun x hx => hx) (fun _ h => nomatch h)
      (by
        simp only [MonoSequent.size, MonoForm.listSize, divConqTH, hleaf_in, thWidth] at hszL ⊢
        omega)).mono
      (Nat.le_refl _) hpos

/-- **AGP Negative Slice-Duality at Any `k : Nat` (`TH_k(x) ⊢ x_i, TH_k(x_{-i})`):**
uniform corollary combining `mlk_th_zero` (for `k = 0`) and `mlk_slice_duality_neg`
(for `k = k' + 1`). -/
theorem mlk_slice_duality_neg_any (n h idx k : Nat) (hidx : idx < 2 ^ h)
    {hyps avail : List MonoSequent} :
    MLKDerives hyps avail (thWidth h)
      ⟨[divConqTH n h 0 k], [inputLeaf n idx, divConqTHDel n h 0 idx k]⟩
      (slicePathSteps h) := by
  cases k with
  | zero =>
      have hleaf_in := (inputLeaf_size_maxVar n idx).1
      have hleaf_del : ∀ i, (puncturedLeaf n idx i).size = 1 :=
        fun i => (puncturedLeaf_size_maxVar n idx i).1
      have hz := mlk_th_zero (puncturedLeaf n idx) hleaf_del (hyps := hyps) (avail := avail) h 0
      have hszL : (divConqTH n h 0 0).size ≤ (2 ^ (h + 2)) ^ (h + 1) :=
        size_divConqTHOf_le (inputLeaf n) (fun i => (inputLeaf_size_maxVar n i).1) h 0 0
      have hszR : (divConqTHDel n h 0 idx 0).size ≤ (2 ^ (h + 2)) ^ (h + 1) :=
        size_divConqTHOf_le (puncturedLeaf n idx) hleaf_del h 0 0
      have hstep : 2 * 2 ^ h - 1 + 1 ≤ slicePathSteps h := by
        dsimp only [slicePathSteps]
        set N := 2 ^ h
        have hN : 1 ≤ N := Nat.pow_pos (by decide)
        have hN2 : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left N hN
        have hN3 : N ^ 2 ≤ N ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hN
        omega
      exact (MLKDerives.struct hz (fun _ h => nomatch h)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (by simp only [MonoSequent.size, MonoForm.listSize, hleaf_in, thWidth]; omega)).mono
        (Nat.le_refl _) hstep
  | succ k' =>
      exact mlk_slice_duality_neg n h idx k' hidx

/-- **AGP Slice-Partition Completeness (`⊢ TH_0(x)` and `TH_{2^h+1}(x) ⊢` with chaining cuts):**
given `MLK` derivations of `TH_k(x), Γ ⊢ Δ, TH_{k+1}(x)` for every `k ∈ {0, ..., 2^h}` of line
count `≤ s` and width `≤ w` (with `thWidth h + S.size ≤ w`), chaining all `2^h + 1` slices
with `mlk_th_zero` and `mlk_th_gt` eliminates the threshold formulas completely and derives
`S` in pure `MLK` in `≤ (2 ^ h + 1) * (s + 4) + 2 * 2 ^ h + 4` lines! -/
theorem mlk_slice_partition_complete (n h s w : Nat) (S : MonoSequent)
    {hyps avail : List MonoSequent}
    (hw : thWidth h + S.size + 4 ≤ w)
    (hslices : ∀ k ≤ 2 ^ h,
      MLKDerives hyps avail w
        ⟨divConqTH n h 0 k :: S.lhs, S.rhs ++ [divConqTH n h 0 (k + 1)]⟩ s) :
    MLKDerives hyps avail w S ((2 ^ h + 1) * (s + 4) + 2 * 2 ^ h + 4) := by
  have hleaf_in : ∀ i, (inputLeaf n i).size = 1 := fun i => (inputLeaf_size_maxVar n i).1
  have hsz_th : ∀ k, (divConqTH n h 0 k).size ≤ (2 ^ (h + 2)) ^ (h + 1) :=
    fun k => size_divConqTHOf_le (inputLeaf n) hleaf_in h 0 k
  have hW_le : thWidth h ≤ w := by omega
  -- Helper: inductively derive `S.lhs ⊢ S.rhs ++ [TH_m(x)]` for all `m ≤ 2^h + 1`!
  have hchain : ∀ m ≤ 2 ^ h + 1,
      MLKDerives hyps avail w ⟨S.lhs, S.rhs ++ [divConqTH n h 0 m]⟩
        (2 * 2 ^ h + m * (s + 4)) := by
    intro m
    induction m with
    | zero =>
        intro _
        have hz := (mlk_th_zero (inputLeaf n) hleaf_in (hyps := hyps) (avail := avail) h 0).mono
          hW_le (Nat.le_refl _)
        have hsw := MLKDerives.struct
          (Γ' := S.lhs) (Δ' := S.rhs ++ [divConqTH n h 0 0]) hz
          (fun _ h => nomatch h)
          (fun x hx => by
            rw [List.mem_singleton.mp hx]
            exact List.mem_append_right _ List.mem_cons_self)
          (by
            have h1' := hsz_th 0
            simp only [MonoSequent.size, MonoForm.listSize_append, MonoForm.listSize, thWidth] at hw ⊢
            omega)
        exact hsw.mono (Nat.le_refl _) (by
          have : 1 ≤ 2 ^ h := Nat.pow_pos (by decide); omega)
    | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hstep := hslices m (by omega)
        -- Put `TH_m` at the head of RHS in `hprev`, and cut with `hstep`!
        have hprev' := MLKDerives.struct
          (Γ' := S.lhs) (Δ' := divConqTH n h 0 m :: (S.rhs ++ [divConqTH n h 0 (m + 1)]))
          hprev (fun x hx => hx)
          (fun x hx => by
            rcases List.mem_append.mp hx with hxL | hxR
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ hxL)
            · rw [List.mem_singleton.mp hxR]; exact List.mem_cons_self)
          (by
            have h1' := hsz_th m
            have h2' := hsz_th (m + 1)
            simp only [MonoSequent.size, MonoForm.listSize_append, MonoForm.listSize, thWidth] at hw ⊢
            omega)
        have hcut := MLKDerives.cut (divConqTH n h 0 m) hprev' hstep (by
          have h1' := hsz_th (m + 1)
          simp only [MonoSequent.size, MonoForm.listSize_append, MonoForm.listSize, thWidth] at hw ⊢
          omega)
        exact hcut.mono (Nat.le_refl _) (by
          have : (m + 1) * (s + 4) = m * (s + 4) + (s + 4) := by ring
          omega)
  have hall := hchain (2 ^ h + 1) (Nat.le_refl _)
  have hgt := (mlk_th_gt (inputLeaf n) (hyps := hyps) (avail := avail)
    (h := h) (off := 0) (k := 2 ^ h + 1) (by omega)).mono hW_le (Nat.le_refl _)
  have hall' := MLKDerives.struct
    (Γ' := S.lhs) (Δ' := divConqTH n h 0 (2 ^ h + 1) :: S.rhs) hall (fun x hx => hx)
    (fun x hx => by
      rcases List.mem_append.mp hx with hxL | hxR
      · exact List.mem_cons_of_mem _ hxL
      · rw [List.mem_singleton.mp hxR]; exact List.mem_cons_self)
    (by
      have h1' := hsz_th (2 ^ h + 1)
      simp only [MonoSequent.size, MonoForm.listSize, thWidth] at hw ⊢; omega)
  have hgt' := MLKDerives.struct
    (Γ' := divConqTH n h 0 (2 ^ h + 1) :: S.lhs) (Δ' := S.rhs) hgt
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
    (fun _ h => nomatch h)
    (by
      have h1' := hsz_th (2 ^ h + 1)
      simp only [MonoSequent.size, MonoForm.listSize, thWidth] at hw ⊢; omega)
  have hfin := MLKDerives.cut (divConqTH n h 0 (2 ^ h + 1)) hall' hgt' (by
    simp only [MonoSequent.size, thWidth] at hw ⊢; omega)
  exact hfin.mono (Nat.le_refl _) (by omega)

end PNP.BatcherMonotoneThreshold
