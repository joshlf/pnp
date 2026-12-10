/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PositiveBranchingSequentCore

/-!
# Das–Delkos (2025): Positive Threshold Counting Extensions & Permutation Symmetry (`§4`)

This module formalizes Section 4 of Anupam Das and Avgerinos Delkos, *Proof complexity of positive
branching programs*, *Logical Methods in Computer Science* **21(1):23** (2025, pp. 23:1–23:35,
`https://doi.org/10.46298/lmcs-21(1:23)2025`):

1. **Section 1 — Exact & Threshold Extension Environments (`§§4.1–4.2`):**
   - Exact counting functions `exactFn` and threshold counting functions `threshFn`, abstract
     witness structures `HasExact` (`Definition 4.1`) and `HasThresh` (`Definition 4.4`) over flat
     `ENDTExtEnv` / `PosENDTExtEnv`, semantic adequacy (`Proposition 4.3`, `Corollary 4.5`),
     explicit `p = ε, k ≠ 0` (`k ≥ 1` and `k < 0`) base-case verification, and the incremental
     polynomial-size allocator `ThreshStore` / `allocList` / `allocMany`.
2. **Section 2 — Small `eLNDT+` Proofs of Counting Properties (`§4.3`):**
   - Negative-threshold refutation `t^p_k ⊢` (`k < 0`), monotonicity (`Proposition 4.6` (1)–(3)),
     constant-size adjacent variable swap via direct positive medial (`Example 3.22`), generalized
     pull-to-front case analysis (`Lemma 4.7`) via 2D bottom-up DAG sharing, and polynomial-size
     permutation symmetry (`Theorem 4.8`) via explicit `O(|p|)` pull-to-front chains.

## References

- Anupam Das and Avgerinos Delkos (2025), *Proof complexity of positive branching programs*,
  *Logical Methods in Computer Science* **21(1):23**, pp. 23:1–23:35,
  `https://doi.org/10.46298/lmcs-21(1:23)2025`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PositiveThresholdCountingCore

open PNP.FiniteSearch
open PNP.BDK20DecisionTreeSequentCore
open PNP.BDK20ExtendedBPCore
open PNP.PositiveBranchingSequentCore

/-! ## Section 1: Exact & Threshold Extension Environments (`§§4.1–4.2`) -/

/-- Exact counting Boolean function `Ex^n_k(p)(α)` (`§4`): true iff exactly `k` entries of `p`
evaluate to `true` under `α`. -/
def exactFn {n : Nat} (p : List (Fin n)) (k : Int) (α : Assignment n) : Bool :=
  decide ((p.countP α : Int) = k)

/-- Threshold counting Boolean function `Th^n_k(p)(α)` (`§4`, Footnote 1): true iff
`0 ≤ k ≤ ∑_{v ∈ p} α(v)`. -/
def threshFn {n : Nat} (p : List (Fin n)) (k : Int) (α : Assignment n) : Bool :=
  decide (0 ≤ k ∧ k ≤ (p.countP α : Int))

/-- Witness that an acyclic `ENDTExtEnv n` implements the `Exact` extension axioms `e^p_k`
(`Definition 4.1`) over a finite domain `idx : List (Fin n) → Int → Option Nat`. -/
structure HasExact (n : Nat) (env : ENDTExtEnv n) where
  idx : List (Fin n) → Int → Option Nat
  def_nil_zero : ∀ i, idx [] 0 = some i → env.defs[i]? = some (.const true)
  def_nil_ne : ∀ k i, k ≠ 0 → idx [] k = some i → env.defs[i]? = some (.const false)
  def_cons : ∀ q r k i, idx (q :: r) k = some i →
    ∃ i₀ i₁, idx r k = some i₀ ∧ idx r (k - 1) = some i₁ ∧
      env.defs[i]? = some (.ite (.ext i₀) (posLit q) (.ext i₁))

/-- **Proposition 4.3 (Das–Delkos 2025):** Under any `HasExact` environment, each extension
variable `e^p_k` computes `exactFn p k` identically on all assignments. -/
theorem hasExact_eval_eq {n : Nat} {env : ENDTExtEnv n} (he : HasExact n env)
    (α : Assignment n) :
    ∀ (p : List (Fin n)) (k : Int) (i : Nat),
      he.idx p k = some i → (ENDTForm.ext i).eval env α = exactFn p k α := by
  intro p
  induction p with
  | nil =>
      intro k i hi
      by_cases hk : k = 0
      · subst hk
        rw [ENDTForm.eval_ext_eq env α (he.def_nil_zero i hi)]
        simp [ENDTForm.eval, ENDTForm.evalWith, exactFn]
      · rw [ENDTForm.eval_ext_eq env α (he.def_nil_ne k i hk hi)]
        have hne : (0 : Int) ≠ k := Ne.symm hk
        simp [ENDTForm.eval, ENDTForm.evalWith, exactFn, hne]
  | cons q r ih =>
      intro k i hi
      obtain ⟨i₀, i₁, h0, h1, hdef⟩ := he.def_cons q r k i hi
      rw [ENDTForm.eval_ext_eq env α hdef]
      dsimp only [ENDTForm.eval, ENDTForm.evalWith]
      rw [eval_posLit]
      have ih0 := ih k i₀ h0
      have ih1 := ih (k - 1) i₁ h1
      dsimp only [ENDTForm.eval, ENDTForm.evalWith] at ih0 ih1
      rw [ih0, ih1]
      dsimp only [exactFn]
      cases hq : α q
      · simp [List.countP_cons, hq]
      · simp only [↓reduceIte, List.countP_cons, hq]
        apply decide_eq_decide.mpr; omega

/-- Witness that a positive acyclic `PosENDTExtEnv n` implements the `Threshold` extension axioms
`t^p_k` (`Definition 4.4`) over a domain `idx : List (Fin n) → Int → Option Nat`. -/
structure HasThresh (n : Nat) (env : PosENDTExtEnv n) where
  idx : List (Fin n) → Int → Option Nat
  def_nil_zero : ∀ i, idx [] 0 = some i → env.env.defs[i]? = some (.const true)
  def_nil_ne : ∀ k i, k ≠ 0 → idx [] k = some i → env.env.defs[i]? = some (.const false)
  def_cons : ∀ q r k i, idx (q :: r) k = some i →
    ∃ i₀ i₁, idx r k = some i₀ ∧ idx r (k - 1) = some i₁ ∧
      env.env.defs[i]? = some (pdecForm (.ext i₀) q (.ext i₁))

/-- Any index registered in `HasThresh` is strictly below `env.env.defs.length`. -/
theorem HasThresh.idx_lt {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    {p : List (Fin n)} {k : Int} {i : Nat} (hi : ht.idx p k = some i) :
    i < env.env.defs.length := by
  have hsome : ∃ A, env.env.defs[i]? = some A := by
    cases p with
    | nil =>
        by_cases hk : k = 0
        · subst hk; exact ⟨_, ht.def_nil_zero i hi⟩
        · exact ⟨_, ht.def_nil_ne k i hk hi⟩
    | cons q r =>
        obtain ⟨_, _, _, _, hdef⟩ := ht.def_cons q r k i hi
        exact ⟨_, hdef⟩
  obtain ⟨A, hA⟩ := hsome
  by_contra hge
  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hA
  cases hA

/-- Lift a `HasThresh` witness across a prefix environment extension `e₁.Extends e₂`. -/
def HasThresh.lift {n : Nat} {e₁ e₂ : PosENDTExtEnv n} (he : e₁.Extends e₂)
    (ht : HasThresh n e₁) : HasThresh n e₂ where
  idx := ht.idx
  def_nil_zero := fun i hi => he.getElem?_eq (ht.def_nil_zero i hi)
  def_nil_ne := fun k i hk hi => he.getElem?_eq (ht.def_nil_ne k i hk hi)
  def_cons := fun q r k i hi =>
    let ⟨i₀, i₁, h0, h1, hdef⟩ := ht.def_cons q r k i hi
    ⟨i₀, i₁, h0, h1, he.getElem?_eq hdef⟩

/-- **Corollary 4.5 (Das–Delkos 2025):** Under any `HasThresh` environment, each extension
variable `t^p_k` computes `threshFn p k` for every `k : Int` (including `k < 0` and `k ≥ 1` at
`p = ε`). -/
theorem hasThresh_eval_eq {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (α : Assignment n) :
    ∀ (p : List (Fin n)) (k : Int) (i : Nat),
      ht.idx p k = some i → (ENDTForm.ext i).eval env.env α = threshFn p k α := by
  intro p
  induction p with
  | nil =>
      intro k i hi
      by_cases hk : k = 0
      · subst hk
        rw [ENDTForm.eval_ext_eq env.env α (ht.def_nil_zero i hi)]
        simp [ENDTForm.eval, ENDTForm.evalWith, threshFn]
      · rw [ENDTForm.eval_ext_eq env.env α (ht.def_nil_ne k i hk hi)]
        have hfls : ¬(0 ≤ k ∧ k ≤ (0 : Int)) := by omega
        simp [ENDTForm.eval, ENDTForm.evalWith, threshFn, hfls]
  | cons q r ih =>
      intro k i hi
      obtain ⟨i₀, i₁, h0, h1, hdef⟩ := ht.def_cons q r k i hi
      rw [ENDTForm.eval_ext_eq env.env α hdef]
      dsimp only [ENDTForm.eval]
      rw [evalWith_pdecForm]
      have ih0 := ih k i₀ h0
      have ih1 := ih (k - 1) i₁ h1
      dsimp only [ENDTForm.eval] at ih0 ih1
      rw [ih0, ih1]
      dsimp only [threshFn]
      cases hq : α q
      · simp [List.countP_cons, hq]
      · apply Bool.eq_iff_iff.mpr
        simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, List.countP_cons, hq,
          ite_true]
        omega

/-- Explicit `p = ε, k ≠ 0` (`k ≥ 1` and `k < 0`) base-case specification for `threshFn`. -/
theorem threshFn_nil_ne_zero {n : Nat} (k : Int) (hk : k ≠ 0) (α : Assignment n) :
    threshFn ([] : List (Fin n)) k α = false := by
  dsimp only [threshFn]
  have : ¬(0 ≤ k ∧ k ≤ (0 : Int)) := by omega
  simp [this]

/-- Incremental threshold-environment store bundling a `PosENDTExtEnv n` and its `HasThresh`. -/
structure ThreshStore (n : Nat) where
  env : PosENDTExtEnv n
  ht : HasThresh n env

/-- Empty `ThreshStore`. -/
def ThreshStore.empty (n : Nat) : ThreshStore n where
  env := PosENDTExtEnv.empty n
  ht :=
    { idx := fun _ _ => none
      def_nil_zero := fun _ h => by cases h
      def_nil_ne := fun _ _ _ h => by cases h
      def_cons := fun _ _ _ _ h => by cases h }

/-- Monotonicity relation between two `ThreshStore`s: `st₂` extends `st₁.env` and preserves every
already-allocated threshold index. -/
def ThreshStore.Extends {n : Nat} (st₁ st₂ : ThreshStore n) : Prop :=
  st₁.env.Extends st₂.env ∧ ∀ p k i, st₁.ht.idx p k = some i → st₂.ht.idx p k = some i

/-- Reflexivity of `ThreshStore.Extends`. -/
theorem ThreshStore.Extends.refl {n : Nat} (st : ThreshStore n) : st.Extends st :=
  ⟨PosENDTExtEnv.Extends.refl st.env, fun _ _ _ h => h⟩

/-- Transitivity of `ThreshStore.Extends`. -/
theorem ThreshStore.Extends.trans {n : Nat} {s₁ s₂ s₃ : ThreshStore n}
    (h1 : s₁.Extends s₂) (h2 : s₂.Extends s₃) : s₁.Extends s₃ :=
  ⟨h1.1.trans h2.1, fun p k i hi => h2.2 p k i (h1.2 p k i hi)⟩

/-- Allocate a single base threshold `t^[]_k` if absent (`size` grows by at most `2`). -/
def ThreshStore.allocNilOne {n : Nat} (st : ThreshStore n) (k : Int) : ThreshStore n :=
  match hcur : st.ht.idx [] k with
  | some _ => st
  | none =>
      let A : ENDTForm n := if k = 0 then .const true else .const false
      have hpos : isPosENDT A = true := by dsimp only [A]; split <;> rfl
      have hlt : A.extVarsLt st.env.env.defs.length = true := by dsimp only [A]; split <;> rfl
      let newIdx := st.env.env.defs.length
      let env' := st.env.push A hpos hlt
      have hext : st.env.Extends env' := st.env.push_extends A hpos hlt
      have hnew : env'.env.defs[newIdx]? = some A := by
        dsimp only [env', PosENDTExtEnv.push, newIdx]
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      { env := env'
        ht :=
          { idx := fun p j => if p = [] ∧ j = k then some newIdx else st.ht.idx p j
            def_nil_zero := fun i hi => by
              by_cases h0 : k = 0
              · subst h0; simp only [and_self, ↓reduceIte, Option.some.injEq] at hi; subst hi
                simpa [A] using hnew
              · have hne : (0 : Int) ≠ k := Ne.symm h0
                simp only [hne, and_false, ↓reduceIte] at hi
                exact hext.getElem?_eq (st.ht.def_nil_zero i hi)
            def_nil_ne := fun j i hj hi => by
              by_cases hjk : j = k
              · subst hjk; simp only [and_self, ↓reduceIte, Option.some.injEq] at hi; subst hi
                simpa [A, hj] using hnew
              · simp only [hjk, and_false, ↓reduceIte] at hi
                exact hext.getElem?_eq (st.ht.def_nil_ne j i hj hi)
            def_cons := fun q r j i hi => by
              have hne : ¬(q :: r = [] ∧ j = k) := fun h => by cases h.1
              simp only [hne, ↓reduceIte] at hi
              obtain ⟨i₀, i₁, h0, h1, hdef⟩ := st.ht.def_cons q r j i hi
              refine ⟨i₀, i₁, ?_, ?_, hext.getElem?_eq hdef⟩
              · by_cases hc : r = [] ∧ j = k
                · rcases hc with ⟨rfl, rfl⟩; rw [hcur] at h0; cases h0
                · simp [hc, h0]
              · by_cases hc : r = [] ∧ j - 1 = k
                · rcases hc with ⟨rfl, hjk⟩; rw [hjk, hcur] at h1; cases h1
                · simp [hc, h1] } }

/-- Specification of `ThreshStore.allocNilOne`. -/
theorem ThreshStore.allocNilOne_spec {n : Nat} (st : ThreshStore n) (k : Int) :
    st.Extends (st.allocNilOne k) ∧
    (∃ i, (st.allocNilOne k).ht.idx [] k = some i) ∧
    (st.allocNilOne k).env.size ≤ st.env.size + 2 := by
  dsimp only [ThreshStore.allocNilOne]
  split
  · rename_i i hcur
    exact ⟨ThreshStore.Extends.refl st, ⟨i, hcur⟩, Nat.le_add_right _ 2⟩
  · rename_i hcur
    have hpos : isPosENDT (if k = 0 then ENDTForm.const true else ENDTForm.const false : ENDTForm n) = true := by
      split <;> rfl
    have hlt : (if k = 0 then ENDTForm.const true else ENDTForm.const false : ENDTForm n).extVarsLt
        st.env.env.defs.length = true := by
      split <;> rfl
    refine ⟨⟨st.env.push_extends _ hpos hlt, fun p j i hi => ?_⟩,
      ⟨st.env.env.defs.length, by simp⟩, ?_⟩
    · by_cases hc : p = [] ∧ j = k
      · rcases hc with ⟨rfl, rfl⟩; rw [hcur] at hi; cases hi
      · simp [hc, hi]
    · rw [st.env.push_size]; split <;> simp [ENDTForm.size]

/-- Allocate `t^[]_j` for all `j ∈ [kLo, kLo + span)`. -/
def ThreshStore.allocNilRange {n : Nat} (st : ThreshStore n) (kLo : Int) : Nat → ThreshStore n
  | 0 => st
  | s + 1 => (st.allocNilRange kLo s).allocNilOne (kLo + (s : Int))

/-- Specification of `ThreshStore.allocNilRange`. -/
theorem ThreshStore.allocNilRange_spec {n : Nat} (st : ThreshStore n) (kLo : Int) :
    ∀ span : Nat,
      st.Extends (st.allocNilRange kLo span) ∧
      (∀ j : Int, kLo ≤ j → j < kLo + (span : Int) →
        ∃ i, (st.allocNilRange kLo span).ht.idx [] j = some i) ∧
      (st.allocNilRange kLo span).env.size ≤ st.env.size + 2 * span := by
  intro span
  induction span with
  | zero =>
      exact ⟨ThreshStore.Extends.refl st, (fun j h1 h2 => by omega),
        by simp [ThreshStore.allocNilRange]⟩
  | succ s ih =>
      obtain ⟨he1, hcov1, hsz1⟩ := ih
      obtain ⟨he2, hcov2, hsz2⟩ := (st.allocNilRange kLo s).allocNilOne_spec (kLo + (s : Int))
      refine ⟨he1.trans he2, fun j h1 h2 => ?_, by dsimp only [ThreshStore.allocNilRange]; omega⟩
      by_cases htop : j = kLo + (s : Int)
      · subst htop; exact hcov2
      · obtain ⟨i, hi⟩ := hcov1 j h1 (by omega)
        exact ⟨i, he2.2 [] j i hi⟩

/-- Allocate a single cons threshold `t^{q :: r}_k` given `t^r_k` and `t^r_{k-1}` already exist
(`size` grows by at most `6`). -/
def ThreshStore.allocConsOne {n : Nat} (st : ThreshStore n) (q : Fin n) (r : List (Fin n))
    (k : Int) : ThreshStore n :=
  match hcur : st.ht.idx (q :: r) k with
  | some _ => st
  | none =>
      match h0 : st.ht.idx r k, h1 : st.ht.idx r (k - 1) with
      | some i₀, some i₁ =>
          let A : ENDTForm n := pdecForm (.ext i₀) q (.ext i₁)
          have hpos : isPosENDT A = true := isPosENDT_pdecForm q rfl rfl
          have hlt0 : i₀ < st.env.env.defs.length := st.ht.idx_lt h0
          have hlt1 : i₁ < st.env.env.defs.length := st.ht.idx_lt h1
          have hlt : A.extVarsLt st.env.env.defs.length = true :=
            extVarsLt_pdecForm q (by simp [ENDTForm.extVarsLt, hlt0])
              (by simp [ENDTForm.extVarsLt, hlt1])
          let newIdx := st.env.env.defs.length
          let env' := st.env.push A hpos hlt
          have hext : st.env.Extends env' := st.env.push_extends A hpos hlt
          have hnew : env'.env.defs[newIdx]? = some A := by
            dsimp only [env', PosENDTExtEnv.push, newIdx]
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          { env := env'
            ht :=
              { idx := fun p j => if p = q :: r ∧ j = k then some newIdx else st.ht.idx p j
                def_nil_zero := fun i hi => by
                  have hne : ¬(([] : List (Fin n)) = q :: r ∧ (0 : Int) = k) :=
                    fun h => by cases h.1
                  simp only [hne, ↓reduceIte] at hi
                  exact hext.getElem?_eq (st.ht.def_nil_zero i hi)
                def_nil_ne := fun j i hj hi => by
                  have hne : ¬(([] : List (Fin n)) = q :: r ∧ j = k) :=
                    fun h => by cases h.1
                  simp only [hne, ↓reduceIte] at hi
                  exact hext.getElem?_eq (st.ht.def_nil_ne j i hj hi)
                def_cons := fun q' r' j i hi => by
                  by_cases hc : q' :: r' = q :: r ∧ j = k
                  · rcases hc with ⟨hqr, rfl⟩
                    simp only [hqr, and_self, ↓reduceIte, Option.some.injEq] at hi; subst hi
                    simp only [List.cons.injEq] at hqr
                    rcases hqr with ⟨hqq, hrr⟩; subst q'; subst r'
                    have hrne : r ≠ q :: r := fun he => by
                      have := congrArg List.length he; simp at this
                    exact ⟨i₀, i₁, by simp [hrne, h0], by simp [hrne, h1], hnew⟩
                  · simp only [hc, ↓reduceIte] at hi
                    obtain ⟨j₀, j₁, hj0, hj1, hdef⟩ := st.ht.def_cons q' r' j i hi
                    refine ⟨j₀, j₁, ?_, ?_, hext.getElem?_eq hdef⟩
                    · by_cases hc' : r' = q :: r ∧ j = k
                      · rcases hc' with ⟨rfl, rfl⟩; rw [hcur] at hj0; cases hj0
                      · simp [hc', hj0]
                    · by_cases hc' : r' = q :: r ∧ j - 1 = k
                      · rcases hc' with ⟨rfl, hjk⟩; rw [hjk, hcur] at hj1; cases hj1
                      · simp [hc', hj1] } }
      | _, _ => st

/-- Specification of `ThreshStore.allocConsOne` when both children exist. -/
theorem ThreshStore.allocConsOne_spec {n : Nat} (st : ThreshStore n) (q : Fin n)
    (r : List (Fin n)) (k : Int)
    (hc0 : ∃ i₀, st.ht.idx r k = some i₀) (hc1 : ∃ i₁, st.ht.idx r (k - 1) = some i₁) :
    st.Extends (st.allocConsOne q r k) ∧
    (∃ i, (st.allocConsOne q r k).ht.idx (q :: r) k = some i) ∧
    (st.allocConsOne q r k).env.size ≤ st.env.size + 6 := by
  dsimp only [ThreshStore.allocConsOne]
  split
  · rename_i i hcur
    exact ⟨ThreshStore.Extends.refl st, ⟨i, hcur⟩, Nat.le_add_right _ 6⟩
  · rename_i hcur
    obtain ⟨i₀, hi₀⟩ := hc0; obtain ⟨i₁, hi₁⟩ := hc1
    split
    · rename_i i₀' i₁' h0' h1'
      have hpos : isPosENDT (pdecForm (.ext i₀') q (.ext i₁')) = true := isPosENDT_pdecForm q rfl rfl
      have hlt : (pdecForm (.ext i₀') q (.ext i₁')).extVarsLt st.env.env.defs.length = true :=
        extVarsLt_pdecForm q (by simp [ENDTForm.extVarsLt, st.ht.idx_lt h0'])
          (by simp [ENDTForm.extVarsLt, st.ht.idx_lt h1'])
      refine ⟨⟨st.env.push_extends _ hpos hlt, fun p j i hi => ?_⟩,
        ⟨st.env.env.defs.length, by simp⟩, ?_⟩
      · by_cases hc : p = q :: r ∧ j = k
        · rcases hc with ⟨rfl, rfl⟩; rw [hcur] at hi; cases hi
        · simp [hc, hi]
      · rw [st.env.push_size]; simp [pdecForm, ENDTForm.size]
    · rename_i hfail; exact absurd hi₁ (hfail i₀ i₁ hi₀)

/-- Allocate `t^{q :: r}_j` for all `j ∈ [kLo, kLo + span)`. -/
def ThreshStore.allocConsRange {n : Nat} (st : ThreshStore n) (q : Fin n) (r : List (Fin n))
    (kLo : Int) : Nat → ThreshStore n
  | 0 => st
  | s + 1 => (st.allocConsRange q r kLo s).allocConsOne q r (kLo + (s : Int))

/-- Specification of `ThreshStore.allocConsRange`. -/
theorem ThreshStore.allocConsRange_spec {n : Nat} (st : ThreshStore n) (q : Fin n)
    (r : List (Fin n)) (kLo : Int) :
    ∀ span : Nat,
      (∀ j : Int, kLo - 1 ≤ j → j < kLo + (span : Int) → ∃ i, st.ht.idx r j = some i) →
      st.Extends (st.allocConsRange q r kLo span) ∧
      (∀ j : Int, kLo ≤ j → j < kLo + (span : Int) →
        ∃ i, (st.allocConsRange q r kLo span).ht.idx (q :: r) j = some i) ∧
      (st.allocConsRange q r kLo span).env.size ≤ st.env.size + 6 * span := by
  intro span
  induction span with
  | zero =>
      intro _
      exact ⟨ThreshStore.Extends.refl st, (fun _ h1 h2 => by omega),
        by simp [ThreshStore.allocConsRange]⟩
  | succ s ih =>
      intro hcov
      obtain ⟨he1, hcov1, hsz1⟩ := ih (fun j h1 h2 => hcov j h1 (by omega))
      have hc0 : ∃ i₀, (st.allocConsRange q r kLo s).ht.idx r (kLo + (s : Int)) = some i₀ := by
        obtain ⟨i₀, hi₀⟩ := hcov (kLo + (s : Int)) (by omega) (by omega)
        exact ⟨i₀, he1.2 r _ i₀ hi₀⟩
      have hc1 : ∃ i₁, (st.allocConsRange q r kLo s).ht.idx r (kLo + (s : Int) - 1) = some i₁ := by
        obtain ⟨i₁, hi₁⟩ := hcov (kLo + (s : Int) - 1) (by omega) (by omega)
        exact ⟨i₁, he1.2 r _ i₁ hi₁⟩
      obtain ⟨he2, hcov2, hsz2⟩ :=
        (st.allocConsRange q r kLo s).allocConsOne_spec q r (kLo + (s : Int)) hc0 hc1
      refine ⟨he1.trans he2, fun j h1 h2 => ?_, by dsimp only [ThreshStore.allocConsRange]; omega⟩
      by_cases htop : j = kLo + (s : Int)
      · subst htop; exact hcov2
      · obtain ⟨i, hi⟩ := hcov1 j h1 (by omega)
        exact ⟨i, he2.2 (q :: r) j i hi⟩

/-- Recursively allocate `t^p_j` (and all needed suffixes of `p`) for `j ∈ [kLo, kLo + span)`. -/
def ThreshStore.allocList {n : Nat} (st : ThreshStore n) :
    List (Fin n) → Int → Nat → ThreshStore n
  | [], kLo, span => st.allocNilRange kLo span
  | q :: r, kLo, span =>
      let st1 := st.allocList r (kLo - 1) (span + 1)
      st1.allocConsRange q r kLo span

/-- Specification of `ThreshStore.allocList`: preserves existing indices, covers `[kLo, kLo + span)`
for `p`, and adds at most `6 * (p.length + 1) * (span + p.length)` symbols to `env.size`. -/
theorem ThreshStore.allocList_spec {n : Nat} :
    ∀ (p : List (Fin n)) (st : ThreshStore n) (kLo : Int) (span : Nat),
      st.Extends (st.allocList p kLo span) ∧
      (∀ j : Int, kLo ≤ j → j < kLo + (span : Int) →
        ∃ i, (st.allocList p kLo span).ht.idx p j = some i) ∧
      (st.allocList p kLo span).env.size ≤
        st.env.size + 6 * (p.length + 1) * (span + p.length) := by
  intro p
  induction p with
  | nil =>
      intro st kLo span
      obtain ⟨he, hcov, hsz⟩ := st.allocNilRange_spec kLo span
      refine ⟨he, hcov, ?_⟩
      dsimp only [ThreshStore.allocList]
      simp only [List.length_nil, Nat.zero_add, Nat.add_zero, Nat.mul_one]; omega
  | cons q r ih =>
      intro st kLo span
      obtain ⟨he1, hcov1, hsz1⟩ := ih st (kLo - 1) (span + 1)
      obtain ⟨he2, hcov2, hsz2⟩ :=
        (st.allocList r (kLo - 1) (span + 1)).allocConsRange_spec q r kLo span
          (fun j h1 h2 => hcov1 j h1 (by omega))
      refine ⟨he1.trans he2, hcov2, ?_⟩
      dsimp only [ThreshStore.allocList]
      simp only [List.length_cons]
      have hmul : 6 * (r.length + 1) * (span + 1 + r.length) + 6 * span ≤
          6 * (r.length + 1 + 1) * (span + (r.length + 1)) := by
        nlinarith
      omega

/-- Allocate threshold tables for an entire list of variable-lists `ps` over `[kLo, kLo + span)`. -/
def ThreshStore.allocMany {n : Nat} (st : ThreshStore n) (kLo : Int) (span : Nat) :
    List (List (Fin n)) → ThreshStore n
  | [] => st
  | p :: ps => (st.allocList p kLo span).allocMany kLo span ps

/-- Specification of `ThreshStore.allocMany`. -/
theorem ThreshStore.allocMany_spec {n : Nat} (kLo : Int) (span : Nat) (maxLen : Nat) :
    ∀ (ps : List (List (Fin n))) (st : ThreshStore n),
      (∀ p ∈ ps, p.length ≤ maxLen) →
      st.Extends (st.allocMany kLo span ps) ∧
      (∀ p ∈ ps, ∀ j : Int, kLo ≤ j → j < kLo + (span : Int) →
        ∃ i, (st.allocMany kLo span ps).ht.idx p j = some i) ∧
      (st.allocMany kLo span ps).env.size ≤
        st.env.size + ps.length * (6 * (maxLen + 1) * (span + maxLen)) := by
  intro ps
  induction ps with
  | nil =>
      intro st _
      exact ⟨ThreshStore.Extends.refl st, (fun _ h => by cases h),
        by simp [ThreshStore.allocMany]⟩
  | cons p ps ih =>
      intro st hlen
      have hplen : p.length ≤ maxLen := hlen p List.mem_cons_self
      obtain ⟨he1, hcov1, hsz1⟩ := ThreshStore.allocList_spec p st kLo span
      obtain ⟨he2, hcov2, hsz2⟩ := ih (st.allocList p kLo span)
        (fun q hq => hlen q (List.mem_cons_of_mem _ hq))
      refine ⟨he1.trans he2, fun q hq j h1 h2 => ?_, ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq'
        · obtain ⟨i, hi⟩ := hcov1 j h1 h2; exact ⟨i, he2.2 q j i hi⟩
        · exact hcov2 q hq' j h1 h2
      · dsimp only [ThreshStore.allocMany]
        have hstep : 6 * (p.length + 1) * (span + p.length) ≤
            6 * (maxLen + 1) * (span + maxLen) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.add_le_add_right hplen 1))
            (Nat.add_le_add_left hplen span)
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-! ## Section 2: Small `eLNDT+` Proofs of Counting Properties (`§4.3`) -/

/-- Shorthand stating that a `PosELNDTBuf` already contains `e_i ⊢ e_i` for every
`i < env.env.defs.length`. -/
abbrev HasAllExtIds {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env) : Prop :=
  ∀ i < env.env.defs.length, ∃ idx, b.seqAt idx = some ⟨[.ext i], [.ext i]⟩

/-- `HasAllExtIds` persists across any `PosELNDTBuf.Extends`. -/
theorem HasAllExtIds.of_extends {n : Nat} {env : PosENDTExtEnv n}
    {b₁ b₂ : PosELNDTBuf n env} (h : HasAllExtIds b₁) (he : b₁.Extends b₂) :
    HasAllExtIds b₂ := fun i hi => let ⟨idx, hidx⟩ := h i hi; ⟨idx, he idx _ hidx⟩

/-- Helper extracting `idx` of a suffix at distance `d` and offset `off` from `ht.idx p k = some i`. -/
private theorem HasThresh.drop_exists {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env) :
    ∀ (p : List (Fin n)) (k : Int) (i : Nat), ht.idx p k = some i →
      ∀ (d off : Nat), d ≤ p.length → off ≤ d → ∃ j, ht.idx (p.drop d) (k - (off : Int)) = some j := by
  intro p
  induction p with
  | nil =>
      intro k i hi d off hd hoff
      have hd0 : d = 0 := by simp at hd; omega
      have ho0 : off = 0 := by omega
      subst hd0; subst ho0; simpa using ⟨i, hi⟩
  | cons q r ih =>
      intro k i hi d off hd hoff
      cases d with
      | zero =>
          have ho0 : off = 0 := by omega
          subst ho0; simpa using ⟨i, hi⟩
      | succ d' =>
          obtain ⟨i₀, i₁, h0, h1, _⟩ := ht.def_cons q r k i hi
          simp only [List.length_cons] at hd
          simp only [List.drop_succ_cons]
          by_cases ho0 : off = 0
          · subst ho0; exact ih k i₀ h0 d' 0 (by omega) (Nat.zero_le _)
          · have hsub : k - (off : Int) = (k - 1) - ((off - 1 : Nat) : Int) := by omega
            rw [hsub]
            exact ih (k - 1) i₁ h1 d' (off - 1) (by omega) (by omega)

/-- Helper lifting two premise derivations `a₀ :: Γ ⊢ c₀ :: Δ` and `a₁ :: Γ ⊢ c₁ :: Δ` through
`Corollary 3.23`, `extL`, and `extR` into `e_{iL} :: Γ ⊢ e_{iR} :: Δ` with overhead
`≤ 5 * ((Γ.map ENDTForm.size).sum + (Δ.map ENDTForm.size).sum) + 52`. -/
theorem posBuf_lift_pdec_ext {n : Nat} {env : PosENDTExtEnv n} (b : PosELNDTBuf n env)
    (hExt : HasAllExtIds b) (Γ Δ : List (ENDTForm n)) (v : Fin n)
    {iL iR a₀ a₁ c₀ c₁ j₀ j₁ : Nat}
    (h0 : b.seqAt j₀ = some ⟨.ext a₀ :: Γ, .ext c₀ :: Δ⟩)
    (h1 : b.seqAt j₁ = some ⟨.ext a₁ :: Γ, .ext c₁ :: Δ⟩)
    (hdefL : env.env.defs[iL]? = some (pdecForm (.ext a₀) v (.ext a₁)))
    (hdefR : env.env.defs[iR]? = some (pdecForm (.ext c₀) v (.ext c₁)))
    (hΓp : ∀ X ∈ Γ, isPosENDT X = true) (hΔp : ∀ Y ∈ Δ, isPosENDT Y = true)
    (hΓe : ∀ X ∈ Γ, X.extVarsLt env.env.defs.length = true)
    (hΔe : ∀ Y ∈ Δ, Y.extVarsLt env.env.defs.length = true)
    (ha0 : a₀ < env.env.defs.length) (ha1 : a₁ < env.env.defs.length)
    (hc0 : c₀ < env.env.defs.length) (hc1 : c₁ < env.env.defs.length) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some ⟨.ext iL :: Γ, .ext iR :: Δ⟩ ∧
      b'.size ≤ b.size + 5 * ((Γ.map ENDTForm.size).sum + (Δ.map ENDTForm.size).sum) + 60 := by
  have hiL : iL < env.env.defs.length := (List.getElem?_eq_some_iff.mp hdefL).1
  have hiR : iR < env.env.defs.length := (List.getElem?_eq_some_iff.mp hdefR).1
  obtain ⟨idC0, hidC0⟩ := hExt c₀ hc0
  obtain ⟨idC1, hidC1⟩ := hExt c₁ hc1
  obtain ⟨b1, jD, h1e, h1s, h1z⟩ := posBuf_cor323_deepInf b Γ Δ
    (.ext a₀) (.ext a₁) (.ext c₀) (.ext c₁) v h0 h1 hidC0 hidC1 hΓp hΔp hΓe hΔe
    rfl rfl rfl rfl (by simp [ENDTForm.extVarsLt, ha0]) (by simp [ENDTForm.extVarsLt, ha1])
    (by simp [ENDTForm.extVarsLt, hc0]) (by simp [ENDTForm.extVarsLt, hc1])
  have hwfL : posSeqWF env ⟨.ext iL :: Γ, pdecForm (.ext c₀) v (.ext c₁) :: Δ⟩ = true := by
    apply posSeqWF_mk
    · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'; rfl; exact hΓp X hX'
    · intro Y hY
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact isPosENDT_pdecForm v rfl rfl
      · exact hΔp Y hY'
    · intro X hX
      rcases List.mem_cons.mp hX with rfl | hX'
      · simp [ENDTForm.extVarsLt, hiL]
      · exact hΓe X hX'
    · intro Y hY
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact extVarsLt_pdecForm v (by simp [ENDTForm.extVarsLt, hc0])
          (by simp [ENDTForm.extVarsLt, hc1])
      · exact hΔe Y hY'
  obtain ⟨b2, jL, h2e, h2s, h2z⟩ := posBuf_push_extL b1 _ h1s hdefL hwfL List.mem_cons_self
    (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hX'))
    (fun _ h => h)
  have hwfR : posSeqWF env ⟨.ext iL :: Γ, .ext iR :: Δ⟩ = true := by
    apply posSeqWF_mk
    · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'; rfl; exact hΓp X hX'
    · intro Y hY; rcases List.mem_cons.mp hY with rfl | hY'; rfl; exact hΔp Y hY'
    · intro X hX
      rcases List.mem_cons.mp hX with rfl | hX'
      · simp [ENDTForm.extVarsLt, hiL]
      · exact hΓe X hX'
    · intro Y hY
      rcases List.mem_cons.mp hY with rfl | hY'
      · simp [ENDTForm.extVarsLt, hiR]
      · exact hΔe Y hY'
  obtain ⟨b3, jR, h3e, h3s, h3z⟩ := posBuf_push_extR b2 _ h2s hdefR hwfR List.mem_cons_self
    (fun _ h => h)
    (fun Y hY => by
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hY'))
  refine ⟨b3, jR, h1e.trans (h2e.trans h3e), h3s, ?_⟩
  simp only [BDKSeq.size, List.map_cons, List.sum_cons, pdecForm, ENDTForm.size] at h1z h2z h3z
  omega

/-- Helper: negative-threshold refutation `t^{p.drop d}_k ⊢` for ALL suffixes `d ≤ p.length` and
all `k < 0` simultaneously in polynomial DAG size `≤ 12 * (p.length + 1) ^ 2`. -/
theorem posBuf_thresh_neg_refute_suffixes {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (p : List (Fin n)) (k : Int) (hk : k < 0) :
    ∃ b' : PosELNDTBuf n env,
      b.Extends b' ∧
      (∀ d : Nat, d ≤ p.length → ∀ i, ht.idx (p.drop d) k = some i →
        ∃ idx, b'.seqAt idx = some ⟨[.ext i], []⟩) ∧
      b'.size ≤ b.size + 12 * (p.length + 1) ^ 2 := by
  have hrow : ∀ m : Nat, m ≤ p.length →
      ∃ b1 : PosELNDTBuf n env,
        b.Extends b1 ∧
        (∀ m' ≤ m, ∀ off : Nat, off ≤ p.length - m' →
          ∀ j, ht.idx (p.drop (p.length - m')) (k - (off : Int)) = some j →
            ∃ idx, b1.seqAt idx = some ⟨[.ext j], []⟩) ∧
        b1.size ≤ b.size + (m + 1) * (p.length + 1) * 12 := by
    intro m
    induction m with
    | zero =>
        intro _
        have hdrop : p.drop (p.length - 0) = [] := by
          simp only [Nat.sub_zero]; exact List.drop_of_length_le (Nat.le_refl _)
        have hloop : ∀ lim : Nat, lim ≤ p.length + 1 →
            ∃ b1 : PosELNDTBuf n env,
              b.Extends b1 ∧
              (∀ off : Nat, off < lim →
                ∀ j, ht.idx [] (k - (off : Int)) = some j →
                  ∃ idx, b1.seqAt idx = some ⟨[.ext j], []⟩) ∧
              b1.size ≤ b.size + lim * 12 := by
          intro lim
          induction lim with
          | zero =>
              intro _
              exact ⟨b, PosELNDTBuf.Extends.refl b, fun _ h => by omega, by omega⟩
          | succ s ihs =>
              intro hs
              obtain ⟨b1, h1e, h1c, h1z⟩ := ihs (Nat.le_of_succ_le hs)
              cases h0 : ht.idx [] (k - (s : Int)) with
              | none =>
                  refine ⟨b1, h1e, fun off ho j hj => ?_, by omega⟩
                  by_cases htop : off = s
                  · subst htop; rw [h0] at hj; cases hj
                  · exact h1c off (by omega) j hj
              | some j =>
                  have hdef := ht.def_nil_ne (k - (s : Int)) j (by omega) h0
                  have hwf0 : posSeqWF env ⟨[.const false], []⟩ = true := by
                    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt]
                  obtain ⟨b2, i0, h2e, h2s, h2z⟩ := posBuf_push_axFalse b1 _ hwf0 List.mem_cons_self
                  have hwf1 : posSeqWF env ⟨[.ext j], []⟩ = true := by
                    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, ht.idx_lt h0]
                  obtain ⟨b3, i1, h3e, h3s, h3z⟩ := posBuf_push_extL b2 ⟨[.ext j], []⟩ h2s hdef hwf1
                    List.mem_cons_self
                    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
                    (fun _ h => h)
                  refine ⟨b3, h1e.trans (h2e.trans h3e), fun off ho j' hj' => ?_, ?_⟩
                  · by_cases htop : off = s
                    · subst htop; rw [h0, Option.some.injEq] at hj'; subst hj'; exact ⟨i1, h3s⟩
                    · obtain ⟨idx, hidx⟩ := h1c off (by omega) j' hj'
                      exact ⟨idx, (h2e.trans h3e) _ _ hidx⟩
                  · simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
                      List.sum_nil, Nat.add_zero, ENDTForm.size] at h2z h3z; omega
        obtain ⟨b1, h1e, h1c, h1z⟩ := hloop (p.length + 1) (Nat.le_refl _)
        refine ⟨b1, h1e, fun m' hm' off ho j hj => ?_, by simpa using h1z⟩
        have hm0 : m' = 0 := by omega
        subst hm0; rw [hdrop] at hj; exact h1c off (by omega) j hj
    | succ m' ihm =>
        intro hm
        obtain ⟨b0, h0e, h0c, h0z⟩ := ihm (Nat.le_of_succ_le hm)
        set d := p.length - (m' + 1)
        have hdlt : d < p.length := by omega
        have hdrop : p.drop d = p[d] :: p.drop (p.length - m') := by
          have : d + 1 = p.length - m' := by omega
          rw [← this]; exact List.drop_eq_getElem_cons hdlt
        have hloop : ∀ lim : Nat, lim ≤ d + 1 →
            ∃ b1 : PosELNDTBuf n env,
              b0.Extends b1 ∧
              (∀ off : Nat, off < lim →
                ∀ j, ht.idx (p.drop d) (k - (off : Int)) = some j →
                  ∃ idx, b1.seqAt idx = some ⟨[.ext j], []⟩) ∧
              b1.size ≤ b0.size + lim * 12 := by
          intro lim
          induction lim with
          | zero =>
              intro _
              exact ⟨b0, PosELNDTBuf.Extends.refl b0, fun _ h => by omega, by omega⟩
          | succ s ihs =>
              intro hs
              obtain ⟨b1, h1e, h1c, h1z⟩ := ihs (Nat.le_of_succ_le hs)
              cases hj : ht.idx (p.drop d) (k - (s : Int)) with
              | none =>
                  refine ⟨b1, h1e, fun off ho j' hj' => ?_, by omega⟩
                  by_cases htop : off = s
                  · subst htop; rw [hj] at hj'; cases hj'
                  · exact h1c off (by omega) j' hj'
              | some j =>
                  rw [hdrop] at hj
                  obtain ⟨j₀, j₁, h0, h1, hdef⟩ :=
                    ht.def_cons p[d] (p.drop (p.length - m')) _ j hj
                  obtain ⟨idx0, hidx0⟩ := h0c m' (Nat.le_refl _) s (by omega) j₀ h0
                  have hsub1 : k - (s : Int) - 1 = k - ((s + 1 : Nat) : Int) := by omega
                  rw [hsub1] at h1
                  obtain ⟨idx1, hidx1⟩ := h0c m' (Nat.le_refl _) (s + 1) (by omega) j₁ h1
                  let P := pdecForm (.ext j₀) p[d] (.ext j₁)
                  have hwfP : posSeqWF env ⟨[P], []⟩ = true := by
                    simp [posSeqWF, BDKSeq.allForm, P, pdecForm, isPosENDT, ENDTForm.extVarsLt,
                      posLit, ht.idx_lt h0, ht.idx_lt h1]
                  obtain ⟨b2, iP, h2e, h2s, h2z⟩ := posBuf_push_pdecL b1 (.ext j₀) (.ext j₁) p[d]
                    ⟨[P], []⟩ (h1e _ _ hidx0) (h1e _ _ hidx1) hwfP List.mem_cons_self
                    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
                    (fun _ h => h)
                    (fun X hX => by
                      obtain rfl := List.mem_singleton.mp hX
                      exact List.mem_cons_of_mem _ List.mem_cons_self)
                    (fun _ h => h)
                  have hwfJ : posSeqWF env ⟨[.ext j], []⟩ = true := by
                    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, ht.idx_lt hj]
                  obtain ⟨b3, iJ, h3e, h3s, h3z⟩ := posBuf_push_extL b2 ⟨[.ext j], []⟩ h2s hdef hwfJ
                    List.mem_cons_self
                    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
                    (fun _ h => h)
                  refine ⟨b3, h1e.trans (h2e.trans h3e), fun off ho j' hj' => ?_, ?_⟩
                  · by_cases htop : off = s
                    · subst htop; rw [hdrop, hj, Option.some.injEq] at hj'; subst hj'; exact ⟨iJ, h3s⟩
                    · obtain ⟨idx, hidx⟩ := h1c off (by omega) j' hj'
                      exact ⟨idx, (h2e.trans h3e) _ _ hidx⟩
                  · simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
                      List.sum_nil, Nat.add_zero, P, pdecForm, ENDTForm.size] at h2z h3z; omega
        obtain ⟨b1, h1e, h1c, h1z⟩ := hloop (d + 1) (Nat.le_refl _)
        refine ⟨b1, h0e.trans h1e, fun m2 hm2 off ho j hj => ?_, ?_⟩
        · by_cases htop : m2 = m' + 1
          · subst htop; exact h1c off (by omega) j hj
          · obtain ⟨idx, hidx⟩ := h0c m2 (by omega) off ho j hj
            exact ⟨idx, h1e _ _ hidx⟩
        · have hdmul : (d + 1) * 12 ≤ (p.length + 1) * 12 := Nat.mul_le_mul_right 12 (by omega)
          have hstep : (m' + 1) * (p.length + 1) * 12 + (p.length + 1) * 12 =
              (m' + 1 + 1) * (p.length + 1) * 12 := by ring
          omega
  obtain ⟨b1, h1e, h1c, h1z⟩ := hrow p.length (Nat.le_refl _)
  refine ⟨b1, h1e, fun d hd i hi => ?_, by nlinarith only [h1z]⟩
  have heq : p.length - (p.length - d) = d := by omega
  rw [← heq] at hi
  exact h1c (p.length - d) (by omega) 0 (Nat.zero_le _) i (by simpa using hi)

/-- Helper: negative-threshold refutation `t^p_k ⊢` for ALL `k < 0` in polynomial DAG size
`≤ 12 * (p.length + 1) ^ 2` via `posBuf_thresh_neg_refute_suffixes`. -/
theorem posBuf_thresh_neg_refute {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (p : List (Fin n)) (k : Int) (i : Nat)
    (hk : k < 0) (hi : ht.idx p k = some i) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some ⟨[.ext i], []⟩ ∧
      b'.size ≤ b.size + 12 * (p.length + 1) ^ 2 := by
  obtain ⟨b1, h1e, h1c, h1z⟩ := posBuf_thresh_neg_refute_suffixes ht b p k hk
  obtain ⟨idx, hidx⟩ := h1c 0 (Nat.zero_le _) i (by simpa using hi)
  exact ⟨b1, idx, h1e, hidx, h1z⟩

/-- **Proposition 4.6(1) (Das–Delkos 2025):** Derives `⊢ t^p_0` in linear size
`≤ 20 * (p.length + 1)`. -/
theorem posBuf_prop46_1 {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (_hExt : HasAllExtIds b) :
    ∀ (p : List (Fin n)) (i : Nat), ht.idx p 0 = some i →
      ∃ (b' : PosELNDTBuf n env) (idx : Nat),
        b.Extends b' ∧ b'.seqAt idx = some ⟨[], [.ext i]⟩ ∧
        b'.size ≤ b.size + 20 * (p.length + 1) := by
  intro p
  induction p with
  | nil =>
      intro i hi
      have hdef := ht.def_nil_zero i hi
      have hilt := ht.idx_lt hi
      have hwf0 : posSeqWF env ⟨[], [.const true]⟩ = true := by
        simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt]
      obtain ⟨b1, i0, h1e, h1s, h1z⟩ := posBuf_push_axTrue b _ hwf0 List.mem_cons_self
      have hwf1 : posSeqWF env ⟨[], [.ext i]⟩ = true := by
        simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hilt]
      obtain ⟨b2, i1, h2e, h2s, h2z⟩ := posBuf_push_extR b1 ⟨[], [.ext i]⟩ h1s hdef hwf1
        List.mem_cons_self (fun _ h => h)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
      refine ⟨b2, i1, h1e.trans h2e, h2s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, ENDTForm.size] at h1z h2z; omega
  | cons q r ih =>
      intro i hi
      obtain ⟨i₀, i₁, h0, h1, hdef⟩ := ht.def_cons q r 0 i hi
      have hilt := ht.idx_lt hi; have hi0lt := ht.idx_lt h0; have hi1lt := ht.idx_lt h1
      obtain ⟨b1, j0, h1e, h1s, h1z⟩ := ih i₀ h0
      let P := pdecForm (.ext i₀) q (.ext i₁)
      have hwfP : posSeqWF env ⟨[], [P]⟩ = true := by
        simp [posSeqWF, BDKSeq.allForm, P, pdecForm, isPosENDT, ENDTForm.extVarsLt, posLit,
          hi0lt, hi1lt]
      obtain ⟨b2, jP, h2e, h2s, h2z⟩ := posBuf_push_pdecR b1 (.ext i₀) (.ext i₁) q ⟨[], [P]⟩
        h1s h1s hwfP List.mem_cons_self (fun _ h => h)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
        (fun _ h => h)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
      have hwfI : posSeqWF env ⟨[], [.ext i]⟩ = true := by
        simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hilt]
      obtain ⟨b3, jI, h3e, h3s, h3z⟩ := posBuf_push_extR b2 ⟨[], [.ext i]⟩ h2s hdef hwfI
        List.mem_cons_self (fun _ h => h)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
      refine ⟨b3, jI, h1e.trans (h2e.trans h3e), h3s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, P, pdecForm, ENDTForm.size, List.length_cons] at h2z h3z ⊢
      omega

/-- Helper: base row (`p = []`) of `Proposition 4.6(2)`. -/
private theorem posBuf_prop46_2_nil {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (k : Nat) :
    ∀ lim : Nat, lim ≤ k + 1 →
      ∃ b1 : PosELNDTBuf n env,
        b.Extends b1 ∧
        (∀ j : Nat, j < lim →
          ∀ i₁ i₀, ht.idx [] ((j + 1 : Nat) : Int) = some i₁ →
            ht.idx [] (j : Int) = some i₀ →
            ∃ idx, b1.seqAt idx = some ⟨[.ext i₁], [.ext i₀]⟩) ∧
        b1.size ≤ b.size + lim * 80 := by
  intro lim
  induction lim with
  | zero =>
      intro _
      exact ⟨b, PosELNDTBuf.Extends.refl b, (fun _ h => by omega), by omega⟩
  | succ s ihs =>
      intro hs
      obtain ⟨b1, h1e, h1c, h1z⟩ := ihs (Nat.le_of_succ_le hs)
      cases h1 : ht.idx [] ((s + 1 : Nat) : Int) with
      | none =>
          refine ⟨b1, h1e, fun j hj i₁' i₀' hi1' hi0' => ?_, by omega⟩
          by_cases htop : j = s
          · subst htop; rw [h1] at hi1'; cases hi1'
          · exact h1c j (by omega) i₁' i₀' hi1' hi0'
      | some i₁ =>
      cases h0 : ht.idx [] (s : Int) with
      | none =>
          refine ⟨b1, h1e, fun j hj i₁' i₀' hi1' hi0' => ?_, by omega⟩
          by_cases htop : j = s
          · subst htop; rw [h0] at hi0'; cases hi0'
          · exact h1c j (by omega) i₁' i₀' hi1' hi0'
      | some i₀ =>
          have hdef := ht.def_nil_ne ((s + 1 : Nat) : Int) i₁ (by omega) h1
          have hwf0 : posSeqWF env ⟨[.const false], [.ext i₀]⟩ = true := by
            simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, ht.idx_lt h0]
          obtain ⟨b2, j0, h2e, h2s, h2z⟩ := posBuf_push_axFalse b1 _ hwf0 List.mem_cons_self
          have hwf1 : posSeqWF env ⟨[.ext i₁], [.ext i₀]⟩ = true := by
            simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, ht.idx_lt h1,
              ht.idx_lt h0]
          obtain ⟨b3, j1, h3e, h3s, h3z⟩ := posBuf_push_extL b2 ⟨[.ext i₁], [.ext i₀]⟩ h2s
            hdef hwf1 List.mem_cons_self
            (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
            (fun _ h => h)
          refine ⟨b3, h1e.trans (h2e.trans h3e), fun j hj i₁' i₀' hi1' hi0' => ?_, ?_⟩
          · by_cases htop : j = s
            · subst htop; rw [h1, Option.some.injEq] at hi1'; rw [h0, Option.some.injEq] at hi0'
              subst hi1'; subst hi0'; exact ⟨j1, h3s⟩
            · obtain ⟨idx, hidx⟩ := h1c j (by omega) i₁' i₀' hi1' hi0'
              exact ⟨idx, (h2e.trans h3e) _ _ hidx⟩
          · simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, Nat.add_zero, ENDTForm.size] at h2z h3z; omega

/-- Helper: inductive row step of `Proposition 4.6(2)` from `r` to `v :: r`. -/
private theorem posBuf_prop46_2_cons {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b0 : PosELNDTBuf n env) (hExt : HasAllExtIds b0) (v : Fin n) (r : List (Fin n)) (k : Nat)
    (hprev : ∀ j : Nat, j ≤ k →
      ∀ a1 a0, ht.idx r ((j + 1 : Nat) : Int) = some a1 → ht.idx r (j : Int) = some a0 →
        ∃ idx, b0.seqAt idx = some ⟨[.ext a1], [.ext a0]⟩) :
    ∃ b2 : PosELNDTBuf n env,
      b0.Extends b2 ∧
      (∀ j : Nat, j ≤ k →
        ∀ i₁ i₀, ht.idx (v :: r) ((j + 1 : Nat) : Int) = some i₁ →
          ht.idx (v :: r) (j : Int) = some i₀ →
          ∃ idx, b2.seqAt idx = some ⟨[.ext i₁], [.ext i₀]⟩) ∧
      b2.size ≤ b0.size + 25 * (r.length + 2) + (k + 1) * 80 := by
  have hbase : ∃ b1 : PosELNDTBuf n env, b0.Extends b1 ∧
      (∀ i₁ i₀, ht.idx (v :: r) ((1 : Nat) : Int) = some i₁ →
        ht.idx (v :: r) ((0 : Nat) : Int) = some i₀ →
        ∃ idx, b1.seqAt idx = some ⟨[.ext i₁], [.ext i₀]⟩) ∧
      b1.size ≤ b0.size + 25 * (r.length + 2) := by
    cases h1 : ht.idx (v :: r) ((1 : Nat) : Int) with
    | none => exact ⟨b0, PosELNDTBuf.Extends.refl b0, (fun _ _ hi1 _ => by cases hi1), by omega⟩
    | some i₁ =>
    cases h0 : ht.idx (v :: r) ((0 : Nat) : Int) with
    | none => exact ⟨b0, PosELNDTBuf.Extends.refl b0, (fun _ _ _ hi0 => by cases hi0), by omega⟩
    | some i₀ =>
        obtain ⟨b1, j0, h1e, h1s, h1z⟩ := posBuf_prop46_1 ht b0 hExt (v :: r) i₀ h0
        have hwf : posSeqWF env ⟨[.ext i₁], [.ext i₀]⟩ = true := by
          simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, ht.idx_lt h1, ht.idx_lt h0]
        obtain ⟨b2, j1, h2e, h2s, h2z⟩ := posBuf_push_struct b1 ⟨[.ext i₁], [.ext i₀]⟩
          h1s hwf (fun _ h => by cases h) (fun _ h => h)
        refine ⟨b2, h1e.trans h2e, fun i₁' i₀' hi1' hi0' => ?_, ?_⟩
        · cases hi1'; cases hi0'; exact ⟨j1, h2s⟩
        · simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, ENDTForm.size, List.length_cons] at h1z h2z; omega
  obtain ⟨b1, h1e, h1c, h1z⟩ := hbase
  have hloop : ∀ lim : Nat, lim ≤ k + 1 →
      ∃ b2 : PosELNDTBuf n env, b1.Extends b2 ∧
        (∀ j : Nat, j < lim →
          ∀ i₁ i₀, ht.idx (v :: r) ((j + 1 : Nat) : Int) = some i₁ →
            ht.idx (v :: r) (j : Int) = some i₀ →
            ∃ idx, b2.seqAt idx = some ⟨[.ext i₁], [.ext i₀]⟩) ∧
        b2.size ≤ b1.size + lim * 80 := by
    intro lim
    induction lim with
    | zero =>
        intro _
        exact ⟨b1, PosELNDTBuf.Extends.refl b1, (fun _ h => by omega), Nat.le_add_right _ _⟩
    | succ s ihs =>
        intro hs
        obtain ⟨b2, h2e, h2c, h2z⟩ := ihs (Nat.le_of_succ_le hs)
        have hstep_le : b2.size ≤ b1.size + (s + 1) * 80 :=
          Nat.le_trans h2z (Nat.add_le_add_left (Nat.mul_le_mul_right 80 (Nat.le_succ s)) _)
        cases s with
        | zero =>
            refine ⟨b2, h2e, fun j hj i₁' i₀' hi1' hi0' => ?_, hstep_le⟩
            have hj0 : j = 0 := by omega
            subst hj0
            obtain ⟨idx, hidx⟩ := h1c i₁' i₀' hi1' hi0'
            exact ⟨idx, h2e _ _ hidx⟩
        | succ s' =>
            cases h1 : ht.idx (v :: r) ((s' + 2 : Nat) : Int) with
            | none =>
                refine ⟨b2, h2e, fun j hj i₁' i₀' hi1' hi0' => ?_, hstep_le⟩
                by_cases htop : j = s' + 1
                · subst htop; rw [h1] at hi1'; cases hi1'
                · exact h2c j (by omega) i₁' i₀' hi1' hi0'
            | some i₁ =>
            cases h0 : ht.idx (v :: r) ((s' + 1 : Nat) : Int) with
            | none =>
                refine ⟨b2, h2e, fun j hj i₁' i₀' hi1' hi0' => ?_, hstep_le⟩
                by_cases htop : j = s' + 1
                · subst htop; rw [h0] at hi0'; cases hi0'
                · exact h2c j (by omega) i₁' i₀' hi1' hi0'
            | some i₀ =>
                obtain ⟨a1, b1i, ha1, hb1, hdef1⟩ := ht.def_cons v r ((s' + 2 : Nat) : Int) i₁ h1
                obtain ⟨a0, b0i, ha0, hb0, hdef0⟩ := ht.def_cons v r ((s' + 1 : Nat) : Int) i₀ h0
                have hsubA : ((s' + 2 : Nat) : Int) - 1 = ((s' + 1 : Nat) : Int) := by omega
                have hsubB : ((s' + 1 : Nat) : Int) - 1 = (s' : Int) := by omega
                rw [hsubA] at hb1; rw [hsubB] at hb0
                obtain ⟨jA, hjA⟩ := hprev (s' + 1) (by omega) a1 a0 ha1 ha0
                obtain ⟨jB, hjB⟩ := hprev s' (by omega) b1i b0i hb1 hb0
                have he012 : b0.Extends b2 := h1e.trans h2e
                obtain ⟨b3, jR, h3e, h3s, h3z⟩ := posBuf_lift_pdec_ext b2
                  (hExt.of_extends he012) [] [] v (he012 _ _ hjA) (he012 _ _ hjB) hdef1 hdef0
                  (fun _ h => by cases h) (fun _ h => by cases h)
                  (fun _ h => by cases h) (fun _ h => by cases h)
                  (ht.idx_lt ha1) (ht.idx_lt hb1) (ht.idx_lt ha0) (ht.idx_lt hb0)
                refine ⟨b3, h2e.trans h3e, fun j hj i₁' i₀' hi1' hi0' => ?_, ?_⟩
                · by_cases htop : j = s' + 1
                  · subst htop; rw [h1, Option.some.injEq] at hi1'; rw [h0, Option.some.injEq] at hi0'
                    subst hi1'; subst hi0'; exact ⟨jR, h3s⟩
                  · obtain ⟨idx, hidx⟩ := h2c j (by omega) i₁' i₀' hi1' hi0'
                    exact ⟨idx, h3e _ _ hidx⟩
                · simp only [List.map_nil, List.sum_nil, Nat.add_zero, Nat.mul_zero, Nat.zero_add] at h3z
                  have hadd : (s' + 1) * 80 + 60 ≤ (s' + 1 + 1) * 80 := by
                    rw [Nat.add_mul, Nat.one_mul]; omega
                  exact Nat.le_trans h3z (Nat.le_trans (Nat.add_le_add_right h2z 60)
                    (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hadd _))
  obtain ⟨b2, h2e, h2c, h2z⟩ := hloop (k + 1) (Nat.le_refl _)
  exact ⟨b2, h1e.trans h2e, fun j hj => h2c j (by omega), by omega⟩

/-- **Proposition 4.6(2) (Das–Delkos 2025):** Derives `t^p_{k+1} ⊢ t^p_k` for all `k : Nat` in
polynomial DAG size `≤ 80 * (p.length + 1) * (k + 1) + 25 * (p.length + 1) ^ 2`. -/
theorem posBuf_prop46_2 {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (hExt : HasAllExtIds b)
    (p : List (Fin n)) (k : Nat)
    (_hcov : ∀ j : Nat, j ≤ k + 1 → ∃ i, ht.idx p j = some i) :
    ∃ b' : PosELNDTBuf n env,
      b.Extends b' ∧
      (∀ (d j : Nat), d ≤ p.length → j ≤ k →
        ∀ i₁ i₀, ht.idx (p.drop d) ((j + 1 : Nat) : Int) = some i₁ →
          ht.idx (p.drop d) (j : Int) = some i₀ →
          ∃ idx, b'.seqAt idx = some ⟨[.ext i₁], [.ext i₀]⟩) ∧
      b'.size ≤ b.size + 80 * (p.length + 1) * (k + 1) + 25 * (p.length + 1) ^ 2 := by
  have hmain : ∀ m : Nat, m ≤ p.length →
      ∃ b1 : PosELNDTBuf n env,
        b.Extends b1 ∧
        (∀ (m' j : Nat), m' ≤ m → j ≤ k →
          ∀ i₁ i₀, ht.idx (p.drop (p.length - m')) ((j + 1 : Nat) : Int) = some i₁ →
            ht.idx (p.drop (p.length - m')) (j : Int) = some i₀ →
            ∃ idx, b1.seqAt idx = some ⟨[.ext i₁], [.ext i₀]⟩) ∧
        b1.size ≤ b.size + (m + 1) * (80 * (k + 1) + 25 * (p.length + 1)) := by
    intro m
    induction m with
    | zero =>
        intro _
        have hdrop : p.drop (p.length - 0) = [] := by
          simp only [Nat.sub_zero]; exact List.drop_of_length_le (Nat.le_refl _)
        obtain ⟨b1, h1e, h1c, h1z⟩ := posBuf_prop46_2_nil ht b k (k + 1) (Nat.le_refl _)
        refine ⟨b1, h1e, fun m' j hm' hj i₁ i₀ hi1 hi0 => ?_, by omega⟩
        have hm0 : m' = 0 := by omega
        subst hm0; rw [hdrop] at hi1 hi0; exact h1c j (by omega) i₁ i₀ hi1 hi0
    | succ m' ihm =>
        intro hm
        obtain ⟨b0, h0e, h0c, h0z⟩ := ihm (Nat.le_of_succ_le hm)
        set d := p.length - (m' + 1)
        have hdlt : d < p.length := by omega
        have hdrop : p.drop d = p[d] :: p.drop (p.length - m') := by
          have : d + 1 = p.length - m' := by omega
          rw [← this]; exact List.drop_eq_getElem_cons hdlt
        obtain ⟨b2, h2e, h2c, h2z⟩ := posBuf_prop46_2_cons ht b0 (hExt.of_extends h0e)
          p[d] (p.drop (p.length - m')) k (fun j hj => h0c m' j (Nat.le_refl _) hj)
        refine ⟨b2, h0e.trans h2e, fun m2 j hm2 hj i₁ i₀ hi1 hi0 => ?_, ?_⟩
        · by_cases htop : m2 = m' + 1
          · subst htop; rw [hdrop] at hi1 hi0; exact h2c j hj i₁ i₀ hi1 hi0
          · obtain ⟨idx, hidx⟩ := h0c m2 j (by omega) hj i₁ i₀ hi1 hi0
            exact ⟨idx, h2e _ _ hidx⟩
        · have hrlen : (p.drop (p.length - m')).length + 2 ≤ p.length + 1 := by simp; omega
          have h25 : 25 * ((p.drop (p.length - m')).length + 2) ≤ 25 * (p.length + 1) :=
            Nat.mul_le_mul_left 25 hrlen
          have hexp : (m' + 1) * (80 * (k + 1) + 25 * (p.length + 1)) +
              (25 * (p.length + 1) + (k + 1) * 80) =
              (m' + 1 + 1) * (80 * (k + 1) + 25 * (p.length + 1)) := by ring
          omega
  obtain ⟨b1, h1e, h1c, h1z⟩ := hmain p.length (Nat.le_refl _)
  refine ⟨b1, h1e, fun d j hd hj i₁ i₀ hi1 hi0 => ?_, ?_⟩
  · have heq : p.length - (p.length - d) = d := by omega
    rw [← heq] at hi1 hi0
    exact h1c (p.length - d) j (by omega) hj i₁ i₀ hi1 hi0
  · have hexp : (p.length + 1) * (80 * (k + 1) + 25 * (p.length + 1)) =
        80 * (p.length + 1) * (k + 1) + 25 * (p.length + 1) ^ 2 := by ring
    omega

/-- Iterated `Proposition 4.6(2)`: derives `t^p_{k₂} ⊢ t^p_{k₁}` for any `k₁ ≤ k₂ : Nat` in
polynomial size. -/
theorem posBuf_prop46_2_le {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (hExt : HasAllExtIds b)
    (p : List (Fin n)) (k₁ k₂ : Nat) (hle : k₁ ≤ k₂)
    (hcov : ∀ j : Nat, j ≤ k₂ → ∃ i, ht.idx p j = some i)
    {i₂ i₁ : Nat} (h2 : ht.idx p k₂ = some i₂) (h1 : ht.idx p k₁ = some i₁) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some ⟨[.ext i₂], [.ext i₁]⟩ ∧
      b'.size ≤ b.size + 85 * (p.length + 1) * (k₂ + 1) + 25 * (p.length + 1) ^ 2 := by
  by_cases heq : k₁ = k₂
  · subst heq; rw [h2, Option.some.injEq] at h1; subst h1
    obtain ⟨idx, hidx⟩ := hExt i₂ (ht.idx_lt h2)
    exact ⟨b, idx, PosELNDTBuf.Extends.refl b, hidx, by omega⟩
  · have hk2pos : 1 ≤ k₂ := by omega
    obtain ⟨b1, h1e, h1c, h1z⟩ := posBuf_prop46_2 ht b hExt p (k₂ - 1)
      (fun j hj => hcov j (by omega))
    have hchain : ∀ s : Nat, s ≤ k₂ - k₁ →
        ∀ iS, ht.idx p ((k₁ + s : Nat) : Int) = some iS →
        ∃ (b2 : PosELNDTBuf n env) (idx : Nat),
          b1.Extends b2 ∧ b2.seqAt idx = some ⟨[.ext iS], [.ext i₁]⟩ ∧
          b2.size ≤ b1.size + 4 * s := by
      intro s
      induction s with
      | zero =>
          intro _ iS hiS
          have hS : iS = i₁ := by
            have := hiS; simp only [Nat.add_zero] at this; rw [h1, Option.some.injEq] at this
            exact this.symm
          subst iS
          obtain ⟨idx, hidx⟩ := (hExt.of_extends h1e) i₁ (ht.idx_lt h1)
          exact ⟨b1, idx, PosELNDTBuf.Extends.refl b1, hidx, by omega⟩
      | succ s' ihs =>
          intro hs iS hiS
          obtain ⟨iM, hiM⟩ := hcov (k₁ + s') (by omega)
          obtain ⟨b2, jM, h2e, h2s, h2z⟩ := ihs (Nat.le_of_succ_le hs) iM hiM
          have hstep_eq : ht.idx (p.drop 0) (((k₁ + s') + 1 : Nat) : Int) = some iS := by
            simpa [Nat.add_assoc] using hiS
          have hmid_eq : ht.idx (p.drop 0) ((k₁ + s' : Nat) : Int) = some iM := by
            simpa using hiM
          obtain ⟨jS, hjS⟩ := h1c 0 (k₁ + s') (Nat.zero_le _) (by omega) iS iM hstep_eq hmid_eq
          have hwf : posSeqWF env ⟨[.ext iS], [.ext i₁]⟩ = true := by
            simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, ht.idx_lt hiS,
              ht.idx_lt h1]
          obtain ⟨b3, jF, h3e, h3s, h3z⟩ := posBuf_push_cut b2 (.ext iM) ⟨[.ext iS], [.ext i₁]⟩
            (h2e _ _ hjS) h2s rfl (by simp [ENDTForm.extVarsLt, ht.idx_lt hiM]) hwf
            (fun _ h => h)
            (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
            (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
            (fun _ h => h)
          refine ⟨b3, jF, h2e.trans h3e, h3s, ?_⟩
          simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, ENDTForm.size] at h3z; omega
    have hadd : k₁ + (k₂ - k₁) = k₂ := by omega
    obtain ⟨b2, idx, h2e, h2s, h2z⟩ := hchain (k₂ - k₁) (Nat.le_refl _) i₂ (by rwa [hadd])
    refine ⟨b2, idx, h1e.trans h2e, h2s, ?_⟩
    have hsub : k₂ - 1 + 1 = k₂ := by omega
    have hdiff : k₂ - k₁ ≤ k₂ := Nat.sub_le k₂ k₁
    have hbound : 80 * (p.length + 1) * (k₂ - 1 + 1) + 4 * (k₂ - k₁) ≤
        85 * (p.length + 1) * (k₂ + 1) := by rw [hsub]; nlinarith only [hk2pos, hdiff]
    omega

/-- **Proposition 4.6(3) (Das–Delkos 2025):** Derives `t^p_k ⊢` whenever `p.length < k` (`k : Nat`)
in polynomial DAG size `≤ 120 * (p.length + 1) * (k + 1) + 25 * (p.length + 1) ^ 2`. -/
theorem posBuf_prop46_3 {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (hExt : HasAllExtIds b)
    (p : List (Fin n)) (k : Nat) (hgt : p.length < k)
    (hcov : ∀ j : Nat, j ≤ k → ∃ i, ht.idx p j = some i)
    {i : Nat} (hi : ht.idx p k = some i) :
    ∃ (b' : PosELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some ⟨[.ext i], []⟩ ∧
      b'.size ≤ b.size + 120 * (p.length + 1) * (k + 1) + 25 * (p.length + 1) ^ 2 := by
  have hkpos : 1 ≤ k := by omega
  obtain ⟨b1, h1e, h1c, h1z⟩ := posBuf_prop46_2 ht b hExt p (k - 1)
    (fun j hj => hcov j (by omega))
  -- Bottom-up on suffix length `m = 0 .. p.length`: at suffix `d = p.length - m`, derive
  -- `t^{p.drop d}_{k - d} ⊢` (since `k - d = k - p.length + m > m = (p.drop d).length`!).
  have hmain : ∀ m : Nat, m ≤ p.length →
      ∀ j, ht.idx (p.drop (p.length - m)) ((k - (p.length - m) : Nat) : Int) = some j →
      ∃ (b2 : PosELNDTBuf n env) (idx : Nat),
        b1.Extends b2 ∧ b2.seqAt idx = some ⟨[.ext j], []⟩ ∧
        b2.size ≤ b1.size + 15 * (m + 1) := by
    intro m
    induction m with
    | zero =>
        intro _ j hj
        have hdrop : p.drop (p.length - 0) = [] := by
          simp only [Nat.sub_zero]; exact List.drop_of_length_le (Nat.le_refl _)
        rw [hdrop] at hj
        have hne : ((k - (p.length - 0) : Nat) : Int) ≠ 0 := by omega
        have hdef := ht.def_nil_ne _ j hne hj
        have hjlt := ht.idx_lt hj
        have hwf0 : posSeqWF env ⟨[.const false], []⟩ = true := by
          simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt]
        obtain ⟨b2, i0, h2e, h2s, h2z⟩ := posBuf_push_axFalse b1 _ hwf0 List.mem_cons_self
        have hwf1 : posSeqWF env ⟨[.ext j], []⟩ = true := by
          simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hjlt]
        obtain ⟨b3, i1, h3e, h3s, h3z⟩ := posBuf_push_extL b2 ⟨[.ext j], []⟩ h2s hdef hwf1
          List.mem_cons_self
          (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
          (fun _ h => h)
        refine ⟨b3, i1, h2e.trans h3e, h3s, ?_⟩
        simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero, ENDTForm.size] at h2z h3z; omega
    | succ m' ihm =>
        intro hm j hj
        set d := p.length - (m' + 1)
        have hdlt : d < p.length := by omega
        have hdrop : p.drop d = p[d] :: p.drop (p.length - m') := by
          have : d + 1 = p.length - m' := by omega
          rw [← this]; exact List.drop_eq_getElem_cons hdlt
        rw [hdrop] at hj
        obtain ⟨j₀, j₁, h0, h1, hdef⟩ := ht.def_cons p[d] (p.drop (p.length - m')) _ j hj
        have hsub : ((k - d : Nat) : Int) - 1 = ((k - (p.length - m') : Nat) : Int) := by omega
        rw [hsub] at h1
        obtain ⟨b2, idx1, h2e, h2s, h2z⟩ := ihm (Nat.le_of_succ_le hm) j₁ h1
        have hstep_eq : ((k - (p.length - m') + 1 : Nat) : Int) = ((k - d : Nat) : Int) := by omega
        obtain ⟨idxDec, hidxDec⟩ := h1c (p.length - m') (k - (p.length - m')) (by omega) (by omega)
          j₀ j₁ (by rwa [hstep_eq]) h1
        have hjlt := ht.idx_lt hj; have hj0lt := ht.idx_lt h0; have hj1lt := ht.idx_lt h1
        have hwf0 : posSeqWF env ⟨[.ext j₀], []⟩ = true := by
          simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hj0lt]
        obtain ⟨b3, idx0, h3e, h3s, h3z⟩ := posBuf_push_cut b2 (.ext j₁) ⟨[.ext j₀], []⟩
          (h2e _ _ hidxDec) h2s rfl (by simp [ENDTForm.extVarsLt, hj1lt]) hwf0
          (fun _ h => h)
          (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
          (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
          (fun _ h => h)
        let P := pdecForm (.ext j₀) p[d] (.ext j₁)
        have hwfP : posSeqWF env ⟨[P], []⟩ = true := by
          simp [posSeqWF, BDKSeq.allForm, P, pdecForm, isPosENDT, ENDTForm.extVarsLt, posLit,
            hj0lt, hj1lt]
        obtain ⟨b4, iP, h4e, h4s, h4z⟩ := posBuf_push_pdecL b3 (.ext j₀) (.ext j₁) p[d]
          ⟨[P], []⟩ h3s (h3e _ _ h2s) hwfP List.mem_cons_self
          (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
          (fun _ h => h)
          (fun X hX => by
            obtain rfl := List.mem_singleton.mp hX
            exact List.mem_cons_of_mem _ List.mem_cons_self)
          (fun _ h => h)
        have hwfJ : posSeqWF env ⟨[.ext j], []⟩ = true := by
          simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, hjlt]
        obtain ⟨b5, iJ, h5e, h5s, h5z⟩ := posBuf_push_extL b4 ⟨[.ext j], []⟩ h4s hdef hwfJ
          List.mem_cons_self
          (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
          (fun _ h => h)
        refine ⟨b5, iJ, h2e.trans (h3e.trans (h4e.trans h5e)), h5s, ?_⟩
        simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero, P, pdecForm, ENDTForm.size] at h3z h4z h5z; omega
  have hi' : ht.idx (p.drop (p.length - p.length)) ((k - (p.length - p.length) : Nat) : Int) =
      some i := by simpa using hi
  obtain ⟨b2, idx, h2e, h2s, h2z⟩ := hmain p.length (Nat.le_refl _) i hi'
  refine ⟨b2, idx, h1e.trans h2e, h2s, ?_⟩
  have hsub : k - 1 + 1 = k := by omega
  have hbound : 80 * (p.length + 1) * (k - 1 + 1) + 15 * (p.length + 1) ≤
      120 * (p.length + 1) * (k + 1) := by rw [hsub]; nlinarith only [hkpos]
  omega

/-- Constant-size adjacent swap `t^{a :: b :: r}_k ↔ t^{b :: a :: r}_k` using `Example 3.22`
(direct positive medial) and `Corollary 3.23` (`size` overhead `≤ 1500`). -/
theorem posBuf_thresh_swap_adj {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (hExt : HasAllExtIds b)
    (p q : Fin n) (r : List (Fin n)) (k : Int) {i₁ i₂ : Nat}
    (h1 : ht.idx (p :: q :: r) k = some i₁) (h2 : ht.idx (q :: p :: r) k = some i₂) :
    ∃ (b' : PosELNDTBuf n env) (jFwd jBwd : Nat),
      b.Extends b' ∧
      b'.seqAt jFwd = some ⟨[.ext i₁], [.ext i₂]⟩ ∧
      b'.seqAt jBwd = some ⟨[.ext i₂], [.ext i₁]⟩ ∧
      b'.size ≤ b.size + 1500 := by
  -- One-directional helper, then call twice (once for `(p, q)` and once for `(q, p)`).
  have hone : ∀ (u v : Fin n) (x₁ x₂ : Nat) (buf : PosELNDTBuf n env),
      HasAllExtIds buf →
      ht.idx (u :: v :: r) k = some x₁ → ht.idx (v :: u :: r) k = some x₂ →
      ∃ (buf' : PosELNDTBuf n env) (jDir : Nat),
        buf.Extends buf' ∧ buf'.seqAt jDir = some ⟨[.ext x₁], [.ext x₂]⟩ ∧
        buf'.size ≤ buf.size + 750 := by
    intro u v x₁ x₂ buf hEx hx1 hx2
    obtain ⟨m0, m1, hm0, hm1, hdef1⟩ := ht.def_cons u (v :: r) k x₁ hx1
    obtain ⟨n0, n1, hn0, hn1, hdef2⟩ := ht.def_cons v (u :: r) k x₂ hx2
    obtain ⟨a0, b0, ha0, hb0, hdm0⟩ := ht.def_cons v r k m0 hm0
    obtain ⟨c0, d0, hc0, hd0, hdm1⟩ := ht.def_cons v r (k - 1) m1 hm1
    obtain ⟨a1, c1, ha1, hc1, hdn0⟩ := ht.def_cons u r k n0 hn0
    obtain ⟨b1, d1, hb1, hd1, hdn1⟩ := ht.def_cons u r (k - 1) n1 hn1
    -- Identify identical threshold indices (`a1 = a0`, `b1 = b0 = c0 = c1`, `d1 = d0`)!
    have hEa : a1 = a0 := by rw [ha0, Option.some.injEq] at ha1; exact ha1.symm
    have hEb : b1 = b0 := by rw [hb0, Option.some.injEq] at hb1; exact hb1.symm
    have hEc : c0 = b0 := by rw [hb0, Option.some.injEq] at hc0; exact hc0.symm
    have hEc1 : c1 = b0 := by rw [hb0, Option.some.injEq] at hc1; exact hc1.symm
    have hEd : d1 = d0 := by rw [hd0, Option.some.injEq] at hd1; exact hd1.symm
    subst a1; subst b1; subst c0; subst c1; subst d1
    have hlt_x1 := ht.idx_lt hx1; have hlt_x2 := ht.idx_lt hx2
    have hlt_m0 := ht.idx_lt hm0; have hlt_m1 := ht.idx_lt hm1
    have hlt_n0 := ht.idx_lt hn0; have hlt_n1 := ht.idx_lt hn1
    have hlt_a := ht.idx_lt ha0; have hlt_b := ht.idx_lt hb0; have hlt_d := ht.idx_lt hd0
    let A : ENDTForm n := .ext a0; let B : ENDTForm n := .ext b0; let D : ENDTForm n := .ext d0
    let L1 := pdecForm A v B; let L2 := pdecForm B v D; let LHS := pdecForm L1 u L2
    let R1 := pdecForm A u B; let R2 := pdecForm B u D; let RHS := pdecForm R1 v R2
    have hAe : A.extVarsLt env.env.defs.length = true := by simp [A, ENDTForm.extVarsLt, hlt_a]
    have hBe : B.extVarsLt env.env.defs.length = true := by simp [B, ENDTForm.extVarsLt, hlt_b]
    have hDe : D.extVarsLt env.env.defs.length = true := by simp [D, ENDTForm.extVarsLt, hlt_d]
    have hL1p : isPosENDT L1 = true := isPosENDT_pdecForm v rfl rfl
    have hL2p : isPosENDT L2 = true := isPosENDT_pdecForm v rfl rfl
    have hLHSp : isPosENDT LHS = true := isPosENDT_pdecForm u hL1p hL2p
    have hR1p : isPosENDT R1 = true := isPosENDT_pdecForm u rfl rfl
    have hR2p : isPosENDT R2 = true := isPosENDT_pdecForm u rfl rfl
    have hRHSp : isPosENDT RHS = true := isPosENDT_pdecForm v hR1p hR2p
    have hL1e : L1.extVarsLt env.env.defs.length = true := extVarsLt_pdecForm v hAe hBe
    have hL2e : L2.extVarsLt env.env.defs.length = true := extVarsLt_pdecForm v hBe hDe
    have hLHSe : LHS.extVarsLt env.env.defs.length = true := extVarsLt_pdecForm u hL1e hL2e
    have hR1e : R1.extVarsLt env.env.defs.length = true := extVarsLt_pdecForm u hAe hBe
    have hR2e : R2.extVarsLt env.env.defs.length = true := extVarsLt_pdecForm u hBe hDe
    have hRHSe : RHS.extVarsLt env.env.defs.length = true := extVarsLt_pdecForm v hR1e hR2e
    -- 1. `L1 ⊢ L1`, `L2 ⊢ L2` via `posBuf_genId_of_extIds` (size 5 each -> ≤ 350? No: `L1` is `pdec A v B`,
    --    so `L1 ⊢ L1` takes 4 steps! Wait: we only need `L1 ⊢ L1`? Actually we only need `m0 ⊢ L1`,
    --    `m1 ⊢ L2`, `R1 ⊢ n0`, `R2 ⊢ n1`! And `L1 ⊢ L1` is derived in 4 steps from `A ⊢ A`, `B ⊢ B`
    --    — OR even simpler, derive `m0 ⊢ L1` directly by `extL` on `L1 ⊢ L1`? Even better:
    --    `extL` on `L1 ⊢ L1` -> `m0 ⊢ L1`! Wait: let's just derive `L1 ⊢ L1`, `L2 ⊢ L2` directly with
    --    `pdecR`/`pdecL` (4 steps, size ≤ 30) OR use `posBuf_prop321_3/4`!)
    -- Actually `m0 ⊢ L1` is derived directly from `L1 ⊢ L1` by `extL`, and `R1 ⊢ n0` directly from
    -- `R1 ⊢ R1` by `extR`! Let's write a tiny 4-line helper for `pdec X w Y ⊢ pdec X w Y`!
    have hPdecId : ∀ (X Y : ENDTForm n) (w : Fin n) (bf : PosELNDTBuf n env) (iX iY : Nat),
        bf.seqAt iX = some ⟨[X], [X]⟩ → bf.seqAt iY = some ⟨[Y], [Y]⟩ →
        isPosENDT X = true → isPosENDT Y = true →
        X.extVarsLt env.env.defs.length = true → Y.extVarsLt env.env.defs.length = true →
        ∃ (bf' : PosELNDTBuf n env) (idx : Nat),
          bf.Extends bf' ∧ bf'.seqAt idx = some ⟨[pdecForm X w Y], [pdecForm X w Y]⟩ ∧
          bf'.size ≤ bf.size + 10 * X.size + 6 * Y.size + 16 := by
      intro X Y w bf iX iY hX hY hXp hYp hXe hYe
      obtain ⟨bf1, j3, h1e, h1s, h1z⟩ := posBuf_prop321_3 bf X Y w hX hXp hYp hXe hYe
      obtain ⟨bf2, j4, h2e, h2s, h2z⟩ := posBuf_prop321_4 bf1 X Y w (h1e _ _ hY) hXp hYp hXe hYe
      have hwf : posSeqWF env ⟨[pdecForm X w Y], [pdecForm X w Y]⟩ = true :=
        posSeqWF_pair (isPosENDT_pdecForm w hXp hYp) (isPosENDT_pdecForm w hXp hYp)
          (extVarsLt_pdecForm w hXe hYe) (extVarsLt_pdecForm w hXe hYe)
      obtain ⟨bf3, jF, h3e, h3s, h3z⟩ := posBuf_push_pdecL bf2 X Y w
        ⟨[pdecForm X w Y], [pdecForm X w Y]⟩ (h2e _ _ h1s) h2s hwf List.mem_cons_self
        (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
        (fun _ h => h)
        (fun Z hZ => by
          rcases List.mem_cons.mp hZ with rfl | hZ'
          · exact List.mem_cons_self
          · obtain rfl := List.mem_singleton.mp hZ'; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun _ h => h)
      refine ⟨bf3, jF, h1e.trans (h2e.trans h3e), h3s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, pdecForm, ENDTForm.size] at h3z; omega
    obtain ⟨idA, hidA⟩ := hEx a0 hlt_a
    obtain ⟨idB, hidB⟩ := hEx b0 hlt_b
    obtain ⟨idD, hidD⟩ := hEx d0 hlt_d
    obtain ⟨idN0, hidN0⟩ := hEx n0 hlt_n0
    obtain ⟨idN1, hidN1⟩ := hEx n1 hlt_n1
    -- `L1 ⊢ L1`, `m0 ⊢ L1`, `L2 ⊢ L2`, `m1 ⊢ L2`
    obtain ⟨bf1, jL1id, he1, hs1, hz1⟩ := hPdecId A B v buf idA idB hidA hidB rfl rfl hAe hBe
    have hwf_m0 : posSeqWF env ⟨[.ext m0], [L1]⟩ = true :=
      posSeqWF_pair rfl hL1p (by simp [ENDTForm.extVarsLt, hlt_m0]) hL1e
    obtain ⟨bf2, jm0L1, he2, hs2, hz2⟩ := posBuf_push_extL bf1 ⟨[.ext m0], [L1]⟩ hs1 hdm0 hwf_m0
      List.mem_cons_self
      (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self) (fun _ h => h)
    obtain ⟨bf3, jL2id, he3, hs3, hz3⟩ := hPdecId B D v bf2 idB idD
      ((he1.trans he2) _ _ hidB) ((he1.trans he2) _ _ hidD) rfl rfl hBe hDe
    have hwf_m1 : posSeqWF env ⟨[.ext m1], [L2]⟩ = true :=
      posSeqWF_pair rfl hL2p (by simp [ENDTForm.extVarsLt, hlt_m1]) hL2e
    obtain ⟨bf4, jm1L2, he4, hs4, hz4⟩ := posBuf_push_extL bf3 ⟨[.ext m1], [L2]⟩ hs3 hdm1 hwf_m1
      List.mem_cons_self
      (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self) (fun _ h => h)
    -- `pdec m0 u m1 ⊢ LHS` (`Cor 3.23`), then `extL` -> `x₁ ⊢ LHS`
    obtain ⟨bf5, jP1L, he5, hs5, hz5⟩ := posBuf_cor323_deepInf bf4 [] [] (.ext m0) (.ext m1) L1 L2 u
      ((he3.trans he4) _ _ hs2) hs4 ((he2.trans (he3.trans he4)) _ _ hs1) (he4 _ _ hs3)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      rfl rfl hL1p hL2p (by simp [ENDTForm.extVarsLt, hlt_m0]) (by simp [ENDTForm.extVarsLt, hlt_m1])
      hL1e hL2e
    have hwf_x1L : posSeqWF env ⟨[.ext x₁], [LHS]⟩ = true :=
      posSeqWF_pair rfl hLHSp (by simp [ENDTForm.extVarsLt, hlt_x1]) hLHSe
    obtain ⟨bf6, jx1L, he6, hs6, hz6⟩ := posBuf_push_extL bf5 ⟨[.ext x₁], [LHS]⟩ hs5 hdef1 hwf_x1L
      List.mem_cons_self
      (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self) (fun _ h => h)
    -- `LHS ⊢ RHS` via `Example 3.22`!
    have h06 : buf.Extends bf6 := he1.trans (he2.trans (he3.trans (he4.trans (he5.trans he6))))
    obtain ⟨bf7, jMed, he7, hs7, hz7⟩ := posBuf_ex322_medial_fwd bf6 A B B D u v
      (h06 _ _ hidA) (h06 _ _ hidB) (h06 _ _ hidB) (h06 _ _ hidD)
      rfl rfl rfl rfl hAe hBe hBe hDe
    -- `R1 ⊢ n0`, `R2 ⊢ n1` via `hPdecId` + `extR`
    have h07 : buf.Extends bf7 := h06.trans he7
    obtain ⟨bf8, jR1id, he8, hs8, hz8⟩ := hPdecId A B u bf7 idA idB
      (h07 _ _ hidA) (h07 _ _ hidB) rfl rfl hAe hBe
    have hwf_R1n : posSeqWF env ⟨[R1], [.ext n0]⟩ = true :=
      posSeqWF_pair hR1p rfl hR1e (by simp [ENDTForm.extVarsLt, hlt_n0])
    obtain ⟨bf9, jR1n, he9, hs9, hz9⟩ := posBuf_push_extR bf8 ⟨[R1], [.ext n0]⟩ hs8 hdn0 hwf_R1n
      List.mem_cons_self (fun _ h => h)
      (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    have h09 : buf.Extends bf9 := h07.trans (he8.trans he9)
    obtain ⟨bf10, jR2id, he10, hs10, hz10⟩ := hPdecId B D u bf9 idB idD
      (h09 _ _ hidB) (h09 _ _ hidD) rfl rfl hBe hDe
    have hwf_R2n : posSeqWF env ⟨[R2], [.ext n1]⟩ = true :=
      posSeqWF_pair hR2p rfl hR2e (by simp [ENDTForm.extVarsLt, hlt_n1])
    obtain ⟨bf11, jR2n, he11, hs11, hz11⟩ := posBuf_push_extR bf10 ⟨[R2], [.ext n1]⟩ hs10 hdn1
      hwf_R2n List.mem_cons_self (fun _ h => h)
      (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    -- `RHS ⊢ pdec n0 v n1` (`Cor 3.23`), then `extR` -> `RHS ⊢ x₂`
    have h011 : buf.Extends bf11 := h09.trans (he10.trans he11)
    obtain ⟨bf12, jRn, he12, hs12, hz12⟩ := posBuf_cor323_deepInf bf11 [] [] R1 R2 (.ext n0) (.ext n1) v
      ((he10.trans he11) _ _ hs9) hs11 (h011 _ _ hidN0) (h011 _ _ hidN1)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      hR1p hR2p rfl rfl hR1e hR2e (by simp [ENDTForm.extVarsLt, hlt_n0])
      (by simp [ENDTForm.extVarsLt, hlt_n1])
    have hwf_Rx2 : posSeqWF env ⟨[RHS], [.ext x₂]⟩ = true :=
      posSeqWF_pair hRHSp rfl hRHSe (by simp [ENDTForm.extVarsLt, hlt_x2])
    obtain ⟨bf13, jRx2, he13, hs13, hz13⟩ := posBuf_push_extR bf12 ⟨[RHS], [.ext x₂]⟩ hs12 hdef2
      hwf_Rx2 List.mem_cons_self (fun _ h => h)
      (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    -- Two cuts: `x₁ ⊢ LHS`, `LHS ⊢ RHS`, `RHS ⊢ x₂` -> `x₁ ⊢ x₂`!
    have hwf_x1R : posSeqWF env ⟨[.ext x₁], [RHS]⟩ = true :=
      posSeqWF_pair rfl hRHSp (by simp [ENDTForm.extVarsLt, hlt_x1]) hRHSe
    have h613 : bf6.Extends bf13 :=
      he7.trans (he8.trans (he9.trans (he10.trans (he11.trans (he12.trans he13)))))
    have h713 : bf7.Extends bf13 :=
      he8.trans (he9.trans (he10.trans (he11.trans (he12.trans he13))))
    obtain ⟨bf14, jx1R, he14, hs14, hz14⟩ := posBuf_push_cut bf13 LHS ⟨[.ext x₁], [RHS]⟩
      (h613 _ _ hs6) (h713 _ _ hs7) hLHSp hLHSe hwf_x1R (fun _ h => h)
      (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
      (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
      (fun _ h => h)
    have hwf_fin : posSeqWF env ⟨[.ext x₁], [.ext x₂]⟩ = true :=
      posSeqWF_pair rfl rfl (by simp [ENDTForm.extVarsLt, hlt_x1]) (by simp [ENDTForm.extVarsLt, hlt_x2])
    obtain ⟨bf15, jFin, he15, hs15, hz15⟩ := posBuf_push_cut bf14 RHS ⟨[.ext x₁], [.ext x₂]⟩
      hs14 (he14 _ _ hs13) hRHSp hRHSe hwf_fin (fun _ h => h)
      (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
      (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
      (fun _ h => h)
    refine ⟨bf15, jFin, h011.trans (he12.trans (he13.trans (he14.trans he15))), hs15, ?_⟩
    simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      LHS, RHS, L1, L2, R1, R2, A, B, D, pdecForm, ENDTForm.size] at hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8
    simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      LHS, RHS, L1, L2, R1, R2, A, B, D, pdecForm, ENDTForm.size] at hz9 hz10 hz11 hz12 hz13 hz14 hz15
    omega
  obtain ⟨b1, jF, h1e, h1s, h1z⟩ := hone p q i₁ i₂ b hExt h1 h2
  obtain ⟨b2, jB, h2e, h2s, h2z⟩ := hone q p i₂ i₁ b1 (hExt.of_extends h1e) h2 h1
  exact ⟨b2, jF, jB, h1e.trans h2e, h2e _ _ h1s, h2s, by omega⟩

/-- Intermediate variable-lists needed for pulling element `a` past prefix `p1` (`Lemma 4.7`):
all suffixes of `p1 ++ a :: p2`, `a :: p1 ++ p2`, and intermediate swap lists
`b :: a :: suf ++ p2` for `b :: suf` a suffix of `p1`. -/
def pullLists {n : Nat} (a : Fin n) (p2 : List (Fin n)) : List (Fin n) → List (List (Fin n))
  | [] => [a :: p2]
  | b :: rest => (b :: rest ++ a :: p2) :: (a :: b :: rest ++ p2) :: (b :: a :: rest ++ p2) ::
      pullLists a p2 rest

/-- Length bound on `pullLists`: at most `3 * p1.length + 1` lists, each of length
`≤ p1.length + p2.length + 1`. -/
theorem pullLists_spec {n : Nat} (a : Fin n) (p2 : List (Fin n)) :
    ∀ p1 : List (Fin n),
      (pullLists a p2 p1).length = 3 * p1.length + 1 ∧
      (∀ l ∈ pullLists a p2 p1, l.length ≤ p1.length + p2.length + 1) ∧
      (∀ d : Nat, d ≤ p1.length →
        (p1.drop d ++ a :: p2) ∈ pullLists a p2 p1 ∧
        (a :: (p1.drop d ++ p2)) ∈ pullLists a p2 p1) ∧
      (∀ (d : Nat) (hd : d < p1.length),
        (p1[d] :: a :: (p1.drop (d + 1) ++ p2)) ∈ pullLists a p2 p1) := by
  intro p1
  induction p1 with
  | nil =>
      refine ⟨rfl, (fun l hl => by obtain rfl := List.mem_singleton.mp hl; simp),
        (fun d hd => by simp at hd; subst hd; simp [pullLists]),
        (fun d hd => by simp at hd)⟩
  | cons b rest ih =>
      obtain ⟨hlen, hmax, hmem, hmid⟩ := ih
      refine ⟨by simp [pullLists, hlen]; omega, fun l hl => ?_, fun d hd => ?_, fun d hd => ?_⟩
      · simp only [pullLists, List.mem_cons] at hl
        rcases hl with rfl | rfl | rfl | hl'
        · simp; omega
        · simp
        · simp
        · have := hmax l hl'; simp; omega
      · cases d with
        | zero =>
            simp only [List.drop_zero, pullLists, List.cons_append]
            exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        | succ d' =>
            simp only [List.drop_succ_cons, pullLists]
            obtain ⟨h1, h2⟩ := hmem d' (by simp at hd; omega)
            exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)),
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2))⟩
      · cases d with
        | zero =>
            simp only [List.getElem_cons_zero, Nat.zero_add, List.drop_succ_cons, List.drop_zero,
              pullLists]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        | succ d' =>
            simp only [List.getElem_cons_succ, List.drop_succ_cons, pullLists]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (hmid d' (by simp at hd; omega))))

/-- **Lemma 4.7 (Das–Delkos 2025 — Generalized Case Analysis / Pull-to-Front):**
Given `pullLists a p2 p1` allocated on `[k - p1.length, k]`, derives BOTH
`t^{p1 ++ a :: p2}_k ⊢ t^{a :: (p1 ++ p2)}_k` AND `t^{a :: (p1 ++ p2)}_k ⊢ t^{p1 ++ a :: p2}_k`
via a bottom-up 2D DAG table in polynomial size `≤ 1500 * (p1.length + 1) ^ 2`. -/
theorem posBuf_lemma47_pull {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (hExt : HasAllExtIds b)
    (p1 p2 : List (Fin n)) (a : Fin n) (k : Int)
    (hcov : ∀ l ∈ pullLists a p2 p1, ∀ off : Nat, off ≤ p1.length →
      ∃ i, ht.idx l (k - (off : Int)) = some i)
    {i₁ i₂ : Nat}
    (h1 : ht.idx (p1 ++ a :: p2) k = some i₁) (h2 : ht.idx (a :: (p1 ++ p2)) k = some i₂) :
    ∃ (b' : PosELNDTBuf n env) (jFwd jBwd : Nat),
      b.Extends b' ∧
      b'.seqAt jFwd = some ⟨[.ext i₁], [.ext i₂]⟩ ∧
      b'.seqAt jBwd = some ⟨[.ext i₂], [.ext i₁]⟩ ∧
      b'.size ≤ b.size + 1800 * (p1.length + 1) ^ 2 := by
  have hps := pullLists_spec a p2 p1
  have hmain : ∀ m : Nat, m ≤ p1.length →
      ∃ b1 : PosELNDTBuf n env,
        b.Extends b1 ∧
        (∀ off : Nat, off ≤ p1.length - m →
          ∀ x₁ x₂,
            ht.idx (p1.drop (p1.length - m) ++ a :: p2) (k - (off : Int)) = some x₁ →
            ht.idx (a :: (p1.drop (p1.length - m) ++ p2)) (k - (off : Int)) = some x₂ →
            ∃ jF jB, b1.seqAt jF = some ⟨[.ext x₁], [.ext x₂]⟩ ∧
              b1.seqAt jB = some ⟨[.ext x₂], [.ext x₁]⟩) ∧
        b1.size ≤ b.size + m * (p1.length + 1) * 1800 := by
    intro m
    induction m with
    | zero =>
        intro _
        have hdrop : p1.drop (p1.length - 0) = [] := by
          simp only [Nat.sub_zero]; exact List.drop_of_length_le (Nat.le_refl _)
        refine ⟨b, PosELNDTBuf.Extends.refl b, fun off _ x₁ x₂ hx1 hx2 => ?_, by omega⟩
        simp only [hdrop, List.nil_append] at hx1 hx2
        rw [hx1, Option.some.injEq] at hx2; subst hx2
        obtain ⟨idx, hidx⟩ := hExt x₁ (ht.idx_lt hx1)
        exact ⟨idx, idx, hidx, hidx⟩
    | succ m' ihm =>
        intro hm
        obtain ⟨b0, h0e, h0c, h0z⟩ := ihm (Nat.le_of_succ_le hm)
        set d := p1.length - (m' + 1)
        have hdlt : d < p1.length := by omega
        have hd1 : d + 1 = p1.length - m' := by omega
        have hdrop : p1.drop d = p1[d] :: p1.drop (p1.length - m') := by
          rw [← hd1]; exact List.drop_eq_getElem_cons hdlt
        have hloop : ∀ lim : Nat, lim ≤ d + 1 →
            ∃ b1 : PosELNDTBuf n env,
              b0.Extends b1 ∧
              (∀ off : Nat, off < lim →
                ∀ x₁ x₂,
                  ht.idx (p1.drop d ++ a :: p2) (k - (off : Int)) = some x₁ →
                  ht.idx (a :: (p1.drop d ++ p2)) (k - (off : Int)) = some x₂ →
                  ∃ jF jB, b1.seqAt jF = some ⟨[.ext x₁], [.ext x₂]⟩ ∧
                    b1.seqAt jB = some ⟨[.ext x₂], [.ext x₁]⟩) ∧
              b1.size ≤ b0.size + lim * 1800 := by
          intro lim
          induction lim with
          | zero =>
              intro _
              exact ⟨b0, PosELNDTBuf.Extends.refl b0, fun _ h => by omega, by omega⟩
          | succ s ihs =>
              intro hs
              obtain ⟨b1, h1e, h1c, h1z⟩ := ihs (Nat.le_of_succ_le hs)
              obtain ⟨x₁, hx1⟩ := hcov _ (hps.2.2.1 d (by omega)).1 s (by omega)
              obtain ⟨x₂, hx2⟩ := hcov _ (hps.2.2.1 d (by omega)).2 s (by omega)
              obtain ⟨xm, hxm⟩ := hcov _ (hps.2.2.2 d hdlt) s (by omega)
              rw [hdrop, List.cons_append] at hx1 hx2
              rw [hd1] at hxm
              obtain ⟨u0, u1, hu0, hu1, hdef1⟩ := ht.def_cons p1[d] _ _ x₁ hx1
              obtain ⟨v0, v1, hv0, hv1, hdefm⟩ := ht.def_cons p1[d] _ _ xm hxm
              have hsub1 : k - (s : Int) - 1 = k - ((s + 1 : Nat) : Int) := by omega
              rw [hsub1] at hu1 hv1
              obtain ⟨j0F, j0B, h0F, h0B⟩ := h0c s (by omega) u0 v0 hu0 hv0
              obtain ⟨j1F, j1B, h1F, h1B⟩ := h0c (s + 1) (by omega) u1 v1 hu1 hv1
              have hExt1 := hExt.of_extends (h0e.trans h1e)
              obtain ⟨b2, jRF, h2e, h2s, h2z⟩ := posBuf_lift_pdec_ext b1 hExt1 [] [] p1[d]
                (h1e _ _ h0F) (h1e _ _ h1F) hdef1 hdefm
                (fun _ h => by cases h) (fun _ h => by cases h)
                (fun _ h => by cases h) (fun _ h => by cases h)
                (ht.idx_lt hu0) (ht.idx_lt hu1) (ht.idx_lt hv0) (ht.idx_lt hv1)
              obtain ⟨b3, jRB, h3e, h3s, h3z⟩ := posBuf_lift_pdec_ext b2 (hExt1.of_extends h2e)
                [] [] p1[d] ((h1e.trans h2e) _ _ h0B) ((h1e.trans h2e) _ _ h1B) hdefm hdef1
                (fun _ h => by cases h) (fun _ h => by cases h)
                (fun _ h => by cases h) (fun _ h => by cases h)
                (ht.idx_lt hv0) (ht.idx_lt hv1) (ht.idx_lt hu0) (ht.idx_lt hu1)
              obtain ⟨b4, jSF, jSB, h4e, h4F, h4B, h4z⟩ := posBuf_thresh_swap_adj ht b3
                (hExt1.of_extends (h2e.trans h3e)) p1[d] a (p1.drop (p1.length - m') ++ p2)
                (k - (s : Int)) hxm hx2
              have hwfFF : posSeqWF env ⟨[.ext x₁], [.ext x₂]⟩ = true :=
                posSeqWF_pair rfl rfl (by simp [ENDTForm.extVarsLt, ht.idx_lt hx1])
                  (by simp [ENDTForm.extVarsLt, ht.idx_lt hx2])
              obtain ⟨b5, jFF, h5e, h5s, h5z⟩ := posBuf_push_cut b4 (.ext xm) ⟨[.ext x₁], [.ext x₂]⟩
                ((h3e.trans h4e) _ _ h2s) h4F rfl (by simp [ENDTForm.extVarsLt, ht.idx_lt hxm])
                hwfFF (fun _ h => h)
                (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
                (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
                (fun _ h => h)
              have hwfBB : posSeqWF env ⟨[.ext x₂], [.ext x₁]⟩ = true :=
                posSeqWF_pair rfl rfl (by simp [ENDTForm.extVarsLt, ht.idx_lt hx2])
                  (by simp [ENDTForm.extVarsLt, ht.idx_lt hx1])
              obtain ⟨b6, jBB, h6e, h6s, h6z⟩ := posBuf_push_cut b5 (.ext xm) ⟨[.ext x₂], [.ext x₁]⟩
                (h5e _ _ h4B) ((h4e.trans h5e) _ _ h3s) rfl
                (by simp [ENDTForm.extVarsLt, ht.idx_lt hxm]) hwfBB (fun _ h => h)
                (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
                (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
                (fun _ h => h)
              have he16 : b1.Extends b6 := h2e.trans (h3e.trans (h4e.trans (h5e.trans h6e)))
              refine ⟨b6, h1e.trans he16, fun off ho x₁' x₂' hx1' hx2' => ?_, ?_⟩
              · by_cases htop : off = s
                · subst htop; rw [hdrop, List.cons_append, hx1, Option.some.injEq] at hx1'
                  rw [hdrop, List.cons_append, hx2, Option.some.injEq] at hx2'
                  subst hx1'; subst hx2'; exact ⟨jFF, jBB, h6e _ _ h5s, h6s⟩
                · obtain ⟨jF', jB', hF', hB'⟩ := h1c off (by omega) x₁' x₂' hx1' hx2'
                  exact ⟨jF', jB', he16 _ _ hF', he16 _ _ hB'⟩
              · simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  Nat.add_zero, ENDTForm.size] at h2z h3z h4z h5z h6z; omega
        obtain ⟨b1, h1e, h1c, h1z⟩ := hloop (d + 1) (Nat.le_refl _)
        refine ⟨b1, h0e.trans h1e, fun off ho => h1c off (by omega), ?_⟩
        have hdmul : (d + 1) * 1800 ≤ (p1.length + 1) * 1800 := Nat.mul_le_mul_right 1800 (by omega)
        have hstep : m' * (p1.length + 1) * 1800 + (p1.length + 1) * 1800 =
            (m' + 1) * (p1.length + 1) * 1800 := by ring
        omega
  obtain ⟨b1, h1e, h1c, h1z⟩ := hmain p1.length (Nat.le_refl _)
  have hsub0 : p1.length - p1.length = 0 := Nat.sub_self _
  rw [hsub0, List.drop_zero] at h1c
  obtain ⟨jF, jB, hF, hB⟩ := h1c 0 (Nat.le_refl 0) i₁ i₂ (by simpa using h1) (by simpa using h2)
  exact ⟨b1, jF, jB, h1e, hF, hB, by nlinarith only [h1z]⟩

/-- Find first split `xs = pre ++ a :: suf` for `a ∈ xs` (constructive helper for `Theorem 4.8`). -/
def splitAtElem {α : Type} [DecidableEq α] (a : α) :
    List α → Option (List α × List α)
  | [] => none
  | x :: xs =>
      if x = a then some ([], xs)
      else match splitAtElem a xs with
        | none => none
        | some (pre, suf) => some (x :: pre, suf)

/-- Specification of `splitAtElem`: succeeds iff `a ∈ xs`, returning `pre, suf` with
`xs = pre ++ a :: suf`. -/
theorem splitAtElem_spec {α : Type} [DecidableEq α] (a : α) :
    ∀ xs : List α, a ∈ xs → ∃ pre suf, splitAtElem a xs = some (pre, suf) ∧ xs = pre ++ a :: suf
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [splitAtElem]
      by_cases hxa : x = a
      · subst hxa; exact ⟨[], xs, by simp, rfl⟩
      · have hmem : a ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm hxa)
        obtain ⟨pre, suf, hsp, heq⟩ := splitAtElem_spec a xs hmem
        exact ⟨x :: pre, suf, by simp [hxa, hsp], by simp [heq]⟩

/-- Construct an explicit pull-to-front step list `List (List (Fin n) × Fin n × List (Fin n))`
transforming `p` into `q` in at most `q.length` pulls (`Theorem 4.8`). -/
def buildPermPulls {n : Nat} :
    List (Fin n) → List (Fin n) → List (Fin n) →
    List (List (Fin n) × Fin n × List (Fin n))
  | _, _, [] => []
  | placed, rem, target :: rest =>
      match splitAtElem target rem with
      | none => []
      | some (pre, suf) =>
          (placed ++ pre, target, suf) ::
            buildPermPulls (target :: placed) (pre ++ suf) rest

/-- Intermediate lists needed by all pulls in a pull chain. -/
def permPullChainLists {n : Nat} :
    List (List (Fin n) × Fin n × List (Fin n)) → List (List (Fin n))
  | [] => []
  | (p1, a, p2) :: rest => pullLists a p2 p1 ++ permPullChainLists rest

/-- Helper relating a pull chain to start/end lists and proving exact length bounds. -/
theorem buildPermPulls_spec {n : Nat} :
    ∀ (targets placed rem : List (Fin n)),
      rem.Perm targets →
      let chain := buildPermPulls placed rem targets
      chain.length = targets.length ∧
      (∀ t ∈ chain, t.1.length + t.2.2.length + 1 = placed.length + rem.length) ∧
      (∀ l ∈ permPullChainLists chain, l.length ≤ placed.length + rem.length) ∧
      (permPullChainLists chain).length ≤ targets.length * (3 * (placed.length + rem.length) + 1) := by
  intro targets
  induction targets with
  | nil =>
      intro placed rem _
      exact ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h),
        by simp [buildPermPulls, permPullChainLists]⟩
  | cons a rest ih =>
      intro placed rem hperm
      have ha : a ∈ rem := hperm.mem_iff.mpr List.mem_cons_self
      obtain ⟨pre, suf, hsp, hrem⟩ := splitAtElem_spec a rem ha
      have hperm' : (pre ++ suf).Perm rest := by
        have h1 : (a :: (pre ++ suf)).Perm (a :: rest) := by
          refine List.Perm.trans ?_ hperm
          rw [hrem]; exact List.perm_middle.symm
        exact (List.perm_cons a).mp h1
      have ih' := ih (a :: placed) (pre ++ suf) hperm'
      have hlen_eq : (a :: placed).length + (pre ++ suf).length = placed.length + rem.length := by
        rw [hrem]; simp; omega
      have hpull := pullLists_spec a suf (placed ++ pre)
      dsimp only [buildPermPulls]
      rw [hsp]
      refine ⟨by simp [ih'.1], fun t ht => ?_, fun l hl => ?_, ?_⟩
      · rcases List.mem_cons.mp ht with rfl | ht'
        · rw [hrem]; simp; omega
        · rw [ih'.2.1 t ht', hlen_eq]
      · simp only [permPullChainLists, List.mem_append] at hl
        rcases hl with hl1 | hl2
        · have := hpull.2.1 l hl1; rw [hrem]; simp at this ⊢; omega
        · have := ih'.2.2.1 l hl2; omega
      · simp only [permPullChainLists, List.length_append, List.length_cons]
        have h1 : (pullLists a suf (placed ++ pre)).length ≤ 3 * (placed.length + rem.length) + 1 := by
          rw [hpull.1, hrem]; simp
        have h2 := ih'.2.2.2
        rw [hlen_eq] at h2
        rw [Nat.add_mul, Nat.one_mul]; omega

/-- Proof chaining a pull-sequence `buildPermPulls` into bidirectional `eLNDT+` equivalences
`t^{placed ++ rem}_k ↔ t^{targets.reverse ++ placed}_k`. -/
private theorem posBuf_permPulls_chain {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (hExt : HasAllExtIds b) (L : Nat) (k : Int) :
    ∀ (targets placed rem : List (Fin n)),
      rem.Perm targets → placed.length + rem.length ≤ L →
      (∀ l ∈ permPullChainLists (buildPermPulls placed rem targets),
        ∀ off : Nat, off ≤ L → ∃ i, ht.idx l (k - (off : Int)) = some i) →
      ∀ iStart iEnd,
        ht.idx (placed ++ rem) k = some iStart →
        ht.idx (targets.reverse ++ placed) k = some iEnd →
        ∃ (b' : PosELNDTBuf n env) (jF jB : Nat),
          b.Extends b' ∧
          b'.seqAt jF = some ⟨[.ext iStart], [.ext iEnd]⟩ ∧
          b'.seqAt jB = some ⟨[.ext iEnd], [.ext iStart]⟩ ∧
          b'.size ≤ b.size + targets.length * (1810 * (L + 1) ^ 2) := by
  intro targets
  induction targets generalizing b with
  | nil =>
      intro placed rem hperm _ _ iStart iEnd hS hE
      have hrem : rem = [] := hperm.symm.nil_eq.symm
      subst hrem; simp only [List.append_nil, List.reverse_nil, List.nil_append] at hS hE
      rw [hS, Option.some.injEq] at hE; subst hE
      obtain ⟨idx, hidx⟩ := hExt iStart (ht.idx_lt hS)
      exact ⟨b, idx, idx, PosELNDTBuf.Extends.refl b, hidx, hidx, by simp⟩
  | cons a rest ih =>
      intro placed rem hperm hL hcov iStart iEnd hS hE
      have ha : a ∈ rem := hperm.mem_iff.mpr List.mem_cons_self
      obtain ⟨pre, suf, hsp, hrem⟩ := splitAtElem_spec a rem ha
      have hperm' : (pre ++ suf).Perm rest := by
        have h1 : (a :: (pre ++ suf)).Perm (a :: rest) := by
          refine List.Perm.trans ?_ hperm; rw [hrem]; exact List.perm_middle.symm
        exact (List.perm_cons a).mp h1
      have hchain_eq : buildPermPulls placed rem (a :: rest) =
          (placed ++ pre, a, suf) :: buildPermPulls (a :: placed) (pre ++ suf) rest := by
        dsimp only [buildPermPulls]; rw [hsp]
      have hlists_eq : permPullChainLists (buildPermPulls placed rem (a :: rest)) =
          pullLists a suf (placed ++ pre) ++
            permPullChainLists (buildPermPulls (a :: placed) (pre ++ suf) rest) := by
        rw [hchain_eq]; rfl
      have hp1len : (placed ++ pre).length ≤ L := by rw [hrem] at hL; simp at hL ⊢; omega
      have hstart_eq : placed ++ rem = (placed ++ pre) ++ a :: suf := by
        rw [hrem, List.append_assoc]
      have hmid_eq : (a :: placed) ++ (pre ++ suf) = a :: ((placed ++ pre) ++ suf) := by
        simp [List.append_assoc]
      have hmid_mem : a :: ((placed ++ pre) ++ suf) ∈ pullLists a suf (placed ++ pre) := by
        have := (pullLists_spec a suf (placed ++ pre)).2.2.1 0 (Nat.zero_le _)
        simpa using this.2
      obtain ⟨iMid, hiMid⟩ := hcov _ (by rw [hlists_eq]; exact List.mem_append_left _ hmid_mem)
        0 (Nat.zero_le _)
      have hiMid' : ht.idx (a :: ((placed ++ pre) ++ suf)) k = some iMid := by simpa using hiMid
      obtain ⟨b1, j1F, j1B, h1e, h1F, h1B, h1z⟩ := posBuf_lemma47_pull ht b hExt
        (placed ++ pre) suf a k
        (fun l hl off hoff => hcov l (by rw [hlists_eq]; exact List.mem_append_left _ hl)
          off (Nat.le_trans hoff hp1len))
        (by rwa [← hstart_eq]) hiMid'
      have hEnd_eq : (a :: rest).reverse ++ placed = rest.reverse ++ (a :: placed) := by
        simp [List.reverse_cons, List.append_assoc]
      obtain ⟨b2, j2F, j2B, h2e, h2F, h2B, h2z⟩ := ih b1 (hExt.of_extends h1e)
        (a :: placed) (pre ++ suf) hperm' (by rw [hrem] at hL; simp at hL ⊢; omega)
        (fun l hl off hoff => hcov l (by rw [hlists_eq]; exact List.mem_append_right _ hl) off hoff)
        iMid iEnd (by rwa [hmid_eq]) (by rwa [← hEnd_eq])
      have hwfF : posSeqWF env ⟨[.ext iStart], [.ext iEnd]⟩ = true :=
        posSeqWF_pair rfl rfl (by simp [ENDTForm.extVarsLt, ht.idx_lt hS])
          (by simp [ENDTForm.extVarsLt, ht.idx_lt hE])
      obtain ⟨b3, jF, h3e, h3s, h3z⟩ := posBuf_push_cut b2 (.ext iMid) ⟨[.ext iStart], [.ext iEnd]⟩
        (h2e _ _ h1F) h2F rfl (by simp [ENDTForm.extVarsLt, ht.idx_lt hiMid']) hwfF (fun _ h => h)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
        (fun _ h => h)
      have hwfB : posSeqWF env ⟨[.ext iEnd], [.ext iStart]⟩ = true :=
        posSeqWF_pair rfl rfl (by simp [ENDTForm.extVarsLt, ht.idx_lt hE])
          (by simp [ENDTForm.extVarsLt, ht.idx_lt hS])
      obtain ⟨b4, jB, h4e, h4s, h4z⟩ := posBuf_push_cut b3 (.ext iMid) ⟨[.ext iEnd], [.ext iStart]⟩
        (h3e _ _ h2B) ((h2e.trans h3e) _ _ h1B) rfl
        (by simp [ENDTForm.extVarsLt, ht.idx_lt hiMid']) hwfB (fun _ h => h)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
        (fun _ h => h)
      refine ⟨b4, jF, jB, h1e.trans (h2e.trans (h3e.trans h4e)), h4e _ _ h3s, h4s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        ENDTForm.size, List.length_cons] at h3z h4z ⊢
      have hsq : (placed ++ pre).length + 1 ≤ L + 1 := by omega
      have hsq2 : 1800 * ((placed ++ pre).length + 1) ^ 2 + 6 ≤ 1810 * (L + 1) ^ 2 := by
        nlinarith only [hsq]
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- **Theorem 4.8 (Das–Delkos 2025 — Permutation Symmetry):**
For any permutation `p.Perm q` and threshold `k : Int`, derives BOTH `t^p_k ⊢ t^q_k` and
`t^q_k ⊢ t^p_k` in polynomial size `≤ p.length * (1810 * (p.length + 1) ^ 2)` over any
`HasThresh` containing `permPullChainLists (buildPermPulls [] p q.reverse)` on `[k - p.length, k]`. -/
theorem posBuf_thm48_perm {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (hExt : HasAllExtIds b)
    (p q : List (Fin n)) (hperm : p.Perm q) (k : Int)
    (hcov : ∀ l ∈ permPullChainLists (buildPermPulls [] p q.reverse),
      ∀ off : Nat, off ≤ p.length → ∃ i, ht.idx l (k - (off : Int)) = some i)
    {iP iQ : Nat} (hP : ht.idx p k = some iP) (hQ : ht.idx q k = some iQ) :
    ∃ (b' : PosELNDTBuf n env) (jF jB : Nat),
      b.Extends b' ∧
      b'.seqAt jF = some ⟨[.ext iP], [.ext iQ]⟩ ∧
      b'.seqAt jB = some ⟨[.ext iQ], [.ext iP]⟩ ∧
      b'.size ≤ b.size + p.length * (1810 * (p.length + 1) ^ 2) := by
  have hpr : p.Perm q.reverse := hperm.trans (List.reverse_perm q).symm
  have hlen : q.reverse.length = p.length := by rw [List.length_reverse, hperm.length_eq]
  obtain ⟨b', jF, jB, he, hF, hB, hz⟩ := posBuf_permPulls_chain ht b hExt p.length k q.reverse [] p
    hpr (by simp) hcov iP iQ (by simpa using hP) (by simpa using hQ)
  rw [hlen] at hz
  exact ⟨b', jF, jB, he, hF, hB, hz⟩

end PNP.PositiveThresholdCountingCore
