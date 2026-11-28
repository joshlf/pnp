/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Binary Propositional Formulas, DAG vs. Tree-Like Frege, and Krajíček's `TreeFrege ≡_p DAGFrege`

This module formalizes binary propositional formulas (`BForm`), exact formula size and depth
(`bSize`, `bDepth`), line-based DAG Frege proofs (`DAGFregeProof`), and tree-like Frege proofs
(`TreeFregeProof`), and establishes Krajíček's (1994/1995, Theorem 4.4.8) polynomial equivalence
between tree-like and DAG Frege (`TreeFrege ≡_p DAGFrege`) constructively without
`Classical.choice`.

## Main Components

1. **Binary Propositional Formulas (`Section 1`):**
   - `BForm` over `{var, bot, top, neg, and, or, imp}` with exact node-count `bSize ≥ 1`,
     connective depth `bDepth`, Boolean semantics `bEval`, biconditional `iff`, and
     if-then-else `iteForm`.
2. **Hilbert-Style Frege System: `TreeFregeProof` & `DAGFregeProof` (`Section 2`):**
   - Complete 13-schema Hilbert Frege axiom basis `FregeAxiom` with soundness (`FregeAxiom.eval_true`).
   - Tree-like Frege proofs `TreeFregeProof φ` (zero line reuse; every subproof counted afresh in
     `treeSize`) and DAG Frege proofs `DAGFregeProof φ` (arbitrary line reuse via Modus Ponens),
     together with `treeFrege_sound`, `dagFrege_sound`, an incremental `DAGBuilder`, and the
     linear-size forward simulation `dagFrege_p_simulates_treeFrege`.
3. **Constructive Tree-Like Hilbert Frege Toolkit (`Section 3`):**
   - Directly typed `TreeFregeProof` combinators (`tfId`, `tfSyl`, `tfMP_under`, `tfAndI_under`,
     `tfCaseSplit`, `tfIff*`, `tfCong*`, and `iteForm` case-split/composition/congruence algebra)
     carrying explicit linear `treeSize` and additive `O(1)` `treeMaxDepth` bounds.
4. **Binary-Counter Balanced Conjunction `BalForest` & `balAnd` (`Section 4`):**
   - Balanced conjunction forest `BalForest` and `balAnd : List BForm → BForm` with logarithmic
     depth overhead `≤ 2 * Nat.log2 (L.length + 1) + maxDepth L + 2`, linear formula size
     `≤ 2 * ∑ bSize + 1`, and `O(log |L| · S)` tree-like projection (`treeFrege_balAnd_proj`) and
     incremental extension (`treeFrege_balAnd_intro`).
5. **Krajíček (1994) Theorem 4.4.8 (`Section 5`):**
   - Explicit compiler `dagToTreeFrege : DAGFregeProof φ → TreeFregeProof φ` maintaining a single
     tree-like proof of the balanced prefix conjunction `P_k` using each `P_{k-1}` exactly once,
     proving `treeFrege_p_simulates_dagFrege` (`treeSize ≤ C * (dagSize + 1) ^ 3`),
     `dagToTreeFrege_depth_le` (preserving `O(log S)` depth), and `treeFrege_p_equiv_dagFrege`.
-/

namespace PNP.FregeTreeAndDepth

/-! ## Section 1: Binary Propositional Formulas (`BForm`), Exact Size, Depth & Semantics -/

/-- Binary propositional formulas over variables, constants `⊥`/`⊤`, negation, conjunction,
disjunction, and implication. -/
inductive BForm where
  | var (n : Nat)
  | bot
  | top
  | neg (φ : BForm)
  | and (φ ψ : BForm)
  | or (φ ψ : BForm)
  | imp (φ ψ : BForm)
  deriving DecidableEq, Repr

/-- Exact AST node count of a binary propositional formula (`≥ 1`). -/
def BForm.bSize : BForm → Nat
  | .var _ => 1
  | .bot => 1
  | .top => 1
  | .neg φ => φ.bSize + 1
  | .and φ ψ => φ.bSize + ψ.bSize + 1
  | .or φ ψ => φ.bSize + ψ.bSize + 1
  | .imp φ ψ => φ.bSize + ψ.bSize + 1

/-- Exact connective nesting depth of a binary propositional formula (`0` on atoms). -/
def BForm.bDepth : BForm → Nat
  | .var _ => 0
  | .bot => 0
  | .top => 0
  | .neg φ => φ.bDepth + 1
  | .and φ ψ => max φ.bDepth ψ.bDepth + 1
  | .or φ ψ => max φ.bDepth ψ.bDepth + 1
  | .imp φ ψ => max φ.bDepth ψ.bDepth + 1

/-- Standard Boolean truth evaluation of a `BForm` under truth assignment `ρ`. -/
def BForm.bEval (ρ : Nat → Bool) : BForm → Bool
  | .var n => ρ n
  | .bot => false
  | .top => true
  | .neg φ => !(φ.bEval ρ)
  | .and φ ψ => (φ.bEval ρ) && (ψ.bEval ρ)
  | .or φ ψ => (φ.bEval ρ) || (ψ.bEval ρ)
  | .imp φ ψ => (!(φ.bEval ρ)) || (ψ.bEval ρ)

/-- Every binary propositional formula has strictly positive size `1 ≤ φ.bSize`. -/
theorem BForm.bSize_pos : ∀ φ : BForm, 1 ≤ φ.bSize
  | .var _ | .bot | .top => Nat.le_refl 1
  | .neg φ => by dsimp only [BForm.bSize]; have := φ.bSize_pos; omega
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [BForm.bSize]; have := φ.bSize_pos; have := ψ.bSize_pos; omega

/-- The connective depth of every `BForm` is strictly less than its AST node count. -/
theorem BForm.bDepth_lt_bSize : ∀ φ : BForm, φ.bDepth < φ.bSize
  | .var _ | .bot | .top => Nat.zero_lt_one
  | .neg φ => by dsimp only [BForm.bDepth, BForm.bSize]; have := φ.bDepth_lt_bSize; omega
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [BForm.bDepth, BForm.bSize]
      have h1 := φ.bDepth_lt_bSize
      have h2 := ψ.bDepth_lt_bSize
      have h3 := φ.bSize_pos
      have h4 := ψ.bSize_pos
      omega

/-- Biconditional `(φ → ψ) ∧ (ψ → φ)`. -/
def BForm.iff (φ ψ : BForm) : BForm :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Boolean evaluation of `φ.iff ψ` agrees with `φ.bEval ρ == ψ.bEval ρ`. -/
theorem BForm.bEval_iff (ρ : Nat → Bool) (φ ψ : BForm) :
    (φ.iff ψ).bEval ρ = (φ.bEval ρ == ψ.bEval ρ) := by
  dsimp only [BForm.iff, BForm.bEval]
  cases φ.bEval ρ <;> cases ψ.bEval ρ <;> rfl

/-- Exact size of `φ.iff ψ`. -/
theorem BForm.bSize_iff (φ ψ : BForm) :
    (φ.iff ψ).bSize = 2 * φ.bSize + 2 * ψ.bSize + 3 := by
  dsimp only [BForm.iff, BForm.bSize]; omega

/-- Exact depth of `φ.iff ψ`. -/
theorem BForm.bDepth_iff (φ ψ : BForm) :
    (φ.iff ψ).bDepth = max φ.bDepth ψ.bDepth + 2 := by
  dsimp only [BForm.iff, BForm.bDepth]; omega

/-- Conditional selector formula `(c ∧ t) ∨ (¬c ∧ f)`. -/
def iteForm (c t f : BForm) : BForm :=
  .or (.and c t) (.and (.neg c) f)

/-- Boolean evaluation of `iteForm c t f` selects `t` when `c` is true and `f` when `c` is false. -/
theorem bEval_iteForm (ρ : Nat → Bool) (c t f : BForm) :
    (iteForm c t f).bEval ρ = if c.bEval ρ then t.bEval ρ else f.bEval ρ := by
  dsimp only [iteForm, BForm.bEval]
  cases c.bEval ρ <;> cases t.bEval ρ <;> cases f.bEval ρ <;> rfl

/-- Exact size of `iteForm c t f`. -/
theorem bSize_iteForm (c t f : BForm) :
    (iteForm c t f).bSize = 2 * c.bSize + t.bSize + f.bSize + 4 := by
  dsimp only [iteForm, BForm.bSize]; omega

/-- Upper bound on the depth of `iteForm c t f`. -/
theorem bDepth_iteForm_le (c t f : BForm) :
    (iteForm c t f).bDepth ≤ max c.bDepth (max t.bDepth f.bDepth) + 3 := by
  dsimp only [iteForm, BForm.bDepth]; omega

/-- Semantic validity (tautology) of a `BForm`. -/
def BForm.IsTautology (φ : BForm) : Prop :=
  ∀ ρ : Nat → Bool, φ.bEval ρ = true

/-! ## Section 2: Hilbert Frege Axioms, `TreeFregeProof`, and `DAGFregeProof` -/

/-- Complete 13-schema Hilbert-style classical propositional Frege axiom basis over `BForm`. -/
inductive FregeAxiom where
  | axK (φ ψ : BForm)
  | axS (φ ψ χ : BForm)
  | axTop
  | axBotE (φ : BForm)
  | axNegI (φ : BForm)
  | axNegE (φ : BForm)
  | axDNE (φ : BForm)
  | axAndI (φ ψ : BForm)
  | axAndEL (φ ψ : BForm)
  | axAndER (φ ψ : BForm)
  | axOrIL (φ ψ : BForm)
  | axOrIR (φ ψ : BForm)
  | axOrE (φ ψ χ : BForm)
  deriving DecidableEq, Repr

/-- Formula instance denoted by a `FregeAxiom`. -/
def FregeAxiom.formula : FregeAxiom → BForm
  | .axK φ ψ => .imp φ (.imp ψ φ)
  | .axS φ ψ χ => .imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))
  | .axTop => .top
  | .axBotE φ => .imp .bot φ
  | .axNegI φ => .imp (.imp φ .bot) (.neg φ)
  | .axNegE φ => .imp (.neg φ) (.imp φ .bot)
  | .axDNE φ => .imp (.neg (.neg φ)) φ
  | .axAndI φ ψ => .imp φ (.imp ψ (.and φ ψ))
  | .axAndEL φ ψ => .imp (.and φ ψ) φ
  | .axAndER φ ψ => .imp (.and φ ψ) ψ
  | .axOrIL φ ψ => .imp φ (.or φ ψ)
  | .axOrIR φ ψ => .imp ψ (.or φ ψ)
  | .axOrE φ ψ χ => .imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ))

/-- Every Hilbert Frege axiom instance evaluates to `true` under every truth assignment. -/
theorem FregeAxiom.eval_true (a : FregeAxiom) (ρ : Nat → Bool) :
    a.formula.bEval ρ = true := by
  cases a with
  | axTop => rfl
  | axBotE φ | axNegI φ | axNegE φ | axDNE φ =>
      dsimp only [FregeAxiom.formula, BForm.bEval]; cases φ.bEval ρ <;> rfl
  | axK φ ψ | axAndI φ ψ | axAndEL φ ψ | axAndER φ ψ | axOrIL φ ψ | axOrIR φ ψ =>
      dsimp only [FregeAxiom.formula, BForm.bEval]; cases φ.bEval ρ <;> cases ψ.bEval ρ <;> rfl
  | axS φ ψ χ | axOrE φ ψ χ =>
      dsimp only [FregeAxiom.formula, BForm.bEval]
      cases φ.bEval ρ <;> cases ψ.bEval ρ <;> cases χ.bEval ρ <;> rfl

/-- Tree-like Frege derivation (`TreeFrege`): every subproof is an independent subtree with zero
line reuse. -/
inductive TreeFregeProof : BForm → Type where
  | ax (a : FregeAxiom) : TreeFregeProof a.formula
  | mp {φ ψ : BForm} (π₁ : TreeFregeProof (.imp φ ψ)) (π₂ : TreeFregeProof φ) :
      TreeFregeProof ψ

/-- Total symbol size of a `TreeFregeProof`: sum of `bSize` over every node in the proof tree. -/
def TreeFregeProof.treeSize : {φ : BForm} → TreeFregeProof φ → Nat
  | _, .ax a => a.formula.bSize
  | ψ, .mp π₁ π₂ => ψ.bSize + π₁.treeSize + π₂.treeSize

/-- Maximum formula depth appearing anywhere in a `TreeFregeProof`. -/
def TreeFregeProof.treeMaxDepth : {φ : BForm} → TreeFregeProof φ → Nat
  | _, .ax a => a.formula.bDepth
  | ψ, .mp π₁ π₂ => max ψ.bDepth (max π₁.treeMaxDepth π₂.treeMaxDepth)

/-- Every `TreeFregeProof φ` has `treeSize ≥ φ.bSize`. -/
theorem TreeFregeProof.bSize_le_treeSize : {φ : BForm} → (π : TreeFregeProof φ) →
    φ.bSize ≤ π.treeSize
  | _, .ax _ => Nat.le_refl _
  | _, .mp _ _ => by dsimp only [TreeFregeProof.treeSize]; omega

/-- Every `TreeFregeProof φ` has `treeMaxDepth ≥ φ.bDepth`. -/
theorem TreeFregeProof.bDepth_le_treeMaxDepth : {φ : BForm} → (π : TreeFregeProof φ) →
    φ.bDepth ≤ π.treeMaxDepth
  | _, .ax _ => Nat.le_refl _
  | _, .mp _ _ => Nat.le_max_left _ _

/-- Soundness of tree-like Frege: every derivable formula is a tautology. -/
theorem treeFrege_sound : {φ : BForm} → TreeFregeProof φ → φ.IsTautology
  | _, .ax a, ρ => a.eval_true ρ
  | _, .mp π₁ π₂, ρ => by
      have h1 := treeFrege_sound π₁ ρ
      have h2 := treeFrege_sound π₂ ρ
      dsimp only [BForm.bEval] at h1
      rw [h2] at h1
      simpa using h1

/-- Single proof line in a line-based DAG Frege derivation (`DAGFrege`). -/
inductive DAGStep where
  | ax (a : FregeAxiom)
  | mp (impIdx antIdx : Nat) (concl : BForm)
  deriving DecidableEq, Repr

/-- Formula derived by a `DAGStep`. -/
def DAGStep.formula : DAGStep → BForm
  | .ax a => a.formula
  | .mp _ _ concl => concl

/-- Decidable local validity of a `DAGStep` relative to the prefix of earlier derived lines. -/
def DAGStep.isValid (prev : List BForm) : DAGStep → Bool
  | .ax _ => true
  | .mp i j concl =>
      match prev[i]?, prev[j]? with
      | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = concl)
      | _, _ => false

/-- Soundness of a single valid `DAGStep` given that every prior line evaluates to `true`. -/
theorem DAGStep.isValid_sound (prev : List BForm) (s : DAGStep) (ρ : Nat → Bool)
    (hprev : ∀ ψ ∈ prev, ψ.bEval ρ = true) (hv : s.isValid prev = true) :
    s.formula.bEval ρ = true := by
  cases s with
  | ax a => exact a.eval_true ρ
  | mp i j concl =>
      dsimp only [DAGStep.isValid] at hv
      cases hi : prev[i]? with
      | none => rw [hi] at hv; simp at hv
      | some f =>
          rw [hi] at hv
          cases hj : prev[j]? with
          | none => rw [hj] at hv; simp at hv
          | some ant' =>
              rw [hj] at hv
              cases f with
              | imp ant c =>
                  simp only [decide_eq_true_eq] at hv
                  obtain ⟨rfl, rfl⟩ := hv
                  have hf_mem : (.imp ant c) ∈ prev := List.mem_of_getElem? hi
                  have ha_mem : ant ∈ prev := List.mem_of_getElem? hj
                  have hf := hprev (.imp ant c) hf_mem
                  have ha := hprev ant ha_mem
                  dsimp only [BForm.bEval] at hf
                  rw [ha] at hf
                  simpa [DAGStep.formula] using hf
              | var _ | bot | top | neg _ | and _ _ | or _ _ => simp at hv

/-- Prefix validity predicate for a list of `DAGStep` lines. -/
def DAGStepsValid (steps : List DAGStep) : Prop :=
  ∀ (k : Nat) (hk : k < steps.length),
    (steps[k]).isValid ((steps.take k).map DAGStep.formula) = true

/-- Line-based DAG Frege proof of `φ` allowing arbitrary reuse of any earlier line. -/
structure DAGFregeProof (φ : BForm) where
  steps : List DAGStep
  nonempty : steps ≠ []
  valid : DAGStepsValid steps
  concl_eq : (steps.getLast nonempty).formula = φ

/-- Sequence of derived formulas in a `DAGFregeProof`. -/
def DAGFregeProof.lines {φ : BForm} (π : DAGFregeProof φ) : List BForm :=
  π.steps.map DAGStep.formula

/-- Total symbol size of a `DAGFregeProof`: sum of `bSize` across all lines. -/
def DAGFregeProof.dagSize {φ : BForm} (π : DAGFregeProof φ) : Nat :=
  (π.lines.map BForm.bSize).sum

/-- Maximum formula depth across all lines of a `DAGFregeProof`. -/
def DAGFregeProof.dagMaxDepth {φ : BForm} (π : DAGFregeProof φ) : Nat :=
  π.lines.foldl (fun acc ψ => max acc ψ.bDepth) 0

/-- Helper: every line in a `DAGStepsValid` sequence evaluates to `true`. -/
theorem dagStepsValid_eval_true (steps : List DAGStep) (hv : DAGStepsValid steps) (ρ : Nat → Bool) :
    ∀ (k : Nat) (hk : k < steps.length), (steps[k]).formula.bEval ρ = true := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro hk
      apply DAGStep.isValid_sound ((steps.take k).map DAGStep.formula) steps[k] ρ
      · intro ψ hψ
        rw [List.mem_map] at hψ
        obtain ⟨s, hs, rfl⟩ := hψ
        rw [List.mem_iff_getElem] at hs
        obtain ⟨m, hm, rfl⟩ := hs
        have hmk : m < k := by
          have := List.length_take (i := k) (l := steps)
          omega
        have hm_len : m < steps.length := Nat.lt_trans hmk hk
        rw [List.getElem_take]
        exact ih m hmk hm_len
      · exact hv k hk

/-- Helper: a non-empty list has positive length. -/
theorem list_length_pos_of_ne_nil {α : Type} {l : List α} (hne : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl hne
  | cons _ _ => exact Nat.succ_pos _

/-- Helper: every element of a `List Nat` is bounded by `l.sum`. -/
theorem nat_le_sum_of_mem : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, h => by cases h
  | y :: ys, x, h => by
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · omega
      · have := nat_le_sum_of_mem hmem; omega

/-- Helper: `(l.map f).take k = (l.take k).map f`. -/
theorem list_take_map {α β : Type} (f : α → β) :
    ∀ (k : Nat) (l : List α), (l.map f).take k = (l.take k).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: xs => by simp only [List.map_cons, List.take_succ_cons, list_take_map f k xs]

/-- Helper: monotonicity of `Nat.log2`. -/
theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr (Nat.le_trans (Nat.log2_self_le ha) h)

/-- Soundness of DAG Frege: every DAG-provable formula is a tautology. -/
theorem dagFrege_sound {φ : BForm} (π : DAGFregeProof φ) : φ.IsTautology := by
  intro ρ
  have hlen : 0 < π.steps.length := list_length_pos_of_ne_nil π.nonempty
  have hlast := dagStepsValid_eval_true π.steps π.valid ρ (π.steps.length - 1) (by omega)
  have hget : π.steps[π.steps.length - 1]'(by omega) = π.steps.getLast π.nonempty :=
    (List.getLast_eq_getElem π.nonempty).symm
  rw [hget, π.concl_eq] at hlast
  exact hlast

/-- Every `DAGFregeProof` has `dagSize ≥ π.steps.length` (since each formula has `bSize ≥ 1`). -/
theorem DAGFregeProof.length_le_dagSize {φ : BForm} (π : DAGFregeProof φ) :
    π.steps.length ≤ π.dagSize := by
  dsimp only [DAGFregeProof.dagSize, DAGFregeProof.lines]
  have aux : ∀ l : List DAGStep, l.length ≤ ((l.map DAGStep.formula).map BForm.bSize).sum := by
    intro l
    induction l with
    | nil => exact Nat.le_refl 0
    | cons s rest ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have hpos := s.formula.bSize_pos
        omega
  exact aux π.steps

/-- Foldl-max monotonicity helper. -/
theorem foldl_max_ge_init (l : List BForm) (init : Nat) :
    init ≤ l.foldl (fun acc ψ => max acc ψ.bDepth) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl init
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left init x.bDepth) (ih (max init x.bDepth))

/-- Foldl-max shift identity: `foldl max init l = max init (foldl max 0 l)`. -/
theorem foldl_max_eq_max_init (l : List BForm) (init : Nat) :
    l.foldl (fun acc ψ => max acc ψ.bDepth) init =
      max init (l.foldl (fun acc ψ => max acc ψ.bDepth) 0) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_max]
      rw [ih (max init x.bDepth), ih x.bDepth, Nat.max_assoc]

/-- Foldl-max upper bound from a uniform bound on all elements. -/
theorem foldl_max_le_of_forall (l : List BForm) (init B : Nat) (hinit : init ≤ B)
    (hl : ∀ ψ ∈ l, ψ.bDepth ≤ B) :
    l.foldl (fun acc ψ => max acc ψ.bDepth) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
      simp only [List.foldl_cons]
      apply ih
      · exact Nat.max_le.mpr ⟨hinit, hl x (List.mem_cons_self ..)⟩
      · intro ψ hψ; exact hl ψ (List.mem_cons_of_mem x hψ)

/-- Every element's depth is bounded by `foldl max 0`. -/
theorem bDepth_le_foldl_max (l : List BForm) {ψ : BForm} (hψ : ψ ∈ l) :
    ψ.bDepth ≤ l.foldl (fun acc x => max acc x.bDepth) 0 := by
  induction l with
  | nil => cases hψ
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [foldl_max_eq_max_init]
      rcases List.mem_cons.mp hψ with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- Every line in a `DAGFregeProof` has depth `≤ π.dagMaxDepth`. -/
theorem DAGFregeProof.bDepth_le_dagMaxDepth {φ : BForm} (π : DAGFregeProof φ)
    {k : Nat} (hk : k < π.steps.length) :
    (π.steps[k]).formula.bDepth ≤ π.dagMaxDepth := by
  apply bDepth_le_foldl_max
  exact List.mem_map.mpr ⟨π.steps[k], List.getElem_mem hk, rfl⟩

/-- Every line in a `DAGFregeProof` has size `≤ π.dagSize`. -/
theorem DAGFregeProof.line_bSize_le_dagSize {φ : BForm} (π : DAGFregeProof φ)
    {k : Nat} (hk : k < π.steps.length) :
    (π.steps[k]).formula.bSize ≤ π.dagSize := by
  dsimp only [DAGFregeProof.dagSize, DAGFregeProof.lines]
  have hmem : (π.steps[k]).formula.bSize ∈ ((π.steps.map DAGStep.formula).map BForm.bSize) :=
    List.mem_map.mpr ⟨(π.steps[k]).formula, List.mem_map.mpr ⟨π.steps[k], List.getElem_mem hk, rfl⟩, rfl⟩
  exact nat_le_sum_of_mem hmem

/-- Shift all Modus Ponens line indices in a `DAGStep` by `offset`. -/
def DAGStep.shift (offset : Nat) : DAGStep → DAGStep
  | .ax a => .ax a
  | .mp i j c => .mp (i + offset) (j + offset) c

/-- Shifting a `DAGStep` preserves its derived formula. -/
@[simp] theorem DAGStep.shift_formula (offset : Nat) (s : DAGStep) :
    (s.shift offset).formula = s.formula := by
  cases s <;> rfl

/-- Appending a single valid step preserves `DAGStepsValid`. -/
theorem dagStepsValid_snoc (steps : List DAGStep) (s : DAGStep)
    (hv : DAGStepsValid steps)
    (hs : s.isValid (steps.map DAGStep.formula) = true) :
    DAGStepsValid (steps ++ [s]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < steps.length
  · rw [List.getElem_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
    exact hv k hlt
  · have hkeq : k = steps.length := by omega
    subst hkeq
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    rw [List.take_left]
    exact hs

/-- Concatenating a valid prefix `steps₁` with a shifted valid sequence `steps₂` preserves
`DAGStepsValid`. -/
theorem dagStepsValid_append_shift (steps₁ steps₂ : List DAGStep)
    (hv₁ : DAGStepsValid steps₁) (hv₂ : DAGStepsValid steps₂) :
    DAGStepsValid (steps₁ ++ steps₂.map (DAGStep.shift steps₁.length)) := by
  intro k hk
  rw [List.length_append, List.length_map] at hk
  by_cases hlt : k < steps₁.length
  · rw [List.getElem_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
    exact hv₁ k hlt
  · have hge : steps₁.length ≤ k := by omega
    have hm : k - steps₁.length < steps₂.length := by omega
    rw [List.getElem_append_right hge, List.getElem_map]
    have htake : ((steps₁ ++ steps₂.map (DAGStep.shift steps₁.length)).take k).map DAGStep.formula =
        steps₁.map DAGStep.formula ++ (steps₂.take (k - steps₁.length)).map DAGStep.formula := by
      rw [List.take_append, List.take_of_length_le hge, List.map_append, list_take_map,
        List.map_map]
      congr 1
      apply List.map_congr_left
      intro s _
      exact DAGStep.shift_formula steps₁.length s
    rw [htake]
    have hs := hv₂ (k - steps₁.length) hm
    cases hst : steps₂[k - steps₁.length] with
    | ax a => rfl
    | mp i j c =>
        rw [hst] at hs
        dsimp only [DAGStep.shift, DAGStep.isValid] at hs ⊢
        have hi : (steps₁.map DAGStep.formula ++
            (steps₂.take (k - steps₁.length)).map DAGStep.formula)[i + steps₁.length]? =
            ((steps₂.take (k - steps₁.length)).map DAGStep.formula)[i]? := by
          rw [List.getElem?_append_right (by simp)]
          simp
        have hj : (steps₁.map DAGStep.formula ++
            (steps₂.take (k - steps₁.length)).map DAGStep.formula)[j + steps₁.length]? =
            ((steps₂.take (k - steps₁.length)).map DAGStep.formula)[j]? := by
          rw [List.getElem?_append_right (by simp)]
          simp
        rw [hi, hj]
        exact hs

/-- Incremental builder for constructing `DAGFregeProof`s while maintaining validity. -/
structure DAGBuilder where
  steps : List DAGStep
  valid : DAGStepsValid steps

/-- Empty `DAGBuilder`. -/
def DAGBuilder.empty : DAGBuilder :=
  ⟨[], fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

/-- Total symbol size of all lines accumulated in a `DAGBuilder`. -/
def DAGBuilder.size (B : DAGBuilder) : Nat :=
  ((B.steps.map DAGStep.formula).map BForm.bSize).sum

/-- Maximum formula depth across all lines accumulated in a `DAGBuilder`. -/
def DAGBuilder.maxDepth (B : DAGBuilder) : Nat :=
  (B.steps.map DAGStep.formula).foldl (fun acc ψ => max acc ψ.bDepth) 0

/-- Append an axiom step to a `DAGBuilder`, returning the updated builder and its new line index. -/
def DAGBuilder.pushAx (B : DAGBuilder) (a : FregeAxiom) : DAGBuilder × Nat :=
  (⟨B.steps ++ [.ax a], dagStepsValid_snoc B.steps (.ax a) B.valid rfl⟩, B.steps.length)

/-- Append a Modus Ponens step to a `DAGBuilder`, given proofs that line `i` holds `ant → concl`
and line `j` holds `ant`. -/
def DAGBuilder.pushMP (B : DAGBuilder) (i j : Nat) (ant concl : BForm)
    (hform_i : (B.steps.map DAGStep.formula)[i]? = some (.imp ant concl))
    (hform_j : (B.steps.map DAGStep.formula)[j]? = some ant) : DAGBuilder × Nat :=
  have hval : (DAGStep.mp i j concl).isValid (B.steps.map DAGStep.formula) = true := by
    dsimp only [DAGStep.isValid]
    rw [hform_i, hform_j]
    simp
  (⟨B.steps ++ [.mp i j concl], dagStepsValid_snoc B.steps (.mp i j concl) B.valid hval⟩,
    B.steps.length)

/-- Lookup of the line just pushed by `pushAx`. -/
theorem DAGBuilder.pushAx_getElem? (B : DAGBuilder) (a : FregeAxiom) :
    ((B.pushAx a).1.steps.map DAGStep.formula)[(B.pushAx a).2]? = some a.formula := by
  dsimp only [DAGBuilder.pushAx]
  rw [List.map_append, List.getElem?_append_right (by simp)]
  simp [DAGStep.formula]

/-- Lookup of the line just pushed by `pushMP`. -/
theorem DAGBuilder.pushMP_getElem? (B : DAGBuilder) (i j : Nat) (ant concl : BForm)
    (hform_i : (B.steps.map DAGStep.formula)[i]? = some (.imp ant concl))
    (hform_j : (B.steps.map DAGStep.formula)[j]? = some ant) :
    ((B.pushMP i j ant concl hform_i hform_j).1.steps.map
      DAGStep.formula)[(B.pushMP i j ant concl hform_i hform_j).2]? =
      some concl := by
  dsimp only [DAGBuilder.pushMP]
  rw [List.map_append, List.getElem?_append_right (by simp)]
  simp [DAGStep.formula]

/-- Prior line indices remain unchanged after appending new steps to a `DAGBuilder`. -/
theorem getElem?_append_preserve {α : Type} (l₁ l₂ : List α) {k : Nat} {x : α}
    (hk : l₁[k]? = some x) : (l₁ ++ l₂)[k]? = some x := by
  have hlt : k < l₁.length := by
    cases h : l₁[k]? with
    | none => rw [h] at hk; cases hk
    | some _ => exact (List.getElem?_eq_some_iff.mp hk).1
  rw [List.getElem?_append_left hlt]
  exact hk

/-- Append an entire `DAGFregeProof` into a `DAGBuilder`, returning the updated builder and the
line index of its conclusion. -/
def DAGBuilder.appendProof {φ : BForm} (B : DAGBuilder) (π : DAGFregeProof φ) :
    DAGBuilder × Nat :=
  (⟨B.steps ++ π.steps.map (DAGStep.shift B.steps.length),
    dagStepsValid_append_shift B.steps π.steps B.valid π.valid⟩,
   B.steps.length + π.steps.length - 1)

/-- The index returned by `DAGBuilder.appendProof` holds the conclusion `φ`. -/
theorem DAGBuilder.appendProof_getElem? {φ : BForm} (B : DAGBuilder) (π : DAGFregeProof φ) :
    ((B.appendProof π).1.steps.map DAGStep.formula)[(B.appendProof π).2]? = some φ := by
  dsimp only [DAGBuilder.appendProof]
  have hpos : 0 < π.steps.length := list_length_pos_of_ne_nil π.nonempty
  have hge : B.steps.length ≤ B.steps.length + π.steps.length - 1 := by omega
  rw [List.map_append, List.getElem?_append_right (by simp [hge])]
  simp only [List.length_map, List.map_map]
  have hidx : B.steps.length + π.steps.length - 1 - B.steps.length = π.steps.length - 1 := by omega
  rw [hidx, List.getElem?_eq_getElem (by simp; omega), List.getElem_map]
  simp only [Function.comp_apply, DAGStep.shift_formula]
  rw [← List.getLast_eq_getElem π.nonempty, π.concl_eq]

/-- Size addition law for `DAGBuilder.appendProof`. -/
theorem DAGBuilder.appendProof_size {φ : BForm} (B : DAGBuilder) (π : DAGFregeProof φ) :
    (B.appendProof π).1.size = B.size + π.dagSize := by
  dsimp only [DAGBuilder.appendProof, DAGBuilder.size, DAGFregeProof.dagSize, DAGFregeProof.lines]
  rw [List.map_append, List.map_append, List.sum_append]
  congr 1
  congr 1
  rw [List.map_map, List.map_map, List.map_map]
  apply List.map_congr_left
  intro s _
  simp [DAGStep.shift_formula]

/-- Depth bound for `DAGBuilder.appendProof`. -/
theorem DAGBuilder.appendProof_maxDepth {φ : BForm} (B : DAGBuilder) (π : DAGFregeProof φ) :
    (B.appendProof π).1.maxDepth = max B.maxDepth π.dagMaxDepth := by
  dsimp only [DAGBuilder.appendProof, DAGBuilder.maxDepth, DAGFregeProof.dagMaxDepth,
    DAGFregeProof.lines]
  rw [List.map_append, List.foldl_append, foldl_max_eq_max_init]
  congr 2
  rw [List.map_map]
  apply List.map_congr_left
  intro s _
  exact DAGStep.shift_formula B.steps.length s

/-- Convert a `TreeFregeProof φ` directly into a `DAGFregeProof φ` by post-order traversal. -/
def treeToDAGFrege : {φ : BForm} → TreeFregeProof φ → DAGFregeProof φ
  | _, .ax a =>
      { steps := [.ax a]
        nonempty := List.cons_ne_nil _ _
        valid := fun k hk => by
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; rfl
        concl_eq := rfl }
  | ψ, .mp (φ := φ) π₁ π₂ =>
      let d₁ := treeToDAGFrege π₁
      let d₂ := treeToDAGFrege π₂
      let off := d₁.steps.length
      let idx₁ := off - 1
      let idx₂ := off + d₂.steps.length - 1
      let prefixSteps := d₁.steps ++ d₂.steps.map (DAGStep.shift off)
      let hvPrefix : DAGStepsValid prefixSteps :=
        dagStepsValid_append_shift d₁.steps d₂.steps d₁.valid d₂.valid
      have hpos₁ : 0 < d₁.steps.length := list_length_pos_of_ne_nil d₁.nonempty
      have hpos₂ : 0 < d₂.steps.length := list_length_pos_of_ne_nil d₂.nonempty
      have h1 : (prefixSteps.map DAGStep.formula)[idx₁]? = some (.imp φ ψ) := by
        dsimp only [prefixSteps, idx₁, off]
        rw [List.map_append, List.getElem?_append_left (by simp; omega)]
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map]
        rw [← List.getLast_eq_getElem d₁.nonempty, d₁.concl_eq]
      have h2 : (prefixSteps.map DAGStep.formula)[idx₂]? = some φ := by
        dsimp only [prefixSteps, idx₂, off]
        rw [List.map_append, List.getElem?_append_right (by simp; omega)]
        simp only [List.length_map, List.map_map]
        have hsub : d₁.steps.length + d₂.steps.length - 1 - d₁.steps.length =
            d₂.steps.length - 1 := by omega
        rw [hsub, List.getElem?_eq_getElem (by simp; omega), List.getElem_map]
        simp only [Function.comp_apply, DAGStep.shift_formula]
        rw [← List.getLast_eq_getElem d₂.nonempty, d₂.concl_eq]
      have hmp : (DAGStep.mp idx₁ idx₂ ψ).isValid (prefixSteps.map DAGStep.formula) = true := by
        dsimp only [DAGStep.isValid]
        rw [h1, h2]
        simp
      { steps := prefixSteps ++ [.mp idx₁ idx₂ ψ]
        nonempty := by simp
        valid := dagStepsValid_snoc prefixSteps (.mp idx₁ idx₂ ψ) hvPrefix hmp
        concl_eq := by simp [DAGStep.formula] }

/-- Exact size preservation of `treeToDAGFrege`: `dagSize (treeToDAGFrege π) = π.treeSize`. -/
theorem treeToDAGFrege_size : {φ : BForm} → (π : TreeFregeProof φ) →
    (treeToDAGFrege π).dagSize = π.treeSize
  | _, .ax a => by
      simp [treeToDAGFrege, DAGFregeProof.dagSize, DAGFregeProof.lines, DAGStep.formula,
        TreeFregeProof.treeSize]
  | ψ, .mp π₁ π₂ => by
      have ih1 := treeToDAGFrege_size π₁
      have ih2 := treeToDAGFrege_size π₂
      dsimp only [treeToDAGFrege, DAGFregeProof.dagSize, DAGFregeProof.lines,
        TreeFregeProof.treeSize] at ih1 ih2 ⊢
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, DAGStep.formula]
      have hshift :
          List.map BForm.bSize (List.map DAGStep.formula
            (List.map (DAGStep.shift (treeToDAGFrege π₁).steps.length) (treeToDAGFrege π₂).steps)) =
          List.map BForm.bSize (List.map DAGStep.formula (treeToDAGFrege π₂).steps) := by
        rw [List.map_map, List.map_map, List.map_map]
        apply List.map_congr_left
        intro s _
        simp [DAGStep.shift_formula]
      rw [hshift, ih1, ih2]
      omega

/-- Exact depth preservation of `treeToDAGFrege`:
`dagMaxDepth (treeToDAGFrege π) = π.treeMaxDepth`. -/
theorem treeToDAGFrege_maxDepth : {φ : BForm} → (π : TreeFregeProof φ) →
    (treeToDAGFrege π).dagMaxDepth = π.treeMaxDepth
  | _, .ax a => by
      simp [treeToDAGFrege, DAGFregeProof.dagMaxDepth, DAGFregeProof.lines, DAGStep.formula,
        TreeFregeProof.treeMaxDepth]
  | ψ, .mp π₁ π₂ => by
      have ih1 := treeToDAGFrege_maxDepth π₁
      have ih2 := treeToDAGFrege_maxDepth π₂
      dsimp only [treeToDAGFrege, DAGFregeProof.dagMaxDepth, DAGFregeProof.lines,
        TreeFregeProof.treeMaxDepth] at ih1 ih2 ⊢
      simp only [List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons,
        List.foldl_nil, DAGStep.formula, List.map_map]
      have hshift :
          (List.map (DAGStep.formula ∘ DAGStep.shift (treeToDAGFrege π₁).steps.length)
            (treeToDAGFrege π₂).steps) =
          (List.map DAGStep.formula (treeToDAGFrege π₂).steps) := by
        apply List.map_congr_left
        intro s _
        simp [DAGStep.shift_formula]
      rw [hshift, foldl_max_eq_max_init, ih1, ih2]
      omega

/-- **Forward `p`-simulation (`DAGFrege ≤_p TreeFrege`):** every tree-like Frege proof compiles
in linear size (`dagSize = treeSize`) and identical depth (`dagMaxDepth = treeMaxDepth`) to a
DAG Frege proof. -/
theorem dagFrege_p_simulates_treeFrege {φ : BForm} (π : TreeFregeProof φ) :
    ∃ π' : DAGFregeProof φ, π'.dagSize ≤ π.treeSize ∧ π'.dagMaxDepth ≤ π.treeMaxDepth :=
  ⟨treeToDAGFrege π, Nat.le_of_eq (treeToDAGFrege_size π),
    Nat.le_of_eq (treeToDAGFrege_maxDepth π)⟩

/-- Convert a non-empty `DAGBuilder` whose last step derives `φ` into a `DAGFregeProof φ`. -/
def DAGBuilder.toProof (B : DAGBuilder) (hne : B.steps ≠ []) {φ : BForm}
    (hlast : (B.steps.getLast hne).formula = φ) : DAGFregeProof φ :=
  ⟨B.steps, hne, B.valid, hlast⟩

/-- Embed a `TreeFregeProof φ` directly into a `DAGBuilder`. -/
def DAGBuilder.embedTree {φ : BForm} (B : DAGBuilder) (π : TreeFregeProof φ) :
    DAGBuilder × Nat :=
  B.appendProof (treeToDAGFrege π)

/-- The line index returned by `DAGBuilder.embedTree` holds `φ`. -/
theorem DAGBuilder.embedTree_getElem? {φ : BForm} (B : DAGBuilder) (π : TreeFregeProof φ) :
    ((B.embedTree π).1.steps.map DAGStep.formula)[(B.embedTree π).2]? = some φ :=
  B.appendProof_getElem? (treeToDAGFrege π)

/-- Size law for `DAGBuilder.embedTree`. -/
theorem DAGBuilder.embedTree_size {φ : BForm} (B : DAGBuilder) (π : TreeFregeProof φ) :
    (B.embedTree π).1.size = B.size + π.treeSize := by
  dsimp only [DAGBuilder.embedTree]
  rw [B.appendProof_size, treeToDAGFrege_size]

/-- Depth law for `DAGBuilder.embedTree`. -/
theorem DAGBuilder.embedTree_maxDepth {φ : BForm} (B : DAGBuilder) (π : TreeFregeProof φ) :
    (B.embedTree π).1.maxDepth = max B.maxDepth π.treeMaxDepth := by
  dsimp only [DAGBuilder.embedTree]
  rw [B.appendProof_maxDepth, treeToDAGFrege_maxDepth]

/-! ## Section 3: Constructive Tree-Like Hilbert Frege Toolkit -/

/-- Tree-like proof of identity `φ → φ` via `S (K φ (φ → φ)) (K φ φ)`. -/
def tfId (φ : BForm) : TreeFregeProof (.imp φ φ) :=
  .mp (.mp (.ax (.axS φ (.imp φ φ) φ)) (.ax (.axK φ (.imp φ φ)))) (.ax (.axK φ φ))

/-- Exact size bound for `tfId φ`. -/
theorem tfId_size (φ : BForm) : (tfId φ).treeSize ≤ 25 * φ.bSize + 20 := by
  dsimp only [tfId, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]
  omega

/-- Exact depth bound for `tfId φ`. -/
theorem tfId_depth (φ : BForm) : (tfId φ).treeMaxDepth ≤ φ.bDepth + 4 := by
  dsimp only [tfId, TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]
  omega

attribute [irreducible] tfId

/-- Weakening under an assumption: from `⊢ ψ`, derive `⊢ φ → ψ`. -/
def tfWeaken (φ : BForm) {ψ : BForm} (π : TreeFregeProof ψ) : TreeFregeProof (.imp φ ψ) :=
  .mp (.ax (.axK ψ φ)) π

/-- Size bound for `tfWeaken`. -/
theorem tfWeaken_size (φ : BForm) {ψ : BForm} (π : TreeFregeProof ψ) :
    (tfWeaken φ π).treeSize ≤ π.treeSize + 2 * φ.bSize + 3 * ψ.bSize + 3 := by
  dsimp only [tfWeaken, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]
  omega

/-- Depth bound for `tfWeaken`. -/
theorem tfWeaken_depth (φ : BForm) {ψ : BForm} (π : TreeFregeProof ψ) :
    (tfWeaken φ π).treeMaxDepth ≤ max π.treeMaxDepth (max φ.bDepth ψ.bDepth + 2) := by
  dsimp only [tfWeaken, TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]
  omega

attribute [irreducible] tfWeaken

/-- Modus Ponens under a shared premise `Γ`: from `⊢ Γ → (φ → ψ)` and `⊢ Γ → φ`, derive
`⊢ Γ → ψ`. -/
def tfMP_under {Γ φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp Γ (.imp φ ψ)))
    (π₂ : TreeFregeProof (.imp Γ φ)) : TreeFregeProof (.imp Γ ψ) :=
  .mp (.mp (.ax (.axS Γ φ ψ)) π₁) π₂

/-- Size bound for `tfMP_under`. -/
theorem tfMP_under_size {Γ φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp Γ (.imp φ ψ)))
    (π₂ : TreeFregeProof (.imp Γ φ)) :
    (tfMP_under π₁ π₂).treeSize ≤
      π₁.treeSize + π₂.treeSize + 6 * Γ.bSize + 4 * φ.bSize + 4 * ψ.bSize + 10 := by
  dsimp only [tfMP_under, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]
  omega

/-- Depth bound for `tfMP_under`. -/
theorem tfMP_under_depth {Γ φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp Γ (.imp φ ψ)))
    (π₂ : TreeFregeProof (.imp Γ φ)) :
    (tfMP_under π₁ π₂).treeMaxDepth ≤
      max (max π₁.treeMaxDepth π₂.treeMaxDepth) (max Γ.bDepth (max φ.bDepth ψ.bDepth) + 3) := by
  dsimp only [tfMP_under, TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]
  omega

attribute [irreducible] tfMP_under

/-- Syllogism (implication composition): from `⊢ φ → ψ` and `⊢ ψ → χ`, derive `⊢ φ → χ`. -/
def tfSyl {φ ψ χ : BForm}
    (π₁ : TreeFregeProof (.imp φ ψ))
    (π₂ : TreeFregeProof (.imp ψ χ)) : TreeFregeProof (.imp φ χ) :=
  tfMP_under (tfWeaken φ π₂) π₁

/-- Size bound for `tfSyl`. -/
theorem tfSyl_size {φ ψ χ : BForm}
    (π₁ : TreeFregeProof (.imp φ ψ))
    (π₂ : TreeFregeProof (.imp ψ χ)) :
    (tfSyl π₁ π₂).treeSize ≤
      π₁.treeSize + π₂.treeSize + 8 * φ.bSize + 7 * ψ.bSize + 7 * χ.bSize + 16 := by
  dsimp only [tfSyl]
  have h1 := tfMP_under_size (tfWeaken φ π₂) π₁
  have h2 := tfWeaken_size φ π₂
  dsimp only [BForm.bSize] at h2
  omega

/-- Depth bound for `tfSyl`. -/
theorem tfSyl_depth {φ ψ χ : BForm}
    (π₁ : TreeFregeProof (.imp φ ψ))
    (π₂ : TreeFregeProof (.imp ψ χ)) :
    (tfSyl π₁ π₂).treeMaxDepth ≤
      max (max π₁.treeMaxDepth π₂.treeMaxDepth) (max φ.bDepth (max ψ.bDepth χ.bDepth) + 3) := by
  dsimp only [tfSyl]
  have h1 := tfMP_under_depth (tfWeaken φ π₂) π₁
  have h2 := tfWeaken_depth φ π₂
  dsimp only [BForm.bDepth] at h2
  omega

attribute [irreducible] tfSyl

/-- Conjunction introduction under a premise: from `⊢ Γ → φ` and `⊢ Γ → ψ`, derive `⊢ Γ → (φ ∧ ψ)`. -/
def tfAndI_under {Γ φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp Γ φ))
    (π₂ : TreeFregeProof (.imp Γ ψ)) : TreeFregeProof (.imp Γ (.and φ ψ)) :=
  tfMP_under (tfSyl π₁ (.ax (.axAndI φ ψ))) π₂

/-- Size bound for `tfAndI_under`. -/
theorem tfAndI_under_size {Γ φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp Γ φ))
    (π₂ : TreeFregeProof (.imp Γ ψ)) :
    (tfAndI_under π₁ π₂).treeSize ≤
      π₁.treeSize + π₂.treeSize + 15 * Γ.bSize + 24 * φ.bSize + 28 * ψ.bSize + 60 := by
  dsimp only [tfAndI_under]
  have h1 := tfMP_under_size (tfSyl π₁ (.ax (.axAndI φ ψ))) π₂
  have h2 := tfSyl_size π₁ (.ax (.axAndI φ ψ))
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2
  omega

/-- Depth bound for `tfAndI_under`. -/
theorem tfAndI_under_depth {Γ φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp Γ φ))
    (π₂ : TreeFregeProof (.imp Γ ψ)) :
    (tfAndI_under π₁ π₂).treeMaxDepth ≤
      max (max π₁.treeMaxDepth π₂.treeMaxDepth) (max Γ.bDepth (max φ.bDepth ψ.bDepth) + 5) := by
  dsimp only [tfAndI_under]
  have h1 := tfMP_under_depth (tfSyl π₁ (.ax (.axAndI φ ψ))) π₂
  have h2 := tfSyl_depth π₁ (.ax (.axAndI φ ψ))
  dsimp only [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth] at h1 h2
  omega

attribute [irreducible] tfAndI_under

/-- Direct conjunction introduction: from `⊢ φ` and `⊢ ψ`, derive `⊢ φ ∧ ψ`. -/
def tfAndI {φ ψ : BForm} (π₁ : TreeFregeProof φ) (π₂ : TreeFregeProof ψ) :
    TreeFregeProof (.and φ ψ) :=
  .mp (.mp (.ax (.axAndI φ ψ)) π₁) π₂

/-- Size bound for `tfAndI`. -/
theorem tfAndI_size {φ ψ : BForm} (π₁ : TreeFregeProof φ) (π₂ : TreeFregeProof ψ) :
    (tfAndI π₁ π₂).treeSize ≤ π₁.treeSize + π₂.treeSize + 4 * φ.bSize + 5 * ψ.bSize + 6 := by
  dsimp only [tfAndI, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]
  omega

/-- Depth bound for `tfAndI`. -/
theorem tfAndI_depth {φ ψ : BForm} (π₁ : TreeFregeProof φ) (π₂ : TreeFregeProof ψ) :
    (tfAndI π₁ π₂).treeMaxDepth ≤
      max (max π₁.treeMaxDepth π₂.treeMaxDepth) (max φ.bDepth ψ.bDepth + 3) := by
  dsimp only [tfAndI, TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]
  omega

attribute [irreducible] tfAndI

/-- Conjunction commutativity: `⊢ (φ ∧ ψ) → (ψ ∧ φ)`. -/
def tfAndComm (φ ψ : BForm) : TreeFregeProof (.imp (.and φ ψ) (.and ψ φ)) :=
  tfAndI_under (.ax (.axAndER φ ψ)) (.ax (.axAndEL φ ψ))

/-- Size bound for `tfAndComm`. -/
theorem tfAndComm_size (φ ψ : BForm) :
    (tfAndComm φ ψ).treeSize ≤ 70 * φ.bSize + 70 * ψ.bSize + 100 := by
  dsimp only [tfAndComm]
  have h := tfAndI_under_size (.ax (.axAndER φ ψ)) (.ax (.axAndEL φ ψ))
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h
  omega

/-- Depth bound for `tfAndComm`. -/
theorem tfAndComm_depth (φ ψ : BForm) :
    (tfAndComm φ ψ).treeMaxDepth ≤ max φ.bDepth ψ.bDepth + 6 := by
  dsimp only [tfAndComm]
  have h := tfAndI_under_depth (.ax (.axAndER φ ψ)) (.ax (.axAndEL φ ψ))
  dsimp only [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth] at h
  omega

attribute [irreducible] tfAndComm

/-- Conjunction rotation for binary-counter carry: `⊢ ((t ∧ r) ∧ x) → (r ∧ (t ∧ x))`. -/
def tfAndRotate (t r x : BForm) :
    TreeFregeProof (.imp (.and (.and t r) x) (.and r (.and t x))) :=
  let h_tr := TreeFregeProof.ax (.axAndEL (.and t r) x)
  let h_t := tfSyl h_tr (.ax (.axAndEL t r))
  let h_r := tfSyl h_tr (.ax (.axAndER t r))
  let h_x := TreeFregeProof.ax (.axAndER (.and t r) x)
  tfAndI_under h_r (tfAndI_under h_t h_x)

/-- Size bound for `tfAndRotate`. -/
theorem tfAndRotate_size (t r x : BForm) :
    (tfAndRotate t r x).treeSize ≤ 200 * (t.bSize + r.bSize + x.bSize) + 350 := by
  dsimp only [tfAndRotate]
  have h1 := tfAndI_under_size
    (tfSyl (.ax (.axAndEL (.and t r) x)) (.ax (.axAndER t r)))
    (tfAndI_under (tfSyl (.ax (.axAndEL (.and t r) x)) (.ax (.axAndEL t r)))
      (.ax (.axAndER (.and t r) x)))
  have h2 := tfAndI_under_size
    (tfSyl (.ax (.axAndEL (.and t r) x)) (.ax (.axAndEL t r)))
    (.ax (.axAndER (.and t r) x))
  have h3 := tfSyl_size (.ax (.axAndEL (.and t r) x)) (.ax (.axAndER t r))
  have h4 := tfSyl_size (.ax (.axAndEL (.and t r) x)) (.ax (.axAndEL t r))
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3 h4
  omega

/-- Depth bound for `tfAndRotate`. -/
theorem tfAndRotate_depth (t r x : BForm) :
    (tfAndRotate t r x).treeMaxDepth ≤ max t.bDepth (max r.bDepth x.bDepth) + 8 := by
  dsimp only [tfAndRotate]
  have h1 := tfAndI_under_depth
    (tfSyl (.ax (.axAndEL (.and t r) x)) (.ax (.axAndER t r)))
    (tfAndI_under (tfSyl (.ax (.axAndEL (.and t r) x)) (.ax (.axAndEL t r)))
      (.ax (.axAndER (.and t r) x)))
  have h2 := tfAndI_under_depth
    (tfSyl (.ax (.axAndEL (.and t r) x)) (.ax (.axAndEL t r)))
    (.ax (.axAndER (.and t r) x))
  have h3 := tfSyl_depth (.ax (.axAndEL (.and t r) x)) (.ax (.axAndER t r))
  have h4 := tfSyl_depth (.ax (.axAndEL (.and t r) x)) (.ax (.axAndEL t r))
  dsimp only [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth] at h1 h2 h3 h4
  omega

attribute [irreducible] tfAndRotate

/-- Curry: from `⊢ (φ ∧ ψ) → χ`, derive `⊢ φ → (ψ → χ)`. -/
def tfCurry {φ ψ χ : BForm} (π : TreeFregeProof (.imp (.and φ ψ) χ)) :
    TreeFregeProof (.imp φ (.imp ψ χ)) :=
  -- `φ → ((ψ → (φ ∧ ψ)) → (ψ → χ))` from `tfWeaken φ (tfWeaken ψ π)` composed with `axS ψ (φ ∧ ψ) χ`,
  -- then apply `tfMP_under` with `axAndI φ ψ : φ → (ψ → (φ ∧ ψ))`!
  let h1 : TreeFregeProof (.imp φ (.imp ψ (.and φ ψ))) := .ax (.axAndI φ ψ)
  let h2 : TreeFregeProof (.imp φ (.imp (.imp ψ (.and φ ψ)) (.imp ψ χ))) :=
    tfSyl (tfWeaken φ (tfWeaken ψ π)) (.ax (.axS ψ (.and φ ψ) χ))
  tfMP_under h2 h1

/-- Uncurry: from `⊢ φ → (ψ → χ)`, derive `⊢ (φ ∧ ψ) → χ`. -/
def tfUncurry {φ ψ χ : BForm} (π : TreeFregeProof (.imp φ (.imp ψ χ))) :
    TreeFregeProof (.imp (.and φ ψ) χ) :=
  tfMP_under (tfSyl (.ax (.axAndEL φ ψ)) π) (.ax (.axAndER φ ψ))

/-- Flip premises: from `⊢ φ → (ψ → χ)`, derive `⊢ ψ → (φ → χ)`. -/
def tfFlip {φ ψ χ : BForm} (π : TreeFregeProof (.imp φ (.imp ψ χ))) :
    TreeFregeProof (.imp ψ (.imp φ χ)) :=
  tfCurry (tfSyl (tfAndComm ψ φ) (tfUncurry π))

/-- Size bound for `tfUncurry`. -/
theorem tfUncurry_size {φ ψ χ : BForm} (π : TreeFregeProof (.imp φ (.imp ψ χ))) :
    (tfUncurry π).treeSize ≤ π.treeSize + 30 * (φ.bSize + ψ.bSize + χ.bSize) + 60 := by
  dsimp only [tfUncurry]
  have h1 := tfMP_under_size (tfSyl (.ax (.axAndEL φ ψ)) π) (.ax (.axAndER φ ψ))
  have h2 := tfSyl_size (.ax (.axAndEL φ ψ)) π
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2
  omega

/-- Depth bound for `tfUncurry`. -/
theorem tfUncurry_depth {φ ψ χ : BForm} (π : TreeFregeProof (.imp φ (.imp ψ χ))) :
    (tfUncurry π).treeMaxDepth ≤
      max π.treeMaxDepth (max φ.bDepth (max ψ.bDepth χ.bDepth) + 4) := by
  dsimp only [tfUncurry]
  let D := max φ.bDepth (max ψ.bDepth χ.bDepth)
  let M := max π.treeMaxDepth (D + 4)
  have hφ : φ.bDepth ≤ D := Nat.le_max_left _ _
  have hψ : ψ.bDepth ≤ D := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hχ : χ.bDepth ≤ D := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hD : D + 4 ≤ M := Nat.le_max_right _ _
  have hπ : π.treeMaxDepth ≤ M := Nat.le_max_left _ _
  have hs : (tfSyl (.ax (.axAndEL φ ψ)) π).treeMaxDepth ≤ M :=
    Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega, hπ⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  exact Nat.le_trans (tfMP_under_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
    ⟨hs, by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega⟩,
    by dsimp [BForm.bDepth]; omega⟩)

attribute [irreducible] tfUncurry

/-- Size bound for `tfCurry`. -/
theorem tfCurry_size {φ ψ χ : BForm} (π : TreeFregeProof (.imp (.and φ ψ) χ)) :
    (tfCurry π).treeSize ≤ π.treeSize + 80 * (φ.bSize + ψ.bSize + χ.bSize) + 120 := by
  dsimp only [tfCurry]
  have h1 := tfMP_under_size
    (tfSyl (tfWeaken φ (tfWeaken ψ π)) (.ax (.axS ψ (.and φ ψ) χ))) (.ax (.axAndI φ ψ))
  have h2 := tfSyl_size (tfWeaken φ (tfWeaken ψ π)) (.ax (.axS ψ (.and φ ψ) χ))
  have h3 := tfWeaken_size φ (tfWeaken ψ π)
  have h4 := tfWeaken_size ψ π
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3 h4
  omega

/-- Depth bound for `tfCurry`. -/
theorem tfCurry_depth {φ ψ χ : BForm} (π : TreeFregeProof (.imp (.and φ ψ) χ)) :
    (tfCurry π).treeMaxDepth ≤
      max π.treeMaxDepth (max φ.bDepth (max ψ.bDepth χ.bDepth) + 7) := by
  dsimp only [tfCurry]
  let D := max φ.bDepth (max ψ.bDepth χ.bDepth)
  let M := max π.treeMaxDepth (D + 7)
  have hφ : φ.bDepth ≤ D := Nat.le_max_left _ _
  have hψ : ψ.bDepth ≤ D := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hχ : χ.bDepth ≤ D := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hD : D + 7 ≤ M := Nat.le_max_right _ _
  have hπ : π.treeMaxDepth ≤ M := Nat.le_max_left _ _
  have hw1 : (tfWeaken ψ π).treeMaxDepth ≤ M :=
    Nat.le_trans (tfWeaken_depth _ _) (Nat.max_le.mpr ⟨hπ, by dsimp [BForm.bDepth]; omega⟩)
  have hw2 : (tfWeaken φ (tfWeaken ψ π)).treeMaxDepth ≤ M :=
    Nat.le_trans (tfWeaken_depth _ _) (Nat.max_le.mpr ⟨hw1, by dsimp [BForm.bDepth]; omega⟩)
  have hs : (tfSyl (tfWeaken φ (tfWeaken ψ π)) (.ax (.axS ψ (.and φ ψ) χ))).treeMaxDepth ≤ M :=
    Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨hw2, by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  exact Nat.le_trans (tfMP_under_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
    ⟨hs, by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega⟩,
    by dsimp [BForm.bDepth]; omega⟩)

attribute [irreducible] tfCurry

/-- Size bound for `tfFlip`. -/
theorem tfFlip_size {φ ψ χ : BForm} (π : TreeFregeProof (.imp φ (.imp ψ χ))) :
    (tfFlip π).treeSize ≤ π.treeSize + 240 * (φ.bSize + ψ.bSize + χ.bSize) + 360 := by
  dsimp only [tfFlip]
  have h1 := tfCurry_size (tfSyl (tfAndComm ψ φ) (tfUncurry π))
  have h2 := tfSyl_size (tfAndComm ψ φ) (tfUncurry π)
  have h3 := tfAndComm_size ψ φ
  have h4 := tfUncurry_size π
  dsimp only [BForm.bSize] at h1 h2 h3 h4
  omega

/-- Depth bound for `tfFlip`. -/
theorem tfFlip_depth {φ ψ χ : BForm} (π : TreeFregeProof (.imp φ (.imp ψ χ))) :
    (tfFlip π).treeMaxDepth ≤
      max π.treeMaxDepth (max φ.bDepth (max ψ.bDepth χ.bDepth) + 7) := by
  dsimp only [tfFlip]
  let D := max φ.bDepth (max ψ.bDepth χ.bDepth)
  let M := max π.treeMaxDepth (D + 7)
  have hφ : φ.bDepth ≤ D := Nat.le_max_left _ _
  have hψ : ψ.bDepth ≤ D := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hχ : χ.bDepth ≤ D := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hD : D + 7 ≤ M := Nat.le_max_right _ _
  have hπ : π.treeMaxDepth ≤ M := Nat.le_max_left _ _
  have hu : (tfUncurry π).treeMaxDepth ≤ M :=
    Nat.le_trans (tfUncurry_depth π) (Nat.max_le.mpr ⟨hπ, by omega⟩)
  have hs : (tfSyl (tfAndComm ψ φ) (tfUncurry π)).treeMaxDepth ≤ M :=
    Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨Nat.le_trans (tfAndComm_depth ψ φ) (by omega), hu⟩, by dsimp [BForm.bDepth]; omega⟩)
  exact Nat.le_trans (tfCurry_depth _) (Nat.max_le.mpr ⟨hs, by omega⟩)

attribute [irreducible] tfFlip

/-- Contraposition: from `⊢ φ → ψ`, derive `⊢ ¬ψ → ¬φ`. -/
def tfContra {φ ψ : BForm} (π : TreeFregeProof (.imp φ ψ)) :
    TreeFregeProof (.imp (.neg ψ) (.neg φ)) :=
  let h1 : TreeFregeProof (.imp (.neg ψ) (.imp φ .bot)) :=
    tfFlip (tfSyl π (tfFlip (.ax (.axNegE ψ))))
  tfSyl h1 (.ax (.axNegI φ))

/-- Size bound for `tfContra`. -/
theorem tfContra_size {φ ψ : BForm} (π : TreeFregeProof (.imp φ ψ)) :
    (tfContra π).treeSize ≤ π.treeSize + 800 * (φ.bSize + ψ.bSize) + 1800 := by
  dsimp only [tfContra]
  have h1 := tfSyl_size (tfFlip (tfSyl π (tfFlip (.ax (.axNegE ψ))))) (.ax (.axNegI φ))
  have h2 := tfFlip_size (tfSyl π (tfFlip (.ax (.axNegE ψ))))
  have h3 := tfSyl_size π (tfFlip (.ax (.axNegE ψ)))
  have h4 := tfFlip_size (.ax (.axNegE ψ))
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3 h4
  omega

/-- Depth bound for `tfContra`. -/
theorem tfContra_depth {φ ψ : BForm} (π : TreeFregeProof (.imp φ ψ)) :
    (tfContra π).treeMaxDepth ≤ max π.treeMaxDepth (max φ.bDepth ψ.bDepth + 10) := by
  dsimp only [tfContra]
  let D := max φ.bDepth ψ.bDepth
  let M := max π.treeMaxDepth (D + 10)
  have hφ : φ.bDepth ≤ D := Nat.le_max_left _ _
  have hψ : ψ.bDepth ≤ D := Nat.le_max_right _ _
  have hD : D + 10 ≤ M := Nat.le_max_right _ _
  have hπ : π.treeMaxDepth ≤ M := Nat.le_max_left _ _
  have hf1 : (tfFlip (.ax (.axNegE ψ))).treeMaxDepth ≤ M :=
    Nat.le_trans (tfFlip_depth _) (Nat.max_le.mpr
      ⟨by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega,
       by dsimp [BForm.bDepth]; omega⟩)
  have hs1 : (tfSyl π (tfFlip (.ax (.axNegE ψ)))).treeMaxDepth ≤ M :=
    Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hπ, hf1⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  have hf2 : (tfFlip (tfSyl π (tfFlip (.ax (.axNegE ψ))))).treeMaxDepth ≤ M :=
    Nat.le_trans (tfFlip_depth _) (Nat.max_le.mpr ⟨hs1, by dsimp [BForm.bDepth]; omega⟩)
  exact Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
    ⟨hf2, by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega⟩,
    by dsimp [BForm.bDepth]; omega⟩)

attribute [irreducible] tfContra

/-- Classical proof by cases: from `⊢ φ → ψ` and `⊢ ¬φ → ψ`, derive `⊢ ψ`. -/
def tfCaseSplit {φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp φ ψ))
    (π₂ : TreeFregeProof (.imp (.neg φ) ψ)) : TreeFregeProof ψ :=
  let h1 : TreeFregeProof (.imp (.neg ψ) (.neg φ)) := tfContra π₁
  let h2 : TreeFregeProof (.imp (.neg ψ) ψ) := tfSyl h1 π₂
  let h3 : TreeFregeProof (.imp (.neg ψ) .bot) := tfMP_under (.ax (.axNegE ψ)) h2
  let h4 : TreeFregeProof (.neg (.neg ψ)) := .mp (.ax (.axNegI (.neg ψ))) h3
  .mp (.ax (.axDNE ψ)) h4

/-- Size bound for `tfCaseSplit`. -/
theorem tfCaseSplit_size {φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp φ ψ))
    (π₂ : TreeFregeProof (.imp (.neg φ) ψ)) :
    (tfCaseSplit π₁ π₂).treeSize ≤
      π₁.treeSize + π₂.treeSize + 900 * (φ.bSize + ψ.bSize) + 2000 := by
  dsimp only [tfCaseSplit]
  have h1 := tfMP_under_size (.ax (.axNegE ψ)) (tfSyl (tfContra π₁) π₂)
  have h2 := tfSyl_size (tfContra π₁) π₂
  have h3 := tfContra_size π₁
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3 ⊢
  omega

/-- Depth bound for `tfCaseSplit`. -/
theorem tfCaseSplit_depth {φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp φ ψ))
    (π₂ : TreeFregeProof (.imp (.neg φ) ψ)) :
    (tfCaseSplit π₁ π₂).treeMaxDepth ≤
      max (max π₁.treeMaxDepth π₂.treeMaxDepth) (max φ.bDepth ψ.bDepth + 10) := by
  dsimp only [tfCaseSplit, TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]
  let D := max φ.bDepth ψ.bDepth
  let M := max (max π₁.treeMaxDepth π₂.treeMaxDepth) (D + 10)
  have hφ : φ.bDepth ≤ D := Nat.le_max_left _ _
  have hψ : ψ.bDepth ≤ D := Nat.le_max_right _ _
  have hD : D + 10 ≤ M := Nat.le_max_right _ _
  have hπ1 : π₁.treeMaxDepth ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hπ2 : π₂.treeMaxDepth ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hc : (tfContra π₁).treeMaxDepth ≤ M :=
    Nat.le_trans (tfContra_depth π₁) (Nat.max_le.mpr ⟨hπ1, by omega⟩)
  have hs : (tfSyl (tfContra π₁) π₂).treeMaxDepth ≤ M :=
    Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hc, hπ2⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  have hm : (tfMP_under (.ax (.axNegE ψ)) (tfSyl (tfContra π₁) π₂)).treeMaxDepth ≤ M :=
    Nat.le_trans (tfMP_under_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega, hs⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega,
    Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, hm⟩⟩⟩⟩

attribute [irreducible] tfCaseSplit

/-- Explosion from `φ` and `¬φ`: `⊢ ¬φ → (φ → ψ)`. -/
def tfNegExFalso (φ ψ : BForm) : TreeFregeProof (.imp (.neg φ) (.imp φ ψ)) :=
  tfCurry (tfSyl (tfUncurry (.ax (.axNegE φ))) (.ax (.axBotE ψ)))

/-- Size bound for `tfNegExFalso`. -/
theorem tfNegExFalso_size (φ ψ : BForm) :
    (tfNegExFalso φ ψ).treeSize ≤ 250 * (φ.bSize + ψ.bSize) + 450 := by
  dsimp only [tfNegExFalso]
  have h1 := tfCurry_size (tfSyl (tfUncurry (.ax (.axNegE φ))) (.ax (.axBotE ψ)))
  have h2 := tfSyl_size (tfUncurry (.ax (.axNegE φ))) (.ax (.axBotE ψ))
  have h3 := tfUncurry_size (.ax (.axNegE φ))
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3
  omega

/-- Depth bound for `tfNegExFalso`. -/
theorem tfNegExFalso_depth (φ ψ : BForm) :
    (tfNegExFalso φ ψ).treeMaxDepth ≤ max φ.bDepth ψ.bDepth + 9 := by
  dsimp only [tfNegExFalso]
  have h1 := tfCurry_depth (tfSyl (tfUncurry (.ax (.axNegE φ))) (.ax (.axBotE ψ)))
  have h2 := tfSyl_depth (tfUncurry (.ax (.axNegE φ))) (.ax (.axBotE ψ))
  have h3 := tfUncurry_depth (.ax (.axNegE φ))
  dsimp only [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth] at h1 h2 h3
  omega

attribute [irreducible] tfNegExFalso

/-- Disjunction elimination applied to two implications: from `⊢ φ → χ` and `⊢ ψ → χ`, derive
`⊢ (φ ∨ ψ) → χ`. -/
def tfOrE {φ ψ χ : BForm}
    (π₁ : TreeFregeProof (.imp φ χ))
    (π₂ : TreeFregeProof (.imp ψ χ)) : TreeFregeProof (.imp (.or φ ψ) χ) :=
  .mp (.mp (.ax (.axOrE φ ψ χ)) π₁) π₂

/-- Size bound for `tfOrE`. -/
theorem tfOrE_size {φ ψ χ : BForm}
    (π₁ : TreeFregeProof (.imp φ χ))
    (π₂ : TreeFregeProof (.imp ψ χ)) :
    (tfOrE π₁ π₂).treeSize ≤
      π₁.treeSize + π₂.treeSize + 6 * φ.bSize + 6 * ψ.bSize + 8 * χ.bSize + 15 := by
  dsimp only [tfOrE, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]
  omega

/-- Depth bound for `tfOrE`. -/
theorem tfOrE_depth {φ ψ χ : BForm}
    (π₁ : TreeFregeProof (.imp φ χ))
    (π₂ : TreeFregeProof (.imp ψ χ)) :
    (tfOrE π₁ π₂).treeMaxDepth ≤
      max (max π₁.treeMaxDepth π₂.treeMaxDepth) (max φ.bDepth (max ψ.bDepth χ.bDepth) + 4) := by
  dsimp only [tfOrE, TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]
  omega

attribute [irreducible] tfOrE

/-- Biconditional introduction: from `⊢ φ → ψ` and `⊢ ψ → φ`, derive `⊢ φ ↔ ψ`. -/
def tfIffIntro {φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp φ ψ))
    (π₂ : TreeFregeProof (.imp ψ φ)) : TreeFregeProof (φ.iff ψ) :=
  tfAndI π₁ π₂

/-- Biconditional forward elimination: from `⊢ φ ↔ ψ`, derive `⊢ φ → ψ`. -/
def tfIffMP {φ ψ : BForm} (π : TreeFregeProof (φ.iff ψ)) : TreeFregeProof (.imp φ ψ) :=
  .mp (.ax (.axAndEL (.imp φ ψ) (.imp ψ φ))) π

/-- Biconditional backward elimination: from `⊢ φ ↔ ψ`, derive `⊢ ψ → φ`. -/
def tfIffMPR {φ ψ : BForm} (π : TreeFregeProof (φ.iff ψ)) : TreeFregeProof (.imp ψ φ) :=
  .mp (.ax (.axAndER (.imp φ ψ) (.imp ψ φ))) π

/-- Reflexivity of biconditional: `⊢ φ ↔ φ`. -/
def tfIffRefl (φ : BForm) : TreeFregeProof (φ.iff φ) :=
  tfIffIntro (tfId φ) (tfId φ)

/-- Symmetry of biconditional: from `⊢ φ ↔ ψ`, derive `⊢ ψ ↔ φ`. -/
def tfIffSymm {φ ψ : BForm} (π : TreeFregeProof (φ.iff ψ)) : TreeFregeProof (ψ.iff φ) :=
  .mp (tfAndComm (.imp φ ψ) (.imp ψ φ)) π

/-- Transitivity of biconditional: from `⊢ φ ↔ ψ` and `⊢ ψ ↔ χ`, derive `⊢ φ ↔ χ`. -/
def tfIffTrans {φ ψ χ : BForm}
    (π₁ : TreeFregeProof (φ.iff ψ))
    (π₂ : TreeFregeProof (ψ.iff χ)) : TreeFregeProof (φ.iff χ) :=
  tfIffIntro (tfSyl (tfIffMP π₁) (tfIffMP π₂)) (tfSyl (tfIffMPR π₂) (tfIffMPR π₁))

/-- Size bound for `tfIffIntro`. -/
theorem tfIffIntro_size {φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp φ ψ)) (π₂ : TreeFregeProof (.imp ψ φ)) :
    (tfIffIntro π₁ π₂).treeSize ≤ π₁.treeSize + π₂.treeSize + 9 * (φ.bSize + ψ.bSize) + 15 := by
  dsimp only [tfIffIntro, BForm.iff]
  have h := tfAndI_size π₁ π₂
  dsimp only [BForm.bSize] at h
  omega

/-- Depth bound for `tfIffIntro`. -/
theorem tfIffIntro_depth {φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp φ ψ)) (π₂ : TreeFregeProof (.imp ψ φ)) :
    (tfIffIntro π₁ π₂).treeMaxDepth ≤
      max (max π₁.treeMaxDepth π₂.treeMaxDepth) (max φ.bDepth ψ.bDepth + 4) := by
  dsimp only [tfIffIntro, BForm.iff]
  have h := tfAndI_depth π₁ π₂
  dsimp only [BForm.bDepth] at h
  omega

/-- Size bound for `tfIffMP`. -/
theorem tfIffMP_size {φ ψ : BForm} (π : TreeFregeProof (φ.iff ψ)) :
    (tfIffMP π).treeSize ≤ π.treeSize + 4 * (φ.bSize + ψ.bSize) + 6 := by
  dsimp only [tfIffMP, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.iff, BForm.bSize]
  omega

/-- Depth bound for `tfIffMP`. -/
theorem tfIffMP_depth {φ ψ : BForm} (π : TreeFregeProof (φ.iff ψ)) :
    (tfIffMP π).treeMaxDepth ≤ max π.treeMaxDepth (max φ.bDepth ψ.bDepth + 3) := by
  dsimp only [tfIffMP, TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.iff, BForm.bDepth]
  omega

/-- Size bound for `tfIffMPR`. -/
theorem tfIffMPR_size {φ ψ : BForm} (π : TreeFregeProof (φ.iff ψ)) :
    (tfIffMPR π).treeSize ≤ π.treeSize + 4 * (φ.bSize + ψ.bSize) + 6 := by
  dsimp only [tfIffMPR, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.iff, BForm.bSize]
  omega

/-- Depth bound for `tfIffMPR`. -/
theorem tfIffMPR_depth {φ ψ : BForm} (π : TreeFregeProof (φ.iff ψ)) :
    (tfIffMPR π).treeMaxDepth ≤ max π.treeMaxDepth (max φ.bDepth ψ.bDepth + 3) := by
  dsimp only [tfIffMPR, TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.iff, BForm.bDepth]
  omega

/-- Size bound for `tfIffRefl`. -/
theorem tfIffRefl_size (φ : BForm) : (tfIffRefl φ).treeSize ≤ 70 * φ.bSize + 60 := by
  dsimp only [tfIffRefl]
  have h1 := tfIffIntro_size (tfId φ) (tfId φ)
  have h2 := tfId_size φ
  omega

/-- Depth bound for `tfIffRefl`. -/
theorem tfIffRefl_depth (φ : BForm) : (tfIffRefl φ).treeMaxDepth ≤ φ.bDepth + 4 := by
  dsimp only [tfIffRefl]
  have h1 := tfIffIntro_depth (tfId φ) (tfId φ)
  have h2 := tfId_depth φ
  omega

/-- Size bound for `tfIffSymm`. -/
theorem tfIffSymm_size {φ ψ : BForm} (π : TreeFregeProof (φ.iff ψ)) :
    (tfIffSymm π).treeSize ≤ π.treeSize + 160 * (φ.bSize + ψ.bSize) + 260 := by
  dsimp only [tfIffSymm, TreeFregeProof.treeSize]
  have h := tfAndComm_size (.imp φ ψ) (.imp ψ φ)
  dsimp only [BForm.iff, BForm.bSize] at h ⊢
  omega

/-- Depth bound for `tfIffSymm`. -/
theorem tfIffSymm_depth {φ ψ : BForm} (π : TreeFregeProof (φ.iff ψ)) :
    (tfIffSymm π).treeMaxDepth ≤ max π.treeMaxDepth (max φ.bDepth ψ.bDepth + 7) := by
  dsimp only [tfIffSymm, TreeFregeProof.treeMaxDepth]
  have h := tfAndComm_depth (.imp φ ψ) (.imp ψ φ)
  dsimp only [BForm.iff, BForm.bDepth] at h ⊢
  omega

/-- Size bound for `tfIffTrans`. -/
theorem tfIffTrans_size {φ ψ χ : BForm}
    (π₁ : TreeFregeProof (φ.iff ψ)) (π₂ : TreeFregeProof (ψ.iff χ)) :
    (tfIffTrans π₁ π₂).treeSize ≤
      2 * π₁.treeSize + 2 * π₂.treeSize + 50 * (φ.bSize + ψ.bSize + χ.bSize) + 80 := by
  dsimp only [tfIffTrans]
  have h1 := tfIffIntro_size (tfSyl (tfIffMP π₁) (tfIffMP π₂)) (tfSyl (tfIffMPR π₂) (tfIffMPR π₁))
  have h2 := tfSyl_size (tfIffMP π₁) (tfIffMP π₂)
  have h3 := tfSyl_size (tfIffMPR π₂) (tfIffMPR π₁)
  have h4 := tfIffMP_size π₁
  have h5 := tfIffMP_size π₂
  have h6 := tfIffMPR_size π₁
  have h7 := tfIffMPR_size π₂
  omega

/-- Depth bound for `tfIffTrans`. -/
theorem tfIffTrans_depth {φ ψ χ : BForm}
    (π₁ : TreeFregeProof (φ.iff ψ)) (π₂ : TreeFregeProof (ψ.iff χ)) :
    (tfIffTrans π₁ π₂).treeMaxDepth ≤
      max (max π₁.treeMaxDepth π₂.treeMaxDepth) (max φ.bDepth (max ψ.bDepth χ.bDepth) + 4) := by
  dsimp only [tfIffTrans]
  let D := max φ.bDepth (max ψ.bDepth χ.bDepth)
  let M := max (max π₁.treeMaxDepth π₂.treeMaxDepth) (D + 4)
  have hφ : φ.bDepth ≤ D := Nat.le_max_left _ _
  have hψ : ψ.bDepth ≤ D := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hχ : χ.bDepth ≤ D := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hD : D + 4 ≤ M := Nat.le_max_right _ _
  have hπ1 : π₁.treeMaxDepth ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hπ2 : π₂.treeMaxDepth ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hf : (tfSyl (tfIffMP π₁) (tfIffMP π₂)).treeMaxDepth ≤ M :=
    Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨Nat.le_trans (tfIffMP_depth π₁) (Nat.max_le.mpr ⟨hπ1, by omega⟩),
       Nat.le_trans (tfIffMP_depth π₂) (Nat.max_le.mpr ⟨hπ2, by omega⟩)⟩, by omega⟩)
  have hb : (tfSyl (tfIffMPR π₂) (tfIffMPR π₁)).treeMaxDepth ≤ M :=
    Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨Nat.le_trans (tfIffMPR_depth π₂) (Nat.max_le.mpr ⟨hπ2, by omega⟩),
       Nat.le_trans (tfIffMPR_depth π₁) (Nat.max_le.mpr ⟨hπ1, by omega⟩)⟩, by omega⟩)
  exact Nat.le_trans (tfIffIntro_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hf, hb⟩, by omega⟩)

attribute [irreducible] tfIffIntro tfIffMP tfIffMPR tfIffRefl tfIffSymm tfIffTrans

/-- Helper: congruence for negation under `↔`. -/
def tfCongNeg {φ₁ φ₂ : BForm} (π : TreeFregeProof (φ₁.iff φ₂)) :
    TreeFregeProof (BForm.iff (.neg φ₁) (.neg φ₂)) :=
  tfIffIntro (tfContra (tfIffMPR π)) (tfContra (tfIffMP π))

/-- Size bound for `tfCongNeg`. -/
theorem tfCongNeg_size {φ₁ φ₂ : BForm} (π : TreeFregeProof (φ₁.iff φ₂)) :
    (tfCongNeg π).treeSize ≤ 2 * π.treeSize + 1700 * (φ₁.bSize + φ₂.bSize) + 3800 := by
  dsimp only [tfCongNeg]
  have h1 := tfIffIntro_size (tfContra (tfIffMPR π)) (tfContra (tfIffMP π))
  have h2 := tfContra_size (tfIffMPR π)
  have h3 := tfContra_size (tfIffMP π)
  have h4 := tfIffMPR_size π
  have h5 := tfIffMP_size π
  dsimp only [BForm.bSize] at h1
  omega

/-- Depth bound for `tfCongNeg`. -/
theorem tfCongNeg_depth {φ₁ φ₂ : BForm} (π : TreeFregeProof (φ₁.iff φ₂)) :
    (tfCongNeg π).treeMaxDepth ≤ max π.treeMaxDepth (max φ₁.bDepth φ₂.bDepth + 10) := by
  dsimp only [tfCongNeg]
  let D := max φ₁.bDepth φ₂.bDepth
  let M := max π.treeMaxDepth (D + 10)
  have h1 : φ₁.bDepth ≤ D := Nat.le_max_left _ _
  have h2 : φ₂.bDepth ≤ D := Nat.le_max_right _ _
  have hD : D + 10 ≤ M := Nat.le_max_right _ _
  have hπ : π.treeMaxDepth ≤ M := Nat.le_max_left _ _
  have hc1 : (tfContra (tfIffMPR π)).treeMaxDepth ≤ M :=
    Nat.le_trans (tfContra_depth _) (Nat.max_le.mpr
      ⟨Nat.le_trans (tfIffMPR_depth π) (Nat.max_le.mpr ⟨hπ, by omega⟩), by omega⟩)
  have hc2 : (tfContra (tfIffMP π)).treeMaxDepth ≤ M :=
    Nat.le_trans (tfContra_depth _) (Nat.max_le.mpr
      ⟨Nat.le_trans (tfIffMP_depth π) (Nat.max_le.mpr ⟨hπ, by omega⟩), by omega⟩)
  exact Nat.le_trans (tfIffIntro_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hc1, hc2⟩,
    by dsimp [BForm.bDepth]; omega⟩)

attribute [irreducible] tfCongNeg

/-- Monotonicity of conjunction from component implications. -/
def tfAndMono {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (.imp a₁ a₂))
    (πb : TreeFregeProof (.imp b₁ b₂)) :
    TreeFregeProof (.imp (.and a₁ b₁) (.and a₂ b₂)) :=
  tfAndI_under (tfSyl (.ax (.axAndEL a₁ b₁)) πa) (tfSyl (.ax (.axAndER a₁ b₁)) πb)

/-- Congruence for conjunction under `↔`. -/
def tfCongAnd {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (a₁.iff a₂))
    (πb : TreeFregeProof (b₁.iff b₂)) :
    TreeFregeProof (BForm.iff (.and a₁ b₁) (.and a₂ b₂)) :=
  tfIffIntro (tfAndMono (tfIffMP πa) (tfIffMP πb)) (tfAndMono (tfIffMPR πa) (tfIffMPR πb))

/-- Monotonicity of disjunction from component implications. -/
def tfOrMono {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (.imp a₁ a₂))
    (πb : TreeFregeProof (.imp b₁ b₂)) :
    TreeFregeProof (.imp (.or a₁ b₁) (.or a₂ b₂)) :=
  tfOrE (tfSyl πa (.ax (.axOrIL a₂ b₂))) (tfSyl πb (.ax (.axOrIR a₂ b₂)))

/-- Congruence for disjunction under `↔`. -/
def tfCongOr {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (a₁.iff a₂))
    (πb : TreeFregeProof (b₁.iff b₂)) :
    TreeFregeProof (BForm.iff (.or a₁ b₁) (.or a₂ b₂)) :=
  tfIffIntro (tfOrMono (tfIffMP πa) (tfIffMP πb)) (tfOrMono (tfIffMPR πa) (tfIffMPR πb))

/-- Monotonicity of implication: from `⊢ a₂ → a₁` and `⊢ b₁ → b₂`, derive
`⊢ (a₁ → b₁) → (a₂ → b₂)`. -/
def tfImpMono {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (.imp a₂ a₁))
    (πb : TreeFregeProof (.imp b₁ b₂)) :
    TreeFregeProof (.imp (.imp a₁ b₁) (.imp a₂ b₂)) :=
  -- `((a₁ → b₁) ∧ a₂) → b₂` via `AndEL` + `AndER` + `πa` + `πb`, then curry!
  let h1 : TreeFregeProof (.imp (.and (.imp a₁ b₁) a₂) (.imp a₁ b₁)) := .ax (.axAndEL _ _)
  let h2 : TreeFregeProof (.imp (.and (.imp a₁ b₁) a₂) a₁) :=
    tfSyl (.ax (.axAndER _ _)) πa
  tfCurry (tfSyl (tfMP_under h1 h2) πb)

/-- Congruence for implication under `↔`. -/
def tfCongImp {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (a₁.iff a₂))
    (πb : TreeFregeProof (b₁.iff b₂)) :
    TreeFregeProof (BForm.iff (.imp a₁ b₁) (.imp a₂ b₂)) :=
  tfIffIntro (tfImpMono (tfIffMPR πa) (tfIffMP πb)) (tfImpMono (tfIffMP πa) (tfIffMPR πb))

/-- Depth bound for `tfAndMono`. -/
theorem tfAndMono_depth {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (.imp a₁ a₂)) (πb : TreeFregeProof (.imp b₁ b₂)) :
    (tfAndMono πa πb).treeMaxDepth ≤
      max (max πa.treeMaxDepth πb.treeMaxDepth)
        (max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 6) := by
  dsimp only [tfAndMono]
  let D := max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth)
  let M := max (max πa.treeMaxDepth πb.treeMaxDepth) (D + 6)
  have hB : a₁.bDepth ≤ D ∧ a₂.bDepth ≤ D ∧ b₁.bDepth ≤ D ∧ b₂.bDepth ≤ D := by omega
  have hM : πa.treeMaxDepth ≤ M ∧ πb.treeMaxDepth ≤ M ∧ D + 6 ≤ M := by omega
  have hs1 : (tfSyl (.ax (.axAndEL a₁ b₁)) πa).treeMaxDepth ≤ M :=
    Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega, hM.1⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  have hs2 : (tfSyl (.ax (.axAndER a₁ b₁)) πb).treeMaxDepth ≤ M :=
    Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega, hM.2.1⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  exact Nat.le_trans (tfAndI_under_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hs1, hs2⟩,
    by dsimp [BForm.bDepth]; omega⟩)

/-- Depth bound for `tfCongAnd`. -/
theorem tfCongAnd_depth {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (a₁.iff a₂)) (πb : TreeFregeProof (b₁.iff b₂)) :
    (tfCongAnd πa πb).treeMaxDepth ≤
      max (max πa.treeMaxDepth πb.treeMaxDepth)
        (max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 6) := by
  dsimp only [tfCongAnd]
  let D := max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth)
  let M := max (max πa.treeMaxDepth πb.treeMaxDepth) (D + 6)
  have hB : a₁.bDepth ≤ D ∧ a₂.bDepth ≤ D ∧ b₁.bDepth ≤ D ∧ b₂.bDepth ≤ D := by omega
  have hM : πa.treeMaxDepth ≤ M ∧ πb.treeMaxDepth ≤ M ∧ D + 6 ≤ M := by omega
  have hm1 : (tfAndMono (tfIffMP πa) (tfIffMP πb)).treeMaxDepth ≤ M :=
    Nat.le_trans (tfAndMono_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨Nat.le_trans (tfIffMP_depth πa) (Nat.max_le.mpr ⟨hM.1, by omega⟩),
       Nat.le_trans (tfIffMP_depth πb) (Nat.max_le.mpr ⟨hM.2.1, by omega⟩)⟩, by omega⟩)
  have hm2 : (tfAndMono (tfIffMPR πa) (tfIffMPR πb)).treeMaxDepth ≤ M :=
    Nat.le_trans (tfAndMono_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨Nat.le_trans (tfIffMPR_depth πa) (Nat.max_le.mpr ⟨hM.1, by omega⟩),
       Nat.le_trans (tfIffMPR_depth πb) (Nat.max_le.mpr ⟨hM.2.1, by omega⟩)⟩, by omega⟩)
  exact Nat.le_trans (tfIffIntro_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hm1, hm2⟩,
    by dsimp [BForm.bDepth]; omega⟩)

/-- Depth bound for `tfOrMono`. -/
theorem tfOrMono_depth {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (.imp a₁ a₂)) (πb : TreeFregeProof (.imp b₁ b₂)) :
    (tfOrMono πa πb).treeMaxDepth ≤
      max (max πa.treeMaxDepth πb.treeMaxDepth)
        (max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 5) := by
  dsimp only [tfOrMono]
  let D := max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth)
  let M := max (max πa.treeMaxDepth πb.treeMaxDepth) (D + 5)
  have hB : a₁.bDepth ≤ D ∧ a₂.bDepth ≤ D ∧ b₁.bDepth ≤ D ∧ b₂.bDepth ≤ D := by omega
  have hM : πa.treeMaxDepth ≤ M ∧ πb.treeMaxDepth ≤ M ∧ D + 5 ≤ M := by omega
  have hs1 : (tfSyl πa (.ax (.axOrIL a₂ b₂))).treeMaxDepth ≤ M :=
    Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨hM.1, by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  have hs2 : (tfSyl πb (.ax (.axOrIR a₂ b₂))).treeMaxDepth ≤ M :=
    Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨hM.2.1, by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  exact Nat.le_trans (tfOrE_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hs1, hs2⟩,
    by dsimp [BForm.bDepth]; omega⟩)

/-- Depth bound for `tfCongOr`. -/
theorem tfCongOr_depth {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (a₁.iff a₂)) (πb : TreeFregeProof (b₁.iff b₂)) :
    (tfCongOr πa πb).treeMaxDepth ≤
      max (max πa.treeMaxDepth πb.treeMaxDepth)
        (max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 6) := by
  dsimp only [tfCongOr]
  let D := max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth)
  let M := max (max πa.treeMaxDepth πb.treeMaxDepth) (D + 6)
  have hB : a₁.bDepth ≤ D ∧ a₂.bDepth ≤ D ∧ b₁.bDepth ≤ D ∧ b₂.bDepth ≤ D := by omega
  have hM : πa.treeMaxDepth ≤ M ∧ πb.treeMaxDepth ≤ M ∧ D + 6 ≤ M := by omega
  have hm1 : (tfOrMono (tfIffMP πa) (tfIffMP πb)).treeMaxDepth ≤ M :=
    Nat.le_trans (tfOrMono_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨Nat.le_trans (tfIffMP_depth πa) (Nat.max_le.mpr ⟨hM.1, by omega⟩),
       Nat.le_trans (tfIffMP_depth πb) (Nat.max_le.mpr ⟨hM.2.1, by omega⟩)⟩, by omega⟩)
  have hm2 : (tfOrMono (tfIffMPR πa) (tfIffMPR πb)).treeMaxDepth ≤ M :=
    Nat.le_trans (tfOrMono_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨Nat.le_trans (tfIffMPR_depth πa) (Nat.max_le.mpr ⟨hM.1, by omega⟩),
       Nat.le_trans (tfIffMPR_depth πb) (Nat.max_le.mpr ⟨hM.2.1, by omega⟩)⟩, by omega⟩)
  exact Nat.le_trans (tfIffIntro_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hm1, hm2⟩,
    by dsimp [BForm.bDepth]; omega⟩)

/-- Depth bound for `tfImpMono`. -/
theorem tfImpMono_depth {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (.imp a₂ a₁)) (πb : TreeFregeProof (.imp b₁ b₂)) :
    (tfImpMono πa πb).treeMaxDepth ≤
      max (max πa.treeMaxDepth πb.treeMaxDepth)
        (max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 8) := by
  dsimp only [tfImpMono]
  let D := max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth)
  let M := max (max πa.treeMaxDepth πb.treeMaxDepth) (D + 8)
  have hB : a₁.bDepth ≤ D ∧ a₂.bDepth ≤ D ∧ b₁.bDepth ≤ D ∧ b₂.bDepth ≤ D := by omega
  have hM : πa.treeMaxDepth ≤ M ∧ πb.treeMaxDepth ≤ M ∧ D + 8 ≤ M := by omega
  have hs1 : (tfSyl (.ax (.axAndER (.imp a₁ b₁) a₂)) πa).treeMaxDepth ≤ M :=
    Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega, hM.1⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  have hm : (tfMP_under (.ax (.axAndEL (.imp a₁ b₁) a₂))
      (tfSyl (.ax (.axAndER (.imp a₁ b₁) a₂)) πa)).treeMaxDepth ≤ M :=
    Nat.le_trans (tfMP_under_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega, hs1⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  have hs2 : (tfSyl (tfMP_under (.ax (.axAndEL (.imp a₁ b₁) a₂))
      (tfSyl (.ax (.axAndER (.imp a₁ b₁) a₂)) πa)) πb).treeMaxDepth ≤ M :=
    Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hm, hM.2.1⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  exact Nat.le_trans (tfCurry_depth _) (Nat.max_le.mpr ⟨hs2, by dsimp [BForm.bDepth]; omega⟩)

/-- Depth bound for `tfCongImp`. -/
theorem tfCongImp_depth {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (a₁.iff a₂)) (πb : TreeFregeProof (b₁.iff b₂)) :
    (tfCongImp πa πb).treeMaxDepth ≤
      max (max πa.treeMaxDepth πb.treeMaxDepth)
        (max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 8) := by
  dsimp only [tfCongImp]
  let D := max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth)
  let M := max (max πa.treeMaxDepth πb.treeMaxDepth) (D + 8)
  have hB : a₁.bDepth ≤ D ∧ a₂.bDepth ≤ D ∧ b₁.bDepth ≤ D ∧ b₂.bDepth ≤ D := by omega
  have hM : πa.treeMaxDepth ≤ M ∧ πb.treeMaxDepth ≤ M ∧ D + 8 ≤ M := by omega
  have hm1 : (tfImpMono (tfIffMPR πa) (tfIffMP πb)).treeMaxDepth ≤ M :=
    Nat.le_trans (tfImpMono_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨Nat.le_trans (tfIffMPR_depth πa) (Nat.max_le.mpr ⟨hM.1, by omega⟩),
       Nat.le_trans (tfIffMP_depth πb) (Nat.max_le.mpr ⟨hM.2.1, by omega⟩)⟩, by omega⟩)
  have hm2 : (tfImpMono (tfIffMP πa) (tfIffMPR πb)).treeMaxDepth ≤ M :=
    Nat.le_trans (tfImpMono_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨Nat.le_trans (tfIffMP_depth πa) (Nat.max_le.mpr ⟨hM.1, by omega⟩),
       Nat.le_trans (tfIffMPR_depth πb) (Nat.max_le.mpr ⟨hM.2.1, by omega⟩)⟩, by omega⟩)
  exact Nat.le_trans (tfIffIntro_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hm1, hm2⟩,
    by dsimp [BForm.bDepth]; omega⟩)

/-- Size bound for `tfAndMono`. -/
theorem tfAndMono_size {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (.imp a₁ a₂)) (πb : TreeFregeProof (.imp b₁ b₂)) :
    (tfAndMono πa πb).treeSize ≤
      πa.treeSize + πb.treeSize + 90 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 140 := by
  dsimp only [tfAndMono]
  have h1 := tfAndI_under_size (tfSyl (.ax (.axAndEL a₁ b₁)) πa) (tfSyl (.ax (.axAndER a₁ b₁)) πb)
  have h2 := tfSyl_size (.ax (.axAndEL a₁ b₁)) πa; have h3 := tfSyl_size (.ax (.axAndER a₁ b₁)) πb
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3; omega

/-- Size bound for `tfCongAnd`. -/
theorem tfCongAnd_size {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (a₁.iff a₂)) (πb : TreeFregeProof (b₁.iff b₂)) :
    (tfCongAnd πa πb).treeSize ≤
      2 * πa.treeSize + 2 * πb.treeSize +
        250 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 400 := by
  dsimp only [tfCongAnd]
  have h1 := tfIffIntro_size (tfAndMono (tfIffMP πa) (tfIffMP πb)) (tfAndMono (tfIffMPR πa) (tfIffMPR πb))
  have h2 := tfAndMono_size (tfIffMP πa) (tfIffMP πb); have h3 := tfAndMono_size (tfIffMPR πa) (tfIffMPR πb)
  have h4 := tfIffMP_size πa; have h5 := tfIffMP_size πb; have h6 := tfIffMPR_size πa; have h7 := tfIffMPR_size πb
  dsimp only [BForm.bSize] at h1; omega

/-- Size bound for `tfOrMono`. -/
theorem tfOrMono_size {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (.imp a₁ a₂)) (πb : TreeFregeProof (.imp b₁ b₂)) :
    (tfOrMono πa πb).treeSize ≤
      πa.treeSize + πb.treeSize + 90 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 140 := by
  dsimp only [tfOrMono]
  have h1 := tfOrE_size (tfSyl πa (.ax (.axOrIL a₂ b₂))) (tfSyl πb (.ax (.axOrIR a₂ b₂)))
  have h2 := tfSyl_size πa (.ax (.axOrIL a₂ b₂)); have h3 := tfSyl_size πb (.ax (.axOrIR a₂ b₂))
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3; omega

/-- Size bound for `tfCongOr`. -/
theorem tfCongOr_size {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (a₁.iff a₂)) (πb : TreeFregeProof (b₁.iff b₂)) :
    (tfCongOr πa πb).treeSize ≤
      2 * πa.treeSize + 2 * πb.treeSize +
        250 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 400 := by
  dsimp only [tfCongOr]
  have h1 := tfIffIntro_size (tfOrMono (tfIffMP πa) (tfIffMP πb)) (tfOrMono (tfIffMPR πa) (tfIffMPR πb))
  have h2 := tfOrMono_size (tfIffMP πa) (tfIffMP πb); have h3 := tfOrMono_size (tfIffMPR πa) (tfIffMPR πb)
  have h4 := tfIffMP_size πa; have h5 := tfIffMP_size πb; have h6 := tfIffMPR_size πa; have h7 := tfIffMPR_size πb
  dsimp only [BForm.bSize] at h1; omega

/-- Size bound for `tfImpMono`. -/
theorem tfImpMono_size {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (.imp a₂ a₁)) (πb : TreeFregeProof (.imp b₁ b₂)) :
    (tfImpMono πa πb).treeSize ≤
      πa.treeSize + πb.treeSize + 220 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 340 := by
  dsimp only [tfImpMono]
  have h1 := tfCurry_size (tfSyl (tfMP_under (.ax (.axAndEL (.imp a₁ b₁) a₂))
    (tfSyl (.ax (.axAndER (.imp a₁ b₁) a₂)) πa)) πb)
  have h2 := tfSyl_size (tfMP_under (.ax (.axAndEL (.imp a₁ b₁) a₂))
    (tfSyl (.ax (.axAndER (.imp a₁ b₁) a₂)) πa)) πb
  have h3 := tfMP_under_size (.ax (.axAndEL (.imp a₁ b₁) a₂)) (tfSyl (.ax (.axAndER (.imp a₁ b₁) a₂)) πa)
  have h4 := tfSyl_size (.ax (.axAndER (.imp a₁ b₁) a₂)) πa
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3 h4; omega

/-- Size bound for `tfCongImp`. -/
theorem tfCongImp_size {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (a₁.iff a₂)) (πb : TreeFregeProof (b₁.iff b₂)) :
    (tfCongImp πa πb).treeSize ≤
      2 * πa.treeSize + 2 * πb.treeSize +
        500 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 800 := by
  dsimp only [tfCongImp]
  have h1 := tfIffIntro_size (tfImpMono (tfIffMPR πa) (tfIffMP πb)) (tfImpMono (tfIffMP πa) (tfIffMPR πb))
  have h2 := tfImpMono_size (tfIffMPR πa) (tfIffMP πb); have h3 := tfImpMono_size (tfIffMP πa) (tfIffMPR πb)
  have h4 := tfIffMP_size πa; have h5 := tfIffMP_size πb; have h6 := tfIffMPR_size πa; have h7 := tfIffMPR_size πb
  dsimp only [BForm.bSize] at h1; omega

attribute [irreducible] tfAndMono tfCongAnd tfOrMono tfCongOr tfImpMono tfCongImp

/-- Under `c`, `iteForm c t f → t`. -/
def tfIteTrueFwd (c t f : BForm) : TreeFregeProof (.imp c (.imp (iteForm c t f) t)) :=
  let hL : TreeFregeProof (.imp (.and c t) (.imp c t)) :=
    tfCurry (tfSyl (.ax (.axAndEL _ _)) (.ax (.axAndER c t)))
  let hR : TreeFregeProof (.imp (.and (.neg c) f) (.imp c t)) :=
    tfSyl (.ax (.axAndEL (.neg c) f)) (tfNegExFalso c t)
  tfFlip (tfOrE hL hR)

/-- Under `c`, `t → iteForm c t f`. -/
def tfIteTrueBwd (c t f : BForm) : TreeFregeProof (.imp c (.imp t (iteForm c t f))) :=
  tfCurry (tfSyl (tfId (.and c t)) (.ax (.axOrIL (.and c t) (.and (.neg c) f))))

/-- Under `¬c`, `iteForm c t f → f`. -/
def tfIteFalseFwd (c t f : BForm) : TreeFregeProof (.imp (.neg c) (.imp (iteForm c t f) f)) :=
  let hL : TreeFregeProof (.imp (.and c t) (.imp (.neg c) f)) :=
    tfFlip (tfCurry (tfSyl (tfAndI_under (.ax (.axAndEL (.neg c) (.and c t)))
      (tfSyl (.ax (.axAndER (.neg c) (.and c t))) (.ax (.axAndEL c t))))
      (tfUncurry (tfNegExFalso c f))))
  let hR : TreeFregeProof (.imp (.and (.neg c) f) (.imp (.neg c) f)) :=
    tfCurry (tfSyl (.ax (.axAndEL _ _)) (.ax (.axAndER (.neg c) f)))
  tfFlip (tfOrE hL hR)

/-- Under `¬c`, `f → iteForm c t f`. -/
def tfIteFalseBwd (c t f : BForm) : TreeFregeProof (.imp (.neg c) (.imp f (iteForm c t f))) :=
  tfCurry (tfSyl (tfId (.and (.neg c) f)) (.ax (.axOrIR (.and c t) (.and (.neg c) f))))

/-- Conditional biconditional introduction by case split on `c`:
from `⊢ c → (a → t)`, `⊢ c → (t → a)`, `⊢ ¬c → (a → f)`, and `⊢ ¬c → (f → a)`,
derive `⊢ a ↔ iteForm c t f`. -/
def tfIffIteOfCases {c a t f : BForm}
    (hTF : TreeFregeProof (.imp c (.imp a t)))
    (hTB : TreeFregeProof (.imp c (.imp t a)))
    (hFF : TreeFregeProof (.imp (.neg c) (.imp a f)))
    (hFB : TreeFregeProof (.imp (.neg c) (.imp f a))) :
    TreeFregeProof (a.iff (iteForm c t f)) :=
  let fwdT : TreeFregeProof (.imp c (.imp a (iteForm c t f))) :=
    tfCurry (tfMP_under (tfSyl (.ax (.axAndEL c a)) (tfIteTrueBwd c t f)) (tfUncurry hTF))
  let fwdF : TreeFregeProof (.imp (.neg c) (.imp a (iteForm c t f))) :=
    tfCurry (tfMP_under (tfSyl (.ax (.axAndEL (.neg c) a)) (tfIteFalseBwd c t f)) (tfUncurry hFF))
  let bwdT : TreeFregeProof (.imp c (.imp (iteForm c t f) a)) :=
    tfCurry (tfMP_under (tfSyl (.ax (.axAndEL c (iteForm c t f))) hTB)
      (tfUncurry (tfIteTrueFwd c t f)))
  let bwdF : TreeFregeProof (.imp (.neg c) (.imp (iteForm c t f) a)) :=
    tfCurry (tfMP_under (tfSyl (.ax (.axAndEL (.neg c) (iteForm c t f))) hFB)
      (tfUncurry (tfIteFalseFwd c t f)))
  tfIffIntro (tfCaseSplit fwdT fwdF) (tfCaseSplit bwdT bwdF)

/-- Congruence for `iteForm c t f` under `↔`. -/
def tfCongIte {c₁ c₂ t₁ t₂ f₁ f₂ : BForm}
    (πc : TreeFregeProof (c₁.iff c₂))
    (πt : TreeFregeProof (t₁.iff t₂))
    (πf : TreeFregeProof (f₁.iff f₂)) :
    TreeFregeProof ((iteForm c₁ t₁ f₁).iff (iteForm c₂ t₂ f₂)) :=
  tfCongOr (tfCongAnd πc πt) (tfCongAnd (tfCongNeg πc) πf)

/-- Depth bound for `tfCongIte`. -/
theorem tfCongIte_depth {c₁ c₂ t₁ t₂ f₁ f₂ : BForm}
    (πc : TreeFregeProof (c₁.iff c₂))
    (πt : TreeFregeProof (t₁.iff t₂))
    (πf : TreeFregeProof (f₁.iff f₂)) :
    (tfCongIte πc πt πf).treeMaxDepth ≤
      max (max πc.treeMaxDepth (max πt.treeMaxDepth πf.treeMaxDepth))
        (max (max c₁.bDepth c₂.bDepth)
          (max (max t₁.bDepth t₂.bDepth) (max f₁.bDepth f₂.bDepth)) + 14) := by
  dsimp only [tfCongIte, iteForm]
  let D := max (max c₁.bDepth c₂.bDepth) (max (max t₁.bDepth t₂.bDepth) (max f₁.bDepth f₂.bDepth))
  let M := max (max πc.treeMaxDepth (max πt.treeMaxDepth πf.treeMaxDepth)) (D + 14)
  have hB : c₁.bDepth ≤ D ∧ c₂.bDepth ≤ D ∧ t₁.bDepth ≤ D ∧ t₂.bDepth ≤ D ∧
      f₁.bDepth ≤ D ∧ f₂.bDepth ≤ D := by omega
  have hM : πc.treeMaxDepth ≤ M ∧ πt.treeMaxDepth ≤ M ∧ πf.treeMaxDepth ≤ M ∧ D + 14 ≤ M := by
    omega
  have hcn : (tfCongNeg πc).treeMaxDepth ≤ M :=
    Nat.le_trans (tfCongNeg_depth πc) (Nat.max_le.mpr ⟨hM.1, by omega⟩)
  have ha1 : (tfCongAnd πc πt).treeMaxDepth ≤ M :=
    Nat.le_trans (tfCongAnd_depth πc πt) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hM.1, hM.2.1⟩, by omega⟩)
  have ha2 : (tfCongAnd (tfCongNeg πc) πf).treeMaxDepth ≤ M :=
    Nat.le_trans (tfCongAnd_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hcn, hM.2.2.1⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  exact Nat.le_trans (tfCongOr_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨ha1, ha2⟩,
    by dsimp [BForm.bDepth]; omega⟩)

/-- Size bound for `tfCongIte`. -/
theorem tfCongIte_size {c₁ c₂ t₁ t₂ f₁ f₂ : BForm}
    (πc : TreeFregeProof (c₁.iff c₂))
    (πt : TreeFregeProof (t₁.iff t₂))
    (πf : TreeFregeProof (f₁.iff f₂)) :
    (tfCongIte πc πt πf).treeSize ≤
      12 * πc.treeSize + 4 * πt.treeSize + 4 * πf.treeSize +
        10000 * (c₁.bSize + c₂.bSize + t₁.bSize + t₂.bSize + f₁.bSize + f₂.bSize) + 20000 := by
  dsimp only [tfCongIte, iteForm]
  have h1 := tfCongOr_size (tfCongAnd πc πt) (tfCongAnd (tfCongNeg πc) πf)
  have h2 := tfCongAnd_size πc πt
  have h3 := tfCongAnd_size (tfCongNeg πc) πf
  have h4 := tfCongNeg_size πc
  dsimp only [BForm.bSize] at h1 h2 h3 h4
  exact Nat.le_trans h1 (by omega)

attribute [irreducible] tfCongIte

/-- Generic size bound for `tfIteTrueFwd`. -/
theorem tfIteTrueFwd_size (c t f : BForm) :
    (tfIteTrueFwd c t f).treeSize ≤ 1600 * (c.bSize + t.bSize + f.bSize) + 3000 := by
  dsimp only [tfIteTrueFwd, iteForm]
  have h1 := tfFlip_size (tfOrE
    (tfCurry (tfSyl (.ax (.axAndEL (.and c t) c)) (.ax (.axAndER c t))))
    (tfSyl (.ax (.axAndEL (.neg c) f)) (tfNegExFalso c t)))
  have h2 := tfOrE_size
    (tfCurry (tfSyl (.ax (.axAndEL (.and c t) c)) (.ax (.axAndER c t))))
    (tfSyl (.ax (.axAndEL (.neg c) f)) (tfNegExFalso c t))
  have h3 := tfCurry_size (tfSyl (.ax (.axAndEL (.and c t) c)) (.ax (.axAndER c t)))
  have h4 := tfSyl_size (.ax (.axAndEL (.and c t) c)) (.ax (.axAndER c t))
  have h5 := tfSyl_size (.ax (.axAndEL (.neg c) f)) (tfNegExFalso c t)
  have h6 := tfNegExFalso_size c t
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3 h4 h5 h6
  exact Nat.le_trans h1 (by omega)

/-- Generic depth bound for `tfIteTrueFwd`. -/
theorem tfIteTrueFwd_depth (c t f : BForm) :
    (tfIteTrueFwd c t f).treeMaxDepth ≤ max c.bDepth (max t.bDepth f.bDepth) + 14 := by
  dsimp only [tfIteTrueFwd, iteForm]
  let D := max c.bDepth (max t.bDepth f.bDepth)
  have hc : c.bDepth ≤ D := Nat.le_max_left _ _
  have ht : t.bDepth ≤ D := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hf : f.bDepth ≤ D := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hL0 : (tfSyl (.ax (.axAndEL (.and c t) c)) (.ax (.axAndER c t))).treeMaxDepth ≤ D + 6 :=
    Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega,
       by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  have hL : (tfCurry (tfSyl (.ax (.axAndEL (.and c t) c)) (.ax (.axAndER c t)))).treeMaxDepth ≤ D + 10 :=
    Nat.le_trans (tfCurry_depth _) (Nat.max_le.mpr ⟨Nat.le_trans hL0 (by omega),
      by dsimp [BForm.bDepth]; omega⟩)
  have hR : (tfSyl (.ax (.axAndEL (.neg c) f)) (tfNegExFalso c t)).treeMaxDepth ≤ D + 10 :=
    Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega,
       Nat.le_trans (tfNegExFalso_depth c t) (by omega)⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  have hO : (tfOrE (tfCurry (tfSyl (.ax (.axAndEL (.and c t) c)) (.ax (.axAndER c t))))
      (tfSyl (.ax (.axAndEL (.neg c) f)) (tfNegExFalso c t))).treeMaxDepth ≤ D + 10 :=
    Nat.le_trans (tfOrE_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hL, hR⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  exact Nat.le_trans (tfFlip_depth _) (Nat.max_le.mpr ⟨Nat.le_trans hO (by omega),
    by dsimp [BForm.bDepth]; omega⟩)

/-- Generic size bound for `tfIteTrueBwd`. -/
theorem tfIteTrueBwd_size (c t f : BForm) :
    (tfIteTrueBwd c t f).treeSize ≤ 600 * (c.bSize + t.bSize + f.bSize) + 1000 := by
  dsimp only [tfIteTrueBwd, iteForm]
  have h1 := tfCurry_size (tfSyl (tfId (.and c t)) (.ax (.axOrIL (.and c t) (.and (.neg c) f))))
  have h2 := tfSyl_size (tfId (.and c t)) (.ax (.axOrIL (.and c t) (.and (.neg c) f)))
  have h3 := tfId_size (.and c t)
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3
  exact Nat.le_trans h1 (by omega)

/-- Generic depth bound for `tfIteTrueBwd`. -/
theorem tfIteTrueBwd_depth (c t f : BForm) :
    (tfIteTrueBwd c t f).treeMaxDepth ≤ max c.bDepth (max t.bDepth f.bDepth) + 12 := by
  dsimp only [tfIteTrueBwd, iteForm]
  have h1 := tfCurry_depth (tfSyl (tfId (.and c t)) (.ax (.axOrIL (.and c t) (.and (.neg c) f))))
  have h2 := tfSyl_depth (tfId (.and c t)) (.ax (.axOrIL (.and c t) (.and (.neg c) f)))
  have h3 := tfId_depth (.and c t)
  dsimp only [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth] at h1 h2 h3
  exact Nat.le_trans h1 (by omega)

/-- Generic size bound for `tfIteFalseFwd`. -/
theorem tfIteFalseFwd_size (c t f : BForm) :
    (tfIteFalseFwd c t f).treeSize ≤ 3500 * (c.bSize + t.bSize + f.bSize) + 6000 := by
  dsimp only [tfIteFalseFwd]
  let S := c.bSize + t.bSize + f.bSize
  let p0 := tfSyl (.ax (.axAndER (.neg c) (.and c t))) (.ax (.axAndEL c t))
  have hp0 : p0.treeSize ≤ 50 * S + 60 := by
    have h := tfSyl_size (.ax (.axAndER (.neg c) (.and c t))) (.ax (.axAndEL c t))
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h
    exact Nat.le_trans h (by omega)
  let p1 := tfAndI_under (.ax (.axAndEL (.neg c) (.and c t))) p0
  have hp1 : p1.treeSize ≤ 160 * S + 220 := by
    have h := tfAndI_under_size (.ax (.axAndEL (.neg c) (.and c t))) p0
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h
    exact Nat.le_trans h (by omega)
  have hne : (tfUncurry (tfNegExFalso c f)).treeSize ≤ 450 * S + 700 := by
    have h1 := tfUncurry_size (tfNegExFalso c f); have h2 := tfNegExFalso_size c f
    dsimp only [BForm.bSize] at h1 h2; exact Nat.le_trans h1 (by omega)
  let pL := tfFlip (tfCurry (tfSyl p1 (tfUncurry (tfNegExFalso c f))))
  have hpL : pL.treeSize ≤ 1400 * S + 2400 := by
    have h1 := tfFlip_size (tfCurry (tfSyl p1 (tfUncurry (tfNegExFalso c f))))
    have h2 := tfCurry_size (tfSyl p1 (tfUncurry (tfNegExFalso c f)))
    have h3 := tfSyl_size p1 (tfUncurry (tfNegExFalso c f))
    dsimp only [BForm.bSize] at h1 h2 h3; exact Nat.le_trans h1 (by omega)
  let pR := tfCurry (tfSyl (.ax (.axAndEL (.and (.neg c) f) (.neg c))) (.ax (.axAndER (.neg c) f)))
  have hpR : pR.treeSize ≤ 300 * S + 500 := by
    have h1 := tfCurry_size (tfSyl (.ax (.axAndEL (.and (.neg c) f) (.neg c))) (.ax (.axAndER (.neg c) f)))
    have h2 := tfSyl_size (.ax (.axAndEL (.and (.neg c) f) (.neg c))) (.ax (.axAndER (.neg c) f))
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2
    exact Nat.le_trans h1 (by omega)
  have hor : (tfOrE pL pR).treeSize ≤ 1800 * S + 3200 := by
    have h := tfOrE_size pL pR; dsimp only [BForm.bSize] at h; exact Nat.le_trans h (by omega)
  have hf := tfFlip_size (tfOrE pL pR)
  dsimp only [iteForm, BForm.bSize] at hf
  exact Nat.le_trans hf (by omega)

/-- Generic depth bound for `tfIteFalseFwd`. -/
theorem tfIteFalseFwd_depth (c t f : BForm) :
    (tfIteFalseFwd c t f).treeMaxDepth ≤ max c.bDepth (max t.bDepth f.bDepth) + 16 := by
  dsimp only [tfIteFalseFwd, iteForm]
  let D := max c.bDepth (max t.bDepth f.bDepth)
  have hc : c.bDepth ≤ D := Nat.le_max_left _ _
  have ht : t.bDepth ≤ D := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hf : f.bDepth ≤ D := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  let p0 := tfSyl (.ax (.axAndER (.neg c) (.and c t))) (.ax (.axAndEL c t))
  have hp0 : p0.treeMaxDepth ≤ D + 5 :=
    Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega,
       by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  let p1 := tfAndI_under (.ax (.axAndEL (.neg c) (.and c t))) p0
  have hp1 : p1.treeMaxDepth ≤ D + 7 :=
    Nat.le_trans (tfAndI_under_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega,
       Nat.le_trans hp0 (by omega)⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  have hne : (tfUncurry (tfNegExFalso c f)).treeMaxDepth ≤ D + 9 :=
    Nat.le_trans (tfUncurry_depth _) (Nat.max_le.mpr
      ⟨Nat.le_trans (tfNegExFalso_depth c f) (by omega), by dsimp [BForm.bDepth]; omega⟩)
  let p1b := tfSyl p1 (tfUncurry (tfNegExFalso c f))
  have hp1b : p1b.treeMaxDepth ≤ D + 9 :=
    Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨Nat.le_trans hp1 (by omega), hne⟩, by dsimp [BForm.bDepth]; omega⟩)
  let p2 := tfCurry p1b
  have hp2 : p2.treeMaxDepth ≤ D + 10 :=
    Nat.le_trans (tfCurry_depth _) (Nat.max_le.mpr ⟨Nat.le_trans hp1b (by omega),
      by dsimp [BForm.bDepth]; omega⟩)
  have hp2f : (tfFlip p2).treeMaxDepth ≤ D + 10 :=
    Nat.le_trans (tfFlip_depth _) (Nat.max_le.mpr ⟨hp2, by dsimp [BForm.bDepth]; omega⟩)
  let pR0 := tfSyl (.ax (.axAndEL (.and (.neg c) f) (.neg c))) (.ax (.axAndER (.neg c) f))
  have hpR0 : pR0.treeMaxDepth ≤ D + 6 :=
    Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega,
       by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  let pR := tfCurry pR0
  have hpR : pR.treeMaxDepth ≤ D + 10 :=
    Nat.le_trans (tfCurry_depth _) (Nat.max_le.mpr ⟨Nat.le_trans hpR0 (by omega),
      by dsimp [BForm.bDepth]; omega⟩)
  have hor : (tfOrE (tfFlip p2) pR).treeMaxDepth ≤ D + 10 :=
    Nat.le_trans (tfOrE_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hp2f, hpR⟩,
      by dsimp [BForm.bDepth]; omega⟩)
  exact Nat.le_trans (tfFlip_depth _) (Nat.max_le.mpr ⟨Nat.le_trans hor (by omega),
    by dsimp [BForm.bDepth]; omega⟩)

/-- Generic size bound for `tfIteFalseBwd`. -/
theorem tfIteFalseBwd_size (c t f : BForm) :
    (tfIteFalseBwd c t f).treeSize ≤ 600 * (c.bSize + t.bSize + f.bSize) + 1000 := by
  dsimp only [tfIteFalseBwd, iteForm]
  have h1 := tfCurry_size
    (tfSyl (tfId (.and (.neg c) f)) (.ax (.axOrIR (.and c t) (.and (.neg c) f))))
  have h2 := tfSyl_size (tfId (.and (.neg c) f)) (.ax (.axOrIR (.and c t) (.and (.neg c) f)))
  have h3 := tfId_size (.and (.neg c) f)
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3
  omega

/-- Generic depth bound for `tfIteFalseBwd`. -/
theorem tfIteFalseBwd_depth (c t f : BForm) :
    (tfIteFalseBwd c t f).treeMaxDepth ≤ max c.bDepth (max t.bDepth f.bDepth) + 13 := by
  dsimp only [tfIteFalseBwd, iteForm]
  have h1 := tfCurry_depth
    (tfSyl (tfId (.and (.neg c) f)) (.ax (.axOrIR (.and c t) (.and (.neg c) f))))
  have h2 := tfSyl_depth (tfId (.and (.neg c) f)) (.ax (.axOrIR (.and c t) (.and (.neg c) f)))
  have h3 := tfId_depth (.and (.neg c) f)
  dsimp only [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth] at h1 h2 h3
  omega

attribute [irreducible] tfIteTrueFwd tfIteTrueBwd tfIteFalseFwd tfIteFalseBwd

/-- Size bound for `tfIffIteOfCases`. -/
theorem tfIffIteOfCases_size {c a t f : BForm}
    (hTF : TreeFregeProof (.imp c (.imp a t)))
    (hTB : TreeFregeProof (.imp c (.imp t a)))
    (hFF : TreeFregeProof (.imp (.neg c) (.imp a f)))
    (hFB : TreeFregeProof (.imp (.neg c) (.imp f a))) :
    (tfIffIteOfCases hTF hTB hFF hFB).treeSize ≤
      hTF.treeSize + hTB.treeSize + hFF.treeSize + hFB.treeSize +
        20000 * (c.bSize + a.bSize + t.bSize + f.bSize) + 35000 := by
  dsimp only [tfIffIteOfCases]
  let S := c.bSize + a.bSize + t.bSize + f.bSize
  have hi_sz : (iteForm c t f).bSize = 2 * c.bSize + t.bSize + f.bSize + 4 := by
    dsimp only [iteForm, BForm.bSize]; omega
  let fT := tfCurry (tfMP_under (tfSyl (.ax (.axAndEL c a)) (tfIteTrueBwd c t f)) (tfUncurry hTF))
  let fF := tfCurry (tfMP_under (tfSyl (.ax (.axAndEL (.neg c) a)) (tfIteFalseBwd c t f)) (tfUncurry hFF))
  let bT := tfCurry (tfMP_under (tfSyl (.ax (.axAndEL c (iteForm c t f))) hTB)
    (tfUncurry (tfIteTrueFwd c t f)))
  let bF := tfCurry (tfMP_under (tfSyl (.ax (.axAndEL (.neg c) (iteForm c t f))) hFB)
    (tfUncurry (tfIteFalseFwd c t f)))
  have hfT : fT.treeSize ≤ hTF.treeSize + 1500 * S + 2500 := by
    have h1 := tfCurry_size (tfMP_under (tfSyl (.ax (.axAndEL c a)) (tfIteTrueBwd c t f)) (tfUncurry hTF))
    have h2 := tfMP_under_size (tfSyl (.ax (.axAndEL c a)) (tfIteTrueBwd c t f)) (tfUncurry hTF)
    have h3 := tfSyl_size (.ax (.axAndEL c a)) (tfIteTrueBwd c t f)
    have h4 := tfIteTrueBwd_size c t f; have h5 := tfUncurry_size hTF
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3
    exact Nat.le_trans h1 (by omega)
  have hfF : fF.treeSize ≤ hFF.treeSize + 1500 * S + 2500 := by
    have h1 := tfCurry_size (tfMP_under (tfSyl (.ax (.axAndEL (.neg c) a)) (tfIteFalseBwd c t f)) (tfUncurry hFF))
    have h2 := tfMP_under_size (tfSyl (.ax (.axAndEL (.neg c) a)) (tfIteFalseBwd c t f)) (tfUncurry hFF)
    have h3 := tfSyl_size (.ax (.axAndEL (.neg c) a)) (tfIteFalseBwd c t f)
    have h4 := tfIteFalseBwd_size c t f; have h5 := tfUncurry_size hFF
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3 h5
    exact Nat.le_trans h1 (by omega)
  have hbT : bT.treeSize ≤ hTB.treeSize + 3000 * S + 5000 := by
    have h1 := tfCurry_size (tfMP_under
      (tfSyl (.ax (.axAndEL c (iteForm c t f))) hTB) (tfUncurry (tfIteTrueFwd c t f)))
    have h2 := tfMP_under_size
      (tfSyl (.ax (.axAndEL c (iteForm c t f))) hTB) (tfUncurry (tfIteTrueFwd c t f))
    have h3 := tfSyl_size (.ax (.axAndEL c (iteForm c t f))) hTB
    have h4 := tfUncurry_size (tfIteTrueFwd c t f); have h5 := tfIteTrueFwd_size c t f
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3
    exact Nat.le_trans h1 (by omega)
  have hbF : bF.treeSize ≤ hFB.treeSize + 5500 * S + 9000 := by
    have h1 := tfCurry_size (tfMP_under
      (tfSyl (.ax (.axAndEL (.neg c) (iteForm c t f))) hFB) (tfUncurry (tfIteFalseFwd c t f)))
    have h2 := tfMP_under_size
      (tfSyl (.ax (.axAndEL (.neg c) (iteForm c t f))) hFB) (tfUncurry (tfIteFalseFwd c t f))
    have h3 := tfSyl_size (.ax (.axAndEL (.neg c) (iteForm c t f))) hFB
    have h4 := tfUncurry_size (tfIteFalseFwd c t f); have h5 := tfIteFalseFwd_size c t f
    dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3 h4
    exact Nat.le_trans h1 (by omega)
  have hcs1 := tfCaseSplit_size fT fF
  have hcs2 := tfCaseSplit_size bT bF
  have hii := tfIffIntro_size (tfCaseSplit fT fF) (tfCaseSplit bT bF)
  dsimp only [BForm.bSize] at hcs1 hcs2 hii
  exact Nat.le_trans hii (by omega)

/-- Depth bound for `tfIffIteOfCases`. -/
theorem tfIffIteOfCases_depth {c a t f : BForm}
    (hTF : TreeFregeProof (.imp c (.imp a t)))
    (hTB : TreeFregeProof (.imp c (.imp t a)))
    (hFF : TreeFregeProof (.imp (.neg c) (.imp a f)))
    (hFB : TreeFregeProof (.imp (.neg c) (.imp f a))) :
    (tfIffIteOfCases hTF hTB hFF hFB).treeMaxDepth ≤
      max (max (max hTF.treeMaxDepth hTB.treeMaxDepth) (max hFF.treeMaxDepth hFB.treeMaxDepth))
        (max (max c.bDepth a.bDepth) (max t.bDepth f.bDepth) + 20) := by
  dsimp only [tfIffIteOfCases]
  let D := max (max c.bDepth a.bDepth) (max t.bDepth f.bDepth)
  let M := max (max (max hTF.treeMaxDepth hTB.treeMaxDepth)
    (max hFF.treeMaxDepth hFB.treeMaxDepth)) (D + 20)
  have hB : c.bDepth ≤ D ∧ a.bDepth ≤ D ∧ t.bDepth ≤ D ∧ f.bDepth ≤ D := by omega
  have hM : hTF.treeMaxDepth ≤ M ∧ hTB.treeMaxDepth ≤ M ∧ hFF.treeMaxDepth ≤ M ∧
      hFB.treeMaxDepth ≤ M ∧ D + 20 ≤ M := by omega
  have hite : (iteForm c t f).bDepth ≤ D + 3 := Nat.le_trans (bDepth_iteForm_le c t f) (by omega)
  let fT := tfCurry (tfMP_under (tfSyl (.ax (.axAndEL c a)) (tfIteTrueBwd c t f)) (tfUncurry hTF))
  let fF := tfCurry (tfMP_under (tfSyl (.ax (.axAndEL (.neg c) a)) (tfIteFalseBwd c t f)) (tfUncurry hFF))
  let bT := tfCurry (tfMP_under (tfSyl (.ax (.axAndEL c (iteForm c t f))) hTB) (tfUncurry (tfIteTrueFwd c t f)))
  let bF := tfCurry (tfMP_under
    (tfSyl (.ax (.axAndEL (.neg c) (iteForm c t f))) hFB) (tfUncurry (tfIteFalseFwd c t f)))
  have hfT : fT.treeMaxDepth ≤ M :=
    Nat.le_trans (tfCurry_depth _) (Nat.max_le.mpr ⟨Nat.le_trans (tfMP_under_depth _ _)
      (Nat.max_le.mpr ⟨Nat.max_le.mpr
        ⟨Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
          ⟨by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega,
           Nat.le_trans (tfIteTrueBwd_depth c t f) (by omega)⟩,
          by dsimp [BForm.bDepth]; omega⟩),
         Nat.le_trans (tfUncurry_depth hTF) (Nat.max_le.mpr ⟨hM.1, by omega⟩)⟩,
        by dsimp [BForm.bDepth]; omega⟩), by omega⟩)
  have hfF : fF.treeMaxDepth ≤ M :=
    Nat.le_trans (tfCurry_depth _) (Nat.max_le.mpr ⟨Nat.le_trans (tfMP_under_depth _ _)
      (Nat.max_le.mpr ⟨Nat.max_le.mpr
        ⟨Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
          ⟨by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega,
           Nat.le_trans (tfIteFalseBwd_depth c t f) (by omega)⟩,
          by dsimp [BForm.bDepth]; omega⟩),
         Nat.le_trans (tfUncurry_depth hFF)
          (Nat.max_le.mpr ⟨hM.2.2.1, by dsimp [BForm.bDepth]; omega⟩)⟩,
        by dsimp [BForm.bDepth]; omega⟩), by dsimp [BForm.bDepth]; omega⟩)
  have hbT : bT.treeMaxDepth ≤ M :=
    Nat.le_trans (tfCurry_depth _) (Nat.max_le.mpr ⟨Nat.le_trans (tfMP_under_depth _ _)
      (Nat.max_le.mpr ⟨Nat.max_le.mpr
        ⟨Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
          ⟨by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega, hM.2.1⟩,
          by dsimp [BForm.bDepth]; omega⟩),
         Nat.le_trans (tfUncurry_depth _) (Nat.max_le.mpr
          ⟨Nat.le_trans (tfIteTrueFwd_depth c t f) (by omega), by omega⟩)⟩,
        by dsimp [BForm.bDepth]; omega⟩), by omega⟩)
  have hbF : bF.treeMaxDepth ≤ M :=
    Nat.le_trans (tfCurry_depth _) (Nat.max_le.mpr ⟨Nat.le_trans (tfMP_under_depth _ _)
      (Nat.max_le.mpr ⟨Nat.max_le.mpr
        ⟨Nat.le_trans (tfSyl_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr
          ⟨by dsimp [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega,
           hM.2.2.2.1⟩,
          by dsimp [BForm.bDepth]; omega⟩),
         Nat.le_trans (tfUncurry_depth _) (Nat.max_le.mpr
          ⟨Nat.le_trans (tfIteFalseFwd_depth c t f) (by omega), by dsimp [BForm.bDepth]; omega⟩)⟩,
        by dsimp [BForm.bDepth]; omega⟩), by dsimp [BForm.bDepth]; omega⟩)
  have hcs1 : (tfCaseSplit fT fF).treeMaxDepth ≤ M :=
    Nat.le_trans (tfCaseSplit_depth fT fF)
      (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hfT, hfF⟩, by dsimp [BForm.bDepth]; omega⟩)
  have hcs2 : (tfCaseSplit bT bF).treeMaxDepth ≤ M :=
    Nat.le_trans (tfCaseSplit_depth bT bF)
      (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hbT, hbF⟩, by dsimp [BForm.bDepth]; omega⟩)
  exact Nat.le_trans (tfIffIntro_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hcs1, hcs2⟩, by omega⟩)

attribute [irreducible] tfIffIteOfCases

/-! ## Section 4: Balanced Conjunction (`BalTree`, `BalForest`, `balAnd`) -/

/-- Full binary tree of formulas representing a balanced conjunction. -/
inductive BalTree where
  | leaf (φ : BForm)
  | node (l r : BalTree)
  deriving DecidableEq, Repr

/-- Formula denoted by a `BalTree` conjunction. -/
def BalTree.toForm : BalTree → BForm
  | .leaf φ => φ
  | .node l r => .and l.toForm r.toForm

/-- Tree height of a `BalTree` (`0` for a single leaf). -/
def BalTree.height : BalTree → Nat
  | .leaf _ => 0
  | .node l r => max l.height r.height + 1

/-- List of leaf formulas held in a `BalTree`. -/
def BalTree.leaves : BalTree → List BForm
  | .leaf φ => [φ]
  | .node l r => l.leaves ++ r.leaves

/-- Sum of `bSize` across all leaves of a `BalTree`. -/
def BalTree.leafSizeSum : BalTree → Nat
  | .leaf φ => φ.bSize
  | .node l r => l.leafSizeSum + r.leafSizeSum

/-- Maximum `bDepth` across all leaves of a `BalTree`. -/
def BalTree.maxLeafDepth : BalTree → Nat
  | .leaf φ => φ.bDepth
  | .node l r => max l.maxLeafDepth r.maxLeafDepth

/-- Strict linear formula-size bound: `t.toForm.bSize + 1 ≤ 2 * t.leafSizeSum`. -/
theorem BalTree.toForm_bSize_add_one_le : ∀ t : BalTree, t.toForm.bSize + 1 ≤ 2 * t.leafSizeSum
  | .leaf φ => by dsimp only [BalTree.toForm, BalTree.leafSizeSum]; have := φ.bSize_pos; omega
  | .node l r => by
      have hl := l.toForm_bSize_add_one_le
      have hr := r.toForm_bSize_add_one_le
      dsimp only [BalTree.toForm, BalTree.leafSizeSum, BForm.bSize]; omega

/-- Linear formula-size bound for `BalTree.toForm`: `toForm.bSize ≤ 2 * leafSizeSum`. -/
theorem BalTree.toForm_bSize_le (t : BalTree) : t.toForm.bSize ≤ 2 * t.leafSizeSum := by
  have := t.toForm_bSize_add_one_le; omega

/-- Exact depth bound for `BalTree.toForm`: `toForm.bDepth ≤ t.height + t.maxLeafDepth`. -/
theorem BalTree.toForm_bDepth_le : ∀ t : BalTree, t.toForm.bDepth ≤ t.height + t.maxLeafDepth
  | .leaf φ => by dsimp only [BalTree.toForm, BalTree.height, BalTree.maxLeafDepth]; omega
  | .node l r => by
      have h1 := l.toForm_bDepth_le; have h2 := r.toForm_bDepth_le
      dsimp only [BalTree.toForm, BalTree.height, BalTree.maxLeafDepth, BForm.bDepth]; omega

/-- Every leaf in `t` has `bSize ≤ t.toForm.bSize`. -/
theorem BalTree.mem_bSize_le_toForm : ∀ (t : BalTree) {φ : BForm}, φ ∈ t.leaves → φ.bSize ≤ t.toForm.bSize
  | .leaf ψ, φ, h => by rw [List.mem_singleton.mp h]; exact Nat.le_refl _
  | .node l r, φ, h => by
      dsimp only [BalTree.toForm, BForm.bSize]
      rcases List.mem_append.mp h with hl | hr
      · have := l.mem_bSize_le_toForm hl; omega
      · have := r.mem_bSize_le_toForm hr; omega

/-- Every leaf in `t` has `bDepth ≤ t.toForm.bDepth`. -/
theorem BalTree.mem_bDepth_le_toForm : ∀ (t : BalTree) {φ : BForm}, φ ∈ t.leaves → φ.bDepth ≤ t.toForm.bDepth
  | .leaf ψ, φ, h => by rw [List.mem_singleton.mp h]; exact Nat.le_refl _
  | .node l r, φ, h => by
      dsimp only [BalTree.toForm, BForm.bDepth]
      rcases List.mem_append.mp h with hl | hr
      · have := l.mem_bDepth_le_toForm hl; omega
      · have := r.mem_bDepth_le_toForm hr; omega

/-- If every leaf of `t` has `bDepth ≤ B`, then `t.maxLeafDepth ≤ B`. -/
theorem BalTree.maxLeafDepth_le_of_forall : ∀ (t : BalTree) (B : Nat),
    (∀ φ ∈ t.leaves, φ.bDepth ≤ B) → t.maxLeafDepth ≤ B
  | .leaf φ, _, h => h φ (List.mem_singleton.mpr rfl)
  | .node l r, B, h => Nat.max_le.mpr
      ⟨l.maxLeafDepth_le_of_forall B (fun φ hφ => h φ (List.mem_append.mpr (Or.inl hφ))),
       r.maxLeafDepth_le_of_forall B (fun φ hφ => h φ (List.mem_append.mpr (Or.inr hφ)))⟩

/-- Tree-like projection from a `BalTree` conjunction to any leaf `φ ∈ t.leaves`. -/
def tfBalTreeProj : (t : BalTree) → (φ : BForm) → φ ∈ t.leaves → TreeFregeProof (.imp t.toForm φ)
  | .leaf ψ, φ, h => by
      have hEq : φ = ψ := List.mem_singleton.mp h
      subst hEq; exact tfId φ
  | .node l r, φ, h =>
      if hl : φ ∈ l.leaves then
        tfSyl (.ax (.axAndEL l.toForm r.toForm)) (tfBalTreeProj l φ hl)
      else
        have hr : φ ∈ r.leaves := (List.mem_append.mp h).resolve_left hl
        tfSyl (.ax (.axAndER l.toForm r.toForm)) (tfBalTreeProj r φ hr)

/-- Tree-size bound for `tfBalTreeProj`: `O((t.height + 1) * t.toForm.bSize)`. -/
theorem tfBalTreeProj_size : ∀ (t : BalTree) (φ : BForm) (h : φ ∈ t.leaves),
    (tfBalTreeProj t φ h).treeSize ≤ (t.height + 1) * (25 * t.toForm.bSize + 20)
  | .leaf ψ, φ, h => by
      have hEq : φ = ψ := List.mem_singleton.mp h
      subst hEq; dsimp only [tfBalTreeProj, BalTree.height, BalTree.toForm]
      have hId := tfId_size φ; omega
  | .node l r, φ, h => by
      dsimp only [tfBalTreeProj]
      have hstep : (max l.height r.height + 1 + 1) *
          (25 * (l.toForm.bSize + r.toForm.bSize + 1) + 20) =
          (max l.height r.height + 1) * (25 * (l.toForm.bSize + r.toForm.bSize + 1) + 20) +
          (25 * (l.toForm.bSize + r.toForm.bSize + 1) + 20) := by rw [Nat.add_mul, Nat.one_mul]
      split
      · rename_i hl
        have ih := tfBalTreeProj_size l φ hl
        have hs := tfSyl_size (.ax (.axAndEL l.toForm r.toForm)) (tfBalTreeProj l φ hl)
        have hφ := l.mem_bSize_le_toForm hl
        dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BalTree.toForm, BalTree.height,
          BForm.bSize] at hs ⊢
        have hmul := Nat.mul_le_mul (show l.height + 1 ≤ max l.height r.height + 1 by omega)
          (show 25 * l.toForm.bSize + 20 ≤ 25 * (l.toForm.bSize + r.toForm.bSize + 1) + 20 by omega)
        omega
      · rename_i hl
        have hr : φ ∈ r.leaves := (List.mem_append.mp h).resolve_left hl
        have ih := tfBalTreeProj_size r φ hr
        have hs := tfSyl_size (.ax (.axAndER l.toForm r.toForm)) (tfBalTreeProj r φ hr)
        have hφ := r.mem_bSize_le_toForm hr
        dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BalTree.toForm, BalTree.height,
          BForm.bSize] at hs ⊢
        have hmul := Nat.mul_le_mul (show r.height + 1 ≤ max l.height r.height + 1 by omega)
          (show 25 * r.toForm.bSize + 20 ≤ 25 * (l.toForm.bSize + r.toForm.bSize + 1) + 20 by omega)
        omega

/-- Depth bound for `tfBalTreeProj`: `≤ t.toForm.bDepth + 4`. -/
theorem tfBalTreeProj_depth : ∀ (t : BalTree) (φ : BForm) (h : φ ∈ t.leaves),
    (tfBalTreeProj t φ h).treeMaxDepth ≤ t.toForm.bDepth + 4
  | .leaf ψ, φ, h => by
      have hEq : φ = ψ := List.mem_singleton.mp h
      subst hEq; dsimp only [tfBalTreeProj, BalTree.toForm]; exact tfId_depth φ
  | .node l r, φ, h => by
      dsimp only [tfBalTreeProj]
      split
      · rename_i hl
        have ih := tfBalTreeProj_depth l φ hl
        have hs := tfSyl_depth (.ax (.axAndEL l.toForm r.toForm)) (tfBalTreeProj l φ hl)
        have hφ := l.mem_bDepth_le_toForm hl
        dsimp only [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BalTree.toForm, BForm.bDepth] at hs ⊢
        omega
      · rename_i hl
        have hr : φ ∈ r.leaves := (List.mem_append.mp h).resolve_left hl
        have ih := tfBalTreeProj_depth r φ hr
        have hs := tfSyl_depth (.ax (.axAndER l.toForm r.toForm)) (tfBalTreeProj r φ hr)
        have hφ := r.mem_bDepth_le_toForm hr
        dsimp only [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BalTree.toForm, BForm.bDepth] at hs ⊢
        omega

/-- Binary-counter forest of balanced conjunction trees: slot `r` holds `none` or a complete
balanced binary tree of height `r` (`2 ^ r` leaves). -/
abbrev BalForest := List (Option BalTree)

/-- Conjunction formula denoted by a `BalForest`. -/
def forestForm : BalForest → BForm
  | [] => .top
  | none :: rest => forestForm rest
  | some t :: rest => .and t.toForm (forestForm rest)

/-- All leaf formulas stored in a `BalForest`. -/
def forestLeaves : BalForest → List BForm
  | [] => []
  | none :: rest => forestLeaves rest
  | some t :: rest => t.leaves ++ forestLeaves rest

/-- Sum of `bSize` of all leaves stored in a `BalForest`. -/
def forestLeafSizeSum : BalForest → Nat
  | [] => 0
  | none :: rest => forestLeafSizeSum rest
  | some t :: rest => t.leafSizeSum + forestLeafSizeSum rest

/-- Maximum leaf depth in a `BalForest`. -/
def forestMaxLeafDepth : BalForest → Nat
  | [] => 0
  | none :: rest => forestMaxLeafDepth rest
  | some t :: rest => max t.maxLeafDepth (forestMaxLeafDepth rest)

/-- Invariant certifying that every occupied slot `r` in a `BalForest` (starting at base rank `r`)
has exact height `r`. -/
def forestWellRanked : Nat → BalForest → Prop
  | _, [] => True
  | r, none :: rest => forestWellRanked (r + 1) rest
  | r, some t :: rest => t.height = r ∧ forestWellRanked (r + 1) rest

/-- Binary-counter carry push of a `BalTree` into a `BalForest`. -/
def forestPushTree (t : BalTree) : BalForest → BalForest
  | [] => [some t]
  | none :: rest => some t :: rest
  | some u :: rest => none :: forestPushTree (.node u t) rest

/-- Push a single formula `x` into a `BalForest` as a leaf. -/
def forestPush (x : BForm) (F : BalForest) : BalForest :=
  forestPushTree (.leaf x) F

/-- Balanced conjunction `balAnd L` of a list of formulas built via binary-counter forest pushes. -/
def balAndForest (L : List BForm) : BalForest :=
  L.foldl (fun F x => forestPush x F) []

/-- Balanced conjunction formula `balAnd L : BForm` for any list of formulas `L`. -/
def balAnd (L : List BForm) : BForm :=
  forestForm (balAndForest L)

/-- `forestPushTree` preserves `forestWellRanked` when `t.height = r`. -/
theorem forestPushTree_wellRanked : ∀ (r : Nat) (t : BalTree) (F : BalForest),
    t.height = r → forestWellRanked r F → forestWellRanked r (forestPushTree t F)
  | r, t, [], ht, _ => ⟨ht, trivial⟩
  | r, t, none :: rest, ht, hF => ⟨ht, hF⟩
  | r, t, some u :: rest, ht, ⟨hu, hrest⟩ => by
      dsimp only [forestPushTree, forestWellRanked]
      apply forestPushTree_wellRanked (r + 1) (.node u t) rest
      · dsimp only [BalTree.height]; omega
      · exact hrest

/-- Membership characterization for `forestPushTree`: leaves are exactly `t.leaves` plus `F`'s. -/
theorem mem_forestLeaves_pushTree (t : BalTree) (F : BalForest) (φ : BForm) :
    φ ∈ forestLeaves (forestPushTree t F) ↔ φ ∈ t.leaves ∨ φ ∈ forestLeaves F := by
  induction F generalizing t with
  | nil => simp [forestPushTree, forestLeaves]
  | cons slot rest ih =>
      cases slot with
      | none => simp [forestPushTree, forestLeaves]
      | some u =>
          simp only [forestPushTree, forestLeaves, List.mem_append]
          rw [ih (.node u t)]
          simp only [BalTree.leaves, List.mem_append]
          constructor
          · intro h; rcases h with (h1 | h2) | h3
            · exact Or.inr (Or.inl h1)
            · exact Or.inl h2
            · exact Or.inr (Or.inr h3)
          · intro h; rcases h with h1 | (h2 | h3)
            · exact Or.inl (Or.inr h1)
            · exact Or.inl (Or.inl h2)
            · exact Or.inr h3

/-- Membership characterization for `forestPush`. -/
theorem mem_forestLeaves_push (x : BForm) (F : BalForest) (φ : BForm) :
    φ ∈ forestLeaves (forestPush x F) ↔ φ = x ∨ φ ∈ forestLeaves F := by
  dsimp only [forestPush]
  rw [mem_forestLeaves_pushTree]
  simp [BalTree.leaves]

/-- Leaf size sum after `forestPushTree`. -/
theorem forestLeafSizeSum_pushTree (t : BalTree) (F : BalForest) :
    forestLeafSizeSum (forestPushTree t F) = t.leafSizeSum + forestLeafSizeSum F := by
  induction F generalizing t with
  | nil => simp [forestPushTree, forestLeafSizeSum]
  | cons slot rest ih =>
      cases slot with
      | none => simp [forestPushTree, forestLeafSizeSum]
      | some u =>
          dsimp only [forestPushTree, forestLeafSizeSum]
          rw [ih (.node u t)]
          dsimp only [BalTree.leafSizeSum]
          omega

/-- Maximum leaf depth after `forestPushTree`. -/
theorem forestMaxLeafDepth_pushTree (t : BalTree) (F : BalForest) :
    forestMaxLeafDepth (forestPushTree t F) = max t.maxLeafDepth (forestMaxLeafDepth F) := by
  induction F generalizing t with
  | nil => simp [forestPushTree, forestMaxLeafDepth]
  | cons slot rest ih =>
      cases slot with
      | none => simp [forestPushTree, forestMaxLeafDepth]
      | some u =>
          dsimp only [forestPushTree, forestMaxLeafDepth]
          rw [ih (.node u t)]
          dsimp only [BalTree.maxLeafDepth]
          omega

/-- Linear formula size bound for `forestForm`: `bSize (forestForm F) ≤ 2 * forestLeafSizeSum F + 1`. -/
theorem bSize_forestForm_le : ∀ F : BalForest, (forestForm F).bSize ≤ 2 * forestLeafSizeSum F + 1
  | [] => by decide
  | none :: rest => bSize_forestForm_le rest
  | some t :: rest => by
      have ih := bSize_forestForm_le rest
      have ht := t.toForm_bSize_add_one_le
      dsimp only [forestForm, forestLeafSizeSum, BForm.bSize]; omega

/-- Depth bound for a well-ranked `BalForest`:
`bDepth (forestForm F) ≤ r + F.length + forestMaxLeafDepth F + F.length`. -/
theorem bDepth_forestForm_le : ∀ (r : Nat) (F : BalForest),
    forestWellRanked r F →
    (forestForm F).bDepth ≤ r + 2 * F.length + forestMaxLeafDepth F
  | _, [], _ => by dsimp only [forestForm, BForm.bDepth]; omega
  | r, none :: rest, hF => by
      have ih := bDepth_forestForm_le (r + 1) rest hF
      dsimp only [forestForm, List.length_cons, forestMaxLeafDepth]
      omega
  | r, some t :: rest, ⟨ht, hrest⟩ => by
      have ih := bDepth_forestForm_le (r + 1) rest hrest
      have htd := t.toForm_bDepth_le
      dsimp only [forestForm, List.length_cons, forestMaxLeafDepth, BForm.bDepth]
      omega

/-- Exact count of leaves in a `BalForest` when well-ranked. -/
def forestBinVal : Nat → BalForest → Nat
  | _, [] => 0
  | r, none :: rest => forestBinVal (r + 1) rest
  | r, some _ :: rest => 2 ^ r + forestBinVal (r + 1) rest

/-- `forestPushTree` increments `forestBinVal` by `2 ^ r`. -/
theorem forestBinVal_pushTree (r : Nat) (t : BalTree) (F : BalForest) :
    forestBinVal r (forestPushTree t F) = 2 ^ r + forestBinVal r F := by
  induction F generalizing r t with
  | nil => simp [forestPushTree, forestBinVal]
  | cons slot rest ih =>
      cases slot with
      | none => simp [forestPushTree, forestBinVal]
      | some u =>
          dsimp only [forestPushTree, forestBinVal]
          rw [ih (r + 1) (.node u t), Nat.pow_succ]
          omega

/-- Non-empty trailing-MSB property of `forestPushTree`: `2 ^ (r + F.length - 1) ≤ forestBinVal r F`
whenever the last slot of `F` is occupied (`some _`). -/
def forestTrimmed : BalForest → Prop
  | [] => True
  | [none] => False
  | [some _] => True
  | _ :: y :: rest => forestTrimmed (y :: rest)

/-- `forestPushTree` preserves `forestTrimmed`. -/
theorem forestPushTree_trimmed (t : BalTree) (F : BalForest) (hF : forestTrimmed F) :
    forestTrimmed (forestPushTree t F) := by
  induction F generalizing t with
  | nil => trivial
  | cons slot rest ih =>
      cases rest with
      | nil =>
          cases slot with
          | none => cases hF
          | some u => trivial
      | cons y ys =>
          cases slot with
          | none => exact hF
          | some u =>
              dsimp only [forestPushTree]
              have hsub := ih (.node u t) hF
              cases hpt : forestPushTree (.node u t) (y :: ys) with
              | nil =>
                  have hne : forestPushTree (.node u t) (y :: ys) ≠ [] := by
                    cases y <;> simp [forestPushTree]
                  exact absurd hpt hne
              | cons z zs =>
                  rw [hpt] at hsub
                  exact hsub

/-- Every trimmed non-empty `BalForest` has `2 ^ (r + F.length - 1) ≤ forestBinVal r F`. -/
theorem two_pow_length_le_forestBinVal : ∀ (r : Nat) (F : BalForest),
    forestTrimmed F → F ≠ [] → 2 ^ (r + F.length - 1) ≤ forestBinVal r F
  | r, [], _, hne => absurd rfl hne
  | r, [none], htr, _ => False.elim htr
  | r, [some _], _, _ => by
      simp only [List.length_singleton, Nat.add_sub_cancel, forestBinVal, Nat.add_zero]
      exact Nat.le_refl _
  | r, slot :: y :: ys, htr, _ => by
      have htr' : forestTrimmed (y :: ys) := by cases slot <;> exact htr
      have ih := two_pow_length_le_forestBinVal (r + 1) (y :: ys) htr' (List.cons_ne_nil y ys)
      have hlen : r + (slot :: y :: ys).length - 1 = r + 1 + (y :: ys).length - 1 := by
        simp only [List.length_cons]; omega
      rw [hlen]
      cases slot with
      | none => exact ih
      | some _ =>
          dsimp only [forestBinVal]
          exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- Length of a `BalForest` after `k` pushes is `≤ Nat.log2 k + 1`. -/
theorem forestLength_le_log2 (F : BalForest) (htr : forestTrimmed F) :
    F.length ≤ Nat.log2 (forestBinVal 0 F) + 1 := by
  cases F with
  | nil => exact Nat.zero_le _
  | cons s rest =>
      have hle := two_pow_length_le_forestBinVal 0 (s :: rest) htr (List.cons_ne_nil _ _)
      simp only [Nat.zero_add, List.length_cons, Nat.add_sub_cancel] at hle
      have hpos : forestBinVal 0 (s :: rest) ≠ 0 := by
        have hp := Nat.two_pow_pos rest.length
        omega
      have hlog := (Nat.le_log2 hpos).mpr hle
      simp only [List.length_cons]
      omega

/-- `balAndForest L` has `forestBinVal 0 = L.length`, is well-ranked, and is trimmed. -/
theorem balAndForest_invariants (L : List BForm) :
    forestWellRanked 0 (balAndForest L) ∧
    forestTrimmed (balAndForest L) ∧
    forestBinVal 0 (balAndForest L) = L.length ∧
    forestLeafSizeSum (balAndForest L) = (L.map BForm.bSize).sum ∧
    (∀ φ, φ ∈ forestLeaves (balAndForest L) ↔ φ ∈ L) := by
  dsimp only [balAndForest]
  have aux : ∀ (acc : BalForest) (xs : List BForm),
      forestWellRanked 0 acc → forestTrimmed acc →
      forestWellRanked 0 (xs.foldl (fun F x => forestPush x F) acc) ∧
      forestTrimmed (xs.foldl (fun F x => forestPush x F) acc) ∧
      forestBinVal 0 (xs.foldl (fun F x => forestPush x F) acc) =
        forestBinVal 0 acc + xs.length ∧
      forestLeafSizeSum (xs.foldl (fun F x => forestPush x F) acc) =
        forestLeafSizeSum acc + (xs.map BForm.bSize).sum ∧
      (∀ φ, φ ∈ forestLeaves (xs.foldl (fun F x => forestPush x F) acc) ↔
        φ ∈ forestLeaves acc ∨ φ ∈ xs) := by
    intro acc xs
    induction xs generalizing acc with
    | nil =>
        intro hw ht
        refine ⟨hw, ht, by simp, by simp, fun φ => by simp⟩
    | cons x xs ih =>
        intro hw ht
        simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons]
        have hw' := forestPushTree_wellRanked 0 (.leaf x) acc rfl hw
        have ht' := forestPushTree_trimmed (.leaf x) acc ht
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih (forestPush x acc) hw' ht'
        refine ⟨h1, h2, ?_, ?_, ?_⟩
        · rw [h3]; dsimp only [forestPush]; rw [forestBinVal_pushTree]; simp; omega
        · rw [h4]; dsimp only [forestPush]; rw [forestLeafSizeSum_pushTree]
          dsimp only [BalTree.leafSizeSum]; omega
        · intro φ
          rw [h5 φ, mem_forestLeaves_push]
          simp only [List.mem_cons]
          constructor
          · intro h; rcases h with (rfl | h1) | h2
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl h1
            · exact Or.inr (Or.inr h2)
          · intro h; rcases h with h1 | (rfl | h2)
            · exact Or.inl (Or.inr h1)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr h2
  obtain ⟨h1, h2, h3, h4, h5⟩ := aux [] L trivial trivial
  refine ⟨h1, h2, by simpa [forestBinVal] using h3, by simpa [forestLeafSizeSum] using h4, ?_⟩
  intro φ; simpa [forestLeaves] using h5 φ

/-- Formula size bound for `balAnd L`: `bSize (balAnd L) ≤ 2 * (L.map BForm.bSize).sum + 1`. -/
theorem bSize_balAnd_le (L : List BForm) :
    (balAnd L).bSize ≤ 2 * (L.map BForm.bSize).sum + 1 := by
  dsimp only [balAnd]
  have h1 := bSize_forestForm_le (balAndForest L)
  have h2 := (balAndForest_invariants L).2.2.2.1
  omega

/-- Maximum depth of a list of `BForm`s. -/
def listMaxDepth (L : List BForm) : Nat :=
  L.foldl (fun acc φ => max acc φ.bDepth) 0

/-- Depth bound for `balAnd L`: `bDepth (balAnd L) ≤ 2 * Nat.log2 L.length + listMaxDepth L + 2`. -/
theorem bDepth_balAnd_le (L : List BForm) :
    (balAnd L).bDepth ≤ 2 * Nat.log2 L.length + listMaxDepth L + 2 := by
  dsimp only [balAnd]
  obtain ⟨hwr, htr, hbin, _, hmem⟩ := balAndForest_invariants L
  have hd := bDepth_forestForm_le 0 (balAndForest L) hwr
  have hlen := forestLength_le_log2 (balAndForest L) htr
  rw [hbin] at hlen
  have hmax : forestMaxLeafDepth (balAndForest L) ≤ listMaxDepth L := by
    have aux : ∀ F : BalForest, (∀ φ ∈ forestLeaves F, φ.bDepth ≤ listMaxDepth L) →
        forestMaxLeafDepth F ≤ listMaxDepth L := by
      intro F hF
      induction F with
      | nil => exact Nat.zero_le _
      | cons slot rest ih =>
          cases slot with
          | none => exact ih hF
          | some t =>
              dsimp only [forestMaxLeafDepth]
              exact Nat.max_le.mpr
                ⟨t.maxLeafDepth_le_of_forall _ (fun φ hφ => hF φ (List.mem_append.mpr (Or.inl hφ))),
                 ih (fun φ hφ => hF φ (List.mem_append.mpr (Or.inr hφ)))⟩
    exact aux _ (fun φ hφ => bDepth_le_foldl_max L ((hmem φ).mp hφ))
  omega

/-- Tree-like projection `⊢ forestForm F → φ` for any leaf `φ ∈ forestLeaves F`. -/
def tfForestProj : (F : BalForest) → (φ : BForm) → φ ∈ forestLeaves F →
    TreeFregeProof (.imp (forestForm F) φ)
  | [], _, h => False.elim (List.not_mem_nil h)
  | none :: rest, φ, h => tfForestProj rest φ h
  | some t :: rest, φ, h =>
      if ht : φ ∈ t.leaves then
        tfSyl (.ax (.axAndEL t.toForm (forestForm rest))) (tfBalTreeProj t φ ht)
      else
        have hrest : φ ∈ forestLeaves rest := (List.mem_append.mp h).resolve_left ht
        tfSyl (.ax (.axAndER t.toForm (forestForm rest))) (tfForestProj rest φ hrest)

/-- Every leaf in `F` has `bSize ≤ (forestForm F).bSize`. -/
theorem mem_forestLeaves_bSize_le : ∀ (F : BalForest) {φ : BForm},
    φ ∈ forestLeaves F → φ.bSize ≤ (forestForm F).bSize
  | [], _, h => by cases h
  | none :: rest, φ, h => mem_forestLeaves_bSize_le rest h
  | some t :: rest, φ, h => by
      dsimp only [forestForm, BForm.bSize]
      rcases List.mem_append.mp h with ht | hrest
      · have := t.mem_bSize_le_toForm ht; omega
      · have := mem_forestLeaves_bSize_le rest hrest; omega

/-- Every leaf in `F` has `bDepth ≤ (forestForm F).bDepth`. -/
theorem mem_forestLeaves_bDepth_le : ∀ (F : BalForest) {φ : BForm},
    φ ∈ forestLeaves F → φ.bDepth ≤ (forestForm F).bDepth
  | [], _, h => by cases h
  | none :: rest, φ, h => mem_forestLeaves_bDepth_le rest h
  | some t :: rest, φ, h => by
      dsimp only [forestForm, BForm.bDepth]
      rcases List.mem_append.mp h with ht | hrest
      · have := t.mem_bDepth_le_toForm ht; omega
      · have := mem_forestLeaves_bDepth_le rest hrest; omega

/-- Tree-size bound for `tfForestProj` using the strictly decreasing potential
`r + 2 * F.length + 1`: `O((r + 2 * F.length + 1) * (forestForm F).bSize)`. -/
theorem tfForestProj_size : ∀ (r : Nat) (F : BalForest) (φ : BForm),
    forestWellRanked r F → (h : φ ∈ forestLeaves F) →
    (tfForestProj F φ h).treeSize ≤ (r + 2 * F.length + 1) * (35 * (forestForm F).bSize + 30)
  | _, [], _, _, h => by cases h
  | r, none :: rest, φ, hwr, h => by
      have ih := tfForestProj_size (r + 1) rest φ hwr h
      dsimp only [tfForestProj, forestForm, List.length_cons] at ih ⊢
      have hle : r + 1 + 2 * rest.length + 1 ≤ r + 2 * (rest.length + 1) + 1 := by omega
      exact Nat.le_trans ih (Nat.mul_le_mul_right _ hle)
  | r, some t :: rest, φ, ⟨ht_h, hrest_wr⟩, h => by
      dsimp only [tfForestProj]
      split
      · rename_i ht
        have hproj := tfBalTreeProj_size t φ ht
        rw [ht_h] at hproj
        have hs := tfSyl_size (.ax (.axAndEL t.toForm (forestForm rest))) (tfBalTreeProj t φ ht)
        have hφ := mem_forestLeaves_bSize_le (some t :: rest) h
        dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, forestForm, List.length_cons,
          BForm.bSize] at hs hφ ⊢
        have h1 : (r + 1) * (25 * t.toForm.bSize + 20) ≤
            (r + 2 * rest.length + 2) * (35 * (t.toForm.bSize + (forestForm rest).bSize + 1) + 30) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hstep : (r + 2 * (rest.length + 1) + 1) *
            (35 * (t.toForm.bSize + (forestForm rest).bSize + 1) + 30) =
            (r + 2 * rest.length + 2) * (35 * (t.toForm.bSize + (forestForm rest).bSize + 1) + 30) +
            (35 * (t.toForm.bSize + (forestForm rest).bSize + 1) + 30) := by
          have : r + 2 * (rest.length + 1) + 1 = (r + 2 * rest.length + 2) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        omega
      · rename_i ht
        have hrest : φ ∈ forestLeaves rest := by
          rcases List.mem_append.mp h with h1 | h2
          · exact absurd h1 ht
          · exact h2
        have ih := tfForestProj_size (r + 1) rest φ hrest_wr hrest
        have hs := tfSyl_size (.ax (.axAndER t.toForm (forestForm rest)))
          (tfForestProj rest φ hrest)
        have hφ := mem_forestLeaves_bSize_le rest hrest
        dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, forestForm, List.length_cons,
          BForm.bSize] at hs ⊢
        have h1 : (r + 1 + 2 * rest.length + 1) * (35 * (forestForm rest).bSize + 30) ≤
            (r + 2 * rest.length + 2) * (35 * (t.toForm.bSize + (forestForm rest).bSize + 1) + 30) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hstep : (r + 2 * (rest.length + 1) + 1) *
            (35 * (t.toForm.bSize + (forestForm rest).bSize + 1) + 30) =
            (r + 2 * rest.length + 2) * (35 * (t.toForm.bSize + (forestForm rest).bSize + 1) + 30) +
            (35 * (t.toForm.bSize + (forestForm rest).bSize + 1) + 30) := by
          have : r + 2 * (rest.length + 1) + 1 = (r + 2 * rest.length + 2) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        omega

/-- Depth bound for `tfForestProj`: `≤ (forestForm F).bDepth + 4`. -/
theorem tfForestProj_depth : ∀ (F : BalForest) (φ : BForm) (h : φ ∈ forestLeaves F),
    (tfForestProj F φ h).treeMaxDepth ≤ (forestForm F).bDepth + 4
  | [], _, h => by cases h
  | none :: rest, φ, h => tfForestProj_depth rest φ h
  | some t :: rest, φ, h => by
      dsimp only [tfForestProj]
      split
      · rename_i ht
        have hproj := tfBalTreeProj_depth t φ ht
        have hs := tfSyl_depth (.ax (.axAndEL t.toForm (forestForm rest))) (tfBalTreeProj t φ ht)
        have hφ := mem_forestLeaves_bDepth_le (some t :: rest) h
        dsimp only [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, forestForm, BForm.bDepth] at hs hφ ⊢
        omega
      · rename_i ht
        have hrest : φ ∈ forestLeaves rest := by
          rcases List.mem_append.mp h with h1 | h2
          · exact absurd h1 ht
          · exact h2
        have ih := tfForestProj_depth rest φ hrest
        have hs := tfSyl_depth (.ax (.axAndER t.toForm (forestForm rest)))
          (tfForestProj rest φ hrest)
        have hφ := mem_forestLeaves_bDepth_le rest hrest
        dsimp only [TreeFregeProof.treeMaxDepth, FregeAxiom.formula, forestForm, BForm.bDepth] at hs ⊢
        omega

/-- Tree-like proof of incremental binary-counter push:
`⊢ (forestForm F ∧ t.toForm) → forestForm (forestPushTree t F)`. -/
def tfForestPushTree : (t : BalTree) → (F : BalForest) →
    TreeFregeProof (.imp (.and (forestForm F) t.toForm) (forestForm (forestPushTree t F)))
  | t, [] => tfAndComm .top t.toForm
  | t, none :: rest => tfAndComm (forestForm rest) t.toForm
  | t, some u :: rest =>
      tfSyl (tfAndRotate u.toForm (forestForm rest) t.toForm)
        (tfForestPushTree (.node u t) rest)

/-- Formula-size invariant under `forestPushTree`:
`(forestForm (forestPushTree t F)).bSize ≤ (forestForm F).bSize + t.toForm.bSize + 1`. -/
theorem bSize_forestForm_pushTree_le (t : BalTree) (F : BalForest) :
    (forestForm (forestPushTree t F)).bSize ≤ (forestForm F).bSize + t.toForm.bSize + 1 := by
  induction F generalizing t with
  | nil => dsimp only [forestPushTree, forestForm, BForm.bSize]; omega
  | cons slot rest ih =>
      cases slot with
      | none => dsimp only [forestPushTree, forestForm, BForm.bSize]; omega
      | some u =>
          dsimp only [forestPushTree, forestForm]
          have h := ih (.node u t)
          dsimp only [BalTree.toForm, BForm.bSize] at h ⊢
          omega

/-- Tree-size bound for `tfForestPushTree`:
`O((F.length + 1) * ((forestForm F).bSize + t.toForm.bSize))`. -/
theorem tfForestPushTree_size : ∀ (t : BalTree) (F : BalForest),
    (tfForestPushTree t F).treeSize ≤
      (F.length + 1) * (250 * ((forestForm F).bSize + t.toForm.bSize) + 450)
  | t, [] => by
      dsimp only [tfForestPushTree, forestPushTree, forestForm, List.length_nil]
      have h := tfAndComm_size .top t.toForm
      dsimp only [BForm.bSize] at h ⊢
      exact Nat.le_trans h (by omega)
  | t, none :: rest => by
      dsimp only [tfForestPushTree, forestPushTree, forestForm, List.length_cons]
      have h := tfAndComm_size (forestForm rest) t.toForm
      have hle : 1 * (250 * ((forestForm rest).bSize + t.toForm.bSize) + 450) ≤
          (rest.length + 1 + 1) * (250 * ((forestForm rest).bSize + t.toForm.bSize) + 450) :=
        Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_trans h (by omega)
  | t, some u :: rest => by
      dsimp only [tfForestPushTree]
      have ih := tfForestPushTree_size (.node u t) rest
      have hrot := tfAndRotate_size u.toForm (forestForm rest) t.toForm
      have hs := tfSyl_size (tfAndRotate u.toForm (forestForm rest) t.toForm)
        (tfForestPushTree (.node u t) rest)
      have hpush_sz := bSize_forestForm_pushTree_le (.node u t) rest
      dsimp only [forestPushTree, forestForm, BalTree.toForm, List.length_cons, BForm.bSize] at ih hs hpush_sz ⊢
      have hsum_eq : (forestForm rest).bSize + (u.toForm.bSize + t.toForm.bSize + 1) =
          (u.toForm.bSize + (forestForm rest).bSize + 1) + t.toForm.bSize := by omega
      rw [hsum_eq] at ih
      have hstep : (rest.length + 1 + 1) *
          (250 * (u.toForm.bSize + (forestForm rest).bSize + 1 + t.toForm.bSize) + 450) =
          (rest.length + 1) *
            (250 * (u.toForm.bSize + (forestForm rest).bSize + 1 + t.toForm.bSize) + 450) +
          (250 * (u.toForm.bSize + (forestForm rest).bSize + 1 + t.toForm.bSize) + 450) := by
        rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_trans hs (by omega)

/-- Helper: pushing `t` into `F` produces a forest formula at least as deep as `t.toForm`. -/
private theorem bDepth_toForm_le_forestPushTree (t : BalTree) (F : BalForest) :
    t.toForm.bDepth ≤ (forestForm (forestPushTree t F)).bDepth := by
  induction F generalizing t with
  | nil => dsimp only [forestPushTree, forestForm, BForm.bDepth]; omega
  | cons slot rest ih =>
      cases slot with
      | none => dsimp only [forestPushTree, forestForm, BForm.bDepth]; omega
      | some u =>
          dsimp only [forestPushTree, forestForm]
          have h := ih (.node u t)
          dsimp only [BalTree.toForm, BForm.bDepth] at h
          omega

/-- Depth bound for `tfForestPushTree`:
`≤ max (max (forestForm F).bDepth t.toForm.bDepth) (forestForm (forestPushTree t F)).bDepth + 14`. -/
theorem tfForestPushTree_depth : ∀ (t : BalTree) (F : BalForest),
    (tfForestPushTree t F).treeMaxDepth ≤
      max (max (forestForm F).bDepth t.toForm.bDepth)
        (forestForm (forestPushTree t F)).bDepth + 14
  | t, [] => by
      dsimp only [tfForestPushTree, forestForm, forestPushTree]
      have h := tfAndComm_depth .top t.toForm
      dsimp only [BForm.bDepth] at h ⊢
      exact Nat.le_trans h (by omega)
  | t, none :: rest => by
      dsimp only [tfForestPushTree, forestForm, forestPushTree]
      have h := tfAndComm_depth (forestForm rest) t.toForm
      dsimp only [BForm.bDepth] at h ⊢
      exact Nat.le_trans h (by omega)
  | t, some u :: rest => by
      dsimp only [tfForestPushTree]
      have ih := tfForestPushTree_depth (.node u t) rest
      have hrot := tfAndRotate_depth u.toForm (forestForm rest) t.toForm
      have hs := tfSyl_depth (tfAndRotate u.toForm (forestForm rest) t.toForm)
        (tfForestPushTree (.node u t) rest)
      have hsub := bDepth_toForm_le_forestPushTree (.node u t) rest
      dsimp only [forestPushTree, forestForm, BalTree.toForm, BForm.bDepth] at ih hs hsub ⊢
      exact Nat.le_trans hs (by omega)

attribute [irreducible] tfBalTreeProj tfForestProj tfForestPushTree

/-- Public `balAnd` projection theorem: for any `φ ∈ L`, constructs a tree-like proof
`⊢ balAnd L → φ` of size `O((Nat.log2 L.length + 1) * ∑ bSize)`. -/
def treeFrege_balAnd_proj (L : List BForm) (φ : BForm) (h : φ ∈ L) :
    TreeFregeProof (.imp (balAnd L) φ) :=
  tfForestProj (balAndForest L) φ ((balAndForest_invariants L).2.2.2.2 φ |>.mpr h)

/-- Public `balAnd` incremental introduction theorem: constructs a tree-like proof
`⊢ (balAnd L ∧ x) → balAnd (L ++ [x])`. -/
def treeFrege_balAnd_intro (L : List BForm) (x : BForm) :
    TreeFregeProof (.imp (.and (balAnd L) x) (balAnd (L ++ [x]))) := by
  have heq : balAnd (L ++ [x]) = forestForm (forestPush x (balAndForest L)) := by
    simp [balAnd, balAndForest, List.foldl_append]
  rw [heq]
  exact tfForestPushTree (.leaf x) (balAndForest L)

/-! ## Section 5: Theorem 1 — Krajíček (1994) Theorem 4.4.8 (`TreeFrege ≡_p DAGFrege`) -/

/-- State maintained across the prefix induction of Krajíček's DAG-to-Tree Frege compiler. -/
structure DagToTreeState (steps : List DAGStep) (k : Nat) where
  forest : BalForest
  proof : TreeFregeProof (forestForm forest)
  wellRanked : forestWellRanked 0 forest
  trimmed : forestTrimmed forest
  binVal_eq : forestBinVal 0 forest = k
  sizeSum_eq : forestLeafSizeSum forest = (((steps.take k).map DAGStep.formula).map BForm.bSize).sum
  maxDepth_le : forestMaxLeafDepth forest ≤
    ((steps.take k).map DAGStep.formula).foldl (fun acc ψ => max acc ψ.bDepth) 0
  mem_prefix : ∀ (j : Nat), j < k → (hj' : j < steps.length) →
    (steps[j]).formula ∈ forestLeaves forest

/-- Initial `DagToTreeState` at prefix `k = 0`: empty forest proved by `axTop`. -/
def dagToTreeInit (steps : List DAGStep) : DagToTreeState steps 0 where
  forest := []
  proof := .ax .axTop
  wellRanked := trivial
  trimmed := trivial
  binVal_eq := rfl
  sizeSum_eq := rfl
  maxDepth_le := Nat.le_refl 0
  mem_prefix := fun _ hj _ => absurd hj (Nat.not_lt_zero _)

/-- Helper: `(a * n) * (b * n) = (a * b) * n ^ 2`. -/
theorem mul_sq_assoc (a b n : Nat) : (a * n) * (b * n) = (a * b) * n ^ 2 := by
  rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm n b n, ← Nat.mul_assoc]

/-- Witness for a Modus Ponens step at line `k` of a valid DAG derivation: extracts the
antecedent `ant` and membership proofs of `ant → L_k` and `ant` in the prefix forest. -/
private structure DAGMPPremises (F : BalForest) (concl : BForm) where
  ant : BForm
  memImp : (.imp ant concl) ∈ forestLeaves F
  memAnt : ant ∈ forestLeaves F

/-- Constructive extraction of Modus Ponens premises for step `k`. -/
private def extractDAGMP (steps : List DAGStep) (hv : DAGStepsValid steps) (k : Nat)
    (hk : k < steps.length) (st : DagToTreeState steps k)
    (i j : Nat) (concl : BForm) (hs : steps[k] = .mp i j concl) :
    DAGMPPremises st.forest concl := by
  have hvalid := hv k hk
  rw [hs] at hvalid
  dsimp only [DAGStep.isValid] at hvalid
  cases hi : ((steps.take k).map DAGStep.formula)[i]? with
  | none => rw [hi] at hvalid; simp at hvalid
  | some fi =>
      rw [hi] at hvalid
      cases hj : ((steps.take k).map DAGStep.formula)[j]? with
      | none => rw [hj] at hvalid; simp at hvalid
      | some fj =>
          rw [hj] at hvalid
          cases fi with
          | imp ant c =>
              simp only [decide_eq_true_eq] at hvalid
              obtain ⟨hant, hc⟩ := hvalid
              have hi_lt : i < k := by
                have h := (List.getElem?_eq_some_iff.mp hi).1
                simp only [List.length_map, List.length_take] at h; omega
              have hj_lt : j < k := by
                have h := (List.getElem?_eq_some_iff.mp hj).1
                simp only [List.length_map, List.length_take] at h; omega
              have hi_eq : (steps[i]'(Nat.lt_trans hi_lt hk)).formula = .imp ant concl := by
                have h := (List.getElem?_eq_some_iff.mp hi).2
                simp only [List.getElem_map, List.getElem_take] at h; rw [← hc]; exact h
              have hj_eq : (steps[j]'(Nat.lt_trans hj_lt hk)).formula = ant := by
                have h := (List.getElem?_eq_some_iff.mp hj).2
                simp only [List.getElem_map, List.getElem_take] at h; exact h.trans hant.symm
              exact
                { ant := ant
                  memImp := Eq.mp (congrArg (fun f => f ∈ forestLeaves st.forest) hi_eq)
                    (st.mem_prefix i hi_lt (Nat.lt_trans hi_lt hk))
                  memAnt := Eq.mp (congrArg (fun f => f ∈ forestLeaves st.forest) hj_eq)
                    (st.mem_prefix j hj_lt (Nat.lt_trans hj_lt hk)) }
          | var _ | bot | top | neg _ | and _ _ | or _ _ => simp at hvalid

/-- Helper: derive `forestForm F → s.formula` for a given step `s` with `steps[k] = s`. -/
private def dagToTreeStepImpAux (steps : List DAGStep) (hv : DAGStepsValid steps) (k : Nat)
    (hk : k < steps.length) (st : DagToTreeState steps k) :
    (s : DAGStep) → steps[k] = s → TreeFregeProof (.imp (forestForm st.forest) s.formula)
  | .ax a, _ => tfWeaken (forestForm st.forest) (.ax a)
  | .mp i j concl, hs =>
      let w := extractDAGMP steps hv k hk st i j concl hs
      tfMP_under (tfForestProj st.forest (.imp w.ant concl) w.memImp)
        (tfForestProj st.forest w.ant w.memAnt)

/-- Helper: extract the `h_imp` derivation of `forestForm F → L_k` cleanly for modularity. -/
def dagToTreeStepImp (steps : List DAGStep) (hv : DAGStepsValid steps) (k : Nat)
    (hk : k < steps.length) (st : DagToTreeState steps k) :
    TreeFregeProof (.imp (forestForm st.forest) (steps[k]).formula) :=
  dagToTreeStepImpAux steps hv k hk st steps[k] rfl

/-- Sum of formula sizes of any prefix `steps.take k` is `≤` total sum across `steps`. -/
private theorem take_dagSteps_bSize_sum_le (steps : List DAGStep) (k : Nat) :
    (((steps.take k).map DAGStep.formula).map BForm.bSize).sum ≤
      ((steps.map DAGStep.formula).map BForm.bSize).sum := by
  have h1 := congrArg (fun l => ((l.map DAGStep.formula).map BForm.bSize).sum)
    (List.take_append_drop k steps)
  simp only [List.map_append, List.sum_append] at h1
  omega

/-- Length of `steps` is `≤` sum of formula sizes across `steps`. -/
private theorem dagSteps_length_le_sum : ∀ l : List DAGStep,
    l.length ≤ ((l.map DAGStep.formula).map BForm.bSize).sum
  | [] => Nat.le_refl 0
  | x :: xs => by
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := x.formula.bSize_pos
      have := dagSteps_length_le_sum xs
      omega

private theorem dagToTreeStepImpAux_size_le (steps : List DAGStep) (hv : DAGStepsValid steps)
    (k : Nat) (hk : k < steps.length) (st : DagToTreeState steps k)
    (s : DAGStep) (hs : steps[k] = s) :
    let S := ((steps.map DAGStep.formula).map BForm.bSize).sum
    (dagToTreeStepImpAux steps hv k hk st s hs).treeSize ≤ 600 * (S + 1) ^ 2 := by
  intro S
  have htake_sum := take_dagSteps_bSize_sum_le steps k
  have hLk_le : s.formula.bSize ≤ S := by
    rw [← hs]
    exact nat_le_sum_of_mem
      (List.mem_map.mpr ⟨(steps[k]).formula, List.mem_map.mpr ⟨steps[k], List.getElem_mem hk, rfl⟩, rfl⟩)
  have hF_sz : (forestForm st.forest).bSize ≤ 2 * S + 1 := by
    have h1 := bSize_forestForm_le st.forest
    rw [st.sizeSum_eq] at h1; dsimp only [S] at htake_sum ⊢; omega
  have hF_len : st.forest.length ≤ S + 1 := by
    have h1 := forestLength_le_log2 st.forest st.trimmed
    rw [st.binVal_eq] at h1
    have hlog := Nat.log2_le_self k
    have hlen := dagSteps_length_le_sum steps
    dsimp only [S]; omega
  have hlin : S + 1 ≤ (S + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right (S + 1) (Nat.succ_pos S)
  cases s with
  | ax a =>
      dsimp only [dagToTreeStepImpAux, DAGStep.formula] at hLk_le ⊢
      have hwe := tfWeaken_size (forestForm st.forest) (.ax a)
      dsimp only [TreeFregeProof.treeSize] at hwe; omega
  | mp i j concl =>
      dsimp only [dagToTreeStepImpAux, DAGStep.formula] at hLk_le ⊢
      let w := extractDAGMP steps hv k hk st i j concl hs
      have hpi := tfForestProj_size 0 st.forest (.imp w.ant concl) st.wellRanked w.memImp
      have hpj := tfForestProj_size 0 st.forest w.ant st.wellRanked w.memAnt
      have hmp := tfMP_under_size (tfForestProj st.forest (.imp w.ant concl) w.memImp)
        (tfForestProj st.forest w.ant w.memAnt)
      have hant_sz : w.ant.bSize ≤ 2 * S + 1 :=
        Nat.le_trans (mem_forestLeaves_bSize_le st.forest w.memAnt) hF_sz
      have hproj_mul : (0 + 2 * st.forest.length + 1) *
          (35 * (forestForm st.forest).bSize + 30) ≤ 240 * (S + 1) ^ 2 := by
        have h1 : 0 + 2 * st.forest.length + 1 ≤ 3 * (S + 1) := by omega
        have h2 : 35 * (forestForm st.forest).bSize + 30 ≤ 80 * (S + 1) := by omega
        have h3 := Nat.mul_le_mul h1 h2
        rw [mul_sq_assoc] at h3; omega
      exact Nat.le_trans hmp (by omega)

/-- Size bound for `dagToTreeStepImp`: `≤ 600 * (S + 1) ^ 2`. -/
theorem dagToTreeStepImp_size_le (steps : List DAGStep) (hv : DAGStepsValid steps) (k : Nat)
    (hk : k < steps.length) (st : DagToTreeState steps k) :
    let S := ((steps.map DAGStep.formula).map BForm.bSize).sum
    (dagToTreeStepImp steps hv k hk st).treeSize ≤ 600 * (S + 1) ^ 2 :=
  dagToTreeStepImpAux_size_le steps hv k hk st steps[k] rfl

private theorem dagToTreeStepImpAux_depth_le (steps : List DAGStep) (hv : DAGStepsValid steps)
    (k : Nat) (hk : k < steps.length) (st : DagToTreeState steps k)
    (s : DAGStep) (hs : steps[k] = s) :
    (dagToTreeStepImpAux steps hv k hk st s hs).treeMaxDepth ≤
      max (forestForm st.forest).bDepth s.formula.bDepth + 4 := by
  cases s with
  | ax a =>
      dsimp only [dagToTreeStepImpAux, DAGStep.formula]
      have hwe := tfWeaken_depth (forestForm st.forest) (.ax a)
      dsimp only [TreeFregeProof.treeMaxDepth] at hwe; omega
  | mp i j concl =>
      dsimp only [dagToTreeStepImpAux, DAGStep.formula]
      let w := extractDAGMP steps hv k hk st i j concl hs
      have hpi := tfForestProj_depth st.forest (.imp w.ant concl) w.memImp
      have hpj := tfForestProj_depth st.forest w.ant w.memAnt
      have hmp := tfMP_under_depth (tfForestProj st.forest (.imp w.ant concl) w.memImp)
        (tfForestProj st.forest w.ant w.memAnt)
      have hant_d : w.ant.bDepth ≤ (forestForm st.forest).bDepth :=
        mem_forestLeaves_bDepth_le st.forest w.memAnt
      exact Nat.le_trans hmp (by omega)

/-- Depth bound for `dagToTreeStepImp`:
`≤ max (forestForm st.forest).bDepth (steps[k]).formula.bDepth + 4`. -/
theorem dagToTreeStepImp_depth_le (steps : List DAGStep) (hv : DAGStepsValid steps) (k : Nat)
    (hk : k < steps.length) (st : DagToTreeState steps k) :
    (dagToTreeStepImp steps hv k hk st).treeMaxDepth ≤
      max (forestForm st.forest).bDepth (steps[k]).formula.bDepth + 4 :=
  dagToTreeStepImpAux_depth_le steps hv k hk st steps[k] rfl

attribute [irreducible] dagToTreeStepImp

/-- Clean version of `dagToTreeStep` delegating the premise-to-line step to `dagToTreeStepImp`. -/
def dagToTreeStepClean (steps : List DAGStep) (hv : DAGStepsValid steps) (k : Nat)
    (hk : k < steps.length) (st : DagToTreeState steps k) :
    DagToTreeState steps (k + 1) :=
  let Lk := (steps[k]).formula
  let F := st.forest
  let h_imp := dagToTreeStepImp steps hv k hk st
  let h_step : TreeFregeProof (.imp (forestForm F) (forestForm (forestPush Lk F))) :=
    tfSyl (tfAndI_under (tfId (forestForm F)) h_imp) (tfForestPushTree (.leaf Lk) F)
  { forest := forestPush Lk F
    proof := .mp h_step st.proof
    wellRanked := forestPushTree_wellRanked 0 (.leaf Lk) F rfl st.wellRanked
    trimmed := forestPushTree_trimmed (.leaf Lk) F st.trimmed
    binVal_eq := by
      dsimp only [forestPush]
      rw [forestBinVal_pushTree, st.binVal_eq]; simp; omega
    sizeSum_eq := by
      dsimp only [forestPush]
      rw [forestLeafSizeSum_pushTree, st.sizeSum_eq]
      dsimp only [BalTree.leafSizeSum]
      rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      dsimp only [Lk]; omega
    maxDepth_le := by
      dsimp only [forestPush, F]
      rw [forestMaxLeafDepth_pushTree]
      dsimp only [BalTree.maxLeafDepth]
      rw [List.take_succ_eq_append_getElem hk, List.map_append, List.foldl_append]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      have h1 := st.maxDepth_le
      dsimp only [Lk]; omega
    mem_prefix := fun j hj hj' => by
      rw [mem_forestLeaves_push]
      by_cases hjk : j = k
      · subst hjk; exact Or.inl rfl
      · exact Or.inr (st.mem_prefix j (by omega) hj') }

/-- Tree-size increase of one `dagToTreeStepClean`: `≤ st.proof.treeSize + 3000 * (S + 1) ^ 2`. -/
theorem dagToTreeStepClean_size_le (steps : List DAGStep) (hv : DAGStepsValid steps) (k : Nat)
    (hk : k < steps.length) (st : DagToTreeState steps k) :
    let S := ((steps.map DAGStep.formula).map BForm.bSize).sum
    (dagToTreeStepClean steps hv k hk st).proof.treeSize ≤
      st.proof.treeSize + 3000 * (S + 1) ^ 2 := by
  intro S
  have htake_sum := take_dagSteps_bSize_sum_le steps k
  have hLk_le : (steps[k]).formula.bSize ≤ S :=
    nat_le_sum_of_mem
      (List.mem_map.mpr ⟨(steps[k]).formula, List.mem_map.mpr ⟨steps[k], List.getElem_mem hk, rfl⟩, rfl⟩)
  have hF_sz : (forestForm st.forest).bSize ≤ 2 * S + 1 := by
    have h1 := bSize_forestForm_le st.forest
    rw [st.sizeSum_eq] at h1; dsimp only [S] at htake_sum ⊢; omega
  have hF_len : st.forest.length ≤ S + 1 := by
    have h1 := forestLength_le_log2 st.forest st.trimmed
    rw [st.binVal_eq] at h1
    have hlog := Nat.log2_le_self k
    have hlen := dagSteps_length_le_sum steps
    dsimp only [S]; omega
  have hpush_sz := bSize_forestForm_pushTree_le (.leaf (steps[k]).formula) st.forest
  dsimp only [BalTree.toForm] at hpush_sz
  have himp : (dagToTreeStepImp steps hv k hk st).treeSize ≤ 600 * (S + 1) ^ 2 :=
    dagToTreeStepImp_size_le steps hv k hk st
  dsimp only [dagToTreeStepClean, TreeFregeProof.treeSize]
  have hsyl := tfSyl_size
    (tfAndI_under (tfId (forestForm st.forest)) (dagToTreeStepImp steps hv k hk st))
    (tfForestPushTree (.leaf (steps[k]).formula) st.forest)
  have hand := tfAndI_under_size (tfId (forestForm st.forest)) (dagToTreeStepImp steps hv k hk st)
  have hid := tfId_size (forestForm st.forest)
  have hpt := tfForestPushTree_size (.leaf (steps[k]).formula) st.forest
  dsimp only [forestPush, BalTree.toForm, BForm.bSize] at hsyl hand hpt ⊢
  have hpt_bound : (st.forest.length + 1) *
      (250 * ((forestForm st.forest).bSize + (steps[k]).formula.bSize) + 450) ≤
      1600 * (S + 1) ^ 2 := by
    have h1 : st.forest.length + 1 ≤ 2 * (S + 1) := by omega
    have h2 : 250 * ((forestForm st.forest).bSize + (steps[k]).formula.bSize) + 450 ≤
        800 * (S + 1) := by omega
    have h3 := Nat.mul_le_mul h1 h2
    rw [mul_sq_assoc] at h3; omega
  have hlin : S + 1 ≤ (S + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right (S + 1) (Nat.succ_pos S)
  omega

/-- Depth bound for `dagToTreeStepClean`. -/
theorem dagToTreeStepClean_depth_le (steps : List DAGStep) (hv : DAGStepsValid steps) (k : Nat)
    (hk : k < steps.length) (st : DagToTreeState steps k) :
    let D := (steps.map DAGStep.formula).foldl (fun acc ψ => max acc ψ.bDepth) 0
    (dagToTreeStepClean steps hv k hk st).proof.treeMaxDepth ≤
      max st.proof.treeMaxDepth (D + 2 * Nat.log2 (steps.length + 1) + 18) := by
  intro D
  let B := D + 2 * Nat.log2 (steps.length + 1)
  let M := max st.proof.treeMaxDepth (B + 18)
  have hB : B + 18 ≤ M := Nat.le_max_right _ _
  have hstM : st.proof.treeMaxDepth ≤ M := Nat.le_max_left _ _
  have hLk_d : (steps[k]).formula.bDepth ≤ D :=
    bDepth_le_foldl_max (steps.map DAGStep.formula)
      (List.mem_map.mpr ⟨steps[k], List.getElem_mem hk, rfl⟩)
  have htake_d : ∀ m ≤ steps.length,
      ((steps.take m).map DAGStep.formula).foldl (fun acc ψ => max acc ψ.bDepth) 0 ≤ D := by
    intro m _
    apply foldl_max_le_of_forall _ 0 D (Nat.zero_le D)
    intro ψ hψ
    apply bDepth_le_foldl_max
    rw [List.mem_map] at hψ ⊢
    obtain ⟨s, hs, rfl⟩ := hψ
    exact ⟨s, List.mem_of_mem_take hs, rfl⟩
  have hF_d : (forestForm st.forest).bDepth ≤ B + 2 := by
    have h1 := bDepth_forestForm_le 0 st.forest st.wellRanked
    have h2 := forestLength_le_log2 st.forest st.trimmed
    rw [st.binVal_eq] at h2
    have hlog_mono : Nat.log2 k ≤ Nat.log2 (steps.length + 1) := nat_log2_mono (by omega)
    have h3 := Nat.le_trans st.maxDepth_le (htake_d k (Nat.le_of_lt hk))
    dsimp only [B]; omega
  have hF'_d : (forestForm (forestPush (steps[k]).formula st.forest)).bDepth ≤ B + 2 := by
    have hwr' := forestPushTree_wellRanked 0 (.leaf (steps[k]).formula) st.forest rfl st.wellRanked
    have htr' := forestPushTree_trimmed (.leaf (steps[k]).formula) st.forest st.trimmed
    have h1 := bDepth_forestForm_le 0 (forestPush (steps[k]).formula st.forest) hwr'
    have h2 := forestLength_le_log2 (forestPush (steps[k]).formula st.forest) htr'
    dsimp only [forestPush] at h1 h2 ⊢
    rw [forestBinVal_pushTree, st.binVal_eq] at h2
    simp only [Nat.pow_zero] at h2
    have hlog_mono : Nat.log2 (1 + k) ≤ Nat.log2 (steps.length + 1) := nat_log2_mono (by omega)
    rw [forestMaxLeafDepth_pushTree] at h1
    dsimp only [BalTree.maxLeafDepth] at h1
    have h3 := Nat.le_trans st.maxDepth_le (htake_d k (Nat.le_of_lt hk))
    dsimp only [B]; omega
  dsimp only [dagToTreeStepClean, TreeFregeProof.treeMaxDepth]
  have hid : (tfId (forestForm st.forest)).treeMaxDepth ≤ M :=
    Nat.le_trans (tfId_depth _) (by omega)
  have himp : (dagToTreeStepImp steps hv k hk st).treeMaxDepth ≤ M :=
    Nat.le_trans (dagToTreeStepImp_depth_le steps hv k hk st) (by omega)
  have hand : (tfAndI_under (tfId (forestForm st.forest)) (dagToTreeStepImp steps hv k hk st)).treeMaxDepth ≤ M :=
    Nat.le_trans (tfAndI_under_depth _ _) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hid, himp⟩, by omega⟩)
  have hpt : (tfForestPushTree (.leaf (steps[k]).formula) st.forest).treeMaxDepth ≤ M := by
    have h := tfForestPushTree_depth (.leaf (steps[k]).formula) st.forest
    dsimp only [BalTree.toForm] at h
    dsimp only [forestPush] at hF'_d
    exact Nat.le_trans h (by omega)
  have hsyl : (tfSyl (tfAndI_under (tfId (forestForm st.forest)) (dagToTreeStepImp steps hv k hk st))
      (tfForestPushTree (.leaf (steps[k]).formula) st.forest)).treeMaxDepth ≤ M := by
    have h := tfSyl_depth
      (tfAndI_under (tfId (forestForm st.forest)) (dagToTreeStepImp steps hv k hk st))
      (tfForestPushTree (.leaf (steps[k]).formula) st.forest)
    dsimp only [BalTree.toForm, BForm.bDepth] at h
    dsimp only [forestPush] at hF'_d
    exact Nat.le_trans h (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hand, hpt⟩, by omega⟩)
  exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨hsyl, hstM⟩⟩

/-- Iterate `dagToTreeStepClean` across lines `0 .. m - 1` of a valid DAG derivation. -/
def dagToTreeRun (steps : List DAGStep) (hv : DAGStepsValid steps) :
    (m : Nat) → m ≤ steps.length → DagToTreeState steps m
  | 0, _ => dagToTreeInit steps
  | m + 1, hm =>
      dagToTreeStepClean steps hv m (by omega) (dagToTreeRun steps hv m (by omega))

/-- Tree-size bound after `m` prefix steps: `≤ 1 + m * (3000 * (S + 1) ^ 2)`. -/
theorem dagToTreeRun_size_le (steps : List DAGStep) (hv : DAGStepsValid steps) :
    ∀ (m : Nat) (hm : m ≤ steps.length),
      let S := ((steps.map DAGStep.formula).map BForm.bSize).sum
      (dagToTreeRun steps hv m hm).proof.treeSize ≤ 1 + m * (3000 * (S + 1) ^ 2)
  | 0, _ => by
      dsimp only [dagToTreeRun, dagToTreeInit, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]
      omega
  | m + 1, hm => by
      dsimp only [dagToTreeRun]
      have ih := dagToTreeRun_size_le steps hv m (by omega)
      have hst := dagToTreeStepClean_size_le steps hv m (by omega) (dagToTreeRun steps hv m (by omega))
      dsimp only at ih hst ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Depth bound after `m` prefix steps:
`≤ D + 2 * Nat.log2 (steps.length + 1) + 18`. -/
theorem dagToTreeRun_depth_le (steps : List DAGStep) (hv : DAGStepsValid steps) :
    ∀ (m : Nat) (hm : m ≤ steps.length),
      let D := (steps.map DAGStep.formula).foldl (fun acc ψ => max acc ψ.bDepth) 0
      (dagToTreeRun steps hv m hm).proof.treeMaxDepth ≤
        D + 2 * Nat.log2 (steps.length + 1) + 18
  | 0, _ => by
      dsimp only [dagToTreeRun, dagToTreeInit, TreeFregeProof.treeMaxDepth, FregeAxiom.formula,
        BForm.bDepth]
      omega
  | m + 1, hm => by
      dsimp only [dagToTreeRun]
      have ih := dagToTreeRun_depth_le steps hv m (by omega)
      have hst := dagToTreeStepClean_depth_le steps hv m (by omega)
        (dagToTreeRun steps hv m (by omega))
      dsimp only at ih hst ⊢
      omega

/-- **Krajíček (1994) Theorem 4.4.8 Compiler (`dagToTreeFrege`):**
Transforms any `DAGFregeProof φ` into a `TreeFregeProof φ` by compiling the balanced prefix
conjunction forest `F_s` in a single tree-like pass (using each `P_{k-1}` once) and projecting
the final formula `φ`. -/
def dagToTreeFrege {φ : BForm} (π : DAGFregeProof φ) : TreeFregeProof φ :=
  let st := dagToTreeRun π.steps π.valid π.steps.length (Nat.le_refl _)
  have hpos : 0 < π.steps.length := list_length_pos_of_ne_nil π.nonempty
  have hlast : (π.steps[π.steps.length - 1]'(by omega)).formula = φ := by
    rw [← List.getLast_eq_getElem π.nonempty, π.concl_eq]
  have hmem : φ ∈ forestLeaves st.forest :=
    Eq.mp (congrArg (fun f => f ∈ forestLeaves st.forest) hlast)
      (st.mem_prefix (π.steps.length - 1) (by omega) (by omega))
  .mp (tfForestProj st.forest φ hmem) st.proof

/-- **Theorem 1 (Krajíček 1994, Theorem 4.4.8 — Cubic Tree-Size Bound):**
Every `DAGFregeProof φ` of symbol size `S = π.dagSize` compiles constructively into a
`TreeFregeProof φ` of tree size `≤ 3500 * (π.dagSize + 1) ^ 3`. -/
theorem treeFrege_p_simulates_dagFrege {φ : BForm} (π : DAGFregeProof φ) :
    (dagToTreeFrege π).treeSize ≤ 3500 * (π.dagSize + 1) ^ 3 := by
  dsimp only [dagToTreeFrege, TreeFregeProof.treeSize]
  let st := dagToTreeRun π.steps π.valid π.steps.length (Nat.le_refl _)
  have hpos : 0 < π.steps.length := list_length_pos_of_ne_nil π.nonempty
  have hlast : (π.steps[π.steps.length - 1]'(by omega)).formula = φ := by
    rw [← List.getLast_eq_getElem π.nonempty, π.concl_eq]
  have hmem : φ ∈ forestLeaves st.forest :=
    Eq.mp (congrArg (fun f => f ∈ forestLeaves st.forest) hlast)
      (st.mem_prefix (π.steps.length - 1) (by omega) (by omega))
  have hrun : st.proof.treeSize ≤ 1 + π.steps.length * (3000 * (π.dagSize + 1) ^ 2) :=
    dagToTreeRun_size_le π.steps π.valid π.steps.length (Nat.le_refl _)
  have hproj := tfForestProj_size 0 st.forest φ st.wellRanked hmem
  have hlen : π.steps.length ≤ π.dagSize := π.length_le_dagSize
  have hF_sz : (forestForm st.forest).bSize ≤ 2 * π.dagSize + 1 := by
    have h1 := bSize_forestForm_le st.forest
    rw [st.sizeSum_eq, List.take_length] at h1
    dsimp only [DAGFregeProof.dagSize, DAGFregeProof.lines]; omega
  have hF_len : st.forest.length ≤ π.dagSize + 1 := by
    have h1 := forestLength_le_log2 st.forest st.trimmed
    rw [st.binVal_eq] at h1
    have hlog := Nat.log2_le_self π.steps.length; omega
  have hφ_sz : φ.bSize ≤ π.dagSize := by
    have h1 := congrArg BForm.bSize hlast
    have h2 := π.line_bSize_le_dagSize (show π.steps.length - 1 < π.steps.length by omega)
    omega
  have hproj_sq : (0 + 2 * st.forest.length + 1) * (35 * (forestForm st.forest).bSize + 30) ≤
      240 * (π.dagSize + 1) ^ 2 := by
    have h1 : 0 + 2 * st.forest.length + 1 ≤ 3 * (π.dagSize + 1) := by omega
    have h2 : 35 * (forestForm st.forest).bSize + 30 ≤ 80 * (π.dagSize + 1) := by omega
    have h3 := Nat.mul_le_mul h1 h2
    rw [mul_sq_assoc] at h3; omega
  have hsq_le_cube : (π.dagSize + 1) ^ 2 ≤ (π.dagSize + 1) ^ 3 := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hlin_le_cube : π.dagSize + 1 ≤ (π.dagSize + 1) ^ 3 := by
    have h1 : π.dagSize + 1 ≤ (π.dagSize + 1) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact Nat.le_trans h1 hsq_le_cube
  have hrun_cube : π.steps.length * (3000 * (π.dagSize + 1) ^ 2) ≤
      3000 * (π.dagSize + 1) ^ 3 := by
    have h1 : π.steps.length * (3000 * (π.dagSize + 1) ^ 2) ≤
        (π.dagSize + 1) * (3000 * (π.dagSize + 1) ^ 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (π.dagSize + 1) * (3000 * (π.dagSize + 1) ^ 2) = 3000 * (π.dagSize + 1) ^ 3 := by
      rw [Nat.mul_left_comm, ← Nat.pow_succ']
    omega
  change φ.bSize + (tfForestProj st.forest φ hmem).treeSize + st.proof.treeSize ≤ _
  omega

/-- **Logarithmic Depth Preservation of `dagToTreeFrege`:**
`dagToTreeFrege π` adds only `2 * Nat.log2 (π.dagSize + 1) + 18` to the maximum formula depth,
so `O(log S)`-depth DAG Frege proofs compile to `O(log S)`-depth tree-like Frege proofs! -/
theorem dagToTreeFrege_depth_le {φ : BForm} (π : DAGFregeProof φ) :
    (dagToTreeFrege π).treeMaxDepth ≤ π.dagMaxDepth + 2 * Nat.log2 (π.dagSize + 1) + 18 := by
  dsimp only [dagToTreeFrege, TreeFregeProof.treeMaxDepth]
  let st := dagToTreeRun π.steps π.valid π.steps.length (Nat.le_refl _)
  have hpos : 0 < π.steps.length := list_length_pos_of_ne_nil π.nonempty
  have hlast : (π.steps[π.steps.length - 1]'(by omega)).formula = φ := by
    rw [← List.getLast_eq_getElem π.nonempty, π.concl_eq]
  have hmem : φ ∈ forestLeaves st.forest :=
    Eq.mp (congrArg (fun f => f ∈ forestLeaves st.forest) hlast)
      (st.mem_prefix (π.steps.length - 1) (by omega) (by omega))
  have hrun : st.proof.treeMaxDepth ≤ π.dagMaxDepth + 2 * Nat.log2 (π.steps.length + 1) + 18 :=
    dagToTreeRun_depth_le π.steps π.valid π.steps.length (Nat.le_refl _)
  have hproj := tfForestProj_depth st.forest φ hmem
  have hφ_d : φ.bDepth ≤ π.dagMaxDepth := by
    have h1 := congrArg BForm.bDepth hlast
    have h2 := π.bDepth_le_dagMaxDepth (show π.steps.length - 1 < π.steps.length by omega)
    omega
  have hlen : π.steps.length ≤ π.dagSize := π.length_le_dagSize
  have hlog : Nat.log2 (π.steps.length + 1) ≤ Nat.log2 (π.dagSize + 1) :=
    nat_log2_mono (by omega)
  have hF_d : (forestForm st.forest).bDepth ≤ π.dagMaxDepth + 2 * Nat.log2 (π.dagSize + 1) + 2 := by
    have h1 := bDepth_forestForm_le 0 st.forest st.wellRanked
    have h2 := forestLength_le_log2 st.forest st.trimmed
    rw [st.binVal_eq] at h2
    have hlog2 : Nat.log2 π.steps.length ≤ Nat.log2 (π.dagSize + 1) :=
      nat_log2_mono (by omega)
    have h3 := st.maxDepth_le
    rw [List.take_length] at h3
    change forestMaxLeafDepth st.forest ≤ π.dagMaxDepth at h3
    omega
  change max φ.bDepth (max (tfForestProj st.forest φ hmem).treeMaxDepth st.proof.treeMaxDepth) ≤ _
  omega

/-- **Theorem 1 Synthesis (`TreeFrege ≡_p DAGFrege`, Krajíček 1994 Theorem 4.4.8):**
Tree-like Frege and DAG Frege polynomially simulate each other with explicit linear/cubic size
bounds and `O(log S)` depth overhead. -/
theorem treeFrege_p_equiv_dagFrege :
    (∀ {φ : BForm} (π : TreeFregeProof φ),
      ∃ π' : DAGFregeProof φ, π'.dagSize ≤ π.treeSize ∧ π'.dagMaxDepth ≤ π.treeMaxDepth) ∧
    (∀ {φ : BForm} (π : DAGFregeProof φ),
      ∃ π' : TreeFregeProof φ,
        π'.treeSize ≤ 3500 * (π.dagSize + 1) ^ 3 ∧
        π'.treeMaxDepth ≤ π.dagMaxDepth + 2 * Nat.log2 (π.dagSize + 1) + 18) :=
  ⟨fun π => dagFrege_p_simulates_treeFrege π,
   fun π => ⟨dagToTreeFrege π, treeFrege_p_simulates_dagFrege π, dagToTreeFrege_depth_le π⟩⟩

end PNP.FregeTreeAndDepth
