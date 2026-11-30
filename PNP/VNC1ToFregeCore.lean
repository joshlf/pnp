/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SecondOrderBoundedArithCalculi
import PNP.SecondOrderBoundedArithWitnessingV1
import PNP.FregeTreeAndDepthCore
import PNP.FregeTreeAndLogDepthEquiv

/-!
# Cook–Nguyen `VNC¹` to `NC¹`-Frege (`DAGFrege`) Core: Balanced Translation & `BFV`

This module constructs the balanced logarithmic-depth propositional infrastructure for the
Cook–Nguyen (2010, Chapter IX §4) translation from `VNC¹ = V⁰ + BFV` (`SecondOrderProof .vnc1`)
into polynomial-size, `O(log n)`-depth `NC¹`-Frege (`DAGFregeProof` over `BForm`):

1. **Additive-Size, Depth-Tracked `DAGFrege` Combinators (`Section 1`):**
   - `dagMP`, `dagAx`, `dagOfTree`, `dagId`, `dagWeaken`, `dagSyl`, `dagAndI`, `dagAndIUnder`,
     `dagOrE`, `dagCaseSplit`, `dagContra`, `dagIffIntro`, `dagIffRefl`, `dagIffSymm`,
     `dagIffTrans`, `dagCongNeg`, `dagCongAnd`, `dagCongOr`, `dagCongImp`, `dagCongIff`,
     `dagIteTrue`, `dagIteFalse`, and `dagIffOfCases`.
   - Split-in-half balanced conjunction `bBigAnd` alongside `balOr` (from
     `PNP.FregeTreeAndLogDepthEquiv`), with logarithmic-depth introduction, projection,
     elimination, congruence, and full structural sequent rule `dagStruct` on
     `bSeqForm Γ Δ := .imp (bBigAnd Γ) (balOr Δ)`.
2. **Multi-String Logarithmic-Depth `BForm` Translation (`Section 2`):**
   - `bformTranslate ρ E φ : BForm` translates bounded quantifiers via `bBigAnd` and `balOr`,
     achieving exact semantic agreement (`bEval_bformTranslate_eq_satSigmaB0`), logarithmic depth
     `D + c * log₂(B) + d` (`bDepth_bformTranslate_le`), and polynomial size `B ^ e * S`
     (`bSize_bformTranslate_le`).
   - Syntactic substitution/renaming laws (`bformTranslate_substNum`, `bformTranslate_renameStr`,
     `bformTranslate_updateStr_unused`), propositional environment congruence
     (`bform_env_congr`), and `Σ^B_0`-definable string substitution (`bformStrOfDef`,
     `bform_substStr_imp`).
3. **Balanced `O(log n)`-Depth `BFV` Witness & `DAGFrege` Derivation (`Section 3`):**
   - Unfolds any `BFVSpec` over `H = Nat.log2 a + 1` tree levels into balanced `BForm` bit trees
     (`bformBFVNode`, `bformCompileBFV`), and proves `dag_derives_bfvForm`: `DAGFrege` derives
     `⟦bfvForm spec Y⟧_{ρ, E[Y ↦ bformCompileBFV]}` in polynomial size and `O(log B)` depth!
-/

namespace PNP.VNC1ToFregeTranslation

open PNP.PigeonholeTreeResolution hiding Word
open PNP.SecondOrderBoundedArith
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth

/-! ## Section 1: Additive-Size, Depth-Tracked `DAGFrege` Combinators -/

/-- Exact total AST node count across a list of `BForm` formulas. -/
def bSumSize : List BForm → Nat
  | [] => 0
  | φ :: l => φ.bSize + bSumSize l

/-- Exact maximum connective depth across a list of `BForm` formulas (`0` on `[]`). -/
def bMaxDepth : List BForm → Nat
  | [] => 0
  | φ :: l => max φ.bDepth (bMaxDepth l)

/-- `bSumSize` distributes over list append. -/
theorem bSumSize_append (l₁ l₂ : List BForm) :
    bSumSize (l₁ ++ l₂) = bSumSize l₁ + bSumSize l₂ := by
  induction l₁ with
  | nil => simp [bSumSize]
  | cons a l ih => simp only [List.cons_append, bSumSize, ih, Nat.add_assoc]

/-- `bMaxDepth` distributes over list append as `max`. -/
theorem bMaxDepth_append (l₁ l₂ : List BForm) :
    bMaxDepth (l₁ ++ l₂) = max (bMaxDepth l₁) (bMaxDepth l₂) := by
  induction l₁ with
  | nil => simp [bMaxDepth]
  | cons a l ih => simp only [List.cons_append, bMaxDepth, ih, Nat.max_assoc]

/-- Every member's `bSize` is bounded by `bSumSize`. -/
theorem bSize_le_bSumSize_of_mem {l : List BForm} {φ : BForm} (h : φ ∈ l) :
    φ.bSize ≤ bSumSize l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih h') (Nat.le_add_left _ _)

/-- Every member's `bDepth` is bounded by `bMaxDepth`. -/
theorem bDepth_le_bMaxDepth_of_mem {l : List BForm} {φ : BForm} (h : φ ∈ l) :
    φ.bDepth ≤ bMaxDepth l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

/-- `bMaxDepth l ≤ D` iff every element has `bDepth ≤ D`. -/
theorem bMaxDepth_le_iff {l : List BForm} {D : Nat} :
    bMaxDepth l ≤ D ↔ ∀ φ ∈ l, φ.bDepth ≤ D := by
  induction l with
  | nil => simp [bMaxDepth]
  | cons a l ih =>
      simp only [bMaxDepth, Nat.max_le, List.mem_cons, forall_eq_or_imp, ih]

/-- Uniform upper bound on `bSumSize l` from a pointwise size bound `S`. -/
theorem bSumSize_le_length_mul (S : Nat) :
    ∀ l : List BForm, (∀ φ ∈ l, φ.bSize ≤ S) → bSumSize l ≤ l.length * S
  | [], _ => Nat.zero_le _
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := bSumSize_le_length_mul S l (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [bSumSize, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- `bSumSize l` is at least `l.length` (since every `BForm` has `bSize ≥ 1`). -/
theorem length_le_bSumSize : ∀ l : List BForm, l.length ≤ bSumSize l
  | [] => Nat.le_refl 0
  | a :: l => by
      have h1 := a.bSize_pos
      have h2 := length_le_bSumSize l
      simp only [bSumSize, List.length_cons]; omega

/-- Split-in-half balanced conjunction over a list of binary formulas. -/
def bBigAnd : List BForm → BForm
  | [] => .top
  | [φ] => φ
  | φ :: ψ :: rest =>
      let l := φ :: ψ :: rest
      .and (bBigAnd (l.take (l.length / 2))) (bBigAnd (l.drop (l.length / 2)))
termination_by l => l.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

/-- Exact Boolean evaluation of `bBigAnd l`: `true` iff every element evaluates to `true`. -/
theorem bEval_bBigAnd (ρ : Nat → Bool) : ∀ l : List BForm,
    (bBigAnd l).bEval ρ = l.all (fun φ => φ.bEval ρ)
  | [] => by simp [bBigAnd, BForm.bEval]
  | [φ] => by simp [bBigAnd]
  | φ :: ψ :: rest => by
      let l := φ :: ψ :: rest
      have hlen : 2 ≤ l.length := by simp [l]
      rw [bBigAnd.eq_def]; dsimp only [BForm.bEval]
      rw [bEval_bBigAnd ρ (l.take (l.length / 2)), bEval_bBigAnd ρ (l.drop (l.length / 2))]
      have hsplit : l = l.take (l.length / 2) ++ l.drop (l.length / 2) := (List.take_append_drop _ _).symm
      conv => rhs; rw [show (φ :: ψ :: rest) = l from rfl, hsplit, List.all_append]
termination_by l => l.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

/-- Exact size bound for nonempty `bBigAnd l`: `(bBigAnd l).bSize + 1 ≤ 2 * bSumSize l`. -/
theorem bSize_bBigAnd_add_one_le : ∀ l : List BForm, l ≠ [] →
    (bBigAnd l).bSize + 1 ≤ 2 * bSumSize l
  | [], h => (h rfl).elim
  | [φ], _ => by
      have hpos := φ.bSize_pos
      simp only [bBigAnd, bSumSize, Nat.add_zero]; omega
  | φ :: ψ :: rest, _ => by
      let l := φ :: ψ :: rest
      have hne1 : l.take (l.length / 2) ≠ [] := by
        intro he; have := congrArg List.length he
        rw [List.length_take] at this; dsimp only [l] at this; simp at this
      have hne2 : l.drop (l.length / 2) ≠ [] := by
        intro he; have := congrArg List.length he
        rw [List.length_drop] at this; dsimp only [l] at this; simp at this; omega
      have h1 := bSize_bBigAnd_add_one_le (l.take (l.length / 2)) hne1
      have h2 := bSize_bBigAnd_add_one_le (l.drop (l.length / 2)) hne2
      have hsplit : bSumSize l = bSumSize (l.take (l.length / 2)) + bSumSize (l.drop (l.length / 2)) := by
        rw [← bSumSize_append, List.take_append_drop]
      rw [bBigAnd.eq_def]; dsimp only [BForm.bSize]
      change (bBigAnd (l.take (l.length / 2))).bSize + (bBigAnd (l.drop (l.length / 2))).bSize + 1 + 1 ≤
        2 * bSumSize l
      omega
termination_by l => l.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

/-- Uniform size bound for `bBigAnd l`: `(bBigAnd l).bSize ≤ 2 * bSumSize l + 1`. -/
theorem bSize_bBigAnd_le (l : List BForm) : (bBigAnd l).bSize ≤ 2 * bSumSize l + 1 := by
  cases l with
  | nil => simp [bBigAnd, BForm.bSize]
  | cons a l =>
      have h := bSize_bBigAnd_add_one_le (a :: l) (List.cons_ne_nil _ _)
      omega

/-- Exact size bound for nonempty `balOr l`: `(balOr l).bSize + 1 ≤ 2 * bSumSize l`. -/
theorem bSize_balOr_add_one_le : ∀ l : List BForm, l ≠ [] →
    (balOr l).bSize + 1 ≤ 2 * bSumSize l
  | [], h => (h rfl).elim
  | [φ], _ => by
      have hpos := φ.bSize_pos
      simp only [balOr, bSumSize, Nat.add_zero]; omega
  | φ :: ψ :: rest, _ => by
      let l := φ :: ψ :: rest
      have hne1 : l.take (l.length / 2) ≠ [] := by
        intro he; have := congrArg List.length he
        rw [List.length_take] at this; dsimp only [l] at this; simp at this
      have hne2 : l.drop (l.length / 2) ≠ [] := by
        intro he; have := congrArg List.length he
        rw [List.length_drop] at this; dsimp only [l] at this; simp at this; omega
      have h1 := bSize_balOr_add_one_le (l.take (l.length / 2)) hne1
      have h2 := bSize_balOr_add_one_le (l.drop (l.length / 2)) hne2
      have hsplit : bSumSize l = bSumSize (l.take (l.length / 2)) + bSumSize (l.drop (l.length / 2)) := by
        rw [← bSumSize_append, List.take_append_drop]
      rw [balOr.eq_def]; dsimp only [BForm.bSize]
      change (balOr (l.take (l.length / 2))).bSize + (balOr (l.drop (l.length / 2))).bSize + 1 + 1 ≤
        2 * bSumSize l
      omega
termination_by l => l.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

/-- Uniform size bound for `balOr l`: `(balOr l).bSize ≤ 2 * bSumSize l + 1`. -/
theorem bSize_balOr_le (l : List BForm) : (balOr l).bSize ≤ 2 * bSumSize l + 1 := by
  cases l with
  | nil => simp [balOr, BForm.bSize]
  | cons a l =>
      have h := bSize_balOr_add_one_le (a :: l) (List.cons_ne_nil _ _)
      omega

private theorem bDepth_bBigAnd_pow : ∀ (k : Nat) (l : List BForm) (D : Nat),
    l.length ≤ 2 ^ k → (∀ φ ∈ l, φ.bDepth ≤ D) → (bBigAnd l).bDepth ≤ k + D
  | 0, [], _, _, _ => by simp [bBigAnd, BForm.bDepth]
  | 0, [φ], D, _, h => by have := h φ List.mem_cons_self; simp only [bBigAnd]; omega
  | 0, _ :: _ :: _, _, hlen, _ => by simp at hlen
  | k + 1, [], _, _, _ => by simp [bBigAnd, BForm.bDepth]
  | k + 1, [φ], D, _, h => by have := h φ List.mem_cons_self; simp only [bBigAnd]; omega
  | k + 1, φ :: ψ :: rest, D, hlen, h => by
      let l := φ :: ψ :: rest
      have h1 : (l.take (l.length / 2)).length ≤ 2 ^ k := by
        rw [List.length_take]; rw [Nat.pow_succ] at hlen; dsimp only [l] at hlen ⊢; omega
      have h2 : (l.drop (l.length / 2)).length ≤ 2 ^ k := by
        rw [List.length_drop]; rw [Nat.pow_succ] at hlen; dsimp only [l] at hlen ⊢; omega
      have ih1 := bDepth_bBigAnd_pow k (l.take (l.length / 2)) D h1
        (fun x hx => h x (List.mem_of_mem_take hx))
      have ih2 := bDepth_bBigAnd_pow k (l.drop (l.length / 2)) D h2
        (fun x hx => h x (List.mem_of_mem_drop hx))
      rw [bBigAnd.eq_def]; dsimp only [BForm.bDepth]; dsimp only [l] at ih1 ih2; omega

/-- Logarithmic depth bound for `bBigAnd l`:
`(bBigAnd l).bDepth ≤ Nat.log2 l.length + D + 1`. -/
theorem bDepth_bBigAnd_le (l : List BForm) (D : Nat) (h : ∀ φ ∈ l, φ.bDepth ≤ D) :
    (bBigAnd l).bDepth ≤ Nat.log2 l.length + D + 1 := by
  by_cases h0 : l.length = 0
  · cases l with
    | nil => simp [bBigAnd, BForm.bDepth]
    | cons _ _ => simp at h0
  · have hlt : l.length < 2 ^ (Nat.log2 l.length + 1) := (Nat.log2_lt h0).mp (Nat.lt_succ_self _)
    have := bDepth_bBigAnd_pow (Nat.log2 l.length + 1) l D (by omega) h
    omega

/-- Additive-size Modus Ponens on `DAGFregeProof`: combines `p₁ : ⊢ φ → ψ` and `p₂ : ⊢ φ` into
`⊢ ψ` with `dagSize = p₁.dagSize + p₂.dagSize + ψ.bSize` and
`dagMaxDepth = max (max p₁.dagMaxDepth p₂.dagMaxDepth) ψ.bDepth`. -/
def dagMP {φ ψ : BForm} (p₁ : DAGFregeProof (.imp φ ψ)) (p₂ : DAGFregeProof φ) :
    DAGFregeProof ψ := by
  let r₁ := DAGBuilder.empty.appendProof p₁
  let r₂ := r₁.1.appendProof p₂
  have h1 : GetElem?.getElem? (r₂.1.steps.map DAGStep.formula) r₁.2 = some (.imp φ ψ) := by
    dsimp only [r₂, DAGBuilder.appendProof]
    rw [List.map_append]
    exact getElem?_append_preserve _ _ (DAGBuilder.empty.appendProof_getElem? p₁)
  have h2 : GetElem?.getElem? (r₂.1.steps.map DAGStep.formula) r₂.2 = some φ :=
    r₁.1.appendProof_getElem? p₂
  let r₃ := r₂.1.pushMP r₁.2 r₂.2 φ ψ h1 h2
  have hne : r₃.1.steps ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast : (r₃.1.steps.getLast hne).formula = ψ := by
    dsimp only [r₃, DAGBuilder.pushMP]
    rw [List.getLast_append_singleton]; rfl
  exact r₃.1.toProof hne hlast

/-- Exact symbol-size law for `dagMP`: strictly additive (`p₁.dagSize + p₂.dagSize + ψ.bSize`). -/
theorem dagMP_size {φ ψ : BForm} (p₁ : DAGFregeProof (.imp φ ψ)) (p₂ : DAGFregeProof φ) :
    (dagMP p₁ p₂).dagSize = p₁.dagSize + p₂.dagSize + ψ.bSize := by
  dsimp only [dagMP, DAGBuilder.toProof, DAGBuilder.pushMP, DAGFregeProof.dagSize,
    DAGFregeProof.lines]
  rw [List.map_append, List.map_append, List.sum_append]
  have hsz2 : ((DAGBuilder.empty.appendProof p₁).1.appendProof p₂).1.size =
      p₁.dagSize + p₂.dagSize := by
    rw [DAGBuilder.appendProof_size, DAGBuilder.appendProof_size]
    simp [DAGBuilder.empty, DAGBuilder.size]
  dsimp only [DAGBuilder.size] at hsz2
  rw [hsz2]; simp [DAGStep.formula, DAGFregeProof.dagSize, DAGFregeProof.lines, List.map_map]

/-- Exact maximum formula-depth law for `dagMP`. -/
theorem dagMP_depth {φ ψ : BForm} (p₁ : DAGFregeProof (.imp φ ψ)) (p₂ : DAGFregeProof φ) :
    (dagMP p₁ p₂).dagMaxDepth = max (max p₁.dagMaxDepth p₂.dagMaxDepth) ψ.bDepth := by
  dsimp only [dagMP, DAGBuilder.toProof, DAGBuilder.pushMP, DAGFregeProof.dagMaxDepth,
    DAGFregeProof.lines]
  rw [List.map_append, List.foldl_append]
  have hd2 : ((DAGBuilder.empty.appendProof p₁).1.appendProof p₂).1.maxDepth =
      max p₁.dagMaxDepth p₂.dagMaxDepth := by
    rw [DAGBuilder.appendProof_maxDepth, DAGBuilder.appendProof_maxDepth]
    simp [DAGBuilder.empty, DAGBuilder.maxDepth]
  dsimp only [DAGBuilder.maxDepth] at hd2
  rw [hd2]; simp [DAGStep.formula, DAGFregeProof.dagMaxDepth, DAGFregeProof.lines]

/-- Single-axiom `DAGFregeProof`. -/
def dagAx (a : FregeAxiom) : DAGFregeProof a.formula :=
  treeToDAGFrege (.ax a)

/-- Size of `dagAx a` equals `a.formula.bSize`. -/
theorem dagAx_size (a : FregeAxiom) : (dagAx a).dagSize = a.formula.bSize :=
  treeToDAGFrege_size (.ax a)

/-- Depth of `dagAx a` equals `a.formula.bDepth`. -/
theorem dagAx_depth (a : FregeAxiom) : (dagAx a).dagMaxDepth = a.formula.bDepth :=
  treeToDAGFrege_maxDepth (.ax a)

/-- Sequent encoding `Γ ⇒ Δ` as the balanced binary implication `bBigAnd Γ → balOr Δ`. -/
def bSeqForm (Γ Δ : List BForm) : BForm :=
  .imp (bBigAnd Γ) (balOr Δ)

/-- Budgeted `DAGFrege` derivability: there exists a `DAGFregeProof φ` with maximum formula depth
`≤ d` and total symbol size `≤ s`. -/
def DAGDerives (d s : Nat) (φ : BForm) : Prop :=
  ∃ π : DAGFregeProof φ, π.dagMaxDepth ≤ d ∧ π.dagSize ≤ s

/-- Monotonicity of `DAGDerives` in depth `d` and size `s`. -/
theorem DAGDerives.mono {d d' s s' : Nat} {φ : BForm} (h : DAGDerives d s φ)
    (hd : d ≤ d') (hs : s ≤ s') : DAGDerives d' s' φ :=
  let ⟨π, h1, h2⟩ := h; ⟨π, Nat.le_trans h1 hd, Nat.le_trans h2 hs⟩

/-- Lift a `TreeFregeProof φ` into `DAGDerives d s φ`. -/
theorem DAGDerives.ofTree {d s : Nat} {φ : BForm} (τ : TreeFregeProof φ)
    (hd : τ.treeMaxDepth ≤ d) (hs : τ.treeSize ≤ s) : DAGDerives d s φ :=
  ⟨treeToDAGFrege τ, (treeToDAGFrege_maxDepth τ).symm ▸ hd, (treeToDAGFrege_size τ).symm ▸ hs⟩

/-- Single axiom rule in `DAGDerives`. -/
theorem DAGDerives.ax {d s : Nat} (a : FregeAxiom)
    (hd : a.formula.bDepth ≤ d) (hs : a.formula.bSize ≤ s) : DAGDerives d s a.formula :=
  ⟨dagAx a, (dagAx_depth a).symm ▸ hd, (dagAx_size a).symm ▸ hs⟩

/-- Additive Modus Ponens in `DAGDerives` (automatic depth preservation because
`ψ.bDepth ≤ (φ.imp ψ).bDepth ≤ p₁.dagMaxDepth ≤ d`). -/
theorem DAGDerives.mp {d s₁ s₂ : Nat} {φ ψ : BForm}
    (h₁ : DAGDerives d s₁ (.imp φ ψ)) (h₂ : DAGDerives d s₂ φ) :
    DAGDerives d (s₁ + s₂ + ψ.bSize) ψ := by
  obtain ⟨p₁, hd1, hs1⟩ := h₁
  obtain ⟨p₂, hd2, hs2⟩ := h₂
  have hψd : ψ.bDepth ≤ d := by
    have hpos := list_length_pos_of_ne_nil p₁.nonempty
    have hlt : p₁.steps.length - 1 < p₁.steps.length := Nat.sub_lt hpos Nat.zero_lt_one
    have h1 := p₁.bDepth_le_dagMaxDepth hlt
    rw [← List.getLast_eq_getElem p₁.nonempty, p₁.concl_eq] at h1
    dsimp only [BForm.bDepth] at h1; omega
  refine ⟨dagMP p₁ p₂, ?_, ?_⟩
  · rw [dagMP_depth]; omega
  · rw [dagMP_size]; omega

/-- Identity schema `⊢ φ → φ` in `DAGDerives`. -/
theorem dag_id {d : Nat} (φ : BForm) (hd : φ.bDepth + 4 ≤ d) :
    DAGDerives d (25 * φ.bSize + 20) (.imp φ φ) :=
  DAGDerives.ofTree (tfId φ) (Nat.le_trans (tfId_depth φ) hd) (tfId_size φ)

/-- Closed syllogism schema `⊢ (B → C) → ((A → B) → (A → C))`. -/
private def tfImpSyl (A B C : BForm) :
    TreeFregeProof (.imp (.imp B C) (.imp (.imp A B) (.imp A C))) :=
  tfSyl (.ax (.axK (.imp B C) A)) (.ax (.axS A B C))

private theorem tfImpSyl_bounds (A B C : BForm) :
    (tfImpSyl A B C).treeMaxDepth ≤ max A.bDepth (max B.bDepth C.bDepth) + 8 ∧
    (tfImpSyl A B C).treeSize ≤ 80 * (A.bSize + B.bSize + C.bSize) + 120 := by
  dsimp only [tfImpSyl]
  have hd := tfSyl_depth (.ax (.axK (.imp B C) A)) (.ax (.axS A B C))
  have hs := tfSyl_size (.ax (.axK (.imp B C) A)) (.ax (.axS A B C))
  simp only [TreeFregeProof.treeMaxDepth, TreeFregeProof.treeSize, FregeAxiom.formula,
    BForm.bDepth, BForm.bSize] at hd hs
  exact ⟨by omega, by omega⟩

/-- Additive implication transitivity (`A → B`, `B → C` ⇒ `A → C`) in `DAGDerives`. -/
theorem dag_syl {d s₁ s₂ : Nat} {A B C : BForm}
    (h₁ : DAGDerives d s₁ (.imp A B)) (h₂ : DAGDerives d s₂ (.imp B C))
    (hd : max A.bDepth (max B.bDepth C.bDepth) + 8 ≤ d) :
    DAGDerives d (s₁ + s₂ + 90 * (A.bSize + B.bSize + C.bSize) + 130) (.imp A C) := by
  have ⟨hdt, hst⟩ := tfImpSyl_bounds A B C
  have ht : DAGDerives d (80 * (A.bSize + B.bSize + C.bSize) + 120)
      (.imp (.imp B C) (.imp (.imp A B) (.imp A C))) :=
    DAGDerives.ofTree (tfImpSyl A B C) (Nat.le_trans hdt hd) hst
  have hmid := (ht.mp h₂).mp h₁
  refine hmid.mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-- Weakening under implication (`⊢ ψ` ⇒ `⊢ φ → ψ`) in `DAGDerives`. -/
theorem dag_weaken {d s : Nat} (φ : BForm) {ψ : BForm} (h : DAGDerives d s ψ)
    (hd : max φ.bDepth ψ.bDepth + 2 ≤ d) :
    DAGDerives d (s + 4 * (φ.bSize + ψ.bSize) + 4) (.imp φ ψ) := by
  have hax : DAGDerives d (2 * ψ.bSize + φ.bSize + 2) (.imp ψ (.imp φ ψ)) :=
    DAGDerives.ax (.axK ψ φ) (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
      (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  refine (hax.mp h).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-- Closed 2-premise application under context `H`: given `⊢ P → Q → R`, `⊢ H → P`, and
`⊢ H → Q`, derives `⊢ H → R` with strictly additive size `s₀ + s₁ + s₂ + O(size)`. -/
theorem dag_apply2_under {d s₀ s₁ s₂ : Nat} {H P Q R : BForm}
    (h₀ : DAGDerives d s₀ (.imp P (.imp Q R)))
    (h₁ : DAGDerives d s₁ (.imp H P))
    (h₂ : DAGDerives d s₂ (.imp H Q))
    (hd : max H.bDepth (max P.bDepth (max Q.bDepth R.bDepth)) + 10 ≤ d) :
    DAGDerives d (s₀ + s₁ + s₂ + 120 * (H.bSize + P.bSize + Q.bSize + R.bSize) + 280)
      (.imp H R) := by
  have h1' := dag_syl h₁ h₀ (by simp only [BForm.bDepth]; omega)
  have hS := DAGDerives.ax (.axS H Q R) (d := d)
    (s := 4 * (H.bSize + Q.bSize + R.bSize) + 12)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  refine ((hS.mp h1').mp h₂).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-- Closed premise-swap schema `⊢ (A → B → C) → (B → A → C)`. -/
private def tfImpFlip (A B C : BForm) :
    TreeFregeProof (.imp (.imp A (.imp B C)) (.imp B (.imp A C))) :=
  tfSyl (.ax (.axS A B C)) (.mp (tfFlip (tfImpSyl B (.imp A B) (.imp A C))) (.ax (.axK B A)))

private theorem tfImpFlip_bounds (A B C : BForm) :
    (tfImpFlip A B C).treeMaxDepth ≤ max A.bDepth (max B.bDepth C.bDepth) + 28 ∧
    (tfImpFlip A B C).treeSize ≤ 2400 * (A.bSize + B.bSize + C.bSize) + 3200 := by
  dsimp only [tfImpFlip]
  set p0 := tfImpSyl B (.imp A B) (.imp A C)
  set pf := tfFlip p0
  set pm := TreeFregeProof.mp pf (.ax (.axK B A))
  have ⟨hd0, hs0⟩ := tfImpSyl_bounds B (.imp A B) (.imp A C)
  change p0.treeMaxDepth ≤ _ at hd0
  change p0.treeSize ≤ _ at hs0
  have hdf := tfFlip_depth p0
  have hsf := tfFlip_size p0
  change pf.treeMaxDepth ≤ _ at hdf
  change pf.treeSize ≤ _ at hsf
  have hdm : pm.treeMaxDepth ≤ max (max pf.treeMaxDepth (max A.bDepth B.bDepth + 2))
      (max A.bDepth (max B.bDepth C.bDepth) + 5) := by
    dsimp only [pm, TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega
  have hsm : pm.treeSize ≤ pf.treeSize + 2 * B.bSize + A.bSize + 2 +
      (3 * A.bSize + 2 * B.bSize + 2 * C.bSize + 6) := by
    dsimp only [pm, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
  have hds := tfSyl_depth (.ax (.axS A B C)) pm
  have hss := tfSyl_size (.ax (.axS A B C)) pm
  simp only [TreeFregeProof.treeMaxDepth, TreeFregeProof.treeSize, FregeAxiom.formula,
    BForm.bDepth, BForm.bSize] at hd0 hs0 hdf hsf hds hss
  exact ⟨by omega, by omega⟩

/-- Premise flip (`⊢ A → B → C` ⇒ `⊢ B → A → C`) in `DAGDerives`. -/
theorem dag_flip {d s : Nat} {A B C : BForm} (h : DAGDerives d s (.imp A (.imp B C)))
    (hd : max A.bDepth (max B.bDepth C.bDepth) + 28 ≤ d) :
    DAGDerives d (s + 2410 * (A.bSize + B.bSize + C.bSize) + 3220) (.imp B (.imp A C)) := by
  have ⟨hdt, hst⟩ := tfImpFlip_bounds A B C
  have ht := DAGDerives.ofTree (tfImpFlip A B C) (Nat.le_trans hdt hd) hst
  refine (ht.mp h).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-- Additive conjunction introduction under context `H` (`H → A`, `H → B` ⇒ `H → A ∧ B`). -/
theorem dag_andI_under {d s₁ s₂ : Nat} {H A B : BForm}
    (h₁ : DAGDerives d s₁ (.imp H A)) (h₂ : DAGDerives d s₂ (.imp H B))
    (hd : max H.bDepth (max A.bDepth B.bDepth) + 12 ≤ d) :
    DAGDerives d (s₁ + s₂ + 420 * (H.bSize + A.bSize + B.bSize) + 520) (.imp H (.and A B)) := by
  have hax := DAGDerives.ax (.axAndI A B) (d := d) (s := 2 * A.bSize + 2 * B.bSize + 3)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  have h1' := dag_syl h₁ hax (by simp only [BForm.bDepth]; omega)
  have hS := DAGDerives.ax (.axS H B (.and A B)) (d := d)
    (s := 4 * H.bSize + 4 * A.bSize + 6 * B.bSize + 16)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  refine ((hS.mp h1').mp h₂).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-- Additive unconditional conjunction introduction (`A`, `B` ⇒ `A ∧ B`). -/
theorem dag_andI {d s₁ s₂ : Nat} {A B : BForm}
    (h₁ : DAGDerives d s₁ A) (h₂ : DAGDerives d s₂ B)
    (hd : max A.bDepth B.bDepth + 3 ≤ d) :
    DAGDerives d (s₁ + s₂ + 10 * (A.bSize + B.bSize) + 10) (.and A B) := by
  have hax := DAGDerives.ax (.axAndI A B) (d := d) (s := 2 * A.bSize + 2 * B.bSize + 3)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  refine ((hax.mp h₁).mp h₂).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-- Additive disjunction elimination (`A → Q`, `B → Q` ⇒ `A ∨ B → Q`). -/
theorem dag_orE {d s₁ s₂ : Nat} {A B Q : BForm}
    (h₁ : DAGDerives d s₁ (.imp A Q)) (h₂ : DAGDerives d s₂ (.imp B Q))
    (hd : max A.bDepth (max B.bDepth Q.bDepth) + 4 ≤ d) :
    DAGDerives d (s₁ + s₂ + 12 * (A.bSize + B.bSize + Q.bSize) + 16) (.imp (.or A B) Q) := by
  have hax := DAGDerives.ax (.axOrE A B Q) (d := d)
    (s := 2 * A.bSize + 2 * B.bSize + 3 * Q.bSize + 6)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  refine ((hax.mp h₁).mp h₂).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-- Additive curried disjunction elimination under context `H`
(`H → A → Q`, `H → B → Q` ⇒ `H → (A ∨ B) → Q`). -/
theorem dag_orE_under {d s₁ s₂ : Nat} {H A B Q : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (.imp A Q))) (h₂ : DAGDerives d s₂ (.imp H (.imp B Q)))
    (hd : max H.bDepth (max A.bDepth (max B.bDepth Q.bDepth)) + 30 ≤ d) :
    DAGDerives d (s₁ + s₂ + 12000 * (H.bSize + A.bSize + B.bSize + Q.bSize) + 18000)
      (.imp H (.imp (.or A B) Q)) := by
  have hf1 := dag_flip h₁ (by omega)
  have hf2 := dag_flip h₂ (by omega)
  have hor := dag_orE hf1 hf2 (by simp only [BForm.bDepth]; omega)
  have hback := dag_flip hor (by simp only [BForm.bDepth]; omega)
  refine hback.mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-- Currying (`A ∧ B → C` ⇒ `A → B → C`) in `DAGDerives`. -/
theorem dag_curry {d s : Nat} {A B C : BForm} (h : DAGDerives d s (.imp (.and A B) C))
    (hd : max A.bDepth (max B.bDepth C.bDepth) + 12 ≤ d) :
    DAGDerives d (s + 700 * (A.bSize + B.bSize + C.bSize) + 1000) (.imp A (.imp B C)) := by
  have ⟨hdt, hst⟩ := tfImpSyl_bounds B (.and A B) C
  have hsyl := (DAGDerives.ofTree (tfImpSyl B (.and A B) C)
    (by simp only [BForm.bDepth] at hdt; omega) hst).mp h
  have hfin := dag_syl (DAGDerives.ax (.axAndI A B) (d := d) (s := 2 * A.bSize + 2 * B.bSize + 3)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)) hsyl
    (by simp only [BForm.bDepth]; omega)
  refine hfin.mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-- Uncurrying (`A → B → C` ⇒ `A ∧ B → C`) in `DAGDerives`. -/
theorem dag_uncurry {d s : Nat} {A B C : BForm} (h : DAGDerives d s (.imp A (.imp B C)))
    (hd : max A.bDepth (max B.bDepth C.bDepth) + 12 ≤ d) :
    DAGDerives d (s + 400 * (A.bSize + B.bSize + C.bSize) + 600) (.imp (.and A B) C) := by
  have hEL := DAGDerives.ax (.axAndEL A B) (d := d) (s := 2 * A.bSize + B.bSize + 2)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  have hER := DAGDerives.ax (.axAndER A B) (d := d) (s := A.bSize + 2 * B.bSize + 2)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  have h1 := dag_syl hEL h (by simp only [BForm.bDepth]; omega)
  have hS := DAGDerives.ax (.axS (.and A B) B C) (d := d)
    (s := 6 * (A.bSize + B.bSize + C.bSize) + 16)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  refine ((hS.mp h1).mp hER).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-- Contraposition (`A → B` ⇒ `¬B → ¬A`) in `DAGDerives`. -/
theorem dag_contra {d s : Nat} {A B : BForm} (h : DAGDerives d s (.imp A B))
    (hd : max A.bDepth B.bDepth + 30 ≤ d) :
    DAGDerives d (s + 11000 * (A.bSize + B.bSize) + 18000) (.imp (.neg B) (.neg A)) := by
  have hnegE := DAGDerives.ax (.axNegE B) (d := d) (s := 2 * B.bSize + 4)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  have h1 := dag_syl h (dag_flip hnegE (by simp only [BForm.bDepth]; omega))
    (by simp only [BForm.bDepth]; omega)
  have h2 := dag_flip h1 (by simp only [BForm.bDepth]; omega)
  have h3 := dag_syl h2 (DAGDerives.ax (.axNegI A) (d := d) (s := 2 * A.bSize + 4)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega))
    (by simp only [BForm.bDepth]; omega)
  refine h3.mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-- Classical case split (`φ → ψ`, `¬φ → ψ` ⇒ `ψ`) in `DAGDerives`. -/
theorem dag_caseSplit {d s₁ s₂ : Nat} {φ ψ : BForm}
    (h₁ : DAGDerives d s₁ (.imp φ ψ)) (h₂ : DAGDerives d s₂ (.imp (.neg φ) ψ))
    (hd : max φ.bDepth ψ.bDepth + 30 ≤ d) :
    DAGDerives d (s₁ + s₂ + 13000 * (φ.bSize + ψ.bSize) + 22000) ψ := by
  have hnegE_ψ := DAGDerives.ax (.axNegE ψ) (d := d) (s := 2 * ψ.bSize + 4)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  have h3 := dag_contra h₁ hd
  have h4 := dag_syl h3 h₂ (by simp only [BForm.bDepth]; omega)
  have hS := DAGDerives.ax (.axS (.neg ψ) ψ .bot) (d := d) (s := 5 * ψ.bSize + 15)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  have hbot := (hS.mp hnegE_ψ).mp h4
  have hnn := (DAGDerives.ax (.axNegI (.neg ψ)) (d := d) (s := 2 * ψ.bSize + 6)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)).mp hbot
  have hfin := (DAGDerives.ax (.axDNE ψ) (d := d) (s := 2 * ψ.bSize + 4)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)).mp hnn
  refine hfin.mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-- Biconditional introduction (`A → B`, `B → A` ⇒ `A ↔ B`) in `DAGDerives`. -/
theorem dag_iff_intro {d s₁ s₂ : Nat} {A B : BForm}
    (h₁ : DAGDerives d s₁ (.imp A B)) (h₂ : DAGDerives d s₂ (.imp B A))
    (hd : max A.bDepth B.bDepth + 4 ≤ d) :
    DAGDerives d (s₁ + s₂ + 20 * (A.bSize + B.bSize) + 40) (A.iff B) := by
  refine (dag_andI h₁ h₂ (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-- Left projection of biconditional (`A ↔ B` ⇒ `A → B`) in `DAGDerives`. -/
theorem dag_iff_mp {d s : Nat} {A B : BForm} (h : DAGDerives d s (A.iff B))
    (hd : max A.bDepth B.bDepth + 4 ≤ d) :
    DAGDerives d (s + 4 * (A.bSize + B.bSize) + 8) (.imp A B) := by
  have hax := DAGDerives.ax (.axAndEL (.imp A B) (.imp B A)) (d := d)
    (s := 3 * A.bSize + 3 * B.bSize + 5)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  refine (hax.mp h).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-- Right projection of biconditional (`A ↔ B` ⇒ `B → A`) in `DAGDerives`. -/
theorem dag_iff_mpr {d s : Nat} {A B : BForm} (h : DAGDerives d s (A.iff B))
    (hd : max A.bDepth B.bDepth + 4 ≤ d) :
    DAGDerives d (s + 4 * (A.bSize + B.bSize) + 8) (.imp B A) := by
  have hax := DAGDerives.ax (.axAndER (.imp A B) (.imp B A)) (d := d)
    (s := 3 * A.bSize + 3 * B.bSize + 5)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  refine (hax.mp h).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-- Reflexivity of biconditional (`⊢ φ ↔ φ`) in `DAGDerives`. -/
theorem dag_iff_refl {d : Nat} (φ : BForm) (hd : φ.bDepth + 4 ≤ d) :
    DAGDerives d (70 * φ.bSize + 60) (φ.iff φ) :=
  DAGDerives.ofTree (tfIffRefl φ) (Nat.le_trans (tfIffRefl_depth φ) hd) (tfIffRefl_size φ)

/-- Symmetry of biconditional (`A ↔ B` ⇒ `B ↔ A`) in `DAGDerives`. -/
theorem dag_iff_symm {d s : Nat} {A B : BForm} (h : DAGDerives d s (A.iff B))
    (hd : max A.bDepth B.bDepth + 7 ≤ d) :
    DAGDerives d (s + 160 * (A.bSize + B.bSize) + 260) (B.iff A) := by
  have hcomm := DAGDerives.ofTree (d := d) (tfAndComm (.imp A B) (.imp B A))
    (Nat.le_trans (tfAndComm_depth (.imp A B) (.imp B A)) (by simp only [BForm.bDepth]; omega))
    (tfAndComm_size (.imp A B) (.imp B A))
  refine (hcomm.mp h).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-! ### 1.1: Automated Truth-Table `DAGFrege` Tautology Compiler (`BSchema`) -/

/-- Propositional tautology schema over atomic metavariables `0, 1, …` for one-line compilation
of any fixed-arity classical propositional tautology into `DAGDerives`. -/
inductive BSchema where
  | atom (i : Nat)
  | top
  | bot
  | neg (a : BSchema)
  | and (a b : BSchema)
  | or (a b : BSchema)
  | imp (a b : BSchema)
  deriving DecidableEq, Repr

/-- Biconditional abbreviation in `BSchema`. -/
def BSchema.iff (a b : BSchema) : BSchema := .and (.imp a b) (.imp b a)

/-- Conditional selection `ite(c, t, f)` in `BSchema`. -/
def BSchema.ite (c t f : BSchema) : BSchema := .or (.and c t) (.and (.neg c) f)

/-- Instantiate a `BSchema` with `BForm` atoms `env`. -/
def BSchema.toBForm (env : Nat → BForm) : BSchema → BForm
  | .atom i => env i
  | .top => .top
  | .bot => .bot
  | .neg a => .neg (a.toBForm env)
  | .and a b => .and (a.toBForm env) (b.toBForm env)
  | .or a b => .or (a.toBForm env) (b.toBForm env)
  | .imp a b => .imp (a.toBForm env) (b.toBForm env)

/-- Boolean evaluation of a `BSchema` under valuation `v : Nat → Bool`. -/
def BSchema.eval (v : Nat → Bool) : BSchema → Bool
  | .atom i => v i
  | .top => true
  | .bot => false
  | .neg a => !(a.eval v)
  | .and a b => a.eval v && b.eval v
  | .or a b => a.eval v || b.eval v
  | .imp a b => !(a.eval v) || b.eval v

/-- AST size of a `BSchema`. -/
def BSchema.sSize : BSchema → Nat
  | .atom _ | .top | .bot => 1
  | .neg a => a.sSize + 1
  | .and a b | .or a b | .imp a b => a.sSize + b.sSize + 1

/-- Connective depth of a `BSchema`. -/
def BSchema.sDepth : BSchema → Nat
  | .atom _ | .top | .bot => 0
  | .neg a => a.sDepth + 1
  | .and a b | .or a b | .imp a b => max a.sDepth b.sDepth + 1

/-- Maximum atom size bound for `BSchema.toBForm`. -/
theorem BSchema.bSize_toBForm_le (env : Nat → BForm) (S : Nat) (hS : 1 ≤ S)
    (henv : ∀ i, (env i).bSize ≤ S) :
    ∀ s : BSchema, (s.toBForm env).bSize ≤ s.sSize * S
  | .atom i => by simp only [toBForm, sSize, Nat.one_mul]; exact henv i
  | .top | .bot => by simp only [toBForm, sSize, BForm.bSize, Nat.one_mul]; exact hS
  | .neg a => by
      have ih := bSize_toBForm_le env S hS henv a
      simp only [toBForm, sSize, BForm.bSize, Nat.add_mul, Nat.one_mul]; omega
  | .and a b | .or a b | .imp a b => by
      have iha := bSize_toBForm_le env S hS henv a
      have ihb := bSize_toBForm_le env S hS henv b
      simp only [toBForm, sSize, BForm.bSize, Nat.add_mul, Nat.one_mul]; omega

/-- Depth bound for `BSchema.toBForm`. -/
theorem BSchema.bDepth_toBForm_le (env : Nat → BForm) (D : Nat)
    (henv : ∀ i, (env i).bDepth ≤ D) :
    ∀ s : BSchema, (s.toBForm env).bDepth ≤ D + s.sDepth
  | .atom i => by simp only [toBForm, sDepth, Nat.add_zero]; exact henv i
  | .top | .bot => Nat.zero_le _
  | .neg a => by
      have ih := bDepth_toBForm_le env D henv a
      simp only [toBForm, sDepth, BForm.bDepth]; omega
  | .and a b | .or a b | .imp a b => by
      have iha := bDepth_toBForm_le env D henv a
      have ihb := bDepth_toBForm_le env D henv b
      simp only [toBForm, sDepth, BForm.bDepth]; omega

private theorem dag_neg_bot {d : Nat} (hd : 5 ≤ d) : DAGDerives d 60 (.neg .bot) := by
  have h1 := dag_id (d := d) .bot (by simp only [BForm.bDepth]; omega)
  have h2 := DAGDerives.ax (.axNegI .bot) (d := d) (s := 6)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  refine (h2.mp h1).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

private theorem dag_dni {d : Nat} (A : BForm) (hd : A.bDepth + 32 ≤ d) :
    DAGDerives d (8000 * A.bSize + 12000) (.imp A (.neg (.neg A))) := by
  have h1 := DAGDerives.ax (.axNegE A) (d := d) (s := 2 * A.bSize + 4)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  have h2 := dag_flip h1 (by simp only [BForm.bDepth]; omega)
  have h3 := dag_syl h2 (DAGDerives.ax (.axNegI (.neg A)) (d := d) (s := 2 * A.bSize + 6)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega))
    (by simp only [BForm.bDepth]; omega)
  refine h3.mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

private theorem dag_neg_imp_of_pos_neg {d s₁ s₂ : Nat} {H A B : BForm}
    (h₁ : DAGDerives d s₁ (.imp H A)) (h₂ : DAGDerives d s₂ (.imp H (.neg B)))
    (hd : max H.bDepth (max A.bDepth B.bDepth) + 36 ≤ d) :
    DAGDerives d (s₁ + s₂ + 24000 * (H.bSize + A.bSize + B.bSize) + 32000)
      (.imp H (.neg (.imp A B))) := by
  have hnegE := DAGDerives.ax (.axNegE B) (d := d) (s := 2 * B.bSize + 4)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  have hnb := dag_syl h₂ hnegE (by simp only [BForm.bDepth]; omega)
  have ⟨hds, hss⟩ := tfImpSyl_bounds A B .bot
  have hsylB := DAGDerives.ofTree (d := d) (tfImpSyl A B .bot)
    (by simp only [BForm.bDepth] at hds; omega)
    (by simp only [BForm.bSize] at hss; exact hss)
  have hH_ab_aBot := dag_syl hnb hsylB (by simp only [BForm.bDepth]; omega)
  have hflip1 := dag_flip hH_ab_aBot (by simp only [BForm.bDepth]; omega)
  have hS := DAGDerives.ax (.axS H A .bot) (d := d) (s := 4 * (H.bSize + A.bSize) + 16)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  have h1 := dag_syl hflip1 hS (by simp only [BForm.bDepth]; omega)
  have h2 := (dag_flip h1 (by simp only [BForm.bDepth]; omega)).mp h₁
  have h3 := dag_flip h2 (by simp only [BForm.bDepth]; omega)
  have h4 := dag_syl h3 (DAGDerives.ax (.axNegI (.imp A B)) (d := d)
    (s := 2 * (A.bSize + B.bSize) + 6)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega))
    (by simp only [BForm.bDepth]; omega)
  refine h4.mono (Nat.le_refl d) ?_
  have := H.bSize_pos; have := A.bSize_pos; have := B.bSize_pos
  simp only [BForm.bSize]; omega

private theorem dag_neg_or_of_neg_neg {d s₁ s₂ : Nat} {H A B : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (.neg A))) (h₂ : DAGDerives d s₂ (.imp H (.neg B)))
    (hd : max H.bDepth (max A.bDepth B.bDepth) + 36 ≤ d) :
    DAGDerives d (s₁ + s₂ + 18000 * (H.bSize + A.bSize + B.bSize) + 32000)
      (.imp H (.neg (.or A B))) := by
  have ha := dag_syl h₁ (DAGDerives.ax (.axNegE A) (d := d) (s := 2 * A.bSize + 4)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)) (by simp only [BForm.bDepth]; omega)
  have hb := dag_syl h₂ (DAGDerives.ax (.axNegE B) (d := d) (s := 2 * B.bSize + 4)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)) (by simp only [BForm.bDepth]; omega)
  have hor := dag_orE_under ha hb (by simp only [BForm.bDepth]; omega)
  have hfin := dag_syl hor (DAGDerives.ax (.axNegI (.or A B)) (d := d)
    (s := 2 * (A.bSize + B.bSize) + 6)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)) (by simp only [BForm.bDepth]; omega)
  refine hfin.mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-- Check that all atom indices appearing in a `BSchema` are strictly below `k`. -/
def BSchema.atomsLt (k : Nat) : BSchema → Bool
  | .atom i => decide (i < k)
  | .top | .bot => true
  | .neg a => a.atomsLt k
  | .and a b | .or a b | .imp a b => a.atomsLt k && b.atomsLt k

/-- Explicit depth padding for compiling a `BSchema` tautology over `< k` atoms. -/
def bschemaDepthPad (k : Nat) (s : BSchema) : Nat :=
  max (k + 2) s.sDepth + 48

/-- Explicit size multiplier for compiling a `BSchema` tautology over `< k` atoms. -/
def bschemaSizeMul (k sSize : Nat) : Nat → Nat
  | 0 => sSize * ((k + 1) * (1000 * (k + 1) + 1000) + 32000 * (3 * (k + 1) + sSize) + 40000)
  | m + 1 => 2 * bschemaSizeMul k sSize m + 80000 * (k + sSize + 6)

private theorem bschema_budget_un_step (sa sA hS S s1 : Nat)
    (h1 : s1 ≤ sa * (sA + 32000 * (hS + sa * S) + 40000)) (h1S : 1 ≤ S) :
    s1 + 26000 * (hS + sa * S) + 34000 ≤
      (sa + 1) * (sA + 32000 * (hS + (sa + 1) * S) + 40000) := by
  have hpa : sa * (sA + 32000 * (hS + sa * S) + 40000) ≤
      sa * (sA + 32000 * (hS + (sa + 1) * S) + 40000) :=
    Nat.mul_le_mul_left sa (by
      have := Nat.mul_le_mul_right S (show sa ≤ sa + 1 by omega); omega)
  have htot : (sa + 1) * (sA + 32000 * (hS + (sa + 1) * S) + 40000) =
      sa * (sA + 32000 * (hS + (sa + 1) * S) + 40000) +
      (sA + 32000 * (hS + (sa + 1) * S) + 40000) := by
    rw [Nat.add_mul, Nat.one_mul]
  have hS_exp : (sa + 1) * S = sa * S + S := by rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem bschema_budget_bin_step (sa sb sA hS S s1 s2 : Nat)
    (h1 : s1 ≤ sa * (sA + 32000 * (hS + sa * S) + 40000))
    (h2 : s2 ≤ sb * (sA + 32000 * (hS + sb * S) + 40000)) (h1S : 1 ≤ S) :
    s1 + s2 + 26000 * (hS + sa * S + sb * S) + 34000 ≤
      (sa + sb + 1) * (sA + 32000 * (hS + (sa + sb + 1) * S) + 40000) := by
  have hpa : sa * (sA + 32000 * (hS + sa * S) + 40000) ≤
      sa * (sA + 32000 * (hS + (sa + sb + 1) * S) + 40000) :=
    Nat.mul_le_mul_left sa (by
      have := Nat.mul_le_mul_right S (show sa ≤ sa + sb + 1 by omega); omega)
  have hpb : sb * (sA + 32000 * (hS + sb * S) + 40000) ≤
      sb * (sA + 32000 * (hS + (sa + sb + 1) * S) + 40000) :=
    Nat.mul_le_mul_left sb (by
      have := Nat.mul_le_mul_right S (show sb ≤ sa + sb + 1 by omega); omega)
  have htot : (sa + sb + 1) * (sA + 32000 * (hS + (sa + sb + 1) * S) + 40000) =
      sa * (sA + 32000 * (hS + (sa + sb + 1) * S) + 40000) +
      sb * (sA + 32000 * (hS + (sa + sb + 1) * S) + 40000) +
      (sA + 32000 * (hS + (sa + sb + 1) * S) + 40000) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have hS_exp : (sa + sb + 1) * S = sa * S + sb * S + S := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-- Single-valuation evaluation of any `BSchema` inside `DAGDerives`: if every atom `i < k` is
decided under context `H` according to `v i`, then `s.toBForm env` is decided under `H` according
to `s.eval v`, with depth `≤ max H.bDepth (D + s.sDepth) + 40` and size linear in `H.bSize + S`. -/
theorem dag_eval_bschema (k : Nat) (env : Nat → BForm) (v : Nat → Bool) (H : BForm)
    (D S d sAtom : Nat) (hS : 1 ≤ S)
    (hD : ∀ i, (env i).bDepth ≤ D) (hSz : ∀ i, (env i).bSize ≤ S)
    (hatom : ∀ i, i < k → DAGDerives d sAtom (.imp H (if v i then env i else .neg (env i)))) :
    ∀ s : BSchema, s.atomsLt k = true → max H.bDepth (D + s.sDepth) + 40 ≤ d →
      DAGDerives d (s.sSize * (sAtom + 32000 * (H.bSize + s.sSize * S) + 40000))
        (.imp H (if s.eval v then s.toBForm env else .neg (s.toBForm env)))
  | .atom i, hlt, _ =>
      (hatom i (by simpa [BSchema.atomsLt] using hlt)).mono (Nat.le_refl d)
        (by simp only [BSchema.sSize, Nat.one_mul]; omega)
  | .top, _, hd => by
      dsimp only [BSchema.sDepth] at hd
      have h1 := dag_weaken H (DAGDerives.ax .axTop (d := d) (s := 1)
        (Nat.zero_le d) (Nat.le_refl 1)) (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
      refine h1.mono (Nat.le_refl d) ?_
      simp only [BSchema.sSize, FregeAxiom.formula, BForm.bSize, Nat.one_mul]; omega
  | .bot, _, hd => by
      dsimp only [BSchema.sDepth] at hd
      have h1 := dag_weaken H (dag_neg_bot (d := d) (by omega))
        (by simp only [BForm.bDepth]; omega)
      refine h1.mono (Nat.le_refl d) ?_
      simp only [BSchema.sSize, BForm.bSize, Nat.one_mul]; omega
  | .neg a, hlt, hd => by
      dsimp only [BSchema.sDepth] at hd
      have hda := a.bDepth_toBForm_le env D hD
      have hsa := a.bSize_toBForm_le env S hS hSz
      have iha := dag_eval_bschema k env v H D S d sAtom hS hD hSz hatom a hlt (by omega)
      have hbud := bschema_budget_un_step a.sSize sAtom H.bSize S
        (a.sSize * (sAtom + 32000 * (H.bSize + a.sSize * S) + 40000)) (Nat.le_refl _) hS
      dsimp only [BSchema.sSize]
      cases hv : a.eval v
      · simp only [BSchema.eval, hv, Bool.not_false, ↓reduceIte, BSchema.toBForm] at iha ⊢
        refine iha.mono (Nat.le_refl d) (Nat.le_trans ?_ hbud)
        clear * - hsa hS; omega
      · simp only [BSchema.eval, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          BSchema.toBForm] at iha ⊢
        have hdni := dag_dni (d := d) (a.toBForm env) (by omega)
        have h1 := dag_syl iha hdni (by simp only [BForm.bDepth]; omega)
        refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ hbud)
        simp only [BForm.bSize]; clear * - hsa hS; omega
  | .and a b, hlt, hd => by
      dsimp only [BSchema.sDepth] at hd
      have hlt' : a.atomsLt k = true ∧ b.atomsLt k = true := by
        simpa [BSchema.atomsLt, Bool.and_eq_true] using hlt
      have hda := a.bDepth_toBForm_le env D hD; have hdb := b.bDepth_toBForm_le env D hD
      have hsa := a.bSize_toBForm_le env S hS hSz; have hsb := b.bSize_toBForm_le env S hS hSz
      have iha := dag_eval_bschema k env v H D S d sAtom hS hD hSz hatom a hlt'.1 (by omega)
      have ihb := dag_eval_bschema k env v H D S d sAtom hS hD hSz hatom b hlt'.2 (by omega)
      dsimp only [BSchema.sSize]
      cases hva : a.eval v <;> cases hvb : b.eval v <;>
        simp only [BSchema.eval, hva, hvb, Bool.and_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, BSchema.toBForm] at iha ihb ⊢
      · have hEL := DAGDerives.ax (.axAndEL (a.toBForm env) (b.toBForm env)) (d := d)
          (s := 2 * (a.toBForm env).bSize + (b.toBForm env).bSize + 2)
          (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
          (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
        have hc := dag_contra hEL (by simp only [BForm.bDepth]; omega)
        have h1 := dag_syl iha hc (by simp only [BForm.bDepth]; omega)
        refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
          sAtom H.bSize S _ 0 (Nat.le_refl _) (Nat.zero_le _) hS))
        simp only [BForm.bSize]; clear * - hsa hsb hS; omega
      · have hEL := DAGDerives.ax (.axAndEL (a.toBForm env) (b.toBForm env)) (d := d)
          (s := 2 * (a.toBForm env).bSize + (b.toBForm env).bSize + 2)
          (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
          (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
        have hc := dag_contra hEL (by simp only [BForm.bDepth]; omega)
        have h1 := dag_syl iha hc (by simp only [BForm.bDepth]; omega)
        refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
          sAtom H.bSize S _ 0 (Nat.le_refl _) (Nat.zero_le _) hS))
        simp only [BForm.bSize]; clear * - hsa hsb hS; omega
      · have hER := DAGDerives.ax (.axAndER (a.toBForm env) (b.toBForm env)) (d := d)
          (s := (a.toBForm env).bSize + 2 * (b.toBForm env).bSize + 2)
          (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
          (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
        have hc := dag_contra hER (by simp only [BForm.bDepth]; omega)
        have h1 := dag_syl ihb hc (by simp only [BForm.bDepth]; omega)
        refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
          sAtom H.bSize S 0 _ (Nat.zero_le _) (Nat.le_refl _) hS))
        simp only [BForm.bSize]; clear * - hsa hsb hS; omega
      · have h1 := dag_andI_under iha ihb (by omega)
        refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
          sAtom H.bSize S _ _ (Nat.le_refl _) (Nat.le_refl _) hS))
        clear * - hsa hsb hS; omega
  | .or a b, hlt, hd => by
      dsimp only [BSchema.sDepth] at hd
      have hlt' : a.atomsLt k = true ∧ b.atomsLt k = true := by
        simpa [BSchema.atomsLt, Bool.and_eq_true] using hlt
      have hda := a.bDepth_toBForm_le env D hD; have hdb := b.bDepth_toBForm_le env D hD
      have hsa := a.bSize_toBForm_le env S hS hSz; have hsb := b.bSize_toBForm_le env S hS hSz
      have iha := dag_eval_bschema k env v H D S d sAtom hS hD hSz hatom a hlt'.1 (by omega)
      have ihb := dag_eval_bschema k env v H D S d sAtom hS hD hSz hatom b hlt'.2 (by omega)
      dsimp only [BSchema.sSize]
      cases hva : a.eval v <;> cases hvb : b.eval v <;>
        simp only [BSchema.eval, hva, hvb, Bool.or_true, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte, BSchema.toBForm] at iha ihb ⊢
      · have h1 := dag_neg_or_of_neg_neg iha ihb (by omega)
        refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
          sAtom H.bSize S _ _ (Nat.le_refl _) (Nat.le_refl _) hS))
        clear * - hsa hsb hS; omega
      · have hIR := DAGDerives.ax (.axOrIR (a.toBForm env) (b.toBForm env)) (d := d)
          (s := (a.toBForm env).bSize + 2 * (b.toBForm env).bSize + 2)
          (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
          (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
        have h1 := dag_syl ihb hIR (by simp only [BForm.bDepth]; omega)
        refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
          sAtom H.bSize S 0 _ (Nat.zero_le _) (Nat.le_refl _) hS))
        simp only [BForm.bSize]; clear * - hsa hsb hS; omega
      · have hIL := DAGDerives.ax (.axOrIL (a.toBForm env) (b.toBForm env)) (d := d)
          (s := 2 * (a.toBForm env).bSize + (b.toBForm env).bSize + 2)
          (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
          (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
        have h1 := dag_syl iha hIL (by simp only [BForm.bDepth]; omega)
        refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
          sAtom H.bSize S _ 0 (Nat.le_refl _) (Nat.zero_le _) hS))
        simp only [BForm.bSize]; clear * - hsa hsb hS; omega
      · have hIL := DAGDerives.ax (.axOrIL (a.toBForm env) (b.toBForm env)) (d := d)
          (s := 2 * (a.toBForm env).bSize + (b.toBForm env).bSize + 2)
          (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
          (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
        have h1 := dag_syl iha hIL (by simp only [BForm.bDepth]; omega)
        refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
          sAtom H.bSize S _ 0 (Nat.le_refl _) (Nat.zero_le _) hS))
        simp only [BForm.bSize]; clear * - hsa hsb hS; omega
  | .imp a b, hlt, hd => by
      dsimp only [BSchema.sDepth] at hd
      have hlt' : a.atomsLt k = true ∧ b.atomsLt k = true := by
        simpa [BSchema.atomsLt, Bool.and_eq_true] using hlt
      have hda := a.bDepth_toBForm_le env D hD; have hdb := b.bDepth_toBForm_le env D hD
      have hsa := a.bSize_toBForm_le env S hS hSz; have hsb := b.bSize_toBForm_le env S hS hSz
      have iha := dag_eval_bschema k env v H D S d sAtom hS hD hSz hatom a hlt'.1 (by omega)
      have ihb := dag_eval_bschema k env v H D S d sAtom hS hD hSz hatom b hlt'.2 (by omega)
      dsimp only [BSchema.sSize]
      cases hva : a.eval v <;> cases hvb : b.eval v <;>
        simp only [BSchema.eval, hva, hvb, Bool.not_false, Bool.not_true, Bool.true_or,
          Bool.false_or, Bool.false_eq_true, ↓reduceIte, BSchema.toBForm] at iha ihb ⊢
      · have hnef := DAGDerives.ofTree (d := d) (tfNegExFalso (a.toBForm env) (b.toBForm env))
          (Nat.le_trans (tfNegExFalso_depth _ _) (by omega)) (tfNegExFalso_size _ _)
        have h1 := dag_syl iha hnef (by simp only [BForm.bDepth]; omega)
        refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
          sAtom H.bSize S _ 0 (Nat.le_refl _) (Nat.zero_le _) hS))
        simp only [BForm.bSize]; clear * - hsa hsb hS; omega
      · have hK := DAGDerives.ax (.axK (b.toBForm env) (a.toBForm env)) (d := d)
          (s := 2 * (b.toBForm env).bSize + (a.toBForm env).bSize + 2)
          (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
          (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
        have h1 := dag_syl ihb hK (by simp only [BForm.bDepth]; omega)
        refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
          sAtom H.bSize S 0 _ (Nat.zero_le _) (Nat.le_refl _) hS))
        simp only [BForm.bSize]; clear * - hsa hsb hS; omega
      · have h1 := dag_neg_imp_of_pos_neg iha ihb (by omega)
        refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
          sAtom H.bSize S _ _ (Nat.le_refl _) (Nat.le_refl _) hS))
        clear * - hsa hsb hS; omega
      · have hK := DAGDerives.ax (.axK (b.toBForm env) (a.toBForm env)) (d := d)
          (s := 2 * (b.toBForm env).bSize + (a.toBForm env).bSize + 2)
          (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
          (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
        have h1 := dag_syl ihb hK (by simp only [BForm.bDepth]; omega)
        refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
          sAtom H.bSize S 0 _ (Nat.zero_le _) (Nat.le_refl _) hS))
        simp only [BForm.bSize]; clear * - hsa hsb hS; omega

/-- Recursive case-splitting helper for `dag_bschema_taut`: resolves the first `m ≤ k` atoms of
`s` given context `H` deciding all atoms in `[m, k)`. -/
private theorem dag_bschema_taut_aux (k : Nat) (s : BSchema) (hlt : s.atomsLt k = true)
    (htaut : ∀ v : Nat → Bool, s.eval v = true) :
    ∀ (m : Nat), m ≤ k → ∀ (env : Nat → BForm) (D S d : Nat) (H : BForm)
      (v : Nat → Bool) (sA : Nat), 1 ≤ S →
      (∀ i, (env i).bDepth ≤ D) → (∀ i, (env i).bSize ≤ S) →
      H.bDepth ≤ D + (k - m) + 1 → H.bSize ≤ (k - m + 1) * (S + 2) →
      sA ≤ (k - m + 1) * (1000 * ((k + 1) * S) + 1000) →
      (∀ i, m ≤ i → i < k → DAGDerives d sA (.imp H (if v i then env i else .neg (env i)))) →
      D + bschemaDepthPad k s ≤ d →
      DAGDerives d (bschemaSizeMul k s.sSize m * S) (.imp H (s.toBForm env))
  | 0, _, env, D, S, d, H, v, sA, hS, hD, hSz, hHD, hHS, hsA, hat, hd => by
      have h1 := dag_eval_bschema k env v H D S d sA hS hD hSz
        (fun i hik => hat i (Nat.zero_le i) hik) s hlt
        (by dsimp only [bschemaDepthPad] at hd; omega)
      rw [htaut v] at h1; simp only [↓reduceIte] at h1
      refine h1.mono (Nat.le_refl d) ?_
      have hHS' : H.bSize ≤ 3 * (k + 1) * S := by
        have h0 : (k - 0 + 1) * (S + 2) ≤ (k + 1) * (3 * S) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (k + 1) * (3 * S) = 3 * (k + 1) * S := by
          rw [Nat.mul_left_comm, Nat.mul_assoc]
        omega
      have hsA' : sA ≤ (k + 1) * (1000 * (k + 1) + 1000) * S := by
        have h1s : 1000 * ((k + 1) * S) + 1000 ≤ (1000 * (k + 1) + 1000) * S := by
          calc 1000 * ((k + 1) * S) + 1000
              = 1000 * (k + 1) * S + 1000 := by rw [Nat.mul_assoc]
            _ ≤ 1000 * (k + 1) * S + 1000 * S := by omega
            _ = (1000 * (k + 1) + 1000) * S := (Nat.add_mul _ _ _).symm
        have h2s := Nat.mul_le_mul_left (k - 0 + 1) h1s
        have h3s : (k - 0 + 1) * ((1000 * (k + 1) + 1000) * S) =
            (k + 1) * (1000 * (k + 1) + 1000) * S := by
          rw [Nat.sub_zero, Nat.mul_assoc]
        omega
      have hbody : sA + 32000 * (H.bSize + s.sSize * S) + 40000 ≤
          ((k + 1) * (1000 * (k + 1) + 1000) + 32000 * (3 * (k + 1) + s.sSize) + 40000) * S := by
        have h16 : 32000 * (3 * (k + 1) + s.sSize) * S =
            32000 * (3 * (k + 1) * S) + 32000 * (s.sSize * S) := by
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc 32000 (3 * (k + 1)) S,
            Nat.mul_assoc 32000 s.sSize S]
        rw [Nat.add_mul, Nat.add_mul, h16]; omega
      have hfin := Nat.mul_le_mul_left s.sSize hbody
      dsimp only [bschemaSizeMul]
      rwa [← Nat.mul_assoc] at hfin
  | m + 1, hm, env, D, S, d, H, v, sA, hS, hD, hSz, hHD, hHS, hsA, hat, hd => by
      let A := env m
      have hAD : A.bDepth ≤ D := hD m
      have hAS : A.bSize ≤ S := hSz m
      have hSD := s.bDepth_toBForm_le env D hD
      have hSS := s.bSize_toBForm_le env S hS hSz
      have hkm : k - m = k - (m + 1) + 1 := by omega
      let HT := BForm.and H A
      let HF := BForm.and H (.neg A)
      have hHTD : HT.bDepth ≤ D + (k - m) + 1 := by dsimp only [HT, BForm.bDepth]; omega
      have hHFD : HF.bDepth ≤ D + (k - m) + 1 := by dsimp only [HF, BForm.bDepth]; omega
      have hHTS : HT.bSize ≤ (k - m + 1) * (S + 2) := by
        dsimp only [HT, BForm.bSize]; rw [hkm, Nat.add_assoc, Nat.add_mul, Nat.one_mul]; omega
      have hHFS : HF.bSize ≤ (k - m + 1) * (S + 2) := by
        dsimp only [HF, BForm.bSize]; rw [hkm, Nat.add_assoc, Nat.add_mul, Nat.one_mul]; omega
      have hHS_lin : H.bSize ≤ 3 * ((k + 1) * S) := by
        have h0 : (k - (m + 1) + 1) * (S + 2) ≤ (k + 1) * (3 * S) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (k + 1) * (3 * S) = 3 * ((k + 1) * S) := by rw [Nat.mul_left_comm]
        omega
      let sA' := (k - m + 1) * (1000 * ((k + 1) * S) + 1000)
      have hsA_step : sA + 900 * ((k + 1) * S) + 900 ≤ sA' := by
        have hexp : sA' = (k - (m + 1) + 1) * (1000 * ((k + 1) * S) + 1000) +
            (1000 * ((k + 1) * S) + 1000) := by
          dsimp only [sA']; rw [hkm, Nat.add_mul, Nat.one_mul]
        omega
      have hpad : D + bschemaDepthPad k s ≤ d := hd
      have hd_pad : D + max (k + 2) s.sDepth + 48 ≤ d := by
        dsimp only [bschemaDepthPad] at hd; exact hd
      let vT : Nat → Bool := fun i => if i = m then true else v i
      let vF : Nat → Bool := fun i => if i = m then false else v i
      have hatT : ∀ i, m ≤ i → i < k →
          DAGDerives d sA' (.imp HT (if vT i then env i else .neg (env i))) := by
        intro i hi hik
        by_cases him : i = m
        · subst him; simp only [vT, ↓reduceIte]
          have hER := DAGDerives.ax (.axAndER H A) (d := d) (s := H.bSize + 2 * A.bSize + 2)
            (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
            (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
          refine hER.mono (Nat.le_refl d) ?_
          have : S ≤ (k + 1) * S := Nat.le_mul_of_pos_left S (Nat.succ_pos k)
          omega
        · have hge : m + 1 ≤ i := by omega
          have hv : vT i = v i := by dsimp only [vT]; simp [him]
          rw [hv]
          have hEL := DAGDerives.ax (.axAndEL H A) (d := d) (s := 2 * H.bSize + A.bSize + 2)
            (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
            (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
          have hiD : (env i).bDepth ≤ D := hD i
          have hiS : (env i).bSize ≤ S := hSz i
          have h1 := dag_syl hEL (hat i hge hik) (by
            cases v i <;> simp only [↓reduceIte, Bool.false_eq_true, BForm.bDepth] <;> omega)
          refine h1.mono (Nat.le_refl d) ?_
          have h1S : S ≤ (k + 1) * S := Nat.le_mul_of_pos_left S (Nat.succ_pos k)
          cases v i <;> simp only [↓reduceIte, Bool.false_eq_true, BForm.bSize] <;> omega
      have hatF : ∀ i, m ≤ i → i < k →
          DAGDerives d sA' (.imp HF (if vF i then env i else .neg (env i))) := by
        intro i hi hik
        by_cases him : i = m
        · subst him; simp only [vF, ↓reduceIte, Bool.false_eq_true]
          have hER := DAGDerives.ax (.axAndER H (.neg A)) (d := d)
            (s := H.bSize + 2 * A.bSize + 4)
            (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
            (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
          refine hER.mono (Nat.le_refl d) ?_
          have : S ≤ (k + 1) * S := Nat.le_mul_of_pos_left S (Nat.succ_pos k)
          omega
        · have hge : m + 1 ≤ i := by omega
          have hv : vF i = v i := by dsimp only [vF]; simp [him]
          rw [hv]
          have hEL := DAGDerives.ax (.axAndEL H (.neg A)) (d := d)
            (s := 2 * H.bSize + A.bSize + 3)
            (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
            (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
          have hiD : (env i).bDepth ≤ D := hD i
          have hiS : (env i).bSize ≤ S := hSz i
          have h1 := dag_syl hEL (hat i hge hik) (by
            cases v i <;> simp only [↓reduceIte, Bool.false_eq_true, BForm.bDepth] <;> omega)
          refine h1.mono (Nat.le_refl d) ?_
          have h1S : S ≤ (k + 1) * S := Nat.le_mul_of_pos_left S (Nat.succ_pos k)
          cases v i <;> simp only [↓reduceIte, Bool.false_eq_true, BForm.bSize] <;> omega
      have hT := dag_bschema_taut_aux k s hlt htaut m (by omega) env D S d HT vT sA'
        hS hD hSz hHTD hHTS (Nat.le_refl sA') hatT hpad
      have hF := dag_bschema_taut_aux k s hlt htaut m (by omega) env D S d HF vF sA'
        hS hD hSz hHFD hHFS (Nat.le_refl sA') hatF hpad
      have hTc := dag_flip (dag_curry hT (by omega)) (by omega)
      have hFc := dag_flip (dag_curry hF (by simp only [BForm.bDepth]; omega))
        (by simp only [BForm.bDepth]; omega)
      have hfin := dag_caseSplit hTc hFc (by simp only [BForm.bDepth]; omega)
      refine hfin.mono (Nat.le_refl d) ?_
      dsimp only [bschemaSizeMul]
      have h2m : (2 * bschemaSizeMul k s.sSize m + 80000 * (k + s.sSize + 6)) * S =
          2 * (bschemaSizeMul k s.sSize m * S) +
            (80000 * (k * S) + 80000 * (s.sSize * S) + 480000 * S) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
      have hH_exp : 3 * ((k + 1) * S) = 3 * (k * S) + 3 * S := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      rw [h2m]; rw [hH_exp] at hHS_lin
      simp only [BForm.bSize]; omega

/-- Automated, choice-free propositional tautology compiler `dag_bschema_taut`: any `BSchema`
tautology over atoms `< k` compiles constructively into `DAGDerives` with depth
`D + bschemaDepthPad k s` and size `bschemaSizeMul k s.sSize k * S + s.sSize * S + 20`. -/
theorem dag_bschema_taut (k : Nat) (s : BSchema) (hlt : s.atomsLt k = true)
    (htaut : ∀ v : Nat → Bool, s.eval v = true)
    (env : Nat → BForm) (D S d : Nat) (hS : 1 ≤ S)
    (hD : ∀ i, (env i).bDepth ≤ D) (hSz : ∀ i, (env i).bSize ≤ S)
    (hd : D + bschemaDepthPad k s ≤ d) :
    DAGDerives d (bschemaSizeMul k s.sSize k * S + s.sSize * S + 20) (s.toBForm env) := by
  have htop := dag_bschema_taut_aux k s hlt htaut k (Nat.le_refl k) env D S d .top
    (fun _ => false) 0 hS hD hSz (by simp only [BForm.bDepth]; omega)
    (by simp only [BForm.bSize, Nat.sub_self]; omega) (Nat.zero_le _)
    (fun i hi hik => absurd hi (Nat.not_le.mpr hik)) hd
  have hax := DAGDerives.ax .axTop (d := d) (s := 1) (Nat.zero_le d) (Nat.le_refl 1)
  have hSS := s.bSize_toBForm_le env S hS hSz
  exact (htop.mp hax).mono (Nat.le_refl d) (by omega)

/-! ### 1.2: Schematic Rules, Congruence, `ite`, and Balanced `bBigAnd`/`balOr` Calculus -/

/-- List-indexed metavariable environment for `BSchema.toBForm`. -/
def bformEnvOf (fs : List BForm) (i : Nat) : BForm :=
  fs.getD i .bot

/-- Monotone uniform size multiplier covering all fixed-arity `BSchema` rules with `≤ 4` atoms
and AST size `≤ 48`. -/
def cDAGRule : Nat :=
  bschemaSizeMul 4 48 4 + 2000

private theorem bschemaSizeMul_mono : ∀ {k₁ k₂ n₁ n₂ m₁ m₂ : Nat},
    k₁ ≤ k₂ → n₁ ≤ n₂ → m₁ ≤ m₂ →
    bschemaSizeMul k₁ n₁ m₁ ≤ bschemaSizeMul k₂ n₂ m₂
  | k₁, k₂, n₁, n₂, 0, 0, hk, hn, _ => by
      dsimp only [bschemaSizeMul]
      refine Nat.mul_le_mul hn ?_
      have h1 : (k₁ + 1) * (1000 * (k₁ + 1) + 1000) ≤ (k₂ + 1) * (1000 * (k₂ + 1) + 1000) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
  | k₁, k₂, n₁, n₂, 0, m₂ + 1, hk, hn, _ => by
      have ih := bschemaSizeMul_mono hk hn (Nat.zero_le m₂)
      change bschemaSizeMul k₁ n₁ 0 ≤ 2 * bschemaSizeMul k₂ n₂ m₂ + 80000 * (k₂ + n₂ + 6)
      omega
  | _, _, _, _, m₁ + 1, 0, _, _, hm => by omega
  | k₁, k₂, n₁, n₂, m₁ + 1, m₂ + 1, hk, hn, hm => by
      have ih := bschemaSizeMul_mono hk hn (by omega : m₁ ≤ m₂)
      dsimp only [bschemaSizeMul]; omega

/-- Decidable tautology checker for `BSchema` formulas over atoms `{0, 1, 2, 3}`. -/
def BSchema.isTaut4 (s : BSchema) : Bool :=
  (List.range 16).all (fun m => s.eval (fun i => (m / 2 ^ i) % 2 == 1))

private theorem BSchema.eval_congr_lt4 (s : BSchema) (hlt : s.atomsLt 4 = true)
    (v₁ v₂ : Nat → Bool) (h : ∀ i < 4, v₁ i = v₂ i) : s.eval v₁ = s.eval v₂ := by
  induction s with
  | atom i =>
      simp only [BSchema.atomsLt, decide_eq_true_eq] at hlt
      exact h i hlt
  | bot => rfl
  | top => rfl
  | neg a iha => simp only [BSchema.eval, iha hlt]
  | and a b iha ihb =>
      simp only [BSchema.atomsLt, Bool.and_eq_true] at hlt
      simp only [BSchema.eval, iha hlt.1, ihb hlt.2]
  | or a b iha ihb =>
      simp only [BSchema.atomsLt, Bool.and_eq_true] at hlt
      simp only [BSchema.eval, iha hlt.1, ihb hlt.2]
  | imp a b iha ihb =>
      simp only [BSchema.atomsLt, Bool.and_eq_true] at hlt
      simp only [BSchema.eval, iha hlt.1, ihb hlt.2]

/-- Soundness of `BSchema.isTaut4`: every valuation satisfies `s`. -/
theorem BSchema.eval_eq_true_of_isTaut4 (s : BSchema) (hlt : s.atomsLt 4 = true)
    (ht : s.isTaut4 = true) (v : Nat → Bool) : s.eval v = true := by
  let b (i : Nat) : Nat := if v i then 1 else 0
  let m : Nat := b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3
  have hm : m < 16 := by
    have h0 : b 0 ≤ 1 := by dsimp [b]; split <;> omega
    have h1 : b 1 ≤ 1 := by dsimp [b]; split <;> omega
    have h2 : b 2 ≤ 1 := by dsimp [b]; split <;> omega
    have h3 : b 3 ≤ 1 := by dsimp [b]; split <;> omega
    omega
  have hev := List.all_eq_true.mp ht m (List.mem_range.mpr hm)
  rw [s.eval_congr_lt4 hlt v (fun i => (m / 2 ^ i) % 2 == 1)]
  · exact hev
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;>
      cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
      simp [m, b, h0, h1, h2, h3]

/-- Generic schematic tautology rule over `≤ 4` atoms (`s.sSize ≤ 48`, `s.sDepth ≤ 12`). -/
theorem dag_rule4 (s : BSchema) (hlt : s.atomsLt 4 = true)
    (hsz : s.sSize ≤ 48) (hdep : s.sDepth ≤ 12)
    (htaut : s.isTaut4 = true)
    (fs : List BForm) (D S d : Nat) (hS : 1 ≤ S)
    (hD : ∀ φ ∈ fs, φ.bDepth ≤ D) (hSz : ∀ φ ∈ fs, φ.bSize ≤ S)
    (hd : D + 60 ≤ d) :
    DAGDerives d (cDAGRule * S) (s.toBForm (bformEnvOf fs)) := by
  have henvD : ∀ i, (bformEnvOf fs i).bDepth ≤ D := fun i => by
    dsimp only [bformEnvOf]
    by_cases hi : i < fs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hD _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      exact Nat.zero_le D
  have henvS : ∀ i, (bformEnvOf fs i).bSize ≤ S := fun i => by
    dsimp only [bformEnvOf]
    by_cases hi : i < fs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hSz _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      exact hS
  have h1 := dag_bschema_taut 4 s hlt (s.eval_eq_true_of_isTaut4 hlt htaut)
    (bformEnvOf fs) D S d hS henvD henvS (by dsimp only [bschemaDepthPad]; omega)
  refine h1.mono (Nat.le_refl d) ?_
  have hm := bschemaSizeMul_mono (Nat.le_refl 4) hsz (Nat.le_refl 4)
  have hmS := Nat.mul_le_mul_right S hm
  have hsS : s.sSize * S + 20 ≤ 2000 * S := by
    have := Nat.mul_le_mul_right S hsz; omega
  dsimp only [cDAGRule]; rw [Nat.add_mul]; omega

/-- Helper: `cDAGRule` is at least `2000`. -/
theorem cDAGRule_ge_2000 : 2000 ≤ cDAGRule := by
  dsimp only [cDAGRule]; omega

/-- Helper: `bSumSize [a, b]` equals `a.bSize + b.bSize`. -/
private theorem env_list2_bounds (A B : BForm) :
    (∀ φ ∈ [A, B], φ.bDepth ≤ max A.bDepth B.bDepth) ∧
    (∀ φ ∈ [A, B], φ.bSize ≤ A.bSize + B.bSize) := by
  constructor
  · intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl <;> omega
  · intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl <;> omega

private theorem env_list3_bounds (A B C : BForm) :
    (∀ φ ∈ [A, B, C], φ.bDepth ≤ max A.bDepth (max B.bDepth C.bDepth)) ∧
    (∀ φ ∈ [A, B, C], φ.bSize ≤ A.bSize + B.bSize + C.bSize) := by
  constructor
  · intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl <;> omega
  · intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl <;> omega

private theorem env_list4_bounds (A B C E : BForm) :
    (∀ φ ∈ [A, B, C, E], φ.bDepth ≤ max (max A.bDepth B.bDepth) (max C.bDepth E.bDepth)) ∧
    (∀ φ ∈ [A, B, C, E], φ.bSize ≤ A.bSize + B.bSize + C.bSize + E.bSize) := by
  constructor
  · intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl <;> omega
  · intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl <;> omega

/-- Additive biconditional transitivity (`A ↔ B`, `B ↔ C` ⇒ `A ↔ C`) in `DAGDerives`. -/
theorem dag_iff_trans {d s₁ s₂ : Nat} {A B C : BForm}
    (h₁ : DAGDerives d s₁ (A.iff B)) (h₂ : DAGDerives d s₂ (B.iff C))
    (hd : max A.bDepth (max B.bDepth C.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (A.bSize + B.bSize + C.bSize) + 20) (A.iff C) := by
  let s : BSchema := .imp (.iff (.atom 0) (.atom 1)) (.imp (.iff (.atom 1) (.atom 2)) (.iff (.atom 0) (.atom 2)))
  have ⟨hbD, hbS⟩ := env_list3_bounds A B C
  have hS : 1 ≤ A.bSize + B.bSize + C.bSize := by have := A.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide)
    [A, B, C] (max A.bDepth (max B.bDepth C.bDepth)) (A.bSize + B.bSize + C.bSize) d hS hbD hbS hd
  change DAGDerives d _ (.imp (A.iff B) (.imp (B.iff C) (A.iff C))) at ht
  refine ((ht.mp h₁).mp h₂).mono (Nat.le_refl d) ?_
  simp only [BForm.iff, BForm.bSize, Nat.add_mul]; omega

/-- Additive negation congruence (`A ↔ B` ⇒ `¬A ↔ ¬B`) in `DAGDerives`. -/
theorem dag_cong_neg {d s₁ : Nat} {A B : BForm} (h₁ : DAGDerives d s₁ (A.iff B))
    (hd : max A.bDepth B.bDepth + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (A.bSize + B.bSize) + 20)
      (BForm.iff (.neg A) (.neg B)) := by
  let s : BSchema := .imp (.iff (.atom 0) (.atom 1)) (.iff (.neg (.atom 0)) (.neg (.atom 1)))
  have ⟨hbD, hbS⟩ := env_list2_bounds A B
  have hS : 1 ≤ A.bSize + B.bSize := by have := A.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide)
    [A, B] (max A.bDepth B.bDepth) (A.bSize + B.bSize) d hS hbD hbS hd
  change DAGDerives d _ (.imp (A.iff B) (BForm.iff (.neg A) (.neg B))) at ht
  refine (ht.mp h₁).mono (Nat.le_refl d) ?_
  simp only [BForm.iff, BForm.bSize, Nat.add_mul]; omega

/-- Additive conjunction congruence (`A₁ ↔ A₂`, `B₁ ↔ B₂` ⇒ `A₁ ∧ B₁ ↔ A₂ ∧ B₂`) in `DAGDerives`. -/
theorem dag_cong_and {d s₁ s₂ : Nat} {A₁ A₂ B₁ B₂ : BForm}
    (h₁ : DAGDerives d s₁ (A₁.iff A₂)) (h₂ : DAGDerives d s₂ (B₁.iff B₂))
    (hd : max (max A₁.bDepth A₂.bDepth) (max B₁.bDepth B₂.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize) + 20)
      (BForm.iff (.and A₁ B₁) (.and A₂ B₂)) := by
  let s : BSchema := .imp (.iff (.atom 0) (.atom 1))
    (.imp (.iff (.atom 2) (.atom 3)) (.iff (.and (.atom 0) (.atom 2)) (.and (.atom 1) (.atom 3))))
  have ⟨hbD, hbS⟩ := env_list4_bounds A₁ A₂ B₁ B₂
  have hS : 1 ≤ A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize := by have := A₁.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide)
    [A₁, A₂, B₁, B₂] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (A₁.iff A₂) (.imp (B₁.iff B₂) (BForm.iff (.and A₁ B₁) (.and A₂ B₂)))) at ht
  refine ((ht.mp h₁).mp h₂).mono (Nat.le_refl d) ?_
  have := A₁.bSize_pos; have := A₂.bSize_pos; have := B₁.bSize_pos; have := B₂.bSize_pos
  simp only [BForm.iff, BForm.bSize, Nat.add_mul]; omega

/-- Additive disjunction congruence (`A₁ ↔ A₂`, `B₁ ↔ B₂` ⇒ `A₁ ∨ B₁ ↔ A₂ ∨ B₂`) in `DAGDerives`. -/
theorem dag_cong_or {d s₁ s₂ : Nat} {A₁ A₂ B₁ B₂ : BForm}
    (h₁ : DAGDerives d s₁ (A₁.iff A₂)) (h₂ : DAGDerives d s₂ (B₁.iff B₂))
    (hd : max (max A₁.bDepth A₂.bDepth) (max B₁.bDepth B₂.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize) + 20)
      (BForm.iff (.or A₁ B₁) (.or A₂ B₂)) := by
  let s : BSchema := .imp (.iff (.atom 0) (.atom 1))
    (.imp (.iff (.atom 2) (.atom 3)) (.iff (.or (.atom 0) (.atom 2)) (.or (.atom 1) (.atom 3))))
  have ⟨hbD, hbS⟩ := env_list4_bounds A₁ A₂ B₁ B₂
  have hS : 1 ≤ A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize := by have := A₁.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide)
    [A₁, A₂, B₁, B₂] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (A₁.iff A₂) (.imp (B₁.iff B₂) (BForm.iff (.or A₁ B₁) (.or A₂ B₂)))) at ht
  refine ((ht.mp h₁).mp h₂).mono (Nat.le_refl d) ?_
  have := A₁.bSize_pos; have := A₂.bSize_pos; have := B₁.bSize_pos; have := B₂.bSize_pos
  simp only [BForm.iff, BForm.bSize, Nat.add_mul]; omega

/-- Additive implication congruence (`A₁ ↔ A₂`, `B₁ ↔ B₂` ⇒ `(A₁ → B₁) ↔ (A₂ → B₂)`). -/
theorem dag_cong_imp {d s₁ s₂ : Nat} {A₁ A₂ B₁ B₂ : BForm}
    (h₁ : DAGDerives d s₁ (A₁.iff A₂)) (h₂ : DAGDerives d s₂ (B₁.iff B₂))
    (hd : max (max A₁.bDepth A₂.bDepth) (max B₁.bDepth B₂.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize) + 20)
      (BForm.iff (.imp A₁ B₁) (.imp A₂ B₂)) := by
  let s : BSchema := .imp (.iff (.atom 0) (.atom 1))
    (.imp (.iff (.atom 2) (.atom 3)) (.iff (.imp (.atom 0) (.atom 2)) (.imp (.atom 1) (.atom 3))))
  have ⟨hbD, hbS⟩ := env_list4_bounds A₁ A₂ B₁ B₂
  have hS : 1 ≤ A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize := by have := A₁.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide)
    [A₁, A₂, B₁, B₂] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (A₁.iff A₂) (.imp (B₁.iff B₂) (BForm.iff (.imp A₁ B₁) (.imp A₂ B₂)))) at ht
  refine ((ht.mp h₁).mp h₂).mono (Nat.le_refl d) ?_
  have := A₁.bSize_pos; have := A₂.bSize_pos; have := B₁.bSize_pos; have := B₂.bSize_pos
  simp only [BForm.iff, BForm.bSize, Nat.add_mul]; omega

/-- Additive biconditional congruence (`A₁ ↔ A₂`, `B₁ ↔ B₂` ⇒ `(A₁ ↔ B₁) ↔ (A₂ ↔ B₂)`). -/
theorem dag_cong_iff {d s₁ s₂ : Nat} {A₁ A₂ B₁ B₂ : BForm}
    (h₁ : DAGDerives d s₁ (A₁.iff A₂)) (h₂ : DAGDerives d s₂ (B₁.iff B₂))
    (hd : max (max A₁.bDepth A₂.bDepth) (max B₁.bDepth B₂.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize) + 20)
      ((A₁.iff B₁).iff (A₂.iff B₂)) := by
  let s : BSchema := .imp (.iff (.atom 0) (.atom 1))
    (.imp (.iff (.atom 2) (.atom 3)) (.iff (.iff (.atom 0) (.atom 2)) (.iff (.atom 1) (.atom 3))))
  have ⟨hbD, hbS⟩ := env_list4_bounds A₁ A₂ B₁ B₂
  have hS : 1 ≤ A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize := by have := A₁.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide) (by decide) [A₁, A₂, B₁, B₂] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (A₁.iff A₂) (.imp (B₁.iff B₂) ((A₁.iff B₁).iff (A₂.iff B₂)))) at ht
  refine ((ht.mp h₁).mp h₂).mono (Nat.le_refl d) ?_
  have := A₁.bSize_pos; have := A₂.bSize_pos; have := B₁.bSize_pos; have := B₂.bSize_pos
  simp only [BForm.iff, BForm.bSize, Nat.add_mul]; omega

/-- Conditional selection true branch: `⊢ C → (iteForm C T F ↔ T)`. -/
theorem dag_ite_true {d : Nat} (C T F : BForm)
    (hd : max C.bDepth (max T.bDepth F.bDepth) + 60 ≤ d) :
    DAGDerives d (cDAGRule * (C.bSize + T.bSize + F.bSize)) (.imp C ((iteForm C T F).iff T)) := by
  let s : BSchema := .imp (.atom 0) (.iff (.ite (.atom 0) (.atom 1) (.atom 2)) (.atom 1))
  have ⟨hbD, hbS⟩ := env_list3_bounds C T F
  have hS : 1 ≤ C.bSize + T.bSize + F.bSize := by have := C.bSize_pos; omega
  exact dag_rule4 s rfl (by decide) (by decide)
    (by decide)
    [C, T, F] _ _ d hS hbD hbS hd

/-- Conditional selection false branch: `⊢ ¬C → (iteForm C T F ↔ F)`. -/
theorem dag_ite_false {d : Nat} (C T F : BForm)
    (hd : max C.bDepth (max T.bDepth F.bDepth) + 60 ≤ d) :
    DAGDerives d (cDAGRule * (C.bSize + T.bSize + F.bSize))
      (.imp (.neg C) ((iteForm C T F).iff F)) := by
  let s : BSchema := .imp (.neg (.atom 0)) (.iff (.ite (.atom 0) (.atom 1) (.atom 2)) (.atom 2))
  have ⟨hbD, hbS⟩ := env_list3_bounds C T F
  have hS : 1 ≤ C.bSize + T.bSize + F.bSize := by have := C.bSize_pos; omega
  exact dag_rule4 s rfl (by decide) (by decide)
    (by decide)
    [C, T, F] _ _ d hS hbD hbS hd

/-- Constant absorption `A ↔ ⊤` ⇒ `A ∧ B ↔ B`. -/
theorem dag_and_top_left {d s₁ : Nat} {A B : BForm} (h₁ : DAGDerives d s₁ (A.iff .top))
    (hd : max A.bDepth B.bDepth + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (A.bSize + B.bSize) + 20) ((BForm.and A B).iff B) := by
  let s : BSchema := .imp (.iff (.atom 0) .top) (.iff (.and (.atom 0) (.atom 1)) (.atom 1))
  have ⟨hbD, hbS⟩ := env_list2_bounds A B
  have hS : 1 ≤ A.bSize + B.bSize := by have := A.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide) [A, B] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (A.iff .top) ((BForm.and A B).iff B)) at ht
  refine (ht.mp h₁).mono (Nat.le_refl d) ?_
  simp only [BForm.iff, BForm.bSize, Nat.add_mul]; omega

/-- Constant absorption `A ↔ ⊥` ⇒ `A ∧ B ↔ ⊥`. -/
theorem dag_and_bot_left {d s₁ : Nat} {A B : BForm} (h₁ : DAGDerives d s₁ (A.iff .bot))
    (hd : max A.bDepth B.bDepth + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (A.bSize + B.bSize) + 20) ((BForm.and A B).iff .bot) := by
  let s : BSchema := .imp (.iff (.atom 0) .bot) (.iff (.and (.atom 0) (.atom 1)) .bot)
  have ⟨hbD, hbS⟩ := env_list2_bounds A B
  have hS : 1 ≤ A.bSize + B.bSize := by have := A.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide) [A, B] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (A.iff .bot) ((BForm.and A B).iff .bot)) at ht
  refine (ht.mp h₁).mono (Nat.le_refl d) ?_
  simp only [BForm.iff, BForm.bSize, Nat.add_mul]; omega

/-- Constant absorption `B ↔ ⊥` ⇒ `A ∧ B ↔ ⊥`. -/
theorem dag_and_bot_right {d s₁ : Nat} {A B : BForm} (h₁ : DAGDerives d s₁ (B.iff .bot))
    (hd : max A.bDepth B.bDepth + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (A.bSize + B.bSize) + 20) ((BForm.and A B).iff .bot) := by
  let s : BSchema := .imp (.iff (.atom 1) .bot) (.iff (.and (.atom 0) (.atom 1)) .bot)
  have ⟨hbD, hbS⟩ := env_list2_bounds A B
  have hS : 1 ≤ A.bSize + B.bSize := by have := A.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide) [A, B] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (B.iff .bot) ((BForm.and A B).iff .bot)) at ht
  refine (ht.mp h₁).mono (Nat.le_refl d) ?_
  simp only [BForm.iff, BForm.bSize, Nat.add_mul]; omega

/-- Constant absorption `A ↔ ⊥` ⇒ `A ∨ B ↔ B`. -/
theorem dag_or_bot_left {d s₁ : Nat} {A B : BForm} (h₁ : DAGDerives d s₁ (A.iff .bot))
    (hd : max A.bDepth B.bDepth + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (A.bSize + B.bSize) + 20) ((BForm.or A B).iff B) := by
  let s : BSchema := .imp (.iff (.atom 0) .bot) (.iff (.or (.atom 0) (.atom 1)) (.atom 1))
  have ⟨hbD, hbS⟩ := env_list2_bounds A B
  have hS : 1 ≤ A.bSize + B.bSize := by have := A.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide) [A, B] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (A.iff .bot) ((BForm.or A B).iff B)) at ht
  refine (ht.mp h₁).mono (Nat.le_refl d) ?_
  simp only [BForm.iff, BForm.bSize, Nat.add_mul]; omega

/-- Constant absorption `B ↔ ⊥` ⇒ `A ∨ B ↔ A`. -/
theorem dag_or_bot_right {d s₁ : Nat} {A B : BForm} (h₁ : DAGDerives d s₁ (B.iff .bot))
    (hd : max A.bDepth B.bDepth + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (A.bSize + B.bSize) + 20) ((BForm.or A B).iff A) := by
  let s : BSchema := .imp (.iff (.atom 1) .bot) (.iff (.or (.atom 0) (.atom 1)) (.atom 0))
  have ⟨hbD, hbS⟩ := env_list2_bounds A B
  have hS : 1 ≤ A.bSize + B.bSize := by have := A.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide) [A, B] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (B.iff .bot) ((BForm.or A B).iff A)) at ht
  refine (ht.mp h₁).mono (Nat.le_refl d) ?_
  simp only [BForm.iff, BForm.bSize, Nat.add_mul]; omega

/-- Constant `¬⊤ ↔ ⊥` and `¬⊥ ↔ ⊤` in `DAGDerives`. -/
theorem dag_neg_top_iff_bot {d : Nat} (hd : 60 ≤ d) :
    DAGDerives d cDAGRule (BForm.iff (.neg .top) .bot) := by
  let s : BSchema := .iff (.neg .top) .bot
  have ht := dag_rule4 s rfl (by decide) (by decide) (by decide) [] 0 1 d (Nat.le_refl 1)
    (fun _ h => by cases h) (fun _ h => by cases h) (by omega)
  change DAGDerives d (cDAGRule * 1) (BForm.iff (.neg .top) .bot) at ht
  simpa only [Nat.mul_one] using ht

/-- Constant `¬⊥ ↔ ⊤` in `DAGDerives`. -/
theorem dag_neg_bot_iff_top {d : Nat} (hd : 60 ≤ d) :
    DAGDerives d cDAGRule (BForm.iff (.neg .bot) .top) := by
  let s : BSchema := .iff (.neg .bot) .top
  have ht := dag_rule4 s rfl (by decide) (by decide) (by decide) [] 0 1 d (Nat.le_refl 1)
    (fun _ h => by cases h) (fun _ h => by cases h) (by omega)
  change DAGDerives d (cDAGRule * 1) (BForm.iff (.neg .bot) .top) at ht
  simpa only [Nat.mul_one] using ht

/-- Constant `⊤ ↔ ⊤`, `⊥ ↔ ⊥`, `⊤ → A ↔ A`, `⊥ → A ↔ ⊤` helper: lift `A ↔ B` onto the LHS of an
implication (`A ↔ B`, `A → C` ⇒ `B → C`). -/
theorem dag_imp_of_iff_left {d s₁ s₂ : Nat} {A B C : BForm}
    (h₁ : DAGDerives d s₁ (A.iff B)) (h₂ : DAGDerives d s₂ (.imp A C))
    (hd : max A.bDepth (max B.bDepth C.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (A.bSize + B.bSize + C.bSize) + 20) (.imp B C) := by
  let s : BSchema := .imp (.iff (.atom 0) (.atom 1)) (.imp (.imp (.atom 0) (.atom 2)) (.imp (.atom 1) (.atom 2)))
  have ⟨hbD, hbS⟩ := env_list3_bounds A B C
  have hS : 1 ≤ A.bSize + B.bSize + C.bSize := by have := A.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide) [A, B, C] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (A.iff B) (.imp (.imp A C) (.imp B C))) at ht
  refine ((ht.mp h₁).mp h₂).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Lift `A ↔ B` onto the RHS of an implication (`A ↔ B`, `C → A` ⇒ `C → B`). -/
theorem dag_imp_of_iff_right {d s₁ s₂ : Nat} {A B C : BForm}
    (h₁ : DAGDerives d s₁ (A.iff B)) (h₂ : DAGDerives d s₂ (.imp C A))
    (hd : max A.bDepth (max B.bDepth C.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (A.bSize + B.bSize + C.bSize) + 20) (.imp C B) := by
  let s : BSchema := .imp (.iff (.atom 0) (.atom 1)) (.imp (.imp (.atom 2) (.atom 0)) (.imp (.atom 2) (.atom 1)))
  have ⟨hbD, hbS⟩ := env_list3_bounds A B C
  have hS : 1 ≤ A.bSize + B.bSize + C.bSize := by have := A.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide) [A, B, C] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (A.iff B) (.imp (.imp C A) (.imp C B))) at ht
  refine ((ht.mp h₁).mp h₂).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Core Gentzen cut rule on binary sequent representations:
`H → φ ∨ D`, `φ ∧ H → D` ⇒ `H → D`. -/
theorem dag_seq_cut_core {d s₁ s₂ : Nat} {H φ D : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (.or φ D))) (h₂ : DAGDerives d s₂ (.imp (.and φ H) D))
    (hd : max H.bDepth (max φ.bDepth D.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (H.bSize + φ.bSize + D.bSize) + 20) (.imp H D) := by
  let s : BSchema := .imp (.imp (.atom 0) (.or (.atom 1) (.atom 2)))
    (.imp (.imp (.and (.atom 1) (.atom 0)) (.atom 2)) (.imp (.atom 0) (.atom 2)))
  have ⟨hbD, hbS⟩ := env_list3_bounds H φ D
  have hS : 1 ≤ H.bSize + φ.bSize + D.bSize := by have := H.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide) [H, φ, D] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (.imp H (.or φ D)) (.imp (.imp (.and φ H) D) (.imp H D))) at ht
  refine ((ht.mp h₁).mp h₂).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Core Gentzen `negL` rule (`H → φ ∨ D` ⇒ `¬φ ∧ H → D`). -/
theorem dag_seq_negL_core {d s₁ : Nat} {H φ D : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (.or φ D)))
    (hd : max H.bDepth (max φ.bDepth D.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (H.bSize + φ.bSize + D.bSize) + 20)
      (.imp (.and (.neg φ) H) D) := by
  let s : BSchema := .imp (.imp (.atom 0) (.or (.atom 1) (.atom 2)))
    (.imp (.and (.neg (.atom 1)) (.atom 0)) (.atom 2))
  have ⟨hbD, hbS⟩ := env_list3_bounds H φ D
  have hS : 1 ≤ H.bSize + φ.bSize + D.bSize := by have := H.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide) [H, φ, D] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (.imp H (.or φ D)) (.imp (.and (.neg φ) H) D)) at ht
  refine (ht.mp h₁).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Core Gentzen `negR` rule (`φ ∧ H → D` ⇒ `H → ¬φ ∨ D`). -/
theorem dag_seq_negR_core {d s₁ : Nat} {H φ D : BForm}
    (h₁ : DAGDerives d s₁ (.imp (.and φ H) D))
    (hd : max H.bDepth (max φ.bDepth D.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (H.bSize + φ.bSize + D.bSize) + 20)
      (.imp H (.or (.neg φ) D)) := by
  let s : BSchema := .imp (.imp (.and (.atom 1) (.atom 0)) (.atom 2))
    (.imp (.atom 0) (.or (.neg (.atom 1)) (.atom 2)))
  have ⟨hbD, hbS⟩ := env_list3_bounds H φ D
  have hS : 1 ≤ H.bSize + φ.bSize + D.bSize := by have := H.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide) [H, φ, D] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (.imp (.and φ H) D) (.imp H (.or (.neg φ) D))) at ht
  refine (ht.mp h₁).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Core Gentzen `andL1` rule (`A ∧ H → D` ⇒ `(A ∧ B) ∧ H → D`). -/
theorem dag_seq_andL1_core {d s₁ : Nat} {H A B D : BForm}
    (h₁ : DAGDerives d s₁ (.imp (.and A H) D))
    (hd : max (max H.bDepth A.bDepth) (max B.bDepth D.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (H.bSize + A.bSize + B.bSize + D.bSize) + 20)
      (.imp (.and (.and A B) H) D) := by
  let s : BSchema := .imp (.imp (.and (.atom 1) (.atom 0)) (.atom 3))
    (.imp (.and (.and (.atom 1) (.atom 2)) (.atom 0)) (.atom 3))
  have ⟨hbD, hbS⟩ := env_list4_bounds H A B D
  have hS : 1 ≤ H.bSize + A.bSize + B.bSize + D.bSize := by have := H.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide)
    [H, A, B, D] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (.imp (.and A H) D) (.imp (.and (.and A B) H) D)) at ht
  refine (ht.mp h₁).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Core Gentzen `andL2` rule (`B ∧ H → D` ⇒ `(A ∧ B) ∧ H → D`). -/
theorem dag_seq_andL2_core {d s₁ : Nat} {H A B D : BForm}
    (h₁ : DAGDerives d s₁ (.imp (.and B H) D))
    (hd : max (max H.bDepth A.bDepth) (max B.bDepth D.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (H.bSize + A.bSize + B.bSize + D.bSize) + 20)
      (.imp (.and (.and A B) H) D) := by
  let s : BSchema := .imp (.imp (.and (.atom 2) (.atom 0)) (.atom 3))
    (.imp (.and (.and (.atom 1) (.atom 2)) (.atom 0)) (.atom 3))
  have ⟨hbD, hbS⟩ := env_list4_bounds H A B D
  have hS : 1 ≤ H.bSize + A.bSize + B.bSize + D.bSize := by have := H.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide)
    [H, A, B, D] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (.imp (.and B H) D) (.imp (.and (.and A B) H) D)) at ht
  refine (ht.mp h₁).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Core Gentzen `andR` rule (`H → A ∨ D`, `H → B ∨ D` ⇒ `H → (A ∧ B) ∨ D`). -/
theorem dag_seq_andR_core {d s₁ s₂ : Nat} {H A B D : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (.or A D))) (h₂ : DAGDerives d s₂ (.imp H (.or B D)))
    (hd : max (max H.bDepth A.bDepth) (max B.bDepth D.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (H.bSize + A.bSize + B.bSize + D.bSize) + 20)
      (.imp H (.or (.and A B) D)) := by
  let s : BSchema := .imp (.imp (.atom 0) (.or (.atom 1) (.atom 3)))
    (.imp (.imp (.atom 0) (.or (.atom 2) (.atom 3)))
      (.imp (.atom 0) (.or (.and (.atom 1) (.atom 2)) (.atom 3))))
  have ⟨hbD, hbS⟩ := env_list4_bounds H A B D
  have hS : 1 ≤ H.bSize + A.bSize + B.bSize + D.bSize := by have := H.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide)
    [H, A, B, D] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (.imp H (.or A D)) (.imp (.imp H (.or B D))
    (.imp H (.or (.and A B) D)))) at ht
  refine ((ht.mp h₁).mp h₂).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Core Gentzen `orL` rule (`A ∧ H → D`, `B ∧ H → D` ⇒ `(A ∨ B) ∧ H → D`). -/
theorem dag_seq_orL_core {d s₁ s₂ : Nat} {H A B D : BForm}
    (h₁ : DAGDerives d s₁ (.imp (.and A H) D)) (h₂ : DAGDerives d s₂ (.imp (.and B H) D))
    (hd : max (max H.bDepth A.bDepth) (max B.bDepth D.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (H.bSize + A.bSize + B.bSize + D.bSize) + 20)
      (.imp (.and (.or A B) H) D) := by
  let s : BSchema := .imp (.imp (.and (.atom 1) (.atom 0)) (.atom 3))
    (.imp (.imp (.and (.atom 2) (.atom 0)) (.atom 3))
      (.imp (.and (.or (.atom 1) (.atom 2)) (.atom 0)) (.atom 3)))
  have ⟨hbD, hbS⟩ := env_list4_bounds H A B D
  have hS : 1 ≤ H.bSize + A.bSize + B.bSize + D.bSize := by have := H.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide)
    [H, A, B, D] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (.imp (.and A H) D) (.imp (.imp (.and B H) D)
    (.imp (.and (.or A B) H) D))) at ht
  refine ((ht.mp h₁).mp h₂).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Core Gentzen `orR1` rule (`H → A ∨ D` ⇒ `H → (A ∨ B) ∨ D`). -/
theorem dag_seq_orR1_core {d s₁ : Nat} {H A B D : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (.or A D)))
    (hd : max (max H.bDepth A.bDepth) (max B.bDepth D.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (H.bSize + A.bSize + B.bSize + D.bSize) + 20)
      (.imp H (.or (.or A B) D)) := by
  let s : BSchema := .imp (.imp (.atom 0) (.or (.atom 1) (.atom 3)))
    (.imp (.atom 0) (.or (.or (.atom 1) (.atom 2)) (.atom 3)))
  have ⟨hbD, hbS⟩ := env_list4_bounds H A B D
  have hS : 1 ≤ H.bSize + A.bSize + B.bSize + D.bSize := by have := H.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide)
    [H, A, B, D] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (.imp H (.or A D)) (.imp H (.or (.or A B) D))) at ht
  refine (ht.mp h₁).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Core Gentzen `orR2` rule (`H → B ∨ D` ⇒ `H → (A ∨ B) ∨ D`). -/
theorem dag_seq_orR2_core {d s₁ : Nat} {H A B D : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (.or B D)))
    (hd : max (max H.bDepth A.bDepth) (max B.bDepth D.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (H.bSize + A.bSize + B.bSize + D.bSize) + 20)
      (.imp H (.or (.or A B) D)) := by
  let s : BSchema := .imp (.imp (.atom 0) (.or (.atom 2) (.atom 3)))
    (.imp (.atom 0) (.or (.or (.atom 1) (.atom 2)) (.atom 3)))
  have ⟨hbD, hbS⟩ := env_list4_bounds H A B D
  have hS : 1 ≤ H.bSize + A.bSize + B.bSize + D.bSize := by have := H.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide)
    (by decide)
    [H, A, B, D] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (.imp H (.or B D)) (.imp H (.or (.or A B) D))) at ht
  refine (ht.mp h₁).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

private theorem dag_bBigAnd_proj_pow : ∀ (k d : Nat) (l : List BForm) (φ : BForm),
    l.length ≤ 2 ^ k → φ ∈ l → bMaxDepth l + k + 12 ≤ d →
    DAGDerives d (600 * (k + 1) * (bSumSize l + 1)) (.imp (bBigAnd l) φ)
  | 0, _, [], _, _, hmem, _ => by cases hmem
  | 0, d, [ψ], φ, _, hmem, hd => by
      have hEq : φ = ψ := List.mem_singleton.mp hmem
      subst hEq
      have hd1 : φ.bDepth ≤ bMaxDepth [φ] := bDepth_le_bMaxDepth_of_mem List.mem_cons_self
      rw [bBigAnd.eq_def]
      refine (dag_id (d := d) φ (by omega)).mono (Nat.le_refl d) ?_
      simp only [bSumSize, Nat.add_zero]; omega
  | 0, _, _ :: _ :: _, _, hlen, _, _ => by simp at hlen
  | k + 1, _, [], _, _, hmem, _ => by cases hmem
  | k + 1, d, [ψ], φ, _, hmem, hd => by
      have hEq : φ = ψ := List.mem_singleton.mp hmem
      subst hEq
      have hd1 : φ.bDepth ≤ bMaxDepth [φ] := bDepth_le_bMaxDepth_of_mem List.mem_cons_self
      rw [bBigAnd.eq_def]
      refine (dag_id (d := d) φ (by omega)).mono (Nat.le_refl d) ?_
      have hmul : 600 * (bSumSize [φ] + 1) ≤ 600 * (k + 1 + 1) * (bSumSize [φ] + 1) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 (Nat.le_mul_of_pos_left _ (by omega))
      simp only [bSumSize, Nat.add_zero] at hmul ⊢; omega
  | k + 1, d, a :: b :: rest, φ, hlen, hmem, hd => by
      let l := a :: b :: rest
      let l₁ := l.take (l.length / 2)
      let l₂ := l.drop (l.length / 2)
      have hd' : bMaxDepth l + (k + 1) + 12 ≤ d := hd
      have hlen1 : l₁.length ≤ 2 ^ k := by
        dsimp only [l₁]; rw [List.length_take]; rw [Nat.pow_succ] at hlen; dsimp only [l] at hlen ⊢; omega
      have hlen2 : l₂.length ≤ 2 ^ k := by
        dsimp only [l₂]; rw [List.length_drop]; rw [Nat.pow_succ] at hlen; dsimp only [l] at hlen ⊢; omega
      have hsum : bSumSize l = bSumSize l₁ + bSumSize l₂ := by
        rw [← bSumSize_append]; exact congrArg bSumSize (List.take_append_drop _ _).symm
      have hd1 : bMaxDepth l₁ ≤ bMaxDepth l :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_take hx)
      have hd2 : bMaxDepth l₂ ≤ bMaxDepth l :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_drop hx)
      have hD1 : (bBigAnd l₁).bDepth ≤ k + bMaxDepth l :=
        bDepth_bBigAnd_pow k l₁ (bMaxDepth l) hlen1 (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd1)
      have hD2 : (bBigAnd l₂).bDepth ≤ k + bMaxDepth l :=
        bDepth_bBigAnd_pow k l₂ (bMaxDepth l) hlen2 (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd2)
      have hS1 : (bBigAnd l₁).bSize ≤ 2 * bSumSize l₁ + 1 := bSize_bBigAnd_le l₁
      have hS2 : (bBigAnd l₂).bSize ≤ 2 * bSumSize l₂ + 1 := bSize_bBigAnd_le l₂
      have hφD : φ.bDepth ≤ bMaxDepth l := bDepth_le_bMaxDepth_of_mem hmem
      have hφS : φ.bSize ≤ bSumSize l := bSize_le_bSumSize_of_mem hmem
      have hsplit : φ ∈ l₁ ∨ φ ∈ l₂ :=
        List.mem_append.mp ((List.take_append_drop (l.length / 2) l).symm ▸ hmem)
      have heq_and : bBigAnd l = .and (bBigAnd l₁) (bBigAnd l₂) := by
        rw [bBigAnd.eq_def]
      rw [heq_and]
      rcases hsplit with h1 | h2
      · have ih := dag_bBigAnd_proj_pow k d l₁ φ hlen1 h1 (by omega)
        have hEL := DAGDerives.ax (.axAndEL (bBigAnd l₁) (bBigAnd l₂)) (d := d)
          (s := 2 * (bBigAnd l₁).bSize + (bBigAnd l₂).bSize + 2)
          (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
          (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
        have hres := dag_syl hEL ih (by simp only [BForm.bDepth]; omega)
        refine hres.mono (Nat.le_refl d) ?_
        have hm1 : 600 * (k + 1) * (bSumSize l₁ + 1) ≤ 600 * (k + 1) * (bSumSize l + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hexp : 600 * (k + 1 + 1) * (bSumSize l + 1) =
            600 * (k + 1) * (bSumSize l + 1) + 600 * (bSumSize l + 1) := by
          rw [Nat.mul_add 600 (k + 1) 1, Nat.mul_one, Nat.add_mul]
        change _ ≤ 600 * (k + 1 + 1) * (bSumSize l + 1)
        simp only [BForm.bSize]; omega
      · have ih := dag_bBigAnd_proj_pow k d l₂ φ hlen2 h2 (by omega)
        have hER := DAGDerives.ax (.axAndER (bBigAnd l₁) (bBigAnd l₂)) (d := d)
          (s := (bBigAnd l₁).bSize + 2 * (bBigAnd l₂).bSize + 2)
          (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
          (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
        have hres := dag_syl hER ih (by simp only [BForm.bDepth]; omega)
        refine hres.mono (Nat.le_refl d) ?_
        have hm2 : 600 * (k + 1) * (bSumSize l₂ + 1) ≤ 600 * (k + 1) * (bSumSize l + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hexp : 600 * (k + 1 + 1) * (bSumSize l + 1) =
            600 * (k + 1) * (bSumSize l + 1) + 600 * (bSumSize l + 1) := by
          rw [Nat.mul_add 600 (k + 1) 1, Nat.mul_one, Nat.add_mul]
        change _ ≤ 600 * (k + 1 + 1) * (bSumSize l + 1)
        simp only [BForm.bSize]; omega

/-- Balanced conjunction projection: for any `φ ∈ l`, `DAGFrege` derives `bBigAnd l → φ` in
logarithmic depth `bMaxDepth l + Nat.log2 l.length + 14` and `O(log |l| · sumSize l)` size. -/
theorem dag_bBigAnd_proj {d : Nat} (l : List BForm) (φ : BForm) (hmem : φ ∈ l)
    (hd : bMaxDepth l + Nat.log2 l.length + 14 ≤ d) :
    DAGDerives d (600 * (Nat.log2 l.length + 2) * (bSumSize l + 1)) (.imp (bBigAnd l) φ) := by
  have hne : l.length ≠ 0 := by cases l with | nil => cases hmem | cons _ _ => simp
  have hlt : l.length < 2 ^ (Nat.log2 l.length + 1) := (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
  exact dag_bBigAnd_proj_pow (Nat.log2 l.length + 1) d l φ (by omega) hmem (by omega)

private theorem bin_tree_count_eq {n₁ n₂ : Nat} (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂) :
    (2 * n₁ - 1) + (2 * n₂ - 1) + 1 = 2 * (n₁ + n₂) - 1 := by omega

private theorem bin_tree_sum_le {n₁ n₂ S₁ S₂ C : Nat} (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂) :
    C * n₁ * S₁ + C * n₂ * S₂ + C * (S₁ + S₂) ≤ C * (n₁ + n₂) * (S₁ + S₂) := by
  have hcross : C * (S₁ + S₂) ≤ C * n₁ * S₂ + C * n₂ * S₁ := by
    have ha := Nat.mul_le_mul_right S₂ (Nat.le_mul_of_pos_right C h1)
    have hb := Nat.mul_le_mul_right S₁ (Nat.le_mul_of_pos_right C h2)
    rw [Nat.mul_add]; omega
  have hexp : C * (n₁ + n₂) * (S₁ + S₂) =
      C * n₁ * S₁ + C * n₁ * S₂ + (C * n₂ * S₁ + C * n₂ * S₂) := by
    simp only [Nat.mul_add, Nat.add_mul]; omega
  omega

private theorem bDepth_balOr_pow_le : ∀ (k D : Nat) (l : List BForm),
    l.length ≤ 2 ^ k → (∀ φ ∈ l, φ.bDepth ≤ D) → (balOr l).bDepth ≤ k + D
  | 0, D, [], _, _ => by simp [balOr, BForm.bDepth]
  | 0, D, [φ], _, hD => by
      rw [balOr.eq_def]; simpa using hD φ List.mem_cons_self
  | 0, _, _ :: _ :: _, hlen, _ => by simp at hlen
  | k + 1, D, [], _, _ => by simp [balOr, BForm.bDepth]
  | k + 1, D, [φ], _, hD => by
      rw [balOr.eq_def]; dsimp only; have := hD φ List.mem_cons_self; omega
  | k + 1, D, a :: b :: rest, hlen, hD => by
      let l := a :: b :: rest
      have hl1 : (l.take (l.length / 2)).length ≤ 2 ^ k := by
        rw [List.length_take]; rw [Nat.pow_succ] at hlen; dsimp only [l] at hlen ⊢; omega
      have hl2 : (l.drop (l.length / 2)).length ≤ 2 ^ k := by
        rw [List.length_drop]; rw [Nat.pow_succ] at hlen; dsimp only [l] at hlen ⊢; omega
      have ih1 := bDepth_balOr_pow_le k D (l.take (l.length / 2)) hl1
        (fun φ hφ => hD φ (List.mem_of_mem_take hφ))
      have ih2 := bDepth_balOr_pow_le k D (l.drop (l.length / 2)) hl2
        (fun φ hφ => hD φ (List.mem_of_mem_drop hφ))
      dsimp only [l] at ih1 ih2
      rw [balOr.eq_def]; dsimp only; simp only [BForm.bDepth]; omega

private theorem dag_bBigAnd_intro_pow : ∀ (k d s₀ : Nat) (H : BForm) (l : List BForm),
    1 ≤ l.length → l.length ≤ 2 ^ k →
    (∀ i < l.length, DAGDerives d s₀ (.imp H (l.getD i .top))) →
    max H.bDepth (bMaxDepth l + k) + 16 ≤ d →
    DAGDerives d (l.length * s₀ + (2 * l.length - 1) * (1000 * H.bSize + 2000) +
        1000 * l.length * bSumSize l) (.imp H (bBigAnd l))
  | 0, _, _, _, [], hpos, _, _, _ => by simp at hpos
  | 0, d, s₀, H, [φ], _, _, hall, _ => by
      have h0 := hall 0 (by simp)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at h0
      rw [bBigAnd.eq_def]
      exact h0.mono (Nat.le_refl d) (by simp only [List.length_singleton]; omega)
  | 0, _, _, _, _ :: _ :: _, _, hlen, _, _ => by simp at hlen
  | k + 1, _, _, _, [], hpos, _, _, _ => by simp at hpos
  | k + 1, d, s₀, H, [φ], _, _, hall, _ => by
      have h0 := hall 0 (by simp)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at h0
      rw [bBigAnd.eq_def]
      exact h0.mono (Nat.le_refl d) (by simp only [List.length_singleton]; omega)
  | k + 1, d, s₀, H, a :: b :: rest, _, hlen, hall, hd => by
      let l := a :: b :: rest
      let half := l.length / 2
      let l₁ := l.take half
      let l₂ := l.drop half
      have hlen' : l.length ≤ 2 ^ (k + 1) := hlen
      have hd' : max H.bDepth (bMaxDepth l + (k + 1)) + 16 ≤ d := hd
      have hn1 : l₁.length = half := List.length_take_of_le (by dsimp only [half]; omega)
      have hn2 : l₂.length = l.length - half := List.length_drop
      have hpos1 : 1 ≤ l₁.length := by rw [hn1]; dsimp only [half, l]; simp; omega
      have hpos2 : 1 ≤ l₂.length := by rw [hn2]; dsimp only [half, l]; simp; omega
      have hn_sum : l₁.length + l₂.length = l.length := by omega
      have hlen1 : l₁.length ≤ 2 ^ k := by rw [Nat.pow_succ] at hlen'; omega
      have hlen2 : l₂.length ≤ 2 ^ k := by rw [Nat.pow_succ] at hlen'; omega
      have hsum : bSumSize l = bSumSize l₁ + bSumSize l₂ := by
        rw [← bSumSize_append]; exact congrArg bSumSize (List.take_append_drop _ _).symm
      have hd1 : bMaxDepth l₁ ≤ bMaxDepth l :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_take hx)
      have hd2 : bMaxDepth l₂ ≤ bMaxDepth l :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_drop hx)
      have hall1 : ∀ i < l₁.length, DAGDerives d s₀ (.imp H (l₁.getD i .top)) := fun i hi => by
        have hlt : i < l.length := by omega
        have heq : l₁.getD i .top = l.getD i .top := by
          dsimp only [l₁]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt (by omega)]
        rw [heq]; exact hall i hlt
      have hall2 : ∀ i < l₂.length, DAGDerives d s₀ (.imp H (l₂.getD i .top)) := fun i hi => by
        have hlt : half + i < l.length := by omega
        have heq : l₂.getD i .top = l.getD (half + i) .top := by
          dsimp only [l₂]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [heq]; exact hall (half + i) hlt
      have ih1 := dag_bBigAnd_intro_pow k d s₀ H l₁ hpos1 hlen1 hall1 (by omega)
      have ih2 := dag_bBigAnd_intro_pow k d s₀ H l₂ hpos2 hlen2 hall2 (by omega)
      have hD1 : (bBigAnd l₁).bDepth ≤ k + bMaxDepth l :=
        bDepth_bBigAnd_pow k l₁ (bMaxDepth l) hlen1
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd1)
      have hD2 : (bBigAnd l₂).bDepth ≤ k + bMaxDepth l :=
        bDepth_bBigAnd_pow k l₂ (bMaxDepth l) hlen2
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd2)
      have hS1 : (bBigAnd l₁).bSize ≤ 2 * bSumSize l₁ + 1 := bSize_bBigAnd_le l₁
      have hS2 : (bBigAnd l₂).bSize ≤ 2 * bSumSize l₂ + 1 := bSize_bBigAnd_le l₂
      have heq_and : bBigAnd l = .and (bBigAnd l₁) (bBigAnd l₂) := by rw [bBigAnd.eq_def]
      rw [heq_and]
      refine (dag_andI_under ih1 ih2 (by omega)).mono (Nat.le_refl d) ?_
      have hmul_s0 : l₁.length * s₀ + l₂.length * s₀ = l.length * s₀ := by
        rw [← Nat.add_mul, hn_sum]
      have hmul_H : (2 * l₁.length - 1) * (1000 * H.bSize + 2000) +
          (2 * l₂.length - 1) * (1000 * H.bSize + 2000) + (1000 * H.bSize + 2000) =
          (2 * l.length - 1) * (1000 * H.bSize + 2000) := by
        rw [← Nat.add_mul, ← Nat.add_one_mul, bin_tree_count_eq hpos1 hpos2, hn_sum]
      have hmul_S : 1000 * l₁.length * bSumSize l₁ + 1000 * l₂.length * bSumSize l₂ +
          1000 * (bSumSize l₁ + bSumSize l₂) ≤ 1000 * l.length * bSumSize l := by
        rw [← hn_sum, hsum]; exact bin_tree_sum_le hpos1 hpos2
      change _ ≤ l.length * s₀ + (2 * l.length - 1) * (1000 * H.bSize + 2000) +
        1000 * l.length * bSumSize l
      omega

/-- Balanced conjunction introduction under context `H`: given `H → l[i]` for every `i < l.length`,
derives `H → bBigAnd l` in logarithmic depth `max H.bDepth (bMaxDepth l + Nat.log2 l.length + 1) + 16`
and additive polynomial size. -/
theorem dag_bBigAnd_intro {d s₀ : Nat} (H : BForm) (l : List BForm)
    (hall : ∀ i < l.length, DAGDerives d s₀ (.imp H (l.getD i .top)))
    (hd : max H.bDepth (bMaxDepth l + Nat.log2 l.length + 1) + 16 ≤ d) :
    DAGDerives d (l.length * s₀ + (2 * l.length + 1) * (1000 * H.bSize + 2000) +
        1000 * l.length * bSumSize l) (.imp H (bBigAnd l)) := by
  cases l with
  | nil =>
      rw [bBigAnd.eq_def]
      have hax := DAGDerives.ax .axTop (d := d) (s := 1) (Nat.zero_le d) (Nat.le_refl 1)
      refine (dag_weaken H hax (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)).mono
        (Nat.le_refl d) ?_
      simp only [FregeAxiom.formula, BForm.bSize, List.length_nil, bSumSize]; omega
  | cons a rest =>
      let l := a :: rest
      have hne : l.length ≠ 0 := by simp [l]
      have hlt : l.length < 2 ^ (Nat.log2 l.length + 1) := (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
      have h1 := dag_bBigAnd_intro_pow (Nat.log2 l.length + 1) d s₀ H l (by simp [l]) (by omega)
        hall (by omega)
      change DAGDerives d _ (.imp H (bBigAnd l))
      refine h1.mono (Nat.le_refl d) ?_
      have hm := Nat.mul_le_mul_right (1000 * H.bSize + 2000) (show 2 * l.length - 1 ≤ 2 * l.length + 1 by omega)
      change _ ≤ l.length * s₀ + (2 * l.length + 1) * (1000 * H.bSize + 2000) +
        1000 * l.length * bSumSize l
      omega

private theorem dag_balOr_intro_pow : ∀ (k d : Nat) (l : List BForm) (φ : BForm),
    l.length ≤ 2 ^ k → φ ∈ l → bMaxDepth l + k + 12 ≤ d →
    DAGDerives d (600 * (k + 1) * (bSumSize l + 1)) (.imp φ (balOr l))
  | 0, _, [], _, _, hmem, _ => by cases hmem
  | 0, d, [ψ], φ, _, hmem, hd => by
      have hEq : φ = ψ := List.mem_singleton.mp hmem
      subst hEq
      have hd1 : φ.bDepth ≤ bMaxDepth [φ] := bDepth_le_bMaxDepth_of_mem List.mem_cons_self
      rw [balOr.eq_def]
      refine (dag_id (d := d) φ (by omega)).mono (Nat.le_refl d) ?_
      simp only [bSumSize, Nat.add_zero]; omega
  | 0, _, _ :: _ :: _, _, hlen, _, _ => by simp at hlen
  | k + 1, _, [], _, _, hmem, _ => by cases hmem
  | k + 1, d, [ψ], φ, _, hmem, hd => by
      have hEq : φ = ψ := List.mem_singleton.mp hmem
      subst hEq
      have hd1 : φ.bDepth ≤ bMaxDepth [φ] := bDepth_le_bMaxDepth_of_mem List.mem_cons_self
      rw [balOr.eq_def]
      refine (dag_id (d := d) φ (by omega)).mono (Nat.le_refl d) ?_
      have hmul : 600 * (bSumSize [φ] + 1) ≤ 600 * (k + 1 + 1) * (bSumSize [φ] + 1) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 (Nat.le_mul_of_pos_left _ (by omega))
      simp only [bSumSize, Nat.add_zero] at hmul ⊢; omega
  | k + 1, d, a :: b :: rest, φ, hlen, hmem, hd => by
      let l := a :: b :: rest
      let l₁ := l.take (l.length / 2)
      let l₂ := l.drop (l.length / 2)
      have hd' : bMaxDepth l + (k + 1) + 12 ≤ d := hd
      have hlen1 : l₁.length ≤ 2 ^ k := by
        dsimp only [l₁]; rw [List.length_take]; rw [Nat.pow_succ] at hlen; dsimp only [l] at hlen ⊢; omega
      have hlen2 : l₂.length ≤ 2 ^ k := by
        dsimp only [l₂]; rw [List.length_drop]; rw [Nat.pow_succ] at hlen; dsimp only [l] at hlen ⊢; omega
      have hsum : bSumSize l = bSumSize l₁ + bSumSize l₂ := by
        rw [← bSumSize_append]; exact congrArg bSumSize (List.take_append_drop _ _).symm
      have hd1 : bMaxDepth l₁ ≤ bMaxDepth l :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_take hx)
      have hd2 : bMaxDepth l₂ ≤ bMaxDepth l :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_drop hx)
      have hD1 : (balOr l₁).bDepth ≤ k + bMaxDepth l :=
        bDepth_balOr_pow_le k (bMaxDepth l) l₁ hlen1
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd1)
      have hD2 : (balOr l₂).bDepth ≤ k + bMaxDepth l :=
        bDepth_balOr_pow_le k (bMaxDepth l) l₂ hlen2
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd2)
      have hS1 : (balOr l₁).bSize ≤ 2 * bSumSize l₁ + 1 := bSize_balOr_le l₁
      have hS2 : (balOr l₂).bSize ≤ 2 * bSumSize l₂ + 1 := bSize_balOr_le l₂
      have hφD : φ.bDepth ≤ bMaxDepth l := bDepth_le_bMaxDepth_of_mem hmem
      have hφS : φ.bSize ≤ bSumSize l := bSize_le_bSumSize_of_mem hmem
      have hsplit : φ ∈ l₁ ∨ φ ∈ l₂ :=
        List.mem_append.mp ((List.take_append_drop (l.length / 2) l).symm ▸ hmem)
      have heq_or : balOr l = .or (balOr l₁) (balOr l₂) := by rw [balOr.eq_def]
      rw [heq_or]
      rcases hsplit with h1 | h2
      · have ih := dag_balOr_intro_pow k d l₁ φ hlen1 h1 (by omega)
        have hIL := DAGDerives.ax (.axOrIL (balOr l₁) (balOr l₂)) (d := d)
          (s := 2 * (balOr l₁).bSize + (balOr l₂).bSize + 2)
          (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
          (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
        have hres := dag_syl ih hIL (by simp only [BForm.bDepth]; omega)
        refine hres.mono (Nat.le_refl d) ?_
        have hm1 : 600 * (k + 1) * (bSumSize l₁ + 1) ≤ 600 * (k + 1) * (bSumSize l + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hexp : 600 * (k + 1 + 1) * (bSumSize l + 1) =
            600 * (k + 1) * (bSumSize l + 1) + 600 * (bSumSize l + 1) := by
          rw [Nat.mul_add 600 (k + 1) 1, Nat.mul_one, Nat.add_mul]
        change _ ≤ 600 * (k + 1 + 1) * (bSumSize l + 1)
        simp only [BForm.bSize]; omega
      · have ih := dag_balOr_intro_pow k d l₂ φ hlen2 h2 (by omega)
        have hIR := DAGDerives.ax (.axOrIR (balOr l₁) (balOr l₂)) (d := d)
          (s := (balOr l₁).bSize + 2 * (balOr l₂).bSize + 2)
          (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
          (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
        have hres := dag_syl ih hIR (by simp only [BForm.bDepth]; omega)
        refine hres.mono (Nat.le_refl d) ?_
        have hm2 : 600 * (k + 1) * (bSumSize l₂ + 1) ≤ 600 * (k + 1) * (bSumSize l + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hexp : 600 * (k + 1 + 1) * (bSumSize l + 1) =
            600 * (k + 1) * (bSumSize l + 1) + 600 * (bSumSize l + 1) := by
          rw [Nat.mul_add 600 (k + 1) 1, Nat.mul_one, Nat.add_mul]
        change _ ≤ 600 * (k + 1 + 1) * (bSumSize l + 1)
        simp only [BForm.bSize]; omega

/-- Balanced disjunction introduction: for any `φ ∈ l`, `DAGFrege` derives `φ → balOr l` in
logarithmic depth `bMaxDepth l + Nat.log2 l.length + 14` and `O(log |l| · sumSize l)` size. -/
theorem dag_balOr_intro {d : Nat} (l : List BForm) (φ : BForm) (hmem : φ ∈ l)
    (hd : bMaxDepth l + Nat.log2 l.length + 14 ≤ d) :
    DAGDerives d (600 * (Nat.log2 l.length + 2) * (bSumSize l + 1)) (.imp φ (balOr l)) := by
  have hne : l.length ≠ 0 := by cases l with | nil => cases hmem | cons _ _ => simp
  have hlt : l.length < 2 ^ (Nat.log2 l.length + 1) := (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
  exact dag_balOr_intro_pow (Nat.log2 l.length + 1) d l φ (by omega) hmem (by omega)

private theorem dag_balOr_elim_pow : ∀ (k d s₀ : Nat) (l : List BForm) (Q : BForm),
    1 ≤ l.length → l.length ≤ 2 ^ k →
    (∀ i < l.length, DAGDerives d s₀ (.imp (l.getD i .bot) Q)) →
    max Q.bDepth (bMaxDepth l + k + 1) + 8 ≤ d →
    DAGDerives d (l.length * s₀ + (2 * l.length - 1) * (100 * Q.bSize + 100) +
        100 * l.length * bSumSize l) (.imp (balOr l) Q)
  | 0, _, _, [], _, hpos, _, _, _ => by simp at hpos
  | 0, d, s₀, [φ], Q, _, _, hall, _ => by
      have h0 := hall 0 (by simp)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at h0
      rw [balOr.eq_def]
      exact h0.mono (Nat.le_refl d) (by simp only [List.length_singleton]; omega)
  | 0, _, _, _ :: _ :: _, _, _, hlen, _, _ => by simp at hlen
  | k + 1, _, _, [], _, hpos, _, _, _ => by simp at hpos
  | k + 1, d, s₀, [φ], Q, _, _, hall, _ => by
      have h0 := hall 0 (by simp)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at h0
      rw [balOr.eq_def]
      exact h0.mono (Nat.le_refl d) (by simp only [List.length_singleton]; omega)
  | k + 1, d, s₀, a :: b :: rest, Q, _, hlen, hall, hd => by
      let l := a :: b :: rest
      let half := l.length / 2
      let l₁ := l.take half
      let l₂ := l.drop half
      have hlen' : l.length ≤ 2 ^ (k + 1) := hlen
      have hd' : max Q.bDepth (bMaxDepth l + (k + 1) + 1) + 8 ≤ d := hd
      have hn1 : l₁.length = half := List.length_take_of_le (by dsimp only [half]; omega)
      have hn2 : l₂.length = l.length - half := List.length_drop
      have hpos1 : 1 ≤ l₁.length := by rw [hn1]; dsimp only [half, l]; simp; omega
      have hpos2 : 1 ≤ l₂.length := by rw [hn2]; dsimp only [half, l]; simp; omega
      have hn_sum : l₁.length + l₂.length = l.length := by omega
      have hlen1 : l₁.length ≤ 2 ^ k := by rw [Nat.pow_succ] at hlen'; omega
      have hlen2 : l₂.length ≤ 2 ^ k := by rw [Nat.pow_succ] at hlen'; omega
      have hsum : bSumSize l = bSumSize l₁ + bSumSize l₂ := by
        rw [← bSumSize_append]; exact congrArg bSumSize (List.take_append_drop _ _).symm
      have hd1 : bMaxDepth l₁ ≤ bMaxDepth l :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_take hx)
      have hd2 : bMaxDepth l₂ ≤ bMaxDepth l :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_drop hx)
      have hall1 : ∀ i < l₁.length, DAGDerives d s₀ (.imp (l₁.getD i .bot) Q) := fun i hi => by
        have hlt : i < l.length := by omega
        have heq : l₁.getD i .bot = l.getD i .bot := by
          dsimp only [l₁]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt (by omega)]
        rw [heq]; exact hall i hlt
      have hall2 : ∀ i < l₂.length, DAGDerives d s₀ (.imp (l₂.getD i .bot) Q) := fun i hi => by
        have hlt : half + i < l.length := by omega
        have heq : l₂.getD i .bot = l.getD (half + i) .bot := by
          dsimp only [l₂]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [heq]; exact hall (half + i) hlt
      have ih1 := dag_balOr_elim_pow k d s₀ l₁ Q hpos1 hlen1 hall1 (by omega)
      have ih2 := dag_balOr_elim_pow k d s₀ l₂ Q hpos2 hlen2 hall2 (by omega)
      have hD1 : (balOr l₁).bDepth ≤ k + bMaxDepth l :=
        bDepth_balOr_pow_le k (bMaxDepth l) l₁ hlen1
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd1)
      have hD2 : (balOr l₂).bDepth ≤ k + bMaxDepth l :=
        bDepth_balOr_pow_le k (bMaxDepth l) l₂ hlen2
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd2)
      have hS1 : (balOr l₁).bSize ≤ 2 * bSumSize l₁ + 1 := bSize_balOr_le l₁
      have hS2 : (balOr l₂).bSize ≤ 2 * bSumSize l₂ + 1 := bSize_balOr_le l₂
      have heq_or : balOr l = .or (balOr l₁) (balOr l₂) := by rw [balOr.eq_def]
      rw [heq_or]
      refine (dag_orE ih1 ih2 (by omega)).mono (Nat.le_refl d) ?_
      have hmul_s0 : l₁.length * s₀ + l₂.length * s₀ = l.length * s₀ := by
        rw [← Nat.add_mul, hn_sum]
      have hmul_Q : (2 * l₁.length - 1) * (100 * Q.bSize + 100) +
          (2 * l₂.length - 1) * (100 * Q.bSize + 100) + (100 * Q.bSize + 100) =
          (2 * l.length - 1) * (100 * Q.bSize + 100) := by
        rw [← Nat.add_mul, ← Nat.add_one_mul, bin_tree_count_eq hpos1 hpos2, hn_sum]
      have hmul_S : 100 * l₁.length * bSumSize l₁ + 100 * l₂.length * bSumSize l₂ +
          100 * (bSumSize l₁ + bSumSize l₂) ≤ 100 * l.length * bSumSize l := by
        rw [← hn_sum, hsum]; exact bin_tree_sum_le hpos1 hpos2
      change _ ≤ l.length * s₀ + (2 * l.length - 1) * (100 * Q.bSize + 100) +
        100 * l.length * bSumSize l
      omega

/-- Balanced disjunction elimination: given `l[i] → Q` for every `i < l.length`, derives
`balOr l → Q` in logarithmic depth and additive polynomial size. -/
theorem dag_balOr_elim {d s₀ : Nat} (l : List BForm) (Q : BForm)
    (hall : ∀ i < l.length, DAGDerives d s₀ (.imp (l.getD i .bot) Q))
    (hd : max Q.bDepth (bMaxDepth l + Nat.log2 l.length + 2) + 8 ≤ d) :
    DAGDerives d (l.length * s₀ + (2 * l.length + 1) * (100 * Q.bSize + 100) +
        100 * l.length * bSumSize l) (.imp (balOr l) Q) := by
  cases l with
  | nil =>
      rw [balOr.eq_def]
      exact DAGDerives.ax (.axBotE Q) (d := d) (s := Q.bSize + 2)
        (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
        (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
        |>.mono (Nat.le_refl d) (by simp only [List.length_nil, bSumSize]; omega)
  | cons a rest =>
      let l := a :: rest
      have hne : l.length ≠ 0 := by simp [l]
      have hlt : l.length < 2 ^ (Nat.log2 l.length + 1) := (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
      have h1 := dag_balOr_elim_pow (Nat.log2 l.length + 1) d s₀ l Q (by simp [l]) (by omega)
        hall (by omega)
      change DAGDerives d _ (.imp (balOr l) Q)
      refine h1.mono (Nat.le_refl d) ?_
      have hm := Nat.mul_le_mul_right (100 * Q.bSize + 100)
        (show 2 * l.length - 1 ≤ 2 * l.length + 1 by omega)
      change _ ≤ l.length * s₀ + (2 * l.length + 1) * (100 * Q.bSize + 100) +
        100 * l.length * bSumSize l
      omega

private theorem dag_cong_bBigAnd_pow : ∀ (k d s₀ : Nat) (l₁ l₂ : List BForm),
    1 ≤ l₁.length → l₁.length = l₂.length → l₁.length ≤ 2 ^ k →
    (∀ i < l₁.length, DAGDerives d s₀ ((l₁.getD i .top).iff (l₂.getD i .top))) →
    max (bMaxDepth l₁) (bMaxDepth l₂) + k + 64 ≤ d →
    DAGDerives d (l₁.length * s₀ +
        (2 * l₁.length - 1) * (4 * (cDAGRule + 20) + 100) +
        4 * (cDAGRule + 20) * l₁.length * (bSumSize l₁ + bSumSize l₂))
      ((bBigAnd l₁).iff (bBigAnd l₂))
  | 0, _, _, [], _, hpos, _, _, _, _ => by simp at hpos
  | 0, d, s₀, [a], l₂, _, hlenEq, _, hall, _ => by
      cases l₂ with
      | nil => simp at hlenEq
      | cons b rest =>
          cases rest with
          | cons _ _ => simp at hlenEq
          | nil =>
              have h0 := hall 0 (by simp)
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at h0
              rw [bBigAnd.eq_def, bBigAnd.eq_def]
              exact h0.mono (Nat.le_refl d) (by simp only [List.length_singleton]; omega)
  | 0, _, _, _ :: _ :: _, _, _, _, hlen, _, _ => by simp at hlen
  | k + 1, _, _, [], _, hpos, _, _, _, _ => by simp at hpos
  | k + 1, d, s₀, [a], l₂, _, hlenEq, _, hall, _ => by
      cases l₂ with
      | nil => simp at hlenEq
      | cons b rest =>
          cases rest with
          | cons _ _ => simp at hlenEq
          | nil =>
              have h0 := hall 0 (by simp)
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at h0
              rw [bBigAnd.eq_def, bBigAnd.eq_def]
              exact h0.mono (Nat.le_refl d) (by simp only [List.length_singleton]; omega)
  | k + 1, d, s₀, a :: b :: rest, l₂, _, hlenEq, hlen, hall, hd => by
      let l₁ := a :: b :: rest
      have hlen' : l₁.length ≤ 2 ^ (k + 1) := hlen
      have hd' : max (bMaxDepth l₁) (bMaxDepth l₂) + (k + 1) + 64 ≤ d := hd
      have hl₂_eq : l₂.length = l₁.length := hlenEq.symm
      let half := l₁.length / 2
      let a₁ := l₁.take half; let a₂ := l₁.drop half
      let b₁ := l₂.take half; let b₂ := l₂.drop half
      have ha1_len : a₁.length = half := List.length_take_of_le (by dsimp only [half]; omega)
      have ha2_len : a₂.length = l₁.length - half := List.length_drop
      have hb1_len : b₁.length = half := List.length_take_of_le (by dsimp only [half]; omega)
      have hb2_len : b₂.length = l₁.length - half := by rw [List.length_drop, hl₂_eq]
      have hpos1 : 1 ≤ a₁.length := by rw [ha1_len]; dsimp only [half, l₁]; simp; omega
      have hpos2 : 1 ≤ a₂.length := by rw [ha2_len]; dsimp only [half, l₁]; simp; omega
      have hn_sum : a₁.length + a₂.length = l₁.length := by omega
      have hlen1 : a₁.length ≤ 2 ^ k := by rw [Nat.pow_succ] at hlen'; omega
      have hlen2 : a₂.length ≤ 2 ^ k := by rw [Nat.pow_succ] at hlen'; omega
      have hsum1 : bSumSize l₁ = bSumSize a₁ + bSumSize a₂ := by
        rw [← bSumSize_append]; exact congrArg bSumSize (List.take_append_drop _ _).symm
      have hsum2 : bSumSize l₂ = bSumSize b₁ + bSumSize b₂ := by
        rw [← bSumSize_append]; exact congrArg bSumSize (List.take_append_drop _ _).symm
      have hd_a1 : bMaxDepth a₁ ≤ bMaxDepth l₁ :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_take hx)
      have hd_a2 : bMaxDepth a₂ ≤ bMaxDepth l₁ :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_drop hx)
      have hd_b1 : bMaxDepth b₁ ≤ bMaxDepth l₂ :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_take hx)
      have hd_b2 : bMaxDepth b₂ ≤ bMaxDepth l₂ :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_drop hx)
      have hall1 : ∀ i < a₁.length, DAGDerives d s₀ ((a₁.getD i .top).iff (b₁.getD i .top)) :=
        fun i hi => by
          have he1 : a₁.getD i .top = l₁.getD i .top := by
            dsimp only [a₁]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt (by omega)]
          have he2 : b₁.getD i .top = l₂.getD i .top := by
            dsimp only [b₁]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt (by omega)]
          rw [he1, he2]; exact hall i (by omega)
      have hall2 : ∀ i < a₂.length, DAGDerives d s₀ ((a₂.getD i .top).iff (b₂.getD i .top)) :=
        fun i hi => by
          have he1 : a₂.getD i .top = l₁.getD (half + i) .top := by
            dsimp only [a₂]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
          have he2 : b₂.getD i .top = l₂.getD (half + i) .top := by
            dsimp only [b₂]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
          rw [he1, he2]; exact hall (half + i) (by omega)
      have ih1 := dag_cong_bBigAnd_pow k d s₀ a₁ b₁ hpos1 (by omega) hlen1 hall1 (by omega)
      have ih2 := dag_cong_bBigAnd_pow k d s₀ a₂ b₂ hpos2 (by omega) hlen2 hall2 (by omega)
      have hDa1 : (bBigAnd a₁).bDepth ≤ k + bMaxDepth l₁ :=
        bDepth_bBigAnd_pow k a₁ (bMaxDepth l₁) hlen1
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd_a1)
      have hDa2 : (bBigAnd a₂).bDepth ≤ k + bMaxDepth l₁ :=
        bDepth_bBigAnd_pow k a₂ (bMaxDepth l₁) hlen2
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd_a2)
      have hDb1 : (bBigAnd b₁).bDepth ≤ k + bMaxDepth l₂ :=
        bDepth_bBigAnd_pow k b₁ (bMaxDepth l₂) (by omega)
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd_b1)
      have hDb2 : (bBigAnd b₂).bDepth ≤ k + bMaxDepth l₂ :=
        bDepth_bBigAnd_pow k b₂ (bMaxDepth l₂) (by omega)
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd_b2)
      have hSa1 : (bBigAnd a₁).bSize ≤ 2 * bSumSize a₁ + 1 := bSize_bBigAnd_le a₁
      have hSa2 : (bBigAnd a₂).bSize ≤ 2 * bSumSize a₂ + 1 := bSize_bBigAnd_le a₂
      have hSb1 : (bBigAnd b₁).bSize ≤ 2 * bSumSize b₁ + 1 := bSize_bBigAnd_le b₁
      have hSb2 : (bBigAnd b₂).bSize ≤ 2 * bSumSize b₂ + 1 := bSize_bBigAnd_le b₂
      have heq1 : bBigAnd l₁ = .and (bBigAnd a₁) (bBigAnd a₂) := by rw [bBigAnd.eq_def]
      have heq2 : bBigAnd l₂ = .and (bBigAnd b₁) (bBigAnd b₂) := by
        cases l₂ with
        | nil => simp [l₁] at hl₂_eq
        | cons x xs =>
            cases xs with
            | nil => simp [l₁] at hl₂_eq
            | cons y ys =>
                rw [bBigAnd.eq_def]
                change BForm.and (bBigAnd ((x :: y :: ys).take ((x :: y :: ys).length / 2)))
                  (bBigAnd ((x :: y :: ys).drop ((x :: y :: ys).length / 2))) = _
                rw [hl₂_eq]
      rw [heq1, heq2]
      refine (dag_cong_and ih1 ih2 (by omega)).mono (Nat.le_refl d) ?_
      have hmul_s0 : a₁.length * s₀ + a₂.length * s₀ = l₁.length * s₀ := by
        rw [← Nat.add_mul, hn_sum]
      have hmul_c : (2 * a₁.length - 1) * (4 * (cDAGRule + 20) + 100) +
          (2 * a₂.length - 1) * (4 * (cDAGRule + 20) + 100) + (4 * (cDAGRule + 20) + 100) =
          (2 * l₁.length - 1) * (4 * (cDAGRule + 20) + 100) := by
        rw [← Nat.add_mul, ← Nat.add_one_mul, bin_tree_count_eq hpos1 hpos2, hn_sum]
      have hsum_pair : bSumSize l₁ + bSumSize l₂ =
          (bSumSize a₁ + bSumSize b₁) + (bSumSize a₂ + bSumSize b₂) := by omega
      have hmul_S : 4 * (cDAGRule + 20) * a₁.length * (bSumSize a₁ + bSumSize b₁) +
          4 * (cDAGRule + 20) * a₂.length * (bSumSize a₂ + bSumSize b₂) +
          4 * (cDAGRule + 20) * ((bSumSize a₁ + bSumSize b₁) + (bSumSize a₂ + bSumSize b₂)) ≤
          4 * (cDAGRule + 20) * l₁.length * (bSumSize l₁ + bSumSize l₂) := by
        rw [← hn_sum, hsum_pair]; exact bin_tree_sum_le hpos1 hpos2
      have hmid : (cDAGRule + 20) * ((bBigAnd a₁).bSize + (bBigAnd b₁).bSize +
            (bBigAnd a₂).bSize + (bBigAnd b₂).bSize) + 20 ≤
          4 * (cDAGRule + 20) * ((bSumSize a₁ + bSumSize b₁) + (bSumSize a₂ + bSumSize b₂)) +
            (4 * (cDAGRule + 20) + 100) := by
        have h1 : (bBigAnd a₁).bSize + (bBigAnd b₁).bSize +
            (bBigAnd a₂).bSize + (bBigAnd b₂).bSize ≤
            4 * ((bSumSize a₁ + bSumSize b₁) + (bSumSize a₂ + bSumSize b₂)) + 4 := by omega
        have h2 : (cDAGRule + 20) * ((bBigAnd a₁).bSize + (bBigAnd b₁).bSize +
              (bBigAnd a₂).bSize + (bBigAnd b₂).bSize) ≤
            4 * (cDAGRule + 20) * ((bSumSize a₁ + bSumSize b₁) + (bSumSize a₂ + bSumSize b₂)) +
              4 * (cDAGRule + 20) := by
          calc (cDAGRule + 20) * ((bBigAnd a₁).bSize + (bBigAnd b₁).bSize +
                  (bBigAnd a₂).bSize + (bBigAnd b₂).bSize)
              ≤ (cDAGRule + 20) * (4 * ((bSumSize a₁ + bSumSize b₁) + (bSumSize a₂ + bSumSize b₂)) + 4) :=
                Nat.mul_le_mul_left _ h1
            _ = (cDAGRule + 20) * (4 * ((bSumSize a₁ + bSumSize b₁) + (bSumSize a₂ + bSumSize b₂))) +
                  (cDAGRule + 20) * 4 := Nat.mul_add _ _ _
            _ = 4 * (cDAGRule + 20) * ((bSumSize a₁ + bSumSize b₁) + (bSumSize a₂ + bSumSize b₂)) +
                  4 * (cDAGRule + 20) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (cDAGRule + 20) 4]
        omega
      change _ ≤ l₁.length * s₀ + (2 * l₁.length - 1) * (4 * (cDAGRule + 20) + 100) +
        4 * (cDAGRule + 20) * l₁.length * (bSumSize l₁ + bSumSize l₂)
      omega

/-- Balanced conjunction congruence: pointwise `l₁[i] ↔ l₂[i]` lifts to `bBigAnd l₁ ↔ bBigAnd l₂`
in logarithmic depth and additive polynomial size. -/
theorem dag_cong_bBigAnd {d s₀ : Nat} {l₁ l₂ : List BForm}
    (hlen : l₁.length = l₂.length)
    (hall : ∀ i < l₁.length, DAGDerives d s₀ ((l₁.getD i .top).iff (l₂.getD i .top)))
    (hd : max (bMaxDepth l₁) (bMaxDepth l₂) + Nat.log2 l₁.length + 65 ≤ d) :
    DAGDerives d (l₁.length * s₀ +
        (2 * l₁.length + 1) * (4 * (cDAGRule + 20) + 100) +
        4 * (cDAGRule + 20) * l₁.length * (bSumSize l₁ + bSumSize l₂))
      ((bBigAnd l₁).iff (bBigAnd l₂)) := by
  cases l₁ with
  | nil =>
      cases l₂ with
      | nil =>
          simp only [bBigAnd]
          refine (dag_iff_refl (d := d) .top (by simp only [BForm.bDepth]; omega)).mono
            (Nat.le_refl d) ?_
          have hc := cDAGRule_ge_2000; simp only [BForm.bSize, List.length_nil, bSumSize]; omega
      | cons _ _ => simp at hlen
  | cons a rest =>
      let l₁ := a :: rest
      have hne : l₁.length ≠ 0 := by simp [l₁]
      have hlt : l₁.length < 2 ^ (Nat.log2 l₁.length + 1) := (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
      have h1 := dag_cong_bBigAnd_pow (Nat.log2 l₁.length + 1) d s₀ l₁ l₂ (by simp [l₁]) hlen
        (by omega) hall (by omega)
      change DAGDerives d _ ((bBigAnd l₁).iff (bBigAnd l₂))
      refine h1.mono (Nat.le_refl d) ?_
      have hm := Nat.mul_le_mul_right (4 * (cDAGRule + 20) + 100)
        (show 2 * l₁.length - 1 ≤ 2 * l₁.length + 1 by omega)
      change _ ≤ l₁.length * s₀ + (2 * l₁.length + 1) * (4 * (cDAGRule + 20) + 100) +
        4 * (cDAGRule + 20) * l₁.length * (bSumSize l₁ + bSumSize l₂)
      omega

private theorem dag_cong_balOr_pow : ∀ (k d s₀ : Nat) (l₁ l₂ : List BForm),
    1 ≤ l₁.length → l₁.length = l₂.length → l₁.length ≤ 2 ^ k →
    (∀ i < l₁.length, DAGDerives d s₀ ((l₁.getD i .bot).iff (l₂.getD i .bot))) →
    max (bMaxDepth l₁) (bMaxDepth l₂) + k + 65 ≤ d →
    DAGDerives d (l₁.length * s₀ +
        (2 * l₁.length - 1) * (4 * (cDAGRule + 20) + 100) +
        4 * (cDAGRule + 20) * l₁.length * (bSumSize l₁ + bSumSize l₂))
      ((balOr l₁).iff (balOr l₂))
  | 0, _, _, [], _, hpos, _, _, _, _ => by simp at hpos
  | 0, d, s₀, [a], l₂, _, hlenEq, _, hall, _ => by
      cases l₂ with
      | nil => simp at hlenEq
      | cons b rest =>
          cases rest with
          | cons _ _ => simp at hlenEq
          | nil =>
              have h0 := hall 0 (by simp)
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at h0
              rw [balOr.eq_def, balOr.eq_def]
              exact h0.mono (Nat.le_refl d) (by simp only [List.length_singleton]; omega)
  | 0, _, _, _ :: _ :: _, _, _, _, hlen, _, _ => by simp at hlen
  | k + 1, _, _, [], _, hpos, _, _, _, _ => by simp at hpos
  | k + 1, d, s₀, [a], l₂, _, hlenEq, _, hall, _ => by
      cases l₂ with
      | nil => simp at hlenEq
      | cons b rest =>
          cases rest with
          | cons _ _ => simp at hlenEq
          | nil =>
              have h0 := hall 0 (by simp)
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at h0
              rw [balOr.eq_def, balOr.eq_def]
              exact h0.mono (Nat.le_refl d) (by simp only [List.length_singleton]; omega)
  | k + 1, d, s₀, a :: b :: rest, l₂, _, hlenEq, hlen, hall, hd => by
      let l₁ := a :: b :: rest
      have hlen' : l₁.length ≤ 2 ^ (k + 1) := hlen
      have hd' : max (bMaxDepth l₁) (bMaxDepth l₂) + (k + 1) + 65 ≤ d := hd
      have hl₂_eq : l₂.length = l₁.length := hlenEq.symm
      let half := l₁.length / 2
      let a₁ := l₁.take half; let a₂ := l₁.drop half
      let b₁ := l₂.take half; let b₂ := l₂.drop half
      have ha1_len : a₁.length = half := List.length_take_of_le (by dsimp only [half]; omega)
      have ha2_len : a₂.length = l₁.length - half := List.length_drop
      have hb1_len : b₁.length = half := List.length_take_of_le (by dsimp only [half]; omega)
      have hb2_len : b₂.length = l₁.length - half := by rw [List.length_drop, hl₂_eq]
      have hpos1 : 1 ≤ a₁.length := by rw [ha1_len]; dsimp only [half, l₁]; simp; omega
      have hpos2 : 1 ≤ a₂.length := by rw [ha2_len]; dsimp only [half, l₁]; simp; omega
      have hn_sum : a₁.length + a₂.length = l₁.length := by omega
      have hlen1 : a₁.length ≤ 2 ^ k := by rw [Nat.pow_succ] at hlen'; omega
      have hlen2 : a₂.length ≤ 2 ^ k := by rw [Nat.pow_succ] at hlen'; omega
      have hsum1 : bSumSize l₁ = bSumSize a₁ + bSumSize a₂ := by
        rw [← bSumSize_append]; exact congrArg bSumSize (List.take_append_drop _ _).symm
      have hsum2 : bSumSize l₂ = bSumSize b₁ + bSumSize b₂ := by
        rw [← bSumSize_append]; exact congrArg bSumSize (List.take_append_drop _ _).symm
      have hd_a1 : bMaxDepth a₁ ≤ bMaxDepth l₁ :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_take hx)
      have hd_a2 : bMaxDepth a₂ ≤ bMaxDepth l₁ :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_drop hx)
      have hd_b1 : bMaxDepth b₁ ≤ bMaxDepth l₂ :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_take hx)
      have hd_b2 : bMaxDepth b₂ ≤ bMaxDepth l₂ :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_drop hx)
      have hall1 : ∀ i < a₁.length, DAGDerives d s₀ ((a₁.getD i .bot).iff (b₁.getD i .bot)) :=
        fun i hi => by
          have he1 : a₁.getD i .bot = l₁.getD i .bot := by
            dsimp only [a₁]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt (by omega)]
          have he2 : b₁.getD i .bot = l₂.getD i .bot := by
            dsimp only [b₁]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt (by omega)]
          rw [he1, he2]; exact hall i (by omega)
      have hall2 : ∀ i < a₂.length, DAGDerives d s₀ ((a₂.getD i .bot).iff (b₂.getD i .bot)) :=
        fun i hi => by
          have he1 : a₂.getD i .bot = l₁.getD (half + i) .bot := by
            dsimp only [a₂]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
          have he2 : b₂.getD i .bot = l₂.getD (half + i) .bot := by
            dsimp only [b₂]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
          rw [he1, he2]; exact hall (half + i) (by omega)
      have ih1 := dag_cong_balOr_pow k d s₀ a₁ b₁ hpos1 (by omega) hlen1 hall1 (by omega)
      have ih2 := dag_cong_balOr_pow k d s₀ a₂ b₂ hpos2 (by omega) hlen2 hall2 (by omega)
      have hDa1 : (balOr a₁).bDepth ≤ k + bMaxDepth l₁ :=
        bDepth_balOr_pow_le k (bMaxDepth l₁) a₁ hlen1
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd_a1)
      have hDa2 : (balOr a₂).bDepth ≤ k + bMaxDepth l₁ :=
        bDepth_balOr_pow_le k (bMaxDepth l₁) a₂ hlen2
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd_a2)
      have hDb1 : (balOr b₁).bDepth ≤ k + bMaxDepth l₂ :=
        bDepth_balOr_pow_le k (bMaxDepth l₂) b₁ (by omega)
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd_b1)
      have hDb2 : (balOr b₂).bDepth ≤ k + bMaxDepth l₂ :=
        bDepth_balOr_pow_le k (bMaxDepth l₂) b₂ (by omega)
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd_b2)
      have hSa1 : (balOr a₁).bSize ≤ 2 * bSumSize a₁ + 1 := bSize_balOr_le a₁
      have hSa2 : (balOr a₂).bSize ≤ 2 * bSumSize a₂ + 1 := bSize_balOr_le a₂
      have hSb1 : (balOr b₁).bSize ≤ 2 * bSumSize b₁ + 1 := bSize_balOr_le b₁
      have hSb2 : (balOr b₂).bSize ≤ 2 * bSumSize b₂ + 1 := bSize_balOr_le b₂
      have heq1 : balOr l₁ = .or (balOr a₁) (balOr a₂) := by rw [balOr.eq_def]
      have heq2 : balOr l₂ = .or (balOr b₁) (balOr b₂) := by
        cases l₂ with
        | nil => simp [l₁] at hl₂_eq
        | cons x xs =>
            cases xs with
            | nil => simp [l₁] at hl₂_eq
            | cons y ys =>
                rw [balOr.eq_def]
                change BForm.or (balOr ((x :: y :: ys).take ((x :: y :: ys).length / 2)))
                  (balOr ((x :: y :: ys).drop ((x :: y :: ys).length / 2))) = _
                rw [hl₂_eq]
      rw [heq1, heq2]
      refine (dag_cong_or ih1 ih2 (by omega)).mono (Nat.le_refl d) ?_
      have hmul_s0 : a₁.length * s₀ + a₂.length * s₀ = l₁.length * s₀ := by
        rw [← Nat.add_mul, hn_sum]
      have hmul_c : (2 * a₁.length - 1) * (4 * (cDAGRule + 20) + 100) +
          (2 * a₂.length - 1) * (4 * (cDAGRule + 20) + 100) + (4 * (cDAGRule + 20) + 100) =
          (2 * l₁.length - 1) * (4 * (cDAGRule + 20) + 100) := by
        rw [← Nat.add_mul, ← Nat.add_one_mul, bin_tree_count_eq hpos1 hpos2, hn_sum]
      have hsum_pair : bSumSize l₁ + bSumSize l₂ =
          (bSumSize a₁ + bSumSize b₁) + (bSumSize a₂ + bSumSize b₂) := by omega
      have hmul_S : 4 * (cDAGRule + 20) * a₁.length * (bSumSize a₁ + bSumSize b₁) +
          4 * (cDAGRule + 20) * a₂.length * (bSumSize a₂ + bSumSize b₂) +
          4 * (cDAGRule + 20) * ((bSumSize a₁ + bSumSize b₁) + (bSumSize a₂ + bSumSize b₂)) ≤
          4 * (cDAGRule + 20) * l₁.length * (bSumSize l₁ + bSumSize l₂) := by
        rw [← hn_sum, hsum_pair]; exact bin_tree_sum_le hpos1 hpos2
      have hmid : (cDAGRule + 20) * ((balOr a₁).bSize + (balOr b₁).bSize +
            (balOr a₂).bSize + (balOr b₂).bSize) + 20 ≤
          4 * (cDAGRule + 20) * ((bSumSize a₁ + bSumSize b₁) + (bSumSize a₂ + bSumSize b₂)) +
            (4 * (cDAGRule + 20) + 100) := by
        have h1 : (balOr a₁).bSize + (balOr b₁).bSize +
            (balOr a₂).bSize + (balOr b₂).bSize ≤
            4 * ((bSumSize a₁ + bSumSize b₁) + (bSumSize a₂ + bSumSize b₂)) + 4 := by omega
        have h2 : (cDAGRule + 20) * ((balOr a₁).bSize + (balOr b₁).bSize +
              (balOr a₂).bSize + (balOr b₂).bSize) ≤
            4 * (cDAGRule + 20) * ((bSumSize a₁ + bSumSize b₁) + (bSumSize a₂ + bSumSize b₂)) +
              4 * (cDAGRule + 20) := by
          calc (cDAGRule + 20) * ((balOr a₁).bSize + (balOr b₁).bSize +
                  (balOr a₂).bSize + (balOr b₂).bSize)
              ≤ (cDAGRule + 20) * (4 * ((bSumSize a₁ + bSumSize b₁) + (bSumSize a₂ + bSumSize b₂)) + 4) :=
                Nat.mul_le_mul_left _ h1
            _ = (cDAGRule + 20) * (4 * ((bSumSize a₁ + bSumSize b₁) + (bSumSize a₂ + bSumSize b₂))) +
                  (cDAGRule + 20) * 4 := Nat.mul_add _ _ _
            _ = 4 * (cDAGRule + 20) * ((bSumSize a₁ + bSumSize b₁) + (bSumSize a₂ + bSumSize b₂)) +
                  4 * (cDAGRule + 20) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (cDAGRule + 20) 4]
        omega
      change _ ≤ l₁.length * s₀ + (2 * l₁.length - 1) * (4 * (cDAGRule + 20) + 100) +
        4 * (cDAGRule + 20) * l₁.length * (bSumSize l₁ + bSumSize l₂)
      omega

/-- Balanced disjunction congruence: pointwise `l₁[i] ↔ l₂[i]` lifts to `balOr l₁ ↔ balOr l₂`
in logarithmic depth and additive polynomial size. -/
theorem dag_cong_balOr {d s₀ : Nat} {l₁ l₂ : List BForm}
    (hlen : l₁.length = l₂.length)
    (hall : ∀ i < l₁.length, DAGDerives d s₀ ((l₁.getD i .bot).iff (l₂.getD i .bot)))
    (hd : max (bMaxDepth l₁) (bMaxDepth l₂) + Nat.log2 l₁.length + 66 ≤ d) :
    DAGDerives d (l₁.length * s₀ +
        (2 * l₁.length + 1) * (4 * (cDAGRule + 20) + 100) +
        4 * (cDAGRule + 20) * l₁.length * (bSumSize l₁ + bSumSize l₂))
      ((balOr l₁).iff (balOr l₂)) := by
  cases l₁ with
  | nil =>
      cases l₂ with
      | nil =>
          simp only [balOr]
          refine (dag_iff_refl (d := d) .bot (by simp only [BForm.bDepth]; omega)).mono
            (Nat.le_refl d) ?_
          have hc := cDAGRule_ge_2000; simp only [BForm.bSize, List.length_nil, bSumSize]; omega
      | cons _ _ => simp at hlen
  | cons a rest =>
      let l₁ := a :: rest
      have hne : l₁.length ≠ 0 := by simp [l₁]
      have hlt : l₁.length < 2 ^ (Nat.log2 l₁.length + 1) := (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
      have h1 := dag_cong_balOr_pow (Nat.log2 l₁.length + 1) d s₀ l₁ l₂ (by simp [l₁]) hlen
        (by omega) hall (by omega)
      change DAGDerives d _ ((balOr l₁).iff (balOr l₂))
      refine h1.mono (Nat.le_refl d) ?_
      have hm := Nat.mul_le_mul_right (4 * (cDAGRule + 20) + 100)
        (show 2 * l₁.length - 1 ≤ 2 * l₁.length + 1 by omega)
      change _ ≤ l₁.length * s₀ + (2 * l₁.length + 1) * (4 * (cDAGRule + 20) + 100) +
        4 * (cDAGRule + 20) * l₁.length * (bSumSize l₁ + bSumSize l₂)
      omega

private theorem bBigAnd_cons_arith (len lg lg1 sφ sΓ sB sBC : Nat)
    (hlg : lg ≤ len) (hlg1 : lg1 ≤ len + 1)
    (hsB : sB ≤ 2 * sΓ + 1) (hsBC : sBC ≤ 2 * (sφ + sΓ) + 1) :
    600 * (lg1 + 2) * (sφ + sΓ + 1) +
      (len * (600 * (lg1 + 2) * (sφ + sΓ + 1)) +
        (2 * len + 1) * (1000 * sBC + 2000) + 1000 * len * sΓ) +
      420 * (sBC + sφ + sB) + 520 +
      ((len + 1) * (600 * (lg + 2) * (sΓ + 1) + 600 * (sφ + sΓ + 2)) +
        (2 * (len + 1) + 1) * (1000 * (sφ + sB + 1) + 2000) + 1000 * (len + 1) * (sφ + sΓ)) +
      20 * (sBC + (sφ + sB + 1)) + 40 ≤
    20000 * (len + 3) * (len + 3) * (sφ + sΓ + 2) := by
  have hn1 : 1 ≤ len + 3 := by omega
  have hnn : len + 3 ≤ (len + 3) * (len + 3) := Nat.le_mul_self _
  have h1M : sφ + sΓ + 2 ≤ (len + 3) * (sφ + sΓ + 2) := Nat.le_mul_of_pos_left _ hn1
  have hnM : (len + 3) * (sφ + sΓ + 2) ≤ (len + 3) * (len + 3) * (sφ + sΓ + 2) :=
    Nat.mul_le_mul_right _ hnn
  have hA : (len + 1) * (600 * (lg + 2) * (sΓ + 1) + 600 * (sφ + sΓ + 2)) ≤
      1200 * ((len + 3) * (len + 3) * (sφ + sΓ + 2)) := by
    have h1 : 600 * (lg + 2) * (sΓ + 1) ≤ 600 * ((len + 3) * (sφ + sΓ + 2)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 (Nat.mul_le_mul (by omega) (by omega))
    have h600 : 600 * (sφ + sΓ + 2) ≤ 600 * ((len + 3) * (sφ + sΓ + 2)) :=
      Nat.mul_le_mul_left 600 h1M
    have h2 : 600 * (lg + 2) * (sΓ + 1) + 600 * (sφ + sΓ + 2) ≤
        1200 * ((len + 3) * (sφ + sΓ + 2)) := by
      have := Nat.add_le_add h1 h600
      rw [← Nat.add_mul] at this; exact this
    calc (len + 1) * (600 * (lg + 2) * (sΓ + 1) + 600 * (sφ + sΓ + 2))
        ≤ (len + 3) * (1200 * ((len + 3) * (sφ + sΓ + 2))) :=
          Nat.mul_le_mul (by omega) h2
      _ = 1200 * ((len + 3) * (len + 3) * (sφ + sΓ + 2)) := by
          rw [Nat.mul_left_comm, Nat.mul_assoc]
  have hB : len * (600 * (lg1 + 2) * (sφ + sΓ + 1)) ≤
      600 * ((len + 3) * (len + 3) * (sφ + sΓ + 2)) := by
    have h1 : 600 * (lg1 + 2) * (sφ + sΓ + 1) ≤ 600 * ((len + 3) * (sφ + sΓ + 2)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 (Nat.mul_le_mul (by omega) (by omega))
    calc len * (600 * (lg1 + 2) * (sφ + sΓ + 1))
        ≤ (len + 3) * (600 * ((len + 3) * (sφ + sΓ + 2))) := Nat.mul_le_mul (by omega) h1
      _ = 600 * ((len + 3) * (len + 3) * (sφ + sΓ + 2)) := by
          rw [Nat.mul_left_comm, Nat.mul_assoc]
  have hC : (2 * (len + 1) + 1) * (1000 * (sφ + sB + 1) + 2000) ≤
      6000 * ((len + 3) * (sφ + sΓ + 2)) := by
    calc (2 * (len + 1) + 1) * (1000 * (sφ + sB + 1) + 2000)
        ≤ 2 * (len + 3) * (3000 * (sφ + sΓ + 2)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 6000 * ((len + 3) * (sφ + sΓ + 2)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (len + 3) 3000, ← Nat.mul_assoc]
  have hD : (2 * len + 1) * (1000 * sBC + 2000) ≤ 6000 * ((len + 3) * (sφ + sΓ + 2)) := by
    calc (2 * len + 1) * (1000 * sBC + 2000)
        ≤ 2 * (len + 3) * (3000 * (sφ + sΓ + 2)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 6000 * ((len + 3) * (sφ + sΓ + 2)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (len + 3) 3000, ← Nat.mul_assoc]
  have hE : 1000 * (len + 1) * (sφ + sΓ) ≤ 1000 * ((len + 3) * (sφ + sΓ + 2)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 1000 (Nat.mul_le_mul (by omega) (by omega))
  have hF : 1000 * len * sΓ ≤ 1000 * ((len + 3) * (sφ + sΓ + 2)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 1000 (Nat.mul_le_mul (by omega) (by omega))
  have hG : 600 * (lg1 + 2) * (sφ + sΓ + 1) ≤ 600 * ((len + 3) * (sφ + sΓ + 2)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 (Nat.mul_le_mul (by omega) (by omega))
  have hH : 420 * (sBC + sφ + sB) + 520 + 20 * (sBC + (sφ + sB + 1)) + 40 ≤
      2000 * (sφ + sΓ + 2) := by omega
  have hfin : 20000 * (len + 3) * (len + 3) * (sφ + sΓ + 2) =
      20000 * ((len + 3) * (len + 3) * (sφ + sΓ + 2)) := by
    rw [Nat.mul_assoc 20000 (len + 3) (len + 3), Nat.mul_assoc 20000 _ (sφ + sΓ + 2)]
  clear * - h1M hnM hA hB hC hD hE hF hG hH hfin
  omega

/-- Head decomposition of `bBigAnd`: `⊢ bBigAnd (φ :: Γ) ↔ φ ∧ bBigAnd Γ`. -/
theorem dag_bBigAnd_cons_iff {d : Nat} (φ : BForm) (Γ : List BForm)
    (hd : max φ.bDepth (bMaxDepth Γ) + Nat.log2 (Γ.length + 1) + 24 ≤ d) :
    DAGDerives d (20000 * (Γ.length + 3) * (Γ.length + 3) * (φ.bSize + bSumSize Γ + 2))
      ((bBigAnd (φ :: Γ)).iff (.and φ (bBigAnd Γ))) := by
  have hd_cons : bMaxDepth (φ :: Γ) = max φ.bDepth (bMaxDepth Γ) := rfl
  have hs_cons : bSumSize (φ :: Γ) = φ.bSize + bSumSize Γ := rfl
  have hD_big : (bBigAnd Γ).bDepth ≤ Nat.log2 Γ.length + bMaxDepth Γ + 1 :=
    bDepth_bBigAnd_le Γ (bMaxDepth Γ) (fun x hx => bDepth_le_bMaxDepth_of_mem hx)
  have hD_bigC : (bBigAnd (φ :: Γ)).bDepth ≤ Nat.log2 (Γ.length + 1) + bMaxDepth (φ :: Γ) + 1 := by
    have := bDepth_bBigAnd_le (φ :: Γ) (bMaxDepth (φ :: Γ)) (fun x hx => bDepth_le_bMaxDepth_of_mem hx)
    simpa only [List.length_cons] using this
  have hS_big : (bBigAnd Γ).bSize ≤ 2 * bSumSize Γ + 1 := bSize_bBigAnd_le Γ
  have hS_bigC : (bBigAnd (φ :: Γ)).bSize ≤ 2 * (φ.bSize + bSumSize Γ) + 1 := by
    simpa [hs_cons] using bSize_bBigAnd_le (φ :: Γ)
  have hlog_le : Nat.log2 Γ.length ≤ Nat.log2 (Γ.length + 1) := nat_log2_mono (by omega)
  have hfwd_φ := dag_bBigAnd_proj (d := d) (φ :: Γ) φ List.mem_cons_self (by simp [hd_cons]; omega)
  have hfwd_Γ := dag_bBigAnd_intro (bBigAnd (φ :: Γ)) Γ
    (s₀ := 600 * (Nat.log2 (Γ.length + 1) + 2) * (φ.bSize + bSumSize Γ + 1))
    (fun i hi => by
      have hmem : Γ.getD i .top ∈ φ :: Γ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.mem_cons_of_mem _ (List.getElem_mem hi)
      simpa only [List.length_cons, hs_cons] using
        dag_bBigAnd_proj (d := d) (φ :: Γ) (Γ.getD i .top) hmem (by simp [hd_cons]; omega))
    (by omega)
  have hfwd := dag_andI_under hfwd_φ hfwd_Γ (by omega)
  have hbwd := dag_bBigAnd_intro (.and φ (bBigAnd Γ)) (φ :: Γ)
    (s₀ := 600 * (Nat.log2 Γ.length + 2) * (bSumSize Γ + 1) +
      600 * (φ.bSize + bSumSize Γ + 2))
    (fun i hi => by
      cases i with
      | zero =>
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
          exact (DAGDerives.ax (.axAndEL φ (bBigAnd Γ)) (d := d)
            (s := 2 * φ.bSize + (bBigAnd Γ).bSize + 2)
            (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
            (by simp only [FregeAxiom.formula, BForm.bSize]; omega)).mono (Nat.le_refl d) (by omega)
      | succ j =>
          have hj : j < Γ.length := by simp at hi; omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_eq_getElem hj,
            Option.getD_some]
          have hER := DAGDerives.ax (.axAndER φ (bBigAnd Γ)) (d := d)
            (s := φ.bSize + 2 * (bBigAnd Γ).bSize + 2)
            (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
            (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
          have hpr := dag_bBigAnd_proj (d := d) Γ Γ[j] (List.getElem_mem hj) (by omega)
          have hDj : Γ[j].bDepth ≤ bMaxDepth Γ := bDepth_le_bMaxDepth_of_mem (List.getElem_mem hj)
          have hSj : Γ[j].bSize ≤ bSumSize Γ := bSize_le_bSumSize_of_mem (List.getElem_mem hj)
          exact (dag_syl hER hpr (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d)
            (by simp only [BForm.bSize]; omega))
    (by simp only [List.length_cons, hd_cons, BForm.bDepth]; omega)
  refine (dag_iff_intro hfwd hbwd (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  have hle := bBigAnd_cons_arith Γ.length (Nat.log2 Γ.length) (Nat.log2 (Γ.length + 1))
    φ.bSize (bSumSize Γ) (bBigAnd Γ).bSize (bBigAnd (φ :: Γ)).bSize
    (Nat.log2_le_self _) (Nat.log2_le_self _) hS_big hS_bigC
  simp only [List.length_cons, hs_cons, BForm.bSize]
  clear * - hle; omega

private theorem balOr_cons_combine {a b c d e f g h K : Nat}
    (hA : a ≤ 1200 * K) (hB : b ≤ 600 * K) (hC : c ≤ 600 * K) (hD : d ≤ 600 * K)
    (hE : e ≤ 100 * K) (hF : f ≤ 100 * K) (hG : g ≤ 600 * K) (hH : h ≤ 400 * K) :
    a + c + e + (g + (b + d + f)) + h ≤ 20000 * K := by omega

private theorem balOr_cons_arith (len lg lg1 sφ sΔ sB sBC : Nat)
    (hlg : lg ≤ len) (hlg1 : lg1 ≤ len + 1)
    (hsB : sB ≤ 2 * sΔ + 1) (hsBC : sBC ≤ 2 * (sφ + sΔ) + 1) :
    (len + 1) * (600 * (lg + 2) * (sΔ + 1) + 600 * (sφ + sΔ + 2)) +
      (2 * (len + 1) + 1) * (100 * (sφ + sB + 1) + 100) + 100 * (len + 1) * (sφ + sΔ) +
      (600 * (lg1 + 2) * (sφ + sΔ + 1) +
        (len * (600 * (lg1 + 2) * (sφ + sΔ + 1)) +
          (2 * len + 1) * (100 * sBC + 100) + 100 * len * sΔ) +
        60 * (sφ + sB + sBC) + 60) +
      20 * (sBC + (sφ + sB + 1)) + 40 ≤
    20000 * (len + 3) * (len + 3) * (sφ + sΔ + 2) := by
  have hn1 : 1 ≤ len + 3 := by omega
  have hnn : len + 3 ≤ (len + 3) * (len + 3) := Nat.le_mul_self _
  have h1M : sφ + sΔ + 2 ≤ (len + 3) * (sφ + sΔ + 2) := Nat.le_mul_of_pos_left _ hn1
  have hnM : (len + 3) * (sφ + sΔ + 2) ≤ (len + 3) * (len + 3) * (sφ + sΔ + 2) :=
    Nat.mul_le_mul_right _ hnn
  have hA : (len + 1) * (600 * (lg + 2) * (sΔ + 1) + 600 * (sφ + sΔ + 2)) ≤
      1200 * ((len + 3) * (len + 3) * (sφ + sΔ + 2)) := by
    have h1 : 600 * (lg + 2) * (sΔ + 1) ≤ 600 * ((len + 3) * (sφ + sΔ + 2)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 (Nat.mul_le_mul (by omega) (by omega))
    have h2 : 600 * (lg + 2) * (sΔ + 1) + 600 * (sφ + sΔ + 2) ≤
        1200 * ((len + 3) * (sφ + sΔ + 2)) := by
      have := Nat.add_le_add h1 (Nat.mul_le_mul_left 600 h1M)
      rw [← Nat.add_mul] at this; exact this
    calc (len + 1) * (600 * (lg + 2) * (sΔ + 1) + 600 * (sφ + sΔ + 2))
        ≤ (len + 3) * (1200 * ((len + 3) * (sφ + sΔ + 2))) := Nat.mul_le_mul (by omega) h2
      _ = 1200 * ((len + 3) * (len + 3) * (sφ + sΔ + 2)) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  have hB : len * (600 * (lg1 + 2) * (sφ + sΔ + 1)) ≤
      600 * ((len + 3) * (len + 3) * (sφ + sΔ + 2)) := by
    have h1 : 600 * (lg1 + 2) * (sφ + sΔ + 1) ≤ 600 * ((len + 3) * (sφ + sΔ + 2)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 (Nat.mul_le_mul (by omega) (by omega))
    calc len * (600 * (lg1 + 2) * (sφ + sΔ + 1))
        ≤ (len + 3) * (600 * ((len + 3) * (sφ + sΔ + 2))) := Nat.mul_le_mul (by omega) h1
      _ = 600 * ((len + 3) * (len + 3) * (sφ + sΔ + 2)) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  have hC : (2 * (len + 1) + 1) * (100 * (sφ + sB + 1) + 100) ≤
      600 * ((len + 3) * (sφ + sΔ + 2)) := by
    calc (2 * (len + 1) + 1) * (100 * (sφ + sB + 1) + 100)
        ≤ 2 * (len + 3) * (300 * (sφ + sΔ + 2)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 600 * ((len + 3) * (sφ + sΔ + 2)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (len + 3) 300, ← Nat.mul_assoc]
  have hD : (2 * len + 1) * (100 * sBC + 100) ≤ 600 * ((len + 3) * (sφ + sΔ + 2)) := by
    calc (2 * len + 1) * (100 * sBC + 100)
        ≤ 2 * (len + 3) * (300 * (sφ + sΔ + 2)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 600 * ((len + 3) * (sφ + sΔ + 2)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (len + 3) 300, ← Nat.mul_assoc]
  have hE : 100 * (len + 1) * (sφ + sΔ) ≤ 100 * ((len + 3) * (sφ + sΔ + 2)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 100 (Nat.mul_le_mul (by omega) (by omega))
  have hF : 100 * len * sΔ ≤ 100 * ((len + 3) * (sφ + sΔ + 2)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 100 (Nat.mul_le_mul (by omega) (by omega))
  have hG : 600 * (lg1 + 2) * (sφ + sΔ + 1) ≤ 600 * ((len + 3) * (sφ + sΔ + 2)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 (Nat.mul_le_mul (by omega) (by omega))
  have hH : 60 * (sφ + sB + sBC) + 60 + 20 * (sBC + (sφ + sB + 1)) + 40 ≤
      400 * (sφ + sΔ + 2) := by omega
  have hfin : 20000 * (len + 3) * (len + 3) * (sφ + sΔ + 2) =
      20000 * ((len + 3) * (len + 3) * (sφ + sΔ + 2)) := by
    rw [Nat.mul_assoc 20000 (len + 3) (len + 3), Nat.mul_assoc 20000 _ (sφ + sΔ + 2)]
  rw [hfin]
  have h1 : 400 * (sφ + sΔ + 2) ≤ 400 * ((len + 3) * (len + 3) * (sφ + sΔ + 2)) :=
    Nat.mul_le_mul_left 400 (Nat.le_trans h1M hnM)
  have hC' : (2 * (len + 1) + 1) * (100 * (sφ + sB + 1) + 100) ≤
      600 * ((len + 3) * (len + 3) * (sφ + sΔ + 2)) :=
    Nat.le_trans hC (Nat.mul_le_mul_left 600 hnM)
  have hD' : (2 * len + 1) * (100 * sBC + 100) ≤
      600 * ((len + 3) * (len + 3) * (sφ + sΔ + 2)) :=
    Nat.le_trans hD (Nat.mul_le_mul_left 600 hnM)
  have hE' : 100 * (len + 1) * (sφ + sΔ) ≤
      100 * ((len + 3) * (len + 3) * (sφ + sΔ + 2)) :=
    Nat.le_trans hE (Nat.mul_le_mul_left 100 hnM)
  have hF' : 100 * len * sΔ ≤ 100 * ((len + 3) * (len + 3) * (sφ + sΔ + 2)) :=
    Nat.le_trans hF (Nat.mul_le_mul_left 100 hnM)
  have hG' : 600 * (lg1 + 2) * (sφ + sΔ + 1) ≤
      600 * ((len + 3) * (len + 3) * (sφ + sΔ + 2)) :=
    Nat.le_trans hG (Nat.mul_le_mul_left 600 hnM)
  have hH' : 60 * (sφ + sB + sBC) + 60 + 20 * (sBC + (sφ + sB + 1)) + 40 ≤
      400 * ((len + 3) * (len + 3) * (sφ + sΔ + 2)) := Nat.le_trans hH h1
  have hcomb := balOr_cons_combine hA hB hC' hD' hE' hF' hG' hH'
  calc _ = ((len + 1) * (600 * (lg + 2) * (sΔ + 1) + 600 * (sφ + sΔ + 2)) +
              (2 * (len + 1) + 1) * (100 * (sφ + sB + 1) + 100) +
              100 * (len + 1) * (sφ + sΔ)) +
            (600 * (lg1 + 2) * (sφ + sΔ + 1) +
              (len * (600 * (lg1 + 2) * (sφ + sΔ + 1)) +
                (2 * len + 1) * (100 * sBC + 100) + 100 * len * sΔ)) +
            (60 * (sφ + sB + sBC) + 60 + 20 * (sBC + (sφ + sB + 1)) + 40) := by
          ac_rfl
    _ ≤ 20000 * ((len + 3) * (len + 3) * (sφ + sΔ + 2)) := hcomb

/-- Head decomposition of `balOr`: `⊢ balOr (φ :: Δ) ↔ φ ∨ balOr Δ`. -/
theorem dag_balOr_cons_iff {d : Nat} (φ : BForm) (Δ : List BForm)
    (hd : max φ.bDepth (bMaxDepth Δ) + Nat.log2 (Δ.length + 1) + 24 ≤ d) :
    DAGDerives d (20000 * (Δ.length + 3) * (Δ.length + 3) * (φ.bSize + bSumSize Δ + 2))
      ((balOr (φ :: Δ)).iff (.or φ (balOr Δ))) := by
  have hd_cons : bMaxDepth (φ :: Δ) = max φ.bDepth (bMaxDepth Δ) := rfl
  have hs_cons : bSumSize (φ :: Δ) = φ.bSize + bSumSize Δ := rfl
  have hD_big : (balOr Δ).bDepth ≤ Nat.log2 Δ.length + bMaxDepth Δ + 1 :=
    bDepth_balOr_le Δ (bMaxDepth Δ) (fun x hx => bDepth_le_bMaxDepth_of_mem hx)
  have hD_bigC : (balOr (φ :: Δ)).bDepth ≤ Nat.log2 (Δ.length + 1) + bMaxDepth (φ :: Δ) + 1 := by
    have := bDepth_balOr_le (φ :: Δ) (bMaxDepth (φ :: Δ)) (fun x hx => bDepth_le_bMaxDepth_of_mem hx)
    simpa only [List.length_cons] using this
  have hS_big : (balOr Δ).bSize ≤ 2 * bSumSize Δ + 1 := bSize_balOr_le Δ
  have hS_bigC : (balOr (φ :: Δ)).bSize ≤ 2 * (φ.bSize + bSumSize Δ) + 1 := by
    simpa [hs_cons] using bSize_balOr_le (φ :: Δ)
  have hlog_le : Nat.log2 Δ.length ≤ Nat.log2 (Δ.length + 1) := nat_log2_mono (by omega)
  have hfwd := dag_balOr_elim (φ :: Δ) (.or φ (balOr Δ))
    (s₀ := 600 * (Nat.log2 Δ.length + 2) * (bSumSize Δ + 1) +
      600 * (φ.bSize + bSumSize Δ + 2))
    (fun i hi => by
      cases i with
      | zero =>
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
          exact (DAGDerives.ax (.axOrIL φ (balOr Δ)) (d := d)
            (s := 2 * φ.bSize + (balOr Δ).bSize + 2)
            (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
            (by simp only [FregeAxiom.formula, BForm.bSize]; omega)).mono (Nat.le_refl d) (by omega)
      | succ j =>
          have hj : j < Δ.length := by simp at hi; omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_eq_getElem hj,
            Option.getD_some]
          have hin := dag_balOr_intro (d := d) Δ Δ[j] (List.getElem_mem hj) (by omega)
          have hIR := DAGDerives.ax (.axOrIR φ (balOr Δ)) (d := d)
            (s := φ.bSize + 2 * (balOr Δ).bSize + 2)
            (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
            (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
          have hDj : Δ[j].bDepth ≤ bMaxDepth Δ := bDepth_le_bMaxDepth_of_mem (List.getElem_mem hj)
          have hSj : Δ[j].bSize ≤ bSumSize Δ := bSize_le_bSumSize_of_mem (List.getElem_mem hj)
          exact (dag_syl hin hIR (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d)
            (by simp only [BForm.bSize]; omega))
    (by simp only [List.length_cons, hd_cons, BForm.bDepth]; omega)
  have hbwd_φ := dag_balOr_intro (d := d) (φ :: Δ) φ List.mem_cons_self (by simp [hd_cons]; omega)
  have hbwd_Δ := dag_balOr_elim Δ (balOr (φ :: Δ))
    (s₀ := 600 * (Nat.log2 (Δ.length + 1) + 2) * (φ.bSize + bSumSize Δ + 1))
    (fun i hi => by
      have hmem : Δ.getD i .bot ∈ φ :: Δ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.mem_cons_of_mem _ (List.getElem_mem hi)
      simpa only [List.length_cons, hs_cons] using
        dag_balOr_intro (d := d) (φ :: Δ) (Δ.getD i .bot) hmem (by simp [hd_cons]; omega))
    (by omega)
  have hbwd := dag_orE hbwd_φ hbwd_Δ (by omega)
  refine (dag_iff_intro hfwd hbwd (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  have hle := balOr_cons_arith Δ.length (Nat.log2 Δ.length) (Nat.log2 (Δ.length + 1))
    φ.bSize (bSumSize Δ) (balOr Δ).bSize (balOr (φ :: Δ)).bSize
    (Nat.log2_le_self _) (Nat.log2_le_self _) hS_big hS_bigC
  simp only [List.length_cons, hs_cons, BForm.bSize]
  clear * - hle; omega

/-- Structural sequent weakening/permutation/contraction rule on `bSeqForm`:
if `Γ₁ ⊆ Γ₂` and `Δ₁ ⊆ Δ₂`, then `bSeqForm Γ₁ Δ₁` yields `bSeqForm Γ₂ Δ₂`. -/
theorem dag_struct {d s : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List BForm}
    (h : DAGDerives d s (bSeqForm Γ₁ Δ₁))
    (hΓ : ∀ φ ∈ Γ₁, φ ∈ Γ₂) (hΔ : ∀ φ ∈ Δ₁, φ ∈ Δ₂)
    (hd : max (max (bMaxDepth Γ₁) (bMaxDepth Γ₂)) (max (bMaxDepth Δ₁) (bMaxDepth Δ₂)) +
      max (max (Nat.log2 Γ₁.length) (Nat.log2 Γ₂.length))
        (max (Nat.log2 Δ₁.length) (Nat.log2 Δ₂.length)) + 24 ≤ d) :
    DAGDerives d (s + 4000 * (Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 4) *
        (Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 4) *
        (bSumSize Γ₁ + bSumSize Γ₂ + bSumSize Δ₁ + bSumSize Δ₂ + 4))
      (bSeqForm Γ₂ Δ₂) := by
  have hD_G1 := bDepth_bBigAnd_le Γ₁ (bMaxDepth Γ₁) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hD_G2 := bDepth_bBigAnd_le Γ₂ (bMaxDepth Γ₂) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hD_D1 := bDepth_balOr_le Δ₁ (bMaxDepth Δ₁) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hD_D2 := bDepth_balOr_le Δ₂ (bMaxDepth Δ₂) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hS_G1 := bSize_bBigAnd_le Γ₁; have hS_G2 := bSize_bBigAnd_le Γ₂
  have hS_D1 := bSize_balOr_le Δ₁; have hS_D2 := bSize_balOr_le Δ₂
  have hlogG2 : Nat.log2 Γ₂.length ≤ Γ₂.length := Nat.log2_le_self _
  have hlogD2 : Nat.log2 Δ₂.length ≤ Δ₂.length := Nat.log2_le_self _
  have hL := dag_bBigAnd_intro (bBigAnd Γ₂) Γ₁
    (s₀ := 600 * (Nat.log2 Γ₂.length + 2) * (bSumSize Γ₂ + 1))
    (fun i hi => by
      have hm : Γ₁.getD i .top ∈ Γ₂ := hΓ _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi)
      exact dag_bBigAnd_proj (d := d) Γ₂ _ hm (by omega))
    (by omega)
  have hR := dag_balOr_elim Δ₁ (balOr Δ₂)
    (s₀ := 600 * (Nat.log2 Δ₂.length + 2) * (bSumSize Δ₂ + 1))
    (fun i hi => by
      have hm : Δ₁.getD i .bot ∈ Δ₂ := hΔ _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi)
      exact dag_balOr_intro (d := d) Δ₂ _ hm (by omega))
    (by omega)
  have h1 := dag_syl hL h (by omega)
  have h2 := dag_syl h1 hR (by omega)
  refine h2.mono (Nat.le_refl d) ?_
  clear hL hR h1 h2 h
  let N := Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 4
  let M := bSumSize Γ₁ + bSumSize Γ₂ + bSumSize Δ₁ + bSumSize Δ₂ + 4
  have hp1 : Γ₁.length * (600 * (Nat.log2 Γ₂.length + 2) * (bSumSize Γ₂ + 1)) ≤ 600 * (N * N * M) := by
    have ha : 600 * (Nat.log2 Γ₂.length + 2) * (bSumSize Γ₂ + 1) ≤ 600 * (N * M) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 (Nat.mul_le_mul (by omega) (by omega))
    calc Γ₁.length * (600 * (Nat.log2 Γ₂.length + 2) * (bSumSize Γ₂ + 1))
        ≤ N * (600 * (N * M)) := Nat.mul_le_mul (by omega) ha
      _ = 600 * (N * N * M) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  have hp2 : Δ₁.length * (600 * (Nat.log2 Δ₂.length + 2) * (bSumSize Δ₂ + 1)) ≤ 600 * (N * N * M) := by
    have ha : 600 * (Nat.log2 Δ₂.length + 2) * (bSumSize Δ₂ + 1) ≤ 600 * (N * M) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 (Nat.mul_le_mul (by omega) (by omega))
    calc Δ₁.length * (600 * (Nat.log2 Δ₂.length + 2) * (bSumSize Δ₂ + 1))
        ≤ N * (600 * (N * M)) := Nat.mul_le_mul (by omega) ha
      _ = 600 * (N * N * M) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  have hp3 : (2 * Γ₁.length + 1) * (1000 * (bBigAnd Γ₂).bSize + 2000) ≤ 6000 * (N * M) := by
    calc (2 * Γ₁.length + 1) * (1000 * (bBigAnd Γ₂).bSize + 2000)
        ≤ 2 * N * (3000 * M) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6000 * (N * M) := by rw [Nat.mul_assoc, Nat.mul_left_comm N 3000, ← Nat.mul_assoc]
  have hp4 : 1000 * Γ₁.length * bSumSize Γ₁ ≤ 1000 * (N * M) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 1000 (Nat.mul_le_mul (by omega) (by omega))
  have hp5' : (2 * Δ₁.length + 1) * (100 * (balOr Δ₂).bSize + 100) ≤ 600 * (N * M) := by
    calc (2 * Δ₁.length + 1) * (100 * (balOr Δ₂).bSize + 100)
        ≤ 2 * N * (300 * M) := Nat.mul_le_mul (by omega) (by omega)
      _ = 600 * (N * M) := by rw [Nat.mul_assoc, Nat.mul_left_comm N 300, ← Nat.mul_assoc]
  have hp6 : 100 * Δ₁.length * bSumSize Δ₁ ≤ 100 * (N * M) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 100 (Nat.mul_le_mul (by omega) (by omega))
  have hp7 : 90 * ((bBigAnd Γ₂).bSize + (bBigAnd Γ₁).bSize + (balOr Δ₁).bSize) + 130 +
      (90 * ((bBigAnd Γ₂).bSize + (balOr Δ₁).bSize + (balOr Δ₂).bSize) + 130) ≤ 1000 * M := by omega
  have h4N : 4 * (N * M) ≤ N * N * M := by
    calc 4 * (N * M) ≤ N * (N * M) := Nat.mul_le_mul_right (N * M) (by omega)
      _ = N * N * M := (Nat.mul_assoc N N M).symm
  have h16M : 16 * M ≤ N * N * M := by
    have h16 : 16 ≤ N * N := by
      have := Nat.mul_le_mul (show 4 ≤ N by omega) (show 4 ≤ N by omega); omega
    exact Nat.mul_le_mul_right M h16
  have hNM_le : 7700 * (N * M) ≤ 2000 * (N * N * M) := by
    have h1 : 7700 * (N * M) ≤ 2000 * (4 * (N * M)) := by
      rw [← Nat.mul_assoc 2000 4 (N * M)]; exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans h1 (Nat.mul_le_mul_left 2000 h4N)
  have hM_le : 1000 * M ≤ 100 * (N * N * M) := by
    have h1 : 1000 * M ≤ 100 * (16 * M) := by
      rw [← Nat.mul_assoc 100 16 M]; exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans h1 (Nat.mul_le_mul_left 100 h16M)
  have hfin : 4000 * N * N * M = 4000 * (N * N * M) := by
    rw [Nat.mul_assoc 4000 N N, Nat.mul_assoc 4000 (N * N) M]
  change _ ≤ s + 4000 * N * N * M
  rw [hfin]
  have hp3' : (2 * Γ₁.length + 1) * (1000 * (bBigAnd Γ₂).bSize + 2000) +
      1000 * Γ₁.length * bSumSize Γ₁ +
      (2 * Δ₁.length + 1) * (100 * (balOr Δ₂).bSize + 100) +
      100 * Δ₁.length * bSumSize Δ₁ ≤ 2000 * (N * N * M) :=
    Nat.le_trans (by clear * - hp3 hp4 hp5' hp6; omega) hNM_le
  have hp7' : 90 * ((bBigAnd Γ₂).bSize + (bBigAnd Γ₁).bSize + (balOr Δ₁).bSize) + 130 +
      (90 * ((bBigAnd Γ₂).bSize + (balOr Δ₁).bSize + (balOr Δ₂).bSize) + 130) ≤
      100 * (N * N * M) := Nat.le_trans hp7 hM_le
  have hsum : ∀ (a b c d K : Nat), a ≤ 600 * K → b ≤ 600 * K → c ≤ 2000 * K → d ≤ 100 * K →
      s + (a + b + c + d) ≤ s + 4000 * K := fun a b c d K ha hb hc hd => by omega
  have hcomb := hsum _ _ _ _ (N * N * M) hp1 hp2 hp3' hp7'
  calc _ = s + (Γ₁.length * (600 * (Nat.log2 Γ₂.length + 2) * (bSumSize Γ₂ + 1)) +
                Δ₁.length * (600 * (Nat.log2 Δ₂.length + 2) * (bSumSize Δ₂ + 1)) +
                ((2 * Γ₁.length + 1) * (1000 * (bBigAnd Γ₂).bSize + 2000) +
                  1000 * Γ₁.length * bSumSize Γ₁ +
                  (2 * Δ₁.length + 1) * (100 * (balOr Δ₂).bSize + 100) +
                  100 * Δ₁.length * bSumSize Δ₁) +
                (90 * ((bBigAnd Γ₂).bSize + (bBigAnd Γ₁).bSize + (balOr Δ₁).bSize) + 130 +
                  (90 * ((bBigAnd Γ₂).bSize + (balOr Δ₁).bSize + (balOr Δ₂).bSize) + 130))) := by
          ac_rfl
    _ ≤ s + 4000 * (N * N * M) := hcomb

/-- If every entry of `l` is provably equivalent to `⊤`, then `bBigAnd l ↔ ⊤`. -/
theorem dag_bBigAnd_all_top {d s₀ : Nat} (l : List BForm)
    (hall : ∀ i < l.length, DAGDerives d s₀ ((l.getD i .top).iff .top))
    (hd : bMaxDepth l + Nat.log2 l.length + 24 ≤ d) :
    DAGDerives d (l.length * (s₀ + 60) + (2 * l.length + 1) * 3000 + 1100 * l.length * bSumSize l +
        100 * bSumSize l + 200)
      ((bBigAnd l).iff .top) := by
  have hD := bDepth_bBigAnd_le l (bMaxDepth l) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hS := bSize_bBigAnd_le l
  have hfwd := dag_weaken (bBigAnd l) (DAGDerives.ax .axTop (d := d) (s := 1) (Nat.zero_le d) (Nat.le_refl 1))
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
  have hbwd := dag_bBigAnd_intro .top l (s₀ := s₀ + 10 * bSumSize l + 60)
    (fun i hi => by
      have hi_mem : l.getD i .top ∈ l := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      have hSi := bSize_le_bSumSize_of_mem hi_mem
      have hDi := bDepth_le_bMaxDepth_of_mem hi_mem
      exact (dag_iff_mpr (hall i hi) (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d)
        (by simp only [BForm.bSize]; omega))
    (by simp only [BForm.bDepth]; omega)
  refine (dag_iff_intro hfwd hbwd (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)).mono
    (Nat.le_refl d) ?_
  have hmul : l.length * (s₀ + 10 * bSumSize l + 60) =
      l.length * (s₀ + 60) + 10 * l.length * bSumSize l := by
    rw [show s₀ + 10 * bSumSize l + 60 = (s₀ + 60) + 10 * bSumSize l by omega,
      Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm l.length 10]
  have h1100 : 10 * l.length * bSumSize l + 1000 * l.length * bSumSize l ≤
      1100 * l.length * bSumSize l := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  simp only [FregeAxiom.formula, BForm.bSize] at *
  clear hfwd hbwd; omega

/-- If some entry `i₀ < l.length` is provably equivalent to `⊥`, then `bBigAnd l ↔ ⊥`. -/
theorem dag_bBigAnd_has_bot {d s₀ : Nat} (l : List BForm) (i₀ : Nat) (hi₀ : i₀ < l.length)
    (hbot : DAGDerives d s₀ ((l.getD i₀ .top).iff .bot))
    (hd : bMaxDepth l + Nat.log2 l.length + 24 ≤ d) :
    DAGDerives d (s₀ + 600 * (Nat.log2 l.length + 2) * (bSumSize l + 1) + 500 * bSumSize l + 800)
      ((bBigAnd l).iff .bot) := by
  have hmem : l.getD i₀ .top ∈ l := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀, Option.getD_some]
    exact List.getElem_mem hi₀
  have hD := bDepth_bBigAnd_le l (bMaxDepth l) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hS := bSize_bBigAnd_le l
  have hDi := bDepth_le_bMaxDepth_of_mem hmem
  have hSi := bSize_le_bSumSize_of_mem hmem
  have hpr := dag_bBigAnd_proj (d := d) l (l.getD i₀ .top) hmem (by omega)
  have hmp := dag_iff_mp hbot (by simp only [BForm.bDepth]; omega)
  have hfwd := dag_syl hpr hmp (by simp only [BForm.bDepth]; omega)
  have hbwd := DAGDerives.ax (.axBotE (bBigAnd l)) (d := d) (s := (bBigAnd l).bSize + 2)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  refine (dag_iff_intro hfwd hbwd (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; clear hfwd hbwd hpr hmp; omega

/-- If every entry of `l` is provably equivalent to `⊥`, then `balOr l ↔ ⊥`. -/
theorem dag_balOr_all_bot {d s₀ : Nat} (l : List BForm)
    (hall : ∀ i < l.length, DAGDerives d s₀ ((l.getD i .bot).iff .bot))
    (hd : bMaxDepth l + Nat.log2 l.length + 24 ≤ d) :
    DAGDerives d (l.length * (s₀ + 60) + (2 * l.length + 1) * 200 + 120 * l.length * bSumSize l +
        100 * bSumSize l + 200)
      ((balOr l).iff .bot) := by
  have hD := bDepth_balOr_le l (bMaxDepth l) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hS := bSize_balOr_le l
  have hfwd := dag_balOr_elim l .bot (s₀ := s₀ + 10 * bSumSize l + 60)
    (fun i hi => by
      have hi_mem : l.getD i .bot ∈ l := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      have hSi := bSize_le_bSumSize_of_mem hi_mem
      have hDi := bDepth_le_bMaxDepth_of_mem hi_mem
      exact (dag_iff_mp (hall i hi) (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d)
        (by simp only [BForm.bSize]; omega))
    (by simp only [BForm.bDepth]; omega)
  have hbwd := DAGDerives.ax (.axBotE (balOr l)) (d := d) (s := (balOr l).bSize + 2)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  refine (dag_iff_intro hfwd hbwd (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  have hmul : l.length * (s₀ + 10 * bSumSize l + 60) =
      l.length * (s₀ + 60) + 10 * l.length * bSumSize l := by
    rw [show s₀ + 10 * bSumSize l + 60 = (s₀ + 60) + 10 * bSumSize l by omega,
      Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm l.length 10]
  have h120 : 10 * l.length * bSumSize l + 100 * l.length * bSumSize l ≤
      120 * l.length * bSumSize l := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  simp only [BForm.bSize]; clear hfwd hbwd; omega

/-- Unique-active-entry collapsing for `balOr`: if entry `i₀ < l.length` satisfies `l[i₀] ↔ T` and
all other entries `i ≠ i₀` satisfy `l[i] ↔ ⊥`, then `balOr l ↔ T`. -/
theorem dag_balOr_unique_entry {d s₀ : Nat} (l : List BForm) (T : BForm) (i₀ : Nat)
    (hi₀ : i₀ < l.length)
    (hact : DAGDerives d s₀ ((l.getD i₀ .bot).iff T))
    (hother : ∀ i < l.length, i ≠ i₀ → DAGDerives d s₀ ((l.getD i .bot).iff .bot))
    (hd : max T.bDepth (bMaxDepth l) + Nat.log2 l.length + 24 ≤ d) :
    DAGDerives d ((l.length + 1) * (s₀ + 400 * (bSumSize l + T.bSize) + 400) +
        (2 * l.length + 1) * (100 * T.bSize + 100) + 100 * l.length * bSumSize l +
        600 * (Nat.log2 l.length + 2) * (bSumSize l + 1))
      ((balOr l).iff T) := by
  have hD := bDepth_balOr_le l (bMaxDepth l) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hS := bSize_balOr_le l
  have hmem0 : l.getD i₀ .bot ∈ l := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀, Option.getD_some]
    exact List.getElem_mem hi₀
  have hD0 := bDepth_le_bMaxDepth_of_mem hmem0
  have hS0 := bSize_le_bSumSize_of_mem hmem0
  have hfwd := dag_balOr_elim l T (s₀ := s₀ + 200 * (bSumSize l + T.bSize) + 300)
    (fun i hi => by
      have hmi : l.getD i .bot ∈ l := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      have hDi := bDepth_le_bMaxDepth_of_mem hmi
      have hSi := bSize_le_bSumSize_of_mem hmi
      by_cases heq : i = i₀
      · subst heq
        exact (dag_iff_mp hact (by omega)).mono (Nat.le_refl d) (by omega)
      · have hmp := dag_iff_mp (hother i hi heq) (by simp only [BForm.bDepth]; omega)
        have hbotE := DAGDerives.ax (.axBotE T) (d := d) (s := T.bSize + 2)
          (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
          (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
        exact (dag_syl hmp hbotE (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d)
          (by simp only [BForm.bSize]; omega))
    (by omega)
  have hmpr := dag_iff_mpr hact (by omega)
  have hin := dag_balOr_intro (d := d) l (l.getD i₀ .bot) hmem0 (by omega)
  have hbwd := dag_syl hmpr hin (by omega)
  refine (dag_iff_intro hfwd hbwd (by omega)).mono (Nat.le_refl d) ?_
  have hmul : (l.length + 1) * (s₀ + 400 * (bSumSize l + T.bSize) + 400) =
      l.length * (s₀ + 400 * (bSumSize l + T.bSize) + 400) +
        (s₀ + 400 * (bSumSize l + T.bSize) + 400) := by
    rw [Nat.add_mul, Nat.one_mul]
  have hle_l : l.length * (s₀ + 200 * (bSumSize l + T.bSize) + 300) ≤
      l.length * (s₀ + 400 * (bSumSize l + T.bSize) + 400) :=
    Nat.mul_le_mul_left _ (by omega)
  have htail : (s₀ + 4 * ((l.getD i₀ .bot).bSize + T.bSize) + 8) +
      90 * (T.bSize + (l.getD i₀ .bot).bSize + (balOr l).bSize) + 130 +
      20 * ((balOr l).bSize + T.bSize) + 40 ≤
      s₀ + 400 * (bSumSize l + T.bSize) + 400 := by
    clear * - hS hS0; omega
  rw [hmul]
  have hcomb : ∀ (A A' B C D E E' : Nat), A ≤ A' → E ≤ E' →
      (A + B + C) + (E + D) ≤ (A' + E') + B + C + D := fun _ _ _ _ _ _ _ h1 h2 => by omega
  have hres := hcomb _ _
    ((2 * l.length + 1) * (100 * T.bSize + 100))
    (100 * l.length * bSumSize l)
    (600 * (Nat.log2 l.length + 2) * (bSumSize l + 1))
    _ _ hle_l htail
  calc _ = (l.length * (s₀ + 200 * (bSumSize l + T.bSize) + 300) +
              (2 * l.length + 1) * (100 * T.bSize + 100) + 100 * l.length * bSumSize l) +
            (((s₀ + 4 * ((l.getD i₀ .bot).bSize + T.bSize) + 8) +
                90 * (T.bSize + (l.getD i₀ .bot).bSize + (balOr l).bSize) + 130 +
                20 * ((balOr l).bSize + T.bSize) + 40) +
              600 * (Nat.log2 l.length + 2) * (bSumSize l + 1)) := by ac_rfl
    _ ≤ _ := hres

/-- Contextual negation congruence under guard `H`: `H → (A ↔ B)` ⇒ `H → (¬A ↔ ¬B)`. -/
theorem dag_cong_neg_under {d s₁ : Nat} {H A B : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (A.iff B)))
    (hd : max H.bDepth (max A.bDepth B.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (H.bSize + A.bSize + B.bSize) + 20)
      (.imp H (BForm.iff (.neg A) (.neg B))) := by
  let s : BSchema := .imp (.imp (.atom 0) (.iff (.atom 1) (.atom 2)))
    (.imp (.atom 0) (.iff (.neg (.atom 1)) (.neg (.atom 2))))
  have ⟨hbD, hbS⟩ := env_list3_bounds H A B
  have hS : 1 ≤ H.bSize + A.bSize + B.bSize := by have := H.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide) (by decide) [H, A, B] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (.imp H (A.iff B)) (.imp H (BForm.iff (.neg A) (.neg B)))) at ht
  refine (ht.mp h₁).mono (Nat.le_refl d) ?_
  simp only [BForm.iff, BForm.bSize, Nat.add_mul]; omega

/-- Contextual conjunction congruence under guard `H`:
`H → (A₁ ↔ A₂)` and `H → (B₁ ↔ B₂)` ⇒ `H → (A₁ ∧ B₁ ↔ A₂ ∧ B₂)`. -/
theorem dag_cong_and_under {d s₁ s₂ : Nat} {H A₁ A₂ B₁ B₂ : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (A₁.iff A₂)))
    (h₂ : DAGDerives d s₂ (.imp H (B₁.iff B₂)))
    (hd : max H.bDepth (max (max A₁.bDepth A₂.bDepth) (max B₁.bDepth B₂.bDepth)) + 64 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 2000) * (H.bSize + A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize) + 5000)
      (.imp H (BForm.iff (.and A₁ B₁) (.and A₂ B₂))) := by
  have h12 := dag_andI_under h₁ h₂ (by simp only [BForm.iff, BForm.bDepth]; omega)
  let s : BSchema := .imp (.and (.iff (.atom 0) (.atom 1)) (.iff (.atom 2) (.atom 3)))
    (.iff (.and (.atom 0) (.atom 2)) (.and (.atom 1) (.atom 3)))
  have ⟨hbD, hbS⟩ := env_list4_bounds A₁ A₂ B₁ B₂
  have hS : 1 ≤ A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize := by have := A₁.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide) (by decide) [A₁, A₂, B₁, B₂] _ _ d hS hbD hbS
    (by omega)
  change DAGDerives d _ (.imp (.and (A₁.iff A₂) (B₁.iff B₂)) (BForm.iff (.and A₁ B₁) (.and A₂ B₂))) at ht
  refine (dag_syl h12 ht (by simp only [BForm.iff, BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  have hc := Nat.mul_le_mul_left cDAGRule
    (show A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize ≤
      H.bSize + A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize by omega)
  simp only [BForm.iff, BForm.bSize, Nat.add_mul] at *
  clear h12 ht; omega

/-- Contextual disjunction congruence under guard `H`:
`H → (A₁ ↔ A₂)` and `H → (B₁ ↔ B₂)` ⇒ `H → (A₁ ∨ B₁ ↔ A₂ ∨ B₂)`. -/
theorem dag_cong_or_under {d s₁ s₂ : Nat} {H A₁ A₂ B₁ B₂ : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (A₁.iff A₂)))
    (h₂ : DAGDerives d s₂ (.imp H (B₁.iff B₂)))
    (hd : max H.bDepth (max (max A₁.bDepth A₂.bDepth) (max B₁.bDepth B₂.bDepth)) + 64 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 2000) * (H.bSize + A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize) + 5000)
      (.imp H (BForm.iff (.or A₁ B₁) (.or A₂ B₂))) := by
  have h12 := dag_andI_under h₁ h₂ (by simp only [BForm.iff, BForm.bDepth]; omega)
  let s : BSchema := .imp (.and (.iff (.atom 0) (.atom 1)) (.iff (.atom 2) (.atom 3)))
    (.iff (.or (.atom 0) (.atom 2)) (.or (.atom 1) (.atom 3)))
  have ⟨hbD, hbS⟩ := env_list4_bounds A₁ A₂ B₁ B₂
  have hS : 1 ≤ A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize := by have := A₁.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide) (by decide) [A₁, A₂, B₁, B₂] _ _ d hS hbD hbS
    (by omega)
  change DAGDerives d _ (.imp (.and (A₁.iff A₂) (B₁.iff B₂)) (BForm.iff (.or A₁ B₁) (.or A₂ B₂))) at ht
  refine (dag_syl h12 ht (by simp only [BForm.iff, BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  have hc := Nat.mul_le_mul_left cDAGRule
    (show A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize ≤
      H.bSize + A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize by omega)
  simp only [BForm.iff, BForm.bSize, Nat.add_mul] at *
  clear h12 ht; omega

private theorem cong_under_combine {X Y Z W C C' k₁ k₂ k₃ : Nat}
    (h1 : X = W) (h2 : Y ≤ Z + k₁) (h3 : C ≤ C') (hk : k₁ + k₂ ≤ k₃) :
    X + Y + C + k₂ ≤ W + Z + C' + k₃ := by omega

/-- Contextual conjunction congruence under guard `H`: pointwise `H → (l₁[i] ↔ l₂[i])` lifts to
`H → (bBigAnd l₁ ↔ bBigAnd l₂)` in logarithmic depth and additive polynomial size. -/
theorem dag_cong_bBigAnd_under {d s₀ : Nat} {H : BForm} {l₁ l₂ : List BForm}
    (hlen : l₁.length = l₂.length)
    (hall : ∀ i < l₁.length, DAGDerives d s₀ (.imp H ((l₁.getD i .top).iff (l₂.getD i .top))))
    (hd : max H.bDepth (max (bMaxDepth l₁) (bMaxDepth l₂) + Nat.log2 l₁.length + 1) + 66 ≤ d) :
    DAGDerives d (2 * l₁.length * (s₀ + 600 * (Nat.log2 l₁.length + 2) * (bSumSize l₁ + bSumSize l₂ + 2) +
          (cDAGRule + 200) * (H.bSize + 3 * (bSumSize l₁ + bSumSize l₂) + 4)) +
        12000 * (2 * l₁.length + 1) * (H.bSize + 3 * (bSumSize l₁ + bSumSize l₂) + 4) +
        4000 * l₁.length * (bSumSize l₁ + bSumSize l₂) + 8000)
      (.imp H ((bBigAnd l₁).iff (bBigAnd l₂))) := by
  have hD1 := bDepth_bBigAnd_le l₁ (bMaxDepth l₁) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hD2 := bDepth_bBigAnd_le l₂ (bMaxDepth l₂) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hS1 := bSize_bBigAnd_le l₁; have hS2 := bSize_bBigAnd_le l₂
  let M := H.bSize + 3 * (bSumSize l₁ + bSumSize l₂) + 4
  let sBit := s₀ + 600 * (Nat.log2 l₁.length + 2) * (bSumSize l₁ + bSumSize l₂ + 2) +
    (cDAGRule + 200) * M
  have hdir : ∀ (a b : List BForm) (flip : Bool), a.length = b.length →
      bMaxDepth a ≤ max (bMaxDepth l₁) (bMaxDepth l₂) →
      bMaxDepth b ≤ max (bMaxDepth l₁) (bMaxDepth l₂) →
      bSumSize a + bSumSize b = bSumSize l₁ + bSumSize l₂ →
      a.length = l₁.length →
      (∀ i < a.length, DAGDerives d s₀ (.imp H (if flip then (b.getD i .top).iff (a.getD i .top)
        else (a.getD i .top).iff (b.getD i .top)))) →
      DAGDerives d (l₁.length * sBit + (2 * l₁.length + 1) * (1000 * M + 2000) +
          1000 * l₁.length * (bSumSize l₁ + bSumSize l₂) + 700 * (3 * M) + 1000)
        (.imp H (.imp (bBigAnd a) (bBigAnd b))) := fun a b flip hab hDa hDb hSab haL hpt => by
    have hDa_big := bDepth_bBigAnd_le a (bMaxDepth a) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hDb_big := bDepth_bBigAnd_le b (bMaxDepth b) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    rw [haL] at hDa_big
    rw [← hab, haL] at hDb_big
    have hSa_big := bSize_bBigAnd_le a; have hSb_big := bSize_bBigAnd_le b
    let sFwd : BSchema := .imp (.imp (.atom 0) (.iff (.atom 1) (.atom 2)))
      (.imp (.imp (.atom 3) (.atom 1)) (.imp (.and (.atom 0) (.atom 3)) (.atom 2)))
    let sBwd : BSchema := .imp (.imp (.atom 0) (.iff (.atom 2) (.atom 1)))
      (.imp (.imp (.atom 3) (.atom 1)) (.imp (.and (.atom 0) (.atom 3)) (.atom 2)))
    have hbody := dag_bBigAnd_intro (d := d) (.and H (bBigAnd a)) b (s₀ := sBit)
      (fun i hi => by
        have hia : i < a.length := by omega
        have hma : a.getD i .top ∈ a := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia, Option.getD_some]
          exact List.getElem_mem hia
        have hmb : b.getD i .top ∈ b := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact List.getElem_mem hi
        have hDai := bDepth_le_bMaxDepth_of_mem hma; have hDbi := bDepth_le_bMaxDepth_of_mem hmb
        have hSai := bSize_le_bSumSize_of_mem hma; have hSbi := bSize_le_bSumSize_of_mem hmb
        have hpr := dag_bBigAnd_proj (d := d) a (a.getD i .top) hma (by rw [haL]; omega)
        have hiff := hpt i hia
        have ⟨hbD, hbS⟩ := env_list4_bounds H (a.getD i .top) (b.getD i .top) (bBigAnd a)
        have hSp : 1 ≤ H.bSize + (a.getD i .top).bSize + (b.getD i .top).bSize + (bBigAnd a).bSize := by
          have := H.bSize_pos; omega
        have hS_le : H.bSize + (a.getD i .top).bSize + (b.getD i .top).bSize + (bBigAnd a).bSize ≤ M := by
          dsimp only [M]; omega
        have hc := Nat.mul_le_mul_left cDAGRule hS_le
        have hpr_le : 600 * (Nat.log2 a.length + 2) * (bSumSize a + 1) ≤
            600 * (Nat.log2 l₁.length + 2) * (bSumSize l₁ + bSumSize l₂ + 2) := by
          rw [haL]; exact Nat.mul_le_mul_left _ (by omega)
        cases flip with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hiff
            have hrl := dag_rule4 sFwd rfl (by decide) (by decide) (by decide)
              [H, a.getD i .top, b.getD i .top, bBigAnd a] _ _ d hSp hbD hbS (by omega)
            change DAGDerives d _ (.imp (.imp H ((a.getD i .top).iff (b.getD i .top)))
              (.imp (.imp (bBigAnd a) (a.getD i .top)) (.imp (.and H (bBigAnd a)) (b.getD i .top)))) at hrl
            refine ((hrl.mp hiff).mp hpr).mono (Nat.le_refl d) ?_
            dsimp only [sBit, M] at *; simp only [BForm.bSize, Nat.add_mul] at *
            clear hrl hiff hpr; omega
        | true =>
            simp only [↓reduceIte] at hiff
            have hrl := dag_rule4 sBwd rfl (by decide) (by decide) (by decide)
              [H, a.getD i .top, b.getD i .top, bBigAnd a] _ _ d hSp hbD hbS (by omega)
            change DAGDerives d _ (.imp (.imp H ((b.getD i .top).iff (a.getD i .top)))
              (.imp (.imp (bBigAnd a) (a.getD i .top)) (.imp (.and H (bBigAnd a)) (b.getD i .top)))) at hrl
            refine ((hrl.mp hiff).mp hpr).mono (Nat.le_refl d) ?_
            dsimp only [sBit, M] at *; simp only [BForm.bSize, Nat.add_mul] at *
            clear hrl hiff hpr; omega)
      (by rw [← hab, haL]; simp only [BForm.bDepth]; omega)
    have hcur := dag_curry hbody (by omega)
    refine hcur.mono (Nat.le_refl d) ?_
    have hbL : b.length = l₁.length := by omega
    rw [hbL]
    have h1 : (2 * l₁.length + 1) * (1000 * (BForm.and H (bBigAnd a)).bSize + 2000) ≤
        (2 * l₁.length + 1) * (1000 * M + 2000) :=
      Nat.mul_le_mul_left _ (by dsimp only [M]; simp only [BForm.bSize]; omega)
    have h2 : 1000 * l₁.length * bSumSize b ≤ 1000 * l₁.length * (bSumSize l₁ + bSumSize l₂) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : H.bSize + (bBigAnd a).bSize + (bBigAnd b).bSize ≤ 3 * M := by dsimp only [M]; omega
    clear hbody hcur; omega
  have h12 := hdir l₁ l₂ false hlen (Nat.le_max_left _ _) (Nat.le_max_right _ _) rfl rfl hall
  have h21 := hdir l₂ l₁ true hlen.symm (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    (Nat.add_comm _ _) hlen.symm (fun i hi => hall i (by omega))
  rw [← hlen] at hD2
  refine (dag_andI_under h12 h21 (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  clear h12 h21 hdir
  have h2s : l₁.length * sBit + l₁.length * sBit = 2 * l₁.length * sBit := by
    rw [← Nat.two_mul, Nat.mul_assoc]
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hc : M ≤ (2 * l₁.length + 1) * M := Nat.le_mul_of_pos_left M (by omega)
  have h1 : 1000 * M + 2000 ≤ 2000 * M := by dsimp only [M]; omega
  have ha : (2 * l₁.length + 1) * (1000 * M + 2000) ≤ 2000 * (2 * l₁.length + 1) * M := by
    calc (2 * l₁.length + 1) * (1000 * M + 2000)
        ≤ (2 * l₁.length + 1) * (2000 * M) := Nat.mul_le_mul_left _ h1
      _ = 2000 * (2 * l₁.length + 1) * M := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
  have hb : 420 * (H.bSize + ((bBigAnd l₁).imp (bBigAnd l₂)).bSize +
      ((bBigAnd l₂).imp (bBigAnd l₁)).bSize) + 700 * (3 * M) + 700 * (3 * M) ≤
      8000 * (2 * l₁.length + 1) * M + 5000 := by
    have h0 : H.bSize + (bBigAnd l₁).bSize + (bBigAnd l₂).bSize ≤ M := by dsimp only [M]; omega
    have h0' : 420 * (H.bSize + ((bBigAnd l₁).imp (bBigAnd l₂)).bSize +
        ((bBigAnd l₂).imp (bBigAnd l₁)).bSize) + 700 * (3 * M) + 700 * (3 * M) ≤
        8000 * M + 5000 := by
      have har : ∀ (sH s1 s2 m : Nat), sH + s1 + s2 ≤ m →
          420 * (sH + (s1 + s2 + 1) + (s2 + s1 + 1)) + 700 * (3 * m) + 700 * (3 * m) ≤
          8000 * m + 5000 := fun _ _ _ _ h => by omega
      simpa only [BForm.bSize] using har H.bSize (bBigAnd l₁).bSize (bBigAnd l₂).bSize M h0
    have hd1 : 8000 * M ≤ 8000 * (2 * l₁.length + 1) * M := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 8000 hc
    exact Nat.le_trans h0' (Nat.add_le_add_right hd1 5000)
  have h4000 : 1000 * l₁.length * (bSumSize l₁ + bSumSize l₂) +
      1000 * l₁.length * (bSumSize l₁ + bSumSize l₂) ≤
      4000 * l₁.length * (bSumSize l₁ + bSumSize l₂) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have h12000 : 2000 * (2 * l₁.length + 1) * M + 2000 * (2 * l₁.length + 1) * M +
      8000 * (2 * l₁.length + 1) * M ≤ 12000 * (2 * l₁.length + 1) * M := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  have hB : (2 * l₁.length + 1) * (1000 * M + 2000) + (2 * l₁.length + 1) * (1000 * M + 2000) +
      (420 * (H.bSize + ((bBigAnd l₁).imp (bBigAnd l₂)).bSize +
        ((bBigAnd l₂).imp (bBigAnd l₁)).bSize) + 700 * (3 * M) + 700 * (3 * M)) ≤
      12000 * (2 * l₁.length + 1) * M + 5000 :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add ha ha) hb)
      (by have h := h12000; rw [← Nat.add_assoc]; exact Nat.add_le_add_right h 5000)
  have hres := cong_under_combine h2s hB h4000 (k₂ := 1000 + 1000 + 520) (k₃ := 8000) (by decide)
  change _ ≤ 2 * l₁.length * sBit + 12000 * (2 * l₁.length + 1) * M +
    4000 * l₁.length * (bSumSize l₁ + bSumSize l₂) + 8000
  calc _ = (l₁.length * sBit + l₁.length * sBit) +
            ((2 * l₁.length + 1) * (1000 * M + 2000) + (2 * l₁.length + 1) * (1000 * M + 2000) +
              (420 * (H.bSize + ((bBigAnd l₁).imp (bBigAnd l₂)).bSize +
                ((bBigAnd l₂).imp (bBigAnd l₁)).bSize) + 700 * (3 * M) + 700 * (3 * M))) +
            (1000 * l₁.length * (bSumSize l₁ + bSumSize l₂) +
              1000 * l₁.length * (bSumSize l₁ + bSumSize l₂)) + (1000 + 1000 + 520) := by ac_rfl
    _ ≤ _ := hres

/-- Contextual disjunction congruence under guard `H`: pointwise `H → (l₁[i] ↔ l₂[i])` lifts to
`H → (balOr l₁ ↔ balOr l₂)` in logarithmic depth and additive polynomial size. -/
theorem dag_cong_balOr_under {d s₀ : Nat} {H : BForm} {l₁ l₂ : List BForm}
    (hlen : l₁.length = l₂.length)
    (hall : ∀ i < l₁.length, DAGDerives d s₀ (.imp H ((l₁.getD i .bot).iff (l₂.getD i .bot))))
    (hd : max H.bDepth (max (bMaxDepth l₁) (bMaxDepth l₂) + Nat.log2 l₁.length + 2) + 66 ≤ d) :
    DAGDerives d (2 * l₁.length * (s₀ + 600 * (Nat.log2 l₁.length + 2) * (bSumSize l₁ + bSumSize l₂ + 2) +
          (cDAGRule + 200) * (H.bSize + 3 * (bSumSize l₁ + bSumSize l₂) + 4)) +
        20000 * (2 * l₁.length + 1) * (H.bSize + 3 * (bSumSize l₁ + bSumSize l₂) + 4) +
        4000 * l₁.length * (bSumSize l₁ + bSumSize l₂) + 12000)
      (.imp H ((balOr l₁).iff (balOr l₂))) := by
  have hD1 := bDepth_balOr_le l₁ (bMaxDepth l₁) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hD2 := bDepth_balOr_le l₂ (bMaxDepth l₂) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hS1 := bSize_balOr_le l₁; have hS2 := bSize_balOr_le l₂
  let M := H.bSize + 3 * (bSumSize l₁ + bSumSize l₂) + 4
  let sBit := s₀ + 600 * (Nat.log2 l₁.length + 2) * (bSumSize l₁ + bSumSize l₂ + 2) +
    (cDAGRule + 200) * M
  have hdir : ∀ (a b : List BForm) (flip : Bool), a.length = b.length →
      bMaxDepth a ≤ max (bMaxDepth l₁) (bMaxDepth l₂) →
      bMaxDepth b ≤ max (bMaxDepth l₁) (bMaxDepth l₂) →
      bSumSize a + bSumSize b = bSumSize l₁ + bSumSize l₂ →
      a.length = l₁.length →
      (∀ i < a.length, DAGDerives d s₀ (.imp H (if flip then (b.getD i .bot).iff (a.getD i .bot)
        else (a.getD i .bot).iff (b.getD i .bot)))) →
      DAGDerives d (l₁.length * sBit + (2 * l₁.length + 1) * (100 * M + 100) +
          100 * l₁.length * (bSumSize l₁ + bSumSize l₂) + 2410 * (3 * M) + 3220)
        (.imp H (.imp (balOr a) (balOr b))) := fun a b flip hab hDa hDb hSab haL hpt => by
    have hDa_big := bDepth_balOr_le a (bMaxDepth a) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hDb_big := bDepth_balOr_le b (bMaxDepth b) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    rw [haL] at hDa_big
    rw [← hab, haL] at hDb_big
    have hSa_big := bSize_balOr_le a; have hSb_big := bSize_balOr_le b
    let sFwd : BSchema := .imp (.imp (.atom 0) (.iff (.atom 1) (.atom 2)))
      (.imp (.imp (.atom 2) (.atom 3)) (.imp (.atom 1) (.imp (.atom 0) (.atom 3))))
    let sBwd : BSchema := .imp (.imp (.atom 0) (.iff (.atom 2) (.atom 1)))
      (.imp (.imp (.atom 2) (.atom 3)) (.imp (.atom 1) (.imp (.atom 0) (.atom 3))))
    have hbody := dag_balOr_elim (d := d) a (.imp H (balOr b)) (s₀ := sBit)
      (fun i hi => by
        have hib : i < b.length := by omega
        have hma : a.getD i .bot ∈ a := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact List.getElem_mem hi
        have hmb : b.getD i .bot ∈ b := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hib, Option.getD_some]
          exact List.getElem_mem hib
        have hDai := bDepth_le_bMaxDepth_of_mem hma; have hDbi := bDepth_le_bMaxDepth_of_mem hmb
        have hSai := bSize_le_bSumSize_of_mem hma; have hSbi := bSize_le_bSumSize_of_mem hmb
        have hin := dag_balOr_intro (d := d) b (b.getD i .bot) hmb (by rw [← hab, haL]; omega)
        have hiff := hpt i hi
        have ⟨hbD, hbS⟩ := env_list4_bounds H (a.getD i .bot) (b.getD i .bot) (balOr b)
        have hSp : 1 ≤ H.bSize + (a.getD i .bot).bSize + (b.getD i .bot).bSize + (balOr b).bSize := by
          have := H.bSize_pos; omega
        have hS_le : H.bSize + (a.getD i .bot).bSize + (b.getD i .bot).bSize + (balOr b).bSize ≤ M := by
          dsimp only [M]; omega
        have hc := Nat.mul_le_mul_left cDAGRule hS_le
        have hin_le : 600 * (Nat.log2 b.length + 2) * (bSumSize b + 1) ≤
            600 * (Nat.log2 l₁.length + 2) * (bSumSize l₁ + bSumSize l₂ + 2) := by
          rw [← hab, haL]; exact Nat.mul_le_mul_left _ (by omega)
        cases flip with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hiff
            have hrl := dag_rule4 sFwd rfl (by decide) (by decide) (by decide)
              [H, a.getD i .bot, b.getD i .bot, balOr b] _ _ d hSp hbD hbS (by omega)
            change DAGDerives d _ (.imp (.imp H ((a.getD i .bot).iff (b.getD i .bot)))
              (.imp (.imp (b.getD i .bot) (balOr b)) (.imp (a.getD i .bot) (.imp H (balOr b))))) at hrl
            refine ((hrl.mp hiff).mp hin).mono (Nat.le_refl d) ?_
            dsimp only [sBit, M] at *; simp only [BForm.bSize, Nat.add_mul] at *
            clear hrl hiff hin; omega
        | true =>
            simp only [↓reduceIte] at hiff
            have hrl := dag_rule4 sBwd rfl (by decide) (by decide) (by decide)
              [H, a.getD i .bot, b.getD i .bot, balOr b] _ _ d hSp hbD hbS (by omega)
            change DAGDerives d _ (.imp (.imp H ((b.getD i .bot).iff (a.getD i .bot)))
              (.imp (.imp (b.getD i .bot) (balOr b)) (.imp (a.getD i .bot) (.imp H (balOr b))))) at hrl
            refine ((hrl.mp hiff).mp hin).mono (Nat.le_refl d) ?_
            dsimp only [sBit, M] at *; simp only [BForm.bSize, Nat.add_mul] at *
            clear hrl hiff hin; omega)
      (by rw [haL]; simp only [BForm.bDepth]; omega)
    have hfl := dag_flip hbody (by omega)
    refine hfl.mono (Nat.le_refl d) ?_
    rw [haL]
    have h1 : (2 * l₁.length + 1) * (100 * (BForm.imp H (balOr b)).bSize + 100) ≤
        (2 * l₁.length + 1) * (100 * M + 100) :=
      Nat.mul_le_mul_left _ (by dsimp only [M]; simp only [BForm.bSize]; omega)
    have h2 : 100 * l₁.length * bSumSize a ≤ 100 * l₁.length * (bSumSize l₁ + bSumSize l₂) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : (balOr a).bSize + H.bSize + (balOr b).bSize ≤ 3 * M := by dsimp only [M]; omega
    clear hbody hfl; omega
  have h12 := hdir l₁ l₂ false hlen (Nat.le_max_left _ _) (Nat.le_max_right _ _) rfl rfl hall
  have h21 := hdir l₂ l₁ true hlen.symm (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    (Nat.add_comm _ _) hlen.symm (fun i hi => hall i (by omega))
  rw [← hlen] at hD2
  refine (dag_andI_under h12 h21 (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  clear h12 h21 hdir
  have h2s : l₁.length * sBit + l₁.length * sBit = 2 * l₁.length * sBit := by
    rw [← Nat.two_mul, Nat.mul_assoc]
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hc : M ≤ (2 * l₁.length + 1) * M := Nat.le_mul_of_pos_left M (by omega)
  have h1 : 100 * M + 100 ≤ 200 * M := by omega
  have ha : (2 * l₁.length + 1) * (100 * M + 100) ≤ 200 * (2 * l₁.length + 1) * M := by
    calc (2 * l₁.length + 1) * (100 * M + 100)
        ≤ (2 * l₁.length + 1) * (200 * M) := Nat.mul_le_mul_left _ h1
      _ = 200 * (2 * l₁.length + 1) * M := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
  have hb : 420 * (H.bSize + ((balOr l₁).imp (balOr l₂)).bSize +
      ((balOr l₂).imp (balOr l₁)).bSize) + 2410 * (3 * M) + 2410 * (3 * M) ≤
      19000 * (2 * l₁.length + 1) * M + 2000 := by
    have h0 : H.bSize + (balOr l₁).bSize + (balOr l₂).bSize ≤ M := by dsimp only [M]; omega
    have h0' : 420 * (H.bSize + ((balOr l₁).imp (balOr l₂)).bSize +
        ((balOr l₂).imp (balOr l₁)).bSize) + 2410 * (3 * M) + 2410 * (3 * M) ≤
        19000 * M + 2000 := by
      have har : ∀ (sH s1 s2 m : Nat), sH + s1 + s2 ≤ m →
          420 * (sH + (s1 + s2 + 1) + (s2 + s1 + 1)) + 2410 * (3 * m) + 2410 * (3 * m) ≤
          19000 * m + 2000 := fun _ _ _ _ h => by omega
      simpa only [BForm.bSize] using har H.bSize (balOr l₁).bSize (balOr l₂).bSize M h0
    have hd1 : 19000 * M ≤ 19000 * (2 * l₁.length + 1) * M := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 19000 hc
    exact Nat.le_trans h0' (Nat.add_le_add_right hd1 2000)
  have h4000 : 100 * l₁.length * (bSumSize l₁ + bSumSize l₂) +
      100 * l₁.length * (bSumSize l₁ + bSumSize l₂) ≤
      4000 * l₁.length * (bSumSize l₁ + bSumSize l₂) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have h20000 : 200 * (2 * l₁.length + 1) * M + 200 * (2 * l₁.length + 1) * M +
      19000 * (2 * l₁.length + 1) * M ≤ 20000 * (2 * l₁.length + 1) * M := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have hB : (2 * l₁.length + 1) * (100 * M + 100) + (2 * l₁.length + 1) * (100 * M + 100) +
      (420 * (H.bSize + ((balOr l₁).imp (balOr l₂)).bSize +
        ((balOr l₂).imp (balOr l₁)).bSize) + 2410 * (3 * M) + 2410 * (3 * M)) ≤
      20000 * (2 * l₁.length + 1) * M + 2000 :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add ha ha) hb)
      (by have h := h20000; rw [← Nat.add_assoc]; exact Nat.add_le_add_right h 2000)
  have hres := cong_under_combine h2s hB h4000 (k₂ := 3220 + 3220 + 520) (k₃ := 12000) (by decide)
  change _ ≤ 2 * l₁.length * sBit + 20000 * (2 * l₁.length + 1) * M +
    4000 * l₁.length * (bSumSize l₁ + bSumSize l₂) + 12000
  calc _ = (l₁.length * sBit + l₁.length * sBit) +
            ((2 * l₁.length + 1) * (100 * M + 100) + (2 * l₁.length + 1) * (100 * M + 100) +
              (420 * (H.bSize + ((balOr l₁).imp (balOr l₂)).bSize +
                ((balOr l₂).imp (balOr l₁)).bSize) + 2410 * (3 * M) + 2410 * (3 * M))) +
            (100 * l₁.length * (bSumSize l₁ + bSumSize l₂) +
              100 * l₁.length * (bSumSize l₁ + bSumSize l₂)) + (3220 + 3220 + 520) := by ac_rfl
    _ ≤ _ := hres

end PNP.VNC1ToFregeTranslation
