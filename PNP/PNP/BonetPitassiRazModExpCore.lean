/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FregeTreeAndDepthCore

/-!
# Polynomial-Size Frege Proofs of Binary Modular Arithmetic and Modular Exponentiation Commutativity

This module constructs an explicit, choice-free (`[propext, Quot.sound]`) polynomial-size DAG Frege
core library for fixed-width binary integer arithmetic, carry-save compressors and forests, and
`ℤ / 2^W ℤ` additive and carry-save laws for Bonet–Pitassi–Raz (2000) and Krajíček–Pudlák (1998).

## Main Components

1. **Additive DAG Frege Combinators and Kalmár Truth-Table Completeness (`Section 1`):**
   - `dagMP`, `FDerives Γ φ S`, and strictly additive Hilbert combinators (`fderives_syl`,
     `fderives_mp`, `fderives_andI`, `fderives_caseSplit`, `fderives_iff_*`, `fderives_cong_*`).
   - Constructive Kalmár evaluation `fderives_kalmar` and `fproves_of_taut` / `fproves_of_taut7`:
     any tautological template over `m` propositional atoms yields a `DAGFregeProof` of size
     `O(2 ^ m * |T| * M)` under any formula substitution `σ` of maximum size `M`.
2. **Fixed-Width Binary Vectors, Carry-Save Forests, and Additive Frege Laws (`Section 2`):**
   - `BVec W := Fin W → BForm` with `O(W * M)` addition `addVecW`, subtraction `subVecW`,
     equality `eqVec`, order `ltVec` / `leVec`, `3-to-2` / `4-to-2` carry-save compressors
     `csa32W`/`csa42W`, binary-counter carry-save forest `CSAForest`, iterated sum `sumVecsW`,
     and polynomial-size multiplication `mulVecW`.
   - Polynomial-size Frege vector equivalence `FVecEq` and proofs of `addVecW` congruence,
     commutativity, zero identities, cancellation, `3-to-2` carry-save correctness
     (`frege_csa32W_eq`), and associativity (`frege_addVecW_assoc`).
-/

set_option maxHeartbeats 1600000

namespace PNP.BonetPitassiRazModExpCore

open PNP.FregeTreeAndDepth

/-! ## Section 1: Additive DAG Frege Combinators and Kalmár Truth-Table Completeness -/

/-- Direct DAG Modus Ponens combining `π₁ : DAGFregeProof (φ → ψ)` and `π₂ : DAGFregeProof φ`
with exact additive size `π₁.dagSize + π₂.dagSize + ψ.bSize`. -/
def dagMP {φ ψ : BForm} (π₁ : DAGFregeProof (.imp φ ψ)) (π₂ : DAGFregeProof φ) :
    DAGFregeProof ψ :=
  let off := π₁.steps.length
  let idx₁ := off - 1
  let idx₂ := off + π₂.steps.length - 1
  let prefixSteps := π₁.steps ++ π₂.steps.map (DAGStep.shift off)
  let hvPrefix : DAGStepsValid prefixSteps :=
    dagStepsValid_append_shift π₁.steps π₂.steps π₁.valid π₂.valid
  have hpos₁ : 0 < π₁.steps.length := list_length_pos_of_ne_nil π₁.nonempty
  have hpos₂ : 0 < π₂.steps.length := list_length_pos_of_ne_nil π₂.nonempty
  have h1 : (prefixSteps.map DAGStep.formula)[idx₁]? = some (.imp φ ψ) := by
    dsimp only [prefixSteps, idx₁, off]
    rw [List.map_append, List.getElem?_append_left (by simp; omega)]
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map]
    rw [← List.getLast_eq_getElem π₁.nonempty, π₁.concl_eq]
  have h2 : (prefixSteps.map DAGStep.formula)[idx₂]? = some φ := by
    dsimp only [prefixSteps, idx₂, off]
    rw [List.map_append, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map, List.map_map]
    have hsub : π₁.steps.length + π₂.steps.length - 1 - π₁.steps.length =
        π₂.steps.length - 1 := by omega
    rw [hsub, List.getElem?_eq_getElem (by simp; omega), List.getElem_map]
    simp only [Function.comp_apply, DAGStep.shift_formula]
    rw [← List.getLast_eq_getElem π₂.nonempty, π₂.concl_eq]
  have hmp : (DAGStep.mp idx₁ idx₂ ψ).isValid (prefixSteps.map DAGStep.formula) = true := by
    dsimp only [DAGStep.isValid]
    rw [h1, h2]
    simp
  { steps := prefixSteps ++ [.mp idx₁ idx₂ ψ]
    nonempty := by simp
    valid := dagStepsValid_snoc prefixSteps (.mp idx₁ idx₂ ψ) hvPrefix hmp
    concl_eq := by simp [DAGStep.formula] }

/-- Exact additive size equation for `dagMP`. -/
theorem dagMP_size {φ ψ : BForm} (π₁ : DAGFregeProof (.imp φ ψ)) (π₂ : DAGFregeProof φ) :
    (dagMP π₁ π₂).dagSize = π₁.dagSize + π₂.dagSize + ψ.bSize := by
  dsimp only [dagMP, DAGFregeProof.dagSize, DAGFregeProof.lines]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, DAGStep.formula]
  have hshift :
      List.map BForm.bSize (List.map DAGStep.formula
        (List.map (DAGStep.shift π₁.steps.length) π₂.steps)) =
      List.map BForm.bSize (List.map DAGStep.formula π₂.steps) := by
    rw [List.map_map, List.map_map, List.map_map]
    apply List.map_congr_left
    intro s _
    simp [DAGStep.shift_formula]
  rw [hshift]
  omega

/-- Single-axiom DAG Frege proof. -/
def dagAx (a : FregeAxiom) : DAGFregeProof a.formula :=
  treeToDAGFrege (.ax a)

/-- Exact size of `dagAx`. -/
theorem dagAx_size (a : FregeAxiom) : (dagAx a).dagSize = a.formula.bSize := by
  dsimp only [dagAx]
  rw [treeToDAGFrege_size]
  rfl

/-- Unconditional budgeted DAG Frege provability: `∃ π : DAGFregeProof φ, π.dagSize ≤ S`. -/
def FProves (φ : BForm) (S : Nat) : Prop :=
  ∃ π : DAGFregeProof φ, π.dagSize ≤ S

/-- Hypothetical budgeted DAG Frege derivability: `∃ π : DAGFregeProof (Γ → φ), π.dagSize ≤ S`. -/
def FDerives (Γ φ : BForm) (S : Nat) : Prop :=
  FProves (.imp Γ φ) S

/-- Monotonicity of `FProves` in the size budget. -/
theorem FProves.mono {φ : BForm} {S₁ S₂ : Nat} (h : FProves φ S₁) (hle : S₁ ≤ S₂) :
    FProves φ S₂ := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨π, Nat.le_trans hπ hle⟩

/-- Monotonicity of `FDerives` in the size budget. -/
theorem FDerives.mono {Γ φ : BForm} {S₁ S₂ : Nat} (h : FDerives Γ φ S₁) (hle : S₁ ≤ S₂) :
    FDerives Γ φ S₂ :=
  FProves.mono h hle

/-- Modus Ponens for `FProves`. -/
theorem fproves_mp {φ ψ : BForm} {S₁ S₂ : Nat}
    (h₁ : FProves (.imp φ ψ) S₁) (h₂ : FProves φ S₂) :
    FProves ψ (S₁ + S₂ + ψ.bSize) := by
  obtain ⟨π₁, hπ₁⟩ := h₁
  obtain ⟨π₂, hπ₂⟩ := h₂
  refine ⟨dagMP π₁ π₂, ?_⟩
  rw [dagMP_size]
  omega

/-- Embed a `TreeFregeProof` into `FProves`. -/
theorem fproves_of_tree {φ : BForm} (π : TreeFregeProof φ) : FProves φ π.treeSize :=
  ⟨treeToDAGFrege π, Nat.le_of_eq (treeToDAGFrege_size π)⟩

/-- Embed a Hilbert axiom into `FProves`. -/
theorem fproves_ax (a : FregeAxiom) : FProves a.formula a.formula.bSize :=
  ⟨dagAx a, Nat.le_of_eq (dagAx_size a)⟩

/-- Weakening: from `⊢ ψ` derive `Γ ⊢ ψ`. -/
theorem fderives_weaken (Γ : BForm) {ψ : BForm} {S : Nat} (h : FProves ψ S) :
    FDerives Γ ψ (S + 2 * Γ.bSize + 3 * ψ.bSize + 3) := by
  have hK := fproves_ax (.axK ψ Γ)
  have hm := fproves_mp hK h
  exact hm.mono (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

/-- Identity: `Γ ⊢ Γ`. -/
theorem fderives_id (Γ : BForm) : FDerives Γ Γ (25 * Γ.bSize + 20) :=
  (fproves_of_tree (tfId Γ)).mono (tfId_size Γ)

/-- Modus Ponens under shared context `Γ`: strictly additive in `S₁ + S₂`. -/
theorem fderives_mp {Γ φ ψ : BForm} {S₁ S₂ : Nat}
    (h₁ : FDerives Γ (.imp φ ψ) S₁) (h₂ : FDerives Γ φ S₂) :
    FDerives Γ ψ (S₁ + S₂ + 6 * Γ.bSize + 4 * φ.bSize + 4 * ψ.bSize + 10) := by
  have hS := fproves_ax (.axS Γ φ ψ)
  have h1 := fproves_mp hS h₁
  have h2 := fproves_mp h1 h₂
  exact h2.mono (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

/-- Syllogism (cut): from `⊢ A → B` and `⊢ B → C`, derive `⊢ A → C` additively. -/
theorem fderives_syl {A B C : BForm} {S₁ S₂ : Nat}
    (h₁ : FDerives A B S₁) (h₂ : FDerives B C S₂) :
    FDerives A C (S₁ + S₂ + 10 * A.bSize + 8 * B.bSize + 8 * C.bSize + 20) := by
  have hw := fderives_weaken A h₂
  have hm := fderives_mp hw h₁
  exact hm.mono (by dsimp only [BForm.bSize]; omega)

/-- Conjunction introduction under `Γ`: strictly additive. -/
theorem fderives_andI {Γ φ ψ : BForm} {S₁ S₂ : Nat}
    (h₁ : FDerives Γ φ S₁) (h₂ : FDerives Γ ψ S₂) :
    FDerives Γ (.and φ ψ) (S₁ + S₂ + 20 * Γ.bSize + 24 * φ.bSize + 24 * ψ.bSize + 50) := by
  have hA := fderives_weaken Γ (fproves_ax (.axAndI φ ψ))
  have h1 := fderives_mp hA h₁
  have h2 := fderives_mp h1 h₂
  exact h2.mono (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

/-- Conjunction left elimination under `Γ`. -/
theorem fderives_andEL {Γ φ ψ : BForm} {S : Nat} (h : FDerives Γ (.and φ ψ) S) :
    FDerives Γ φ (S + 10 * Γ.bSize + 18 * φ.bSize + 10 * ψ.bSize + 30) :=
  (fderives_syl h (fproves_ax (.axAndEL φ ψ))).mono
    (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

/-- Conjunction right elimination under `Γ`. -/
theorem fderives_andER {Γ φ ψ : BForm} {S : Nat} (h : FDerives Γ (.and φ ψ) S) :
    FDerives Γ ψ (S + 10 * Γ.bSize + 10 * φ.bSize + 18 * ψ.bSize + 30) :=
  (fderives_syl h (fproves_ax (.axAndER φ ψ))).mono
    (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

/-- Currying schema `⊢ ((A ∧ B) → C) → (A → (B → C))`. -/
private def tfCurrySchema (A B C : BForm) :
    TreeFregeProof (.imp (.imp (.and A B) C) (.imp A (.imp B C))) :=
  let h1 : TreeFregeProof (.imp (.and (.and (.imp (.and A B) C) A) B) (.imp (.and A B) C)) :=
    tfSyl (.ax (.axAndEL _ _)) (.ax (.axAndEL _ _))
  let h2 : TreeFregeProof (.imp (.and (.and (.imp (.and A B) C) A) B) (.and A B)) :=
    tfAndI_under (tfSyl (.ax (.axAndEL _ _)) (.ax (.axAndER _ _))) (.ax (.axAndER _ _))
  tfCurry (tfCurry (tfMP_under h1 h2))

/-- Size bound for `tfCurrySchema`. -/
private theorem tfCurrySchema_size (A B C : BForm) :
    (tfCurrySchema A B C).treeSize ≤ 3500 * (A.bSize + B.bSize + C.bSize) + 7000 := by
  dsimp only [tfCurrySchema]
  have hc1 := tfCurry_size (tfCurry (tfMP_under
    (tfSyl (.ax (.axAndEL (.and (.imp (.and A B) C) A) B))
           (.ax (.axAndEL (.imp (.and A B) C) A)))
    (tfAndI_under
      (tfSyl (.ax (.axAndEL (.and (.imp (.and A B) C) A) B))
             (.ax (.axAndER (.imp (.and A B) C) A)))
      (.ax (.axAndER (.and (.imp (.and A B) C) A) B)))))
  have hc2 := tfCurry_size (tfMP_under
    (tfSyl (.ax (.axAndEL (.and (.imp (.and A B) C) A) B))
           (.ax (.axAndEL (.imp (.and A B) C) A)))
    (tfAndI_under
      (tfSyl (.ax (.axAndEL (.and (.imp (.and A B) C) A) B))
             (.ax (.axAndER (.imp (.and A B) C) A)))
      (.ax (.axAndER (.and (.imp (.and A B) C) A) B))))
  have hm := tfMP_under_size
    (tfSyl (.ax (.axAndEL (.and (.imp (.and A B) C) A) B))
           (.ax (.axAndEL (.imp (.and A B) C) A)))
    (tfAndI_under
      (tfSyl (.ax (.axAndEL (.and (.imp (.and A B) C) A) B))
             (.ax (.axAndER (.imp (.and A B) C) A)))
      (.ax (.axAndER (.and (.imp (.and A B) C) A) B)))
  have hs1 := tfSyl_size (.ax (.axAndEL (.and (.imp (.and A B) C) A) B))
    (.ax (.axAndEL (.imp (.and A B) C) A))
  have ha := tfAndI_under_size
    (tfSyl (.ax (.axAndEL (.and (.imp (.and A B) C) A) B))
           (.ax (.axAndER (.imp (.and A B) C) A)))
    (.ax (.axAndER (.and (.imp (.and A B) C) A) B))
  have hs2 := tfSyl_size (.ax (.axAndEL (.and (.imp (.and A B) C) A) B))
    (.ax (.axAndER (.imp (.and A B) C) A))
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at hc1 hc2 hm hs1 ha hs2
  omega

/-- Currying for `FDerives`: from `A ∧ B ⊢ C` derive `A ⊢ B → C`. -/
theorem fderives_curry {A B C : BForm} {S : Nat} (h : FDerives (.and A B) C S) :
    FDerives A (.imp B C) (S + 3600 * (A.bSize + B.bSize + C.bSize) + 7100) := by
  have hs := fproves_mp (fproves_of_tree (tfCurrySchema A B C)) h
  have hsz := tfCurrySchema_size A B C
  exact hs.mono (by dsimp only [BForm.bSize]; omega)

/-- Uncurrying schema `⊢ (A → (B → C)) → ((A ∧ B) → C)`. -/
private def tfUncurrySchema (A B C : BForm) :
    TreeFregeProof (.imp (.imp A (.imp B C)) (.imp (.and A B) C)) :=
  let h1 : TreeFregeProof (.imp (.and (.imp A (.imp B C)) (.and A B)) (.imp A (.imp B C))) :=
    .ax (.axAndEL _ _)
  let h2 : TreeFregeProof (.imp (.and (.imp A (.imp B C)) (.and A B)) A) :=
    tfSyl (.ax (.axAndER _ _)) (.ax (.axAndEL _ _))
  let h3 : TreeFregeProof (.imp (.and (.imp A (.imp B C)) (.and A B)) B) :=
    tfSyl (.ax (.axAndER _ _)) (.ax (.axAndER _ _))
  tfCurry (tfMP_under (tfMP_under h1 h2) h3)

/-- Size bound for `tfUncurrySchema`. -/
private theorem tfUncurrySchema_size (A B C : BForm) :
    (tfUncurrySchema A B C).treeSize ≤ 1000 * (A.bSize + B.bSize + C.bSize) + 2000 := by
  dsimp only [tfUncurrySchema]
  have hc := tfCurry_size (tfMP_under
    (tfMP_under (.ax (.axAndEL (.imp A (.imp B C)) (.and A B)))
      (tfSyl (.ax (.axAndER (.imp A (.imp B C)) (.and A B))) (.ax (.axAndEL A B))))
    (tfSyl (.ax (.axAndER (.imp A (.imp B C)) (.and A B))) (.ax (.axAndER A B))))
  have hm1 := tfMP_under_size
    (tfMP_under (.ax (.axAndEL (.imp A (.imp B C)) (.and A B)))
      (tfSyl (.ax (.axAndER (.imp A (.imp B C)) (.and A B))) (.ax (.axAndEL A B))))
    (tfSyl (.ax (.axAndER (.imp A (.imp B C)) (.and A B))) (.ax (.axAndER A B)))
  have hm2 := tfMP_under_size (.ax (.axAndEL (.imp A (.imp B C)) (.and A B)))
    (tfSyl (.ax (.axAndER (.imp A (.imp B C)) (.and A B))) (.ax (.axAndEL A B)))
  have hs1 := tfSyl_size (.ax (.axAndER (.imp A (.imp B C)) (.and A B))) (.ax (.axAndEL A B))
  have hs2 := tfSyl_size (.ax (.axAndER (.imp A (.imp B C)) (.and A B))) (.ax (.axAndER A B))
  dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at hc hm1 hm2 hs1 hs2
  omega

/-- Uncurrying for `FDerives`: from `A ⊢ B → C` derive `A ∧ B ⊢ C`. -/
theorem fderives_uncurry {A B C : BForm} {S : Nat} (h : FDerives A (.imp B C) S) :
    FDerives (.and A B) C (S + 1100 * (A.bSize + B.bSize + C.bSize) + 2100) := by
  have hs := fproves_mp (fproves_of_tree (tfUncurrySchema A B C)) h
  have hsz := tfUncurrySchema_size A B C
  exact hs.mono (by dsimp only [BForm.bSize]; omega)

/-- Case-split schema `⊢ (φ → ψ) → ((¬φ → ψ) → ψ)`. -/
private def tfCaseSplitSchema (φ ψ : BForm) :
    TreeFregeProof (.imp (.imp φ ψ) (.imp (.imp (.neg φ) ψ) ψ)) :=
  -- Under `((φ → ψ) ∧ (¬φ → ψ)) ∧ ¬ψ`, derive `⊥`, then DNE and curry.
  let P := BForm.and (.imp φ ψ) (.imp (.neg φ) ψ)
  let G := BForm.and P (.neg ψ)
  let hP1 : TreeFregeProof (.imp G (.imp φ ψ)) :=
    tfSyl (.ax (.axAndEL P (.neg ψ))) (.ax (.axAndEL _ _))
  let hP2 : TreeFregeProof (.imp G (.imp (.neg φ) ψ)) :=
    tfSyl (.ax (.axAndEL P (.neg ψ))) (.ax (.axAndER _ _))
  let hNψ : TreeFregeProof (.imp G (.neg ψ)) := .ax (.axAndER P (.neg ψ))
  let hNψBot : TreeFregeProof (.imp G (.imp ψ .bot)) :=
    tfSyl hNψ (.ax (.axNegE ψ))
  -- From `G ∧ φ`, derive `ψ` and `ψ → ⊥`, hence `⊥`; so `G → ¬φ`.
  let hφBot : TreeFregeProof (.imp (.and G φ) .bot) :=
    tfMP_under (tfSyl (.ax (.axAndEL G φ)) hNψBot)
      (tfMP_under (tfSyl (.ax (.axAndEL G φ)) hP1) (.ax (.axAndER G φ)))
  let hNφ : TreeFregeProof (.imp G (.neg φ)) :=
    tfSyl (tfCurry hφBot) (.ax (.axNegI φ))
  let hψ : TreeFregeProof (.imp G ψ) := tfMP_under hP2 hNφ
  let hGBot : TreeFregeProof (.imp G .bot) := tfMP_under hNψBot hψ
  let hNNψ : TreeFregeProof (.imp P (.neg (.neg ψ))) :=
    tfSyl (tfCurry hGBot) (.ax (.axNegI (.neg ψ)))
  tfCurry (tfSyl hNNψ (.ax (.axDNE ψ)))

/-- Linear size bound for `tfCaseSplitSchema`. -/
private theorem tfCaseSplitSchema_size (φ ψ : BForm) :
    (tfCaseSplitSchema φ ψ).treeSize ≤ 50000 * (φ.bSize + ψ.bSize) + 100000 := by
  dsimp only [tfCaseSplitSchema]
  let P := BForm.and (.imp φ ψ) (.imp (.neg φ) ψ)
  let G := BForm.and P (.neg ψ)
  let hP1 : TreeFregeProof (.imp G (.imp φ ψ)) :=
    tfSyl (.ax (.axAndEL P (.neg ψ))) (.ax (.axAndEL _ _))
  let hP2 : TreeFregeProof (.imp G (.imp (.neg φ) ψ)) :=
    tfSyl (.ax (.axAndEL P (.neg ψ))) (.ax (.axAndER _ _))
  let hNψ : TreeFregeProof (.imp G (.neg ψ)) := .ax (.axAndER P (.neg ψ))
  let hNψBot : TreeFregeProof (.imp G (.imp ψ .bot)) :=
    tfSyl hNψ (.ax (.axNegE ψ))
  let hφBot : TreeFregeProof (.imp (.and G φ) .bot) :=
    tfMP_under (tfSyl (.ax (.axAndEL G φ)) hNψBot)
      (tfMP_under (tfSyl (.ax (.axAndEL G φ)) hP1) (.ax (.axAndER G φ)))
  let hNφ : TreeFregeProof (.imp G (.neg φ)) :=
    tfSyl (tfCurry hφBot) (.ax (.axNegI φ))
  let hψ : TreeFregeProof (.imp G ψ) := tfMP_under hP2 hNφ
  let hGBot : TreeFregeProof (.imp G .bot) := tfMP_under hNψBot hψ
  let hNNψ : TreeFregeProof (.imp P (.neg (.neg ψ))) :=
    tfSyl (tfCurry hGBot) (.ax (.axNegI (.neg ψ)))
  have hP_sz : P.bSize = 2 * φ.bSize + 2 * ψ.bSize + 4 := by dsimp only [P, BForm.bSize]; omega
  have hG_sz : G.bSize = 2 * φ.bSize + 3 * ψ.bSize + 6 := by
    dsimp only [G, BForm.bSize]; omega
  have sP1 : hP1.treeSize ≤ 100 * (φ.bSize + ψ.bSize) + 200 := by
    dsimp only [hP1]
    have h1 := tfSyl_size (.ax (.axAndEL P (.neg ψ))) (.ax (.axAndEL (.imp φ ψ) (.imp (.neg φ) ψ)))
    have h2 : (BForm.imp (.and P (.neg ψ)) P).bSize + (BForm.imp P (.imp φ ψ)).bSize +
        8 * (BForm.and P (.neg ψ)).bSize + 7 * P.bSize + 7 * (BForm.imp φ ψ).bSize + 16 ≤
        100 * (φ.bSize + ψ.bSize) + 200 := by
      dsimp only [BForm.bSize]; omega
    exact Nat.le_trans h1 h2
  have sP2 : hP2.treeSize ≤ 100 * (φ.bSize + ψ.bSize) + 200 := by
    dsimp only [hP2]
    have h1 := tfSyl_size (.ax (.axAndEL P (.neg ψ))) (.ax (.axAndER (.imp φ ψ) (.imp (.neg φ) ψ)))
    have h2 : (BForm.imp (.and P (.neg ψ)) P).bSize + (BForm.imp P (.imp (.neg φ) ψ)).bSize +
        8 * (BForm.and P (.neg ψ)).bSize + 7 * P.bSize +
        7 * (BForm.imp (.neg φ) ψ).bSize + 16 ≤
        100 * (φ.bSize + ψ.bSize) + 200 := by
      dsimp only [BForm.bSize]; omega
    exact Nat.le_trans h1 h2
  have sNψBot : hNψBot.treeSize ≤ 100 * (φ.bSize + ψ.bSize) + 200 := by
    dsimp only [hNψBot, hNψ]
    have := tfSyl_size (.ax (.axAndER P (.neg ψ))) (.ax (.axNegE ψ))
    simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at this; omega
  have s1 : (tfSyl (.ax (.axAndEL G φ)) hNψBot).treeSize ≤ 250 * (φ.bSize + ψ.bSize) + 500 := by
    have := tfSyl_size (.ax (.axAndEL G φ)) hNψBot
    simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at this; omega
  have s2 : (tfSyl (.ax (.axAndEL G φ)) hP1).treeSize ≤ 250 * (φ.bSize + ψ.bSize) + 500 := by
    have := tfSyl_size (.ax (.axAndEL G φ)) hP1
    simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at this; omega
  have s3 : (tfMP_under (tfSyl (.ax (.axAndEL G φ)) hP1) (.ax (.axAndER G φ))).treeSize ≤
      350 * (φ.bSize + ψ.bSize) + 700 := by
    have := tfMP_under_size (tfSyl (.ax (.axAndEL G φ)) hP1) (.ax (.axAndER G φ))
    simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at this; omega
  have sφBot : hφBot.treeSize ≤ 700 * (φ.bSize + ψ.bSize) + 1400 := by
    dsimp only [hφBot]
    have := tfMP_under_size (tfSyl (.ax (.axAndEL G φ)) hNψBot)
      (tfMP_under (tfSyl (.ax (.axAndEL G φ)) hP1) (.ax (.axAndER G φ)))
    simp only [BForm.bSize] at this; omega
  have sNφ : hNφ.treeSize ≤ 2500 * (φ.bSize + ψ.bSize) + 5000 := by
    dsimp only [hNφ]
    have h1 := tfSyl_size (tfCurry hφBot) (.ax (.axNegI φ))
    have h2 := tfCurry_size hφBot
    simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2; omega
  have sψ : hψ.treeSize ≤ 2800 * (φ.bSize + ψ.bSize) + 5600 := by
    dsimp only [hψ]
    have := tfMP_under_size hP2 hNφ
    simp only [BForm.bSize] at this; omega
  have sGBot : hGBot.treeSize ≤ 3100 * (φ.bSize + ψ.bSize) + 6200 := by
    dsimp only [hGBot]
    have := tfMP_under_size hNψBot hψ
    simp only [BForm.bSize] at this; omega
  have sNNψ : hNNψ.treeSize ≤ 10000 * (φ.bSize + ψ.bSize) + 20000 := by
    dsimp only [hNNψ]
    have h1 := tfSyl_size (tfCurry hGBot) (.ax (.axNegI (.neg ψ)))
    have h2 := tfCurry_size hGBot
    simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2; omega
  have sEnd : (tfCurry (tfSyl hNNψ (.ax (.axDNE ψ)))).treeSize ≤
      50000 * (φ.bSize + ψ.bSize) + 100000 := by
    have h1 := tfCurry_size (tfSyl hNNψ (.ax (.axDNE ψ)))
    have h2 := tfSyl_size hNNψ (.ax (.axDNE ψ))
    simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2; omega
  exact sEnd

/-- Additive case split: from `φ ⊢ ψ` and `¬φ ⊢ ψ`, derive `⊢ ψ`. -/
theorem fproves_caseSplit {φ ψ : BForm} {S₁ S₂ : Nat}
    (h₁ : FDerives φ ψ S₁) (h₂ : FDerives (.neg φ) ψ S₂) :
    FProves ψ (S₁ + S₂ + 50100 * (φ.bSize + ψ.bSize) + 100100) := by
  have h1 := fproves_mp (fproves_of_tree (tfCaseSplitSchema φ ψ)) h₁
  have h2 := fproves_mp h1 h₂
  have hsz := tfCaseSplitSchema_size φ ψ
  exact h2.mono (by dsimp only [BForm.bSize]; omega)

/-- Additive case split under context `Γ`: from `Γ ∧ φ ⊢ ψ` and `Γ ∧ ¬φ ⊢ ψ`, derive `Γ ⊢ ψ`. -/
theorem fderives_caseSplit {Γ φ ψ : BForm} {S₁ S₂ : Nat}
    (h₁ : FDerives (.and Γ φ) ψ S₁) (h₂ : FDerives (.and Γ (.neg φ)) ψ S₂) :
    FDerives Γ ψ (S₁ + S₂ + 60000 * (Γ.bSize + φ.bSize + ψ.bSize) + 120000) := by
  -- Curry to `Γ → (φ → ψ)` and `Γ → (¬φ → ψ)`, then apply `tfCaseSplitSchema φ ψ` under `Γ`.
  have hc1 := fderives_curry h₁
  have hc2 := fderives_curry h₂
  have hsc := fderives_weaken Γ (fproves_of_tree (tfCaseSplitSchema φ ψ))
  have hm1 := fderives_mp hsc hc1
  have hm2 := fderives_mp hm1 hc2
  have hsz := tfCaseSplitSchema_size φ ψ
  exact hm2.mono (by dsimp only [BForm.bSize]; omega)

/-- Disjunction elimination under context `Γ`: from `Γ ⊢ φ → χ` and `Γ ⊢ ψ → χ`, derive
`Γ ⊢ (φ ∨ ψ) → χ`. -/
theorem fderives_orE {Γ φ ψ χ : BForm} {S₁ S₂ : Nat}
    (h₁ : FDerives Γ (.imp φ χ) S₁) (h₂ : FDerives Γ (.imp ψ χ) S₂) :
    FDerives Γ (.imp (.or φ ψ) χ)
      (S₁ + S₂ + 30 * Γ.bSize + 30 * φ.bSize + 30 * ψ.bSize + 40 * χ.bSize + 80) := by
  have hO := fderives_weaken Γ (fproves_ax (.axOrE φ ψ χ))
  have hm1 := fderives_mp hO h₁
  have hm2 := fderives_mp hm1 h₂
  exact hm2.mono (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

/-! ### Kalmár Truth-Table Completeness (`fproves_of_taut`) -/

/-- Substitute propositional variables in a `BForm` template via `σ : Nat → BForm`. -/
def substBForm (σ : Nat → BForm) : BForm → BForm
  | .var n => σ n
  | .bot => .bot
  | .top => .top
  | .neg φ => .neg (substBForm σ φ)
  | .and φ ψ => .and (substBForm σ φ) (substBForm σ ψ)
  | .or φ ψ => .or (substBForm σ φ) (substBForm σ ψ)
  | .imp φ ψ => .imp (substBForm σ φ) (substBForm σ ψ)

/-- Semantic evaluation of `substBForm σ φ` equals evaluating `φ` on `n ↦ (σ n).bEval ρ`. -/
theorem bEval_substBForm (ρ : Nat → Bool) (σ : Nat → BForm) :
    ∀ φ : BForm, (substBForm σ φ).bEval ρ = φ.bEval (fun n => (σ n).bEval ρ)
  | .var _ => rfl
  | .bot => rfl
  | .top => rfl
  | .neg φ => by dsimp only [substBForm, BForm.bEval]; rw [bEval_substBForm ρ σ φ]
  | .and φ ψ => by
      dsimp only [substBForm, BForm.bEval]
      rw [bEval_substBForm ρ σ φ, bEval_substBForm ρ σ ψ]
  | .or φ ψ => by
      dsimp only [substBForm, BForm.bEval]
      rw [bEval_substBForm ρ σ φ, bEval_substBForm ρ σ ψ]
  | .imp φ ψ => by
      dsimp only [substBForm, BForm.bEval]
      rw [bEval_substBForm ρ σ φ, bEval_substBForm ρ σ ψ]

/-- Predicate asserting that every variable occurring in `φ` is strictly less than `m`. -/
def varsLt (m : Nat) : BForm → Prop
  | .var n => n < m
  | .bot => True
  | .top => True
  | .neg φ => varsLt m φ
  | .and φ ψ => varsLt m φ ∧ varsLt m ψ
  | .or φ ψ => varsLt m φ ∧ varsLt m ψ
  | .imp φ ψ => varsLt m φ ∧ varsLt m ψ

/-- Size bound for `substBForm σ φ` when every atom `< m` has `bSize ≤ M`. -/
theorem bSize_substBForm_le (m M : Nat) (σ : Nat → BForm)
    (hM : ∀ j < m, (σ j).bSize ≤ M) :
    ∀ φ : BForm, varsLt m φ → (substBForm σ φ).bSize ≤ φ.bSize * (M + 1)
  | .var n, h => by
      dsimp only [substBForm, BForm.bSize]
      have := hM n h
      omega
  | .bot, _ => by dsimp only [substBForm, BForm.bSize]; omega
  | .top, _ => by dsimp only [substBForm, BForm.bSize]; omega
  | .neg φ, h => by
      dsimp only [substBForm, BForm.bSize]
      have ih := bSize_substBForm_le m M σ hM φ h
      rw [Nat.add_mul, Nat.one_mul]; omega
  | .and φ ψ, ⟨h1, h2⟩ => by
      dsimp only [substBForm, BForm.bSize]
      have ih1 := bSize_substBForm_le m M σ hM φ h1
      have ih2 := bSize_substBForm_le m M σ hM ψ h2
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | .or φ ψ, ⟨h1, h2⟩ => by
      dsimp only [substBForm, BForm.bSize]
      have ih1 := bSize_substBForm_le m M σ hM φ h1
      have ih2 := bSize_substBForm_le m M σ hM ψ h2
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | .imp φ ψ, ⟨h1, h2⟩ => by
      dsimp only [substBForm, BForm.bSize]
      have ih1 := bSize_substBForm_le m M σ hM φ h1
      have ih2 := bSize_substBForm_le m M σ hM ψ h2
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

/-- Signed literal for Kalmár evaluation: `φ` if `b = true`, `¬φ` if `b = false`. -/
def signedForm (b : Bool) (φ : BForm) : BForm :=
  if b then φ else .neg φ

/-- Size bound for `signedForm`. -/
theorem bSize_signedForm_le (b : Bool) (φ : BForm) :
    (signedForm b φ).bSize ≤ φ.bSize + 1 := by
  cases b <;> simp only [signedForm, ↓reduceIte, Bool.false_eq_true, BForm.bSize] <;> omega

/-- Conjunction of signed atom assumptions `σ 0 .. σ (m - 1)` under truth assignment `v`. -/
def kalmarCtx (σ : Nat → BForm) (v : Nat → Bool) : Nat → BForm
  | 0 => .top
  | k + 1 => .and (kalmarCtx σ v k) (signedForm (v k) (σ k))

/-- Size bound for `kalmarCtx`. -/
theorem bSize_kalmarCtx_le (σ : Nat → BForm) (v : Nat → Bool) (m M : Nat)
    (hM : ∀ j < m, (σ j).bSize ≤ M) :
    (kalmarCtx σ v m).bSize ≤ m * (M + 2) + 1 := by
  induction m with
  | zero => dsimp only [kalmarCtx, BForm.bSize]; omega
  | succ k ih =>
      dsimp only [kalmarCtx, BForm.bSize]
      have h1 := ih (fun j hj => hM j (Nat.lt_succ_of_lt hj))
      have h2 := bSize_signedForm_le (v k) (σ k)
      have h3 := hM k (Nat.lt_succ_self k)
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Projecting atom `j < m` from `kalmarCtx σ v m`. -/
private theorem kalmarCtx_proj (σ : Nat → BForm) (v : Nat → Bool) (m M : Nat)
    (hM : ∀ j < m, (σ j).bSize ≤ M) :
    ∀ j < m, FDerives (kalmarCtx σ v m) (signedForm (v j) (σ j))
      (m * (50 * (m * (M + 2) + 1) + 50)) := by
  induction m with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
      intro j hj
      have hctx := bSize_kalmarCtx_le σ v k M (fun i hi => hM i (Nat.lt_succ_of_lt hi))
      have hsk := bSize_signedForm_le (v k) (σ k)
      have hMk := hM k (Nat.lt_succ_self k)
      if hjk : j = k then
        subst hjk
        have h := fproves_ax (.axAndER (kalmarCtx σ v j) (signedForm (v j) (σ j)))
        exact h.mono (by
          dsimp only [FregeAxiom.formula, BForm.bSize, kalmarCtx]
          have hmul : (j + 1) * (50 * ((j + 1) * (M + 2) + 1) + 50) =
              j * (50 * ((j + 1) * (M + 2) + 1) + 50) + (50 * ((j + 1) * (M + 2) + 1) + 50) := by
            rw [Nat.add_mul, Nat.one_mul]
          have h1 : (j + 1) * (M + 2) = j * (M + 2) + (M + 2) := by rw [Nat.add_mul, Nat.one_mul]
          omega)
      else
        have hjlt : j < k := by omega
        have hprev := ih (fun i hi => hM i (Nat.lt_succ_of_lt hi)) j hjlt
        have hel := fproves_ax (.axAndEL (kalmarCtx σ v k) (signedForm (v k) (σ k)))
        have hsyl := fderives_syl hel hprev
        have hsj := bSize_signedForm_le (v j) (σ j)
        have hMj := hM j (Nat.lt_succ_of_lt hjlt)
        exact hsyl.mono (by
          dsimp only [FregeAxiom.formula, BForm.bSize, kalmarCtx]
          have hstep : k * (50 * (k * (M + 2) + 1) + 50) ≤
              k * (50 * ((k + 1) * (M + 2) + 1) + 50) := by
            apply Nat.mul_le_mul_left
            have : k * (M + 2) ≤ (k + 1) * (M + 2) := Nat.mul_le_mul_right _ (Nat.le_succ k)
            omega
          have hmul : (k + 1) * (50 * ((k + 1) * (M + 2) + 1) + 50) =
              k * (50 * ((k + 1) * (M + 2) + 1) + 50) + (50 * ((k + 1) * (M + 2) + 1) + 50) := by
            rw [Nat.add_mul, Nat.one_mul]
          have h1 : (k + 1) * (M + 2) = k * (M + 2) + (M + 2) := by rw [Nat.add_mul, Nat.one_mul]
          have h2 : M + 2 ≤ (k + 1) * (M + 2) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
          omega)

/-! #### Constant-Size Connective Evaluation Rules for Kalmár Lemma -/

/-- From `Γ ⊢ φ` derive `Γ ⊢ ¬¬φ`. -/
private theorem fderives_dni {Γ φ : BForm} {S : Nat} (h : FDerives Γ φ S) :
    FDerives Γ (.neg (.neg φ)) (S + 10000 * (Γ.bSize + φ.bSize) + 20000) := by
  have h1 := fderives_syl (fproves_ax (.axAndEL Γ (.neg φ))) h
  have h2 := fderives_syl (fproves_ax (.axAndER Γ (.neg φ))) (fproves_ax (.axNegE φ))
  have hbot := fderives_mp h2 h1
  have hcur := fderives_curry hbot
  have hneg := fderives_syl hcur (fproves_ax (.axNegI (.neg φ)))
  exact hneg.mono (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

/-- From `Γ ⊢ ¬φ` derive `Γ ⊢ ¬(φ ∧ ψ)`. -/
private theorem fderives_neg_andL {Γ φ ψ : BForm} {S : Nat} (h : FDerives Γ (.neg φ) S) :
    FDerives Γ (.neg (.and φ ψ)) (S + 10000 * (Γ.bSize + φ.bSize + ψ.bSize) + 20000) := by
  have h1 := fderives_syl (fproves_ax (.axAndEL Γ (.and φ ψ)))
    (fderives_syl h (fproves_ax (.axNegE φ)))
  have h2 := fderives_syl (fproves_ax (.axAndER Γ (.and φ ψ))) (fproves_ax (.axAndEL φ ψ))
  have hbot := fderives_mp h1 h2
  have hneg := fderives_syl (fderives_curry hbot) (fproves_ax (.axNegI (.and φ ψ)))
  exact hneg.mono (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

/-- From `Γ ⊢ ¬ψ` derive `Γ ⊢ ¬(φ ∧ ψ)`. -/
private theorem fderives_neg_andR {Γ φ ψ : BForm} {S : Nat} (h : FDerives Γ (.neg ψ) S) :
    FDerives Γ (.neg (.and φ ψ)) (S + 10000 * (Γ.bSize + φ.bSize + ψ.bSize) + 20000) := by
  have h1 := fderives_syl (fproves_ax (.axAndEL Γ (.and φ ψ)))
    (fderives_syl h (fproves_ax (.axNegE ψ)))
  have h2 := fderives_syl (fproves_ax (.axAndER Γ (.and φ ψ))) (fproves_ax (.axAndER φ ψ))
  have hbot := fderives_mp h1 h2
  have hneg := fderives_syl (fderives_curry hbot) (fproves_ax (.axNegI (.and φ ψ)))
  exact hneg.mono (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

/-- From `Γ ⊢ φ` derive `Γ ⊢ φ ∨ ψ`. -/
private theorem fderives_orIL {Γ φ ψ : BForm} {S : Nat} (h : FDerives Γ φ S) :
    FDerives Γ (.or φ ψ) (S + 50 * (Γ.bSize + φ.bSize + ψ.bSize) + 100) :=
  (fderives_syl h (fproves_ax (.axOrIL φ ψ))).mono
    (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

/-- From `Γ ⊢ ψ` derive `Γ ⊢ φ ∨ ψ`. -/
private theorem fderives_orIR {Γ φ ψ : BForm} {S : Nat} (h : FDerives Γ ψ S) :
    FDerives Γ (.or φ ψ) (S + 50 * (Γ.bSize + φ.bSize + ψ.bSize) + 100) :=
  (fderives_syl h (fproves_ax (.axOrIR φ ψ))).mono
    (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

/-- From `Γ ⊢ ¬φ` and `Γ ⊢ ¬ψ` derive `Γ ⊢ ¬(φ ∨ ψ)`. -/
private theorem fderives_neg_or {Γ φ ψ : BForm} {S₁ S₂ : Nat}
    (h₁ : FDerives Γ (.neg φ) S₁) (h₂ : FDerives Γ (.neg ψ) S₂) :
    FDerives Γ (.neg (.or φ ψ)) (S₁ + S₂ + 300 * (Γ.bSize + φ.bSize + ψ.bSize) + 600) := by
  have hb1 := fderives_syl h₁ (fproves_ax (.axNegE φ))
  have hb2 := fderives_syl h₂ (fproves_ax (.axNegE ψ))
  have hor := fderives_orE hb1 hb2
  have hneg := fderives_syl hor (fproves_ax (.axNegI (.or φ ψ)))
  exact hneg.mono (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

/-- From `Γ ⊢ ¬φ` derive `Γ ⊢ φ → ψ`. -/
private theorem fderives_imp_of_neg {Γ φ ψ : BForm} {S : Nat} (h : FDerives Γ (.neg φ) S) :
    FDerives Γ (.imp φ ψ) (S + 500 * (Γ.bSize + φ.bSize + ψ.bSize) + 1000) := by
  have hne := fproves_of_tree (tfNegExFalso φ ψ)
  have hsz := tfNegExFalso_size φ ψ
  have hs := fderives_syl h hne
  exact hs.mono (by dsimp only [BForm.bSize]; omega)

/-- From `Γ ⊢ ψ` derive `Γ ⊢ φ → ψ`. -/
private theorem fderives_imp_of_pos {Γ φ ψ : BForm} {S : Nat} (h : FDerives Γ ψ S) :
    FDerives Γ (.imp φ ψ) (S + 50 * (Γ.bSize + φ.bSize + ψ.bSize) + 100) :=
  (fderives_syl h (fproves_ax (.axK ψ φ))).mono
    (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

/-- From `Γ ⊢ φ` and `Γ ⊢ ¬ψ` derive `Γ ⊢ ¬(φ → ψ)`. -/
private theorem fderives_neg_imp {Γ φ ψ : BForm} {S₁ S₂ : Nat}
    (h₁ : FDerives Γ φ S₁) (h₂ : FDerives Γ (.neg ψ) S₂) :
    FDerives Γ (.neg (.imp φ ψ)) (S₁ + S₂ + 10000 * (Γ.bSize + φ.bSize + ψ.bSize) + 20000) := by
  have hφ := fderives_syl (fproves_ax (.axAndEL Γ (.imp φ ψ))) h₁
  have hψ := fderives_mp (fproves_ax (.axAndER Γ (.imp φ ψ))) hφ
  have hnb := fderives_syl (fproves_ax (.axAndEL Γ (.imp φ ψ)))
    (fderives_syl h₂ (fproves_ax (.axNegE ψ)))
  have hbot := fderives_mp hnb hψ
  have hneg := fderives_syl (fderives_curry hbot) (fproves_ax (.axNegI (.imp φ ψ)))
  exact hneg.mono (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

/-- Helper arithmetic lemma for `fderives_kalmar` unary connective steps. -/
private theorem kalmar_unary_arith (a b c d e f : Nat)
    (h1 : a ≤ b) (h2 : c ≤ d) (h3 : e ≤ f) :
    a + 10000 * (c + e) + 20000 ≤ b + (10000 * (d + f + 2) + 20000) := by omega

/-- Helper arithmetic lemma for `fderives_kalmar` binary 1-branch steps. -/
private theorem kalmar_bin1_arith (a b c d e₁ e₂ f : Nat)
    (h1 : a ≤ b) (h2 : c ≤ d) (h3 : e₁ + e₂ ≤ f) :
    a + 10000 * (c + e₁ + e₂) + 20000 ≤ b + (10000 * (d + f + 2) + 20000) := by omega

/-- Helper arithmetic lemma for `fderives_kalmar` binary 2-branch steps. -/
private theorem kalmar_bin2_arith (a₁ a₂ b₁ b₂ c d e₁ e₂ f : Nat)
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : c ≤ d) (h4 : e₁ + e₂ ≤ f) :
    a₁ + a₂ + 10000 * (c + e₁ + e₂) + 20000 ≤
      b₁ + b₂ + (10000 * (d + f + 2) + 20000) := by omega

/-- Helper arithmetic lemma for `fderives_kalmar` binary small-overhead steps. -/
private theorem kalmar_bin_and_arith (a₁ a₂ b₁ b₂ c d e₁ e₂ f : Nat)
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : c ≤ d) (h4 : e₁ + e₂ ≤ f) :
    a₁ + a₂ + 20 * c + 24 * e₁ + 24 * e₂ + 50 ≤
      b₁ + b₂ + (10000 * (d + f + 2) + 20000) := by omega

/-- **Kalmár Evaluation Lemma:** under the atom assignment context `kalmarCtx σ v m`,
`DAGFrege` evaluates `substBForm σ T` to its exact signed truth value in polynomial size. -/
theorem fderives_kalmar (m M : Nat) (σ : Nat → BForm) (v : Nat → Bool)
    (hM : ∀ j < m, (σ j).bSize ≤ M) :
    ∀ T : BForm, varsLt m T →
      FDerives (kalmarCtx σ v m) (signedForm (T.bEval v) (substBForm σ T))
        (T.bSize * (10000 * ((m + 1) * (m * (M + 2) + 1) + T.bSize * (M + 1) + 2) + 20000)) := by
  let G := kalmarCtx σ v m
  have hG : G.bSize ≤ m * (M + 2) + 1 := bSize_kalmarCtx_le σ v m M hM
  let K : Nat := (m + 1) * (m * (M + 2) + 1)
  have hG_le_K : G.bSize ≤ K := by
    have : 1 * (m * (M + 2) + 1) ≤ (m + 1) * (m * (M + 2) + 1) :=
      Nat.mul_le_mul_right _ (Nat.succ_pos m)
    rw [Nat.one_mul] at this
    exact Nat.le_trans hG this
  intro T
  induction T with
  | var n =>
      intro hT
      have hproj := kalmarCtx_proj σ v m M hM n hT
      dsimp only [BForm.bEval, substBForm, BForm.bSize]
      have h1 : m * (50 * (m * (M + 2) + 1) + 50) ≤ 100 * K := by
        have hm : m ≤ m + 1 := Nat.le_succ m
        have hpos : 1 ≤ m * (M + 2) + 1 := Nat.succ_pos _
        have hstep : 50 * (m * (M + 2) + 1) + 50 ≤ 100 * (m * (M + 2) + 1) := by omega
        calc m * (50 * (m * (M + 2) + 1) + 50)
            ≤ (m + 1) * (100 * (m * (M + 2) + 1)) := Nat.mul_le_mul hm hstep
          _ = 100 * ((m + 1) * (m * (M + 2) + 1)) := by
              rw [Nat.mul_left_comm]
      exact hproj.mono (Nat.le_trans h1 (by
        have : 100 * K ≤ 1 * (10000 * (K + 1 * (M + 1) + 2) + 20000) := by omega
        exact this))
  | bot =>
      intro _
      dsimp only [BForm.bEval, substBForm, signedForm, BForm.bSize]
      have hnbot : FProves (.neg .bot) 25 := by
        have h1 := fproves_mp (fproves_ax (.axNegI .bot)) (fproves_ax (.axBotE .bot))
        exact h1.mono (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)
      have hw := fderives_weaken G hnbot
      exact hw.mono (by
        dsimp only [BForm.bSize]
        have : 25 + 2 * G.bSize + 3 * (1 + 1) + 3 ≤ 1 * (10000 * (K + 1 * (M + 1) + 2) + 20000) :=
          by omega
        exact this)
  | top =>
      intro _
      dsimp only [BForm.bEval, substBForm, signedForm, BForm.bSize]
      have hw := fderives_weaken G (fproves_ax .axTop)
      exact hw.mono (by
        dsimp only [FregeAxiom.formula, BForm.bSize]
        have : 1 + 2 * G.bSize + 3 * 1 + 3 ≤ 1 * (10000 * (K + 1 * (M + 1) + 2) + 20000) :=
          by omega
        exact this)
  | neg φ ih =>
      intro hT
      have ih' := ih hT
      have hφsz := bSize_substBForm_le m M σ hM φ hT
      dsimp only [BForm.bEval, substBForm, BForm.bSize]
      have hφ_le : φ.bSize * (M + 1) ≤ (φ.bSize + 1) * (M + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      have hmono_ih : φ.bSize * (10000 * (K + φ.bSize * (M + 1) + 2) + 20000) ≤
          φ.bSize * (10000 * (K + (φ.bSize + 1) * (M + 1) + 2) + 20000) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.add_le_add_left hφ_le K) 2)) _)
      have hstep_add :
          (φ.bSize + 1) * (10000 * (K + (φ.bSize + 1) * (M + 1) + 2) + 20000) =
          φ.bSize * (10000 * (K + (φ.bSize + 1) * (M + 1) + 2) + 20000) +
            (10000 * (K + (φ.bSize + 1) * (M + 1) + 2) + 20000) := by
        rw [Nat.add_mul, Nat.one_mul]
      cases hval : φ.bEval v with
      | false =>
          rw [hval] at ih'
          dsimp only [signedForm, Bool.not_false] at ih' ⊢
          refine ih'.mono ?_
          rw [hstep_add]
          exact Nat.le_trans hmono_ih (Nat.le_add_right _ _)
      | true =>
          rw [hval] at ih'
          dsimp only [signedForm, Bool.not_true] at ih' ⊢
          refine (fderives_dni ih').mono ?_
          rw [hstep_add]
          exact kalmar_unary_arith _ _ _ _ _ _ hmono_ih hG_le_K (Nat.le_trans hφsz hφ_le)
  | and φ ψ ih₁ ih₂ =>
      intro ⟨h1, h2⟩
      have d1 := ih₁ h1
      have d2 := ih₂ h2
      have s1 := bSize_substBForm_le m M σ hM φ h1
      have s2 := bSize_substBForm_le m M σ hM ψ h2
      dsimp only [BForm.bEval, substBForm, BForm.bSize]
      have hle1 : φ.bSize * (M + 1) ≤ (φ.bSize + ψ.bSize + 1) * (M + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hle2 : ψ.bSize * (M + 1) ≤ (φ.bSize + ψ.bSize + 1) * (M + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hsum_le : (substBForm σ φ).bSize + (substBForm σ ψ).bSize ≤
          (φ.bSize + ψ.bSize + 1) * (M + 1) := by
        calc (substBForm σ φ).bSize + (substBForm σ ψ).bSize
            ≤ φ.bSize * (M + 1) + ψ.bSize * (M + 1) := Nat.add_le_add s1 s2
          _ = (φ.bSize + ψ.bSize) * (M + 1) := (Nat.add_mul _ _ _).symm
          _ ≤ (φ.bSize + ψ.bSize + 1) * (M + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      have hm1 : φ.bSize * (10000 * (K + φ.bSize * (M + 1) + 2) + 20000) ≤
          φ.bSize * (10000 * (K + (φ.bSize + ψ.bSize + 1) * (M + 1) + 2) + 20000) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.add_le_add_left hle1 K) 2)) _)
      have hm2 : ψ.bSize * (10000 * (K + ψ.bSize * (M + 1) + 2) + 20000) ≤
          ψ.bSize * (10000 * (K + (φ.bSize + ψ.bSize + 1) * (M + 1) + 2) + 20000) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.add_le_add_left hle2 K) 2)) _)
      have htot :
          (φ.bSize + ψ.bSize + 1) * (10000 * (K + (φ.bSize + ψ.bSize + 1) * (M + 1) + 2) + 20000) =
          φ.bSize * (10000 * (K + (φ.bSize + ψ.bSize + 1) * (M + 1) + 2) + 20000) +
          ψ.bSize * (10000 * (K + (φ.bSize + ψ.bSize + 1) * (M + 1) + 2) + 20000) +
          (10000 * (K + (φ.bSize + ψ.bSize + 1) * (M + 1) + 2) + 20000) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      cases hv1 : φ.bEval v <;> cases hv2 : ψ.bEval v
      · rw [hv1] at d1; dsimp only [signedForm, Bool.false_and] at d1 ⊢
        refine (fderives_neg_andL d1).mono ?_
        rw [htot]
        exact Nat.le_trans (kalmar_bin1_arith _ _ _ _ _ _ _ hm1 hG_le_K hsum_le)
          (Nat.add_le_add_right (Nat.le_add_right _ _) _)
      · rw [hv1] at d1; dsimp only [signedForm, Bool.false_and] at d1 ⊢
        refine (fderives_neg_andL d1).mono ?_
        rw [htot]
        exact Nat.le_trans (kalmar_bin1_arith _ _ _ _ _ _ _ hm1 hG_le_K hsum_le)
          (Nat.add_le_add_right (Nat.le_add_right _ _) _)
      · rw [hv2] at d2; dsimp only [signedForm, Bool.true_and] at d2 ⊢
        refine (fderives_neg_andR d2).mono ?_
        rw [htot]
        exact Nat.le_trans (kalmar_bin1_arith _ _ _ _ _ _ _ hm2 hG_le_K hsum_le)
          (Nat.add_le_add_right (Nat.le_add_left _ _) _)
      · rw [hv1] at d1; rw [hv2] at d2; dsimp only [signedForm, Bool.true_and] at d1 d2 ⊢
        refine (fderives_andI d1 d2).mono ?_
        rw [htot]
        exact kalmar_bin_and_arith _ _ _ _ _ _ _ _ _ hm1 hm2 hG_le_K hsum_le
  | or φ ψ ih₁ ih₂ =>
      intro ⟨h1, h2⟩
      have d1 := ih₁ h1
      have d2 := ih₂ h2
      have s1 := bSize_substBForm_le m M σ hM φ h1
      have s2 := bSize_substBForm_le m M σ hM ψ h2
      dsimp only [BForm.bEval, substBForm, BForm.bSize]
      have hle1 : φ.bSize * (M + 1) ≤ (φ.bSize + ψ.bSize + 1) * (M + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hle2 : ψ.bSize * (M + 1) ≤ (φ.bSize + ψ.bSize + 1) * (M + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hsum_le : (substBForm σ φ).bSize + (substBForm σ ψ).bSize ≤
          (φ.bSize + ψ.bSize + 1) * (M + 1) := by
        calc (substBForm σ φ).bSize + (substBForm σ ψ).bSize
            ≤ φ.bSize * (M + 1) + ψ.bSize * (M + 1) := Nat.add_le_add s1 s2
          _ = (φ.bSize + ψ.bSize) * (M + 1) := (Nat.add_mul _ _ _).symm
          _ ≤ (φ.bSize + ψ.bSize + 1) * (M + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      have hm1 : φ.bSize * (10000 * (K + φ.bSize * (M + 1) + 2) + 20000) ≤
          φ.bSize * (10000 * (K + (φ.bSize + ψ.bSize + 1) * (M + 1) + 2) + 20000) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.add_le_add_left hle1 K) 2)) _)
      have hm2 : ψ.bSize * (10000 * (K + ψ.bSize * (M + 1) + 2) + 20000) ≤
          ψ.bSize * (10000 * (K + (φ.bSize + ψ.bSize + 1) * (M + 1) + 2) + 20000) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.add_le_add_left hle2 K) 2)) _)
      have htot :
          (φ.bSize + ψ.bSize + 1) * (10000 * (K + (φ.bSize + ψ.bSize + 1) * (M + 1) + 2) + 20000) =
          φ.bSize * (10000 * (K + (φ.bSize + ψ.bSize + 1) * (M + 1) + 2) + 20000) +
          ψ.bSize * (10000 * (K + (φ.bSize + ψ.bSize + 1) * (M + 1) + 2) + 20000) +
          (10000 * (K + (φ.bSize + ψ.bSize + 1) * (M + 1) + 2) + 20000) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      cases hv1 : φ.bEval v <;> cases hv2 : ψ.bEval v
      · rw [hv1] at d1; rw [hv2] at d2; dsimp only [signedForm, Bool.false_or] at d1 d2 ⊢
        refine (fderives_neg_or d1 d2).mono ?_
        rw [htot]
        exact Nat.le_trans
          (Nat.add_le_add_right (Nat.add_le_add (Nat.le_refl _)
            (Nat.mul_le_mul_right _ (by decide : 300 ≤ 10000))) _)
          (Nat.le_trans (Nat.add_le_add_left (by decide : 600 ≤ 20000) _)
            (kalmar_bin2_arith _ _ _ _ _ _ _ _ _ hm1 hm2 hG_le_K hsum_le))
      · rw [hv2] at d2; dsimp only [signedForm, Bool.false_or] at d2 ⊢
        refine (fderives_orIR d2).mono ?_
        rw [htot]
        exact Nat.le_trans
          (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (by decide : 50 ≤ 10000)))
            (by decide : 100 ≤ 20000))
          (Nat.le_trans (kalmar_bin1_arith _ _ _ _ _ _ _ hm2 hG_le_K hsum_le)
            (Nat.add_le_add_right (Nat.le_add_left _ _) _))
      · rw [hv1] at d1; dsimp only [signedForm, Bool.true_or] at d1 ⊢
        refine (fderives_orIL d1).mono ?_
        rw [htot]
        exact Nat.le_trans
          (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (by decide : 50 ≤ 10000)))
            (by decide : 100 ≤ 20000))
          (Nat.le_trans (kalmar_bin1_arith _ _ _ _ _ _ _ hm1 hG_le_K hsum_le)
            (Nat.add_le_add_right (Nat.le_add_right _ _) _))
      · rw [hv1] at d1; dsimp only [signedForm, Bool.true_or] at d1 ⊢
        refine (fderives_orIL d1).mono ?_
        rw [htot]
        exact Nat.le_trans
          (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (by decide : 50 ≤ 10000)))
            (by decide : 100 ≤ 20000))
          (Nat.le_trans (kalmar_bin1_arith _ _ _ _ _ _ _ hm1 hG_le_K hsum_le)
            (Nat.add_le_add_right (Nat.le_add_right _ _) _))
  | imp φ ψ ih₁ ih₂ =>
      intro ⟨h1, h2⟩
      have d1 := ih₁ h1
      have d2 := ih₂ h2
      have s1 := bSize_substBForm_le m M σ hM φ h1
      have s2 := bSize_substBForm_le m M σ hM ψ h2
      dsimp only [BForm.bEval, substBForm, BForm.bSize]
      have hle1 : φ.bSize * (M + 1) ≤ (φ.bSize + ψ.bSize + 1) * (M + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hle2 : ψ.bSize * (M + 1) ≤ (φ.bSize + ψ.bSize + 1) * (M + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hsum_le : (substBForm σ φ).bSize + (substBForm σ ψ).bSize ≤
          (φ.bSize + ψ.bSize + 1) * (M + 1) := by
        calc (substBForm σ φ).bSize + (substBForm σ ψ).bSize
            ≤ φ.bSize * (M + 1) + ψ.bSize * (M + 1) := Nat.add_le_add s1 s2
          _ = (φ.bSize + ψ.bSize) * (M + 1) := (Nat.add_mul _ _ _).symm
          _ ≤ (φ.bSize + ψ.bSize + 1) * (M + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      have hm1 : φ.bSize * (10000 * (K + φ.bSize * (M + 1) + 2) + 20000) ≤
          φ.bSize * (10000 * (K + (φ.bSize + ψ.bSize + 1) * (M + 1) + 2) + 20000) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.add_le_add_left hle1 K) 2)) _)
      have hm2 : ψ.bSize * (10000 * (K + ψ.bSize * (M + 1) + 2) + 20000) ≤
          ψ.bSize * (10000 * (K + (φ.bSize + ψ.bSize + 1) * (M + 1) + 2) + 20000) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.add_le_add_left hle2 K) 2)) _)
      have htot :
          (φ.bSize + ψ.bSize + 1) * (10000 * (K + (φ.bSize + ψ.bSize + 1) * (M + 1) + 2) + 20000) =
          φ.bSize * (10000 * (K + (φ.bSize + ψ.bSize + 1) * (M + 1) + 2) + 20000) +
          ψ.bSize * (10000 * (K + (φ.bSize + ψ.bSize + 1) * (M + 1) + 2) + 20000) +
          (10000 * (K + (φ.bSize + ψ.bSize + 1) * (M + 1) + 2) + 20000) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      cases hv1 : φ.bEval v <;> cases hv2 : ψ.bEval v
      · rw [hv1] at d1; dsimp only [signedForm, Bool.not_false, Bool.true_or] at d1 ⊢
        refine (fderives_imp_of_neg d1).mono ?_
        rw [htot]
        exact Nat.le_trans
          (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (by decide : 500 ≤ 10000)))
            (by decide : 1000 ≤ 20000))
          (Nat.le_trans (kalmar_bin1_arith _ _ _ _ _ _ _ hm1 hG_le_K hsum_le)
            (Nat.add_le_add_right (Nat.le_add_right _ _) _))
      · rw [hv2] at d2; dsimp only [signedForm, Bool.not_false, Bool.true_or] at d2 ⊢
        refine (fderives_imp_of_pos d2).mono ?_
        rw [htot]
        exact Nat.le_trans
          (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (by decide : 50 ≤ 10000)))
            (by decide : 100 ≤ 20000))
          (Nat.le_trans (kalmar_bin1_arith _ _ _ _ _ _ _ hm2 hG_le_K hsum_le)
            (Nat.add_le_add_right (Nat.le_add_left _ _) _))
      · rw [hv1] at d1; rw [hv2] at d2
        dsimp only [signedForm, Bool.not_true, Bool.false_or] at d1 d2 ⊢
        refine (fderives_neg_imp d1 d2).mono ?_
        rw [htot]
        exact kalmar_bin2_arith _ _ _ _ _ _ _ _ _ hm1 hm2 hG_le_K hsum_le
      · rw [hv2] at d2; dsimp only [signedForm, Bool.not_true, Bool.false_or] at d2 ⊢
        refine (fderives_imp_of_pos d2).mono ?_
        rw [htot]
        exact Nat.le_trans
          (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (by decide : 50 ≤ 10000)))
            (by decide : 100 ≤ 20000))
          (Nat.le_trans (kalmar_bin1_arith _ _ _ _ _ _ _ hm2 hG_le_K hsum_le)
            (Nat.add_le_add_right (Nat.le_add_left _ _) _))

/-- Helper: `kalmarCtx σ w k` depends only on the values of `w` below `k`. -/
private theorem kalmarCtx_congr (σ : Nat → BForm) :
    ∀ (k : Nat) (v w : Nat → Bool), (∀ j < k, w j = v j) →
      kalmarCtx σ w k = kalmarCtx σ v k
  | 0, _, _, _ => rfl
  | r + 1, v, w, hw => by
      dsimp only [kalmarCtx]
      rw [kalmarCtx_congr σ r v w (fun j hj => hw j (Nat.lt_succ_of_lt hj)),
        hw r (Nat.lt_succ_self r)]

/-- Helper arithmetic lemma for `fderives_discharge_kalmar`. -/
private theorem discharge_kalmar_arith (k base prev step : Nat) (h : prev ≤ step) :
    2 ^ k * (2 * base + step + prev) ≤ 2 ^ (k + 1) * (base + step) := by
  have h1 : 2 * base + step + prev ≤ 2 * (base + step) := by omega
  have h2 : 2 ^ k * (2 * base + step + prev) ≤ 2 ^ k * (2 * (base + step)) :=
    Nat.mul_le_mul_left _ h1
  have h3 : 2 ^ k * (2 * (base + step)) = 2 ^ (k + 1) * (base + step) := by
    rw [Nat.pow_succ, Nat.mul_assoc]
  exact h3 ▸ h2

/-- Discharge `k` atoms from `kalmarCtx σ v k` by recursive binary case splits. -/
private theorem fderives_discharge_kalmar (σ : Nat → BForm) (M : Nat) (ψ : BForm) :
    ∀ (k base : Nat), (∀ j < k, (σ j).bSize ≤ M) →
      (∀ v : Nat → Bool, FDerives (kalmarCtx σ v k) ψ base) →
      FDerives .top ψ
        (2 ^ k * (base + 60000 * (k * (M + 2) + M + ψ.bSize + 2) + 120000)) := by
  intro k
  induction k with
  | zero =>
      intro base _ hall
      have h0 := hall (fun _ => false)
      dsimp only [kalmarCtx] at h0
      exact h0.mono (by rw [Nat.pow_zero, Nat.one_mul]; omega)
  | succ k ih =>
      intro base hM hall
      let step := 60000 * ((k + 1) * (M + 2) + M + ψ.bSize + 2) + 120000
      have hstep_prev :
          60000 * (k * (M + 2) + M + ψ.bSize + 2) + 120000 ≤ step := by
        dsimp only [step]
        have : k * (M + 2) ≤ (k + 1) * (M + 2) := Nat.mul_le_mul_right _ (Nat.le_succ k)
        omega
      have hbranch : ∀ v : Nat → Bool,
          FDerives (kalmarCtx σ v k) ψ (2 * base + step) := by
        intro v
        let vT : Nat → Bool := fun j => if j = k then true else v j
        let vF : Nat → Bool := fun j => if j = k then false else v j
        have hT := hall vT
        have hF := hall vF
        dsimp only [kalmarCtx, signedForm] at hT hF
        have hTv : vT k = true := by simp [vT]
        have hFv : vF k = false := by simp [vF]
        rw [hTv, kalmarCtx_congr σ k v vT (fun j hj => by simp [vT, Nat.ne_of_lt hj])] at hT
        rw [hFv, kalmarCtx_congr σ k v vF (fun j hj => by simp [vF, Nat.ne_of_lt hj])] at hF
        simp only [↓reduceIte, Bool.false_eq_true] at hT hF
        have hcs := fderives_caseSplit hT hF
        have hctx_sz := bSize_kalmarCtx_le σ v k M (fun j hj => hM j (Nat.lt_succ_of_lt hj))
        have hMk := hM k (Nat.lt_succ_self k)
        exact hcs.mono (by
          dsimp only [step]
          have : k * (M + 2) ≤ (k + 1) * (M + 2) := Nat.mul_le_mul_right _ (Nat.le_succ k)
          omega)
      have hres := ih (2 * base + step) (fun j hj => hM j (Nat.lt_succ_of_lt hj)) hbranch
      refine hres.mono ?_
      have hassoc1 :
          2 * base + step + 60000 * (k * (M + 2) + M + ψ.bSize + 2) + 120000 =
          2 * base + step + (60000 * (k * (M + 2) + M + ψ.bSize + 2) + 120000) :=
        Nat.add_assoc _ _ _
      have hassoc2 :
          base + 60000 * ((k + 1) * (M + 2) + M + ψ.bSize + 2) + 120000 =
          base + step :=
        Nat.add_assoc _ _ _
      rw [hassoc1, hassoc2]
      exact discharge_kalmar_arith k base _ step hstep_prev

/-- Helper arithmetic lemma for `fproves_of_taut`. -/
private theorem taut_add_arith (a b c d : Nat) (h1 : a ≤ b) (h2 : c ≤ d) :
    a + 1 + c ≤ b + d + 2 := by omega

/-- **Kalmár Truth-Table Completeness (`fproves_of_taut`):**
Any tautological template `T` over variables `< m` yields a `DAGFregeProof (substBForm σ T)`
of polynomial size in `2 ^ m`, `T.bSize`, and the maximum substituted atom size `M`. -/
theorem fproves_of_taut (m M : Nat) (σ : Nat → BForm) (T : BForm)
    (hM : ∀ j < m, (σ j).bSize ≤ M)
    (hvars : varsLt m T)
    (htaut : ∀ v : Nat → Bool, T.bEval v = true) :
    FProves (substBForm σ T)
      (2 ^ m * (T.bSize * (10000 * ((m + 1) * (m * (M + 2) + 1) + T.bSize * (M + 1) + 2) + 20000) +
        60000 * (m * (M + 2) + M + T.bSize * (M + 1) + 2) + 120000) +
        T.bSize * (M + 1) + 2) := by
  let B0 := T.bSize * (10000 * ((m + 1) * (m * (M + 2) + 1) + T.bSize * (M + 1) + 2) + 20000)
  have hall : ∀ v : Nat → Bool, FDerives (kalmarCtx σ v m) (substBForm σ T) B0 := by
    intro v
    have hk := fderives_kalmar m M σ v hM T hvars
    rw [htaut v] at hk
    exact hk
  have hd := fderives_discharge_kalmar σ M (substBForm σ T) m B0 hM hall
  have hmp := fproves_mp hd (fproves_ax .axTop)
  have hsz := bSize_substBForm_le m M σ hM T hvars
  refine hmp.mono ?_
  dsimp only [FregeAxiom.formula, BForm.bSize]
  have hle1 :
      B0 + 60000 * (m * (M + 2) + M + (substBForm σ T).bSize + 2) + 120000 ≤
      B0 + 60000 * (m * (M + 2) + M + T.bSize * (M + 1) + 2) + 120000 :=
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 60000
      (Nat.add_le_add_right (Nat.add_le_add_left hsz _) 2)) B0) 120000
  have hmul :
      2 ^ m * (B0 + 60000 * (m * (M + 2) + M + (substBForm σ T).bSize + 2) + 120000) ≤
      2 ^ m * (B0 + 60000 * (m * (M + 2) + M + T.bSize * (M + 1) + 2) + 120000) :=
    Nat.mul_le_mul_left _ hle1
  exact taut_add_arith _ _ _ _ hmul hsz

/-- Helper arithmetic lemma for `fproves_of_small_taut`. -/
private theorem small_taut_arith (M a b c : Nat)
    (h1 : a ≤ 80 * (10000 * (7 * (6 * (M + 2) + 1) + 80 * (M + 1) + 2) + 20000))
    (h2 : b ≤ 60000 * (6 * (M + 2) + M + 80 * (M + 1) + 2) + 120000)
    (h3 : c ≤ 80 * (M + 1)) :
    64 * (a + b) + c + 2 ≤ 10 ^ 10 * (M + 1) := by omega

/-- Compact corollary of `fproves_of_taut` for templates with `≤ 6` atoms and `T.bSize ≤ 80`:
gives a clean linear bound `10 ^ 10 * (M + 1)` with no messy polynomials in `m`. -/
theorem fproves_of_small_taut (m M : Nat) (σ : Nat → BForm) (T : BForm)
    (hm : m ≤ 6) (hTsz : T.bSize ≤ 80)
    (hM : ∀ j < m, (σ j).bSize ≤ M)
    (hvars : varsLt m T)
    (htaut : ∀ v : Nat → Bool, T.bEval v = true) :
    FProves (substBForm σ T) (10 ^ 10 * (M + 1)) := by
  have h := fproves_of_taut m M σ T hM hvars htaut
  refine h.mono ?_
  have hpow : 2 ^ m ≤ 64 := Nat.le_trans (Nat.pow_le_pow_right (by omega) hm) (by decide)
  have hm2 : m * (M + 2) ≤ 6 * (M + 2) := Nat.mul_le_mul_right _ hm
  have hK : (m + 1) * (m * (M + 2) + 1) ≤ 7 * (6 * (M + 2) + 1) :=
    Nat.mul_le_mul (Nat.succ_le_succ hm) (Nat.succ_le_succ hm2)
  have hTM : T.bSize * (M + 1) ≤ 80 * (M + 1) := Nat.mul_le_mul_right _ hTsz
  have hinner :
      T.bSize * (10000 * ((m + 1) * (m * (M + 2) + 1) + T.bSize * (M + 1) + 2) + 20000) ≤
      80 * (10000 * (7 * (6 * (M + 2) + 1) + 80 * (M + 1) + 2) + 20000) :=
    Nat.mul_le_mul hTsz (Nat.add_le_add_right (Nat.mul_le_mul_left 10000
      (Nat.add_le_add_right (Nat.add_le_add hK hTM) 2)) 20000)
  have hsecond :
      60000 * (m * (M + 2) + M + T.bSize * (M + 1) + 2) + 120000 ≤
      60000 * (6 * (M + 2) + M + 80 * (M + 1) + 2) + 120000 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 60000
      (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hm2 M) hTM) 2)) 120000
  have hmul :
      2 ^ m * (T.bSize * (10000 * ((m + 1) * (m * (M + 2) + 1) + T.bSize * (M + 1) + 2) + 20000) +
        (60000 * (m * (M + 2) + M + T.bSize * (M + 1) + 2) + 120000)) ≤
      64 * (T.bSize * (10000 * ((m + 1) * (m * (M + 2) + 1) + T.bSize * (M + 1) + 2) + 20000) +
        (60000 * (m * (M + 2) + M + T.bSize * (M + 1) + 2) + 120000)) :=
    Nat.mul_le_mul_right _ hpow
  rw [Nat.add_assoc (T.bSize * _) (60000 * _) 120000]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hmul (Nat.le_refl _)) 2)
    (small_taut_arith M _ _ _ hinner hsecond hTM)

/-- Check a Boolean tautology on `m ≤ 6` atoms directly and instantiate via `fproves_of_small_taut`. -/
abbrev ruleCost (M : Nat) : Nat := 2 * 10 ^ 10 * (M + 1)

/-- Monotonicity of `ruleCost`. -/
theorem ruleCost_mono {M₁ M₂ : Nat} (h : M₁ ≤ M₂) : ruleCost M₁ ≤ ruleCost M₂ :=
  Nat.mul_le_mul_left _ (Nat.succ_le_succ h)

/-- Helper: apply a unary schema `⊢ P → Q` additively under `Γ`. -/
theorem fderives_apply1 {Γ P Q : BForm} {S₁ S₀ : Nat}
    (h₀ : FProves (.imp P Q) S₀) (h₁ : FDerives Γ P S₁) :
    FDerives Γ Q (S₁ + S₀ + 12 * (Γ.bSize + P.bSize + Q.bSize) + 25) :=
  (fderives_syl h₁ h₀).mono (by omega)

/-- Helper: apply a binary schema `⊢ P₁ → (P₂ → Q)` to `Γ ⊢ P₁` and `Γ ⊢ P₂` additively. -/
theorem fderives_apply2 {Γ P₁ P₂ Q : BForm} {S₁ S₂ S₀ : Nat}
    (h₀ : FProves (.imp P₁ (.imp P₂ Q)) S₀)
    (h₁ : FDerives Γ P₁ S₁) (h₂ : FDerives Γ P₂ S₂) :
    FDerives Γ Q (S₁ + S₂ + S₀ + 20 * (Γ.bSize + P₁.bSize + P₂.bSize + Q.bSize) + 50) := by
  have hw := fderives_weaken Γ h₀
  have m1 := fderives_mp hw h₁
  have m2 := fderives_mp m1 h₂
  refine m2.mono ?_
  dsimp only [BForm.bSize]; omega

/-- Helper: apply a ternary schema `⊢ P₁ → (P₂ → (P₃ → Q))` additively under `Γ`. -/
theorem fderives_apply3 {Γ P₁ P₂ P₃ Q : BForm} {S₁ S₂ S₃ S₀ : Nat}
    (h₀ : FProves (.imp P₁ (.imp P₂ (.imp P₃ Q))) S₀)
    (h₁ : FDerives Γ P₁ S₁) (h₂ : FDerives Γ P₂ S₂) (h₃ : FDerives Γ P₃ S₃) :
    FDerives Γ Q
      (S₁ + S₂ + S₃ + S₀ + 30 * (Γ.bSize + P₁.bSize + P₂.bSize + P₃.bSize + Q.bSize) + 80) := by
  have hw := fderives_weaken Γ h₀
  have m1 := fderives_mp hw h₁
  have m2 := fderives_mp m1 h₂
  have m3 := fderives_mp m2 h₃
  refine m3.mono ?_
  dsimp only [BForm.bSize]; omega

/-- Arithmetic helper absorbing small linear overhead into `ruleCost M`. -/
private theorem ruleCost_absorb {S M k c : Nat} (hk : k + c ≤ 10 ^ 9 * (M + 1)) :
    S + 10 ^ 10 * (M + 1) + k + c ≤ S + ruleCost M := by
  dsimp only [ruleCost]; omega

/-- Reflexivity of biconditional under `Γ`: `Γ ⊢ φ ↔ φ`. -/
theorem fderives_iff_refl (Γ φ : BForm) :
    FDerives Γ (φ.iff φ) (100 * (Γ.bSize + φ.bSize) + 100) := by
  have h := fderives_weaken Γ ((fproves_of_tree (tfIffRefl φ)).mono (tfIffRefl_size φ))
  refine h.mono ?_
  dsimp only [BForm.iff, BForm.bSize]; omega

/-- Computable Boolean check for `varsLt m φ`. -/
def varsLtBool (m : Nat) : BForm → Bool
  | .bot | .top => true
  | .var j => decide (j < m)
  | .neg φ => varsLtBool m φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => varsLtBool m φ && varsLtBool m ψ

/-- Soundness of `varsLtBool`. -/
theorem varsLt_of_bool {m : Nat} (φ : BForm) : varsLtBool m φ = true → varsLt m φ := by
  induction φ with
  | bot | top => intro _; trivial
  | var j => intro h; dsimp only [varsLt]; exact of_decide_eq_true h
  | neg φ ih => intro h; exact ih h
  | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 | imp φ ψ ih1 ih2 =>
      intro h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨ih1 h1, ih2 h2⟩

/-- Symmetry of biconditional under `Γ` with uniform size bound `M`. -/
theorem fderives_iff_symm {Γ φ ψ : BForm} {M S : Nat}
    (hΓ : Γ.bSize ≤ M) (hφ : φ.bSize ≤ M) (hψ : ψ.bSize ≤ M)
    (h : FDerives Γ (φ.iff ψ) S) :
    FDerives Γ (ψ.iff φ) (S + ruleCost M) := by
  let σ : Nat → BForm := fun | 0 => φ | 1 => ψ | _ => .bot
  let T : BForm := .imp ((BForm.var 0).iff (.var 1)) ((BForm.var 1).iff (.var 0))
  have ht : FProves (.imp (φ.iff ψ) (ψ.iff φ)) (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 2 M σ T (by decide) (by decide)
      (fun j hj => by match j with | 0 => exact hφ | 1 => exact hψ | _ + 2 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by dsimp only [T, BForm.iff, BForm.bEval]; cases v 0 <;> cases v 1 <;> rfl)
  refine (fderives_apply1 ht h).mono (ruleCost_absorb ?_)
  dsimp only [BForm.iff, BForm.bSize]; omega

/-- Transitivity of biconditional under `Γ`: strictly additive in `S₁ + S₂`. -/
theorem fderives_iff_trans {Γ φ ψ χ : BForm} {M S₁ S₂ : Nat}
    (hΓ : Γ.bSize ≤ M) (hφ : φ.bSize ≤ M) (hψ : ψ.bSize ≤ M) (hχ : χ.bSize ≤ M)
    (h₁ : FDerives Γ (φ.iff ψ) S₁) (h₂ : FDerives Γ (ψ.iff χ) S₂) :
    FDerives Γ (φ.iff χ) (S₁ + S₂ + ruleCost M) := by
  let σ : Nat → BForm := fun | 0 => φ | 1 => ψ | 2 => χ | _ => .bot
  let T : BForm :=
    .imp ((BForm.var 0).iff (.var 1))
      (.imp ((BForm.var 1).iff (.var 2)) ((BForm.var 0).iff (.var 2)))
  have ht : FProves (.imp (φ.iff ψ) (.imp (ψ.iff χ) (φ.iff χ))) (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 3 M σ T (by decide) (by decide)
      (fun j hj => by match j with | 0 => exact hφ | 1 => exact hψ | 2 => exact hχ | _ + 3 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by
        dsimp only [T, BForm.iff, BForm.bEval]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
  refine (fderives_apply2 ht h₁ h₂).mono (ruleCost_absorb ?_)
  dsimp only [BForm.iff, BForm.bSize]; omega

/-- Forward elimination of biconditional under `Γ`: from `Γ ⊢ φ ↔ ψ` and `Γ ⊢ φ` derive `Γ ⊢ ψ`. -/
theorem fderives_iff_mp {Γ φ ψ : BForm} {S₁ S₂ : Nat}
    (h₁ : FDerives Γ (φ.iff ψ) S₁) (h₂ : FDerives Γ φ S₂) :
    FDerives Γ ψ (S₁ + S₂ + 40 * (Γ.bSize + φ.bSize + ψ.bSize) + 80) := by
  have hmp := fderives_andEL h₁
  refine (fderives_mp hmp h₂).mono ?_
  dsimp only [BForm.iff, BForm.bSize]; omega

/-- Backward elimination of biconditional under `Γ`: from `Γ ⊢ φ ↔ ψ` and `Γ ⊢ ψ` derive `Γ ⊢ φ`. -/
theorem fderives_iff_mpr {Γ φ ψ : BForm} {S₁ S₂ : Nat}
    (h₁ : FDerives Γ (φ.iff ψ) S₁) (h₂ : FDerives Γ ψ S₂) :
    FDerives Γ φ (S₁ + S₂ + 40 * (Γ.bSize + φ.bSize + ψ.bSize) + 80) := by
  have hmpr := fderives_andER h₁
  refine (fderives_mp hmpr h₂).mono ?_
  dsimp only [BForm.iff, BForm.bSize]; omega

/-- Congruence for negation under `Γ`. -/
theorem fderives_cong_neg {Γ a b : BForm} {M S : Nat}
    (hΓ : Γ.bSize ≤ M) (ha : a.bSize ≤ M) (hb : b.bSize ≤ M)
    (h : FDerives Γ (a.iff b) S) :
    FDerives Γ ((BForm.neg a).iff (.neg b)) (S + ruleCost M) := by
  let σ : Nat → BForm := fun | 0 => a | 1 => b | _ => .bot
  let T : BForm := .imp ((BForm.var 0).iff (.var 1)) ((BForm.neg (.var 0)).iff (.neg (.var 1)))
  have ht : FProves (.imp (a.iff b) ((BForm.neg a).iff (.neg b))) (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 2 M σ T (by decide) (by decide)
      (fun j hj => by match j with | 0 => exact ha | 1 => exact hb | _ + 2 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by dsimp only [T, BForm.iff, BForm.bEval]; cases v 0 <;> cases v 1 <;> rfl)
  refine (fderives_apply1 ht h).mono (ruleCost_absorb ?_)
  dsimp only [BForm.iff, BForm.bSize]; omega

/-- Congruence for conjunction under `Γ`. -/
theorem fderives_cong_and {Γ a₁ a₂ b₁ b₂ : BForm} {M S₁ S₂ : Nat}
    (hΓ : Γ.bSize ≤ M) (ha₁ : a₁.bSize ≤ M) (ha₂ : a₂.bSize ≤ M)
    (hb₁ : b₁.bSize ≤ M) (hb₂ : b₂.bSize ≤ M)
    (h₁ : FDerives Γ (a₁.iff a₂) S₁) (h₂ : FDerives Γ (b₁.iff b₂) S₂) :
    FDerives Γ ((BForm.and a₁ b₁).iff (.and a₂ b₂)) (S₁ + S₂ + ruleCost M) := by
  let σ : Nat → BForm := fun | 0 => a₁ | 1 => a₂ | 2 => b₁ | 3 => b₂ | _ => .bot
  let T : BForm :=
    .imp ((BForm.var 0).iff (.var 1))
      (.imp ((BForm.var 2).iff (.var 3))
        ((BForm.and (.var 0) (.var 2)).iff (.and (.var 1) (.var 3))))
  have ht : FProves (.imp (a₁.iff a₂) (.imp (b₁.iff b₂) ((BForm.and a₁ b₁).iff (.and a₂ b₂))))
      (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 4 M σ T (by decide) (by decide)
      (fun j hj => by
        match j with
        | 0 => exact ha₁ | 1 => exact ha₂ | 2 => exact hb₁ | 3 => exact hb₂ | _ + 4 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by
        dsimp only [T, BForm.iff, BForm.bEval]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
  refine (fderives_apply2 ht h₁ h₂).mono (ruleCost_absorb ?_)
  dsimp only [BForm.iff, BForm.bSize]; omega

/-- Congruence for disjunction under `Γ`. -/
theorem fderives_cong_or {Γ a₁ a₂ b₁ b₂ : BForm} {M S₁ S₂ : Nat}
    (hΓ : Γ.bSize ≤ M) (ha₁ : a₁.bSize ≤ M) (ha₂ : a₂.bSize ≤ M)
    (hb₁ : b₁.bSize ≤ M) (hb₂ : b₂.bSize ≤ M)
    (h₁ : FDerives Γ (a₁.iff a₂) S₁) (h₂ : FDerives Γ (b₁.iff b₂) S₂) :
    FDerives Γ ((BForm.or a₁ b₁).iff (.or a₂ b₂)) (S₁ + S₂ + ruleCost M) := by
  let σ : Nat → BForm := fun | 0 => a₁ | 1 => a₂ | 2 => b₁ | 3 => b₂ | _ => .bot
  let T : BForm :=
    .imp ((BForm.var 0).iff (.var 1))
      (.imp ((BForm.var 2).iff (.var 3))
        ((BForm.or (.var 0) (.var 2)).iff (.or (.var 1) (.var 3))))
  have ht : FProves (.imp (a₁.iff a₂) (.imp (b₁.iff b₂) ((BForm.or a₁ b₁).iff (.or a₂ b₂))))
      (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 4 M σ T (by decide) (by decide)
      (fun j hj => by
        match j with
        | 0 => exact ha₁ | 1 => exact ha₂ | 2 => exact hb₁ | 3 => exact hb₂ | _ + 4 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by
        dsimp only [T, BForm.iff, BForm.bEval]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
  refine (fderives_apply2 ht h₁ h₂).mono (ruleCost_absorb ?_)
  dsimp only [BForm.iff, BForm.bSize]; omega

/-- Congruence for biconditional under `Γ`. -/
theorem fderives_cong_iff {Γ a₁ a₂ b₁ b₂ : BForm} {M S₁ S₂ : Nat}
    (hΓ : Γ.bSize ≤ M) (ha₁ : a₁.bSize ≤ M) (ha₂ : a₂.bSize ≤ M)
    (hb₁ : b₁.bSize ≤ M) (hb₂ : b₂.bSize ≤ M)
    (h₁ : FDerives Γ (a₁.iff a₂) S₁) (h₂ : FDerives Γ (b₁.iff b₂) S₂) :
    FDerives Γ ((a₁.iff b₁).iff (a₂.iff b₂)) (S₁ + S₂ + ruleCost M) := by
  let σ : Nat → BForm := fun | 0 => a₁ | 1 => a₂ | 2 => b₁ | 3 => b₂ | _ => .bot
  let T : BForm :=
    .imp ((BForm.var 0).iff (.var 1))
      (.imp ((BForm.var 2).iff (.var 3))
        (((BForm.var 0).iff (.var 2)).iff ((BForm.var 1).iff (.var 3))))
  have ht : FProves (.imp (a₁.iff a₂) (.imp (b₁.iff b₂) ((a₁.iff b₁).iff (a₂.iff b₂))))
      (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 4 M σ T (by decide) (by decide)
      (fun j hj => by
        match j with
        | 0 => exact ha₁ | 1 => exact ha₂ | 2 => exact hb₁ | 3 => exact hb₂ | _ + 4 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by
        dsimp only [T, BForm.iff, BForm.bEval]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
  refine (fderives_apply2 ht h₁ h₂).mono (ruleCost_absorb ?_)
  dsimp only [BForm.iff, BForm.bSize]; omega

/-- Binary exclusive-or formula `(a ∧ ¬b) ∨ (¬a ∧ b)`. -/
def xor2 (a b : BForm) : BForm :=
  .or (.and a (.neg b)) (.and (.neg a) b)

/-- Ternary exclusive-or formula `xor2 (xor2 a b) c`. -/
def xor3 (a b c : BForm) : BForm :=
  xor2 (xor2 a b) c

/-- Ternary majority formula `(a ∧ b) ∨ (c ∧ (a ∨ b))`. -/
def maj3 (a b c : BForm) : BForm :=
  .or (.and a b) (.and c (.or a b))

/-- Boolean evaluation of `xor2`. -/
@[simp] theorem bEval_xor2 (ρ : Nat → Bool) (a b : BForm) :
    (xor2 a b).bEval ρ = xor (a.bEval ρ) (b.bEval ρ) := by
  dsimp only [xor2, BForm.bEval]
  cases a.bEval ρ <;> cases b.bEval ρ <;> rfl

/-- Boolean evaluation of `xor3`. -/
@[simp] theorem bEval_xor3 (ρ : Nat → Bool) (a b c : BForm) :
    (xor3 a b c).bEval ρ = xor (xor (a.bEval ρ) (b.bEval ρ)) (c.bEval ρ) := by
  dsimp only [xor3]
  rw [bEval_xor2, bEval_xor2]

/-- Boolean evaluation of `maj3`. -/
@[simp] theorem bEval_maj3 (ρ : Nat → Bool) (a b c : BForm) :
    (maj3 a b c).bEval ρ =
      ((a.bEval ρ && b.bEval ρ) || (c.bEval ρ && (a.bEval ρ || b.bEval ρ))) := rfl

/-- Exact size of `xor2`. -/
theorem bSize_xor2 (a b : BForm) : (xor2 a b).bSize = 2 * a.bSize + 2 * b.bSize + 5 := by
  dsimp only [xor2, BForm.bSize]; omega

/-- Exact size of `xor3`. -/
theorem bSize_xor3 (a b c : BForm) :
    (xor3 a b c).bSize = 4 * a.bSize + 4 * b.bSize + 2 * c.bSize + 15 := by
  dsimp only [xor3]; rw [bSize_xor2, bSize_xor2]; omega

/-- Exact size of `maj3`. -/
theorem bSize_maj3 (a b c : BForm) :
    (maj3 a b c).bSize = 2 * a.bSize + 2 * b.bSize + c.bSize + 4 := by
  dsimp only [maj3, BForm.bSize]; omega

/-- Congruence for `xor2` under `Γ`. -/
theorem fderives_cong_xor2 {Γ a₁ a₂ b₁ b₂ : BForm} {M S₁ S₂ : Nat}
    (hΓ : Γ.bSize ≤ M) (ha₁ : a₁.bSize ≤ M) (ha₂ : a₂.bSize ≤ M)
    (hb₁ : b₁.bSize ≤ M) (hb₂ : b₂.bSize ≤ M)
    (h₁ : FDerives Γ (a₁.iff a₂) S₁) (h₂ : FDerives Γ (b₁.iff b₂) S₂) :
    FDerives Γ ((xor2 a₁ b₁).iff (xor2 a₂ b₂)) (S₁ + S₂ + ruleCost M) := by
  let σ : Nat → BForm := fun | 0 => a₁ | 1 => a₂ | 2 => b₁ | 3 => b₂ | _ => .bot
  let T : BForm :=
    .imp ((BForm.var 0).iff (.var 1))
      (.imp ((BForm.var 2).iff (.var 3))
        ((xor2 (.var 0) (.var 2)).iff (xor2 (.var 1) (.var 3))))
  have ht : FProves (.imp (a₁.iff a₂) (.imp (b₁.iff b₂) ((xor2 a₁ b₁).iff (xor2 a₂ b₂))))
      (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 4 M σ T (by decide) (by decide)
      (fun j hj => by
        match j with
        | 0 => exact ha₁ | 1 => exact ha₂ | 2 => exact hb₁ | 3 => exact hb₂ | _ + 4 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by
        dsimp only [T, BForm.iff, xor2, BForm.bEval]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
  refine (fderives_apply2 ht h₁ h₂).mono (ruleCost_absorb ?_)
  have h1 := bSize_xor2 a₁ b₁; have h2 := bSize_xor2 a₂ b₂
  dsimp only [BForm.iff, BForm.bSize] at *; omega

/-- Congruence for `xor3` under `Γ`. -/
theorem fderives_cong_xor3 {Γ a₁ a₂ b₁ b₂ c₁ c₂ : BForm} {M S₁ S₂ S₃ : Nat}
    (hΓ : Γ.bSize ≤ M) (ha₁ : a₁.bSize ≤ M) (ha₂ : a₂.bSize ≤ M)
    (hb₁ : b₁.bSize ≤ M) (hb₂ : b₂.bSize ≤ M) (hc₁ : c₁.bSize ≤ M) (hc₂ : c₂.bSize ≤ M)
    (h₁ : FDerives Γ (a₁.iff a₂) S₁) (h₂ : FDerives Γ (b₁.iff b₂) S₂)
    (h₃ : FDerives Γ (c₁.iff c₂) S₃) :
    FDerives Γ ((xor3 a₁ b₁ c₁).iff (xor3 a₂ b₂ c₂)) (S₁ + S₂ + S₃ + 10 * ruleCost M) := by
  have hab := fderives_cong_xor2 hΓ ha₁ ha₂ hb₁ hb₂ h₁ h₂
  have h1 : (xor2 a₁ b₁).bSize ≤ 4 * M + 5 := by rw [bSize_xor2]; omega
  have h2 : (xor2 a₂ b₂).bSize ≤ 4 * M + 5 := by rw [bSize_xor2]; omega
  have hall := fderives_cong_xor2 (M := 4 * M + 5) (by omega) h1 h2 (by omega) (by omega) hab h₃
  refine hall.mono ?_
  dsimp only [ruleCost]; omega

/-- Congruence for `maj3` under `Γ`. -/
theorem fderives_cong_maj3 {Γ a₁ a₂ b₁ b₂ c₁ c₂ : BForm} {M S₁ S₂ S₃ : Nat}
    (hΓ : Γ.bSize ≤ M) (ha₁ : a₁.bSize ≤ M) (ha₂ : a₂.bSize ≤ M)
    (hb₁ : b₁.bSize ≤ M) (hb₂ : b₂.bSize ≤ M) (hc₁ : c₁.bSize ≤ M) (hc₂ : c₂.bSize ≤ M)
    (h₁ : FDerives Γ (a₁.iff a₂) S₁) (h₂ : FDerives Γ (b₁.iff b₂) S₂)
    (h₃ : FDerives Γ (c₁.iff c₂) S₃) :
    FDerives Γ ((maj3 a₁ b₁ c₁).iff (maj3 a₂ b₂ c₂))
      (2 * S₁ + 2 * S₂ + S₃ + 16 * ruleCost M) := by
  have hand := fderives_cong_and hΓ ha₁ ha₂ hb₁ hb₂ h₁ h₂
  have hor := fderives_cong_or hΓ ha₁ ha₂ hb₁ hb₂ h₁ h₂
  have hM1 : (BForm.and a₁ b₁).bSize ≤ 2 * M + 1 := by dsimp only [BForm.bSize]; omega
  have hM2 : (BForm.and a₂ b₂).bSize ≤ 2 * M + 1 := by dsimp only [BForm.bSize]; omega
  have hM3 : (BForm.or a₁ b₁).bSize ≤ 2 * M + 1 := by dsimp only [BForm.bSize]; omega
  have hM4 : (BForm.or a₂ b₂).bSize ≤ 2 * M + 1 := by dsimp only [BForm.bSize]; omega
  have hand2 := fderives_cong_and (M := 2 * M + 1) (by omega) (by omega) (by omega) hM3 hM4 h₃ hor
  have hM5 : (BForm.and c₁ (.or a₁ b₁)).bSize ≤ 3 * M + 2 := by dsimp only [BForm.bSize]; omega
  have hM6 : (BForm.and c₂ (.or a₂ b₂)).bSize ≤ 3 * M + 2 := by dsimp only [BForm.bSize]; omega
  have hall := fderives_cong_or (M := 3 * M + 2) (by omega) (by omega) (by omega) hM5 hM6 hand hand2
  refine hall.mono ?_
  dsimp only [ruleCost]; omega

/-- Congruence for `iteForm` under `Γ`. -/
theorem fderives_cong_ite {Γ c₁ c₂ t₁ t₂ f₁ f₂ : BForm} {M S₁ S₂ S₃ : Nat}
    (hΓ : Γ.bSize ≤ M) (hc₁ : c₁.bSize ≤ M) (hc₂ : c₂.bSize ≤ M)
    (ht₁ : t₁.bSize ≤ M) (ht₂ : t₂.bSize ≤ M) (hf₁ : f₁.bSize ≤ M) (hf₂ : f₂.bSize ≤ M)
    (h₁ : FDerives Γ (c₁.iff c₂) S₁) (h₂ : FDerives Γ (t₁.iff t₂) S₂)
    (h₃ : FDerives Γ (f₁.iff f₂) S₃) :
    FDerives Γ ((iteForm c₁ t₁ f₁).iff (iteForm c₂ t₂ f₂))
      (2 * S₁ + S₂ + S₃ + 16 * ruleCost M) := by
  have ht := fderives_cong_and hΓ hc₁ hc₂ ht₁ ht₂ h₁ h₂
  have hnc := fderives_cong_neg hΓ hc₁ hc₂ h₁
  have hnf1 : (BForm.neg c₁).bSize ≤ M + 1 := by dsimp only [BForm.bSize]; omega
  have hnf2 : (BForm.neg c₂).bSize ≤ M + 1 := by dsimp only [BForm.bSize]; omega
  have hf := fderives_cong_and (M := M + 1) (by omega) hnf1 hnf2 (by omega) (by omega) hnc h₃
  have h1 : (BForm.and c₁ t₁).bSize ≤ 2 * M + 2 := by dsimp only [BForm.bSize]; omega
  have h2 : (BForm.and c₂ t₂).bSize ≤ 2 * M + 2 := by dsimp only [BForm.bSize]; omega
  have h3 : (BForm.and (.neg c₁) f₁).bSize ≤ 2 * M + 2 := by dsimp only [BForm.bSize]; omega
  have h4 : (BForm.and (.neg c₂) f₂).bSize ≤ 2 * M + 2 := by dsimp only [BForm.bSize]; omega
  have hall := fderives_cong_or (M := 2 * M + 2) (by omega) h1 h2 h3 h4 ht hf
  refine hall.mono ?_
  dsimp only [ruleCost]; omega

/-- Right-nested list conjunction of binary propositional formulas. -/
def conjList : List BForm → BForm
  | [] => .top
  | [φ] => φ
  | φ :: rest => .and φ (conjList rest)

/-- Right-nested list disjunction of binary propositional formulas. -/
def orList : List BForm → BForm
  | [] => .bot
  | [φ] => φ
  | φ :: rest => .or φ (orList rest)

/-- Semantic evaluation of `conjList`. -/
theorem bEval_conjList (ρ : Nat → Bool) :
    ∀ L : List BForm, (conjList L).bEval ρ = L.all (fun φ => φ.bEval ρ)
  | [] => rfl
  | [φ] => by simp [conjList]
  | φ :: ψ :: rest => by
      dsimp only [conjList, BForm.bEval]
      rw [bEval_conjList ρ (ψ :: rest)]
      simp

/-- Semantic evaluation of `orList`. -/
theorem bEval_orList (ρ : Nat → Bool) :
    ∀ L : List BForm, (orList L).bEval ρ = L.any (fun φ => φ.bEval ρ)
  | [] => rfl
  | [φ] => by simp [orList]
  | φ :: ψ :: rest => by
      dsimp only [orList, BForm.bEval]
      rw [bEval_orList ρ (ψ :: rest)]
      simp

/-- Linear size bound for `conjList`. -/
theorem bSize_conjList_le : ∀ (L : List BForm) (M : Nat),
    (∀ φ ∈ L, φ.bSize ≤ M) → (conjList L).bSize ≤ L.length * (M + 1) + 1
  | [], _, _ => by dsimp only [conjList, BForm.bSize, List.length_nil]; omega
  | [φ], M, h => by
      have := h φ (List.mem_cons_self ..)
      dsimp only [conjList, List.length_singleton]; omega
  | φ :: ψ :: rest, M, h => by
      have h1 := h φ (List.mem_cons_self ..)
      have ih := bSize_conjList_le (ψ :: rest) M (fun x hx => h x (List.mem_cons_of_mem φ hx))
      dsimp only [conjList, BForm.bSize, List.length_cons] at ih ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Linear size bound for `orList`. -/
theorem bSize_orList_le : ∀ (L : List BForm) (M : Nat),
    (∀ φ ∈ L, φ.bSize ≤ M) → (orList L).bSize ≤ L.length * (M + 1) + 1
  | [], _, _ => by dsimp only [orList, BForm.bSize, List.length_nil]; omega
  | [φ], M, h => by
      have := h φ (List.mem_cons_self ..)
      dsimp only [orList, List.length_singleton]; omega
  | φ :: ψ :: rest, M, h => by
      have h1 := h φ (List.mem_cons_self ..)
      have ih := bSize_orList_le (ψ :: rest) M (fun x hx => h x (List.mem_cons_of_mem φ hx))
      dsimp only [orList, BForm.bSize, List.length_cons] at ih ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Helper arithmetic lemma for `fderives_conjList_intro`. -/
private theorem conjList_intro_step (k S G M sz1 sz2 : Nat)
    (h1 : sz1 ≤ M) (h2 : sz2 ≤ k * (M + 1) + 1) :
    S + (k + 1) * (S + 50 * (G + k * (M + 1) + M + 2)) + 20 * G + 24 * sz1 + 24 * sz2 + 50 ≤
    (k + 2) * (S + 50 * (G + (k + 1) * (M + 1) + M + 2)) := by
  have hk : k * (M + 1) ≤ (k + 1) * (M + 1) := Nat.mul_le_mul_right _ (Nat.le_succ k)
  have hmul : (k + 1) * (S + 50 * (G + k * (M + 1) + M + 2)) ≤
      (k + 1) * (S + 50 * (G + (k + 1) * (M + 1) + M + 2)) :=
    Nat.mul_le_mul_left _ (by omega)
  have hsplit : (k + 2) * (S + 50 * (G + (k + 1) * (M + 1) + M + 2)) =
      (k + 1) * (S + 50 * (G + (k + 1) * (M + 1) + M + 2)) +
      (S + 50 * (G + (k + 1) * (M + 1) + M + 2)) := by
    rw [show k + 2 = (k + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
  omega

/-- Derive `conjList L` from derivations of every element of `L`. -/
theorem fderives_conjList_intro (Γ : BForm) (M S : Nat) :
    ∀ L : List BForm, (∀ φ ∈ L, φ.bSize ≤ M) → (∀ φ ∈ L, FDerives Γ φ S) →
      FDerives Γ (conjList L) ((L.length + 1) * (S + 50 * (Γ.bSize + L.length * (M + 1) + M + 2)))
  | [], _, _ => by
      have hw := fderives_weaken Γ (fproves_ax .axTop)
      exact hw.mono (by dsimp only [FregeAxiom.formula, BForm.bSize, List.length_nil]; omega)
  | [φ], _, hd => by
      have h := hd φ (List.mem_cons_self ..)
      exact h.mono (by dsimp only [List.length_singleton]; omega)
  | φ :: ψ :: rest, hM, hd => by
      have hφ := hd φ (List.mem_cons_self ..)
      have htail := fderives_conjList_intro Γ M S (ψ :: rest)
        (fun x hx => hM x (List.mem_cons_of_mem φ hx))
        (fun x hx => hd x (List.mem_cons_of_mem φ hx))
      have hand := fderives_andI hφ htail
      have hφM := hM φ (List.mem_cons_self ..)
      have hsz := bSize_conjList_le (ψ :: rest) M (fun x hx => hM x (List.mem_cons_of_mem φ hx))
      refine hand.mono ?_
      dsimp only [List.length_cons] at hsz ⊢
      exact conjList_intro_step (rest.length + 1) S Γ.bSize M φ.bSize
        (conjList (ψ :: rest)).bSize hφM hsz

/-- Helper arithmetic lemma for `fderives_conjList_elim`. -/
private theorem conjList_elim_step (k M sz1 sz2 sz3 : Nat)
    (h1 : sz1 ≤ M) (h2 : sz2 ≤ k * (M + 1) + 1) (h3 : sz3 ≤ M) :
    (sz1 + sz2 + 1 + sz2 + 1) + 50 * (k + 1) * (k * (M + 1) + M + 2) +
      10 * (sz1 + sz2 + 1) + 8 * sz2 + 8 * sz3 + 20 ≤
    50 * (k + 2) * ((k + 1) * (M + 1) + M + 2) := by
  have hk : k * (M + 1) ≤ (k + 1) * (M + 1) := Nat.mul_le_mul_right _ (Nat.le_succ k)
  have hmul : 50 * (k + 1) * (k * (M + 1) + M + 2) ≤
      50 * (k + 1) * ((k + 1) * (M + 1) + M + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hsplit : 50 * (k + 2) * ((k + 1) * (M + 1) + M + 2) =
      50 * (k + 1) * ((k + 1) * (M + 1) + M + 2) + 50 * ((k + 1) * (M + 1) + M + 2) := by
    rw [show k + 2 = (k + 1) + 1 from rfl, Nat.mul_add 50 (k + 1) 1, Nat.mul_one, Nat.add_mul]
  omega

/-- Project any member `φ ∈ L` from `conjList L`. -/
theorem fderives_conjList_elim (M : Nat) :
    ∀ (L : List BForm), (∀ ψ ∈ L, ψ.bSize ≤ M) →
      ∀ φ ∈ L, FDerives (conjList L) φ (50 * (L.length + 1) * (L.length * (M + 1) + M + 2))
  | [], _, _, h => nomatch h
  | [ψ], hM, φ, h => by
      obtain rfl := List.mem_singleton.mp h
      have hψ := hM φ (List.mem_cons_self ..)
      exact (fderives_id φ).mono (by dsimp only [List.length_singleton]; omega)
  | ψ :: χ :: rest, hM, φ, h => by
      have hψM := hM ψ (List.mem_cons_self ..)
      have htailM : ∀ x ∈ χ :: rest, x.bSize ≤ M := fun x hx => hM x (List.mem_cons_of_mem ψ hx)
      have htailSz := bSize_conjList_le (χ :: rest) M htailM
      rcases List.mem_cons.mp h with rfl | hmem
      · have hax := fproves_ax (.axAndEL φ (conjList (χ :: rest)))
        refine hax.mono ?_
        dsimp only [FregeAxiom.formula, BForm.bSize, List.length_cons] at htailSz ⊢
        have hstep : (rest.length + 1) * (M + 1) ≤ (rest.length + 1 + 1) * (M + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        have hmul : 50 * ((rest.length + 1 + 1) * (M + 1) + M + 2) ≤
            50 * (rest.length + 1 + 1 + 1) * ((rest.length + 1 + 1) * (M + 1) + M + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · have hrec := fderives_conjList_elim M (χ :: rest) htailM φ hmem
        have her := fproves_ax (.axAndER ψ (conjList (χ :: rest)))
        have hsyl := fderives_syl her hrec
        have hφM := htailM φ hmem
        refine hsyl.mono ?_
        dsimp only [FregeAxiom.formula, BForm.bSize, List.length_cons] at htailSz ⊢
        exact conjList_elim_step (rest.length + 1) M ψ.bSize (conjList (χ :: rest)).bSize
          φ.bSize hψM htailSz hφM

/-- Helper arithmetic lemma for `fproves_of_taut7`. -/
private theorem taut7_arith (M a b c : Nat)
    (h1 : a ≤ 700 * (10000 * (8 * (7 * (M + 2) + 1) + 700 * (M + 1) + 2) + 20000))
    (h2 : b ≤ 60000 * (7 * (M + 2) + M + 700 * (M + 1) + 2) + 120000)
    (h3 : c ≤ 700 * (M + 1)) :
    128 * (a + b) + c + 2 ≤ 10 ^ 12 * (M + 1) := by omega

/-- Corollary of `fproves_of_taut` for templates with `≤ 7` atoms and `T.bSize ≤ 700`. -/
theorem fproves_of_taut7 (m M : Nat) (σ : Nat → BForm) (T : BForm)
    (hm : m ≤ 7) (hTsz : T.bSize ≤ 700)
    (hM : ∀ j < m, (σ j).bSize ≤ M)
    (hvars : varsLt m T)
    (htaut : ∀ v : Nat → Bool, T.bEval v = true) :
    FProves (substBForm σ T) (10 ^ 12 * (M + 1)) := by
  have h := fproves_of_taut m M σ T hM hvars htaut
  refine h.mono ?_
  have hpow : 2 ^ m ≤ 128 := Nat.le_trans (Nat.pow_le_pow_right (by omega) hm) (by decide)
  have hm2 : m * (M + 2) ≤ 7 * (M + 2) := Nat.mul_le_mul_right _ hm
  have hK : (m + 1) * (m * (M + 2) + 1) ≤ 8 * (7 * (M + 2) + 1) :=
    Nat.mul_le_mul (Nat.succ_le_succ hm) (Nat.succ_le_succ hm2)
  have hTM : T.bSize * (M + 1) ≤ 700 * (M + 1) := Nat.mul_le_mul_right _ hTsz
  have hinner :
      T.bSize * (10000 * ((m + 1) * (m * (M + 2) + 1) + T.bSize * (M + 1) + 2) + 20000) ≤
      700 * (10000 * (8 * (7 * (M + 2) + 1) + 700 * (M + 1) + 2) + 20000) :=
    Nat.mul_le_mul hTsz (Nat.add_le_add_right (Nat.mul_le_mul_left 10000
      (Nat.add_le_add_right (Nat.add_le_add hK hTM) 2)) 20000)
  have hsecond :
      60000 * (m * (M + 2) + M + T.bSize * (M + 1) + 2) + 120000 ≤
      60000 * (7 * (M + 2) + M + 700 * (M + 1) + 2) + 120000 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 60000
      (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hm2 M) hTM) 2)) 120000
  have hmul :
      2 ^ m * (T.bSize * (10000 * ((m + 1) * (m * (M + 2) + 1) + T.bSize * (M + 1) + 2) + 20000) +
        (60000 * (m * (M + 2) + M + T.bSize * (M + 1) + 2) + 120000)) ≤
      128 * (T.bSize * (10000 * ((m + 1) * (m * (M + 2) + 1) + T.bSize * (M + 1) + 2) + 20000) +
        (60000 * (m * (M + 2) + M + T.bSize * (M + 1) + 2) + 120000)) :=
    Nat.mul_le_mul_right _ hpow
  rw [Nat.add_assoc (T.bSize * _) (60000 * _) 120000]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hmul (Nat.le_refl _)) 2)
    (taut7_arith M _ _ _ hinner hsecond hTM)

/-! ## Section 2: Fixed-Width Binary Integer Formulas (`BVec W`), CSA Trees, and Ring Laws -/

/-- A `W`-bit little-endian binary integer represented as `W` propositional formulas. -/
abbrev BVec (W : Nat) := Fin W → BForm

/-- Uniform bit-formula size bound for a `BVec W`. -/
def BVec.maxSz {W : Nat} (A : BVec W) (M : Nat) : Prop :=
  ∀ j : Fin W, (A j).bSize ≤ M

/-- Monotonicity of `BVec.maxSz`. -/
theorem maxSz_mono {W : Nat} {A : BVec W} {M₁ M₂ : Nat}
    (h : A.maxSz M₁) (hle : M₁ ≤ M₂) : A.maxSz M₂ :=
  fun j => Nat.le_trans (h j) hle

/-- Helper computing the little-endian unsigned value of bits `0 .. k - 1`. -/
def bvecValAux {W : Nat} (ρ : Nat → Bool) (A : BVec W) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      bvecValAux ρ A k +
        if h : k < W then if (A ⟨k, h⟩).bEval ρ then 2 ^ k else 0 else 0

/-- Unsigned natural-number value `∈ [0, 2 ^ W)` denoted by a `BVec W` under assignment `ρ`. -/
def BVec.val {W : Nat} (ρ : Nat → Bool) (A : BVec W) : Nat :=
  bvecValAux ρ A W

/-- Upper bound `bvecValAux ρ A k < 2 ^ k`. -/
theorem bvecValAux_lt {W : Nat} (ρ : Nat → Bool) (A : BVec W) :
    ∀ k : Nat, bvecValAux ρ A k < 2 ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => by
      have ih := bvecValAux_lt ρ A k
      dsimp only [bvecValAux]
      rw [Nat.pow_succ, Nat.mul_two]
      split
      · split <;> omega
      · omega

/-- Every `BVec W` evaluates to a natural number strictly less than `2 ^ W`. -/
theorem BVec.val_lt {W : Nat} (ρ : Nat → Bool) (A : BVec W) : A.val ρ < 2 ^ W :=
  bvecValAux_lt ρ A W

/-- Constant `W`-bit vector encoding `n % 2 ^ W`. -/
def constVec (W n : Nat) : BVec W :=
  fun j => if n.testBit j.val then .top else .bot

/-- All-zero `W`-bit vector. -/
def zeroVec (W : Nat) : BVec W := fun _ => .bot

/-- Constant `1` as a `W`-bit vector. -/
def oneVec (W : Nat) : BVec W := constVec W 1

/-- Left-shift of a `W`-bit vector by `s` bits (modulo `2 ^ W`). -/
def shiftLVec {W : Nat} (A : BVec W) (s : Nat) : BVec W :=
  fun j => if h : s ≤ j.val then A ⟨j.val - s, by omega⟩ else .bot

/-- Conditional bit-vector multiplexer `iteVec c A B`. -/
def iteVec {W : Nat} (c : BForm) (A B : BVec W) : BVec W :=
  fun j => iteForm c (A j) (B j)

/-- Every bit of `constVec W n` has size `1`. -/
theorem maxSz_constVec (W n : Nat) : (constVec W n).maxSz 1 := fun j => by
  dsimp only [constVec]; split <;> exact Nat.le_refl 1

/-- Every bit of `zeroVec W` has size `1`. -/
theorem maxSz_zeroVec (W : Nat) : (zeroVec W).maxSz 1 := fun _ => Nat.le_refl 1

/-- `shiftLVec` preserves `maxSz` for `M ≥ 1`. -/
theorem maxSz_shiftLVec {W M : Nat} {A : BVec W} (hA : A.maxSz M) (h1 : 1 ≤ M) (s : Nat) :
    (shiftLVec A s).maxSz M := fun j => by
  dsimp only [shiftLVec]
  split
  · exact hA _
  · exact h1

/-- Size bound for `iteVec`. -/
theorem maxSz_iteVec {W M : Nat} {c : BForm} {A B : BVec W}
    (hc : c.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) :
    (iteVec c A B).maxSz (4 * M + 4) := fun j => by
  dsimp only [iteVec]
  rw [bSize_iteForm]
  have ha := hA j; have hb := hB j; omega

/-- Helper: `bvecValAux ρ (constVec W n) k = n % 2 ^ k` for `k ≤ W`. -/
theorem bvecValAux_constVec (W : Nat) (ρ : Nat → Bool) (n : Nat) :
    ∀ k ≤ W, bvecValAux ρ (constVec W n) k = n % 2 ^ k
  | 0, _ => by simp [bvecValAux, Nat.mod_one]
  | k + 1, hk => by
      have ih := bvecValAux_constVec W ρ n k (by omega)
      have hltW : k < W := by omega
      dsimp only [bvecValAux]
      rw [ih]
      simp only [hltW, ↓reduceDIte]
      have hbe : (constVec W n ⟨k, hltW⟩).bEval ρ = n.testBit k := by
        dsimp only [constVec]
        rcases Bool.eq_false_or_eq_true (n.testBit k) with h | h <;> rw [h] <;> rfl
      have hmod : n % 2 ^ (k + 1) = n % 2 ^ k + (if n.testBit k then 2 ^ k else 0) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ]
        have h1 := Nat.div_add_mod n (2 ^ k); have h2 := Nat.div_add_mod (n / 2 ^ k) 2
        have hr1 : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (Nat.two_pow_pos k)
        have hr2 : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hlt : n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) < 2 ^ k * 2 := by
          cases hrem : (n / 2 ^ k) % 2 with
          | zero => omega
          | succ s => rw [show s = 0 from by omega]; omega
        have hn : n = 2 ^ k * 2 * (n / 2 ^ k / 2) + (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) := by
          have : 2 ^ k * (n / 2 ^ k) = 2 ^ k * 2 * (n / 2 ^ k / 2) + 2 ^ k * ((n / 2 ^ k) % 2) := by
            rw [Nat.mul_assoc, ← Nat.mul_add, h2]
          omega
        have hsplit : n % (2 ^ k * 2) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := by
          conv => lhs; rw [hn]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        rw [hsplit]
        cases hrem : (n / 2 ^ k) % 2 with
        | zero => simp
        | succ r => rw [show r = 0 from by omega]; simp
      rw [hbe, hmod]

/-- Exact value of `constVec W n`: `n % 2 ^ W`. -/
theorem val_constVec {W : Nat} (ρ : Nat → Bool) (n : Nat) :
    (constVec W n).val ρ = n % 2 ^ W :=
  bvecValAux_constVec W ρ n W (Nat.le_refl W)

/-- Exact value of `zeroVec W`: `0`. -/
theorem val_zeroVec {W : Nat} (ρ : Nat → Bool) : (zeroVec W).val ρ = 0 := by
  have aux : ∀ k, bvecValAux ρ (zeroVec W) k = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ r ih =>
        dsimp only [bvecValAux, zeroVec]
        rw [ih]; split <;> simp [BForm.bEval]
  exact aux W

/-- Exact value of `iteVec c A B`. -/
theorem val_iteVec {W : Nat} (ρ : Nat → Bool) (c : BForm) (A B : BVec W) :
    (iteVec c A B).val ρ = if c.bEval ρ then A.val ρ else B.val ρ := by
  have aux : ∀ k, bvecValAux ρ (iteVec c A B) k =
      if c.bEval ρ then bvecValAux ρ A k else bvecValAux ρ B k := by
    intro k
    induction k with
    | zero => cases c.bEval ρ <;> rfl
    | succ r ih =>
        dsimp only [bvecValAux, iteVec]
        rw [ih]
        cases hc : c.bEval ρ <;>
          (if hr : r < W then simp [bEval_iteForm, hc, hr] else simp [hr])
  exact aux W

/-- Propositional equality formula `eqVec A B` between two `W`-bit vectors. -/
def eqVec {W : Nat} (A B : BVec W) : BForm :=
  conjList ((List.finRange W).map fun j => (A j).iff (B j))

/-- Size bound for `eqVec`. -/
theorem bSize_eqVec_le {W M : Nat} {A B : BVec W} (hA : A.maxSz M) (hB : B.maxSz M) :
    (eqVec A B).bSize ≤ W * (4 * M + 4) + 1 := by
  dsimp only [eqVec]
  have h := bSize_conjList_le ((List.finRange W).map fun j => (A j).iff (B j)) (4 * M + 3) (by
    intro φ hφ
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hφ
    rw [BForm.bSize_iff]
    have := hA j; have := hB j; omega)
  rw [List.length_map, List.length_finRange] at h
  exact h

/-- Helper: `bvecValAux` determines bits uniquely below `k`. -/
private theorem bvecValAux_eq_iff {W : Nat} (ρ : Nat → Bool) (A B : BVec W) :
    ∀ (k : Nat) (hk : k ≤ W), bvecValAux ρ A k = bvecValAux ρ B k ↔
      ∀ j (hj : j < k), (A ⟨j, Nat.lt_of_lt_of_le hj hk⟩).bEval ρ =
        (B ⟨j, Nat.lt_of_lt_of_le hj hk⟩).bEval ρ
  | 0, _ => ⟨fun _ _ hj => absurd hj (Nat.not_lt_zero _), fun _ => rfl⟩
  | k + 1, hk => by
      have ih := bvecValAux_eq_iff ρ A B k (by omega)
      have ha := bvecValAux_lt ρ A k
      have hb := bvecValAux_lt ρ B k
      have hltW : k < W := by omega
      constructor
      · intro heq j hj
        dsimp only [bvecValAux] at heq
        simp only [hltW, ↓reduceDIte] at heq
        have hbit : (A ⟨k, hltW⟩).bEval ρ = (B ⟨k, hltW⟩).bEval ρ := by
          cases h1 : (A ⟨k, hltW⟩).bEval ρ <;> cases h2 : (B ⟨k, hltW⟩).bEval ρ
          · rfl
          · rw [h1, h2] at heq; simp at heq; omega
          · rw [h1, h2] at heq; simp at heq; omega
          · rfl
        have hlow : bvecValAux ρ A k = bvecValAux ρ B k := by
          rw [hbit] at heq; omega
        if hjk : j = k then
          subst hjk; exact hbit
        else
          exact ih.mp hlow j (by omega)
      · intro hall
        dsimp only [bvecValAux]
        simp only [hltW, ↓reduceDIte]
        rw [ih.mpr (fun j hj => hall j (by omega)), hall k (Nat.lt_succ_self k)]

/-- Exact semantic agreement: `(eqVec A B).bEval ρ = true ↔ A.val ρ = B.val ρ`. -/
theorem bEval_eqVec_iff {W : Nat} (ρ : Nat → Bool) (A B : BVec W) :
    (eqVec A B).bEval ρ = true ↔ A.val ρ = B.val ρ := by
  dsimp only [eqVec, BVec.val]
  rw [bEval_conjList, List.all_map, List.all_eq_true, bvecValAux_eq_iff ρ A B W (Nat.le_refl W)]
  constructor
  · intro h j hj
    have h1 := h ⟨j, hj⟩ (List.mem_finRange _)
    dsimp only [Function.comp_apply] at h1
    rw [BForm.bEval_iff] at h1
    exact beq_iff_eq.mp h1
  · intro h j _
    dsimp only [Function.comp_apply]
    rw [BForm.bEval_iff]
    exact beq_iff_eq.mpr (h j.val j.isLt)

/-- Lexicographic strict less-than prefix formula `ltVecAux A B k` comparing bits `< k`. -/
def ltVecAux {W : Nat} (A B : BVec W) : Nat → BForm
  | 0 => .bot
  | k + 1 =>
      if h : k < W then
        .or (.and (.neg (A ⟨k, h⟩)) (B ⟨k, h⟩))
          (.and ((A ⟨k, h⟩).iff (B ⟨k, h⟩)) (ltVecAux A B k))
      else ltVecAux A B k

/-- Strict less-than formula `ltVec A B` (`A.val < B.val`). -/
def ltVec {W : Nat} (A B : BVec W) : BForm :=
  ltVecAux A B W

/-- Less-than-or-equal formula `leVec A B := ¬(ltVec B A)`. -/
def leVec {W : Nat} (A B : BVec W) : BForm :=
  .neg (ltVec B A)

/-- Linear size bound for `ltVecAux`. -/
theorem bSize_ltVecAux_le {W M : Nat} {A B : BVec W} (hA : A.maxSz M) (hB : B.maxSz M) :
    ∀ k : Nat, (ltVecAux A B k).bSize ≤ k * (6 * M + 9) + 1
  | 0 => by dsimp only [ltVecAux, BForm.bSize]; omega
  | k + 1 => by
      have ih := bSize_ltVecAux_le hA hB k
      dsimp only [ltVecAux]
      split
      · rename_i h
        dsimp only [BForm.bSize]
        rw [BForm.bSize_iff, Nat.add_mul, Nat.one_mul]
        have := hA ⟨k, h⟩; have := hB ⟨k, h⟩; omega
      · rw [Nat.add_mul, Nat.one_mul]; omega

/-- Linear size bound for `ltVec`. -/
theorem bSize_ltVec_le {W M : Nat} {A B : BVec W} (hA : A.maxSz M) (hB : B.maxSz M) :
    (ltVec A B).bSize ≤ W * (6 * M + 9) + 1 :=
  bSize_ltVecAux_le hA hB W

/-- Semantic equivalence of `ltVecAux` with `<` on `bvecValAux`. -/
theorem bEval_ltVecAux_iff {W : Nat} (ρ : Nat → Bool) (A B : BVec W) :
    ∀ k ≤ W, (ltVecAux A B k).bEval ρ = true ↔ bvecValAux ρ A k < bvecValAux ρ B k
  | 0, _ => by simp [ltVecAux, BForm.bEval, bvecValAux]
  | k + 1, hk => by
      have ih := bEval_ltVecAux_iff ρ A B k (by omega)
      have ha := bvecValAux_lt ρ A k
      have hb := bvecValAux_lt ρ B k
      have hltW : k < W := by omega
      dsimp only [ltVecAux, bvecValAux]
      simp only [hltW, ↓reduceDIte]
      dsimp only [BForm.bEval]
      rw [BForm.bEval_iff]
      cases h1 : (A ⟨k, hltW⟩).bEval ρ <;> cases h2 : (B ⟨k, hltW⟩).bEval ρ <;>
        simp [ih] <;> omega

/-- Exact semantic agreement: `(ltVec A B).bEval ρ = true ↔ A.val ρ < B.val ρ`. -/
theorem bEval_ltVec_iff {W : Nat} (ρ : Nat → Bool) (A B : BVec W) :
    (ltVec A B).bEval ρ = true ↔ A.val ρ < B.val ρ :=
  bEval_ltVecAux_iff ρ A B W (Nat.le_refl W)

/-- Exact semantic agreement: `(leVec A B).bEval ρ = true ↔ A.val ρ ≤ B.val ρ`. -/
theorem bEval_leVec_iff {W : Nat} (ρ : Nat → Bool) (A B : BVec W) :
    (leVec A B).bEval ρ = true ↔ A.val ρ ≤ B.val ρ := by
  dsimp only [leVec, BForm.bEval]
  have h := bEval_ltVec_iff ρ B A
  cases hlt : (ltVec B A).bEval ρ <;> simp [hlt] at h ⊢ <;> omega

/-- Carry bit into position `j` of `addVecW A B` (linear size in `j`). -/
def carryBit {W : Nat} (A B : BVec W) : Nat → BForm
  | 0 => .bot
  | j + 1 =>
      if h : j < W then
        .or (.and (A ⟨j, h⟩) (B ⟨j, h⟩))
          (.and (.or (A ⟨j, h⟩) (B ⟨j, h⟩)) (carryBit A B j))
      else .bot

/-- Fixed-width `W`-bit binary addition `addVecW A B` (modulo `2 ^ W`). -/
def addVecW {W : Nat} (A B : BVec W) : BVec W :=
  fun j => xor3 (A j) (B j) (carryBit A B j.val)

/-- Linear size bound for `carryBit A B j`. -/
theorem bSize_carryBit_le {W M : Nat} {A B : BVec W} (hA : A.maxSz M) (hB : B.maxSz M) :
    ∀ j : Nat, (carryBit A B j).bSize ≤ j * (4 * M + 5) + 1
  | 0 => by dsimp only [carryBit, BForm.bSize]; omega
  | j + 1 => by
      have ih := bSize_carryBit_le hA hB j
      dsimp only [carryBit]
      split
      · rename_i h
        dsimp only [BForm.bSize]
        rw [Nat.add_mul, Nat.one_mul]
        have := hA ⟨j, h⟩; have := hB ⟨j, h⟩; omega
      · dsimp only [BForm.bSize]; omega

/-- Linear size bound for every bit of `addVecW A B`. -/
theorem maxSz_addVecW {W M : Nat} {A B : BVec W} (hA : A.maxSz M) (hB : B.maxSz M) :
    (addVecW A B).maxSz (W * (8 * M + 10) + 8 * M + 18) := fun j => by
  dsimp only [addVecW]
  rw [bSize_xor3]
  have ha := hA j; have hb := hB j
  have hc := bSize_carryBit_le hA hB j.val
  have hj : j.val * (4 * M + 5) ≤ W * (4 * M + 5) := Nat.mul_le_mul_right _ (Nat.le_of_lt j.isLt)
  have h2 : 2 * (W * (4 * M + 5)) = W * (8 * M + 10) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 W, Nat.mul_assoc, Nat.mul_add, ← Nat.mul_assoc]
  omega

/-- Semantic invariant for `addVecW`: exact sum with carry out at prefix `k ≤ W`. -/
theorem bvecValAux_addVecW {W : Nat} (ρ : Nat → Bool) (A B : BVec W) :
    ∀ k ≤ W,
      bvecValAux ρ (addVecW A B) k + (if (carryBit A B k).bEval ρ then 2 ^ k else 0) =
      bvecValAux ρ A k + bvecValAux ρ B k
  | 0, _ => by simp [bvecValAux, carryBit, BForm.bEval]
  | k + 1, hk => by
      have ih := bvecValAux_addVecW ρ A B k (by omega)
      have hltW : k < W := by omega
      simp only [bvecValAux, addVecW, carryBit, hltW, ↓reduceDIte, BForm.bEval, bEval_xor3]
      rw [Nat.pow_succ, Nat.mul_two]
      cases h1 : (A ⟨k, hltW⟩).bEval ρ <;> cases h2 : (B ⟨k, hltW⟩).bEval ρ <;>
        cases h3 : (carryBit A B k).bEval ρ <;> simp [h3] at ih ⊢ <;> omega

/-- Exact modular semantics of `addVecW`: `(addVecW A B).val ρ = (A.val ρ + B.val ρ) % 2 ^ W`. -/
theorem val_addVecW {W : Nat} (ρ : Nat → Bool) (A B : BVec W) :
    (addVecW A B).val ρ = (A.val ρ + B.val ρ) % 2 ^ W := by
  have h := bvecValAux_addVecW ρ A B W (Nat.le_refl W)
  have hlt := (addVecW A B).val_lt ρ
  dsimp only [BVec.val] at hlt ⊢
  cases hc : (carryBit A B W).bEval ρ
  · rw [hc] at h; simp at h
    rw [← h, Nat.mod_eq_of_lt hlt]
  · rw [hc] at h; simp at h
    rw [← h, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-- Borrow bit into position `j` of `subVecW A B` (`A - B`, linear size in `j`). -/
def borrowBit {W : Nat} (A B : BVec W) : Nat → BForm
  | 0 => .bot
  | j + 1 =>
      if h : j < W then
        .or (.and (.neg (A ⟨j, h⟩)) (B ⟨j, h⟩))
          (.and (.or (.neg (A ⟨j, h⟩)) (B ⟨j, h⟩)) (borrowBit A B j))
      else .bot

/-- Fixed-width `W`-bit binary subtraction `subVecW A B` (exact when `B ≤ A`). -/
def subVecW {W : Nat} (A B : BVec W) : BVec W :=
  fun j => xor3 (A j) (B j) (borrowBit A B j.val)

/-- Linear size bound for `borrowBit A B j`. -/
theorem bSize_borrowBit_le {W M : Nat} {A B : BVec W} (hA : A.maxSz M) (hB : B.maxSz M) :
    ∀ j : Nat, (borrowBit A B j).bSize ≤ j * (4 * M + 7) + 1
  | 0 => by dsimp only [borrowBit, BForm.bSize]; omega
  | j + 1 => by
      have ih := bSize_borrowBit_le hA hB j
      dsimp only [borrowBit]
      split
      · rename_i h
        dsimp only [BForm.bSize]
        rw [Nat.add_mul, Nat.one_mul]
        have := hA ⟨j, h⟩; have := hB ⟨j, h⟩; omega
      · dsimp only [BForm.bSize]; omega

/-- Linear size bound for every bit of `subVecW A B`. -/
theorem maxSz_subVecW {W M : Nat} {A B : BVec W} (hA : A.maxSz M) (hB : B.maxSz M) :
    (subVecW A B).maxSz (W * (8 * M + 14) + 8 * M + 18) := fun j => by
  dsimp only [subVecW]
  rw [bSize_xor3]
  have ha := hA j; have hb := hB j
  have hc := bSize_borrowBit_le hA hB j.val
  have hj : j.val * (4 * M + 7) ≤ W * (4 * M + 7) := Nat.mul_le_mul_right _ (Nat.le_of_lt j.isLt)
  have h2 : 2 * (W * (4 * M + 7)) = W * (8 * M + 14) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 W, Nat.mul_assoc, Nat.mul_add, ← Nat.mul_assoc]
  omega

/-- Fixed-width `3-to-2` carry-save adder `csa32W A B C = (S, D)` with `S + D ≡ A + B + C`. -/
def csa32W {W : Nat} (A B C : BVec W) : BVec W × BVec W :=
  (fun j => xor3 (A j) (B j) (C j),
   fun j => match h : j.val with
     | 0 => .bot
     | r + 1 =>
         have hr : r < W := by have := j.isLt; omega
         maj3 (A ⟨r, hr⟩) (B ⟨r, hr⟩) (C ⟨r, hr⟩))

/-- Fixed-width `4-to-2` carry-save compressor `csa42W` composed from two `csa32W` layers. -/
def csa42W {W : Nat} (A B C D : BVec W) : BVec W × BVec W :=
  let p := csa32W A B C
  csa32W p.1 p.2 D

/-- Size bound for `csa32W`: multiplies uniform bit size by at most `10 * M + 15`. -/
theorem maxSz_csa32W {W M : Nat} {A B C : BVec W}
    (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) :
    (csa32W A B C).1.maxSz (10 * M + 15) ∧ (csa32W A B C).2.maxSz (10 * M + 15) := by
  constructor
  · intro j; dsimp only [csa32W]; rw [bSize_xor3]
    have := hA j; have := hB j; have := hC j; omega
  · intro j; dsimp only [csa32W]
    split
    · dsimp only [BForm.bSize]; omega
    · rename_i r h
      rw [bSize_maj3]
      have hr : r < W := by have := j.isLt; omega
      have := hA ⟨r, hr⟩; have := hB ⟨r, hr⟩; have := hC ⟨r, hr⟩; omega

/-- Size bound for `csa42W`: multiplies `(M + 2)` by at most `128 = 2 ^ 7`. -/
theorem maxSz_csa42W {W M : Nat} {A B C D : BVec W}
    (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hD : D.maxSz M) :
    (csa42W A B C D).1.maxSz (128 * (M + 2)) ∧ (csa42W A B C D).2.maxSz (128 * (M + 2)) := by
  obtain ⟨h1, h2⟩ := maxSz_csa32W hA hB hC
  have hD' : D.maxSz (10 * M + 15) := maxSz_mono hD (by omega)
  obtain ⟨h3, h4⟩ := maxSz_csa32W h1 h2 hD'
  exact ⟨maxSz_mono h3 (by omega), maxSz_mono h4 (by omega)⟩

/-- Balanced carry-save binary tree over `W`-bit vectors. -/
inductive CSATree (W : Nat) where
  | leaf (A : BVec W)
  | node (l r : CSATree W)

/-- Height of a `CSATree`. -/
def CSATree.height {W : Nat} : CSATree W → Nat
  | .leaf _ => 0
  | .node l r => max l.height r.height + 1

/-- Evaluate a `CSATree W` into a carry-save pair `(S, D) : BVec W × BVec W`. -/
def CSATree.pair {W : Nat} : CSATree W → BVec W × BVec W
  | .leaf A => (A, zeroVec W)
  | .node l r =>
      let p1 := l.pair
      let p2 := r.pair
      csa42W p1.1 p1.2 p2.1 p2.2

/-- Predicate asserting every leaf of a `CSATree W` satisfies `maxSz M`. -/
def CSATree.allMaxSz {W : Nat} (M : Nat) : CSATree W → Prop
  | .leaf A => A.maxSz M
  | .node l r => l.allMaxSz M ∧ r.allMaxSz M

/-- Bit-size bound for `CSATree.pair` in terms of `t.height`. -/
theorem maxSz_csaTree_pair_le {W M : Nat} (hM : 1 ≤ M) :
    ∀ (t : CSATree W), t.allMaxSz M →
      t.pair.1.maxSz (256 ^ t.height * (M + 2)) ∧
      t.pair.2.maxSz (256 ^ t.height * (M + 2))
  | .leaf A, hA => by
      dsimp only [CSATree.pair, CSATree.height]
      exact ⟨maxSz_mono hA (by omega), maxSz_mono (maxSz_zeroVec W) (by omega)⟩
  | .node l r, ⟨hl, hr⟩ => by
      obtain ⟨l1, l2⟩ := maxSz_csaTree_pair_le hM l hl
      obtain ⟨r1, r2⟩ := maxSz_csaTree_pair_le hM r hr
      let h := max l.height r.height
      have hl_le : 256 ^ l.height * (M + 2) ≤ 256 ^ h * (M + 2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
      have hr_le : 256 ^ r.height * (M + 2) ≤ 256 ^ h * (M + 2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      obtain ⟨c1, c2⟩ := maxSz_csa42W (maxSz_mono l1 hl_le) (maxSz_mono l2 hl_le)
        (maxSz_mono r1 hr_le) (maxSz_mono r2 hr_le)
      have hstep : 128 * (256 ^ h * (M + 2) + 2) ≤ 256 ^ (h + 1) * (M + 2) := by
        have hp : 1 ≤ 256 ^ h := Nat.pow_pos (by omega)
        have hge : 2 ≤ 256 ^ h * (M + 2) :=
          Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (M + 2) hp)
        have hpow : 256 ^ (h + 1) = 256 * 256 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, Nat.mul_assoc]
        have hmul : 128 * (256 ^ h * (M + 2) + 2) ≤ 128 * (2 * (256 ^ h * (M + 2))) :=
          Nat.mul_le_mul_left 128 (by omega)
        have heq : 128 * (2 * (256 ^ h * (M + 2))) = 256 * (256 ^ h * (M + 2)) := by
          rw [← Nat.mul_assoc]
        exact heq ▸ hmul
      exact ⟨maxSz_mono c1 hstep, maxSz_mono c2 hstep⟩

/-- Binary-counter forest of complete `CSATree`s (slot `k` holds an optional tree of height `k`). -/
abbrev CSAForest (W : Nat) := List (Option (CSATree W))

/-- Insert a `CSATree` into a `CSAForest` with binary-counter carry propagation. -/
def pushCSATree {W : Nat} (t : CSATree W) : CSAForest W → CSAForest W
  | [] => [some t]
  | none :: rest => some t :: rest
  | some u :: rest => none :: pushCSATree (.node t u) rest

/-- Build a `CSAForest` from a list of `W`-bit vectors by right-folding `pushCSATree`. -/
def buildCSAForest {W : Nat} : List (BVec W) → CSAForest W
  | [] => []
  | A :: rest => pushCSATree (.leaf A) (buildCSAForest rest)

/-- Combine all trees in a `CSAForest` into a single carry-save pair `(S, D)`. -/
def forestPair {W : Nat} : CSAForest W → BVec W × BVec W
  | [] => (zeroVec W, zeroVec W)
  | none :: rest => forestPair rest
  | some t :: rest =>
      let p1 := t.pair
      let p2 := forestPair rest
      csa42W p1.1 p1.2 p2.1 p2.2

/-- Invariant for a `CSAForest`: slot at index `k` (shifted by `base`) has height `base + k`
and all leaves have `maxSz M`. -/
def CSAForestOK {W : Nat} (M : Nat) : Nat → CSAForest W → Prop
  | _, [] => True
  | base, none :: rest => CSAForestOK M (base + 1) rest
  | base, some t :: rest => t.height = base ∧ t.allMaxSz M ∧ CSAForestOK M (base + 1) rest

/-- `pushCSATree` preserves `CSAForestOK`. -/
theorem csaForestOK_push {W M : Nat} :
    ∀ (base : Nat) (t : CSATree W) (F : CSAForest W),
      t.height = base → t.allMaxSz M → CSAForestOK M base F →
      CSAForestOK M base (pushCSATree t F)
  | _, _, [], ht, hM, _ => ⟨ht, hM, trivial⟩
  | _, _, none :: _, ht, hM, hF => ⟨ht, hM, hF⟩
  | base, t, some u :: rest, ht, hM, ⟨hu, huM, hrest⟩ => by
      dsimp only [pushCSATree, CSAForestOK]
      apply csaForestOK_push (base + 1) (.node t u) rest
      · dsimp only [CSATree.height]; rw [ht, hu]; omega
      · exact ⟨hM, huM⟩
      · exact hrest

/-- Binary weight of a `CSAForest` (exact number of leaves stored). -/
def forestWeight {W : Nat} : Nat → CSAForest W → Nat
  | _, [] => 0
  | base, none :: rest => forestWeight (base + 1) rest
  | base, some _ :: rest => 2 ^ base + forestWeight (base + 1) rest

/-- Pushing a tree at slot `base` increases `forestWeight` by `2 ^ base`. -/
theorem forestWeight_push {W : Nat} :
    ∀ (base : Nat) (t : CSATree W) (F : CSAForest W),
      forestWeight base (pushCSATree t F) = 2 ^ base + forestWeight base F
  | base, _, [] => by simp [pushCSATree, forestWeight]
  | base, _, none :: _ => by simp [pushCSATree, forestWeight]
  | base, t, some u :: rest => by
      dsimp only [pushCSATree, forestWeight]
      rw [forestWeight_push (base + 1) (.node t u) rest, Nat.pow_succ, Nat.mul_two]
      omega

/-- Exact weight of `buildCSAForest L` equals `L.length`. -/
theorem forestWeight_build {W : Nat} :
    ∀ L : List (BVec W), forestWeight 0 (buildCSAForest L) = L.length
  | [] => rfl
  | A :: rest => by
      dsimp only [buildCSAForest, List.length_cons]
      rw [forestWeight_push, forestWeight_build rest]
      omega

/-- Length bound for `pushCSATree`: `pushCSATree` is non-empty and its last slot is never `none`. -/
private theorem pushCSATree_last_ne_none {W : Nat} :
    ∀ (t : CSATree W) (F : CSAForest W),
      (F ≠ [] → F.getLast? ≠ some none) →
      (pushCSATree t F ≠ [] ∧ (pushCSATree t F).getLast? ≠ some none)
  | _, [], _ => ⟨List.cons_ne_nil _ _, by simp [pushCSATree]⟩
  | _, none :: rest, h => by
      dsimp only [pushCSATree]
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      cases rest with
      | nil => simp
      | cons x xs =>
          simpa only [List.getLast?_cons_cons] using h (List.cons_ne_nil _ _)
  | t, some u :: rest, h => by
      dsimp only [pushCSATree]
      have hsub := pushCSATree_last_ne_none (.node t u) rest (fun hne => by
        cases rest with
        | nil => exact absurd rfl hne
        | cons x xs => simpa only [List.getLast?_cons_cons] using h (List.cons_ne_nil _ _))
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      cases hq : pushCSATree (.node t u) rest with
      | nil => exact absurd hq hsub.1
      | cons x xs =>
          rw [List.getLast?_cons_cons]
          rw [hq] at hsub
          exact hsub.2

/-- Exact logarithmic length bound on a `CSAForest`: `2 ^ (base + F.length - 1) ≤ weight`. -/
private theorem forestWeight_ge_pow_last {W : Nat} :
    ∀ (base : Nat) (F : CSAForest W),
      F ≠ [] → F.getLast? ≠ some none →
      2 ^ (base + F.length - 1) ≤ forestWeight base F
  | base, [], hne, _ => absurd rfl hne
  | base, [none], _, hlast => by simp at hlast
  | base, [some _], _, _ => by
      dsimp only [forestWeight, List.length_singleton]
      have : base + 1 - 1 = base := by omega
      rw [this]; omega
  | base, slot :: s2 :: rest, _, hlast => by
      have hrec := forestWeight_ge_pow_last (base + 1) (s2 :: rest) (List.cons_ne_nil _ _)
        (by simpa only [List.getLast?_cons_cons] using hlast)
      have hidx : base + (slot :: s2 :: rest).length - 1 = (base + 1) + (s2 :: rest).length - 1 := by
        simp only [List.length_cons]; omega
      rw [hidx]
      cases slot with
      | none => exact hrec
      | some _ => dsimp only [forestWeight]; exact Nat.le_trans hrec (Nat.le_add_left _ _)

/-- Logarithmic length bound: `(buildCSAForest L).length ≤ Nat.log2 (L.length + 1) + 1`. -/
theorem buildCSAForest_length_le {W : Nat} (L : List (BVec W)) :
    (buildCSAForest L).length ≤ Nat.log2 (L.length + 1) + 1 := by
  have hlast : buildCSAForest L ≠ [] → (buildCSAForest L).getLast? ≠ some none := by
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons A rest ih =>
        intro _
        exact (pushCSATree_last_ne_none (.leaf A) (buildCSAForest rest) ih).2
  cases hnil : buildCSAForest L with
  | nil => simp
  | cons x xs =>
      have hne : buildCSAForest L ≠ [] := by rw [hnil]; exact List.cons_ne_nil _ _
      have hge := forestWeight_ge_pow_last 0 (buildCSAForest L) hne (hlast hne)
      rw [forestWeight_build, Nat.zero_add] at hge
      have hpos : 0 < (buildCSAForest L).length := list_length_pos_of_ne_nil hne
      have hlog : (buildCSAForest L).length - 1 ≤ Nat.log2 (L.length + 1) :=
        (Nat.le_log2 (Nat.succ_ne_zero _)).mpr (by omega)
      rw [hnil] at hlog hpos; omega

/-- `buildCSAForest L` satisfies `CSAForestOK M 0` whenever every vector in `L` satisfies `maxSz M`. -/
theorem csaForestOK_build {W M : Nat} :
    ∀ L : List (BVec W), (∀ A ∈ L, A.maxSz M) → CSAForestOK M 0 (buildCSAForest L)
  | [], _ => trivial
  | A :: rest, hL =>
      csaForestOK_push 0 (.leaf A) (buildCSAForest rest) rfl (hL A (List.mem_cons_self ..))
        (csaForestOK_build rest (fun X hX => hL X (List.mem_cons_of_mem A hX)))

/-- Helper step for `256 ^ h` growth under `csa42W`. -/
private theorem csa42_pow_step (H M : Nat) :
    128 * (256 ^ H * (M + 2) + 2) ≤ 256 ^ (H + 1) * (M + 2) := by
  have hp : 1 ≤ 256 ^ H := Nat.pow_pos (by omega)
  have hge : 2 ≤ 256 ^ H * (M + 2) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (M + 2) hp)
  have hpow : 256 ^ (H + 1) = 256 * 256 ^ H := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, Nat.mul_assoc]
  have hmul : 128 * (256 ^ H * (M + 2) + 2) ≤ 128 * (2 * (256 ^ H * (M + 2))) :=
    Nat.mul_le_mul_left 128 (by omega)
  have heq : 128 * (2 * (256 ^ H * (M + 2))) = 256 * (256 ^ H * (M + 2)) := by
    rw [← Nat.mul_assoc]
  exact heq ▸ hmul

/-- Size bound for `forestPair F`: `≤ 256 ^ (base + 2 * F.length) * (M + 2)`. -/
theorem maxSz_forestPair {W M : Nat} (hM : 1 ≤ M) :
    ∀ (base : Nat) (F : CSAForest W), CSAForestOK M base F →
      (forestPair F).1.maxSz (256 ^ (base + 2 * F.length) * (M + 2)) ∧
      (forestPair F).2.maxSz (256 ^ (base + 2 * F.length) * (M + 2))
  | base, [], _ => by
      dsimp only [forestPair, List.length_nil]
      have hp : 1 ≤ 256 ^ (base + 2 * 0) := Nat.pow_pos (by omega)
      have h1 : 1 ≤ 256 ^ (base + 2 * 0) * (M + 2) :=
        Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (M + 2) hp)
      exact ⟨maxSz_mono (maxSz_zeroVec W) h1, maxSz_mono (maxSz_zeroVec W) h1⟩
  | base, none :: rest, hF => by
      dsimp only [forestPair, List.length_cons]
      obtain ⟨r1, r2⟩ := maxSz_forestPair hM (base + 1) rest hF
      have hle : 256 ^ (base + 1 + 2 * rest.length) * (M + 2) ≤
          256 ^ (base + 2 * (rest.length + 1)) * (M + 2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      exact ⟨maxSz_mono r1 hle, maxSz_mono r2 hle⟩
  | base, some t :: rest, ⟨ht, htM, hrest⟩ => by
      dsimp only [forestPair, List.length_cons]
      obtain ⟨t1, t2⟩ := maxSz_csaTree_pair_le hM t htM
      obtain ⟨r1, r2⟩ := maxSz_forestPair hM (base + 1) rest hrest
      let H := base + 1 + 2 * rest.length
      have ht_le : 256 ^ t.height * (M + 2) ≤ 256 ^ H * (M + 2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by rw [ht]; dsimp only [H]; omega))
      obtain ⟨c1, c2⟩ := maxSz_csa42W (maxSz_mono t1 ht_le) (maxSz_mono t2 ht_le) r1 r2
      have hstep := csa42_pow_step H M
      have hEq : H + 1 = base + 2 * (rest.length + 1) := by dsimp only [H]; omega
      rw [hEq] at hstep
      exact ⟨maxSz_mono c1 hstep, maxSz_mono c2 hstep⟩

/-- Iterated `W`-bit sum computed via `buildCSAForest` followed by one final `addVecW`. -/
def sumVecsW {W : Nat} (L : List (BVec W)) : BVec W :=
  let p := forestPair (buildCSAForest L)
  addVecW p.1 p.2

/-- Symbolic arithmetic helper for `maxSz_sumVecsW`. -/
private theorem sumVecsW_size_arith (W K : Nat) (hK : 1 ≤ K) :
    W * (8 * K + 10) + 8 * K + 18 ≤ 26 * (W + 1) * K := by
  have h1 : W * (8 * K + 10) ≤ W * (26 * K) := Nat.mul_le_mul_left W (by omega)
  have h2 : W * (26 * K) + 26 * K = 26 * (W + 1) * K := by
    rw [Nat.mul_add 26 W 1, Nat.mul_one, Nat.add_mul, Nat.mul_left_comm W 26 K, Nat.mul_assoc 26 W K]
  have h3 : W * (8 * K + 10) + (8 * K + 18) ≤ W * (26 * K) + 26 * K :=
    Nat.add_le_add h1 (by omega)
  rw [Nat.add_assoc (W * (8 * K + 10)) (8 * K) 18]
  exact Nat.le_trans h3 (Nat.le_of_eq h2)

/-- Symbolic reassociation helper avoiding numeral reduction in the kernel. -/
private theorem mul_reassoc_sumVecs (a b c d e : Nat) :
    a * (c + 1) * (b * d * e) = a * b * (c + 1) * d * e := by
  calc a * (c + 1) * (b * d * e)
      = a * (c + 1) * (b * (d * e)) := by rw [Nat.mul_assoc b d e]
    _ = a * ((c + 1) * (b * (d * e))) := Nat.mul_assoc _ _ _
    _ = a * (b * ((c + 1) * (d * e))) := by rw [Nat.mul_left_comm (c + 1) b (d * e)]
    _ = (a * b) * ((c + 1) * (d * e)) := (Nat.mul_assoc _ _ _).symm
    _ = ((a * b) * (c + 1)) * (d * e) := (Nat.mul_assoc _ _ _).symm
    _ = (((a * b) * (c + 1)) * d) * e := (Nat.mul_assoc _ _ _).symm

/-- Symbolic helper for `256 ^ (2 * k + 2) ≤ 256 ^ 2 * n ^ 16` when `2 ^ k ≤ n`. -/
private theorem pow256_bound (k n : Nat) (h : 2 ^ k ≤ n) :
    256 ^ (2 * k + 2) ≤ 256 ^ 2 * n ^ 16 := by
  have h256eq : (256 : Nat) = 2 ^ 8 := by decide
  have h16 : 256 ^ (2 * k) = (2 ^ k) ^ 16 := by
    rw [h256eq, ← Nat.pow_mul, ← Nat.pow_mul]
    congr 1; omega
  have hsplit : 256 ^ (2 * k + 2) = 256 ^ 2 * (2 ^ k) ^ 16 := by
    rw [Nat.pow_add, Nat.mul_comm _ (256 ^ 2), h16]
  rw [hsplit]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 16)

/-- Polynomial bit-formula size bound for `sumVecsW L`:
`≤ 26 * 256 ^ 2 * (W + 1) * (L.length + 1) ^ 16 * (M + 2)`. -/
theorem maxSz_sumVecsW {W M : Nat} (hM : 1 ≤ M) (L : List (BVec W))
    (hL : ∀ A ∈ L, A.maxSz M) :
    (sumVecsW L).maxSz (26 * 256 ^ 2 * (W + 1) * (L.length + 1) ^ 16 * (M + 2)) := by
  obtain ⟨h1, h2⟩ := maxSz_forestPair hM 0 (buildCSAForest L) (csaForestOK_build L hL)
  have hlen := buildCSAForest_length_le L
  have hexp : 0 + 2 * (buildCSAForest L).length ≤ 2 * Nat.log2 (L.length + 1) + 2 := by omega
  have h2pow : 2 ^ Nat.log2 (L.length + 1) ≤ L.length + 1 :=
    Nat.log2_self_le (Nat.succ_ne_zero _)
  have h256_pow : 256 ^ (0 + 2 * (buildCSAForest L).length) ≤ 256 ^ 2 * (L.length + 1) ^ 16 :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) hexp) (pow256_bound _ _ h2pow)
  let K := 256 ^ 2 * (L.length + 1) ^ 16 * (M + 2)
  have hK1 : (forestPair (buildCSAForest L)).1.maxSz K :=
    maxSz_mono h1 (Nat.mul_le_mul_right (M + 2) h256_pow)
  have hK2 : (forestPair (buildCSAForest L)).2.maxSz K :=
    maxSz_mono h2 (Nat.mul_le_mul_right (M + 2) h256_pow)
  have hadd := maxSz_addVecW hK1 hK2
  refine maxSz_mono hadd ?_
  have hKpos : 1 ≤ K :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.succ_pos _))) (by omega)
  exact Nat.le_trans (sumVecsW_size_arith W K hKpos)
    (Nat.le_of_eq (mul_reassoc_sumVecs 26 (256 ^ 2) W ((L.length + 1) ^ 16) (M + 2)))

/-- Partial-product row `j` of `mulVecW A B`: `if B j then shiftLVec A j else 0`. -/
def mulRowW {W : Nat} (A B : BVec W) (j : Fin W) : BVec W :=
  fun i => if h : j.val ≤ i.val then .and (A ⟨i.val - j.val, by omega⟩) (B j) else .bot

/-- List of all `W` partial-product rows for `mulVecW A B`. -/
def mulRowsW {W : Nat} (A B : BVec W) : List (BVec W) :=
  (List.finRange W).map (mulRowW A B)

/-- Polynomial-size fixed-width `W`-bit binary multiplication `mulVecW A B` (modulo `2 ^ W`). -/
def mulVecW {W : Nat} (A B : BVec W) : BVec W :=
  sumVecsW (mulRowsW A B)

/-- Bit-size bound for every partial-product row `mulRowW A B j`. -/
theorem maxSz_mulRowW {W M : Nat} {A B : BVec W} (hA : A.maxSz M) (hB : B.maxSz M) (j : Fin W) :
    (mulRowW A B j).maxSz (2 * M + 1) := fun i => by
  dsimp only [mulRowW]
  split
  · rename_i hle
    dsimp only [BForm.bSize]; have := hA ⟨i.val - j.val, by omega⟩; have := hB j; omega
  · dsimp only [BForm.bSize]; omega

/-- Symbolic arithmetic helper for `maxSz_mulVecW`. -/
private theorem mulVecW_size_arith (a W M : Nat) :
    a * (W + 1) * (W + 1) ^ 16 * (2 * M + 1 + 2) ≤ 4 * a * (W + 1) ^ 17 * (M + 2) := by
  have hpow : (W + 1) * (W + 1) ^ 16 = (W + 1) ^ 17 := by
    rw [Nat.mul_comm]; exact (Nat.pow_succ (W + 1) 16).symm
  rw [Nat.mul_assoc a (W + 1) ((W + 1) ^ 16), hpow]
  have h1 : 2 * M + 1 + 2 ≤ 4 * (M + 2) := by omega
  have h2 : a * (W + 1) ^ 17 * (2 * M + 1 + 2) ≤ a * (W + 1) ^ 17 * (4 * (M + 2)) :=
    Nat.mul_le_mul_left _ h1
  have h3 : a * (W + 1) ^ 17 * (4 * (M + 2)) = 4 * a * (W + 1) ^ 17 * (M + 2) := by
    rw [← Nat.mul_assoc, Nat.mul_right_comm a ((W + 1) ^ 17) 4, Nat.mul_comm a 4]
  exact Nat.le_trans h2 (Nat.le_of_eq h3)

/-- Polynomial bit-formula size bound for `mulVecW A B`:
`≤ 4 * (26 * 256 ^ 2) * (W + 1) ^ 17 * (M + 2)`. -/
theorem maxSz_mulVecW {W M : Nat} {A B : BVec W} (hA : A.maxSz M) (hB : B.maxSz M) :
    (mulVecW A B).maxSz (4 * (26 * 256 ^ 2) * (W + 1) ^ 17 * (M + 2)) := by
  dsimp only [mulVecW]
  have hsum := maxSz_sumVecsW (M := 2 * M + 1) (by omega) (mulRowsW A B) (by
    intro R hR
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hR
    exact maxSz_mulRowW hA hB j)
  refine maxSz_mono hsum ?_
  have hlen : (mulRowsW A B).length = W := by simp [mulRowsW]
  rw [hlen]
  exact mulVecW_size_arith (26 * 256 ^ 2) W M

/-! ### Section 2b: Polynomial-Size Frege Proofs of `ℤ / 2^W ℤ` Ring Laws and Order -/

/-- Overhead unit for `≤ 7`-atom templates (`T.bSize ≤ 700`) under uniform formula bound `M`. -/
def ruleCost7 (M : Nat) : Nat :=
  2 * 10 ^ 12 * (M + 1)

/-- Monotonicity of `ruleCost7`. -/
theorem ruleCost7_mono {M₁ M₂ : Nat} (h : M₁ ≤ M₂) : ruleCost7 M₁ ≤ ruleCost7 M₂ := by
  dsimp only [ruleCost7]; exact Nat.mul_le_mul_left _ (Nat.succ_le_succ h)

/-- Direct 1-Boolean conjunction `f false && f true` (fast kernel reduction). -/
def allB1 (f : Bool → Bool) : Bool := f false && f true

/-- Soundness of `allB1`. -/
theorem allB1_sound (f : Bool → Bool) (hf : allB1 f = true) (a : Bool) : f a = true := by
  dsimp only [allB1] at hf
  obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp hf
  cases a
  · exact h0
  · exact h1

/-- Fast 7-Boolean tautology checker via nested `allB1`. -/
def allBool7 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  allB1 fun a => allB1 fun b => allB1 fun c => allB1 fun d =>
    allB1 fun e => allB1 fun g => allB1 fun h => f a b c d e g h

/-- Soundness of `allBool7` via 7 linear applications of `allB1_sound`. -/
theorem allBool7_sound (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool)
    (hf : allBool7 f = true) : ∀ a b c d e g h, f a b c d e g h = true :=
  fun a b c d e g h =>
    allB1_sound _ (allB1_sound _ (allB1_sound _ (allB1_sound _
      (allB1_sound _ (allB1_sound _ (allB1_sound _ hf a) b) c) d) e) g) h

/-- Fast 6-Boolean tautology checker via nested `allB1`. -/
def allBool6 (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  allB1 fun a => allB1 fun b => allB1 fun c => allB1 fun d => allB1 fun e => allB1 fun g =>
    f a b c d e g

/-- Soundness of `allBool6`. -/
theorem allBool6_sound (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool)
    (hf : allBool6 f = true) : ∀ a b c d e g, f a b c d e g = true :=
  fun a b c d e g =>
    allB1_sound _ (allB1_sound _ (allB1_sound _ (allB1_sound _
      (allB1_sound _ (allB1_sound _ hf a) b) c) d) e) g

/-- Fast 5-Boolean tautology checker via nested `allB1`. -/
def allBool5 (f : Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  allB1 fun a => allB1 fun b => allB1 fun c => allB1 fun d => allB1 fun e => f a b c d e

/-- Soundness of `allBool5`. -/
theorem allBool5_sound (f : Bool → Bool → Bool → Bool → Bool → Bool)
    (hf : allBool5 f = true) : ∀ a b c d e, f a b c d e = true :=
  fun a b c d e =>
    allB1_sound _ (allB1_sound _ (allB1_sound _ (allB1_sound _ (allB1_sound _ hf a) b) c) d) e

/-- Carry-step formula `(a ∧ b) ∨ ((a ∨ b) ∧ c)` matching `carryBit`. -/
def carryStep (a b c : BForm) : BForm :=
  .or (.and a b) (.and (.or a b) c)

/-- Boolean evaluation of `carryStep`. -/
private theorem bEval_carryStep (ρ : Nat → Bool) (a b c : BForm) :
    (carryStep a b c).bEval ρ =
      ((a.bEval ρ && b.bEval ρ) || ((a.bEval ρ || b.bEval ρ) && c.bEval ρ)) := rfl

/-- Exact size of `carryStep`. -/
private theorem bSize_carryStep (a b c : BForm) :
    (carryStep a b c).bSize = 2 * a.bSize + 2 * b.bSize + c.bSize + 4 := by
  dsimp only [carryStep, BForm.bSize]; omega

/-- Variable-bound helper for `BForm.var`. -/
private theorem varsLt_var {m j : Nat} (h : j < m) : varsLt m (.var j) := h

/-- Variable-bound helper for `BForm.and`. -/
private theorem varsLt_and {m : Nat} {a b : BForm} (ha : varsLt m a) (hb : varsLt m b) :
    varsLt m (.and a b) := ⟨ha, hb⟩

/-- Variable-bound helper for `BForm.imp`. -/
private theorem varsLt_imp {m : Nat} {a b : BForm} (ha : varsLt m a) (hb : varsLt m b) :
    varsLt m (.imp a b) := ⟨ha, hb⟩

/-- Variable-bound helper for `BForm.iff`. -/
private theorem varsLt_iff {m : Nat} {a b : BForm} (ha : varsLt m a) (hb : varsLt m b) :
    varsLt m (a.iff b) := ⟨⟨ha, hb⟩, ⟨hb, ha⟩⟩

/-- Variable-bound helper for `xor2`. -/
private theorem varsLt_xor2 {m : Nat} {a b : BForm} (ha : varsLt m a) (hb : varsLt m b) :
    varsLt m (xor2 a b) := ⟨⟨ha, hb⟩, ⟨ha, hb⟩⟩

/-- Variable-bound helper for `xor3`. -/
private theorem varsLt_xor3 {m : Nat} {a b c : BForm}
    (ha : varsLt m a) (hb : varsLt m b) (hc : varsLt m c) :
    varsLt m (xor3 a b c) := varsLt_xor2 (varsLt_xor2 ha hb) hc

/-- Variable-bound helper for `maj3`. -/
private theorem varsLt_maj3 {m : Nat} {a b c : BForm}
    (ha : varsLt m a) (hb : varsLt m b) (hc : varsLt m c) :
    varsLt m (maj3 a b c) := ⟨⟨ha, hb⟩, ⟨hc, ⟨ha, hb⟩⟩⟩

/-- Variable-bound helper for `carryStep`. -/
private theorem varsLt_carryStep {m : Nat} {a b c : BForm}
    (ha : varsLt m a) (hb : varsLt m b) (hc : varsLt m c) :
    varsLt m (carryStep a b c) := ⟨⟨ha, hb⟩, ⟨⟨ha, hb⟩, hc⟩⟩

/-- Vector equivalence under hypothesis `Γ`: every bit `j : Fin W` has `Γ ⊢ A j ↔ B j` of size `≤ S`. -/
def FVecEq {W : Nat} (Γ : BForm) (A B : BVec W) (S : Nat) : Prop :=
  ∀ j : Fin W, FDerives Γ ((A j).iff (B j)) S

/-- Monotonicity of `FVecEq` in its proof-size bound. -/
theorem fveceq_mono {W : Nat} {Γ : BForm} {A B : BVec W} {S₁ S₂ : Nat}
    (h : FVecEq Γ A B S₁) (hle : S₁ ≤ S₂) : FVecEq Γ A B S₂ :=
  fun j => (h j).mono hle

/-- Reflexivity of `FVecEq`. -/
theorem fveceq_refl {W M : Nat} (Γ : BForm) (A : BVec W) (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) :
    FVecEq Γ A A (ruleCost M) := fun j =>
  (fderives_iff_refl Γ (A j)).mono (by
    have := hA j; dsimp only [ruleCost]; omega)

/-- Symmetry of `FVecEq`. -/
theorem fveceq_symm {W M S : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (h : FVecEq Γ A B S) :
    FVecEq Γ B A (S + ruleCost M) :=
  fun j => fderives_iff_symm hΓ (hA j) (hB j) (h j)

/-- Transitivity of `FVecEq` (strictly additive in `S₁ + S₂`). -/
theorem fveceq_trans {W M S₁ S₂ : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M)
    (h₁ : FVecEq Γ A B S₁) (h₂ : FVecEq Γ B C S₂) :
    FVecEq Γ A C (S₁ + S₂ + ruleCost M) :=
  fun j => fderives_iff_trans hΓ (hA j) (hB j) (hC j) (h₁ j) (h₂ j)

/-- Weakening `FVecEq` along `Γ ⊢ Γ'`. -/
theorem fveceq_weaken {W M S₀ S₁ : Nat} {Γ Γ' : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hΓ' : Γ'.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (h0 : FDerives Γ Γ' S₀) (h1 : FVecEq Γ' A B S₁) :
    FVecEq Γ A B (S₀ + S₁ + ruleCost M) := fun j =>
  (fderives_syl h0 (h1 j)).mono (by
    have := hA j; have := hB j
    dsimp only [BForm.iff, BForm.bSize, ruleCost]; omega)

/-- Case split on `c` for `FVecEq`. -/
theorem fveceq_caseSplit {W M S₁ S₂ : Nat} {Γ c : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hc : c.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (hT : FVecEq (.and Γ c) A B S₁) (hF : FVecEq (.and Γ (.neg c)) A B S₂) :
    FVecEq Γ A B (S₁ + S₂ + ruleCost M) := fun j =>
  (fderives_caseSplit (hT j) (hF j)).mono (by
    have := hA j; have := hB j
    dsimp only [BForm.iff, BForm.bSize, ruleCost]; omega)

/-- Conditional reduction `Γ ⊢ c → FVecEq Γ (iteVec c A B) A`. -/
theorem fveceq_iteVec_true {W M S : Nat} {Γ c : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hc : c.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (h : FDerives Γ c S) :
    FVecEq Γ (iteVec c A B) A (S + ruleCost M) := fun j => by
  let σ : Nat → BForm := fun | 0 => c | 1 => A j | 2 => B j | _ => .bot
  let T : BForm := .imp (.var 0) ((iteForm (.var 0) (.var 1) (.var 2)).iff (.var 1))
  have ht : FProves (.imp c ((iteForm c (A j) (B j)).iff (A j))) (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 3 M σ T (by decide) (by decide)
      (fun k hk => by
        match k with | 0 => exact hc | 1 => exact hA j | 2 => exact hB j | _ + 3 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by
        dsimp only [T, BForm.iff, iteForm, BForm.bEval]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
  refine (fderives_apply1 ht h).mono (ruleCost_absorb ?_)
  have := hA j; have := hB j
  have hi := bSize_iteForm c (A j) (B j)
  dsimp only [BForm.iff, BForm.bSize]; omega

/-- Conditional reduction `Γ ⊢ ¬c → FVecEq Γ (iteVec c A B) B`. -/
theorem fveceq_iteVec_false {W M S : Nat} {Γ c : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hc : c.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (h : FDerives Γ (.neg c) S) :
    FVecEq Γ (iteVec c A B) B (S + ruleCost M) := fun j => by
  let σ : Nat → BForm := fun | 0 => c | 1 => A j | 2 => B j | _ => .bot
  let T : BForm := .imp (.neg (.var 0)) ((iteForm (.var 0) (.var 1) (.var 2)).iff (.var 2))
  have ht : FProves (.imp (.neg c) ((iteForm c (A j) (B j)).iff (B j))) (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 3 M σ T (by decide) (by decide)
      (fun k hk => by
        match k with | 0 => exact hc | 1 => exact hA j | 2 => exact hB j | _ + 3 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by
        dsimp only [T, BForm.iff, iteForm, BForm.bEval]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
  refine (fderives_apply1 ht h).mono (ruleCost_absorb ?_)
  have := hA j; have := hB j
  have hi := bSize_iteForm c (A j) (B j)
  dsimp only [BForm.iff, BForm.bSize]; omega

/-- Extract `FVecEq Γ A B` from `FDerives Γ (eqVec A B)`. -/
theorem fveceq_of_eqVec {W M S : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (h : FDerives Γ (eqVec A B) S) :
    FVecEq Γ A B (S + 100 * (W + 1) * (W * (4 * M + 4) + 4 * M + 6)) := fun j => by
  let L := (List.finRange W).map fun i => (A i).iff (B i)
  have hLM : ∀ φ ∈ L, φ.bSize ≤ 4 * M + 3 := by
    intro φ hφ
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
    rw [BForm.bSize_iff]; have := hA i; have := hB i; omega
  have hmem : (A j).iff (B j) ∈ L := List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have helim := fderives_conjList_elim (4 * M + 3) L hLM ((A j).iff (B j)) hmem
  have hsyl := fderives_syl h helim
  refine hsyl.mono ?_
  have hLlen : L.length = W := by simp [L]
  have hsz := bSize_eqVec_le hA hB
  have hj := hLM _ hmem
  have h4M : 4 * M + 3 + 1 = 4 * M + 4 := by omega
  rw [hLlen]
  have h1 : 50 * (W + 1) * (W * (4 * M + 3 + 1) + (4 * M + 3) + 2) ≤
      50 * (W + 1) * (W * (4 * M + 4) + 4 * M + 6) := by
    rw [h4M]; exact Nat.mul_le_mul_left _ (by omega)
  have h2 : 10 * Γ.bSize + 8 * (eqVec A B).bSize + 8 * ((A j).iff (B j)).bSize + 20 ≤
      50 * (W * (4 * M + 4) + 4 * M + 6) := by omega
  have h3 : 50 * (W * (4 * M + 4) + 4 * M + 6) ≤
      50 * (W + 1) * (W * (4 * M + 4) + 4 * M + 6) :=
    Nat.mul_le_mul_right _ (by omega)
  have h4 : 50 * (W + 1) * (W * (4 * M + 4) + 4 * M + 6) +
      50 * (W + 1) * (W * (4 * M + 4) + 4 * M + 6) =
      100 * (W + 1) * (W * (4 * M + 4) + 4 * M + 6) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  omega

/-- Assemble `FDerives Γ (eqVec A B)` from `FVecEq Γ A B`. -/
theorem eqVec_of_fveceq {W M S : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (h : FVecEq Γ A B S) :
    FDerives Γ (eqVec A B)
      ((W + 1) * (S + 50 * (M + W * (4 * M + 4) + 4 * M + 5))) := by
  let L := (List.finRange W).map fun i => (A i).iff (B i)
  have hLM : ∀ φ ∈ L, φ.bSize ≤ 4 * M + 3 := by
    intro φ hφ
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
    rw [BForm.bSize_iff]; have := hA i; have := hB i; omega
  have hint := fderives_conjList_intro Γ (4 * M + 3) S L hLM (fun φ hφ => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
    exact h i)
  refine hint.mono ?_
  have hLlen : L.length = W := by simp [L]
  have h4M : 4 * M + 3 + 1 = 4 * M + 4 := by omega
  rw [hLlen, h4M]
  exact Nat.mul_le_mul_left (W + 1) (by omega)

/-- Uniform size bound covering `Γ`, vectors of size `≤ M`, and their `carryBit` prefixes. -/
def carryBound (W M : Nat) : Nat :=
  W * (4 * M + 5) + M + 2

/-- Helper: `x ≤ M → x ≤ carryBound W M`. -/
private theorem le_carryBound {W M x : Nat} (h : x ≤ M) : x ≤ carryBound W M := by
  dsimp only [carryBound]; omega

/-- Helper: `bSize_carryBit_le` bounded by `carryBound W M` for `j ≤ W`. -/
private theorem bSize_carryBit_le_bound {W M : Nat} {A B : BVec W}
    (hA : A.maxSz M) (hB : B.maxSz M) {j : Nat} (hj : j ≤ W) :
    (carryBit A B j).bSize ≤ carryBound W M := by
  have h1 := bSize_carryBit_le hA hB j
  have h2 : j * (4 * M + 5) ≤ W * (4 * M + 5) := Nat.mul_le_mul_right _ hj
  dsimp only [carryBound]; omega

/-- Helper: absorb `10 ^ 10 * (M + 1) + k` into `ruleCost M` without unfolding `ruleCost`. -/
private theorem ruleCost_ge_step {M k : Nat} (hk : k ≤ 10 ^ 9 * (M + 1)) :
    10 ^ 10 * (M + 1) + k ≤ ruleCost M := by
  dsimp only [ruleCost]; omega

/-- Helper: absorb `10 ^ 12 * (M + 1) + k` into `ruleCost7 M` without unfolding `ruleCost7`. -/
private theorem ruleCost7_ge_step {M k : Nat} (hk : k ≤ 10 ^ 12 * (M + 1)) :
    10 ^ 12 * (M + 1) + k ≤ ruleCost7 M := by
  dsimp only [ruleCost7]; omega

/-- Arithmetic combinator closing unary `fderives_apply1` bounds without large-context `omega`. -/
private theorem apply1_le {P C L K R T : Nat}
    (h1 : C + (L + K) ≤ R) (h2 : P + R ≤ T) : P + C + L + K ≤ T := by omega

/-- Arithmetic combinator closing binary `fderives_apply2` bounds without large-context `omega`. -/
private theorem apply2_le {S P C L K R T : Nat}
    (h1 : C + (L + K) ≤ R) (h2 : S + P + R ≤ T) : S + P + C + L + K ≤ T := by omega

/-- Arithmetic combinator closing ternary `fderives_apply3` bounds without large-context `omega`. -/
private theorem apply3_le {S₁ S₂ P C L K R T : Nat}
    (h1 : C + (L + K) ≤ R) (h2 : S₁ + S₂ + P + R ≤ T) : S₁ + S₂ + P + C + L + K ≤ T := by omega

/-- Congruence for `carryBit` under `Γ`, strictly linear in `j`. -/
theorem frege_carryBit_cong {W M S₁ S₂ : Nat} {Γ : BForm} {A₁ A₂ B₁ B₂ : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA₁ : A₁.maxSz M) (hA₂ : A₂.maxSz M)
    (hB₁ : B₁.maxSz M) (hB₂ : B₂.maxSz M)
    (h₁ : FVecEq Γ A₁ A₂ S₁) (h₂ : FVecEq Γ B₁ B₂ S₂) :
    ∀ j ≤ W, FDerives Γ ((carryBit A₁ B₁ j).iff (carryBit A₂ B₂ j))
      ((j + 1) * (S₁ + S₂ + ruleCost (carryBound W M)))
  | 0, _ => (fderives_iff_refl Γ .bot).mono (by
      have hΓc := le_carryBound (W := W) hΓ
      have hrc : 100 * (carryBound W M + 1) + 100 ≤ ruleCost (carryBound W M) := by
        dsimp only [ruleCost]; omega
      dsimp only [BForm.bSize]; omega)
  | j + 1, hj => by
      have hlt : j < W := by omega
      have ih := frege_carryBit_cong hΓ hA₁ hA₂ hB₁ hB₂ h₁ h₂ j (by omega)
      let Mc := carryBound W M
      let σ : Nat → BForm := fun
        | 0 => A₁ ⟨j, hlt⟩ | 1 => A₂ ⟨j, hlt⟩
        | 2 => B₁ ⟨j, hlt⟩ | 3 => B₂ ⟨j, hlt⟩
        | 4 => carryBit A₁ B₁ j | 5 => carryBit A₂ B₂ j | _ => .bot
      let T : BForm :=
        .imp ((BForm.var 0).iff (.var 1))
          (.imp ((BForm.var 2).iff (.var 3))
            (.imp ((BForm.var 4).iff (.var 5))
              ((carryStep (.var 0) (.var 2) (.var 4)).iff
                (carryStep (.var 1) (.var 3) (.var 5)))))
      have hMc : ∀ i < 6, (σ i).bSize ≤ Mc := fun i hi => by
        match i with
        | 0 => exact le_carryBound (hA₁ ⟨j, hlt⟩)
        | 1 => exact le_carryBound (hA₂ ⟨j, hlt⟩)
        | 2 => exact le_carryBound (hB₁ ⟨j, hlt⟩)
        | 3 => exact le_carryBound (hB₂ ⟨j, hlt⟩)
        | 4 => exact bSize_carryBit_le_bound hA₁ hB₁ (show j ≤ W by omega)
        | 5 => exact bSize_carryBit_le_bound hA₂ hB₂ (show j ≤ W by omega)
        | _ + 6 => omega
      have ht : FProves
          (.imp ((A₁ ⟨j, hlt⟩).iff (A₂ ⟨j, hlt⟩))
            (.imp ((B₁ ⟨j, hlt⟩).iff (B₂ ⟨j, hlt⟩))
              (.imp ((carryBit A₁ B₁ j).iff (carryBit A₂ B₂ j))
                ((carryStep (A₁ ⟨j, hlt⟩) (B₁ ⟨j, hlt⟩) (carryBit A₁ B₁ j)).iff
                  (carryStep (A₂ ⟨j, hlt⟩) (B₂ ⟨j, hlt⟩) (carryBit A₂ B₂ j))))))
          (10 ^ 10 * (Mc + 1)) :=
        fproves_of_small_taut 6 Mc σ T (by decide) (by decide) hMc
          (varsLt_of_bool T (by decide))
          (fun v => by
            simp only [T, BForm.bEval, BForm.bEval_iff, bEval_carryStep]
            exact allBool6_sound
              (fun a1 a2 b1 b2 c1 c2 =>
                !(a1 == a2) || (!(b1 == b2) || (!(c1 == c2) ||
                  (((a1 && b1) || ((a1 || b1) && c1)) == ((a2 && b2) || ((a2 || b2) && c2))))))
              rfl (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
      have hstep := fderives_apply3 ht (h₁ ⟨j, hlt⟩) (h₂ ⟨j, hlt⟩) ih
      dsimp only [carryBit]; simp only [hlt, ↓reduceDIte]
      refine hstep.mono ?_
      have h0 := le_carryBound (W := W) (hA₁ ⟨j, hlt⟩)
      have h1 := le_carryBound (W := W) (hA₂ ⟨j, hlt⟩)
      have h2 := le_carryBound (W := W) (hB₁ ⟨j, hlt⟩)
      have h3 := le_carryBound (W := W) (hB₂ ⟨j, hlt⟩)
      have h4 := bSize_carryBit_le_bound hA₁ hB₁ (show j ≤ W by omega)
      have h5 := bSize_carryBit_le_bound hA₂ hB₂ (show j ≤ W by omega)
      have hΓc := le_carryBound (W := W) hΓ
      have hmul : (j + 1 + 1) * (S₁ + S₂ + ruleCost Mc) =
          (j + 1) * (S₁ + S₂ + ruleCost Mc) + (S₁ + S₂ + ruleCost Mc) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hlin : 30 * (Γ.bSize + ((A₁ ⟨j, hlt⟩).iff (A₂ ⟨j, hlt⟩)).bSize +
          ((B₁ ⟨j, hlt⟩).iff (B₂ ⟨j, hlt⟩)).bSize +
          ((carryBit A₁ B₁ j).iff (carryBit A₂ B₂ j)).bSize +
          ((carryStep (A₁ ⟨j, hlt⟩) (B₁ ⟨j, hlt⟩) (carryBit A₁ B₁ j)).iff
            (carryStep (A₂ ⟨j, hlt⟩) (B₂ ⟨j, hlt⟩) (carryBit A₂ B₂ j))).bSize) + 80 ≤
          10 ^ 9 * (Mc + 1) := by
        dsimp only [BForm.iff, carryStep, BForm.bSize] at ⊢; omega
      have hrc := ruleCost_ge_step hlin
      dsimp only [Mc] at hrc hmul
      exact apply3_le hrc (by omega)

/-- Congruence for `addVecW` under `Γ`, strictly linear in `W` and additive in `S₁ + S₂`. -/
theorem frege_addVecW_cong {W M S₁ S₂ : Nat} {Γ : BForm} {A₁ A₂ B₁ B₂ : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA₁ : A₁.maxSz M) (hA₂ : A₂.maxSz M)
    (hB₁ : B₁.maxSz M) (hB₂ : B₂.maxSz M)
    (h₁ : FVecEq Γ A₁ A₂ S₁) (h₂ : FVecEq Γ B₁ B₂ S₂) :
    FVecEq Γ (addVecW A₁ B₁) (addVecW A₂ B₂)
      ((W + 12) * (S₁ + S₂ + ruleCost (carryBound W M))) := fun j => by
  have hc := frege_carryBit_cong hΓ hA₁ hA₂ hB₁ hB₂ h₁ h₂ j.val (Nat.le_of_lt j.isLt)
  have hxor := fderives_cong_xor3 (le_carryBound hΓ) (le_carryBound (hA₁ j))
    (le_carryBound (hA₂ j)) (le_carryBound (hB₁ j)) (le_carryBound (hB₂ j))
    (bSize_carryBit_le_bound hA₁ hB₁ (Nat.le_of_lt j.isLt))
    (bSize_carryBit_le_bound hA₂ hB₂ (Nat.le_of_lt j.isLt)) (h₁ j) (h₂ j) hc
  refine hxor.mono ?_
  have hjW : (j.val + 1) * (S₁ + S₂ + ruleCost (carryBound W M)) ≤
      W * (S₁ + S₂ + ruleCost (carryBound W M)) := Nat.mul_le_mul_right _ j.isLt
  have hmul : (W + 12) * (S₁ + S₂ + ruleCost (carryBound W M)) =
      W * (S₁ + S₂ + ruleCost (carryBound W M)) + 12 * (S₁ + S₂ + ruleCost (carryBound W M)) := by
    rw [Nat.add_mul]
  omega

/-- Commutativity of `carryBit A B j ↔ carryBit B A j` in Frege. -/
theorem frege_carryBit_comm {W M : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) :
    ∀ j ≤ W, FDerives Γ ((carryBit A B j).iff (carryBit B A j))
      ((j + 1) * ruleCost (carryBound W M))
  | 0, _ => (fderives_iff_refl Γ .bot).mono (by
      have hΓc := le_carryBound (W := W) hΓ
      have hrc : 100 * (carryBound W M + 1) + 100 ≤ ruleCost (carryBound W M) := by
        dsimp only [ruleCost]; omega
      dsimp only [BForm.bSize]; omega)
  | j + 1, hj => by
      have hlt : j < W := by omega
      have ih := frege_carryBit_comm hΓ hA hB j (by omega)
      let Mc := carryBound W M
      let σ : Nat → BForm := fun
        | 0 => A ⟨j, hlt⟩ | 1 => B ⟨j, hlt⟩
        | 2 => carryBit A B j | 3 => carryBit B A j | _ => .bot
      let T : BForm :=
        .imp ((BForm.var 2).iff (.var 3))
          ((carryStep (.var 0) (.var 1) (.var 2)).iff
            (carryStep (.var 1) (.var 0) (.var 3)))
      have hMc : ∀ i < 4, (σ i).bSize ≤ Mc := fun i hi => by
        match i with
        | 0 => exact le_carryBound (hA ⟨j, hlt⟩)
        | 1 => exact le_carryBound (hB ⟨j, hlt⟩)
        | 2 => exact bSize_carryBit_le_bound hA hB (show j ≤ W by omega)
        | 3 => exact bSize_carryBit_le_bound hB hA (show j ≤ W by omega)
        | _ + 4 => omega
      have ht : FProves
          (.imp ((carryBit A B j).iff (carryBit B A j))
            ((carryStep (A ⟨j, hlt⟩) (B ⟨j, hlt⟩) (carryBit A B j)).iff
              (carryStep (B ⟨j, hlt⟩) (A ⟨j, hlt⟩) (carryBit B A j))))
          (10 ^ 10 * (Mc + 1)) :=
        fproves_of_small_taut 4 Mc σ T (by decide) (by decide) hMc
          (varsLt_of_bool T (by decide))
          (fun v => by
            simp only [T, BForm.bEval, BForm.bEval_iff, bEval_carryStep]
            cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
      have hstep := fderives_apply1 ht ih
      dsimp only [carryBit]; simp only [hlt, ↓reduceDIte]
      refine hstep.mono ?_
      have h0 := le_carryBound (W := W) (hA ⟨j, hlt⟩)
      have h1 := le_carryBound (W := W) (hB ⟨j, hlt⟩)
      have h2 := bSize_carryBit_le_bound hA hB (show j ≤ W by omega)
      have h3 := bSize_carryBit_le_bound hB hA (show j ≤ W by omega)
      have hΓc := le_carryBound (W := W) hΓ
      have hmul : (j + 1 + 1) * ruleCost Mc = (j + 1) * ruleCost Mc + ruleCost Mc := by
        rw [Nat.add_mul, Nat.one_mul]
      have hlin : 12 * (Γ.bSize + ((carryBit A B j).iff (carryBit B A j)).bSize +
          ((carryStep (A ⟨j, hlt⟩) (B ⟨j, hlt⟩) (carryBit A B j)).iff
            (carryStep (B ⟨j, hlt⟩) (A ⟨j, hlt⟩) (carryBit B A j))).bSize) + 25 ≤
          10 ^ 9 * (Mc + 1) := by
        dsimp only [BForm.iff, carryStep, BForm.bSize] at ⊢; omega
      have hrc := ruleCost_ge_step hlin
      dsimp only [Mc] at hrc hmul
      exact apply1_le hrc (by omega)

/-- Commutativity of `addVecW` in Frege: `Γ ⊢ addVecW A B = addVecW B A`. -/
theorem frege_addVecW_comm {W M : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) :
    FVecEq Γ (addVecW A B) (addVecW B A) ((W + 2) * ruleCost7 (carryBound W M)) := fun j => by
  let Mc := carryBound W M
  have hc := frege_carryBit_comm hΓ hA hB j.val (Nat.le_of_lt j.isLt)
  let σ : Nat → BForm := fun
    | 0 => A j | 1 => B j | 2 => carryBit A B j.val | 3 => carryBit B A j.val | _ => .bot
  let T : BForm :=
    .imp ((BForm.var 2).iff (.var 3))
      ((xor3 (.var 0) (.var 1) (.var 2)).iff (xor3 (.var 1) (.var 0) (.var 3)))
  have hMc : ∀ i < 4, (σ i).bSize ≤ Mc := fun i hi => by
    match i with
    | 0 => exact le_carryBound (hA j)
    | 1 => exact le_carryBound (hB j)
    | 2 => exact bSize_carryBit_le_bound hA hB (Nat.le_of_lt j.isLt)
    | 3 => exact bSize_carryBit_le_bound hB hA (Nat.le_of_lt j.isLt)
    | _ + 4 => omega
  have ht : FProves
      (.imp ((carryBit A B j.val).iff (carryBit B A j.val))
        ((xor3 (A j) (B j) (carryBit A B j.val)).iff (xor3 (B j) (A j) (carryBit B A j.val))))
      (10 ^ 12 * (Mc + 1)) :=
    fproves_of_taut7 4 Mc σ T (by decide) (by decide) hMc
      (varsLt_of_bool T (by decide))
      (fun v => by
        simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
  have hstep := fderives_apply1 ht hc
  refine hstep.mono ?_
  have h0 := le_carryBound (W := W) (hA j)
  have h1 := le_carryBound (W := W) (hB j)
  have h2 := bSize_carryBit_le_bound hA hB (Nat.le_of_lt j.isLt)
  have h3 := bSize_carryBit_le_bound hB hA (Nat.le_of_lt j.isLt)
  have hΓc := le_carryBound (W := W) hΓ
  have hrc : ruleCost Mc ≤ ruleCost7 Mc := by dsimp only [ruleCost, ruleCost7]; omega
  have hjW : (j.val + 1) * ruleCost Mc ≤ W * ruleCost7 Mc := Nat.mul_le_mul j.isLt hrc
  have hmul : (W + 2) * ruleCost7 Mc = W * ruleCost7 Mc + 2 * ruleCost7 Mc := by rw [Nat.add_mul]
  have hx1 := bSize_xor3 (A j) (B j) (carryBit A B j.val)
  have hx2 := bSize_xor3 (B j) (A j) (carryBit B A j.val)
  have hlin : 12 * (Γ.bSize + ((carryBit A B j.val).iff (carryBit B A j.val)).bSize +
      ((xor3 (A j) (B j) (carryBit A B j.val)).iff (xor3 (B j) (A j) (carryBit B A j.val))).bSize) +
      25 ≤ 10 ^ 12 * (Mc + 1) := by
    dsimp only [BForm.iff, BForm.bSize] at hx1 hx2 ⊢; omega
  have hrc7 := ruleCost7_ge_step hlin
  dsimp only [Mc] at hrc7 hjW hmul
  exact apply1_le hrc7 (Nat.le_trans (Nat.add_le_add_right hjW _)
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide)) _) (Nat.le_of_eq hmul.symm)))

/-- Adding `zeroVec W` produces zero carry at every bit position. -/
theorem frege_carryBit_zeroR {W M : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (h1 : 1 ≤ M) :
    ∀ j ≤ W, FDerives Γ ((carryBit A (zeroVec W) j).iff .bot)
      ((j + 1) * ruleCost (carryBound W M))
  | 0, _ => (fderives_iff_refl Γ .bot).mono (by
      have hΓc := le_carryBound (W := W) hΓ
      have hrc : 100 * (carryBound W M + 1) + 100 ≤ ruleCost (carryBound W M) := by
        dsimp only [ruleCost]; omega
      dsimp only [BForm.bSize]; omega)
  | j + 1, hj => by
      have hlt : j < W := by omega
      have ih := frege_carryBit_zeroR hΓ hA h1 j (by omega)
      let Mc := carryBound W M
      let σ : Nat → BForm := fun | 0 => A ⟨j, hlt⟩ | 1 => carryBit A (zeroVec W) j | _ => .bot
      let T : BForm :=
        .imp ((BForm.var 1).iff .bot) ((carryStep (.var 0) .bot (.var 1)).iff .bot)
      have hZ : (zeroVec W).maxSz M := maxSz_mono (maxSz_zeroVec W) h1
      have hMc : ∀ i < 2, (σ i).bSize ≤ Mc := fun i hi => by
        match i with
        | 0 => exact le_carryBound (hA ⟨j, hlt⟩)
        | 1 => exact bSize_carryBit_le_bound hA hZ (show j ≤ W by omega)
        | _ + 2 => omega
      have ht : FProves
          (.imp ((carryBit A (zeroVec W) j).iff .bot)
            ((carryStep (A ⟨j, hlt⟩) .bot (carryBit A (zeroVec W) j)).iff .bot))
          (10 ^ 10 * (Mc + 1)) :=
        fproves_of_small_taut 2 Mc σ T (by decide) (by decide) hMc
          (varsLt_of_bool T (by decide))
          (fun v => by
            simp only [T, BForm.bEval, BForm.bEval_iff, bEval_carryStep]
            cases v 0 <;> cases v 1 <;> rfl)
      have hstep := fderives_apply1 ht ih
      dsimp only [carryBit, zeroVec]; simp only [hlt, ↓reduceDIte]
      refine hstep.mono ?_
      have h0 := le_carryBound (W := W) (hA ⟨j, hlt⟩)
      have h1' := bSize_carryBit_le_bound hA hZ (show j ≤ W by omega)
      have hΓc := le_carryBound (W := W) hΓ
      have hmul : (j + 1 + 1) * ruleCost Mc = (j + 1) * ruleCost Mc + ruleCost Mc := by
        rw [Nat.add_mul, Nat.one_mul]
      have hlin : 12 * (Γ.bSize + ((carryBit A (zeroVec W) j).iff .bot).bSize +
          ((carryStep (A ⟨j, hlt⟩) .bot (carryBit A (zeroVec W) j)).iff .bot).bSize) + 25 ≤
          10 ^ 9 * (Mc + 1) := by
        dsimp only [BForm.iff, carryStep, BForm.bSize] at ⊢; omega
      have hrc := ruleCost_ge_step hlin
      dsimp only [Mc] at hrc hmul
      exact apply1_le hrc (by omega)

/-- Right identity of `addVecW` in Frege: `Γ ⊢ addVecW A (zeroVec W) = A`. -/
theorem frege_addVecW_zeroR {W M : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (h1 : 1 ≤ M) :
    FVecEq Γ (addVecW A (zeroVec W)) A ((W + 2) * ruleCost7 (carryBound W M)) := fun j => by
  let Mc := carryBound W M
  have hc := frege_carryBit_zeroR hΓ hA h1 j.val (Nat.le_of_lt j.isLt)
  have hZ : (zeroVec W).maxSz M := maxSz_mono (maxSz_zeroVec W) h1
  let σ : Nat → BForm := fun | 0 => A j | 1 => carryBit A (zeroVec W) j.val | _ => .bot
  let T : BForm :=
    .imp ((BForm.var 1).iff .bot) ((xor3 (.var 0) .bot (.var 1)).iff (.var 0))
  have hMc : ∀ i < 2, (σ i).bSize ≤ Mc := fun i hi => by
    match i with
    | 0 => exact le_carryBound (hA j)
    | 1 => exact bSize_carryBit_le_bound hA hZ (Nat.le_of_lt j.isLt)
    | _ + 2 => omega
  have ht : FProves
      (.imp ((carryBit A (zeroVec W) j.val).iff .bot)
        ((xor3 (A j) .bot (carryBit A (zeroVec W) j.val)).iff (A j)))
      (10 ^ 12 * (Mc + 1)) :=
    fproves_of_taut7 2 Mc σ T (by decide) (by decide) hMc
      (varsLt_of_bool T (by decide))
      (fun v => by
        simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3]
        cases v 0 <;> cases v 1 <;> rfl)
  have hstep := fderives_apply1 ht hc
  refine hstep.mono ?_
  have h0 := le_carryBound (W := W) (hA j)
  have h1' := bSize_carryBit_le_bound hA hZ (Nat.le_of_lt j.isLt)
  have hΓc := le_carryBound (W := W) hΓ
  have hrc : ruleCost Mc ≤ ruleCost7 Mc := by dsimp only [ruleCost, ruleCost7]; omega
  have hjW : (j.val + 1) * ruleCost Mc ≤ W * ruleCost7 Mc := Nat.mul_le_mul j.isLt hrc
  have hmul : (W + 2) * ruleCost7 Mc = W * ruleCost7 Mc + 2 * ruleCost7 Mc := by rw [Nat.add_mul]
  have hx := bSize_xor3 (A j) .bot (carryBit A (zeroVec W) j.val)
  have hlin : 12 * (Γ.bSize + ((carryBit A (zeroVec W) j.val).iff .bot).bSize +
      ((xor3 (A j) .bot (carryBit A (zeroVec W) j.val)).iff (A j)).bSize) + 25 ≤
      10 ^ 12 * (Mc + 1) := by
    dsimp only [BForm.iff, BForm.bSize] at hx ⊢; omega
  have hrc7 := ruleCost7_ge_step hlin
  dsimp only [Mc] at hrc7 hjW hmul
  exact apply1_le hrc7 (Nat.le_trans (Nat.add_le_add_right hjW _)
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide)) _) (Nat.le_of_eq hmul.symm)))

/-- Right cancellation for `addVecW` in Frege: from `addVecW A C = addVecW B C` derive `A = B`. -/
theorem frege_addVecW_cancelR {W M S : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M)
    (heq : FVecEq Γ (addVecW A C) (addVecW B C) S) :
    FVecEq Γ A B ((W + 2) * (S + ruleCost7 (carryBound W M))) := by
  let Mc := carryBound W M
  have hcarry : ∀ k ≤ W, FDerives Γ ((carryBit A C k).iff (carryBit B C k))
      ((k + 1) * (S + ruleCost7 Mc)) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact (fderives_iff_refl Γ .bot).mono (by
          have hΓc := le_carryBound (W := W) hΓ
          have hrc : 100 * (Mc + 1) + 100 ≤ ruleCost7 Mc := by dsimp only [ruleCost7]; omega
          dsimp only [BForm.bSize]; omega)
    | succ r ih =>
        intro hr
        have ih' := ih (by omega)
        have hlt : r < W := by omega
        let σ : Nat → BForm := fun
          | 0 => A ⟨r, hlt⟩ | 1 => B ⟨r, hlt⟩ | 2 => C ⟨r, hlt⟩
          | 3 => carryBit A C r | 4 => carryBit B C r | _ => .bot
        let T : BForm :=
          .imp ((xor3 (.var 0) (.var 2) (.var 3)).iff (xor3 (.var 1) (.var 2) (.var 4)))
            (.imp ((BForm.var 3).iff (.var 4))
              ((carryStep (.var 0) (.var 2) (.var 3)).iff
                (carryStep (.var 1) (.var 2) (.var 4))))
        have hMc : ∀ i < 5, (σ i).bSize ≤ Mc := fun i hi => by
          match i with
          | 0 => exact le_carryBound (hA ⟨r, hlt⟩)
          | 1 => exact le_carryBound (hB ⟨r, hlt⟩)
          | 2 => exact le_carryBound (hC ⟨r, hlt⟩)
          | 3 => exact bSize_carryBit_le_bound hA hC (show r ≤ W by omega)
          | 4 => exact bSize_carryBit_le_bound hB hC (show r ≤ W by omega)
          | _ + 5 => omega
        have ht : FProves
            (.imp ((xor3 (A ⟨r, hlt⟩) (C ⟨r, hlt⟩) (carryBit A C r)).iff
                (xor3 (B ⟨r, hlt⟩) (C ⟨r, hlt⟩) (carryBit B C r)))
              (.imp ((carryBit A C r).iff (carryBit B C r))
                ((carryStep (A ⟨r, hlt⟩) (C ⟨r, hlt⟩) (carryBit A C r)).iff
                  (carryStep (B ⟨r, hlt⟩) (C ⟨r, hlt⟩) (carryBit B C r)))))
            (10 ^ 12 * (Mc + 1)) :=
          fproves_of_taut7 5 Mc σ T (by decide) (by decide) hMc
            (varsLt_of_bool T (by decide))
            (fun v => by
              simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3, bEval_carryStep]
              exact allBool5_sound
                (fun a b c c1 c2 =>
                  !(xor (xor a c) c1 == xor (xor b c) c2) || (!(c1 == c2) ||
                    (((a && c) || ((a || c) && c1)) == ((b && c) || ((b || c) && c2)))))
                rfl (v 0) (v 1) (v 2) (v 3) (v 4))
        have hstep := fderives_apply2 ht (heq ⟨r, hlt⟩) ih'
        dsimp only [carryBit]; simp only [hlt, ↓reduceDIte]
        refine hstep.mono ?_
        have h0 := le_carryBound (W := W) (hA ⟨r, hlt⟩)
        have h1 := le_carryBound (W := W) (hB ⟨r, hlt⟩)
        have h2 := le_carryBound (W := W) (hC ⟨r, hlt⟩)
        have h3 := bSize_carryBit_le_bound hA hC (show r ≤ W by omega)
        have h4 := bSize_carryBit_le_bound hB hC (show r ≤ W by omega)
        have hΓc := le_carryBound (W := W) hΓ
        have hx1 := bSize_xor3 (A ⟨r, hlt⟩) (C ⟨r, hlt⟩) (carryBit A C r)
        have hx2 := bSize_xor3 (B ⟨r, hlt⟩) (C ⟨r, hlt⟩) (carryBit B C r)
        have hmul : (r + 1 + 1) * (S + ruleCost7 Mc) =
            (r + 1) * (S + ruleCost7 Mc) + (S + ruleCost7 Mc) := by
          rw [Nat.add_mul, Nat.one_mul]
        have hlin : 20 * (Γ.bSize +
            ((xor3 (A ⟨r, hlt⟩) (C ⟨r, hlt⟩) (carryBit A C r)).iff
              (xor3 (B ⟨r, hlt⟩) (C ⟨r, hlt⟩) (carryBit B C r))).bSize +
            ((carryBit A C r).iff (carryBit B C r)).bSize +
            ((carryStep (A ⟨r, hlt⟩) (C ⟨r, hlt⟩) (carryBit A C r)).iff
              (carryStep (B ⟨r, hlt⟩) (C ⟨r, hlt⟩) (carryBit B C r))).bSize) + 50 ≤
            10 ^ 12 * (Mc + 1) := by
          dsimp only [BForm.iff, carryStep, BForm.bSize] at hx1 hx2 ⊢; omega
        have hrc7 := ruleCost7_ge_step hlin
        dsimp only [Mc] at hrc7 hmul ⊢
        exact apply2_le hrc7 (by omega)
  intro j
  have hc := hcarry j.val (Nat.le_of_lt j.isLt)
  let σ : Nat → BForm := fun
    | 0 => A j | 1 => B j | 2 => C j
    | 3 => carryBit A C j.val | 4 => carryBit B C j.val | _ => .bot
  let T : BForm :=
    .imp ((xor3 (.var 0) (.var 2) (.var 3)).iff (xor3 (.var 1) (.var 2) (.var 4)))
      (.imp ((BForm.var 3).iff (.var 4)) ((BForm.var 0).iff (.var 1)))
  have hMc : ∀ i < 5, (σ i).bSize ≤ Mc := fun i hi => by
    match i with
    | 0 => exact le_carryBound (hA j)
    | 1 => exact le_carryBound (hB j)
    | 2 => exact le_carryBound (hC j)
    | 3 => exact bSize_carryBit_le_bound hA hC (Nat.le_of_lt j.isLt)
    | 4 => exact bSize_carryBit_le_bound hB hC (Nat.le_of_lt j.isLt)
    | _ + 5 => omega
  have ht : FProves
      (.imp ((xor3 (A j) (C j) (carryBit A C j.val)).iff (xor3 (B j) (C j) (carryBit B C j.val)))
        (.imp ((carryBit A C j.val).iff (carryBit B C j.val)) ((A j).iff (B j))))
      (10 ^ 12 * (Mc + 1)) :=
    fproves_of_taut7 5 Mc σ T (by decide) (by decide) hMc
      (varsLt_of_bool T (by decide))
      (fun v => by
        simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3]
        exact allBool5_sound
          (fun a b c c1 c2 =>
            !(xor (xor a c) c1 == xor (xor b c) c2) || (!(c1 == c2) || (a == b)))
          rfl (v 0) (v 1) (v 2) (v 3) (v 4))
  have hstep := fderives_apply2 ht (heq j) hc
  refine hstep.mono ?_
  have h0 := le_carryBound (W := W) (hA j)
  have h1 := le_carryBound (W := W) (hB j)
  have h2 := le_carryBound (W := W) (hC j)
  have h3 := bSize_carryBit_le_bound hA hC (Nat.le_of_lt j.isLt)
  have h4 := bSize_carryBit_le_bound hB hC (Nat.le_of_lt j.isLt)
  have hΓc := le_carryBound (W := W) hΓ
  have hx1 := bSize_xor3 (A j) (C j) (carryBit A C j.val)
  have hx2 := bSize_xor3 (B j) (C j) (carryBit B C j.val)
  have hjW : (j.val + 1) * (S + ruleCost7 Mc) ≤ W * (S + ruleCost7 Mc) :=
    Nat.mul_le_mul_right _ j.isLt
  have hmul : (W + 2) * (S + ruleCost7 Mc) = W * (S + ruleCost7 Mc) + 2 * (S + ruleCost7 Mc) := by
    rw [Nat.add_mul]
  have hlin : 20 * (Γ.bSize +
      ((xor3 (A j) (C j) (carryBit A C j.val)).iff (xor3 (B j) (C j) (carryBit B C j.val))).bSize +
      ((carryBit A C j.val).iff (carryBit B C j.val)).bSize + ((A j).iff (B j)).bSize) + 50 ≤
      10 ^ 12 * (Mc + 1) := by
    dsimp only [BForm.iff, BForm.bSize] at hx1 hx2 ⊢; omega
  have hrc7 := ruleCost7_ge_step hlin
  dsimp only [Mc] at hrc7 hjW hmul ⊢
  exact apply2_le hrc7 (by omega)

/-- Uniform formula-size bound for the 2-bit carry invariant in `frege_csa32W_eq`. -/
def csaCarryBound (W M : Nat) : Nat :=
  (W + 1) * (W * (32 * M + 40) + 80 * M + 160) + 20

/-- Helper: `csaCarryBound` dominates all intermediate formulas in `frege_csa32W_eq`. -/
private theorem csaCarryBound_ge {W M : Nat} :
    M ≤ csaCarryBound W M ∧
    10 * M + 15 ≤ csaCarryBound W M ∧
    W * (8 * M + 10) + 8 * M + 18 ≤ csaCarryBound W M ∧
    W * (4 * M + 5) + 1 ≤ csaCarryBound W M ∧
    W * (4 * (10 * M + 15) + 5) + 1 ≤ csaCarryBound W M ∧
    W * (4 * (W * (8 * M + 10) + 8 * M + 18) + 5) + 1 ≤ csaCarryBound W M := by
  have h1 : W * (8 * M + 10) ≤ W * (32 * M + 40) := Nat.mul_le_mul_left W (by omega)
  have h2 : W * (4 * M + 5) ≤ W * (32 * M + 40) := Nat.mul_le_mul_left W (by omega)
  have h3 : W * (4 * (10 * M + 15) + 5) ≤ W * (80 * M + 160) := Nat.mul_le_mul_left W (by omega)
  have h4 : 4 * (W * (8 * M + 10) + 8 * M + 18) + 5 ≤ W * (32 * M + 40) + 80 * M + 160 := by
    have : 4 * (W * (8 * M + 10)) = W * (32 * M + 40) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 4 W, Nat.mul_assoc, Nat.mul_add, ← Nat.mul_assoc]
    omega
  have h5 : W * (4 * (W * (8 * M + 10) + 8 * M + 18) + 5) ≤
      (W + 1) * (W * (32 * M + 40) + 80 * M + 160) :=
    Nat.mul_le_mul (Nat.le_succ W) h4
  have h6 : W * (32 * M + 40) + 80 * M + 160 ≤
      (W + 1) * (W * (32 * M + 40) + 80 * M + 160) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos W)
  have h7 : W * (80 * M + 160) ≤ (W + 1) * (W * (32 * M + 40) + 80 * M + 160) :=
    Nat.mul_le_mul (Nat.le_succ W) (by omega)
  dsimp only [csaCarryBound]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Helper: `csa32W` carry bit at index `k` (`0` at `k = 0`, `maj3` at `k = r + 1`). -/
private def csaDBit {W : Nat} (A B C : BVec W) : Nat → BForm
  | 0 => .bot
  | r + 1 => if h : r < W then maj3 (A ⟨r, h⟩) (B ⟨r, h⟩) (C ⟨r, h⟩) else .bot

/-- **Carry-Save 3-to-2 Correctness in Frege (`frege_csa32W_eq`):**
`Γ ⊢ addVecW (csa32W A B C).1 (csa32W A B C).2 = addVecW (addVecW A B) C` in strictly linear
proof size `O(W * ruleCost7 (csaCarryBound W M))` via a 2-bit carry invariant. -/
theorem frege_csa32W_eq {W M : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) :
    FVecEq Γ (addVecW (csa32W A B C).1 (csa32W A B C).2) (addVecW (addVecW A B) C)
      ((4 * W + 8) * ruleCost7 (csaCarryBound W M)) := by
  let S := (csa32W A B C).1
  let D := (csa32W A B C).2
  let E := addVecW A B
  let Mc := csaCarryBound W M
  obtain ⟨hge1, hge2, hge3, hge4, hge5, hge6⟩ := csaCarryBound_ge (W := W) (M := M)
  obtain ⟨hS, hD⟩ := maxSz_csa32W hA hB hC
  have hE := maxSz_addVecW hA hB
  let P1 (k : Nat) : BForm :=
    (xor2 (csaDBit A B C k) (carryBit S D k)).iff (xor2 (carryBit A B k) (carryBit E C k))
  let P2 (k : Nat) : BForm :=
    (BForm.and (csaDBit A B C k) (carryBit S D k)).iff (.and (carryBit A B k) (carryBit E C k))
  let Inv (k : Nat) : BForm := .and (P1 k) (P2 k)
  have hDbit_eq : ∀ (j : Fin W), D j = csaDBit A B C j.val := fun ⟨jv, hjv⟩ => by
    cases jv with
    | zero => rfl
    | succ r =>
        dsimp only [D, csa32W, csaDBit]
        have hr : r < W := by omega
        simp only [hr, ↓reduceDIte]
  have hDbit_sz : ∀ k ≤ W, (csaDBit A B C k).bSize ≤ Mc := fun k hk => by
    cases k with
    | zero => dsimp only [csaDBit, BForm.bSize, Mc, csaCarryBound]; omega
    | succ r =>
        dsimp only [csaDBit]
        if hr : r < W then
          simp only [hr, ↓reduceDIte]; rw [bSize_maj3]
          have := hA ⟨r, hr⟩; have := hB ⟨r, hr⟩; have := hC ⟨r, hr⟩; omega
        else
          simp only [hr, ↓reduceDIte, BForm.bSize]; dsimp only [Mc, csaCarryBound]; omega
  have hcsd_sz : ∀ k ≤ W, (carryBit S D k).bSize ≤ Mc := fun k hk => by
    have h1 := bSize_carryBit_le hS hD k
    have h2 : k * (4 * (10 * M + 15) + 5) ≤ W * (4 * (10 * M + 15) + 5) :=
      Nat.mul_le_mul_right _ hk
    dsimp only [S, D, Mc]; omega
  have hcab_sz : ∀ k ≤ W, (carryBit A B k).bSize ≤ Mc := fun k hk => by
    have h1 := bSize_carryBit_le hA hB k
    have h2 : k * (4 * M + 5) ≤ W * (4 * M + 5) := Nat.mul_le_mul_right _ hk
    dsimp only [Mc]; omega
  have hcec_sz : ∀ k ≤ W, (carryBit E C k).bSize ≤ Mc := fun k hk => by
    have hC' : C.maxSz (W * (8 * M + 10) + 8 * M + 18) := maxSz_mono hC (by omega)
    have h1 := bSize_carryBit_le hE hC' k
    have h2 : k * (4 * (W * (8 * M + 10) + 8 * M + 18) + 5) ≤
        W * (4 * (W * (8 * M + 10) + 8 * M + 18) + 5) := Nat.mul_le_mul_right _ hk
    dsimp only [E, Mc]; omega
  have hInv_sz : ∀ k ≤ W, (Inv k).bSize ≤ 100 * Mc + 100 := fun k hk => by
    have h1 := hDbit_sz k hk; have h2 := hcsd_sz k hk
    have h3 := hcab_sz k hk; have h4 := hcec_sz k hk
    have hx1 := bSize_xor2 (csaDBit A B C k) (carryBit S D k)
    have hx2 := bSize_xor2 (carryBit A B k) (carryBit E C k)
    dsimp only [Inv, P1, P2, BForm.iff, BForm.bSize]; omega
  have hv0 := varsLt_var (m := 7) (j := 0) (by decide)
  have hv1 := varsLt_var (m := 7) (j := 1) (by decide)
  have hv2 := varsLt_var (m := 7) (j := 2) (by decide)
  have hv3 := varsLt_var (m := 7) (j := 3) (by decide)
  have hv4 := varsLt_var (m := 7) (j := 4) (by decide)
  have hv5 := varsLt_var (m := 7) (j := 5) (by decide)
  have hv6 := varsLt_var (m := 7) (j := 6) (by decide)
  let vS := xor3 (.var 0) (.var 1) (.var 2)
  let vD' := maj3 (.var 0) (.var 1) (.var 2)
  let vE := xor3 (.var 0) (.var 1) (.var 5)
  let vCsd' := carryStep vS (.var 3) (.var 4)
  let vCab' := carryStep (.var 0) (.var 1) (.var 5)
  let vCec' := carryStep vE (.var 2) (.var 6)
  let vInv : BForm :=
    .and ((xor2 (.var 3) (.var 4)).iff (xor2 (.var 5) (.var 6)))
      ((BForm.and (.var 3) (.var 4)).iff (.and (.var 5) (.var 6)))
  have hvInv : varsLt 7 vInv :=
    varsLt_and (varsLt_iff (varsLt_xor2 hv3 hv4) (varsLt_xor2 hv5 hv6))
      (varsLt_iff (varsLt_and hv3 hv4) (varsLt_and hv5 hv6))
  -- 2-bit carry invariant induction (strictly linear via DAG-sharing of `Inv k`)
  have hInv : ∀ k ≤ W, FDerives Γ (Inv k) ((4 * k + 2) * ruleCost7 Mc) := by
    intro k
    induction k with
    | zero =>
        intro _
        have h1 := fderives_iff_refl Γ (xor2 .bot .bot)
        have h2 := fderives_iff_refl Γ (.and .bot .bot)
        dsimp only [Inv, P1, P2, csaDBit, carryBit]
        refine (fderives_andI h1 h2).mono ?_
        have hrc : 500 * Mc + 5000 ≤ ruleCost7 Mc := by dsimp only [ruleCost7]; omega
        dsimp only [xor2, BForm.iff, BForm.bSize] at h1 h2 ⊢
        omega
    | succ r ih =>
        intro hr
        have ih' := ih (by omega)
        have hlt : r < W := by omega
        let σ : Nat → BForm := fun
          | 0 => A ⟨r, hlt⟩ | 1 => B ⟨r, hlt⟩ | 2 => C ⟨r, hlt⟩
          | 3 => csaDBit A B C r | 4 => carryBit S D r
          | 5 => carryBit A B r | 6 => carryBit E C r | _ => .bot
        let T1 : BForm := .imp vInv ((xor2 vD' vCsd').iff (xor2 vCab' vCec'))
        let T2 : BForm := .imp vInv ((BForm.and vD' vCsd').iff (.and vCab' vCec'))
        have hMc : ∀ i < 7, (σ i).bSize ≤ Mc := fun i hi => by
          match i with
          | 0 => exact Nat.le_trans (hA ⟨r, hlt⟩) hge1
          | 1 => exact Nat.le_trans (hB ⟨r, hlt⟩) hge1
          | 2 => exact Nat.le_trans (hC ⟨r, hlt⟩) hge1
          | 3 => exact hDbit_sz r (by omega)
          | 4 => exact hcsd_sz r (by omega)
          | 5 => exact hcab_sz r (by omega)
          | 6 => exact hcec_sz r (by omega)
          | _ + 7 => omega
        have hT1_sz : T1.bSize ≤ 700 := by
          have hs := bSize_xor3 (.var 0) (.var 1) (.var 2)
          have hd := bSize_maj3 (.var 0) (.var 1) (.var 2)
          have he := bSize_xor3 (.var 0) (.var 1) (.var 5)
          have h1 := bSize_carryStep vS (.var 3) (.var 4)
          have h2 := bSize_carryStep (.var 0) (.var 1) (.var 5)
          have h3 := bSize_carryStep vE (.var 2) (.var 6)
          have hx1 := bSize_xor2 (.var 3) (.var 4); have hx2 := bSize_xor2 (.var 5) (.var 6)
          have hx3 := bSize_xor2 vD' vCsd'; have hx4 := bSize_xor2 vCab' vCec'
          dsimp only [T1, vInv, vD', vCsd', vCab', vCec', vS, vE, BForm.iff, BForm.bSize] at *
          omega
        have hT2_sz : T2.bSize ≤ 700 := by
          have hs := bSize_xor3 (.var 0) (.var 1) (.var 2)
          have hd := bSize_maj3 (.var 0) (.var 1) (.var 2)
          have he := bSize_xor3 (.var 0) (.var 1) (.var 5)
          have h1 := bSize_carryStep vS (.var 3) (.var 4)
          have h2 := bSize_carryStep (.var 0) (.var 1) (.var 5)
          have h3 := bSize_carryStep vE (.var 2) (.var 6)
          have hx1 := bSize_xor2 (.var 3) (.var 4); have hx2 := bSize_xor2 (.var 5) (.var 6)
          dsimp only [T2, vInv, vD', vCsd', vCab', vCec', vS, vE, BForm.iff, BForm.bSize] at *
          omega
        have hvCsd : varsLt 7 vCsd' := varsLt_carryStep (varsLt_xor3 hv0 hv1 hv2) hv3 hv4
        have hvCab : varsLt 7 vCab' := varsLt_carryStep hv0 hv1 hv5
        have hvCec : varsLt 7 vCec' := varsLt_carryStep (varsLt_xor3 hv0 hv1 hv5) hv2 hv6
        have hvD' : varsLt 7 vD' := varsLt_maj3 hv0 hv1 hv2
        have ht1 : FProves (substBForm σ T1) (10 ^ 12 * (Mc + 1)) :=
          fproves_of_taut7 7 Mc σ T1 (by decide) hT1_sz hMc
            (varsLt_imp hvInv (varsLt_iff (varsLt_xor2 hvD' hvCsd) (varsLt_xor2 hvCab hvCec)))
            (fun v => by
              simp only [T1, vInv, vD', vCsd', vCab', vCec', vS, vE,
                BForm.bEval, BForm.bEval_iff, bEval_xor2, bEval_xor3, bEval_maj3, bEval_carryStep]
              exact allBool7_sound
                (fun a b c d csd cab cec =>
                  !((xor d csd == xor cab cec) && ((d && csd) == (cab && cec))) ||
                    (xor ((a && b) || (c && (a || b)))
                      (((xor (xor a b) c && d) || ((xor (xor a b) c || d) && csd))) ==
                     xor ((a && b) || ((a || b) && cab))
                      (((xor (xor a b) cab && c) || ((xor (xor a b) cab || c) && cec)))))
                (by rfl) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
        have ht2 : FProves (substBForm σ T2) (10 ^ 12 * (Mc + 1)) :=
          fproves_of_taut7 7 Mc σ T2 (by decide) hT2_sz hMc
            (varsLt_imp hvInv (varsLt_iff (varsLt_and hvD' hvCsd) (varsLt_and hvCab hvCec)))
            (fun v => by
              simp only [T2, vInv, vD', vCsd', vCab', vCec', vS, vE,
                BForm.bEval, BForm.bEval_iff, bEval_xor2, bEval_xor3, bEval_maj3, bEval_carryStep]
              exact allBool7_sound
                (fun a b c d csd cab cec =>
                  !((xor d csd == xor cab cec) && ((d && csd) == (cab && cec))) ||
                    ((((a && b) || (c && (a || b))) &&
                      (((xor (xor a b) c && d) || ((xor (xor a b) c || d) && csd)))) ==
                     (((a && b) || ((a || b) && cab)) &&
                      (((xor (xor a b) cab && c) || ((xor (xor a b) cab || c) && cec))))))
                (by rfl) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
        have hstep_imp : FDerives (Inv r) (Inv (r + 1)) (3 * ruleCost7 Mc) := by
          have h1 : FDerives (Inv r) (P1 (r + 1)) (10 ^ 12 * (Mc + 1)) := by
            have heq1 : substBForm σ T1 = .imp (Inv r) (P1 (r + 1)) := by
              dsimp only [T1, vInv, vD', vCsd', vCab', vCec', vS, vE, substBForm, σ,
                Inv, P1, P2, BForm.iff, xor3, xor2, maj3, carryStep, carryBit, csaDBit]
              simp only [hlt, ↓reduceDIte]
              rw [hDbit_eq ⟨r, hlt⟩]; rfl
            dsimp only [FDerives]; rw [← heq1]; exact ht1
          have h2 : FDerives (Inv r) (P2 (r + 1)) (10 ^ 12 * (Mc + 1)) := by
            have heq2 : substBForm σ T2 = .imp (Inv r) (P2 (r + 1)) := by
              dsimp only [T2, vInv, vD', vCsd', vCab', vCec', vS, vE, substBForm, σ,
                Inv, P1, P2, BForm.iff, xor3, xor2, maj3, carryStep, carryBit, csaDBit]
              simp only [hlt, ↓reduceDIte]
              rw [hDbit_eq ⟨r, hlt⟩]; rfl
            dsimp only [FDerives]; rw [← heq2]; exact ht2
          refine (fderives_andI h1 h2).mono ?_
          have hIr := hInv_sz r (by omega)
          have hIr1 := hInv_sz (r + 1) hr
          dsimp only [Inv, BForm.bSize] at hIr1
          have hlin : 20 * (Inv r).bSize + 24 * (P1 (r + 1)).bSize + 24 * (P2 (r + 1)).bSize + 50 ≤
              10 ^ 12 * (Mc + 1) := by omega
          have hrc7 := ruleCost7_ge_step hlin
          have hhalf : 10 ^ 12 * (Mc + 1) ≤ ruleCost7 Mc := by dsimp only [ruleCost7]; omega
          omega
        have hsyl := fderives_syl ih' hstep_imp
        refine hsyl.mono ?_
        have hIr := hInv_sz r (by omega)
        have hIr1 := hInv_sz (r + 1) hr
        have hlin : 10 * Γ.bSize + 8 * (Inv r).bSize + 8 * (Inv (r + 1)).bSize + 20 ≤
            ruleCost7 Mc := by
          have : 10000 * Mc + 10000 ≤ ruleCost7 Mc := by dsimp only [ruleCost7]; omega
          omega
        have hmul : (4 * (r + 1) + 2) * ruleCost7 Mc =
            (4 * r + 2) * ruleCost7 Mc + 4 * ruleCost7 Mc := by
          rw [← Nat.add_mul, show 4 * r + 2 + 4 = 4 * (r + 1) + 2 by omega]
        omega
  -- Conclude bit `j` equality from `Inv j.val` in one 7-atom step!
  intro j
  have hIj := hInv j.val (Nat.le_of_lt j.isLt)
  let σ : Nat → BForm := fun
    | 0 => A j | 1 => B j | 2 => C j
    | 3 => csaDBit A B C j.val | 4 => carryBit S D j.val
    | 5 => carryBit A B j.val | 6 => carryBit E C j.val | _ => .bot
  let T3 : BForm := .imp vInv ((xor3 vS (.var 3) (.var 4)).iff (xor3 vE (.var 2) (.var 6)))
  have hMc : ∀ i < 7, (σ i).bSize ≤ Mc := fun i hi => by
    match i with
    | 0 => exact Nat.le_trans (hA j) hge1
    | 1 => exact Nat.le_trans (hB j) hge1
    | 2 => exact Nat.le_trans (hC j) hge1
    | 3 => exact hDbit_sz j.val (Nat.le_of_lt j.isLt)
    | 4 => exact hcsd_sz j.val (Nat.le_of_lt j.isLt)
    | 5 => exact hcab_sz j.val (Nat.le_of_lt j.isLt)
    | 6 => exact hcec_sz j.val (Nat.le_of_lt j.isLt)
    | _ + 7 => omega
  have hT3_sz : T3.bSize ≤ 700 := by
    have hs := bSize_xor3 (.var 0) (.var 1) (.var 2)
    have he := bSize_xor3 (.var 0) (.var 1) (.var 5)
    have h1 := bSize_xor3 vS (.var 3) (.var 4); have h2 := bSize_xor3 vE (.var 2) (.var 6)
    have hx1 := bSize_xor2 (.var 3) (.var 4); have hx2 := bSize_xor2 (.var 5) (.var 6)
    dsimp only [T3, vInv, vS, vE, BForm.iff, BForm.bSize] at *; omega
  have ht3 : FProves (substBForm σ T3) (10 ^ 12 * (Mc + 1)) :=
    fproves_of_taut7 7 Mc σ T3 (by decide) hT3_sz hMc
      (varsLt_imp hvInv (varsLt_iff (varsLt_xor3 (varsLt_xor3 hv0 hv1 hv2) hv3 hv4)
        (varsLt_xor3 (varsLt_xor3 hv0 hv1 hv5) hv2 hv6)))
      (fun v => by
        simp only [T3, vInv, vS, vE, BForm.bEval, BForm.bEval_iff, bEval_xor2, bEval_xor3]
        exact allBool7_sound
          (fun a b c d csd cab cec =>
            !((xor d csd == xor cab cec) && ((d && csd) == (cab && cec))) ||
              (xor (xor (xor (xor a b) c) d) csd == xor (xor (xor (xor a b) cab) c) cec))
          rfl (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
  have heq3 : substBForm σ T3 = .imp (Inv j.val) ((addVecW S D j).iff (addVecW E C j)) := by
    dsimp only [T3, vInv, vS, vE, substBForm, σ, Inv, P1, P2, BForm.iff, xor3, xor2, addVecW]
    rw [hDbit_eq j]; rfl
  have hstep := fderives_syl hIj (show FDerives (Inv j.val) _ _ by
    dsimp only [FDerives]; rw [← heq3]; exact ht3)
  refine hstep.mono ?_
  have hIj_sz := hInv_sz j.val (Nat.le_of_lt j.isLt)
  have hx1 := bSize_xor3 (S j) (D j) (carryBit S D j.val)
  have hx2 := bSize_xor3 (E j) (C j) (carryBit E C j.val)
  have hsj : (S j).bSize ≤ 10 * M + 15 := hS j
  have hdj : (D j).bSize ≤ 10 * M + 15 := hD j
  have hej : (E j).bSize ≤ W * (8 * M + 10) + 8 * M + 18 := hE j
  have hcj := hC j
  have hcsd := hcsd_sz j.val (Nat.le_of_lt j.isLt)
  have hcec := hcec_sz j.val (Nat.le_of_lt j.isLt)
  have hjW : (4 * j.val + 2) * ruleCost7 Mc ≤ (4 * W + 2) * ruleCost7 Mc :=
    Nat.mul_le_mul_right _ (by have := j.isLt; omega)
  have hmul : (4 * W + 8) * ruleCost7 Mc = (4 * W + 2) * ruleCost7 Mc + 6 * ruleCost7 Mc := by
    rw [← Nat.add_mul]
  have hlin : 10 * Γ.bSize + 8 * (Inv j.val).bSize +
      8 * ((addVecW S D j).iff (addVecW E C j)).bSize + 20 ≤ 10 ^ 12 * (Mc + 1) := by
    dsimp only [addVecW, BForm.iff, BForm.bSize] at ⊢; omega
  have hrc7 := ruleCost7_ge_step hlin
  dsimp only [Mc] at hjW hmul hrc7 ⊢
  omega

/-- Cyclic rotation symmetry of `csa32W A B C` in Frege (`A, B, C` → `B, C, A`). -/
theorem frege_csa32W_rot {W M : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) :
    FVecEq Γ (csa32W A B C).1 (csa32W B C A).1 (ruleCost7 M) ∧
    FVecEq Γ (csa32W A B C).2 (csa32W B C A).2 (ruleCost7 M) := by
  constructor
  · intro j
    let σ : Nat → BForm := fun | 0 => A j | 1 => B j | 2 => C j | _ => .bot
    let T : BForm := (xor3 (.var 0) (.var 1) (.var 2)).iff (xor3 (.var 1) (.var 2) (.var 0))
    have ht : FProves ((xor3 (A j) (B j) (C j)).iff (xor3 (B j) (C j) (A j))) (10 ^ 12 * (M + 1)) :=
      fproves_of_taut7 3 M σ T (by decide) (by decide)
        (fun i hi => by
          match i with | 0 => exact hA j | 1 => exact hB j | 2 => exact hC j | _ + 3 => omega)
        (varsLt_of_bool T (by decide))
        (fun v => by
          simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3]
          cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
    refine (fderives_weaken Γ ht).mono ?_
    have ha := hA j; have hb := hB j; have hc := hC j
    have hx1 := bSize_xor3 (A j) (B j) (C j); have hx2 := bSize_xor3 (B j) (C j) (A j)
    have hlin : 3 * Γ.bSize + 6 * ((xor3 (A j) (B j) (C j)).iff (xor3 (B j) (C j) (A j))).bSize +
        6 ≤ 10 ^ 12 * (M + 1) := by dsimp only [BForm.iff, BForm.bSize] at ⊢; omega
    have hrc7 := ruleCost7_ge_step hlin
    omega
  · intro ⟨jv, hjv⟩
    cases jv with
    | zero =>
        dsimp only [csa32W]
        exact (fderives_iff_refl Γ .bot).mono (by dsimp only [BForm.bSize, ruleCost7]; omega)
    | succ r =>
        dsimp only [csa32W]
        have hr : r < W := by omega
        let σ : Nat → BForm := fun
          | 0 => A ⟨r, hr⟩ | 1 => B ⟨r, hr⟩ | 2 => C ⟨r, hr⟩ | _ => .bot
        let T : BForm := (maj3 (.var 0) (.var 1) (.var 2)).iff (maj3 (.var 1) (.var 2) (.var 0))
        have ht : FProves
            ((maj3 (A ⟨r, hr⟩) (B ⟨r, hr⟩) (C ⟨r, hr⟩)).iff
              (maj3 (B ⟨r, hr⟩) (C ⟨r, hr⟩) (A ⟨r, hr⟩))) (10 ^ 12 * (M + 1)) :=
          fproves_of_taut7 3 M σ T (by decide) (by decide)
            (fun i hi => by
              match i with
              | 0 => exact hA ⟨r, hr⟩ | 1 => exact hB ⟨r, hr⟩ | 2 => exact hC ⟨r, hr⟩
              | _ + 3 => omega)
            (varsLt_of_bool T (by decide))
            (fun v => by
              simp only [T, BForm.bEval, BForm.bEval_iff, bEval_maj3]
              cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
        refine (fderives_weaken Γ ht).mono ?_
        have ha := hA ⟨r, hr⟩; have hb := hB ⟨r, hr⟩; have hc := hC ⟨r, hr⟩
        have hm1 := bSize_maj3 (A ⟨r, hr⟩) (B ⟨r, hr⟩) (C ⟨r, hr⟩)
        have hm2 := bSize_maj3 (B ⟨r, hr⟩) (C ⟨r, hr⟩) (A ⟨r, hr⟩)
        have hlin : 3 * Γ.bSize +
            6 * ((maj3 (A ⟨r, hr⟩) (B ⟨r, hr⟩) (C ⟨r, hr⟩)).iff
              (maj3 (B ⟨r, hr⟩) (C ⟨r, hr⟩) (A ⟨r, hr⟩))).bSize + 6 ≤
            10 ^ 12 * (M + 1) := by dsimp only [BForm.iff, BForm.bSize] at ⊢; omega
        have hrc7 := ruleCost7_ge_step hlin
        omega

/-- Helper: `W * (8 * K + 10) = 2 * (W * (4 * K + 5))`. -/
private theorem two_mul_carry_eq (W K : Nat) :
    W * (8 * K + 10) = 2 * (W * (4 * K + 5)) := by
  rw [show 8 * K + 10 = 2 * (4 * K + 5) by omega, Nat.mul_left_comm]

/-- **Associativity of `addVecW` in Frege (`frege_addVecW_assoc`):**
`Γ ⊢ addVecW (addVecW A B) C = addVecW A (addVecW B C)` in `O(W * ruleCost7 (3 * csaCarryBound W M))`
derived cleanly in 4 steps from `frege_csa32W_eq` + `frege_csa32W_rot` + `frege_addVecW_comm`. -/
theorem frege_addVecW_assoc {W M : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) :
    FVecEq Γ (addVecW (addVecW A B) C) (addVecW A (addVecW B C))
      ((15 * W + 60) * ruleCost7 (3 * csaCarryBound W M)) := by
  let Mc := csaCarryBound W M
  obtain ⟨hge1, hge2, hge3, hge4, hge5, hge6⟩ := csaCarryBound_ge (W := W) (M := M)
  obtain ⟨hS1, hD1⟩ := maxSz_csa32W hA hB hC
  obtain ⟨hS2, hD2⟩ := maxSz_csa32W hB hC hA
  have hAB := maxSz_addVecW hA hB
  have hBC := maxSz_addVecW hB hC
  have h1 := frege_csa32W_eq hΓ hA hB hC
  have h2 := frege_csa32W_rot hΓ hA hB hC
  have h2add := frege_addVecW_cong (M := 10 * M + 15) (by omega) hS1 hS2 hD1 hD2 h2.1 h2.2
  have h3 := frege_csa32W_eq hΓ hB hC hA
  have hA2 : A.maxSz (W * (8 * M + 10) + 8 * M + 18) := maxSz_mono hA (by omega)
  have hC2 : C.maxSz (W * (8 * M + 10) + 8 * M + 18) := maxSz_mono hC (by omega)
  have h4 := frege_addVecW_comm (Γ := Γ) (M := W * (8 * M + 10) + 8 * M + 18) (by omega) hBC hA2
  let M2 := 12 * Mc
  have hΓ2 : Γ.bSize ≤ M2 := by dsimp only [M2]; omega
  have hmul_big := two_mul_carry_eq W (W * (8 * M + 10) + 8 * M + 18)
  have hmul_csa := two_mul_carry_eq W (10 * M + 15)
  have hMc_pos : 20 ≤ Mc := by dsimp only [Mc, csaCarryBound]; omega
  have hle_big : W * (8 * (W * (8 * M + 10) + 8 * M + 18) + 10) +
      8 * (W * (8 * M + 10) + 8 * M + 18) + 18 ≤ M2 := by
    rw [hmul_big]; dsimp only [M2]; omega
  have hle_csa : W * (8 * (10 * M + 15) + 10) + 8 * (10 * M + 15) + 18 ≤ M2 := by
    rw [hmul_csa]; dsimp only [M2]; omega
  have hSz_ab_c : (addVecW (addVecW A B) C).maxSz M2 :=
    maxSz_mono (maxSz_addVecW hAB hC2) hle_big
  have hSz_sd1 : (addVecW (csa32W A B C).1 (csa32W A B C).2).maxSz M2 :=
    maxSz_mono (maxSz_addVecW hS1 hD1) hle_csa
  have hSz_sd2 : (addVecW (csa32W B C A).1 (csa32W B C A).2).maxSz M2 :=
    maxSz_mono (maxSz_addVecW hS2 hD2) hle_csa
  have hSz_bc_a : (addVecW (addVecW B C) A).maxSz M2 :=
    maxSz_mono (maxSz_addVecW hBC hA2) hle_big
  have hSz_a_bc : (addVecW A (addVecW B C)).maxSz M2 :=
    maxSz_mono (maxSz_addVecW hA2 hBC) hle_big
  have h1' := fveceq_symm hΓ2 hSz_sd1 hSz_ab_c h1
  have t1 := fveceq_trans hΓ2 hSz_ab_c hSz_sd1 hSz_sd2 h1' h2add
  have t2 := fveceq_trans hΓ2 hSz_ab_c hSz_sd2 hSz_bc_a t1 h3
  have t3 := fveceq_trans hΓ2 hSz_ab_c hSz_bc_a hSz_a_bc t2 h4
  refine fveceq_mono t3 ?_
  let R := ruleCost7 (3 * Mc)
  have hrcMc : ruleCost7 Mc ≤ R := ruleCost7_mono (by omega)
  have hrcM : ruleCost7 M ≤ R := ruleCost7_mono (by omega)
  have hrc1 : ruleCost (carryBound W (10 * M + 15)) ≤ R := by
    have : carryBound W (10 * M + 15) ≤ 3 * Mc := by dsimp only [carryBound]; omega
    exact Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega) (ruleCost7_mono this)
  have hrc4 : ruleCost7 (carryBound W (W * (8 * M + 10) + 8 * M + 18)) ≤ R := by
    have : carryBound W (W * (8 * M + 10) + 8 * M + 18) ≤ 3 * Mc := by
      dsimp only [carryBound]; omega
    exact ruleCost7_mono this
  have hrcM2 : ruleCost M2 ≤ R := by
    dsimp only [ruleCost, ruleCost7, R, M2]; omega
  have hsum3 : ruleCost7 M + ruleCost7 M + ruleCost (carryBound W (10 * M + 15)) ≤ 3 * R := by
    have haux : ∀ a b c : Nat, a ≤ c → b ≤ c → a + a + b ≤ 3 * c := fun _ _ _ _ _ => by omega
    exact haux _ _ _ hrcM hrc1
  have ha1 : (W + 12) * (ruleCost7 M + ruleCost7 M + ruleCost (carryBound W (10 * M + 15))) ≤
      (3 * W + 36) * R := by
    refine Nat.le_trans (Nat.mul_le_mul_left (W + 12) hsum3) (Nat.le_of_eq ?_)
    rw [← Nat.mul_assoc, Nat.add_mul]; congr 1; omega
  have ha2 : (4 * W + 8) * ruleCost7 Mc ≤ (4 * W + 8) * R := Nat.mul_le_mul_left _ hrcMc
  have ha3 : (W + 2) * ruleCost7 (carryBound W (W * (8 * M + 10) + 8 * M + 18)) ≤ (W + 2) * R :=
    Nat.mul_le_mul_left _ hrc4
  have ha4 : (15 * W + 60) * R =
      (4 * W + 8) * R + (3 * W + 36) * R + (4 * W + 8) * R + (W + 2) * R + (3 * W + 6) * R := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
  have ha5 : 4 * ruleCost M2 ≤ (3 * W + 6) * R :=
    Nat.le_trans (Nat.mul_le_mul_left 4 hrcM2) (Nat.mul_le_mul_right _ (by omega))
  have hfin : ∀ a1 a2 a3 a4 m b1 b2 b3 b4 b5 : Nat,
      a1 ≤ b1 → a2 ≤ b2 → a3 ≤ b3 → a4 ≤ b4 → 4 * m ≤ b5 →
      a1 + m + a2 + m + a3 + m + a4 + m ≤ b1 + b2 + b3 + b4 + b5 :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by omega
  change _ ≤ (15 * W + 60) * R
  rw [ha4]
  exact hfin _ _ _ _ _ _ _ _ _ _ ha2 ha1 ha2 ha3 ha5

end PNP.BonetPitassiRazModExpCore

