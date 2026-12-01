import PNP.ViPHBatchCollapse

/-!
# `V^{i+1}` Derivation of Batch Truth via `Σ^B_{i+1}` Prefix Induction

Second stage of the `V^i = V^{i+1} ⇒ PH`-collapse pipeline. For a `Π^B_{i-1}` kernel `ψ(x, w)`
(packed in a `BatchLayout`), `V^{i+1}` proves the `Σ^B_{i+1}` batch-truth sentence

`∃ Y ≤ K + K·M, ∀ Z ≤ M, ∀ j < K, (Y[j] → ψ(x_j, w_j(Y))) ∧ (¬Y[j] → ¬ψ(x_j, Z))`

by `Σ^B_{i+1}`-induction on the prefix length `m` of the batch (`prefTruth m`), extending the
packed selector/witness table one slot at a time using excluded middle on `∃ Z ≤ M, ψ(x_m, Z)`
and `Σ^B_0`-comprehension.

## Sections
1. Prefix-truth syntax (`kernelBody`, `prefTruth`), ranks, and canonical substitution lemmas.
2. Base case `prefTruth 0` (`vi_prefTruth_zero`).
3. Canonical slot-instance lemmas (`ψAt_substNum_canon`, `posArm_inst_canon`).
4. Propositional `V0Ext` helpers, string-renaming composition, and slot instantiation (`kb_inst_eq`).
5. Sequent helpers, ranks, slot transport (`viPosTransport`), and the all-false extension case
   (`vi_step_caseAll`).
6. The witness-extension case (`vi_step_caseEx`), via `Σ^B_0`-comprehension with bounded slot
   quantifiers and fresh-variable bit facts.
7. The induction step (`vi_prefTruth_step`) and the main result `vi_succ_proves_batchTruth`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge

namespace BatchLayout

/-! ## Section 1: Prefix-Truth Syntax -/

private theorem numHasNumVar_of_gt' (x : Nat) :
    ∀ t : NumTerm, t.maxVar < x → numHasNumVar x t = false
  | .var y, h => by
      dsimp only [NumTerm.maxVar] at h
      simp [numHasNumVar, show y ≠ x by omega]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h | .mul a b, h => by
      dsimp only [NumTerm.maxVar] at h
      simp only [numHasNumVar, Bool.or_eq_false_iff]
      exact ⟨numHasNumVar_of_gt' x a (by omega), numHasNumVar_of_gt' x b (by omega)⟩

private theorem numTerm_substNum_unused_eq' (x : Nat) (s : NumTerm) :
    ∀ t : NumTerm, numHasNumVar x t = false → t.substNum x s = t
  | .var y, h => by
      simp only [numHasNumVar, beq_eq_false_iff_ne] at h
      simp [NumTerm.substNum, h]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h | .mul a b, h => by
      simp only [numHasNumVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.substNum]
      rw [numTerm_substNum_unused_eq' x s a h.1, numTerm_substNum_unused_eq' x s b h.2]

private theorem b0HasFreeNum_of_gt' (x : Nat) :
    ∀ b : SigmaB0Form, b.maxVar < x → b0HasFreeNum x b = false
  | .const _, _ => rfl
  | .eq a b, h | .le a b, h | .lt a b, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      simp only [b0HasFreeNum, Bool.or_eq_false_iff]
      exact ⟨numHasNumVar_of_gt' x a (by omega), numHasNumVar_of_gt' x b (by omega)⟩
  | .mem a _, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      exact numHasNumVar_of_gt' x a h
  | .neg φ, h => b0HasFreeNum_of_gt' x φ h
  | .and φ ψ, h | .or φ ψ, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      simp only [b0HasFreeNum, Bool.or_eq_false_iff]
      exact ⟨b0HasFreeNum_of_gt' x φ (by omega), b0HasFreeNum_of_gt' x ψ (by omega)⟩
  | .bAll y t φ, h | .bEx y t φ, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      simp only [b0HasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq]
      exact ⟨numHasNumVar_of_gt' x t (by omega), Or.inr (b0HasFreeNum_of_gt' x φ (by omega))⟩

private theorem soHasFreeNum_of_gt' (x : Nat) :
    ∀ φ : SOFormula, φ.maxNumVar < x → soHasFreeNum x φ = false
  | .s0 b, h => b0HasFreeNum_of_gt' x b h
  | .neg φ, h => soHasFreeNum_of_gt' x φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      dsimp only [SOFormula.maxNumVar] at h
      simp only [soHasFreeNum, Bool.or_eq_false_iff]
      exact ⟨soHasFreeNum_of_gt' x φ (by omega), soHasFreeNum_of_gt' x ψ (by omega)⟩
  | .bAll y t φ, h | .bEx y t φ, h => by
      dsimp only [SOFormula.maxNumVar] at h
      simp only [soHasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq]
      exact ⟨numHasNumVar_of_gt' x t (by omega), Or.inr (soHasFreeNum_of_gt' x φ (by omega))⟩
  | .exStr _ t φ, h | .allStr _ t φ, h => by
      dsimp only [SOFormula.maxNumVar] at h
      simp only [soHasFreeNum, Bool.or_eq_false_iff]
      exact ⟨numHasNumVar_of_gt' x t (by omega), soHasFreeNum_of_gt' x φ (by omega)⟩

/-- Batch-truth kernel body at slot `j`: `(Y[j] → ψ(x_j, w_j(Y))) ∧ (¬Y[j] → ¬ψ(x_j, Z))`. -/
def kernelBody (B : BatchLayout) : SOFormula :=
  .and (.imp (.s0 (.mem (.var B.jVar) B.YVar)) B.posArm)
    (.imp (.s0 (.neg (.mem (.var B.jVar) B.YVar))) (.neg B.negArmBody))

/-- Prefix batch truth for the first `m` batch slots. -/
def prefTruth (B : BatchLayout) (m : NumTerm) : SOFormula :=
  .exStr B.YVar B.lenY (.allStr B.ZVar B.mLenN (.bAll B.jVar m B.kernelBody))

/-- Full-length prefix truth is exactly the batch-truth sentence. -/
theorem prefTruth_K (B : BatchLayout) : B.prefTruth B.K = B.batchTruth := rfl

private theorem kernelBody_maxNumVar_lt (B : BatchLayout) : B.kernelBody.maxNumVar < B.cVar := by
  obtain ⟨_, hjc, _, _, _, _, _, _, _, _, hposc, hnegc⟩ := B.var_order
  simp only [kernelBody, SOFormula.maxNumVar, SigmaB0Form.maxVar, NumTerm.maxVar]
  omega

private theorem posArm_isPiB (B : BatchLayout) {k : Nat} (hψ : IsPiB k B.ψ = true) :
    IsPiB k B.posArm = true := by
  simp [posArm, posAt, ψAt, hψ]

private theorem negArmBody_isPiB (B : BatchLayout) {k : Nat} (hψ : IsPiB k B.ψ = true) :
    IsPiB k B.negArmBody = true := by
  simp [negArmBody, negAt, ψAt, hψ]

/-- `B.prefTruth m` lies in `Σ^B_{i+1}` whenever `1 ≤ i` and `IsPiB (i - 1) B.ψ = true`. -/
theorem prefTruth_isSigmaB (B : BatchLayout) {i : Nat} (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) (m : NumTerm) :
    IsSigmaB (i + 1) (B.prefTruth m) = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp only [Nat.succ_sub_one] at hψ
  have hpos := isPiB_mono (Nat.le_succ k) _ (B.posArm_isPiB hψ)
  have hneg := isPiB_to_isSigmaB_succ (B.negArmBody_isPiB hψ)
  simp only [prefTruth, kernelBody, isSigmaB_succ_exStr, isSigmaB_succ_allStr, isPiB_succ_allStr,
    isPiB_succ_bAll, isPiB_succ_and, isPiB_succ_imp, isSigmaB_s0, isPiB_neg, hpos, hneg,
    Bool.true_and, Bool.and_self]

private theorem prefTruth_rank (B : BatchLayout) {i : Nat} (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) (m : NumTerm) :
    IsSigmaOrPiB (max 1 (i + 1)) (B.prefTruth m) = true := by
  rw [Nat.max_eq_right (by omega : 1 ≤ i + 1)]
  simp only [IsSigmaOrPiB, B.prefTruth_isSigmaB hi hψ m, Bool.true_or]

private theorem soSubstNum_allStr (X x : Nat) (t s : NumTerm) (φ : SOFormula)
    (h : s.hasStrVar X = false) :
    (SOFormula.allStr X t φ).substNum x s = .allStr X (t.substNum x s) (φ.substNum x s) := by
  simp only [SOFormula.substNum, h, Bool.false_eq_true, ↓reduceIte]

private theorem prefTruth_substNum_canon (B : BatchLayout) (s : NumTerm)
    (hsS : ∀ Z, s.hasStrVar Z = false) (eS : Nat → Option Nat) :
    toSOCanonSO (fun _ => none) eS ((B.prefTruth (.var B.cVar)).substNum B.cVar s) =
      toSOCanonSO (fun _ => none) eS (B.prefTruth s) := by
  obtain ⟨hkc, hjc, _, _, _, _, _, _, hnk, _, _, _⟩ := B.var_order
  have hmL : B.mLenN.maxVar < B.cVar := Nat.lt_of_le_of_lt B.mLenN_maxVar_le (by omega)
  have hlenY : B.lenY.substNum B.cVar s = B.lenY :=
    numTerm_substNum_unused_eq' B.cVar s B.lenY (numHasNumVar_of_gt' B.cVar B.lenY (by
      dsimp only [lenY, K, NumTerm.maxVar]; omega))
  have hlenM : B.mLenN.substNum B.cVar s = B.mLenN :=
    numTerm_substNum_unused_eq' B.cVar s B.mLenN (numHasNumVar_of_gt' B.cVar B.mLenN hmL)
  have hbAll := toSOCanonSO_bAll_var_substNum B.jVar B.cVar (Nat.ne_of_lt hjc) s B.kernelBody
    (soHasFreeNum_of_gt' B.cVar _ B.kernelBody_maxNumVar_lt)
  dsimp only [prefTruth]
  rw [soSubstNum_exStr _ _ _ _ _ (hsS _), soSubstNum_allStr _ _ _ _ _ (hsS _), hlenY, hlenM]
  simp only [toSOCanonSO, hbAll]

/-- Proof-theoretic pair relating `(prefTruth (var c)).substNum c s` and `prefTruth s`. -/
def prefTruth_substNum_pair (B : BatchLayout) {i : Nat} (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (s : NumTerm) (hsS : ∀ Z, s.hasStrVar Z = false) :
    ViProof (i + 1) L ((B.prefTruth (.var B.cVar)).substNum B.cVar s :: Γ₀) [B.prefTruth s] ×
    ViProof (i + 1) L (B.prefTruth s :: Γ₀) [(B.prefTruth (.var B.cVar)).substNum B.cVar s] :=
  have hcan := B.prefTruth_substNum_canon s hsS (fun _ => none)
  have h1 : IsSigmaOrPiB (max 1 (i + 1)) ((B.prefTruth (.var B.cVar)).substNum B.cVar s) = true := by
    rw [isSigmaOrPiB_substNum]; exact B.prefTruth_rank hi hψ _
  ⟨viStruct (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
      (fun _ h => h) (viOfSOCanon _ _ h1 hcan),
    viStruct (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
      (fun _ h => h) (viOfSOCanon _ _ (B.prefTruth_rank hi hψ s) hcan.symm)⟩

/-! ## Section 2: Base Case `prefTruth 0` -/

private theorem numTerm_renameStr_unused' (S U : Nat) :
    ∀ t : NumTerm, t.hasStrVar S = false → numTermRenameStr S U t = t
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len Z, h => by
      have hZS : Z ≠ S := by simpa [NumTerm.hasStrVar] using h
      simp [numTermRenameStr, hZS]
  | .add a b, h | .mul a b, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [numTermRenameStr]
      rw [numTerm_renameStr_unused' S U a h.1, numTerm_renameStr_unused' S U b h.2]

private theorem renameStr_allStr_ne (Y Z W : Nat) (t : NumTerm) (φ : SOFormula) (h : W ≠ Y) :
    (SOFormula.allStr W t φ).renameStr Y Z = .allStr W (numTermRenameStr Y Z t) (φ.renameStr Y Z) := by
  simp [SOFormula.renameStr, h]

private theorem renameStr_bAll (Y Z x : Nat) (t : NumTerm) (φ : SOFormula) :
    (SOFormula.bAll x t φ).renameStr Y Z = .bAll x (numTermRenameStr Y Z t) (φ.renameStr Y Z) := by
  simp [SOFormula.renameStr]

private theorem YVar_lt_ZVar (B : BatchLayout) : B.YVar < B.ZVar := by
  dsimp only [ZVar]; omega

private theorem ZVar_lt_UVar (B : BatchLayout) : B.ZVar < B.UVar := by
  dsimp only [UVar]; omega

private theorem ψAt_strFresh (B : BatchLayout) (Z : Nat) (hZ : B.YVar ≤ Z) :
    (B.ψAt (.var B.jVar)).hasStrVar Z = false :=
  SOFormula.hasStrVar_of_gt _ (by dsimp only [YVar] at hZ; omega)

/-- String variables at or above `B.UVar` do not occur in `B.kernelBody`. -/
theorem kernelBody_strFresh (B : BatchLayout) (Z : Nat) (hZ : B.UVar ≤ Z) :
    B.kernelBody.hasStrVar Z = false := by
  have hYZ := B.YVar_lt_ZVar
  have hZU := B.ZVar_lt_UVar
  have hpos := B.posArm_strFresh Z hZ
  have hneg : B.negArmBody.hasStrVar Z = false :=
    soFormula_hasStrVar_renameStr_false 1 B.ZVar Z (by omega) _ (B.ψAt_strFresh Z (by omega))
  have h1 : B.YVar ≠ Z := by omega
  simp [kernelBody, SOFormula.hasStrVar, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hpos, hneg, h1]

private theorem lenY_strFree (B : BatchLayout) (hV : B.Valid) (Z : Nat) :
    B.lenY.hasStrVar Z = false := by
  simp [lenY, K, NumTerm.hasStrVar, B.mLenN_hasStrVar_false hV Z]

private theorem lenY_maxVar_lt (B : BatchLayout) : B.lenY.maxVar < B.cVar := by
  obtain ⟨hkc, _, _, _, _, _, _, _, hnk, _, _, _⟩ := B.var_order
  have := B.mLenN_maxVar_le
  dsimp only [lenY, K, NumTerm.maxVar]; omega

private theorem mLenN_maxVar_lt (B : BatchLayout) : B.mLenN.maxVar < B.cVar := by
  obtain ⟨hkc, _, _, _, _, _, _, _, hnk, _, _, _⟩ := B.var_order
  have := B.mLenN_maxVar_le
  omega

/-- `V^{i+1}` proves the base case `B.prefTruth 0` (vacuous slot range). -/
def vi_prefTruth_zero (B : BatchLayout) (hV : B.Valid) {i : Nat}
    (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 (i + 1)) Γ₀ = true) :
    ViProof (i + 1) L Γ₀ [B.prefTruth .zero] := by
  have hYZ := B.YVar_lt_ZVar
  have hZU := B.ZVar_lt_UVar
  let x := max (max (lenCtxMaxNumVar L) (soListMaxNumVar Γ₀)) B.cVar + 1
  let Y₀ := max (max (lenCtxMaxStrVar L) (soListMaxStrVar Γ₀)) B.UVar + 1
  let Z₀ := Y₀ + 1
  let j₀ := x + 1
  let spec : SigmaB0Form := .bAll x B.lenY (.iff (.mem (.var x) Y₀) (.const false))
  let L₁ := (Y₀, B.lenY) :: L
  let Γ₁ := SOFormula.s0 spec :: Γ₀
  have hxY : B.lenY.maxVar < x := by have := B.lenY_maxVar_lt; dsimp only [x]; omega
  have hY₀L : ∀ p ∈ L, p.1 ≠ Y₀ ∧ p.2.hasStrVar Y₀ = false :=
    lenCtx_fresh_of_gt (by dsimp only [Y₀]; omega)
  have hY₀Γ₀ : ∀ γ ∈ Γ₀, γ.hasFreeStrVar Y₀ = false :=
    soList_fresh_of_gt (by dsimp only [Y₀]; omega)
  have hkbY : B.kernelBody.hasStrVar Y₀ = false := B.kernelBody_strFresh Y₀ (by dsimp only [Y₀]; omega)
  have hkbZ : B.kernelBody.hasStrVar Z₀ = false :=
    B.kernelBody_strFresh Z₀ (by dsimp only [Z₀, Y₀]; omega)
  have hMY : ∀ W, B.mLenN.hasStrVar W = false := B.mLenN_hasStrVar_false hV
  have hbodyY : (SOFormula.allStr B.ZVar B.mLenN (.bAll B.jVar .zero B.kernelBody)).hasStrVar Y₀ =
      false := by
    have h1 : B.ZVar ≠ Y₀ := by dsimp only [Y₀]; omega
    simp [SOFormula.hasStrVar, hMY, hkbY, h1, NumTerm.hasStrVar]
  have hPT0 : (B.prefTruth .zero).hasFreeStrVar Y₀ = false := by
    refine SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ ?_
    have h1 : B.YVar ≠ Y₀ := by dsimp only [Y₀]; omega
    have h2 : B.ZVar ≠ Y₀ := by dsimp only [Y₀]; omega
    simp [prefTruth, SOFormula.hasStrVar, B.lenY_strFree hV Y₀, hMY, hkbY, h1, h2,
      NumTerm.hasStrVar]
  have hComp : ViProof (i + 1) L Γ₀ [.exStr Y₀ B.lenY (.s0 spec)] :=
    ViProof.comp Y₀ B.lenY (.const false) x hxY (B.lenY_strFree hV Y₀) rfl
  refine viCut1 _ (rank_exStr_s0 Y₀ B.lenY spec) hComp ?_
  refine .exStrL Y₀ Y₀ B.lenY (.s0 spec) hY₀L (B.lenY_strFree hV Y₀) hY₀Γ₀
    (fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; exact hPT0) (Or.inl rfl) ?_
  rw [soFormula_renameStr_self Y₀ (.s0 spec)]
  refine .exStrRename B.YVar Y₀ B.lenY _ List.mem_cons_self
    (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false _ hbodyY)) ?_
  have hZY : B.ZVar ≠ B.YVar := by omega
  rw [renameStr_allStr_ne _ _ _ _ _ hZY, numTerm_renameStr_unused' _ _ _ (hMY _), renameStr_bAll]
  have hZ₀L1 : ∀ p ∈ L₁, p.1 ≠ Z₀ ∧ p.2.hasStrVar Z₀ = false :=
    lenCtx_fresh_of_all_str_false hY₀L (by dsimp only [Z₀]; omega) (B.lenY_strFree hV)
      (lenCtx_fresh_of_gt (by dsimp only [Z₀, Y₀]; omega))
  have hZ₀Γ₁ : ∀ γ ∈ Γ₁, γ.hasFreeStrVar Z₀ = false := by
    intro γ hγ
    rcases List.mem_cons.mp hγ with rfl | hγ
    · have hne : Y₀ ≠ Z₀ := by dsimp only [Z₀]; omega
      simp [spec, SOFormula.hasFreeStrVar, SigmaB0Form.hasStrVar, SigmaB0Form.iff,
        SigmaB0Form.imp, B.lenY_strFree hV Z₀, hne, NumTerm.hasStrVar]
    · exact soList_fresh_of_gt (by dsimp only [Z₀, Y₀]; omega) γ hγ
  have hkb'Z : (B.kernelBody.renameStr B.YVar Y₀).hasStrVar Z₀ = false :=
    soFormula_hasStrVar_renameStr_false _ _ _ (by dsimp only [Z₀]; omega) _ hkbZ
  refine .allStrR B.ZVar Z₀ B.mLenN _ hZ₀L1 (hMY _) hZ₀Γ₁ (fun _ h => by cases h)
    (Or.inr (by simp [SOFormula.hasStrVar, hkb'Z, NumTerm.hasStrVar, numTermRenameStr])) ?_
  rw [renameStr_bAll]
  have hΓ₁Rank : AllSigmaOrPiB (max 1 (i + 1)) Γ₁ = true := allSigmaOrPiB_cons (rank_s0 _) hΓ₀
  have hkbMax : ((B.kernelBody.renameStr B.YVar Y₀).renameStr B.ZVar Z₀).maxNumVar < j₀ := by
    rw [soFormula_maxNumVar_renameStr', soFormula_maxNumVar_renameStr']
    have := B.kernelBody_maxNumVar_lt; dsimp only [j₀, x]; omega
  refine .bAllR B.jVar j₀ _ _ hΓ₁Rank rfl
    ⟨fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · have := B.mLenN_maxVar_lt; dsimp only [j₀, x]; omega
      rcases List.mem_cons.mp hp with rfl | hp
      · have := B.lenY_maxVar_lt; dsimp only [j₀, x]; omega
      · exact Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp) (by dsimp only [j₀, x]; omega),
     by simp only [numTermRenameStr, NumTerm.maxVar]; omega,
     hkbMax,
     fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | hγ
      · simp only [spec, SOFormula.maxNumVar, SigmaB0Form.maxVar, SigmaB0Form.iff,
          SigmaB0Form.imp, NumTerm.maxVar]
        have := B.lenY_maxVar_lt; dsimp only [j₀, x]; omega
      · exact Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ) (by dsimp only [j₀, x]; omega),
     fun _ h => by cases h⟩ ?_
  exact viArithBotList [.lt (.var j₀) (numTermRenameStr B.ZVar Z₀ (numTermRenameStr B.YVar Y₀ .zero))]
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
    (fun ρ L' h => by
      have hu := h _ List.mem_cons_self
      simp [satArithAtom, numTermRenameStr, NumTerm.evalLen] at hu)
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)

/-! ## Section 3: Canonical Slot-Instance Lemmas -/

private theorem b0NoBinders_substNum_eq_raw' (x : Nat) (s : NumTerm) (φ : SigmaB0Form)
    (hnb : B0NoBinders φ) : φ.substNum x s = φ.substNumRaw x s := by
  dsimp only [SigmaB0Form.substNum]
  rw [b0NoBinders_freshen_eq φ hnb]

private theorem jVar_ne_zero (B : BatchLayout) : B.jVar ≠ 0 := by dsimp only [jVar]; omega

private theorem nVar_lt_jVar (B : BatchLayout) : B.nVar < B.jVar := by dsimp only [jVar]; omega

private theorem BVar_lt_YVar (B : BatchLayout) : B.BVar < B.YVar := by dsimp only [YVar]; omega

private theorem one_lt_BVar (B : BatchLayout) : 1 < B.BVar := by dsimp only [BVar]; omega

/-- Instantiating the slot index `a` of `ψAt (.var a)` by `.var z` yields `ψAt (.var z)`
(canonically), for slot indices above `nVar`. -/
theorem ψAt_substNum_canon (B : BatchLayout) (a z : Nat) (ha0 : a ≠ 0)
    (hz0 : z ≠ 0) (han : B.nVar < a) :
    toSOCanonSO (fun _ => none) (fun _ => none) ((B.ψAt (.var a)).substNum a (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (B.ψAt (.var z)) := by
  have h1 := toSOCanonSO_substStr_substNum_var a z 0 ha0 hz0 (B.xDef (.var a)) rfl
    (by simp [xDef, B0NoBinders]) B.ψ
  dsimp only at h1
  have hF' : (⟨(B.xDef (.var a)).lenTerm.substNum a (.var z), 0,
      (B.xDef (.var a)).bitForm.substNumRaw a (.var z)⟩ : SigmaB0StrDef) = B.xDef (.var z) := by
    simp [xDef, N, NumTerm.substNum, SigmaB0Form.substNumRaw, Nat.ne_of_lt han, Ne.symm ha0]
  rw [hF'] at h1
  have h2 : toSOCanonSO (fun _ => none) (fun _ => none) (B.ψ.substNum a (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) B.ψ :=
    toSOCanonSO_substNum_unused _ a _ _ _ (soHasFreeNum_of_gt' a B.ψ (by dsimp only [nVar] at han; omega))
  dsimp only [ψAt]
  rw [h1]
  exact toSOCanonSO_substStr_congr 0 _ _ _ h2

private theorem wDef_renameStr (B : BatchLayout) (hV : B.Valid) (Yk a : Nat) :
    strDefRenameStr B.YVar Yk (B.wDef B.YVar (.var a)) = B.wDef Yk (.var a) := by
  have hM := numTerm_renameStr_unused' B.YVar Yk B.mLenN (B.mLenN_hasStrVar_false hV _)
  simp [strDefRenameStr, wDef, sigmaB0RenameStr, numTermRenameStr, hM, K]

/-- Instantiating the slot index of the renamed positive arm `posArm[YVar ↦ Yk]` at `.var z`
yields `posAt Yk (.var z)` (canonically). -/
theorem posArm_inst_canon (B : BatchLayout) (hV : B.Valid) (Yk z : Nat) (hYk : B.UVar ≤ Yk)
    (hz0 : z ≠ 0) :
    toSOCanonSO (fun _ => none) (fun _ => none) ((B.posArm.renameStr B.YVar Yk).substNum B.jVar (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (B.posAt Yk (.var z)) := by
  have hBY := B.BVar_lt_YVar
  have h1B := B.one_lt_BVar
  have hYZ := B.YVar_lt_ZVar
  have hZU := B.ZVar_lt_UVar
  have hψY : (B.ψAt (.var B.jVar)).maxStrVar < B.YVar := by dsimp only [YVar]; omega
  have hren := toSOCanonSO_substStr_renameStr_eq 1 B.YVar Yk (by omega) (B.wDef B.YVar (.var B.jVar))
    (by simp [wDef, B0NoBinders]) (B.mLenN_hasStrVar_false hV _) (B.ψAt (.var B.jVar))
    (SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (SOFormula.hasStrVar_of_gt _ hψY))
    (by simp [strDefMaxStrVar, wDef, sigmaB0MaxStrVar])
    (SOFormula.hasBoundStrVar_false_of_hasStrVar_false _ (B.posArm_strFresh Yk hYk))
  rw [B.wDef_renameStr hV Yk B.jVar] at hren
  have h2 := toSOCanonSO_substNum_var_congr B.jVar z _ _ hren
  have h3 := toSOCanonSO_substStr_substNum_var B.jVar z 1 B.jVar_ne_zero hz0 (B.wDef Yk (.var B.jVar))
    rfl (by simp [wDef, B0NoBinders]) (B.ψAt (.var B.jVar))
  dsimp only at h3
  have hMj : B.mLenN.substNum B.jVar (.var z) = B.mLenN :=
    numTerm_substNum_unused_eq' _ _ _ (numHasNumVar_of_gt' _ _ (Nat.lt_of_le_of_lt B.mLenN_maxVar_le
      B.nVar_lt_jVar))
  have hkj : B.kVar ≠ B.jVar := by dsimp only [kVar, jVar]; omega
  have hF' : (⟨(B.wDef Yk (.var B.jVar)).lenTerm.substNum B.jVar (.var z), 0,
      (B.wDef Yk (.var B.jVar)).bitForm.substNumRaw B.jVar (.var z)⟩ : SigmaB0StrDef) =
      B.wDef Yk (.var z) := by
    simp [wDef, K, NumTerm.substNum, SigmaB0Form.substNumRaw, hMj, hkj, Ne.symm B.jVar_ne_zero]
  rw [hF'] at h3
  have h4 := toSOCanonSO_substStr_congr 1 (B.wDef Yk (.var z)) _ _
    (B.ψAt_substNum_canon B.jVar z B.jVar_ne_zero hz0 B.nVar_lt_jVar)
  dsimp only [posArm, posAt] at h2 h3 h4 ⊢
  rw [h2, h3, h4]

/-! ## Section 4: `V0Ext` Propositional Helpers and Syntactic Slot Lemmas -/

private def e0Ax {Γ : List SigmaB0Form} (φ : SigmaB0Form) (h : φ ∈ Γ) : V0ExtProof Γ [φ] :=
  .struct (fun _ hx => by rw [List.mem_singleton.mp hx]; exact h) (fun _ hx => hx) (.ax φ)

private def e0Cut {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) (h1 : V0ExtProof Γ [φ])
    (h2 : V0ExtProof (φ :: Γ) Δ) : V0ExtProof Γ Δ :=
  .cut φ (.struct (fun _ h => h)
    (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self) h1) h2

private def e0Contra {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) (h1 : φ ∈ Γ)
    (h2 : SigmaB0Form.neg φ ∈ Γ) : V0ExtProof Γ Δ :=
  .struct (Γ := [.neg φ, φ]) (Δ := [])
    (fun _ hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h2
      · exact h1)
    (fun _ hx => by cases hx) (.negL φ (.ax φ))

private def e0OrR {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) (h : V0ExtProof Γ (φ :: ψ :: Δ)) :
    V0ExtProof Γ (.or φ ψ :: Δ) :=
  .struct (fun _ hx => hx) (fun _ hx => by simp only [List.mem_cons] at hx ⊢; tauto)
    (.orR₂ φ ψ (Δ := .or φ ψ :: Δ)
      (.struct (fun _ hx => hx) (fun _ hx => by simp only [List.mem_cons] at hx ⊢; tauto)
        (.orR₁ φ ψ h)))

private def e0ImpR {Γ Δ : List SigmaB0Form} (a b : SigmaB0Form) (h : V0ExtProof (a :: Γ) (b :: Δ)) :
    V0ExtProof Γ (a.imp b :: Δ) :=
  e0OrR (.neg a) b (.negR a h)

private def e0IffR {Γ Δ : List SigmaB0Form} (a b : SigmaB0Form) (h1 : V0ExtProof (a :: Γ) (b :: Δ))
    (h2 : V0ExtProof (b :: Γ) (a :: Δ)) : V0ExtProof Γ (a.iff b :: Δ) :=
  .andR _ _ (e0ImpR a b h1) (e0ImpR b a h2)

private def e0IffMP (a b : SigmaB0Form) : V0ExtProof [a.iff b, a] [b] :=
  .andL₁ (a.imp b) (b.imp a) (.orL (.neg a) b
    (.negL a (.struct (Γ := [a]) (Δ := [a]) (fun _ h => h)
      (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self) (.ax a)))
    (.struct (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self) (fun _ h => h)
      (.ax b)))

private def e0IffMPR (a b : SigmaB0Form) : V0ExtProof [a.iff b, b] [a] :=
  .andL₂ (a.imp b) (b.imp a) (.orL (.neg b) a
    (.negL b (.struct (Γ := [b]) (Δ := [b]) (fun _ h => h)
      (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self) (.ax b)))
    (.struct (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self) (fun _ h => h)
      (.ax a)))

private def e0Lift {Γ Γ' Δ : List SigmaB0Form} (hL : ∀ φ ∈ Γ, φ ∈ Γ') (h : V0ExtProof Γ Δ) :
    V0ExtProof Γ' Δ :=
  .struct hL (fun _ hx => hx) h

private def e0ArithBot {Γ Δ : List SigmaB0Form} (Γa : List SigmaB0Form)
    (hΓa : ∀ b ∈ Γa, b.isArithAtom = true)
    (hvalid : ∀ ρ L, (∀ b ∈ Γa, satArithAtom ρ L b = true) → False)
    (hm : ∀ b ∈ Γa, b ∈ Γ) : V0ExtProof Γ Δ :=
  .struct hm (fun _ hx => by cases hx)
    (.basicArith (Γ := Γa) (Δ := []) (fun b hb => hΓa b (by simpa using hb))
      (fun ρ L h => (hvalid ρ L h).elim))

private def e0Arith {Γ Δ : List SigmaB0Form} (Γa : List SigmaB0Form) (δ : SigmaB0Form)
    (hΓa : ∀ b ∈ Γa, b.isArithAtom = true) (hδ : δ.isArithAtom = true)
    (hvalid : ∀ ρ L, (∀ b ∈ Γa, satArithAtom ρ L b = true) → satArithAtom ρ L δ = true)
    (hm : ∀ b ∈ Γa, b ∈ Γ) (hmδ : δ ∈ Δ) : V0ExtProof Γ Δ :=
  .struct hm (fun _ hx => by rw [List.mem_singleton.mp hx]; exact hmδ)
    (.basicArith (Γ := Γa) (Δ := [δ])
      (fun b hb => by
        rcases List.mem_append.mp hb with hb | hb
        · exact hΓa b hb
        · rw [List.mem_singleton.mp hb]; exact hδ)
      (fun ρ L h => ⟨δ, List.mem_singleton_self _, hvalid ρ L h⟩))

/-- Comprehension-spec bit for the all-false extension case: from `a₂ ↔ (a₁ ∧ ¬e)` and `¬e`,
derive `a₁ ↔ a₂`. -/
private def v0SpecA_bit (a1 a2 e : SigmaB0Form) :
    V0ExtProof [a2.iff (.and a1 (.neg e)), .neg e] [a1.iff a2] :=
  e0IffR a1 a2
    (e0Cut (.and a1 (.neg e))
      (.andR a1 (.neg e) (e0Ax a1 (by simp)) (e0Ax (.neg e) (by simp)))
      (e0Lift (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
        (e0IffMPR a2 (.and a1 (.neg e)))))
    (e0Cut (.and a1 (.neg e))
      (e0Lift (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
        (e0IffMP a2 (.and a1 (.neg e))))
      (.andL₁ a1 (.neg e) (e0Ax a1 (by simp))))

/-- Comprehension-spec bit at the excluded index: from `a₂ ↔ (a₁ ∧ ¬e)` and `e`, derive `¬a₂`. -/
private def v0SpecA_selc (a1 a2 e : SigmaB0Form) :
    V0ExtProof [a2.iff (.and a1 (.neg e)), e] [.neg a2] :=
  .negR a2 (e0Cut (.and a1 (.neg e))
    (e0Lift (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
      (e0IffMP a2 (.and a1 (.neg e))))
    (.andL₂ a1 (.neg e) (e0Contra e (by simp) (by simp))))

/-- Comprehension-spec bit for the witness extension case outside the new slot. -/
private def v0SpecE_bit (a1 a2 e IZ I : SigmaB0Form) :
    V0ExtProof [a2.iff (.or e (.or IZ (.and (.neg I) a1))), .neg e, .neg IZ, .neg I] [a1.iff a2] :=
  e0IffR a1 a2
    (e0Cut (.or e (.or IZ (.and (.neg I) a1)))
      (.orR₂ e _ (.orR₂ IZ _ (.andR (.neg I) a1 (e0Ax _ (by simp)) (e0Ax _ (by simp)))))
      (e0Lift (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
        (e0IffMPR a2 _)))
    (e0Cut (.or e (.or IZ (.and (.neg I) a1)))
      (e0Lift (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
        (e0IffMP a2 _))
      (.orL e _ (e0Contra e (by simp) (by simp))
        (.orL IZ _ (e0Contra IZ (by simp) (by simp)) (.andL₂ (.neg I) a1 (e0Ax a1 (by simp))))))

/-- Comprehension-spec bit for the witness extension case at the new selector index. -/
private def v0SpecE_selc (a1 a2 e IZ I : SigmaB0Form) :
    V0ExtProof [a2.iff (.or e (.or IZ (.and (.neg I) a1))), e] [a2] :=
  e0Cut (.or e (.or IZ (.and (.neg I) a1))) (.orR₁ e _ (e0Ax e (by simp)))
    (e0Lift (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
      (e0IffMPR a2 _))

/-- Comprehension-spec bit for the witness extension case inside the new slot. -/
private def v0SpecE_wit (a1 a2 e IZ I m : SigmaB0Form) (Γx : List SigmaB0Form)
    (hZ1 : V0ExtProof (IZ :: Γx) [m]) (hZ2 : V0ExtProof (m :: Γx) [IZ]) :
    V0ExtProof (a2.iff (.or e (.or IZ (.and (.neg I) a1))) :: .neg e :: I :: Γx) [m.iff a2] :=
  e0IffR m a2
    (e0Cut IZ (e0Lift (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto) hZ2)
      (e0Cut (.or e (.or IZ (.and (.neg I) a1))) (.orR₂ e _ (.orR₁ IZ _ (e0Ax IZ (by simp))))
        (e0Lift (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
          (e0IffMPR a2 _))))
    (e0Cut (.or e (.or IZ (.and (.neg I) a1)))
      (e0Lift (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
        (e0IffMP a2 _))
      (.orL e _ (e0Contra e (by simp) (by simp))
        (.orL IZ _ (e0Lift (fun _ h => by simp only [List.mem_cons] at h ⊢; tauto) hZ1)
          (.andL₁ (.neg I) a1 (e0Contra I (by simp) (by simp))))))

private theorem numTermRenameStr_trans (Y Z W : Nat) :
    ∀ t : NumTerm, t.hasStrVar Z = false →
      numTermRenameStr Z W (numTermRenameStr Y Z t) = numTermRenameStr Y W t
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len X, h => by
      have hXZ : X ≠ Z := by simpa [NumTerm.hasStrVar] using h
      by_cases hXY : X = Y <;> simp [numTermRenameStr, hXY, hXZ]
  | .add a b, h | .mul a b, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [numTermRenameStr, numTermRenameStr_trans Y Z W a h.1,
        numTermRenameStr_trans Y Z W b h.2]

private theorem sigmaB0RenameStr_trans (Y Z W : Nat) :
    ∀ φ : SigmaB0Form, φ.hasStrVar Z = false →
      sigmaB0RenameStr Z W (sigmaB0RenameStr Y Z φ) = sigmaB0RenameStr Y W φ
  | .const _, _ => rfl
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [sigmaB0RenameStr, numTermRenameStr_trans Y Z W a h.1,
        numTermRenameStr_trans Y Z W b h.2]
  | .mem t X, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      by_cases hXY : X = Y <;>
        simp [sigmaB0RenameStr, numTermRenameStr_trans Y Z W t h.1, hXY, h.2]
  | .neg φ, h => congrArg SigmaB0Form.neg (sigmaB0RenameStr_trans Y Z W φ h)
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [sigmaB0RenameStr, sigmaB0RenameStr_trans Y Z W φ h.1,
        sigmaB0RenameStr_trans Y Z W ψ h.2]
  | .bAll x b φ, h | .bEx x b φ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [sigmaB0RenameStr, numTermRenameStr_trans Y Z W b h.1,
        sigmaB0RenameStr_trans Y Z W φ h.2]

/-- Composition of string renamings `Y ↦ Z ↦ W` collapses to `Y ↦ W` when `Z` is absent. -/
theorem soFormula_renameStr_trans (Y Z W : Nat) :
    ∀ φ : SOFormula, φ.hasStrVar Z = false → (φ.renameStr Y Z).renameStr Z W = φ.renameStr Y W
  | .s0 b, h => congrArg SOFormula.s0 (sigmaB0RenameStr_trans Y Z W b h)
  | .neg φ, h => congrArg SOFormula.neg (soFormula_renameStr_trans Y Z W φ h)
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [SOFormula.renameStr, soFormula_renameStr_trans Y Z W φ h.1,
        soFormula_renameStr_trans Y Z W ψ h.2]
  | .bAll x b φ, h | .bEx x b φ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [SOFormula.renameStr, numTermRenameStr_trans Y Z W b h.1,
        soFormula_renameStr_trans Y Z W φ h.2]
  | .exStr X t φ, h | .allStr X t φ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      obtain ⟨hXZ, ht, hφ⟩ := h
      by_cases hXY : X = Y
      · simp [SOFormula.renameStr, hXY, numTermRenameStr_trans Y Z W t ht,
          soFormula_renameStr_unused Z W φ hφ, show Y ≠ Z from hXY ▸ hXZ]
      · simp [SOFormula.renameStr, hXY, hXZ, numTermRenameStr_trans Y Z W t ht,
          soFormula_renameStr_trans Y Z W φ hφ]

private theorem numHasNumVar_substStrLen (x : Nat) (Y : Nat) (lenT : NumTerm)
    (hl : numHasNumVar x lenT = false) :
    ∀ t : NumTerm, numHasNumVar x t = false → numHasNumVar x (t.substStrLen Y lenT) = false
  | .var _, h => h
  | .zero, _ | .one, _ => rfl
  | .len Z, _ => by
      by_cases hZ : Z = Y <;> simp [NumTerm.substStrLen, hZ, hl, numHasNumVar]
  | .add a b, h | .mul a b, h => by
      simp only [numHasNumVar, Bool.or_eq_false_iff] at h
      simp only [NumTerm.substStrLen, numHasNumVar, Bool.or_eq_false_iff]
      exact ⟨numHasNumVar_substStrLen x Y lenT hl a h.1, numHasNumVar_substStrLen x Y lenT hl b h.2⟩

private theorem mLenN_substNum_zero (B : BatchLayout) (hV : B.Valid) (s : NumTerm) :
    B.mLenN.substNum 0 s = B.mLenN := by
  refine numTerm_substNum_unused_eq' 0 s _ ?_
  refine numHasNumVar_substStrLen 0 0 B.N ?_ _ (hV.mLen0_closed_num 0)
  have h : B.nVar ≠ 0 := by dsimp only [nVar]; omega
  simp [N, numHasNumVar, h]

/-- Bit position `K + (idx · M + v)` of witness slot `idx` inside the packed table. -/
def slotPos (B : BatchLayout) (idx v : NumTerm) : NumTerm := .add B.K (.add (.mul idx B.mLenN) v)

private theorem kVar_ne_zero (B : BatchLayout) : B.kVar ≠ 0 := by dsimp only [kVar]; omega

private theorem wDef_bit_substNum (B : BatchLayout) (hV : B.Valid) (Y z : Nat) (hz : z ≠ 0)
    (s : NumTerm) :
    (B.wDef Y (.var z)).bitForm.substNum (B.wDef Y (.var z)).bitVar s =
      .mem (B.slotPos (.var z) s) Y := by
  dsimp only [wDef]
  rw [b0NoBinders_substNum_eq_raw' _ _ _ (by simp [B0NoBinders])]
  simp [SigmaB0Form.substNumRaw, NumTerm.substNum, slotPos, K, B.kVar_ne_zero, hz,
    B.mLenN_substNum_zero hV]

/-- Slot instantiation of the renamed batch-truth kernel body. -/
theorem kb_inst_eq (B : BatchLayout) (Y Z z : Nat) (hY : Y ≠ B.ZVar) :
    ((B.kernelBody.renameStr B.YVar Y).renameStr B.ZVar Z).substNum B.jVar (.var z) =
      .and (.imp (.s0 (.mem (.var z) Y)) ((B.posArm.renameStr B.YVar Y).substNum B.jVar (.var z)))
        (.imp (.s0 (.neg (.mem (.var z) Y)))
          (.neg ((B.negArmBody.renameStr B.ZVar Z).substNum B.jVar (.var z)))) := by
  have hYZ := B.YVar_lt_ZVar
  have hP : (B.posArm.renameStr B.YVar Y).hasStrVar B.ZVar = false :=
    soFormula_hasStrVar_renameStr_false _ _ _ (Ne.symm hY) _
      (SOFormula.hasStrVar_of_gt _ (by dsimp only [ZVar]; omega))
  have hN : B.negArmBody.hasStrVar B.YVar = false :=
    soFormula_hasStrVar_renameStr_false _ _ _ (by omega) _ (B.ψAt_strFresh _ (Nat.le_refl _))
  have hm : (SigmaB0Form.mem (.var B.jVar) Y).substNum B.jVar (.var z) = .mem (.var z) Y := by
    rw [b0NoBinders_substNum_eq_raw' _ _ _ (by simp [B0NoBinders])]
    simp [SigmaB0Form.substNumRaw, NumTerm.substNum]
  have hn : (SigmaB0Form.neg (.mem (.var B.jVar) Y)).substNum B.jVar (.var z) =
      .neg (.mem (.var z) Y) := by
    rw [b0NoBinders_substNum_eq_raw' _ _ _ (by simp [B0NoBinders])]
    simp [SigmaB0Form.substNumRaw, NumTerm.substNum]
  simp only [kernelBody, SOFormula.renameStr, sigmaB0RenameStr, numTermRenameStr, ↓reduceIte,
    soFormula_renameStr_unused _ _ _ hN, soFormula_renameStr_unused _ _ _ hP, hY,
    SOFormula.substNum, hm, hn]

/-! ## Section 5: Sequent Helpers, Ranks, and Slot Transport -/

private def viFront {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula} (φ : SOFormula)
    (hφ : φ ∈ Γ) (h : ViProof i L (φ :: Γ) Δ) : ViProof i L Γ Δ :=
  viStructL (fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | hγ
    · exact hφ
    · exact hγ) h

private def viAxMem {i : Nat} {L : List (Nat × NumTerm)} {Γ : List SOFormula} (φ : SOFormula)
    (hφ : φ ∈ Γ) : ViProof i L Γ [φ] :=
  viStruct (fun _ h => by rw [List.mem_singleton.mp h]; exact hφ) (fun _ h => h) (.ax φ)

private def viChain {i : Nat} {L : List (Nat × NumTerm)} {Γ : List SOFormula} (a b c : SOFormula)
    (hb : IsSigmaOrPiB (max 1 i) b = true) (h1 : ViProof i L (a :: Γ) [b])
    (h2 : ViProof i L (b :: Γ) [c]) : ViProof i L (a :: Γ) [c] :=
  viCut1 b hb h1 (viStructL (fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | hγ
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hγ)) h2)

private def viCanonHead {i : Nat} {L : List (Nat × NumTerm)} {Γ : List SOFormula} (a b : SOFormula)
    (ha : IsSigmaOrPiB (max 1 i) a = true)
    (hcan : toSOCanonSO (fun _ => none) (fun _ => none) a =
      toSOCanonSO (fun _ => none) (fun _ => none) b) :
    ViProof i L (a :: Γ) [b] :=
  viStruct (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self) (fun _ h => h)
    (viOfSOCanon a b ha hcan)

private def viS0Inst {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula} (x : Nat)
    (b s : NumTerm) (φ : SigmaB0Form) (hnb : B0NoBinders φ)
    (hmem : SOFormula.s0 (.bAll x b φ) ∈ Γ) (hlt : ViProof i L Γ [.s0 (.lt s b)])
    (h : ViProof i L (.s0 (φ.substNumRaw x s) :: Γ) Δ) : ViProof i L Γ Δ :=
  viCut1 (.s0 (φ.substNumRaw x s)) (rank_s0 _)
    (viFront _ hmem (viS0BAllElim x b s φ hnb hlt (viAxMem _ List.mem_cons_self))) h

private theorem pi_prev_facts {i : Nat} (hi : 1 ≤ i) {φ : SOFormula} (h : IsPiB (i - 1) φ = true) :
    IsPiB i φ = true ∧ IsSigmaB i φ = true := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  exact ⟨isPiB_mono (Nat.le_succ k) _ h, isPiB_to_isSigmaB_succ h⟩

private theorem rank_of_isPiB {i k : Nat} (hk : k ≤ i + 1) {φ : SOFormula} (h : IsPiB k φ = true) :
    IsSigmaOrPiB (max 1 (i + 1)) φ = true := by
  rw [Nat.max_eq_right (by omega)]
  simp [IsSigmaOrPiB, isPiB_mono hk φ h]

private theorem rank_of_isSigmaB {i k : Nat} (hk : k ≤ i + 1) {φ : SOFormula}
    (h : IsSigmaB k φ = true) : IsSigmaOrPiB (max 1 (i + 1)) φ = true := by
  rw [Nat.max_eq_right (by omega)]
  simp [IsSigmaOrPiB, isSigmaB_mono hk φ h]

private theorem rank_iff_prev {i : Nat} (hi : 1 ≤ i) {a b : SOFormula} (ha : IsPiB (i - 1) a = true)
    (hb : IsPiB (i - 1) b = true) : IsSigmaOrPiB (max 1 (i + 1)) (a.iff b) = true := by
  have ha' := pi_prev_facts hi ha
  have hb' := pi_prev_facts hi hb
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  refine rank_of_isPiB (k := k + 1) (by omega) ?_
  simp only [SOFormula.iff, isPiB_succ_and, isPiB_succ_imp, ha'.1, ha'.2, hb'.1, hb'.2,
    Bool.and_self]

/-- The batch-truth kernel body lies in `Π^B_i`. -/
theorem kb_isPiB (B : BatchLayout) {i : Nat} (hi : 1 ≤ i) (hψ : IsPiB (i - 1) B.ψ = true) :
    IsPiB i B.kernelBody = true := by
  have hpos := pi_prev_facts hi (B.posArm_isPiB hψ)
  have hneg := pi_prev_facts hi (B.negArmBody_isPiB hψ)
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [kernelBody, isPiB_succ_and, isPiB_succ_imp, isSigmaB_s0, isPiB_neg, hpos.1, hneg.2,
    Bool.true_and, Bool.and_self]

private theorem slot_lt_aux (a k m s : Nat) (ha : a < k) (hs : s < m) : a * m + s < k * m := by
  have h : (a + 1) * m ≤ k * m := Nat.mul_le_mul_right m ha
  rw [Nat.succ_mul] at h
  omega

/-- Negative-arm instance `negArmBody[j := c]`. -/
def nuC (B : BatchLayout) (c : Nat) : SOFormula := B.negArmBody.substNum B.jVar (.var c)

/-- Positive slot instance `posArm[Y_B ↦ Y][j := z]`. -/
def PI (B : BatchLayout) (Y z : Nat) : SOFormula :=
  (B.posArm.renameStr B.YVar Y).substNum B.jVar (.var z)

/-- Negative slot instance `negArmBody[Z_B ↦ Z][j := z]`. -/
def NI (B : BatchLayout) (Z z : Nat) : SOFormula :=
  (B.negArmBody.renameStr B.ZVar Z).substNum B.jVar (.var z)

/-- Induction-hypothesis body after opening the outer table quantifier at `Y`. -/
def hypH (B : BatchLayout) (Y c : Nat) : SOFormula :=
  .allStr B.ZVar B.mLenN (.bAll B.jVar (.var c) (B.kernelBody.renameStr B.YVar Y))

/-- Slot instantiation of the renamed batch-truth kernel body (via `PI`/`NI`). -/
theorem kb_inst_eq' (B : BatchLayout) (Y Z z : Nat) (hY : Y ≠ B.ZVar) :
    ((B.kernelBody.renameStr B.YVar Y).renameStr B.ZVar Z).substNum B.jVar (.var z) =
      .and (.imp (.s0 (.mem (.var z) Y)) (B.PI Y z))
        (.imp (.s0 (.neg (.mem (.var z) Y))) (.neg (B.NI Z z))) :=
  B.kb_inst_eq Y Z z hY

private theorem PI_isPiB (B : BatchLayout) {i : Nat} (hψ : IsPiB (i - 1) B.ψ = true) (Y z : Nat) :
    IsPiB (i - 1) (B.PI Y z) = true := by
  simp [PI, B.posArm_isPiB hψ]

private theorem NI_isPiB (B : BatchLayout) {i : Nat} (hψ : IsPiB (i - 1) B.ψ = true) (Z z : Nat) :
    IsPiB (i - 1) (B.NI Z z) = true := by
  simp [NI, B.negArmBody_isPiB hψ]

private theorem posAt_isPiB (B : BatchLayout) {i : Nat} (hψ : IsPiB (i - 1) B.ψ = true)
    (Y : Nat) (t : NumTerm) : IsPiB (i - 1) (B.posAt Y t) = true := by
  simp [posAt, ψAt, hψ]

/-- Transport a positive slot instance between tables `Y`, `Y'` agreeing on slot `z`'s witness bits. -/
def viPosTransport (B : BatchLayout) (hV : B.Valid) {i : Nat} (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) (L : List (Nat × NumTerm)) (Γ : List SOFormula)
    (hΓ : AllSigmaOrPiB (max 1 (i + 1)) Γ = true) (Y Y' z : Nat) (hY : B.UVar ≤ Y)
    (hY' : B.UVar ≤ Y') (hz : z ≠ 0)
    (hBit : ∀ s : NumTerm, ViProof (i + 1) L (.s0 (.lt s B.mLenN) :: Γ)
      [.s0 ((SigmaB0Form.mem (B.slotPos (.var z) s) Y).iff (.mem (B.slotPos (.var z) s) Y'))]) :
    ViProof (i + 1) L (B.PI Y z :: Γ) [B.PI Y' z] := by
  have hr : ∀ φ, IsPiB (i - 1) φ = true → IsSigmaOrPiB (max 1 (i + 1)) φ = true :=
    fun φ h => rank_of_isPiB (k := i - 1) (by omega) h
  have hext : ViProof (i + 1) L Γ
      [((B.ψAt (.var z)).substStr 1 (B.wDef Y (.var z))).iff
        ((B.ψAt (.var z)).substStr 1 (B.wDef Y' (.var z)))] :=
    vi_strExtCong 1 (B.wDef Y (.var z)) (B.wDef Y' (.var z)) Γ hΓ
      (viArithValid [.eq B.mLenN B.mLenN] (fun b hb => by rw [List.mem_singleton.mp hb]; rfl)
        (fun ρ L' => ⟨_, List.mem_singleton_self _, by simp [satArithAtom]⟩)
        (fun b hb => by rw [List.mem_singleton.mp hb]; exact List.mem_singleton_self _))
      (fun s => by
        rw [B.wDef_bit_substNum hV Y z hz s, B.wDef_bit_substNum hV Y' z hz s]
        exact hBit s)
      (B.ψAt (.var z)) (hr _ (by simp [ψAt, hψ]))
  have hP1 := B.posAt_isPiB hψ Y (.var z)
  have hP2 := B.posAt_isPiB hψ Y' (.var z)
  refine viChain _ (B.posAt Y (.var z)) _ (hr _ hP1)
    (viCanonHead _ _ (hr _ (B.PI_isPiB hψ Y z)) (B.posArm_inst_canon hV Y z hY hz)) ?_
  refine viChain _ (B.posAt Y' (.var z)) _ (hr _ hP2) ?_
    (viCanonHead _ _ (hr _ hP2) (B.posArm_inst_canon hV Y' z hY' hz).symm)
  exact viCut1 _ (rank_iff_prev hi hP1 hP2)
    (viStructL (fun _ h => List.mem_cons_of_mem _ h) hext)
    (viStructL (fun γ hγ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ ⊢
      rcases hγ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)) (viIffL₁ _ _))

private theorem hypH_strFresh (B : BatchLayout) (hV : B.Valid) (Y W c : Nat) (hY : B.UVar ≤ Y)
    (hW : Y < W) : (B.hypH Y c).hasStrVar W = false := by
  have hZU := B.ZVar_lt_UVar
  have h1 := soFormula_hasStrVar_renameStr_false B.YVar Y W (by omega) _
    (B.kernelBody_strFresh W (by omega))
  have hZW : B.ZVar ≠ W := by omega
  simp [hypH, SOFormula.hasStrVar, h1, hZW, B.mLenN_hasStrVar_false hV, NumTerm.hasStrVar]

private theorem al_strFresh (B : BatchLayout) (hV : B.Valid) (c W : Nat) (hW : B.UVar ≤ W)
    (hν : (B.nuC c).maxStrVar < W) :
    (SOFormula.allStr B.ZVar B.mLenN (.neg (B.nuC c))).hasStrVar W = false := by
  have hZU := B.ZVar_lt_UVar
  have hZW : B.ZVar ≠ W := by omega
  simp [SOFormula.hasStrVar, hZW, B.mLenN_hasStrVar_false hV, SOFormula.hasStrVar_of_gt _ hν]

private theorem prefBody_strFresh (B : BatchLayout) (hV : B.Valid) (m : NumTerm)
    (hm : ∀ Z, m.hasStrVar Z = false) (W : Nat) (hW : B.UVar ≤ W) :
    (SOFormula.allStr B.ZVar B.mLenN (.bAll B.jVar m B.kernelBody)).hasStrVar W = false := by
  have hZU := B.ZVar_lt_UVar
  have hZW : B.ZVar ≠ W := by omega
  simp [SOFormula.hasStrVar, hZW, B.mLenN_hasStrVar_false hV, hm, B.kernelBody_strFresh W hW]

private theorem prefTruth_strFresh (B : BatchLayout) (hV : B.Valid) (m : NumTerm)
    (hm : ∀ Z, m.hasStrVar Z = false) (W : Nat) (hW : B.UVar ≤ W) :
    (B.prefTruth m).hasStrVar W = false := by
  have hZU := B.ZVar_lt_UVar
  have hYZ := B.YVar_lt_ZVar
  have hYW : B.YVar ≠ W := by omega
  have h := B.prefBody_strFresh hV m hm W hW
  simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
  simp [prefTruth, SOFormula.hasStrVar, hYW, B.lenY_strFree hV W, h]

private theorem satLt_iff (ρ L : Nat → Nat) (a b : NumTerm) :
    satArithAtom ρ L (.lt a b) = true ↔ a.evalLen ρ L < b.evalLen ρ L := by
  simp [satArithAtom]

private theorem satEq_iff (ρ L : Nat → Nat) (a b : NumTerm) :
    satArithAtom ρ L (.eq a b) = true ↔ a.evalLen ρ L = b.evalLen ρ L := by
  simp [satArithAtom]

/-- Instance of `specBodyA` at bit position `s`. -/
def instA (Y₁ Y₂ c : Nat) (s : NumTerm) : SigmaB0Form :=
  (SigmaB0Form.mem s Y₂).iff (.and (.mem s Y₁) (.neg (.eq s (.var c))))

/-- Comprehension body for the all-false extension: `Y₂[p] ↔ (Y₁[p] ∧ p ≠ c)`. -/
def specBodyA (Y₁ Y₂ p c : Nat) : SigmaB0Form :=
  (SigmaB0Form.mem (.var p) Y₂).iff (.and (.mem (.var p) Y₁) (.neg (.eq (.var p) (.var c))))

private theorem specBodyA_inst (Y₁ Y₂ p c : Nat) (hcp : c ≠ p) (s : NumTerm) :
    (specBodyA Y₁ Y₂ p c).substNumRaw p s = instA Y₁ Y₂ c s := by
  simp [specBodyA, instA, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.substNumRaw, NumTerm.substNum, hcp]

private theorem specBodyA_noBinders (Y₁ Y₂ p c : Nat) : B0NoBinders (specBodyA Y₁ Y₂ p c) := by
  simp [specBodyA, SigmaB0Form.iff, SigmaB0Form.imp, B0NoBinders]

private def viAxMemR {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula} (φ : SOFormula)
    (hφ : φ ∈ Γ) : ViProof i L Γ (φ :: Δ) :=
  viStruct (fun _ h => by rw [List.mem_singleton.mp h]; exact hφ)
    (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self) (.ax φ)

/-- Spec bit outside the excluded index, negative direction. -/
private def v0SpecA_neg (a1 a2 e : SigmaB0Form) :
    V0ExtProof [a2.iff (.and a1 (.neg e)), .neg a2, .neg e] [.neg a1] :=
  .negR a1 (e0Cut (.and a1 (.neg e)) (.andR _ _ (e0Ax a1 (by simp)) (e0Ax _ (by simp)))
    (e0Cut a2 (e0Lift (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
      (e0IffMPR a2 _)) (e0Contra a2 (by simp) (by simp))))

/-- Induction step, case `∀ Z ≤ M, ¬ψ(x_c, Z)`: extend the table with selector bit `0` at slot `c`. -/
def vi_step_caseAll (B : BatchLayout) (hV : B.Valid) {i : Nat} (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 (i + 1)) Γ₀ = true) (c Y₁ Y₂ Z₃ p j₃ : Nat) (hcc : B.cVar ≤ c)
    (hY₁U : B.UVar ≤ Y₁)
    (hY₂ : Y₁ < Y₂ ∧ lenCtxMaxStrVar L < Y₂ ∧ soListMaxStrVar Γ₀ < Y₂ ∧ (B.nuC c).maxStrVar < Y₂)
    (hZ₃ : Y₂ < Z₃)
    (hp : c < p ∧ lenCtxMaxNumVar L < p ∧ soListMaxNumVar Γ₀ < p ∧ (B.nuC c).maxNumVar < p)
    (hj₃ : p < j₃) :
    ViProof (i + 1) L (.allStr B.ZVar B.mLenN (.neg (B.nuC c)) :: B.hypH Y₁ c ::
      .s0 (.lt (.var c) B.K) :: Γ₀) [B.prefTruth (.add (.var c) .one)] := by
  obtain ⟨hY₁₂, hY₂L, hY₂Γ, hY₂ν⟩ := hY₂
  obtain ⟨hcp, hpL, hpΓ, hpν⟩ := hp
  have hZU := B.ZVar_lt_UVar
  have hYZ := B.YVar_lt_ZVar
  obtain ⟨hkc, hjc, _, _, _, _, _, _, hnk, hkj, _, hnegc⟩ := B.var_order
  have hMv := B.mLenN_maxVar_le
  have hMS : ∀ W, B.mLenN.hasStrVar W = false := B.mLenN_hasStrVar_false hV
  have hLY := B.lenY_maxVar_lt
  have hkbN := B.kernelBody_maxNumVar_lt
  have hkbPi := B.kb_isPiB hi hψ
  have hνS : IsSigmaB i (B.nuC c) = true := by
    simpa [nuC] using (pi_prev_facts hi (B.negArmBody_isPiB hψ)).2
  have rAl : IsSigmaOrPiB (max 1 (i + 1)) (.allStr B.ZVar B.mLenN (.neg (B.nuC c))) = true := by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact rank_of_isPiB (k := k + 1) (by omega) (by simp [hνS])
  have rH : IsSigmaOrPiB (max 1 (i + 1)) (B.hypH Y₁ c) = true := by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact rank_of_isPiB (k := k + 1) (by omega) (by simp [hypH, hkbPi])
  have rPI : ∀ Y z, IsSigmaOrPiB (max 1 (i + 1)) (B.PI Y z) = true :=
    fun Y z => rank_of_isPiB (k := i - 1) (by omega) (B.PI_isPiB hψ Y z)
  have rNI : ∀ Z z, IsSigmaOrPiB (max 1 (i + 1)) (B.NI Z z) = true :=
    fun Z z => rank_of_isPiB (k := i - 1) (by omega) (B.NI_isPiB hψ Z z)
  have hΓA : AllSigmaOrPiB (max 1 (i + 1)) (.allStr B.ZVar B.mLenN (.neg (B.nuC c)) ::
      B.hypH Y₁ c :: .s0 (.lt (.var c) B.K) :: Γ₀) = true :=
    allSigmaOrPiB_cons rAl (allSigmaOrPiB_cons rH (allSigmaOrPiB_cons (rank_s0 _) hΓ₀))
  have hY₂Lf : ∀ q ∈ L, q.1 ≠ Y₂ ∧ q.2.hasStrVar Y₂ = false := lenCtx_fresh_of_gt hY₂L
  have hAlS : ∀ W, Y₂ ≤ W →
      (SOFormula.allStr B.ZVar B.mLenN (.neg (B.nuC c))).hasStrVar W = false :=
    fun W hW => B.al_strFresh hV c W (by omega) (by omega)
  have hHS : ∀ W, Y₂ ≤ W → (B.hypH Y₁ c).hasStrVar W = false :=
    fun W hW => B.hypH_strFresh hV Y₁ W c hY₁U (by omega)
  have hltS : ∀ W, (SOFormula.s0 (.lt (.var c) B.K)).hasFreeStrVar W = false := fun W => by
    simp [SOFormula.hasFreeStrVar, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, K]
  have hc1S : ∀ Z, (NumTerm.add (.var c) .one).hasStrVar Z = false := fun Z => by
    simp [NumTerm.hasStrVar]
  have hY₂ΓA : ∀ γ ∈ (.allStr B.ZVar B.mLenN (.neg (B.nuC c)) :: B.hypH Y₁ c ::
      .s0 (.lt (.var c) B.K) :: Γ₀ : List SOFormula), γ.hasFreeStrVar Y₂ = false := by
    intro γ hγ
    simp only [List.mem_cons] at hγ
    rcases hγ with rfl | rfl | rfl | hγ
    · exact SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (hAlS Y₂ (Nat.le_refl _))
    · exact SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (hHS Y₂ (Nat.le_refl _))
    · exact hltS Y₂
    · exact soList_fresh_of_gt hY₂Γ γ hγ
  have hComp : ViProof (i + 1) L (.allStr B.ZVar B.mLenN (.neg (B.nuC c)) :: B.hypH Y₁ c ::
      .s0 (.lt (.var c) B.K) :: Γ₀) [.exStr Y₂ B.lenY (.s0 (.bAll p B.lenY (specBodyA Y₁ Y₂ p c)))] :=
    ViProof.comp Y₂ B.lenY (.and (.mem (.var p) Y₁) (.neg (.eq (.var p) (.var c)))) p (by omega)
      (B.lenY_strFree hV Y₂) (by simp [SigmaB0Form.hasStrVar, NumTerm.hasStrVar, Nat.ne_of_lt hY₁₂])
  refine viCut1 _ (rank_exStr_s0 _ _ _) hComp ?_
  refine .exStrL Y₂ Y₂ B.lenY _ hY₂Lf (B.lenY_strFree hV Y₂) hY₂ΓA
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact SOFormula.hasFreeStrVar_false_of_hasStrVar_false _
        (B.prefTruth_strFresh hV _ hc1S Y₂ (by omega))) (Or.inl rfl) ?_
  rw [soFormula_renameStr_self Y₂]
  dsimp only [prefTruth]
  have hbY₂ := B.prefBody_strFresh hV _ hc1S Y₂ (by omega)
  refine .exStrRename B.YVar Y₂ B.lenY _ List.mem_cons_self
    (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false _ hbY₂)) ?_
  rw [renameStr_allStr_ne _ _ _ _ _ (by omega : B.ZVar ≠ B.YVar),
    numTerm_renameStr_unused' _ _ _ (hMS _), renameStr_bAll]
  simp only [numTermRenameStr]
  have hkb₂Z : (B.kernelBody.renameStr B.YVar Y₂).hasStrVar Z₃ = false :=
    soFormula_hasStrVar_renameStr_false _ _ _ (by omega) _ (B.kernelBody_strFresh Z₃ (by omega))
  have hkb₁Z : (B.kernelBody.renameStr B.YVar Y₁).hasStrVar Z₃ = false :=
    soFormula_hasStrVar_renameStr_false _ _ _ (by omega) _ (B.kernelBody_strFresh Z₃ (by omega))
  have hZ₃L : ∀ q ∈ (Y₂, B.lenY) :: L, q.1 ≠ Z₃ ∧ q.2.hasStrVar Z₃ = false := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨by dsimp only; omega, B.lenY_strFree hV Z₃⟩
    · exact lenCtx_fresh_of_gt (by omega) q hq
  have hZ₃Γ : ∀ γ ∈ (.s0 (.bAll p B.lenY (specBodyA Y₁ Y₂ p c)) ::
      .allStr B.ZVar B.mLenN (.neg (B.nuC c)) :: B.hypH Y₁ c :: .s0 (.lt (.var c) B.K) :: Γ₀ :
      List SOFormula), γ.hasFreeStrVar Z₃ = false := by
    intro γ hγ
    simp only [List.mem_cons] at hγ
    rcases hγ with rfl | rfl | rfl | rfl | hγ
    · have h1 : Y₁ ≠ Z₃ := by omega
      have h2 : Y₂ ≠ Z₃ := by omega
      simp [SOFormula.hasFreeStrVar, specBodyA, SigmaB0Form.hasStrVar, SigmaB0Form.iff,
        SigmaB0Form.imp, NumTerm.hasStrVar, B.lenY_strFree hV Z₃, h1, h2]
    · exact SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (hAlS Z₃ (by omega))
    · exact SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (hHS Z₃ (by omega))
    · exact hltS Z₃
    · exact soList_fresh_of_gt (by omega) γ hγ
  refine .allStrR B.ZVar Z₃ B.mLenN _ hZ₃L (hMS _) hZ₃Γ (fun _ h => by cases h)
    (Or.inr (by simp [SOFormula.hasStrVar, hkb₂Z, NumTerm.hasStrVar])) ?_
  rw [renameStr_bAll]
  simp only [numTermRenameStr]
  have hΓB := allSigmaOrPiB_cons (rank_s0 (.bAll p B.lenY (specBodyA Y₁ Y₂ p c))) hΓA
  have hkb₂N : ((B.kernelBody.renameStr B.YVar Y₂).renameStr B.ZVar Z₃).maxNumVar < j₃ := by
    rw [soFormula_maxNumVar_renameStr', soFormula_maxNumVar_renameStr']; omega
  refine .bAllR B.jVar j₃ _ _ hΓB rfl
    ⟨fun q hq => by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hq
      · dsimp only; omega
      · dsimp only; omega
      · exact Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hq) (by omega),
     by simp only [NumTerm.maxVar]; omega,
     hkb₂N,
     fun γ hγ => by
      simp only [List.mem_cons] at hγ
      rcases hγ with rfl | rfl | rfl | rfl | hγ
      · simp only [SOFormula.maxNumVar, SigmaB0Form.maxVar, specBodyA, SigmaB0Form.iff,
          SigmaB0Form.imp, NumTerm.maxVar]
        omega
      · simp only [SOFormula.maxNumVar, NumTerm.maxVar]; omega
      · simp only [hypH, SOFormula.maxNumVar, NumTerm.maxVar, soFormula_maxNumVar_renameStr']
        omega
      · simp only [SOFormula.maxNumVar, SigmaB0Form.maxVar, NumTerm.maxVar, K]; omega
      · exact Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ) (by omega),
     fun _ h => by cases h⟩ ?_
  rw [B.kb_inst_eq' Y₂ Z₃ j₃ (by omega)]
  have hbH : (SOFormula.bAll B.jVar (.var c) (B.kernelBody.renameStr B.YVar Y₁)).hasBoundStrVar Z₃ =
      false :=
    SOFormula.hasBoundStrVar_false_of_hasStrVar_false _
      (by simp [SOFormula.hasStrVar, NumTerm.hasStrVar, hkb₁Z])
  have hltLenY : ∀ ρ L', satArithAtom ρ L' (.lt (.var j₃) (.var c)) = true →
      satArithAtom ρ L' (.lt (.var c) B.K) = true → satArithAtom ρ L' (.lt (.var j₃) B.lenY) = true := by
    intro ρ L' h1 h2
    simp only [satLt_iff, satEq_iff, NumTerm.evalLen, K, lenY] at h1 h2 ⊢
    omega
  refine .andR _ _ (.impR _ _ ?_) (.impR _ _ ?_)
  · -- positive arm
    refine viSplitLtSucc (.var j₃) (.var c) (by simp) ?_ ?_
    · refine viS0Inst p B.lenY (.var j₃) _ (specBodyA_noBinders Y₁ Y₂ p c) (by simp)
        (viArithImp [.lt (.var j₃) (.var c), .lt (.var c) B.K] (.lt (.var j₃) B.lenY)
          (by simp [SigmaB0Form.isArithAtom])
          rfl (fun ρ L' h => hltLenY ρ L' (h (.lt (.var j₃) (.var c)) (by simp))
            (h (.lt (.var c) B.K) (by simp))) (by simp) (by simp)) ?_
      rw [specBodyA_inst Y₁ Y₂ p c (by omega)]
      refine viCut1 (.s0 (.mem (.var j₃) Y₁)) (rank_s0 _)
        (viV0Ext (Γ := [instA Y₁ Y₂ c (.var j₃), .mem (.var j₃) Y₂]) (Δ := [.mem (.var j₃) Y₁])
          (e0Cut (.and (.mem (.var j₃) Y₁) (.neg (.eq (.var j₃) (.var c))))
            (e0IffMP (.mem (.var j₃) Y₂) _)
            (.andL₁ _ _ (e0Ax _ (by simp)))) (by simp) (by simp)) ?_
      refine viCut1 (B.PI Y₁ j₃) (rPI _ _) ?_ ?_
      · refine viFront (B.hypH Y₁ c) (by simp) ?_
        refine .allStrRename B.ZVar Z₃ B.mLenN _ (by simp) (Or.inr hbH) ?_
        rw [renameStr_bAll]
        simp only [numTermRenameStr]
        refine viBAllElim B.jVar (.var c) (.var j₃) _ (viAxMem _ (by simp)) ?_
        rw [B.kb_inst_eq' Y₁ Z₃ j₃ (by omega)]
        exact .andL _ _ (.impL _ _ (viAxMemR _ (by simp)) (viAxMem _ List.mem_cons_self))
      · refine B.viPosTransport hV hi hψ _ _ ?_ Y₁ Y₂ j₃ hY₁U (by omega) (by omega) ?_
        · repeat (first | exact hΓ₀ | refine allSigmaOrPiB_cons (rank_s0 _) ?_ |
            refine allSigmaOrPiB_cons rAl ?_ | refine allSigmaOrPiB_cons rH ?_)
        · intro s
          refine viS0Inst p B.lenY (B.slotPos (.var j₃) s) _ (specBodyA_noBinders Y₁ Y₂ p c) (by simp)
            (viArithImp [.lt s B.mLenN, .lt (.var j₃) (.var c), .lt (.var c) B.K]
              (.lt (B.slotPos (.var j₃) s) B.lenY)
              (by simp [SigmaB0Form.isArithAtom]) rfl
              (fun ρ L' h => by
                simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
                obtain ⟨h1, h2, h3⟩ := h
                simp only [satLt_iff, satEq_iff, NumTerm.evalLen, K, lenY, slotPos]
                  at h1 h2 h3 ⊢
                have := slot_lt_aux _ _ _ _ (Nat.lt_trans h2 h3) h1
                omega) (by simp) (by simp)) ?_
          rw [specBodyA_inst Y₁ Y₂ p c (by omega)]
          exact viV0Ext (Γ := [instA Y₁ Y₂ c (B.slotPos (.var j₃) s), .lt (.var c) B.K])
            (Δ := [(SigmaB0Form.mem (B.slotPos (.var j₃) s) Y₁).iff (.mem (B.slotPos (.var j₃) s) Y₂)])
            (e0Cut (.neg (.eq (B.slotPos (.var j₃) s) (.var c)))
              (.negR _ (e0ArithBot [.eq (B.slotPos (.var j₃) s) (.var c), .lt (.var c) B.K]
                (by simp [SigmaB0Form.isArithAtom])
                (fun ρ L' h => by
                  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
                  obtain ⟨h1, h2⟩ := h
                  simp only [satLt_iff, satEq_iff, NumTerm.evalLen, K, slotPos] at h1 h2
                  omega) (by simp)))
              (e0Lift (by simp [instA]) (v0SpecA_bit (.mem (B.slotPos (.var j₃) s) Y₁)
                (.mem (B.slotPos (.var j₃) s) Y₂) (.eq (B.slotPos (.var j₃) s) (.var c)))))
            (by simp) (by simp)
    · refine viS0Inst p B.lenY (.var j₃) _ (specBodyA_noBinders Y₁ Y₂ p c) (by simp)
        (viArithImp [.eq (.var j₃) (.var c), .lt (.var c) B.K] (.lt (.var j₃) B.lenY)
          (by simp [SigmaB0Form.isArithAtom])
          rfl (fun ρ L' h => by
            simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
            obtain ⟨h1, h2⟩ := h
            simp only [satLt_iff, satEq_iff, NumTerm.evalLen, K, lenY] at h1 h2 ⊢
            omega) (by simp) (by simp)) ?_
      rw [specBodyA_inst Y₁ Y₂ p c (by omega)]
      exact viV0Ext (Γ := [instA Y₁ Y₂ c (.var j₃), .eq (.var j₃) (.var c), .mem (.var j₃) Y₂])
        (Δ := [])
        (e0Cut (.neg (.mem (.var j₃) Y₂)) (e0Lift (by simp [instA])
          (v0SpecA_selc (.mem (.var j₃) Y₁) (.mem (.var j₃) Y₂) (.eq (.var j₃) (.var c))))
          (e0Contra (.mem (.var j₃) Y₂) (by simp) (by simp)))
        (by simp) (by simp)
  · -- negative arm
    refine viSplitLtSucc (.var j₃) (.var c) (by simp) ?_ ?_
    · refine viS0Inst p B.lenY (.var j₃) _ (specBodyA_noBinders Y₁ Y₂ p c) (by simp)
        (viArithImp [.lt (.var j₃) (.var c), .lt (.var c) B.K] (.lt (.var j₃) B.lenY)
          (by simp [SigmaB0Form.isArithAtom])
          rfl (fun ρ L' h => hltLenY ρ L' (h (.lt (.var j₃) (.var c)) (by simp))
            (h (.lt (.var c) B.K) (by simp))) (by simp) (by simp)) ?_
      rw [specBodyA_inst Y₁ Y₂ p c (by omega)]
      refine viCut1 (.s0 (.neg (.mem (.var j₃) Y₁))) (rank_s0 _)
        (viV0Ext (Γ := [instA Y₁ Y₂ c (.var j₃), .neg (.mem (.var j₃) Y₂), .lt (.var j₃) (.var c)])
          (Δ := [.neg (.mem (.var j₃) Y₁)])
          (e0Cut (.neg (.eq (.var j₃) (.var c)))
            (.negR _ (e0ArithBot [.eq (.var j₃) (.var c), .lt (.var j₃) (.var c)]
              (by simp [SigmaB0Form.isArithAtom])
              (fun ρ L' h => by
                simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
                obtain ⟨h1, h2⟩ := h
                simp only [satLt_iff, satEq_iff, NumTerm.evalLen] at h1 h2
                omega) (by simp)))
            (e0Lift (by simp [instA])
              (v0SpecA_neg (.mem (.var j₃) Y₁) (.mem (.var j₃) Y₂) (.eq (.var j₃) (.var c)))))
          (by simp) (by simp)) ?_
      refine viFront (B.hypH Y₁ c) (by simp) ?_
      refine .allStrRename B.ZVar Z₃ B.mLenN _ (by simp) (Or.inr hbH) ?_
      rw [renameStr_bAll]
      simp only [numTermRenameStr]
      refine viBAllElim B.jVar (.var c) (.var j₃) _ (viAxMem _ (by simp)) ?_
      rw [B.kb_inst_eq' Y₁ Z₃ j₃ (by omega)]
      refine .andL _ _ (viFront (.imp (.s0 (.neg (.mem (.var j₃) Y₁))) (.neg (B.NI Z₃ j₃))) (by simp)
        (.impL _ _ (viAxMemR _ (by simp)) (viAxMem _ List.mem_cons_self)))
    · have hνZ₃ : (B.nuC c).hasStrVar Z₃ = false := SOFormula.hasStrVar_of_gt _ (by omega)
      have hnZ₃ : B.negArmBody.hasStrVar Z₃ = false :=
        soFormula_hasStrVar_renameStr_false _ _ _ (by omega) _ (B.ψAt_strFresh _ (by omega))
      refine viFront (.allStr B.ZVar B.mLenN (.neg (B.nuC c))) (by simp) ?_
      refine .allStrRename B.ZVar Z₃ B.mLenN _ (by simp)
        (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false _ hνZ₃)) ?_
      rw [show (SOFormula.neg (B.nuC c)).renameStr B.ZVar Z₃ =
        .neg ((B.nuC c).renameStr B.ZVar Z₃) from rfl]
      refine .negR _ (viFront (.neg ((B.nuC c).renameStr B.ZVar Z₃)) (by simp)
        (.negL ((B.nuC c).renameStr B.ZVar Z₃) ?_))
      have rnν : IsSigmaOrPiB (max 1 (i + 1)) (.neg ((B.nuC c).renameStr B.ZVar Z₃)) = true :=
        rank_of_isSigmaB (k := i - 1) (by omega) (by simp [nuC, B.negArmBody_isPiB hψ])
      have rN' : IsSigmaOrPiB (max 1 (i + 1)) (B.negArmBody.renameStr B.ZVar Z₃) = true :=
        rank_of_isPiB (k := i - 1) (by omega) (by simp [B.negArmBody_isPiB hψ])
      refine viChain _ ((B.NI Z₃ j₃).substNum j₃ (.var c)) _ (by simpa using rNI Z₃ j₃)
        ((vi_eq_var_congr_pair j₃ c _ ?_ (viAxMem _ (by simp)) _ (rNI _ _)).1) ?_
      · repeat (first | exact hΓ₀ | refine allSigmaOrPiB_cons (rank_s0 _) ?_ |
          refine allSigmaOrPiB_cons rAl ?_ | refine allSigmaOrPiB_cons rH ?_ |
          refine allSigmaOrPiB_cons rnν ?_)
      refine viChain _ (B.NI Z₃ c) _ (rNI _ _)
        ((vi_substNum_var_chain_pair _ B.jVar j₃ c _ rN'
          (soHasFreeNum_of_gt' _ _ (by rw [soFormula_maxNumVar_renameStr']; omega))).1) ?_
      exact viCanonHead _ _ (rNI _ _)
        (toSOCanonSO_renameStr_substNum_comm B.ZVar Z₃ B.jVar c B.negArmBody
          (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false _ hνZ₃))
          (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false _ hnZ₃))).symm


/-! ## Section 6: Witness-Extension Case -/

/-- Slot-membership test `∃ b < M, P = K + (c·M + b)`. -/
def slotI (B : BatchLayout) (bb c : Nat) (P : NumTerm) : SigmaB0Form :=
  .bEx bb B.mLenN (.eq P (B.slotPos (.var c) (.var bb)))

/-- Slot-witness test `∃ b < M, P = K + (c·M + b) ∧ Z₀[b]`. -/
def slotIZ (B : BatchLayout) (Z₀ bb c : Nat) (P : NumTerm) : SigmaB0Form :=
  .bEx bb B.mLenN (.and (.eq P (B.slotPos (.var c) (.var bb))) (.mem (.var bb) Z₀))

/-- Witness-extension comprehension body instantiated at bit position `s`. -/
def instE (B : BatchLayout) (Y₁ Y₂ Z₀ bb c : Nat) (s : NumTerm) : SigmaB0Form :=
  (SigmaB0Form.mem s Y₂).iff (.or (.eq s (.var c))
    (.or (B.slotIZ Z₀ bb c s) (.and (.neg (B.slotI bb c s)) (.mem s Y₁))))

private theorem mLenN_substNum_of_gt (B : BatchLayout) (x : Nat) (hx : B.mLenN.maxVar < x)
    (s : NumTerm) : B.mLenN.substNum x s = B.mLenN :=
  numTerm_substNum_unused_eq' _ _ _ (numHasNumVar_of_gt' _ _ hx)

private theorem instE_subst (B : BatchLayout) (Y₁ Y₂ Z₀ p bb c : Nat) (hpc : p ≠ c) (hpb : p ≠ bb)
    (hkp : B.kVar ≠ p) (hMp : B.mLenN.maxVar < p) (s : NumTerm) :
    (B.instE Y₁ Y₂ Z₀ bb c (.var p)).substNumRaw p s = B.instE Y₁ Y₂ Z₀ bb c s := by
  simp [instE, slotI, slotIZ, slotPos, K, SigmaB0Form.iff, SigmaB0Form.imp,
    SigmaB0Form.substNumRaw, NumTerm.substNum, B.mLenN_substNum_of_gt p hMp, Ne.symm hpc,
    Ne.symm hpb, hkp]

private theorem instE_bound (B : BatchLayout) (Y₁ Y₂ Z₀ bb c : Nat) (s : NumTerm) (v : Nat)
    (hv : v ≠ bb) : b0HasBoundNum v (B.instE Y₁ Y₂ Z₀ bb c s) = false := by
  simp [b0HasBoundNum, instE, slotI, slotIZ, SigmaB0Form.iff, SigmaB0Form.imp, Ne.symm hv]

private theorem slotPos_substNum (B : BatchLayout) (j v : Nat) (s : NumTerm) (hk : B.kVar ≠ v)
    (hj : j ≠ v) (hM : B.mLenN.maxVar < v) :
    (B.slotPos (.var j) (.var v)).substNum v s = B.slotPos (.var j) s := by
  simp [slotPos, K, NumTerm.substNum, hk, hj, B.mLenN_substNum_of_gt v hM]

private theorem slotPos_noVar (B : BatchLayout) (j w bb : Nat) (hk : B.kVar ≠ bb) (hj : j ≠ bb)
    (hw : w ≠ bb) (hM : B.mLenN.maxVar < bb) :
    numHasNumVar bb (B.slotPos (.var j) (.var w)) = false := by
  simp [slotPos, K, numHasNumVar, hk, hj, hw, numHasNumVar_of_gt' bb B.mLenN hM]

private theorem slotPos_hasStrVar (B : BatchLayout) (hV : B.Valid) (t : NumTerm)
    (ht : ∀ Z, t.hasStrVar Z = false) (s : NumTerm) (hs : ∀ Z, s.hasStrVar Z = false) (Z : Nat) :
    (B.slotPos t s).hasStrVar Z = false := by
  simp [slotPos, K, NumTerm.hasStrVar, ht, hs, B.mLenN_hasStrVar_false hV]

private theorem slotBody_subst (B : BatchLayout) (bb c z : Nat) (P : NumTerm)
    (hP : numHasNumVar bb P = false) (hbc : bb ≠ c) (hbk : B.kVar ≠ bb)
    (hbM : B.mLenN.maxVar < bb) :
    (SigmaB0Form.eq P (B.slotPos (.var c) (.var bb))).substNum bb (.var z) =
      .eq P (B.slotPos (.var c) (.var z)) := by
  rw [b0NoBinders_substNum_eq_raw' _ _ _ (by simp [B0NoBinders])]
  simp [SigmaB0Form.substNumRaw, NumTerm.substNum, slotPos, K, B.mLenN_substNum_of_gt bb hbM, hbk,
    Ne.symm hbc, numTerm_substNum_unused_eq' _ _ _ hP]

private theorem slotBodyZ_subst (B : BatchLayout) (Z₀ bb c z : Nat) (P : NumTerm)
    (hP : numHasNumVar bb P = false) (hbc : bb ≠ c) (hbk : B.kVar ≠ bb)
    (hbM : B.mLenN.maxVar < bb) :
    (SigmaB0Form.and (.eq P (B.slotPos (.var c) (.var bb))) (.mem (.var bb) Z₀)).substNum bb
        (.var z) = .and (.eq P (B.slotPos (.var c) (.var z))) (.mem (.var z) Z₀) := by
  rw [b0NoBinders_substNum_eq_raw' _ _ _ (by simp [B0NoBinders])]
  simp [SigmaB0Form.substNumRaw, NumTerm.substNum, slotPos, K, B.mLenN_substNum_of_gt bb hbM, hbk,
    Ne.symm hbc, numTerm_substNum_unused_eq' _ _ _ hP]

private def v0NotSlotI (B : BatchLayout) (bb c z : Nat) (P : NumTerm) (Γa : List SigmaB0Form)
    (hΓa : ∀ b ∈ Γa, b.isArithAtom = true) (hP : numHasNumVar bb P = false) (hbc : bb ≠ c)
    (hbk : B.kVar ≠ bb) (hbM : B.mLenN.maxVar < bb)
    (hz : B.mLenN.maxVar < z ∧ (SigmaB0Form.eq P (B.slotPos (.var c) (.var bb))).maxVar < z ∧
      ∀ γ ∈ Γa, γ.maxVar < z)
    (hcon : ∀ ρ L, (∀ b ∈ Γa, satArithAtom ρ L b = true) →
      satArithAtom ρ L (.lt (.var z) B.mLenN) = true →
      satArithAtom ρ L (.eq P (B.slotPos (.var c) (.var z))) = true → False) :
    V0ExtProof Γa [.neg (B.slotI bb c P)] :=
  .negR (B.slotI bb c P) (.bExL bb z B.mLenN (.eq P (B.slotPos (.var c) (.var bb)))
    ⟨hz.1, hz.2.1, hz.2.2, fun _ h => by cases h⟩ (by
      rw [B.slotBody_subst bb c z P hP hbc hbk hbM]
      exact e0ArithBot (.lt (.var z) B.mLenN :: .eq P (B.slotPos (.var c) (.var z)) :: Γa)
        (fun b hb => by
          simp only [List.mem_cons] at hb
          rcases hb with rfl | rfl | hb
          · rfl
          · rfl
          · exact hΓa b hb)
        (fun ρ L h => hcon ρ L (fun b hb => h b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))
          (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (fun _ h => h)))

private def v0NotSlotIZ (B : BatchLayout) (Z₀ bb c z : Nat) (P : NumTerm) (Γa : List SigmaB0Form)
    (hΓa : ∀ b ∈ Γa, b.isArithAtom = true) (hP : numHasNumVar bb P = false) (hbc : bb ≠ c)
    (hbk : B.kVar ≠ bb) (hbM : B.mLenN.maxVar < bb)
    (hz : B.mLenN.maxVar < z ∧
      (SigmaB0Form.and (.eq P (B.slotPos (.var c) (.var bb))) (.mem (.var bb) Z₀)).maxVar < z ∧
      ∀ γ ∈ Γa, γ.maxVar < z)
    (hcon : ∀ ρ L, (∀ b ∈ Γa, satArithAtom ρ L b = true) →
      satArithAtom ρ L (.lt (.var z) B.mLenN) = true →
      satArithAtom ρ L (.eq P (B.slotPos (.var c) (.var z))) = true → False) :
    V0ExtProof Γa [.neg (B.slotIZ Z₀ bb c P)] :=
  .negR (B.slotIZ Z₀ bb c P) (.bExL bb z B.mLenN
    (.and (.eq P (B.slotPos (.var c) (.var bb))) (.mem (.var bb) Z₀))
    ⟨hz.1, hz.2.1, hz.2.2, fun _ h => by cases h⟩ (by
      rw [B.slotBodyZ_subst Z₀ bb c z P hP hbc hbk hbM]
      refine e0Lift (Γ := .lt (.var z) B.mLenN :: .and (.eq P (B.slotPos (.var c) (.var z)))
        (.mem (.var z) Z₀) :: Γa) (fun _ h => h) ?_
      refine e0Cut (.eq P (B.slotPos (.var c) (.var z)))
        (e0Lift (Γ := [.and (.eq P (B.slotPos (.var c) (.var z))) (.mem (.var z) Z₀)])
          (fun _ h => by rw [List.mem_singleton.mp h]; simp) (.andL₁ _ _ (.ax _))) ?_
      exact e0ArithBot (.lt (.var z) B.mLenN :: .eq P (B.slotPos (.var c) (.var z)) :: Γa)
        (fun b hb => by
          simp only [List.mem_cons] at hb
          rcases hb with rfl | rfl | hb
          · rfl
          · rfl
          · exact hΓa b hb)
        (fun ρ L h => hcon ρ L (fun b hb => h b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))
          (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (fun b hb => by
          simp only [List.mem_cons] at hb ⊢
          rcases hb with rfl | rfl | hb
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr hb)))))

/-- Bit agreement `Y₁[P] ↔ Y₂[P]` outside the new slot, from the witness-extension spec. -/
private def v0OutCore (B : BatchLayout) (Y₁ Y₂ Z₀ bb c z : Nat) (P : NumTerm)
    (Γa : List SigmaB0Form) (hΓa : ∀ b ∈ Γa, b.isArithAtom = true)
    (hP : numHasNumVar bb P = false) (hbc : bb ≠ c) (hbk : B.kVar ≠ bb) (hbM : B.mLenN.maxVar < bb)
    (hz : B.mLenN.maxVar < z ∧ P.maxVar < z ∧ B.kVar < z ∧ c < z ∧ bb < z ∧
      ∀ γ ∈ Γa, γ.maxVar < z)
    (hne : ∀ ρ L, (∀ b ∈ Γa, satArithAtom ρ L b = true) →
      satArithAtom ρ L (.eq P (.var c)) = true → False)
    (hcon : ∀ ρ L, (∀ b ∈ Γa, satArithAtom ρ L b = true) →
      satArithAtom ρ L (.lt (.var z) B.mLenN) = true →
      satArithAtom ρ L (.eq P (B.slotPos (.var c) (.var z))) = true → False) :
    V0ExtProof (B.instE Y₁ Y₂ Z₀ bb c P :: Γa) [(SigmaB0Form.mem P Y₁).iff (.mem P Y₂)] := by
  obtain ⟨hz1, hz2, hz3, hz4, hz5, hz6⟩ := hz
  have hzI : (SigmaB0Form.eq P (B.slotPos (.var c) (.var bb))).maxVar < z := by
    simp only [SigmaB0Form.maxVar, slotPos, K, NumTerm.maxVar]; omega
  have hzIZ : (SigmaB0Form.and (.eq P (B.slotPos (.var c) (.var bb))) (.mem (.var bb) Z₀)).maxVar <
      z := by
    simp only [SigmaB0Form.maxVar, slotPos, K, NumTerm.maxVar]; omega
  refine e0Cut (.neg (.eq P (.var c))) (e0Lift (fun _ h => List.mem_cons_of_mem _ h)
    (.negR _ (e0ArithBot (.eq P (.var c) :: Γa)
      (fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · rfl
        · exact hΓa b hb)
      (fun ρ L h => hne ρ L (fun b hb => h b (List.mem_cons_of_mem _ hb)) (h _ List.mem_cons_self))
      (fun _ h => h)))) ?_
  refine e0Cut (.neg (B.slotIZ Z₀ bb c P))
    (e0Lift (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      (B.v0NotSlotIZ Z₀ bb c z P Γa hΓa hP hbc hbk hbM ⟨hz1, hzIZ, hz6⟩ hcon)) ?_
  refine e0Cut (.neg (B.slotI bb c P))
    (e0Lift (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      (B.v0NotSlotI bb c z P Γa hΓa hP hbc hbk hbM ⟨hz1, hzI, hz6⟩ hcon)) ?_
  exact e0Lift (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl)
    (v0SpecE_bit (.mem P Y₁) (.mem P Y₂) (.eq P (.var c)) (B.slotIZ Z₀ bb c P) (B.slotI bb c P))

/-- Bit agreement `Z₀[w] ↔ Y₂[K + (c·M + w)]` inside the new slot, from the witness-extension spec. -/
private def v0InCore (B : BatchLayout) (Y₁ Y₂ Z₀ bb c w z : Nat) (hbc : bb ≠ c)
    (hbk : B.kVar ≠ bb) (hbM : B.mLenN.maxVar < bb) (hbw : w ≠ bb)
    (hz : B.mLenN.maxVar < z ∧ B.kVar < z ∧ c < z ∧ bb < z ∧ w < z) :
    V0ExtProof (B.instE Y₁ Y₂ Z₀ bb c (B.slotPos (.var c) (.var w)) ::
      [.lt (.var w) B.mLenN, .lt (.var c) B.K])
      [(SigmaB0Form.mem (.var w) Z₀).iff (.mem (B.slotPos (.var c) (.var w)) Y₂)] := by
  obtain ⟨hz1, hz2, hz3, hz4, hz5⟩ := hz
  have hP := B.slotPos_noVar c w bb hbk (Ne.symm hbc) hbw hbM
  refine e0Cut (.neg (.eq (B.slotPos (.var c) (.var w)) (.var c)))
    (.negR _ (e0ArithBot [.eq (B.slotPos (.var c) (.var w)) (.var c), .lt (.var c) B.K]
      (by simp [SigmaB0Form.isArithAtom])
      (fun ρ L h => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
        obtain ⟨h1, h2⟩ := h
        simp only [satLt_iff, satEq_iff, NumTerm.evalLen, K, slotPos] at h1 h2
        omega) (by simp))) ?_
  refine e0Cut (B.slotI bb c (B.slotPos (.var c) (.var w)))
    (e0Lift (Γ := [.lt (.var w) B.mLenN]) (by simp)
      (.bExR bb B.mLenN (.var w) _ (by
        rw [B.slotBody_subst bb c w _ hP hbc hbk hbM]
        exact e0Arith [] (.eq (B.slotPos (.var c) (.var w)) (B.slotPos (.var c) (.var w)))
          (fun _ h => by cases h) rfl (fun _ _ _ => by simp [satArithAtom]) (fun _ h => by cases h)
          List.mem_cons_self))) ?_
  have hZ1 : V0ExtProof (B.slotIZ Z₀ bb c (B.slotPos (.var c) (.var w)) :: [.lt (.var w) B.mLenN])
      [.mem (.var w) Z₀] := by
    refine .bExL bb z B.mLenN _ ⟨hz1, ?_, ?_, fun δ hδ => by
      rw [List.mem_singleton.mp hδ]; simp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega⟩ ?_
    · simp only [SigmaB0Form.maxVar, slotPos, K, NumTerm.maxVar]; omega
    · intro γ hγ
      rw [List.mem_singleton.mp hγ]
      simp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
    rw [B.slotBodyZ_subst Z₀ bb c z _ hP hbc hbk hbM]
    refine e0Cut (.eq (B.slotPos (.var c) (.var w)) (B.slotPos (.var c) (.var z)))
      (e0Lift (Γ := [.and (.eq (B.slotPos (.var c) (.var w)) (B.slotPos (.var c) (.var z)))
        (.mem (.var z) Z₀)]) (by simp) (.andL₁ _ _ (.ax _))) ?_
    refine e0Cut (.mem (.var z) Z₀)
      (e0Lift (Γ := [.and (.eq (B.slotPos (.var c) (.var w)) (B.slotPos (.var c) (.var z)))
        (.mem (.var z) Z₀)]) (by simp) (.andL₂ _ _ (.ax _))) ?_
    refine e0Cut (.eq (.var z) (.var w))
      (e0Arith [.eq (B.slotPos (.var c) (.var w)) (B.slotPos (.var c) (.var z))] _
        (by simp [SigmaB0Form.isArithAtom]) rfl
        (fun ρ L h => by
          have h1 := h _ List.mem_cons_self
          simp only [satLt_iff, satEq_iff, NumTerm.evalLen, K, slotPos] at h1 ⊢
          omega) (by simp) List.mem_cons_self) ?_
    exact e0Lift (by simp) (.basicMemCong (.var z) (.var w) Z₀)
  have hZ2 : V0ExtProof (.mem (.var w) Z₀ :: [.lt (.var w) B.mLenN])
      [B.slotIZ Z₀ bb c (B.slotPos (.var c) (.var w))] :=
    e0Lift (Γ := [.lt (.var w) B.mLenN, .mem (.var w) Z₀]) (by simp)
      (.bExR bb B.mLenN (.var w) _ (by
        rw [B.slotBodyZ_subst Z₀ bb c w _ hP hbc hbk hbM]
        exact .andR _ _
          (e0Arith [] (.eq (B.slotPos (.var c) (.var w)) (B.slotPos (.var c) (.var w)))
            (fun _ h => by cases h) rfl (fun _ _ _ => by simp [satArithAtom]) (fun _ h => by cases h)
            List.mem_cons_self)
          (.ax _)))
  exact e0Lift (by simp [instE])
    (v0SpecE_wit (.mem (B.slotPos (.var c) (.var w)) Y₁) (.mem (B.slotPos (.var c) (.var w)) Y₂)
      (.eq (B.slotPos (.var c) (.var w)) (.var c)) (B.slotIZ Z₀ bb c (B.slotPos (.var c) (.var w)))
      (B.slotI bb c (B.slotPos (.var c) (.var w))) (.mem (.var w) Z₀) [.lt (.var w) B.mLenN] hZ1 hZ2)

private theorem substNumRaw_iff (x : Nat) (s : NumTerm) (a b : SigmaB0Form) :
    (a.iff b).substNumRaw x s = (a.substNumRaw x s).iff (b.substNumRaw x s) := rfl

private def viS0InstCap {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula} (x : Nat)
    (b s : NumTerm) (φ : SigmaB0Form) (hsS : ∀ Z, s.hasStrVar Z = false)
    (hxφ : b0HasBoundNum x φ = false)
    (hcap : ∀ v, numHasNumVar v s = true → b0HasBoundNum v φ = false)
    (hmem : SOFormula.s0 (.bAll x b φ) ∈ Γ) (hlt : ViProof i L Γ [.s0 (.lt s b)])
    (h : ViProof i L (.s0 (φ.substNumRaw x s) :: Γ) Δ) : ViProof i L Γ Δ :=
  viCut1 (.s0 (φ.substNumRaw x s)) (rank_s0 _)
    (viFront _ hmem (.s0LiftL (S0Lift.bAll x b φ) (viBAllElim x b s (.s0 φ) hlt
      (viS0SubstNumPair Γ x s hsS φ hxφ hcap).1))) h

private def viIffStep {i : Nat} {L : List (Nat × NumTerm)} {Γ : List SOFormula} (a b : SOFormula)
    (hr : IsSigmaOrPiB (max 1 i) (a.iff b) = true) (h : ViProof i L Γ [a.iff b]) :
    ViProof i L (a :: Γ) [b] :=
  viCut1 _ hr (viStructL (fun _ h => List.mem_cons_of_mem _ h) h)
    (viStructL (fun γ hγ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ ⊢
      rcases hγ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)) (viIffL₁ _ _))

private theorem instE_cap (B : BatchLayout) (Y₁ Y₂ Z₀ p bb c : Nat) (s : NumTerm)
    (hbs : numHasNumVar bb s = false) (hpb : p ≠ bb) :
    b0HasBoundNum p (B.instE Y₁ Y₂ Z₀ bb c (.var p)) = false ∧
      ∀ v, numHasNumVar v s = true → b0HasBoundNum v (B.instE Y₁ Y₂ Z₀ bb c (.var p)) = false :=
  ⟨B.instE_bound _ _ _ _ _ _ _ hpb, fun v hv => B.instE_bound _ _ _ _ _ _ _ (by
    rintro rfl
    rw [hbs] at hv
    exact Bool.false_ne_true hv)⟩

/-- Fresh-variable bit fact for a slot `j₃ < c` outside the new slot. -/
private def vi_bitFact_out (B : BatchLayout) (hV : B.Valid) {i : Nat} (Y₁ Y₂ Z₀ p bb c j₃ v : Nat)
    (hcc : B.cVar ≤ c) (hcp : c < p) (hpb : p < bb) (hbj : bb < j₃) (hjv : j₃ < v) :
    ViProof (i + 1) [] [.s0 (.bAll p B.lenY (B.instE Y₁ Y₂ Z₀ bb c (.var p))),
      .s0 (.lt (.var j₃) (.var c)), .s0 (.lt (.var c) B.K)]
      [.s0 (.bAll v B.mLenN ((SigmaB0Form.mem (B.slotPos (.var j₃) (.var v)) Y₁).iff
        (.mem (B.slotPos (.var j₃) (.var v)) Y₂)))] := by
  obtain ⟨hkc, hjc, _, _, _, _, _, _, hnk, hkj, _, _⟩ := B.var_order
  have hMv := B.mLenN_maxVar_le
  have hLY := B.lenY_maxVar_lt
  refine .s0LiftR (S0Lift.bAll _ _ _) ?_
  refine .bAllR v (v + 1) B.mLenN _ ?_ rfl ?_ ?_
  · repeat (first | rfl | refine allSigmaOrPiB_cons (rank_s0 _) ?_)
  · refine ⟨(fun _ h => by cases h), by omega, ?_, ?_, fun _ h => by cases h⟩
    · simp only [SOFormula.maxNumVar, SigmaB0Form.maxVar, SigmaB0Form.iff, SigmaB0Form.imp, slotPos, K,
        NumTerm.maxVar]
      omega
    · intro γ hγ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
      rcases hγ with rfl | rfl | rfl
      · simp only [SOFormula.maxNumVar, SigmaB0Form.maxVar, instE, slotI, slotIZ, SigmaB0Form.iff,
          SigmaB0Form.imp, slotPos, K, NumTerm.maxVar]
        omega
      · simp only [SOFormula.maxNumVar, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
      · simp only [SOFormula.maxNumVar, SigmaB0Form.maxVar, NumTerm.maxVar, K]; omega
  show ViProof _ _ _ [.s0 (SigmaB0Form.substNum v (.var (v + 1)) _)]
  rw [b0NoBinders_substNum_eq_raw' _ _ _ (by simp [B0NoBinders, SigmaB0Form.iff, SigmaB0Form.imp])]
  simp only [substNumRaw_iff, SigmaB0Form.substNumRaw,
    B.slotPos_substNum j₃ v _ (by omega) (by omega) (by omega)]
  have hcapP := B.instE_cap Y₁ Y₂ Z₀ p bb c (B.slotPos (.var j₃) (.var (v + 1)))
    (B.slotPos_noVar j₃ (v + 1) bb (by omega) (by omega) (by omega) (by omega)) (by omega)
  refine viS0InstCap p B.lenY (B.slotPos (.var j₃) (.var (v + 1))) _
    (B.slotPos_hasStrVar hV _ (fun _ => rfl) _ (fun _ => rfl)) hcapP.1 hcapP.2 (by simp)
    (viArithImp [.lt (.var (v + 1)) B.mLenN, .lt (.var j₃) (.var c), .lt (.var c) B.K]
      (.lt (B.slotPos (.var j₃) (.var (v + 1))) B.lenY) (by simp [SigmaB0Form.isArithAtom]) rfl
      (fun ρ L' h => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
        obtain ⟨h1, h2, h3⟩ := h
        simp only [satLt_iff, satEq_iff, NumTerm.evalLen, K, lenY, slotPos] at h1 h2 h3 ⊢
        have := slot_lt_aux _ _ _ _ (Nat.lt_trans h2 h3) h1
        omega) (by simp) (by simp)) ?_
  rw [B.instE_subst Y₁ Y₂ Z₀ p bb c (by omega) (by omega) (by omega) (by omega)]
  exact viV0Ext (Γ := B.instE Y₁ Y₂ Z₀ bb c (B.slotPos (.var j₃) (.var (v + 1))) ::
      [.lt (.var (v + 1)) B.mLenN, .lt (.var j₃) (.var c), .lt (.var c) B.K])
    (Δ := [(SigmaB0Form.mem (B.slotPos (.var j₃) (.var (v + 1))) Y₁).iff
      (.mem (B.slotPos (.var j₃) (.var (v + 1))) Y₂)])
    (B.v0OutCore Y₁ Y₂ Z₀ bb c (v + 2) _ _ (by simp [SigmaB0Form.isArithAtom])
      (B.slotPos_noVar j₃ (v + 1) bb (by omega) (by omega) (by omega) (by omega)) (by omega)
      (by omega) (by omega)
      ⟨by omega, by simp only [slotPos, K, NumTerm.maxVar]; omega, by omega, by omega, by omega,
        fun γ hγ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
          rcases hγ with rfl | rfl | rfl <;>
            simp only [SigmaB0Form.maxVar, NumTerm.maxVar, K] <;> omega⟩
      (fun ρ L' h he => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
        obtain ⟨_, _, h3⟩ := h
        simp only [satLt_iff, satEq_iff, NumTerm.evalLen, K, slotPos] at h3 he
        omega)
      (fun ρ L' h hz he => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
        obtain ⟨h1, h2, _⟩ := h
        simp only [satLt_iff, satEq_iff, NumTerm.evalLen, K, slotPos] at h1 h2 hz he
        have := slot_lt_aux _ _ _ _ h2 h1
        omega))
    (by simp) (by simp)

/-- Fresh-variable bit fact for the new slot `c`, linking `Y₂` to the witness string `Z₀`. -/
private def vi_bitFact_in (B : BatchLayout) (hV : B.Valid) {i : Nat} (Y₁ Y₂ Z₀ p bb c v : Nat)
    (hcc : B.cVar ≤ c) (hcp : c < p) (hpb : p < bb) (hbv : bb < v) :
    ViProof (i + 1) [] [.s0 (.bAll p B.lenY (B.instE Y₁ Y₂ Z₀ bb c (.var p))),
      .s0 (.lt (.var c) B.K)]
      [.s0 (.bAll v B.mLenN ((SigmaB0Form.mem (.var v) Z₀).iff
        (.mem (B.slotPos (.var c) (.var v)) Y₂)))] := by
  obtain ⟨hkc, hjc, _, _, _, _, _, _, hnk, hkj, _, _⟩ := B.var_order
  have hMv := B.mLenN_maxVar_le
  have hLY := B.lenY_maxVar_lt
  refine .s0LiftR (S0Lift.bAll _ _ _) ?_
  refine .bAllR v (v + 1) B.mLenN _ ?_ rfl ?_ ?_
  · repeat (first | rfl | refine allSigmaOrPiB_cons (rank_s0 _) ?_)
  · refine ⟨(fun _ h => by cases h), by omega, ?_, ?_, fun _ h => by cases h⟩
    · simp only [SOFormula.maxNumVar, SigmaB0Form.maxVar, SigmaB0Form.iff, SigmaB0Form.imp, slotPos, K,
        NumTerm.maxVar]
      omega
    · intro γ hγ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
      rcases hγ with rfl | rfl
      · simp only [SOFormula.maxNumVar, SigmaB0Form.maxVar, instE, slotI, slotIZ, SigmaB0Form.iff,
          SigmaB0Form.imp, slotPos, K, NumTerm.maxVar]
        omega
      · simp only [SOFormula.maxNumVar, SigmaB0Form.maxVar, NumTerm.maxVar, K]; omega
  show ViProof _ _ _ [.s0 (SigmaB0Form.substNum v (.var (v + 1)) _)]
  rw [b0NoBinders_substNum_eq_raw' _ _ _ (by simp [B0NoBinders, SigmaB0Form.iff, SigmaB0Form.imp])]
  simp only [substNumRaw_iff, SigmaB0Form.substNumRaw,
    B.slotPos_substNum c v _ (by omega) (by omega) (by omega)]
  simp only [NumTerm.substNum, ↓reduceIte]
  have hcapP := B.instE_cap Y₁ Y₂ Z₀ p bb c (B.slotPos (.var c) (.var (v + 1)))
    (B.slotPos_noVar c (v + 1) bb (by omega) (by omega) (by omega) (by omega)) (by omega)
  refine viS0InstCap p B.lenY (B.slotPos (.var c) (.var (v + 1))) _
    (B.slotPos_hasStrVar hV _ (fun _ => rfl) _ (fun _ => rfl)) hcapP.1 hcapP.2 (by simp)
    (viArithImp [.lt (.var (v + 1)) B.mLenN, .lt (.var c) B.K]
      (.lt (B.slotPos (.var c) (.var (v + 1))) B.lenY) (by simp [SigmaB0Form.isArithAtom]) rfl
      (fun ρ L' h => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
        obtain ⟨h1, h2⟩ := h
        simp only [satLt_iff, satEq_iff, NumTerm.evalLen, K, lenY, slotPos] at h1 h2 ⊢
        have := slot_lt_aux _ _ _ _ h2 h1
        omega) (by simp) (by simp)) ?_
  rw [B.instE_subst Y₁ Y₂ Z₀ p bb c (by omega) (by omega) (by omega) (by omega)]
  exact viV0Ext (B.v0InCore Y₁ Y₂ Z₀ bb c (v + 1) (v + 2) (by omega) (by omega) (by omega) (by omega)
      ⟨by omega, by omega, by omega, by omega, by omega⟩) (by simp) (by simp)

/-- Induction step, case `∃ Z ≤ M, ψ(x_c, Z)`: extend the table with selector bit `1` at slot `c`
and the witness `Z` in slot `c`. -/
def vi_step_caseEx (B : BatchLayout) (hV : B.Valid) {i : Nat} (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 (i + 1)) Γ₀ = true) (c Y₁ Z₀ Y₂ Z₃ p bb j₃ v : Nat)
    (hcc : B.cVar ≤ c) (hY₁U : B.UVar ≤ Y₁)
    (hZ₀ : Y₁ < Z₀ ∧ lenCtxMaxStrVar L < Z₀ ∧ soListMaxStrVar Γ₀ < Z₀ ∧
      (B.nuC c).maxStrVar < Z₀ ∧ ((B.ψAt (.var B.jVar)).substNum B.jVar (.var c)).maxStrVar < Z₀)
    (hY₂ : Z₀ < Y₂) (hZ₃ : Y₂ < Z₃)
    (hp : c < p ∧ lenCtxMaxNumVar L < p ∧ soListMaxNumVar Γ₀ < p ∧ (B.nuC c).maxNumVar < p)
    (hpb : p < bb) (hbj : bb < j₃) (hjv : j₃ < v) :
    ViProof (i + 1) L (.exStr B.ZVar B.mLenN (B.nuC c) :: B.hypH Y₁ c ::
      .s0 (.lt (.var c) B.K) :: Γ₀) [B.prefTruth (.add (.var c) .one)] := by
  obtain ⟨hY₁₀, hZ₀L, hZ₀Γ, hZ₀ν, hZ₀ψ⟩ := hZ₀
  obtain ⟨hcp, hpL, hpΓ, hpν⟩ := hp
  have hZU := B.ZVar_lt_UVar
  have hYZ := B.YVar_lt_ZVar
  obtain ⟨hkc, hjc, _, _, _, _, _, _, hnk, hkj, _, hnegc⟩ := B.var_order
  have hMv := B.mLenN_maxVar_le
  have hMS : ∀ W, B.mLenN.hasStrVar W = false := B.mLenN_hasStrVar_false hV
  have hLY := B.lenY_maxVar_lt
  have hkbN := B.kernelBody_maxNumVar_lt
  have hkbPi := B.kb_isPiB hi hψ
  have rH : IsSigmaOrPiB (max 1 (i + 1)) (B.hypH Y₁ c) = true := by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact rank_of_isPiB (k := k + 1) (by omega) (by simp [hypH, hkbPi])
  have rW : IsSigmaOrPiB (max 1 (i + 1)) ((B.nuC c).renameStr B.ZVar Z₀) = true :=
    rank_of_isPiB (k := i - 1) (by omega) (by simp [nuC, B.negArmBody_isPiB hψ])
  have rPI : ∀ Y z, IsSigmaOrPiB (max 1 (i + 1)) (B.PI Y z) = true :=
    fun Y z => rank_of_isPiB (k := i - 1) (by omega) (B.PI_isPiB hψ Y z)
  have hHS : ∀ W, Y₁ < W → (B.hypH Y₁ c).hasStrVar W = false :=
    fun W hW => B.hypH_strFresh hV Y₁ W c hY₁U hW
  have hltS : ∀ W, (SOFormula.s0 (.lt (.var c) B.K)).hasFreeStrVar W = false := fun W => by
    simp [SOFormula.hasFreeStrVar, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, K]
  have hc1S : ∀ Z, (NumTerm.add (.var c) .one).hasStrVar Z = false := fun Z => by
    simp [NumTerm.hasStrVar]
  have hνS : ∀ W, Z₀ ≤ W → (B.nuC c).hasStrVar W = false :=
    fun W hW => SOFormula.hasStrVar_of_gt _ (by omega)
  have hWS : ∀ W, Z₀ < W → ((B.nuC c).renameStr B.ZVar Z₀).hasStrVar W = false :=
    fun W hW => soFormula_hasStrVar_renameStr_false _ _ _ (by omega) _ (hνS W (by omega))
  -- open the existential witness `Z₀`
  refine .exStrL B.ZVar Z₀ B.mLenN _ (lenCtx_fresh_of_gt hZ₀L) (hMS _)
    (fun γ hγ => by
      simp only [List.mem_cons] at hγ
      rcases hγ with rfl | rfl | hγ
      · exact SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (hHS Z₀ hY₁₀)
      · exact hltS Z₀
      · exact soList_fresh_of_gt hZ₀Γ γ hγ)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact SOFormula.hasFreeStrVar_false_of_hasStrVar_false _
        (B.prefTruth_strFresh hV _ hc1S Z₀ (by omega)))
    (Or.inr (hνS Z₀ (Nat.le_refl _))) ?_
  have hΓA : AllSigmaOrPiB (max 1 (i + 1)) ((B.nuC c).renameStr B.ZVar Z₀ ::
      B.hypH Y₁ c :: .s0 (.lt (.var c) B.K) :: Γ₀) = true :=
    allSigmaOrPiB_cons rW (allSigmaOrPiB_cons rH (allSigmaOrPiB_cons (rank_s0 _) hΓ₀))
  -- comprehension for the extended table `Y₂`
  have hComp : ViProof (i + 1) ((Z₀, B.mLenN) :: L) ((B.nuC c).renameStr B.ZVar Z₀ ::
      B.hypH Y₁ c :: .s0 (.lt (.var c) B.K) :: Γ₀)
      [.exStr Y₂ B.lenY (.s0 (.bAll p B.lenY (B.instE Y₁ Y₂ Z₀ bb c (.var p))))] :=
    ViProof.comp Y₂ B.lenY _ p (by omega) (B.lenY_strFree hV Y₂) (by
      have h1 : Y₁ ≠ Y₂ := by omega
      have h2 : Z₀ ≠ Y₂ := by omega
      simp [slotI, slotIZ, slotPos, K, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hMS, h1, h2])
  refine viCut1 _ (rank_exStr_s0 _ _ _) hComp ?_
  have hY₂L : ∀ q ∈ (Z₀, B.mLenN) :: L, q.1 ≠ Y₂ ∧ q.2.hasStrVar Y₂ = false := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨by dsimp only; omega, hMS _⟩
    · exact lenCtx_fresh_of_gt (by omega) q hq
  refine .exStrL Y₂ Y₂ B.lenY _ hY₂L (B.lenY_strFree hV Y₂)
    (fun γ hγ => by
      simp only [List.mem_cons] at hγ
      rcases hγ with rfl | rfl | rfl | hγ
      · exact SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (hWS Y₂ hY₂)
      · exact SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (hHS Y₂ (by omega))
      · exact hltS Y₂
      · exact soList_fresh_of_gt (by omega) γ hγ)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact SOFormula.hasFreeStrVar_false_of_hasStrVar_false _
        (B.prefTruth_strFresh hV _ hc1S Y₂ (by omega))) (Or.inl rfl) ?_
  rw [soFormula_renameStr_self Y₂]
  dsimp only [prefTruth]
  have hbY₂ := B.prefBody_strFresh hV _ hc1S Y₂ (by omega)
  refine .exStrRename B.YVar Y₂ B.lenY _ List.mem_cons_self
    (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false _ hbY₂)) ?_
  rw [renameStr_allStr_ne _ _ _ _ _ (by omega : B.ZVar ≠ B.YVar),
    numTerm_renameStr_unused' _ _ _ (hMS _), renameStr_bAll]
  simp only [numTermRenameStr]
  have hkb₂Z : (B.kernelBody.renameStr B.YVar Y₂).hasStrVar Z₃ = false :=
    soFormula_hasStrVar_renameStr_false _ _ _ (by omega) _ (B.kernelBody_strFresh Z₃ (by omega))
  have hkb₁Z : (B.kernelBody.renameStr B.YVar Y₁).hasStrVar Z₃ = false :=
    soFormula_hasStrVar_renameStr_false _ _ _ (by omega) _ (B.kernelBody_strFresh Z₃ (by omega))
  have hZ₃L : ∀ q ∈ (Y₂, B.lenY) :: (Z₀, B.mLenN) :: L, q.1 ≠ Z₃ ∧ q.2.hasStrVar Z₃ = false := by
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hq
    · exact ⟨by dsimp only; omega, B.lenY_strFree hV Z₃⟩
    · exact ⟨by dsimp only; omega, hMS _⟩
    · exact lenCtx_fresh_of_gt (by omega) q hq
  refine .allStrR B.ZVar Z₃ B.mLenN _ hZ₃L (hMS _)
    (fun γ hγ => by
      simp only [List.mem_cons] at hγ
      rcases hγ with rfl | rfl | rfl | rfl | hγ
      · have h1 : Y₁ ≠ Z₃ := by omega
        have h2 : Y₂ ≠ Z₃ := by omega
        have h3 : Z₀ ≠ Z₃ := by omega
        simp [SOFormula.hasFreeStrVar, instE, slotI, slotIZ, slotPos, K, SigmaB0Form.hasStrVar,
          SigmaB0Form.iff, SigmaB0Form.imp, NumTerm.hasStrVar, B.lenY_strFree hV Z₃, hMS, h1, h2, h3]
      · exact SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (hWS Z₃ (by omega))
      · exact SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ (hHS Z₃ (by omega))
      · exact hltS Z₃
      · exact soList_fresh_of_gt (by omega) γ hγ)
    (fun _ h => by cases h)
    (Or.inr (by simp [SOFormula.hasStrVar, hkb₂Z, NumTerm.hasStrVar])) ?_
  rw [renameStr_bAll]
  simp only [numTermRenameStr]
  have hΓB := allSigmaOrPiB_cons (rank_s0 (.bAll p B.lenY (B.instE Y₁ Y₂ Z₀ bb c (.var p)))) hΓA
  have hkb₂N : ((B.kernelBody.renameStr B.YVar Y₂).renameStr B.ZVar Z₃).maxNumVar < j₃ := by
    rw [soFormula_maxNumVar_renameStr', soFormula_maxNumVar_renameStr']; omega
  refine .bAllR B.jVar j₃ _ _ hΓB rfl
    ⟨fun q hq => by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | rfl | hq
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · exact Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hq) (by omega),
     by simp only [NumTerm.maxVar]; omega,
     hkb₂N,
     fun γ hγ => by
      simp only [List.mem_cons] at hγ
      rcases hγ with rfl | rfl | rfl | rfl | hγ
      · simp only [SOFormula.maxNumVar, SigmaB0Form.maxVar, instE, slotI, slotIZ, slotPos, K,
          SigmaB0Form.iff, SigmaB0Form.imp, NumTerm.maxVar]
        omega
      · rw [soFormula_maxNumVar_renameStr']; omega
      · simp only [hypH, SOFormula.maxNumVar, NumTerm.maxVar, soFormula_maxNumVar_renameStr']
        omega
      · simp only [SOFormula.maxNumVar, SigmaB0Form.maxVar, NumTerm.maxVar, K]; omega
      · exact Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ) (by omega),
     fun _ h => by cases h⟩ ?_
  rw [B.kb_inst_eq' Y₂ Z₃ j₃ (by omega)]
  have hbH : (SOFormula.bAll B.jVar (.var c) (B.kernelBody.renameStr B.YVar Y₁)).hasBoundStrVar Z₃ =
      false :=
    SOFormula.hasBoundStrVar_false_of_hasStrVar_false _
      (by simp [SOFormula.hasStrVar, NumTerm.hasStrVar, hkb₁Z])
  have hj₃S : ∀ Z, (NumTerm.var j₃).hasStrVar Z = false := fun _ => rfl
  have hcapJ := B.instE_cap Y₁ Y₂ Z₀ p bb c (.var j₃) (by simp [numHasNumVar]; omega) (by omega)
  have hltJ : ∀ ρ L', satArithAtom ρ L' (.lt (.var j₃) (.var c)) = true →
      satArithAtom ρ L' (.lt (.var c) B.K) = true →
      satArithAtom ρ L' (.lt (.var j₃) B.lenY) = true := by
    intro ρ L' h1 h2
    simp only [satLt_iff, satEq_iff, NumTerm.evalLen, K, lenY] at h1 h2 ⊢
    omega
  have hselOut : V0ExtProof [B.instE Y₁ Y₂ Z₀ bb c (.var j₃), .lt (.var j₃) (.var c),
      .lt (.var c) B.K] [(SigmaB0Form.mem (.var j₃) Y₁).iff (.mem (.var j₃) Y₂)] :=
    B.v0OutCore Y₁ Y₂ Z₀ bb c (v + 1) (.var j₃) _ (by simp [SigmaB0Form.isArithAtom])
      (by simp [numHasNumVar]; omega) (by omega) (by omega) (by omega)
      ⟨by omega, by simp only [NumTerm.maxVar]; omega, by omega, by omega, by omega,
        fun γ hγ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
          rcases hγ with rfl | rfl <;> simp only [SigmaB0Form.maxVar, NumTerm.maxVar, K] <;> omega⟩
      (fun ρ L' h he => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
        obtain ⟨h1, _⟩ := h
        simp only [satLt_iff, satEq_iff, NumTerm.evalLen] at h1 he
        omega)
      (fun ρ L' h _ he => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
        obtain ⟨h1, h2⟩ := h
        simp only [satLt_iff, satEq_iff, NumTerm.evalLen, K, slotPos] at h1 h2 he
        omega)
  refine .andR _ _ (.impR _ _ ?_) (.impR _ _ ?_)
  · -- positive arm
    refine viSplitLtSucc (.var j₃) (.var c) (by simp) ?_ ?_
    · refine viS0InstCap p B.lenY (.var j₃) _ hj₃S hcapJ.1 hcapJ.2 (by simp)
        (viArithImp [.lt (.var j₃) (.var c), .lt (.var c) B.K] (.lt (.var j₃) B.lenY)
          (by simp [SigmaB0Form.isArithAtom]) rfl
          (fun ρ L' h => hltJ ρ L' (h (.lt (.var j₃) (.var c)) (by simp))
            (h (.lt (.var c) B.K) (by simp))) (by simp) (by simp)) ?_
      rw [B.instE_subst Y₁ Y₂ Z₀ p bb c (by omega) (by omega) (by omega) (by omega)]
      refine viCut1 (.s0 (.mem (.var j₃) Y₁)) (rank_s0 _)
        (viV0Ext (Γ := [B.instE Y₁ Y₂ Z₀ bb c (.var j₃), .lt (.var j₃) (.var c), .lt (.var c) B.K,
          .mem (.var j₃) Y₂]) (Δ := [.mem (.var j₃) Y₁])
          (e0Cut ((SigmaB0Form.mem (.var j₃) Y₁).iff (.mem (.var j₃) Y₂)) (e0Lift (by simp) hselOut)
            (e0Lift (by simp) (e0IffMPR (.mem (.var j₃) Y₁) (.mem (.var j₃) Y₂))))
          (by simp) (by simp)) ?_
      refine viCut1 (.s0 (.bAll v B.mLenN ((SigmaB0Form.mem (B.slotPos (.var j₃) (.var v)) Y₁).iff
          (.mem (B.slotPos (.var j₃) (.var v)) Y₂)))) (rank_s0 _)
          (viStruct (fun _ h => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
              rcases h with rfl | rfl | rfl <;> simp)
            (fun _ h => h) (viWeakLenPrefix _ (B.vi_bitFact_out hV Y₁ Y₂ Z₀ p bb c j₃ v hcc hcp hpb hbj hjv)))
          ?_
      refine viCut1 (B.PI Y₁ j₃) (rPI _ _) ?_ ?_
      · refine viFront (B.hypH Y₁ c) (by simp) ?_
        refine .allStrRename B.ZVar Z₃ B.mLenN _ (by simp) (Or.inr hbH) ?_
        rw [renameStr_bAll]
        simp only [numTermRenameStr]
        refine viBAllElim B.jVar (.var c) (.var j₃) _ (viAxMem _ (by simp)) ?_
        rw [B.kb_inst_eq' Y₁ Z₃ j₃ (by omega)]
        exact .andL _ _ (.impL _ _ (viAxMemR _ (by simp)) (viAxMem _ List.mem_cons_self))
      · refine B.viPosTransport hV hi hψ _ _ ?_ Y₁ Y₂ j₃ hY₁U (by omega) (by omega) ?_
        · repeat (first | exact hΓ₀ | refine allSigmaOrPiB_cons (rank_s0 _) ?_ |
            refine allSigmaOrPiB_cons rW ?_ | refine allSigmaOrPiB_cons rH ?_)
        · intro s
          refine viS0Inst v B.mLenN s ((SigmaB0Form.mem (B.slotPos (.var j₃) (.var v)) Y₁).iff
              (.mem (B.slotPos (.var j₃) (.var v)) Y₂))
            (by simp [B0NoBinders, SigmaB0Form.iff, SigmaB0Form.imp])
            (by simp) (viAxMem _ List.mem_cons_self) ?_
          simp only [substNumRaw_iff, SigmaB0Form.substNumRaw,
            B.slotPos_substNum j₃ v _ (by omega) (by omega) (by omega)]
          exact viAxMem _ List.mem_cons_self
    · -- `j₃ = c`: use the witness `Z₀`
      have hbitIn := B.vi_bitFact_in hV (i := i) Y₁ Y₂ Z₀ p bb c v hcc hcp hpb (by omega)
      refine viCut1 (.s0 (.bAll v B.mLenN ((SigmaB0Form.mem (.var v) Z₀).iff
          (.mem (B.slotPos (.var c) (.var v)) Y₂)))) (rank_s0 _)
          (viStruct (fun _ h => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
              rcases h with rfl | rfl <;> simp)
            (fun _ h => h) (viWeakLenPrefix _ hbitIn)) ?_
      refine viFront ((B.nuC c).renameStr B.ZVar Z₀) (by simp) ?_
      have hrk : AllSigmaOrPiB (max 1 (i + 1)) (.s0 (.bAll v B.mLenN ((SigmaB0Form.mem (.var v) Z₀).iff
          (.mem (B.slotPos (.var c) (.var v)) Y₂))) :: .s0 (.eq (.var j₃) (.var c)) ::
          .s0 (.mem (.var j₃) Y₂) :: .s0 (.lt (.var j₃) (.add (.var c) .one)) ::
          .s0 (.bAll p B.lenY (B.instE Y₁ Y₂ Z₀ bb c (.var p))) :: (B.nuC c).renameStr B.ZVar Z₀ ::
          B.hypH Y₁ c :: .s0 (.lt (.var c) B.K) :: Γ₀) = true := by
        repeat (first | exact hΓ₀ | refine allSigmaOrPiB_cons (rank_s0 _) ?_ |
          refine allSigmaOrPiB_cons rW ?_ | refine allSigmaOrPiB_cons rH ?_)
      have hψj := B.ψAt_strFresh B.ZVar (by omega)
      have hψjZ₀ : (B.ψAt (.var B.jVar)).hasStrVar Z₀ = false :=
        B.ψAt_strFresh Z₀ (by omega)
      have hnZ₀ : B.negArmBody.hasStrVar Z₀ = false :=
        soFormula_hasStrVar_renameStr_false _ _ _ (by omega) _ hψjZ₀
      have hψcZ₀ : ((B.ψAt (.var B.jVar)).substNum B.jVar (.var c)).hasStrVar Z₀ = false :=
        SOFormula.hasStrVar_of_gt _ hZ₀ψ
      have e1 := toSOCanonSO_renameStr_substNum_comm B.ZVar Z₀ B.jVar c B.negArmBody
        (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false _ (hνS Z₀ (Nat.le_refl _))))
        (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false _ hnZ₀))
      have e2 : B.negArmBody.renameStr B.ZVar Z₀ = (B.ψAt (.var B.jVar)).renameStr 1 Z₀ :=
        soFormula_renameStr_trans 1 B.ZVar Z₀ _ hψj
      have e3 := toSOCanonSO_renameStr_substNum_comm 1 Z₀ B.jVar c (B.ψAt (.var B.jVar))
        (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false _ hψcZ₀))
        (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false _ hψjZ₀))
      rw [e2] at e1
      have hψPi : ∀ t, IsPiB (i - 1) (B.ψAt t) = true := fun t => by simp [ψAt, hψ]
      have rψc : IsSigmaOrPiB (max 1 (i + 1)) ((B.ψAt (.var B.jVar)).substNum B.jVar (.var c)) =
          true := rank_of_isPiB (k := i - 1) (by omega) (by simp [hψPi])
      have hc0 : c ≠ 0 := by omega
      refine viChain _ (((B.ψAt (.var B.jVar)).substNum B.jVar (.var c)).renameStr 1 Z₀) _
        (by simpa using rψc) (viCanonHead _ _ rW (e1.trans e3.symm)) ?_
      refine viChain _ (((B.ψAt (.var B.jVar)).substNum B.jVar (.var c)).substStr 1
        (extStrDef Z₀ B.mLenN)) _ (rank_of_isPiB (k := i - 1) (by omega) (by simp [hψPi]))
        ((vi_renameStr_to_substStr_pair 1 Z₀ (extStrDef Z₀ B.mLenN) _ hrk
          (.lenAx Z₀ B.mLenN (by simp))
          (fun s => by
            show ViProof _ _ _ [.s0 ((SigmaB0Form.mem s Z₀).iff
              ((SigmaB0Form.mem (.var 0) Z₀).substNum 0 s))]
            rw [b0NoBinders_substNum_eq_raw' 0 s (.mem (.var 0) Z₀) trivial]
            simp only [SigmaB0Form.substNumRaw, NumTerm.substNum, ↓reduceIte]
            exact viV0Ext (Γ := []) (Δ := [(SigmaB0Form.mem s Z₀).iff (.mem s Z₀)])
              (e0IffR _ _ (e0Ax _ (by simp)) (e0Ax _ (by simp))) (fun _ h => by cases h) (by simp))
          _ rψc (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false _ hψcZ₀))).1) ?_
      refine viChain _ ((B.ψAt (.var c)).substStr 1 (extStrDef Z₀ B.mLenN)) _
        (rank_of_isPiB (k := i - 1) (by omega) (by simp [hψPi]))
        (viCanonHead _ _ (rank_of_isPiB (k := i - 1) (by omega) (by simp [hψPi]))
          (toSOCanonSO_substStr_congr 1 _ _ _
            (B.ψAt_substNum_canon B.jVar c B.jVar_ne_zero hc0 B.nVar_lt_jVar))) ?_
      refine viChain _ (B.posAt Y₂ (.var c)) _
        (rank_of_isPiB (k := i - 1) (by omega) (B.posAt_isPiB hψ _ _))
        (viIffStep _ _ (rank_iff_prev hi (by simp [hψPi]) (B.posAt_isPiB hψ _ _))
          (vi_strExtCong 1 (extStrDef Z₀ B.mLenN) (B.wDef Y₂ (.var c)) _ hrk
            (viArithValid [.eq B.mLenN B.mLenN] (fun b hb => by rw [List.mem_singleton.mp hb]; rfl)
              (fun ρ L' => ⟨_, List.mem_singleton_self _, by simp [satArithAtom]⟩)
              (fun b hb => by rw [List.mem_singleton.mp hb]; exact List.mem_singleton_self _))
            (fun s => by
              rw [B.wDef_bit_substNum hV Y₂ c hc0 s]
              show ViProof _ _ _ [.s0 (((SigmaB0Form.mem (.var 0) Z₀).substNum 0 s).iff _)]
              rw [b0NoBinders_substNum_eq_raw' 0 s (.mem (.var 0) Z₀) trivial]
              simp only [SigmaB0Form.substNumRaw, NumTerm.substNum, ↓reduceIte]
              refine viS0Inst v B.mLenN s ((SigmaB0Form.mem (.var v) Z₀).iff
                  (.mem (B.slotPos (.var c) (.var v)) Y₂))
                (by simp [B0NoBinders, SigmaB0Form.iff, SigmaB0Form.imp])
                (by simp) (viAxMem _ List.mem_cons_self) ?_
              simp only [substNumRaw_iff, SigmaB0Form.substNumRaw,
                B.slotPos_substNum c v _ (by omega) (by omega) (by omega)]
              simp only [NumTerm.substNum, ↓reduceIte]
              exact viAxMem _ List.mem_cons_self)
            (B.ψAt (.var c)) (rank_of_isPiB (k := i - 1) (by omega) (hψPi _)))) ?_
      refine viChain _ (B.PI Y₂ c) _ (rPI _ _)
        (viCanonHead _ _ (rank_of_isPiB (k := i - 1) (by omega) (B.posAt_isPiB hψ _ _))
          (B.posArm_inst_canon hV Y₂ c (by omega) hc0).symm) ?_
      have rP' : IsSigmaOrPiB (max 1 (i + 1)) (B.posArm.renameStr B.YVar Y₂) = true :=
        rank_of_isPiB (k := i - 1) (by omega) (by simp [B.posArm_isPiB hψ])
      refine viChain _ ((B.PI Y₂ j₃).substNum j₃ (.var c)) _ (by simpa using rPI Y₂ j₃)
        ((vi_substNum_var_chain_pair _ B.jVar j₃ c _ rP'
          (soHasFreeNum_of_gt' _ _ (by
            rw [soFormula_maxNumVar_renameStr']
            obtain ⟨_, _, _, _, _, _, _, _, _, _, hposc, _⟩ := B.var_order
            omega))).2) ?_
      exact (vi_eq_var_congr_pair j₃ c _ hrk (viAxMem _ (by simp)) _ (rPI _ _)).2
  · -- negative arm
    refine viSplitLtSucc (.var j₃) (.var c) (by simp) ?_ ?_
    · refine viS0InstCap p B.lenY (.var j₃) _ hj₃S hcapJ.1 hcapJ.2 (by simp)
        (viArithImp [.lt (.var j₃) (.var c), .lt (.var c) B.K] (.lt (.var j₃) B.lenY)
          (by simp [SigmaB0Form.isArithAtom]) rfl
          (fun ρ L' h => hltJ ρ L' (h (.lt (.var j₃) (.var c)) (by simp))
            (h (.lt (.var c) B.K) (by simp))) (by simp) (by simp)) ?_
      rw [B.instE_subst Y₁ Y₂ Z₀ p bb c (by omega) (by omega) (by omega) (by omega)]
      refine viCut1 (.s0 (.neg (.mem (.var j₃) Y₁))) (rank_s0 _)
        (viV0Ext (Γ := [B.instE Y₁ Y₂ Z₀ bb c (.var j₃), .lt (.var j₃) (.var c), .lt (.var c) B.K,
          .neg (.mem (.var j₃) Y₂)]) (Δ := [.neg (.mem (.var j₃) Y₁)])
          (e0Cut ((SigmaB0Form.mem (.var j₃) Y₁).iff (.mem (.var j₃) Y₂)) (e0Lift (by simp) hselOut)
            (.negR _ (e0Cut (.mem (.var j₃) Y₂)
              (e0Lift (by simp) (e0IffMP (.mem (.var j₃) Y₁) (.mem (.var j₃) Y₂)))
              (e0Contra (.mem (.var j₃) Y₂) (by simp) (by simp)))))
          (by simp) (by simp)) ?_
      refine viFront (B.hypH Y₁ c) (by simp) ?_
      refine .allStrRename B.ZVar Z₃ B.mLenN _ (by simp) (Or.inr hbH) ?_
      rw [renameStr_bAll]
      simp only [numTermRenameStr]
      refine viBAllElim B.jVar (.var c) (.var j₃) _ (viAxMem _ (by simp)) ?_
      rw [B.kb_inst_eq' Y₁ Z₃ j₃ (by omega)]
      refine .andL _ _ (viFront (.imp (.s0 (.neg (.mem (.var j₃) Y₁))) (.neg (B.NI Z₃ j₃))) (by simp)
        (.impL _ _ (viAxMemR _ (by simp)) (viAxMem _ List.mem_cons_self)))
    · refine viS0InstCap p B.lenY (.var j₃) _ hj₃S hcapJ.1 hcapJ.2 (by simp)
        (viArithImp [.eq (.var j₃) (.var c), .lt (.var c) B.K] (.lt (.var j₃) B.lenY)
          (by simp [SigmaB0Form.isArithAtom]) rfl
          (fun ρ L' h => by
            simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
            obtain ⟨h1, h2⟩ := h
            simp only [satLt_iff, satEq_iff, NumTerm.evalLen, K, lenY] at h1 h2 ⊢
            omega) (by simp) (by simp)) ?_
      rw [B.instE_subst Y₁ Y₂ Z₀ p bb c (by omega) (by omega) (by omega) (by omega)]
      exact viV0Ext (Γ := [B.instE Y₁ Y₂ Z₀ bb c (.var j₃), .eq (.var j₃) (.var c),
          .neg (.mem (.var j₃) Y₂)]) (Δ := [])
        (e0Cut (.mem (.var j₃) Y₂)
          (e0Lift (by simp [instE]) (v0SpecE_selc (.mem (.var j₃) Y₁) (.mem (.var j₃) Y₂)
            (.eq (.var j₃) (.var c)) (B.slotIZ Z₀ bb c (.var j₃)) (B.slotI bb c (.var j₃))))
          (e0Contra (.mem (.var j₃) Y₂) (by simp) (by simp)))
        (by simp) (by simp)

/-! ## Section 7: Induction Step and `V^{i+1} ⊢ BatchTruth` -/

private theorem prefTruth_substNum_canon_gen (B : BatchLayout) (x : Nat) (hx : B.cVar ≤ x)
    (s : NumTerm) (hsS : ∀ Z, s.hasStrVar Z = false) :
    toSOCanonSO (fun _ => none) (fun _ => none) ((B.prefTruth (.var x)).substNum x s) =
      toSOCanonSO (fun _ => none) (fun _ => none) (B.prefTruth s) := by
  obtain ⟨hkc, hjc, _, _, _, _, _, _, hnk, _, _, _⟩ := B.var_order
  have hmL : B.mLenN.maxVar < x := Nat.lt_of_le_of_lt B.mLenN_maxVar_le (by omega)
  have hlenY : B.lenY.substNum x s = B.lenY :=
    numTerm_substNum_unused_eq' x s B.lenY (numHasNumVar_of_gt' x B.lenY (by
      dsimp only [lenY, K, NumTerm.maxVar]; omega))
  have hlenM : B.mLenN.substNum x s = B.mLenN :=
    numTerm_substNum_unused_eq' x s B.mLenN (numHasNumVar_of_gt' x B.mLenN hmL)
  have hbAll := toSOCanonSO_bAll_var_substNum B.jVar x (by omega) s B.kernelBody
    (soHasFreeNum_of_gt' x _ (Nat.lt_of_lt_of_le B.kernelBody_maxNumVar_lt hx))
  dsimp only [prefTruth]
  rw [soSubstNum_exStr _ _ _ _ _ (hsS _), soSubstNum_allStr _ _ _ _ _ (hsS _), hlenY, hlenM]
  simp only [toSOCanonSO, hbAll]

private def prefTruth_pair_gen (B : BatchLayout) {i : Nat} (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula) (x : Nat)
    (hx : B.cVar ≤ x) (s : NumTerm) (hsS : ∀ Z, s.hasStrVar Z = false) :
    ViProof (i + 1) L ((B.prefTruth (.var x)).substNum x s :: Γ₀) [B.prefTruth s] ×
    ViProof (i + 1) L (B.prefTruth s :: Γ₀) [(B.prefTruth (.var x)).substNum x s] :=
  have hcan := B.prefTruth_substNum_canon_gen x hx s hsS
  have h1 : IsSigmaOrPiB (max 1 (i + 1)) ((B.prefTruth (.var x)).substNum x s) = true := by
    rw [isSigmaOrPiB_substNum]; exact B.prefTruth_rank hi hψ _
  ⟨viCanonHead _ _ h1 hcan, viCanonHead _ _ (B.prefTruth_rank hi hψ s) hcan.symm⟩

/-- Induction step: `c < K, prefTruth c ⊢ prefTruth (c + 1)` in `V^{i+1}`. -/
def vi_prefTruth_step (B : BatchLayout) (hV : B.Valid) {i : Nat} (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 (i + 1)) Γ₀ = true) (c : Nat) (hcc : B.cVar ≤ c) :
    ViProof (i + 1) L (.s0 (.lt (.var c) B.K) :: B.prefTruth (.var c) :: Γ₀)
      [B.prefTruth (.add (.var c) .one)] := by
  have hZU := B.ZVar_lt_UVar
  have hYZ := B.YVar_lt_ZVar
  have hMS : ∀ W, B.mLenN.hasStrVar W = false := B.mLenN_hasStrVar_false hV
  have hc1S : ∀ Z, (NumTerm.add (.var c) .one).hasStrVar Z = false := fun Z => by
    simp [NumTerm.hasStrVar]
  have hcS : ∀ Z, (NumTerm.var c).hasStrVar Z = false := fun _ => rfl
  have hνPi : IsPiB (i - 1) (B.nuC c) = true := by simp [nuC, B.negArmBody_isPiB hψ]
  refine viStructL (Γ₁ := B.prefTruth (.var c) :: .s0 (.lt (.var c) B.K) :: Γ₀) (fun γ hγ => by
    simp only [List.mem_cons] at hγ ⊢
    tauto) ?_
  have hY₁L : ∀ q ∈ L, q.1 ≠ max (max (lenCtxMaxStrVar L) (soListMaxStrVar Γ₀)) B.UVar + 1 ∧
      q.2.hasStrVar (max (max (lenCtxMaxStrVar L) (soListMaxStrVar Γ₀)) B.UVar + 1) = false :=
    lenCtx_fresh_of_gt (by omega)
  refine .exStrL B.YVar (max (max (lenCtxMaxStrVar L) (soListMaxStrVar Γ₀)) B.UVar + 1) B.lenY _
    hY₁L (B.lenY_strFree hV _)
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | hγ
      · simp [SOFormula.hasFreeStrVar, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, K]
      · exact soList_fresh_of_gt (by omega) γ hγ)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact SOFormula.hasFreeStrVar_false_of_hasStrVar_false _
        (B.prefTruth_strFresh hV _ hc1S _ (by omega)))
    (Or.inr (B.prefBody_strFresh hV _ hcS _ (by omega))) ?_
  rw [renameStr_allStr_ne _ _ _ _ _ (by omega : B.ZVar ≠ B.YVar),
    numTerm_renameStr_unused' _ _ _ (hMS _), renameStr_bAll]
  simp only [numTermRenameStr]
  generalize hY₁ : max (max (lenCtxMaxStrVar L) (soListMaxStrVar Γ₀)) B.UVar + 1 = Y₁
  have hY₁U : B.UVar ≤ Y₁ := by omega
  show ViProof _ _ (B.hypH Y₁ c :: _) _
  -- excluded middle on `∃ Z ≤ M, ψ(x_c, Z)`
  have rEx : IsSigmaOrPiB (max 1 (i + 1)) (.exStr B.ZVar B.mLenN (B.nuC c)) = true := by
    have h := (pi_prev_facts hi hνPi).2
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact rank_of_isSigmaB (k := k + 1) (by omega) (by simp [h])
  have rAl : IsSigmaOrPiB (max 1 (i + 1)) (.allStr B.ZVar B.mLenN (.neg (B.nuC c))) = true := by
    have h := (pi_prev_facts hi hνPi).2
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact rank_of_isPiB (k := k + 1) (by omega) (by simp [h])
  have hS : lenCtxMaxStrVar ((Y₁, B.lenY) :: L) < max (max (lenCtxMaxStrVar ((Y₁, B.lenY) :: L))
      (soListMaxStrVar Γ₀)) (max (B.nuC c).maxStrVar
      ((B.ψAt (.var B.jVar)).substNum B.jVar (.var c)).maxStrVar) + 1 := by omega
  have hY₁S : Y₁ ≤ lenCtxMaxStrVar ((Y₁, B.lenY) :: L) := by
    simp only [lenCtxMaxStrVar]; omega
  generalize hSdef : max (max (lenCtxMaxStrVar ((Y₁, B.lenY) :: L)) (soListMaxStrVar Γ₀))
    (max (B.nuC c).maxStrVar ((B.ψAt (.var B.jVar)).substNum B.jVar (.var c)).maxStrVar) + 1 = S
    at hS
  generalize hPdef : max (max (lenCtxMaxNumVar ((Y₁, B.lenY) :: L)) (soListMaxNumVar Γ₀))
    (max c (B.nuC c).maxNumVar) + 1 = P
  refine .cut (.exStr B.ZVar B.mLenN (B.nuC c)) rEx ?_ ?_
  · refine .cut (.allStr B.ZVar B.mLenN (.neg (B.nuC c))) rAl
      (viStruct (fun _ h => by cases h) (fun δ hδ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ ⊢
          tauto) (viStrEMClosed _ B.ZVar B.mLenN (B.nuC c))) ?_
    exact viStructR (fun δ hδ => List.mem_cons_of_mem _ hδ)
      (B.vi_step_caseAll hV hi hψ _ Γ₀ hΓ₀ c Y₁ S (S + 1) P (P + 1) hcc hY₁U
        ⟨by omega, by omega, by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega, by omega⟩
        (by omega))
  · exact B.vi_step_caseEx hV hi hψ _ Γ₀ hΓ₀ c Y₁ S (S + 1) (S + 2) P (P + 1) (P + 2) (P + 3) hcc hY₁U
      ⟨by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega)

/-- **`V^{i+1}` proves batch truth.** For a `Π^B_{i-1}` kernel (`i ≥ 1`), `V^{i+1}` derives the
`Σ^B_{i+1}` batch-truth sentence by `Σ^B_{i+1}`-induction on the prefix length. -/
def vi_succ_proves_batchTruth (B : BatchLayout) (hV : B.Valid) {i : Nat} (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 (i + 1)) Γ₀ = true) :
    ViProof (i + 1) L Γ₀ [B.batchTruth] := by
  obtain ⟨hkc, _, _, _, _, _, _, _, _, _, _, _⟩ := B.var_order
  generalize hx : max B.cVar (max (lenCtxMaxNumVar L) (soListMaxNumVar Γ₀) + 1) = x
  have hxc : B.cVar ≤ x := by omega
  have hzS : ∀ Z, NumTerm.zero.hasStrVar Z = false := fun _ => rfl
  have hKS : ∀ Z, B.K.hasStrVar Z = false := fun _ => rfl
  have hind : ViProof (i + 1) L Γ₀ [(B.prefTruth (.var x)).substNum x B.K] :=
    .ind x B.K (B.prefTruth (.var x)) (B.prefTruth_isSigmaB hi hψ _) hΓ₀ rfl
      ⟨fun q hq => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hq) (by omega),
        by simp only [K, NumTerm.maxVar]; omega,
        fun γ hγ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ) (by omega),
        fun _ h => by cases h⟩
      (viCut1 _ (B.prefTruth_rank hi hψ _) (B.vi_prefTruth_zero hV L Γ₀ hΓ₀)
        (B.prefTruth_pair_gen hi hψ L Γ₀ x hxc .zero hzS).2)
      (viCut1 _ (B.prefTruth_rank hi hψ _) (B.vi_prefTruth_step hV hi hψ L Γ₀ hΓ₀ x hxc)
        (B.prefTruth_pair_gen hi hψ L _ x hxc _ (fun Z => by simp [NumTerm.hasStrVar])).2)
  exact viCut1 _ (by rw [isSigmaOrPiB_substNum]; exact B.prefTruth_rank hi hψ _) hind
    (B.prefTruth_pair_gen hi hψ L Γ₀ x hxc B.K hKS).1

end BatchLayout

end PNP.SecondOrderPHHierarchy
