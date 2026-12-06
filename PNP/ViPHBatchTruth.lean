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

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge

namespace BatchLayout

private theorem no_mem {α} {a : α} (h : a ∈ ([] : List α)) : False := by cases h
private theorem mem_sing {α} {a b : α} (h : a ∈ [b]) : a = b := List.mem_singleton.mp h
private theorem mem2_or {α} {a b c : α} (h : a ∈ [b, c]) : a = b ∨ a = c := by
  rcases List.mem_cons.mp h with rfl | h; exact .inl rfl; exact .inr (mem_sing h)
private theorem m0 {α} {a : α} {xs : List α} : a ∈ a :: xs := .head _
private theorem m1 {α} {a b : α} {xs : List α} : a ∈ b :: a :: xs := .tail _ m0
private theorem m2 {α} {a b c : α} {xs : List α} : a ∈ b :: c :: a :: xs := .tail _ m1
private theorem m3 {α} {a b c d : α} {xs : List α} : a ∈ b :: c :: d :: a :: xs := .tail _ m2
private theorem m4 {α} {a b c d e : α} {xs : List α} : a ∈ b :: c :: d :: e :: a :: xs := .tail _ m3
private theorem m6 {α} {a b c d e f g : α} {xs : List α} :
    a ∈ b :: c :: d :: e :: f :: g :: a :: xs := .tail _ (.tail _ m4)
private theorem m7 {α} {a b c d e f g h : α} {xs : List α} :
    a ∈ b :: c :: d :: e :: f :: g :: h :: a :: xs := .tail _ m6
private theorem ball_nil {α} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  fun _ h => (no_mem h).elim
private theorem sub1 {α} {a : α} {xs : List α} (ha : a ∈ xs) : ∀ x ∈ [a], x ∈ xs :=
  fun _ hx => mem_sing hx ▸ ha
private theorem sub2 {α} {a b : α} {xs : List α} (ha : a ∈ xs) (hb : b ∈ xs) :
    ∀ x ∈ [a, b], x ∈ xs := fun _ hx => by rcases mem2_or hx with rfl | rfl <;> assumption
private theorem ball_cons {α} {P : α → Prop} {a : α} {xs : List α} (ha : P a)
    (h : ∀ x ∈ xs, P x) : ∀ x ∈ a :: xs, P x := fun _ hx => by
  rcases List.mem_cons.mp hx with rfl | hx; exact ha; exact h _ hx
private theorem ball_cons2 {α} {P : α → Prop} {a b : α} {xs : List α} (ha : P a) (hb : P b)
    (h : ∀ x ∈ xs, P x) : ∀ x ∈ a :: b :: xs, P x := ball_cons ha (ball_cons hb h)
private theorem ball_cons3 {α} {P : α → Prop} {a b c : α} {xs : List α} (ha : P a) (hb : P b)
    (hc : P c) (h : ∀ x ∈ xs, P x) : ∀ x ∈ a :: b :: c :: xs, P x :=
  ball_cons ha (ball_cons2 hb hc h)
private theorem ball_sing {α} {P : α → Prop} {a : α} (ha : P a) : ∀ x ∈ [a], P x :=
  fun _ hx => mem_sing hx ▸ ha
private theorem free_of_str {φ : SOFormula} {Z : Nat} (h : φ.hasStrVar Z = false) :
    φ.hasFreeStrVar Z = false := SOFormula.hasFreeStrVar_false_of_hasStrVar_false _ h
private theorem bnd_of_str {φ : SOFormula} {Z : Nat} (h : φ.hasStrVar Z = false) :
    φ.hasBoundStrVar Z = false := SOFormula.hasBoundStrVar_false_of_hasStrVar_false _ h

/-! ## Section 1: Prefix-Truth Syntax -/

private theorem numHasNumVar_of_gt' (x : Nat) :
    ∀ t : NumTerm, t.maxVar < x → numHasNumVar x t = false
  | .var y, h => by
      dsimp only [NumTerm.maxVar] at h
      simp only [numHasNumVar, beq_eq_false_iff_ne]; exact Nat.ne_of_lt h
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h | .mul a b, h => by
      dsimp only [NumTerm.maxVar] at h
      simp only [numHasNumVar, Bool.or_eq_false_iff]
      exact ⟨numHasNumVar_of_gt' x a (by omega), numHasNumVar_of_gt' x b (by omega)⟩

private theorem numTerm_substNum_unused_eq' (x : Nat) (s : NumTerm) :
    ∀ t : NumTerm, numHasNumVar x t = false → t.substNum x s = t
  | .var y, h => by
      simp only [numHasNumVar, beq_eq_false_iff_ne] at h
      simp only [NumTerm.substNum, h, ↓reduceIte]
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

private theorem mLenN_maxVar_lt (B : BatchLayout) : B.mLenN.maxVar < B.cVar := by
  obtain ⟨hkc, _, _, _, _, _, _, _, hnk, _, _, _⟩ := B.var_order
  have := B.mLenN_maxVar_le
  omega

private theorem lenY_maxVar_lt (B : BatchLayout) : B.lenY.maxVar < B.cVar := by
  obtain ⟨hkc, _, _, _, _, _, _, _, hnk, _, _, _⟩ := B.var_order
  have := B.mLenN_maxVar_le
  dsimp only [lenY, K, NumTerm.maxVar]; omega

private theorem posArm_isPiB (B : BatchLayout) {k : Nat} (hψ : IsPiB k B.ψ = true) :
    IsPiB k B.posArm = true := by
  simp only [posArm, posAt, ψAt, isPiB_substStr, hψ]

private theorem negArmBody_isPiB (B : BatchLayout) {k : Nat} (hψ : IsPiB k B.ψ = true) :
    IsPiB k B.negArmBody = true := by
  simp only [negArmBody, negAt, ψAt, isPiB_renameStr, isPiB_substStr, hψ]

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
    Bool.and_self]

private theorem prefTruth_rank (B : BatchLayout) {i : Nat} (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) (m : NumTerm) :
    IsSigmaOrPiB (max 1 (i + 1)) (B.prefTruth m) = true := by
  rw [Nat.max_eq_right (by omega : 1 ≤ i + 1)]
  simp only [IsSigmaOrPiB, B.prefTruth_isSigmaB hi hψ m, Bool.true_or]

private theorem soSubstNum_allStr (X x : Nat) (t s : NumTerm) (φ : SOFormula)
    (h : s.hasStrVar X = false) :
    (SOFormula.allStr X t φ).substNum x s = .allStr X (t.substNum x s) (φ.substNum x s) := by
  simp only [SOFormula.substNum, h, Bool.false_eq_true, ↓reduceIte]

private theorem prefTruth_substNum_canon (B : BatchLayout) (x : Nat) (hx : B.cVar ≤ x)
    (s : NumTerm) (hsS : ∀ Z, s.hasStrVar Z = false) (eS : Nat → Option Nat) :
    toSOCanonSO (fun _ => none) eS ((B.prefTruth (.var x)).substNum x s) =
      toSOCanonSO (fun _ => none) eS (B.prefTruth s) := by
  have hmL : B.mLenN.maxVar < x := Nat.lt_of_lt_of_le B.mLenN_maxVar_lt hx
  have hlenY : B.lenY.substNum x s = B.lenY :=
    numTerm_substNum_unused_eq' x s B.lenY
      (numHasNumVar_of_gt' x B.lenY (Nat.lt_of_lt_of_le B.lenY_maxVar_lt hx))
  have hlenM : B.mLenN.substNum x s = B.mLenN :=
    numTerm_substNum_unused_eq' x s B.mLenN (numHasNumVar_of_gt' x B.mLenN hmL)
  have hbAll := toSOCanonSO_bAll_var_substNum B.jVar x
    (Nat.ne_of_lt (Nat.lt_of_lt_of_le B.var_order.2.1 hx)) s B.kernelBody
    (soHasFreeNum_of_gt' x _ (Nat.lt_of_lt_of_le B.kernelBody_maxNumVar_lt hx))
  dsimp only [prefTruth]
  rw [soSubstNum_exStr _ _ _ _ _ (hsS _), soSubstNum_allStr _ _ _ _ _ (hsS _), hlenY, hlenM]
  simp only [toSOCanonSO, hbAll]

/-- Proof-theoretic pair relating `(prefTruth (var c)).substNum c s` and `prefTruth s`. -/
def prefTruth_substNum_pair (B : BatchLayout) {i : Nat} (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (s : NumTerm) (hsS : ∀ Z, s.hasStrVar Z = false) :
    ViProof (i + 1) L ((B.prefTruth (.var B.cVar)).substNum B.cVar s :: Γ₀) [B.prefTruth s] ×
    ViProof (i + 1) L (B.prefTruth s :: Γ₀) [(B.prefTruth (.var B.cVar)).substNum B.cVar s] :=
  have hcan := B.prefTruth_substNum_canon B.cVar (Nat.le_refl _) s hsS (fun _ => none)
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
      have hZS : Z ≠ S := by simp only [NumTerm.hasStrVar, decide_eq_false_iff_not] at h; exact h
      simp only [numTermRenameStr, hZS, ↓reduceIte]
  | .add a b, h | .mul a b, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [numTermRenameStr]
      rw [numTerm_renameStr_unused' S U a h.1, numTerm_renameStr_unused' S U b h.2]

private theorem renameStr_allStr_ne (Y Z W : Nat) (t : NumTerm) (φ : SOFormula) (h : W ≠ Y) :
    (SOFormula.allStr W t φ).renameStr Y Z = .allStr W (numTermRenameStr Y Z t) (φ.renameStr Y Z) := by
  simp only [SOFormula.renameStr, h, ↓reduceIte]

private theorem renameStr_bAll (Y Z x : Nat) (t : NumTerm) (φ : SOFormula) :
    (SOFormula.bAll x t φ).renameStr Y Z = .bAll x (numTermRenameStr Y Z t) (φ.renameStr Y Z) := by
  simp only [SOFormula.renameStr]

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
  simp only [kernelBody, SOFormula.hasStrVar, SigmaB0Form.hasStrVar, NumTerm.hasStrVar,
    hpos, hneg, h1, decide_false, Bool.or_false]

private theorem lenY_strFree (B : BatchLayout) (hV : B.Valid) (Z : Nat) :
    B.lenY.hasStrVar Z = false := by
  simp only [lenY, K, NumTerm.hasStrVar, B.mLenN_hasStrVar_false hV Z, Bool.or_self]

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
    simp only [SOFormula.hasStrVar, hMY, hkbY, h1, decide_false, NumTerm.hasStrVar, Bool.false_or]
  have hPT0 : (B.prefTruth .zero).hasFreeStrVar Y₀ = false := by
    refine free_of_str ?_
    have h1 : B.YVar ≠ Y₀ := by dsimp only [Y₀]; omega
    have h2 : B.ZVar ≠ Y₀ := by dsimp only [Y₀]; omega
    simp only [prefTruth, SOFormula.hasStrVar, B.lenY_strFree hV Y₀, hMY, hkbY, h1, h2,
      decide_false, NumTerm.hasStrVar, Bool.false_or]
  have hComp : ViProof (i + 1) L Γ₀ [.exStr Y₀ B.lenY (.s0 spec)] :=
    ViProof.comp Y₀ B.lenY (.const false) x hxY (B.lenY_strFree hV Y₀) rfl
  refine viCut1 _ (rank_exStr_s0 Y₀ B.lenY spec) hComp ?_
  refine .exStrL Y₀ Y₀ B.lenY (.s0 spec) hY₀L (B.lenY_strFree hV Y₀) hY₀Γ₀
    (ball_sing hPT0) (Or.inl rfl) ?_
  rw [soFormula_renameStr_self Y₀ (.s0 spec)]
  refine .exStrRename B.YVar Y₀ B.lenY _ m0
    (Or.inr (bnd_of_str hbodyY)) ?_
  have hZY : B.ZVar ≠ B.YVar := by omega
  rw [renameStr_allStr_ne _ _ _ _ _ hZY, numTerm_renameStr_unused' _ _ _ (hMY _), renameStr_bAll]
  have hZ₀L1 : ∀ p ∈ L₁, p.1 ≠ Z₀ ∧ p.2.hasStrVar Z₀ = false :=
    lenCtx_fresh_of_all_str_false hY₀L (by dsimp only [Z₀]; omega) (B.lenY_strFree hV)
      (lenCtx_fresh_of_gt (by dsimp only [Z₀, Y₀]; omega))
  have hZ₀Γ₁ : ∀ γ ∈ Γ₁, γ.hasFreeStrVar Z₀ = false :=
    ball_cons (by
      have hne : Y₀ ≠ Z₀ := by dsimp only [Z₀]; omega
      simp only [spec, SOFormula.hasFreeStrVar, SigmaB0Form.hasStrVar, SigmaB0Form.iff,
        SigmaB0Form.imp, B.lenY_strFree hV Z₀, hne, decide_false, NumTerm.hasStrVar, Bool.or_self])
      (soList_fresh_of_gt (by dsimp only [Z₀, Y₀]; omega))
  have hkb'Z : (B.kernelBody.renameStr B.YVar Y₀).hasStrVar Z₀ = false :=
    soFormula_hasStrVar_renameStr_false _ _ _ (by dsimp only [Z₀]; omega) _ hkbZ
  refine .allStrR B.ZVar Z₀ B.mLenN _ hZ₀L1 (hMY _) hZ₀Γ₁ (fun _ h => (no_mem h).elim)
    (Or.inr (by simp only [SOFormula.hasStrVar, hkb'Z, NumTerm.hasStrVar, numTermRenameStr,
      Bool.or_self])) ?_
  rw [renameStr_bAll]
  have hΓ₁Rank : AllSigmaOrPiB (max 1 (i + 1)) Γ₁ = true := allSigmaOrPiB_cons (rank_s0 _) hΓ₀
  have hkbMax : ((B.kernelBody.renameStr B.YVar Y₀).renameStr B.ZVar Z₀).maxNumVar < j₀ := by
    rw [soFormula_maxNumVar_renameStr', soFormula_maxNumVar_renameStr']
    have := B.kernelBody_maxNumVar_lt; dsimp only [j₀, x]; omega
  refine .bAllR B.jVar j₀ _ _ hΓ₁Rank rfl
    ⟨ball_cons2 (by have := B.mLenN_maxVar_lt; dsimp only [j₀, x]; omega)
        (by have := B.lenY_maxVar_lt; dsimp only [j₀, x]; omega)
        (fun _ hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp) (by dsimp only [j₀, x]; omega)),
     by simp only [numTermRenameStr, NumTerm.maxVar]; omega,
     hkbMax,
     ball_cons (by
        simp only [spec, SOFormula.maxNumVar, SigmaB0Form.maxVar, SigmaB0Form.iff,
          SigmaB0Form.imp, NumTerm.maxVar]
        have := B.lenY_maxVar_lt; dsimp only [j₀, x]; omega)
       (fun _ hγ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ) (by dsimp only [j₀, x]; omega)),
     fun _ h => (no_mem h).elim⟩ ?_
  exact viArithBotList
    [.lt (.var j₀) (numTermRenameStr B.ZVar Z₀ (numTermRenameStr B.YVar Y₀ .zero))]
    (ball_sing rfl)
    (fun ρ L' h => by
      have hu := h _ m0
      simp only [satArithAtom, numTermRenameStr, NumTerm.evalLen, decide_eq_true_eq] at hu
      exact Nat.not_lt_zero _ hu)
    (ball_sing m0)

/-! ## Section 3: Canonical Slot-Instance Lemmas -/

private theorem b0NoBinders_substNum_eq_raw' (x : Nat) (s : NumTerm) (φ : SigmaB0Form)
    (hnb : B0NoBinders φ) : φ.substNum x s = φ.substNumRaw x s := by
  dsimp only [SigmaB0Form.substNum]
  rw [b0NoBinders_freshen_eq φ hnb]

private theorem b0NoBinders_iff {a b : SigmaB0Form} (ha : B0NoBinders a) (hb : B0NoBinders b) :
    B0NoBinders (a.iff b) := ⟨⟨ha, hb⟩, ⟨hb, ha⟩⟩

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
    (by simp only [xDef, B0NoBinders]) B.ψ
  dsimp only at h1
  have hF' : (⟨(B.xDef (.var a)).lenTerm.substNum a (.var z), 0,
      (B.xDef (.var a)).bitForm.substNumRaw a (.var z)⟩ : SigmaB0StrDef) = B.xDef (.var z) := by
    simp only [xDef, N, NumTerm.substNum, SigmaB0Form.substNumRaw, Nat.ne_of_lt han, Ne.symm ha0,
      ↓reduceIte]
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
  simp only [strDefRenameStr, wDef, sigmaB0RenameStr, numTermRenameStr, hM, K, ↓reduceIte]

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
    (by simp only [wDef, B0NoBinders]) (B.mLenN_hasStrVar_false hV _) (B.ψAt (.var B.jVar))
    (free_of_str (SOFormula.hasStrVar_of_gt _ hψY))
    (by simp only [strDefMaxStrVar, wDef, sigmaB0MaxStrVar, numTermMaxStrVar]; omega)
    (bnd_of_str (B.posArm_strFresh Yk hYk))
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
    simp only [wDef, K, NumTerm.substNum, SigmaB0Form.substNumRaw, hMj, hkj, Ne.symm B.jVar_ne_zero,
      ↓reduceIte]
  rw [hF'] at h3
  have h4 := toSOCanonSO_substStr_congr 1 (B.wDef Yk (.var z)) _ _
    (B.ψAt_substNum_canon B.jVar z B.jVar_ne_zero hz0 B.nVar_lt_jVar)
  dsimp only [posArm, posAt] at h2 h3 h4 ⊢
  rw [h2, h3, h4]

/-! ## Section 4: `V0Ext` Propositional Helpers and Syntactic Slot Lemmas -/

private def e0Ax {Γ : List SigmaB0Form} (φ : SigmaB0Form) (h : φ ∈ Γ) : V0ExtProof Γ [φ] :=
  .struct (sub1 h) (fun _ hx => hx) (.ax φ)

private def e0Cut {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) (h1 : V0ExtProof Γ [φ])
    (h2 : V0ExtProof (φ :: Γ) Δ) : V0ExtProof Γ Δ :=
  .cut φ (.struct (fun _ h => h) (sub1 m0) h1) h2

private def e0Contra {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) (h1 : φ ∈ Γ)
    (h2 : SigmaB0Form.neg φ ∈ Γ) : V0ExtProof Γ Δ :=
  .struct (Γ := [.neg φ, φ]) (Δ := []) (sub2 h2 h1) ball_nil (.negL φ (.ax φ))

private def e0OrR {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) (h : V0ExtProof Γ (φ :: ψ :: Δ)) :
    V0ExtProof Γ (.or φ ψ :: Δ) :=
  .struct (fun _ hx => hx) (ball_cons m0 fun _ hx => hx)
    (.orR₂ φ ψ (Δ := .or φ ψ :: Δ)
      (.struct (fun _ hx => hx) (ball_cons2 m1 m0 fun _ hx => .tail _ (.tail _ hx))
        (.orR₁ φ ψ h)))

private def e0ImpR {Γ Δ : List SigmaB0Form} (a b : SigmaB0Form) (h : V0ExtProof (a :: Γ) (b :: Δ)) :
    V0ExtProof Γ (a.imp b :: Δ) :=
  e0OrR (.neg a) b (.negR a h)

private def e0IffR {Γ Δ : List SigmaB0Form} (a b : SigmaB0Form) (h1 : V0ExtProof (a :: Γ) (b :: Δ))
    (h2 : V0ExtProof (b :: Γ) (a :: Δ)) : V0ExtProof Γ (a.iff b :: Δ) :=
  .andR _ _ (e0ImpR a b h1) (e0ImpR b a h2)

private def e0IffMP (a b : SigmaB0Form) : V0ExtProof [a.iff b, a] [b] :=
  .andL₁ (a.imp b) (b.imp a) (.orL (.neg a) b
    (.negL a (.struct (Γ := [a]) (Δ := [a]) (fun _ h => h) (sub1 m0) (.ax a)))
    (.struct (sub1 m0) (fun _ h => h) (.ax b)))

private def e0IffMPR (a b : SigmaB0Form) : V0ExtProof [a.iff b, b] [a] :=
  .andL₂ (a.imp b) (b.imp a) (.orL (.neg b) a
    (.negL b (.struct (Γ := [b]) (Δ := [b]) (fun _ h => h) (sub1 m0) (.ax b)))
    (.struct (sub1 m0) (fun _ h => h) (.ax a)))

private def e0Lift {Γ Γ' Δ : List SigmaB0Form} (hL : ∀ φ ∈ Γ, φ ∈ Γ') (h : V0ExtProof Γ Δ) :
    V0ExtProof Γ' Δ :=
  .struct hL (fun _ hx => hx) h

private def e0ArithBot {Γ Δ : List SigmaB0Form} (Γa : List SigmaB0Form)
    (hΓa : ∀ b ∈ Γa, b.isArithAtom = true)
    (hvalid : ∀ ρ L, (∀ b ∈ Γa, satArithAtom ρ L b = true) → False)
    (hm : ∀ b ∈ Γa, b ∈ Γ) : V0ExtProof Γ Δ :=
  .struct hm ball_nil
    (.basicArith (Γ := Γa) (Δ := []) (fun b hb => hΓa b (List.append_nil Γa ▸ hb))
      (fun ρ L h => (hvalid ρ L h).elim))

private def e0Arith {Γ Δ : List SigmaB0Form} (Γa : List SigmaB0Form) (δ : SigmaB0Form)
    (hΓa : ∀ b ∈ Γa, b.isArithAtom = true) (hδ : δ.isArithAtom = true)
    (hvalid : ∀ ρ L, (∀ b ∈ Γa, satArithAtom ρ L b = true) → satArithAtom ρ L δ = true)
    (hm : ∀ b ∈ Γa, b ∈ Γ) (hmδ : δ ∈ Δ) : V0ExtProof Γ Δ :=
  .struct hm (fun _ hx => mem_sing hx ▸ hmδ)
    (.basicArith (Γ := Γa) (Δ := [δ])
      (fun b hb => by rcases List.mem_append.mp hb with hb | hb; exact hΓa b hb; exact mem_sing hb ▸ hδ)
      (fun ρ L h => ⟨δ, m0, hvalid ρ L h⟩))

/-- Comprehension-spec bit for the all-false extension case: from `a₂ ↔ (a₁ ∧ ¬e)` and `¬e`,
derive `a₁ ↔ a₂`. -/
private def v0SpecA_bit (a1 a2 e : SigmaB0Form) :
    V0ExtProof [a2.iff (.and a1 (.neg e)), .neg e] [a1.iff a2] :=
  e0IffR a1 a2
    (e0Cut (.and a1 (.neg e)) (.andR a1 (.neg e) (e0Ax a1 m0) (e0Ax (.neg e) m2))
      (e0Lift (sub2 m2 m0) (e0IffMPR a2 (.and a1 (.neg e)))))
    (e0Cut (.and a1 (.neg e)) (e0Lift (sub2 m1 m0) (e0IffMP a2 (.and a1 (.neg e))))
      (.andL₁ a1 (.neg e) (e0Ax a1 m0)))

/-- Comprehension-spec bit at the excluded index: from `a₂ ↔ (a₁ ∧ ¬e)` and `e`, derive `¬a₂`. -/
private def v0SpecA_selc (a1 a2 e : SigmaB0Form) :
    V0ExtProof [a2.iff (.and a1 (.neg e)), e] [.neg a2] :=
  .negR a2 (e0Cut (.and a1 (.neg e))
    (e0Lift (sub2 m1 m0) (e0IffMP a2 (.and a1 (.neg e))))
    (.andL₂ a1 (.neg e) (e0Contra e m3 m0)))

/-- Comprehension-spec bit for the witness extension case outside the new slot. -/
private def v0SpecE_bit (a1 a2 e IZ I : SigmaB0Form) :
    V0ExtProof [a2.iff (.or e (.or IZ (.and (.neg I) a1))), .neg e, .neg IZ, .neg I] [a1.iff a2] :=
  e0IffR a1 a2
    (e0Cut (.or e (.or IZ (.and (.neg I) a1)))
      (.orR₂ e _ (.orR₂ IZ _ (.andR (.neg I) a1 (e0Ax _ m4) (e0Ax _ m0))))
      (e0Lift (sub2 m2 m0) (e0IffMPR a2 _)))
    (e0Cut (.or e (.or IZ (.and (.neg I) a1)))
      (e0Lift (sub2 m1 m0) (e0IffMP a2 _))
      (.orL e _ (e0Contra e m0 m3)
        (.orL IZ _ (e0Contra IZ m0 m4) (.andL₂ (.neg I) a1 (e0Ax a1 m0)))))

/-- Comprehension-spec bit for the witness extension case at the new selector index. -/
private def v0SpecE_selc (a1 a2 e IZ I : SigmaB0Form) :
    V0ExtProof [a2.iff (.or e (.or IZ (.and (.neg I) a1))), e] [a2] :=
  e0Cut (.or e (.or IZ (.and (.neg I) a1))) (.orR₁ e _ (e0Ax e m1))
    (e0Lift (sub2 m1 m0) (e0IffMPR a2 _))

/-- Comprehension-spec bit for the witness extension case inside the new slot. -/
private def v0SpecE_wit (a1 a2 e IZ I m : SigmaB0Form) (Γx : List SigmaB0Form)
    (hZ1 : V0ExtProof (IZ :: Γx) [m]) (hZ2 : V0ExtProof (m :: Γx) [IZ]) :
    V0ExtProof (a2.iff (.or e (.or IZ (.and (.neg I) a1))) :: .neg e :: I :: Γx) [m.iff a2] :=
  e0IffR m a2
    (e0Cut IZ (e0Lift (ball_cons m0 fun _ hx => .tail _ (.tail _ (.tail _ (.tail _ hx)))) hZ2)
      (e0Cut (.or e (.or IZ (.and (.neg I) a1))) (.orR₂ e _ (.orR₁ IZ _ (e0Ax IZ m0)))
        (e0Lift (sub2 m3 m0) (e0IffMPR a2 _))))
    (e0Cut (.or e (.or IZ (.and (.neg I) a1)))
      (e0Lift (sub2 m1 m0) (e0IffMP a2 _))
      (.orL e _ (e0Contra e m0 m3)
        (.orL IZ _ (e0Lift (ball_cons m0 fun _ hx => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ hx))))) hZ1)
          (.andL₁ (.neg I) a1 (e0Contra I m4 m0)))))

private theorem numTermRenameStr_trans (Y Z W : Nat) :
    ∀ t : NumTerm, t.hasStrVar Z = false →
      numTermRenameStr Z W (numTermRenameStr Y Z t) = numTermRenameStr Y W t
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len X, h => by
      simp only [NumTerm.hasStrVar, decide_eq_false_iff_not] at h
      by_cases hXY : X = Y <;> simp only [numTermRenameStr, hXY, h, ↓reduceIte]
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
        simp only [sigmaB0RenameStr, numTermRenameStr_trans Y Z W t h.1, hXY, h.2, ↓reduceIte]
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
      · have hYZ : Y ≠ Z := hXY ▸ hXZ
        simp only [SOFormula.renameStr, hXY, hYZ, ↓reduceIte, numTermRenameStr_trans Y Z W t ht,
          soFormula_renameStr_unused Z W φ hφ]
      · simp only [SOFormula.renameStr, hXY, hXZ, ↓reduceIte, numTermRenameStr_trans Y Z W t ht,
          soFormula_renameStr_trans Y Z W φ hφ]

private theorem numHasNumVar_substStrLen (x : Nat) (Y : Nat) (lenT : NumTerm)
    (hl : numHasNumVar x lenT = false) :
    ∀ t : NumTerm, numHasNumVar x t = false → numHasNumVar x (t.substStrLen Y lenT) = false
  | .var _, h => h
  | .zero, _ | .one, _ => rfl
  | .len Z, _ => by
      by_cases hZ : Z = Y
      · simp only [NumTerm.substStrLen, hZ, ↓reduceIte, hl]
      · simp only [NumTerm.substStrLen, hZ, ↓reduceIte, numHasNumVar]
  | .add a b, h | .mul a b, h => by
      simp only [numHasNumVar, Bool.or_eq_false_iff] at h
      simp only [NumTerm.substStrLen, numHasNumVar, Bool.or_eq_false_iff]
      exact ⟨numHasNumVar_substStrLen x Y lenT hl a h.1, numHasNumVar_substStrLen x Y lenT hl b h.2⟩

private theorem mLenN_substNum_zero (B : BatchLayout) (hV : B.Valid) (s : NumTerm) :
    B.mLenN.substNum 0 s = B.mLenN := by
  refine numTerm_substNum_unused_eq' 0 s _ ?_
  refine numHasNumVar_substStrLen 0 0 B.N ?_ _ (hV.mLen0_closed_num 0)
  have h : B.nVar ≠ 0 := by dsimp only [nVar]; omega
  simp only [N, numHasNumVar, beq_eq_false_iff_ne]; exact h

/-- Bit position `K + (idx · M + v)` of witness slot `idx` inside the packed table. -/
def slotPos (B : BatchLayout) (idx v : NumTerm) : NumTerm := .add B.K (.add (.mul idx B.mLenN) v)

private theorem kVar_ne_zero (B : BatchLayout) : B.kVar ≠ 0 := by dsimp only [kVar]; omega

private theorem wDef_bit_substNum (B : BatchLayout) (hV : B.Valid) (Y z : Nat) (hz : z ≠ 0)
    (s : NumTerm) :
    (B.wDef Y (.var z)).bitForm.substNum (B.wDef Y (.var z)).bitVar s =
      .mem (B.slotPos (.var z) s) Y := by
  dsimp only [wDef]
  rw [b0NoBinders_substNum_eq_raw' _ _ _ (by simp only [B0NoBinders])]
  simp only [SigmaB0Form.substNumRaw, NumTerm.substNum, slotPos, K, B.kVar_ne_zero, hz,
    B.mLenN_substNum_zero hV, ↓reduceIte]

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
    rw [b0NoBinders_substNum_eq_raw' _ _ _ (by simp only [B0NoBinders])]
    simp only [SigmaB0Form.substNumRaw, NumTerm.substNum, ↓reduceIte]
  have hn : (SigmaB0Form.neg (.mem (.var B.jVar) Y)).substNum B.jVar (.var z) =
      .neg (.mem (.var z) Y) := by
    rw [b0NoBinders_substNum_eq_raw' _ _ _ (by simp only [B0NoBinders])]
    simp only [SigmaB0Form.substNumRaw, NumTerm.substNum, ↓reduceIte]
  simp only [kernelBody, SOFormula.renameStr, sigmaB0RenameStr, numTermRenameStr, ↓reduceIte,
    soFormula_renameStr_unused _ _ _ hN, soFormula_renameStr_unused _ _ _ hP, hY,
    SOFormula.substNum, hm, hn]

/-! ## Section 5: Sequent Helpers, Ranks, and Slot Transport -/

private def viFront {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula} (φ : SOFormula)
    (hφ : φ ∈ Γ) (h : ViProof i L (φ :: Γ) Δ) : ViProof i L Γ Δ :=
  viStructL (ball_cons hφ fun _ h => h) h

private def viAxMem {i : Nat} {L : List (Nat × NumTerm)} {Γ : List SOFormula} (φ : SOFormula)
    (hφ : φ ∈ Γ) : ViProof i L Γ [φ] :=
  viStruct (sub1 hφ) (fun _ h => h) (.ax φ)

private def viAxMemR {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula} (φ : SOFormula)
    (hφ : φ ∈ Γ) : ViProof i L Γ (φ :: Δ) :=
  viStruct (sub1 hφ) (sub1 m0) (.ax φ)

private def viChain {i : Nat} {L : List (Nat × NumTerm)} {Γ : List SOFormula} (a b c : SOFormula)
    (hb : IsSigmaOrPiB (max 1 i) b = true) (h1 : ViProof i L (a :: Γ) [b])
    (h2 : ViProof i L (b :: Γ) [c]) : ViProof i L (a :: Γ) [c] :=
  viCut1 b hb h1 (viStructL (ball_cons m0 fun _ h => .tail _ (.tail _ h)) h2)

private def viCanonHead {i : Nat} {L : List (Nat × NumTerm)} {Γ : List SOFormula} (a b : SOFormula)
    (ha : IsSigmaOrPiB (max 1 i) a = true)
    (hcan : toSOCanonSO (fun _ => none) (fun _ => none) a =
      toSOCanonSO (fun _ => none) (fun _ => none) b) :
    ViProof i L (a :: Γ) [b] :=
  viStruct (sub1 m0) (fun _ h => h) (viOfSOCanon a b ha hcan)

private def viS0Inst {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula} (x : Nat)
    (b s : NumTerm) (φ : SigmaB0Form) (hnb : B0NoBinders φ)
    (hmem : SOFormula.s0 (.bAll x b φ) ∈ Γ) (hlt : ViProof i L Γ [.s0 (.lt s b)])
    (h : ViProof i L (.s0 (φ.substNumRaw x s) :: Γ) Δ) : ViProof i L Γ Δ :=
  viCut1 (.s0 (φ.substNumRaw x s)) (rank_s0 _)
    (viFront _ hmem (viS0BAllElim x b s φ hnb hlt (viAxMem _ m0))) h

private theorem rk_s2 {k : Nat} {a b : SigmaB0Form} {Γ : List SOFormula}
    (h : AllSigmaOrPiB k Γ = true) : AllSigmaOrPiB k (.s0 a :: .s0 b :: Γ) = true :=
  allSigmaOrPiB_cons (rank_s0 _) (allSigmaOrPiB_cons (rank_s0 _) h)

private theorem rk_s3 {k : Nat} {a b c : SigmaB0Form} {Γ : List SOFormula}
    (h : AllSigmaOrPiB k Γ = true) : AllSigmaOrPiB k (.s0 a :: .s0 b :: .s0 c :: Γ) = true :=
  allSigmaOrPiB_cons (rank_s0 _) (rk_s2 h)

private theorem pi_prev_facts {i : Nat} (hi : 1 ≤ i) {φ : SOFormula} (h : IsPiB (i - 1) φ = true) :
    IsPiB i φ = true ∧ IsSigmaB i φ = true := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  exact ⟨isPiB_mono (Nat.le_succ k) _ h, isPiB_to_isSigmaB_succ h⟩

private theorem rank_of_isPiB {i k : Nat} (hk : k ≤ i + 1) {φ : SOFormula} (h : IsPiB k φ = true) :
    IsSigmaOrPiB (max 1 (i + 1)) φ = true := by
  rw [Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le i))]
  simp only [IsSigmaOrPiB, isPiB_mono hk φ h, Bool.or_true]

private theorem rank_of_isSigmaB {i k : Nat} (hk : k ≤ i + 1) {φ : SOFormula}
    (h : IsSigmaB k φ = true) : IsSigmaOrPiB (max 1 (i + 1)) φ = true := by
  rw [Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le i))]
  simp only [IsSigmaOrPiB, isSigmaB_mono hk φ h, Bool.true_or]

private theorem rank_prev {i : Nat} {φ : SOFormula} (h : IsPiB (i - 1) φ = true) :
    IsSigmaOrPiB (max 1 (i + 1)) φ = true :=
  rank_of_isPiB (k := i - 1) (Nat.le_trans (Nat.sub_le _ _) (Nat.le_succ _)) h

private theorem rank_iff_prev {i : Nat} (hi : 1 ≤ i) {a b : SOFormula} (ha : IsPiB (i - 1) a = true)
    (hb : IsPiB (i - 1) b = true) : IsSigmaOrPiB (max 1 (i + 1)) (a.iff b) = true := by
  have ha' := pi_prev_facts hi ha; have hb' := pi_prev_facts hi hb
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  refine rank_of_isPiB (k := k + 1) (Nat.le_succ _) ?_
  simp only [SOFormula.iff, isPiB_succ_and, isPiB_succ_imp, ha'.1, ha'.2, hb'.1, hb'.2, Bool.and_self]

/-- The batch-truth kernel body lies in `Π^B_i`. -/
theorem kb_isPiB (B : BatchLayout) {i : Nat} (hi : 1 ≤ i) (hψ : IsPiB (i - 1) B.ψ = true) :
    IsPiB i B.kernelBody = true := by
  have hpos := pi_prev_facts hi (B.posArm_isPiB hψ); have hneg := pi_prev_facts hi (B.negArmBody_isPiB hψ)
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [kernelBody, isPiB_succ_and, isPiB_succ_imp, isSigmaB_s0, isPiB_neg, hpos.1, hneg.2,
    Bool.and_self]

private theorem slot_lt_aux (a k m s : Nat) (ha : a < k) (hs : s < m) : a * m + s < k * m := by
  have h : (a + 1) * m ≤ k * m := Nat.mul_le_mul_right m ha
  rw [Nat.succ_mul] at h; omega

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
  simp only [PI, isPiB_substNum, isPiB_renameStr, B.posArm_isPiB hψ]

private theorem NI_isPiB (B : BatchLayout) {i : Nat} (hψ : IsPiB (i - 1) B.ψ = true) (Z z : Nat) :
    IsPiB (i - 1) (B.NI Z z) = true := by
  simp only [NI, isPiB_substNum, isPiB_renameStr, B.negArmBody_isPiB hψ]

private theorem posAt_isPiB (B : BatchLayout) {i : Nat} (hψ : IsPiB (i - 1) B.ψ = true)
    (Y : Nat) (t : NumTerm) : IsPiB (i - 1) (B.posAt Y t) = true := by
  simp only [posAt, ψAt, isPiB_substStr, hψ]

private theorem ψAt_isPiB (B : BatchLayout) {i : Nat} (hψ : IsPiB (i - 1) B.ψ = true) (t : NumTerm) :
    IsPiB (i - 1) (B.ψAt t) = true := by
  simp only [ψAt, isPiB_substStr, hψ]

private theorem mLenN_self_eq_valid (B : BatchLayout) :
    ∀ ρ L, ∃ b ∈ [SigmaB0Form.eq B.mLenN B.mLenN], satArithAtom ρ L b = true := fun ρ L =>
  ⟨_, m0, by simp only [satArithAtom, decide_true]⟩

/-- Transport a positive slot instance between tables `Y`, `Y'` agreeing on slot `z`'s witness bits. -/
def viPosTransport (B : BatchLayout) (hV : B.Valid) {i : Nat} (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) (L : List (Nat × NumTerm)) (Γ : List SOFormula)
    (hΓ : AllSigmaOrPiB (max 1 (i + 1)) Γ = true) (Y Y' z : Nat) (hY : B.UVar ≤ Y)
    (hY' : B.UVar ≤ Y') (hz : z ≠ 0)
    (hBit : ∀ s : NumTerm, ViProof (i + 1) L (.s0 (.lt s B.mLenN) :: Γ)
      [.s0 ((SigmaB0Form.mem (B.slotPos (.var z) s) Y).iff (.mem (B.slotPos (.var z) s) Y'))]) :
    ViProof (i + 1) L (B.PI Y z :: Γ) [B.PI Y' z] := by
  have hext : ViProof (i + 1) L Γ
      [((B.ψAt (.var z)).substStr 1 (B.wDef Y (.var z))).iff
        ((B.ψAt (.var z)).substStr 1 (B.wDef Y' (.var z)))] :=
    vi_strExtCong 1 (B.wDef Y (.var z)) (B.wDef Y' (.var z)) Γ hΓ
      (viArithValid [.eq B.mLenN B.mLenN] (fun b hb => mem_sing hb ▸ rfl)
        (B.mLenN_self_eq_valid) (fun b hb => mem_sing hb ▸ m0))
      (fun s => by
        rw [B.wDef_bit_substNum hV Y z hz s, B.wDef_bit_substNum hV Y' z hz s]; exact hBit s)
      (B.ψAt (.var z)) (rank_prev (B.ψAt_isPiB hψ _))
  have hP1 := B.posAt_isPiB hψ Y (.var z); have hP2 := B.posAt_isPiB hψ Y' (.var z)
  refine viChain _ (B.posAt Y (.var z)) _ (rank_prev hP1)
    (viCanonHead _ _ (rank_prev (B.PI_isPiB hψ Y z)) (B.posArm_inst_canon hV Y z hY hz)) ?_
  refine viChain _ (B.posAt Y' (.var z)) _ (rank_prev hP2) ?_
    (viCanonHead _ _ (rank_prev hP2) (B.posArm_inst_canon hV Y' z hY' hz).symm)
  exact viCut1 _ (rank_iff_prev hi hP1 hP2)
    (viStructL (fun _ h => .tail _ h) hext)
    (viStructL (sub2 m0 m1) (viIffL₁ _ _))

private theorem hypH_strFresh (B : BatchLayout) (hV : B.Valid) (Y W c : Nat) (hY : B.UVar ≤ Y)
    (hW : Y < W) : (B.hypH Y c).hasStrVar W = false := by
  have hUW : B.UVar ≤ W := Nat.le_trans hY (Nat.le_of_lt hW)
  have h1 := soFormula_hasStrVar_renameStr_false B.YVar Y W (Nat.ne_of_gt hW) _
    (B.kernelBody_strFresh W hUW)
  have hZW : B.ZVar ≠ W := Nat.ne_of_lt (Nat.lt_of_lt_of_le B.ZVar_lt_UVar hUW)
  simp only [hypH, SOFormula.hasStrVar, h1, hZW, decide_false, B.mLenN_hasStrVar_false hV,
    NumTerm.hasStrVar, Bool.or_false]

private theorem al_strFresh (B : BatchLayout) (hV : B.Valid) (c W : Nat) (hW : B.UVar ≤ W)
    (hν : (B.nuC c).maxStrVar < W) :
    (SOFormula.allStr B.ZVar B.mLenN (.neg (B.nuC c))).hasStrVar W = false := by
  have hZW : B.ZVar ≠ W := Nat.ne_of_lt (Nat.lt_of_lt_of_le B.ZVar_lt_UVar hW)
  simp only [SOFormula.hasStrVar, hZW, decide_false, B.mLenN_hasStrVar_false hV,
    SOFormula.hasStrVar_of_gt _ hν, Bool.false_or]

private theorem prefBody_strFresh (B : BatchLayout) (hV : B.Valid) (m : NumTerm)
    (hm : ∀ Z, m.hasStrVar Z = false) (W : Nat) (hW : B.UVar ≤ W) :
    (SOFormula.allStr B.ZVar B.mLenN (.bAll B.jVar m B.kernelBody)).hasStrVar W = false := by
  have hZW : B.ZVar ≠ W := Nat.ne_of_lt (Nat.lt_of_lt_of_le B.ZVar_lt_UVar hW)
  simp only [SOFormula.hasStrVar, hZW, decide_false, B.mLenN_hasStrVar_false hV, hm,
    B.kernelBody_strFresh W hW, Bool.false_or]

private theorem prefTruth_strFresh (B : BatchLayout) (hV : B.Valid) (m : NumTerm)
    (hm : ∀ Z, m.hasStrVar Z = false) (W : Nat) (hW : B.UVar ≤ W) :
    (B.prefTruth m).hasStrVar W = false := by
  have hYW : B.YVar ≠ W :=
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans B.YVar_lt_ZVar B.ZVar_lt_UVar) hW)
  have h := B.prefBody_strFresh hV m hm W hW
  simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
  simp only [prefTruth, SOFormula.hasStrVar, hYW, decide_false, B.lenY_strFree hV W, h, Bool.false_or]

private theorem sat_slotPos_ne_c (B : BatchLayout) (j c : Nat) (s : NumTerm) (ρ L' : Nat → Nat)
    (h1 : satArithAtom ρ L' (.lt (.var c) B.K) = true)
    (h2 : satArithAtom ρ L' (.eq (B.slotPos (.var j) s) (.var c)) = true) : False := by
  simp only [satArithAtom, decide_eq_true_eq, NumTerm.evalLen, K, slotPos] at h1 h2
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (h2 ▸ Nat.le_add_right _ _) h1)

private def vi_lt_lenY_lt (B : BatchLayout) {i : Nat} {L : List (Nat × NumTerm)} {Γ : List SOFormula}
    (j c : Nat) (h1 : SOFormula.s0 (.lt (.var j) (.var c)) ∈ Γ)
    (h2 : SOFormula.s0 (.lt (.var c) B.K) ∈ Γ) : ViProof i L Γ [.s0 (.lt (.var j) B.lenY)] :=
  viArithImp [.lt (.var j) (.var c), .lt (.var c) B.K] (.lt (.var j) B.lenY)
    (ball_cons2 rfl rfl ball_nil) rfl (fun ρ L' h => by
      have ha := h _ m0; have hb := h _ m1
      simp only [satArithAtom, NumTerm.evalLen, K, lenY] at ha hb ⊢
      exact decide_eq_true (Nat.lt_of_lt_of_le
        (Nat.lt_trans (of_decide_eq_true ha) (of_decide_eq_true hb)) (Nat.le_add_right _ _)))
    (ball_cons2 h1 h2 ball_nil) m0

private def vi_lt_lenY_eq (B : BatchLayout) {i : Nat} {L : List (Nat × NumTerm)} {Γ : List SOFormula}
    (j c : Nat) (h1 : SOFormula.s0 (.eq (.var j) (.var c)) ∈ Γ)
    (h2 : SOFormula.s0 (.lt (.var c) B.K) ∈ Γ) : ViProof i L Γ [.s0 (.lt (.var j) B.lenY)] :=
  viArithImp [.eq (.var j) (.var c), .lt (.var c) B.K] (.lt (.var j) B.lenY)
    (ball_cons2 rfl rfl ball_nil) rfl (fun ρ L' h => by
      have ha := h _ m0; have hb := h _ m1
      simp only [satArithAtom, NumTerm.evalLen, K, lenY] at ha hb ⊢
      exact decide_eq_true (Nat.lt_of_lt_of_le
        (of_decide_eq_true ha ▸ of_decide_eq_true hb) (Nat.le_add_right _ _)))
    (ball_cons2 h1 h2 ball_nil) m0

private def vi_slot_lt_lenY (B : BatchLayout) {i : Nat} {L : List (Nat × NumTerm)}
    {Γ : List SOFormula} (j c : Nat) (s : NumTerm) (h1 : SOFormula.s0 (.lt s B.mLenN) ∈ Γ)
    (h2 : SOFormula.s0 (.lt (.var j) (.var c)) ∈ Γ) (h3 : SOFormula.s0 (.lt (.var c) B.K) ∈ Γ) :
    ViProof i L Γ [.s0 (.lt (B.slotPos (.var j) s) B.lenY)] :=
  viArithImp [.lt s B.mLenN, .lt (.var j) (.var c), .lt (.var c) B.K]
    (.lt (B.slotPos (.var j) s) B.lenY) (ball_cons3 rfl rfl rfl ball_nil) rfl (fun ρ L' h => by
      have ha := h _ m0; have hb := h _ m1; have hc := h _ m2
      simp only [satArithAtom, NumTerm.evalLen, K, lenY, slotPos] at ha hb hc ⊢
      exact decide_eq_true (Nat.add_lt_add_left (slot_lt_aux _ _ _ _
        (Nat.lt_trans (of_decide_eq_true hb) (of_decide_eq_true hc)) (of_decide_eq_true ha)) _))
    (ball_cons3 h1 h2 h3 ball_nil) m0

private theorem prefBody_renameStr (B : BatchLayout) (hV : B.Valid) (m : NumTerm) (Y : Nat) :
    (SOFormula.allStr B.ZVar B.mLenN (.bAll B.jVar m B.kernelBody)).renameStr B.YVar Y =
      .allStr B.ZVar B.mLenN
        (.bAll B.jVar (numTermRenameStr B.YVar Y m) (B.kernelBody.renameStr B.YVar Y)) := by
  have hZY : B.ZVar ≠ B.YVar := Ne.symm (Nat.ne_of_lt B.YVar_lt_ZVar)
  rw [renameStr_allStr_ne _ _ _ _ _ hZY, numTerm_renameStr_unused' _ _ _ (B.mLenN_hasStrVar_false hV _),
    renameStr_bAll]

private theorem rank_al (B : BatchLayout) {i : Nat} (hi : 1 ≤ i) (hψ : IsPiB (i - 1) B.ψ = true)
    (c : Nat) :
    IsSigmaOrPiB (max 1 (i + 1)) (.allStr B.ZVar B.mLenN (.neg (B.nuC c))) = true := by
  have hνS : IsSigmaB i (B.nuC c) = true := by
    simp only [nuC, isSigmaB_substNum, (pi_prev_facts hi (B.negArmBody_isPiB hψ)).2]
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact rank_of_isPiB (k := k + 1) (Nat.le_succ _) (by simp only [isPiB_succ_allStr, isPiB_neg, hνS])

private theorem rank_hypH (B : BatchLayout) {i : Nat} (hi : 1 ≤ i) (hψ : IsPiB (i - 1) B.ψ = true)
    (Y c : Nat) : IsSigmaOrPiB (max 1 (i + 1)) (B.hypH Y c) = true := by
  have hkbPi := B.kb_isPiB hi hψ
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact rank_of_isPiB (k := k + 1) (Nat.le_succ _)
    (by simp only [hypH, isPiB_succ_allStr, isPiB_succ_bAll, isPiB_renameStr, hkbPi])

private theorem rank_PI (B : BatchLayout) {i : Nat} (hψ : IsPiB (i - 1) B.ψ = true) (Y z : Nat) :
    IsSigmaOrPiB (max 1 (i + 1)) (B.PI Y z) = true := rank_prev (B.PI_isPiB hψ Y z)

private theorem rank_NI (B : BatchLayout) {i : Nat} (hψ : IsPiB (i - 1) B.ψ = true) (Z z : Nat) :
    IsSigmaOrPiB (max 1 (i + 1)) (B.NI Z z) = true := rank_prev (B.NI_isPiB hψ Z z)

private theorem hypH_maxNumVar_lt (B : BatchLayout) (Y c j : Nat) (hc : c < j) (hj : B.jVar < j)
    (hM : B.mLenN.maxVar < j) (hkb : B.kernelBody.maxNumVar < j) :
    (B.hypH Y c).maxNumVar < j := by
  simp only [hypH, SOFormula.maxNumVar, NumTerm.maxVar, soFormula_maxNumVar_renameStr']
  exact Nat.max_lt.mpr ⟨hM, Nat.max_lt.mpr ⟨hj, Nat.max_lt.mpr ⟨hc, hkb⟩⟩⟩

private theorem slotPos_maxVar_lt (B : BatchLayout) {a b : NumTerm} {z : Nat}
    (hK : B.kVar < z) (hM : B.mLenN.maxVar < z) (ha : a.maxVar < z) (hb : b.maxVar < z) :
    (B.slotPos a b).maxVar < z := by
  simp only [slotPos, K, NumTerm.maxVar]
  exact Nat.max_lt.mpr ⟨hK, Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨ha, hM⟩, hb⟩⟩

private theorem kb_ren_hasBoundStrVar (B : BatchLayout) (Y₁ Z₃ c : Nat) (hY₁ : Y₁ ≠ Z₃)
    (hZ₃ : B.UVar ≤ Z₃) :
    (SOFormula.bAll B.jVar (.var c) (B.kernelBody.renameStr B.YVar Y₁)).hasBoundStrVar Z₃ = false :=
  bnd_of_str (by
    simp only [SOFormula.hasStrVar, NumTerm.hasStrVar,
      soFormula_hasStrVar_renameStr_false B.YVar Y₁ Z₃ hY₁.symm _ (B.kernelBody_strFresh Z₃ hZ₃),
      Bool.false_or])

private def vi_hypH_core (B : BatchLayout) {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Y₁ Z₃ c j₃ : Nat) (hYZ : Y₁ ≠ B.ZVar) (hL : (Z₃, B.mLenN) ∈ L)
    (hbH : (SOFormula.bAll B.jVar (.var c) (B.kernelBody.renameStr B.YVar Y₁)).hasBoundStrVar Z₃ = false)
    (hH : B.hypH Y₁ c ∈ Γ) (hlt : SOFormula.s0 (.lt (.var j₃) (.var c)) ∈ Γ)
    (hcont : ViProof i L (.and (.imp (.s0 (.mem (.var j₃) Y₁)) (B.PI Y₁ j₃))
      (.imp (.s0 (.neg (.mem (.var j₃) Y₁))) (.neg (B.NI Z₃ j₃))) :: Γ) Δ) :
    ViProof i L Γ Δ := by
  refine viFront (B.hypH Y₁ c) hH (.allStrRename B.ZVar Z₃ B.mLenN _ hL (Or.inr hbH) ?_)
  rw [renameStr_bAll]; simp only [numTermRenameStr]
  refine viBAllElim B.jVar (.var c) (.var j₃) _ (viAxMem _ hlt) ?_
  rw [B.kb_inst_eq' Y₁ Z₃ j₃ hYZ]; exact hcont

private def vi_hypH_pos (B : BatchLayout) {i : Nat} {L : List (Nat × NumTerm)} {Γ : List SOFormula}
    (Y₁ Z₃ c j₃ : Nat) (hYZ : Y₁ ≠ B.ZVar) (hL : (Z₃, B.mLenN) ∈ L)
    (hbH : (SOFormula.bAll B.jVar (.var c) (B.kernelBody.renameStr B.YVar Y₁)).hasBoundStrVar Z₃ = false)
    (hH : B.hypH Y₁ c ∈ Γ) (hlt : SOFormula.s0 (.lt (.var j₃) (.var c)) ∈ Γ)
    (hmem : SOFormula.s0 (.mem (.var j₃) Y₁) ∈ Γ) : ViProof i L Γ [B.PI Y₁ j₃] :=
  B.vi_hypH_core Y₁ Z₃ c j₃ hYZ hL hbH hH hlt
    (.andL _ _ (.impL _ _ (viAxMemR _ (.tail _ hmem)) (viAxMem _ m0)))

private def vi_hypH_neg (B : BatchLayout) {i : Nat} {L : List (Nat × NumTerm)} {Γ : List SOFormula}
    (Y₁ Z₃ c j₃ : Nat) (hYZ : Y₁ ≠ B.ZVar) (hL : (Z₃, B.mLenN) ∈ L)
    (hbH : (SOFormula.bAll B.jVar (.var c) (B.kernelBody.renameStr B.YVar Y₁)).hasBoundStrVar Z₃ = false)
    (hH : B.hypH Y₁ c ∈ Γ) (hlt : SOFormula.s0 (.lt (.var j₃) (.var c)) ∈ Γ)
    (hmem : SOFormula.s0 (.neg (.mem (.var j₃) Y₁)) ∈ Γ) : ViProof i L Γ [.neg (B.NI Z₃ j₃)] :=
  B.vi_hypH_core Y₁ Z₃ c j₃ hYZ hL hbH hH hlt
    (.andL _ _ (viFront (.imp (.s0 (.neg (.mem (.var j₃) Y₁))) (.neg (B.NI Z₃ j₃))) m1
      (.impL _ _ (viAxMemR _ (.tail _ (.tail _ hmem))) (viAxMem _ m0))))

/-- Instance of `specBodyA` at bit position `s`. -/
def instA (Y₁ Y₂ c : Nat) (s : NumTerm) : SigmaB0Form :=
  (SigmaB0Form.mem s Y₂).iff (.and (.mem s Y₁) (.neg (.eq s (.var c))))

/-- Comprehension body for the all-false extension: `Y₂[p] ↔ (Y₁[p] ∧ p ≠ c)`. -/
def specBodyA (Y₁ Y₂ p c : Nat) : SigmaB0Form :=
  (SigmaB0Form.mem (.var p) Y₂).iff (.and (.mem (.var p) Y₁) (.neg (.eq (.var p) (.var c))))

private def viInstA (B : BatchLayout) {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Y₁ Y₂ p c : Nat) (s : NumTerm) (hcp : c ≠ p)
    (hm : SOFormula.s0 (.bAll p B.lenY (specBodyA Y₁ Y₂ p c)) ∈ Γ)
    (hlt : ViProof i L Γ [.s0 (.lt s B.lenY)])
    (h : ViProof i L (.s0 (instA Y₁ Y₂ c s) :: Γ) Δ) : ViProof i L Γ Δ := by
  refine viS0Inst p B.lenY s (specBodyA Y₁ Y₂ p c) (b0NoBinders_iff trivial ⟨trivial, trivial⟩) hm hlt ?_
  rw [show (specBodyA Y₁ Y₂ p c).substNumRaw p s = instA Y₁ Y₂ c s by
    simp only [specBodyA, instA, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.substNumRaw,
      NumTerm.substNum, ↓reduceIte, hcp]]
  exact h

private theorem var_bounds (B : BatchLayout) {c x : Nat} (hcc : B.cVar ≤ c) (hcx : c < x) :
    B.kVar < x ∧ B.jVar < x ∧ B.mLenN.maxVar < x ∧ B.lenY.maxVar < x ∧
    B.kernelBody.maxNumVar < x ∧ B.posArm.maxNumVar < x ∧ B.negArmBody.maxNumVar < x := by
  obtain ⟨hkc, hjc, _, _, _, _, _, _, _, _, hposc, hnegc⟩ := B.var_order
  exact ⟨Nat.lt_trans (Nat.lt_of_lt_of_le hkc hcc) hcx,
    Nat.lt_trans (Nat.lt_of_lt_of_le hjc hcc) hcx,
    Nat.lt_trans (Nat.lt_of_lt_of_le B.mLenN_maxVar_lt hcc) hcx,
    Nat.lt_trans (Nat.lt_of_lt_of_le B.lenY_maxVar_lt hcc) hcx,
    Nat.lt_trans (Nat.lt_of_lt_of_le B.kernelBody_maxNumVar_lt hcc) hcx,
    Nat.lt_trans (Nat.lt_of_lt_of_le hposc hcc) hcx,
    Nat.lt_trans (Nat.lt_of_lt_of_le hnegc hcc) hcx⟩

/-- Spec bit outside the excluded index, negative direction. -/
private def v0SpecA_neg (a1 a2 e : SigmaB0Form) :
    V0ExtProof [a2.iff (.and a1 (.neg e)), .neg a2, .neg e] [.neg a1] :=
  .negR a1 (e0Cut (.and a1 (.neg e)) (.andR _ _ (e0Ax a1 m0) (e0Ax (.neg e) m3))
    (e0Cut a2 (e0Lift (sub2 m2 m0) (e0IffMPR a2 _)) (e0Contra a2 m0 m4)))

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
  have hYU := Nat.lt_trans B.YVar_lt_ZVar hZU
  have hUY₂ := Nat.lt_of_le_of_lt hY₁U hY₁₂
  have hUZ₃ := Nat.le_trans (Nat.le_of_lt hUY₂) (Nat.le_of_lt hZ₃)
  have hY₁Z₃ := Nat.lt_trans hY₁₂ hZ₃
  have hcpj := Nat.lt_trans hcp hj₃
  obtain ⟨_, _, _, hLY_p, _, _, _⟩ := B.var_bounds hcc hcp
  obtain ⟨hk_j, hj_j, hM_j, hLY_j, hkb_j, _, hneg_j⟩ := B.var_bounds hcc hcpj
  have hj₃0 : j₃ ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk_j)
  have hMS := B.mLenN_hasStrVar_false hV
  have rAl := B.rank_al hi hψ c; have rH := B.rank_hypH hi hψ Y₁ c
  have hΓA := allSigmaOrPiB_cons rAl (allSigmaOrPiB_cons rH (allSigmaOrPiB_cons (rank_s0 (.lt (.var c) B.K)) hΓ₀))
  have hc1S : ∀ Z, (NumTerm.add (.var c) .one).hasStrVar Z = false := fun _ => rfl
  refine viCut1 _ (rank_exStr_s0 _ _ _)
    (ViProof.comp Y₂ B.lenY (.and (.mem (.var p) Y₁) (.neg (.eq (.var p) (.var c)))) p
      hLY_p (B.lenY_strFree hV Y₂) (by
        simp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar, Nat.ne_of_lt hY₁₂, decide_false,
          Bool.or_false])) ?_
  refine .exStrL Y₂ Y₂ B.lenY _ (lenCtx_fresh_of_gt hY₂L) (B.lenY_strFree hV Y₂)
    (ball_cons3 (free_of_str (B.al_strFresh hV c Y₂ (Nat.le_of_lt hUY₂) hY₂ν))
      (free_of_str (B.hypH_strFresh hV Y₁ Y₂ c hY₁U hY₁₂)) rfl (soList_fresh_of_gt hY₂Γ))
    (ball_sing (free_of_str (B.prefTruth_strFresh hV _ hc1S Y₂ (Nat.le_of_lt hUY₂)))) (Or.inl rfl) ?_
  rw [soFormula_renameStr_self Y₂]; dsimp only [prefTruth]
  refine .exStrRename B.YVar Y₂ B.lenY _ m0
    (Or.inr (bnd_of_str (B.prefBody_strFresh hV _ hc1S Y₂ (Nat.le_of_lt hUY₂)))) ?_
  rw [B.prefBody_renameStr hV]; simp only [numTermRenameStr]
  have hkb₂Z : (B.kernelBody.renameStr B.YVar Y₂).hasStrVar Z₃ = false :=
    soFormula_hasStrVar_renameStr_false B.YVar Y₂ Z₃ (Nat.ne_of_gt hZ₃) _
      (B.kernelBody_strFresh Z₃ hUZ₃)
  refine .allStrR B.ZVar Z₃ B.mLenN _
    (ball_cons ⟨by dsimp only; exact Nat.ne_of_lt hZ₃, B.lenY_strFree hV Z₃⟩
      (lenCtx_fresh_of_gt (Nat.lt_trans hY₂L hZ₃)))
    (hMS _)
    (ball_cons (by
        simp only [SOFormula.hasFreeStrVar, SigmaB0Form.hasStrVar, SigmaB0Form.iff,
          SigmaB0Form.imp, NumTerm.hasStrVar, B.lenY_strFree hV Z₃, Nat.ne_of_lt hY₁Z₃,
          Nat.ne_of_lt hZ₃, decide_false, Bool.or_self])
      (ball_cons3 (free_of_str (B.al_strFresh hV c Z₃ hUZ₃ (Nat.lt_trans hY₂ν hZ₃)))
        (free_of_str (B.hypH_strFresh hV Y₁ Z₃ c hY₁U hY₁Z₃)) rfl
        (soList_fresh_of_gt (Nat.lt_trans hY₂Γ hZ₃))))
    ball_nil (Or.inr (by simp only [SOFormula.hasStrVar, hkb₂Z, NumTerm.hasStrVar, Bool.or_self])) ?_
  rw [renameStr_bAll]; simp only [numTermRenameStr]
  have hΓB := allSigmaOrPiB_cons (rank_s0 (.bAll p B.lenY (specBodyA Y₁ Y₂ p c))) hΓA
  refine .bAllR B.jVar j₃ _ _ hΓB rfl
    ⟨ball_cons2 hM_j hLY_j
        (fun _ hq => Nat.lt_trans (Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hq) hpL) hj₃),
     by simp only [NumTerm.maxVar]; exact Nat.max_lt.mpr ⟨hcpj, Nat.lt_of_le_of_lt (Nat.zero_le _) hcpj⟩,
     by rw [soFormula_maxNumVar_renameStr', soFormula_maxNumVar_renameStr']; exact hkb_j,
     ball_cons (by
        simp only [SOFormula.maxNumVar, SigmaB0Form.maxVar, SigmaB0Form.iff,
          SigmaB0Form.imp, NumTerm.maxVar, Nat.max_lt, hj₃, hLY_j, hcpj, and_self])
       (ball_cons3 (by simp only [SOFormula.maxNumVar]; exact Nat.max_lt.mpr ⟨hM_j, Nat.lt_trans hpν hj₃⟩)
        (B.hypH_maxNumVar_lt Y₁ c j₃ hcpj hj_j hM_j hkb_j)
        (Nat.max_lt.mpr ⟨hcpj, hk_j⟩)
        (fun _ hγ => Nat.lt_trans (Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ) hpΓ) hj₃)),
     ball_nil⟩ ?_
  rw [B.kb_inst_eq' Y₂ Z₃ j₃ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hZU (Nat.le_of_lt hUY₂)))]
  have hbH := B.kb_ren_hasBoundStrVar Y₁ Z₃ c (Nat.ne_of_lt hY₁Z₃) hUZ₃
  have hY₁Z := Nat.ne_of_gt (Nat.lt_of_lt_of_le hZU hY₁U)
  refine .andR _ _ (.impR _ _ ?_) (.impR _ _ ?_)
  · refine viSplitLtSucc (.var j₃) (.var c) m1 ?_ ?_
    · refine B.viInstA Y₁ Y₂ p c (.var j₃) (Nat.ne_of_lt hcp) m3 (B.vi_lt_lenY_lt j₃ c m0 m6) ?_
      refine viCut1 (.s0 (.mem (.var j₃) Y₁)) (rank_s0 _)
        (viV0Ext (Γ := [instA Y₁ Y₂ c (.var j₃), .mem (.var j₃) Y₂]) (Δ := [.mem (.var j₃) Y₁])
          (e0Cut (.and (.mem (.var j₃) Y₁) (.neg (.eq (.var j₃) (.var c))))
            (e0IffMP (.mem (.var j₃) Y₂) _) (.andL₁ _ _ (e0Ax _ m0)))
          (ball_cons2 m0 m2 ball_nil) (ball_sing m0)) ?_
      refine viCut1 (B.PI Y₁ j₃) (B.rank_PI hψ _ _)
        (B.vi_hypH_pos Y₁ Z₃ c j₃ hY₁Z m0 hbH m7 m2 m0) ?_
      refine B.viPosTransport hV hi hψ _ _ (rk_s3 (rk_s3 (allSigmaOrPiB_cons rAl (allSigmaOrPiB_cons rH
        (allSigmaOrPiB_cons (rank_s0 _) hΓ₀))))) Y₁ Y₂ j₃ hY₁U (Nat.le_of_lt hUY₂) hj₃0 ?_
      · intro s
        refine B.viInstA Y₁ Y₂ p c (B.slotPos (.var j₃) s) (Nat.ne_of_lt hcp) m6
          (B.vi_slot_lt_lenY j₃ c s m0 m3 (.tail _ (.tail _ m7))) ?_
        exact viV0Ext (Γ := [instA Y₁ Y₂ c (B.slotPos (.var j₃) s), .lt (.var c) B.K])
          (Δ := [(SigmaB0Form.mem (B.slotPos (.var j₃) s) Y₁).iff
            (.mem (B.slotPos (.var j₃) s) Y₂)])
          (e0Cut (.neg (.eq (B.slotPos (.var j₃) s) (.var c)))
            (.negR _ (e0ArithBot [.eq (B.slotPos (.var j₃) s) (.var c), .lt (.var c) B.K]
              (ball_cons2 rfl rfl ball_nil)
              (fun ρ L' h => B.sat_slotPos_ne_c j₃ c s ρ L' (h _ m1) (h _ m0)) (sub2 m0 m2)))
            (e0Lift (sub2 m1 m0) (v0SpecA_bit (.mem (B.slotPos (.var j₃) s) Y₁)
              (.mem (B.slotPos (.var j₃) s) Y₂) (.eq (B.slotPos (.var j₃) s) (.var c)))))
          (ball_cons2 m0 (.tail _ (.tail _ (.tail _ m7))) ball_nil) (ball_sing m0)
    · refine B.viInstA Y₁ Y₂ p c (.var j₃) (Nat.ne_of_lt hcp) m3 (B.vi_lt_lenY_eq j₃ c m0 m6) ?_
      exact viV0Ext (Γ := [instA Y₁ Y₂ c (.var j₃), .eq (.var j₃) (.var c), .mem (.var j₃) Y₂])
        (Δ := [])
        (e0Cut (.neg (.mem (.var j₃) Y₂))
          (e0Lift (sub2 m0 m1)
            (v0SpecA_selc (.mem (.var j₃) Y₁) (.mem (.var j₃) Y₂) (.eq (.var j₃) (.var c))))
          (e0Contra (.mem (.var j₃) Y₂) m3 m0))
        (ball_cons3 m0 m1 m2 ball_nil) ball_nil
  · refine viSplitLtSucc (.var j₃) (.var c) m1 ?_ ?_
    · refine B.viInstA Y₁ Y₂ p c (.var j₃) (Nat.ne_of_lt hcp) m3 (B.vi_lt_lenY_lt j₃ c m0 m6) ?_
      refine viCut1 (.s0 (.neg (.mem (.var j₃) Y₁))) (rank_s0 _)
        (viV0Ext (Γ := [instA Y₁ Y₂ c (.var j₃), .neg (.mem (.var j₃) Y₂), .lt (.var j₃) (.var c)])
          (Δ := [.neg (.mem (.var j₃) Y₁)])
          (e0Cut (.neg (.eq (.var j₃) (.var c)))
            (.negR _ (e0ArithBot [.eq (.var j₃) (.var c), .lt (.var j₃) (.var c)]
              (ball_cons2 rfl rfl ball_nil)
              (fun ρ L' h => by
                have h1 := h _ m0; have h2 := h _ m1
                simp only [satArithAtom, NumTerm.evalLen] at h1 h2
                exact Nat.ne_of_lt (of_decide_eq_true h2) (of_decide_eq_true h1))
              (sub2 m0 m3)))
            (e0Lift (ball_cons m1 (sub2 m2 m0))
              (v0SpecA_neg (.mem (.var j₃) Y₁) (.mem (.var j₃) Y₂) (.eq (.var j₃) (.var c)))))
          (ball_cons3 m0 m2 m1 ball_nil) (ball_sing m0)) ?_
      exact B.vi_hypH_neg Y₁ Z₃ c j₃ hY₁Z m0 hbH m7 m2 m0
    · have hνZ₃ : (B.nuC c).hasStrVar Z₃ = false :=
        SOFormula.hasStrVar_of_gt _ (Nat.lt_trans hY₂ν hZ₃)
      have hnZ₃ : B.negArmBody.hasStrVar Z₃ = false :=
        soFormula_hasStrVar_renameStr_false 1 B.ZVar Z₃
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le B.ZVar_lt_UVar hUZ₃)).symm _
          (B.ψAt_strFresh _ (Nat.le_of_lt (Nat.lt_of_lt_of_le hYU hUZ₃)))
      refine viFront (.allStr B.ZVar B.mLenN (.neg (B.nuC c))) (.tail _ (.tail _ (.tail _ (.tail _ m0)))) ?_
      refine .allStrRename B.ZVar Z₃ B.mLenN _ m0 (Or.inr (bnd_of_str hνZ₃)) ?_
      rw [show (SOFormula.neg (B.nuC c)).renameStr B.ZVar Z₃ = .neg ((B.nuC c).renameStr B.ZVar Z₃)
        from rfl]
      refine .negR _ (viFront (.neg ((B.nuC c).renameStr B.ZVar Z₃)) m1
        (.negL ((B.nuC c).renameStr B.ZVar Z₃) ?_))
      have rnν : IsSigmaOrPiB (max 1 (i + 1)) (.neg ((B.nuC c).renameStr B.ZVar Z₃)) = true :=
        rank_of_isSigmaB (k := i - 1) (Nat.le_trans (Nat.sub_le _ _) (Nat.le_succ _))
          (by simp only [nuC, isSigmaB_neg, isPiB_renameStr, isPiB_substNum, B.negArmBody_isPiB hψ])
      have rN' : IsSigmaOrPiB (max 1 (i + 1)) (B.negArmBody.renameStr B.ZVar Z₃) = true :=
        rank_prev (by simp only [isPiB_renameStr, B.negArmBody_isPiB hψ])
      refine viChain _ ((B.NI Z₃ j₃).substNum j₃ (.var c)) _
        (by simp only [isSigmaOrPiB_substNum, B.rank_NI hψ Z₃ j₃])
        ((vi_eq_var_congr_pair j₃ c _ (allSigmaOrPiB_cons rnν (rk_s2 (rk_s2 (allSigmaOrPiB_cons rAl
          (allSigmaOrPiB_cons rH (allSigmaOrPiB_cons (rank_s0 _) hΓ₀))))))
          (viAxMem _ m1) _ (B.rank_NI hψ _ _)).1) ?_
      refine viChain _ (B.NI Z₃ c) _ (B.rank_NI hψ _ _)
        ((vi_substNum_var_chain_pair _ B.jVar j₃ c _ rN'
          (soHasFreeNum_of_gt' _ _ (by rw [soFormula_maxNumVar_renameStr']; exact hneg_j))).1) ?_
      exact viCanonHead _ _ (B.rank_NI hψ _ _)
        (toSOCanonSO_renameStr_substNum_comm B.ZVar Z₃ B.jVar c B.negArmBody
          (Or.inr (bnd_of_str hνZ₃)) (Or.inr (bnd_of_str hnZ₃))).symm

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
  simp only [instE, slotI, slotIZ, slotPos, K, SigmaB0Form.iff, SigmaB0Form.imp,
    SigmaB0Form.substNumRaw, NumTerm.substNum, B.mLenN_substNum_of_gt p hMp, Ne.symm hpc,
    Ne.symm hpb, hkp, ↓reduceIte]

private theorem instE_bound (B : BatchLayout) (Y₁ Y₂ Z₀ bb c : Nat) (s : NumTerm) (v : Nat)
    (hv : v ≠ bb) : b0HasBoundNum v (B.instE Y₁ Y₂ Z₀ bb c s) = false := by
  simp only [b0HasBoundNum, instE, slotI, slotIZ, SigmaB0Form.iff, SigmaB0Form.imp, Ne.symm hv,
    decide_false, Bool.or_self]

private theorem slotPos_substNum (B : BatchLayout) (j v : Nat) (s : NumTerm) (hk : B.kVar ≠ v)
    (hj : j ≠ v) (hM : B.mLenN.maxVar < v) :
    (B.slotPos (.var j) (.var v)).substNum v s = B.slotPos (.var j) s := by
  simp only [slotPos, K, NumTerm.substNum, hk, hj, B.mLenN_substNum_of_gt v hM, ↓reduceIte]

private theorem slotPos_noVar (B : BatchLayout) (j w bb : Nat) (hk : B.kVar ≠ bb) (hj : j ≠ bb)
    (hw : w ≠ bb) (hM : B.mLenN.maxVar < bb) :
    numHasNumVar bb (B.slotPos (.var j) (.var w)) = false := by
  simp only [slotPos, K, numHasNumVar, beq_eq_false_iff_ne.mpr hk, beq_eq_false_iff_ne.mpr hj,
    beq_eq_false_iff_ne.mpr hw, numHasNumVar_of_gt' bb B.mLenN hM, Bool.or_self]

private theorem slotPos_hasStrVar (B : BatchLayout) (hV : B.Valid) (t : NumTerm)
    (ht : ∀ Z, t.hasStrVar Z = false) (s : NumTerm) (hs : ∀ Z, s.hasStrVar Z = false) (Z : Nat) :
    (B.slotPos t s).hasStrVar Z = false := by
  simp only [slotPos, K, NumTerm.hasStrVar, ht, hs, B.mLenN_hasStrVar_false hV, Bool.or_self]

private theorem slotBody_subst (B : BatchLayout) (bb c z : Nat) (P : NumTerm)
    (hP : numHasNumVar bb P = false) (hbc : bb ≠ c) (hbk : B.kVar ≠ bb)
    (hbM : B.mLenN.maxVar < bb) :
    (SigmaB0Form.eq P (B.slotPos (.var c) (.var bb))).substNum bb (.var z) =
      .eq P (B.slotPos (.var c) (.var z)) := by
  rw [b0NoBinders_substNum_eq_raw' _ _ (.eq P (B.slotPos (.var c) (.var bb))) trivial]
  simp only [SigmaB0Form.substNumRaw, NumTerm.substNum, slotPos, K, B.mLenN_substNum_of_gt bb hbM, hbk,
    Ne.symm hbc, numTerm_substNum_unused_eq' _ _ _ hP, ↓reduceIte]

private theorem slotBodyZ_subst (B : BatchLayout) (Z₀ bb c z : Nat) (P : NumTerm)
    (hP : numHasNumVar bb P = false) (hbc : bb ≠ c) (hbk : B.kVar ≠ bb)
    (hbM : B.mLenN.maxVar < bb) :
    (SigmaB0Form.and (.eq P (B.slotPos (.var c) (.var bb))) (.mem (.var bb) Z₀)).substNum bb
        (.var z) = .and (.eq P (B.slotPos (.var c) (.var z))) (.mem (.var z) Z₀) := by
  rw [b0NoBinders_substNum_eq_raw' _ _ (.and (.eq P (B.slotPos (.var c) (.var bb))) (.mem (.var bb) Z₀))
    ⟨trivial, trivial⟩]
  simp only [SigmaB0Form.substNumRaw, NumTerm.substNum, slotPos, K, B.mLenN_substNum_of_gt bb hbM, hbk,
    Ne.symm hbc, numTerm_substNum_unused_eq' _ _ _ hP, ↓reduceIte]

private def v0SlotBot (B : BatchLayout) (c z : Nat) (P : NumTerm) (Γa : List SigmaB0Form)
    (hΓa : ∀ b ∈ Γa, b.isArithAtom = true)
    (hcon : ∀ ρ L, (∀ b ∈ Γa, satArithAtom ρ L b = true) →
      satArithAtom ρ L (.lt (.var z) B.mLenN) = true →
      satArithAtom ρ L (.eq P (B.slotPos (.var c) (.var z))) = true → False) :
    V0ExtProof (.lt (.var z) B.mLenN :: .eq P (B.slotPos (.var c) (.var z)) :: Γa) [] :=
  e0ArithBot _ (ball_cons2 rfl rfl hΓa)
    (fun ρ L h => hcon ρ L (fun b hb => h b (.tail _ (.tail _ hb))) (h _ m0) (h _ m1))
    (fun _ h => h)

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
    ⟨hz.1, hz.2.1, hz.2.2, ball_nil⟩ (by
      rw [B.slotBody_subst bb c z P hP hbc hbk hbM]
      exact B.v0SlotBot c z P Γa hΓa hcon))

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
    ⟨hz.1, hz.2.1, hz.2.2, ball_nil⟩ (by
      rw [B.slotBodyZ_subst Z₀ bb c z P hP hbc hbk hbM]
      refine e0Lift (Γ := .lt (.var z) B.mLenN :: .and (.eq P (B.slotPos (.var c) (.var z)))
        (.mem (.var z) Z₀) :: Γa) (fun _ h => h) ?_
      refine e0Cut (.eq P (B.slotPos (.var c) (.var z)))
        (e0Lift (Γ := [.and (.eq P (B.slotPos (.var c) (.var z))) (.mem (.var z) Z₀)])
          (sub1 m1) (.andL₁ _ _ (.ax _))) ?_
      exact .struct (ball_cons2 m1 m0 fun _ hb => .tail _ (.tail _ (.tail _ hb))) ball_nil
        (B.v0SlotBot c z P Γa hΓa hcon)))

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
  have hs := B.slotPos_maxVar_lt hz3 hz1 (a := .var c) (b := .var bb) hz4 hz5
  have hzI : (SigmaB0Form.eq P (B.slotPos (.var c) (.var bb))).maxVar < z := Nat.max_lt.mpr ⟨hz2, hs⟩
  have hzIZ : (SigmaB0Form.and (.eq P (B.slotPos (.var c) (.var bb))) (.mem (.var bb) Z₀)).maxVar <
      z := Nat.max_lt.mpr ⟨hzI, hz5⟩
  refine e0Cut (.neg (.eq P (.var c))) (e0Lift (fun _ h => .tail _ h)
    (.negR _ (e0ArithBot (.eq P (.var c) :: Γa) (ball_cons rfl hΓa)
      (fun ρ L h => hne ρ L (fun b hb => h b (.tail _ hb)) (h _ m0)) (fun _ h => h)))) ?_
  refine e0Cut (.neg (B.slotIZ Z₀ bb c P))
    (e0Lift (fun _ h => .tail _ (.tail _ h))
      (B.v0NotSlotIZ Z₀ bb c z P Γa hΓa hP hbc hbk hbM ⟨hz1, hzIZ, hz6⟩ hcon)) ?_
  refine e0Cut (.neg (B.slotI bb c P))
    (e0Lift (fun _ h => .tail _ (.tail _ (.tail _ h)))
      (B.v0NotSlotI bb c z P Γa hΓa hP hbc hbk hbM ⟨hz1, hzI, hz6⟩ hcon)) ?_
  exact e0Lift (ball_cons2 m3 m2 (sub2 m1 m0))
    (v0SpecE_bit (.mem P Y₁) (.mem P Y₂) (.eq P (.var c)) (B.slotIZ Z₀ bb c P) (B.slotI bb c P))

/-- Bit agreement `Z₀[w] ↔ Y₂[K + (c·M + w)]` inside the new slot, from the witness-extension spec. -/
private def v0InCore (B : BatchLayout) (Y₁ Y₂ Z₀ bb c w z : Nat) (hbc : bb ≠ c)
    (hbk : B.kVar ≠ bb) (hbM : B.mLenN.maxVar < bb) (hbw : w ≠ bb)
    (hz : B.mLenN.maxVar < z ∧ B.kVar < z ∧ c < z ∧ bb < z ∧ w < z) :
    V0ExtProof (B.instE Y₁ Y₂ Z₀ bb c (B.slotPos (.var c) (.var w)) ::
      [.lt (.var w) B.mLenN, .lt (.var c) B.K])
      [(SigmaB0Form.mem (.var w) Z₀).iff (.mem (B.slotPos (.var c) (.var w)) Y₂)] := by
  obtain ⟨hz1, hz2, hz3, hz4, hz5⟩ := hz
  let sw := B.slotPos (.var c) (.var w)
  have hP : numHasNumVar bb sw = false := B.slotPos_noVar c w bb hbk (Ne.symm hbc) hbw hbM
  have hCw := B.slotPos_maxVar_lt hz2 hz1 (a := .var c) (b := .var w) hz3 hz5
  have hCb := B.slotPos_maxVar_lt hz2 hz1 (a := .var c) (b := .var bb) hz3 hz4
  refine e0Cut (.neg (.eq sw (.var c)))
    (.negR _ (e0ArithBot [.eq sw (.var c), .lt (.var c) B.K]
      (ball_cons2 rfl rfl ball_nil) (fun ρ L h => B.sat_slotPos_ne_c c c (.var w) ρ L (h _ m1) (h _ m0))
      (sub2 m0 m3))) ?_
  refine e0Cut (B.slotI bb c sw)
    (e0Lift (Γ := [.lt (.var w) B.mLenN]) (sub1 m2)
      (.bExR bb B.mLenN (.var w) _ (by
        rw [B.slotBody_subst bb c w _ hP hbc hbk hbM]
        exact e0Arith [] (.eq sw sw) ball_nil rfl
          (fun _ _ _ => by simp only [satArithAtom, decide_true]) ball_nil m0))) ?_
  have hZ1 : V0ExtProof [B.slotIZ Z₀ bb c sw, .lt (.var w) B.mLenN] [.mem (.var w) Z₀] := by
    refine .bExL bb z B.mLenN _ ⟨hz1, Nat.max_lt.mpr ⟨Nat.max_lt.mpr ⟨hCw, hCb⟩, hz4⟩,
      ball_sing (Nat.max_lt.mpr ⟨hz5, hz1⟩), ball_sing hz5⟩ ?_
    rw [B.slotBodyZ_subst Z₀ bb c z _ hP hbc hbk hbM]
    refine e0Cut (.eq sw (B.slotPos (.var c) (.var z)))
      (e0Lift (Γ := [.and (.eq sw (B.slotPos (.var c) (.var z))) (.mem (.var z) Z₀)])
        (sub1 m1) (.andL₁ _ _ (.ax _))) ?_
    refine e0Cut (.mem (.var z) Z₀)
      (e0Lift (Γ := [.and (.eq sw (B.slotPos (.var c) (.var z))) (.mem (.var z) Z₀)])
        (sub1 m2) (.andL₂ _ _ (.ax _))) ?_
    refine e0Cut (.eq (.var z) (.var w))
      (e0Arith [.eq sw (B.slotPos (.var c) (.var z))] _ (ball_sing rfl) rfl (fun ρ L h => by
          have h0 := h _ m0
          simp only [sw, satArithAtom, NumTerm.evalLen, K, slotPos] at h0 ⊢
          exact decide_eq_true (Nat.add_left_cancel (Nat.add_left_cancel (of_decide_eq_true h0))).symm)
        (sub1 m1) m0) ?_
    exact e0Lift (sub2 m0 m1) (.basicMemCong (.var z) (.var w) Z₀)
  have hZ2 : V0ExtProof [.mem (.var w) Z₀, .lt (.var w) B.mLenN] [B.slotIZ Z₀ bb c sw] :=
    e0Lift (Γ := [.lt (.var w) B.mLenN, .mem (.var w) Z₀]) (sub2 m1 m0)
      (.bExR bb B.mLenN (.var w) _ (by
        rw [B.slotBodyZ_subst Z₀ bb c w _ hP hbc hbk hbM]
        exact .andR _ _
          (e0Arith [] (.eq sw sw) ball_nil rfl
            (fun _ _ _ => by simp only [satArithAtom, decide_true]) ball_nil m0)
          (.ax _)))
  exact e0Lift (ball_cons3 m2 m1 m0 (ball_sing m3))
    (v0SpecE_wit (.mem sw Y₁) (.mem sw Y₂) (.eq sw (.var c)) (B.slotIZ Z₀ bb c sw)
      (B.slotI bb c sw) (.mem (.var w) Z₀) [.lt (.var w) B.mLenN] hZ1 hZ2)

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
  viCut1 _ hr (viStructL (fun _ h => .tail _ h) h) (viStructL (sub2 m0 m1) (viIffL₁ _ _))

private theorem instE_cap (B : BatchLayout) (Y₁ Y₂ Z₀ p bb c : Nat) (s : NumTerm)
    (hbs : numHasNumVar bb s = false) (hpb : p ≠ bb) :
    b0HasBoundNum p (B.instE Y₁ Y₂ Z₀ bb c (.var p)) = false ∧
      ∀ v, numHasNumVar v s = true → b0HasBoundNum v (B.instE Y₁ Y₂ Z₀ bb c (.var p)) = false :=
  ⟨B.instE_bound _ _ _ _ _ _ _ hpb, fun _ hv => B.instE_bound _ _ _ _ _ _ _ (by
    rintro rfl; rw [hbs] at hv; exact Bool.false_ne_true hv)⟩

private theorem instE_maxNumVar_lt (B : BatchLayout) (Y₁ Y₂ Z₀ p bb c j : Nat)
    (hK : B.kVar < j) (hM : B.mLenN.maxVar < j) (hLY : B.lenY.maxVar < j)
    (hp : p < j) (hbb : bb < j) (hc : c < j) :
    (SOFormula.s0 (.bAll p B.lenY (B.instE Y₁ Y₂ Z₀ bb c (.var p)))).maxNumVar < j := by
  simp only [SOFormula.maxNumVar, SigmaB0Form.maxVar, instE, slotI, slotIZ, SigmaB0Form.iff,
    SigmaB0Form.imp, slotPos, K, NumTerm.maxVar, Nat.max_lt, hLY, hM, hK, hp, hbb, hc, and_self]

/-- Fresh-variable bit fact for a slot `j₃ < c` outside the new slot. -/
private def vi_bitFact_out (B : BatchLayout) (hV : B.Valid) {i : Nat} (Y₁ Y₂ Z₀ p bb c j₃ v : Nat)
    (hcc : B.cVar ≤ c) (hcp : c < p) (hpb : p < bb) (hbj : bb < j₃) (hjv : j₃ < v) :
    ViProof (i + 1) [] [.s0 (.bAll p B.lenY (B.instE Y₁ Y₂ Z₀ bb c (.var p))),
      .s0 (.lt (.var j₃) (.var c)), .s0 (.lt (.var c) B.K)]
      [.s0 (.bAll v B.mLenN ((SigmaB0Form.mem (B.slotPos (.var j₃) (.var v)) Y₁).iff
        (.mem (B.slotPos (.var j₃) (.var v)) Y₂)))] := by
  have hcb := Nat.lt_trans hcp hpb; have hcj := Nat.lt_trans hcb hbj
  have hbv := Nat.lt_trans hbj hjv; have hv1 := Nat.lt_succ_self v; have hv12 := Nat.lt_succ_self (v + 1)
  have hjs := Nat.lt_trans hjv hv1; have hbs := Nat.lt_trans hbv hv1
  have hcs := Nat.lt_trans hcj hjs; have hps := Nat.lt_trans (Nat.lt_trans hpb hbj) hjs
  obtain ⟨hk_p, _, hM_p, _, _, _, _⟩ := B.var_bounds hcc hcp
  have hk_b := Nat.lt_trans hk_p hpb; have hM_b := Nat.lt_trans hM_p hpb
  have hk_j := Nat.lt_trans hk_b hbj; have hM_j := Nat.lt_trans hM_b hbj
  obtain ⟨hk_s, _, hM_s, hLY_s, _, _, _⟩ := B.var_bounds hcc hcs
  refine .s0LiftR (S0Lift.bAll _ _ _) ?_
  refine .bAllR v (v + 1) B.mLenN _ (rk_s3 rfl) rfl
    ⟨ball_nil, hM_s, by
        simp only [SOFormula.maxNumVar, SigmaB0Form.maxVar, SigmaB0Form.iff, SigmaB0Form.imp,
          slotPos, K, NumTerm.maxVar, Nat.max_lt, hk_s, hM_s, hjs, hv1, and_self],
     ball_cons3 (B.instE_maxNumVar_lt Y₁ Y₂ Z₀ p bb c (v + 1) hk_s hM_s hLY_s hps hbs hcs)
       (Nat.max_lt.mpr ⟨hjs, hcs⟩) (Nat.max_lt.mpr ⟨hcs, hk_s⟩) ball_nil,
     ball_nil⟩ ?_
  show ViProof _ _ _ [.s0 (SigmaB0Form.substNum v (.var (v + 1)) _)]
  rw [b0NoBinders_substNum_eq_raw' _ _ ((SigmaB0Form.mem (B.slotPos (.var j₃) (.var v)) Y₁).iff
    (.mem (B.slotPos (.var j₃) (.var v)) Y₂)) (b0NoBinders_iff trivial trivial)]
  simp only [substNumRaw_iff, SigmaB0Form.substNumRaw,
    B.slotPos_substNum j₃ v _ (Nat.ne_of_lt (Nat.lt_trans hk_j hjv)) (Nat.ne_of_lt hjv)
      (Nat.lt_trans hM_j hjv)]
  let sv := B.slotPos (.var j₃) (.var (v + 1))
  have hPno := B.slotPos_noVar j₃ (v + 1) bb (Nat.ne_of_lt hk_b) (Nat.ne_of_gt hbj)
    (Nat.ne_of_gt hbs) hM_b
  have hcapP := B.instE_cap Y₁ Y₂ Z₀ p bb c sv hPno (Nat.ne_of_lt hpb)
  refine viS0InstCap p B.lenY sv _ (B.slotPos_hasStrVar hV _ (fun _ => rfl) _ (fun _ => rfl))
    hcapP.1 hcapP.2 m1 (B.vi_slot_lt_lenY j₃ c _ m0 m2 m3) ?_
  rw [B.instE_subst Y₁ Y₂ Z₀ p bb c (Nat.ne_of_lt hcp).symm (Nat.ne_of_lt hpb)
    (Nat.ne_of_lt hk_p) hM_p]
  exact viV0Ext (Γ := B.instE Y₁ Y₂ Z₀ bb c sv ::
      [.lt (.var (v + 1)) B.mLenN, .lt (.var j₃) (.var c), .lt (.var c) B.K])
    (Δ := [(SigmaB0Form.mem sv Y₁).iff (.mem sv Y₂)])
    (B.v0OutCore Y₁ Y₂ Z₀ bb c (v + 2) _ _ (ball_cons3 rfl rfl rfl ball_nil) hPno
      (Nat.ne_of_lt hcb).symm (Nat.ne_of_lt hk_b) hM_b
      ⟨Nat.lt_trans hM_s hv12, B.slotPos_maxVar_lt (Nat.lt_trans hk_s hv12) (Nat.lt_trans hM_s hv12)
        (Nat.lt_trans hjs hv12) hv12, Nat.lt_trans hk_s hv12, Nat.lt_trans hcs hv12,
        Nat.lt_trans hbs hv12,
        ball_cons3 (Nat.max_lt.mpr ⟨hv12, Nat.lt_trans hM_s hv12⟩)
          (Nat.max_lt.mpr ⟨Nat.lt_trans hjs hv12, Nat.lt_trans hcs hv12⟩)
          (Nat.max_lt.mpr ⟨Nat.lt_trans hcs hv12, Nat.lt_trans hk_s hv12⟩) ball_nil⟩
      (fun ρ L' h he => B.sat_slotPos_ne_c j₃ c _ ρ L' (h _ m2) he)
      (fun ρ L' h _ he => by
        have h0 := h _ m0; have h1 := h _ m1
        simp only [sv, satArithAtom, NumTerm.evalLen, K, slotPos] at h0 h1 he
        have hlt := Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left
            (slot_lt_aux _ _ _ _ (of_decide_eq_true h1) (of_decide_eq_true h0)) (ρ B.kVar))
          (Nat.add_le_add_left (Nat.le_add_right _ (ρ (v + 2))) (ρ B.kVar))
        rw [of_decide_eq_true he] at hlt; exact Nat.lt_irrefl _ hlt))
    (ball_cons2 m0 m1 (ball_cons2 m3 m4 ball_nil)) (ball_sing m0)

/-- Fresh-variable bit fact for the new slot `c`, linking `Y₂` to the witness string `Z₀`. -/
private def vi_bitFact_in (B : BatchLayout) (hV : B.Valid) {i : Nat} (Y₁ Y₂ Z₀ p bb c v : Nat)
    (hcc : B.cVar ≤ c) (hcp : c < p) (hpb : p < bb) (hbv : bb < v) :
    ViProof (i + 1) [] [.s0 (.bAll p B.lenY (B.instE Y₁ Y₂ Z₀ bb c (.var p))), .s0 (.lt (.var c) B.K)]
      [.s0 (.bAll v B.mLenN ((SigmaB0Form.mem (.var v) Z₀).iff
        (.mem (B.slotPos (.var c) (.var v)) Y₂)))] := by
  have hcb := Nat.lt_trans hcp hpb; have hv1 := Nat.lt_succ_self v; have hv12 := Nat.lt_succ_self (v + 1)
  have hbs := Nat.lt_trans hbv hv1; have hcs := Nat.lt_trans hcb hbs
  have hps := Nat.lt_trans hpb hbs; have hcv := Nat.lt_trans hcb hbv
  obtain ⟨hk_p, _, hM_p, _, _, _, _⟩ := B.var_bounds hcc hcp
  have hk_b := Nat.lt_trans hk_p hpb; have hM_b := Nat.lt_trans hM_p hpb
  have hk_v := Nat.lt_trans hk_b hbv; have hM_v := Nat.lt_trans hM_b hbv
  obtain ⟨hk_s, _, hM_s, hLY_s, _, _, _⟩ := B.var_bounds hcc hcs
  refine .s0LiftR (S0Lift.bAll _ _ _) ?_
  refine .bAllR v (v + 1) B.mLenN _ (rk_s2 rfl) rfl
    ⟨ball_nil, hM_s, by
        simp only [SOFormula.maxNumVar, SigmaB0Form.maxVar, SigmaB0Form.iff, SigmaB0Form.imp,
          slotPos, K, NumTerm.maxVar, Nat.max_lt, hk_s, hM_s, hcs, hv1, and_self],
     ball_cons2 (B.instE_maxNumVar_lt Y₁ Y₂ Z₀ p bb c (v + 1) hk_s hM_s hLY_s hps hbs hcs)
       (Nat.max_lt.mpr ⟨hcs, hk_s⟩) ball_nil,
     ball_nil⟩ ?_
  show ViProof _ _ _ [.s0 (SigmaB0Form.substNum v (.var (v + 1)) _)]
  rw [b0NoBinders_substNum_eq_raw' _ _ ((SigmaB0Form.mem (.var v) Z₀).iff
    (.mem (B.slotPos (.var c) (.var v)) Y₂)) (b0NoBinders_iff trivial trivial)]
  simp only [substNumRaw_iff, SigmaB0Form.substNumRaw,
    B.slotPos_substNum c v _ (Nat.ne_of_lt hk_v) (Nat.ne_of_lt hcv) hM_v]
  simp only [NumTerm.substNum, ↓reduceIte]
  let sv := B.slotPos (.var c) (.var (v + 1))
  have hcapP := B.instE_cap Y₁ Y₂ Z₀ p bb c sv
    (B.slotPos_noVar c (v + 1) bb (Nat.ne_of_lt hk_b) (Nat.ne_of_lt hcb) (Nat.ne_of_gt hbs) hM_b)
    (Nat.ne_of_lt hpb)
  refine viS0InstCap p B.lenY sv _ (B.slotPos_hasStrVar hV _ (fun _ => rfl) _ (fun _ => rfl))
    hcapP.1 hcapP.2 m1
    (viArithImp [.lt (.var (v + 1)) B.mLenN, .lt (.var c) B.K] (.lt sv B.lenY)
      (ball_cons2 rfl rfl ball_nil) rfl (fun ρ L' h => by
        have ha := h _ m0; have hb := h _ m1
        simp only [sv, satArithAtom, NumTerm.evalLen, K, lenY, slotPos] at ha hb ⊢
        exact decide_eq_true (Nat.add_lt_add_left (slot_lt_aux _ _ _ _
          (of_decide_eq_true hb) (of_decide_eq_true ha)) _))
      (ball_cons2 m0 m2 ball_nil) m0) ?_
  rw [B.instE_subst Y₁ Y₂ Z₀ p bb c (Nat.ne_of_lt hcp).symm (Nat.ne_of_lt hpb)
    (Nat.ne_of_lt hk_p) hM_p]
  exact viV0Ext (B.v0InCore Y₁ Y₂ Z₀ bb c (v + 1) (v + 2) (Nat.ne_of_lt hcb).symm
      (Nat.ne_of_lt hk_b) hM_b (Nat.ne_of_gt hbs)
      ⟨Nat.lt_trans hM_s hv12, Nat.lt_trans hk_s hv12, Nat.lt_trans hcs hv12, Nat.lt_trans hbs hv12,
        hv12⟩)
    (ball_cons3 m0 m1 m3 ball_nil) (ball_sing m0)

private theorem mem_zero_substNum (Z₀ : Nat) (s : NumTerm) :
    (SigmaB0Form.mem (.var 0) Z₀).substNum 0 s = .mem s Z₀ := by
  rw [b0NoBinders_substNum_eq_raw' 0 s (.mem (.var 0) Z₀) trivial]
  simp only [SigmaB0Form.substNumRaw, NumTerm.substNum, ↓reduceIte]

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
  have hYU := Nat.lt_trans B.YVar_lt_ZVar hZU
  have hUZ₀ := Nat.lt_of_le_of_lt hY₁U hY₁₀
  have hUY₂ := Nat.lt_trans hUZ₀ hY₂
  have hUZ₃ := Nat.le_trans (Nat.le_of_lt hUY₂) (Nat.le_of_lt hZ₃)
  have hY₁₂ := Nat.lt_trans hY₁₀ hY₂
  have hZ₀Z₃ := Nat.lt_trans hY₂ hZ₃
  have hY₁Z₃ := Nat.lt_trans hY₁₂ hZ₃
  have hcb := Nat.lt_trans hcp hpb; have hcj := Nat.lt_trans hcb hbj
  have hpj := Nat.lt_trans hpb hbj; have hcv := Nat.lt_trans hcj hjv
  have hbv := Nat.lt_trans hbj hjv; have hv1 := Nat.lt_succ_self v
  have hcs := Nat.lt_trans hcv hv1; have hbs := Nat.lt_trans hbv hv1; have hjs := Nat.lt_trans hjv hv1
  obtain ⟨hk_p, _, hM_p, hLY_p, _, _, _⟩ := B.var_bounds hcc hcp
  obtain ⟨hk_j, hj_j, hM_j, hLY_j, hkb_j, hpos_j, _⟩ := B.var_bounds hcc hcj
  have hk_b := Nat.lt_trans hk_p hpb; have hM_b := Nat.lt_trans hM_p hpb
  have hk_s := Nat.lt_trans (Nat.lt_trans hk_j hjv) hv1; have hM_s := Nat.lt_trans (Nat.lt_trans hM_j hjv) hv1
  have hj₃0 : j₃ ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk_j)
  have hc0 : c ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le B.var_order.1 hcc))
  have hY₁Z := Nat.ne_of_gt (Nat.lt_of_lt_of_le hZU hY₁U)
  have hMS := B.mLenN_hasStrVar_false hV
  have rH := B.rank_hypH hi hψ Y₁ c
  have rW : IsSigmaOrPiB (max 1 (i + 1)) ((B.nuC c).renameStr B.ZVar Z₀) = true :=
    rank_prev (by simp only [nuC, isPiB_renameStr, isPiB_substNum, B.negArmBody_isPiB hψ])
  have hHS : ∀ W, Y₁ < W → (B.hypH Y₁ c).hasStrVar W = false :=
    fun W hW => B.hypH_strFresh hV Y₁ W c hY₁U hW
  have hc1S : ∀ Z, (NumTerm.add (.var c) .one).hasStrVar Z = false := fun _ => rfl
  have hνS : ∀ W, Z₀ ≤ W → (B.nuC c).hasStrVar W = false :=
    fun W hW => SOFormula.hasStrVar_of_gt _ (Nat.lt_of_lt_of_le hZ₀ν hW)
  have hWS : ∀ W, Z₀ < W → ((B.nuC c).renameStr B.ZVar Z₀).hasStrVar W = false :=
    fun W hW => soFormula_hasStrVar_renameStr_false B.ZVar Z₀ W (Nat.ne_of_gt hW) _
      (hνS W (Nat.le_of_lt hW))
  refine .exStrL B.ZVar Z₀ B.mLenN _ (lenCtx_fresh_of_gt hZ₀L) (hMS _)
    (ball_cons2 (free_of_str (hHS Z₀ hY₁₀)) rfl (soList_fresh_of_gt hZ₀Γ))
    (ball_sing (free_of_str (B.prefTruth_strFresh hV _ hc1S Z₀ (Nat.le_of_lt hUZ₀))))
    (Or.inr (hνS Z₀ (Nat.le_refl _))) ?_
  have hΓA := allSigmaOrPiB_cons rW (allSigmaOrPiB_cons rH (allSigmaOrPiB_cons (rank_s0 (.lt (.var c) B.K)) hΓ₀))
  refine viCut1 _ (rank_exStr_s0 _ _ _)
    (ViProof.comp Y₂ B.lenY (.or (.eq (.var p) (.var c))
        (.or (B.slotIZ Z₀ bb c (.var p)) (.and (.neg (B.slotI bb c (.var p))) (.mem (.var p) Y₁))))
      p hLY_p (B.lenY_strFree hV Y₂) (by
        simp only [slotI, slotIZ, slotPos, K, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hMS,
          Nat.ne_of_lt hY₁₂, Nat.ne_of_lt hY₂, decide_false, Bool.or_self])) ?_
  refine .exStrL Y₂ Y₂ B.lenY _
    (ball_cons ⟨by dsimp only; exact Nat.ne_of_lt hY₂, hMS _⟩
      (lenCtx_fresh_of_gt (Nat.lt_trans hZ₀L hY₂)))
    (B.lenY_strFree hV Y₂)
    (ball_cons3 (free_of_str (hWS Y₂ hY₂)) (free_of_str (hHS Y₂ hY₁₂)) rfl
      (soList_fresh_of_gt (Nat.lt_trans hZ₀Γ hY₂)))
    (ball_sing (free_of_str (B.prefTruth_strFresh hV _ hc1S Y₂ (Nat.le_of_lt hUY₂)))) (Or.inl rfl) ?_
  rw [soFormula_renameStr_self Y₂]; dsimp only [prefTruth]
  refine .exStrRename B.YVar Y₂ B.lenY _ m0
    (Or.inr (bnd_of_str (B.prefBody_strFresh hV _ hc1S Y₂ (Nat.le_of_lt hUY₂)))) ?_
  rw [B.prefBody_renameStr hV]; simp only [numTermRenameStr]
  have hkb₂Z : (B.kernelBody.renameStr B.YVar Y₂).hasStrVar Z₃ = false :=
    soFormula_hasStrVar_renameStr_false B.YVar Y₂ Z₃ (Nat.ne_of_gt hZ₃) _
      (B.kernelBody_strFresh Z₃ hUZ₃)
  refine .allStrR B.ZVar Z₃ B.mLenN _
    (ball_cons2 ⟨by dsimp only; exact Nat.ne_of_lt hZ₃, B.lenY_strFree hV Z₃⟩
      ⟨by dsimp only; exact Nat.ne_of_lt hZ₀Z₃, hMS _⟩
      (lenCtx_fresh_of_gt (Nat.lt_trans hZ₀L hZ₀Z₃)))
    (hMS _)
    (ball_cons (by
        simp only [SOFormula.hasFreeStrVar, slotI, slotIZ, slotPos, K, SigmaB0Form.hasStrVar,
          SigmaB0Form.iff, SigmaB0Form.imp, NumTerm.hasStrVar, B.lenY_strFree hV Z₃, hMS,
          Nat.ne_of_lt hY₁Z₃, Nat.ne_of_lt hZ₃, Nat.ne_of_lt hZ₀Z₃, decide_false, Bool.or_self])
      (ball_cons3 (free_of_str (hWS Z₃ hZ₀Z₃)) (free_of_str (hHS Z₃ hY₁Z₃)) rfl
        (soList_fresh_of_gt (Nat.lt_trans hZ₀Γ hZ₀Z₃))))
    ball_nil (Or.inr (by simp only [SOFormula.hasStrVar, hkb₂Z, NumTerm.hasStrVar, Bool.or_self])) ?_
  rw [renameStr_bAll]; simp only [numTermRenameStr]
  have hΓB := allSigmaOrPiB_cons (rank_s0 (.bAll p B.lenY (B.instE Y₁ Y₂ Z₀ bb c (.var p)))) hΓA
  refine .bAllR B.jVar j₃ _ _ hΓB rfl
    ⟨ball_cons3 hM_j hLY_j hM_j
        (fun _ hq => Nat.lt_trans (Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hq) hpL) hpj),
     by simp only [NumTerm.maxVar]; exact Nat.max_lt.mpr ⟨hcj, Nat.lt_of_le_of_lt (Nat.zero_le _) hcj⟩,
     by rw [soFormula_maxNumVar_renameStr', soFormula_maxNumVar_renameStr']; exact hkb_j,
     ball_cons (B.instE_maxNumVar_lt Y₁ Y₂ Z₀ p bb c j₃ hk_j hM_j hLY_j hpj hbj hcj)
       (ball_cons3 (by rw [soFormula_maxNumVar_renameStr']; exact Nat.lt_trans hpν hpj)
        (B.hypH_maxNumVar_lt Y₁ c j₃ hcj hj_j hM_j hkb_j)
        (Nat.max_lt.mpr ⟨hcj, hk_j⟩)
        (fun _ hγ => Nat.lt_trans (Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ) hpΓ) hpj)),
     ball_nil⟩ ?_
  rw [B.kb_inst_eq' Y₂ Z₃ j₃ (Nat.ne_of_gt (Nat.lt_trans hZU hUY₂))]
  have hbH := B.kb_ren_hasBoundStrVar Y₁ Z₃ c (Nat.ne_of_lt hY₁Z₃) hUZ₃
  have hj₃S : ∀ Z, (NumTerm.var j₃).hasStrVar Z = false := fun _ => rfl
  have hj₃b : numHasNumVar bb (.var j₃) = false := by
    simp only [numHasNumVar, beq_eq_false_iff_ne]; exact Nat.ne_of_gt hbj
  have hcapJ := B.instE_cap Y₁ Y₂ Z₀ p bb c (.var j₃) hj₃b (Nat.ne_of_lt hpb)
  have hselOut := B.v0OutCore Y₁ Y₂ Z₀ bb c (v + 1) (.var j₃)
      [.lt (.var j₃) (.var c), .lt (.var c) B.K] (ball_cons2 rfl rfl ball_nil) hj₃b
      (Nat.ne_of_lt hcb).symm (Nat.ne_of_lt hk_b) hM_b
      ⟨hM_s, by simp only [NumTerm.maxVar]; exact hjs, hk_s, hcs, hbs,
        ball_cons2 (Nat.max_lt.mpr ⟨hjs, hcs⟩) (Nat.max_lt.mpr ⟨hcs, hk_s⟩) ball_nil⟩
      (fun ρ L' h he => by
        have h1 := h _ m0; simp only [satArithAtom, NumTerm.evalLen] at h1 he
        exact Nat.ne_of_lt (of_decide_eq_true h1) (of_decide_eq_true he))
      (fun ρ L' h _ he => by
        have h0 := h _ m0; have h1 := h _ m1
        simp only [satArithAtom, NumTerm.evalLen, K, slotPos] at h0 h1 he
        exact Nat.lt_irrefl _ (of_decide_eq_true he ▸ Nat.lt_of_lt_of_le
          (Nat.lt_trans (of_decide_eq_true h0) (of_decide_eq_true h1)) (Nat.le_add_right _ _)))
  have hE_subst := B.instE_subst Y₁ Y₂ Z₀ p bb c (Nat.ne_of_lt hcp).symm (Nat.ne_of_lt hpb)
    (Nat.ne_of_lt hk_p) hM_p
  refine .andR _ _ (.impR _ _ ?_) (.impR _ _ ?_)
  · refine viSplitLtSucc (.var j₃) (.var c) m1 ?_ ?_
    · refine viS0InstCap p B.lenY (.var j₃) _ hj₃S hcapJ.1 hcapJ.2 m3
        (B.vi_lt_lenY_lt j₃ c m0 m6) ?_
      rw [hE_subst]
      refine viCut1 (.s0 (.mem (.var j₃) Y₁)) (rank_s0 _)
        (viV0Ext (Γ := [B.instE Y₁ Y₂ Z₀ bb c (.var j₃), .lt (.var j₃) (.var c), .lt (.var c) B.K,
          .mem (.var j₃) Y₂]) (Δ := [.mem (.var j₃) Y₁])
          (e0Cut ((SigmaB0Form.mem (.var j₃) Y₁).iff (.mem (.var j₃) Y₂))
            (e0Lift (ball_cons m0 (sub2 m1 m2)) hselOut)
            (e0Lift (sub2 m0 m4) (e0IffMPR (.mem (.var j₃) Y₁) (.mem (.var j₃) Y₂))))
          (ball_cons2 m0 m1 (ball_cons2 m7 m2 ball_nil)) (ball_sing m0)) ?_
      refine viCut1 (.s0 (.bAll v B.mLenN ((SigmaB0Form.mem (B.slotPos (.var j₃) (.var v)) Y₁).iff
          (.mem (B.slotPos (.var j₃) (.var v)) Y₂)))) (rank_s0 _)
          (viStruct (ball_cons (.tail _ m4) (sub2 m2 (.tail _ m7))) (fun _ h => h)
            (viWeakLenPrefix _ (B.vi_bitFact_out hV Y₁ Y₂ Z₀ p bb c j₃ v hcc hcp hpb hbj hjv))) ?_
      refine viCut1 (B.PI Y₁ j₃) (B.rank_PI hψ _ _)
        (B.vi_hypH_pos Y₁ Z₃ c j₃ hY₁Z m0 hbH (.tail _ m7) m3 m1) ?_
      refine B.viPosTransport hV hi hψ _ _
        (rk_s3 (rk_s3 (allSigmaOrPiB_cons (rank_s0 _) (allSigmaOrPiB_cons rW
          (allSigmaOrPiB_cons rH (allSigmaOrPiB_cons (rank_s0 _) hΓ₀))))))
        Y₁ Y₂ j₃ hY₁U (Nat.le_of_lt hUY₂) hj₃0 ?_
      · intro s
        refine viS0Inst v B.mLenN s ((SigmaB0Form.mem (B.slotPos (.var j₃) (.var v)) Y₁).iff
            (.mem (B.slotPos (.var j₃) (.var v)) Y₂)) (b0NoBinders_iff trivial trivial)
            m1 (viAxMem _ m0) ?_
        simp only [substNumRaw_iff, SigmaB0Form.substNumRaw,
          B.slotPos_substNum j₃ v _ (Nat.ne_of_lt (Nat.lt_trans hk_j hjv)) (Nat.ne_of_lt hjv)
            (Nat.lt_trans hM_j hjv)]
        exact viAxMem _ m0
    · have hbitIn := B.vi_bitFact_in hV (i := i) Y₁ Y₂ Z₀ p bb c v hcc hcp hpb hbv
      refine viCut1 (.s0 (.bAll v B.mLenN ((SigmaB0Form.mem (.var v) Z₀).iff
          (.mem (B.slotPos (.var c) (.var v)) Y₂)))) (rank_s0 _)
          (viStruct (sub2 m3 m6) (fun _ h => h) (viWeakLenPrefix _ hbitIn)) ?_
      refine viFront ((B.nuC c).renameStr B.ZVar Z₀) (.tail _ m4) ?_
      have hΓW := allSigmaOrPiB_cons rW (allSigmaOrPiB_cons rH (allSigmaOrPiB_cons (rank_s0 (.lt (.var c) B.K)) hΓ₀))
      have hψj := B.ψAt_strFresh B.ZVar (Nat.le_of_lt B.YVar_lt_ZVar)
      have hψjZ₀ : (B.ψAt (.var B.jVar)).hasStrVar Z₀ = false :=
        B.ψAt_strFresh Z₀ (Nat.le_of_lt (Nat.lt_trans hYU hUZ₀))
      have hnZ₀ : B.negArmBody.hasStrVar Z₀ = false :=
        soFormula_hasStrVar_renameStr_false 1 B.ZVar Z₀ (Nat.ne_of_lt (Nat.lt_trans hZU hUZ₀)).symm _
          hψjZ₀
      have hψcZ₀ : ((B.ψAt (.var B.jVar)).substNum B.jVar (.var c)).hasStrVar Z₀ = false :=
        SOFormula.hasStrVar_of_gt _ hZ₀ψ
      have e1 := toSOCanonSO_renameStr_substNum_comm B.ZVar Z₀ B.jVar c B.negArmBody
        (Or.inr (bnd_of_str (hνS Z₀ (Nat.le_refl _)))) (Or.inr (bnd_of_str hnZ₀))
      have e2 : B.negArmBody.renameStr B.ZVar Z₀ = (B.ψAt (.var B.jVar)).renameStr 1 Z₀ :=
        soFormula_renameStr_trans 1 B.ZVar Z₀ _ hψj
      have e3 := toSOCanonSO_renameStr_substNum_comm 1 Z₀ B.jVar c (B.ψAt (.var B.jVar))
        (Or.inr (bnd_of_str hψcZ₀)) (Or.inr (bnd_of_str hψjZ₀))
      rw [e2] at e1
      have hψPi : ∀ t, IsPiB (i - 1) (B.ψAt t) = true := fun t => B.ψAt_isPiB hψ t
      have rψc : IsSigmaOrPiB (max 1 (i + 1)) ((B.ψAt (.var B.jVar)).substNum B.jVar (.var c)) = true :=
        rank_prev (by simp only [isPiB_substNum, hψPi])
      have rψjS : IsSigmaOrPiB (max 1 (i + 1)) (((B.ψAt (.var B.jVar)).substNum B.jVar (.var c)).substStr 1
          (extStrDef Z₀ B.mLenN)) = true :=
        rank_prev (by simp only [isPiB_substStr, isPiB_substNum, hψPi])
      have rPos := rank_prev (B.posAt_isPiB hψ Y₂ (.var c))
      refine viChain _ (((B.ψAt (.var B.jVar)).substNum B.jVar (.var c)).renameStr 1 Z₀) _
        (by simp only [isSigmaOrPiB_renameStr, rψc]) (viCanonHead _ _ rW (e1.trans e3.symm)) ?_
      refine viChain _ _ _ rψjS
        ((vi_renameStr_to_substStr_pair 1 Z₀ (extStrDef Z₀ B.mLenN) _ (rk_s2 (rk_s3 hΓW))
          (.lenAx Z₀ B.mLenN m2) (fun s => by
            show ViProof _ _ _ [.s0 ((SigmaB0Form.mem s Z₀).iff ((SigmaB0Form.mem (.var 0) Z₀).substNum 0 s))]
            rw [mem_zero_substNum]
            exact viV0Ext (Γ := []) (Δ := [(SigmaB0Form.mem s Z₀).iff (.mem s Z₀)])
              (e0IffR _ _ (e0Ax _ m0) (e0Ax _ m0)) ball_nil (ball_sing m0))
          _ rψc (Or.inr (bnd_of_str hψcZ₀))).1) ?_
      refine viChain _ ((B.ψAt (.var c)).substStr 1 (extStrDef Z₀ B.mLenN)) _
        (rank_prev (by simp only [isPiB_substStr, hψPi]))
        (viCanonHead _ _ rψjS (toSOCanonSO_substStr_congr 1 _ _ _
          (B.ψAt_substNum_canon B.jVar c B.jVar_ne_zero hc0 B.nVar_lt_jVar))) ?_
      refine viChain _ (B.posAt Y₂ (.var c)) _ rPos
        (viIffStep _ _ (rank_iff_prev hi (by simp only [isPiB_substStr, hψPi]) (B.posAt_isPiB hψ _ _))
          (vi_strExtCong 1 (extStrDef Z₀ B.mLenN) (B.wDef Y₂ (.var c)) _ (rk_s2 (rk_s3 hΓW))
            (viArithValid [.eq B.mLenN B.mLenN] (ball_sing rfl) B.mLenN_self_eq_valid (ball_sing m0))
            (fun s => by
              rw [B.wDef_bit_substNum hV Y₂ c hc0 s]
              show ViProof _ _ _ [.s0 (((SigmaB0Form.mem (.var 0) Z₀).substNum 0 s).iff _)]
              rw [mem_zero_substNum]
              refine viS0Inst v B.mLenN s ((SigmaB0Form.mem (.var v) Z₀).iff
                  (.mem (B.slotPos (.var c) (.var v)) Y₂)) (b0NoBinders_iff trivial trivial)
                m1 (viAxMem _ m0) ?_
              simp only [substNumRaw_iff, SigmaB0Form.substNumRaw,
                B.slotPos_substNum c v _ (Nat.ne_of_lt (Nat.lt_trans hk_j hjv)) (Nat.ne_of_lt hcv)
                  (Nat.lt_trans hM_j hjv)]
              simp only [NumTerm.substNum, ↓reduceIte]
              exact viAxMem _ m0)
            (B.ψAt (.var c)) (rank_prev (hψPi _)))) ?_
      refine viChain _ (B.PI Y₂ c) _ (B.rank_PI hψ _ _)
        (viCanonHead _ _ rPos (B.posArm_inst_canon hV Y₂ c (Nat.le_of_lt hUY₂) hc0).symm) ?_
      have rP' : IsSigmaOrPiB (max 1 (i + 1)) (B.posArm.renameStr B.YVar Y₂) = true :=
        rank_prev (by simp only [isPiB_renameStr, B.posArm_isPiB hψ])
      refine viChain _ ((B.PI Y₂ j₃).substNum j₃ (.var c)) _
        (by simp only [isSigmaOrPiB_substNum, B.rank_PI hψ Y₂ j₃])
        ((vi_substNum_var_chain_pair _ B.jVar j₃ c _ rP'
          (soHasFreeNum_of_gt' _ _ (by rw [soFormula_maxNumVar_renameStr']; exact hpos_j))).2) ?_
      exact (vi_eq_var_congr_pair j₃ c _ (rk_s2 (rk_s3 hΓW)) (viAxMem _ m1) _
        (B.rank_PI hψ _ _)).2
  · refine viSplitLtSucc (.var j₃) (.var c) m1 ?_ ?_
    · refine viS0InstCap p B.lenY (.var j₃) _ hj₃S hcapJ.1 hcapJ.2 m3
        (B.vi_lt_lenY_lt j₃ c m0 m6) ?_
      rw [hE_subst]
      refine viCut1 (.s0 (.neg (.mem (.var j₃) Y₁))) (rank_s0 _)
        (viV0Ext (Γ := [B.instE Y₁ Y₂ Z₀ bb c (.var j₃), .lt (.var j₃) (.var c), .lt (.var c) B.K,
          .neg (.mem (.var j₃) Y₂)]) (Δ := [.neg (.mem (.var j₃) Y₁)])
          (e0Cut ((SigmaB0Form.mem (.var j₃) Y₁).iff (.mem (.var j₃) Y₂))
            (e0Lift (ball_cons m0 (sub2 m1 m2)) hselOut)
            (.negR _ (e0Cut (.mem (.var j₃) Y₂)
              (e0Lift (sub2 m1 m0) (e0IffMP (.mem (.var j₃) Y₁) (.mem (.var j₃) Y₂)))
              (e0Contra (.mem (.var j₃) Y₂) m0 m6))))
          (ball_cons2 m0 m1 (ball_cons2 m7 m2 ball_nil)) (ball_sing m0)) ?_
      exact B.vi_hypH_neg Y₁ Z₃ c j₃ hY₁Z m0 hbH m7 m2 m0
    · refine viS0InstCap p B.lenY (.var j₃) _ hj₃S hcapJ.1 hcapJ.2 m3
        (B.vi_lt_lenY_eq j₃ c m0 m6) ?_
      rw [hE_subst]
      exact viV0Ext (Γ := [B.instE Y₁ Y₂ Z₀ bb c (.var j₃), .eq (.var j₃) (.var c),
          .neg (.mem (.var j₃) Y₂)]) (Δ := [])
        (e0Cut (.mem (.var j₃) Y₂)
          (e0Lift (sub2 m0 m1) (v0SpecE_selc (.mem (.var j₃) Y₁) (.mem (.var j₃) Y₂)
            (.eq (.var j₃) (.var c)) (B.slotIZ Z₀ bb c (.var j₃)) (B.slotI bb c (.var j₃))))
          (e0Contra (.mem (.var j₃) Y₂) m0 m3))
        (ball_cons3 m0 m1 m2 ball_nil) ball_nil

/-! ## Section 7: Induction Step and `V^{i+1} ⊢ BatchTruth` -/

private def prefTruth_pair_gen (B : BatchLayout) {i : Nat} (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula) (x : Nat)
    (hx : B.cVar ≤ x) (s : NumTerm) (hsS : ∀ Z, s.hasStrVar Z = false) :
    ViProof (i + 1) L ((B.prefTruth (.var x)).substNum x s :: Γ₀) [B.prefTruth s] ×
    ViProof (i + 1) L (B.prefTruth s :: Γ₀) [(B.prefTruth (.var x)).substNum x s] :=
  have hcan := B.prefTruth_substNum_canon x hx s hsS (fun _ => none)
  have h1 : IsSigmaOrPiB (max 1 (i + 1)) ((B.prefTruth (.var x)).substNum x s) = true := by
    rw [isSigmaOrPiB_substNum]; exact B.prefTruth_rank hi hψ _
  ⟨viCanonHead _ _ h1 hcan, viCanonHead _ _ (B.prefTruth_rank hi hψ s) hcan.symm⟩

private theorem nat_lt_max4 (a b c d : Nat) :
    a < max (max a b) (max c d) + 1 ∧ b < max (max a b) (max c d) + 1 ∧
    c < max (max a b) (max c d) + 1 ∧ d < max (max a b) (max c d) + 1 :=
  ⟨Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)),
   Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)),
   Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
   Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩

/-- Induction step: `c < K, prefTruth c ⊢ prefTruth (c + 1)` in `V^{i+1}`. -/
def vi_prefTruth_step (B : BatchLayout) (hV : B.Valid) {i : Nat} (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 (i + 1)) Γ₀ = true) (c : Nat) (hcc : B.cVar ≤ c) :
    ViProof (i + 1) L (.s0 (.lt (.var c) B.K) :: B.prefTruth (.var c) :: Γ₀)
      [B.prefTruth (.add (.var c) .one)] := by
  have hMS := B.mLenN_hasStrVar_false hV
  have hc1S : ∀ Z, (NumTerm.add (.var c) .one).hasStrVar Z = false := fun _ => rfl
  have hνPi : IsPiB (i - 1) (B.nuC c) = true := by
    simp only [nuC, isPiB_substNum, B.negArmBody_isPiB hψ]
  refine viStructL (Γ₁ := B.prefTruth (.var c) :: .s0 (.lt (.var c) B.K) :: Γ₀)
    (ball_cons2 m1 m0 fun _ hγ => .tail _ (.tail _ hγ)) ?_
  let Y₁ := max (max (lenCtxMaxStrVar L) (soListMaxStrVar Γ₀)) (max B.UVar B.UVar) + 1
  have hY₁B := nat_lt_max4 (lenCtxMaxStrVar L) (soListMaxStrVar Γ₀) B.UVar B.UVar
  have hY₁U : B.UVar ≤ Y₁ := Nat.le_of_lt hY₁B.2.2.1
  refine .exStrL B.YVar Y₁ B.lenY _ (lenCtx_fresh_of_gt hY₁B.1) (B.lenY_strFree hV _)
    (ball_cons rfl (soList_fresh_of_gt hY₁B.2.1))
    (ball_sing (free_of_str (B.prefTruth_strFresh hV _ hc1S Y₁ hY₁U)))
    (Or.inr (B.prefBody_strFresh hV _ (fun _ => rfl) Y₁ hY₁U)) ?_
  rw [B.prefBody_renameStr hV]; simp only [numTermRenameStr]
  show ViProof _ _ (B.hypH Y₁ c :: _) _
  have rEx : IsSigmaOrPiB (max 1 (i + 1)) (.exStr B.ZVar B.mLenN (B.nuC c)) = true := by
    have h := (pi_prev_facts hi hνPi).2
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact rank_of_isSigmaB (k := k + 1) (Nat.le_succ _) (by simp only [isSigmaB_succ_exStr, h])
  let S := max (max (lenCtxMaxStrVar ((Y₁, B.lenY) :: L)) (soListMaxStrVar Γ₀))
    (max (B.nuC c).maxStrVar ((B.ψAt (.var B.jVar)).substNum B.jVar (.var c)).maxStrVar) + 1
  have hSB := nat_lt_max4 (lenCtxMaxStrVar ((Y₁, B.lenY) :: L)) (soListMaxStrVar Γ₀)
    (B.nuC c).maxStrVar ((B.ψAt (.var B.jVar)).substNum B.jVar (.var c)).maxStrVar
  have hY₁S : Y₁ < S := by
    have h := hSB.1; dsimp only [lenCtxMaxStrVar] at h
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) h
  let P := max (max (lenCtxMaxNumVar ((Y₁, B.lenY) :: L)) (soListMaxNumVar Γ₀))
    (max c (B.nuC c).maxNumVar) + 1
  have hPB := nat_lt_max4 (lenCtxMaxNumVar ((Y₁, B.lenY) :: L)) (soListMaxNumVar Γ₀) c
    (B.nuC c).maxNumVar
  refine .cut (.exStr B.ZVar B.mLenN (B.nuC c)) rEx ?_ ?_
  · refine .cut (.allStr B.ZVar B.mLenN (.neg (B.nuC c))) (B.rank_al hi hψ c)
      (viStruct ball_nil (sub2 m1 m0)
        (viStrEMClosed ((Y₁, B.lenY) :: L) B.ZVar B.mLenN (B.nuC c))) ?_
    exact viStructR (fun _ hδ => .tail _ hδ)
      (B.vi_step_caseAll hV hi hψ _ Γ₀ hΓ₀ c Y₁ S (S + 1) P (P + 1) hcc hY₁U
        ⟨hY₁S, hSB.1, hSB.2.1, hSB.2.2.1⟩ (Nat.lt_succ_self _)
        ⟨hPB.2.2.1, hPB.1, hPB.2.1, hPB.2.2.2⟩ (Nat.lt_succ_self _))
  · exact B.vi_step_caseEx hV hi hψ _ Γ₀ hΓ₀ c Y₁ S (S + 1) (S + 2) P (P + 1) (P + 2) (P + 3) hcc hY₁U
      ⟨hY₁S, hSB.1, hSB.2.1, hSB.2.2.1, hSB.2.2.2⟩ (Nat.lt_succ_self _) (Nat.lt_succ_self _)
      ⟨hPB.2.2.1, hPB.1, hPB.2.1, hPB.2.2.2⟩ (Nat.lt_succ_self _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)

/-- **`V^{i+1}` proves batch truth.** For a `Π^B_{i-1}` kernel (`i ≥ 1`), `V^{i+1}` derives the
`Σ^B_{i+1}` batch-truth sentence by `Σ^B_{i+1}`-induction on the prefix length. -/
def vi_succ_proves_batchTruth (B : BatchLayout) (hV : B.Valid) {i : Nat} (hi : 1 ≤ i)
    (hψ : IsPiB (i - 1) B.ψ = true) (L : List (Nat × NumTerm)) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 (i + 1)) Γ₀ = true) :
    ViProof (i + 1) L Γ₀ [B.batchTruth] := by
  generalize hx : max B.cVar (max (lenCtxMaxNumVar L) (soListMaxNumVar Γ₀) + 1) = x
  have hxc : B.cVar ≤ x := hx ▸ Nat.le_max_left _ _
  have hxS : max (lenCtxMaxNumVar L) (soListMaxNumVar Γ₀) < x :=
    hx ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
  have hzS : ∀ Z, NumTerm.zero.hasStrVar Z = false := fun _ => rfl
  have hKS : ∀ Z, B.K.hasStrVar Z = false := fun _ => rfl
  have hind :=
    ViProof.ind x B.K (B.prefTruth (.var x)) (B.prefTruth_isSigmaB hi hψ _) hΓ₀ rfl
      ⟨fun q hq => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hq) (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hxS),
        by simp only [K, NumTerm.maxVar]; exact Nat.lt_of_lt_of_le B.var_order.1 hxc,
        fun γ hγ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hxS),
        ball_nil⟩
      (viCut1 _ (B.prefTruth_rank hi hψ _) (B.vi_prefTruth_zero hV L Γ₀ hΓ₀)
        (B.prefTruth_pair_gen hi hψ L Γ₀ x hxc .zero hzS).2)
      (viCut1 _ (B.prefTruth_rank hi hψ _) (B.vi_prefTruth_step hV hi hψ L Γ₀ hΓ₀ x hxc)
        (B.prefTruth_pair_gen hi hψ L _ x hxc _ (fun _ => rfl)).2)
  exact viCut1 _ (by rw [isSigmaOrPiB_substNum]; exact B.prefTruth_rank hi hψ _) hind
    (B.prefTruth_pair_gen hi hψ L Γ₀ x hxc B.K hKS).1

end BatchLayout

end PNP.SecondOrderPHHierarchy
